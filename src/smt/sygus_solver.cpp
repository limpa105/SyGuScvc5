/******************************************************************************
 * Top contributors (to current version):
 *   Andrew Reynolds, Haniel Barbosa, Aina Niemetz
 *
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2025 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The solver for SyGuS queries.
 */

#include "smt/sygus_solver.h"

#include <sstream>

#include "base/modal_exception.h"
#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/node_algorithm.h"
#include "expr/skolem_manager.h"
#include "options/base_options.h"
#include "options/option_exception.h"
#include "options/quantifiers_options.h"
#include "options/smt_options.h"
#include "smt/logic_exception.h"
#include "smt/preprocessor.h"
#include "smt/smt_driver.h"
#include "smt/smt_solver.h"
#include "theory/datatypes/sygus_datatype_utils.h"
#include "theory/quantifiers/quantifiers_attributes.h"
#include "theory/quantifiers/sygus/sygus_utils.h"
#include "theory/quantifiers_engine.h"
#include "theory/rewriter.h"
#include "theory/smt_engine_subsolver.h"
#include "theory/trust_substitutions.h"

using namespace cvc5::internal::theory;
using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace smt {

SygusSolver::SygusSolver(Env& env, SmtSolver& sms)
    : EnvObj(env),
      d_smtSolver(sms),
      d_sygusVars(userContext()),
      d_sygusConstraints(userContext()),
      d_sygusAssumps(userContext()),
      d_sygusFunSymbols(userContext()),
      d_sygusConjectureStale(userContext(), true),
      d_subsolverCd(userContext(), nullptr)
{
}

SygusSolver::~SygusSolver() {}

void SygusSolver::declareSygusVar(Node var)
{
  Trace("smt") << "SygusSolver::declareSygusVar: " << var << " "
               << var.getType() << "\n";
  d_sygusVars.push_back(var);
  // don't need to set that the conjecture is stale
}

void SygusSolver::declareSynthFun(Node fn,
                                  TypeNode sygusType,
                                  bool isInv,
                                  const std::vector<Node>& vars)
{
  Trace("smt") << "SygusSolver::declareSynthFun: " << fn << "\n";
  NodeManager* nm = nodeManager();
  d_sygusFunSymbols.push_back(fn);
  if (!vars.empty())
  {
    Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, vars);
    // use an attribute to mark its bound variable list
    quantifiers::SygusUtils::setSygusArgumentList(fn, bvl);
  }
  // whether sygus type encodes syntax restrictions
  if (!sygusType.isNull() && sygusType.isDatatype()
      && sygusType.getDType().isSygus())
  {
    // use an attribute to mark its grammar
    quantifiers::SygusUtils::setSygusType(fn, sygusType);
    // we now check for free variables for sygus operators in the block
    checkDefinitionsSygusDt(fn, sygusType);
  }

  // sygus conjecture is now stale
  d_sygusConjectureStale = true;

  QuantifiersEngine* qe = d_smtSolver.getQuantifiersEngine();
  if (qe != nullptr)
  {
    qe->setSygusSolver(this);
  }
}

void SygusSolver::declareSynthFun(Node fn,
                                 TypeNode sygusType,
                                 TypeNode blockingSygusType,
                                 TypeNode blockingGeneratorSygusType,
                                 bool isInv,
                                 const std::vector<Node>& vars)
{
  Trace("smt") << "SygusSolver::declareSynthFun: " << fn << "\n";
  NodeManager* nm = nodeManager();
  d_sygusFunSymbols.push_back(fn);

  if (!vars.empty())
  {
    Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, vars);
    quantifiers::SygusUtils::setSygusArgumentList(fn, bvl);
  }

  // Main grammar/type
  if (!sygusType.isNull() && sygusType.isDatatype() && sygusType.getDType().isSygus())
  {
    quantifiers::SygusUtils::setSygusType(fn, sygusType);
    checkDefinitionsSygusDt(fn, sygusType);
  }

  // Blocking grammar/type
  if (!blockingSygusType.isNull() && blockingSygusType.isDatatype()
      && blockingSygusType.getDType().isSygus())
  {
    quantifiers::SygusUtils::setSygusBlockingType(fn, blockingSygusType);
    checkDefinitionsSygusDt(fn, blockingSygusType);
    initializeBlockingGrammar(fn, blockingSygusType);
  }

  if (!blockingGeneratorSygusType.isNull() && blockingGeneratorSygusType.isDatatype()
      && blockingGeneratorSygusType.getDType().isSygus())
  {
    quantifiers::SygusUtils::setSygusBlockingGeneratorType(fn, blockingGeneratorSygusType);
    Trace("parser-sygus") << "Parsed blocking grammar generator in declareSynthFun!!" << blockingGeneratorSygusType << "\n";
    checkDefinitionsSygusDt(fn, blockingGeneratorSygusType);
  }

  d_sygusConjectureStale = true;
  QuantifiersEngine* qe = d_smtSolver.getQuantifiersEngine();
    if (qe != nullptr)
    {
      qe->setSygusSolver(this);
    }
}


bool SygusSolver::cubeTermImplies(Node lhs, Node rhs)
{
  NodeManager* nm = nodeManager();

  lhs = rewrite(lhs);
  rhs = rewrite(rhs);
  auto key = std::make_pair(lhs, rhs);
  auto it = d_cubeImpCache.find(key);
  if (it != d_cubeImpCache.end())
  {
    Trace("failed-debug")
        << "[CUBE] implication cache hit:\n"
        << "  lhs = " << lhs << "\n"
        << "  rhs = " << rhs << "\n"
        << "  res = " << it->second << "\n";
    return it->second;
  }

  Node notRhs = rewrite(nm->mkNode(Kind::NOT, rhs));
  Node body = rewrite(nm->mkNode(Kind::AND, lhs, notRhs));

  Node assump = getBodyAssumption();
  if (!assump.isNull())
  {
    body = rewrite(nm->mkNode(Kind::AND, assump, body));
  }

  std::unordered_set<Node> freeVarsSet;
  expr::getVariables(body, freeVarsSet);

  std::vector<Node> freeVars;
  for (const Node& v : freeVarsSet)
  {
    if (v.getKind() == Kind::BOUND_VARIABLE)
    {
      freeVars.push_back(v);
    }
  }

  Node query = body;
  if (!freeVars.empty())
  {
    Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, freeVars);
    query = nm->mkNode(Kind::EXISTS, bvl, body);
  }

  std::unique_ptr<SolverEngine> se;
  initializeSygusSubsolver(se, d_smtSolver.getAssertions());
  se->assertFormula(query);

  Result r = se->checkSat();

  Trace("failed-debug")
      << "[CUBE] DNF subsumption implication check:\n"
      << "  lhs      = " << lhs << "\n"
      << "  rhs      = " << rhs << "\n"
      << "  query    = " << query << "\n"
      << "  result   = " << r << "\n";

  bool ans = r.getStatus() == Result::UNSAT;
  d_cubeImpCache[key] = ans;
  return ans;
}

void SygusSolver::minimizeDnfDisjuncts(std::vector<Node>& disjuncts)
{
  std::vector<Node> unique;
  for (const Node& d : disjuncts)
  {
    Node rd = rewrite(d);
    if (std::find(unique.begin(), unique.end(), rd) == unique.end())
    {
      unique.push_back(rd);
    }
  }

  bool changed = true;
  while (changed)
  {
    changed = false;

    for (size_t i = 0; i < unique.size(); ++i)
    {
      for (size_t j = 0; j < unique.size(); ++j)
      {
        if (i == j) continue;

        // In DNF: if di => dj, then di ∨ dj == dj.
        // So drop the stronger/smaller disjunct di.
        if (cubeTermImplies(unique[i], unique[j]))
        {
          Trace("failed-debug")
              << "[CUBE] dropping redundant DNF disjunct:\n"
              << "  drop = " << unique[i] << "\n"
              << "  keep = " << unique[j] << "\n"
              << "  because drop => keep\n";

          unique.erase(unique.begin() + i);
          changed = true;
          goto restart_dnf_subsumption;
        }
      }
    }

  restart_dnf_subsumption:
    continue;
  }

  disjuncts = unique;

  Trace("failed-debug")
      << "[CUBE] DNF disjuncts after subsumption: "
      << disjuncts.size() << "\n";
}

Result SygusSolver::cubeAndGoalExists(Node cube, Node goal)
{
  NodeManager* nm = nodeManager();

  Node body = rewrite(nm->mkNode(Kind::AND, cube, goal));

  Node assump = getBodyAssumption();
  if (!assump.isNull())
  {
    body = rewrite(nm->mkNode(Kind::AND, assump, body));
  }

  std::unordered_set<Node> freeVarsSet;
  expr::getVariables(body, freeVarsSet);

  std::vector<Node> freeVars;
  for (const Node& v : freeVarsSet)
  {
    if (v.getKind() == Kind::BOUND_VARIABLE)
    {
      freeVars.push_back(v);
    }
  }

  Node query = body;
  if (!freeVars.empty())
  {
    Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, freeVars);
    query = nm->mkNode(Kind::EXISTS, bvl, body);
  }

  std::unique_ptr<SolverEngine> se;
  initializeSygusSubsolver(se, d_smtSolver.getAssertions());
  se->assertFormula(query);

  Result r = se->checkSat();

  Trace("failed-debug")
      << "[CUBE-UB] cube ∧ goal check:\n"
      << "  cube  = " << cube << "\n"
      << "  goal  = " << goal << "\n"
      << "  query = " << query << "\n"
      << "  res   = " << r << "\n";

  return r;
}

Node SygusSolver::mkBlockingClauseFromMask(const std::vector<Node>& atoms,
                                           uint64_t mask)
{
  NodeManager* nm = nodeManager();
  std::vector<Node> lits;

  for (size_t i = 0; i < atoms.size(); ++i)
  {
    Node lit = atoms[i];

    // If cube has A, blocking clause gets ¬A.
    // If cube has ¬A, blocking clause gets A.
    if ((mask & (uint64_t(1) << i)) != 0)
    {
      lit = rewrite(nm->mkNode(Kind::NOT, lit));
    }

    lits.push_back(lit);
  }

  if (lits.empty()) return nm->mkConst(false);
  if (lits.size() == 1) return rewrite(lits[0]);
  return rewrite(nm->mkNode(Kind::OR, lits));
}

Node SygusSolver::substituteFormalsToCallArgs(Node fn, Node n)
{
  Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(fn);
  if (formals.isNull() || d_callArgs.empty())
  {
    return rewrite(n);
  }

  std::vector<Node> vars(formals.begin(), formals.end());
  if (vars.size() != d_callArgs.size())
  {
    Trace("failed-debug")
        << "[CUBE] Arity mismatch while substituting formals\n"
        << "  formals = " << vars << "\n"
        << "  args    = " << d_callArgs << "\n";
    return rewrite(n);
  }

  Node ret = n.substitute(
      vars.begin(), vars.end(), d_callArgs.begin(), d_callArgs.end());
  return rewrite(ret);
}

Node SygusSolver::mkClauseFromLiteralMask(const std::vector<Node>& literals,
                                          uint64_t litMask)
{
  NodeManager* nm = nodeManager();
  std::vector<Node> lits;

  for (size_t i = 0; i < literals.size(); ++i)
  {
    if (litMask & (uint64_t(1) << i))
    {
      lits.push_back(literals[i]);
    }
  }

  if (lits.empty()) return nm->mkConst(false);
  if (lits.size() == 1) return rewrite(lits[0]);
  return rewrite(nm->mkNode(Kind::OR, lits));
}

Node SygusSolver::simplifyCnfByDroppingImpliedClauses(Node body)
{
  NodeManager* nm = nodeManager();

  body = rewrite(body);

  std::vector<Node> clauses;
  if (body.getKind() == Kind::AND)
  {
    for (const Node& c : body)
    {
      Node rc = simplifyOrClauseByImplication(c);
      if (rc == nm->mkConst(false)) return nm->mkConst(false);
      if (rc != nm->mkConst(true)) clauses.push_back(rc);
    }
  }
  else
  {
    Node rc = simplifyOrClauseByImplication(body);
    if (rc == nm->mkConst(false)) return nm->mkConst(false);
    if (rc != nm->mkConst(true)) clauses.push_back(rc);
  }

  // Dedup.
  std::vector<Node> unique;
  for (const Node& c : clauses)
  {
    if (std::find(unique.begin(), unique.end(), c) == unique.end())
    {
      unique.push_back(c);
    }
  }

  bool changed = true;
  while (changed)
  {
    changed = false;

    for (size_t i = 0; i < unique.size(); ++i)
    {
      for (size_t j = 0; j < unique.size(); ++j)
      {
        if (i == j) continue;

        // In CNF: if ci => cj, then ci ∧ cj == ci.
        // Drop weaker/redundant cj.
        if (cubeTermImplies(unique[i], unique[j]))
        {
          Trace("failed-debug")
              << "[CUBE-UB] dropping implied CNF clause:\n"
              << "  keep = " << unique[i] << "\n"
              << "  drop = " << unique[j] << "\n"
              << "  because keep => drop\n";

          unique.erase(unique.begin() + j);
          changed = true;
          goto restart;
        }
      }
    }

  restart:
    continue;
  }

  if (unique.empty()) return nm->mkConst(true);
  if (unique.size() == 1) return unique[0];
  return rewrite(nm->mkNode(Kind::AND, unique));
}

Node SygusSolver::simplifyFormulaFixpoint(Node body)
{
  Node old;
  Node cur = rewrite(body);

  do
  {
    old = cur;

    if (cur.getKind() == Kind::OR)
    {
      cur = simplifyOrClauseByImplication(cur);
    }
    else if (cur.getKind() == Kind::AND)
    {
      cur = simplifyAndCnfByImplication(cur);
    }

    cur = rewrite(cur);
  } while (cur != old);

  return cur;
}

bool SygusSolver::cubeMaskSatisfiesLiteral(const std::vector<Node>& atoms,
                                           uint64_t cubeMask,
                                           Node lit)
{
  lit = rewrite(lit);

  bool neg = false;
  Node base = lit;
  if (lit.getKind() == Kind::NOT)
  {
    neg = true;
    base = rewrite(lit[0]);
  }

  for (size_t i = 0; i < atoms.size(); ++i)
  {
    if (rewrite(atoms[i]) == base)
    {
      bool val = (cubeMask & (uint64_t(1) << i)) != 0;
      return neg ? !val : val;
    }
  }

  // Should not happen for our generated literals.
  return false;
}

bool SygusSolver::cubeMaskSatisfiesClause(const std::vector<Node>& atoms,
                                          uint64_t cubeMask,
                                          Node clause)
{
  clause = rewrite(clause);

  if (clause == nodeManager()->mkConst(true)) return true;
  if (clause == nodeManager()->mkConst(false)) return false;

  if (clause.getKind() == Kind::OR)
  {
    for (const Node& l : clause)
    {
      if (cubeMaskSatisfiesLiteral(atoms, cubeMask, l))
      {
        return true;
      }
    }
    return false;
  }

  return cubeMaskSatisfiesLiteral(atoms, cubeMask, clause);
}


Node SygusSolver::solveUpperBoundByCubes(Node fn,
                                         Node goal,
                                         const std::vector<Node>& atoms)
{
  NodeManager* nm = nodeManager();

  uint64_t total = uint64_t(1) << atoms.size();

  std::vector<uint64_t> satMasks;
  std::vector<uint64_t> requiredMasks;

  size_t unsatCount = 0;
  size_t unknownCount = 0;

  Trace("failed-debug")
      << "[CUBE-UB] ENTER upper-bound cube solver\n"
      << "  fn    = " << fn << "\n"
      << "  goal  = " << goal << "\n"
      << "  atoms = " << atoms.size() << "\n";

  for (uint64_t mask = 0; mask < total; ++mask)
  {
    Node cube = mkCubeFromMask(atoms, mask);

    Result satR = cubeExists(cube);
    if (satR.getStatus() == Result::UNSAT)
    {
      unsatCount++;
      continue;
    }
    if (satR.getStatus() != Result::SAT)
    {
      unknownCount++;
      return Node::null();
    }

    satMasks.push_back(mask);

    Result inGR = cubeAndGoalExists(cube, goal);
    if (inGR.getStatus() == Result::SAT)
    {
      requiredMasks.push_back(mask);
      Trace("failed-debug")
          << "[CUBE-UB] REQUIRED cube:\n"
          << "  mask = " << mask << "\n"
          << "  cube = " << cube << "\n";
    }
    else if (inGR.getStatus() == Result::UNSAT)
    {
      Trace("failed-debug")
          << "[CUBE-UB] non-G cube:\n"
          << "  mask = " << mask << "\n"
          << "  cube = " << cube << "\n";
    }
    else
    {
      unknownCount++;
      return Node::null();
    }
  }

  if (requiredMasks.empty())
  {
    Trace("failed-debug") << "[CUBE-UB] no required cubes; returning false\n";
    return nm->mkConst(false);
  }

  // Build literal list: A, ¬A for each atom.
  std::vector<Node> literals;
  for (const Node& a : atoms)
  {
    literals.push_back(a);
    literals.push_back(rewrite(nm->mkNode(Kind::NOT, a)));
  }

  // Enumerate OR clauses. Since there are 14 literals, this is 2^14 = 16384.
  // Skip clauses containing both A and ¬A syntactically by relying on
  // simplifyOrClauseByImplication returning true.
 
std::vector<CubeClauseInfo> validClauses;
uint64_t litTotal = uint64_t(1) << literals.size();

auto popcount = [](uint64_t x) {
  unsigned c = 0;
  while (x)
  {
    c += (x & 1);
    x >>= 1;
  }
  return c;
};

// Start small: literals + binary ORs.
// Increase this later if needed.
if (literals.size() >= 63)
{
  Trace("failed-debug")
      << "[CUBE-UB] too many literals for complete uint64 clause enumeration: "
      << literals.size() << "\n";
  return Node::null();
}

auto hasSyntacticComplementPair = [&](uint64_t litMask) -> bool {
  // literals are stored as A_i, ¬A_i for each atom.
  for (size_t i = 0; i < atoms.size(); ++i)
  {
    bool hasPos = (litMask & (uint64_t(1) << (2 * i))) != 0;
    bool hasNeg = (litMask & (uint64_t(1) << (2 * i + 1))) != 0;
    if (hasPos && hasNeg)
    {
      return true;
    }
  }
  return false;
};

for (uint64_t litMask = 1; litMask < litTotal; ++litMask)
{
  // Clause contains A ∨ ¬A, so it is true and useless in CNF.
  if (hasSyntacticComplementPair(litMask))
  {
    continue;
  }

  Node clause = mkClauseFromLiteralMask(literals, litMask);
  clause = rewrite(clause);

  if (clause == nm->mkConst(true))
  {
    continue;
  }

  // Compute survivors over satisfiable cubes.
  std::set<uint64_t> survivors;
  for (uint64_t m : satMasks)
  {
    if (cubeMaskSatisfiesClause(atoms, m, clause))
    {
      survivors.insert(m);
    }
  }

  // Valid UB clause iff every required G-cube satisfies it.
  bool valid = true;
  for (uint64_t req : requiredMasks)
  {
    if (survivors.find(req) == survivors.end())
    {
      valid = false;
      break;
    }
  }

  if (!valid)
  {
    continue;
  }

  bool duplicate = false;
  for (const CubeClauseInfo& ci : validClauses)
  {
    if (ci.clause == clause)
    {
      duplicate = true;
      break;
    }
  }
  if (duplicate)
  {
    continue;
  }

  validClauses.push_back({clause, survivors});

  Trace("failed-debug")
      << "[CUBE-UB] valid clause true on all G-cubes:\n"
      << "  clause   = " << clause << "\n"
      << "  survivors= " << survivors.size() << "\n";
}

auto subset = [](const std::set<uint64_t>& a,
                 const std::set<uint64_t>& b) -> bool {
  for (uint64_t x : a)
  {
    if (b.find(x) == b.end())
    {
      return false;
    }
  }
  return true;
};

// CNF subsumption using cube sets only.
// In CNF: if ci => cj, then ci ∧ cj == ci, so drop cj.
// Clause implication ci => cj iff survivors(ci) ⊆ survivors(cj).
bool changed = true;
while (changed)
{
  changed = false;

  for (size_t i = 0; i < validClauses.size(); ++i)
  {
    for (size_t j = 0; j < validClauses.size(); ++j)
    {
      if (i == j) continue;

      if (subset(validClauses[i].survivors, validClauses[j].survivors))
      {
        Trace("failed-debug")
            << "[CUBE-UB] dropping redundant clause by cube subset:\n"
            << "  keep = " << validClauses[i].clause << "\n"
            << "  drop = " << validClauses[j].clause << "\n"
            << "  because survivors(keep) subset survivors(drop)\n";

        validClauses.erase(validClauses.begin() + j);
        changed = true;
        goto restart_cube_clause_subsumption;
      }
    }
  }

restart_cube_clause_subsumption:
  continue;
}

Trace("failed-debug")
    << "[CUBE-UB] SUMMARY\n"
    << "  atoms        = " << atoms.size() << "\n"
    << "  total cubes  = " << total << "\n"
    << "  sat cubes    = " << satMasks.size() << "\n"
    << "  unsat cubes  = " << unsatCount << "\n"
    << "  required     = " << requiredMasks.size() << "\n"
    << "  valid clauses= " << validClauses.size() << "\n"
    << "  unknown      = " << unknownCount << "\n";

std::vector<Node> clauses;
for (const CubeClauseInfo& ci : validClauses)
{
  clauses.push_back(ci.clause);
}

Node body;
if (clauses.empty())
{
  body = nm->mkConst(true);
}
else if (clauses.size() == 1)
{
  body = clauses[0];
}
else
{
  body = rewrite(nm->mkNode(Kind::AND, clauses));
}

body = simplifyFormulaFixpoint(body);
body = simplifyCnfByDroppingImpliedClauses(body);
body = simplifyFormulaFixpoint(body);
body = rewrite(body);
Trace("failed-debug")
    << "[CUBE-UB] synthesized upper-bound body = "
    << body << "\n";

return body;
}

bool SygusSolver::collectCubeAtoms(Node fn, std::vector<Node>& atoms)
{
  atoms.clear();

  auto itg = d_blockingGrammars.find(fn);
  if (itg == d_blockingGrammars.end())
  {
    Trace("failed-debug") << "[CUBE] No blocking grammar for " << fn << "\n";
    return false;
  }

  SygusGrammar& g = itg->second;

  std::unordered_set<Node> ntSet;
  for (const Node& nt : g.getNtSyms())
  {
    ntSet.insert(nt);
  }

  auto containsNt = [&](Node n) -> bool {
    std::vector<Node> stack{n};
    while (!stack.empty())
    {
      Node cur = stack.back();
      stack.pop_back();
      if (ntSet.find(cur) != ntSet.end())
      {
        return true;
      }
      for (const Node& c : cur)
      {
        stack.push_back(c);
      }
    }
    return false;
  };

  NodeManager* nm = nodeManager();
  std::unordered_set<Node> seen;

  for (const Node& nt : g.getNtSyms())
  {
    for (const Node& r : g.getRulesFor(nt))
    {
      if (!r.getType().isBoolean())
      {
        continue;
      }
      if (containsNt(r))
      {
        continue;
      }

      Node rr = rewrite(r);
      if (rr == nm->mkConst(true) || rr == nm->mkConst(false))
      {
        continue;
      }

      // Normalize literals to their positive base atom.
      Node base = rr;
      if (rr.getKind() == Kind::NOT)
      {
        base = rewrite(rr[0]);
      }

      // Ignore compound Boolean terminals. For the cube solver v0, we only want
      // base predicates/literals.
      if (base.getKind() == Kind::AND || base.getKind() == Kind::OR
          || base.getKind() == Kind::IMPLIES || base.getKind() == Kind::EQUAL)
      {
        continue;
      }

      base = substituteFormalsToCallArgs(fn, base);
      if (base == nm->mkConst(true) || base == nm->mkConst(false))
      {
        continue;
      }

      if (seen.insert(base).second)
      {
        atoms.push_back(base);
        Trace("failed-debug") << "[CUBE] atom[" << (atoms.size() - 1)
                              << "] = " << base << "\n";
      }
    }
  }

  Trace("failed-debug") << "[CUBE] collected " << atoms.size() << " atoms\n";
  return !atoms.empty() && atoms.size() <= 20;
}

Node SygusSolver::mkCubeFromMask(const std::vector<Node>& atoms, uint64_t mask)
{
  NodeManager* nm = nodeManager();
  std::vector<Node> lits;

  for (size_t i = 0; i < atoms.size(); ++i)
  {
    Node lit = atoms[i];
    if ((mask & (uint64_t(1) << i)) == 0)
    {
      lit = rewrite(nm->mkNode(Kind::NOT, lit));
    }
    lits.push_back(lit);
  }

  if (lits.empty())
  {
    return nm->mkConst(true);
  }
  if (lits.size() == 1)
  {
    return rewrite(lits[0]);
  }
  return rewrite(nm->mkNode(Kind::AND, lits));
}

Result SygusSolver::cubeExists(Node cube)
{
  NodeManager* nm = nodeManager();

  Node body = cube;
  Node assump = getBodyAssumption();
  if (!assump.isNull())
  {
    body = rewrite(nm->mkNode(Kind::AND, assump, cube));
  }

  std::unordered_set<Node> freeVarsSet;
  expr::getVariables(body, freeVarsSet);

  std::vector<Node> freeVars;
  for (const Node& v : freeVarsSet)
  {
    if (v.getKind() == Kind::BOUND_VARIABLE)
    {
      freeVars.push_back(v);
    }
  }

  Node query = body;
  if (!freeVars.empty())
  {
    Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, freeVars);
    query = nm->mkNode(Kind::EXISTS, bvl, body);
  }

  std::unique_ptr<SolverEngine> se;
  initializeSygusSubsolver(se, d_smtSolver.getAssertions());
  se->assertFormula(query);

  Result r = se->checkSat();

  Trace("failed-debug") << "[CUBE] cube SAT check:\n"
                        << "  cube  = " << cube << "\n"
                        << "  query = " << query << "\n"
                        << "  res   = " << r << "\n";

  return r;
}

Result SygusSolver::cubeAndNotGoalExists(Node cube, Node goal)
{
  NodeManager* nm = nodeManager();

  Node notGoal = rewrite(nm->mkNode(Kind::NOT, goal));
  Node body = rewrite(nm->mkNode(Kind::AND, cube, notGoal));

  Node assump = getBodyAssumption();
  if (!assump.isNull())
  {
    body = rewrite(nm->mkNode(Kind::AND, assump, body));
  }

  std::unordered_set<Node> freeVarsSet;
  expr::getVariables(body, freeVarsSet);

  std::vector<Node> freeVars;
  for (const Node& v : freeVarsSet)
  {
    if (v.getKind() == Kind::BOUND_VARIABLE)
    {
      freeVars.push_back(v);
    }
  }

  Node query = body;
  if (!freeVars.empty())
  {
    Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, freeVars);
    query = nm->mkNode(Kind::EXISTS, bvl, body);
  }

  std::unique_ptr<SolverEngine> se;
  initializeSygusSubsolver(se, d_smtSolver.getAssertions());
  se->assertFormula(query);

  Result r = se->checkSat();

  Trace("failed-debug") << "[CUBE] cube ∧ ¬goal check:\n"
                        << "  cube  = " << cube << "\n"
                        << "  goal  = " << goal << "\n"
                        << "  query = " << query << "\n"
                        << "  res   = " << r << "\n";

  return r;
}

Node SygusSolver::minimizeGoodCube(const std::vector<Node>& lits, Node goal)
{
  NodeManager* nm = nodeManager();

  std::vector<Node> cur = lits;
  bool changed = true;

  auto mkAnd = [&](const std::vector<Node>& xs) -> Node {
    if (xs.empty())
    {
      return nm->mkConst(true);
    }
    if (xs.size() == 1)
    {
      return rewrite(xs[0]);
    }
    return rewrite(nm->mkNode(Kind::AND, xs));
  };

  while (changed)
  {
    changed = false;

    for (size_t i = 0; i < cur.size(); ++i)
    {
      std::vector<Node> trial;
      for (size_t j = 0; j < cur.size(); ++j)
      {
        if (i != j)
        {
          trial.push_back(cur[j]);
        }
      }

      Node trialCube = mkAnd(trial);
      Result r = cubeAndNotGoalExists(trialCube, goal);

      if (r.getStatus() == Result::UNSAT)
      {
        Trace("failed-debug")
            << "[CUBE] dropping redundant literal from good cube:\n"
            << "  drop = " << cur[i] << "\n"
            << "  now  = " << trialCube << "\n";

        cur = trial;
        changed = true;
        break;
      }
    }
  }

  Node ret = mkAnd(cur);
  Trace("failed-debug") << "[CUBE] minimized cube = " << ret << "\n";
  return ret;
}

bool SygusSolver::checkSynthByCubes(SynthResult& sr)

{
  NodeManager* nm = nodeManager();
  d_cubeImpCache.clear();

  Trace("failed-debug") << "[CUBE] ENTER checkSynthByCubes\n";

  if (d_sygusFunSymbols.size() != 1)
  {
    Trace("failed-debug")
        << "[CUBE] only handling exactly one synth fun, found "
        << d_sygusFunSymbols.size() << "\n";
    return false;
  }

  Node fn = d_sygusFunSymbols[0];

  if (!extractCallArgsForSynthFun(fn))
  {
    Trace("failed-debug")
        << "[CUBE] could not extract call args for " << fn << "\n";
    return false;
  }

  Node goal = extractGoalForSynthFun(fn);
  if (goal.isNull())
  {
    Trace("failed-debug")
        << "[CUBE] could not extract goal for " << fn
        << " ; expected constraint shape (=> (fn args...) goal)\n";
    return false;
  }
  goal = rewrite(goal);

  Trace("failed-debug") << "[CUBE] fn   = " << fn << "\n";
  Trace("failed-debug") << "[CUBE] args = " << d_callArgs << "\n";
  Trace("failed-debug") << "[CUBE] goal = " << goal << "\n";

  std::vector<Node> atoms;
  if (!collectCubeAtoms(fn, atoms))
  {
    Trace("failed-debug") << "[CUBE] failed to collect atoms\n";
    return false;
  }

  if (atoms.size() >= 63)
  {
    Trace("failed-debug") << "[CUBE] too many atoms for uint64 mask\n";
    return false;
  }

  uint64_t total = uint64_t(1) << atoms.size();

  std::vector<Node> goodCubes;
  size_t satCount = 0;
  size_t unsatCount = 0;
  size_t badCount = 0;
  size_t unknownCount = 0;

  for (uint64_t mask = 0; mask < total; ++mask)
  {
    std::vector<Node> lits;
    for (size_t i = 0; i < atoms.size(); ++i)
    {
      Node lit = atoms[i];
      if ((mask & (uint64_t(1) << i)) == 0)
      {
        lit = rewrite(nm->mkNode(Kind::NOT, lit));
      }
      lits.push_back(lit);
    }

    Node cube = lits.size() == 1 ? rewrite(lits[0])
                                 : rewrite(nm->mkNode(Kind::AND, lits));

    Trace("failed-debug") << "[CUBE] --------------------------------\n";
    Trace("failed-debug") << "[CUBE] mask " << mask << " / " << total
                          << " cube = " << cube << "\n";

    Result satR = cubeExists(cube);
    if (satR.getStatus() == Result::UNSAT)
    {
      unsatCount++;
      Trace("failed-debug") << "[CUBE] cube impossible; skipping\n";
      continue;
    }
    if (satR.getStatus() != Result::SAT)
    {
      unknownCount++;
      Trace("failed-debug") << "[CUBE] cube SAT unknown; abort fallback\n";
      return false;
    }

    satCount++;

    Result badR = cubeAndNotGoalExists(cube, goal);
    if (badR.getStatus() == Result::UNSAT)
    {
      Trace("failed-debug") << "[CUBE] GOOD cube: cube => goal\n";
      Node minCube = minimizeGoodCube(lits, goal);
      goodCubes.push_back(minCube);
    }
    else if (badR.getStatus() == Result::SAT)
    {
      badCount++;
      Trace("failed-debug") << "[CUBE] BAD cube: cube does not imply goal\n";
    }
    else
    {
      unknownCount++;
      Trace("failed-debug") << "[CUBE] cube => goal unknown; abort fallback\n";
      return false;
    }
  }

  Trace("failed-debug") << "[CUBE] SUMMARY\n"
                        << "  atoms      = " << atoms.size() << "\n"
                        << "  total      = " << total << "\n"
                        << "  sat        = " << satCount << "\n"
                        << "  unsat      = " << unsatCount << "\n"
                        << "  good       = " << goodCubes.size() << "\n"
                        << "  bad        = " << badCount << "\n"
                        << "  unknown    = " << unknownCount << "\n";

  Node body;

  Trace("failed-debug")
    << "[CUBE] running DNF subsumption on "
    << goodCubes.size() << " cubes\n";

  minimizeDnfDisjuncts(goodCubes);
  if (goodCubes.empty())
  {
    body = nm->mkConst(false);
  }
  else if (goodCubes.size() == 1)
  {
    body = goodCubes[0];
  }
  else
  {
    // Deduplicate minimized cubes.
    std::sort(goodCubes.begin(), goodCubes.end());
    goodCubes.erase(std::unique(goodCubes.begin(), goodCubes.end()),
                    goodCubes.end());

    body = rewrite(nm->mkNode(Kind::OR, goodCubes));
  }

  body = rewrite(body);

  Trace("failed-debug") << "[CUBE] synthesized body before lambda = "
                        << body << "\n";

  Node sol = body;
  Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(fn);
  if (!formals.isNull())
  {
    // Convert body back from actual call args to synth formals if needed.
    std::vector<Node> vars(formals.begin(), formals.end());
    if (!d_callArgs.empty() && vars.size() == d_callArgs.size())
    {
      body = body.substitute(
          d_callArgs.begin(), d_callArgs.end(), vars.begin(), vars.end());
      body = rewrite(body);
    }

    Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, vars);
    sol = nm->mkNode(Kind::LAMBDA, bvl, body);
  }

  sol = rewrite(sol);

  Trace("failed-debug") << "[CUBE] final synthesized solution:\n"
                        << "  " << fn << " -> " << sol << "\n";

  std::map<Node, Node> solMap;
  solMap[fn] = sol;

  d_prevSolutions.push_back(sol);

  if (options().smt.checkSynthSol)
  {
    Trace("failed-debug") << "[CUBE] validating cube solution with checkSynthSolution\n";
    Assertions& as = d_smtSolver.getAssertions();
    checkSynthSolution(as, solMap);
  }

  sr = SynthResult(SynthResult::SOLUTION);
  return true;
}



std::pair<std::vector<Node>, std::vector<Node>>
SygusSolver::lookupTerminalImplications(Node n)
{
  Node query = n;

  // Strip lambda body if needed.
  if (query.getKind() == Kind::LAMBDA)
  {
    query = query[1];
  }

  query = rewrite(query);

  std::vector<Node> implies;
  std::vector<Node> impliedBy;

  auto itFwd = d_terminalImplies.find(query);
  if (itFwd != d_terminalImplies.end())
  {
    implies.insert(
        implies.end(),
        itFwd->second.begin(),
        itFwd->second.end());
  }

  auto itRev = d_terminalImpliedBy.find(query);
  if (itRev != d_terminalImpliedBy.end())
  {
    impliedBy.insert(
        impliedBy.end(),
        itRev->second.begin(),
        itRev->second.end());
  }

  return std::make_pair(implies, impliedBy);
}


bool SygusSolver::addImpliedPatternRules(Node id, Node sol)
{
  NodeManager* nm = nodeManager();

  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end()) return false;

  SygusGrammar& g = itg->second;
  const std::vector<Node>& nts = g.getNtSyms();
  if (nts.size() < 2) return false;

  Node F = nts[0];
  Node C = nts[1];

  Node x = sol;
  if (x.getKind() == Kind::LAMBDA) x = x[1];
  x = rewrite(x);

  if (x == nm->mkConst(true) || x == nm->mkConst(false)) return false;

  bool changed = false;

  auto addF = [&](Node r) {
    changed = addRuleToBlockingNt(id, F, rewrite(r)) || changed;
  };

  auto addC = [&](Node r) {
    changed = addRuleToBlockingNt(id, C, rewrite(r)) || changed;
  };

  auto mkNot = [&](Node a) -> Node {
      a = rewrite(a);
    if (!a.getType().isBoolean())
    {
      Trace("failed-debug")
          << "[TYPE BUG] mkNot got non-Bool: "
          << a << " : " << a.getType() << "\n";
      return Node::null();
    }
    return rewrite(nm->mkNode(Kind::NOT, a));
  };

  auto mkOr = [&](const std::vector<Node>& args) -> Node {
     for (const Node& a : args)
  {
    if (!a.getType().isBoolean())
    {
      Trace("failed-debug") << "[TYPE BUG] mkOr got non-Bool: "
                            << a << " : " << a.getType() << "\n";
      return Node::null();
    }
  }
    if (args.empty()) return nm->mkConst(false);
    if (args.size() == 1) return args[0];
    return rewrite(nm->mkNode(Kind::OR, args));
  };

  auto mkAnd = [&](const std::vector<Node>& args) -> Node {
     for (const Node& a : args)
  {
    if (!a.getType().isBoolean())
    {
      Trace("failed-debug") << "[TYPE BUG] mkOr got non-Bool: "
                            << a << " : " << a.getType() << "\n";
      return Node::null();
    }
  }
    if (args.empty()) return nm->mkConst(true);
    if (args.size() == 1) return args[0];
    return rewrite(nm->mkNode(Kind::AND, args));
  };

  auto lookup = lookupTerminalImplications(x);

  // atoms: a such that a => x
  std::vector<Node> atoms;
  for (const Node& aRaw : lookup.second)
  {
    Node a = rewrite(aRaw);
    if (a == x || a == nm->mkConst(true) || a == nm->mkConst(false)) continue;
    atoms.push_back(a);
  }

  // supers: b such that x => b
  std::vector<Node> supers;
  for (const Node& bRaw : lookup.first)
  {
    Node b = rewrite(bRaw);
    if (b == x || b == nm->mkConst(true) || b == nm->mkConst(false)) continue;
    supers.push_back(b);
  }

  Trace("failed-debug")
      << "[SyGuS] Adding implied pattern rules for x = " << x << "\n";

  Node notX = mkNot(x);
  Node notC = mkNot(C);

  // Concrete terminals/literals.
  // Use this only for "any terminal" patterns.
  std::vector<Node> terms;
  terms.push_back(x);
  terms.push_back(notX);

  for (const Node& a : atoms)
  {
    terms.push_back(a);
    terms.push_back(mkNot(a));
  }

  for (const Node& b : supers)
  {
    terms.push_back(b);
    terms.push_back(mkNot(b));
  }

  // ------------------------------------------------------------
  // Pattern:
  //   x
  // ------------------------------------------------------------
  addF(x);

  if (!x.getType().isBoolean())
{
  return changed;
}

  // ------------------------------------------------------------
  // Patterns:
  //   a              where a => x
  //   a ∨ ¬x         where a => x
  //
  // Generalized:
  //   l1 ∨ ... ∨ ln where each li => x
  // ------------------------------------------------------------
  for (const Node& a : atoms)
  {
    addF(a);

    addF(mkOr({a, notX}));
    addF(mkOr({notX, a}));
  }

  size_t nAtoms = atoms.size();
  if (nAtoms < 20)
  {
    for (size_t mask = 1; mask < (1ULL << nAtoms); ++mask)
    {
      std::vector<Node> cur;
      for (size_t i = 0; i < nAtoms; ++i)
      {
        if (mask & (1ULL << i)) cur.push_back(atoms[i]);
      }
      addF(mkOr(cur));
    }
  }

  // Explicit ordered binary cases, since grammar order may matter.
  for (const Node& a : atoms)
  {
    for (const Node& b : atoms)
    {
      if (a == b) continue;
      addF(mkOr({a, b}));
      addF(mkOr({b, a}));
    }
  }

  // ------------------------------------------------------------
  // Patterns:
  //   a ∨ ¬b              where a => x and x => b
  //   (a ∨ ¬b) ∧ z        where a => x and x => b
  //   ¬x ∨ a ∨ ¬b         where a => x and x => b
  // ------------------------------------------------------------
  for (const Node& a : atoms)
  {
    for (const Node& b : supers)
    {
      Node notB = mkNot(b);

      addF(mkOr({a, notB}));
      addF(mkOr({notB, a}));

      addF(mkAnd({mkOr({a, notB}), C}));
      addF(mkAnd({mkOr({notB, a}), C}));

      addF(mkOr({notX, a, notB}));
      addF(mkOr({notX, notB, a}));
      addF(mkOr({a, notX, notB}));
      addF(mkOr({a, notB, notX}));
      addF(mkOr({notB, notX, a}));
      addF(mkOr({notB, a, notX}));
    }
  }

  // ------------------------------------------------------------
  // Patterns:
  //   (x ∨ T)  ∧ (¬x ∨ b)   where b => x, T concrete terminal
  //   (¬x ∨ T) ∧ (¬x ∨ b)   where b => x, T concrete terminal
  //   (x ∨ T)  ∧ (¬T ∨ b)   where b => x, T concrete terminal
  //
  // Here T is concrete, NOT grammar C.
  // ------------------------------------------------------------
  for (const Node& T : terms)
  {
    Node notT = mkNot(T);

    for (const Node& b : atoms)
    {
      // (x ∨ T) ∧ (¬x ∨ b)
      addF(mkAnd({mkOr({x, T}), mkOr({notX, b})}));
      addF(mkAnd({mkOr({T, x}), mkOr({notX, b})}));
      addF(mkAnd({mkOr({x, T}), mkOr({b, notX})}));
      addF(mkAnd({mkOr({T, x}), mkOr({b, notX})}));

      // (¬x ∨ T) ∧ (¬x ∨ b)
      addF(mkAnd({mkOr({notX, T}), mkOr({notX, b})}));
      addF(mkAnd({mkOr({T, notX}), mkOr({notX, b})}));
      addF(mkAnd({mkOr({notX, T}), mkOr({b, notX})}));
      addF(mkAnd({mkOr({T, notX}), mkOr({b, notX})}));

      // (x ∨ T) ∧ (¬T ∨ b)
      addF(mkAnd({mkOr({x, T}), mkOr({notT, b})}));
      addF(mkAnd({mkOr({T, x}), mkOr({notT, b})}));
      addF(mkAnd({mkOr({x, T}), mkOr({b, notT})}));
      addF(mkAnd({mkOr({T, x}), mkOr({b, notT})}));
    }
  }

  // ------------------------------------------------------------
  // Pattern:
  //   ((x ∨ A) ∧ (¬x ∨ c)) ∧ z
  // where c => x and A can be nonterminal.
  //
  // Since A is nonterminal, use grammar C.
  // ------------------------------------------------------------
  for (const Node& c : atoms)
  {
    addF(mkAnd({mkOr({x, C}), mkOr({notX, c})}));
    addF(mkAnd({mkOr({C, x}), mkOr({notX, c})}));
    addF(mkAnd({mkOr({x, C}), mkOr({c, notX})}));
    addF(mkAnd({mkOr({C, x}), mkOr({c, notX})}));
  }

  // ------------------------------------------------------------
  // Pattern:
  //   ((¬x ∨ B) ∧ (¬x ∨ c)) ∧ z
  // where c => x and B can be nonterminal.
  //
  // Since B is nonterminal, use grammar C.
  // ------------------------------------------------------------
  for (const Node& c : atoms)
  {
    addF(mkAnd({mkOr({notX, C}), mkOr({notX, c})}));
    addF(mkAnd({mkOr({C, notX}), mkOr({notX, c})}));
    addF(mkAnd({mkOr({notX, C}), mkOr({c, notX})}));
    addF(mkAnd({mkOr({C, notX}), mkOr({c, notX})}));
  }

  return changed;
}

void SygusSolver::computeTerminalImplications(Node id)
{
  d_terminalImplies.clear();
  d_terminalImpliedBy.clear();

  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    return;
  }

  NodeManager* nm = nodeManager();
  SygusGrammar& g = itg->second;

  Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(id);
  if (formals.isNull())
  {
    Trace("failed-debug")
        << "No formals for terminal implication computation for "
        << id << "\n";
    return;
  }

  std::vector<Node> vars(formals.begin(), formals.end());

  std::unordered_set<Node> nts;
  for (const Node& nt : g.getNtSyms())
  {
    nts.insert(nt);
  }

  auto containsNt = [&](Node n) -> bool {
    std::vector<Node> stack;
    stack.push_back(n);

    while (!stack.empty())
    {
      Node cur = stack.back();
      stack.pop_back();

      if (nts.find(cur) != nts.end())
      {
        return true;
      }

      for (const Node& c : cur)
      {
        stack.push_back(c);
      }
    }

    return false;
  };

  std::vector<Node> terminals;
  std::unordered_set<Node> seenTerminals;

  for (const Node& nt : g.getNtSyms())
  {
    for (const Node& r : g.getRulesFor(nt))
    {
      if (!r.getType().isBoolean())
      {
        continue;
      }

      if (containsNt(r))
      {
        continue;
      }

       Node rr = rewrite(r);

        // Skip trivial Boolean constants.
        if (rr == nm->mkConst(true)
            || rr == nm->mkConst(false))
        {
          continue;
        }

      if (seenTerminals.insert(rr).second)
      {
        terminals.push_back(rr);
      }
    }
  }

  if (terminals.empty())
  {
    return;
  }

  Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, vars);

  auto implies = [&](Node a, Node b) -> bool {
    if (!a.getType().isBoolean() || !b.getType().isBoolean())
    {
      return false;
    }

    Node imp = nm->mkNode(Kind::IMPLIES, a, b);
    Node q = nm->mkNode(Kind::FORALL, bvl, imp);
    Node query = nm->mkNode(Kind::NOT, q);

    std::unique_ptr<SolverEngine> se;
    initializeSygusSubsolver(se, d_smtSolver.getAssertions());
    se->assertFormula(query);

    Result r = se->checkSat();
    return r.getStatus() == Result::UNSAT;
  };

  for (const Node& a : terminals)
  {
    for (const Node& b : terminals)
    {
      if (a != b && implies(a, b))
      {
        // Forward map: a => b
        d_terminalImplies[a].insert(b);

        // Reverse map: b is implied by a
        d_terminalImpliedBy[b].insert(a);
      }
    }
  }

  Trace("failed-debug") << "Forward terminal implication map:\n";
  for (const auto& p : d_terminalImplies)
  {
    Trace("failed-debug") << "  " << p.first << " => ";
    for (const Node& q : p.second)
    {
      Trace("failed-debug") << q << " ";
    }
    Trace("failed-debug") << "\n";
  }

  Trace("failed-debug") << "Reverse terminal implication map:\n";
  for (const auto& p : d_terminalImpliedBy)
  {
    Trace("failed-debug") << "  " << p.first << " is implied by ";
    for (const Node& q : p.second)
    {
      Trace("failed-debug") << q << " ";
    }
    Trace("failed-debug") << "\n";
  }
}


void SygusSolver::assertSygusConstraint(Node n, bool isAssume)
{
  if (n.getKind() == Kind::AND)
  {
    // miniscope, to account for forall handling below as child of AND
    for (const Node& nc : n)
    {
      assertSygusConstraint(nc, isAssume);
    }
    return;
  }
  else if (n.getKind() == Kind::FORALL)
  {
    // forall as constraint is equivalent to introducing its variables and
    // using a quantifier-free constraint.
    for (const Node& v : n[0])
    {
      declareSygusVar(v);
    }
    n = n[1];
  }
  Trace("smt") << "SygusSolver::assertSygusConstrant: " << n
               << ", isAssume=" << isAssume << "\n";
  if (isAssume)
  {
    d_sygusAssumps.push_back(n);
  }
  else
  {
    d_sygusConstraints.push_back(n);
  }

  // sygus conjecture is now stale
  d_sygusConjectureStale = true;
}

std::vector<Node> SygusSolver::getSygusConstraints() const
{
  return listToVector(d_sygusConstraints);
}

Node SygusSolver::getBodyAssumption() const
{
  if (!d_bodyAssump.isNull())
  {
    return d_bodyAssump;
  }
  if (d_sygusAssumps.empty())
  {
    return Node::null();
  }

  NodeManager* nm = nodeManager();
  std::vector<Node> assumps = listToVector(d_sygusAssumps);
  return nm->mkAnd(assumps);
}


std::vector<Node> SygusSolver::getSygusAssumptions() const
{
  return listToVector(d_sygusAssumps);
}

void SygusSolver::assertSygusInvConstraint(Node inv,
                                           Node pre,
                                           Node trans,
                                           Node post)
{
  Trace("smt") << "SygusSolver::assertSygusInvConstrant: " << inv << " " << pre
               << " " << trans << " " << post << "\n";
  // build invariant constraint

  // get variables (regular and their respective primed versions)
  std::vector<Node> terms;
  std::vector<Node> vars;
  std::vector<Node> primed_vars;
  terms.push_back(inv);
  terms.push_back(pre);
  terms.push_back(trans);
  terms.push_back(post);
  // variables are built based on the invariant type
  NodeManager* nm = nodeManager();
  std::vector<TypeNode> argTypes = inv.getType().getArgTypes();
  for (const TypeNode& tn : argTypes)
  {
    vars.push_back(NodeManager::mkBoundVar(tn));
    d_sygusVars.push_back(vars.back());
    std::stringstream ss;
    ss << vars.back() << "'";
    primed_vars.push_back(NodeManager::mkBoundVar(ss.str(), tn));
    d_sygusVars.push_back(primed_vars.back());
  }

  // make relevant terms; 0 -> Inv, 1 -> Pre, 2 -> Trans, 3 -> Post
  for (unsigned i = 0; i < 4; ++i)
  {
    Node op = terms[i];
    Trace("smt-debug") << "Make inv-constraint term #" << i << " : " << op
                       << " with type " << op.getType() << "...\n";
    std::vector<Node> children;
    children.push_back(op);
    // transition relation applied over both variable lists
    if (i == 2)
    {
      children.insert(children.end(), vars.begin(), vars.end());
      children.insert(children.end(), primed_vars.begin(), primed_vars.end());
    }
    else
    {
      children.insert(children.end(), vars.begin(), vars.end());
    }
    terms[i] = nm->mkNode(Kind::APPLY_UF, children);
    // make application of Inv on primed variables
    if (i == 0)
    {
      children.clear();
      children.push_back(op);
      children.insert(children.end(), primed_vars.begin(), primed_vars.end());
      terms.push_back(nm->mkNode(Kind::APPLY_UF, children));
    }
  }
  // make constraints
  std::vector<Node> conj;
  conj.push_back(nm->mkNode(Kind::IMPLIES, terms[1], terms[0]));
  Node term0_and_2 = nm->mkNode(Kind::AND, terms[0], terms[2]);
  conj.push_back(nm->mkNode(Kind::IMPLIES, term0_and_2, terms[4]));
  conj.push_back(nm->mkNode(Kind::IMPLIES, terms[0], terms[3]));
  Node constraint = nm->mkNode(Kind::AND, conj);

  d_sygusConstraints.push_back(constraint);

  // sygus conjecture is now stale
  d_sygusConjectureStale = true;
}

bool SygusSolver::addTopLevelBlockingPattern(Node id, Node p)
{
  NodeManager* nm = nodeManager();

  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    return false;
  }

  SygusGrammar& g = itg->second;
  const std::vector<Node>& nts = g.getNtSyms();
  if (nts.empty())
  {
    return false;
  }

  Node F = nts[0];

  if (p.getKind() == Kind::LAMBDA)
  {
    p = p[1];
  }
  p = rewrite(p);

  if (!p.getType().isBoolean()
      || p == nm->mkConst(true)
      || p == nm->mkConst(false))
  {
    return false;
  }

  Trace("failed-debug")
      << "[SyGuS] Adding top-level blocking pattern only:\n"
      << "  p = " << p << "\n";

  return addRuleToBlockingNt(id, F, p);
}




bool SygusSolver::terminalImpliesUnderAssumptions(Node id,
                                                  Node terminal,
                                                  Node rhs)
{
  NodeManager* nm = nodeManager();

  terminal = rewrite(terminal);
  rhs = rewrite(rhs);

  if (!terminal.getType().isBoolean() || !rhs.getType().isBoolean())
  {
    return false;
  }

  Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(id);
  if (formals.isNull())
  {
    return false;
  }

  std::vector<Node> vars(formals.begin(), formals.end());

  // Important: terminal is over synth formals x,y.
  // The goal/assumptions are over the actual call args, e.g. a,Vb.
  // So normalize terminal into the same variable space as the goal.
  if (!d_callArgs.empty())
  {
    if (vars.size() != d_callArgs.size())
    {
      Trace("failed-debug")
          << "[SyGuS] Arity mismatch in terminal implication check:\n"
          << "  formals  = " << vars << "\n"
          << "  callArgs = " << d_callArgs << "\n";
      return false;
    }

    terminal = terminal.substitute(
        vars.begin(), vars.end(), d_callArgs.begin(), d_callArgs.end());
    terminal = rewrite(terminal);
  }

  Node lhs = terminal;
  Node assump = getBodyAssumption();
  if (!assump.isNull())
  {
    lhs = rewrite(nm->mkNode(Kind::AND, assump, terminal));
  }

  Node imp = rewrite(nm->mkNode(Kind::IMPLIES, lhs, rhs));

  // Quantify only actual bound variables, not UF symbols like Intersects/Contains.
  std::unordered_set<Node> freeVarsSet;
  expr::getVariables(imp, freeVarsSet);

  std::vector<Node> freeVars;
  for (const Node& v : freeVarsSet)
  {
    if (v.getKind() == Kind::BOUND_VARIABLE)
    {
      freeVars.push_back(v);
    }
  }

  Node q = imp;
  if (!freeVars.empty())
  {
    Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, freeVars);
    q = nm->mkNode(Kind::FORALL, bvl, imp);
  }

  Node query = nm->mkNode(Kind::NOT, q);

  // Trace("failed-debug")
  //     << "[SyGuS] terminal implication query:\n"
  //     << "  terminal = " << terminal << "\n"
  //     << "  rhs      = " << rhs << "\n"
  //     << "  query    = " << query << "\n";

  std::unique_ptr<SolverEngine> se;
  initializeSygusSubsolver(se, d_smtSolver.getAssertions());
  se->assertFormula(query);

  Result r = se->checkSat();

  bool success = r.getStatus() == Result::UNSAT;

  if (success)
  {
    Trace("failed-debug")
        << "[SyGuS] BAD TERMINAL FOUND:\n"
        << "  terminal = " << terminal << "\n"
        << "  rhs      = " << rhs << "\n"
        << "  assumptions = " << assump << "\n"
        << "  implication proved:\n"
        << "    (" << assump << " ∧ " << terminal
        << ") => " << rhs << "\n";
  }
  // else
  // {
  //   Trace("failed-debug")
  //       << "[SyGuS] terminal implication failed:\n"
  //       << "  terminal = " << terminal << "\n"
  //       << "  rhs      = " << rhs << "\n";
  // }

  return success;

  
}


bool SygusSolver::terminalContradictsGoal(Node id,
                                          Node terminal,
                                          Node goal)
{
  NodeManager* nm = nodeManager();
  Node notGoal = rewrite(nm->mkNode(Kind::NOT, goal));
  return terminalImpliesUnderAssumptions(id, terminal, notGoal);
}

bool SygusSolver::addBadTerminalBlockingPatterns(Node id, Node bad)
{
  Trace("failed-debug")
    << "[SyGuS] ENTER addBadTerminalBlockingPatterns\n"
    << "  bad = " << bad << "\n";

  
  NodeManager* nm = nodeManager();

  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    return false;
  }

  SygusGrammar& g = itg->second;
  const std::vector<Node>& nts = g.getNtSyms();
  if (nts.size() < 2)
  {
    return false;
  }

  Node F = nts[0];
  Node C = nts[1];

  if (bad.getKind() == Kind::LAMBDA)
  {
    bad = bad[1];
  }
  bad = rewrite(bad);

  if (!bad.getType().isBoolean()
      || bad == nm->mkConst(true)
      || bad == nm->mkConst(false))
  {
    return false;
  }

  bool changed = false;

  auto addF = [&](Node r) {
    changed = addRuleToBlockingNt(id, F, rewrite(r)) || changed;
  };

  auto addC = [&](Node r) {
    changed = addRuleToBlockingNt(id, C, rewrite(r)) || changed;
  };

  auto mkOr = [&](const std::vector<Node>& args) -> Node {
     for (const Node& a : args)
  {
    if (!a.getType().isBoolean())
    {
      Trace("failed-debug") << "[TYPE BUG] mkOr got non-Bool: "
                            << a << " : " << a.getType() << "\n";
      return Node::null();
    }
  }
    if (args.empty()) return nm->mkConst(false);
    if (args.size() == 1) return args[0];
    return rewrite(nm->mkNode(Kind::OR, args));
  };

  Node badOrC = mkOr({bad, C});
  Node cOrBad = mkOr({C, bad});

  // Bad terminal as a clause.
  // addC(bad);

  // // Bad terminal inside a larger clause.
  // addC(badOrC);
  // addC(cOrBad);

  // Also block if it appears at top-level F.
  addF(bad);
  addF(badOrC);
  addF(cOrBad);

  Trace("failed-debug")
      << "[SyGuS] Added bad-terminal blocking patterns:\n"
      << "  bad      = " << bad << "\n"
      << "  bad ∨ C  = " << badOrC << "\n"
      << "  C ∨ bad  = " << cOrBad << "\n";

  return changed;
}


bool SygusSolver::addGoalImpliedTerminalPatterns(Node id, Node goal)
{
  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end()) return false;

  NodeManager* nm = nodeManager();
  SygusGrammar& g = itg->second;
  const std::vector<Node>& nts = g.getNtSyms();
  if (nts.empty()) return false;

  Node F = nts[0];

  bool changed = false;

  auto addF = [&](Node r) {
    changed = addRuleToBlockingNt(id, F, rewrite(r)) || changed;
  };

  auto mkNot = [&](Node a) -> Node {
    a = rewrite(a);
  if (!a.getType().isBoolean())
  {
    Trace("failed-debug")
        << "[TYPE BUG] mkNot got non-Bool: "
        << a << " : " << a.getType() << "\n";
    return Node::null();
  }
    return rewrite(nm->mkNode(Kind::NOT, rewrite(a)));
  };

  auto mkOr = [&](const std::vector<Node>& args) -> Node {
     for (const Node& a : args)
  {
    if (!a.getType().isBoolean())
    {
      Trace("failed-debug") << "[TYPE BUG] mkOr got non-Bool: "
                            << a << " : " << a.getType() << "\n";
      return Node::null();
    }
  }
    if (args.empty()) return nm->mkConst(false);
    if (args.size() == 1) return rewrite(args[0]);
    return rewrite(nm->mkNode(Kind::OR, args));
  };

  auto addAllPermutedOrs = [&](std::vector<Node> lits) {
    for (Node& l : lits) l = rewrite(l);
    std::sort(lits.begin(), lits.end());
    lits.erase(std::unique(lits.begin(), lits.end()), lits.end());

    do
    {
      addF(mkOr(lits));
    } while (std::next_permutation(lits.begin(), lits.end()));
  };

  // Collect concrete Boolean terminals from blocking grammar.
  std::unordered_set<Node> ntSet;
  for (const Node& nt : g.getNtSyms())
  {
    ntSet.insert(nt);
  }

  auto containsNt = [&](Node n) -> bool {
    std::vector<Node> stack{n};
    while (!stack.empty())
    {
      Node cur = stack.back();
      stack.pop_back();

      if (ntSet.find(cur) != ntSet.end()) return true;

      for (const Node& c : cur) stack.push_back(c);
    }
    return false;
  };

  std::vector<Node> terminals;
  std::unordered_set<Node> seen;

  for (const Node& nt : g.getNtSyms())
  {
    for (const Node& r : g.getRulesFor(nt))
    {
      if (!r.getType().isBoolean()) continue;
      if (containsNt(r)) continue;

      Node rr = rewrite(r);
      if (rr == nm->mkConst(true) || rr == nm->mkConst(false)) continue;

      if (seen.insert(rr).second)
      {
        terminals.push_back(rr);
      }
    }
  }

  for (Node x : terminals)
  {
    x = rewrite(x);

    // Check A ∧ goal => x.
    // goal already uses actual call args; x is over synth formals.
    if (!goalImpliesCandidate(id, goal, x))
    {
      continue;
    }

    Trace("failed-debug")
        << "[SyGuS] Goal implies terminal x; adding negated patterns:\n"
        << "  goal = " << goal << "\n"
        << "  x    = " << x << "\n";

    // Pattern: ¬x
    addF(mkNot(x));

    // supers = all a such that x => a.
    auto lookup = lookupTerminalImplications(x);
    std::vector<Node> supers;

    for (const Node& aRaw : lookup.first)
    {
      Node a = rewrite(aRaw);
      if (a == x || a == nm->mkConst(true) || a == nm->mkConst(false))
      {
        continue;
      }
      supers.push_back(a);
    }

    // Also include x itself, so ¬x is covered uniformly.
    supers.push_back(x);

    // Add ¬a for every x => a.
    for (const Node& a : supers)
    {
      addF(mkNot(a));
    }

    // Add all nonempty ORs of negated supers:
    //   ¬a ∨ ¬b
    //   ¬a ∨ ¬b ∨ ¬c
    // etc., with all permutations.
    size_t n = supers.size();
    if (n < 20)
    {
      for (size_t mask = 1; mask < (1ULL << n); ++mask)
      {
        std::vector<Node> lits;
        for (size_t i = 0; i < n; ++i)
        {
          if (mask & (1ULL << i))
          {
            lits.push_back(mkNot(supers[i]));
          }
        }
        addAllPermutedOrs(lits);
      }
    }
  }

  return changed;
}

bool SygusSolver::extractCallArgsForSynthFun(Node fn)
{
  d_callArgs.clear();

  for (const Node& c : d_sygusConstraints)
  {
    std::vector<Node> stack{c};

    while (!stack.empty())
    {
      Node cur = stack.back();
      stack.pop_back();

      if (cur.getKind() == Kind::APPLY_UF && cur.getOperator() == fn)
      {
        for (const Node& a : cur)
        {
          d_callArgs.push_back(a);
        }

        Trace("failed-debug")
            << "[SyGuS] Extracted call args for " << fn
            << ": " << d_callArgs << "\n";

        return true;
      }

      for (const Node& child : cur)
      {
        stack.push_back(child);
      }
    }
  }

  return false;
}

bool SygusSolver::addGoalContradictingTerminalBlocks(Node id, Node goal)
{
  
  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    return false;
  }

  NodeManager* nm = nodeManager();
  SygusGrammar& g = itg->second;

  std::unordered_set<Node> nts;
  for (const Node& nt : g.getNtSyms())
  {
    nts.insert(nt);
  }

  auto containsNt = [&](Node n) -> bool {
    std::vector<Node> stack;
    stack.push_back(n);

    while (!stack.empty())
    {
      Node cur = stack.back();
      stack.pop_back();

      if (nts.find(cur) != nts.end())
      {
        return true;
      }

      for (const Node& c : cur)
      {
        stack.push_back(c);
      }
    }

    return false;
  };

  std::vector<Node> terminals;
  std::unordered_set<Node> seen;

  for (const Node& nt : g.getNtSyms())
  {
    for (const Node& r : g.getRulesFor(nt))
    {
      if (!r.getType().isBoolean())
      {
        continue;
      }

      if (containsNt(r))
      {
        continue;
      }

      Node rr = rewrite(r);

      if (rr == nm->mkConst(true) || rr == nm->mkConst(false))
      {
        continue;
      }

      if (seen.insert(rr).second)
      {
        terminals.push_back(rr);
      }
    }
  }

  bool changed = false;

  for (const Node& t : terminals)
  {
    if (terminalContradictsGoal(id, t, goal))
    {
      Trace("failed-debug")
          << "[SyGuS] Terminal contradicts goal under assumptions:\n"
          << "  terminal = " << t << "\n"
          << "  goal     = " << goal << "\n";

      changed = addBadTerminalBlockingPatterns(id, t) || changed;
    }
  }

  return changed;
}

bool SygusSolver::containsSynthFunCall(Node n, Node fn)
{
  std::vector<Node> stack;
  stack.push_back(n);

  while (!stack.empty())
  {
    Node cur = stack.back();
    stack.pop_back();

    if (cur.getKind() == Kind::APPLY_UF && cur.getOperator() == fn)
    {
      return true;
    }

    if (cur.getKind() == Kind::HO_APPLY)
    {
      Node head = cur;
      while (head.getKind() == Kind::HO_APPLY)
      {
        head = head[0];
      }

      if (head == fn
          || (head.getKind() == Kind::APPLY_UF && head.getOperator() == fn))
      {
        return true;
      }
    }

    for (const Node& c : cur)
    {
      stack.push_back(c);
    }
  }

  return false;
}

Node SygusSolver::extractGoalFromSygusConstraint(Node fn, Node n)
{
  if (n.getKind() == Kind::FORALL)
  {
    return extractGoalFromSygusConstraint(fn, n[1]);
  }

  if (n.getKind() == Kind::AND)
  {
    for (const Node& c : n)
    {
      Node g = extractGoalFromSygusConstraint(fn, c);
      if (!g.isNull())
      {
        return g;
      }
    }
    return Node::null();
  }

  // Looking for:
  //   (=> (fn args...) G)
  // or more generally:
  //   (=> something-containing-fn G)
  if (n.getKind() == Kind::IMPLIES && containsSynthFunCall(n[0], fn))
  {
    return rewrite(n[1]);
  }

  return Node::null();
}


Node SygusSolver::extractAntecedentFromSygusConstraint(Node fn, Node n)
{
  if (n.getKind() == Kind::FORALL)
  {
    return extractAntecedentFromSygusConstraint(fn, n[1]);
  }

  if (n.getKind() == Kind::AND)
  {
    for (const Node& c : n)
    {
      Node g = extractAntecedentFromSygusConstraint(fn, c);
      if (!g.isNull())
      {
        return g;
      }
    }
    return Node::null();
  }

  // Looking for UB:
  //   (=> G (fn args...))
  // or more generally:
  //   (=> G something-containing-fn)
  if (n.getKind() == Kind::IMPLIES && containsSynthFunCall(n[1], fn))
  {
    return rewrite(n[0]);
  }

  return Node::null();
}

Node SygusSolver::extractAntecedentForSynthFun(Node fn)
{
  for (const Node& c : d_sygusConstraints)
  {
    Node g = extractAntecedentFromSygusConstraint(fn, c);
    if (!g.isNull())
    {
      return g;
    }
  }

  return Node::null();
}

Node SygusSolver::extractGoalForSynthFun(Node fn)
{
  for (const Node& c : d_sygusConstraints)
  {
    Node g = extractGoalFromSygusConstraint(fn, c);
    if (!g.isNull())
    {
      return g;
    }
  }

  return Node::null();
}


bool SygusSolver::goalImpliesCandidate(Node id,
                                       Node goal,
                                       Node candidate)
{
  Node formals =
      quantifiers::SygusUtils::getOrMkSygusArgumentList(id);

  if (!formals.isNull() && !d_callArgs.empty())
  {
    std::vector<Node> vars(formals.begin(), formals.end());

    if (vars.size() == d_callArgs.size())
    {
      candidate = candidate.substitute(
          vars.begin(),
          vars.end(),
          d_callArgs.begin(),
          d_callArgs.end());

      candidate = rewrite(candidate);
    }
  }

  Trace("failed-debug")
      << "[SyGuS] Checking if goal implies candidate:\n"
      << "  goal      = " << goal << "\n"
      << "  candidate = " << candidate << "\n";

  return terminalImpliesUnderAssumptions(id, goal, candidate);
}

void SygusSolver::initializeBlockingGrammar(Node fn, TypeNode blockingSygusType)
{
  Assert(!blockingSygusType.isNull());
  Assert(blockingSygusType.isSygusDatatype());

  Node bvl = quantifiers::SygusUtils::getOrMkSygusArgumentList(fn);
  std::vector<Node> sygusVars;
  if (!bvl.isNull())
  {
    sygusVars.insert(sygusVars.end(), bvl.begin(), bvl.end());
  }

  d_blockingGrammars.erase(fn);
  d_blockingTopNts.erase(fn);

  auto res = d_blockingGrammars.emplace(
      std::piecewise_construct,
      std::forward_as_tuple(fn),
      std::forward_as_tuple(sygusVars, blockingSygusType));

  const std::vector<Node>& nts = res.first->second.getNtSyms();
  Assert(!nts.empty());
  d_blockingTopNts.emplace(fn, nts[0]);
}

bool SygusSolver::solutionImplies(Node id, Node lhs, Node rhs)
{
  NodeManager* nm = nodeManager();

  if (lhs.getKind() == Kind::LAMBDA)
  {
    lhs = lhs[1];
  }
  if (rhs.getKind() == Kind::LAMBDA)
  {
    rhs = rhs[1];
  }

  lhs = rewrite(lhs);
  rhs = rewrite(rhs);

  if (!lhs.getType().isBoolean() || !rhs.getType().isBoolean())
  {
    return false;
  }

  Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(id);
  if (formals.isNull())
  {
    return false;
  }

  std::vector<Node> vars(formals.begin(), formals.end());
  Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, vars);

  Node imp = nm->mkNode(Kind::IMPLIES, lhs, rhs);
  Node q = nm->mkNode(Kind::FORALL, bvl, imp);
  Node query = nm->mkNode(Kind::NOT, q);

  std::unique_ptr<SolverEngine> se;
  initializeSygusSubsolver(se, d_smtSolver.getAssertions());
  se->assertFormula(query);

  Result r = se->checkSat();
  return r.getStatus() == Result::UNSAT;
}

bool SygusSolver::addFailedSolutionMinimalPatterns(Node id, Node sol)
{
  NodeManager* nm = nodeManager();

  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end()) return false;

  SygusGrammar& g = itg->second;
  const std::vector<Node>& nts = g.getNtSyms();
  if (nts.size() < 2) return false;

  Node F = nts[0];
  Node C = nts[1];

  Node x = sol;
  if (x.getKind() == Kind::LAMBDA) x = x[1];
  x = rewrite(x);

    if (!x.getType().isBoolean())
  {
    Trace("failed-debug")
        << "[SyGuS] Skip minimal failed-solution patterns for non-Boolean rule: "
        << x << " : " << x.getType() << "\n";
    return false;
}

  if (x == nm->mkConst(true) || x == nm->mkConst(false)) return false;

  bool changed = false;

  auto addF = [&](Node r) {
    changed = addRuleToBlockingNt(id, F, rewrite(r)) || changed;
  };

  auto addC = [&](Node r) {
    changed = addRuleToBlockingNt(id, C, rewrite(r)) || changed;
  };

  auto mkNot = [&](Node a) -> Node {
    a = rewrite(a);
  if (!a.getType().isBoolean())
  {
    Trace("failed-debug")
        << "[TYPE BUG] mkNot got non-Bool: "
        << a << " : " << a.getType() << "\n";
    return Node::null();
  }
    return rewrite(nm->mkNode(Kind::NOT, a));
  };

  auto mkOr = [&](const std::vector<Node>& args) -> Node {
     for (const Node& a : args)
  {
    if (!a.getType().isBoolean())
    {
      Trace("failed-debug") << "[TYPE BUG] mkOr got non-Bool: "
                            << a << " : " << a.getType() << "\n";
      return Node::null();
    }
  }
    if (args.empty()) return nm->mkConst(false);
    if (args.size() == 1) return args[0];
    return rewrite(nm->mkNode(Kind::OR, args));
  };

  auto mkAnd = [&](const std::vector<Node>& args) -> Node {
     for (const Node& a : args)
  {
    if (!a.getType().isBoolean())
    {
      Trace("failed-debug") << "[TYPE BUG] mkOr got non-Bool: "
                            << a << " : " << a.getType() << "\n";
      return Node::null();
    }
  }
    if (args.empty()) return nm->mkConst(true);
    if (args.size() == 1) return args[0];
    return rewrite(nm->mkNode(Kind::AND, args));
  };

  // Only add these failed-solution patterns when:
  //   prev does not imply x
  //   x does not imply prev
  if (!d_prevSolutions.empty())
  {
    Node prev = d_prevSolutions.back();

    if (solutionImplies(id, prev, x))
    {
      Trace("failed-debug")
          << "[SyGuS] Skip minimal failed patterns because previous solution "
          << prev << " implies x = " << x << "\n";
      return false;
    }

    if (solutionImplies(id, x, prev))
    {
      Trace("failed-debug")
          << "[SyGuS] Skip minimal failed patterns because x = "
          << x << " implies previous solution " << prev << "\n";
      return false;
    }
  }

  auto lookup = lookupTerminalImplications(x);

  // atoms = all l such that l => x
  std::vector<Node> atoms;
  for (const Node& aRaw : lookup.second)
  {
    Node a = rewrite(aRaw);
    if (a == x || a == nm->mkConst(true) || a == nm->mkConst(false)) continue;
    atoms.push_back(a);
  }

  Trace("failed-debug")
      << "[SyGuS] Adding minimal failed-solution patterns for x = "
      << x << "\n";

  Node notX = mkNot(x);
  Node notC = mkNot(C);

  // Concrete terminal/literal choices.
  std::vector<Node> terms;
  terms.push_back(x);
  terms.push_back(notX);

  for (const Node& a : atoms)
  {
    terms.push_back(a);
    terms.push_back(mkNot(a));
  }

  // ------------------------------------------------------------
  // X is not a solution, so block:
  //   x
  // ------------------------------------------------------------
  addF(x);

    if (!x.getType().isBoolean())
  {
    return changed;
  }

  // ------------------------------------------------------------
  // A where A => x.
  // Generalize to:
  //   l1 ∨ ... ∨ ln
  // where each li => x.
  // ------------------------------------------------------------
  for (const Node& a : atoms)
  {
    addF(a);
  }

  size_t n = atoms.size();
  if (n < 20)
  {
    for (size_t mask = 1; mask < (1ULL << n); ++mask)
    {
      std::vector<Node> cur;
      for (size_t i = 0; i < n; ++i)
      {
        if (mask & (1ULL << i)) cur.push_back(atoms[i]);
      }
      addF(mkOr(cur));
    }
  }

  // Explicit ordered binary variants.
  for (const Node& l1 : atoms)
  {
    for (const Node& l2 : atoms)
    {
      if (l1 == l2) continue;
      addF(mkOr({l1, l2}));
      addF(mkOr({l2, l1}));
    }
  }

  // ------------------------------------------------------------
  // Patterns:
  //   (x ∨ ¬a) ∧ (b ∨ a)
  // where b => x and a is a concrete terminal/literal.
  //
  // Generalize b over all li where li => x.
  // ------------------------------------------------------------
  for (const Node& a : terms)
  {
    Node notA = mkNot(a);

    for (const Node& b : atoms)
    {
      addF(mkAnd({mkOr({x, notA}), mkOr({b, a})}));
      addF(mkAnd({mkOr({notA, x}), mkOr({b, a})}));
      addF(mkAnd({mkOr({x, notA}), mkOr({a, b})}));
      addF(mkAnd({mkOr({notA, x}), mkOr({a, b})}));
    }
  }

  // ------------------------------------------------------------
  // Pattern:
  //   (x ∨ a) ∧ (c ∨ ¬a)
  // where c => x and a is a concrete terminal/literal.
  // ------------------------------------------------------------
  for (const Node& a : terms)
  {
    Node notA = mkNot(a);

    for (const Node& c : atoms)
    {
      addF(mkAnd({mkOr({x, a}), mkOr({c, notA})}));
      addF(mkAnd({mkOr({a, x}), mkOr({c, notA})}));
      addF(mkAnd({mkOr({x, a}), mkOr({notA, c})}));
      addF(mkAnd({mkOr({a, x}), mkOr({notA, c})}));
    }
  }

  // ------------------------------------------------------------
  // Pattern:
  //   ((a ∨ c) ∧ (b ∨ c)) ∧ z
  // where b => x and c => x.
  //
  // Here a is second-level grammar/nonterminal, so use C.
  // ------------------------------------------------------------
  for (const Node& b : atoms)
  {
    for (const Node& c : atoms)
    {
      if (b == c) continue;

      addF(mkAnd({mkOr({C, c}), mkOr({b, c})}));
      addF(mkAnd({mkOr({c, C}), mkOr({b, c})}));
      addF(mkAnd({mkOr({C, c}), mkOr({c, b})}));
      addF(mkAnd({mkOr({c, C}), mkOr({c, b})}));

      addF(mkAnd({mkOr({C, b}), mkOr({c, b})}));
      addF(mkAnd({mkOr({b, C}), mkOr({c, b})}));
      addF(mkAnd({mkOr({C, b}), mkOr({b, c})}));
      addF(mkAnd({mkOr({b, C}), mkOr({b, c})}));
    }
  }

  // ------------------------------------------------------------
  // Pattern:
  //   ((b ∨ c) ∧ (¬b ∨ ¬c)) ∧ z
  // where b => x and c => x.
  // ------------------------------------------------------------
  for (const Node& b : atoms)
  {
    Node notB = mkNot(b);

    for (const Node& c : atoms)
    {
      if (b == c) continue;

      Node notCAtom = mkNot(c);

      addF(mkAnd({mkOr({b, c}), mkOr({notB, notCAtom})}));
      addF(mkAnd({mkOr({c, b}), mkOr({notB, notCAtom})}));
      addF(mkAnd({mkOr({b, c}), mkOr({notCAtom, notB})}));
      addF(mkAnd({mkOr({c, b}), mkOr({notCAtom, notB})}));
    }
  }

  return changed;
}

bool SygusSolver::noteFailedSynthSolution(const std::map<Node, Node>& solMap)
{
  bool changed = false;

  for (const auto& sv : solMap)
  {
    Node fn = sv.first;
    Node rule = sv.second;

    if (rule.getKind() == Kind::LAMBDA)
    {
      rule = rule[1];
    }

    rule = rewrite(rule);

    Trace("failed-debug")
        << "[SyGuS] noteFailedSynthSolution using minimal patterns for "
        << fn << " with rule " << rule << "\n";
    
    

    changed = addFailedSolutionMinimalPatterns(fn, rule) || changed;
// if (! changed ){
//        Node goal = extractGoalForSynthFun(fn);
// if (!goal.isNull())
// {
//   extractCallArgsForSynthFun(fn);

//   if (goalImpliesCandidate(fn, goal, rule))
//   {
//     Trace("failed-debug")
//         << "[SyGuS] Goal implies failed solution; adding P only:\n"
//         << "  goal = " << goal << "\n"
//         << "  P    = " << rule << "\n";

//     changed = addTopLevelBlockingPattern(fn, rule) || changed;
//     continue;
//   } else {
//     Trace("failed-debug")
//         << "[SyGuS] Goal  DOES NOT implies failed solution\n"
//         << "  goal = " << goal << "\n"
//         << "  P    = " << rule << "\n";


//   }
// }
//       }
    }


  return changed;
}


bool SygusSolver::addRuleToBlockingNt(Node id, Node nt, Node rule)
{
  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    Trace("failed-debug")
        << "[SyGuS] No blocking grammar for " << id << "\n";
    return false;
  }

  if (rule.getKind() == Kind::LAMBDA)
  {
    rule = rule[1];
  }

  rule = rewrite(rule);

  if (!rule.getType().isInstanceOf(nt.getType()))
  {
    Trace("failed-debug")
        << "[SyGuS] Cannot add rule to blocking NT because of type mismatch:\n"
        << "  nt   = " << nt << " : " << nt.getType() << "\n"
        << "  rule = " << rule << " : " << rule.getType() << "\n";
    return false;
  }

  SygusGrammar& g = itg->second;
  const std::vector<Node>& beforeRules = g.getRulesFor(nt);

  if (std::find(beforeRules.begin(), beforeRules.end(), rule)
      != beforeRules.end())
  {
    Trace("failed-debug")
        << "[SyGuS] Rule already present in blocking grammar: "
        << rule << "\n";
    return false;
  }

  Trace("failed-debug")
      << "[SyGuS] Adding rule to blocking grammar:\n"
      << "  nt   = " << nt << "\n"
      << "  rule = " << rule << "\n";

  g.addRule(nt, rule);

  Trace("failed-debug")
    << "[DBG addRule BEFORE resolve]\n"
    << "  id      = " << id << "\n"
    << "  nt      = " << nt << " : " << nt.getType() << "\n"
    << "  rule    = " << rule << " : " << rule.getType() << "\n";

SygusGrammar gcopy = g;

Trace("failed-debug") << "[DBG addRule calling resolve]\n";

TypeNode bt = gcopy.resolve(false);

Trace("failed-debug")
    << "[DBG addRule AFTER resolve]\n"
    << "  bt = " << bt << "\n";



  quantifiers::SygusUtils::setSygusBlockingType(id, bt);

  TypeNode bgg =
      quantifiers::SygusUtils::getSygusBlockingGeneratorType(id);

  if (usingSygusSubsolver() && d_subsolver)
  {
    d_subsolver->updateBlockingTypeForSynthFun(id, bt, bgg);
  }
  else
  {
    QuantifiersEngine* qe = d_smtSolver.getQuantifiersEngine();
    if (qe != nullptr)
    {
      qe->updateBlockingTypeForSynthFun(id, bt, bgg);
    }
  }

  return true;
}

void SygusSolver::refreshBlockingGrammarTypes()
{
  for (const auto& bg : d_blockingGrammars)
  {
    Node fn = bg.first;
    SygusGrammar gcopy = bg.second;
    TypeNode bt = gcopy.resolve(false);
    quantifiers::SygusUtils::setSygusBlockingType(fn, bt);
    Trace("failed-debug")
        << "[SyGuS] Refreshed blocking grammar type for "
        << fn << " to " << bt << "\n";
  }
}


void SygusSolver::consumeNewFailedSynthSolutions()
{
  std::map<Node, std::vector<std::map<Node, Node>>> failedSolMap;
  if (!getFailedSynthSolutions(failedSolMap))
  {
    return;
  }

  size_t curIndex = 0;
  for (const auto& cs : failedSolMap)
  {
    const std::vector<std::map<Node, Node>>& failed = cs.second;
    for (const auto& sol : failed)
    {
      if (curIndex >= d_numProcessedFailedSols)
      {
        noteFailedSynthSolution(sol);
      }
      curIndex++;
    }
  }
  d_numProcessedFailedSols = curIndex;
}




bool SygusSolver::checkimpliedFailedSolution(Node id, Node candidate)
{
  return false;
//   NodeManager* nm = nodeManager();
//   Trace("termination") << d_impliedFailedSolutions.size() << "\n";

//   bool skipImpliedStore = false;
//   if (candidate == nm->mkConst(true) || candidate == nm->mkConst(false)){
//     return false;
//   }

//   if (d_prevSolutions.empty())
//   {
//     Trace("failed-debug") << "No previous solutions available\n";
//     if (!skipImpliedStore)
//     {
//       d_impliedFailedSolutions.push_back(candidate);
//     }
//     return false;
//   }

//   if (d_callArgs.empty())
//   {
//     Trace("failed-debug") << "No call args available for implied-failed check\n";
//     if (!skipImpliedStore)
//     {
//       d_impliedFailedSolutions.push_back(candidate);
//     }
//     return false;
//   }

//   if (d_boundVars.isNull() || d_universe.isNull())
//   {
//     Trace("failed-debug") << "Bound variable lists not initialized yet\n";
//     if (!skipImpliedStore)
//     {
//       d_impliedFailedSolutions.push_back(candidate);
//     }
//     return false;
//   }

//   if (id.isNull())
//   {
//     Trace("failed-debug") << "Null synth function id\n";
//     if (!skipImpliedStore)
//     {
//       d_impliedFailedSolutions.push_back(candidate);
//     }
//     return false;
//   }

//   Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(id);
//   if (formals.isNull())
//   {
//     Trace("failed-debug") << "No synth formals found for " << id << "\n";
//     if (!skipImpliedStore)
//     {
//       d_impliedFailedSolutions.push_back(candidate);
//     }
//     return false;
//   }

//   std::vector<Node> vars(formals.begin(), formals.end());
//   if (vars.size() != d_callArgs.size())
//   {
//     Trace("failed-debug")
//         << "Arity mismatch in implied-failed check: "
//         << "formals=" << vars.size() << " callArgs=" << d_callArgs.size()
//         << "\n";
//     if (!skipImpliedStore)
//     {
//       d_impliedFailedSolutions.push_back(candidate);
//     }
//     return false;
//   }

//   auto applyToCallArgs = [&](Node n) -> Node {
//     if (n.getKind() == Kind::LAMBDA)
//     {
//       std::vector<Node> children;
//       children.push_back(n);
//       children.insert(children.end(), d_callArgs.begin(), d_callArgs.end());
//       return rewrite(nm->mkNode(Kind::APPLY_UF, children));
//     }
//     Node ret =
//         n.substitute(vars.begin(), vars.end(), d_callArgs.begin(), d_callArgs.end());
//     return rewrite(ret);
//   };

//   auto makeClosedImplicationQuery = [&](Node lhsApplied, Node rhsApplied) -> Node {
//     Node imp = nm->mkNode(Kind::IMPLIES, lhsApplied, rhsApplied);
//     Node guarded = imp;
//     if (!d_bodyAssump.isNull())
//     {
//       guarded = nm->mkNode(Kind::IMPLIES, d_bodyAssump, imp);
//     }
//     Node q = nm->mkNode(Kind::FORALL, d_boundVars, guarded);
//     q = nm->mkNode(Kind::FORALL, d_universe, q);
//     return nm->mkNode(Kind::NOT, q);
//   };

//   auto checkClosedImplication = [&](Node lhsApplied, Node rhsApplied) -> Result {
//     if (!lhsApplied.getType().isBoolean() || !rhsApplied.getType().isBoolean())
//     {
//       Trace("failed-debug")
//           << "Non-Boolean terms in implication check:\n"
//           << "  lhsApplied = " << lhsApplied << " : " << lhsApplied.getType() << "\n"
//           << "  rhsApplied = " << rhsApplied << " : " << rhsApplied.getType() << "\n";
//       return Result(Result::UNKNOWN, UnknownExplanation::UNKNOWN_REASON);
//     }

//     Node query = makeClosedImplicationQuery(lhsApplied, rhsApplied);
//     std::unique_ptr<SolverEngine> se;
//     initializeSygusSubsolver(se, d_smtSolver.getAssertions());
//     se->assertFormula(query);
//     return se->checkSat();
//   };

//   auto getTermSize = [&](Node root) -> size_t {
//     std::vector<Node> stack;
//     stack.push_back(root);
//     size_t sz = 0;
//     while (!stack.empty())
//     {
//       Node cur = stack.back();
//       stack.pop_back();
//       sz++;
//       for (const Node& c : cur)
//       {
//         stack.push_back(c);
//       }
//     }
//     return sz;
//   };

//   auto noteImpliedFailedPatterns = [&](Node candRaw, Node xRaw) -> bool {
//     auto itg = d_blockingGrammars.find(id);
//     auto itt = d_blockingTopNts.find(id);
//     if (itg == d_blockingGrammars.end() || itt == d_blockingTopNts.end())
//     {
//       Trace("failed-debug") << "No blocking grammar/top NT for " << id << "\n";
//       return false;
//     }

//     SygusGrammar& g = itg->second;
//     const std::vector<Node>& nts = g.getNtSyms();
//     if (nts.size() < 2)
//     {
//       Trace("failed-debug") << "Expected at least F,C nonterminals for " << id << "\n";
//       return false;
//     }

//     Node C = nts[1];

//     if (!candRaw.getType().isInstanceOf(C.getType())
//         || !xRaw.getType().isInstanceOf(C.getType()))
//     {
//       Trace("failed-debug")
//           << "Candidate/x not compatible with C in implied pattern:\n"
//           << "  candidate = " << candRaw << " : " << candRaw.getType() << "\n"
//           << "  x         = " << xRaw << " : " << xRaw.getType() << "\n"
//           << "  C         = " << C << " : " << C.getType() << "\n";
//       return false;
//     }

//     Node clause = nm->mkNode(Kind::OR, candRaw, C);
//     Node rule1 = nm->mkNode(Kind::AND, clause, xRaw);
//     Node rule2 = nm->mkNode(Kind::AND, xRaw, clause);

//     Trace("failed-debug")
//         << "Adding implied-failed blocking patterns for " << id << ":\n"
//         << "  " << rule1 << "\n"
//         << "  " << rule2 << "\n";

//     std::map<Node, Node> reject1;
//     reject1[id] = rule1;
//     bool changed1 = noteFailedSynthSolution(reject1);

//     std::map<Node, Node> reject2;
//     reject2[id] = rule2;
//     bool changed2 = noteFailedSynthSolution(reject2);

//     return changed1 || changed2;
//   };

//   Node lastSol = d_prevSolutions[d_prevSolutions.size() - 1];
//   Node lastApplied = applyToCallArgs(lastSol);
//   Node candApplied = applyToCallArgs(candidate);

//   if (!lastApplied.getType().isBoolean() || !candApplied.getType().isBoolean())
//   {
//     Trace("failed-debug")
//         << "Non-Boolean terms in implied-failed check:\n"
//         << "  lastApplied = " << lastApplied << " : " << lastApplied.getType() << "\n"
//         << "  candApplied = " << candApplied << " : " << candApplied.getType() << "\n";
//     if (!skipImpliedStore)
//     {
//       d_impliedFailedSolutions.push_back(candidate);
//     }
//     return false;
//   }

//   Node implication;
//   if (options().quantifiers.sygusBounds == options::SygusBounds::LB)
//   {
//     implication = nm->mkNode(Kind::IMPLIES, lastApplied, candApplied);
//   }
//   else if (options().quantifiers.sygusBounds == options::SygusBounds::UB)
//   {
//     implication = nm->mkNode(Kind::IMPLIES, candApplied, lastApplied);
//   }
//   else
//   {
//     Trace("failed-debug") << "Unknown sygus bound mode\n";
//     if (!skipImpliedStore)
//     {
//       d_impliedFailedSolutions.push_back(candidate);
//     }
//     return false;
//   }

//   Node guarded = implication;
//   if (!d_bodyAssump.isNull())
//   {
//     guarded = nm->mkNode(Kind::IMPLIES, d_bodyAssump, implication);
//   }

//   Node q = nm->mkNode(Kind::FORALL, d_boundVars, guarded);
//   q = nm->mkNode(Kind::FORALL, d_universe, q);
//   Node novelty = nm->mkNode(Kind::NOT, q);

//   std::unique_ptr<SolverEngine> strengthCheck;
//   initializeSygusSubsolver(strengthCheck, d_smtSolver.getAssertions());
//   strengthCheck->assertFormula(novelty);
//   Result r = strengthCheck->checkSat();

//   bool doCnfLb =
//       options().quantifiers.sygusGrammarForm == options::SygusGrammarForm::CNF
//       && options().quantifiers.sygusBounds == options::SygusBounds::LB;

//   size_t candSize = getTermSize(candidate);
//   bool allowExpensivePatternAdd = doCnfLb && candSize <= 7;

//   if (allowExpensivePatternAdd )
//   {
//     Trace("failed-debug") << "CHECKING to add to ors" << candidate << "\n";
//     for (const Node& x : d_impliedFailedSolutions)
//     {
//       if (getTermSize(x)<= 5){
//         continue;
//       }
//       if (x == candidate)
//       {
//         continue;
//       }
//       if (x == nm->mkConst(true) || x == nm->mkConst(false))
//       {
//         continue;
//       }

//       Node xApplied = applyToCallArgs(x);
//       if (!xApplied.getType().isBoolean())
//       {
//         Trace("failed-debug")
//             << "Skipping stored implied-failed solution with non-Boolean applied type: "
//             << xApplied << " : " << xApplied.getType() << "\n";
//         continue;
//       }

//       bool implied = false;

//       if (candApplied == xApplied)
//       {
//         Trace("failed-debug")
//             << "Candidate " << candApplied
//             << " syntactically matches stored failed term " << xApplied << "\n";
//         implied = true;
//       }
//       else
//       {
//         Result rx = checkClosedImplication(candApplied, xApplied);
//         if (rx.getStatus() == Result::UNSAT)
//         {
//           Trace("failed-debug")
//               << "Candidate " << candApplied
//               << " implies stored failed term " << xApplied << "\n";
//           implied = true;
//         }
//       }

//       if (implied && allowExpensivePatternAdd)
//       {
//         noteImpliedFailedPatterns(candidate, x);
//       }
//     }
//   } else 
//     Trace("failed-debug") << "TOO BIG" << candSize << "\n";

//   if (!skipImpliedStore)
//   {
//     if (std::find(d_impliedFailedSolutions.begin(),
//                   d_impliedFailedSolutions.end(),
//                   candidate) == d_impliedFailedSolutions.end())
//     {
//       d_impliedFailedSolutions.push_back(candidate);
//     }
//   }

//   if (r.getStatus() == Result::SAT)
//   {
//     // Trace("failed-debug") << "Candidate " << candApplied
//     //                       << " is NOT implied by " << lastApplied << "\n";

//     std::map<Node, Node> quickRejects;
//     quickRejects[id] = candidate;

//     if (options().quantifiers.sygusGrammarForm == options::SygusGrammarForm::CNF
//         && options().quantifiers.sygusBounds == options::SygusBounds::LB)
//     {
//       noteFailedSynthSolution(quickRejects);
//     }
//     else if (options().quantifiers.sygusGrammarForm == options::SygusGrammarForm::DNF
//              && options().quantifiers.sygusBounds == options::SygusBounds::UB)
//     {
//       noteFailedSynthSolution(quickRejects);
//     }

//     return true;
//   }

//   if (r.getStatus() == Result::UNSAT)
//   {
//     // Trace("failed-debug") << "Candidate " << candApplied
//     //                       << " is implied by " << lastApplied << "\n";
//     return false;
//   }

//   Trace("failed-debug") << "Implied-failed check returned unknown\n";
//   return false;
// }
}

void SygusSolver::debugPrintNewFailedSynthSolutions()
{
  //consumeNewFailedSynthSolutions();
  // std::map<Node, std::vector<std::map<Node, Node>>> failedSolMap;
  // if (!getFailedSynthSolutions(failedSolMap))
  // {
  //   return;
  // }

  // size_t curIndex = 0;
  // for (const auto& cs : failedSolMap)
  // {
  //   const std::vector<std::map<Node, Node>>& failed = cs.second;
  //   for (const auto& sol : failed)
  //   {
  //     if (curIndex >= d_numPrintedFailedSols)
  //     {
  //       Trace("failed-debug") << "[SyGuS] New failed solution:\n";
  //       for (const auto& sv : sol)
  //       {
  //         Trace("failed-debug") << "  " << sv.first << " -> "
  //                            << sv.second << "\n";
  //       }
  //     }
  //     curIndex++;
  //   }
  // }
  // d_numPrintedFailedSols = curIndex;
}

Node SygusSolver::simplifyOrClauseByImplication(Node clause)
{
  NodeManager* nm = nodeManager();

  auto mkNot = [&](Node n) -> Node {
    Node a = rewrite(n);
  if (!a.getType().isBoolean())
  {
    Trace("failed-debug")
        << "[TYPE BUG] mkNot got non-Bool: "
        << a << " : " << a.getType() << "\n";
    return Node::null();
  }
    return rewrite(nm->mkNode(Kind::NOT, rewrite(n)));
  };

  auto isNegOf = [&](Node a, Node b) -> bool {
    a = rewrite(a);
    b = rewrite(b);

    if (a.getKind() == Kind::NOT && rewrite(a[0]) == b)
    {
      return true;
    }
    if (b.getKind() == Kind::NOT && rewrite(b[0]) == a)
    {
      return true;
    }
    return false;
  };

  auto rewriteFixpoint = [&](Node n) -> Node {
    Node old;
    Node cur = rewrite(n);
    do
    {
      old = cur;
      cur = rewrite(cur);
    } while (cur != old);
    return cur;
  };

  clause = rewriteFixpoint(clause);

  std::vector<Node> lits;
  if (clause.getKind() == Kind::OR)
  {
    for (const Node& c : clause)
    {
      Node rc = rewriteFixpoint(c);

      // Flatten nested ORs just in case rewrite did not.
      if (rc.getKind() == Kind::OR)
      {
        for (const Node& cc : rc)
        {
          lits.push_back(rewriteFixpoint(cc));
        }
      }
      else
      {
        lits.push_back(rc);
      }
    }
  }
  else
  {
    lits.push_back(clause);
  }

  std::vector<Node> unique;
  for (const Node& lRaw : lits)
  {
    Node l = rewriteFixpoint(lRaw);

    // OR with true is true.
    if (l == nm->mkConst(true))
    {
      Trace("failed-debug")
          << "[CUBE-UB] OR clause simplified to true due to literal true:\n"
          << "  before = " << clause << "\n";
      return nm->mkConst(true);
    }

    // Drop false literals.
    if (l == nm->mkConst(false))
    {
      Trace("failed-debug")
          << "[CUBE-UB] dropping false literal from OR clause:\n"
          << "  literal = " << l << "\n"
          << "  clause  = " << clause << "\n";
      continue;
    }

    // l ∨ ¬l = true.
    for (const Node& u : unique)
    {
      if (isNegOf(l, u))
      {
        Trace("failed-debug")
            << "[CUBE-UB] OR clause simplified to true due to complementary literals:\n"
            << "  literal 1 = " << l << "\n"
            << "  literal 2 = " << u << "\n"
            << "  clause    = " << clause << "\n";
        return nm->mkConst(true);
      }
    }

    if (std::find(unique.begin(), unique.end(), l) == unique.end())
    {
      unique.push_back(l);
    }
  }

  auto stripNot = [&](Node n, bool& neg) -> Node {
  n = rewrite(n);
  neg = false;
  if (n.getKind() == Kind::NOT)
  {
    neg = true;
    return rewrite(n[0]);
  }
  return n;
};

// Theory-tautology:
//   ¬a ∨ b is true if a => b.
//   a ∨ ¬b is true if b => a.
for (size_t i = 0; i < unique.size(); ++i)
{
  for (size_t j = i + 1; j < unique.size(); ++j)
  {
    bool ni = false;
    bool nj = false;
    Node bi = stripNot(unique[i], ni);
    Node bj = stripNot(unique[j], nj);

    if (ni != nj)
    {
      Node negBase = ni ? bi : bj;
      Node posBase = ni ? bj : bi;

      if (cubeTermImplies(negBase, posBase))
      {
        Trace("failed-debug")
            << "[CUBE-UB] OR clause simplified to true by theory implication:\n"
            << "  clause = " << clause << "\n"
            << "  because " << negBase << " => " << posBase << "\n"
            << "  literals: " << unique[i] << ", " << unique[j] << "\n";
        return nm->mkConst(true);
      }
    }
  }
}

  bool changed = true;
  while (changed)
  {
    changed = false;

    // Re-check syntactic complements after each erase.
    for (size_t i = 0; i < unique.size(); ++i)
    {
      for (size_t j = i + 1; j < unique.size(); ++j)
      {
        if (isNegOf(unique[i], unique[j]))
        {
          Trace("failed-debug")
              << "[CUBE-UB] OR clause simplified to true after cleanup:\n"
              << "  literal 1 = " << unique[i] << "\n"
              << "  literal 2 = " << unique[j] << "\n";
          return nm->mkConst(true);
        }
      }
    }

    for (size_t i = 0; i < unique.size(); ++i)
    {
      for (size_t j = 0; j < unique.size(); ++j)
      {
        if (i == j) continue;

        // In OR: if li => lj, then li ∨ lj == lj.
        // Drop the stronger literal li.
        if (cubeTermImplies(unique[i], unique[j]))
        {
          Trace("failed-debug")
              << "[CUBE-UB] simplifying OR clause by implication:\n"
              << "  clause = " << clause << "\n"
              << "  drop   = " << unique[i] << "\n"
              << "  keep   = " << unique[j] << "\n"
              << "  because drop => keep\n";

          unique.erase(unique.begin() + i);
          changed = true;
          goto restart_or_simplify;
        }
      }
    }

  restart_or_simplify:
    continue;
  }

  Node ret;
  if (unique.empty())
  {
    ret = nm->mkConst(false);
  }
  else if (unique.size() == 1)
  {
    ret = unique[0];
  }
  else
  {
    ret = rewriteFixpoint(nm->mkNode(Kind::OR, unique));
  }

  Trace("failed-debug")
      << "[CUBE-UB] simplified OR clause:\n"
      << "  before = " << clause << "\n"
      << "  after  = " << ret << "\n";

  return ret;
}

Node SygusSolver::simplifyAndCnfByImplication(Node body)
{
  NodeManager* nm = nodeManager();

  auto rewriteFixpoint = [&](Node n) -> Node {
    Node old;
    Node cur = rewrite(n);
    do
    {
      old = cur;
      cur = rewrite(cur);
    } while (cur != old);
    return cur;
  };

  body = rewriteFixpoint(body);

  std::vector<Node> clauses;
  if (body.getKind() == Kind::AND)
  {
    for (const Node& c : body)
    {
      Node rc = rewriteFixpoint(c);

      if (rc.getKind() == Kind::AND)
      {
        for (const Node& cc : rc)
        {
          clauses.push_back(rewriteFixpoint(cc));
        }
      }
      else
      {
        clauses.push_back(rc);
      }
    }
  }
  else
  {
    clauses.push_back(body);
  }

  std::vector<Node> unique;
  for (Node c : clauses)
  {
    c = simplifyOrClauseByImplication(c);
    c = rewriteFixpoint(c);

    // false conjunct makes whole CNF false.
    if (c == nm->mkConst(false))
    {
      Trace("failed-debug")
          << "[CUBE-UB] CNF simplified to false due to false clause:\n"
          << "  body = " << body << "\n";
      return nm->mkConst(false);
    }

    // true clauses are useless in AND.
    if (c == nm->mkConst(true))
    {
      Trace("failed-debug")
          << "[CUBE-UB] dropping true clause from CNF:\n"
          << "  clause = " << c << "\n";
      continue;
    }

    if (std::find(unique.begin(), unique.end(), c) == unique.end())
    {
      unique.push_back(c);
    }
  }

  bool changed = true;
  while (changed)
  {
    changed = false;

    for (size_t i = 0; i < unique.size(); ++i)
    {
      for (size_t j = 0; j < unique.size(); ++j)
      {
        if (i == j) continue;

        // In CNF: if ci => cj, then ci ∧ cj == ci.
        // So drop the weaker/redundant clause cj.
        if (cubeTermImplies(unique[i], unique[j]))
        {
          Trace("failed-debug")
              << "[CUBE-UB] dropping redundant CNF clause:\n"
              << "  keep = " << unique[i] << "\n"
              << "  drop = " << unique[j] << "\n"
              << "  because keep => drop\n";

          unique.erase(unique.begin() + j);
          changed = true;
          goto restart_cnf_subsumption;
        }
      }
    }

  restart_cnf_subsumption:
    continue;
  }

  Node ret;
  if (unique.empty())
  {
    ret = nm->mkConst(true);
  }
  else if (unique.size() == 1)
  {
    ret = unique[0];
  }
  else
  {
    ret = rewriteFixpoint(nm->mkNode(Kind::AND, unique));
  }

  Trace("failed-debug")
      << "[CUBE-UB] simplified CNF:\n"
      << "  before = " << body << "\n"
      << "  after  = " << ret << "\n";

  return ret;
}


bool SygusSolver::checkSynthUpperBoundByCubes(SynthResult& sr)
{
  NodeManager* nm = nodeManager();

  Trace("failed-debug") << "[CUBE-UB] ENTER checkSynthUpperBoundByCubes\n";

  if (d_sygusFunSymbols.size() != 1)
  {
    Trace("failed-debug")
        << "[CUBE-UB] only handling exactly one synth fun, found "
        << d_sygusFunSymbols.size() << "\n";
    return false;
  }

  Node fn = d_sygusFunSymbols[0];

  if (!extractCallArgsForSynthFun(fn))
  {
    Trace("failed-debug")
        << "[CUBE-UB] could not extract call args for " << fn << "\n";
    return false;
  }

  Node goal = extractAntecedentForSynthFun(fn);
  if (goal.isNull())
  {
    Trace("failed-debug")
        << "[CUBE-UB] could not extract goal for " << fn << "\n";
    return false;
  }
  goal = rewrite(goal);

  std::vector<Node> atoms;
  if (!collectCubeAtoms(fn, atoms))
  {
    Trace("failed-debug") << "[CUBE-UB] failed to collect atoms\n";
    return false;
  }

  Node body = solveUpperBoundByCubes(fn, goal, atoms);
  if (body.isNull())
  {
    Trace("failed-debug") << "[CUBE-UB] failed to synthesize UB body\n";
    return false;
  }

  Node sol = body;
  Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(fn);
  if (!formals.isNull())
  {
    std::vector<Node> vars(formals.begin(), formals.end());

    if (!d_callArgs.empty() && vars.size() == d_callArgs.size())
    {
      body = body.substitute(
          d_callArgs.begin(), d_callArgs.end(), vars.begin(), vars.end());
      body = rewrite(body);
    }

    Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, vars);
    sol = nm->mkNode(Kind::LAMBDA, bvl, body);
  }

  sol = rewrite(sol);

  Trace("failed-debug")
      << "[CUBE-UB] final synthesized solution:\n"
      << "  " << fn << " -> " << sol << "\n";

  std::map<Node, Node> solMap;
  solMap[fn] = sol;

  d_prevSolutions.push_back(sol);

  if (options().smt.checkSynthSol)
  {
    Trace("failed-debug")
        << "[CUBE-UB] validating cube solution with checkSynthSolution\n";
    Assertions& as = d_smtSolver.getAssertions();
    checkSynthSolution(as, solMap);
  }

  sr = SynthResult(SynthResult::SOLUTION);
  return true;
}

SynthResult SygusSolver::checkSynth(bool isNext)
{
  Trace("smt-help") << "SygusSolver::checkSynth" << std::endl;

    if (std::getenv("CVC5_SYGUS_CUBE_SOLVE") != nullptr)
  {
    SynthResult cubeSr;
    if (checkSynthByCubes(cubeSr))
    {
      Trace("failed-debug") << "[CUBE] checkSynth solved by cube solver\n";
      return cubeSr;
    }
    Trace("failed-debug") << "[CUBE] cube solver did not apply; falling back\n";
  }

  if (std::getenv("CVC5_SYGUS_CUBE_SOLVE_UB") != nullptr)
{
  SynthResult cubeSr;
  if (checkSynthUpperBoundByCubes(cubeSr))
  {
    Trace("failed-debug") << "[CUBE-UB] checkSynth solved by UB cube solver\n";
    return cubeSr;
  }
  Trace("failed-debug") << "[CUBE-UB] UB cube solver did not apply; falling back\n";
}
  // if applicable, check if the subsolver is the correct one
  if (!isNext  )
  {
    // if we are not using check-synth-next, we always reconstruct the solver.
    d_sygusConjectureStale = true;
  }

  QuantifiersEngine* qe = d_smtSolver.getQuantifiersEngine();
  if (qe != nullptr)
  {
    qe->setSygusSolver(this);
  }
  if (usingSygusSubsolver() && d_subsolver ) {
    d_subsolver->setSygusSolver(this);
  }


//   if (isNext)
// {
//     //std::cout  << "[SyGuS] check-synth-next called" << std::endl;
//     //std::cout  << "[SyGuS] Previous solutions:" << std::endl;
//     // for (size_t i = 0; i < d_prevSolutions.size(); i++)
//     // {
//     //     std::cout  << i << ": " << d_prevSolutions[i] << std::endl;
//     // }
// }
  if (usingSygusSubsolver() && d_subsolverCd.get() != d_subsolver.get())
  {
    // this can occur if we backtrack to a place where we were using a different
    // subsolver than the current one. In this case, we should reconstruct
    // the subsolver.
    d_sygusConjectureStale = true;
  }
  if (d_sygusConjectureStale)
  {
    refreshBlockingGrammarTypes();
    NodeManager* nm = nodeManager();
    // build synthesis conjecture from asserted constraints and declared
    // variables/functions
    Trace("smt-help") << "CONJECTURE STALE\n";
    Node body = nm->mkAnd(listToVector(d_sygusConstraints));
    // note that if there are no constraints, then assumptions are irrelevant
    if (!d_sygusConstraints.empty() && !d_sygusAssumps.empty())
    {
      
      Node bodyAssump = nm->mkAnd(listToVector(d_sygusAssumps));
      d_bodyAssump = bodyAssump;
      for (const Node& fn : d_sygusFunSymbols)
      {
        Node goal = extractGoalForSynthFun(fn);

        if (!goal.isNull() && extractCallArgsForSynthFun(fn))
        {
          computeTerminalImplications(fn);
          addGoalContradictingTerminalBlocks(fn, goal);
          // addGoalImpliedTerminalPatterns(fn, goal);
        }
        else
        {
          Trace("failed-debug")
              << "[SyGuS] Could not run bad-terminal pruning:\n"
              << "  fn   = " << fn << "\n"
              << "  goal = " << goal << "\n";
        }
      }

      body = nm->mkNode(Kind::IMPLIES, bodyAssump, body);
     if (d_prevSolutions.size()!=0)
      {
        Node f = d_sygusFunSymbols[0];


Node globalF = d_sygusFunSymbols[0];


// Use the bound copy of f if mkSygusConjecture wrapped it in a forall
Node fSym = globalF;
Node searchRoot = rewrite(d_conj);
if (searchRoot.getKind() == Kind::FORALL)
{

  for (const Node& v : searchRoot[0])
  {

    if (v.getType() == globalF.getType()) { fSym = v; }
  }
}


// DFS search that correctly handles APPLY_UF (via getOperator) and HO_APPLY (curried)
std::vector<Node> callArgs;
{
  std::vector<Node> st{searchRoot};
  while (!st.empty() && callArgs.empty())
  {
    Node cur = st.back(); st.pop_back();

    if (cur.getKind() == Kind::APPLY_UF)
    {
      Node op = cur.getOperator();  // <-- THIS is the function symbol
      if (op == fSym)
      {
        for (size_t i = 0; i < cur.getNumChildren(); ++i)
        {
          callArgs.push_back(cur[i]);
        }
        break; // stop as soon as we find it
      }
    }
    else if (cur.getKind() == Kind::HO_APPLY)
    {
      // Flatten HO_APPLY: (@ (@ f a) b) -> head=f, args=[a,b]
      std::vector<Node> collected;
      Node head = cur;
      while (head.getKind() == Kind::HO_APPLY)
      {
        // children: [0]=function, [1]=arg
        collected.insert(collected.begin(), head[1]);
        head = head[0];
      }


      // head can be the bound f directly, or an APPLY_UF whose operator is f
      if (head == fSym)
      {
        callArgs = std::move(collected);
        for (size_t i = 0; i < callArgs.size(); ++i)
        break;
      }
      else if (head.getKind() == Kind::APPLY_UF && head.getOperator() == fSym)
      {
        // args = head’s children (the direct args) followed by collected (curried) args at the end
        for (size_t i = 0; i < head.getNumChildren(); ++i)
          callArgs.push_back(head[i]);
        callArgs.insert(callArgs.end(), collected.begin(), collected.end());
        for (size_t i = 0; i < callArgs.size(); ++i)
        break;
      }
    }

    // keep searching
    for (const Node& c : cur) st.push_back(c);
  }
}



  if (callArgs.empty())
  {
    Trace("smt-debug") << "[SyGuS] WARNING: did not find pred_f application; skipping.\n";
  }
  else
  { 
    Trace("smt-debug") << "The call args are" << callArgs << "\n";
    d_callArgs = callArgs;
    

    // ---------------------------------------------
    // 2) Build pred_f(callArgs...)
    // ---------------------------------------------
    std::vector<Node> pfChildren;
    pfChildren.push_back(f);
    pfChildren.insert(pfChildren.end(), callArgs.begin(), callArgs.end());
    Node predCall = nm->mkNode(Kind::APPLY_UF, pfChildren);
    predCall = rewrite(predCall); // normalize shape

    // ---------------------------------------------
    // 3) Apply LAST solution to SAME args and β-reduce
    //    This removes the lambda: rewrite does beta-reduction.
    // ---------------------------------------------
    Node lastSol = d_prevSolutions[d_prevSolutions.size()-1]; // (lambda (...) body)

    std::vector<Node> solChildren;
    solChildren.push_back(lastSol);
    solChildren.insert(solChildren.end(), callArgs.begin(), callArgs.end());
    Node prevCall = nm->mkNode(Kind::APPLY_UF, solChildren);
    prevCall = rewrite(prevCall); // β-reduce (lambda ...) application

    // ---------------------------------------------
    // 4) Build implication: prevCall ⇒ predCall, guard by assumptions
    // ---------------------------------------------
  //   if (options().quantifiers.sygusFilterSolMode
  //     == options::SygusFilterSolMode::STRONG)
  //  {
  
  //   Node imp = nm->mkNode(Kind::IMPLIES, prevCall, predCall);
  //   Node guardedImp = nm->mkNode(Kind::IMPLIES, bodyAssump, imp);
  //   body = nm->mkNode(Kind::AND, body, guardedImp);

  //   Trace("smt-debug") << "[SyGuS] Using args:";
  //   for (auto& a : callArgs) Trace("smt") << " " << a;
  //   Trace("smt-debug") << "\n[SyGuS] prevCall(after beta): " << prevCall
  //                << "\n[SyGuS] predCall: " << predCall
  //                << "\n[SyGuS] Inserted: " << guardedImp << "\n";
  
  // }
  // else if (options().quantifiers.sygusFilterSolMode
  //          == options::SygusFilterSolMode::WEAK)
  // {
  //   Node imp = nm->mkNode(Kind::IMPLIES, predCall, prevCall);
  //   Node guardedImp = nm->mkNode(Kind::IMPLIES, bodyAssump, imp);
  //   body = nm->mkNode(Kind::AND, body, guardedImp);

  //   Trace("smt-debug") << "[SyGuS] Using args:";
  //   for (auto& a : callArgs) Trace("smt") << " " << a;
  //   Trace("smt-debug") << "\n[SyGuS] prevCall(after beta): " << prevCall
  //                << "\n[SyGuS] predCall: " << predCall
  //                << "\n[SyGuS] Inserted: " << guardedImp << "\n";
  //} else {
  body = nm->mkNode(Kind::IMPLIES, bodyAssump, body);
  //}
  
  
  
  }


} // STOP HERE
    }
    body = body.notNode();
    Trace("smt-debug") << "...constructed sygus constraint " << body
                       << std::endl;
    if (!d_sygusVars.empty())
    {
      Node boundVars =
          nm->mkNode(Kind::BOUND_VAR_LIST, listToVector(d_sygusVars));
      body = nm->mkNode(Kind::EXISTS, boundVars, body);
      Trace("smt-debug") << "...constructed exists " << body << std::endl;
    }
    bool inferTrivial = true;
    // cannot omit unused functions if in incremental or sygus-stream
    if (options().quantifiers.sygusStream || options().base.incrementalSolving)
    {
      inferTrivial = false;
    }
    // Mark functions that do not occur in the conjecture as trivial,
    // and do not solve for them.
    std::vector<Node> ntrivSynthFuns;
    if (inferTrivial)
    {
      // must expand definitions first
      // We consider free variables in the rewritten form of the *body* of
      // the existential, not the rewritten form of the existential itself,
      // which could permit eliminating variables that are equal to terms
      // involving functions to synthesize.
      Node ppBody = body.getKind()==Kind::EXISTS ? body[1] : body;
      ppBody = d_smtSolver.getPreprocessor()->applySubstitutions(ppBody);
      ppBody = rewrite(ppBody);
      std::unordered_set<Node> vs;
      expr::getVariables(ppBody, vs);
      for (size_t i = 0; i < 2; i++)
      {
        d_trivialFuns.clear();
        for (const Node& f : d_sygusFunSymbols)
        {
          if (vs.find(f) != vs.end())
          {
            ntrivSynthFuns.push_back(f);
          }
          else
          {
            Trace("smt-debug") << "...trivial function: " << f << std::endl;
            d_trivialFuns.push_back(f);
          }
        }
        // we could have dependencies from the grammars of
        // functions-to-synthesize to trivial functions, account for this as
        // well
        if (i == 0 && !d_trivialFuns.empty())
        {
          size_t prevSize = vs.size();
          for (const Node& f : ntrivSynthFuns)
          {
            TypeNode tnp = quantifiers::SygusUtils::getSygusType(f);
            if (tnp.isNull())
            {
              continue;
            }
            theory::datatypes::utils::getFreeVariablesSygusType(tnp, vs);
          }
          if (vs.size() == prevSize)
          {
            // no new symbols found
            break;
          }
        }
        else
        {
          break;
        }
      }
    }
    else
    {
      ntrivSynthFuns = listToVector(d_sygusFunSymbols);
    }
    if (!ntrivSynthFuns.empty())
    {
      body = quantifiers::SygusUtils::mkSygusConjecture(
          nodeManager(), ntrivSynthFuns, body);
    }
    Trace("smt-debug-final") << "...constructed forall " << body << std::endl;

    Trace("smt") << "Check synthesis conjecture: " << body << std::endl;

    d_sygusConjectureStale = false;

    d_conj = body;

    // if we are using a subsolver, initialize it now
    if (usingSygusSubsolver())
    {
      // we generate a new solver engine to do the SyGuS query
      Assertions& as = d_smtSolver.getAssertions();
      initializeSygusSubsolver(d_subsolver, as);

      // store the pointer (context-dependent)
      d_subsolverCd = d_subsolver.get();

      // also assert the internal SyGuS conjecture
      d_subsolver->assertFormula(d_conj);
    }
  }
  else
  {
    Assert(d_subsolver != nullptr);
  }
  Result r;
  // ------------------------------------------------------------
// Ensure d_callArgs is available even if conjecture is NOT stale.
// This handles: (!d_sygusConjectureStale && !d_prevSolutions.empty() && d_callArgs.empty())
// ------------------------------------------------------------
if (!d_prevSolutions.empty() && d_callArgs.empty() && !d_sygusFunSymbols.empty())
{
  Node f = d_sygusFunSymbols[0];
  Node globalF = f;

  if (d_conj.isNull())
  {
    Trace("smt-debug") << "[SyGuS] WARNING: d_conj is null; cannot extract call args in non-stale path.\n";
  }
  else
  {
    Node searchRoot = rewrite(d_conj);

    // Use the bound copy of f if mkSygusConjecture wrapped it in a forall
    Node fSym = globalF;
    if (searchRoot.getKind() == Kind::FORALL)
    {
      for (const Node& v : searchRoot[0])
      {
        if (v.getType() == globalF.getType())
        {
          fSym = v;
          break;
        }
      }
    }

    std::vector<Node> callArgs;
    {
      std::vector<Node> st{searchRoot};
      while (!st.empty() && callArgs.empty())
      {
        Node cur = st.back();
        st.pop_back();

        if (cur.getKind() == Kind::APPLY_UF)
        {
          if (cur.getOperator() == fSym)
          {
            for (const Node& c : cur) callArgs.push_back(c);
            break;
          }
        }
        else if (cur.getKind() == Kind::HO_APPLY)
        {
          std::vector<Node> collected;
          Node head = cur;
          while (head.getKind() == Kind::HO_APPLY)
          {
            collected.insert(collected.begin(), head[1]);
            head = head[0];
          }

          if (head == fSym)
          {
            callArgs = std::move(collected);
            break;
          }
          else if (head.getKind() == Kind::APPLY_UF && head.getOperator() == fSym)
          {
            for (const Node& c : head) callArgs.push_back(c);
            callArgs.insert(callArgs.end(), collected.begin(), collected.end());
            break;
          }
        }

        for (const Node& c : cur) st.push_back(c);
      }
    }

    if (callArgs.empty())
    {
      Trace("smt-debug") << "[SyGuS] WARNING: could not extract call args in non-stale path.\n";
    }
    else
    {
      d_callArgs = callArgs;
      Trace("smt-debug") << "[SyGuS] Extracted call args in non-stale path: " << d_callArgs << "\n";
    }
  }
}





  if (usingSygusSubsolver())
  {
    Trace("smt-sygus") << "SygusSolver: check sat with subsolver..." << std::endl;
    r = d_subsolver->checkSat();
  }
  else
  {
    Trace("smt-sygus") << "SygusSolver: check sat with main solver..." << std::endl;
    std::vector<Node> query;
    query.push_back(d_conj);
    // use a single call driver
    SmtDriverSingleCall sdsc(d_env, d_smtSolver);
    r = sdsc.checkSat(query);
  }
  Trace("smt-sygus") << "...got " << r << std::endl;
  debugPrintNewFailedSynthSolutions();


  // The result returned by the above call is typically "unknown", which may
  // or may not correspond to a state in which we solved the conjecture
  // successfully. Instead we call getSynthSolutions below. If this returns
  // true, then we were successful. In this case, we set the synthesis result to
  // "solution".
  //
  // This behavior is done for 2 reasons:
  // (1) if we do not negate the synthesis conjecture, the subsolver in some
  // cases cannot answer "sat", e.g. in the presence of recursive function
  // definitions. Instead the SyGuS language standard itself indicates that
  // a correct solution for a conjecture is one where the synthesis conjecture
  // is *T-valid* (in the presence of defined recursive functions). In other
  // words, a SyGuS query asks to prove that the conjecture is valid when
  // witnessed by the given solution.
  // (2) we do not want the solver to explicitly answer "unsat" by giving an
  // unsatisfiable set of formulas to the underlying PropEngine, or otherwise
  // we will not be able to ask for further solutions. This is critical for
  // incremental solving where multiple solutions are returned for the same
  // set of constraints. Thus, the internal SyGuS solver will mark unknown
  // with IncompleteId::QUANTIFIERS_SYGUS_SOLVED. Furthermore, this id may be
  // overwritten by other means of incompleteness, so we cannot rely on this
  // identifier being the final reason for unknown.
  //
  // Thus, we use getSynthSolutions as means of knowing the conjecture was
  // solved.
  // now we need to do the there exists check. 

SynthResult sr;
std::map<Node, Node> sol_map;

bool foundNovel = false;
// -----------------------------
// Loop until we find a NEW solution
// -----------------------------
while (true)
{
    sol_map.clear();

    // Try to get a solution
    debugPrintNewFailedSynthSolutions();
    if (!getSynthSolutions(sol_map))
    {
        // No candidate solution found by getSynthSolutions
        if (r.getStatus() == Result::UNSAT)
        {
            sr = SynthResult(SynthResult::NO_SOLUTION);
        }
        else
        {
            sr = SynthResult(SynthResult::UNKNOWN, UnknownExplanation::UNKNOWN_REASON);
        }
        return sr;
    }

    // Extract the *new* candidate solution
    Node newSol = sol_map.begin()->second;

    // First solution EVER -> automatically novel
    if (d_prevSolutions.empty())
    {
        d_prevSolutions.push_back(newSol);
        foundNovel = true;
        //d_boundVars = boundVars;
        //d_universe = universe;
        break;
    }
    
    // If we can't find call args, treat as novel (no way to compare)
    if (d_callArgs.empty())
    {
        d_prevSolutions.push_back(newSol);
        foundNovel = true;
        std::cout << "something went wrong\n";
        break;
    }

    NodeManager* nm = nodeManager();

    // -------------------------------------------
    // Apply NEW solution to args: newSol(args...)
    // -------------------------------------------
    std::vector<Node> newChildren;
    newChildren.push_back(newSol);
    newChildren.insert(newChildren.end(), d_callArgs.begin(), d_callArgs.end());
    Node newApplied = nm->mkNode(Kind::APPLY_UF, newChildren);
    newApplied = rewrite(newApplied);

    // -------------------------------------------
    // Apply OLD (previous) solution: prevSol(args...)
    // -------------------------------------------
    
    std::vector<Node> oldSols; 
    Node prevSol;
    for (int i = 0; i< d_prevSolutions.size(); i++ ) {
        prevSol = d_prevSolutions[i]; 
        std::vector<Node> oldChildren;
        oldChildren.push_back(prevSol);
        oldChildren.insert(oldChildren.end(), d_callArgs.begin(), d_callArgs.end());
        Node oldApplied = nm->mkNode(Kind::APPLY_UF, oldChildren);
        oldApplied = rewrite(oldApplied);
        oldSols.push_back(oldApplied);
    }

    // -------------------------------------------
    // Build novelty check:
    //   bodyAssump ∧ newApplied ∧ ¬oldApplied
    // -------------------------------------------
    Node universe = nm->mkNode(Kind::BOUND_VAR_LIST, d_sygusVars[0]);

    // boundVars = all variables except the first
    std::vector<Node> rest(d_sygusVars.begin() + 1, d_sygusVars.end());
    Node boundVars = nm->mkNode(Kind::BOUND_VAR_LIST, rest);
    //std::cout << "SYGUS VARS" << boundVars << "\n";
    if (d_prevSolutions.size()==1)
    {
        // d_prevSolutions.push_back(newSol);
        // foundNovel = true;
        d_boundVars = boundVars;
        d_universe = universe;
        computeTerminalImplications(sol_map.begin()->first);
    }


    Node novelty = nm->mkConst(true);
    if (options().quantifiers.sygusBounds
      == options::SygusBounds::LB)
   {
    Node imp = nm->mkNode(Kind::IMPLIES, 
    oldSols[oldSols.size()-1],
     newApplied);
    Node conj = nm->mkNode(Kind::IMPLIES,
    d_bodyAssump, 
    imp);
    Node forall = nm->mkNode(Kind::FORALL, 
    boundVars, conj);
    forall = nm->mkNode(Kind::FORALL, 
    universe, forall);
    novelty = nm->mkNode(Kind::NOT, forall);
   }    else if (options().quantifiers.sygusBounds
           == options::SygusBounds::UB) {
    Node imp = nm->mkNode(Kind::IMPLIES, 
     newApplied,
     oldSols[oldSols.size()-1]);
    Node conj = nm->mkNode(Kind::IMPLIES,
    d_bodyAssump, 
    imp);
    Node forall = nm->mkNode(Kind::FORALL, 
    boundVars, conj);
    forall = nm->mkNode(Kind::FORALL, 
    universe, forall);
    novelty = nm->mkNode(Kind::NOT, forall);
   
    }
std::unique_ptr<SolverEngine> StrengthCheck;
initializeSygusSubsolver(StrengthCheck, d_smtSolver.getAssertions());
StrengthCheck->assertFormula(novelty);
Result nr = StrengthCheck->checkSat();
    if (nr.getStatus() == Result::UNSAT)
    {
        // ✅ better than previous bound but we still need to check equivalent
        Trace("novelty") << "we got potential better" << newApplied << "\n" ;
        Node newSolBody = newSol;
        if (newSolBody.getKind() == Kind::LAMBDA)
        {
          newSolBody = newSolBody[1];
        }
        newSolBody = rewrite(newSolBody);
        addImpliedPatternRules(sol_map.begin()->first, newSol);


        
        
   
    // }
    // std::unique_ptr<SolverEngine> EqualityCheck;
    // initializeSygusSubsolver(EqualityCheck, d_smtSolver.getAssertions());
    // EqualityCheck->assertFormula(equality);
    // Result nrr = EqualityCheck->checkSat();
    // std::map<Node, Node> QuickRejects;
    // QuickRejects[sol_map.begin()->first] = newSol;
    // // if (nrr.getStatus() == Resulnote t::SAT) {
    // //   Trace("novelty") << "we got confirmed better" << newApplied << "\n" ;

       d_prevSolutions.push_back(newSol);
    //   foundNovel = true;
    //    if (options().quantifiers.sygusGrammarForm
    //         == options::SygusGrammarForm::CNF &&  options().quantifiers.sygusBounds
    //         == options::SygusBounds::LB)
    //     {
    //           noteFailedSynthSolution(QuickRejects);
    //     }
    //     if (options().quantifiers.sygusGrammarForm
    //         == options::SygusGrammarForm::DNF &&  options().quantifiers.sygusBounds
    //         == options::SygusBounds::UB)
    //     {
    //            noteFailedSynthSolution(QuickRejects);
    //     }
    // QuickRejects[sol_map.begin()->first] = d_prevSolutions[d_prevSolutions.size()-2];
    // if (options().quantifiers.sygusGrammarForm
    //         == options::SygusGrammarForm::CNF &&  options().quantifiers.sygusBounds
    //         == options::SygusBounds::LB)
    //     {
    //           noteFailedSynthSolution(QuickRejects);
    //     }
    //     if (options().quantifiers.sygusGrammarForm
    //         == options::SygusGrammarForm::DNF &&  options().quantifiers.sygusBounds
    //         == options::SygusBounds::UB)
    //     {
    //            noteFailedSynthSolution(QuickRejects);
    //     }
      


   break;
    

    //}
    // else if (nrr.getStatus() == Result::UNSAT) {
    //    if (options().quantifiers.sygusGrammarForm
    //         == options::SygusGrammarForm::CNF &&  options().quantifiers.sygusBounds
    //         == options::SygusBounds::LB)
    //     {
    //           noteFailedSynthSolution(QuickRejects);
    //     }
    //     if (options().quantifiers.sygusGrammarForm
    //         == options::SygusGrammarForm::DNF &&  options().quantifiers.sygusBounds
    //         == options::SygusBounds::UB)
    //     {
    //           noteFailedSynthSolution(QuickRejects);
    //     }
    //   r = d_subsolver->checkSat();
    //   continue;

    // } else {
    //    AlwaysAssert(false) << "we got unknown on second novelty check this is bad!";

    }
    else if (nr.getStatus() == Result::SAT)
    {
        // ❌ strictly worse than previous bound 
        Trace("novelty") << newApplied << "is strictly worse\n";
        std::map<Node, Node> QuickRejects;
        QuickRejects[sol_map.begin()->first] = newSol;

        if (options().quantifiers.sygusGrammarForm
            == options::SygusGrammarForm::CNF &&  options().quantifiers.sygusBounds
            == options::SygusBounds::UB)
        {
              noteFailedSynthSolution(QuickRejects);
        }
       addImpliedPatternRules(sol_map.begin()->first, newSol);
        // if (options().quantifiers.sygusGrammarForm
        //     == options::SygusGrammarForm::DNF &&  options().quantifiers.sygusBounds
        //     == options::SygusBounds::UB)
        // {
        //        noteFailedSynthSolution(QuickRejects);
        // }
        r = d_subsolver->checkSat();
        continue; // loop again, getSynthSolutions() will get the new candidate
    }
    else {
      AlwaysAssert(false) << "we got unknown on novelty check this is bad!";
    }
}

// --------------------------------------------------
// At this point foundNovel == true and the solution is stored
// --------------------------------------------------
sr = SynthResult(SynthResult::SOLUTION);

// Optional: run correctness check
if (options().smt.checkSynthSol)
{
    Assertions& as = d_smtSolver.getAssertions();
    checkSynthSolution(as, sol_map);
}

return sr;

}

bool SygusSolver::getSynthSolutions(std::map<Node, Node>& solMap)
{
  bool ret = false;
  Trace("smt") << "SygusSolver::getSynthSolutions" << std::endl;
  if (usingSygusSubsolver())
  {
    // use the call to get the synth solutions from the subsolver
    if (d_subsolver)
    {
      ret = d_subsolver->getSubsolverSynthSolutions(solMap);
    }
  }
  else
  {
    ret = getSubsolverSynthSolutions(solMap);
  }
  if (ret)
  {
    // also get solutions for trivial functions to synthesize
    for (const Node& f : d_trivialFuns)
    {
      Node sf = quantifiers::SygusUtils::mkSygusTermFor(f);
      Trace("smt-debug") << "Got " << sf << " for trivial function " << f
                        << std::endl;
      Assert(f.getType() == sf.getType());
      solMap[f] = sf;
    }
  }
  return ret;
}

bool SygusSolver::getSubsolverSynthSolutions(std::map<Node, Node>& solMap)
{
  Trace("smt") << "SygusSolver::getSubsolverSynthSolutions" << std::endl;
  std::map<Node, std::map<Node, Node>> solMapn;
  // fail if the theory engine does not have synthesis solutions
  QuantifiersEngine* qe = d_smtSolver.getQuantifiersEngine();
  if (qe == nullptr || !qe->getSynthSolutions(solMapn))
  {
    return false;
  }
  for (std::pair<const Node, std::map<Node, Node>>& cs : solMapn)
  {
    for (std::pair<const Node, Node>& s : cs.second)
    {
      solMap[s.first] = s.second;
    }
  }
  return true;
}


bool SygusSolver::getFailedSynthSolutions(
    std::map<Node, std::vector<std::map<Node, Node>>>& solMap)
{
  bool ret = false;
  Trace("smt") << "SygusSolver::getFailedSynthSolutions" << std::endl;
  if (usingSygusSubsolver())
  {
    // use the call to get the failed synth solutions from the subsolver
    if (d_subsolver)
    {
      ret = d_subsolver->getSubsolverFailedSynthSolutions(solMap);
    }
  }
  else
  {
    ret = getSubsolverFailedSynthSolutions(solMap);
  }
  return ret;
}

bool SygusSolver::getSubsolverFailedSynthSolutions(
    std::map<Node, std::vector<std::map<Node, Node>>>& solMap)
{
  Trace("smt") << "SygusSolver::getSubsolverFailedSynthSolutions"
               << std::endl;
  std::map<Node, std::vector<std::map<Node, Node>>> solMapn;
  QuantifiersEngine* qe = d_smtSolver.getQuantifiersEngine();
  if (qe == nullptr || !qe->getFailedSolutions(solMapn))
  {
    return false;
  }

  for (std::pair<const Node, std::vector<std::map<Node, Node>>>& cs : solMapn)
  {
    std::vector<std::map<Node, Node>>& dst = solMap[cs.first];
    dst.insert(dst.end(), cs.second.begin(), cs.second.end());
  }
  return true;
}



bool SygusSolver::canTrustSynthesisResult(const Options& opts)
{
  if (opts.quantifiers.cegisSample == options::CegisSampleMode::TRUST)
  {
    return false;
  }
  return true;
}

void SygusSolver::checkSynthSolution(Assertions& as,
                                     const std::map<Node, Node>& sol_map)
{
  if (isVerboseOn(1))
  {
    verbose(1) << "SyGuS::checkSynthSolution: checking synthesis solution"
               << std::endl;
  }
  bool canTrustResult = canTrustSynthesisResult(options());
  if (!canTrustResult)
  {
    warning() << "Running check-synth-sol is not guaranteed to pass with the "
                 "current options."
              << std::endl;
  }
  if (sol_map.empty())
  {
    InternalError() << "SygusSolver::checkSynthSolution(): Got empty solution!";
    return;
  }
  Trace("check-synth-sol") << "Got solution map:\n";
  // the set of synthesis conjectures in our assertions
  std::unordered_set<Node> conjs;
  conjs.insert(d_conj);
  // For each of the above conjectures, the functions-to-synthesis and their
  // solutions. This is used as a substitution below.
  Subs fsubs;
  Subs psubs;
  std::vector<Node> eqs;
  for (const std::pair<const Node, Node>& pair : sol_map)
  {
    Trace("check-synth-sol")
        << "  " << pair.first << " --> " << pair.second << "\n";
    fsubs.add(pair.first, pair.second);
    psubs.add(pair.first);
    eqs.push_back(pair.first.eqNode(pair.second));
  }

  Trace("check-synth-sol") << "Starting new SMT Engine\n";

  Trace("check-synth-sol") << "Retrieving assertions\n";
  // Build conjecture from original assertions
  // check all conjectures
  NodeManager* nm = nodeManager();
  for (const Node& conj : conjs)
  {
    // Start new SMT engine to check solutions
    std::unique_ptr<SolverEngine> solChecker;
    initializeSygusSubsolver(solChecker, as);
    solChecker->getOptions().write_smt().checkSynthSol = false;
    solChecker->getOptions().write_quantifiers().sygusRecFun = false;
    Node conjBody = conj;
    if (conj.getKind() == Kind::FORALL)
    {
      conjBody = conjBody[1];
    }
    // we must apply substitutions here, since define-fun may contain the
    // function-to-synthesize, which needs to be substituted.
    conjBody = d_smtSolver.getPreprocessor()->applySubstitutions(conjBody);
    // Apply solution map to conjecture body
    conjBody = rewrite(fsubs.apply(conjBody));
    // if fwd-decls, the above may contain functions-to-synthesize as free
    // variables. In this case, we add (higher-order) equalities and replace
    // functions-to-synthesize with skolems.
    if (expr::hasFreeVar(conjBody))
    {
      std::vector<Node> conjAndSol;
      conjAndSol.push_back(conjBody);
      conjAndSol.insert(conjAndSol.end(), eqs.begin(), eqs.end());
      conjBody = nm->mkAnd(conjAndSol);
      conjBody = rewrite(psubs.apply(conjBody));
    }

    if (isVerboseOn(1))
    {
      verbose(1) << "SyGuS::checkSynthSolution: -- body substitutes to "
                 << conjBody << std::endl;
    }
    Trace("check-synth-sol")
        << "Substituted body of assertion to " << conjBody << "\n";
    solChecker->assertFormula(conjBody);
    Result r = solChecker->checkSat();
    if (isVerboseOn(1))
    {
      verbose(1) << "SyGuS::checkSynthSolution: result is " << r << std::endl;
    }
    Trace("check-synth-sol") << "Satsifiability check: " << r << "\n";
    if (r.getStatus() == Result::UNSAT)
    {
      continue;
    }
    std::stringstream ss;
    bool hardFailure = canTrustResult;
    if (r.getStatus() == Result::SAT)
    {
      ss << "SygusSolver::checkSynthSolution(): produced solution leads to "
            "satisfiable negated conjecture.";
    }
    else
    {
      hardFailure = false;
      ss << "SygusSolver::checkSynthSolution(): could not check "
            "solution, result unknown.";
    }
    if (hardFailure)
    {
      InternalError() << ss.str();
    }
    else
    {
      warning() << ss.str() << std::endl;
    }
  }
}

void SygusSolver::initializeSygusSubsolver(std::unique_ptr<SolverEngine>& se,
                                           Assertions& as)
{
  initializeSubsolver(se, d_env);

  std::unordered_set<Node> processed;

    //   if (se)
    // {
    //   se->setSygusSolver(this);
    // }

  // if (se)
  // {
  //   QuantifiersEngine* subQe = se->getQuantifiersEngine();
  //   if (subQe != nullptr)
  //   {
  //     Trace("failed-debug") << "Registering SygusSolver on SUBSOLVER QE\n";
  //     subQe->setSygusSolver(this);
  //   }
  //   else
  //   {
  //     Trace("failed-debug") << "SUBSOLVER QE is null\n";
  //   }
  // }
  // if we did not spawn a subsolver for the main check, the overall SyGuS
  // conjecture has been added as an assertion. Do not add it here, which
  // is important for check-synth-sol. Adding this also has no impact
  // when spawning a subsolver for the main check.
  processed.insert(d_conj);
  // carry the ordinary define-fun definitions
  const context::CDList<Node>& alistDefs = as.getAssertionListDefinitions();
  for (const Node& def : alistDefs)
  {
    // only consider define-fun, represented as (= f (lambda ...)).
    if (def.getKind() == Kind::EQUAL)
    {
      Assert(def[0].isVar());
      std::vector<Node> formals;
      Node dbody = def[1];
      if (def[1].getKind() == Kind::LAMBDA)
      {
        formals.insert(formals.end(), def[1][0].begin(), def[1][0].end());
        dbody = dbody[1];
      }
      se->defineFunction(def[0], formals, dbody);
      processed.insert(def);
    }
  }
  // Also assert auxiliary assertions, which typically correspond to
  // quantified formulas for define-fun-rec only.
  const context::CDList<Node>& alist = as.getAssertionList();
  for (size_t i = 0, asize = alist.size(); i < asize; ++i)
  {
    Node a = alist[i];
    // ignore definitions here
    if (processed.find(a) == processed.end())
    {
      se->assertFormula(a);
    }
  }
}

bool SygusSolver::usingSygusSubsolver() const
{
  // use SyGuS subsolver if in incremental mode
  return options().base.incrementalSolving;
}

void SygusSolver::checkDefinitionsSygusDt(const Node& fn, TypeNode tn) const
{
  std::unordered_set<TypeNode> processed;
  std::vector<TypeNode> toProcess;
  toProcess.push_back(tn);
  size_t index = 0;
  while (index < toProcess.size())
  {
    TypeNode tnp = toProcess[index];
    index++;
    Assert(tnp.isDatatype());
    Assert(tnp.getDType().isSygus());
    const DType& dt = tnp.getDType();
    const std::vector<std::shared_ptr<DTypeConstructor>>& cons =
        dt.getConstructors();
    std::unordered_set<TNode> scope;
    // we allow other functions
    scope.insert(d_sygusFunSymbols.begin(), d_sygusFunSymbols.end());
    Node dtl = dt.getSygusVarList();
    if (!dtl.isNull())
    {
      scope.insert(dtl.begin(), dtl.end());
    }
    for (const std::shared_ptr<DTypeConstructor>& c : cons)
    {
      Node op = c->getSygusOp();
      // check for free variables here
      if (expr::hasFreeVariablesScope(op, scope))
      {
        std::stringstream ss;
        ss << "ERROR: cannot process term " << op
           << " with free variables in grammar of " << fn;
        throw LogicException(ss.str());
      }
      // also must consider the arguments
      for (unsigned j = 0, nargs = c->getNumArgs(); j < nargs; ++j)
      {
        TypeNode tnc = c->getArgType(j);
        if (tnc.isSygusDatatype() && processed.find(tnc) == processed.end())
        {
          toProcess.push_back(tnc);
          processed.insert(tnc);
        }
      }
    }
  }
}

std::vector<Node> SygusSolver::listToVector(const NodeList& list)
{
  std::vector<Node> vec;
  for (const Node& n : list)
  {
    vec.push_back(n);
  }
  return vec;
}

std::vector<std::pair<Node, TypeNode>> SygusSolver::getSynthFunctions() const
{
  std::vector<std::pair<Node, TypeNode>> funs;
  for (const Node& f : d_sygusFunSymbols)
  {
    TypeNode st = quantifiers::SygusUtils::getSygusType(f);
    funs.emplace_back(f, st);
  }
  return funs;
}

}  // namespace smt
}  // namespace cvc5::internal
