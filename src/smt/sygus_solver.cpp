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

#include <algorithm>
#include <array>
#include <functional>
#include <limits>
#include <set>
#include <tuple>
#include <sstream>

#include "util/rational.h"

#include "base/modal_exception.h"
#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/dtype_selector.h"
#include "expr/emptyset.h"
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
// sygus_enumerator_callback.h pulls in expr/sygus_term_enumerator.h, whose inline
// destructor owns a std::unique_ptr<SygusEnumerator>: the type must be complete here
#include "theory/quantifiers/sygus/sygus_enumerator.h"
#include "theory/quantifiers/sygus/sygus_enumerator_callback.h"
#include "theory/quantifiers/sygus/sygus_utils.h"
#include "theory/quantifiers_engine.h"
#include "theory/rewriter.h"
#include "theory/smt_engine_subsolver.h"
#include "theory/trust_substitutions.h"
#include "util/rational.h"

using namespace cvc5::internal::theory;
using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace smt {

// Crash breadcrumbs: run with -t crash. std::endl flushes stdout, so the last
// line printed before a segfault is really the last step reached.
#define CRASH(msg) Trace("crash") << "[CRASH] " << msg << std::endl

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
  CRASH("declareSynthFun(blocking) enter fn=" << fn << " vars=" << vars
        << " main=" << sygusType << " blocking=" << blockingSygusType
        << " generator=" << blockingGeneratorSygusType);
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
  CRASH("declareSynthFun: main grammar done");

  // Blocking grammar/type
  if (!blockingSygusType.isNull() && blockingSygusType.isDatatype()
      && blockingSygusType.getDType().isSygus())
  {
    quantifiers::SygusUtils::setSygusBlockingType(fn, blockingSygusType);
    CRASH("declareSynthFun: blocking type set, checking definitions");
    checkDefinitionsSygusDt(fn, blockingSygusType);
    CRASH("declareSynthFun: blocking definitions ok, initializeBlockingGrammar");
    initializeBlockingGrammar(fn, blockingSygusType);
    CRASH("declareSynthFun: initializeBlockingGrammar done");
  }
  else
  {
    CRASH("declareSynthFun: NO blocking grammar");
  }

  if (!blockingGeneratorSygusType.isNull() && blockingGeneratorSygusType.isDatatype()
      && blockingGeneratorSygusType.getDType().isSygus())
  {
    quantifiers::SygusUtils::setSygusBlockingGeneratorType(fn, blockingGeneratorSygusType);
    Trace("parser-sygus") << "Parsed blocking grammar generator in declareSynthFun!!" << blockingGeneratorSygusType << "\n";
    checkDefinitionsSygusDt(fn, blockingGeneratorSygusType);
    CRASH("declareSynthFun: generator definitions ok");
  }
  else
  {
    CRASH("declareSynthFun: NO generator grammar");
  }

  d_sygusConjectureStale = true;
  QuantifiersEngine* qe = d_smtSolver.getQuantifiersEngine();
    if (qe != nullptr)
    {
      qe->setSygusSolver(this);
    }
  CRASH("declareSynthFun(blocking) exit");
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


// ---------------------------------------------------------------------------
// Coefficient metric grammar (CVC5_SYGUS_COEFF)
//
// A metric term in the coefficient grammar has the fixed shape
//     t = (+ (* K1 DistMin(x,y)) (* K2 DistMax(x,y)) K3)
// with K1, K2, K3 integer constants (alpha, beta, gamma). Writing X = DistMin,
// Y = DistMax, the axioms give X >= 0 and Y - X >= 0 in every model, and
//     t' - t = (a'+b'-a-b) X + (b'-b) (Y-X) + (c'-c).
// Hence (the "for all" cone)
//     Down(t) = { t' : a'+b' <= a+b, b' <= b, c' <= c }   (t' <= t everywhere)
//     Up(t)   = { t' : a'+b' >= a+b, b' >= b, c' >= c }   (t' >= t everywhere)
// These cones are used exactly where the paper's Table 2 uses Up(t)/Down(t).
//
// Patterns are built from coefficient-range nonterminals that the benchmark
// declares in its blocking grammar, spelled like the synthesis grammar's K:
//     KLe_<v>  integers <= v      KGe_<v>  integers >= v      KEq_<v>  exactly v
// (<v> is e.g. 3 or m3 for -3). Because a'+b' couples two coefficients, the
// cone is covered by a finite union of boxes (each box lies inside the cone, so
// every pattern is sound; values outside the declared range are clamped inward
// or skipped, which only blocks less).
// ---------------------------------------------------------------------------
typedef std::map<std::string, Node> CoeffNts;

static bool evalConstNum(const Node& k, Rational& v)
{
  switch (k.getKind())
  {
    case Kind::CONST_RATIONAL:
    case Kind::CONST_INTEGER: v = k.getConst<Rational>(); return true;
    case Kind::NEG:
    {
      Rational a;
      if (!evalConstNum(k[0], a)) return false;
      v = -a;
      return true;
    }
    case Kind::SUB:
    {
      Rational a, b;
      if (k.getNumChildren() != 2 || !evalConstNum(k[0], a)
          || !evalConstNum(k[1], b))
        return false;
      v = a - b;
      return true;
    }
    case Kind::ADD:
    case Kind::MULT:
    {
      bool add = k.getKind() == Kind::ADD;
      v = add ? Rational(0) : Rational(1);
      for (const Node& c : k)
      {
        Rational a;
        if (!evalConstNum(c, a)) return false;
        v = add ? v + a : v * a;
      }
      return true;
    }
    default: return false;
  }
}

// t = (+ (* K1 DistMin) (* K2 DistMax) K3) with integer constants K1..K3
static bool decodeCoeffTerm(const Node& t, long& a, long& b, long& c)
{
  if (!t.getType().isRealOrInt() || t.getKind() != Kind::ADD
      || t.getNumChildren() != 3)
    return false;
  for (size_t i = 0; i < 2; ++i)
  {
    if (t[i].getKind() != Kind::MULT || t[i].getNumChildren() != 2
        || t[i][1].getKind() != Kind::APPLY_UF)
      return false;
  }
  Rational ra, rb, rc;
  if (!evalConstNum(t[0][0], ra) || !evalConstNum(t[1][0], rb)
      || !evalConstNum(t[2], rc))
    return false;
  if (!ra.isIntegral() || !rb.isIntegral() || !rc.isIntegral()) return false;
  a = ra.getNumerator().getLong();
  b = rb.getNumerator().getLong();
  c = rc.getNumerator().getLong();
  return true;
}

static CoeffNts collectCoeffNts(SygusGrammar& g)
{
  CoeffNts cn;
  for (const Node& nt : g.getNtSyms())
  {
    std::stringstream ss;
    ss << nt;
    const std::string s = ss.str();
    if (s.rfind("KLe_", 0) == 0 || s.rfind("KGe_", 0) == 0
        || s.rfind("KEq_", 0) == 0 || s == "KAll")
    {
      cn[s] = nt;
    }
  }
  return cn;
}

static std::string coeffNtName(const char* kind, long v)
{
  return std::string(kind) + "_"
         + (v < 0 ? "m" + std::to_string(-v) : std::to_string(v));
}

// Push the Up (up=true) or Down (up=false) cone of coefficient term t.
static void coeffConePatterns(NodeManager* nm,
                              const Node& t,
                              bool up,
                              const CoeffNts& cn,
                              std::vector<Node>& out)
{
  long a, b, c;
  if (!decodeCoeffTerm(t, a, b, c)) return;
  auto get = [&](const char* kind, long v) -> Node {
    auto it = cn.find(coeffNtName(kind, v));
    return it == cn.end() ? Node::null() : it->second;
  };
  // integers <= v: shrink v until a declared nonterminal exists (a subset)
  auto le = [&](long v) -> Node {
    for (long w = v; w >= v - 64; --w)
    {
      Node n = get("KLe", w);
      if (!n.isNull()) return n;
    }
    return Node::null();
  };
  // integers >= v: grow v until a declared nonterminal exists (a subset)
  auto ge = [&](long v) -> Node {
    for (long w = v; w <= v + 64; ++w)
    {
      Node n = get("KGe", w);
      if (!n.isNull()) return n;
    }
    return Node::null();
  };
  auto eq = [&](long v) -> Node { return get("KEq", v); };
  const Node dmin = t[0][1];
  const Node dmax = t[1][1];
  auto mk = [&](Node A, Node B, Node C) {
    if (A.isNull() || B.isNull() || C.isNull()) return;
    out.push_back(nm->mkNode(Kind::ADD,
                             nm->mkNode(Kind::MULT, A, dmin),
                             nm->mkNode(Kind::MULT, B, dmax),
                             C));
  };
  const long K = 6;  // boxes trading beta for alpha: beta = b -/+ k
  if (!up)
  {
    // Down: b' = b-k, a' <= a+k, c' <= c   (so a'+b' <= a+b), then the tail
    for (long k = 0; k <= K; ++k) mk(le(a + k), eq(b - k), le(c));
    mk(le(a + K + 1), le(b - K - 1), le(c));
  }
  else
  {
    // Up: b' = b+k, a' >= a-k, c' >= c   (so a'+b' >= a+b), then the tail
    for (long k = 0; k <= K; ++k) mk(ge(a - k), eq(b + k), ge(c));
    mk(ge(a - K - 1), ge(b + K + 1), ge(c));
  }
}

// ---------------------------------------------------------------------------
// Sandwich (CVC5_SYGUS_SANDWICH), real-valued coefficient grammar
//   t = a*DistMin + b*DistMax + c,   read as  s*DistMin + b*Delta + c
// with s = a+b, Delta = DistMax - DistMin >= 0. Since every pair
// (DistMin, Delta) >= 0 is reachable, "f <= g everywhere" is coefficient-wise
// on (s, b, c). Given a lower corner lo and an upper corner hi, block every
// term outside the box lo <= (s, b, c) <= hi:
//   b < b_lo, b > b_hi, c < c_lo, c > c_hi      (one pattern each)
//   for each b in [b_lo, b_hi]:  a < s_lo - b,  a > s_hi - b   (with b fixed)
// The s-constraints couple a and b, hence the per-b patterns; they are only
// added when both corners exist (then the b range is finite). Bounds beyond
// the declared range nonterminals are clamped inward (a subset is blocked),
// which is sound. Removing the numbers that fall outside the box is NOT done
// here: see "Dead coefficient subterms" below.
//   LB: lo = current solution S, hi = an upper bound U of the target.
//   UB: lo = a lower bound L of the target, hi = current solution S.
// ---------------------------------------------------------------------------
static void sandwichPatterns(NodeManager* nm,
                             const Node& dmin,
                             const Node& dmax,
                             const CoeffNts& cn,
                             const long* lo,  // (s, b, c) or nullptr
                             const long* hi,  // (s, b, c) or nullptr
                             std::vector<Node>& out)
{
  auto get = [&](const std::string& name) -> Node {
    auto it = cn.find(name);
    return it == cn.end() ? Node::null() : it->second;
  };
  auto le = [&](long v) -> Node {
    for (long w = v; w >= v - 64; --w)
    {
      Node n = get(coeffNtName("KLe", w));
      if (!n.isNull()) return n;
    }
    return Node::null();
  };
  auto ge = [&](long v) -> Node {
    for (long w = v; w <= v + 64; ++w)
    {
      Node n = get(coeffNtName("KGe", w));
      if (!n.isNull()) return n;
    }
    return Node::null();
  };
  auto eq = [&](long v) -> Node { return get(coeffNtName("KEq", v)); };
  const Node any = get("KAll");
  auto mk = [&](Node A, Node B, Node C) {
    if (A.isNull() || B.isNull() || C.isNull()) return;
    out.push_back(nm->mkNode(Kind::ADD,
                             nm->mkNode(Kind::MULT, A, dmin),
                             nm->mkNode(Kind::MULT, B, dmax),
                             C));
  };
  if (lo != nullptr)
  {
    mk(any, le(lo[1] - 1), any);  // b < b_lo
    mk(any, any, le(lo[2] - 1));  // c < c_lo
  }
  if (hi != nullptr)
  {
    mk(any, ge(hi[1] + 1), any);  // b > b_hi
    mk(any, any, ge(hi[2] + 1));  // c > c_hi
  }
  if (lo != nullptr && hi != nullptr && hi[1] - lo[1] <= 64)
  {
    for (long b = lo[1]; b <= hi[1]; ++b)
    {
      mk(le(lo[0] - b - 1), eq(b), any);  // s < s_lo
      mk(ge(hi[0] - b + 1), eq(b), any);  // s > s_hi
    }
    // The box patterns only block complete candidates. The coefficient
    // subterms that can no longer occur in any unblocked candidate are removed
    // by the general dead-subterm rule (coeffDeadSubtermRules below), which
    // reads the blocking patterns and knows nothing about the sandwich.
  }
}

// process-global so it survives subsolver restarts
struct SandwichState
{
  bool haveSol = false;   // current solution S
  long sol[3] = {0, 0, 0};
  bool haveOpp = false;   // opposite bound of the target (LB: ceiling U, UB: floor L)
  long opp[3] = {0, 0, 0};
};
static SandwichState& sandwichState()
{
  static SandwichState s;
  return s;
}

// ---------------------------------------------------------------------------
// Dead coefficient subterms (CVC5_SYGUS_DEAD_SUBTERM; implied by
// CVC5_SYGUS_SANDWICH; switched off by CVC5_SYGUS_NO_DEAD_SUBTERM)
//
// Blocking patterns exclude complete candidates
//     a*DistMin + b*DistMax + c.
// The enumerator, however, also keeps a pool of numbers (A ::= 0 | A+1), and
// A+1 always yields a new number, so the pool never stops growing and the
// global fixpoint check never fires. This rule propagates blocking backwards
// to the pool: a number is removed when every candidate that could ever be
// built from it is already blocked.
//
// It is independent of where the patterns came from (cones, sandwich, any
// future rule): it only reads the blocked region
//     Blocked = union of the patterns, each a box  Ia x Ib x Ic  over Z^3.
//
// Uses of a natural number v in the grammar
//     S ::= K*DistMin + K*DistMax + K     K ::= A | Ng
//     A ::= 0 | A+1                       Ng ::= -1*(A+1)
// are: the coefficient v itself (any of the three slots), every larger
// natural (through A+1), and every coefficient <= -(v+1) (through Ng). So v
// may only be removed together with its whole tail:
//
//   naturals >= p are dead  iff  for each slot j, every candidate whose
//       slot-j coefficient lies in [p, oo) or in (-oo, -p-1] is blocked;
//   negative coefficients <= n (n <= -1) are dead  iff  for each slot j,
//       every candidate whose slot-j coefficient is <= n is blocked.
//
// A blocked number with an unblocked successor (7 blocked, 8 allowed) is
// therefore never removed. Coverage is decided on the UNION of the patterns
// (no single pattern has to cover a tail). Anything that cannot be decoded
// is ignored, which only makes the rule remove less. Removing a dead number
// does not change the set of unblocked candidates the enumerator produces.
//
// The grammar shape above is checked (coeffGrammarIsAffineShape); for any
// other grammar the rule does nothing.
// ---------------------------------------------------------------------------

// [dead-subterm core begin]  (std-only: unit-tested standalone)
static const long kCoeffNegInf = std::numeric_limits<long>::min();
static const long kCoeffPosInf = std::numeric_limits<long>::max();

// an integer interval [lo, hi], both inclusive; kCoeffNegInf / kCoeffPosInf
// mean unbounded
struct CoeffIv
{
  long lo;
  long hi;
};
typedef std::array<CoeffIv, 3> CoeffBox;

// The interval of integers generated by a range nonterminal of the blocking
// grammar, from its name: KAll, KEq_<v>, KLe_<v>, KGe_<v> with <v> = 3 or m3.
static bool coeffNtInterval(const std::string& s, CoeffIv& iv)
{
  if (s == "KAll")
  {
    iv.lo = kCoeffNegInf;
    iv.hi = kCoeffPosInf;
    return true;
  }
  if (s.size() < 5 || s[3] != '_') return false;
  const std::string kind = s.substr(0, 3);
  if (kind != "KEq" && kind != "KLe" && kind != "KGe") return false;
  size_t p = 4;
  bool neg = false;
  if (s[p] == 'm')
  {
    neg = true;
    ++p;
  }
  if (p >= s.size() || s.size() - p > 9) return false;
  long v = 0;
  for (; p < s.size(); ++p)
  {
    if (s[p] < '0' || s[p] > '9') return false;
    v = v * 10 + (s[p] - '0');
  }
  if (neg) v = -v;
  iv.lo = kind == "KLe" ? kCoeffNegInf : v;
  iv.hi = kind == "KGe" ? kCoeffPosInf : v;
  return true;
}

// Given the blocked region (a union of boxes over the three coefficient
// slots), compute
//   natKill: the least p >= 0 such that naturals >= p are dead
//            (kCoeffPosInf if there is none);
//   negKill: the greatest n <= -1 such that coefficients <= n are dead
//            (kCoeffNegInf if there is none).
// Returns false (and removes nothing) if the region is too fragmented.
static bool coeffDeadTails(const std::vector<CoeffBox>& boxes,
                           long& natKill,
                           long& negKill)
{
  natKill = kCoeffPosInf;
  negKill = kCoeffNegInf;
  // Cut the integer line at every finite interval end. Segment 0 is
  // (-oo, cuts[0]-1], segment i is [cuts[i-1], cuts[i]-1], the last segment is
  // [cuts[m-1], oo). Every pattern interval is a union of whole segments, so
  // "blocked" is constant on each cell of the segment grid.
  std::vector<long> cuts;
  for (const CoeffBox& b : boxes)
  {
    for (const CoeffIv& iv : b)
    {
      if (iv.lo != kCoeffNegInf) cuts.push_back(iv.lo);
      if (iv.hi != kCoeffPosInf) cuts.push_back(iv.hi + 1);
    }
  }
  std::sort(cuts.begin(), cuts.end());
  cuts.erase(std::unique(cuts.begin(), cuts.end()), cuts.end());
  const size_t m = cuts.size();
  const size_t n = m + 1;
  if (n > 64) return false;
  auto firstSeg = [&](long lo) -> size_t {
    if (lo == kCoeffNegInf) return 0;
    return static_cast<size_t>(
               std::lower_bound(cuts.begin(), cuts.end(), lo) - cuts.begin())
           + 1;
  };
  auto lastSeg = [&](long hi) -> size_t {
    if (hi == kCoeffPosInf) return m;
    return static_cast<size_t>(
        std::lower_bound(cuts.begin(), cuts.end(), hi + 1) - cuts.begin());
  };
  std::vector<char> cov(n * n * n, 0);
  for (const CoeffBox& b : boxes)
  {
    size_t f[3], l[3];
    bool empty = false;
    for (int d = 0; d < 3; ++d)
    {
      f[d] = firstSeg(b[d].lo);
      l[d] = lastSeg(b[d].hi);
      if (f[d] > l[d]) empty = true;
    }
    if (empty) continue;
    for (size_t i = f[0]; i <= l[0]; ++i)
      for (size_t j = f[1]; j <= l[1]; ++j)
        for (size_t k = f[2]; k <= l[2]; ++k) cov[(i * n + j) * n + k] = 1;
  }
  // dead[i]: in each of the three slots, every candidate whose coefficient
  // lies in segment i is blocked (the number pool is shared by the slots)
  std::vector<char> dead(n, 1);
  for (size_t i = 0; i < n; ++i)
  {
    for (size_t j = 0; j < n && dead[i]; ++j)
    {
      for (size_t k = 0; k < n; ++k)
      {
        if (!cov[(i * n + j) * n + k] || !cov[(j * n + i) * n + k]
            || !cov[(j * n + k) * n + i])
        {
          dead[i] = 0;
          break;
        }
      }
    }
  }
  // negative tail: segments 0 .. cnt-1 are dead
  size_t cnt = 0;
  while (cnt < n && dead[cnt]) ++cnt;
  if (cnt == 0) return true;  // nothing below is dead: no tail can be removed
  // nn: every coefficient <= nn is dead
  const long nn = cnt == n ? kCoeffPosInf : cuts[cnt - 1] - 1;
  negKill = std::min(nn, static_cast<long>(-1));
  // positive tail: segments i0 .. m are dead
  size_t i0 = n;
  while (i0 > 0 && dead[i0 - 1]) --i0;
  if (i0 == n) return true;  // the top segment is alive
  // pp: every coefficient >= pp is dead
  const long pp = i0 == 0 ? kCoeffNegInf : cuts[i0 - 1];
  // naturals >= p may go iff p >= pp and -(p+1) <= nn, i.e. p >= -nn-1
  long p = 0;
  if (pp != kCoeffNegInf) p = std::max(p, pp);
  if (nn != kCoeffPosInf) p = std::max(p, -nn - 1);
  natKill = p;
  return true;
}
// [dead-subterm core end]

static bool coeffDeadSubtermEnabled()
{
  if (std::getenv("CVC5_SYGUS_NO_DEAD_SUBTERM") != nullptr) return false;
  return std::getenv("CVC5_SYGUS_DEAD_SUBTERM") != nullptr
         || std::getenv("CVC5_SYGUS_SANDWICH") != nullptr;
}

// the integers a pattern slot stands for: a range nonterminal or a constant
static bool coeffSlotInterval(const Node& k, CoeffIv& iv)
{
  if (k.isVar())
  {
    std::stringstream ss;
    ss << k;
    return coeffNtInterval(ss.str(), iv);
  }
  Rational r;
  if (!evalConstNum(k, r) || !r.isIntegral()) return false;
  iv.lo = iv.hi = r.getNumerator().getLong();
  return true;
}

// a blocking rule (+ (* Ka DistMin) (* Kb DistMax) Kc), as a box of
// coefficients; dmin / dmax are the distance terms of the candidate (only
// their function symbols are compared: patterns are matched modulo variables)
static bool decodeCoeffPattern(const Node& t,
                               const Node& dmin,
                               const Node& dmax,
                               CoeffBox& box)
{
  if (t.getKind() != Kind::ADD || t.getNumChildren() != 3) return false;
  for (size_t i = 0; i < 2; ++i)
  {
    if (t[i].getKind() != Kind::MULT || t[i].getNumChildren() != 2
        || t[i][1].getKind() != Kind::APPLY_UF)
      return false;
  }
  if (t[0][1].getOperator() != dmin.getOperator()
      || t[1][1].getOperator() != dmax.getOperator())
    return false;
  return coeffSlotInterval(t[0][0], box[0])
         && coeffSlotInterval(t[1][0], box[1])
         && coeffSlotInterval(t[2], box[2]);
}

// Is the enumeration grammar exactly
//   S ::= K*u1 + K*u2 + K     K ::= A | Ng
//   A ::= 0 | A+1             Ng ::= -1*(A+1)
// (u1, u2 without nonterminals)? Only then are the uses of a number those
// assumed by the dead-subterm rule.
static bool coeffGrammarIsAffineShape(const SygusGrammar& g)
{
  const std::vector<Node>& nts = g.getNtSyms();
  if (nts.size() != 4) return false;
  std::unordered_set<Node> ntset(nts.begin(), nts.end());
  auto isNt = [&](const Node& x) { return ntset.find(x) != ntset.end(); };
  auto hasNt = [&](const Node& x) {
    std::vector<Node> stk{x};
    while (!stk.empty())
    {
      Node cur = stk.back();
      stk.pop_back();
      if (isNt(cur)) return true;
      for (const Node& c : cur) stk.push_back(c);
    }
    return false;
  };
  auto isConst = [&](const Node& x, long v) {
    Rational r;
    return !hasNt(x) && evalConstNum(x, r) && r == Rational(v);
  };
  // x is (+ A 1), in either order
  auto isSucc = [&](const Node& x, const Node& A) {
    return x.getKind() == Kind::ADD && x.getNumChildren() == 2
           && ((x[0] == A && isConst(x[1], 1))
               || (x[1] == A && isConst(x[0], 1)));
  };
  const Node S = nts[0];
  const std::vector<Node>& sr = g.getRulesFor(S);
  if (sr.size() != 1) return false;
  const Node r = sr[0];
  if (r.getKind() != Kind::ADD || r.getNumChildren() != 3) return false;
  const Node K = r[2];
  if (!isNt(K) || K == S) return false;
  for (size_t i = 0; i < 2; ++i)
  {
    if (r[i].getKind() != Kind::MULT || r[i].getNumChildren() != 2
        || r[i][0] != K || hasNt(r[i][1]))
      return false;
  }
  const std::vector<Node>& kr = g.getRulesFor(K);
  if (kr.size() != 2 || !isNt(kr[0]) || !isNt(kr[1]) || kr[0] == kr[1])
    return false;
  for (size_t o = 0; o < 2; ++o)
  {
    const Node A = kr[o];
    const Node Ng = kr[1 - o];
    if (A == S || A == K || Ng == S || Ng == K) continue;
    const std::vector<Node>& ar = g.getRulesFor(A);
    const std::vector<Node>& nr = g.getRulesFor(Ng);
    if (ar.size() != 2 || nr.size() != 1) continue;
    const bool natOk = (isConst(ar[0], 0) && isSucc(ar[1], A))
                       || (isConst(ar[1], 0) && isSucc(ar[0], A));
    const Node ng = nr[0];
    const bool negOk =
        ng.getKind() == Kind::MULT && ng.getNumChildren() == 2
        && ((isConst(ng[0], -1) && isSucc(ng[1], A))
            || (isConst(ng[1], -1) && isSucc(ng[0], A)));
    if (natOk && negOk) return true;
  }
  return false;
}

// Read the blocked region off the blocking grammar bg (its current rules for
// the top nonterminal, plus the rules about to be added) and push the rules
// that remove the dead numbers:
//   KGe_p  (p >= 0: exactly the naturals >= p)
//   KLe_n  (n <= -1: exactly the negative coefficients <= n)
// A bound without a declared range nonterminal is moved outward to the next
// declared one (fewer numbers are removed), or dropped.
static void coeffDeadSubtermRules(const SygusGrammar& bg,
                                  const Node& dmin,
                                  const Node& dmax,
                                  const CoeffNts& cn,
                                  const std::vector<Node>& fresh,
                                  std::vector<Node>& out)
{
  if (bg.getNtSyms().empty()) return;
  std::vector<CoeffBox> boxes;
  auto take = [&](const Node& r) {
    CoeffBox b;
    if (decodeCoeffPattern(r, dmin, dmax, b)) boxes.push_back(b);
  };
  for (const Node& r : bg.getRulesFor(bg.getNtSyms()[0])) take(r);
  for (const Node& r : fresh) take(r);
  long natKill, negKill;
  if (!coeffDeadTails(boxes, natKill, negKill))
  {
    Trace("witness-block") << "[DEAD] blocked region too fragmented ("
                           << boxes.size() << " patterns); nothing removed\n";
    return;
  }
  auto get = [&](const char* kind, long v) -> Node {
    auto it = cn.find(coeffNtName(kind, v));
    return it == cn.end() ? Node::null() : it->second;
  };
  Node tooBig, tooSmall;
  if (natKill != kCoeffPosInf)
  {
    // naturals >= w for the least declared w >= natKill (w >= 0, so KGe_w
    // generates no negative number)
    for (long w = natKill; w <= natKill + 64 && tooBig.isNull(); ++w)
    {
      tooBig = get("KGe", w);
    }
  }
  if (negKill != kCoeffNegInf)
  {
    // coefficients <= w for the greatest declared w <= negKill (w <= -1, so
    // KLe_w generates no natural number)
    for (long w = negKill; w >= negKill - 64 && tooSmall.isNull(); --w)
    {
      tooSmall = get("KLe", w);
    }
  }
  Trace("witness-block") << "[DEAD] " << boxes.size() << " patterns: ";
  if (natKill == kCoeffPosInf)
  {
    Trace("witness-block") << "no dead natural tail";
  }
  else
  {
    Trace("witness-block") << "naturals >= " << natKill << " are dead"
                           << (tooBig.isNull() ? " (no range nonterminal)" : "");
  }
  Trace("witness-block") << "; ";
  if (negKill == kCoeffNegInf)
  {
    Trace("witness-block") << "no dead negative tail";
  }
  else
  {
    Trace("witness-block") << "coefficients <= " << negKill << " are dead"
                           << (tooSmall.isNull() ? " (no range nonterminal)"
                                                 : "");
  }
  Trace("witness-block") << "\n";
  if (!tooBig.isNull()) out.push_back(tooBig);
  if (!tooSmall.isNull()) out.push_back(tooSmall);
}

// defined below (monotone lifting)
static void collectMonoLifts(NodeManager* nm,
                             Node n,
                             int pol,
                             int dir,
                             Node Rpos,
                             Node Rneg,
                             std::vector<Node>& out,
                             Node RP = Node::null(),
                             Node RM = Node::null(),
                             const CoeffNts* cn = nullptr);

bool SygusSolver::addImpliedPatternRules(Node id, Node sol)
{
  NodeManager* nm = nodeManager();

  if (options().quantifiers.sygusFilterSolMode
      != options::SygusFilterSolMode::WEAK)
  {
    Trace("witness-block")
        << "[WB] skip directional block: filter mode is not weak\n";
    return false;
  }

  const bool isLb =
      options().quantifiers.sygusBounds == options::SygusBounds::LB;
  const bool isUb =
      options().quantifiers.sygusBounds == options::SygusBounds::UB;

  const bool isDnf =
      options().quantifiers.sygusGrammarForm
      == options::SygusGrammarForm::DNF;
  const bool isCnf =
      options().quantifiers.sygusGrammarForm
      == options::SygusGrammarForm::CNF;

  if (!((isLb && isDnf) || (isUb && isCnf)))
  {
    Trace("witness-block")
        << "[WB] skip directional block: incompatible mode\n"
        << "  bound   = " << options().quantifiers.sygusBounds << "\n"
        << "  grammar = " << options().quantifiers.sygusGrammarForm << "\n";
    return false;
  }

  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    Trace("witness-block")
        << "[WB] no blocking grammar for " << id << "\n";
    return false;
  }

  const std::vector<Node>& nts = itg->second.getNtSyms();
  if (nts.size() < 2)
  {
    Trace("witness-block")
        << "[WB] blocking grammar has fewer than two nonterminals\n";
    return false;
  }

  Node F = nts[0];
  Node C = nts[1];

  Node x = sol;
  if (x.getKind() == Kind::LAMBDA)
  {
    x = x[1];
  }
  //x = rewrite(x);

  if (!x.getType().isBoolean())
  {
    Trace("witness-block")
        << "[WB] refusing non-Boolean candidate " << x << "\n";
    return false;
  }

  // true/false do not need directional constructor blocks.
  if (x == nm->mkConst(true) || x == nm->mkConst(false))
  {
    Trace("witness-block")
        << "[WB] skipping trivial candidate " << x << "\n";
    return false;
  }

  bool changed = false;

  auto add = [&](Node pattern) {
    //pattern = rewrite(pattern);

    bool added = addRuleToBlockingNt(id, F, pattern);

    Trace("witness-block2")
        << "[WB] " << (added ? "added" : "already present")
        << " rule\n"
        << "  nt      = " << F << "\n"
        << "  pattern = " << pattern << "\n";

    changed = added || changed;
  };

  if (isLb && isDnf)
  {
    // LB soundness: candidate => goal.
    // A failed candidate is true on a model where the goal is false.
    // OR preserves that bad true witness.
    Trace("witness-block")
        << "[WB][LB][DNF] blocking OR extensions of "
        << x << "\n";

    add(nm->mkNode(Kind::OR, x, C));
    add(nm->mkNode(Kind::OR, C, x));
  }
  else
  {
    Assert(isUb && isCnf);

    // UB soundness: goal => candidate.
    // A failed candidate is false on a model where the goal is true.
    // AND preserves that bad false witness.
    Trace("witness-block")
        << "[WB][UB][CNF] blocking AND extensions of "
        << x << "\n";

    add(nm->mkNode(Kind::AND, x, C));
    add(nm->mkNode(Kind::AND, C, x));
  }

  // Monotone lifting of FAILED candidates (CVC5_SYGUS_MONO_FAILED).
  //   LB: x failed = some model has x true and the goal false. Every WEAKER
  //       lift x' (x => x') is true there too, so x' fails as well.
  //   UB: x failed = some model has the goal true and x false. Every STRONGER
  //       lift x' (x' => x) is false there too, so x' fails as well.
  // So each lift gets the same blocks as x: its OR (LB) / AND (UB) extensions
  // only, never x' itself. Blocking x' alone would also block it as a SUBTERM
  // (e.g. the cube x' inside the stronger, possibly valid, cube x' AND q).
  // Same precondition as the covered case: every term of every numeric
  // nonterminal is >= 0 (blockingNumNtsNonneg).
  if (std::getenv("CVC5_SYGUS_MONO_FAILED") != nullptr)
  {
    Node Rpos, Rneg, RP, RM;
    pickLiftNts(id, Rpos, Rneg);
    pickConeNts(id, RP, RM);
    CoeffNts cn;
    if (std::getenv("CVC5_SYGUS_COEFF") != nullptr)
    {
      auto itgc = d_blockingGrammars.find(id);
      if (itgc != d_blockingGrammars.end()) cn = collectCoeffNts(itgc->second);
      Trace("witness-block") << "[COEFF] " << cn.size()
                             << " coefficient-range nonterminals\n";
    }
    if (!Rpos.isNull() || !Rneg.isNull() || !RP.isNull() || !RM.isNull()
        || !cn.empty())
    {
      std::vector<Node> lifts;
      // dir +1 = weaker (LB), -1 = stronger (UB): the opposite of the
      // covered case in blockUselessCandidate
      collectMonoLifts(
          nm, x, 1, isLb ? 1 : -1, Rpos, Rneg, lifts, RP, RM, &cn);
      const Kind ext = isLb ? Kind::OR : Kind::AND;
      std::vector<Node> rules;
      for (const Node& k : lifts)
      {
        rules.push_back(nm->mkNode(ext, k, C));
        rules.push_back(nm->mkNode(ext, C, k));
      }
      Trace("witness-block") << "[MONO-FAILED] " << lifts.size()
                             << " lifts of failed " << x << " ("
                             << rules.size() << " rules)\n";
      changed = addRulesToBlockingNt(id, F, rules) || changed;
    }
  }

  return changed;
}

// ---------------------------------------------------------------------------
// Monotone lifting (CVC5_SYGUS_MONO)
//
// Orders: Bool by =>, Real/Int by <=, all under the assumptions.
// Argument polarities (built-in table, no user annotation needed):
//   and, or, + : (+ +)    not, unary - : (-)    binary - : (+ -)
//   <=, < : (- +)    >=, > : (+ -)
//   anything else (define-funs such as Intersects, =, ...) : unknown -> stop
// The polarity of a position is the product along the path from the root.
//
// collectMonoLifts returns every version of n with exactly ONE change that
// moves n in direction `dir` (-1: stronger, +1: weaker):
//   - a numeric subterm t at a position of polarity dir  ->  (+ t Rpos)
//     (bigger: every Rpos-term is >= 0, a sum of positive atoms)
//   - a numeric subterm t at a position of polarity -dir ->  (+ t Rneg)
//     (smaller: every Rneg-term is <= 0, a sum of negated atoms)
//     With AC matching (CVC5_SYGUS_AC_MATCH) these block the upward resp.
//     downward cone of t in the lattice of signed summands; terms that add
//     both positive and negative summands match neither and stay live.
//   - (<= a b) at polarity -dir -> (< a b)      ((< a b) => (<= a b))
//   - (< a b)  at polarity  dir -> (<= a b)
// LB: covered K (K => S): dir = -1, every lift K' => K => S.
// UB: covered K (S => K): dir = +1, every lift S => K => K'.
// ---------------------------------------------------------------------------
static int monoArgPolarity(Kind k, size_t i)
{
  switch (k)
  {
    case Kind::AND:
    case Kind::OR:
    case Kind::ADD: return 1;
    case Kind::NOT:
    case Kind::NEG: return -1;
    case Kind::SUB: return i == 0 ? 1 : -1;
    case Kind::LEQ:
    case Kind::LT: return i == 0 ? -1 : 1;
    case Kind::GEQ:
    case Kind::GT: return i == 0 ? 1 : -1;
    default: return 0;
  }
}

// ---------------------------------------------------------------------------
// Syntactic cones for the signed metric grammar  N ::= P - M,
//   P ::= 0 | P + D | P + 1,   M ::= 0 | M + D.
// A term t = p - m is read as two multisets of summands (0 is the empty sum).
//   Up(t)   = { p - m' : m' sub m }  u  { (p + RP) - m' : m' subeq m }   (u {t})
//   Down(t) = { p' - m : p' sub p }  u  { p' - (m + RM) : p' subeq p }   (u {t})
// Every term matched by Up(t) is >= t and every term matched by Down(t) is
// <= t (NonNeg). RP / RM are the hole nonterminals of the blocking grammar
// (nonempty sums of D and 1, resp. of D). Patterns are matched modulo AC and 0
// (CVC5_SYGUS_AC_MATCH). Returns false if t is not of the shape (- P M).
// ---------------------------------------------------------------------------
static void flattenSumZ(NodeManager* nm, const Node& n, std::vector<Node>& out)
{
  if (n.getKind() == Kind::ADD)
  {
    for (const Node& c : n) flattenSumZ(nm, c, out);
    return;
  }
  if (n == nm->mkConstRealOrInt(n.getType(), Rational(0))) return;
  out.push_back(n);
}

static Node mkSumZ(NodeManager* nm, const std::vector<Node>& s, TypeNode tn)
{
  if (s.empty()) return nm->mkConstRealOrInt(tn, Rational(0));
  Node r = s[0];
  for (size_t i = 1; i < s.size(); ++i) r = nm->mkNode(Kind::ADD, r, s[i]);
  return r;
}

static bool conePatterns(NodeManager* nm,
                         const Node& t,
                         bool up,
                         const Node& RP,
                         const Node& RM,
                         bool includeSelf,
                         std::vector<Node>& out)
{
  if (t.getKind() != Kind::SUB || t.getNumChildren() != 2) return false;
  TypeNode tn = t.getType();
  std::vector<Node> p, m;
  flattenSumZ(nm, t[0], p);
  flattenSumZ(nm, t[1], m);
  // the multiset whose sub-multisets we enumerate
  const std::vector<Node>& base = up ? m : p;
  if (base.size() > 10) return false;  // 2^n patterns; never happens in practice
  const Node hole = up ? RP : RM;
  for (size_t mask = 0; mask < (size_t(1) << base.size()); ++mask)
  {
    std::vector<Node> sub;
    for (size_t i = 0; i < base.size(); ++i)
    {
      if (mask & (size_t(1) << i)) sub.push_back(base[i]);
    }
    const bool proper = sub.size() < base.size();
    if (up)
    {
      // p - m'  (m' proper sub-multiset of m)  and  (p + RP) - m'
      if (proper) out.push_back(nm->mkNode(Kind::SUB, mkSumZ(nm, p, tn), mkSumZ(nm, sub, tn)));
      if (!hole.isNull())
      {
        out.push_back(nm->mkNode(
            Kind::SUB, nm->mkNode(Kind::ADD, mkSumZ(nm, p, tn), hole), mkSumZ(nm, sub, tn)));
      }
    }
    else
    {
      // p' - m  (p' proper sub-multiset of p)  and  p' - (m + RM)
      if (proper) out.push_back(nm->mkNode(Kind::SUB, mkSumZ(nm, sub, tn), mkSumZ(nm, m, tn)));
      if (!hole.isNull())
      {
        out.push_back(nm->mkNode(
            Kind::SUB, mkSumZ(nm, sub, tn), nm->mkNode(Kind::ADD, mkSumZ(nm, m, tn), hole)));
      }
    }
  }
  if (includeSelf) out.push_back(t);
  return true;
}

static void collectMonoLifts(NodeManager* nm,
                             Node n,
                             int pol,
                             int dir,
                             Node Rpos,
                             Node Rneg,
                             std::vector<Node>& out,
                             Node RP,
                             Node RM,
                             const CoeffNts* cn)
{
  long ca, cb, cc;
  if (cn != nullptr && !cn->empty() && n.getType().isRealOrInt()
      && decodeCoeffTerm(n, ca, cb, cc))
  {
    // coefficient grammar: the whole K1*DistMin + K2*DistMax + K3 term is one
    // numeric leaf; replace it by its Up (pol == dir) or Down (pol == -dir)
    // cone (see coeffConePatterns)
    if (pol == dir) coeffConePatterns(nm, n, /*up=*/true, *cn, out);
    if (pol == -dir) coeffConePatterns(nm, n, /*up=*/false, *cn, out);
    return;  // do not edit inside the coefficients
  }
  if (n.getType().isRealOrInt() && n.getKind() == Kind::SUB
      && (!RP.isNull() || !RM.isNull()))
  {
    // signed grammar: the whole P - M term is one numeric leaf; replace it by
    // its upward (pol == dir) or downward (pol == -dir) syntactic cone
    if (pol == dir) conePatterns(nm, n, /*up=*/true, RP, RM, false, out);
    if (pol == -dir) conePatterns(nm, n, /*up=*/false, RP, RM, false, out);
    return;  // do not edit inside P or M
  }
  if (n.getType().isRealOrInt() && pol == dir && !Rpos.isNull())
  {
    out.push_back(nm->mkNode(Kind::ADD, n, Rpos));
  }
  if (n.getType().isRealOrInt() && pol == -dir && !Rneg.isNull())
  {
    out.push_back(nm->mkNode(Kind::ADD, n, Rneg));
  }
  if (n.getKind() == Kind::LEQ && pol == -dir)
  {
    out.push_back(nm->mkNode(Kind::LT, n[0], n[1]));
  }
  if (n.getKind() == Kind::LT && pol == dir)
  {
    out.push_back(nm->mkNode(Kind::LEQ, n[0], n[1]));
  }
  Kind k = n.getKind();
  for (size_t i = 0, nc = n.getNumChildren(); i < nc; ++i)
  {
    int s = monoArgPolarity(k, i);
    if (s == 0)
    {
      continue;
    }
    std::vector<Node> sub;
    collectMonoLifts(nm, n[i], pol * s, dir, Rpos, Rneg, sub, RP, RM, cn);
    for (const Node& si : sub)
    {
      std::vector<Node> ch(n.begin(), n.end());
      ch[i] = si;
      out.push_back(nm->mkNode(k, ch));
    }
  }
}

bool SygusSolver::blockingNtSigned(Node id, Node ntArg, int sign)
{
  std::tuple<Node, Node, int> ckey(id, ntArg, sign);
  auto itc = d_monoSignCache.find(ckey);
  if (itc != d_monoSignCache.end())
  {
    return itc->second;
  }
  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    return false;
  }
  NodeManager* nm = nodeManager();
  SygusGrammar& g = itg->second;
  std::unordered_set<Node> allNts(g.getNtSyms().begin(), g.getNtSyms().end());
  std::unordered_set<Node> numNts;
  for (const Node& nt : g.getNtSyms())
  {
    if (nt.getType().isRealOrInt())
    {
      numNts.insert(nt);
    }
  }
  auto containsNt = [&](Node n) {
    std::vector<Node> st{n};
    while (!st.empty())
    {
      Node cur = st.back();
      st.pop_back();
      if (allNts.find(cur) != allNts.end()) return true;
      for (const Node& c : cur) st.push_back(c);
    }
    return false;
  };
  Node assump = getBodyAssumption();
  // sign +1: is "assumptions AND t < 0" unsatisfiable?  (t >= 0)
  // sign -1: is "assumptions AND t > 0" unsatisfiable?  (t <= 0)
  auto nonnegUnderAssump = [&](Node t, int sg) -> bool {
    Node tt = substituteFormalsToCallArgs(id, t);
    Node q = nm->mkNode(sg > 0 ? Kind::LT : Kind::GT,
                        tt,
                        nm->mkConstRealOrInt(tt.getType(), Rational(0)));
    if (!assump.isNull())
    {
      q = nm->mkNode(Kind::AND, assump, q);
    }
    // close over everything that is actually free in q (the sygus vars, and
    // any formal the substitution left behind, e.g. in the real-valued family)
    std::unordered_set<Node> fvs;
    expr::getFreeVariables(q, fvs);
    if (!fvs.empty())
    {
      std::vector<Node> bv(fvs.begin(), fvs.end());
      q = nm->mkNode(Kind::EXISTS, nm->mkNode(Kind::BOUND_VAR_LIST, bv), q);
    }
    std::unique_ptr<SolverEngine> se;
    initializeSygusSubsolver(se, d_smtSolver.getAssertions());
    se->assertFormula(q);
    Result res = se->checkSat();
    if (res.getStatus() != Result::UNSAT)
    {
      Trace("witness-block") << "[MONO] not " << (sg > 0 ? ">= 0" : "<= 0")
                             << " under the assumptions: " << t << " (" << res
                             << ")\n";
      return false;
    }
    return true;
  };
  // Every term of nonterminal nt has sign sg if
  //   - every rule without nonterminals has it under the assumptions, and
  //   - every rule with nonterminals is nt -> nt' with nt' of sign sg, an
  //     ADD whose children are nonterminals / base terms of sign sg, or a
  //     negation (- 0 X) / (- X) with X of sign -sg.
  // Anything else with nonterminals (SUB of two nonterminals, *, ite, ...)
  // has unknown sign. `visiting` breaks cycles: a nonterminal counts as
  // having the sign while its own rules are checked (greatest fixpoint).
  std::set<std::pair<Node, int>> visiting;
  std::function<bool(Node, int)> ntSigned;
  // sign of a term built from nonterminals and base terms
  std::function<bool(Node, int)> termSigned = [&](Node t, int sg) -> bool {
    if (numNts.find(t) != numNts.end()) return ntSigned(t, sg);
    if (!containsNt(t)) return nonnegUnderAssump(t, sg);
    Kind k = t.getKind();
    if (k == Kind::ADD)
    {
      for (const Node& c : t)
      {
        if (!termSigned(c, sg)) return false;
      }
      return true;
    }
    if (k == Kind::NEG) return termSigned(t[0], -sg);
    if (k == Kind::SUB && t.getNumChildren() == 2
        && t[0] == nm->mkConstRealOrInt(t.getType(), Rational(0)))
    {
      return termSigned(t[1], -sg);
    }
    return false;  // SUB of two nonterminals, *, ite, ...: unknown sign
  };
  ntSigned = [&](Node nt, int sg) -> bool {
    std::tuple<Node, Node, int> k(id, nt, sg);
    auto it = d_monoSignCache.find(k);
    if (it != d_monoSignCache.end()) return it->second;
    if (visiting.count({nt, sg})) return true;
    visiting.insert({nt, sg});
    bool ok = numNts.find(nt) != numNts.end();
    for (const Node& r : g.getRulesFor(nt))
    {
      if (!ok) break;
      Node rr = r.getKind() == Kind::LAMBDA ? r[1] : r;
      if (!termSigned(rr, sg)) ok = false;
    }
    visiting.erase({nt, sg});
    d_monoSignCache[k] = ok;
    Trace("witness-block") << "[MONO] nonterminal " << nt
                           << (sg > 0 ? " >= 0: " : " <= 0: ") << ok << "\n";
    return ok;
  };
  bool ok = ntSigned(ntArg, sign);
  d_monoSignCache[ckey] = ok;
  return ok;
}

void SygusSolver::pickLiftNts(Node id, Node& pos, Node& neg)
{
  pos = Node::null();
  neg = Node::null();
  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    return;
  }
  for (const Node& nt : itg->second.getNtSyms())
  {
    if (!nt.getType().isRealOrInt()) continue;
    bool hasAdd = false, hasZero = false;
    Node zero = nodeManager()->mkConstRealOrInt(nt.getType(), Rational(0));
    for (const Node& r : itg->second.getRulesFor(nt))
    {
      Trace("witness-block") << "[MONO] rule of " << nt << ": " << r
                             << " kind=" << r.getKind() << "\n";
      Node rr = r.getKind() == Kind::LAMBDA ? r[1] : r;
      if (rr.getKind() == Kind::ADD) hasAdd = true;
      if (rr == zero) hasZero = true;
    }
    // holes are nonempty sums: a nonterminal with a 0 base rule is a grammar
    // nonterminal (P, M, N), not a hole
    if (!hasAdd || hasZero) continue;
    if (pos.isNull() && blockingNtSigned(id, nt, 1)) pos = nt;
    else if (neg.isNull() && blockingNtSigned(id, nt, -1)) neg = nt;
  }
  Trace("witness-block") << "[MONO] lift holes: pos=" << pos << " neg=" << neg
                         << "\n";
}

// The holes of the signed grammar's cones: RP = nonempty sums of D and 1
// (has a 1 base rule), RM = nonempty sums of D (no constant base rule). Both
// are >= 0. With one hole only (N ::= P - P), it is used for both cones.
void SygusSolver::pickConeNts(Node id, Node& RP, Node& RM)
{
  RP = Node::null();
  RM = Node::null();
  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end()) return;
  NodeManager* nm = nodeManager();
  for (const Node& nt : itg->second.getNtSyms())
  {
    if (!nt.getType().isRealOrInt()) continue;
    bool hasAdd = false, hasZero = false, hasOne = false;
    Node zero = nm->mkConstRealOrInt(nt.getType(), Rational(0));
    Node one = nm->mkConstRealOrInt(nt.getType(), Rational(1));
    for (const Node& r : itg->second.getRulesFor(nt))
    {
      Node rr = r.getKind() == Kind::LAMBDA ? r[1] : r;
      if (rr.getKind() == Kind::ADD) hasAdd = true;
      if (rr == zero) hasZero = true;
      if (rr == one) hasOne = true;
    }
    if (!hasAdd || hasZero) continue;
    if (!blockingNtSigned(id, nt, 1)) continue;
    if (hasOne && RP.isNull()) RP = nt;
    else if (!hasOne && RM.isNull()) RM = nt;
  }
  // grammar N ::= P - P: a single hole R (nonempty sums of D and 1) serves both
  // cones, Up(t) adds it to the left sum and Down(t) to the right sum
  if (RM.isNull()) RM = RP;
  Trace("witness-block") << "[MONO] cone holes: RP=" << RP << " RM=" << RM
                         << "\n";
}

bool SygusSolver::addRulesToBlockingNt(Node id,
                                       Node nt,
                                       const std::vector<Node>& rules)
{
  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    return false;
  }
  SygusGrammar& g = itg->second;
  bool added = false;
  for (Node rule : rules)
  {
    if (rule.getKind() == Kind::LAMBDA)
    {
      rule = rule[1];
    }
    if (!rule.getType().isInstanceOf(nt.getType()))
    {
      continue;
    }
    const std::vector<Node>& cur = g.getRulesFor(nt);
    if (std::find(cur.begin(), cur.end(), rule) != cur.end())
    {
      continue;
    }
    Trace("witness-block2") << "[MONO] added rule " << rule << "\n";
    g.addRule(nt, rule);
    added = true;
  }
  if (!added)
  {
    return false;
  }
  SygusGrammar gcopy = g;
  TypeNode bt = gcopy.resolve(false);
  quantifiers::SygusUtils::setSygusBlockingType(id, bt);
  TypeNode bgg = quantifiers::SygusUtils::getSygusBlockingGeneratorType(id);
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

bool SygusSolver::blockUselessCandidate(Node id, Node sol)
{
  NodeManager* nm = nodeManager();

  if (options().quantifiers.sygusFilterSolMode
      != options::SygusFilterSolMode::WEAK)
  {
    return false;
  }

  const bool isLb =
      options().quantifiers.sygusBounds == options::SygusBounds::LB;
  const bool isUb =
      options().quantifiers.sygusBounds == options::SygusBounds::UB;
  const bool isDnf =
      options().quantifiers.sygusGrammarForm
      == options::SygusGrammarForm::DNF;
  const bool isCnf =
      options().quantifiers.sygusGrammarForm
      == options::SygusGrammarForm::CNF;

  if (!((isLb && isDnf) || (isUb && isCnf)))
  {
    Trace("witness-block")
        << "[ACC] skip useless-candidate block: incompatible mode\n";
    return false;
  }

  auto itg = d_blockingGrammars.find(id);
  if (itg == d_blockingGrammars.end())
  {
    Trace("witness-block") << "[ACC] no blocking grammar for " << id << "\n";
    return false;
  }

  const std::vector<Node>& nts = itg->second.getNtSyms();
  if (nts.size() < 2)
  {
    return false;
  }
  Node F = nts[0];
  Node C = nts[1];

  Node x = sol;
  if (x.getKind() == Kind::LAMBDA)
  {
    x = x[1];
  }
  // Do NOT rewrite: patterns must match the enumerator's syntax.
  if (x.getType().isRealOrInt())
  {
    // Real-valued bound: x is covered by (or equal to) the current bound
    return blockRealCandidate(id, x, /*failed=*/false);
  }
  if (!x.getType().isBoolean() || x == nm->mkConst(true)
      || x == nm->mkConst(false))
  {
    return false;
  }

  Trace("witness-block")
      << "[ACC] blocking useless candidate and its extensions: " << x << "\n";
  CRASH("blockUselessCandidate: " << x << " (F=" << F << ", C=" << C << ")");

  // CVC5_SYGUS_USELESS_ALONE: a covered candidate adds nothing, so neither does
  // any term containing it (LB: K = x AND ... => x => S; UB: S => x => x OR ...).
  // Excluding x removes it from the enumerator's pool, which already kills
  // x AND C, C AND x, x OR C, C OR x and every bigger term containing x, so the
  // four extension rules are redundant. x is also registered as a
  // generator-proof exclusion (the generator exception only protects failed
  // atoms). Requires: lifted (metric) atoms are NOT in the generator grammar.
  const bool alone = std::getenv("CVC5_SYGUS_USELESS_ALONE") != nullptr;
  bool changed = false;
  changed = addRuleToBlockingNt(id, F, x) || changed;
  if (alone)
  {
    if (quantifiers::SygusEnumeratorCallback::uselessTerms()
            .insert(x.toString())
            .second)
    {
      changed = true;
    }
    Trace("witness-block") << "[USELESS-ALONE] " << x
                           << " excluded alone (no extension rules)\n";
  }
  else
  {
    changed = addRuleToBlockingNt(id, F, nm->mkNode(Kind::AND, x, C)) || changed;
    changed = addRuleToBlockingNt(id, F, nm->mkNode(Kind::AND, C, x)) || changed;
    changed = addRuleToBlockingNt(id, F, nm->mkNode(Kind::OR, x, C)) || changed;
    changed = addRuleToBlockingNt(id, F, nm->mkNode(Kind::OR, C, x)) || changed;
  }

  // Monotone lifting: every lift K' of the covered candidate x is covered too
  // (LB: K' => x => S, UB: S => x => K'), so it gets the same five blocks.
  // Only for covered candidates: a lift of a FAILED candidate may be valid.
  if (std::getenv("CVC5_SYGUS_MONO") != nullptr)
  {
    Node Rpos, Rneg, RP, RM;
    pickLiftNts(id, Rpos, Rneg);
    pickConeNts(id, RP, RM);
    CoeffNts cn;
    if (std::getenv("CVC5_SYGUS_COEFF") != nullptr)
    {
      cn = collectCoeffNts(itg->second);
      Trace("witness-block") << "[COEFF] " << cn.size()
                             << " coefficient-range nonterminals\n";
    }
    if (!Rpos.isNull() || !Rneg.isNull() || !RP.isNull() || !RM.isNull()
        || !cn.empty())
    {
      std::vector<Node> lifts;
      collectMonoLifts(
          nm, x, 1, isLb ? -1 : 1, Rpos, Rneg, lifts, RP, RM, &cn);
      std::vector<Node> rules;
      for (const Node& k : lifts)
      {
        rules.push_back(k);
        if (alone) continue;  // pool removal of k covers its extensions
        rules.push_back(nm->mkNode(Kind::AND, k, C));
        rules.push_back(nm->mkNode(Kind::AND, C, k));
        rules.push_back(nm->mkNode(Kind::OR, k, C));
        rules.push_back(nm->mkNode(Kind::OR, C, k));
      }
      Trace("witness-block") << "[MONO] " << lifts.size() << " lifts of " << x
                             << " (" << rules.size() << " rules)\n";
      changed = addRulesToBlockingNt(id, F, rules) || changed;
    }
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

  CRASH("computeTerminalImplications: " << terminals.size() << " terminals "
        << terminals);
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
  // a certificate for the old conjecture says nothing about the new one
  d_certifiedOptimal = false;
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
  // Failed soundness candidates provide a TRUE witness. Thus only DNF/OR
  // preserves that witness for every wildcard completion.
  if (options().quantifiers.sygusFilterSolMode
          != options::SygusFilterSolMode::WEAK
      || options().quantifiers.sygusGrammarForm
             != options::SygusGrammarForm::DNF)
  {
    Trace("witness-block")
        << "[WB][CEX] skip failed-candidate block: requires weak + DNF\n";
    return false;
  }
  return addImpliedPatternRules(id, bad);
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

      //changed = addBadTerminalBlockingPatterns(id, t) || changed;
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
  CRASH("initializeBlockingGrammar: built SygusGrammar, #nts=" << nts.size());
  for (const Node& nt : nts)
  {
    CRASH("  nt " << nt << " : " << nt.getType() << " rules="
                  << res.first->second.getRulesFor(nt));
  }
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
    changed = addRuleToBlockingNt(id, F, r) || changed;
  };

  auto addC = [&](Node r) {
    changed = addRuleToBlockingNt(id, C, r) || changed;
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



// ---------------------------------------------------------------------------
// Real-valued bounds (pred_f returns Real/Int), e.g. Bonsai's metric bounds
//   LB: (<= (pred_f ...) E)   better = pointwise LARGER,   accumulate with max
//   UB: (<= E (pred_f ...))   better = pointwise SMALLER,  accumulate with min
//
// Blocking (CVC5_SYGUS_REAL_BLOCK). Blocking t in the top blocking nonterminal
// removes every term that contains t. If the grammar is increasing (every
// term >= 0 under the assumptions, every recursive rule a +), each such term
// u satisfies u >= t, so:
//   LB, t FAILED  (t > E in some model):  u >= t > E there, u fails too.
//   UB, t COVERED (t >= S everywhere):    u >= t >= S, u is useless too.
// Not blocked: LB covered and UB failed, since t can still be a summand of a
// better (LB) or valid (UB) term.
// ---------------------------------------------------------------------------
bool SygusSolver::realGrammarIsIncreasing(Node fn)
{
  auto itc = d_realIncCache.find(fn);
  if (itc != d_realIncCache.end())
  {
    return itc->second;
  }
  NodeManager* nm = nodeManager();
  TypeNode st = quantifiers::SygusUtils::getSygusType(fn);
  if (st.isNull())
  {
    return false;
  }
  Node bvl = quantifiers::SygusUtils::getOrMkSygusArgumentList(fn);
  std::vector<Node> vars;
  if (!bvl.isNull())
  {
    vars.insert(vars.end(), bvl.begin(), bvl.end());
  }
  SygusGrammar g(vars, st);
  std::unordered_set<Node> nts(g.getNtSyms().begin(), g.getNtSyms().end());
  auto containsNt = [&](Node n) {
    std::vector<Node> stk{n};
    while (!stk.empty())
    {
      Node cur = stk.back();
      stk.pop_back();
      if (nts.find(cur) != nts.end()) return true;
      for (const Node& c : cur) stk.push_back(c);
    }
    return false;
  };
  Node assump = getBodyAssumption();
  // is "assumptions AND t < 0" unsatisfiable?  (t over the synth formals)
  auto nonneg = [&](Node t) -> bool {
    Node tt = substituteFormalsToCallArgs(fn, t);
    Node q = nm->mkNode(
        Kind::LT, tt, nm->mkConstRealOrInt(tt.getType(), Rational(0)));
    if (!assump.isNull())
    {
      q = nm->mkNode(Kind::AND, assump, q);
    }
    if (!d_sygusVars.empty())
    {
      q = nm->mkNode(Kind::EXISTS,
                     nm->mkNode(Kind::BOUND_VAR_LIST, listToVector(d_sygusVars)),
                     q);
    }
    std::unique_ptr<SolverEngine> se;
    initializeSygusSubsolver(se, d_smtSolver.getAssertions());
    se->assertFormula(q);
    Result res = se->checkSat();
    if (res.getStatus() != Result::UNSAT)
    {
      Trace("witness-block") << "[REAL] not >= 0 under the assumptions: " << t
                             << " (" << res << ")\n";
      return false;
    }
    return true;
  };
  bool ok = true;
  for (const Node& nt : g.getNtSyms())
  {
    if (!nt.getType().isRealOrInt())
    {
      ok = false;
    }
    for (const Node& r : g.getRulesFor(nt))
    {
      if (!ok) break;
      if (nts.find(r) != nts.end()) continue;  // N -> M
      if (r.getKind() == Kind::ADD)
      {
        for (const Node& c : r)
        {
          if (nts.find(c) != nts.end()) continue;
          if (containsNt(c) || !nonneg(c)) ok = false;
        }
        continue;
      }
      // any other recursive rule (-, *, min, ite, ...) breaks u >= t
      if (containsNt(r) || !nonneg(r)) ok = false;
    }
  }
  Trace("witness-block") << "[REAL] grammar increasing (>= 0, only +): " << ok
                         << "\n";
  d_realIncCache[fn] = ok;
  return ok;
}

// Sandwich: is the rejected candidate t = a*DistMin + b*DistMax + c on the
// other side of the target for ALL inputs?
//   LB query (pred_f <= E):  exists. Phi /\ E > t(args)   unsat  => E <= t
//   UB query (E <= pred_f):  exists. Phi /\ t(args) > E   unsat  => t <= E
// t is rebuilt from its coefficients on the actual call arguments, so it does
// not matter which variables the candidate's body uses.
bool SygusSolver::sandwichIsOppositeBound(
    Node fn, const Node& tc, long a, long b, long c, bool isLb)
{
  NodeManager* nm = nodeManager();
  if (!d_sygusFunSymbols.empty()) fn = d_sygusFunSymbols[0];
  if (d_callArgs.empty() && !extractCallArgsForSynthFun(fn)) return false;
  Node phi = getBodyAssumption();
  if (phi.isNull()) return false;
  Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(fn);
  if (formals.isNull() || formals.getNumChildren() != d_callArgs.size())
    return false;
  // the distance applied to the call arguments (match variables by name,
  // falling back to position)
  auto onArgs = [&](const Node& app) -> Node {
    if (app.getKind() != Kind::APPLY_UF) return Node::null();
    std::vector<Node> ch{app.getOperator()};
    for (size_t j = 0; j < app.getNumChildren(); ++j)
    {
      const Node& v = app[j];
      size_t idx = j;
      for (size_t i = 0; i < formals.getNumChildren(); ++i)
      {
        if (formals[i] == v
            || (formals[i].hasName() && v.hasName()
                && formals[i].getName() == v.getName()))
        {
          idx = i;
          break;
        }
      }
      if (idx >= d_callArgs.size()) return Node::null();
      ch.push_back(d_callArgs[idx]);
    }
    return nm->mkNode(Kind::APPLY_UF, ch);
  };
  Node dmin = onArgs(tc[0][1]);
  Node dmax = onArgs(tc[1][1]);
  if (dmin.isNull() || dmax.isNull()) return false;
  Node tApp = nm->mkNode(
      Kind::ADD,
      nm->mkNode(Kind::MULT, nm->mkConstReal(Rational(a)), dmin),
      nm->mkNode(Kind::MULT, nm->mkConstReal(Rational(b)), dmax),
      nm->mkConstReal(Rational(c)));
  // target E: the other side of the synth-fun call (as in the witness rule)
  std::function<Node(Node)> findTarget = [&](Node n) -> Node {
    if (n.getKind() == Kind::FORALL) return findTarget(n[1]);
    if (n.getKind() == Kind::AND)
    {
      for (const Node& ch : n)
      {
        Node t = findTarget(ch);
        if (!t.isNull()) return t;
      }
      return Node::null();
    }
    Kind k = n.getKind();
    if ((k == Kind::LEQ || k == Kind::LT || k == Kind::GEQ || k == Kind::GT)
        && n.getNumChildren() == 2)
    {
      bool l = containsSynthFunCall(n[0], fn);
      bool r = containsSynthFunCall(n[1], fn);
      if (l == r) return Node::null();
      bool predSmall = (k == Kind::LEQ || k == Kind::LT) ? l : r;
      if (predSmall == isLb) return l ? n[1] : n[0];
    }
    return Node::null();
  };
  Node e;
  for (const Node& con : d_sygusConstraints)
  {
    e = findTarget(con);
    if (!e.isNull()) break;
  }
  if (e.isNull()) return false;
  Node bad = isLb ? nm->mkNode(Kind::GT, e, tApp) : nm->mkNode(Kind::GT, tApp, e);
  Node q = nm->mkNode(Kind::AND, phi, bad);
  std::vector<Node> qvars = listToVector(d_sygusVars);
  if (!qvars.empty())
  {
    q = nm->mkNode(Kind::EXISTS, nm->mkNode(Kind::BOUND_VAR_LIST, qvars), q);
  }
  std::unique_ptr<SolverEngine> se;
  initializeSygusSubsolver(se, d_smtSolver.getAssertions());
  se->assertFormula(q);
  Result r = se->checkSat();
  Trace("witness-block") << "[SANDWICH] is " << tApp << (isLb ? " >= " : " <= ")
                         << e << " for all inputs? " << r << "\n";
  return r.getStatus() == Result::UNSAT;
}

bool SygusSolver::blockRealCandidate(Node fn, Node t, bool failed)
{
  if (std::getenv("CVC5_SYGUS_REAL_BLOCK") == nullptr)
  {
    return false;
  }
  const bool isLb =
      options().quantifiers.sygusBounds == options::SygusBounds::LB;
  const bool isUb =
      options().quantifiers.sygusBounds == options::SygusBounds::UB;
  // Coefficient grammar (CVC5_SYGUS_COEFF): t = K1*DistMin + K2*DistMax + K3.
  // Same four cases as the signed grammar below, with the "for all" cones:
  //   LB failed / UB covered : Up(t)     LB covered / UB failed : Down(t)
  // The whole term is the candidate here (no Boolean context), so the cone,
  // including t itself, is blocked directly.
  if (std::getenv("CVC5_SYGUS_COEFF") != nullptr)
  {
    if (d_blockingGrammars.find(fn) == d_blockingGrammars.end()
        && !d_sygusFunSymbols.empty())
    {
      fn = d_sygusFunSymbols[0];
    }
    auto itgc = d_blockingGrammars.find(fn);
    Node tc = t.getKind() == Kind::LAMBDA ? t[1] : t;
    long ca, cb, cc;
    if (itgc != d_blockingGrammars.end()
        && !itgc->second.getNtSyms().empty() && decodeCoeffTerm(tc, ca, cb, cc))
    {
      const bool up = (isLb && failed) || (isUb && !failed);
      CoeffNts cn = collectCoeffNts(itgc->second);
      std::vector<Node> rules;
      coeffConePatterns(nodeManager(), tc, up, cn, rules);
      Trace("witness-block")
          << "[COEFF] blocking " << (up ? "Up" : "Down") << "(" << tc
          << ") of " << (failed ? "failed" : "covered") << " term (a=" << ca
          << ", b=" << cb << ", c=" << cc << "): " << rules.size()
          << " patterns, " << cn.size() << " range nonterminals\n";
      for (const Node& r : rules) Trace("witness-block2") << "    " << r << "\n";
      if (std::getenv("CVC5_SYGUS_SANDWICH") != nullptr)
      {
        // (s, b, c) with s = a + b: see sandwichPatterns
        const long v[3] = {ca + cb, cb, cc};
        SandwichState& st = sandwichState();
        bool upd = false;
        if (!failed)
        {
          // an accepted / covered candidate: it becomes S only if it is at
          // least as good as S everywhere (LB: >=, UB: <=, coefficient-wise)
          bool better = !st.haveSol;
          if (st.haveSol)
          {
            better = true;
            for (int i = 0; i < 3; ++i)
            {
              better = better && (isLb ? v[i] >= st.sol[i] : v[i] <= st.sol[i]);
            }
          }
          if (better)
          {
            st.haveSol = true;
            for (int i = 0; i < 3; ++i) st.sol[i] = v[i];
            upd = true;
            Trace("witness-block")
                << "[SANDWICH] solution corner S = (s=" << v[0] << ", b=" << v[1]
                << ", c=" << v[2] << ") from " << tc << "\n";
          }
        }
        else if (!st.haveOpp
                 && sandwichIsOppositeBound(fn, tc, ca, cb, cc, isLb))
        {
          st.haveOpp = true;
          for (int i = 0; i < 3; ++i) st.opp[i] = v[i];
          upd = true;
          Trace("witness-block")
              << "[SANDWICH] rejected " << tc << " is an "
              << (isLb ? "upper" : "lower")
              << " bound of the target for all inputs: corner (s=" << v[0]
              << ", b=" << v[1] << ", c=" << v[2] << ")\n";
        }
        if (upd)
        {
          const long* sol = st.haveSol ? st.sol : nullptr;
          const long* opp = st.haveOpp ? st.opp : nullptr;
          std::vector<Node> sw;
          sandwichPatterns(nodeManager(),
                           tc[0][1],
                           tc[1][1],
                           cn,
                           isLb ? sol : opp,
                           isLb ? opp : sol,
                           sw);
          Trace("witness-block") << "[SANDWICH] " << sw.size()
                                 << " box patterns\n";
          for (const Node& r : sw) Trace("witness-block2") << "    " << r << "\n";
          rules.insert(rules.end(), sw.begin(), sw.end());
        }
      }
      // General saturation step: remove the numbers that can no longer occur
      // in any unblocked candidate (see "Dead coefficient subterms").
      if (coeffDeadSubtermEnabled())
      {
        const Node gfn = d_sygusFunSymbols.empty() ? fn : d_sygusFunSymbols[0];
        TypeNode est = quantifiers::SygusUtils::getSygusType(gfn);
        bool shapeOk = false;
        if (!est.isNull() && est.isDatatype() && est.getDType().isSygus())
        {
          Node ebvl = quantifiers::SygusUtils::getOrMkSygusArgumentList(gfn);
          std::vector<Node> evars;
          if (!ebvl.isNull())
          {
            evars.insert(evars.end(), ebvl.begin(), ebvl.end());
          }
          SygusGrammar eg(evars, est);
          shapeOk = coeffGrammarIsAffineShape(eg);
        }
        if (shapeOk)
        {
          std::vector<Node> dead;
          coeffDeadSubtermRules(
              itgc->second, tc[0][1], tc[1][1], cn, rules, dead);
          for (const Node& r : dead)
          {
            Trace("witness-block2") << "    " << r << "\n";
          }
          rules.insert(rules.end(), dead.begin(), dead.end());
        }
        else
        {
          Trace("witness-block")
              << "[DEAD] enumeration grammar is not the affine coefficient "
                 "shape; no subterm is removed\n";
        }
      }
      return addRulesToBlockingNt(fn, itgc->second.getNtSyms()[0], rules);
    }
  }
  // Signed real grammar (CVC5_SYGUS_REAL_SIGNED): the grammar has N - N, so a
  // term t must never be blocked itself (t - u may be a better bound and is
  // built from t). Instead block the cones, matched modulo AC
  // (CVC5_SYGUS_AC_MATCH):
  //   LB failed  (t > goal somewhere)  : t + Rpos  (bigger terms fail too)
  //   UB covered (goal <= S <= t)      : t + Rpos  (bigger terms are covered)
  //   LB covered (t <= S)              : t + Rneg  (smaller terms are covered)
  //   UB failed  (t < goal somewhere)  : t + Rneg  (smaller terms fail too)
  // Rpos / Rneg are the >= 0 / <= 0 hole nonterminals of the blocking grammar.
  if (std::getenv("CVC5_SYGUS_REAL_SIGNED") != nullptr)
  {
    if (d_blockingGrammars.find(fn) == d_blockingGrammars.end()
        && !d_sygusFunSymbols.empty())
    {
      fn = d_sygusFunSymbols[0];
    }
    auto itg2 = d_blockingGrammars.find(fn);
    if (itg2 == d_blockingGrammars.end() || itg2->second.getNtSyms().empty())
    {
      return false;
    }
    if (t.getKind() == Kind::LAMBDA) t = t[1];
    if (!t.getType().isRealOrInt()) return false;
    const bool up = (isLb && failed) || (isUb && !failed);
    Node F2 = itg2->second.getNtSyms()[0];
    std::vector<Node> rules;
    // grammar N ::= P - M: the finite pattern set Up(t) / Down(t), t included
    // (an N-term is never a subterm, so blocking t itself is safe)
    Node RP, RM;
    pickConeNts(fn, RP, RM);
    if (!conePatterns(nodeManager(), t, up, RP, RM, /*includeSelf=*/true, rules))
    {
      // fallback (old signed grammar with N - N as a production): one cone
      // pattern with the >= 0 / <= 0 hole, never t itself
      Node Rpos, Rneg;
      pickLiftNts(fn, Rpos, Rneg);
      Node hole = up ? Rpos : Rneg;
      if (hole.isNull())
      {
        Trace("witness-block") << "[REAL] signed: no hole nonterminal; "
                                  "nothing blocked\n";
        return false;
      }
      rules.push_back(nodeManager()->mkNode(Kind::ADD, t, hole));
    }
    Trace("witness-block") << "[REAL] signed: blocking "
                           << (up ? "Up" : "Down") << "(" << t << ") of "
                           << (failed ? "failed" : "covered") << " term: "
                           << rules.size() << " patterns\n";
    for (const Node& r : rules) Trace("witness-block2") << "    " << r << "\n";
    return addRulesToBlockingNt(fn, F2, rules);
  }
  if (!((isLb && failed) || (isUb && !failed)))
  {
    return false;  // LB covered / UB failed: t may still be a useful summand
  }
  if (d_blockingGrammars.find(fn) == d_blockingGrammars.end()
      && !d_sygusFunSymbols.empty())
  {
    fn = d_sygusFunSymbols[0];  // grammars are keyed by the user-level symbol
  }
  auto itg = d_blockingGrammars.find(fn);
  if (itg == d_blockingGrammars.end() || itg->second.getNtSyms().empty())
  {
    return false;
  }
  if (t.getKind() == Kind::LAMBDA)
  {
    t = t[1];
  }
  if (!t.getType().isRealOrInt())
  {
    return false;
  }
  // Safety check (every term >= 0, only + rules) is OFF by default for now;
  // set CVC5_SYGUS_REAL_CHECK=1 to turn it back on.
  if (std::getenv("CVC5_SYGUS_REAL_CHECK") != nullptr
      && !realGrammarIsIncreasing(fn))
  {
    return false;
  }
  const std::vector<Node>& bnts = itg->second.getNtSyms();
  Node F = bnts[0];
  // The enumerator only checks the ROOT of each new term against the blocking
  // grammar, and t may already be in the pool (it was enumerated before it was
  // checked). So block t and every term with t as a summand: (+ t N), (+ N t),
  // where N is a blocking nonterminal generating all terms (a numeric
  // nonterminal other than F with a + rule). Right-nested sums such as
  // (+ c (+ t d)) are caught because (+ t d) itself is blocked when built.
  Node N;
  for (size_t i = 1; i < bnts.size(); ++i)
  {
    if (!bnts[i].getType().isRealOrInt()) continue;
    for (const Node& r : itg->second.getRulesFor(bnts[i]))
    {
      if (r.getKind() == Kind::ADD) N = bnts[i];
    }
  }
  std::vector<Node> rules{t};
  if (!N.isNull())
  {
    NodeManager* nm = nodeManager();
    rules.push_back(nm->mkNode(Kind::ADD, t, N));
    rules.push_back(nm->mkNode(Kind::ADD, N, t));
  }
  else
  {
    Trace("witness-block") << "[REAL] WARNING: no blocking nonterminal with a + "
                              "rule; only t itself is blocked\n";
  }
  Trace("witness-block") << "[REAL] blocking " << (failed ? "failed" : "covered")
                         << " term " << t << " and (+ t N), (+ N t), N = " << N
                         << "\n";
  return addRulesToBlockingNt(fn, F, rules);
}

bool SygusSolver::noteFailedSynthSolution(
    const std::map<Node, Node>& solMap,
    const std::vector<Node>& cexInputVars,
    const std::vector<Node>& cexValues)
{
  // Counterexample values are intentionally unused in the minimal mode.
  (void)cexInputVars;
  (void)cexValues;

  if (options().quantifiers.sygusFilterSolMode
      != options::SygusFilterSolMode::WEAK)
  {
    Trace("witness-block")
        << "[WB] failed-candidate blocking requires "
        << "--sygus-filter-sol=weak\n";
    return false;
  }

  const bool isLb =
      options().quantifiers.sygusBounds == options::SygusBounds::LB;
  const bool isUb =
      options().quantifiers.sygusBounds == options::SygusBounds::UB;

  const bool isDnf =
      options().quantifiers.sygusGrammarForm
      == options::SygusGrammarForm::DNF;
  const bool isCnf =
      options().quantifiers.sygusGrammarForm
      == options::SygusGrammarForm::CNF;

  if (!((isLb && isDnf) || (isUb && isCnf)))
  {
    Trace("witness-block")
        << "[WB] incompatible bound/grammar combination\n"
        << "  bound   = " << options().quantifiers.sygusBounds << "\n"
        << "  grammar = " << options().quantifiers.sygusGrammarForm << "\n";
    return false;
  }

  bool changed = false;

  for (const auto& sv : solMap)
  {
    Node fn = sv.first;
    Node failed = sv.second;

    if (failed.getKind() == Kind::LAMBDA)
    {
      failed = failed[1];
    }
    //failed = rewrite(failed);

    if (failed.getType().isRealOrInt())
    {
      // Real-valued bound: see blockRealCandidate
      changed = blockRealCandidate(fn, failed, /*failed=*/true) || changed;
      continue;
    }

    Trace("witness-block")
        << "[WB] failed candidate\n"
        << "  fn        = " << fn << "\n"
        << "  candidate = " << failed << "\n"
        << "  bound     = "
        << (isLb ? "LB" : "UB") << "\n"
        << "  grammar   = "
        << (isDnf ? "DNF" : "CNF") << "\n";

    changed = addImpliedPatternRules(fn, failed) || changed;
  }

  Trace("witness-block")
      << "[WB] failed-candidate blocks changed=" << changed << "\n";

  return changed;
}


// bool SygusSolver::noteFailedSynthSolution(
//     const std::map<Node, Node>& solMap,
//     const std::vector<Node>& cexInputVars,
//     const std::vector<Node>& cexValues)
// {
//   NodeManager* nm = nodeManager();
//   Trace("witness-block")
//       << "[WB][CEX] noteFailedSynthSolution\n"
//       << "  solutions = " << solMap.size() << "\n"
//       << "  cex input vars = " << cexInputVars << "\n"
//       << "  cex values     = " << cexValues << "\n";

//   if (cexInputVars.size() != cexValues.size())
//   {
//     Trace("witness-block") << "[WB][CEX] size mismatch; refusing block\n";
//     return false;
//   }
//   if (options().quantifiers.sygusFilterSolMode
//           != options::SygusFilterSolMode::WEAK
//       || options().quantifiers.sygusGrammarForm
//              != options::SygusGrammarForm::DNF)
//   {
//     Trace("witness-block")
//         << "[WB][CEX] true counterexample blocking requires weak + DNF\n";
//     return false;
//   }

//   bool changed = false;
//   for (const auto& sv : solMap)
//   {
//     Node fn = sv.first;
//     Node failed = sv.second;
//     if (failed.getKind() == Kind::LAMBDA) failed = failed[1];
//     failed = rewrite(failed);

//     Trace("witness-block") << "[WB][CEX] failed candidate for " << fn
//                             << " = " << failed << "\n";

//     std::map<Node, Node> cexMap;
//     for (size_t i = 0; i < cexInputVars.size(); ++i)
//     {
//       cexMap[cexInputVars[i]] = cexValues[i];
//     }
//     d_failedCounterexampleModels[fn].push_back(cexMap);
//     Trace("witness-block")
//         << "[WB][CEX] stored model #"
//         << d_failedCounterexampleModels[fn].size() << " for " << fn
//         << ": " << cexMap << "\n";

//     // The verifier produced this model for the failed candidate, so the
//     // candidate itself is known true on the witness. Add its OR-extension.
//     changed = addBadTerminalBlockingPatterns(fn, failed) || changed;

//     auto itg = d_blockingGrammars.find(fn);
//     if (itg == d_blockingGrammars.end())
//     {
//       Trace("witness-block") << "[WB][CEX] no grammar for terminal evaluation\n";
//       continue;
//     }
//     SygusGrammar& g = itg->second;
//     const std::vector<Node>& nts = g.getNtSyms();
//     if (nts.size() < 2) continue;
//     Node F = nts[0];
//     Node C = nts[1];

//     std::unordered_set<Node> ntSet;
//     for (const Node& nt : nts) ntSet.insert(nt);
//     auto containsNt = [&](Node n) {
//       std::vector<Node> stack{n};
//       while (!stack.empty())
//       {
//         Node cur = stack.back();
//         stack.pop_back();
//         if (ntSet.find(cur) != ntSet.end()) return true;
//         for (const Node& ch : cur) stack.push_back(ch);
//       }
//       return false;
//     };

//     std::vector<Node> trueTerms;
//     std::unordered_set<Node> seen;
//     for (const Node& nt : nts)
//     {
//       for (const Node& raw : g.getRulesFor(nt))
//       {
//         if (!raw.getType().isBoolean() || containsNt(raw)) continue;
//         Node termFormal = rewrite(raw);
//         if (termFormal == nm->mkConst(true)
//             || termFormal == nm->mkConst(false)) continue;
//         if (!seen.insert(termFormal).second) continue;

//         // Map the grammar term through all three representations:
//         //
//         //   synth formals (x,y)
//         //        -> actual call arguments (bounding_volume_a,b)
//         //        -> concrete values from the verifier counterexample.
//         //
//         // IMPORTANT: cexValues is indexed by d_innerVars/d_innerSks, but
//         // termActual contains d_innerVars, not d_innerSks. Thus the caller
//         // must pass d_innerVars as cexInputVars.
//         Node termActual = substituteFormalsToCallArgs(fn, termFormal);
//         Node termConcrete = termActual.substitute(
//             cexInputVars.begin(),
//             cexInputVars.end(),
//             cexValues.begin(),
//             cexValues.end());
//         termConcrete = rewrite(termConcrete);

//         Trace("witness-block")
//             << "[WB][CEX][EVAL] formal   = " << termFormal << "\n"
//             << "[WB][CEX][EVAL] actual   = " << termActual << "\n"
//             << "[WB][CEX][EVAL] concrete = " << termConcrete << "\n";

//         Node evaluated = termConcrete;

//         // Defined predicates are not guaranteed to unfold in rewrite().
//         // If the ground term is still non-constant, determine its Boolean
//         // value using two ground satisfiability checks.
//         if (evaluated != nm->mkConst(true)
//             && evaluated != nm->mkConst(false))
//         {
//           std::unique_ptr<SolverEngine> seTrue;
//           initializeSygusSubsolver(seTrue, d_smtSolver.getAssertions());
//           seTrue->assertFormula(termConcrete);
//           Result rTrue = seTrue->checkSat();

//           std::unique_ptr<SolverEngine> seFalse;
//           initializeSygusSubsolver(seFalse, d_smtSolver.getAssertions());
//           Node notConcrete =
//               rewrite(nm->mkNode(Kind::NOT, termConcrete));
//           seFalse->assertFormula(notConcrete);
//           Result rFalse = seFalse->checkSat();

//           Trace("witness-block")
//               << "[WB][CEX][EVAL] SAT(term)    = " << rTrue << "\n"
//               << "[WB][CEX][EVAL] SAT(notterm) = " << rFalse << "\n";

//           if (rTrue.getStatus() == Result::SAT
//               && rFalse.getStatus() == Result::UNSAT)
//           {
//             evaluated = nm->mkConst(true);
//           }
//           else if (rTrue.getStatus() == Result::UNSAT
//                    && rFalse.getStatus() == Result::SAT)
//           {
//             evaluated = nm->mkConst(false);
//           }
//           else
//           {
//             Trace("witness-block")
//                 << "[WB][CEX][EVAL] unresolved/ambiguous ground value; "
//                 << "skipping terminal " << termFormal << "\n";
//             continue;
//           }
//         }

//         Trace("witness-block")
//             << "[WB][CEX][EVAL] final value = " << evaluated << "\n";

//         if (evaluated == nm->mkConst(true))
//         {
//           trueTerms.push_back(termFormal);
//         }
//       }
//     }

//     Trace("witness-block") << "[WB][CEX] true grammar terminals ("
//                             << trueTerms.size() << ") = " << trueTerms << "\n";

//     auto addTop = [&](Node t) {
//       t = rewrite(t);
//       bool c = addRuleToBlockingNt(fn, F, t);
//       Trace("witness-block") << "[WB][CEX] "
//                               << (c ? "added " : "already had ") << t << "\n";
//       changed = c || changed;
//     };

//     for (const Node& t : trueTerms)
//     {
//       addTop(t);
//       addTop(nm->mkNode(Kind::OR, t, C));
//       addTop(nm->mkNode(Kind::OR, C, t));
//     }

//     // A and B true on the same model implies A AND B is true there.
//     for (size_t i = 0; i < trueTerms.size(); ++i)
//     {
//       for (size_t j = i + 1; j < trueTerms.size(); ++j)
//       {
//         Node pair = rewrite(nm->mkNode(Kind::AND, trueTerms[i], trueTerms[j]));
//         Trace("witness-block") << "[WB][CEX][PAIR] true pair = " << pair
//                                 << "\n";
//         addTop(pair);
//         addTop(nm->mkNode(Kind::OR, pair, C));
//         addTop(nm->mkNode(Kind::OR, C, pair));
//       }
//     }
//   }
//   Trace("witness-block") << "[WB][CEX] changed=" << changed << "\n";
//   return changed;
// }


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

  //rule = rewrite(rule);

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

  CRASH("addRuleToBlockingNt: nt=" << nt << " rule=" << rule);
  g.addRule(nt, rule);

  Trace("failed-debug3")
    << "[DBG addRule BEFORE resolve]\n"
    << "  id      = " << id << "\n"
    << "  nt      = " << nt << " : " << nt.getType() << "\n"
    << "  rule    = " << rule << " : " << rule.getType() << "\n";

SygusGrammar gcopy = g;

Trace("failed-debug") << "[DBG addRule calling resolve]\n";

TypeNode bt = gcopy.resolve(false);
CRASH("addRuleToBlockingNt: resolve ok");

Trace("failed-debug")
    << "[DBG addRule AFTER resolve]\n"
    << "  bt = " << bt << "\n";



  quantifiers::SygusUtils::setSygusBlockingType(id, bt);

  TypeNode bgg =
      quantifiers::SygusUtils::getSygusBlockingGeneratorType(id);

  CRASH("addRuleToBlockingNt: updateBlockingType (subsolver="
        << (d_subsolver ? "yes" : "NULL") << ", generator null="
        << bgg.isNull() << ")");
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
  CRASH("addRuleToBlockingNt: done");

  return true;
}

void SygusSolver::refreshBlockingGrammarTypes()
{
  for (const auto& bg : d_blockingGrammars)
  {
    Node fn = bg.first;
    SygusGrammar gcopy = bg.second;
    CRASH("refreshBlockingGrammarTypes: resolving for " << fn);
    TypeNode bt = gcopy.resolve(false);
    CRASH("refreshBlockingGrammarTypes: resolved " << bt);
    quantifiers::SygusUtils::setSygusBlockingType(fn, bt);
    Trace("failed-debug")
        << "[SyGuS] Refreshed blocking grammar type for "
        << fn << " to " << bt << "\n";
  }
}


void SygusSolver::consumeNewFailedSynthSolutions()
{
  // Counterexample models are now forwarded immediately by SynthConjecture.
  // The legacy failed-solution queue contains formulas but not the model that
  // justified them, so it must not be used for witness-preserving blocking.
  Trace("witness-block")
      << "[WB][CEX] legacy failed-solution consumer disabled; "
      << "waiting for direct formula+model notifications\n";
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


// ---------------------------------------------------------------------------
// Witness-completion stopping rule (CVC5_SYGUS_WITNESS_STOP), see the header.
//
// Soundness (Bool lb; the other three are analogous): let L be any valid lower
// bound over the visible variables and M any model of Phi where S is false.
// The query being unsat means W turns M into a model of Phi with the same
// visible values where the goal is false. L is valid, so L is false there,
// and L only reads visible values, so L is false in M. Hence L => S: no
// formula over the visible variables is a weaker valid lower bound.
// ---------------------------------------------------------------------------
// ---------------------------------------------------------------------------
// Point witnesses (CVC5_SYGUS_WITNESS_POINT).
//
// The witness theorem only needs, for every input where S is false (lb) /
// true (ub), SOME legal hidden shape that breaks (lb) / satisfies (ub) the
// goal. Besides the box (hidden g := V_g) we try tiny shapes
//   pt(p) = (I = {p}, B = {}, E = U \ {p})
// at a fresh point p of an open region R, guarded by  R != {} => p in R
// (never p in R alone: unsound when R can be empty). The check is one
// quantifier-free query over all witnesses at once:
//   lb: Phi /\ not S /\ guards /\ AND_W not( Phi[W] /\ not goal[W] )  unsat?
//   ub: Phi /\ S     /\ guards /\ AND_W not( Phi[W] /\     goal[W] )  unsat?
// Witnesses: the box (h := V_h) and small witnesses derived from the interior
// column of the 9IM of (o, h). With R_I = I(V_h) /\ I(o), R_E = I(V_h) /\ E(o):
//   in  (pattern 100): pt{p_I}, p_I in R_I    tiny ball inside o
//   out (pattern 001): pt{p_E}, p_E in R_E    tiny ball outside o
// where pt{P} = (I = P, B = {}, E = U \ P). (The mixed patterns 101 / 111 add
// nothing on our benchmarks and are left out.) One hidden shape h (other
// visible shape o): box, in, out. Two hidden shapes h1, h2 (boxes V1, V2): box;
// h2 in/out w.r.t. V1 with h1 := V1; h1 in/out w.r.t. V2 with h2 := V2; both
// small: same point (q in I(V1) /\ I(V2)) or apart (p' in I(V2) \ {p}).
// Real geometry: R_I, R_E are open, so tiny balls fit; a tiny ball lies entirely
// inside or outside o, so all 9IM entries agree with the abstract witness.
// Only for topological goals (no Real subterm). Phi is then restricted to its
// conjuncts without Real subterms (the topology axioms): the metric axioms
// instantiated on pt(p) would only constrain uninterpreted distance values;
// a real tiny ball has real distances that satisfy them. No set.card is used,
// so unsat still holds for infinite (real) models.
// Returns the query (without the existential closure), or null when not
// applicable. Fills pointVars (fresh points) and names (witnesses tried).
// ---------------------------------------------------------------------------
static bool hasRealSubterm(Node n)
{
  std::vector<Node> stk{n};
  std::unordered_set<Node> seen;
  while (!stk.empty())
  {
    Node cur = stk.back();
    stk.pop_back();
    if (!seen.insert(cur).second) continue;
    if (cur.getType().isRealOrInt()) return true;
    for (const Node& c : cur) stk.push_back(c);
  }
  return false;
}

Node SygusSolver::pointWitnessQuery(Node phi,
                                    Node goal,
                                    Node sApp,
                                    bool isLb,
                                    const std::vector<Node>& from,
                                    const std::vector<Node>& to,
                                    std::vector<Node>& pointVars,
                                    std::vector<std::string>& names)
{
  NodeManager* nm = nodeManager();
  if (hasRealSubterm(goal) || (from.size() != 1 && from.size() != 2))
  {
    return Node::null();
  }
  // the Geometry datatype: one constructor with fields I, B, E of type Set(P)
  TypeNode gt = from[0].getType();
  if (!gt.isDatatype()) return Node::null();
  const DType& dt = gt.getDType();
  if (dt.getNumConstructors() != 1 || dt[0].getNumArgs() != 3)
  {
    return Node::null();
  }
  int iI = -1, iB = -1, iE = -1;
  for (size_t j = 0; j < 3; ++j)
  {
    const std::string nmj = dt[0][j].getName();
    if (nmj == "I") iI = static_cast<int>(j);
    if (nmj == "B") iB = static_cast<int>(j);
    if (nmj == "E") iE = static_cast<int>(j);
  }
  if (iI < 0 || iB < 0 || iE < 0) return Node::null();
  TypeNode st = dt[0][iI].getRangeType();
  if (!st.isSet()) return Node::null();
  TypeNode ptype = st.getSetElementType();
  Node empty = nm->mkConst(EmptySet(st));
  auto sel = [&](int j, Node g) {
    return nm->mkNode(Kind::APPLY_SELECTOR, dt[0][j].getSelector(), g);
  };
  auto I = [&](Node g) { return sel(iI, g); };
  auto E = [&](Node g) { return sel(iE, g); };
  auto inter = [&](Node x, Node y) { return nm->mkNode(Kind::SET_INTER, x, y); };
  // U = I(V) u B(V) u E(V) for any valid geometry V (here the first box)
  Node univ = nm->mkNode(Kind::SET_UNION,
                         I(to[0]),
                         nm->mkNode(Kind::SET_UNION, sel(iB, to[0]), E(to[0])));
  // pt{P}: interior P (a union of singletons), empty boundary
  auto ptSet = [&](const std::vector<Node>& ps) {
    Node s = nm->mkNode(Kind::SET_SINGLETON, ps[0]);
    for (size_t i = 1; i < ps.size(); ++i)
    {
      s = nm->mkNode(Kind::SET_UNION, s, nm->mkNode(Kind::SET_SINGLETON, ps[i]));
    }
    std::vector<Node> args(3);
    args[iI] = s;
    args[iB] = empty;
    args[iE] = nm->mkNode(Kind::SET_MINUS, univ, s);
    std::vector<Node> ch{dt[0].getConstructor()};
    ch.insert(ch.end(), args.begin(), args.end());
    return nm->mkNode(Kind::APPLY_CONSTRUCTOR, ch);
  };
  auto pt = [&](Node p) { return ptSet({p}); };
  std::vector<Node> guards;
  auto fresh = [&](Node region) {
    Node p = nm->mkBoundVar("pw" + std::to_string(pointVars.size()), ptype);
    pointVars.push_back(p);
    guards.push_back(nm->mkNode(Kind::IMPLIES,
                                region.eqNode(empty).notNode(),
                                nm->mkNode(Kind::SET_MEMBER, p, region)));
    return p;
  };
  // the witnesses: replacements for `from`, in the same order
  std::vector<std::vector<Node>> ws;
  // the small witnesses of a hidden shape inside box vh, relative to the
  // shape o: in (tiny ball inside o) and out (tiny ball outside o)
  auto small = [&](Node vh, Node o, const std::string& tag,
                   std::vector<std::pair<std::string, Node>>& out) {
    out.push_back({tag + "in", pt(fresh(inter(I(vh), I(o))))});
    out.push_back({tag + "out", pt(fresh(inter(I(vh), E(o))))});
  };
  if (from.size() == 1)
  {
    Node vh = to[0];
    Node o;  // the other (visible) shape: the call argument that is not V_h
    for (const Node& c : d_callArgs)
    {
      if (c != vh && c.getType() == gt) o = c;
    }
    if (o.isNull()) return Node::null();
    ws.push_back({vh});
    names.push_back("box");
    std::vector<std::pair<std::string, Node>> sm;
    small(vh, o, "", sm);
    for (const auto& w : sm)
    {
      ws.push_back({w.second});
      names.push_back(w.first);
    }
  }
  else
  {
    Node v1 = to[0], v2 = to[1];
    ws.push_back({v1, v2});
    names.push_back("box");
    // one shape small w.r.t. the other's box, the other := its box
    std::vector<std::pair<std::string, Node>> sm2, sm1;
    small(v2, v1, "2", sm2);
    for (const auto& w : sm2)
    {
      ws.push_back({v1, w.second});
      names.push_back(w.first);
    }
    small(v1, v2, "1", sm1);
    for (const auto& w : sm1)
    {
      ws.push_back({w.second, v2});
      names.push_back(w.first);
    }
    // both small: the same point, or two different points
    Node q = pt(fresh(inter(I(v1), I(v2))));
    ws.push_back({q, q});
    names.push_back("same");
    Node p1 = fresh(I(v1));
    Node p2 = fresh(nm->mkNode(
        Kind::SET_MINUS, I(v2), nm->mkNode(Kind::SET_SINGLETON, p1)));
    ws.push_back({pt(p1), pt(p2)});
    names.push_back("apart");
  }
  // Phi restricted to its topological conjuncts
  std::vector<Node> conj, stk{phi};
  while (!stk.empty())
  {
    Node cur = stk.back();
    stk.pop_back();
    if (cur.getKind() == Kind::AND)
    {
      for (const Node& c : cur) stk.push_back(c);
    }
    else if (!hasRealSubterm(cur))
    {
      conj.push_back(cur);
    }
  }
  Node phiT = conj.empty() ? nm->mkConst(true) : nm->mkAnd(conj);
  std::vector<Node> parts{phiT, isLb ? sApp.notNode() : sApp};
  parts.insert(parts.end(), guards.begin(), guards.end());
  for (const std::vector<Node>& w : ws)
  {
    Node phiW = phiT.substitute(from.begin(), from.end(), w.begin(), w.end());
    Node goalW = goal.substitute(from.begin(), from.end(), w.begin(), w.end());
    parts.push_back(
        nm->mkNode(Kind::AND, phiW, isLb ? goalW.notNode() : goalW).notNode());
  }
  return nm->mkAnd(parts);
}

bool SygusSolver::witnessCertifiesOptimal(Node fn, Node sol)
{
  NodeManager* nm = nodeManager();
  const bool isLb =
      options().quantifiers.sygusBounds == options::SygusBounds::LB;
  const bool isUb =
      options().quantifiers.sygusBounds == options::SygusBounds::UB;
  if (!isLb && !isUb)
  {
    return false;
  }
  if (!d_sygusFunSymbols.empty())
  {
    fn = d_sygusFunSymbols[0];  // constraints use the user-level symbol
  }
  if (d_callArgs.empty() && !extractCallArgsForSynthFun(fn))
  {
    Trace("witness-stop") << "[WITNESS] no call arguments; skip\n";
    return false;
  }
  Node phi = getBodyAssumption();
  if (phi.isNull())
  {
    return false;
  }

  // visible variables = the variables in the call arguments
  std::unordered_set<Node> visible;
  for (const Node& c : d_callArgs)
  {
    expr::getVariables(c, visible);
  }

  // witness W = { g := Vg } for hidden g with visible bounding volume Vg
  std::vector<Node> from, to;
  auto addPair = [&](Node vg, Node g) {
    if (g.isVar() && vg.isVar() && visible.find(g) == visible.end()
        && visible.find(vg) != visible.end()
        && std::find(from.begin(), from.end(), g) == from.end())
    {
      from.push_back(g);
      to.push_back(vg);
    }
  };
  {
    std::vector<Node> stk{phi};
    std::unordered_set<Node> seen;
    while (!stk.empty())
    {
      Node cur = stk.back();
      stk.pop_back();
      if (!seen.insert(cur).second) continue;
      if (cur.getKind() == Kind::APPLY_UF && cur.getNumChildren() == 2
          && cur.getOperator().hasName()
          && cur.getOperator().getName() == "is_bounding_volume")
      {
        addPair(cur[0], cur[1]);  // is_bounding_volume(Vg, g)
      }
      for (const Node& c : cur) stk.push_back(c);
    }
  }
  if (from.empty())
  {
    // fallback (if define-funs were already expanded): bounding_volume_X <-> X
    std::vector<Node> svars = listToVector(d_sygusVars);
    for (const Node& vg : svars)
    {
      if (!vg.hasName()) continue;
      const std::string nvg = vg.getName();
      const std::string pre = "bounding_volume_";
      if (nvg.rfind(pre, 0) != 0) continue;
      for (const Node& g : svars)
      {
        if (g.hasName() && g.getName() == nvg.substr(pre.size()))
        {
          addPair(vg, g);
        }
      }
    }
  }
  if (from.empty())
  {
    Trace("witness-stop") << "[WITNESS] no hidden shape with a visible bounding "
                             "volume; skip\n";
    return false;
  }

  // S on the actual call arguments
  Node sApp;
  if (sol.getKind() == Kind::LAMBDA)
  {
    std::vector<Node> ch{sol};
    ch.insert(ch.end(), d_callArgs.begin(), d_callArgs.end());
    sApp = rewrite(nm->mkNode(Kind::APPLY_UF, ch));
  }
  else
  {
    sApp = substituteFormalsToCallArgs(fn, sol);
  }
  Node phiW = phi.substitute(from.begin(), from.end(), to.begin(), to.end());

  Node q;
  // fresh points of the point witnesses, existentially closed with the sygus
  // variables below
  std::vector<Node> pointVars;
  std::vector<std::string> witnessNames;
  if (sApp.getType().isBoolean())
  {
    Node goal = isLb ? extractGoalForSynthFun(fn)
                     : extractAntecedentForSynthFun(fn);
    if (goal.isNull())
    {
      Trace("witness-stop") << "[WITNESS] no goal found; skip\n";
      return false;
    }
    if (std::getenv("CVC5_SYGUS_WITNESS_POINT") != nullptr)
    {
      q = pointWitnessQuery(
          phi, goal, sApp, isLb, from, to, pointVars, witnessNames);
    }
  }
  if (!q.isNull())
  {
    // point-witness query built (Bool bound, topological goal)
  }
  else if (sApp.getType().isBoolean())
  {
    Node goal = isLb ? extractGoalForSynthFun(fn)
                     : extractAntecedentForSynthFun(fn);
    Node goalW =
        goal.substitute(from.begin(), from.end(), to.begin(), to.end());
    if (isLb)
    {
      q = nm->mkNode(Kind::AND,
                     phi,
                     sApp.notNode(),
                     nm->mkNode(Kind::AND, phiW, goalW.notNode()).notNode());
    }
    else
    {
      q = nm->mkNode(Kind::AND,
                     phi,
                     sApp,
                     nm->mkNode(Kind::AND, phiW, goalW).notNode());
    }
  }
  else
  {
    // Real bound: E is the other side of (<= (pred_f ...) E) [lb] or
    // (<= E (pred_f ...)) [ub] (also >=, <, >)
    std::function<Node(Node)> findTarget = [&](Node n) -> Node {
      if (n.getKind() == Kind::FORALL) return findTarget(n[1]);
      if (n.getKind() == Kind::AND)
      {
        for (const Node& c : n)
        {
          Node t = findTarget(c);
          if (!t.isNull()) return t;
        }
        return Node::null();
      }
      Kind k = n.getKind();
      if ((k == Kind::LEQ || k == Kind::LT || k == Kind::GEQ || k == Kind::GT)
          && n.getNumChildren() == 2)
      {
        bool l = containsSynthFunCall(n[0], fn);
        bool r = containsSynthFunCall(n[1], fn);
        if (l == r) return Node::null();
        // is pred_f on the small side?  small side => it is a lower bound
        bool predSmall = (k == Kind::LEQ || k == Kind::LT) ? l : r;
        if (predSmall == isLb) return l ? n[1] : n[0];
      }
      return Node::null();
    };
    Node e;
    for (const Node& c : d_sygusConstraints)
    {
      e = findTarget(c);
      if (!e.isNull()) break;
    }
    if (e.isNull())
    {
      Trace("witness-stop") << "[WITNESS] no bounded expression E found; skip\n";
      return false;
    }
    Node eW = e.substitute(from.begin(), from.end(), to.begin(), to.end());
    Node attained = nm->mkNode(isLb ? Kind::LEQ : Kind::GEQ, eW, sApp);
    q = nm->mkNode(
        Kind::AND, phi, nm->mkNode(Kind::AND, phiW, attained).notNode());
  }
  {
    std::vector<Node> qvars = listToVector(d_sygusVars);
    qvars.insert(qvars.end(), pointVars.begin(), pointVars.end());
    if (!qvars.empty())
    {
      q = nm->mkNode(
          Kind::EXISTS, nm->mkNode(Kind::BOUND_VAR_LIST, qvars), q);
    }
  }
  std::unique_ptr<SolverEngine> se;
  initializeSygusSubsolver(se, d_smtSolver.getAssertions());
  se->assertFormula(q);
  Result r = se->checkSat();
  std::stringstream ws;
  for (size_t i = 0; i < from.size(); ++i)
  {
    ws << (i ? ", " : "") << from[i] << " := " << to[i];
  }
  if (!witnessNames.empty())
  {
    ws << "; point witnesses tried:";
    for (const std::string& w : witnessNames) ws << " " << w;
  }
  Trace("witness-stop") << "[WITNESS] " << (isLb ? "LB" : "UB") << " S = "
                        << sApp << "  W = {" << ws.str() << "}  query: " << r
                        << (r.getStatus() == Result::UNSAT
                                ? "  => S CERTIFIED OPTIMAL"
                                : "  (inconclusive)")
                        << "\n";
  return r.getStatus() == Result::UNSAT;
}

SynthResult SygusSolver::checkSynth(bool isNext)
{
  Trace("smt-help") << "SygusSolver::checkSynth" << std::endl;
  CRASH("checkSynth enter isNext=" << isNext << " #prev=" << d_prevSolutions.size()
        << " stale=" << d_sygusConjectureStale.get());
  if (isNext && d_certifiedOptimal)
  {
    Trace("witness-stop") << "[WITNESS] previous bound certified optimal; "
                             "no better solution exists\n";
    return SynthResult(SynthResult::NO_SOLUTION);
  }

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
    CRASH("checkSynth: stale, refreshBlockingGrammarTypes");
    refreshBlockingGrammarTypes();
    CRASH("checkSynth: refresh done");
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
        CRASH("checkSynth: goal for " << fn << " = " << goal);

        if (!goal.isNull() && extractCallArgsForSynthFun(fn))
        {
          CRASH("checkSynth: callArgs = " << d_callArgs
                << ", computeTerminalImplications");
          computeTerminalImplications(fn);
          CRASH("checkSynth: addGoalContradictingTerminalBlocks");
          addGoalContradictingTerminalBlocks(fn, goal);
          CRASH("checkSynth: terminal pruning done");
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
    CRASH("checkSynth: mkSygusConjecture, #nontrivial=" << ntrivSynthFuns.size());
    if (!ntrivSynthFuns.empty())
    {
      body = quantifiers::SygusUtils::mkSygusConjecture(
          nodeManager(), ntrivSynthFuns, body);
    }
    CRASH("checkSynth: conjecture built");
    Trace("smt-debug-final") << "...constructed forall " << body << std::endl;

    Trace("smt") << "Check synthesis conjecture: " << body << std::endl;

    d_sygusConjectureStale = false;

    d_conj = body;

    // if we are using a subsolver, initialize it now
    if (usingSygusSubsolver())
    {
      // we generate a new solver engine to do the SyGuS query
      Assertions& as = d_smtSolver.getAssertions();
      CRASH("checkSynth: initializeSygusSubsolver (main)");
      initializeSygusSubsolver(d_subsolver, as);

      // store the pointer (context-dependent)
      d_subsolverCd = d_subsolver.get();

      // also assert the internal SyGuS conjecture
      CRASH("checkSynth: assertFormula(conjecture)");
      d_subsolver->assertFormula(d_conj);
      // The new subsolver's SynthConjecture has no parent yet (the
      // setSygusSolver call above went to the old subsolver), so the first
      // failed candidate would not be forwarded for blocking.
      if (std::getenv("CVC5_SYGUS_EVAL_FAIL") != nullptr)
      {
        d_subsolver->setSygusSolver(this);
      }
      CRASH("checkSynth: subsolver ready");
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
    CRASH("checkSynth: subsolver checkSat (enumerator runs inside this)");
    r = d_subsolver->checkSat();
    CRASH("checkSynth: subsolver checkSat returned " << r);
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

  // --------------------------------------------------------------------------
  // Keep asking the existing SyGuS engine for candidates until one is a
  // monotonic improvement over the previously returned bound.
  //
  // LB: previous => new
  // UB: new => previous
  // --------------------------------------------------------------------------
  while (true)
  {
    sol_map.clear();

    CRASH("checkSynth loop: getSynthSolutionsRaw");
    if (!getSynthSolutionsRaw(sol_map))
    {
      if (r.getStatus() == Result::UNSAT)
      {
        return SynthResult(SynthResult::NO_SOLUTION);
      }
      return SynthResult(SynthResult::UNKNOWN,
                         UnknownExplanation::UNKNOWN_REASON);
    }

    AlwaysAssert(!sol_map.empty())
        << "getSynthSolutions returned true with an empty solution map";

    Node fn = sol_map.begin()->first;
    Node newSol = sol_map.begin()->second;
    CRASH("checkSynth loop: candidate " << newSol);

    const bool isLb =
        options().quantifiers.sygusBounds == options::SygusBounds::LB;
    const bool isUb =
        options().quantifiers.sygusBounds == options::SygusBounds::UB;

    // Bound accumulation (opt-in): keep incomparable candidates by
    // combining them into the bound, and block candidates that cannot
    // improve it. See blockUselessCandidate.
    const bool accumulate =
        (isLb || isUb) && std::getenv("CVC5_SYGUS_ACCUMULATE") != nullptr;
    // the blocking grammar is keyed by the user-level synth-fun symbol
    Node gfn = fn;
    if (d_blockingGrammars.find(gfn) == d_blockingGrammars.end()
        && !d_sygusFunSymbols.empty())
    {
      gfn = d_sygusFunSymbols[0];
    }

    // Ordinary SyGuS mode, or the first solution in bound mode: accept it.
    if ((!isLb && !isUb) || d_prevSolutions.empty())
    {
      d_prevSolutions.push_back(newSol);
      if (accumulate)
      {
        blockUselessCandidate(gfn, newSol);
        d_reportedFn = fn;
        d_reportedSol = newSol;
      }
      if (std::getenv("CVC5_SYGUS_WITNESS_STOP") != nullptr
          && witnessCertifiesOptimal(gfn, newSol))
      {
        d_certifiedOptimal = true;
      }
      break;
    }

    AlwaysAssert(!d_callArgs.empty())
        << "Cannot compare SyGuS bounds because d_callArgs is empty";

    NodeManager* nm = nodeManager();

    auto applySolution = [&](Node sol) -> Node {
      if (sol.getKind() == Kind::LAMBDA)
      {
        std::vector<Node> children;
        children.push_back(sol);
        children.insert(children.end(),
                        d_callArgs.begin(),
                        d_callArgs.end());
        return rewrite(nm->mkNode(Kind::APPLY_UF, children));
      }

      // Defensive fallback for a stored Boolean body rather than a lambda.
      Node formals =
          quantifiers::SygusUtils::getOrMkSygusArgumentList(fn);
      if (!formals.isNull())
      {
        std::vector<Node> vars(formals.begin(), formals.end());
        if (vars.size() == d_callArgs.size())
        {
          return rewrite(sol.substitute(vars.begin(),
                                        vars.end(),
                                        d_callArgs.begin(),
                                        d_callArgs.end()));
        }
      }
      return rewrite(sol);
    };

    Node previousSol = d_prevSolutions.back();
    Node previousApplied = applySolution(previousSol);
    Node newApplied = applySolution(newSol);

    Node implicationLhs;
    Node implicationRhs;

    if (isLb)
    {
      // A better lower bound is weaker/more permissive:
      // previous => new.
      implicationLhs = previousApplied;
      implicationRhs = newApplied;
    }
    else
    {
      Assert(isUb);
      // A better upper bound is stronger/more restrictive:
      // new => previous.
      implicationLhs = newApplied;
      implicationRhs = previousApplied;
    }

    // "NOT (a <= b)" in the bound order: Bool by =>, Real/Int by <=.
    // (For Real: LB better = larger, UB better = smaller, which is exactly
    // implicationLhs <= implicationRhs with the lhs/rhs chosen above.)
    auto notLe = [&](Node a, Node b) -> Node {
      if (a.getType().isBoolean())
      {
        return nm->mkNode(Kind::AND, a, nm->mkNode(Kind::NOT, b));
      }
      return nm->mkNode(Kind::LT, b, a);
    };

    // Look for a counterexample to the required implication:
    // assumptions AND lhs AND NOT(rhs).
    Node counterexample = rewrite(notLe(implicationLhs, implicationRhs));

    Node bodyAssump = getBodyAssumption();
    if (!bodyAssump.isNull())
    {
      counterexample = rewrite(
          nm->mkNode(Kind::AND, bodyAssump, counterexample));
    }

    // exists sygus-vars. assumptions AND conj
    auto existsUnderAssump = [&](Node conj) -> Result {
      Node body = conj;
      if (!bodyAssump.isNull())
      {
        body = rewrite(nm->mkNode(Kind::AND, bodyAssump, body));
      }
      Node q = body;
      if (!d_sygusVars.empty())
      {
        Node bvl =
            nm->mkNode(Kind::BOUND_VAR_LIST, listToVector(d_sygusVars));
        q = nm->mkNode(Kind::EXISTS, bvl, body);
      }
      std::unique_ptr<SolverEngine> se;
      initializeSygusSubsolver(se, d_smtSolver.getAssertions());
      se->assertFormula(q);
      return se->checkSat();
    };

    // ask the SyGuS engine for the next candidate
    auto askNext = [&]() {
      if (usingSygusSubsolver())
      {
        r = d_subsolver->checkSat();
      }
      else
      {
        std::vector<Node> query;
        query.push_back(d_conj);
        SmtDriverSingleCall sdsc(d_env, d_smtSolver);
        r = sdsc.checkSat(query);
      }
    };

    // LB: (or prev new), UB: (and prev new), as a lambda over the formals.
    // Not rewritten, so the result stays in the (DNF/CNF) grammar shape.
    auto combineBounds = [&](Node a, Node b) -> Node {
      Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(fn);
      AlwaysAssert(!formals.isNull())
          << "bound accumulation needs the synth-fun argument list";
      std::vector<Node> fv(formals.begin(), formals.end());
      auto bodyOf = [&](Node s) -> Node {
        if (s.getKind() == Kind::LAMBDA)
        {
          std::vector<Node> lv(s[0].begin(), s[0].end());
          return s[1].substitute(lv.begin(), lv.end(), fv.begin(), fv.end());
        }
        return s;
      };
      Node ba = bodyOf(a);
      Node bb = bodyOf(b);
      Node comb;
      if (ba.getType().isBoolean())
      {
        comb = nm->mkNode(isLb ? Kind::OR : Kind::AND, ba, bb);
      }
      else
      {
        // Real-valued bound: LB max(a, b), UB min(a, b)
        comb = nm->mkNode(Kind::ITE,
                          nm->mkNode(isLb ? Kind::GEQ : Kind::LEQ, ba, bb),
                          ba,
                          bb);
      }
      return nm->mkNode(Kind::LAMBDA, formals, comb);
    };

    // Preserve the original quantification strategy and quantify the declared
    // SyGuS variables. This avoids the expensive/fragile nested replacement
    // loop that was accidentally introduced.
    Node noveltyQuery = counterexample;
    if (!d_sygusVars.empty())
    {
      Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST,
                            listToVector(d_sygusVars));
      noveltyQuery = nm->mkNode(Kind::EXISTS, bvl, counterexample);
    }

    Trace("novelty")
        << "[RANK][" << (isLb ? "LB" : "UB") << "]\n"
        << "  previous = " << previousApplied << "\n"
        << "  new      = " << newApplied << "\n"
        << "  required = (" << implicationLhs
        << " => " << implicationRhs << ")\n"
        << "  query    = " << noveltyQuery << "\n";

    std::unique_ptr<SolverEngine> strengthCheck;
    initializeSygusSubsolver(strengthCheck,
                             d_smtSolver.getAssertions());
    strengthCheck->assertFormula(noveltyQuery);
    Result nr = strengthCheck->checkSat();

    if (nr.getStatus() == Result::UNSAT)
{
  // The required monotonic implication holds.
  // Now ensure the reverse implication does NOT hold.
  //
  // Required direction:
  //   implicationLhs => implicationRhs
  //
  // Reverse direction:
  //   implicationRhs => implicationLhs
  //
  // A witness to strictness is:
  //   assumptions AND implicationRhs AND NOT(implicationLhs)

  Node reverseCounterexample =
      rewrite(notLe(implicationRhs, implicationLhs));

  if (!bodyAssump.isNull())
  {
    reverseCounterexample =
        rewrite(nm->mkNode(
            Kind::AND, bodyAssump, reverseCounterexample));
  }

  // Use the same quantification strategy as the forward check.
  Node reverseQuery = reverseCounterexample;
  if (!d_sygusVars.empty())
  {
    Node reverseBvl =
        nm->mkNode(Kind::BOUND_VAR_LIST,
                   listToVector(d_sygusVars));
    reverseQuery =
        nm->mkNode(
            Kind::EXISTS, reverseBvl, reverseCounterexample);
  }

  Trace("novelty")
      << "[RANK][" << (isLb ? "LB" : "UB")
      << "] checking strictness\n"
      << "  reverse implication = ("
      << implicationRhs << " => " << implicationLhs << ")\n"
      << "  strictness query    = " << reverseQuery << "\n";

  std::unique_ptr<SolverEngine> strictCheck;
  initializeSygusSubsolver(
      strictCheck, d_smtSolver.getAssertions());
  strictCheck->assertFormula(reverseQuery);

  Result strictResult = strictCheck->checkSat();

  if (strictResult.getStatus() == Result::SAT)
  {
    // There is a model where implicationRhs holds but
    // implicationLhs does not. Hence the reverse implication fails,
    // and the candidate is strictly better.
    Trace("novelty")
        << "[RANK][" << (isLb ? "LB" : "UB")
        << "] accepted STRICT improvement "
        << newApplied << "\n";

    d_prevSolutions.push_back(newSol);
    if (accumulate)
    {
      // new is the bound now, so new => S (LB) / S => new (UB): block it.
      blockUselessCandidate(gfn, newSol);
      d_reportedFn = fn;
      d_reportedSol = newSol;
    }
    if (std::getenv("CVC5_SYGUS_WITNESS_STOP") != nullptr
        && witnessCertifiesOptimal(gfn, newSol))
    {
      d_certifiedOptimal = true;
    }
    break;
  }

  if (strictResult.getStatus() == Result::UNSAT)
  {
    // Both implication directions hold, so the candidates are
    // equivalent under the assumptions.
    Trace("novelty")
        << "[RANK][" << (isLb ? "LB" : "UB")
        << "] rejected equivalent candidate "
        << newApplied << "\n";

    if (accumulate)
    {
      blockUselessCandidate(gfn, newSol);
    }
    r = d_subsolver->checkSat();
    continue;
  }

  return SynthResult(
      SynthResult::UNKNOWN,
      UnknownExplanation::UNKNOWN_REASON);
}

    if (nr.getStatus() == Result::SAT && accumulate)
    {
      // The required implication fails. Check the reverse one:
      //   exists. assumptions AND implicationRhs AND NOT(implicationLhs)
      // LB: new => prev ?   UB: prev => new ?
      Result rr =
          existsUnderAssump(rewrite(notLe(implicationRhs, implicationLhs)));

      if (rr.getStatus() == Result::UNSAT)
      {
        // The candidate is covered by the current bound: it and all its
        // extensions are useless. Block them.
        Trace("novelty") << "[RANK][" << (isLb ? "LB" : "UB")
                         << "] useless candidate (covered by bound), blocked "
                         << newApplied << "\n";
        blockUselessCandidate(gfn, newSol);
        askNext();
        continue;
      }

      if (rr.getStatus() == Result::SAT)
      {
        // Incomparable: S := S or new (LB) / S := S and new (UB). This is
        // valid (both parts are valid) and strictly better than S.
        Node combined = combineBounds(previousSol, newSol);
        Trace("novelty") << "[RANK][" << (isLb ? "LB" : "UB")
                         << "] incomparable candidate, combined bound "
                         << combined << "\n";
        blockUselessCandidate(gfn, newSol);
        d_prevSolutions.push_back(combined);
        sol_map[fn] = combined;
        d_reportedFn = fn;
        d_reportedSol = combined;
        if (std::getenv("CVC5_SYGUS_WITNESS_STOP") != nullptr
            && witnessCertifiesOptimal(gfn, combined))
        {
          d_certifiedOptimal = true;
        }
        break;
      }
      // unknown: fall back to the old behaviour below
    }

    if (nr.getStatus() == Result::SAT)
    {
      // The candidate is sound for the SyGuS query, but it is not a monotonic
      // improvement over the previous bound. Ask the existing incremental
      // SyGuS solver for another candidate.
      Trace("novelty")
          << "[RANK][" << (isLb ? "LB" : "UB")
          << "] rejected non-monotonic candidate " << newApplied << "\n";

      if (usingSygusSubsolver())
      {
        r = d_subsolver->checkSat();
      }
      else
      {
        std::vector<Node> query;
        query.push_back(d_conj);
        SmtDriverSingleCall sdsc(d_env, d_smtSolver);
        r = sdsc.checkSat(query);
      }
      continue;
    }

    return SynthResult(SynthResult::UNKNOWN,
                       UnknownExplanation::UNKNOWN_REASON);
  }

  sr = SynthResult(SynthResult::SOLUTION);
  CRASH("checkSynth: returning SOLUTION");

  if (options().smt.checkSynthSol)
  {
    Assertions& as = d_smtSolver.getAssertions();
    checkSynthSolution(as, sol_map);
  }

  return sr;
}


bool SygusSolver::getSynthSolutions(std::map<Node, Node>& solMap)
{
  bool ret = getSynthSolutionsRaw(solMap);
  if (ret && !d_reportedSol.isNull())
  {
    // bound accumulation: report the accumulated bound, which may combine
    // several enumerated candidates
    solMap[d_reportedFn] = d_reportedSol;
  }
  return ret;
}

bool SygusSolver::getSynthSolutionsRaw(std::map<Node, Node>& solMap)
{
  bool ret = false;
  Trace("smt") << "SygusSolver::getSynthSolutionsRaw" << std::endl;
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