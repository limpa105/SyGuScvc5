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


void SygusSolver::computeTerminalImplications(Node id)
{
  if (d_terminalImpliesComputed)
  {
    return;
  }
  d_terminalImpliesComputed = true;
  d_terminalImplies.clear();

  auto itg = d_blockingGrammars.find(id);
  auto itt = d_blockingTopNts.find(id);
  if (itg == d_blockingGrammars.end() || itt == d_blockingTopNts.end())
  {
    return;
  }

  NodeManager* nm = nodeManager();
  SygusGrammar& g = itg->second;

  std::vector<Node> terminals;
  for (const Node& nt : g.getNtSyms())
  {
    for (const Node& r : g.getRulesFor(nt))
    {
      if (r.getType().isBoolean())
      {
        terminals.push_back(r);
      }
    }
  }

  auto applyToCallArgs = [&](Node n) -> Node {
    Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(id);
    if (formals.isNull() || d_callArgs.empty())
    {
      return Node::null();
    }

    std::vector<Node> vars(formals.begin(), formals.end());
    if (vars.size() != d_callArgs.size())
    {
      return Node::null();
    }

    return rewrite(n.substitute(
        vars.begin(), vars.end(), d_callArgs.begin(), d_callArgs.end()));
  };

  auto implies = [&](Node a, Node b) -> bool {
    Node aa = applyToCallArgs(a);
    Node bb = applyToCallArgs(b);

    if (aa.isNull() || bb.isNull()
        || !aa.getType().isBoolean()
        || !bb.getType().isBoolean())
    {
      return false;
    }

    Node imp = nm->mkNode(Kind::IMPLIES, aa, bb);
    if (!d_bodyAssump.isNull())
    {
      imp = nm->mkNode(Kind::IMPLIES, d_bodyAssump, imp);
    }

    Node q = nm->mkNode(Kind::FORALL, d_boundVars, imp);
    q = nm->mkNode(Kind::FORALL, d_universe, q);
    Node query = nm->mkNode(Kind::NOT, q);

    std::unique_ptr<SolverEngine> se;
    initializeSygusSubsolver(se, d_smtSolver.getAssertions());
    se->assertFormula(query);
    return se->checkSat().getStatus() == Result::UNSAT;
  };

  for (const Node& a : terminals)
  {
    for (const Node& b : terminals)
    {
      if (a != b && implies(a, b))
      {
        d_terminalImplies[a].insert(b);
      }
    }
  }

  Trace("failed-debug") << "Terminal implication map:\n";
  for (const auto& p : d_terminalImplies)
  {
    Trace("failed-debug") << "  " << p.first << " => ";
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

bool SygusSolver::noteFailedSynthSolution(const std::map<Node, Node>& solMap)
{
  bool changed = false;
  for (const auto& sv : solMap)
  {
    Node fn = sv.first;
    Node rule = sv.second;

    auto itg = d_blockingGrammars.find(fn);
    if (itg == d_blockingGrammars.end())
    {
      Trace("failed-debug")
          << "[SyGuS] No mutable blocking grammar stored for " << fn << "\n";
      continue;
    }

    auto itt = d_blockingTopNts.find(fn);
    Assert(itt != d_blockingTopNts.end());
    Node topNt = itt->second;

    if (rule.getKind() == Kind::LAMBDA)
    {
      rule = rule[1];
    }

    if (!rule.getType().isInstanceOf(topNt.getType()))
    {
      Trace("failed-debug")
          << "[SyGuS] Skip failed solution for " << fn
          << " because rule has wrong type: " << rule
          << " : " << rule.getType()
          << ", expected instance of " << topNt.getType() << "\n";
      continue;
    }

    const std::vector<Node>& beforeRules = itg->second.getRulesFor(topNt);
    size_t beforeSize = beforeRules.size();
    bool alreadyPresent =
        std::find(beforeRules.begin(), beforeRules.end(), rule) != beforeRules.end();

    Trace("failed-debug")
        << "[SyGuS] About to add failed solution to top-level blocking grammar for "
        << fn << ": " << rule << "\n";
    // Trace("failed-debug")
    //     << "[SyGuS] Rule count before add: " << beforeSize
    //     << ", already present = " << alreadyPresent << "\n";

    itg->second.addRule(topNt, rule);

    const std::vector<Node>& afterRules = itg->second.getRulesFor(topNt);
    size_t afterSize = afterRules.size();
    bool nowPresent =
        std::find(afterRules.begin(), afterRules.end(), rule) != afterRules.end();

    // Trace("failed-debug")
    //     << "[SyGuS] Rule count after add: " << afterSize
    //     << ", now present = " << nowPresent << "\n";

    if (afterSize != beforeSize)
    {
      changed = true;

      // Immediately re-resolve the updated blocking grammar and attach it.
      SygusGrammar gcopy = itg->second;
      // Trace("failed-debug")
      //     << "[SyGuS] Re-resolving updated blocking grammar for " << fn << "\n";
      // Trace("failed-debug")
      //     << "[SyGuS] Unresolved grammar before resolve:\n"
      //     << gcopy.toString() << "\n";

      TypeNode bt = gcopy.resolve(false);
      quantifiers::SygusUtils::setSygusBlockingType(fn, bt);
      TypeNode bgg = quantifiers::SygusUtils::getSygusBlockingGeneratorType(fn);
      
      QuantifiersEngine* qe = nullptr;
      if (usingSygusSubsolver() && d_subsolver)
      {
        d_subsolver->updateBlockingTypeForSynthFun(fn, bt, bgg);
      }
      else
      {
        QuantifiersEngine* qe = d_smtSolver.getQuantifiersEngine();
        if (qe != nullptr)
        {
          qe->updateBlockingTypeForSynthFun(fn, bt, bgg);
        }
      }
  }
  }
  return changed;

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
  NodeManager* nm = nodeManager();
  Trace("termination") << d_impliedFailedSolutions.size() << "\n";

  bool skipImpliedStore = false;
  if (candidate == nm->mkConst(true) || candidate == nm->mkConst(false)){
    return false;
  }

  if (d_prevSolutions.empty())
  {
    Trace("failed-debug") << "No previous solutions available\n";
    if (!skipImpliedStore)
    {
      d_impliedFailedSolutions.push_back(candidate);
    }
    return false;
  }

  if (d_callArgs.empty())
  {
    Trace("failed-debug") << "No call args available for implied-failed check\n";
    if (!skipImpliedStore)
    {
      d_impliedFailedSolutions.push_back(candidate);
    }
    return false;
  }

  if (d_boundVars.isNull() || d_universe.isNull())
  {
    Trace("failed-debug") << "Bound variable lists not initialized yet\n";
    if (!skipImpliedStore)
    {
      d_impliedFailedSolutions.push_back(candidate);
    }
    return false;
  }

  if (id.isNull())
  {
    Trace("failed-debug") << "Null synth function id\n";
    if (!skipImpliedStore)
    {
      d_impliedFailedSolutions.push_back(candidate);
    }
    return false;
  }

  Node formals = quantifiers::SygusUtils::getOrMkSygusArgumentList(id);
  if (formals.isNull())
  {
    Trace("failed-debug") << "No synth formals found for " << id << "\n";
    if (!skipImpliedStore)
    {
      d_impliedFailedSolutions.push_back(candidate);
    }
    return false;
  }

  std::vector<Node> vars(formals.begin(), formals.end());
  if (vars.size() != d_callArgs.size())
  {
    Trace("failed-debug")
        << "Arity mismatch in implied-failed check: "
        << "formals=" << vars.size() << " callArgs=" << d_callArgs.size()
        << "\n";
    if (!skipImpliedStore)
    {
      d_impliedFailedSolutions.push_back(candidate);
    }
    return false;
  }

  auto applyToCallArgs = [&](Node n) -> Node {
    if (n.getKind() == Kind::LAMBDA)
    {
      std::vector<Node> children;
      children.push_back(n);
      children.insert(children.end(), d_callArgs.begin(), d_callArgs.end());
      return rewrite(nm->mkNode(Kind::APPLY_UF, children));
    }
    Node ret =
        n.substitute(vars.begin(), vars.end(), d_callArgs.begin(), d_callArgs.end());
    return rewrite(ret);
  };

  auto makeClosedImplicationQuery = [&](Node lhsApplied, Node rhsApplied) -> Node {
    Node imp = nm->mkNode(Kind::IMPLIES, lhsApplied, rhsApplied);
    Node guarded = imp;
    if (!d_bodyAssump.isNull())
    {
      guarded = nm->mkNode(Kind::IMPLIES, d_bodyAssump, imp);
    }
    Node q = nm->mkNode(Kind::FORALL, d_boundVars, guarded);
    q = nm->mkNode(Kind::FORALL, d_universe, q);
    return nm->mkNode(Kind::NOT, q);
  };

  auto checkClosedImplication = [&](Node lhsApplied, Node rhsApplied) -> Result {
    if (!lhsApplied.getType().isBoolean() || !rhsApplied.getType().isBoolean())
    {
      Trace("failed-debug")
          << "Non-Boolean terms in implication check:\n"
          << "  lhsApplied = " << lhsApplied << " : " << lhsApplied.getType() << "\n"
          << "  rhsApplied = " << rhsApplied << " : " << rhsApplied.getType() << "\n";
      return Result(Result::UNKNOWN, UnknownExplanation::UNKNOWN_REASON);
    }

    Node query = makeClosedImplicationQuery(lhsApplied, rhsApplied);
    std::unique_ptr<SolverEngine> se;
    initializeSygusSubsolver(se, d_smtSolver.getAssertions());
    se->assertFormula(query);
    return se->checkSat();
  };

  auto getTermSize = [&](Node root) -> size_t {
    std::vector<Node> stack;
    stack.push_back(root);
    size_t sz = 0;
    while (!stack.empty())
    {
      Node cur = stack.back();
      stack.pop_back();
      sz++;
      for (const Node& c : cur)
      {
        stack.push_back(c);
      }
    }
    return sz;
  };

  auto noteImpliedFailedPatterns = [&](Node candRaw, Node xRaw) -> bool {
    auto itg = d_blockingGrammars.find(id);
    auto itt = d_blockingTopNts.find(id);
    if (itg == d_blockingGrammars.end() || itt == d_blockingTopNts.end())
    {
      Trace("failed-debug") << "No blocking grammar/top NT for " << id << "\n";
      return false;
    }

    SygusGrammar& g = itg->second;
    const std::vector<Node>& nts = g.getNtSyms();
    if (nts.size() < 2)
    {
      Trace("failed-debug") << "Expected at least F,C nonterminals for " << id << "\n";
      return false;
    }

    Node C = nts[1];

    if (!candRaw.getType().isInstanceOf(C.getType())
        || !xRaw.getType().isInstanceOf(C.getType()))
    {
      Trace("failed-debug")
          << "Candidate/x not compatible with C in implied pattern:\n"
          << "  candidate = " << candRaw << " : " << candRaw.getType() << "\n"
          << "  x         = " << xRaw << " : " << xRaw.getType() << "\n"
          << "  C         = " << C << " : " << C.getType() << "\n";
      return false;
    }

    Node clause = nm->mkNode(Kind::OR, candRaw, C);
    Node rule1 = nm->mkNode(Kind::AND, clause, xRaw);
    Node rule2 = nm->mkNode(Kind::AND, xRaw, clause);

    Trace("failed-debug")
        << "Adding implied-failed blocking patterns for " << id << ":\n"
        << "  " << rule1 << "\n"
        << "  " << rule2 << "\n";

    std::map<Node, Node> reject1;
    reject1[id] = rule1;
    bool changed1 = noteFailedSynthSolution(reject1);

    std::map<Node, Node> reject2;
    reject2[id] = rule2;
    bool changed2 = noteFailedSynthSolution(reject2);

    return changed1 || changed2;
  };

  Node lastSol = d_prevSolutions[d_prevSolutions.size() - 1];
  Node lastApplied = applyToCallArgs(lastSol);
  Node candApplied = applyToCallArgs(candidate);

  if (!lastApplied.getType().isBoolean() || !candApplied.getType().isBoolean())
  {
    Trace("failed-debug")
        << "Non-Boolean terms in implied-failed check:\n"
        << "  lastApplied = " << lastApplied << " : " << lastApplied.getType() << "\n"
        << "  candApplied = " << candApplied << " : " << candApplied.getType() << "\n";
    if (!skipImpliedStore)
    {
      d_impliedFailedSolutions.push_back(candidate);
    }
    return false;
  }

  Node implication;
  if (options().quantifiers.sygusBounds == options::SygusBounds::LB)
  {
    implication = nm->mkNode(Kind::IMPLIES, lastApplied, candApplied);
  }
  else if (options().quantifiers.sygusBounds == options::SygusBounds::UB)
  {
    implication = nm->mkNode(Kind::IMPLIES, candApplied, lastApplied);
  }
  else
  {
    Trace("failed-debug") << "Unknown sygus bound mode\n";
    if (!skipImpliedStore)
    {
      d_impliedFailedSolutions.push_back(candidate);
    }
    return false;
  }

  Node guarded = implication;
  if (!d_bodyAssump.isNull())
  {
    guarded = nm->mkNode(Kind::IMPLIES, d_bodyAssump, implication);
  }

  Node q = nm->mkNode(Kind::FORALL, d_boundVars, guarded);
  q = nm->mkNode(Kind::FORALL, d_universe, q);
  Node novelty = nm->mkNode(Kind::NOT, q);

  std::unique_ptr<SolverEngine> strengthCheck;
  initializeSygusSubsolver(strengthCheck, d_smtSolver.getAssertions());
  strengthCheck->assertFormula(novelty);
  Result r = strengthCheck->checkSat();

  bool doCnfLb =
      options().quantifiers.sygusGrammarForm == options::SygusGrammarForm::CNF
      && options().quantifiers.sygusBounds == options::SygusBounds::LB;

  size_t candSize = getTermSize(candidate);
  bool allowExpensivePatternAdd = doCnfLb && candSize <= 7;

  if (allowExpensivePatternAdd )
  {
    Trace("failed-debug") << "CHECKING to add to ors" << candidate << "\n";
    for (const Node& x : d_impliedFailedSolutions)
    {
      if (getTermSize(x)<= 5){
        continue;
      }
      if (x == candidate)
      {
        continue;
      }
      if (x == nm->mkConst(true) || x == nm->mkConst(false))
      {
        continue;
      }

      Node xApplied = applyToCallArgs(x);
      if (!xApplied.getType().isBoolean())
      {
        Trace("failed-debug")
            << "Skipping stored implied-failed solution with non-Boolean applied type: "
            << xApplied << " : " << xApplied.getType() << "\n";
        continue;
      }

      bool implied = false;

      if (candApplied == xApplied)
      {
        Trace("failed-debug")
            << "Candidate " << candApplied
            << " syntactically matches stored failed term " << xApplied << "\n";
        implied = true;
      }
      else
      {
        Result rx = checkClosedImplication(candApplied, xApplied);
        if (rx.getStatus() == Result::UNSAT)
        {
          Trace("failed-debug")
              << "Candidate " << candApplied
              << " implies stored failed term " << xApplied << "\n";
          implied = true;
        }
      }

      if (implied && allowExpensivePatternAdd)
      {
        noteImpliedFailedPatterns(candidate, x);
      }
    }
  } else 
    Trace("failed-debug") << "TOO BIG" << candSize << "\n";

  if (!skipImpliedStore)
  {
    if (std::find(d_impliedFailedSolutions.begin(),
                  d_impliedFailedSolutions.end(),
                  candidate) == d_impliedFailedSolutions.end())
    {
      d_impliedFailedSolutions.push_back(candidate);
    }
  }

  if (r.getStatus() == Result::SAT)
  {
    // Trace("failed-debug") << "Candidate " << candApplied
    //                       << " is NOT implied by " << lastApplied << "\n";

    std::map<Node, Node> quickRejects;
    quickRejects[id] = candidate;

    if (options().quantifiers.sygusGrammarForm == options::SygusGrammarForm::CNF
        && options().quantifiers.sygusBounds == options::SygusBounds::LB)
    {
      noteFailedSynthSolution(quickRejects);
    }
    else if (options().quantifiers.sygusGrammarForm == options::SygusGrammarForm::DNF
             && options().quantifiers.sygusBounds == options::SygusBounds::UB)
    {
      noteFailedSynthSolution(quickRejects);
    }

    return true;
  }

  if (r.getStatus() == Result::UNSAT)
  {
    // Trace("failed-debug") << "Candidate " << candApplied
    //                       << " is implied by " << lastApplied << "\n";
    return false;
  }

  Trace("failed-debug") << "Implied-failed check returned unknown\n";
  return false;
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

SynthResult SygusSolver::checkSynth(bool isNext)
{
  Trace("smt-help") << "SygusSolver::checkSynth" << std::endl;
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
        
        // Checking if it is equivalent to the old check

    //   Node equality = nm->mkConst(true);
    //     if (options().quantifiers.sygusBounds
    //       == options::SygusBounds::LB)
    //   {
    //     Node imp = nm->mkNode(Kind::IMPLIES, 
    //     newApplied,
    //     oldSols[oldSols.size()-1]);
    //     Node notimp = nm->mkNode(Kind::NOT,
    //     imp);
    //     Node notimpasump = nm->mkNode(Kind::IMPLIES,
    //     d_bodyAssump, notimp);
    //     equality= nm->mkNode(Kind::EXISTS, 
    //     boundVars, notimpasump);
    //   }    else if (options().quantifiers.sygusBounds
    //           == options::SygusBounds::UB) {
    //     Node imp = nm->mkNode(Kind::IMPLIES, 
    //     oldSols[oldSols.size()-1],
    //     newApplied);
    //     Node notimp = nm->mkNode(Kind::NOT,
    //     imp);
    //     Node notimpasump = nm->mkNode(Kind::IMPLIES,
    //     d_bodyAssump, notimp);
    //     equality= nm->mkNode(Kind::EXISTS, 
    //     boundVars, notimpasump);
   
    // }
    // std::unique_ptr<SolverEngine> EqualityCheck;
    // initializeSygusSubsolver(EqualityCheck, d_smtSolver.getAssertions());
    // EqualityCheck->assertFormula(equality);
    // Result nrr = EqualityCheck->checkSat();
    std::map<Node, Node> QuickRejects;
    QuickRejects[sol_map.begin()->first] = newSol;
    // if (nrr.getStatus() == Result::SAT) {
    //   Trace("novelty") << "we got confirmed better" << newApplied << "\n" ;

      d_prevSolutions.push_back(newSol);
      foundNovel = true;
       if (options().quantifiers.sygusGrammarForm
            == options::SygusGrammarForm::CNF &&  options().quantifiers.sygusBounds
            == options::SygusBounds::LB)
        {
              noteFailedSynthSolution(QuickRejects);
        }
        if (options().quantifiers.sygusGrammarForm
            == options::SygusGrammarForm::DNF &&  options().quantifiers.sygusBounds
            == options::SygusBounds::UB)
        {
               noteFailedSynthSolution(QuickRejects);
        }
    QuickRejects[sol_map.begin()->first] = d_prevSolutions[d_prevSolutions.size()-2];
    if (options().quantifiers.sygusGrammarForm
            == options::SygusGrammarForm::CNF &&  options().quantifiers.sygusBounds
            == options::SygusBounds::LB)
        {
              noteFailedSynthSolution(QuickRejects);
        }
        if (options().quantifiers.sygusGrammarForm
            == options::SygusGrammarForm::DNF &&  options().quantifiers.sygusBounds
            == options::SygusBounds::UB)
        {
               noteFailedSynthSolution(QuickRejects);
        }
      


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
            == options::SygusBounds::LB)
        {
              noteFailedSynthSolution(QuickRejects);
        }
        if (options().quantifiers.sygusGrammarForm
            == options::SygusGrammarForm::DNF &&  options().quantifiers.sygusBounds
            == options::SygusBounds::UB)
        {
               noteFailedSynthSolution(QuickRejects);
        }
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
