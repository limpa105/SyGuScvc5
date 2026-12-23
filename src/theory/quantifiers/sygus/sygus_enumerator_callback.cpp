/******************************************************************************
 * Top contributors (to current version):
 *   Andrew Reynolds
 *
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2025 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * sygus_enumerator
 */

#include "theory/quantifiers/sygus/sygus_enumerator_callback.h"

#include "theory/datatypes/sygus_datatype_utils.h"
#include "theory/quantifiers/sygus/example_eval_cache.h"
#include "theory/quantifiers/sygus/sygus_dead_subterm.h"
#include "theory/quantifiers/sygus/sygus_enumerator.h"
#include "theory/quantifiers/sygus/sygus_stats.h"
#include "theory/quantifiers/sygus/term_database_sygus.h"
#include "theory/quantifiers/sygus_sampler.h"
#include "theory/rewriter.h"
#include "smt/solver_engine.h"
#include "expr/dtype_cons.h"

#include <cstdlib>
#include <map>
#include <tuple>
#include <utility>
#include <vector>

#include "util/rational.h"

namespace cvc5::internal {
namespace theory {
namespace quantifiers {

// ---------------------------------------------------------------------------
// Speed-ups for the SMT equivalence check in addTerm (CVC5_SYGUS_EQ_CACHE,
// CVC5_SYGUS_EQ_TLIMIT).
//
// Each enumerator (one per grammar nonterminal) keeps its own set of included
// terms, so the same builtin term is checked against the same previous terms
// once per nonterminal. The result of "assumption /\ cval != prev" only
// depends on (assumption, cval, prev), so we cache it across all callbacks.
// This is exact.
//
// CVC5_SYGUS_EQ_TLIMIT=<ms> bounds each equivalence check. A check that does not
// finish is treated as "not equivalent": the term is kept. Sound, since a term
// is only ever excluded on UNSAT; it only means less pruning.
// ---------------------------------------------------------------------------
namespace {
std::map<std::tuple<Node, Node, Node>, bool>& eqCache()
{
  static std::map<std::tuple<Node, Node, Node>, bool> cache;
  return cache;
}
size_t& eqCacheHits()
{
  static size_t hits = 0;
  return hits;
}
}  // namespace

SygusEnumeratorCallback::SygusEnumeratorCallback(Env& env,
                                                 TermDbSygus* tds,
                                                 SygusStatistics* s,
                                                 ExampleEvalCache* eec)
    : EnvObj(env), d_tds(tds), d_stats(s), d_eec(eec)
{
}

// out of line: SygusDeadSubterm is incomplete in the header
SygusEnumeratorCallback::~SygusEnumeratorCallback() {}




void dumpSygusGrammar(const TypeNode& tn, const std::string& name)
{
  Trace("sygus-grammar") << "==== Grammar dump: " << name << " ====\n";

  if (tn.isNull() || !tn.isDatatype())
  {
    Trace("sygus-grammar") << "  (not a datatype)\n";
    return;
  }

  const DType& dt = tn.getDType();
  if (!dt.isSygus())
  {
    Trace("sygus-grammar") << "  (not a sygus datatype)\n";
    return;
  }

  for (size_t i = 0, n = dt.getNumConstructors(); i < n; i++)
  {
    const DTypeConstructor& cons = dt[i];
    Node op = cons.getSygusOp();

    Trace("sygus-grammar") << "  cons[" << i << "]: ";
    if (!op.isNull())
    {
      Trace("sygus-grammar") << op;
    }
    else
    {
      Trace("sygus-grammar") << "(no op)";
    }

    Trace("sygus-grammar") << " args=(";
    for (size_t j = 0, nargs = cons.getNumArgs(); j < nargs; j++)
    {
      Trace("sygus-grammar") << cons.getArgType(j);
      if (j + 1 < nargs)
      {
        Trace("sygus-grammar") << ", ";
      }
    }
    Trace("sygus-grammar") << ")\n";
  }

  Trace("sygus-grammar") << "===============================\n";
}





std::unordered_set<std::string>& SygusEnumeratorCallback::uselessTerms()
{
  static std::unordered_set<std::string> s;
  return s;
}

bool SygusEnumeratorCallback::addTerm(const Node& n,
                                      std::unordered_set<Node>& bterms,
                                      std::unordered_set<Node>& aterms)
{
  Node bn = datatypes::utils::sygusToBuiltin(n);
  Node simp = d_env.getRewriter()->rewrite(bn);

  if (d_stats != nullptr)
  {
    ++(d_stats->d_enumTermsRewrite);
  }
  
  // Compute cache key early
  Node cval = getCacheValue(n, bn);
  Node bnRaw = datatypes::utils::sygusToBuiltin(n, /*isExternal=*/true);

//   Trace("sygus-grammar") << "Checking term: " << bnRaw << "\n";
// dumpSygusGrammar(d_blockingGrammarStn, "BLOCKING");
// dumpSygusGrammar(d_blockingGeneratorGrammarStn, "GENERATOR");


  // If we've seen it already (either accepted or blocked earlier), stop now
  if (bterms.find(cval) != bterms.end())
  {
    Trace("sygus-enum-exc-call") << "Exclude (cached): " << bnRaw << std::endl;
    return false;
  }

  // Always cache it (even if we are about to block it)
  
  
  // Cheap syntactic pre-filter (CVC5_SYGUS_CANCEL_FILTER): a sum whose signed
  // summands contain both +s and -s, or a 0 summand, is equivalent to a
  // smaller term the enumerator has already seen, so skip the SMT check and
  // drop it. Exact: the dropped term is semantically equal to a stored one.
  static const bool cancelFilter =
      std::getenv("CVC5_SYGUS_CANCEL_FILTER") != nullptr;
  if (cancelFilter && bnRaw.getType().isRealOrInt()
      && (bnRaw.getKind() == Kind::ADD || bnRaw.getKind() == Kind::SUB))
  {
    NodeManager* nmc = bnRaw.getNodeManager();
    Node zero = nmc->mkConstRealOrInt(bnRaw.getType(), Rational(0));
    std::vector<std::pair<Node, bool>> work{{bnRaw, false}};
    std::vector<std::pair<Node, bool>> summands;
    bool redundant = false;
    while (!work.empty() && !redundant)
    {
      auto [cur, neg] = work.back();
      work.pop_back();
      if (cur.getKind() == Kind::ADD)
      {
        for (const Node& c : cur) work.push_back({c, neg});
      }
      else if (cur.getKind() == Kind::SUB && cur.getNumChildren() == 2)
      {
        if (cur[0] != zero) work.push_back({cur[0], neg});
        work.push_back({cur[1], !neg});
      }
      else if (cur.getKind() == Kind::NEG)
      {
        work.push_back({cur[0], !neg});
      }
      else if (cur == zero && cur != bnRaw)
      {
        redundant = true;  // x + 0
      }
      else
      {
        for (const auto& s : summands)
        {
          if (s.first == cur && s.second != neg) redundant = true;  // x - x
        }
        summands.push_back({cur, neg});
      }
    }
    if (redundant)
    {
      Trace("sygus-enum-exc-call")
          << "Exclude (cancel filter): " << bnRaw << "\n";
      bterms.insert(cval);
      return false;
    }
  }

  // Now do blocking grammar pruning (but after caching)
  if (!d_blockingGrammarStn.isNull())
  {
    //  Trace("sygus-enum-exc-call-b")
    //   << "Checking bnRaw=" << bnRaw
    //   << " against blockingGrammarStn=" << d_blockingGrammarStn
    //   << " isDatatype=" << d_blockingGrammarStn.isDatatype()
    //   << " isSygusDatatype="
    //   << (d_blockingGrammarStn.isDatatype()
    //       && d_blockingGrammarStn.getDType().isSygus())
    //   << "\n";
    //   Trace("sygus-enum-exc-call-b")
    //     << "blockingGrammarStn = " << d_blockingGrammarStn << "\n";
    // if (d_blockingGrammarStn.isDatatype())
    // {
    //   const DType& dt = d_blockingGrammarStn.getDType();
    //   Trace("sygus-enum-exc-call-b")
    //       << "blockingGrammarStn numConstructors = "
    //       << dt.getNumConstructors() << "\n";
    //   for (size_t i = 0, n = dt.getNumConstructors(); i < n; i++)
    //   {
    //     Trace("sygus-enum-exc-call-b")
    //         << "  cons[" << i << "] = " << dt[i].getSygusOp() << "\n";
    //   }
    // }
    Trace("block-debug")
    << "\n========== ENUM TERM ==========\n"
    << "datatype n = " << n << "\n"
    << "n type     = " << n.getType() << "\n"
    << "bn         = " << bn << "\n"
    << "bnRaw      = " << bnRaw << "\n"
    << "simp       = " << simp << "\n"
    << "cval       = " << cval << "\n"
    << "blocking grammar type = " << d_blockingGrammarStn << "\n"
    << "generator grammar type = " << d_blockingGeneratorGrammarStn << "\n"
    << "================================\n";

// Useless (covered) terms are removed from the pool even if they are generator
// atoms: nothing useful is ever built from a term that adds nothing.
if (!uselessTerms().empty() && uselessTerms().count(bnRaw.toString()) > 0)
{
  Trace("block-debug") << "[BLOCK CHECK]\n  term  = " << bnRaw
                       << "\n  RESULT: EXCLUDED (useless, generator-proof)\n";
  bterms.insert(cval);
  return false;
}

bool inbgg =
    datatypes::utils::isBuiltinTermInSygusGrammarDbg(
        d_env,
        bnRaw,
        d_blockingGeneratorGrammarStn,
        /*allowVars=*/true);

Trace("block-debug")
    << "[BLOCK CHECK]\n"
    << "  term  = " << bnRaw << "\n"
    << "  in generator grammar = " << inbgg << "\n";

if (!inbgg)
{
  bool inbg =
      datatypes::utils::isBuiltinTermInSygusGrammarDbg(
          d_env,
          bnRaw,
          d_blockingGrammarStn,
          /*allowVars=*/true);

  Trace("block-debug")
      << "  in blocking grammar  = " << inbg << "\n";

  if (inbg)
  {
    Trace("block-debug")
        << "  RESULT: EXCLUDED\n";
    if (n.getType() == d_enumStartStn)
    {
      ++d_topBlockedRun;  // one more blocked candidate in a row
    }
    bterms.insert(cval);
    return false;
  }

  Trace("block-debug")
      << "  RESULT: NOT EXCLUDED\n";
}
else
{
  Trace("block-debug")
      << "  RESULT: generator exception\n";
}
    if (n.getType() == d_enumStartStn)
    {
      d_topBlockedRun = 0;  // an unblocked candidate: the search is not stalled
    }
    // Saturation against the blocking grammar (CVC5_SYGUS_DEAD_SUBTERM_GENERIC):
    // a subterm is not added to its pool if every complete candidate that
    // contains it is blocked. Nothing unblocked is lost, and a pool whose new
    // terms are all dead stops growing, which lets the global fixpoint check
    // end the run. The check itself is grammar-independent
    // (sygus_dead_subterm.h); it is skipped where the blocked language is not
    // the language of the blocking grammar: with a generator grammar, or with
    // matching modulo AC.
    static const bool deadGeneric =
        std::getenv("CVC5_SYGUS_DEAD_SUBTERM_GENERIC") != nullptr;
    static const bool deadAcMatch =
        std::getenv("CVC5_SYGUS_AC_MATCH") != nullptr;
    if (deadGeneric && !deadAcMatch && !d_enumStartStn.isNull()
        && d_blockingGeneratorGrammarStn.isNull()
        && n.getType() != d_enumStartStn)
    {
      static const size_t deadStall = []() -> size_t {
        const char* e = std::getenv("CVC5_SYGUS_DEAD_SUBTERM_STALL");
        long v = e == nullptr ? 10 : std::atol(e);
        return v < 0 ? 0 : static_cast<size_t>(v);
      }();
      if (d_topBlockedRun >= deadStall)
      {
        if (d_deadSub == nullptr)
        {
          d_deadSub = std::make_unique<SygusDeadSubterm>();
        }
        if (d_deadSub->allCompletionsBlocked(
                d_enumStartStn, n.getType(), bnRaw, d_blockingGrammarStn))
        {
          Trace("sygus-dead")
              << "[DEAD] generic: " << bnRaw << " is not added to the pool of "
              << n.getType() << ": every candidate that contains it is blocked\n";
          bterms.insert(cval);
          return false;
        }
      }
    }
  }

  

  // callback-specific add term (examples, etc.)
  

//   for (const Node& prev : aterms)
// {
//   if (prev.getType() != bn.getType())
//   {
//     continue;
//   }
//   NodeManager* nm = nodeManager();

  // Build (not (= bn prev))
    const bool useEqCache = std::getenv("CVC5_SYGUS_EQ_CACHE") != nullptr;
    const char* eqTlimit = std::getenv("CVC5_SYGUS_EQ_TLIMIT");
    for (const Node& prev : aterms)
  {
    if (prev.getType() != cval.getType())
    {
      continue;
    }

    // the result does not depend on the order of the pair
    std::tuple<Node, Node, Node> key =
        cval < prev ? std::make_tuple(d_bodyAssump, cval, prev)
                    : std::make_tuple(d_bodyAssump, prev, cval);
    if (useEqCache)
    {
      auto itc = eqCache().find(key);
      if (itc != eqCache().end())
      {
        ++eqCacheHits();
        Trace("sygus-eq-cache") << "[EQ-CACHE] hit #" << eqCacheHits() << " "
                                << (itc->second ? "equivalent" : "different")
                                << ": " << cval << " vs " << prev << "\n";
        if (itc->second)
        {
          Trace("sygus-enum-exc-call")
              << "Exclude (by SMT equivalence under assumption, cached): "
              << bnRaw << " == " << prev << std::endl;
          bterms.insert(cval);
          return false;
        }
        continue;
      }
    }

    NodeManager* nm = nodeManager();

    // ------------------------------------------------------------
    // Normalize both terms into the same bound-variable space.
    // ------------------------------------------------------------
    std::vector<Node> origVars;
    std::unordered_set<Node> seen;
    std::vector<Node> stack;
    stack.push_back(cval);
    stack.push_back(prev);
    if (!d_bodyAssump.isNull())
    {
      stack.push_back(d_bodyAssump);
    }

    while (!stack.empty())
    {
      Node cur = stack.back();
      stack.pop_back();

      if (cur.isVar())
      {
        if (seen.insert(cur).second)
        {
          origVars.push_back(cur);
        }
        continue;
      }
      for (const Node& c : cur)
      {
        stack.push_back(c);
      }
    }

    std::vector<Node> bvars;
    for (const Node& v : origVars)
    {
      bvars.push_back(nm->mkBoundVar(v.getType()));
    }

    Node cvalNorm = cval;
    Node prevNorm = prev;
    Node assumpNorm = d_bodyAssump;

    if (!origVars.empty())
    {
      cvalNorm = cval.substitute(origVars.begin(), origVars.end(), bvars.begin(), bvars.end());
      prevNorm = prev.substitute(origVars.begin(), origVars.end(), bvars.begin(), bvars.end());
      if (!assumpNorm.isNull())
      {
        assumpNorm =
            assumpNorm.substitute(origVars.begin(), origVars.end(), bvars.begin(), bvars.end());
      }
    }

    // ------------------------------------------------------------
    // Build "assumption ∧ (cval != prev)"
    // ------------------------------------------------------------
    Node eq = nm->mkNode(Kind::EQUAL, cvalNorm, prevNorm);
    Node diff = eq.notNode();

    Node full = diff;
    if (!assumpNorm.isNull())
    {
      full = nm->mkNode(Kind::AND, assumpNorm, diff);
    }

    Node closedQuery = full;
    Trace("sygus-assump") << "assumpNorm.isNull() = " << assumpNorm.isNull() << "\n";
      if (!assumpNorm.isNull())
      {
        Trace("sygus-assump") << "assumpNorm = " << assumpNorm << "\n";
      }
    if (!bvars.empty())
    {
      Node bvl = nm->mkNode(Kind::BOUND_VAR_LIST, bvars);
      closedQuery = nm->mkNode(Kind::EXISTS, bvl, full);
    }
    //Trace("sygus-assump") << "  closedQuery = " << closedQuery << "\n";

    // ------------------------------------------------------------
    // SMT check
    // ------------------------------------------------------------
    std::unique_ptr<SolverEngine> subsolver =
        std::make_unique<SolverEngine>(nodeManager(), &options());

    subsolver->setLogic(d_env.getLogicInfo());
    if (eqTlimit != nullptr)
    {
      // a check that runs out of time counts as "not equivalent" (sound)
      subsolver->setOption("tlimit-per", eqTlimit);
    }
    subsolver->assertFormula(closedQuery);

    Result r = subsolver->checkSat();
    if (useEqCache)
    {
      // UNKNOWN (e.g. out of time) is cached as "different" too
      eqCache()[key] = (r.getStatus() == Result::UNSAT);
    }

    if (r.getStatus() == Result::UNSAT)
    {
      Trace("sygus-enum-exc-call")
          << "Exclude (by SMT equivalence under assumption): "
          << bnRaw << " == " << prev << std::endl;
      bterms.insert(cval);
      return false;
    }
  }

bterms.insert(cval);

if (!addTermInternal(n, bn, cval))
  {
    return false;
  }

// Only store if it survived SMT equivalence checks
  aterms.insert(cval);

  Trace("sygus-enum-exc-call-inc") << "Included: " << bnRaw << "\n";
  return true;
}


Node SygusEnumeratorCallback::getCacheValue(const Node& n, const Node& bn)
{
  // By default, we cache based on the rewritten form.
  // Further criteria for uniqueness (e.g. weights) may go here.
  return d_tds == nullptr ? extendedRewrite(bn) : d_tds->rewriteNode(bn);
}

bool SygusEnumeratorCallback::addTermInternal(const Node& n,
                                              const Node& bn,
                                              const Node& cval)
{
  // if we are doing PBE symmetry breaking
  Node simp = d_env.getRewriter()->rewrite(bn);
  if (d_eec != nullptr)
  {
    if (d_stats != nullptr)
    {
      ++(d_stats->d_enumTermsExampleEval);
    }
    // Is it equivalent under examples?
    // NOTE: currently assumes the cache value is the rewritten form of bn
    Assert(cval.getType() == bn.getType());
    Node bne = d_eec->addSearchVal(n.getType(), cval);
    if (!bne.isNull())
    {
      if (cval != bne)
      {
        Trace("sygus-enum-exc-call")
            << "Exclude (by examples): " << simp << ", since we already have "
            << bne << std::endl;
        return false;
      }
    }
  }
  return true;
}

}  // namespace quantifiers
}  // namespace theory
}  // namespace cvc5::internal
