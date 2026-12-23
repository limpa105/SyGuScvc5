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

#include "cvc5_private.h"

#ifndef CVC5__THEORY__QUANTIFIERS__SYGUS__SYGUS_ENUMERATOR_CALLBACK_H
#define CVC5__THEORY__QUANTIFIERS__SYGUS__SYGUS_ENUMERATOR_CALLBACK_H

#include <memory>
#include <unordered_set>

#include "expr/node.h"
#include "expr/sygus_term_enumerator.h"
#include "smt/env_obj.h"
#include "theory/quantifiers/extended_rewrite.h"


namespace cvc5::internal {
namespace theory {
namespace quantifiers {

class ExampleEvalCache;
class SygusDeadSubterm;
class SygusStatistics;
class SygusSampler;
class TermDbSygus;

/**
 * Class for callbacks in the fast enumerator. This class provides custom
 * criteria for whether or not enumerated values should be considered.
 */
class SygusEnumeratorCallback : public SygusTermEnumeratorCallback,
                                protected EnvObj
{
 public:
  SygusEnumeratorCallback(Env& env,
                          TermDbSygus* tds = nullptr,
                          SygusStatistics* s = nullptr,
                          ExampleEvalCache* eec = nullptr);
  virtual ~SygusEnumeratorCallback();



  /**
   * Add term, return true if the term should be considered in the enumeration.
   * Notice that returning false indicates that n should not be considered as a
   * subterm of any other term in the enumeration.
   *
   * @param n The SyGuS term
   * @param bterms The (rewritten, builtin) terms we have already enumerated
   * @return true if n should be considered in the enumeration.
   */
  bool addTerm(const Node& n, std::unordered_set<Node>& bterms, std::unordered_set<Node>& aterms) override;

  void setBlockingGrammarType(const TypeNode& stn) { d_blockingGrammarStn = stn; }

  void setBlockingGeneratorGrammarType(const TypeNode& stn) { d_blockingGeneratorGrammarStn = stn; }

  /**
   * The sygus type of the complete candidates (the top-level enumerator's
   * type). Needed by the dead-subterm check, which asks whether every
   * candidate of this type that contains a given subterm is blocked.
   */
  void setEnumStartType(const TypeNode& stn) { d_enumStartStn = stn; }

  /**
   * Exact (printed, unrewritten) terms that are excluded even if they are in
   * the generator grammar (CVC5_SYGUS_USELESS_ALONE). Filled by
   * SygusSolver::blockUselessCandidate: a candidate that adds nothing to the
   * accumulated solution can be removed from the pool entirely, so the
   * generator exception (which only protects FAILED atoms) must not apply.
   * Process-global so it survives subsolver restarts.
   */
  static std::unordered_set<std::string>& uselessTerms();


  std::vector<Node> d_smtTerms;

  Node d_bodyAssump;

  void setBodyAssumption(Node a) { d_bodyAssump = a; }
  Node getBodyAssumption() const { return d_bodyAssump; }

  //bool isInBlockingGrammarBuiltin(const Node& bn) const;

 protected:
  /** Get the cache value for the given candidate */
  virtual Node getCacheValue(const Node& n, const Node& bn);
  /**
   * Callback-specific add term
   *
   * @param n The SyGuS term
   * @param bn The builtin version of the enumerated term
   * @param bnr The (extended) rewritten form of bn
   * @return true if the term should be considered in the enumeration.
   */
  bool addTermInternal(const Node& n, const Node& bn, const Node& cval);
  /** Term database sygus */
  TermDbSygus* d_tds;
  /** pointer to the statistics */
  SygusStatistics* d_stats;
  /**
   * Pointer to the example evaluation cache utility (used for symmetry
   * breaking).
   */
  ExampleEvalCache* d_eec;

  TypeNode d_blockingGrammarStn;

  TypeNode d_blockingGeneratorGrammarStn;

  /** see setEnumStartType */
  TypeNode d_enumStartStn;
  /**
   * Dead-subterm check (CVC5_SYGUS_DEAD_SUBTERM_GENERIC), allocated on first
   * use. See sygus_dead_subterm.h.
   */
  std::unique_ptr<SygusDeadSubterm> d_deadSub;
  /**
   * Number of consecutive top-level candidates excluded by the blocking
   * grammar since the last one that was not. The dead-subterm check only
   * runs once this reaches CVC5_SYGUS_DEAD_SUBTERM_STALL (default 10): while
   * the search still finds unblocked candidates there is nothing to saturate.
   */
  size_t d_topBlockedRun = 0;
};

}  // namespace quantifiers
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__QUANTIFIERS__SYGUS__SYGUS_ENUMERATOR_CALLBACK_H */
