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

#include "cvc5_private.h"

#ifndef CVC5__SMT__SYGUS_SOLVER_H
#define CVC5__SMT__SYGUS_SOLVER_H

#include "context/cdlist.h"
#include "context/cdo.h"
#include "expr/node.h"
#include "expr/type_node.h"
#include "smt/assertions.h"
#include "smt/env_obj.h"
#include "util/synth_result.h"
#include "expr/sygus_grammar.h"

namespace cvc5::internal {

class SolverEngine;

namespace smt {

class SmtSolver;

/**
 * A solver for sygus queries.
 *
 * This class is responsible for responding to check-synth commands. It calls
 * check satisfiability using a separate SolverEngine "subsolver".
 *
 * This solver operates in two modes.
 *
 * If in incremental mode, then the "main" SolverEngine for SyGuS inputs only
 * maintains a (user-context) dependent state of SyGuS assertions, as well as
 * assertions corresponding to (recursive) function definitions. The subsolver
 * that solves SyGuS conjectures may be called to checkSat multiple times,
 * however, push/pop (which impact SyGuS constraints) impacts only the main
 * solver. This means that the conjecture being handled by the subsolver is
 * reconstructed when the SyGuS conjecture is updated. The key property that
 * this enables is that the subsolver does *not* get calls to push/pop,
 * although it may receive multiple check-sat if the sygus functions and
 * constraints are not updated between check-sat calls.
 *
 * If not in incremental mode, then the internal SyGuS conjecture is asserted
 * to the "main" SolverEngine.
 */
class SygusSolver : protected EnvObj
{
  using NodeList = context::CDList<Node>;

 public:
  SygusSolver(Env& env, SmtSolver& sms);
  ~SygusSolver();


struct CubeClauseInfo
{
  Node clause;
  std::set<uint64_t> survivors;
};


   std::vector<Node> d_impliedFailedSolutions;


   bool noteFailedSynthSolution(const std::map<Node, Node>& solMap,
                             const std::vector<Node>& cexVars,
                             const std::vector<Node>& cexValues);


    std::map<Node, std::vector<std::map<Node, Node>>>
    d_failedCounterexampleModels;


   Node mkClauseFromLiteralMask(const std::vector<Node>& literals,
                             uint64_t litMask);
bool cubeMaskSatisfiesLiteral(const std::vector<Node>& atoms,
                              uint64_t cubeMask,
                              Node lit);
bool cubeMaskSatisfiesClause(const std::vector<Node>& atoms,
                             uint64_t cubeMask,
                             Node clause);
Node simplifyCnfByDroppingImpliedClauses(Node body);
std::map<std::pair<Node, Node>, bool> d_cubeImpCache;
Node simplifyFormulaFixpoint(Node body);

bool cubeTermImplies(Node lhs, Node rhs);
Node simplifyOrClauseByImplication(Node clause);
Node simplifyAndCnfByImplication(Node body);
bool checkSynthUpperBoundByCubes(SynthResult& sr);
Node extractAntecedentFromSygusConstraint(Node fn, Node n);
Node extractAntecedentForSynthFun(Node fn);
void minimizeDnfDisjuncts(std::vector<Node>& disjuncts);
   bool checkSynthByCubes(SynthResult& sr);
    bool collectCubeAtoms(Node fn, std::vector<Node>& atoms);
    Node substituteFormalsToCallArgs(Node fn, Node n);
    Result cubeExists(Node cube);
    Result cubeAndNotGoalExists(Node cube, Node goal);
    Node mkCubeFromMask(const std::vector<Node>& atoms, uint64_t mask);
    Node minimizeGoodCube(const std::vector<Node>& lits, Node goal);

    Result cubeAndGoalExists(Node cube, Node goal);
  Node mkBlockingClauseFromMask(const std::vector<Node>& atoms, uint64_t mask);
  Node solveUpperBoundByCubes(Node fn,
                              Node goal,
                              const std::vector<Node>& atoms);

  bool addGoalImpliedTerminalPatterns(Node id, Node goal);

  bool goalImpliesCandidate(Node id, Node goal, Node candidate);


  bool addTopLevelBlockingPattern(Node id, Node p);

  bool terminalImpliesUnderAssumptions(Node id, Node terminal, Node rhs);

  bool terminalContradictsGoal(Node id, Node terminal, Node goal);

  bool addBadTerminalBlockingPatterns(Node id, Node bad);

  bool containsSynthFunCall(Node n, Node fn);

  Node extractGoalFromSygusConstraint(Node fn, Node n);

  Node extractGoalForSynthFun(Node fn);

  bool addGoalContradictingTerminalBlocks(Node id, Node goal);
  void initializeBlockingGrammar(Node fn, TypeNode blockingSygusType);
  bool noteFailedSynthSolution(const std::map<Node, Node>& solMap);
  void consumeNewFailedSynthSolutions();
  bool checkimpliedFailedSolution(Node id, Node candidate);
  void refreshBlockingGrammarTypes();
  void computeTerminalImplications(Node id);
  std::pair<std::vector<Node>, std::vector<Node>>
  lookupTerminalImplications(Node n);

  std::unordered_map<Node, SygusGrammar> d_blockingGrammars;
  std::unordered_map<Node, Node> d_blockingTopNts;
  size_t d_numProcessedFailedSols = 0;

  Node d_boundVars;

  Node d_universe;


  Node getBodyAssumption() const;

  bool extractCallArgsForSynthFun(Node fn);

  bool solutionImplies(Node id, Node lhs, Node rhs);

  bool addFailedSolutionMinimalPatterns(Node id, Node sol);


  std::map<Node, std::unordered_set<Node>> d_terminalImplies;
  std::map<Node, std::unordered_set<Node>> d_terminalImpliedBy;
  bool d_terminalImpliesComputed = false;
  bool addRuleToBlockingNt(Node id, Node nt, Node rule);

  bool addImpliedPatternRules(Node id, Node sol);

  /**
   * Bound accumulation (CVC5_SYGUS_ACCUMULATE): block a VALID candidate that
   * cannot improve the current bound S, i.e. sol => S (LB) or S => sol (UB).
   * Adds to the top blocking nonterminal F the rules
   *   sol, (and sol C), (and C sol), (or sol C), (or C sol).
   * Safe for the fixpoint enumerator: every blocked cube (LB) / clause (UB)
   * is already covered by S, and OR (LB) / AND (UB) combinations are built by
   * the solver itself (S := S or T, resp. S := S and T).
   */
  bool blockUselessCandidate(Node id, Node sol);

  /**
   * Monotone lifting (CVC5_SYGUS_MONO) in the signed-summand lattice.
   * blockingNtSigned(id, nt, +1): every term of nonterminal nt of id's
   * blocking grammar is >= 0 under the assumptions; with sign -1: <= 0.
   * Cached per (function, nonterminal, sign). Base rules are checked by SMT;
   * recursive rules must be ADDs of nonterminals / base terms of that sign.
   */
  bool blockingNtSigned(Node id, Node nt, int sign);
  std::map<std::tuple<Node, Node, int>, bool> d_monoSignCache;

  /**
   * The hole nonterminals for lifts: pos = a Real/Int nonterminal with a
   * recursive ADD rule all of whose terms are >= 0 (sums of positive atoms),
   * neg = one all of whose terms are <= 0 (sums of negated atoms). Either may
   * be null. Blocking (+ t pos) removes the upward cone of t, (+ t neg) the
   * downward cone, in the lattice of signed summands.
   */
  void pickLiftNts(Node id, Node& pos, Node& neg);

  /**
   * The two holes of the signed metric grammar's syntactic cones (see
   * conePatterns): RP = nonempty sums of D and 1, RM = nonempty sums of D.
   */
  void pickConeNts(Node id, Node& RP, Node& RM);

  /**
   * Like addRuleToBlockingNt, but adds several rules and re-resolves the
   * blocking grammar (and updates the enumerator) only once.
   */
  bool addRulesToBlockingNt(Node id, Node nt, const std::vector<Node>& rules);



  /**
   * Add variable declaration.
   *
   * Declared SyGuS variables may be used in SyGuS constraints, in which they
   * are assumed to be universally quantified.
   *
   * In SyGuS semantics, declared functions are treated in the same manner as
   * declared variables, i.e. as universally quantified (function) variables
   * which can occur in the SyGuS constraints that compose the conjecture to
   * which a function is being synthesized. Thus declared functions should use
   * this method as well.
   */
  void declareSygusVar(Node var);

  /**
   * Add a function-to-synthesize declaration.
   *
   * The given type may not correspond to the actual function type but to a
   * datatype encoding the syntax restrictions for the
   * function-to-synthesize. In this case this information is stored to be used
   * during solving.
   *
   * vars contains the arguments of the function-to-synthesize. These variables
   * are also stored to be used during solving.
   *
   * isInv determines whether the function-to-synthesize is actually an
   * invariant. This information is necessary if we are dumping a command
   * corresponding to this declaration, so that it can be properly printed.
   */
  void declareSynthFun(Node func,
                       TypeNode type,
                       bool isInv,
                       const std::vector<Node>& vars);


  void declareSynthFun(Node func,
                     TypeNode sygusType,
                     TypeNode blockingSygusType,
                     TypeNode blockingGeneratorSygusType,
                     bool isInv,
                     const std::vector<Node>& vars);

  /** Add a regular sygus constraint or assumption.*/
  void assertSygusConstraint(Node n, bool isAssume);

  /** @return sygus constraints .*/
  std::vector<Node> getSygusConstraints() const;

  /** @return sygus assumptions .*/
  std::vector<Node> getSygusAssumptions() const;

  /**
   * Add an invariant constraint.
   *
   * Invariant constraints are not explicitly declared: they are given in terms
   * of the invariant-to-synthesize, the pre condition, transition relation and
   * post condition. The actual constraint is built based on the inputs of these
   * place holder predicates :
   *
   * PRE(x) -> INV(x)
   * INV() ^ TRANS(x, x') -> INV(x')
   * INV(x) -> POST(x)
   *
   * The regular and primed variables are retrieved from the declaration of the
   * invariant-to-synthesize.
   */
  void assertSygusInvConstraint(Node inv, Node pre, Node trans, Node post);
  /**
   * Assert a synthesis conjecture to the current context and call
   * check().  Returns sat, unsat, or unknown result.
   *
   * The actual synthesis conjecture is built based on the previously
   * communicated information to this module (universal variables, defined
   * functions, functions-to-synthesize, and which constraints compose it). The
   * built conjecture is a higher-order formula of the form
   *
   * exists f1...fn . forall v1...vm . F
   *
   * in which f1...fn are the functions-to-synthesize, v1...vm are the declared
   * universal variables and F is the set of declared constraints.
   */
  SynthResult checkSynth(bool isNext);
  /**
   * Get synth solution.
   *
   * This method returns true if we are in a state immediately preceded by
   * a successful call to checkSynth.
   *
   * This method adds entries to sol_map that map functions-to-synthesize with
   * their solutions, for all active conjectures. This should be called
   * immediately after the solver answers unsat for sygus input.
   *
   * Specifically, given a sygus conjecture of the form
   *   exists x1...xn. forall y1...yn. P( x1...xn, y1...yn )
   * where x1...xn are second order bound variables, we map each xi to
   * lambda term in sol_map such that
   *    forall y1...yn. P( sol_map[x1]...sol_map[xn], y1...yn )
   * is a valid formula.
   */
  bool getSynthSolutions(std::map<Node, Node>& sol_map);
  /**
   * Same as getSynthSolutions, but always returns the raw candidate of the
   * enumerator, ignoring the accumulated bound (used inside checkSynth).
   */
  bool getSynthSolutionsRaw(std::map<Node, Node>& sol_map);

  void debugPrintNewFailedSynthSolutions();
  size_t d_numPrintedFailedSols = 0;
  /**
   * Same as above, but used for getting synthesis solutions from a "subsolver"
   * that has been initialized to assert the synthesis conjecture as a
   * normal assertion.
   *
   * This method returns true if we are in a state immediately preceded by
   * a successful call to checkSat, where this SolverEngine has an asserted
   * synthesis conjecture.
   */
  bool getSubsolverSynthSolutions(std::map<Node, Node>& solMap);


  bool getFailedSynthSolutions(
    std::map<Node, std::vector<std::map<Node, Node>>>& solMap);

  bool getSubsolverFailedSynthSolutions(
      std::map<Node, std::vector<std::map<Node, Node>>>& solMap);

  /**
   * Returns true if we can trust the results of synthesis solutions for
   * solvers that use the given options. This is false e.g. if we are using an
   * approximate checking algorithm for solution correctness.
   */
  static bool canTrustSynthesisResult(const Options& opts);
  /**
   * Get the list of synthesis functions in the current context, each paired
   * with their corresponding grammar (if one exists).
   */
  std::vector<std::pair<Node, TypeNode>> getSynthFunctions() const;

 private:
  /**
   * Check that a solution to a synthesis conjecture is indeed a solution.
   *
   * The check is made by determining if the negation of the synthesis
   * conjecture in which the functions-to-synthesize have been replaced by the
   * synthesized solutions, which is a quantifier-free formula, is
   * unsatisfiable. If not, then the found solutions are wrong.
   *
   * @param as The background assertions, which may include define-fun and
   * define-fun-rec,
   * @param sol_map Map from functions-to-synthesize to their solution (of the
   * same type) for the asserted synthesis conjecture.
   */
  void checkSynthSolution(Assertions& as, const std::map<Node, Node>& solMap);
  /**
   * Check definitions in sygus datatype tn, which ensures that all
   * sygus constructors do not have illegal free variables.
   * We do not yet compute expanded definition form, which is done in the
   * internal solver.
   */
  void checkDefinitionsSygusDt(const Node& fn, TypeNode tn) const;
  /** List to vector helper */
  static std::vector<Node> listToVector(const NodeList& list);
  /**
   * Initialize SyGuS subsolver based on the assertions from the "main" solver.
   * This is used for check-synth using a subsolver, and for check-synth-sol.
   * This constructs a subsolver se, and makes calls to add all define-fun
   * and auxilary assertions.
   */
  void initializeSygusSubsolver(std::unique_ptr<SolverEngine>& se,
                                Assertions& as);
  /** Are we using a subsolver for the SyGuS query? */
  bool usingSygusSubsolver() const;
  /** The SMT solver. */
  SmtSolver& d_smtSolver;
  /**
   * sygus variables declared (from "declare-var" and "declare-fun" commands)
   *
   * The SyGuS semantics for declared variables is that they are implicitly
   * universally quantified in the constraints.
   */
  NodeList d_sygusVars;
  /** sygus constraints */
  NodeList d_sygusConstraints;
  /** sygus assumptions */
  NodeList d_sygusAssumps;
  /** functions-to-synthesize */
  NodeList d_sygusFunSymbols;
  /** The current sygus conjecture */
  Node d_conj;
  /**
   * The list of synthesis functions that were trivial (not contained in the
   * conjecture but were specified via synth-fun).
   */
  std::vector<Node> d_trivialFuns;
  /**
   * Whether we need to reconstruct the sygus conjecture.
   *
   * The sygus conjecture is stale if either:
   * (1) no sygus conjecture has been added as an assertion to this SMT engine,
   * (2) there is a sygus conjecture that has been added as an assertion
   * internally to this SMT engine, and there have been further calls such that
   * the asserted conjecture is no longer up-to-date.
   *
   * This flag should be set to true when new sygus constraints are asserted and
   * when functions-to-synthesize are declared.
   */
  context::CDO<bool> d_sygusConjectureStale;
  /**
   * The (context-dependent) pointer to the subsolver we have constructed.
   * This is used to verify if the current subsolver is current, in case
   * user-context dependent pop has a occurred. If this pointer does not match
   * d_subsolver, then d_subsolver must be reconstructed in this context.
   */
  context::CDO<SolverEngine*> d_subsolverCd;
  /**
   * The subsolver we are using. This is a separate copy of the SolverEngine
   * which has the asserted synthesis conjecture, i.e. a formula returned by
   * quantifiers::SygusUtils::mkSygusConjecture.
   */
  std::unique_ptr<SolverEngine> d_subsolver;

  std::vector<Node> d_prevSolutions;

  std::vector<Node> d_callArgs;

  Node d_bodyAssump;

  /**
   * Bound accumulation: the bound reported to the user, which may be an
   * OR (LB) / AND (UB) of several enumerated candidates. Null if unused.
   */
  Node d_reportedFn;
  Node d_reportedSol;

  /**
   * Real-valued bounds (pred_f returns Real/Int, e.g. Bonsai's metric bounds).
   * blockRealCandidate blocks t in the top blocking nonterminal (so every term
   * containing t disappears) when that is safe, see sygus_solver.cpp:
   *   LB: t failed,  UB: t covered.   Enabled by CVC5_SYGUS_REAL_BLOCK.
   * realGrammarIsIncreasing: every term of the synthesis grammar is >= 0 under
   * the assumptions and every recursive rule is a + (cached).
   */
  bool realGrammarIsIncreasing(Node fn);
  bool blockRealCandidate(Node fn, Node t, bool failed);
  /** Sandwich (CVC5_SYGUS_SANDWICH): is the rejected coefficient term
   * a*DistMin + b*DistMax + c an upper (LB) / lower (UB) bound of the target
   * for all inputs? tc is the term, used for its distance applications. */
  bool sandwichIsOppositeBound(
      Node fn, const Node& tc, long a, long b, long c, bool isLb);
  std::map<Node, bool> d_realIncCache;

  /**
   * Witness-completion stopping rule (CVC5_SYGUS_WITNESS_STOP). After a bound
   * S is accepted, build the witness W = { g := Vg } for every hidden shape g
   * whose bounding volume Vg is visible (from is_bounding_volume(Vg, g) in the
   * assumptions), and check with one quantifier-free query that S cannot be
   * improved by ANY formula/term over the visible variables:
   *   Bool lb: Phi & ~S & ~(Phi[W] & ~goal[W])   unsat
   *   Bool ub: Phi &  S & ~(Phi[W] &  goal[W])   unsat
   *   Real lb: Phi & ~(Phi[W] & E[W] <= S)       unsat
   *   Real ub: Phi & ~(Phi[W] & E[W] >= S)       unsat
   * If so, d_certifiedOptimal is set and the next check-synth-next returns
   * infeasible.
   */
  bool witnessCertifiesOptimal(Node fn, Node sol);
  /**
   * Point witnesses (CVC5_SYGUS_WITNESS_POINT): builds the witness query with
   * the box and tiny-shape witnesses for a topological goal, or returns null.
   * See the comment above its definition.
   */
  Node pointWitnessQuery(Node phi,
                         Node goal,
                         Node sApp,
                         bool isLb,
                         const std::vector<Node>& from,
                         const std::vector<Node>& to,
                         std::vector<Node>& pointVars,
                         std::vector<std::string>& names);
  bool d_certifiedOptimal = false;
};

}  // namespace smt
}  // namespace cvc5::internal

#endif /* CVC5__SMT__SYGUS_SOLVER_H */
