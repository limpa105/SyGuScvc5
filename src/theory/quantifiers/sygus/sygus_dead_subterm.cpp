/******************************************************************************
 * This file is part of the cvc5 project.
 * ****************************************************************************
 *
 * Dead subterm check for the sygus enumerator (saturation against a blocking
 * grammar). See sygus_dead_subterm.h.
 */

#include "theory/quantifiers/sygus/sygus_dead_subterm.h"

#include <algorithm>
#include <cstdlib>
#include <map>
#include <set>
#include <sstream>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#include "base/output.h"
#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/node_manager.h"
#include "theory/datatypes/sygus_datatype_utils.h"

using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace quantifiers {

// [dead-subterm impl begin]
namespace {

// ---------------------------------------------------------------------------
// Regular tree grammars in a neutral form (no cvc5 types): tested standalone.
// ---------------------------------------------------------------------------

/** A node of a rule template: a hole (a nonterminal) or a symbol applied to
 * subterms. Symbols are interned integers; a symbol fixes its arity. */
struct RtgTerm
{
  int d_sym = -1;
  int d_hole = -1;
  std::vector<int> d_kids;
};

/** Nonterminals are 0 .. d_rules.size()-1; d_rules[n] lists the root terms of
 * the rules of n; terms live in the arena d_terms. */
struct Rtg
{
  int d_start = 0;
  std::vector<RtgTerm> d_terms;
  std::vector<std::vector<int>> d_rules;
};

/**
 * Bottom-up subset automaton of a blocking grammar B, and the two fixpoints
 * that decide "is every candidate of G containing t blocked?".
 *
 * A term u is summarised by the set Q(u) of states of B that accept it (the
 * nonterminals of B that generate u, plus the inner positions of rules of B
 * that u matches). A candidate is blocked if Q(u) contains the start symbol
 * of B for u the candidate itself or one of its pooled subterms (those that
 * sit at a nonterminal of G). Only the sets of unblocked terms are tracked:
 * a blocked subterm blocks everything above it.
 */
class RtgBlockChecker
{
 public:
  /** Returns false if the precomputation exceeds the budget. */
  bool init(const Rtg& g, const Rtg& b, size_t budget)
  {
    d_g = g;
    d_numNtsB = b.d_rules.size();
    d_numStates = d_numNtsB;
    d_bStart = b.d_start;
    d_trans.clear();
    d_sets.clear();
    d_setIds.clear();
    d_stepMemo.clear();
    std::vector<std::vector<int>> eps(d_numNtsB);
    for (size_t n = 0; n < d_numNtsB; ++n)
    {
      for (int root : b.d_rules[n])
      {
        const RtgTerm& x = b.d_terms[root];
        if (x.d_hole >= 0)
        {
          eps[x.d_hole].push_back(static_cast<int>(n));  // N ::= M
        }
        else
        {
          addTransitions(b, root, static_cast<int>(n));
        }
      }
    }
    d_closure.assign(d_numNtsB, std::vector<int>());
    for (size_t s = 0; s < d_numNtsB; ++s)
    {
      std::set<int> seen;
      std::vector<int> stack;
      seen.insert(static_cast<int>(s));
      stack.push_back(static_cast<int>(s));
      while (!stack.empty())
      {
        int cur = stack.back();
        stack.pop_back();
        for (int nx : eps[cur])
        {
          if (seen.insert(nx).second) stack.push_back(nx);
        }
      }
      d_closure[s].assign(seen.begin(), seen.end());
    }
    d_rules.clear();
    for (size_t n = 0; n < d_g.d_rules.size(); ++n)
    {
      for (int root : d_g.d_rules[n])
      {
        Rule r;
        r.d_nt = static_cast<int>(n);
        r.d_root = root;
        collectHoles(root, r);
        d_rules.push_back(r);
      }
    }
    d_assign.assign(d_g.d_terms.size(), -1);
    d_u.assign(d_g.d_rules.size(), std::set<int>());
    d_budget = budget;
    return fixpointUnmarked();
  }

  /** The id of the state set of sym(u1..uk), given the ids for u1..uk. */
  int stepSet(int sym, const std::vector<int>& kidSets)
  {
    std::pair<int, std::vector<int>> key(sym, kidSets);
    auto itm = d_stepMemo.find(key);
    if (itm != d_stepMemo.end()) return itm->second;
    std::vector<int> out;
    auto itt = d_trans.find(sym);
    if (itt != d_trans.end())
    {
      for (const Trans& tr : itt->second)
      {
        if (tr.d_kids.size() != kidSets.size()) continue;
        bool ok = true;
        for (size_t i = 0; i < kidSets.size() && ok; ++i)
        {
          const std::vector<int>& s = d_sets[kidSets[i]];
          ok = std::binary_search(s.begin(), s.end(), tr.d_kids[i]);
        }
        if (!ok) continue;
        if (static_cast<size_t>(tr.d_target) < d_numNtsB)
        {
          const std::vector<int>& cl = d_closure[tr.d_target];
          out.insert(out.end(), cl.begin(), cl.end());
        }
        else
        {
          out.push_back(tr.d_target);
        }
      }
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    int id;
    auto its = d_setIds.find(out);
    if (its != d_setIds.end())
    {
      id = its->second;
    }
    else
    {
      id = static_cast<int>(d_sets.size());
      d_sets.push_back(out);
      d_setIds[out] = id;
    }
    d_stepMemo[key] = id;
    return id;
  }

  /**
   * Is every candidate of G that contains, at nonterminal T, a term whose
   * state set is tSet blocked? unknown is set if the budget ran out (the
   * answer is then false).
   */
  bool allCompletionsBlocked(int T, int tSet, size_t budget, bool& unknown)
  {
    unknown = false;
    const size_t nnts = d_g.d_rules.size();
    if (T < 0 || static_cast<size_t>(T) >= nnts)
    {
      unknown = true;
      return false;
    }
    if (hasStart(tSet)) return true;       // t itself is blocked
    if (T == d_g.d_start) return false;    // t is an unblocked candidate
    d_budget = budget;
    // m[N]: state sets of the unblocked terms of N that contain t
    std::vector<std::set<int>> m(nnts);
    m[T].insert(tSet);
    // last[r][p]: size of m[hole p of rule r] when (r, p) was last expanded
    std::vector<std::vector<size_t>> last(d_rules.size());
    for (size_t ri = 0; ri < d_rules.size(); ++ri)
    {
      last[ri].assign(d_rules[ri].d_holes.size(), 0);
    }
    bool changed = true;
    while (changed)
    {
      changed = false;
      for (size_t ri = 0; ri < d_rules.size(); ++ri)
      {
        const Rule& r = d_rules[ri];
        for (size_t p = 0; p < r.d_holes.size(); ++p)
        {
          const size_t sz = m[r.d_holeNts[p]].size();
          if (sz == last[ri][p]) continue;
          last[ri][p] = sz;
          // hole p ranges over the marked terms, the others over all terms
          std::vector<std::vector<int>> dom(r.d_holes.size());
          bool empty = false;
          for (size_t q = 0; q < r.d_holes.size(); ++q)
          {
            const std::set<int>& src = q == p ? m[r.d_holeNts[q]]
                                              : d_u[r.d_holeNts[q]];
            dom[q].assign(src.begin(), src.end());
            if (dom[q].empty()) empty = true;
          }
          if (empty) continue;
          std::vector<size_t> idx(dom.size(), 0);
          while (true)
          {
            if (d_budget == 0)
            {
              unknown = true;
              return false;
            }
            --d_budget;
            for (size_t q = 0; q < dom.size(); ++q)
            {
              d_assign[r.d_holes[q]] = dom[q][idx[q]];
            }
            int e = evalRule(r);
            if (e >= 0)
            {
              if (r.d_nt == d_g.d_start) return false;  // unblocked candidate
              if (m[r.d_nt].insert(e).second) changed = true;
            }
            size_t q = 0;
            while (q < dom.size() && ++idx[q] == dom[q].size())
            {
              idx[q] = 0;
              ++q;
            }
            if (q == dom.size()) break;
          }
        }
      }
    }
    return true;
  }

  size_t numStates() const { return d_numStates; }
  size_t numSets() const { return d_sets.size(); }

 private:
  struct Trans
  {
    std::vector<int> d_kids;
    int d_target = 0;
  };
  struct Rule
  {
    int d_nt = 0;
    int d_root = 0;
    std::vector<int> d_holes;    // term ids of the hole leaves
    std::vector<int> d_holeNts;  // their nonterminals
  };

  bool hasStart(int setId) const
  {
    const std::vector<int>& s = d_sets[setId];
    return std::binary_search(s.begin(), s.end(), d_bStart);
  }

  /** transitions of B for the non-hole term termId, accepted in target */
  void addTransitions(const Rtg& b, int termId, int target)
  {
    const RtgTerm& x = b.d_terms[termId];
    Trans tr;
    tr.d_target = target;
    for (int kid : x.d_kids)
    {
      const RtgTerm& k = b.d_terms[kid];
      if (k.d_hole >= 0)
      {
        tr.d_kids.push_back(k.d_hole);
      }
      else
      {
        int q = static_cast<int>(d_numStates++);
        addTransitions(b, kid, q);
        tr.d_kids.push_back(q);
      }
    }
    d_trans[x.d_sym].push_back(tr);
  }

  void collectHoles(int termId, Rule& r) const
  {
    const RtgTerm& x = d_g.d_terms[termId];
    if (x.d_hole >= 0)
    {
      r.d_holes.push_back(termId);
      r.d_holeNts.push_back(x.d_hole);
      return;
    }
    for (int kid : x.d_kids) collectHoles(kid, r);
  }

  /** state set of a template of G under d_assign; -1 if it is blocked */
  int evalTerm(int termId)
  {
    const RtgTerm& x = d_g.d_terms[termId];
    if (x.d_hole >= 0) return d_assign[termId];
    std::vector<int> ks;
    ks.reserve(x.d_kids.size());
    for (int kid : x.d_kids)
    {
      int e = evalTerm(kid);
      if (e < 0) return -1;
      ks.push_back(e);
    }
    return stepSet(x.d_sym, ks);
  }

  /** the term built by rule r is pooled: it is blocked if B accepts it */
  int evalRule(const Rule& r)
  {
    int e = evalTerm(r.d_root);
    if (e >= 0 && hasStart(e)) return -1;
    return e;
  }

  /** d_u[N]: the state sets of the unblocked terms of N */
  bool fixpointUnmarked()
  {
    std::vector<std::vector<size_t>> last(d_rules.size());
    std::vector<char> done(d_rules.size(), 0);
    bool changed = true;
    while (changed)
    {
      changed = false;
      for (size_t ri = 0; ri < d_rules.size(); ++ri)
      {
        const Rule& r = d_rules[ri];
        std::vector<size_t> sizes;
        for (int hn : r.d_holeNts) sizes.push_back(d_u[hn].size());
        if (done[ri] && sizes == last[ri]) continue;
        done[ri] = 1;
        last[ri] = sizes;
        std::vector<std::vector<int>> dom(r.d_holes.size());
        bool empty = false;
        for (size_t q = 0; q < r.d_holes.size(); ++q)
        {
          const std::set<int>& src = d_u[r.d_holeNts[q]];
          dom[q].assign(src.begin(), src.end());
          if (dom[q].empty()) empty = true;
        }
        if (empty) continue;
        std::vector<size_t> idx(dom.size(), 0);
        while (true)
        {
          if (d_budget == 0) return false;
          --d_budget;
          for (size_t q = 0; q < dom.size(); ++q)
          {
            d_assign[r.d_holes[q]] = dom[q][idx[q]];
          }
          int e = evalRule(r);
          if (e >= 0 && d_u[r.d_nt].insert(e).second) changed = true;
          size_t q = 0;
          while (q < dom.size() && ++idx[q] == dom[q].size())
          {
            idx[q] = 0;
            ++q;
          }
          if (q == dom.size()) break;
        }
      }
    }
    return true;
  }

  Rtg d_g;
  size_t d_numNtsB = 0;
  size_t d_numStates = 0;
  int d_bStart = 0;
  std::map<int, std::vector<Trans>> d_trans;
  std::vector<std::vector<int>> d_closure;
  std::vector<std::vector<int>> d_sets;
  std::map<std::vector<int>, int> d_setIds;
  std::map<std::pair<int, std::vector<int>>, int> d_stepMemo;
  std::vector<Rule> d_rules;
  std::vector<int> d_assign;
  std::vector<std::set<int>> d_u;
  size_t d_budget = 0;
};

}  // namespace

// ---------------------------------------------------------------------------
// cvc5 side: sygus datatypes -> neutral grammars
// ---------------------------------------------------------------------------

struct SygusDeadSubterm::Impl
{
  Impl() : d_budget(200000)
  {
    const char* b = std::getenv("CVC5_SYGUS_DEAD_SUBTERM_BUDGET");
    if (b != nullptr)
    {
      long v = std::atol(b);
      if (v > 0) d_budget = static_cast<size_t>(v);
    }
  }

  /** The symbol of a (non-hole) node: a leaf is its own symbol; an
   * application is identified by kind, operator and arity, which is what
   * structural template matching compares. */
  int symbolOf(const Node& n)
  {
    if (n.getNumChildren() == 0)
    {
      auto it = d_leafSyms.find(n);
      if (it != d_leafSyms.end()) return it->second;
      d_leafSyms[n] = d_numSyms;
      return d_numSyms++;
    }
    Node op = n.hasOperator() ? n.getOperator() : Node::null();
    std::tuple<int, Node, size_t> key(
        static_cast<int>(n.getKind()), op, n.getNumChildren());
    auto it = d_opSyms.find(key);
    if (it != d_opSyms.end()) return it->second;
    d_opSyms[key] = d_numSyms;
    return d_numSyms++;
  }

  /** Add the builtin template n to g; holes maps the builtin hole variables
   * to nonterminals. Returns the term id, or -1 if a hole occurs twice. */
  int convertTempl(const Node& n,
                   const std::unordered_map<Node, int>& holes,
                   std::unordered_map<Node, bool>& used,
                   Rtg& g)
  {
    auto ith = holes.find(n);
    if (ith != holes.end())
    {
      if (used.find(n) != used.end()) return -1;
      used[n] = true;
      RtgTerm x;
      x.d_hole = ith->second;
      g.d_terms.push_back(x);
      return static_cast<int>(g.d_terms.size()) - 1;
    }
    RtgTerm x;
    x.d_sym = symbolOf(n);
    for (const Node& c : n)
    {
      int k = convertTempl(c, holes, used, g);
      if (k < 0) return -1;
      x.d_kids.push_back(k);
    }
    g.d_terms.push_back(x);
    return static_cast<int>(g.d_terms.size()) - 1;
  }

  /** The grammar of the sygus datatype stn. The templates are built exactly
   * as the membership test builds them (one fresh hole per argument). */
  bool convert(const TypeNode& stn, Rtg& g, std::map<TypeNode, int>& index)
  {
    std::vector<TypeNode> todo;
    todo.push_back(stn);
    index[stn] = 0;
    g.d_start = 0;
    g.d_rules.push_back(std::vector<int>());
    for (size_t i = 0; i < todo.size(); ++i)
    {
      TypeNode tn = todo[i];
      if (tn.isNull() || !tn.isDatatype() || !tn.getDType().isSygus())
      {
        return false;
      }
      const DType& dt = tn.getDType();
      for (size_t c = 0, ncons = dt.getNumConstructors(); c < ncons; ++c)
      {
        const DTypeConstructor& cons = dt[c];
        Node cop = cons.getConstructor();
        NodeManager* nm = cop.getNodeManager();
        std::vector<Node> args;
        args.push_back(cop);
        std::unordered_map<Node, int> holes;
        for (size_t j = 0, nargs = cons.getNumArgs(); j < nargs; ++j)
        {
          TypeNode at = cons.getArgType(j);
          if (at.isNull() || !at.isDatatype() || !at.getDType().isSygus())
          {
            return false;
          }
          int ai;
          auto iti = index.find(at);
          if (iti == index.end())
          {
            ai = static_cast<int>(todo.size());
            index[at] = ai;
            todo.push_back(at);
            g.d_rules.push_back(std::vector<int>());
          }
          else
          {
            ai = iti->second;
          }
          std::stringstream ss;
          ss << "DS_HOLE_" << cons.getName() << "_" << j;
          Node holeS = NodeManager::mkBoundVar(ss.str(), at);
          args.push_back(holeS);
          Node holeB = datatypes::utils::sygusToBuiltin(holeS, true);
          if (holes.find(holeB) != holes.end()) return false;
          holes[holeB] = ai;
        }
        Node templS = nm->mkNode(Kind::APPLY_CONSTRUCTOR, args);
        Node templB = datatypes::utils::sygusToBuiltin(templS, true);
        std::unordered_map<Node, bool> used;
        int root = convertTempl(templB, holes, used, g);
        // every argument must occur exactly once in the template
        if (root < 0 || used.size() != holes.size()) return false;
        g.d_rules[i].push_back(root);
      }
    }
    return true;
  }

  /** state set (of the current blocking automaton) of a concrete term */
  int run(const Node& t)
  {
    auto it = d_run.find(t);
    if (it != d_run.end()) return it->second;
    std::vector<int> ks;
    for (const Node& c : t) ks.push_back(run(c));
    int id = d_chk.stepSet(symbolOf(t), ks);
    d_run[t] = id;
    return id;
  }

  std::unordered_map<Node, int> d_leafSyms;
  std::map<std::tuple<int, Node, size_t>, int> d_opSyms;
  int d_numSyms = 0;
  TypeNode d_gst;
  TypeNode d_bst;
  bool d_gOk = false;
  bool d_ok = false;
  Rtg d_g;
  std::map<TypeNode, int> d_gIndex;
  RtgBlockChecker d_chk;
  std::unordered_map<Node, int> d_run;
  size_t d_budget;
};

SygusDeadSubterm::SygusDeadSubterm() : d_impl(new Impl) {}

SygusDeadSubterm::~SygusDeadSubterm() {}

bool SygusDeadSubterm::allCompletionsBlocked(const TypeNode& gst,
                                             const TypeNode& tn,
                                             const Node& t,
                                             const TypeNode& bst)
{
  Impl& im = *d_impl;
  if (gst.isNull() || bst.isNull() || tn.isNull() || t.isNull())
  {
    return false;
  }
  if (im.d_gst != gst)
  {
    im.d_gst = gst;
    im.d_g = Rtg();
    im.d_gIndex.clear();
    im.d_gOk = im.convert(gst, im.d_g, im.d_gIndex);
    im.d_bst = TypeNode();
    Trace("sygus-dead") << "[DEAD] synthesis grammar: "
                        << (im.d_gOk ? "ok, " : "NOT supported, ")
                        << im.d_g.d_rules.size() << " nonterminals\n";
  }
  if (im.d_bst != bst)
  {
    // the blocking grammar changed: rebuild its automaton
    im.d_bst = bst;
    im.d_run.clear();
    im.d_ok = false;
    if (im.d_gOk)
    {
      Rtg b;
      std::map<TypeNode, int> bindex;
      if (im.convert(bst, b, bindex))
      {
        im.d_ok = im.d_chk.init(im.d_g, b, im.d_budget);
      }
    }
    Trace("sygus-dead") << "[DEAD] blocking grammar: "
                        << (im.d_ok ? "ok, " : "NOT usable, ")
                        << im.d_chk.numStates() << " states, "
                        << im.d_chk.numSets() << " state sets\n";
  }
  if (!im.d_ok) return false;
  auto it = im.d_gIndex.find(tn);
  if (it == im.d_gIndex.end()) return false;
  bool unknown = false;
  bool dead =
      im.d_chk.allCompletionsBlocked(it->second, im.run(t), im.d_budget, unknown);
  if (unknown)
  {
    Trace("sygus-dead") << "[DEAD] over budget for " << t << "\n";
  }
  return dead;
}
// [dead-subterm impl end]

}  // namespace quantifiers
}  // namespace theory
}  // namespace cvc5::internal
