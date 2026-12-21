import PtolCAT0.Spec
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Lean statements: Theorem 5.4(2), the graphs `G_t` for `t ≥ 7`, and the witness clauses of Theorem 5.2(1)

* `stmt_thm_min_t7_2` (Theorem 5.4(2), `thm:min_t7`): for every `t ≥ 7` there is a connected simple graph whose edge
  set partitions into `t` cliques of size `4`, with no `(2,2)`-bipartition, and with
  `4t − κ_P(G) ≤ 4t − L(G) ≤ 1 − (5t − 1)²/(8t(t + 1)(2t − 1)) < 1`. Only the existence is stated; the equality
  `28 − L(F₇) = 1167/1456` at `t = 7` is not stated.
* `stmt_thm_min_t7_2_asymp`: the bound is `1 − 25/(16t) + O(t⁻²)`, with an explicit constant.
* `stmt_thm_uniform_witness` (Theorem 5.2(1), `thm:uniform`, the witness clauses): the infimum `c₄*` of
  `4t − κ_P(G)` over non-`(2,2)`-bipartitionable `K₄`-decomposed graphs is at most `1167/1456`, witnessed at `t = 7`,
  and `4t − κ_P(G) ≤ 1` holds for connected such graphs with arbitrarily large `t`. The lower bound `c₄* ≥ 1/44` is
  `stmt_thm_uniform_main` (`Spec19.lean`).
-/

namespace PtolCAT0

/-- The bound `1 − (5t − 1)²/(8t(t + 1)(2t − 1))` of Theorem 5.4(2). -/
noncomputable def minT7Bound (t : ℝ) : ℝ := 1 - (5 * t - 1) ^ 2 / (8 * t * (t + 1) * (2 * t - 1))

/-- **Theorem 5.4(2)** (`thm:min_t7`), without the equality at `t = 7`: for every integer `t ≥ 7` there is a connected
finite simple graph whose edge set partitions into `t` cliques of size `4`, with no `(2,2)`-bipartition, and with
`4t − κ_P(G) ≤ 4t − L(G) ≤ 1 − (5t − 1)²/(8t(t + 1)(2t − 1)) < 1`. -/
def stmt_thm_min_t7_2 : Prop :=
  ∀ t : ℕ, 7 ≤ t →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (K : Fin t → Finset V), IsCliqueDecomp G 4 t K ∧ G.Connected ∧ (¬ ∃ p, IsTwoTwoBipartition K p) ∧
      4 * (t : ℝ) - kappaP G ≤ 4 * t - tripodL G ∧ 4 * (t : ℝ) - tripodL G ≤ minT7Bound t ∧ minT7Bound t < 1

/-- The bound of Theorem 5.4(2) is `1 − 25/(16t) + O(t⁻²)`: `minT7Bound t ≤ 1 − 25/(16t) + C/t²` for all `t ≥ 7`. -/
def stmt_thm_min_t7_2_asymp : Prop :=
  ∃ C : ℝ, ∀ t : ℕ, 7 ≤ t → minT7Bound t ≤ 1 - 25 / (16 * t) + C / (t : ℝ) ^ 2

/-- **Theorem 5.2(1)** (`thm:uniform`), the witness clauses: there is a non-`(2,2)`-bipartitionable `K₄`-decomposed
finite simple graph with `t = 7` cliques and `28 − κ_P(G) ≤ 1167/1456` (so `c₄* ≤ 1167/1456`), and for every `N`
there is a connected non-`(2,2)`-bipartitionable `K₄`-decomposed finite simple graph with `t ≥ N` cliques and
`4t − κ_P(G) ≤ 1`. -/
def stmt_thm_uniform_witness : Prop :=
  (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (K : Fin 7 → Finset V), IsCliqueDecomp G 4 7 K ∧ (¬ ∃ p, IsTwoTwoBipartition K p) ∧
      28 - kappaP G ≤ 1167 / 1456) ∧
    ∀ N : ℕ, ∃ (t : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (K : Fin t → Finset V), N ≤ t ∧ IsCliqueDecomp G 4 t K ∧ G.Connected ∧ (¬ ∃ p, IsTwoTwoBipartition K p) ∧
      4 * (t : ℝ) - kappaP G ≤ 1

end PtolCAT0
