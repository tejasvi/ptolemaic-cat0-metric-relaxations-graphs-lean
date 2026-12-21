import PtolCAT0.Spec12

/-!
# Lean statement: Proposition 4.5(2), the connected counterexamples for every `s ≥ 7`, in the `L`, `κ_P`, `κ_m` form

Proposition 4.5(2) (`prop:counterex`, l.490–507): for every integer `s ≥ 7` there is a connected graph `G_s` whose edge
set partitions into `t_s` cliques of size `s` with `L(G_s) < (s²/4) t_s = κ_P(G_s)`.

* Only the existence of such a graph is stated. The paper's witness (the symplectic generalized quadrangle `W(2^b)`,
  König's line-colouring theorem, and gluing one vertex of each connected component into a cut vertex) is not part of
  the statement, and the proof may use a different witness.
* The parts of Proposition 4.5(2) about `κ_tree`, `κ_Hilb`, `κ_ℍ` and the CAT(0) relaxation `κ` are not stated.
* The value of `κ_m` follows from `κ_P ≤ κ_m ≤ (s²/4) t_s` (Lemma 1.1), as in `stmt_prop_counterex5_P`.
-/

namespace PtolCAT0

/-- **Proposition 4.5(2)** (`prop:counterex`), the parts not involving trees, Hilbert or hyperbolic spaces or `κ`: for
every integer `s ≥ 7` there is a connected finite simple graph whose edge set partitions into `t ≥ 1` cliques of size
`s` with `L(G) < (s²/4) t = κ_P(G) = κ_m(G)`. -/
def stmt_prop_counterex_ge7_P : Prop :=
  ∀ s : ℕ, 7 ≤ s →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (t : ℕ)
      (K : Fin t → Finset V), 1 ≤ t ∧ IsCliqueDecomp G s t K ∧ G.Connected ∧
      tripodL G < (s : ℝ) ^ 2 / 4 * t ∧ kappaP G = (s : ℝ) ^ 2 / 4 * t ∧ kappaM G = (s : ℝ) ^ 2 / 4 * t

end PtolCAT0
