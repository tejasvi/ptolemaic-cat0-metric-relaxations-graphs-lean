import PtolCAT0.Spec2

/-!
# Lean statements: Theorem 5.2 (uniform gap and fractional packing for `s = 4`)

* `stmt_thm_uniform_main` (Theorem 5.2(1), `thm:uniform`, `main.tex` l.586–592, the main inequality): if the edges of
  a finite simple graph `G` partition into `t ≥ 1` cliques of size `4` and `G` has no `(2,2)`-bipartition, then
  `κ(G) ≤ κ_P(G) ≤ 4t − 1/44`. Over all such graphs this is the lower bound `c₄* ≥ 1/44` for the infimum
  `c₄* = inf (4t − κ_P(G))`; the witness clauses of Theorem 5.2(1) are `stmt_thm_uniform_witness` (`Spec17`).
* `stmt_thm_uniform_packing` (Theorem 5.2(2), l.594–597): for every `K₄`-decomposed simple graph,
  `4t − κ(G) ≥ 4t − κ_P(G) ≥ ν₄*(G)/44`, where (l.580–583) `𝒪₄(G)` is the family of nonempty subcollections `𝓕` of
  the cliques such that `G[𝓕]` has no `(2,2)`-bipartition relative to `𝓕` (`obs4`), and
  `ν₄*(G) = max {∑_{𝓕 ∈ 𝒪₄(G)} w_𝓕 : w_𝓕 ≥ 0, ∑_{𝓕 ∋ K} w_𝓕 ≤ 1 for every clique K}` (`nu4`; the maximum of a
  bounded linear program over a nonempty compact polytope, written as a supremum).

**Remark (the constant `1/44` without Theorem 5.4(1)).** The paper's proof of Theorem 5.2(1) (l.601–607) uses
Theorem 5.4(1) (computer-assisted) only to get `t ≥ 7` for a connected non-`(2,2)`-bipartitionable component, whence
the minimal clique defect satisfies `δ₀ ≤ Δ/7`. The weaker bound `t ≥ 3` suffices, and it holds trivially: a connected
`K₄`-decomposition with `t ≤ 2` cliques has a `(2,2)`-bipartition (by Lemma 5.3, `stmt_lem_deg2`, as every vertex lies
in at most two cliques; or directly, since two cliques of a connected decomposition share exactly one vertex and the
colouring `(0, 0, 1, 1)` of each clique, with the shared vertex coloured `0`, works for both). In exact rationals:
`Δ < 1/44` and `t ≥ 3` give `δ₀ ≤ Δ/3 < 1/132 < (47/528)²` (`1/132 = 2112/278784 < 2209/278784`), so `√δ₀ < 47/528`
and `δ₀/4 < 1/528`. Hence every cross-edge between the two opposite pairs of the minimal clique has length
`≥ 1/2 − δ₀/4 − √δ₀ > 1/2 − 1/528 − 47/528 = 9/22 = 2r`; this replaces the bounds at l.602 and l.606. The rest of the
proof (l.608–614) is unchanged with `r := 9/44`, the Lipschitz telescoping bound of l.612 becoming `≤ 9Δ < 9/44 = r`.
This removes only the dependence on Theorem 5.4(1): Theorem 5.1(2) (the bowtie bound `9/2`), computer-assisted in the
paper, is `thm_bowtie` of this formalization, proved in Lean.
-/

namespace PtolCAT0

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cliques `K_a`, `a ∈ 𝓕`, have a `(2,2)`-bipartition relative to `𝓕`: a map `π : V → {0,1}` splitting every
`K_a`, `a ∈ 𝓕`, into two vertices on each side. -/
def IsTwoTwoOn {t : ℕ} (K : Fin t → Finset V) (F : Finset (Fin t)) : Prop :=
  ∃ p : V → Bool, ∀ a ∈ F, ((K a).filter fun v => p v = true).card = 2 ∧ ((K a).filter fun v => p v = false).card = 2

/-- `𝒪₄(G)`: the nonempty subcollections `𝓕` of the cliques such that `G[𝓕]` has no `(2,2)`-bipartition relative
to `𝓕`. -/
noncomputable def obs4 {t : ℕ} (K : Fin t → Finset V) : Finset (Finset (Fin t)) := by
  classical exact univ.filter fun F => F.Nonempty ∧ ¬ IsTwoTwoOn K F

/-- `ν₄*(G)`, the fractional obstruction packing number: the supremum (a maximum) of `∑_{𝓕 ∈ 𝒪₄(G)} w_𝓕` over weights
`w_𝓕 ≥ 0` with `∑_{𝓕 ∈ 𝒪₄(G), 𝓕 ∋ K_a} w_𝓕 ≤ 1` for every clique `K_a`. -/
noncomputable def nu4 {t : ℕ} (K : Fin t → Finset V) : ℝ :=
  sSup {r | ∃ w : Finset (Fin t) → ℝ, (∀ F ∈ obs4 K, 0 ≤ w F) ∧
    (∀ a, ∑ F ∈ (obs4 K).filter (fun F => a ∈ F), w F ≤ 1) ∧ r = ∑ F ∈ obs4 K, w F}

/-- **Theorem 5.2(1)** (`thm:uniform`, `main.tex` l.586–592), the main inequality: if the edge set of a finite simple
graph `G` partitions into `t ≥ 1` cliques `K_1, …, K_t` of size `4` and `G` has no `(2,2)`-bipartition, then
`κ(G) ≤ κ_P(G) ≤ 4t − 1/44`. -/
def stmt_thm_uniform_main : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (K : Fin t → Finset V),
    1 ≤ t → IsCliqueDecomp G 4 t K → (¬ ∃ p, IsTwoTwoBipartition K p) →
      kappaCAT G ≤ kappaP G ∧ kappaP G ≤ 4 * t - 1 / 44

/-- **Theorem 5.2(2)** (`thm:uniform`, `main.tex` l.594–597): if the edge set of a finite simple graph `G` partitions
into `t ≥ 1` cliques `K_1, …, K_t` of size `4`, then `4t − κ(G) ≥ 4t − κ_P(G) ≥ ν₄*(G)/44`. -/
def stmt_thm_uniform_packing : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (K : Fin t → Finset V),
    1 ≤ t → IsCliqueDecomp G 4 t K →
      4 * (t : ℝ) - kappaP G ≤ 4 * t - kappaCAT G ∧ nu4 K / 44 ≤ 4 * (t : ℝ) - kappaP G

end PtolCAT0
