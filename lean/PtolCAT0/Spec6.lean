import PtolCAT0.Spec2

/-!
# Lean statements: Theorem 4.2 (all-`s` strict-negative-type equivalence), the parts not involving trees, Hilbert or
hyperbolic spaces; Theorem 4.3 (all five statements); Theorem 4.6 (clique-size phase transition), the
implications (1) ⇒ (3) ⇒ (2)
-/

namespace PtolCAT0

open Finset

/-- A metric space has *strict negative type*: `∑_{x,y ∈ S} w_x w_y d(x,y) < 0` for every finite `S` and every nonzero
`w : S → ℝ` with `∑_S w = 0`. -/
def IsStrictNegType (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (S : Finset Y) (w : Y → ℝ), ∑ x ∈ S, w x = 0 → (∃ x ∈ S, w x ≠ 0) →
    ∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y < 0

/-- **Theorem 4.2(1)** (`thm:sntks`): let the edges of a finite graph `G` without isolated vertices partition into
`t ≥ 1` cliques `K_a` of size `s ≥ 2`. If `f : V → Y` maps into a metric space of strict negative type and the induced
pseudometric `d = f^*d_Y ≠ 0` satisfies `∑_E d = (s²/4) t Cq(d)`, then every point `y` has the same multiplicity
`|K_a ∩ f⁻¹(y)|` in every clique, and every point of `f(V)` has multiplicity between `1` and `⌊s/2⌋` in every clique. -/
def stmt_thm_sntks_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ) (K : Fin t → Finset V),
    2 ≤ s → 1 ≤ t → IsCliqueDecomp G s t K → (∀ v, ∃ u, G.Adj v u) →
    ∀ (Y : Type) [MetricSpace Y] [DecidableEq Y], IsStrictNegType Y → ∀ f : V → Y,
      (∃ u v, f u ≠ f v) →
      edgeSum G (fun u v => dist (f u) (f v)) = (s : ℝ) ^ 2 / 4 * t * capacity (fun u v => dist (f u) (f v)) →
      (∀ a b (y : Y), ((K a).filter fun v => f v = y).card = ((K b).filter fun v => f v = y).card) ∧
      ∀ a v, 1 ≤ ((K a).filter fun u => f u = f v).card ∧ ((K a).filter fun u => f u = f v).card ≤ s / 2

/-- **Theorem 4.2(2)** (`thm:sntks`), the equivalence of (i), (v) and (vi): for `G` as above,
(i) `L(G) = (s²/4) t`;
(v) some `φ : V → {1, …, r}` (`2 ≤ r ≤ s`) gives every clique `K_a` the same profile `(k_1, …, k_r)` with
`1 ≤ k_i ≤ ⌊s/2⌋`;
(vi) some `π : V → {1, 2, 3}` gives every clique the same profile `(m_1, m_2, m_3)` with `0 ≤ m_i ≤ ⌊s/2⌋`.
(The profile entries automatically sum to `s = |K_a|`.) -/
def stmt_thm_sntks_L : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ) (K : Fin t → Finset V),
    2 ≤ s → 1 ≤ t → IsCliqueDecomp G s t K → (∀ v, ∃ u, G.Adj v u) →
      (tripodL G = (s : ℝ) ^ 2 / 4 * t ↔
        ∃ r : ℕ, 2 ≤ r ∧ r ≤ s ∧ ∃ (φ : V → Fin r) (k : Fin r → ℕ), (∀ i, 1 ≤ k i ∧ k i ≤ s / 2) ∧
          ∀ a i, ((K a).filter fun v => φ v = i).card = k i) ∧
      (tripodL G = (s : ℝ) ^ 2 / 4 * t ↔
        ∃ (π : V → Fin 3) (m : Fin 3 → ℕ), (∀ c, m c ≤ s / 2) ∧
          ∀ a c, ((K a).filter fun v => π v = c).card = m c)

/-- **Theorem 4.6** (`thm:dichotomy`), the implications (1) ⇒ (3) ⇒ (2): for `s ∈ {2, 3, 4}` and every finite simple
graph whose edge set partitions into `t ≥ 1` cliques of size `s`, `κ_P(G) = (s²/4) t` implies `L(G) = (s²/4) t`, and
so does `κ(G) = (s²/4) t`. -/
def stmt_thm_dichotomy_small : Prop :=
  ∀ s : ℕ, 2 ≤ s → s ≤ 4 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (K : Fin t → Finset V),
      1 ≤ t → IsCliqueDecomp G s t K →
        (kappaP G = (s : ℝ) ^ 2 / 4 * t → tripodL G = (s : ℝ) ^ 2 / 4 * t) ∧
        (kappaCAT G = (s : ℝ) ^ 2 / 4 * t → tripodL G = (s : ℝ) ^ 2 / 4 * t)

/-- **Theorem 4.3** (`thm:s4_conv`), all five statements: for a `K_4`-decomposed graph (`t ≥ 1`), a
`(2,2)`-bipartition exists iff `MAXCUT(G) = 4t` iff `L(G) = 4t` iff `κ(G) = 4t` iff `κ_P(G) = 4t`. -/
def stmt_thm_s4_conv : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (K : Fin t → Finset V),
    1 ≤ t → IsCliqueDecomp G 4 t K →
      ((∃ p, IsTwoTwoBipartition K p) ↔ maxcut G = 4 * t) ∧
      (maxcut G = 4 * t ↔ tripodL G = 4 * t) ∧
      (tripodL G = 4 * t ↔ kappaCAT G = 4 * t) ∧
      (kappaCAT G = 4 * t ↔ kappaP G = 4 * t)

end PtolCAT0
