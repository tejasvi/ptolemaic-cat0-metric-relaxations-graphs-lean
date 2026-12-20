import PtolCAT0.DichoGen
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Theorem 4.6 for `s = 2`: `κ_P(G) = |E|` forces `G` to be bipartite

Take the optimal `d` (`Cq(d) ≤ 1`, `d(u, v) = 1` on every edge). Lemma 3.2(1) for `Q = {u, v}` and the triangle
inequality give `d(w, u) + d(w, v) = 1` for every edge `uv` and every `w`. Along a walk from a base point `b` the
values `d(b, ·)` therefore alternate between `0` and `1`, so `x ↦ [d(b(x), x) = 0]` (with `b(x)` a base point of
the component of `x`) cuts every edge: `MAXCUT(G) = |E|`.
-/

set_option linter.unusedSectionVars false

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Dicho

open CapQ Diam1 S4

variable {V : Type} [Fintype V] [DecidableEq V]

theorem maxcut_of_kappaP_two {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {K : Fin t → Finset V}
    (hK : IsCliqueDecomp G 2 t K) (hκ : kappaP G = ((2 : ℕ) : ℝ) ^ 2 / 4 * t) : (t : ℝ) ≤ maxcut G := by
  obtain ⟨d, hd, hS⟩ := exists_optimal_gen hK (by norm_num) hκ
  have hcap : capacity d ≤ 1 := capacity_le_of zero_le_one hd.2.2
  have hm := hd.1
  -- every edge lies in a clique `{u, v}`
  have hpair : ∀ u v, G.Adj u v → ∃ a, K a = {u, v} := by
    intro u v huv
    obtain ⟨a, ⟨hu, hv⟩, -⟩ := hK.2 u v huv
    refine ⟨a, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [Finset.mem_singleton.mp hx]; exact hv
    · rw [(hK.1 a).1, Finset.card_pair (G.ne_of_adj huv)]
  have hedge : ∀ u v, G.Adj u v → d u v = 1 := by
    intro u v huv
    obtain ⟨a, ha⟩ := hpair u v huv
    have h := hS a
    rw [ha, Finset.sum_pair (G.ne_of_adj huv), Finset.sum_pair (G.ne_of_adj huv),
      Finset.sum_pair (G.ne_of_adj huv), hm.1, hm.1, hm.2.1 v u] at h
    norm_num at h
    linarith
  have hsum : ∀ u v, G.Adj u v → ∀ w, d w u + d w v = 1 := by
    intro u v huv w
    obtain ⟨a, ha⟩ := hpair u v huv
    have h := (r_bounds_gen hm hcap (le_refl 2) (hK.1 a).1 (hS a)).1 w
    rw [ha, Finset.sum_pair (G.ne_of_adj huv)] at h
    have ht := hm.2.2 u w v
    rw [hedge u v huv] at ht
    rw [hm.2.1 w u, hm.2.1 w v]
    norm_num at h
    linarith [hm.2.1 w v]
  -- alternation along walks
  have hwalk : ∀ (w : V) {u x : V} (p : G.Walk u x), (d w u = 0 ∨ d w u = 1) → (d w x = 0 ∨ d w x = 1) := by
    intro w u x p
    induction p with
    | nil => exact id
    | cons h q ih =>
      intro hu
      apply ih
      have := hsum _ _ h w
      rcases hu with hu | hu
      · right; linarith
      · left; linarith
  let b : V → V := fun x => (G.connectedComponentMk x).out
  have hb : ∀ x, G.Reachable (b x) x := fun x =>
    SimpleGraph.ConnectedComponent.eq.mp (Quot.out_eq (G.connectedComponentMk x))
  have hb01 : ∀ x, d (b x) x = 0 ∨ d (b x) x = 1 := fun x =>
    hwalk (b x) (hb x).some (Or.inl (hm.1 _))
  have hbadj : ∀ u v, G.Adj u v → b u = b v := fun u v huv => by
    show (G.connectedComponentMk u).out = (G.connectedComponentMk v).out
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]
  let p : V → Bool := fun x => decide (d (b x) x = 0)
  have hcutp : ∀ u v, G.Adj u v → p u ≠ p v := by
    intro u v huv hpuv
    have h1 := hb01 u
    have h2 := hb01 v
    have h3 := hsum u v huv (b u)
    have hbv : b v = b u := (hbadj u v huv).symm
    rw [hbv] at h2
    have e : (d (b u) u = 0) ↔ (d (b u) v = 0) := by
      have h := hpuv
      simp only [p, hbv, decide_eq_decide] at h
      exact h
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · linarith
    · have := e.mp h1
      linarith
    · have := e.mpr h2
      linarith
    · linarith
  have hcut : cutValue G p = t := by
    unfold cutValue
    rw [edgeSum_decomp hK _ (fun u => by simp)]
    have h2 : ∀ a, ∑ u ∈ K a, ∑ v ∈ K a, (if p u = p v then (0 : ℝ) else 1) = 2 := by
      intro a
      obtain ⟨x, y, hxy, hxyK⟩ := Finset.card_eq_two.mp (hK.1 a).1
      have hadj : G.Adj x y := (hK.1 a).2 x (by rw [hxyK]; simp) y (by rw [hxyK]; simp) hxy
      have hp := hcutp x y hadj
      rw [hxyK, Finset.sum_pair hxy, Finset.sum_pair hxy, Finset.sum_pair hxy]
      simp [hp, Ne.symm hp]
      norm_num
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact hcut ▸ cutValue_le_maxcut p

end Dicho

end PtolCAT0
