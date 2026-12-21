import PtolCAT0.Lk6D

/-!
# Lemma 6.10 (`lem:lk6_quant`)

A permutation `π` of `[6]` acts on `E(K_6)` (`act π`), preserving adjacency in `Λ(K_6)` (`edgeSum_act`) and mapping
the star `K_x` onto `K_{π x}` (`sum_star_act`); the pull-back of `d` along `act π` is again a Ptolemaic pseudometric
with `Cq ≤ 1` (`capacity_act_le`). Choosing `π` with `π 0 = u`, `π 1 = v` (`perm_01`) reduces the Lipschitz bound for
`(u, v)` to the case `(0, 1)` (`Lk6.main01`). The first three conjuncts: `δ_v ≥ 0` (Lemma 3.2(1)) and
`D_Λ = ∑_v δ_v ≥ 0` (`Lk6.sum_dstar`).
-/

namespace PtolCAT0

open Finset

namespace Lk6

/-- The action of a permutation of `[6]` on `E(K_6)`. -/
def act (π : Equiv.Perm (Fin 6)) : E6 ≃ E6 where
  toFun e := ⟨e.1.map π.toEmbedding, by rw [card_map]; exact e.2⟩
  invFun e := ⟨e.1.map π.symm.toEmbedding, by rw [card_map]; exact e.2⟩
  left_inv e := Subtype.ext (Finset.ext fun x => by simp [Finset.mem_map_equiv])
  right_inv e := Subtype.ext (Finset.ext fun x => by simp [Finset.mem_map_equiv])

theorem act_val (π : Equiv.Perm (Fin 6)) (e : E6) : (act π e).1 = e.1.map π.toEmbedding := rfl

theorem act_adj (π : Equiv.Perm (Fin 6)) (e f : E6) :
    (johnson 6 2).Adj (act π e) (act π f) ↔ (johnson 6 2).Adj e f := by
  rw [adj_iff, adj_iff, act_val, act_val, ← Finset.map_inter, card_map]

theorem edgeSum_act (π : Equiv.Perm (Fin 6)) (d : E6 → E6 → ℝ) :
    edgeSum (johnson 6 2) (fun e f => d (act π e) (act π f)) = edgeSum (johnson 6 2) d := by
  unfold edgeSum
  congr 1
  refine Fintype.sum_equiv (act π) _ _ fun e => ?_
  refine Fintype.sum_equiv (act π) _ _ fun f => ?_
  simp only [act_adj]

theorem sum_star_act (π : Equiv.Perm (Fin 6)) (x : Fin 6) (g : E6 → ℝ) :
    ∑ e ∈ starK6 x, g (act π e) = ∑ e ∈ starK6 (π x), g e := by
  simp only [starK6, Finset.sum_filter]
  refine Fintype.sum_equiv (act π) _ _ fun e => ?_
  have h : π x ∈ (act π e).1 ↔ x ∈ e.1 := by
    rw [act_val]
    exact Finset.mem_map' π.toEmbedding
  by_cases hx : x ∈ e.1
  · rw [ite_eq_left hx, ite_eq_left (h.mpr hx)]
  · have hx' : ¬ π x ∈ (act π e).1 := fun hh => hx (h.mp hh)
    rw [ite_eq_right hx, ite_eq_right hx']

theorem capacity_act_le (π : Equiv.Perm (Fin 6)) {d : E6 → E6 → ℝ} (hcap : capacity d ≤ 1) :
    capacity (fun e f => d (act π e) (act π f)) ≤ 1 := by
  refine CapQ.capacity_le_of zero_le_one fun l hl => ?_
  have hl' : (fun e => l ((act π).symm e)) ∈ simplex E6 :=
    ⟨fun e => hl.1 _, by rw [Equiv.sum_comp (act π).symm l]; exact hl.2⟩
  have h : 2 * ∑ u, ∑ v, l ((act π).symm u) * l ((act π).symm v) * d u v ≤ capacity d :=
    CapQ.two_quad_le_capacity d hl'
  have e : ∑ u, ∑ v, l u * l v * d (act π u) (act π v) =
      ∑ u, ∑ v, l ((act π).symm u) * l ((act π).symm v) * d u v := by
    refine Fintype.sum_equiv (act π) _ _ fun u => ?_
    refine Fintype.sum_equiv (act π) _ _ fun v => ?_
    simp
  show 2 * ∑ u, ∑ v, l u * l v * d (act π u) (act π v) ≤ 1
  rw [e]
  linarith

theorem perm_01 {u v : Fin 6} (huv : u ≠ v) : ∃ π : Equiv.Perm (Fin 6), π 0 = u ∧ π 1 = v := by
  have hw : Equiv.swap 0 u v ≠ 0 := by
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    exact fun h => huv h.symm
  have h01 : (0 : Fin 6) ≠ 1 := by decide
  refine ⟨Equiv.swap 0 u * Equiv.swap 1 (Equiv.swap 0 u v), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hw), Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

end Lk6

open Lk6

/-- **Lemma 6.10** (`lem:lk6_quant`). -/
theorem lem_lk6_quant : stmt_lem_lk6_quant := by
  intro d hd hP hcap
  have hk : ∀ x, 0 ≤ dstar d x := fun x => (kkt_star hd hcap x).1
  have hsum := sum_dstar d hd.1
  refine ⟨hk, hsum.symm, ?_, fun u v huv f hf => ?_⟩
  · rw [← hsum]
    exact Finset.sum_nonneg fun x _ => hk x
  · obtain ⟨π, h0, h1⟩ := perm_01 huv
    have hd' : IsPseudometric (fun e f => d (act π e) (act π f)) :=
      ⟨fun _ => hd.1 _, fun _ _ => hd.2.1 _ _, fun _ _ _ => hd.2.2 _ _ _⟩
    have hP' : IsPtolemaic (fun e f => d (act π e) (act π f)) := fun _ _ _ _ => hP _ _ _ _
    have hf' : ∀ x y, |f (act π x) - f (act π y)| ≤ (fun e f => d (act π e) (act π f)) x y :=
      fun x y => hf _ _
    have h := main01 hd' hP' (capacity_act_le π hcap) hf'
    rw [edgeSum_act π d, sum_star_act π 0 f, sum_star_act π 1 f, h0, h1] at h
    exact h

end PtolCAT0
