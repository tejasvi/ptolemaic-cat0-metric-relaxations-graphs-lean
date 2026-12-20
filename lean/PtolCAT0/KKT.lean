import PtolCAT0.CapQuad

/-!
# Lemma 3.2 (single-clique KKT bounds)

For a pseudometric `d` with `Cq(d) ≤ 1` and `Q ⊆ V` with `|Q| = s ≥ 2`, write `S = ∑_{u,v ∈ Q} d(u,v)`,
`δ_Q = s²/4 − S/2` and `r_Q(w) = ∑_{u ∈ Q} d(u, w)`. Testing `2λᵀDλ ≤ 1` on

* `λ = 1_Q/s` gives `2S ≤ s²`, i.e. `δ_Q ≥ 0`;
* `λ = (1_Q/s + (y/s) 1_w)/(1 + y/s)` (`y > 0`) gives `2S + 4y r_Q(w) ≤ (s + y)²`; with `y = 2(√δ_Q + ε)` this
  yields `r_Q(w) ≤ s/2 + √δ_Q + ε` for every `ε > 0`;
* `λ = (1_Q/s − (y/s) 1_u)/(1 − y/s)` (`u ∈ Q`, `0 < y ≤ 1`) gives `2S − 4y r_Q(u) ≤ (s − y)²`; with `y = 2√δ_Q`
  (or `y → 0` if `δ_Q = 0`) this yields `r_Q(u) ≥ s/2 − √δ_Q` when `δ_Q ≤ 1/4`.

For `s = 4`, `2(d(z₁,z₂) − d(z₃,z₄)) = r_Q(z₁) + r_Q(z₂) − r_Q(z₃) − r_Q(z₄)` gives the opposite-edge bound.
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace KKT

open CapQ

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem unif_mem_simplex {Q : Finset V} (hQ : Q.Nonempty) : unif Q ∈ simplex V :=
  ⟨unif_nonneg Q, sum_unif Q hQ⟩

/-- Testing `1_Q/|Q|`: `2 ∑_{u,v ∈ Q} d(u,v) ≤ |Q|² Cq(d)`. -/
theorem core_zero {d : V → V → ℝ} {Q : Finset V} (hQ : Q.Nonempty) :
    2 * ∑ u ∈ Q, ∑ v ∈ Q, d u v ≤ (Q.card : ℝ) ^ 2 * capacity d := by
  have h := two_quad_le_capacity d (unif_mem_simplex hQ)
  rw [quad_unif] at h
  have hc : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have e : 2 * ∑ u ∈ Q, ∑ v ∈ Q, d u v =
      (Q.card : ℝ) ^ 2 * (2 * ((1 / (Q.card : ℝ)) ^ 2 * ∑ u ∈ Q, ∑ v ∈ Q, d u v)) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Testing `(1_Q/s + (y/s) 1_w)/(1 + y/s)`. -/
theorem core_upper {d : V → V → ℝ} (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {Q : Finset V}
    (hQ : Q.Nonempty) (w : V) {y : ℝ} (hy : 0 < y) :
    2 * (∑ u ∈ Q, ∑ v ∈ Q, d u v) + 4 * y * (∑ u ∈ Q, d u w) ≤ ((Q.card : ℝ) + y) ^ 2 := by
  have hc : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hc0 : (Q.card : ℝ) ≠ 0 := hc.ne'
  have hcy : (Q.card : ℝ) + y ≠ 0 := by positivity
  have hx : 0 ≤ y / (Q.card : ℝ) := by positivity
  let l : V → ℝ := fun v => (1 / (1 + y / (Q.card : ℝ))) * (unif Q v + y / (Q.card : ℝ) * ind w v)
  have hl : l ∈ simplex V := by
    refine ⟨fun v => ?_, ?_⟩
    · have := unif_nonneg Q v
      have := ind_nonneg w v
      show 0 ≤ (1 / (1 + y / (Q.card : ℝ))) * (unif Q v + y / (Q.card : ℝ) * ind w v)
      positivity
    · show ∑ v, (1 / (1 + y / (Q.card : ℝ))) * (unif Q v + y / (Q.card : ℝ) * ind w v) = 1
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_unif Q hQ, sum_ind]
      field_simp
  have h := (two_quad_le_capacity d hl).trans hcap
  have h1 := quad_smul d (fun v => unif Q v + y / (Q.card : ℝ) * ind w v) (1 / (1 + y / (Q.card : ℝ)))
  beta_reduce at h1
  have e : ∑ u, ∑ v, l u * l v * d u v =
      (∑ u ∈ Q, ∑ v ∈ Q, d u v + 2 * y * ∑ u ∈ Q, d u w) / ((Q.card : ℝ) + y) ^ 2 := by
    show ∑ u, ∑ v, ((1 / (1 + y / (Q.card : ℝ))) * (unif Q u + y / (Q.card : ℝ) * ind w u)) *
      ((1 / (1 + y / (Q.card : ℝ))) * (unif Q v + y / (Q.card : ℝ) * ind w v)) * d u v = _
    rw [h1, quad_add_smul hd.2.1, quad_unif, bil_ind, sum_unif_mul, quad_ind, hd.1 w]
    field_simp
    ring
  rw [e, ← mul_div_assoc, div_le_one (by positivity)] at h
  linarith

/-- Testing `(1_Q/s − (y/s) 1_u)/(1 − y/s)` for `u ∈ Q`. -/
theorem core_lower {d : V → V → ℝ} (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {Q : Finset V}
    (hQ2 : 2 ≤ Q.card) {u : V} (hu : u ∈ Q) {y : ℝ} (hy1 : y ≤ 1) :
    2 * (∑ a ∈ Q, ∑ b ∈ Q, d a b) - 4 * y * (∑ a ∈ Q, d a u) ≤ ((Q.card : ℝ) - y) ^ 2 := by
  have hQ : Q.Nonempty := ⟨u, hu⟩
  have hc2 : (2 : ℝ) ≤ Q.card := by exact_mod_cast hQ2
  have hc : (0 : ℝ) < Q.card := by linarith
  have hc0 : (Q.card : ℝ) ≠ 0 := hc.ne'
  have hcy : (Q.card : ℝ) - y ≠ 0 := by intro h; linarith
  have hyc : y / (Q.card : ℝ) < 1 := (div_lt_one hc).mpr (by linarith)
  have hk : 0 < 1 / (1 - y / (Q.card : ℝ)) := one_div_pos.mpr (by linarith)
  let l : V → ℝ := fun v => (1 / (1 - y / (Q.card : ℝ))) * (unif Q v + -(y / (Q.card : ℝ)) * ind u v)
  have hl : l ∈ simplex V := by
    refine ⟨fun v => ?_, ?_⟩
    · show 0 ≤ (1 / (1 - y / (Q.card : ℝ))) * (unif Q v + -(y / (Q.card : ℝ)) * ind u v)
      refine mul_nonneg hk.le ?_
      by_cases hv : v = u
      · subst hv
        have e1 : unif Q v = 1 / (Q.card : ℝ) := by simp [unif, hu]
        have e2 : ind v v = 1 := by simp [ind]
        rw [e1, e2]
        have e3 : 1 / (Q.card : ℝ) + -(y / (Q.card : ℝ)) * 1 = (1 - y) / (Q.card : ℝ) := by ring
        rw [e3]
        exact div_nonneg (by linarith) hc.le
      · have e2 : ind u v = 0 := by simp [ind, hv]
        rw [e2, mul_zero, add_zero]
        exact unif_nonneg Q v
    · show ∑ v, (1 / (1 - y / (Q.card : ℝ))) * (unif Q v + -(y / (Q.card : ℝ)) * ind u v) = 1
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_unif Q hQ, sum_ind]
      field_simp
      ring
  have h := (two_quad_le_capacity d hl).trans hcap
  have h1 := quad_smul d (fun v => unif Q v + -(y / (Q.card : ℝ)) * ind u v) (1 / (1 - y / (Q.card : ℝ)))
  beta_reduce at h1
  have e : ∑ a, ∑ b, l a * l b * d a b =
      (∑ a ∈ Q, ∑ b ∈ Q, d a b - 2 * y * ∑ a ∈ Q, d a u) / ((Q.card : ℝ) - y) ^ 2 := by
    show ∑ a, ∑ b, ((1 / (1 - y / (Q.card : ℝ))) * (unif Q a + -(y / (Q.card : ℝ)) * ind u a)) *
      ((1 / (1 - y / (Q.card : ℝ))) * (unif Q b + -(y / (Q.card : ℝ)) * ind u b)) * d a b = _
    rw [h1, quad_add_smul hd.2.1, quad_unif, bil_ind, sum_unif_mul, quad_ind, hd.1 u]
    field_simp
    ring
  have hpos : 0 < ((Q.card : ℝ) - y) ^ 2 := by positivity
  rw [e, ← mul_div_assoc, div_le_one hpos] at h
  linarith

end KKT

open KKT

/-- **Lemma 3.2** (single-clique KKT bounds). -/
theorem lem_ks_kkt : stmt_lem_ks_kkt := by
  intro V _ _ d hd hcap s Q hs hQs δ
  have hQ : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hc : (Q.card : ℝ) = s := by rw [hQs]
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hδdef : δ = (s : ℝ) ^ 2 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2 := rfl
  have hδ0 : 0 ≤ δ := by
    have h := core_zero (d := d) hQ
    rw [hc] at h
    have h' : (s : ℝ) ^ 2 * capacity d ≤ (s : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hcap (by positivity)
    rw [hδdef]
    linarith
  have hsq := Real.sq_sqrt hδ0
  have hsqrt0 := Real.sqrt_nonneg δ
  have hP1 : ∀ w, ∑ u ∈ Q, d u w ≤ (s : ℝ) / 2 + Real.sqrt δ := by
    intro w
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hσ : 0 < Real.sqrt δ + ε := by positivity
    have h := core_upper hd hcap hQ w (y := 2 * (Real.sqrt δ + ε)) (by positivity)
    rw [hc] at h
    have key : (Real.sqrt δ + ε) * ∑ u ∈ Q, d u w ≤
        (Real.sqrt δ + ε) * ((s : ℝ) / 2 + Real.sqrt δ + ε) := by
      nlinarith
    linarith [le_of_mul_le_mul_left key hσ]
  have hP2 : δ ≤ 1 / 4 → ∀ u ∈ Q, (s : ℝ) / 2 - Real.sqrt δ ≤ ∑ x ∈ Q, d x u := by
    intro hδ u hu
    rcases hδ0.lt_or_eq with hpos | hzero
    · have hσ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hpos
      have hσ1 : Real.sqrt δ ≤ 1 / 2 := by
        rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
          rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hδ
      have h := core_lower hd hcap (by omega) hu (y := 2 * Real.sqrt δ) (by linarith)
      rw [hc] at h
      have key : Real.sqrt δ * ((s : ℝ) / 2 - Real.sqrt δ) ≤ Real.sqrt δ * ∑ x ∈ Q, d x u := by
        nlinarith
      exact le_of_mul_le_mul_left key hσ
    · rw [← hzero, Real.sqrt_zero, sub_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hy : 0 < min 1 (4 * ε) := lt_min one_pos (by positivity)
      have h := core_lower hd hcap (by omega) hu (y := min 1 (4 * ε)) (min_le_left _ _)
      rw [hc] at h
      have hm := min_le_right (1 : ℝ) (4 * ε)
      have key : min 1 (4 * ε) * ((s : ℝ) / 2 - min 1 (4 * ε) / 4) ≤
          min 1 (4 * ε) * ∑ x ∈ Q, d x u := by
        rw [← hzero] at hδdef
        nlinarith
      have := le_of_mul_le_mul_left key hy
      linarith
  refine ⟨hδ0, hP1, hP2, ?_⟩
  intro hs4 hδ z₁ z₂ z₃ z₄ hQeq h12 h13 h14 h23 h24 h34
  have hs' : (s : ℝ) = 4 := by exact_mod_cast hs4
  have hr : ∀ z, ∑ x ∈ Q, d x z = d z₁ z + d z₂ z + d z₃ z + d z₄ z := by
    intro z
    rw [hQeq, Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
    ring
  have m1 : z₁ ∈ Q := by rw [hQeq]; simp
  have m2 : z₂ ∈ Q := by rw [hQeq]; simp
  have m3 : z₃ ∈ Q := by rw [hQeq]; simp
  have m4 : z₄ ∈ Q := by rw [hQeq]; simp
  have u1 := hP1 z₁
  have u2 := hP1 z₂
  have u3 := hP1 z₃
  have u4 := hP1 z₄
  have l1 := hP2 hδ z₁ m1
  have l2 := hP2 hδ z₂ m2
  have l3 := hP2 hδ z₃ m3
  have l4 := hP2 hδ z₄ m4
  rw [hr] at u1 u2 u3 u4 l1 l2 l3 l4
  have s21 := hd.2.1 z₂ z₁
  have s31 := hd.2.1 z₃ z₁
  have s41 := hd.2.1 z₄ z₁
  have s32 := hd.2.1 z₃ z₂
  have s42 := hd.2.1 z₄ z₂
  have s43 := hd.2.1 z₄ z₃
  have d1 := hd.1 z₁
  have d2 := hd.1 z₂
  have d3 := hd.1 z₃
  have d4 := hd.1 z₄
  rw [abs_le]
  constructor <;> linarith

end PtolCAT0
