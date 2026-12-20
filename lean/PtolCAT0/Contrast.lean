import PtolCAT0.Schoenberg

/-!
# Theorem 2.2(3): contrast with Hilbert spaces and negative type (`main.tex` l.188–199)

For `n = 2r ≥ 4`:
* every metric of aspect ratio `≤ √(1 + 2/(n−2))` has `d²` conditionally negative definite
  (`Schoen.quad_pow_nonpos`, `p = 2`), hence embeds into a Hilbert space (`Schoen.hilbert_of_sq_cnd`); every metric
  of aspect ratio `≤ n/(n−2)` is of negative type (`p = 1`);
* sharpness: on `Fin (2r) ≅ Fin 2 × Fin r = A ⊔ B` let `d = 1` between the parts and `d = γ` inside them
  (`abMetric r γ`). With `w = 1_A − 1_B` (`sgn r`), `∑ w_u w_v e(u,v) = 2r((r−1)γ − r)` for the block function `e`
  with values `γ` inside the parts and `1` across (`quad_abMetric`). For `γ = α²` this is positive when
  `α > √(1 + 2/(n−2))`, so `d` is not Hilbert-embeddable (`Schoen.sq_cnd_of_hilbert`); for `γ = α` it is positive
  when `α > n/(n−2)`, so `d` is not of negative type.
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Contrast

theorem isMetricOn_of_range {V : Type*} {d : V → V → ℝ} {m M : ℝ} (hm : 0 < m) (hM : M ≤ 2 * m)
    (hdiag : ∀ u, d u u = 0) (hsym : ∀ u v, d u v = d v u)
    (hrange : ∀ u v, u ≠ v → m ≤ d u v ∧ d u v ≤ M) : IsMetricOn d := by
  have hnn : ∀ u v, 0 ≤ d u v := fun u v => by
    by_cases h : u = v
    · rw [h, hdiag]
    · linarith [(hrange u v h).1]
  refine ⟨⟨hdiag, hsym, fun x y z => ?_⟩, fun u v huv => hm.trans_le (hrange u v huv).1⟩
  by_cases hxz : x = z
  · subst hxz
    rw [hdiag]
    linarith [hnn x y, hnn y x]
  by_cases hxy : x = y
  · subst hxy
    simp [hdiag]
  by_cases hyz : y = z
  · subst hyz
    simp [hdiag]
  linarith [(hrange x z hxz).2, (hrange x y hxy).1, (hrange y z hyz).1]

variable {r : ℕ}

/-- The sign `1` on the part `A = {0} × Fin r` and `−1` on `B = {1} × Fin r` of `Fin (2r) ≅ Fin 2 × Fin r`. -/
noncomputable def sgn (r : ℕ) (i : Fin (2 * r)) : ℝ := if (finProdFinEquiv.symm i).1 = 0 then 1 else -1

/-- `d = 0` on the diagonal, `γ` between distinct points of the same part, `1` between the parts. -/
noncomputable def abMetric (r : ℕ) (γ : ℝ) (u v : Fin (2 * r)) : ℝ :=
  if u = v then 0 else if sgn r u = sgn r v then γ else 1

theorem sgn_cases (i : Fin (2 * r)) : sgn r i = 1 ∨ sgn r i = -1 := by
  unfold sgn
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sgn_mul_self (i : Fin (2 * r)) : sgn r i * sgn r i = 1 := by
  rcases sgn_cases i with h | h <;> rw [h] <;> norm_num

theorem sgn_mul_of_ne {u v : Fin (2 * r)} (h : sgn r u ≠ sgn r v) : sgn r u * sgn r v = -1 := by
  rcases sgn_cases u with hu | hu <;> rcases sgn_cases v with hv | hv
  · exact absurd (hu.trans hv.symm) h
  · rw [hu, hv]
    norm_num
  · rw [hu, hv]
    norm_num
  · exact absurd (hu.trans hv.symm) h

theorem sum_sgn : ∑ i, sgn r i = 0 := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [sgn]

theorem quad_abMetric (γ : ℝ) :
    ∑ u, ∑ v, sgn r u * sgn r v * abMetric r γ u v = 2 * r * ((r - 1) * γ - r) := by
  have e : ∀ u v, sgn r u * sgn r v * abMetric r γ u v =
      (γ / 2 + 1 / 2) * (sgn r u * sgn r v) + (γ / 2 - 1 / 2) - (if u = v then γ else 0) := by
    intro u v
    unfold abMetric
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, ite_eq_left rfl, sgn_mul_self]
      ring
    · rw [ite_eq_right huv, ite_eq_right huv]
      by_cases hs : sgn r u = sgn r v
      · rw [ite_eq_left hs, hs, sgn_mul_self]
        ring
      · rw [ite_eq_right hs, sgn_mul_of_ne hs]
        ring
  have hA : ∑ u, ∑ v, (γ / 2 + 1 / 2) * (sgn r u * sgn r v) = 0 := by
    rw [show ∑ u, ∑ v, (γ / 2 + 1 / 2) * (sgn r u * sgn r v) =
        (γ / 2 + 1 / 2) * ∑ u, ∑ v, sgn r u * sgn r v by simp only [Finset.mul_sum], SDP.sum_sum_mul, sum_sgn]
    ring
  have hB : ∑ _u : Fin (2 * r), ∑ _v : Fin (2 * r), (γ / 2 - 1 / 2) = (2 * r) ^ 2 * (γ / 2 - 1 / 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hC : ∑ u : Fin (2 * r), ∑ v : Fin (2 * r), (if u = v then γ else 0) = 2 * r * γ := by
    rw [SDP.sum_sum_ite]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  calc ∑ u, ∑ v, sgn r u * sgn r v * abMetric r γ u v
      = ∑ u, ∑ v, ((γ / 2 + 1 / 2) * (sgn r u * sgn r v) + (γ / 2 - 1 / 2) - (if u = v then γ else 0)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => e u v
    _ = ∑ u, ∑ v, (γ / 2 + 1 / 2) * (sgn r u * sgn r v) + ∑ _u : Fin (2 * r), ∑ _v : Fin (2 * r),
          (γ / 2 - 1 / 2) - ∑ u : Fin (2 * r), ∑ v : Fin (2 * r), (if u = v then γ else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = 2 * r * ((r - 1) * γ - r) := by
        rw [hA, hB, hC]
        ring

theorem abMetric_range {γ : ℝ} (hγ : 1 ≤ γ) (u v : Fin (2 * r)) (huv : u ≠ v) :
    1 ≤ abMetric r γ u v ∧ abMetric r γ u v ≤ γ := by
  unfold abMetric
  rw [ite_eq_right huv]
  split_ifs
  · exact ⟨hγ, le_rfl⟩
  · exact ⟨le_rfl, hγ⟩

theorem abMetric_symm (γ : ℝ) (u v : Fin (2 * r)) : abMetric r γ u v = abMetric r γ v u := by
  unfold abMetric
  by_cases h : u = v
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    by_cases hs : sgn r u = sgn r v
    · rw [ite_eq_left hs, ite_eq_left hs.symm]
    · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs)]

theorem isMetricOn_abMetric {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ 2) : IsMetricOn (abMetric r γ) :=
  isMetricOn_of_range one_pos (by linarith) (fun u => by simp [abMetric]) (abMetric_symm γ)
    (abMetric_range hγ1)

theorem aspectEq_abMetric (hr : 2 ≤ r) {γ : ℝ} (hγ1 : 1 ≤ γ) : AspectEq (abMetric r γ) γ := by
  refine ⟨fun u v u' v' huv hu'v' => ?_, finProdFinEquiv (0, ⟨0, by omega⟩), finProdFinEquiv (0, ⟨1, by omega⟩),
    finProdFinEquiv (0, ⟨0, by omega⟩), finProdFinEquiv (1, ⟨0, by omega⟩), ?_, ?_, ?_⟩
  · have h1 := (abMetric_range hγ1 u v huv).2
    have h2 := (abMetric_range hγ1 u' v' hu'v').1
    nlinarith
  · simp
  · simp
  · have h1 : (1 : ℝ) ≠ -1 := by norm_num
    simp [abMetric, sgn, h1]

end Contrast

open Contrast

/-- **Theorem 2.2(3)**: the Hilbert and negative-type thresholds `√(1 + 2/(n−2))` and `n/(n−2)` for `n = 2r ≥ 4`. -/
theorem thm_sqrt2_contrast : stmt_thm_sqrt2_contrast := by
  intro r hr
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : (0 : ℝ) < 2 * r - 2 := by linarith
  have hcard : (Fintype.card (Fin (2 * r)) : ℝ) = 2 * r := by simp
  have hV : 2 ≤ Fintype.card (Fin (2 * r)) := by
    simp only [Fintype.card_fin]
    omega
  have hpos : 0 ≤ 1 + 2 / (2 * (r : ℝ) - 2) := by positivity
  have hfrac : 1 + 2 / (2 * (r : ℝ) - 2) = 2 * r / (2 * r - 2) := by
    rw [eq_div_iff hden.ne', add_mul, div_mul_cancel₀ _ hden.ne']
    ring
  have hsq : Real.sqrt (1 + 2 / (2 * (r : ℝ) - 2)) ^ 2 = 2 * r / (2 * r - 2) := by
    rw [Real.sq_sqrt hpos, hfrac]
  have hα2 : 1 ≤ Real.sqrt (1 + 2 / (2 * (r : ℝ) - 2)) := by
    rw [Real.one_le_sqrt]
    have : 0 ≤ 2 / (2 * (r : ℝ) - 2) := by positivity
    linarith
  have hα1 : 1 ≤ 2 * (r : ℝ) / (2 * r - 2) := by
    rw [le_div_iff₀ hden]
    linarith
  refine ⟨fun d hd hasp => ?_, fun α hα hα2' => ?_, fun d hd hasp => ?_, fun _ α hα hα2' => ?_⟩
  · refine Schoen.hilbert_of_sq_cnd hd.1 ⟨0, by omega⟩ fun w hw => ?_
    exact Schoen.quad_pow_nonpos hd hasp hα2 hV two_ne_zero
      (le_of_eq (by rw [hcard, hsq, div_mul_cancel₀ _ hden.ne'])) hw
  · have hα1' : 1 ≤ α := hα2.trans hα.le
    have hαpos : 0 < α := by linarith
    refine ⟨abMetric r α, isMetricOn_abMetric hα1' hα2', aspectEq_abMetric hr hα1', fun h => ?_⟩
    have hc := Schoen.sq_cnd_of_hilbert h (sum_sgn (r := r))
    have e : ∀ u v, abMetric r α u v ^ 2 = abMetric r (α ^ 2) u v := by
      intro u v
      unfold abMetric
      split_ifs <;> ring
    simp only [e, quad_abMetric] at hc
    have hlt : 1 + 2 / (2 * (r : ℝ) - 2) < α ^ 2 := (Real.sqrt_lt' hαpos).mp hα
    rw [hfrac, div_lt_iff₀ hden] at hlt
    have hr0 : (0 : ℝ) < 2 * r := by linarith
    nlinarith [mul_pos hr0 (by nlinarith : (0 : ℝ) < (r - 1) * α ^ 2 - r)]
  · intro w hw
    have := Schoen.quad_pow_nonpos hd hasp hα1 hV one_ne_zero
      (le_of_eq (by rw [hcard, pow_one, div_mul_cancel₀ _ hden.ne'])) hw
    simpa using this
  · have hα1' : 1 ≤ α := hα1.trans hα.le
    refine ⟨abMetric r α, isMetricOn_abMetric hα1' hα2', aspectEq_abMetric hr hα1', fun h => ?_⟩
    have hc := h (sgn r) (sum_sgn (r := r))
    rw [quad_abMetric] at hc
    rw [div_lt_iff₀ hden] at hα
    have hr0 : (0 : ℝ) < 2 * r := by linarith
    nlinarith [mul_pos hr0 (by nlinarith : (0 : ℝ) < (r - 1) * α - r)]

end PtolCAT0
