import PtolCAT0.Spec14
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Theorem 3.1(2): the rotated equilateral triangle

The six points lie on the unit circle at angles `2πk/3` (`aₖ`) and `θ + 2πk/3` (`bₖ`), and
`‖e^{iα} − e^{iβ}‖ = |2 sin((α − β)/2)|`. For `0 < θ < π/3` this gives `d(aᵢ, aⱼ) = d(bᵢ, bⱼ) = √3` and
`D_ik = s_{(i−k) mod 3}` with `s₀ = 2 sin(θ/2) < s₁ = 2 sin(π/3 − θ/2)`, `s₀ < s₂ = 2 sin(π/3 + θ/2)`. Distances in
`ℂ` form a Ptolemaic pseudometric (`(x−y)(z−w) = (x−z)(y−w) + (x−w)(z−y)`). Every `D_ik ≥ s₀`, so the identity attains
`P_min = 3s₀`; every odd permutation sum is `s₀ + s₁ + s₂ = S_AB/3`; and `s₁ + s₂ = 2√3 cos(θ/2)`,
`s₀ = 4 sin(θ/4) cos(θ/4)`, `cos(θ/2) = 1 − 2 sin²(θ/4)` give `S_AB − S_AA − S_BB = (1 − √3 tan(θ/4)) P_min`. The ratio
`1 − √3 tan(θ/4)` tends to `1` as `θ → 0⁺`.
-/

namespace PtolCAT0

namespace SixPtRot

open Real

/-- The angle of the point `x` on the unit circle. -/
noncomputable def ang (θ : ℝ) : Six → ℝ
  | Sum.inl k => 2 * π * k.val / 3
  | Sum.inr k => θ + 2 * π * k.val / 3

theorem rotPt_eq (θ : ℝ) (x : Six) : rotPt θ x = Complex.exp ((ang θ x : ℂ) * Complex.I) := by
  cases x <;> rfl

theorem norm_exp_sub (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ = |2 * Real.sin ((a - b) / 2)| := by
  have h : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add,
      show (b : ℂ) * Complex.I + Complex.I * ((a - b : ℝ) : ℂ) = (a : ℂ) * Complex.I by push_cast; ring]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs]

theorem rot_dist (θ : ℝ) (x y : Six) : rotTri θ x y = |2 * Real.sin ((ang θ x - ang θ y) / 2)| := by
  show ‖rotPt θ x - rotPt θ y‖ = _
  rw [rotPt_eq, rotPt_eq, norm_exp_sub]

theorem v0 : (((0 : Fin 3).val : ℕ) : ℝ) = 0 := by
  show ((0 : ℕ) : ℝ) = 0
  norm_num

theorem v1 : (((1 : Fin 3).val : ℕ) : ℝ) = 1 := by
  show ((1 : ℕ) : ℝ) = 1
  norm_num

theorem v2 : (((2 : Fin 3).val : ℕ) : ℝ) = 2 := by
  show ((2 : ℕ) : ℝ) = 2
  norm_num

theorem ang_a0 (θ : ℝ) : ang θ (Sum.inl 0) = 0 := by
  show 2 * π * (((0 : Fin 3).val : ℕ) : ℝ) / 3 = 0
  rw [v0]
  ring

theorem ang_a1 (θ : ℝ) : ang θ (Sum.inl 1) = 2 * π / 3 := by
  show 2 * π * (((1 : Fin 3).val : ℕ) : ℝ) / 3 = 2 * π / 3
  rw [v1]
  ring

theorem ang_a2 (θ : ℝ) : ang θ (Sum.inl 2) = 4 * π / 3 := by
  show 2 * π * (((2 : Fin 3).val : ℕ) : ℝ) / 3 = 4 * π / 3
  rw [v2]
  ring

theorem ang_b0 (θ : ℝ) : ang θ (Sum.inr 0) = θ := by
  show θ + 2 * π * (((0 : Fin 3).val : ℕ) : ℝ) / 3 = θ
  rw [v0]
  ring

theorem ang_b1 (θ : ℝ) : ang θ (Sum.inr 1) = θ + 2 * π / 3 := by
  show θ + 2 * π * (((1 : Fin 3).val : ℕ) : ℝ) / 3 = θ + 2 * π / 3
  rw [v1]
  ring

theorem ang_b2 (θ : ℝ) : ang θ (Sum.inr 2) = θ + 4 * π / 3 := by
  show θ + 2 * π * (((2 : Fin 3).val : ℕ) : ℝ) / 3 = θ + 4 * π / 3
  rw [v2]
  ring

theorem abs_s {x : ℝ} (h : 0 < Real.sin x) : |2 * Real.sin x| = 2 * Real.sin x := abs_of_pos (by linarith)

theorem abs_sn {x : ℝ} (h : 0 < Real.sin x) : |2 * Real.sin (-x)| = 2 * Real.sin x := by
  rw [Real.sin_neg, mul_neg, abs_neg]
  exact abs_of_pos (by linarith)

theorem abs_sp {x : ℝ} (h : 0 < Real.sin x) : |2 * Real.sin (π - x)| = 2 * Real.sin x := by
  rw [Real.sin_pi_sub]
  exact abs_of_pos (by linarith)

theorem abs_snp {x : ℝ} (h : 0 < Real.sin x) : |2 * Real.sin (-(π - x))| = 2 * Real.sin x := by
  rw [Real.sin_neg, Real.sin_pi_sub, mul_neg, abs_neg]
  exact abs_of_pos (by linarith)

/-- Ptolemy's inequality in `ℂ`. -/
theorem ptolemy_complex (x y z w : ℂ) : ‖x - y‖ * ‖z - w‖ ≤ ‖x - z‖ * ‖y - w‖ + ‖x - w‖ * ‖y - z‖ := by
  have hid : (x - y) * (z - w) = (x - z) * (y - w) + (x - w) * (z - y) := by ring
  calc ‖x - y‖ * ‖z - w‖ = ‖(x - y) * (z - w)‖ := (norm_mul _ _).symm
    _ = ‖(x - z) * (y - w) + (x - w) * (z - y)‖ := by rw [hid]
    _ ≤ ‖(x - z) * (y - w)‖ + ‖(x - w) * (z - y)‖ := norm_add_le _ _
    _ = ‖x - z‖ * ‖y - w‖ + ‖x - w‖ * ‖y - z‖ := by rw [norm_mul, norm_mul, norm_sub_rev z y]

theorem pseudo (θ : ℝ) : IsPseudometric (rotTri θ) :=
  ⟨fun x => by simp [rotTri], fun x y => norm_sub_rev _ _, fun x y z => norm_sub_le_norm_sub_add_norm_sub _ _ _⟩

theorem ptol (θ : ℝ) : IsPtolemaic (rotTri θ) := fun a b c e =>
  ptolemy_complex (rotPt θ a) (rotPt θ b) (rotPt θ c) (rotPt θ e)

/-- The values for `0 < θ < π/3`. -/
theorem vals {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 3) :
    Pperm (rotTri θ) 1 = 3 * (2 * Real.sin (θ / 2)) ∧
    SAB (rotTri θ) = 3 * (2 * Real.sin (θ / 2) + 2 * Real.sin (π / 3 - θ / 2) + 2 * Real.sin (π / 3 + θ / 2)) ∧
    SAA (rotTri θ) = 3 * (2 * Real.sin (π / 3)) ∧ SBB (rotTri θ) = 3 * (2 * Real.sin (π / 3)) ∧
    (∀ p, 3 * (2 * Real.sin (θ / 2)) ≤ Pperm (rotTri θ) p) ∧
    (∀ k, oddSum (rotTri θ) k = SAB (rotTri θ) / 3) := by
  have hpi := Real.pi_pos
  have p0 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p1 : 0 < Real.sin (π / 3 - θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p2 : 0 < Real.sin (π / 3 + θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p3 : 0 < Real.sin (π / 3) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have l01 : Real.sin (θ / 2) < Real.sin (π / 3 - θ / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have l02 : Real.sin (θ / 2) < Real.sin (π / 3 + θ / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have d00 : rotTri θ (Sum.inl 0) (Sum.inr 0) = 2 * Real.sin (θ / 2) := by
    rw [rot_dist, ang_a0, ang_b0, show ((0 : ℝ) - θ) / 2 = -(θ / 2) by ring, abs_sn p0]
  have d01 : rotTri θ (Sum.inl 0) (Sum.inr 1) = 2 * Real.sin (π / 3 + θ / 2) := by
    rw [rot_dist, ang_a0, ang_b1, show ((0 : ℝ) - (θ + 2 * π / 3)) / 2 = -(π / 3 + θ / 2) by ring, abs_sn p2]
  have d02 : rotTri θ (Sum.inl 0) (Sum.inr 2) = 2 * Real.sin (π / 3 - θ / 2) := by
    rw [rot_dist, ang_a0, ang_b2, show ((0 : ℝ) - (θ + 4 * π / 3)) / 2 = -(π - (π / 3 - θ / 2)) by ring,
      abs_snp p1]
  have d10 : rotTri θ (Sum.inl 1) (Sum.inr 0) = 2 * Real.sin (π / 3 - θ / 2) := by
    rw [rot_dist, ang_a1, ang_b0, show (2 * π / 3 - θ) / 2 = π / 3 - θ / 2 by ring, abs_s p1]
  have d11 : rotTri θ (Sum.inl 1) (Sum.inr 1) = 2 * Real.sin (θ / 2) := by
    rw [rot_dist, ang_a1, ang_b1, show (2 * π / 3 - (θ + 2 * π / 3)) / 2 = -(θ / 2) by ring, abs_sn p0]
  have d12 : rotTri θ (Sum.inl 1) (Sum.inr 2) = 2 * Real.sin (π / 3 + θ / 2) := by
    rw [rot_dist, ang_a1, ang_b2, show (2 * π / 3 - (θ + 4 * π / 3)) / 2 = -(π / 3 + θ / 2) by ring, abs_sn p2]
  have d20 : rotTri θ (Sum.inl 2) (Sum.inr 0) = 2 * Real.sin (π / 3 + θ / 2) := by
    rw [rot_dist, ang_a2, ang_b0, show (4 * π / 3 - θ) / 2 = π - (π / 3 + θ / 2) by ring, abs_sp p2]
  have d21 : rotTri θ (Sum.inl 2) (Sum.inr 1) = 2 * Real.sin (π / 3 - θ / 2) := by
    rw [rot_dist, ang_a2, ang_b1, show (4 * π / 3 - (θ + 2 * π / 3)) / 2 = π / 3 - θ / 2 by ring, abs_s p1]
  have d22 : rotTri θ (Sum.inl 2) (Sum.inr 2) = 2 * Real.sin (θ / 2) := by
    rw [rot_dist, ang_a2, ang_b2, show (4 * π / 3 - (θ + 4 * π / 3)) / 2 = -(θ / 2) by ring, abs_sn p0]
  have aa01 : rotTri θ (Sum.inl 0) (Sum.inl 1) = 2 * Real.sin (π / 3) := by
    rw [rot_dist, ang_a0, ang_a1, show ((0 : ℝ) - 2 * π / 3) / 2 = -(π / 3) by ring, abs_sn p3]
  have aa02 : rotTri θ (Sum.inl 0) (Sum.inl 2) = 2 * Real.sin (π / 3) := by
    rw [rot_dist, ang_a0, ang_a2, show ((0 : ℝ) - 4 * π / 3) / 2 = -(π - π / 3) by ring, abs_snp p3]
  have aa12 : rotTri θ (Sum.inl 1) (Sum.inl 2) = 2 * Real.sin (π / 3) := by
    rw [rot_dist, ang_a1, ang_a2, show (2 * π / 3 - 4 * π / 3) / 2 = -(π / 3) by ring, abs_sn p3]
  have bb01 : rotTri θ (Sum.inr 0) (Sum.inr 1) = 2 * Real.sin (π / 3) := by
    rw [rot_dist, ang_b0, ang_b1, show (θ - (θ + 2 * π / 3)) / 2 = -(π / 3) by ring, abs_sn p3]
  have bb02 : rotTri θ (Sum.inr 0) (Sum.inr 2) = 2 * Real.sin (π / 3) := by
    rw [rot_dist, ang_b0, ang_b2, show (θ - (θ + 4 * π / 3)) / 2 = -(π - π / 3) by ring, abs_snp p3]
  have bb12 : rotTri θ (Sum.inr 1) (Sum.inr 2) = 2 * Real.sin (π / 3) := by
    rw [rot_dist, ang_b1, ang_b2, show (θ + 2 * π / 3 - (θ + 4 * π / 3)) / 2 = -(π / 3) by ring, abs_sn p3]
  have hSAB : SAB (rotTri θ) =
      3 * (2 * Real.sin (θ / 2) + 2 * Real.sin (π / 3 - θ / 2) + 2 * Real.sin (π / 3 + θ / 2)) := by
    simp only [SAB, Fin.sum_univ_three, Dm]
    rw [d00, d01, d02, d10, d11, d12, d20, d21, d22]
    ring
  have hDge : ∀ i k : Fin 3, 2 * Real.sin (θ / 2) ≤ rotTri θ (Sum.inl i) (Sum.inr k) := by
    intro i k
    fin_cases i <;> fin_cases k
    · show _ ≤ rotTri θ (Sum.inl 0) (Sum.inr 0)
      rw [d00]
    · show _ ≤ rotTri θ (Sum.inl 0) (Sum.inr 1)
      rw [d01]
      linarith
    · show _ ≤ rotTri θ (Sum.inl 0) (Sum.inr 2)
      rw [d02]
      linarith
    · show _ ≤ rotTri θ (Sum.inl 1) (Sum.inr 0)
      rw [d10]
      linarith
    · show _ ≤ rotTri θ (Sum.inl 1) (Sum.inr 1)
      rw [d11]
    · show _ ≤ rotTri θ (Sum.inl 1) (Sum.inr 2)
      rw [d12]
      linarith
    · show _ ≤ rotTri θ (Sum.inl 2) (Sum.inr 0)
      rw [d20]
      linarith
    · show _ ≤ rotTri θ (Sum.inl 2) (Sum.inr 1)
      rw [d21]
      linarith
    · show _ ≤ rotTri θ (Sum.inl 2) (Sum.inr 2)
      rw [d22]
  refine ⟨?_, hSAB, ?_, ?_, fun p => ?_, fun k => ?_⟩
  · simp only [Pperm, Fin.sum_univ_three, Equiv.Perm.one_apply, Dm]
    rw [d00, d11, d22]
    ring
  · simp only [SAA]
    rw [aa01, aa02, aa12]
    ring
  · simp only [SBB]
    rw [bb01, bb02, bb12]
    ring
  · simp only [Pperm, Fin.sum_univ_three, Dm]
    have e0 := hDge 0 (p 0)
    have e1 := hDge 1 (p 1)
    have e2 := hDge 2 (p 2)
    linarith
  · rw [hSAB]
    fin_cases k
    · show Dm (rotTri θ) 0 0 + (Dm (rotTri θ) (0 + 1) (0 + 2) + Dm (rotTri θ) (0 + 2) (0 + 1)) = _
      rw [show (0 + 1 : Fin 3) = 1 from rfl, show (0 + 2 : Fin 3) = 2 from rfl]
      simp only [Dm]
      rw [d00, d12, d21]
      ring
    · show Dm (rotTri θ) 1 1 + (Dm (rotTri θ) (1 + 1) (1 + 2) + Dm (rotTri θ) (1 + 2) (1 + 1)) = _
      rw [show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl]
      simp only [Dm]
      rw [d11, d20, d02]
      ring
    · show Dm (rotTri θ) 2 2 + (Dm (rotTri θ) (2 + 1) (2 + 2) + Dm (rotTri θ) (2 + 2) (2 + 1)) = _
      rw [show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]
      simp only [Dm]
      rw [d22, d01, d10]
      ring

/-- The defect identity `S_AB − S_AA − S_BB = (1 − √3 tan(θ/4)) P_min`. -/
theorem defect_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 3) :
    SAB (rotTri θ) - SAA (rotTri θ) - SBB (rotTri θ) = (1 - Real.sqrt 3 * Real.tan (θ / 4)) * Pperm (rotTri θ) 1 := by
  obtain ⟨hP, hSAB, hSAA, hSBB, -, -⟩ := vals h0 h1
  have hpi := Real.pi_pos
  have hC : 0 < Real.cos (θ / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hθ2 : θ / 2 = 2 * (θ / 4) := by ring
  have ht0 : Real.sin (θ / 2) = 2 * Real.sin (θ / 4) * Real.cos (θ / 4) := by rw [hθ2, Real.sin_two_mul]
  have hcos : Real.cos (θ / 2) = 1 - 2 * Real.sin (θ / 4) ^ 2 := by
    rw [hθ2, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 4)]
  have e1 : Real.sin (π / 3 - θ / 2) + Real.sin (π / 3 + θ / 2) = Real.sqrt 3 * (1 - 2 * Real.sin (θ / 4) ^ 2) := by
    rw [Real.sin_sub, Real.sin_add, Real.sin_pi_div_three, hcos]
    ring
  have key : (1 - Real.sqrt 3 * (Real.sin (θ / 4) / Real.cos (θ / 4))) *
      (3 * (2 * (2 * Real.sin (θ / 4) * Real.cos (θ / 4)))) =
      12 * Real.sin (θ / 4) * Real.cos (θ / 4) - 12 * Real.sqrt 3 * Real.sin (θ / 4) ^ 2 := by
    field_simp
    ring
  rw [hSAB, hSAA, hSBB, hP, Real.tan_eq_sin_div_cos, ht0, key, Real.sin_pi_div_three]
  linear_combination 6 * e1

theorem pperm_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 3) : 0 < Pperm (rotTri θ) 1 := by
  rw [(vals h0 h1).1]
  have p0 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  linarith

/-- **Theorem 3.1(2)**, the rotated equilateral triangle. -/
theorem sixpt_rot : stmt_thm_sixpt_rot := by
  refine ⟨fun θ h0 h1 => ?_, ?_⟩
  · obtain ⟨hP, hSAB, -, -, hlow, hodd⟩ := vals h0 h1
    have hpi := Real.pi_pos
    have p0 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have l01 : Real.sin (θ / 2) < Real.sin (π / 3 - θ / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have l02 : Real.sin (θ / 2) < Real.sin (π / 3 + θ / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    refine ⟨pseudo θ, ptol θ, fun p => hP ▸ hlow p, hodd, ?_, defect_eq h0 h1⟩
    rw [hP, hSAB]
    linarith
  · have hc : ContinuousAt (fun θ : ℝ => 1 - Real.sqrt 3 * (Real.sin (θ / 4) / Real.cos (θ / 4))) 0 := by
      apply ContinuousAt.sub continuousAt_const
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.div
      · exact (Real.continuous_sin.comp (continuous_id.div_const 4)).continuousAt
      · exact (Real.continuous_cos.comp (continuous_id.div_const 4)).continuousAt
      · simp
    have ht := hc.tendsto
    simp only [zero_div, Real.sin_zero, Real.cos_zero, div_one, mul_zero, sub_zero] at ht
    refine (tendsto_nhdsWithin_of_tendsto_nhds ht).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 3 by positivity)] with θ hθ
    rw [defect_eq hθ.1 hθ.2, mul_div_cancel_right₀ _ (pperm_pos hθ.1 hθ.2).ne', Real.tan_eq_sin_div_cos]

end SixPtRot

end PtolCAT0
