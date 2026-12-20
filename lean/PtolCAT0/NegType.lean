import PtolCAT0.Spec
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Euclidean distances are Ptolemaic and of negative type

For points `x_v` of a real inner product space:

* the Gaussian kernel is positive semidefinite (`quad_gauss_nonneg`): `∑ a_u a_v e^{-c‖x_u - x_v‖²} ≥ 0` for
  `c ≥ 0`. Indeed `e^{-c‖x_u - x_v‖²} = e^{-c‖x_u‖²} e^{-c‖x_v‖²} e^{2c⟪x_u, x_v⟫}`, and
  `e^{2c⟪x_u,x_v⟫} = ∑_n (2c)^n ⟪x_u,x_v⟫^n / n!` is a convergent sum of entrywise powers of the Gram matrix,
  which are positive semidefinite by the Schur product theorem (`posSemidef_powGram`);
* `∫_0^∞ (1 - e^{-t² s²}) s^{-2} ds = t I` for `t ≥ 0`, with `I = ∫_0^∞ (1 - e^{-s²}) s^{-2} ds > 0` (`gk_scale`,
  `integral_gk_pos`); hence for `∑_v w_v = 0`,
  `I ∑ w_u w_v ‖x_u - x_v‖ = ∫_0^∞ ∑ w_u w_v (1 - e^{-s²‖x_u-x_v‖²}) s^{-2} ds`
  `= -∫_0^∞ s^{-2} ∑ w_u w_v e^{-s²‖x_u-x_v‖²} ds ≤ 0`,
  i.e. the Euclidean distance is of negative type (`isNegType_dist`);
* Ptolemy's inequality in inner product spaces (`isPtolemaic_dist`, Mathlib's
  `EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist`).
-/

namespace PtolCAT0

open Finset Matrix MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace NegType

variable {V : Type*} [Fintype V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The Gaussian kernel is positive semidefinite -/

/-- Entrywise powers of the Gram matrix of `x`. -/
def powGram (x : V → E) (k : ℕ) : Matrix V V ℝ := Matrix.of fun i j => ⟪x i, x j⟫_ℝ ^ k

omit [Fintype V] in
theorem powGram_succ (x : V → E) (k : ℕ) : powGram x (k + 1) = powGram x k ⊙ gram ℝ x := by
  ext i j
  simp [powGram, hadamard_apply, gram_apply, pow_succ]

theorem posSemidef_powGram (x : V → E) (k : ℕ) : (powGram x k).PosSemidef := by
  induction k with
  | zero =>
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
    · ext i j
      simp [powGram, Matrix.conjTranspose_apply]
    · simp only [dotProduct, mulVec, powGram, Matrix.of_apply, pow_zero, one_mul, Pi.star_apply, star_trivial]
      rw [← Finset.sum_mul]
      exact mul_self_nonneg _
  | succ k ih =>
    rw [powGram_succ]
    exact ih.hadamard (posSemidef_gram ℝ x)

theorem quad_nonneg {M : Matrix V V ℝ} (hM : M.PosSemidef) (b : V → ℝ) :
    0 ≤ ∑ u, ∑ v, b u * b v * M u v := by
  have h := hM.dotProduct_mulVec_nonneg b
  have e : star b ⬝ᵥ (M *ᵥ b) = ∑ u, ∑ v, b u * b v * M u v := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rwa [e] at h

theorem quad_exp_inner_nonneg (x : V → E) (b : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ ∑ u, ∑ v, b u * b v * Real.exp (c * ⟪x u, x v⟫_ℝ) := by
  have hs : ∀ u v, HasSum (fun n : ℕ => b u * b v * ((c * ⟪x u, x v⟫_ℝ) ^ n / (n.factorial : ℝ)))
      (b u * b v * Real.exp (c * ⟪x u, x v⟫_ℝ)) := by
    intro u v
    have h1 := NormedSpace.expSeries_div_hasSum_exp (c * ⟪x u, x v⟫_ℝ)
    rw [← congrFun Real.exp_eq_exp_ℝ] at h1
    exact h1.mul_left (b u * b v)
  have hsum := hasSum_sum fun u (_ : u ∈ (univ : Finset V)) => hasSum_sum fun v (_ : v ∈ (univ : Finset V)) => hs u v
  refine hasSum_le (fun n => ?_) hasSum_zero hsum
  have e : ∑ u, ∑ v, b u * b v * ((c * ⟪x u, x v⟫_ℝ) ^ n / (n.factorial : ℝ)) =
      (c ^ n / (n.factorial : ℝ)) * ∑ u, ∑ v, b u * b v * powGram x n u v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [powGram, Matrix.of_apply, mul_pow]
    ring
  rw [e]
  exact mul_nonneg (div_nonneg (pow_nonneg hc n) (Nat.cast_nonneg _)) (quad_nonneg (posSemidef_powGram x n) b)

/-- **The Gaussian kernel is positive semidefinite.** -/
theorem quad_gauss_nonneg (x : V → E) (a : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ ∑ u, ∑ v, a u * a v * Real.exp (-(c * ‖x u - x v‖ ^ 2)) := by
  have h := quad_exp_inner_nonneg x (fun u => a u * Real.exp (-(c * ‖x u‖ ^ 2))) (by positivity : 0 ≤ 2 * c)
  have e : ∀ u v, a u * a v * Real.exp (-(c * ‖x u - x v‖ ^ 2)) =
      a u * Real.exp (-(c * ‖x u‖ ^ 2)) * (a v * Real.exp (-(c * ‖x v‖ ^ 2))) *
        Real.exp (2 * c * ⟪x u, x v⟫_ℝ) := by
    intro u v
    have hx : Real.exp (-(c * ‖x u - x v‖ ^ 2)) =
        Real.exp (-(c * ‖x u‖ ^ 2)) * Real.exp (-(c * ‖x v‖ ^ 2)) * Real.exp (2 * c * ⟪x u, x v⟫_ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
      congr 1
      ring
    rw [hx]
    ring
  simp only [e]
  exact h

/-! ### An integral representation of `t ↦ t` -/

/-- `g_a(s) = (1 - e^{-a s²}) / s²`. -/
noncomputable def gk (a s : ℝ) : ℝ := (1 - Real.exp (-(a * s ^ 2))) / s ^ 2

theorem gk_nonneg {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : 0 ≤ gk a s := by
  unfold gk
  refine div_nonneg ?_ (sq_nonneg s)
  have : Real.exp (-(a * s ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
  linarith

theorem gk_le (a : ℝ) {s : ℝ} (hs : 0 < s) : gk a s ≤ a := by
  unfold gk
  have h1 := Real.add_one_le_exp (-(a * s ^ 2))
  have hs2 : 0 < s ^ 2 := by positivity
  rw [div_le_iff₀ hs2]
  linarith

theorem gk_le_inv (a : ℝ) {s : ℝ} (hs : 0 < s) : gk a s ≤ (s ^ 2)⁻¹ := by
  unfold gk
  have h1 := Real.exp_pos (-(a * s ^ 2))
  have hs2 : 0 < s ^ 2 := by positivity
  rw [div_eq_mul_inv]
  have : 1 - Real.exp (-(a * s ^ 2)) ≤ 1 := by linarith
  have h2 : 0 ≤ (s ^ 2)⁻¹ := by positivity
  nlinarith

theorem measurable_gk (a : ℝ) : Measurable (gk a) := by
  unfold gk
  fun_prop

theorem integrableOn_gk {a : ℝ} (ha : 0 ≤ a) : IntegrableOn (gk a) (Ioi 0) := by
  have h1 : IntegrableOn (gk a) (Ioc 0 1) := by
    refine Measure.integrableOn_of_bounded (M := a) (by simp [Real.volume_Ioc])
      (measurable_gk a).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gk_nonneg ha s)]
    exact gk_le a hs.1
  have h2 : IntegrableOn (gk a) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos)
      (measurable_gk a).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := lt_trans one_pos hs
    rw [Real.norm_eq_abs, abs_of_nonneg (gk_nonneg ha s), Real.rpow_neg hs0.le, Real.rpow_two]
    exact gk_le_inv a hs0
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

theorem gk_scale {t : ℝ} (ht : 0 < t) : ∫ s in Ioi 0, gk (t ^ 2) s = t * ∫ s in Ioi 0, gk 1 s := by
  have e : ∀ s, gk (t ^ 2) s = t ^ 2 * gk 1 (t * s) := by
    intro s
    unfold gk
    rw [show Real.exp (-(1 * (t * s) ^ 2)) = Real.exp (-(t ^ 2 * s ^ 2)) by ring_nf, mul_pow, mul_div_assoc',
      mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]
  simp only [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (gk 1) 0 ht, mul_zero, smul_eq_mul, ← mul_assoc, sq,
    mul_assoc t t, mul_inv_cancel₀ ht.ne', mul_one]

theorem integral_gk_pos : 0 < ∫ s in Ioi 0, gk 1 s := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s => gk_nonneg zero_le_one s)
    (integrableOn_gk zero_le_one)]
  have hsupp : Function.support (gk 1) ∩ Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
    intro hs
    unfold gk
    have hs2 : 0 < s ^ 2 := by positivity
    have : Real.exp (-(1 * s ^ 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact (div_pos (by linarith) hs2).ne'
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-! ### Negative type -/

/-- **Euclidean distances are of negative type.** -/
theorem isNegType_norm (x : V → E) : IsNegType fun u v => ‖x u - x v‖ := by
  intro w hw
  have hI := integral_gk_pos
  have key : ∀ u v, (∫ s in Ioi 0, gk 1 s) * ‖x u - x v‖ = ∫ s in Ioi 0, gk (‖x u - x v‖ ^ 2) s := by
    intro u v
    rcases (norm_nonneg (x u - x v)).eq_or_lt with h | h
    · rw [← h]
      simp [gk]
    · rw [gk_scale h, mul_comm]
  have hint : ∀ u v, IntegrableOn (gk (‖x u - x v‖ ^ 2)) (Ioi 0) := fun u v => integrableOn_gk (sq_nonneg _)
  have hsum : (∫ s in Ioi 0, gk 1 s) * ∑ u, ∑ v, w u * w v * ‖x u - x v‖ =
      ∫ s in Ioi 0, ∑ u, ∑ v, w u * w v * gk (‖x u - x v‖ ^ 2) s := by
    rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => (hint u v).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun v _ => (hint u v).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_const_mul, ← key u v]
    ring
  have h0 : ∑ u, ∑ v, w u * w v = 0 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hw, zero_mul]
  have hneg : ∫ s in Ioi 0, ∑ u, ∑ v, w u * w v * gk (‖x u - x v‖ ^ 2) s ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun s _ => ?_
    have e1 : ∀ u v, w u * w v * gk (‖x u - x v‖ ^ 2) s =
        w u * w v / s ^ 2 - w u * w v * Real.exp (-(s ^ 2 * ‖x u - x v‖ ^ 2)) / s ^ 2 := by
      intro u v
      unfold gk
      rw [mul_comm (‖x u - x v‖ ^ 2) (s ^ 2)]
      ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_div, h0, zero_div, zero_sub]
    exact neg_nonpos.mpr (div_nonneg (quad_gauss_nonneg x w (sq_nonneg s)) (sq_nonneg s))
  have hprod := hsum ▸ hneg
  by_contra hc
  push Not at hc
  have := mul_pos hI hc
  linarith

theorem isNegType_dist {n : ℕ} (f : V → EuclideanSpace ℝ (Fin n)) : IsNegType fun u v => dist (f u) (f v) := by
  simp only [dist_eq_norm]
  exact isNegType_norm f

omit [Fintype V] in
theorem isPtolemaic_dist {n : ℕ} (f : V → EuclideanSpace ℝ (Fin n)) : IsPtolemaic fun u v => dist (f u) (f v) := by
  intro a b c e
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (V := EuclideanSpace ℝ (Fin n)) (f a) (f c) (f b) (f e)
  calc dist (f a) (f b) * dist (f c) (f e) ≤ _ := h
    _ = _ := by rw [dist_comm (f c) (f b)]; ring

omit [Fintype V] in
theorem isPseudometric_dist {n : ℕ} (f : V → EuclideanSpace ℝ (Fin n)) :
    IsPseudometric fun u v => dist (f u) (f v) :=
  ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩

end NegType

end PtolCAT0
