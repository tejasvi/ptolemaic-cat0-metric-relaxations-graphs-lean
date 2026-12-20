import PtolCAT0.Spec3
import PtolCAT0.SDPBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Quadratic forms of metrics with bounded aspect ratio, and Schoenberg's criterion

* `quad_nonpos_of_bounds`: if `e` vanishes on the diagonal, `L ≤ e(u,v) ≤ U` for `u ≠ v` and `U(n − 2) ≤ L n`
  (`n = |V|`), then `∑ w_u w_v e(u,v) ≤ 0` whenever `∑ w = 0`. Indeed `w_u w_v e(u,v) ≤ ((U+L)/2) w_u w_v +
  ((U−L)/2) |w_u||w_v|` off the diagonal, and `(∑ |w_u|)² ≤ n ∑ w_u²` (Cauchy–Schwarz).
* `quad_pow_nonpos`: hence `∑ w_u w_v d(u,v)^p ≤ 0` for a metric of aspect ratio `≤ α` with `α^p (n − 2) ≤ n`
  (scale by the minimum distance, `exists_min_dist`).
* `sq_cnd_of_hilbert`: a Hilbert-embeddable `d` has `∑ w_u w_v d(u,v)² = −2 ‖∑ w_u x_u‖² ≤ 0` for `∑ w = 0`.
* `hilbert_of_sq_cnd` (Schoenberg): conversely, if `∑ w_u w_v d(u,v)² ≤ 0` whenever `∑ w = 0`, then the matrix
  `G_uv = (d(u,w₀)² + d(v,w₀)² − d(u,v)²)/2` is positive semidefinite, `G = ∑_i v_i v_iᵀ`, and `u ↦ (v_i(u))_i` is an
  isometric embedding into `ℝ^m`.
-/

namespace PtolCAT0

open Finset Matrix
open scoped BigOperators InnerProductSpace

namespace Schoen

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem quad_nonpos_of_bounds {e : V → V → ℝ} {L U : ℝ} (hdiag : ∀ u, e u u = 0)
    (hL : ∀ u v, u ≠ v → L ≤ e u v) (hU : ∀ u v, u ≠ v → e u v ≤ U) (hLU : L ≤ U)
    (hcond : U * ((Fintype.card V : ℝ) - 2) ≤ L * Fintype.card V) {w : V → ℝ} (hw : ∑ v, w v = 0) :
    ∑ u, ∑ v, w u * w v * e u v ≤ 0 := by
  have hterm : ∀ u v, w u * w v * e u v ≤ (U + L) / 2 * (w u * w v) + (U - L) / 2 * (|w u| * |w v|) -
      (if u = v then U * w u ^ 2 else 0) := by
    intro u v
    by_cases h : u = v
    · subst h
      rw [hdiag, ite_eq_left rfl, abs_mul_abs_self]
      linarith
    · rw [ite_eq_right h, sub_zero, ← abs_mul]
      have h1 := hL u v h
      have h2 := hU u v h
      rcases le_total 0 (w u * w v) with hp | hp
      · rw [abs_of_nonneg hp]
        nlinarith [mul_le_mul_of_nonneg_left h2 hp]
      · rw [abs_of_nonpos hp]
        nlinarith [mul_le_mul_of_nonpos_left h1 hp]
  have e1 : ∑ u, ∑ v, (U + L) / 2 * (w u * w v) = (U + L) / 2 * (∑ u, w u) ^ 2 := by
    rw [← SDP.sum_sum_mul]
    simp only [Finset.mul_sum]
  have e2 : ∑ u, ∑ v, (U - L) / 2 * (|w u| * |w v|) = (U - L) / 2 * (∑ u, |w u|) ^ 2 := by
    rw [← SDP.sum_sum_mul]
    simp only [Finset.mul_sum]
  have e3 : ∑ u, ∑ v, (if u = v then U * w u ^ 2 else 0) = U * ∑ u, w u ^ 2 := by
    rw [SDP.sum_sum_ite, Finset.mul_sum]
  have hcs : (∑ u, |w u|) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ u, w u ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun u => |w u|)
    simpa [sq_abs] using this
  have hQ : 0 ≤ ∑ u, w u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  calc ∑ u, ∑ v, w u * w v * e u v
      ≤ ∑ u, ∑ v, ((U + L) / 2 * (w u * w v) + (U - L) / 2 * (|w u| * |w v|) -
          (if u = v then U * w u ^ 2 else 0)) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
    _ = (U + L) / 2 * (∑ u, w u) ^ 2 + (U - L) / 2 * (∑ u, |w u|) ^ 2 - U * ∑ u, w u ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [e1, e2, e3]
    _ ≤ 0 := by
        rw [hw]
        nlinarith [mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ (U - L) / 2),
          mul_nonneg hQ (by linarith : 0 ≤ L * Fintype.card V - U * ((Fintype.card V : ℝ) - 2))]

/-- The minimum distance of a metric on at least two points. -/
theorem exists_min_dist {d : V → V → ℝ} (hd : IsMetricOn d) (hV : 2 ≤ Fintype.card V) :
    ∃ m, 0 < m ∧ (∀ u v, u ≠ v → m ≤ d u v) ∧ ∃ u₀ v₀, u₀ ≠ v₀ ∧ d u₀ v₀ = m := by
  obtain ⟨u₀, v₀, h₀⟩ := Fintype.exists_pair_of_one_lt_card hV
  have hne : (univ.filter fun p : V × V => p.1 ≠ p.2).Nonempty := ⟨(u₀, v₀), by simp [h₀]⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p : V × V => d p.1 p.2) hne
  have hp' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  exact ⟨d p.1 p.2, hd.2 _ _ hp', fun u v huv => hmin (u, v) (by simp [huv]), p.1, p.2, hp', rfl⟩

/-- **Metrics of small aspect ratio**: `∑ w_u w_v d(u,v)^p ≤ 0` for `∑ w = 0` if `α^p (n − 2) ≤ n`. -/
theorem quad_pow_nonpos {d : V → V → ℝ} (hd : IsMetricOn d) {α : ℝ} (hasp : AspectLE d α) (hα : 1 ≤ α)
    (hV : 2 ≤ Fintype.card V) {p : ℕ} (hp0 : p ≠ 0)
    (hcond : α ^ p * ((Fintype.card V : ℝ) - 2) ≤ Fintype.card V) {w : V → ℝ} (hw : ∑ v, w v = 0) :
    ∑ u, ∑ v, w u * w v * d u v ^ p ≤ 0 := by
  obtain ⟨m, hm, hmin, u₀, v₀, h₀, hm₀⟩ := exists_min_dist hd hV
  have hmax : ∀ u v, u ≠ v → d u v ≤ α * m := fun u v huv => hm₀ ▸ hasp u v u₀ v₀ huv h₀
  have hmp : 0 ≤ m ^ p := by positivity
  refine quad_nonpos_of_bounds (L := m ^ p) (U := (α * m) ^ p) (fun u => by rw [hd.1.1 u, zero_pow hp0])
    (fun u v huv => pow_le_pow_left₀ hm.le (hmin u v huv) p)
    (fun u v huv => pow_le_pow_left₀ (hd.2 u v huv).le (hmax u v huv) p)
    (pow_le_pow_left₀ hm.le (by nlinarith) p) ?_ hw
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right hcond hmp]

omit [DecidableEq V] in
/-- A Hilbert-embeddable `d` has `d²` conditionally negative definite. -/
theorem sq_cnd_of_hilbert {d : V → V → ℝ} (h : IsHilbertEmbeddable d) {w : V → ℝ} (hw : ∑ v, w v = 0) :
    ∑ u, ∑ v, w u * w v * d u v ^ 2 ≤ 0 := by
  obtain ⟨m, f, hf⟩ := h
  have hg := NegType.quad_nonneg (Matrix.posSemidef_gram ℝ f) w
  have e : ∀ u v, w u * w v * d u v ^ 2 = w u * ‖f u‖ ^ 2 * w v + w u * (w v * ‖f v‖ ^ 2) -
      2 * (w u * w v * gram ℝ f u v) := by
    intro u v
    rw [hf, dist_eq_norm, norm_sub_sq_real, gram_apply]
    ring
  have e3 : ∑ u, ∑ v, 2 * (w u * w v * gram ℝ f u v) = 2 * ∑ u, ∑ v, w u * w v * gram ℝ f u v := by
    simp only [Finset.mul_sum]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [SDP.sum_sum_mul_left, SDP.sum_sum_mul_right, e3, hw]
  linarith

/-- **Schoenberg's criterion**: if `d²` is conditionally negative definite, `d` embeds isometrically into `ℝ^m`. -/
theorem hilbert_of_sq_cnd {d : V → V → ℝ} (hd : IsPseudometric d) (w₀ : V)
    (hcnd : ∀ w : V → ℝ, ∑ v, w v = 0 → ∑ u, ∑ v, w u * w v * d u v ^ 2 ≤ 0) : IsHilbertEmbeddable d := by
  set G : Matrix V V ℝ := Matrix.of fun u v => (d u w₀ ^ 2 + d v w₀ ^ 2 - d u v ^ 2) / 2 with hG_def
  have hGsym : ∀ u v, G u v = G v u := by
    intro u v
    simp only [G, Matrix.of_apply, hd.2.1 u v]
    ring
  have hGquad : ∀ x : V → ℝ, 0 ≤ ∑ u, ∑ v, x u * x v * G u v := by
    intro x
    have hy0 : ∑ u, (1 * x u + (-(∑ v, x v)) * (Pi.single w₀ 1 : V → ℝ) u) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_pi_single']
      simp
    have hneg : Cap.qf (fun u v => d u v ^ 2)
        (fun u => 1 * x u + (-(∑ v, x v)) * (Pi.single w₀ 1 : V → ℝ) u) ≤ 0 := hcnd _ hy0
    have hsymA : ∑ w, x w * d w₀ w ^ 2 = ∑ u, x u * d u w₀ ^ 2 :=
      Finset.sum_congr rfl fun w _ => by rw [hd.2.1 w₀ w]
    have hq : Cap.qf (fun u v => d u v ^ 2) (fun u => 1 * x u + (-(∑ v, x v)) * (Pi.single w₀ 1 : V → ℝ) u) =
        Cap.qf (fun u v => d u v ^ 2) x - 2 * (∑ v, x v) * ∑ u, x u * d u w₀ ^ 2 := by
      rw [SDP.qf_comb, SDP.bil_single_right, SDP.bil_single_left, Cap.qf_single, hsymA, hd.1 w₀]
      ring
    have e : ∑ u, ∑ v, x u * x v * G u v =
        ((∑ u, x u * d u w₀ ^ 2) * (∑ v, x v) + (∑ u, x u) * (∑ v, x v * d v w₀ ^ 2) -
          Cap.qf (fun u v => d u v ^ 2) x) / 2 := by
      rw [← SDP.sum_sum_mul_left, ← SDP.sum_sum_mul_right]
      unfold Cap.qf
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [G, Matrix.of_apply]
      ring
    rw [e]
    linarith
  have hpsd := SDP.posSemidef_of_quad hGsym hGquad
  obtain ⟨m, vecs, hvecs⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hpsd
  have hGe : ∀ u v, G u v = ∑ i, vecs i u * vecs i v := by
    intro u v
    rw [hvecs, Matrix.sum_apply]
    simp [vecMulVec_apply]
  refine ⟨m, fun u => WithLp.toLp 2 (fun i => vecs i u), fun u v => ?_⟩
  have h2 : ∑ i, (vecs i u - vecs i v) ^ 2 = d u v ^ 2 := by
    have e : ∑ i, (vecs i u - vecs i v) ^ 2 = G u u - 2 * G u v + G v v := by
      rw [hGe u u, hGe u v, hGe v v, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    simp only [G, Matrix.of_apply, hd.1 u, hd.1 v]
    ring
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]
  rw [h2, Real.sqrt_sq (Cap.nonneg_of_pseudometric hd u v)]

end Schoen

end PtolCAT0
