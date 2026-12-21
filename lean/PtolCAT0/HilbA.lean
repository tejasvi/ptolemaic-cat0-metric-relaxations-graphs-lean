import PtolCAT0.SpecHilb
import PtolCAT0.NegType

/-!
# Lemma 4.1, the Hilbert-space part: real Hilbert spaces have strict negative type (`lem_snt_hilb`)

For points `x_u` of a real inner product space and weights `w` with `∑ w = 0`, `NegType` gives
`I ∑ w_u w_v ‖x_u − x_v‖ = ∫_0^∞ F(s) ds`, where `F(s) = −Q(s²)/s²` (`hF`) and the Gaussian quadratic form
`Q(c) = ∑ w_u w_v e^{−c‖x_u − x_v‖²}` (`gQ`) is `≥ 0` (`NegType.quad_gauss_nonneg`). Here `I > 0` is the integral of
`NegType.gk 1` over `(0, ∞)`.

For distinct points, `Q(c) → ∑ w_u²` as `c → ∞` (`tendsto_gQ`): the diagonal terms are `w_u²` and the off-diagonal ones
decay like `e^{−c‖x_u − x_v‖²}` with `‖x_u − x_v‖ > 0`. If `w ≠ 0`, then `Q(s²) > 0` for all large `s`, so `−F` is a
nonnegative integrable function whose support contains a half-line. Hence `∫ F < 0` and `∑ w_u w_v ‖x_u − x_v‖ < 0`
(`quad_norm_neg`). This replaces the paper's Crofton-formula argument.
-/

namespace PtolCAT0
namespace Hilb

open Finset MeasureTheory Set Filter Topology

variable {V : Type*} [Fintype V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gaussian quadratic form `Q(c) = ∑ w_u w_v e^{−c‖x_u − x_v‖²}`. -/
noncomputable def gQ (x : V → E) (w : V → ℝ) (c : ℝ) : ℝ :=
  ∑ u, ∑ v, w u * w v * Real.exp (-(c * ‖x u - x v‖ ^ 2))

omit [InnerProductSpace ℝ E] in
/-- **For distinct points, `Q(c) → ∑ w_u²` as `c → ∞`.** -/
theorem tendsto_gQ [DecidableEq V] (x : V → E) (hx : Function.Injective x) (w : V → ℝ) :
    Tendsto (gQ x w) atTop (𝓝 (∑ u, w u ^ 2)) := by
  have hterm : ∀ u v, Tendsto (fun c => w u * w v * Real.exp (-(c * ‖x u - x v‖ ^ 2))) atTop
      (𝓝 (if u = v then w u * w v else 0)) := by
    intro u v
    by_cases h : u = v
    · subst h
      rw [show (if u = u then w u * w u else 0) = w u * w u by simp]
      have e : (fun c : ℝ => w u * w u * Real.exp (-(c * ‖x u - x u‖ ^ 2))) = fun _ => w u * w u := by
        funext c
        simp
      rw [e]
      exact tendsto_const_nhds
    · rw [show (if u = v then w u * w v else 0) = 0 by simp [h]]
      have hpos : 0 < ‖x u - x v‖ ^ 2 := by
        have : x u - x v ≠ 0 := sub_ne_zero.mpr (hx.ne h)
        positivity
      have h1 : Tendsto (fun c : ℝ => -(c * ‖x u - x v‖ ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hpos)
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (w u * w v)
      rw [mul_zero] at h2
      exact h2
  have hsum := tendsto_finsetSum (univ : Finset V) fun u _ =>
    tendsto_finsetSum (univ : Finset V) fun v _ => hterm u v
  have e : ∑ u, ∑ v, (if u = v then w u * w v else 0) = ∑ u, w u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Finset.sum_ite_eq, sq]
  rw [e] at hsum
  exact hsum

/-- **Strict negative type of the norm**: for distinct points `x_u` and weights `w ≠ 0` with `∑ w = 0`,
`∑ w_u w_v ‖x_u − x_v‖ < 0`. -/
theorem quad_norm_neg (x : V → E) (hx : Function.Injective x) (w : V → ℝ) (hw : ∑ v, w v = 0)
    (hne : ∃ v, w v ≠ 0) : ∑ u, ∑ v, w u * w v * ‖x u - x v‖ < 0 := by
  classical
  have hI := NegType.integral_gk_pos
  have key : ∀ u v, (∫ s in Ioi 0, NegType.gk 1 s) * ‖x u - x v‖ =
      ∫ s in Ioi 0, NegType.gk (‖x u - x v‖ ^ 2) s := by
    intro u v
    rcases (norm_nonneg (x u - x v)).eq_or_lt with h | h
    · rw [← h]
      simp [NegType.gk]
    · rw [NegType.gk_scale h, mul_comm]
  have hint : ∀ u v, IntegrableOn (NegType.gk (‖x u - x v‖ ^ 2)) (Ioi 0) :=
    fun u v => NegType.integrableOn_gk (sq_nonneg _)
  have hsum : (∫ s in Ioi 0, NegType.gk 1 s) * ∑ u, ∑ v, w u * w v * ‖x u - x v‖ =
      ∫ s in Ioi 0, ∑ u, ∑ v, w u * w v * NegType.gk (‖x u - x v‖ ^ 2) s := by
    rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => (hint u v).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun v _ => (hint u v).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_const_mul, ← key u v]
    ring
  have h0 : ∑ u, ∑ v, w u * w v = 0 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hw, zero_mul]
  -- the integrand is `−Q(s²)/s²`
  have hF : ∀ s : ℝ, ∑ u, ∑ v, w u * w v * NegType.gk (‖x u - x v‖ ^ 2) s = -(gQ x w (s ^ 2) / s ^ 2) := by
    intro s
    have e1 : ∀ u v, w u * w v * NegType.gk (‖x u - x v‖ ^ 2) s =
        w u * w v / s ^ 2 - w u * w v * Real.exp (-(s ^ 2 * ‖x u - x v‖ ^ 2)) / s ^ 2 := by
      intro u v
      unfold NegType.gk
      rw [mul_comm (‖x u - x v‖ ^ 2) (s ^ 2)]
      ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_div, h0, zero_div, zero_sub, gQ]
  have hFint : IntegrableOn (fun s => ∑ u, ∑ v, w u * w v * NegType.gk (‖x u - x v‖ ^ 2) s) (Ioi 0) :=
    integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => (hint u v).const_mul _
  -- `Q(c) > 0` for large `c`
  have hpos : 0 < ∑ u, w u ^ 2 := by
    obtain ⟨v, hv⟩ := hne
    exact lt_of_lt_of_le (by positivity : 0 < w v ^ 2)
      (Finset.single_le_sum (fun u _ => sq_nonneg (w u)) (Finset.mem_univ v))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp ((tendsto_gQ x hx w).eventually (eventually_gt_nhds hpos))
  have hG : 0 < ∫ s in Ioi 0, -(∑ u, ∑ v, w u * w v * NegType.gk (‖x u - x v‖ ^ 2) s) := by
    have hFint' : IntegrableOn (fun s => -(∑ u, ∑ v, w u * w v * NegType.gk (‖x u - x v‖ ^ 2) s)) (Ioi 0) :=
      Integrable.neg hFint
    rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hFint']
    · have hsub : Ioi (max 1 c₀) ⊆
          Function.support (fun s => -(∑ u, ∑ v, w u * w v * NegType.gk (‖x u - x v‖ ^ 2) s)) ∩ Ioi 0 := by
        intro s hs
        have hs1 : 1 < s := lt_of_le_of_lt (le_max_left _ _) hs
        have hsc : c₀ ≤ s ^ 2 := by
          have hcs : c₀ < s := lt_of_le_of_lt (le_max_right _ _) hs
          nlinarith
        refine ⟨?_, lt_trans one_pos hs1⟩
        rw [Function.mem_support, hF s, neg_neg]
        exact (div_pos (hc₀ _ hsc) (by positivity)).ne'
      calc (0 : ENNReal) < volume (Ioi (max 1 c₀)) := by
            rw [Real.volume_Ioi]
            exact ENNReal.zero_lt_top
        _ ≤ _ := measure_mono hsub
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ => ?_)
      show (0 : ℝ) ≤ -(∑ u, ∑ v, w u * w v * NegType.gk (‖x u - x v‖ ^ 2) s)
      rw [hF s, neg_neg]
      exact div_nonneg (NegType.quad_gauss_nonneg x w (sq_nonneg s)) (sq_nonneg s)
  have hneg : ∫ s in Ioi 0, ∑ u, ∑ v, w u * w v * NegType.gk (‖x u - x v‖ ^ 2) s < 0 := by
    rw [integral_neg] at hG
    linarith
  rw [← hsum] at hneg
  exact neg_of_mul_neg_right hneg hI.le

end Hilb

/-- **Lemma 4.1** (`lem:snt`), the Hilbert-space part: every real Hilbert space has strict negative type. -/
theorem lem_snt_hilb : stmt_lem_snt_hilb := by
  intro E _ _ _ S w hw hne
  classical
  obtain ⟨y, hyS, hy⟩ := hne
  have hw' : ∑ p : S, w p = 0 := by
    rw [Finset.sum_coe_sort S w]
    exact hw
  have h := Hilb.quad_norm_neg (V := S) (fun p => (p : E)) Subtype.coe_injective (fun p => w p) hw' ⟨⟨y, hyS⟩, hy⟩
  have e : ∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y = ∑ p : S, ∑ q : S, w p * w q * ‖(p : E) - q‖ := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [dist_eq_norm]
  rw [e]
  exact h

end PtolCAT0
