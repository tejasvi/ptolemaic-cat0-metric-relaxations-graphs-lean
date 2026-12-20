import PtolCAT0.CatPtol
import PtolCAT0.Capacity
import PtolCAT0.NegType
/-!
# Lemma 1.1, the CAT(0) entries: `κ_Hilb ≤ κ_{CAT,neg} ≤ κ ≤ κ_P` and `κ_{CAT,neg} ≤ κ_{P,neg}`

* `euclid_isCAT0`: `ℝⁿ` is a CAT(0) space (straight segments are geodesics; a metric midpoint `m` of `x, y`
  satisfies `x − m = m − y` by the parallelogram law, and then the CN inequality holds with equality);
  Euclidean distances are of negative type (`NegType.isNegType_dist`), so `κ_Hilb ≤ κ_{CAT,neg}`;
* `κ_{CAT,neg} ≤ κ` is monotonicity in the class (`Cap.kappaOf_mono`);
* CAT(0) spaces are Ptolemaic (`cat0_ptolemaic`), so `κ ≤ κ_P` and `κ_{CAT,neg} ≤ κ_{P,neg}`.
-/

namespace PtolCAT0

namespace HierCat

/-- **`ℝⁿ` is a CAT(0) space.** -/
theorem euclid_isCAT0 (n : ℕ) : IsCAT0 (EuclideanSpace ℝ (Fin n)) := by
  constructor
  · intro x y
    set D := dist x y with hD
    refine ⟨fun t => x + (t / D) • (y - x), by simp, ?_, fun s hs t ht => ?_⟩
    · show x + (D / D) • (y - x) = y
      by_cases h0 : D = 0
      · have hxy : x = y := dist_eq_zero.mp h0
        rw [h0, div_zero, zero_smul, add_zero, hxy]
      · rw [div_self h0, one_smul, add_sub_cancel]
    · show dist (x + (s / D) • (y - x)) (x + (t / D) • (y - x)) = |s - t|
      by_cases h0 : D = 0
      · have hs0 : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
        have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
        simp [hs0, ht0]
      · have hDpos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        have hyx : ‖y - x‖ = D := by rw [hD, dist_comm, dist_eq_norm]
        have e : x + (s / D) • (y - x) - (x + (t / D) • (y - x)) = (s / D - t / D) • (y - x) := by
          rw [sub_smul]
          abel
        rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, hyx, ← sub_div, abs_div, abs_of_pos hDpos,
          div_mul_cancel₀ _ h0]
  · intro x y m z hxm hmy
    rw [dist_eq_norm x m] at hxm
    rw [dist_eq_norm m y] at hmy
    set u := x - m with hu
    set v := m - y with hv
    have huv : u + v = x - y := by rw [hu, hv]; abel
    have hxy : ‖u + v‖ = dist x y := by rw [huv, dist_eq_norm]
    have heq : u = v := by
      have h1 := norm_add_sq_real u v
      have h2 := norm_sub_sq_real u v
      have h3 : ‖u - v‖ ^ 2 = 0 := by
        have h5 : ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 - ‖u + v‖ ^ 2 := by rw [h1, h2]; ring
        rw [h5, hxm, hmy, hxy]
        ring
      have h4 : ‖u - v‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp h3
      exact sub_eq_zero.mp (norm_eq_zero.mp h4)
    have hzx : z - x = (z - m) - u := by rw [hu]; abel
    have hzy : z - y = (z - m) + v := by rw [hv]; abel
    rw [← hxy, dist_eq_norm, dist_eq_norm, dist_eq_norm, hzx, hzy, ← heq]
    have k1 := norm_sub_sq_real (z - m) u
    have k2 := norm_add_sq_real (z - m) u
    have k3 := norm_add_sq_real u u
    have k4 : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    nlinarith [k1, k2, k3, k4]

end HierCat

open HierCat

/-- CAT(0)-induced pseudometrics are Ptolemaic. -/
theorem isPtolemaic_of_cat0Induced {V : Type*} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (h : IsCAT0Induced d) : IsPtolemaic d := by
  obtain ⟨Y, _, hY, f, hf⟩ := h
  intro a b c e
  rw [hf a b, hf c e, hf a c, hf b e, hf a e, hf b c]
  exact cat0_ptolemaic Y hY (f a) (f b) (f c) (f e)

/-- **Lemma 1.1** (`lem:hierarchy`), the CAT(0) entries. -/
theorem lem_hierarchy_cat : stmt_lem_hierarchy_cat := by
  intro V _ _ G _
  refine ⟨?_, Cap.kappaOf_mono G fun _ _ h => h.1,
    Cap.kappaOf_mono G fun _ _ h => isPtolemaic_of_cat0Induced h,
    Cap.kappaOf_mono G fun _ _ h => ⟨isPtolemaic_of_cat0Induced h.1, h.2⟩⟩
  refine Cap.kappaOf_mono G fun d _ hM => ?_
  obtain ⟨n, f, hf⟩ := hM
  refine ⟨⟨EuclideanSpace ℝ (Fin n), inferInstance, euclid_isCAT0 n, f, hf⟩, ?_⟩
  have hd : d = fun u v => dist (f u) (f v) := funext fun u => funext fun v => hf u v
  subst hd
  exact NegType.isNegType_dist f

end PtolCAT0
