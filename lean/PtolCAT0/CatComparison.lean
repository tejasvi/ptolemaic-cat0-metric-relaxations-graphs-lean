import PtolCAT0.Spec2
/-!
# The CAT(0) comparison inequality along a geodesic, from the CN inequality

Let `c : [0, D] → Y` be a geodesic (`d(c s, c t) = |s − t|`) in a metric space satisfying the CN
inequality at midpoints, and `z ∈ Y`. Then for `t ∈ [0, 1]`
`d(z, c(tD))² ≤ (1 − t) d(z, c 0)² + t d(z, c D)² − t(1 − t) D²` (`cat0_comparison`).

The CN inequality for the subsegment `[c s₁, c s₂]` says that `φ(s) = d(z, c s)² − s²` is midpoint convex
on `[0, D]` (`phi_midpoint`); by induction `φ(kD/2ⁿ)` lies below the chord of `φ` (`phi_dyadic`), and
since `φ` is continuous (`c` is `1`-Lipschitz) the chord bound holds at every `tD`.
-/

namespace PtolCAT0

open Set Filter Topology

namespace CatPtol

variable {Y : Type*} [MetricSpace Y]

/-- `φ(s) = d(z, c s)² − s²`. -/
noncomputable def phi (c : ℝ → Y) (z : Y) (s : ℝ) : ℝ := dist z (c s) ^ 2 - s ^ 2

/-- Midpoint convexity of `φ` on `[0, D]` (the CN inequality for the subsegment `[c s₁, c s₂]`). -/
theorem phi_midpoint (hCN : CNInequality Y) {D : ℝ} {c : ℝ → Y}
    (hiso : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, dist (c s) (c t) = |s - t|) (z : Y) {s₁ s₂ : ℝ}
    (h₁ : s₁ ∈ Icc 0 D) (h₂ : s₂ ∈ Icc 0 D) :
    phi c z ((s₁ + s₂) / 2) ≤ (phi c z s₁ + phi c z s₂) / 2 := by
  have hm : (s₁ + s₂) / 2 ∈ Icc 0 D := ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  have d12 := hiso s₁ h₁ s₂ h₂
  have d1m := hiso s₁ h₁ _ hm
  have dm2 := hiso _ hm s₂ h₂
  have e1 : s₁ - (s₁ + s₂) / 2 = (s₁ - s₂) / 2 := by ring
  have e2 : (s₁ + s₂) / 2 - s₂ = (s₁ - s₂) / 2 := by ring
  have hcn := hCN (c s₁) (c s₂) (c ((s₁ + s₂) / 2)) z
    (by rw [d1m, d12, e1, abs_div, abs_two]) (by rw [dm2, d12, e2, abs_div, abs_two])
  rw [d12, sq_abs] at hcn
  unfold phi
  nlinarith [hcn]

/-- The chord bound for `φ` at the dyadic points `kD/2ⁿ`. -/
theorem phi_dyadic (hCN : CNInequality Y) {D : ℝ} (hD : 0 ≤ D) {c : ℝ → Y}
    (hiso : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, dist (c s) (c t) = |s - t|) (z : Y) :
    ∀ n k : ℕ, k ≤ 2 ^ n →
      phi c z ((k : ℝ) / 2 ^ n * D) ≤ (1 - (k : ℝ) / 2 ^ n) * phi c z 0 + (k : ℝ) / 2 ^ n * phi c z D := by
  intro n
  induction n with
  | zero =>
    intro k hk
    interval_cases k <;> simp
  | succ n ih =>
    intro k hk
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    have hmem : ∀ j : ℕ, j ≤ 2 ^ n → (j : ℝ) / 2 ^ n * D ∈ Icc 0 D := by
      intro j hj
      have hj' : (j : ℝ) / 2 ^ n ≤ 1 := by
        rw [div_le_one hpow]
        exact_mod_cast hj
      exact ⟨by positivity, by nlinarith [hj']⟩
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj : j ≤ 2 ^ n := by rw [pow_succ] at hk; omega
      have e : ((j + j : ℕ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
        push_cast
        rw [pow_succ]
        field_simp
        ring
      rw [e]
      exact ih j hj
    · have hj : j + 1 ≤ 2 ^ n := by rw [pow_succ] at hk; omega
      have hj0 : j ≤ 2 ^ n := by omega
      have e : ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1) = ((j : ℝ) / 2 ^ n + ((j + 1 : ℕ) : ℝ) / 2 ^ n) / 2 := by
        push_cast
        rw [pow_succ]
        field_simp
        ring
      have hmid := phi_midpoint hCN hiso z (hmem j hj0) (hmem (j + 1) hj)
      have h1 := ih j hj0
      have h2 := ih (j + 1) hj
      have e' : ((j : ℝ) / 2 ^ n + ((j + 1 : ℕ) : ℝ) / 2 ^ n) / 2 * D =
          ((j : ℝ) / 2 ^ n * D + ((j + 1 : ℕ) : ℝ) / 2 ^ n * D) / 2 := by ring
      rw [e, e']
      nlinarith [hmid, h1, h2]

/-- **The CAT(0) comparison inequality** along a geodesic, from the CN inequality. -/
theorem cat0_comparison (hCN : CNInequality Y) {D : ℝ} (hD : 0 ≤ D) {c : ℝ → Y}
    (hiso : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, dist (c s) (c t) = |s - t|) (z : Y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    dist z (c (t * D)) ^ 2 ≤ (1 - t) * dist z (c 0) ^ 2 + t * dist z (c D) ^ 2 - t * (1 - t) * D ^ 2 := by
  let G : ℝ → ℝ := fun u => phi c z (u * D) - ((1 - u) * phi c z 0 + u * phi c z D)
  -- continuity of `G` on `[0, 1]`
  have hlip : LipschitzOnWith 1 c (Icc 0 D) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs u hu => ?_
    rw [hiso s hs u hu, Real.dist_eq, NNReal.coe_one, one_mul]
  have hmaps : MapsTo (fun u : ℝ => u * D) (Icc 0 1) (Icc 0 D) := fun u hu =>
    ⟨mul_nonneg hu.1 hD, by nlinarith [hu.2, hu.1]⟩
  have hcu : ContinuousOn (fun u : ℝ => c (u * D)) (Icc 0 1) :=
    hlip.continuousOn.comp (continuous_id.mul continuous_const).continuousOn hmaps
  have hG : ContinuousOn G (Icc 0 1) := by
    have h1 : ContinuousOn (fun u : ℝ => dist z (c (u * D))) (Icc 0 1) :=
      (continuous_const.dist continuous_id).comp_continuousOn hcu
    exact ((h1.pow 2).sub ((continuous_id.mul continuous_const).pow 2).continuousOn).sub
      (by fun_prop)
  -- dyadic approximations
  let tn : ℕ → ℝ := fun n => (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n
  have htn_mem : ∀ n, tn n ∈ Icc 0 1 := by
    intro n
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hpow]
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have htn_le : ∀ n, tn n ≤ t := by
    intro n
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_le_iff₀ hpow]
    exact Nat.floor_le (by positivity)
  have htn_ge : ∀ n, t - (1 / 2 : ℝ) ^ n ≤ tn n := by
    intro n
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    have h := Nat.lt_floor_add_one (t * 2 ^ n)
    rw [one_div_pow, le_div_iff₀ hpow, sub_mul, one_div, inv_mul_cancel₀ hpow.ne']
    linarith
  have htend : Tendsto tn atTop (𝓝 t) := by
    have hl : Tendsto (fun n : ℕ => t - (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_sub t
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds htn_ge htn_le
  have hdy : ∀ n, G (tn n) ≤ 0 := by
    intro n
    have hk : ⌊t * 2 ^ n⌋₊ ≤ 2 ^ n := by
      have h1 : t * 2 ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
        push_cast
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
      have h2 := Nat.floor_le_floor h1
      rwa [Nat.floor_natCast] at h2
    have h := phi_dyadic hCN hD hiso z n _ hk
    simp only [G, tn]
    linarith
  have hlim : Tendsto (fun n => G (tn n)) atTop (𝓝 (G t)) :=
    (hG t ⟨ht0, ht1⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall htn_mem⟩)
  have hGt : G t ≤ 0 := le_of_tendsto hlim (Eventually.of_forall hdy)
  simp only [G, phi] at hGt
  nlinarith [hGt]

end CatPtol

end PtolCAT0
