import PtolCAT0.CatComparison
/-!
# CAT(0) spaces are Ptolemaic

For `x, z, y, w` in a CAT(0) space, put `f = d(x,z)`, `e = d(y,w)` (the diagonals) and `p = d(x,y)`,
`q = d(z,y)`, `r = d(z,w)`, `s = d(x,w)`; Ptolemy's inequality is `f e ≤ p r + q s`. Let `m_t` be the
point of a geodesic `[y, w]` at distance `te`. By the comparison inequality (`cat0_comparison`),
`d(x, m_t)² ≤ A(t) = (1 − t) p² + t s² − t(1 − t) e²` and `d(z, m_t)² ≤ B(t)`, so `f ≤ √A(t) + √B(t)` for
every `t ∈ [0, 1]`. The remaining argument (`planar_ptolemy`) concerns these six real numbers. Place the
comparison triangles of `(x, y, w)` and `(z, y, w)` in `ℂ` on opposite sides of `ȳ = 0`, `w̄ = e`:
`x̄ = a₁ − i h₁`, `z̄ = a₂ + i h₂`; then `A(t) = |x̄ − te|²`, `B(t) = |z̄ − te|²`.
* If the angle of the comparison quadrilateral at `ȳ` is at least `π` (`q(p² − s² + e²) + p(q² − r² + e²) ≤ 0`),
  then `(p + q) e ≤ p r + q s` (`reflex_bound`) and `f ≤ p + q`; symmetrically at `w̄`.
* Otherwise the segment `[x̄, z̄]` meets `[0, e]` at some `τ` (`cross_lemma`), so `f ≤ |x̄ − z̄|`, and
  Ptolemy's inequality in `ℂ`, from `(x̄ − z̄)(0 − e) = x̄ (z̄ − e) + (x̄ − e)(0 − z̄)`, gives
  `|x̄ − z̄| e ≤ p r + s q`.
-/

namespace PtolCAT0

namespace CatPtol

/-- `(α + β) e ≤ α γ + β δ` when the comparison quadrilateral has an angle `≥ π` at the vertex between
the sides `α` and `β`. -/
theorem reflex_bound {α β γ δ e : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hgd : |γ - δ| ≤ α + β) (h : (α + β) * e ^ 2 ≤ β * δ ^ 2 + α * γ ^ 2 - α * β * (α + β)) :
    (α + β) * e ≤ α * γ + β * δ := by
  have hab : 0 ≤ α + β := add_nonneg hα hβ
  have h2 : (γ - δ) ^ 2 ≤ (α + β) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hgd 2
  have h3 : (α + β) ^ 2 * e ^ 2 ≤ (α + β) * (β * δ ^ 2 + α * γ ^ 2 - α * β * (α + β)) := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hab
  have h4 : 0 ≤ α * β * ((α + β) ^ 2 - (γ - δ) ^ 2) := mul_nonneg (mul_nonneg hα hβ) (by linarith)
  have h1 : ((α + β) * e) ^ 2 ≤ (α * γ + β * δ) ^ 2 := by nlinarith [h3, h4]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp h1

/-- If `p² = a₁² + h₁²`, `q² = a₂² + h₂²` (`h₁, h₂ ≥ 0`) and `q a₁ + p a₂ > 0` (the two angles at the
origin sum to less than `π`), then `a₁ h₂ + a₂ h₁ ≥ 0`. -/
theorem cross_lemma {a₁ a₂ h₁ h₂ p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hpa : p ^ 2 = a₁ ^ 2 + h₁ ^ 2) (hqa : q ^ 2 = a₂ ^ 2 + h₂ ^ 2) (hpos : 0 < q * a₁ + p * a₂) :
    0 ≤ a₁ * h₂ + a₂ * h₁ := by
  by_contra hneg
  push Not at hneg
  have e1 : (q * a₁) ^ 2 = a₁ ^ 2 * a₂ ^ 2 + (h₂ * a₁) ^ 2 := by rw [mul_pow, hqa]; ring
  have e2 : (p * a₂) ^ 2 = a₁ ^ 2 * a₂ ^ 2 + (h₁ * a₂) ^ 2 := by rw [mul_pow, hpa]; ring
  rcases lt_or_ge a₁ 0 with ha₁ | ha₁
  · have hqa₁ : 0 ≤ -(q * a₁) := by nlinarith
    have hlt : -(q * a₁) < p * a₂ := by linarith
    have ha₂ : 0 < a₂ := pos_of_mul_pos_right (by linarith) hp
    have hsq : (q * a₁) ^ 2 < (p * a₂) ^ 2 := by
      have := pow_lt_pow_left₀ hlt hqa₁ two_ne_zero
      rwa [neg_sq] at this
    have key : (h₂ * a₁) ^ 2 < (h₁ * a₂) ^ 2 := by linarith
    have habs := sq_lt_sq.mp key
    rw [abs_of_nonneg (mul_nonneg hh₁ ha₂.le)] at habs
    have := neg_abs_le (h₂ * a₁)
    linarith
  · rcases lt_or_ge a₂ 0 with ha₂ | ha₂
    · have hpa₂ : 0 ≤ -(p * a₂) := by nlinarith
      have hlt : -(p * a₂) < q * a₁ := by linarith
      have ha₁' : 0 < a₁ := pos_of_mul_pos_right (by linarith) hq
      have hsq : (p * a₂) ^ 2 < (q * a₁) ^ 2 := by
        have := pow_lt_pow_left₀ hlt hpa₂ two_ne_zero
        rwa [neg_sq] at this
      have key : (h₁ * a₂) ^ 2 < (h₂ * a₁) ^ 2 := by linarith
      have habs := sq_lt_sq.mp key
      rw [abs_of_nonneg (mul_nonneg hh₂ ha₁'.le)] at habs
      have := neg_abs_le (h₁ * a₂)
      linarith
    · nlinarith [mul_nonneg ha₁ hh₂, mul_nonneg ha₂ hh₁]

/-- The degenerate case `h₁ = h₂ = 0` of `cross_lemma`: `a₁ ≥ 0`. -/
theorem degen_nonneg {a₁ a₂ p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpa : p ^ 2 = a₁ ^ 2)
    (hqa : q ^ 2 = a₂ ^ 2) (hpos : 0 < q * a₁ + p * a₂) : 0 ≤ a₁ := by
  by_contra hneg
  push Not at hneg
  have hp1 : p = -a₁ := by
    have h : (p + a₁) * (p - a₁) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h with h' | h'
    · linarith
    · linarith
  have hq1 : a₂ ≤ q := by nlinarith
  rw [hp1] at hpos
  nlinarith [mul_nonneg (neg_nonneg.mpr hneg.le) (sub_nonneg.mpr hq1)]

/-- `‖w‖² = (Re w)² + (Im w)²`. -/
theorem norm_sq_complex (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Coordinates of a comparison triangle: for `p, s, e` satisfying the triangle inequalities (`e > 0`),
`p² = a² + h²` and `s² = (e − a)² + h²` for some `a` and `h ≥ 0`. -/
theorem tri_coords {p s e : ℝ} (he : 0 < e) (t1 : p ≤ s + e) (t2 : s ≤ p + e) (t3 : e ≤ p + s) :
    ∃ a h : ℝ, 0 ≤ h ∧ p ^ 2 = a ^ 2 + h ^ 2 ∧ s ^ 2 = (e - a) ^ 2 + h ^ 2 := by
  set a := (p ^ 2 - s ^ 2 + e ^ 2) / (2 * e) with ha
  have hk : 0 ≤ p ^ 2 - a ^ 2 := by
    have e1 : p ^ 2 - a ^ 2 = (s ^ 2 - (p - e) ^ 2) * ((p + e) ^ 2 - s ^ 2) / (4 * e ^ 2) := by
      rw [ha]
      field_simp
      ring
    rw [e1]
    refine div_nonneg (mul_nonneg ?_ ?_) (by positivity)
    · nlinarith [mul_nonneg (show 0 ≤ s - p + e by linarith) (show 0 ≤ s + p - e by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ p + e - s by linarith) (show 0 ≤ p + e + s by linarith)]
  refine ⟨a, Real.sqrt (p ^ 2 - a ^ 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sq_sqrt hk]
    ring
  · rw [Real.sq_sqrt hk, ha]
    field_simp
    ring

/-- Stewart's relation for the comparison point at distance `τ` from `ȳ` on `[ȳ, w̄]`. -/
theorem stewart {p s e a h τ : ℝ} (he : e ≠ 0) (hpa : p ^ 2 = a ^ 2 + h ^ 2)
    (hsa : s ^ 2 = (e - a) ^ 2 + h ^ 2) :
    (1 - τ / e) * p ^ 2 + τ / e * s ^ 2 - τ / e * (1 - τ / e) * e ^ 2 = (a - τ) ^ 2 + h ^ 2 := by
  rw [hpa, hsa]
  field_simp
  ring

/-- `‖(a − i h) − τ‖² = (a − τ)² + h²` and `‖(a + i h) − τ‖² = (a − τ)² + h²`. -/
theorem norm_mk_sub_sq (a b τ : ℝ) : ‖(⟨a, b⟩ : ℂ) - τ‖ ^ 2 = (a - τ) ^ 2 + b ^ 2 := by
  rw [norm_sq_complex]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]

/-- **Ptolemy's inequality in `ℂ`** for `x̄, 0, z̄, e`. -/
theorem complex_ptolemy (X Z : ℂ) {e : ℝ} (he : 0 ≤ e) :
    ‖X - Z‖ * e ≤ ‖X‖ * ‖Z - e‖ + ‖X - e‖ * ‖Z‖ := by
  have hid : (X - Z) * (0 - (e : ℂ)) = (X - 0) * (Z - e) + (X - e) * (0 - Z) := by ring
  calc ‖X - Z‖ * e = ‖(X - Z) * (0 - (e : ℂ))‖ := by
        rw [norm_mul, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg he]
    _ = ‖(X - 0) * (Z - e) + (X - e) * (0 - Z)‖ := by rw [hid]
    _ ≤ ‖(X - 0) * (Z - e)‖ + ‖(X - e) * (0 - Z)‖ := norm_add_le _ _
    _ = ‖X‖ * ‖Z - e‖ + ‖X - e‖ * ‖Z‖ := by rw [norm_mul, norm_mul, sub_zero, zero_sub, norm_neg]

/-- **The segment `[x̄, z̄]` meets `[0, e]`** when neither angle of the comparison quadrilateral at `0`
and at `e` reaches `π`. -/
theorem crossing_point {a₁ a₂ h₁ h₂ p q r s e : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hpa : p ^ 2 = a₁ ^ 2 + h₁ ^ 2) (hqa : q ^ 2 = a₂ ^ 2 + h₂ ^ 2)
    (hsa : s ^ 2 = (e - a₁) ^ 2 + h₁ ^ 2) (hra : r ^ 2 = (e - a₂) ^ 2 + h₂ ^ 2)
    (hRy : 0 < q * a₁ + p * a₂) (hRw : 0 < r * (e - a₁) + s * (e - a₂)) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ e ∧
      ‖(⟨a₁, -h₁⟩ : ℂ) - τ‖ + ‖(⟨a₂, h₂⟩ : ℂ) - τ‖ = ‖(⟨a₁, -h₁⟩ : ℂ) - ⟨a₂, h₂⟩‖ := by
  set X : ℂ := ⟨a₁, -h₁⟩ with hXdef
  set Z : ℂ := ⟨a₂, h₂⟩ with hZdef
  by_cases hh : h₁ + h₂ = 0
  · have h10 : h₁ = 0 := by linarith
    have h20 : h₂ = 0 := by linarith
    refine ⟨a₁, ?_, ?_, ?_⟩
    · exact degen_nonneg hp hq (by rw [hpa, h10]; ring) (by rw [hqa, h20]; ring) hRy
    · have := degen_nonneg hs hr (by rw [hsa, h10]; ring) (by rw [hra, h20]; ring) hRw
      linarith
    · have hX : X = (a₁ : ℂ) := Complex.ext rfl (by simp [hXdef, h10])
      rw [hX, sub_self, norm_zero, zero_add, norm_sub_rev]
  · have hpos : 0 < h₁ + h₂ := lt_of_le_of_ne (add_nonneg hh₁ hh₂) (Ne.symm hh)
    have hne : h₁ + h₂ ≠ 0 := hpos.ne'
    set l := h₁ / (h₁ + h₂) with hl
    have hl0 : 0 ≤ l := div_nonneg hh₁ hpos.le
    have hl1 : 0 ≤ 1 - l := by
      rw [hl, one_sub_div hne, add_sub_cancel_left]
      exact div_nonneg hh₂ hpos.le
    refine ⟨a₁ + l * (a₂ - a₁), ?_, ?_, ?_⟩
    · have e1 : a₁ + l * (a₂ - a₁) = (a₁ * h₂ + a₂ * h₁) / (h₁ + h₂) := by
        rw [hl]
        field_simp
        ring
      rw [e1]
      exact div_nonneg (cross_lemma hp hq hh₁ hh₂ hpa hqa hRy) hpos.le
    · have e1 : e - (a₁ + l * (a₂ - a₁)) = ((e - a₁) * h₂ + (e - a₂) * h₁) / (h₁ + h₂) := by
        rw [hl]
        field_simp
        ring
      have := div_nonneg (cross_lemma hs hr hh₁ hh₂ hsa hra hRw) hpos.le
      rw [← e1] at this
      linarith
    · have hP : ((a₁ + l * (a₂ - a₁) : ℝ) : ℂ) = X + (l : ℂ) * (Z - X) := by
        apply Complex.ext
        · simp only [hXdef, hZdef, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
            Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
        · simp only [hXdef, hZdef, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.sub_im, Complex.sub_re, zero_mul, add_zero]
          rw [hl]
          field_simp
          ring
      have e1 : X - (X + (l : ℂ) * (Z - X)) = (l : ℂ) * (Z - X) * (-1) := by ring
      have e2 : Z - (X + (l : ℂ) * (Z - X)) = ((1 - l : ℝ) : ℂ) * (Z - X) := by push_cast; ring
      rw [hP, e1, e2, norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hl0, Real.norm_of_nonneg hl1, norm_sub_rev Z X]
      ring

/-- **The planar part of Ptolemy's inequality**: six nonnegative numbers satisfying the triangle
inequalities and `f ≤ √A(t) + √B(t)` for `t ∈ [0, 1]` satisfy `f e ≤ p r + q s`. -/
theorem planar_ptolemy {p q r s e f : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (he : 0 < e)
    (t1 : p ≤ s + e) (t2 : s ≤ p + e) (t3 : e ≤ p + s) (t4 : q ≤ r + e) (t5 : r ≤ q + e) (t6 : e ≤ q + r)
    (hfpq : f ≤ p + q) (hfrs : f ≤ r + s) (hrs : |r - s| ≤ p + q) (hpq : |p - q| ≤ r + s)
    (hf : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f ≤ Real.sqrt ((1 - t) * p ^ 2 + t * s ^ 2 - t * (1 - t) * e ^ 2) +
      Real.sqrt ((1 - t) * q ^ 2 + t * r ^ 2 - t * (1 - t) * e ^ 2)) :
    f * e ≤ p * r + q * s := by
  by_cases hRy : q * (p ^ 2 - s ^ 2 + e ^ 2) + p * (q ^ 2 - r ^ 2 + e ^ 2) ≤ 0
  · have hb := reflex_bound hp hq hr hs he.le hrs (by linarith [hRy])
    linarith [mul_le_mul_of_nonneg_right hfpq he.le]
  by_cases hRw : r * (s ^ 2 - p ^ 2 + e ^ 2) + s * (r ^ 2 - q ^ 2 + e ^ 2) ≤ 0
  · have hb := reflex_bound hr hs hp hq he.le hpq (by linarith [hRw])
    linarith [mul_le_mul_of_nonneg_right hfrs he.le]
  push Not at hRy hRw
  obtain ⟨a₁, h₁, hh₁, hpa, hsa⟩ := tri_coords he t1 t2 t3
  obtain ⟨a₂, h₂, hh₂, hqa, hra⟩ := tri_coords he t4 t5 t6
  have h2e1 : 2 * e * a₁ = p ^ 2 - s ^ 2 + e ^ 2 := by
    rw [show (e - a₁) ^ 2 = e ^ 2 - 2 * e * a₁ + a₁ ^ 2 by ring] at hsa
    linarith
  have h2e2 : 2 * e * a₂ = q ^ 2 - r ^ 2 + e ^ 2 := by
    rw [show (e - a₂) ^ 2 = e ^ 2 - 2 * e * a₂ + a₂ ^ 2 by ring] at hra
    linarith
  have hRy' : 0 < q * a₁ + p * a₂ := by
    have h : q * (p ^ 2 - s ^ 2 + e ^ 2) + p * (q ^ 2 - r ^ 2 + e ^ 2) = 2 * e * (q * a₁ + p * a₂) := by
      rw [← h2e1, ← h2e2]
      ring
    rw [h] at hRy
    exact pos_of_mul_pos_right hRy (by linarith)
  have hRw' : 0 < r * (e - a₁) + s * (e - a₂) := by
    have h : r * (s ^ 2 - p ^ 2 + e ^ 2) + s * (r ^ 2 - q ^ 2 + e ^ 2) =
        2 * e * (r * (e - a₁) + s * (e - a₂)) := by
      have k1 : s ^ 2 - p ^ 2 + e ^ 2 = 2 * e * (e - a₁) := by linarith
      have k2 : r ^ 2 - q ^ 2 + e ^ 2 = 2 * e * (e - a₂) := by linarith
      rw [k1, k2]
      ring
    rw [h] at hRw
    exact pos_of_mul_pos_right hRw (by linarith)
  obtain ⟨τ, hτ0, hτe, hτ⟩ := crossing_point hp hq hr hs hh₁ hh₂ hpa hqa hsa hra hRy' hRw'
  have hfτ := hf (τ / e) (div_nonneg hτ0 he.le) ((div_le_one he).mpr hτe)
  have nA : (a₁ - τ) ^ 2 + h₁ ^ 2 = ‖(⟨a₁, -h₁⟩ : ℂ) - τ‖ ^ 2 := by rw [norm_mk_sub_sq, neg_sq]
  have nB : (a₂ - τ) ^ 2 + h₂ ^ 2 = ‖(⟨a₂, h₂⟩ : ℂ) - τ‖ ^ 2 := (norm_mk_sub_sq _ _ _).symm
  rw [stewart he.ne' hpa hsa, stewart he.ne' hqa hra, nA, nB, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), hτ] at hfτ
  have nX : ‖(⟨a₁, -h₁⟩ : ℂ)‖ = p := by
    have h := norm_mk_sub_sq a₁ (-h₁) 0
    simp only [Complex.ofReal_zero, sub_zero, neg_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hp).mp (by rw [h, hpa])
  have nZ : ‖(⟨a₂, h₂⟩ : ℂ)‖ = q := by
    have h := norm_mk_sub_sq a₂ h₂ 0
    simp only [Complex.ofReal_zero, sub_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hq).mp (by rw [h, hqa])
  have nXe : ‖(⟨a₁, -h₁⟩ : ℂ) - e‖ = s := by
    have h := norm_mk_sub_sq a₁ (-h₁) e
    rw [neg_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hs).mp (by rw [h, hsa]; ring)
  have nZe : ‖(⟨a₂, h₂⟩ : ℂ) - e‖ = r := by
    have h := norm_mk_sub_sq a₂ h₂ e
    exact (sq_eq_sq₀ (norm_nonneg _) hr).mp (by rw [h, hra]; ring)
  have hpt := complex_ptolemy (⟨a₁, -h₁⟩ : ℂ) (⟨a₂, h₂⟩ : ℂ) he.le
  rw [nX, nZ, nXe, nZe] at hpt
  linarith [mul_le_mul_of_nonneg_right hfτ he.le]

end CatPtol

open CatPtol

/-- **CAT(0) spaces are Ptolemaic** ([FLS07]). -/
theorem cat0_ptolemaic : stmt_cat0_ptolemaic := by
  intro Y _ hY a b c e
  show dist a b * dist c e ≤ dist a c * dist b e + dist a e * dist b c
  rcases eq_or_lt_of_le (dist_nonneg : (0 : ℝ) ≤ dist c e) with hE | hE
  · rw [← hE, mul_zero]
    positivity
  obtain ⟨γ, hγ0, hγE, hγ⟩ := hY.1 c e
  have hf : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → dist a b ≤
      Real.sqrt ((1 - t) * dist a c ^ 2 + t * dist a e ^ 2 - t * (1 - t) * dist c e ^ 2) +
      Real.sqrt ((1 - t) * dist b c ^ 2 + t * dist b e ^ 2 - t * (1 - t) * dist c e ^ 2) := by
    intro t ht0 ht1
    have h1 := cat0_comparison hY.2 dist_nonneg hγ a ht0 ht1
    have h2 := cat0_comparison hY.2 dist_nonneg hγ b ht0 ht1
    rw [hγ0, hγE] at h1 h2
    have k1 := (le_abs_self _).trans (Real.abs_le_sqrt h1)
    have k2 := (le_abs_self _).trans (Real.abs_le_sqrt h2)
    calc dist a b ≤ dist a (γ (t * dist c e)) + dist (γ (t * dist c e)) b := dist_triangle _ _ _
      _ = dist a (γ (t * dist c e)) + dist b (γ (t * dist c e)) := by rw [dist_comm (γ _) b]
      _ ≤ _ := add_le_add k1 k2
  have hab := abs_dist_sub_le b a e
  have hab' := abs_dist_sub_le a b c
  have h := planar_ptolemy (p := dist a c) (q := dist b c) (r := dist b e) (s := dist a e)
    (e := dist c e) (f := dist a b) dist_nonneg dist_nonneg dist_nonneg dist_nonneg hE
    (by linarith [dist_triangle a e c, dist_comm e c]) (dist_triangle a c e)
    (by linarith [dist_triangle c a e, dist_comm c a]) (by linarith [dist_triangle b e c, dist_comm e c])
    (dist_triangle b c e) (by linarith [dist_triangle c b e, dist_comm c b])
    (by linarith [dist_triangle a c b, dist_comm c b]) (by linarith [dist_triangle a e b, dist_comm e b])
    (by linarith [dist_triangle a c b, dist_comm c b, dist_comm b a])
    (by linarith [dist_triangle a e b, dist_comm e b]) hf
  linarith [mul_comm (dist a e) (dist b c)]

end PtolCAT0
