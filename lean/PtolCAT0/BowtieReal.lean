import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# The real-number part of Theorem 5.1

Inputs, for `δ = δ₁ + δ₂` with `sᵢ = √δᵢ`: `S_AA ≥ 2 − δ₁ − s₁` and (if `δ₁ ≤ 1/4`) `S_AA ≤ 2 − δ₁ + s₁`,
likewise for `S_BB`; the testing bound `S_AB − S_AA − S_BB ≤ 2δ`; Theorem 3.1(3), `2√(S_AA S_BB) ≤ S_AB −
(3 − 2√2) P_min`; `P_min ≤ 3`. Writing `a = √S_AA`, `b = √S_BB`, Theorem 3.1(3) gives
`(3 − 2√2) P_min ≤ (S_AB − S_AA − S_BB) + (a − b)²` (`key_ineq`), and `(a − b)² (a + b)² = (S_AA − S_BB)²`
with `|S_AA − S_BB| ≤ s₁ + s₂ + δ`.
* `part1_core`: `P_min ≤ (11/4)(3 + 2√2) δ` (for `δ ≤ 1/4`, `(a + b)² ≥ 5` and `(s₁ + s₂ + δ)² ≤ (367/100) δ`;
  for `δ > 1/4`, `P_min ≤ 3 < 12 δ`).
* `part2_core` (`δ ≤ 1/44`): first `P_min ≤ C₀ δ`, `C₀ = (204/35)(2 + (47/30)²/(4 s_min)) < 13.62` with
  `s_min = 2 − 1/44 − 16/105`; then `S_AB ≥ 15/4` and eq. (sixpt-conv) with `L = (S_AB + 2δ)/2` give the
  bootstrap step `P_min ≤ C δ ⟹ P_min ≤ 652/(163 − 4C) δ` (`boot_step`), applied four times:
  `13.62 → 6.01 → 4.70 → 4.525 → 9/2`.
-/

namespace PtolCAT0

namespace BowtieReal

theorem sqrt_two_facts : Real.sqrt 2 ^ 2 = 2 ∧ 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 99 / 70 ∧
    (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨h2, by nlinarith, by nlinarith, ?_⟩
  have e : (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 9 - 4 * Real.sqrt 2 ^ 2 := by ring
  rw [e, h2]
  norm_num

/-- `(3 − 2√2) P ≤ X` with `X ≥ 0` gives `P ≤ (3 + 2√2) X`. -/
theorem le_of_c6 {P X : ℝ} (h : (3 - 2 * Real.sqrt 2) * P ≤ X) : P ≤ (3 + 2 * Real.sqrt 2) * X := by
  obtain ⟨-, h1, -, hinv⟩ := sqrt_two_facts
  have hpos : 0 ≤ 3 + 2 * Real.sqrt 2 := by linarith
  have h' := mul_le_mul_of_nonneg_left h hpos
  calc P = ((3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2)) * P := by rw [hinv, one_mul]
    _ = (3 + 2 * Real.sqrt 2) * ((3 - 2 * Real.sqrt 2) * P) := by ring
    _ ≤ (3 + 2 * Real.sqrt 2) * X := h'

/-- Theorem 3.1(3) in the form `(3 − 2√2) P ≤ (S − A − B) + (√A − √B)²`. -/
theorem key_ineq {A B S P : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hglob : 2 * Real.sqrt (A * B) ≤ S - (3 - 2 * Real.sqrt 2) * P) :
    (3 - 2 * Real.sqrt 2) * P ≤ (S - A - B) + (Real.sqrt A - Real.sqrt B) ^ 2 := by
  rw [Real.sqrt_mul hA B] at hglob
  have e : (Real.sqrt A - Real.sqrt B) ^ 2 =
      Real.sqrt A ^ 2 + Real.sqrt B ^ 2 - 2 * (Real.sqrt A * Real.sqrt B) := by ring
  rw [e, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

/-- `(√A − √B)² · 4m ≤ (A − B)²` when `A, B ≥ m ≥ 0`. -/
theorem sq_diff_bound {A B m : ℝ} (hm : 0 ≤ m) (hA : m ≤ A) (hB : m ≤ B) :
    (Real.sqrt A - Real.sqrt B) ^ 2 * (4 * m) ≤ (A - B) ^ 2 := by
  set a := Real.sqrt A
  set b := Real.sqrt B
  have ha : 0 ≤ a := Real.sqrt_nonneg A
  have hb : 0 ≤ b := Real.sqrt_nonneg B
  have ha2 : a ^ 2 = A := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = B := Real.sq_sqrt (by linarith)
  have hab : m ≤ a * b := by
    have h1 : m ^ 2 ≤ (a * b) ^ 2 := by
      rw [mul_pow, ha2, hb2]
      nlinarith
    exact (sq_le_sq₀ hm (mul_nonneg ha hb)).mp h1
  have hsum : 4 * m ≤ (a + b) ^ 2 := by nlinarith
  have e : (a - b) ^ 2 * (a + b) ^ 2 = (A - B) ^ 2 := by rw [← ha2, ← hb2]; ring
  calc (a - b) ^ 2 * (4 * m) ≤ (a - b) ^ 2 * (a + b) ^ 2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (A - B) ^ 2 := e

/-- `(A − B)² ≤ M²` from `|A − B| ≤ M`. -/
theorem sq_le_of_abs {A B M : ℝ} (h1 : A - B ≤ M) (h2 : B - A ≤ M) : (A - B) ^ 2 ≤ M ^ 2 := by
  have hM : 0 ≤ M := by linarith
  have := abs_le.mpr ⟨by linarith, h1⟩
  calc (A - B) ^ 2 = |A - B| ^ 2 := (sq_abs _).symm
    _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2

/-- `(s₁ + s₂)² ≤ 2(δ₁ + δ₂)` for `sᵢ² = δᵢ`. -/
theorem sum_sq_le {s₁ s₂ δ₁ δ₂ : ℝ} (h1 : s₁ ^ 2 = δ₁) (h2 : s₂ ^ 2 = δ₂) :
    (s₁ + s₂) ^ 2 ≤ 2 * (δ₁ + δ₂) := by
  nlinarith [sq_nonneg (s₁ - s₂)]

/-- **Theorem 5.1(1), real-number part**: `P ≤ (11/4)(3 + 2√2) δ`. -/
theorem part1_core {A B S P δ₁ δ₂ s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h1 : s₁ ^ 2 = δ₁)
    (h2 : s₂ ^ 2 = δ₂) (hAlo : 2 - δ₁ - s₁ ≤ A) (hBlo : 2 - δ₂ - s₂ ≤ B)
    (hAhi : δ₁ ≤ 1 / 4 → A ≤ 2 - δ₁ + s₁) (hBhi : δ₂ ≤ 1 / 4 → B ≤ 2 - δ₂ + s₂)
    (hlin : S - A - B ≤ 2 * (δ₁ + δ₂)) (hglob : 2 * Real.sqrt (A * B) ≤ S - (3 - 2 * Real.sqrt 2) * P)
    (hP3 : P ≤ 3) : P ≤ 11 / 4 * (3 + 2 * Real.sqrt 2) * (δ₁ + δ₂) := by
  obtain ⟨-, hr1, -, -⟩ := sqrt_two_facts
  have hδ₁0 : 0 ≤ δ₁ := h1 ▸ sq_nonneg s₁
  have hδ₂0 : 0 ≤ δ₂ := h2 ▸ sq_nonneg s₂
  by_cases hδ : δ₁ + δ₂ ≤ 1 / 4
  · have hδ₁ : δ₁ ≤ 1 / 4 := by linarith
    have hδ₂ : δ₂ ≤ 1 / 4 := by linarith
    have hs₁h : s₁ ≤ 1 / 2 := by nlinarith
    have hs₂h : s₂ ≤ 1 / 2 := by nlinarith
    have hA5 : 5 / 4 ≤ A := by linarith
    have hB5 : 5 / 4 ≤ B := by linarith
    have hAh := hAhi hδ₁
    have hBh := hBhi hδ₂
    have hdiff : (A - B) ^ 2 ≤ (s₁ + s₂ + (δ₁ + δ₂)) ^ 2 := sq_le_of_abs (by linarith) (by linarith)
    have ht := sum_sq_le h1 h2
    have ht71 : s₁ + s₂ ≤ 71 / 100 := by nlinarith
    have hM : (s₁ + s₂ + (δ₁ + δ₂)) ^ 2 ≤ 367 / 100 * (δ₁ + δ₂) := by
      have e : (s₁ + s₂ + (δ₁ + δ₂)) ^ 2 =
          (s₁ + s₂) ^ 2 + 2 * (s₁ + s₂) * (δ₁ + δ₂) + (δ₁ + δ₂) * (δ₁ + δ₂) := by ring
      have k1 : 2 * (s₁ + s₂) * (δ₁ + δ₂) ≤ 2 * (71 / 100) * (δ₁ + δ₂) := by
        have := mul_le_mul_of_nonneg_right ht71 (add_nonneg hδ₁0 hδ₂0)
        linarith
      have k2 : (δ₁ + δ₂) * (δ₁ + δ₂) ≤ 1 / 4 * (δ₁ + δ₂) :=
        mul_le_mul_of_nonneg_right hδ (add_nonneg hδ₁0 hδ₂0)
      linarith
    have hsq := sq_diff_bound (by norm_num : (0 : ℝ) ≤ 5 / 4) hA5 hB5
    have hK := key_ineq (by linarith) (by linarith) hglob
    have hfin : (3 - 2 * Real.sqrt 2) * P ≤ 11 / 4 * (δ₁ + δ₂) := by linarith
    have := le_of_c6 hfin
    linarith
  · push Not at hδ
    have h12 : 12 ≤ 11 / 4 * (3 + 2 * Real.sqrt 2) := by linarith
    have := mul_le_mul_of_nonneg_right h12 (add_nonneg hδ₁0 hδ₂0)
    linarith

/-- **The bootstrap step**: `P ≤ C δ` and eq. (sixpt-conv) give `P ≤ 652/(163 − 4C) δ`. -/
theorem boot_step {P S δ C : ℝ} (hP : 0 < P) (hδ : δ ≤ 1 / 44) (hS : 15 / 4 ≤ S)
    (hC0 : 0 ≤ C) (hC : 4 * C < 163) (hPC : P ≤ C * δ)
    (hconv : P * (1 / 2 - P / ((S - 2 * δ) / 2)) ≤ 2 * δ) : P ≤ 652 / (163 - 4 * C) * δ := by
  have hS2 : 163 / 44 ≤ S - 2 * δ := by linarith
  have hpos : 0 < (S - 2 * δ) / 2 := by linarith
  have hq : P / ((S - 2 * δ) / 2) ≤ 2 * C / 163 := by
    rw [div_le_iff₀ hpos]
    have k1 := mul_le_mul_of_nonneg_left hS2 hC0
    have k2 := mul_le_mul_of_nonneg_left hδ hC0
    nlinarith
  have hc : 0 < 163 - 4 * C := by linarith
  have h1 : P * ((163 - 4 * C) / 326) ≤ 2 * δ := by
    have h3 : (163 - 4 * C) / 326 ≤ 1 / 2 - P / ((S - 2 * δ) / 2) := by linarith
    have := mul_le_mul_of_nonneg_left h3 hP.le
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- **Theorem 5.1(2), real-number part** (`δ ≤ 1/44`): `P ≤ (9/2) δ`. -/
theorem part2_core {A B S P δ₁ δ₂ s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h1 : s₁ ^ 2 = δ₁)
    (h2 : s₂ ^ 2 = δ₂) (hAlo : 2 - δ₁ - s₁ ≤ A) (hBlo : 2 - δ₂ - s₂ ≤ B)
    (hAhi : δ₁ ≤ 1 / 4 → A ≤ 2 - δ₁ + s₁) (hBhi : δ₂ ≤ 1 / 4 → B ≤ 2 - δ₂ + s₂)
    (hlin : S - A - B ≤ 2 * (δ₁ + δ₂)) (hglob : 2 * Real.sqrt (A * B) ≤ S - (3 - 2 * Real.sqrt 2) * P)
    (hP0 : 0 ≤ P) (hsmall : δ₁ + δ₂ ≤ 1 / 44) (hAB : A + B ≤ S)
    (hconv : 0 < P → 2 * (δ₁ + δ₂) < S → P * (1 / 2 - P / ((S - 2 * (δ₁ + δ₂)) / 2)) ≤ S - A - B) :
    P ≤ 9 / 2 * (δ₁ + δ₂) := by
  obtain ⟨hr2, hr1, hr99, -⟩ := sqrt_two_facts
  have hδ₁0 : 0 ≤ δ₁ := h1 ▸ sq_nonneg s₁
  have hδ₂0 : 0 ≤ δ₂ := h2 ▸ sq_nonneg s₂
  set δ := δ₁ + δ₂ with hδdef
  have hδ0 : 0 ≤ δ := add_nonneg hδ₁0 hδ₂0
  have hs₁h : s₁ ≤ 16 / 105 := by nlinarith
  have hs₂h : s₂ ≤ 16 / 105 := by nlinarith
  have ht := sum_sq_le h1 h2
  have ht3 : s₁ + s₂ ≤ 3 / 14 := by nlinarith
  have hAm : 8431 / 4620 ≤ A := by linarith
  have hBm : 8431 / 4620 ≤ B := by linarith
  have hS15 : 15 / 4 ≤ S := by linarith
  -- the first bound `P ≤ C₀ δ`
  set sd := Real.sqrt δ with hsd
  have hsd0 : 0 ≤ sd := Real.sqrt_nonneg δ
  have hsd2 : sd ^ 2 = δ := Real.sq_sqrt hδ0
  have hsdh : sd ≤ 16 / 105 := by nlinarith
  have htsd : s₁ + s₂ ≤ 99 / 70 * sd := by
    have k : (s₁ + s₂) ^ 2 ≤ (99 / 70 * sd) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by linarith) (by positivity)).mp k
  have hδsd : δ ≤ 16 / 105 * sd := by nlinarith [mul_le_mul_of_nonneg_left hsdh hsd0]
  have hdiff : (A - B) ^ 2 ≤ (s₁ + s₂ + δ) ^ 2 :=
    sq_le_of_abs (by linarith [hAhi (by linarith), hBhi (by linarith)])
      (by linarith [hAhi (by linarith), hBhi (by linarith)])
  have hM : (s₁ + s₂ + δ) ^ 2 ≤ 2209 / 900 * δ := by
    have k : s₁ + s₂ + δ ≤ 47 / 30 * sd := by linarith
    have k2 : (s₁ + s₂ + δ) ^ 2 ≤ (47 / 30 * sd) ^ 2 := pow_le_pow_left₀ (by positivity) k 2
    nlinarith
  have hsq := sq_diff_bound (by norm_num : (0 : ℝ) ≤ 8431 / 4620) hAm hBm
  have hK := key_ineq (by linarith) (by linarith) hglob
  have hC0' : (3 - 2 * Real.sqrt 2) * P ≤ (2 + 2209 / 900 / (4 * (8431 / 4620))) * δ := by
    have k : (Real.sqrt A - Real.sqrt B) ^ 2 ≤ 2209 / 900 / (4 * (8431 / 4620)) * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      linarith
    linarith
  have hP13 : P ≤ 1362 / 100 * δ := by
    have k := le_of_c6 hC0'
    have k2 : (3 + 2 * Real.sqrt 2) * ((2 + 2209 / 900 / (4 * (8431 / 4620))) * δ) ≤
        204 / 35 * ((2 + 2209 / 900 / (4 * (8431 / 4620))) * δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) hδ0)
    have k3 : 204 / 35 * ((2 + 2209 / 900 / (4 * (8431 / 4620))) * δ) ≤ 1362 / 100 * δ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hδ0
    linarith
  -- the bootstrap
  rcases eq_or_lt_of_le hP0 with h0 | hPpos
  · rw [← h0]
    exact mul_nonneg (by norm_num) hδ0
  have hc := (hconv hPpos (by linarith)).trans hlin
  have b1 := boot_step hPpos hsmall hS15 (by norm_num) (by norm_num) hP13 hc
  have b1' : P ≤ 601 / 100 * δ := b1.trans (mul_le_mul_of_nonneg_right (by norm_num) hδ0)
  have b2 := boot_step hPpos hsmall hS15 (by norm_num) (by norm_num) b1' hc
  have b2' : P ≤ 470 / 100 * δ := b2.trans (mul_le_mul_of_nonneg_right (by norm_num) hδ0)
  have b3 := boot_step hPpos hsmall hS15 (by norm_num) (by norm_num) b2' hc
  have b3' : P ≤ 4525 / 1000 * δ := b3.trans (mul_le_mul_of_nonneg_right (by norm_num) hδ0)
  have b4 := boot_step hPpos hsmall hS15 (by norm_num) (by norm_num) b3' hc
  exact b4.trans (mul_le_mul_of_nonneg_right (by norm_num) hδ0)

end BowtieReal

end PtolCAT0
