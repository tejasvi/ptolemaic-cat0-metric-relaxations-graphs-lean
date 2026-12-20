import PtolCAT0.SixPtBCase34

/-!
# The six-point global bound for configurations

For a configuration satisfying `Cfg.Good` (with `c_* = 3 − 2√2`):

* `2 √(S_AA S_BB) ≤ S − c_* P` (Cases 1, 2, 4 give the stronger `S − (9/50) P`; Case 3 gives `S − c_* P`);
* when `P > 0`, equality holds iff `D = a J` for some `a > 0` and `u_k = √2 t a`, `v_k = √2 a / t`
  (`k = 0, 1, 2`) for some `t ∈ [1/√2, √2]`;
* the division-free bound `P ≤ (3 + 2√2) E + |S_AA − S_BB| / √(6√2 − 8)` with `E = S − S_AA − S_BB`, and its
  rational upper bound `(204/35) E + (36/25) |S_AA − S_BB|`, strict when `E + |S_AA − S_BB| > 0`.
-/

namespace PtolCAT0.SixPtB

theorem sqrt2_facts : Real.sqrt 2 ^ 2 = 2 ∧ 1414 / 1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 99 / 70 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact ⟨h2, by nlinarith, by nlinarith⟩

theorem le_of_prod (u v a : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hv : v ≤ a + a) (huv : u * v = a * a + a * a) :
    a ≤ u := by
  nlinarith

theorem st_bounds (s t a u : ℝ) (ha : 0 < a) (hts : s * t * a = u) (h1 : a ≤ u) (h2 : u ≤ a + a) :
    1 ≤ s * t ∧ s * t ≤ 2 := by
  constructor <;> nlinarith

theorem t_le_of (s t : ℝ) (hs0 : 0 < s) (hs2 : s ^ 2 = 2) (h : s * t ≤ 2) : t ≤ s := by
  nlinarith

theorem pos_of_prod {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 0 < u * v) : 0 < u ∧ 0 < v := by
  refine ⟨lt_of_le_of_ne hu fun h0 => ?_, lt_of_le_of_ne hv fun h0 => ?_⟩
  · rw [← h0, zero_mul] at h; exact lt_irrefl 0 h
  · rw [← h0, mul_zero] at h; exact lt_irrefl 0 h

namespace Cfg

/-- Case 1: some permutation sum is at least `S/2 + (9/100) P`. -/
def C1 (c : Cfg) : Prop :=
  50 * c.S + 9 * c.P ≤ 100 * c.P ∨ 50 * c.S + 9 * c.P ≤ 100 * c.q0 ∨ 50 * c.S + 9 * c.P ≤ 100 * c.q1 ∨
    50 * c.S + 9 * c.P ≤ 100 * c.q2 ∨ 50 * c.S + 9 * c.P ≤ 100 * c.r1 ∨ 50 * c.S + 9 * c.P ≤ 100 * c.r2

variable {c : Cfg}

theorem Good.P_nonneg (h : c.Good) : 0 ≤ c.P := by
  obtain ⟨h00, -, -, -, h11, -, -, -, h22⟩ := h.nnD
  simp only [P]; linarith

/-- Outside Case 3: `2 √(S_AA S_BB) ≤ S − (9/50) P`. -/
theorem Good.le950 (h : c.Good) (hP : 0 < c.P) (hc : ¬ (59 * c.S < 200 * c.P ∧ ¬ c.C1)) :
    2 * Real.sqrt (c.SA * c.SB) ≤ c.S - 9 / 50 * c.P := by
  have hA := h.SA_nonneg
  have hB := h.SB_nonneg
  by_cases h1 : c.C1
  · exact (two_sqrt_le_add hA hB).trans (h.case1 h1)
  · have h59 : 200 * c.P ≤ 59 * c.S := by
      by_contra h'
      exact hc ⟨by linarith, h1⟩
    simp only [C1, not_or, not_le] at h1
    obtain ⟨-, n0, n1, n2, n3, n4⟩ := h1
    by_cases h20 : 20 * c.P ≤ 3 * c.S
    · have := h.case2 hP h20 n0.le n1.le n2.le
      exact (two_sqrt_le_add hA hB).trans (by linarith)
    · exact h.case4 hP (by linarith) h59 n0.le n1.le n2.le n3.le n4.le

/-- In Case 3: `4 S_AA S_BB ≤ (S − c_* P)²`. -/
theorem Good.case3_le (h : c.Good) (hS : 0 < c.S) (h59 : 59 * c.S ≤ 200 * c.P) :
    4 * (c.SA * c.SB) ≤ (c.S - (3 - 2 * Real.sqrt 2) * c.P) ^ 2 := by
  obtain ⟨hs2, hs1, -⟩ := sqrt2_facts
  have key := h.case3 (Real.sqrt 2) hs2
  have h3P := h.three_P_le
  have hR : 0 ≤ c.rowDev := by simp only [rowDev]; positivity
  have hC : 0 ≤ c.colDev := by simp only [colDev]; positivity
  have hsp := h.sumPC_sub_nonneg
  have hδ0 : 0 ≤ c.S / 3 - c.P := by linarith
  have hK := K_pos (Real.sqrt 2) c.S (c.S / 3 - c.P) hs1 hS hδ0 (by linarith)
  have hδK := mul_nonneg hδ0 hK.le
  linarith

/-- **The global bound** `2 √(S_AA S_BB) ≤ S − (3 − 2√2) P`. -/
theorem Good.global (h : c.Good) : 2 * Real.sqrt (c.SA * c.SB) ≤ c.S - (3 - 2 * Real.sqrt 2) * c.P := by
  obtain ⟨hs2, hs1, hs3⟩ := sqrt2_facts
  have hA := h.SA_nonneg
  have hB := h.SB_nonneg
  have hP0 := h.P_nonneg
  have h3P := h.three_P_le
  rcases eq_or_lt_of_le hP0 with hP | hP
  · rw [← hP]
    have := h.sum_le
    linarith [two_sqrt_le_add hA hB]
  · by_cases hc : 59 * c.S < 200 * c.P ∧ ¬ c.C1
    · have hS : 0 < c.S := by linarith
      have h4 := h.case3_le hS hc.1.le
      have hm : (3 - 2 * Real.sqrt 2) * c.P ≤ 3 * c.P := by nlinarith
      exact two_sqrt_le (by linarith) h4
    · have := h.le950 hP hc
      have hm : (3 - 2 * Real.sqrt 2) * c.P ≤ 9 / 50 * c.P :=
        mul_le_mul_of_nonneg_right (by linarith) hP0
      linarith

/-- **Equality** in the global bound (for `P > 0`). -/
theorem Good.eq_iff (h : c.Good) (hP : 0 < c.P) :
    2 * Real.sqrt (c.SA * c.SB) = c.S - (3 - 2 * Real.sqrt 2) * c.P ↔
      ∃ a t : ℝ, 0 < a ∧ 1 / Real.sqrt 2 ≤ t ∧ t ≤ Real.sqrt 2 ∧
        (c.D00 = a ∧ c.D01 = a ∧ c.D02 = a ∧ c.D10 = a ∧ c.D11 = a ∧ c.D12 = a ∧ c.D20 = a ∧ c.D21 = a ∧
          c.D22 = a) ∧
        (c.u0 = Real.sqrt 2 * t * a ∧ c.u1 = Real.sqrt 2 * t * a ∧ c.u2 = Real.sqrt 2 * t * a) ∧
        (c.v0 = Real.sqrt 2 * a / t ∧ c.v1 = Real.sqrt 2 * a / t ∧ c.v2 = Real.sqrt 2 * a / t) := by
  obtain ⟨hs2, hs1, hs3⟩ := sqrt2_facts
  have hs0 : 0 < Real.sqrt 2 := by linarith
  constructor
  · intro heq
    have hc : 59 * c.S < 200 * c.P ∧ ¬ c.C1 := by
      by_contra hc
      have h1 := h.le950 hP hc
      have h2 : (3 - 2 * Real.sqrt 2) * c.P < 9 / 50 * c.P := mul_lt_mul_of_pos_right (by linarith) hP
      linarith
    have h3P := h.three_P_le
    have hS : 0 < c.S := by linarith
    have hAB : 0 ≤ c.SA * c.SB := mul_nonneg h.SA_nonneg h.SB_nonneg
    have h4 : 4 * (c.SA * c.SB) = (c.S - (3 - 2 * Real.sqrt 2) * c.P) ^ 2 := by
      rw [← heq, mul_pow, Real.sq_sqrt hAB]; ring
    obtain ⟨⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩, ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22⟩⟩ :=
      h.case3_eq (Real.sqrt 2) hs2 hs1 hS hc.1.le h4
    obtain ⟨-, a2, -, -, -, -, -, -, -⟩ := h.triu
    obtain ⟨b1, -, -, -, -, -, -, -, -⟩ := h.triv
    obtain ⟨hu0, -, -, hv0, -, -⟩ := h.nnuv
    simp only [P00, P01, P02, P10, P20, d01, d02, d10, d11, d12, d20, d21, d22] at e00 e01 e02 e10 e20
    rw [d11, d21] at a2
    rw [d01, d02] at b1
    set a := c.S / 9 with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    have hpos : 0 < c.u0 * c.v0 := by rw [e00]; have := mul_pos ha0 ha0; linarith
    obtain ⟨hu0', hv0'⟩ := pos_of_prod hu0 hv0 hpos
    have hu1 : c.u1 = c.u0 := mul_right_cancel₀ hv0'.ne' (e10.trans e00.symm)
    have hu2 : c.u2 = c.u0 := mul_right_cancel₀ hv0'.ne' (e20.trans e00.symm)
    have hv1 : c.v1 = c.v0 := mul_left_cancel₀ hu0'.ne' (e01.trans e00.symm)
    have hv2 : c.v2 = c.v0 := mul_left_cancel₀ hu0'.ne' (e02.trans e00.symm)
    set t := c.u0 / (Real.sqrt 2 * a) with htdef
    have hts : Real.sqrt 2 * t * a = c.u0 := by
      rw [htdef]; field_simp
    have ht0 : 0 < t := by rw [htdef]; exact div_pos hu0' (mul_pos hs0 ha0)
    have hua : a ≤ c.u0 := le_of_prod _ _ a ha0 hu0 b1 e00
    obtain ⟨hst1, hst2⟩ := st_bounds _ _ _ _ ha0 hts hua a2
    have hvt : c.v0 = Real.sqrt 2 * a / t := by
      rw [eq_div_iff ht0.ne']
      have h1 : c.v0 * t * (Real.sqrt 2 * a) = Real.sqrt 2 * a * (Real.sqrt 2 * a) := by
        linear_combination c.v0 * hts + e00 - a ^ 2 * hs2
      exact mul_right_cancel₀ (mul_pos hs0 ha0).ne' h1
    refine ⟨a, t, ha0, ?_, ?_, ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩,
      ⟨hts.symm, hu1.trans hts.symm, hu2.trans hts.symm⟩, ⟨hvt, hv1.trans hvt, hv2.trans hvt⟩⟩
    · rw [div_le_iff₀ hs0, mul_comm]; exact hst1
    · exact t_le_of _ _ hs0 hs2 hst2
  · rintro ⟨a, t, ha0, ht1, -, ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩, ⟨u0e, u1e, u2e⟩,
      ⟨v0e, v1e, v2e⟩⟩
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
    have hprod : c.SA * c.SB = (3 * Real.sqrt 2 * a) ^ 2 := by
      simp only [SA, SB]
      rw [u0e, u1e, u2e, v0e, v1e, v2e]
      field_simp
      ring
    rw [hprod, Real.sqrt_sq (mul_pos (mul_pos (by norm_num) hs0) ha0).le]
    simp only [S, P]
    rw [d00, d01, d02, d10, d11, d12, d20, d21, d22]
    ring

theorem num_facts : (0 : ℝ) < 6 * Real.sqrt 2 - 8 ∧ 3 + 2 * Real.sqrt 2 < 204 / 35 ∧
    25 / 36 < Real.sqrt (6 * Real.sqrt 2 - 8) := by
  obtain ⟨-, hs1, hs3⟩ := sqrt2_facts
  refine ⟨by linarith, by linarith, ?_⟩
  rw [Real.lt_sqrt (by norm_num)]
  linarith

/-- **Division-free bound.** -/
theorem Good.divfree (h : c.Good) :
    c.P ≤ (3 + 2 * Real.sqrt 2) * (c.S - c.SA - c.SB) + |c.SA - c.SB| / Real.sqrt (6 * Real.sqrt 2 - 8) := by
  obtain ⟨hs2, hs1, hs3⟩ := sqrt2_facts
  obtain ⟨hK, -, -⟩ := num_facts
  have hs0 : 0 < Real.sqrt 2 := by linarith
  have hE : 0 ≤ c.S - c.SA - c.SB := by linarith [h.sum_le]
  have hP0 := h.P_nonneg
  have hA := h.SA_nonneg
  have hB := h.SB_nonneg
  have h3P := h.three_P_le
  have hr : 0 < Real.sqrt (6 * Real.sqrt 2 - 8) := Real.sqrt_pos.2 hK
  have hr2 : Real.sqrt (6 * Real.sqrt 2 - 8) ^ 2 = 6 * Real.sqrt 2 - 8 := Real.sq_sqrt hK.le
  have hD : 0 ≤ |c.SA - c.SB| / Real.sqrt (6 * Real.sqrt 2 - 8) := div_nonneg (abs_nonneg _) hr.le
  have hcs1 : (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 := by linear_combination (-4) * hs2
  by_cases hcase : (3 - 2 * Real.sqrt 2) * c.P ≤ c.S - c.SA - c.SB
  · have m := mul_le_mul_of_nonneg_left hcase (by linarith : (0 : ℝ) ≤ 3 + 2 * Real.sqrt 2)
    have e : (3 + 2 * Real.sqrt 2) * ((3 - 2 * Real.sqrt 2) * c.P) = c.P := by
      rw [← mul_assoc, mul_comm (3 + 2 * Real.sqrt 2), hcs1, one_mul]
    linarith
  · have hcase := not_le.mp hcase
    have hg := h.global
    rw [Real.sqrt_mul hA] at hg
    have ha2 : Real.sqrt c.SA ^ 2 = c.SA := Real.sq_sqrt hA
    have hb2 : Real.sqrt c.SB ^ 2 = c.SB := Real.sq_sqrt hB
    have hab := mul_nonneg (Real.sqrt_nonneg c.SA) (Real.sqrt_nonneg c.SB)
    have h1 : (3 - 2 * Real.sqrt 2) * c.P - (c.S - c.SA - c.SB) ≤ (Real.sqrt c.SA - Real.sqrt c.SB) ^ 2 := by
      nlinarith
    have h2 : 2 * Real.sqrt 2 * c.P ≤ (Real.sqrt c.SA + Real.sqrt c.SB) ^ 2 := by nlinarith
    have h3 : ((3 - 2 * Real.sqrt 2) * c.P - (c.S - c.SA - c.SB)) * (2 * Real.sqrt 2 * c.P) ≤
        (c.SA - c.SB) ^ 2 := by
      have e : (Real.sqrt c.SA - Real.sqrt c.SB) ^ 2 * (Real.sqrt c.SA + Real.sqrt c.SB) ^ 2 =
          (c.SA - c.SB) ^ 2 := by
        rw [show c.SA - c.SB = Real.sqrt c.SA ^ 2 - Real.sqrt c.SB ^ 2 by rw [ha2, hb2]]; ring
      rw [← e]
      exact mul_le_mul h1 h2 (mul_nonneg (by positivity) hP0) (sq_nonneg _)
    by_contra hcon
    have hcon := not_le.mp hcon
    have x1 : (3 - 2 * Real.sqrt 2) * (|c.SA - c.SB| / Real.sqrt (6 * Real.sqrt 2 - 8)) <
        (3 - 2 * Real.sqrt 2) * c.P - (c.S - c.SA - c.SB) := by
      have m := mul_lt_mul_of_pos_left hcon (by linarith : (0 : ℝ) < 3 - 2 * Real.sqrt 2)
      have e : (3 - 2 * Real.sqrt 2) * ((3 + 2 * Real.sqrt 2) * (c.S - c.SA - c.SB) +
          |c.SA - c.SB| / Real.sqrt (6 * Real.sqrt 2 - 8)) = (c.S - c.SA - c.SB) +
          (3 - 2 * Real.sqrt 2) * (|c.SA - c.SB| / Real.sqrt (6 * Real.sqrt 2 - 8)) := by
        rw [mul_add, ← mul_assoc, hcs1, one_mul]
      linarith
    have x2 : 2 * Real.sqrt 2 * (|c.SA - c.SB| / Real.sqrt (6 * Real.sqrt 2 - 8)) < 2 * Real.sqrt 2 * c.P := by
      have : |c.SA - c.SB| / Real.sqrt (6 * Real.sqrt 2 - 8) < c.P := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 + 2 * Real.sqrt 2) hE
        linarith
      exact mul_lt_mul_of_pos_left this (by positivity)
    have x3 : (3 - 2 * Real.sqrt 2) * (|c.SA - c.SB| / Real.sqrt (6 * Real.sqrt 2 - 8)) *
        (2 * Real.sqrt 2 * (|c.SA - c.SB| / Real.sqrt (6 * Real.sqrt 2 - 8))) = (c.SA - c.SB) ^ 2 := by
      have e1 : (3 - 2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 6 * Real.sqrt 2 - 8 := by
        linear_combination (-4) * hs2
      calc _ = ((3 - 2 * Real.sqrt 2) * (2 * Real.sqrt 2)) *
            (|c.SA - c.SB| ^ 2 / Real.sqrt (6 * Real.sqrt 2 - 8) ^ 2) := by ring
        _ = |c.SA - c.SB| ^ 2 / (6 * Real.sqrt 2 - 8) * (6 * Real.sqrt 2 - 8) := by rw [e1, hr2]; ring
        _ = |c.SA - c.SB| ^ 2 := div_mul_cancel₀ _ hK.ne'
        _ = (c.SA - c.SB) ^ 2 := sq_abs _
    have := mul_lt_mul'' x1 x2 (mul_nonneg (by linarith) hD) (mul_nonneg (by positivity) hD)
    linarith

/-- The rational comparison and its strictness. -/
theorem compare_bound (E Δ : ℝ) (hE : 0 ≤ E) :
    (3 + 2 * Real.sqrt 2) * E + |Δ| / Real.sqrt (6 * Real.sqrt 2 - 8) ≤ 204 / 35 * E + 36 / 25 * |Δ| ∧
    (0 < E + |Δ| → (3 + 2 * Real.sqrt 2) * E + |Δ| / Real.sqrt (6 * Real.sqrt 2 - 8) <
      204 / 35 * E + 36 / 25 * |Δ|) := by
  obtain ⟨hK, h35, h36⟩ := num_facts
  have hr : 0 < Real.sqrt (6 * Real.sqrt 2 - 8) := by linarith
  have hD := abs_nonneg Δ
  have q1 : |Δ| / Real.sqrt (6 * Real.sqrt 2 - 8) ≤ 36 / 25 * |Δ| := by
    rw [div_le_iff₀ hr]; nlinarith
  have q2 : (3 + 2 * Real.sqrt 2) * E ≤ 204 / 35 * E := mul_le_mul_of_nonneg_right h35.le hE
  refine ⟨by linarith, fun hpos => ?_⟩
  by_cases hE0 : 0 < E
  · have : (3 + 2 * Real.sqrt 2) * E < 204 / 35 * E := mul_lt_mul_of_pos_right h35 hE0
    linarith
  · have hD0 : 0 < |Δ| := by linarith
    have : |Δ| / Real.sqrt (6 * Real.sqrt 2 - 8) < 36 / 25 * |Δ| := by
      rw [div_lt_iff₀ hr]; nlinarith
    linarith

end Cfg

end PtolCAT0.SixPtB
