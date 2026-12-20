import PtolCAT0.SixPtBCfg

/-!
# The six-point global bound: Cases 3 and 4

With `S = S_AB`, `P` the identity permutation sum, `F = ‖D‖²` and the permanent minors `P_kl`:

* the principal-minor refinement `F · S_AA S_BB ≤ F ∑_{k,l} P_kl − 2 ∑_{k<l} (P_kl P_lk − P_kk P_ll)`;
* **Case 4** (`3 S ≤ 20 P ≤ (59/10) S`, all permutation sums at most `S/2 + (9/100) P`): combining the
  refinement with the certificate `Ψ₈ ≥ 0` gives `2 √(S_AA S_BB) ≤ S − (9/50) P`;
* **Case 3** (`59 S ≤ 200 P`): Schur's orthogonal decomposition of `∑_{k,l} P_kl` gives
  `4 S_AA S_BB + (nonnegative slack) ≤ (S − (3 − 2√2) P)²`, and equality forces `D = (S/9) J` and
  `u_k v_l = P_kl` for all `k, l`.
-/

namespace PtolCAT0.SixPtB

theorem pairF (x y a b q F : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (hy : 0 ≤ y) (hyb : y ≤ b) (hxy : x * y ≤ q)
    (ha : 2 * a ≤ F) (hb : 2 * b ≤ F) (hF : 0 < F) : F * (x + y) ≤ F * (a + b) - 2 * (a * b - q) := by
  have hq0 : 0 ≤ q := (mul_nonneg hx hy).trans hxy
  have ha' : 0 ≤ a := hx.trans hxa
  have hb' : 0 ≤ b := hy.trans hyb
  rcases le_or_gt (a * b - q) 0 with hq | hq
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add hxa hyb) hF.le]
  · rcases le_total b a with hba | hab
    · have ha0 : 0 < a := by nlinarith
      have h1 : a * (x + y) ≤ a ^ 2 + q := by
        nlinarith [mul_nonneg (sub_nonneg.2 hxa) (sub_nonneg.2 (hyb.trans hba))]
      have h2 : a * (F * (x + y)) ≤ a * (F * (a + b) - 2 * (a * b - q)) := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hF.le, mul_nonneg (by linarith : 0 ≤ F - 2 * a) hq.le]
      exact le_of_mul_le_mul_left h2 ha0
    · have hb0 : 0 < b := by nlinarith
      have h1 : b * (x + y) ≤ b ^ 2 + q := by
        nlinarith [mul_nonneg (sub_nonneg.2 (hxa.trans hab)) (sub_nonneg.2 hyb)]
      have h2 : b * (F * (x + y)) ≤ b * (F * (a + b) - 2 * (a * b - q)) := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hF.le, mul_nonneg (by linarith : 0 ≤ F - 2 * b) hq.le]
      exact le_of_mul_le_mul_left h2 hb0

theorem parity3 (x1 x2 x3 m T : ℝ) (h1 : m ≤ x1) (h2 : m ≤ x2) (h3 : m ≤ x3) (hT : x1 + x2 + x3 = T) :
    (x1 - T / 3) ^ 2 + (x2 - T / 3) ^ 2 + (x3 - T / 3) ^ 2 ≤ 6 * (T / 3 - m) ^ 2 := by
  subst hT
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

namespace Cfg

variable (c : Cfg)

/-- `‖D‖²`. -/
def frobC : ℝ := c.D00 ^ 2 + c.D01 ^ 2 + c.D02 ^ 2 + c.D10 ^ 2 + c.D11 ^ 2 + c.D12 ^ 2 + c.D20 ^ 2 + c.D21 ^ 2 +
  c.D22 ^ 2
/-- `∑_{k,l} P_kl`. -/
def sumPC : ℝ := c.P00 + c.P01 + c.P02 + c.P10 + c.P11 + c.P12 + c.P20 + c.P21 + c.P22
/-- `∑_{k<l} (P_kl P_lk − P_kk P_ll)`. -/
def qC : ℝ := (c.P01 * c.P10 - c.P00 * c.P11) + (c.P02 * c.P20 - c.P00 * c.P22) + (c.P12 * c.P21 - c.P11 * c.P22)
/-- `∑_i (r_i − S/3)²` for the row sums `r_i`. -/
noncomputable def rowDev : ℝ := (c.D00 + c.D01 + c.D02 - c.S / 3) ^ 2 + (c.D10 + c.D11 + c.D12 - c.S / 3) ^ 2 +
  (c.D20 + c.D21 + c.D22 - c.S / 3) ^ 2
/-- `∑_j (c_j − S/3)²` for the column sums `c_j`. -/
noncomputable def colDev : ℝ := (c.D00 + c.D10 + c.D20 - c.S / 3) ^ 2 + (c.D01 + c.D11 + c.D21 - c.S / 3) ^ 2 +
  (c.D02 + c.D12 + c.D22 - c.S / 3) ^ 2

/-- The point `x_{3i+j} = D_ij`. -/
def xOf : ℕ → ℝ
  | 0 => c.D00
  | 1 => c.D01
  | 2 => c.D02
  | 3 => c.D10
  | 4 => c.D11
  | 5 => c.D12
  | 6 => c.D20
  | 7 => c.D21
  | 8 => c.D22
  | _ => 0

theorem psiR_xOf : psiR c.xOf = c.frobC * ((50 * c.S - 9 * c.P) ^ 2 - 10000 * c.sumPC) + 20000 * c.qC := by
  have hf : frobR c.xOf = c.frobC := by simp only [frobR, rSum, xOf, frobC]; ring
  have ht : tR c.xOf = 50 * c.S - 9 * c.P := by simp [tR, linEval, xOf, S, P]; ring
  have e00 : Pr c.xOf 0 0 = c.P00 := rfl
  have e01 : Pr c.xOf 0 1 = c.P01 := rfl
  have e02 : Pr c.xOf 0 2 = c.P02 := rfl
  have e10 : Pr c.xOf 1 0 = c.P10 := rfl
  have e11 : Pr c.xOf 1 1 = c.P11 := rfl
  have e12 : Pr c.xOf 1 2 = c.P12 := rfl
  have e20 : Pr c.xOf 2 0 = c.P20 := rfl
  have e21 : Pr c.xOf 2 1 = c.P21 := rfl
  have e22 : Pr c.xOf 2 2 = c.P22 := rfl
  have hs : sumPR c.xOf = c.sumPC := by
    simp only [sumPR, rSum, e00, e01, e02, e10, e11, e12, e20, e21, e22, sumPC]; ring
  have hq : qR c.xOf = c.qC := by
    simp only [qR, rSum, e00, e01, e02, e10, e11, e12, e20, e21, e22, qC]; ring
  rw [psiR, hf, ht, hs, hq]; ring

variable {c}

theorem Good.g_nonneg (h : c.Good) (h3 : 3 * c.S ≤ 20 * c.P) (h59 : 200 * c.P ≤ 59 * c.S)
    (n0 : 100 * c.q0 ≤ 50 * c.S + 9 * c.P) (n1 : 100 * c.q1 ≤ 50 * c.S + 9 * c.P)
    (n2 : 100 * c.q2 ≤ 50 * c.S + 9 * c.P) (n3 : 100 * c.r1 ≤ 50 * c.S + 9 * c.P)
    (n4 : 100 * c.r2 ≤ 50 * c.S + 9 * c.P) : ∀ a < 21, 0 ≤ linEval c.xOf (gZ.getD a []) 0 := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h.nnD
  obtain ⟨hq0, hq1, hq2, hr1, hr2⟩ := h.perm
  simp only [S, P, q0, q1, q2, r1, r2] at *
  intro a ha
  interval_cases a <;> simp [gZ, linEval, xOf] <;> linarith

theorem Good.P_le_frob (h : c.Good) :
    2 * c.P00 ≤ c.frobC ∧ 2 * c.P01 ≤ c.frobC ∧ 2 * c.P02 ≤ c.frobC ∧ 2 * c.P10 ≤ c.frobC ∧
    2 * c.P11 ≤ c.frobC ∧ 2 * c.P12 ≤ c.frobC ∧ 2 * c.P20 ≤ c.frobC ∧ 2 * c.P21 ≤ c.frobC ∧
    2 * c.P22 ≤ c.frobC := by
  have := h.nnD
  simp only [P00, P01, P02, P10, P11, P12, P20, P21, P22, frobC]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  linarith [sq_nonneg (c.D00 - c.D11), sq_nonneg (c.D00 - c.D12), sq_nonneg (c.D00 - c.D21),
    sq_nonneg (c.D00 - c.D22), sq_nonneg (c.D01 - c.D10), sq_nonneg (c.D01 - c.D12),
    sq_nonneg (c.D01 - c.D20), sq_nonneg (c.D01 - c.D22), sq_nonneg (c.D02 - c.D10),
    sq_nonneg (c.D02 - c.D11), sq_nonneg (c.D02 - c.D20), sq_nonneg (c.D02 - c.D21),
    sq_nonneg (c.D10 - c.D21), sq_nonneg (c.D10 - c.D22), sq_nonneg (c.D11 - c.D20),
    sq_nonneg (c.D11 - c.D22), sq_nonneg (c.D12 - c.D20), sq_nonneg (c.D12 - c.D21),
    sq_nonneg c.D00, sq_nonneg c.D01, sq_nonneg c.D02, sq_nonneg c.D10, sq_nonneg c.D11,
    sq_nonneg c.D12, sq_nonneg c.D20, sq_nonneg c.D21, sq_nonneg c.D22]

/-- The principal-minor refinement. -/
theorem Good.minorRef (h : c.Good) (hF : 0 < c.frobC) :
    c.frobC * (c.SA * c.SB) ≤ c.frobC * c.sumPC - 2 * c.qC := by
  obtain ⟨hu0, hu1, hu2, hv0, hv1, hv2⟩ := h.nnuv
  obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22⟩ := h.ptol
  obtain ⟨f00, f01, f02, f10, f11, f12, f20, f21, f22⟩ := h.P_le_frob
  have m00 := mul_nonneg hu0 hv0
  have m11 := mul_nonneg hu1 hv1
  have m22 := mul_nonneg hu2 hv2
  have x01 : c.u0 * c.v1 * (c.u1 * c.v0) ≤ c.P00 * c.P11 := by
    rw [show c.u0 * c.v1 * (c.u1 * c.v0) = c.u0 * c.v0 * (c.u1 * c.v1) by ring]
    exact mul_le_mul p00 p11 m11 (m00.trans p00)
  have x02 : c.u0 * c.v2 * (c.u2 * c.v0) ≤ c.P00 * c.P22 := by
    rw [show c.u0 * c.v2 * (c.u2 * c.v0) = c.u0 * c.v0 * (c.u2 * c.v2) by ring]
    exact mul_le_mul p00 p22 m22 (m00.trans p00)
  have x12 : c.u1 * c.v2 * (c.u2 * c.v1) ≤ c.P11 * c.P22 := by
    rw [show c.u1 * c.v2 * (c.u2 * c.v1) = c.u1 * c.v1 * (c.u2 * c.v2) by ring]
    exact mul_le_mul p11 p22 m22 (m11.trans p11)
  have b01 := pairF _ _ _ _ _ _ (mul_nonneg hu0 hv1) p01 (mul_nonneg hu1 hv0) p10 x01 f01 f10 hF
  have b02 := pairF _ _ _ _ _ _ (mul_nonneg hu0 hv2) p02 (mul_nonneg hu2 hv0) p20 x02 f02 f20 hF
  have b12 := pairF _ _ _ _ _ _ (mul_nonneg hu1 hv2) p12 (mul_nonneg hu2 hv1) p21 x12 f12 f21 hF
  have d0 := mul_le_mul_of_nonneg_left p00 hF.le
  have d1 := mul_le_mul_of_nonneg_left p11 hF.le
  have d2 := mul_le_mul_of_nonneg_left p22 hF.le
  simp only [SA, SB, sumPC, qC]
  linarith

theorem Good.frob_pos (h : c.Good) (hP : 0 < c.P) : 0 < c.frobC := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h.nnD
  simp only [frobC, P] at *
  nlinarith [sq_nonneg c.D01, sq_nonneg c.D02, sq_nonneg c.D10, sq_nonneg c.D12, sq_nonneg c.D20,
    sq_nonneg c.D21, mul_pos hP hP, sq_nonneg (c.D00 - c.D11), sq_nonneg (c.D00 - c.D22),
    sq_nonneg (c.D11 - c.D22)]

/-- **Case 4.** -/
theorem Good.case4 (h : c.Good) (hP : 0 < c.P) (h3 : 3 * c.S ≤ 20 * c.P) (h59 : 200 * c.P ≤ 59 * c.S)
    (n0 : 100 * c.q0 ≤ 50 * c.S + 9 * c.P) (n1 : 100 * c.q1 ≤ 50 * c.S + 9 * c.P)
    (n2 : 100 * c.q2 ≤ 50 * c.S + 9 * c.P) (n3 : 100 * c.r1 ≤ 50 * c.S + 9 * c.P)
    (n4 : 100 * c.r2 ≤ 50 * c.S + 9 * c.P) : 2 * Real.sqrt (c.SA * c.SB) ≤ c.S - 9 / 50 * c.P := by
  have hpsi := psiR_nonneg c.xOf (h.g_nonneg h3 h59 n0 n1 n2 n3 n4)
  rw [psiR_xOf] at hpsi
  have hF := h.frob_pos hP
  have hmr := h.minorRef hF
  have h1 : c.frobC * (10000 * (c.SA * c.SB)) ≤ c.frobC * (50 * c.S - 9 * c.P) ^ 2 := by linarith
  have h2 := le_of_mul_le_mul_left h1 hF
  have h3P := h.three_P_le
  exact two_sqrt_le (by linarith) (by nlinarith)

/-- **Case 3**, the slack inequality. -/
theorem Good.case3 (h : c.Good) (s : ℝ) (hs2 : s ^ 2 = 2) :
    4 * (c.SA * c.SB) + (c.S / 3 - c.P) * ((4 * s - 16 / 3) * c.S + ((3 - 2 * s) ^ 2 - 8) * (c.S / 3 - c.P)) +
      4 / 3 * (c.rowDev + c.colDev) + 4 * (c.sumPC - c.SA * c.SB) ≤ (c.S - (3 - 2 * s) * c.P) ^ 2 := by
  obtain ⟨hq0, hq1, hq2, hr1, hr2⟩ := h.perm
  have schur : c.sumPC = 2 / 9 * c.S ^ 2 - 1 / 3 * c.rowDev - 1 / 3 * c.colDev +
      1 / 6 * ((c.P - c.S / 3) ^ 2 + (c.r1 - c.S / 3) ^ 2 + (c.r2 - c.S / 3) ^ 2 +
        ((c.q0 - c.S / 3) ^ 2 + (c.q1 - c.S / 3) ^ 2 + (c.q2 - c.S / 3) ^ 2)) := by
    simp only [sumPC, rowDev, colDev, S, P, q0, q1, q2, r1, r2, P00, P01, P02, P10, P11, P12, P20, P21, P22]
    ring
  have pe := parity3 c.P c.r1 c.r2 c.P c.S le_rfl hr1 hr2 (by simp only [P, r1, r2, S]; ring)
  have po := parity3 c.q0 c.q1 c.q2 c.P c.S hq0 hq1 hq2 (by simp only [q0, q1, q2, S]; ring)
  have hexp : (c.S - (3 - 2 * s) * c.P) ^ 2 = 8 / 9 * c.S ^ 2 + (4 * s - 16 / 3) * c.S * (c.S / 3 - c.P) +
      (3 - 2 * s) ^ 2 * (c.S / 3 - c.P) ^ 2 := by
    linear_combination (-(4 / 9) * c.S ^ 2 + 8 / 3 * c.S * c.P) * hs2
  rw [hexp]
  linarith [schur, pe, po]

theorem Good.sumPC_sub_nonneg (h : c.Good) : 0 ≤ c.sumPC - c.SA * c.SB := by
  obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22⟩ := h.ptol
  simp only [sumPC, SA, SB]
  linarith

theorem K_pos (s S δ : ℝ) (hs : 1414 / 1000 < s) (hS : 0 < S) (hδ0 : 0 ≤ δ) (hδ : 600 * δ ≤ 23 * S) :
    0 < (4 * s - 16 / 3) * S + ((3 - 2 * s) ^ 2 - 8) * δ := by
  nlinarith [mul_nonneg (sq_nonneg (3 - 2 * s)) hδ0, mul_pos (sub_pos.2 hs) hS]

theorem sq3_zero (a b d : ℝ) (h : a ^ 2 + b ^ 2 + d ^ 2 = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  have ha : a ^ 2 = 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
  have hb : b ^ 2 = 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
  have hd : d ^ 2 = 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 ha, pow_eq_zero_iff two_ne_zero |>.1 hb,
    pow_eq_zero_iff two_ne_zero |>.1 hd⟩

theorem lin_solve (D00 D01 D02 D10 D11 D12 D20 D21 D22 T : ℝ)
    (hT : T = D00 + D01 + D02 + D10 + D11 + D12 + D20 + D21 + D22)
    (r0 : D00 + D01 + D02 - T / 3 = 0) (r1 : D10 + D11 + D12 - T / 3 = 0)
    (c0 : D00 + D10 + D20 - T / 3 = 0) (c1 : D01 + D11 + D21 - T / 3 = 0) (hP : T / 3 - (D00 + D11 + D22) = 0)
    (hq0 : D00 + D11 + D22 ≤ D00 + D12 + D21) (hq1 : D00 + D11 + D22 ≤ D11 + D02 + D20)
    (hq2 : D00 + D11 + D22 ≤ D22 + D01 + D10) (hr1 : D00 + D11 + D22 ≤ D01 + D12 + D20)
    (hr2 : D00 + D11 + D22 ≤ D02 + D10 + D21) :
    D00 = T / 9 ∧ D01 = T / 9 ∧ D02 = T / 9 ∧ D10 = T / 9 ∧ D11 = T / 9 ∧ D12 = T / 9 ∧ D20 = T / 9 ∧
      D21 = T / 9 ∧ D22 = T / 9 := by
  subst hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem uv_solve (x00 x01 x02 x10 x11 x12 x20 x21 x22 p00 p01 p02 p10 p11 p12 p20 p21 p22 : ℝ)
    (h00 : x00 ≤ p00) (h01 : x01 ≤ p01) (h02 : x02 ≤ p02) (h10 : x10 ≤ p10) (h11 : x11 ≤ p11)
    (h12 : x12 ≤ p12) (h20 : x20 ≤ p20) (h21 : x21 ≤ p21) (h22 : x22 ≤ p22)
    (hs : p00 + p01 + p02 + p10 + p11 + p12 + p20 + p21 + p22 -
      (x00 + x01 + x02 + x10 + x11 + x12 + x20 + x21 + x22) = 0) :
    x00 = p00 ∧ x01 = p01 ∧ x02 = p02 ∧ x10 = p10 ∧ x11 = p11 ∧ x12 = p12 ∧ x20 = p20 ∧ x21 = p21 ∧
      x22 = p22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Case 3**, equality: `D = (S/9) J` and `u_k v_l = P_kl` for all `k, l`. -/
theorem Good.case3_eq (h : c.Good) (s : ℝ) (hs2 : s ^ 2 = 2) (hs : 1414 / 1000 < s) (hS : 0 < c.S)
    (h59 : 59 * c.S ≤ 200 * c.P) (heq : 4 * (c.SA * c.SB) = (c.S - (3 - 2 * s) * c.P) ^ 2) :
    (c.D00 = c.S / 9 ∧ c.D01 = c.S / 9 ∧ c.D02 = c.S / 9 ∧ c.D10 = c.S / 9 ∧ c.D11 = c.S / 9 ∧
      c.D12 = c.S / 9 ∧ c.D20 = c.S / 9 ∧ c.D21 = c.S / 9 ∧ c.D22 = c.S / 9) ∧
    (c.u0 * c.v0 = c.P00 ∧ c.u0 * c.v1 = c.P01 ∧ c.u0 * c.v2 = c.P02 ∧ c.u1 * c.v0 = c.P10 ∧
      c.u1 * c.v1 = c.P11 ∧ c.u1 * c.v2 = c.P12 ∧ c.u2 * c.v0 = c.P20 ∧ c.u2 * c.v1 = c.P21 ∧
      c.u2 * c.v2 = c.P22) := by
  have key := h.case3 s hs2
  have h3P := h.three_P_le
  have hsp := h.sumPC_sub_nonneg
  have hR : 0 ≤ c.rowDev := by simp only [rowDev]; positivity
  have hC : 0 ≤ c.colDev := by simp only [colDev]; positivity
  have hδ0 : 0 ≤ c.S / 3 - c.P := by linarith
  have hK := K_pos s c.S (c.S / 3 - c.P) hs hS hδ0 (by linarith)
  have hδK := mul_nonneg hδ0 hK.le
  have hP3 : c.S / 3 - c.P = 0 := by
    rcases mul_eq_zero.1 (by linarith : (c.S / 3 - c.P) *
        ((4 * s - 16 / 3) * c.S + ((3 - 2 * s) ^ 2 - 8) * (c.S / 3 - c.P)) = 0) with h' | h'
    · exact h'
    · linarith
  have hR0 : c.rowDev = 0 := by linarith
  have hC0 : c.colDev = 0 := by linarith
  have hS0 : c.sumPC - c.SA * c.SB = 0 := by linarith
  simp only [rowDev, colDev] at hR0 hC0
  obtain ⟨r0, r1', -⟩ := sq3_zero _ _ _ hR0
  obtain ⟨c0, c1, -⟩ := sq3_zero _ _ _ hC0
  obtain ⟨hq0, hq1, hq2, hr1, hr2⟩ := h.perm
  obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22⟩ := h.ptol
  simp only [P, q0, q1, q2, r1, r2] at hq0 hq1 hq2 hr1 hr2 hP3
  simp only [sumPC, SA, SB] at hS0
  refine ⟨lin_solve _ _ _ _ _ _ _ _ _ c.S rfl r0 r1' c0 c1 hP3 hq0 hq1 hq2 hr1 hr2,
    uv_solve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p00 p01 p02 p10 p11 p12 p20 p21 p22 (by linarith)⟩

end Cfg

end PtolCAT0.SixPtB
