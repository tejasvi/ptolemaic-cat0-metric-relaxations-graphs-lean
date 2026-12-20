import PtolCAT0.SixPtBCert
import PtolCAT0.Spec

/-!
# Six-point configurations in coordinates

A configuration consists of the nine cross distances `D_ik = d(a_i, b_k)` and the six side distances
`u_k = d(a_i, a_j)`, `v_k = d(b_i, b_j)` (`{i, j} = {0, 1, 2} ∖ {k}`). `Cfg.Good` collects the consequences of
the pseudometric and Ptolemy axioms used below, together with the minimality of the identity permutation sum
`P`. This file proves the per-edge bounds, `S_AA + S_BB ≤ S_AB`, and the two elementary cases of the global
bound `S_AA + S_BB ≤ S_AB − (9/50) P`: (Case 1) some permutation sum is at least `S/2 + (9/100) P`;
(Case 2) `20 P ≤ 3 S` and every transposition sum is at most `S/2 + (9/100) P`.
-/

namespace PtolCAT0.SixPtB

/-- Coordinates of a six-point configuration: `Dik = d(a_i, b_k)`, `u_k = d(a_i, a_j)`, `v_k = d(b_i, b_j)`
for `{i, j} = {0, 1, 2} ∖ {k}`. -/
structure Cfg where
  D00 : ℝ
  D01 : ℝ
  D02 : ℝ
  D10 : ℝ
  D11 : ℝ
  D12 : ℝ
  D20 : ℝ
  D21 : ℝ
  D22 : ℝ
  u0 : ℝ
  u1 : ℝ
  u2 : ℝ
  v0 : ℝ
  v1 : ℝ
  v2 : ℝ

namespace Cfg

variable (c : Cfg)

/-- `S_AB`. -/
def S : ℝ := c.D00 + c.D01 + c.D02 + c.D10 + c.D11 + c.D12 + c.D20 + c.D21 + c.D22
/-- The identity permutation sum. -/
def P : ℝ := c.D00 + c.D11 + c.D22
/-- `S_AA`. -/
def SA : ℝ := c.u0 + c.u1 + c.u2
/-- `S_BB`. -/
def SB : ℝ := c.v0 + c.v1 + c.v2
/-- The permutation sum of the transposition fixing `0`. -/
def q0 : ℝ := c.D00 + c.D12 + c.D21
/-- The permutation sum of the transposition fixing `1`. -/
def q1 : ℝ := c.D11 + c.D02 + c.D20
/-- The permutation sum of the transposition fixing `2`. -/
def q2 : ℝ := c.D22 + c.D01 + c.D10
/-- The permutation sum of the 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
def r1 : ℝ := c.D01 + c.D12 + c.D20
/-- The permutation sum of the 3-cycle `0 ↦ 2 ↦ 1 ↦ 0`. -/
def r2 : ℝ := c.D02 + c.D10 + c.D21
/-- The permanent minor `P_00`. -/
def P00 : ℝ := c.D11 * c.D22 + c.D12 * c.D21
/-- The permanent minor `P_01`. -/
def P01 : ℝ := c.D10 * c.D22 + c.D12 * c.D20
/-- The permanent minor `P_02`. -/
def P02 : ℝ := c.D10 * c.D21 + c.D11 * c.D20
/-- The permanent minor `P_10`. -/
def P10 : ℝ := c.D01 * c.D22 + c.D02 * c.D21
/-- The permanent minor `P_11`. -/
def P11 : ℝ := c.D00 * c.D22 + c.D02 * c.D20
/-- The permanent minor `P_12`. -/
def P12 : ℝ := c.D00 * c.D21 + c.D01 * c.D20
/-- The permanent minor `P_20`. -/
def P20 : ℝ := c.D01 * c.D12 + c.D02 * c.D11
/-- The permanent minor `P_21`. -/
def P21 : ℝ := c.D00 * c.D12 + c.D02 * c.D10
/-- The permanent minor `P_22`. -/
def P22 : ℝ := c.D00 * c.D11 + c.D01 * c.D10

/-- The facts about a configuration used below. -/
structure Good : Prop where
  nnD : 0 ≤ c.D00 ∧ 0 ≤ c.D01 ∧ 0 ≤ c.D02 ∧ 0 ≤ c.D10 ∧ 0 ≤ c.D11 ∧ 0 ≤ c.D12 ∧ 0 ≤ c.D20 ∧ 0 ≤ c.D21 ∧
    0 ≤ c.D22
  nnuv : 0 ≤ c.u0 ∧ 0 ≤ c.u1 ∧ 0 ≤ c.u2 ∧ 0 ≤ c.v0 ∧ 0 ≤ c.v1 ∧ 0 ≤ c.v2
  perm : c.P ≤ c.q0 ∧ c.P ≤ c.q1 ∧ c.P ≤ c.q2 ∧ c.P ≤ c.r1 ∧ c.P ≤ c.r2
  triu : c.u0 ≤ c.D10 + c.D20 ∧ c.u0 ≤ c.D11 + c.D21 ∧ c.u0 ≤ c.D12 + c.D22 ∧
    c.u1 ≤ c.D00 + c.D20 ∧ c.u1 ≤ c.D01 + c.D21 ∧ c.u1 ≤ c.D02 + c.D22 ∧
    c.u2 ≤ c.D00 + c.D10 ∧ c.u2 ≤ c.D01 + c.D11 ∧ c.u2 ≤ c.D02 + c.D12
  triv : c.v0 ≤ c.D01 + c.D02 ∧ c.v0 ≤ c.D11 + c.D12 ∧ c.v0 ≤ c.D21 + c.D22 ∧
    c.v1 ≤ c.D00 + c.D02 ∧ c.v1 ≤ c.D10 + c.D12 ∧ c.v1 ≤ c.D20 + c.D22 ∧
    c.v2 ≤ c.D00 + c.D01 ∧ c.v2 ≤ c.D10 + c.D11 ∧ c.v2 ≤ c.D20 + c.D21
  ptol : c.u0 * c.v0 ≤ c.P00 ∧ c.u0 * c.v1 ≤ c.P01 ∧ c.u0 * c.v2 ≤ c.P02 ∧
    c.u1 * c.v0 ≤ c.P10 ∧ c.u1 * c.v1 ≤ c.P11 ∧ c.u1 * c.v2 ≤ c.P12 ∧
    c.u2 * c.v0 ≤ c.P20 ∧ c.u2 * c.v1 ≤ c.P21 ∧ c.u2 * c.v2 ≤ c.P22

end Cfg

/-! ### Elementary inequalities -/

/-- The per-edge bound: if `0 ≤ A ≤ B`, `u, v ≤ (A + B)/2` and `4uv ≤ A² + B²`, then
`(A + B)(u + v − B) ≤ A²` and `2(u + v − B) ≤ A`. -/
theorem perk (A B u v : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) (h2u : 2 * u ≤ A + B)
    (h2v : 2 * v ≤ A + B) (h4 : 4 * (u * v) ≤ A ^ 2 + B ^ 2) :
    (A + B) * (u + v - B) ≤ A ^ 2 ∧ 2 * (u + v - B) ≤ A := by
  have k1 : (A + B) * (u + v - B) ≤ A ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2u) (sub_nonneg.2 h2v)]
  refine ⟨k1, ?_⟩
  rcases eq_or_lt_of_le (add_nonneg hA (hA.trans hAB)) with h0 | h0
  · linarith
  · nlinarith [mul_nonneg hA (sub_nonneg.2 hAB)]

/-- `2 √(xy) ≤ K` from `4xy ≤ K²`. -/
theorem two_sqrt_le {x y K : ℝ} (hK : 0 ≤ K) (h : 4 * (x * y) ≤ K ^ 2) : 2 * Real.sqrt (x * y) ≤ K := by
  have : Real.sqrt (x * y) ≤ K / 2 := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  linarith

/-- AM–GM: `2 √(xy) ≤ x + y`. -/
theorem two_sqrt_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 2 * Real.sqrt (x * y) ≤ x + y :=
  two_sqrt_le (by linarith) (by nlinarith [sq_nonneg (x - y)])

theorem pair_w (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < m) (hab : 373 * m ≤ 300 * (a + b)) :
    m / (a + 2 * m) + m / (b + 2 * m) ≤ 1573 / 1946 := by
  have h1 : 0 < a + 2 * m := by linarith
  have h2 : 0 < b + 2 * m := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_le_iff₀ (mul_pos h1 h2)]
  nlinarith [mul_nonneg ha hb]

/-- From `(x − B)(a + 2m) ≤ A m` with `a + 2m > 0`: `x − B ≤ A · m/(a + 2m)`. -/
theorem le_mul_w {x A a m : ℝ} (h1 : 0 < a + 2 * m) (h : x * (a + 2 * m) ≤ A * m) :
    x ≤ A * (m / (a + 2 * m)) := by
  have hw : m / (a + 2 * m) * (a + 2 * m) = m := div_mul_cancel₀ m h1.ne'
  refine le_of_mul_le_mul_right ?_ h1
  rw [mul_assoc, hw]; exact h

theorem ek (X A B d m : ℝ) (hm : m = d + A) (k1 : (A + B) * X ≤ A ^ 2) (k2 : 2 * X ≤ A) (hd : 0 ≤ d) :
    X * ((B - A) + 2 * m) ≤ A * m := by
  subst hm; nlinarith [mul_le_mul_of_nonneg_right k2 hd]

theorem wsum (d0 d1 d2 w0 w1 w2 K : ℝ) (h0 : 0 ≤ d0) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (g12 : w1 + w2 ≤ K)
    (g02 : w0 + w2 ≤ K) (g01 : w0 + w1 ≤ K) :
    (d1 + d2) * w0 + (d0 + d2) * w1 + (d0 + d1) * w2 ≤ K * (d0 + d1 + d2) := by
  nlinarith [mul_le_mul_of_nonneg_left g12 h0, mul_le_mul_of_nonneg_left g02 h1,
    mul_le_mul_of_nonneg_left g01 h2]

namespace Cfg

variable {c : Cfg}

/-- The per-edge bounds for `k = 0, 1, 2`. -/
theorem Good.perk3 (h : c.Good) :
    ((c.D11 + c.D22 + (c.D12 + c.D21)) * (c.u0 + c.v0 - (c.D12 + c.D21)) ≤ (c.D11 + c.D22) ^ 2 ∧
      2 * (c.u0 + c.v0 - (c.D12 + c.D21)) ≤ c.D11 + c.D22) ∧
    ((c.D00 + c.D22 + (c.D02 + c.D20)) * (c.u1 + c.v1 - (c.D02 + c.D20)) ≤ (c.D00 + c.D22) ^ 2 ∧
      2 * (c.u1 + c.v1 - (c.D02 + c.D20)) ≤ c.D00 + c.D22) ∧
    ((c.D00 + c.D11 + (c.D01 + c.D10)) * (c.u2 + c.v2 - (c.D01 + c.D10)) ≤ (c.D00 + c.D11) ^ 2 ∧
      2 * (c.u2 + c.v2 - (c.D01 + c.D10)) ≤ c.D00 + c.D11) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h.nnD
  obtain ⟨hq0, hq1, hq2, -, -⟩ := h.perm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.triu
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h.triv
  obtain ⟨p00, -, -, -, p11, -, -, -, p22⟩ := h.ptol
  simp only [P, q0, q1, q2, P00, P11, P22] at hq0 hq1 hq2 p00 p11 p22
  refine ⟨perk _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) ?_,
    perk _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) ?_,
    perk _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) ?_⟩
  · nlinarith [sq_nonneg (c.D11 - c.D22), sq_nonneg (c.D12 - c.D21)]
  · nlinarith [sq_nonneg (c.D00 - c.D22), sq_nonneg (c.D02 - c.D20)]
  · nlinarith [sq_nonneg (c.D00 - c.D11), sq_nonneg (c.D01 - c.D10)]

/-- `S_AA + S_BB ≤ S_AB`. -/
theorem Good.sum_le (h : c.Good) : c.SA + c.SB ≤ c.S := by
  obtain ⟨⟨-, k0⟩, ⟨-, k1⟩, ⟨-, k2⟩⟩ := h.perk3
  simp only [SA, SB, S]
  linarith

theorem Good.S_nonneg (h : c.Good) : 0 ≤ c.S := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h.nnD
  simp only [S]; linarith

theorem Good.SA_nonneg (h : c.Good) : 0 ≤ c.SA := by
  obtain ⟨hu0, hu1, hu2, -, -, -⟩ := h.nnuv
  simp only [SA]; linarith

theorem Good.SB_nonneg (h : c.Good) : 0 ≤ c.SB := by
  obtain ⟨-, -, -, hv0, hv1, hv2⟩ := h.nnuv
  simp only [SB]; linarith

/-- `3P ≤ S`. -/
theorem Good.three_P_le (h : c.Good) : 3 * c.P ≤ c.S := by
  obtain ⟨-, -, -, hr1, hr2⟩ := h.perm
  simp only [P, r1, r2, S] at *
  linarith

/-- **Case 1.** If some permutation sum `p` satisfies `100 p ≥ 50 S + 9 P`, then `S_AA + S_BB ≤ S − (9/50) P`. -/
theorem Good.case1 (h : c.Good)
    (hp : 50 * c.S + 9 * c.P ≤ 100 * c.P ∨ 50 * c.S + 9 * c.P ≤ 100 * c.q0 ∨
      50 * c.S + 9 * c.P ≤ 100 * c.q1 ∨ 50 * c.S + 9 * c.P ≤ 100 * c.q2 ∨
      50 * c.S + 9 * c.P ≤ 100 * c.r1 ∨ 50 * c.S + 9 * c.P ≤ 100 * c.r2) :
    c.SA + c.SB ≤ c.S - 9 / 50 * c.P := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.triu
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h.triv
  simp only [SA, SB, S, P, q0, q1, q2, r1, r2] at hp ⊢
  rcases hp with hp | hp | hp | hp | hp | hp <;> linarith

/-- **Case 2.** If `0 < P`, `20 P ≤ 3 S` and every transposition sum is at most `S/2 + (9/100) P`, then
`S_AA + S_BB ≤ S − (373/1946) P`. -/
theorem Good.case2 (h : c.Good) (hP : 0 < c.P) (h20 : 20 * c.P ≤ 3 * c.S)
    (h0 : 100 * c.q0 ≤ 50 * c.S + 9 * c.P) (h1 : 100 * c.q1 ≤ 50 * c.S + 9 * c.P)
    (h2 : 100 * c.q2 ≤ 50 * c.S + 9 * c.P) : c.SA + c.SB ≤ c.S - 373 / 1946 * c.P := by
  obtain ⟨⟨k01, k02⟩, ⟨k11, k12⟩, ⟨k21, k22⟩⟩ := h.perk3
  obtain ⟨h00, -, -, -, h11, -, -, -, h22⟩ := h.nnD
  obtain ⟨hq0, hq1, hq2, -, -⟩ := h.perm
  simp only [SA, SB, S, P, q0, q1, q2] at *
  have e0 := ek _ _ _ _ (c.D00 + c.D11 + c.D22) (by ring) k01 k02 h00
  have e1 := ek _ _ _ _ (c.D00 + c.D11 + c.D22) (by ring) k11 k12 h11
  have e2 := ek _ _ _ _ (c.D00 + c.D11 + c.D22) (by ring) k21 k22 h22
  have f0 := le_mul_w (by linarith) e0
  have f1 := le_mul_w (by linarith) e1
  have f2 := le_mul_w (by linarith) e2
  have g12 := pair_w _ _ _ (by linarith) (by linarith) hP (by linarith : 373 * (c.D00 + c.D11 + c.D22) ≤
    300 * ((c.D02 + c.D20 - (c.D00 + c.D22)) + (c.D01 + c.D10 - (c.D00 + c.D11))))
  have g02 := pair_w _ _ _ (by linarith) (by linarith) hP (by linarith : 373 * (c.D00 + c.D11 + c.D22) ≤
    300 * ((c.D12 + c.D21 - (c.D11 + c.D22)) + (c.D01 + c.D10 - (c.D00 + c.D11))))
  have g01 := pair_w _ _ _ (by linarith) (by linarith) hP (by linarith : 373 * (c.D00 + c.D11 + c.D22) ≤
    300 * ((c.D12 + c.D21 - (c.D11 + c.D22)) + (c.D02 + c.D20 - (c.D00 + c.D22))))
  have hw := wsum _ _ _ _ _ _ _ h00 h11 h22 g12 g02 g01
  linarith

end Cfg

end PtolCAT0.SixPtB
