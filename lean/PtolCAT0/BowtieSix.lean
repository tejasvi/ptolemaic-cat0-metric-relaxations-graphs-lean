import PtolCAT0.SixPtA
/-!
# Six-point inputs for Theorem 5.1

For a six-point Ptolemaic pseudometric whose identity permutation attains `P_min`:
* `oddSum_add_le`: every odd permutation sum `c_m` satisfies `c_m + S_AA ≤ S_AB` and `c_m + S_BB ≤ S_AB`
  (summing the triangle inequalities `d(a_i, a_j) ≤ D_{i,π(k)} + D_{j,π(k)}` omits `P_π`);
* `pair_le`: `P/(P + a) + P/(P + b) ≤ 1/2 + P/(a + b)` for `a, b ≥ P > 0` (as `(a − P)(b − P) ≥ 0`);
* `sixpt_conv`: if `P_min > 0` and every `c_m ≤ L < S_AB`, then
  `P_min (1/2 − P_min/(S_AB − L)) ≤ S_AB − S_AA − S_BB` (eq. (sixpt-conv) of Theorem 3.1, through the
  coefficients `1 − g(c_k) − g(c_l)` of `SixPtA.sixpt_coeff`, with `c_k + c_l = S_AB − c_m ≥ S_AB − L`).
-/

namespace PtolCAT0

open Finset SixPtA

namespace BowtieSix

variable {d : Six → Six → ℝ}

/-- `c_m + S_AA ≤ S_AB` and `c_m + S_BB ≤ S_AB` for the odd permutation sums `c_m`. -/
theorem oddSum_add_le (hd : IsPseudometric d) (m : Fin 3) :
    oddSum d m + SAA d ≤ SAB d ∧ oddSum d m + SBB d ≤ SAB d := by
  have htA : ∀ i j k : Fin 3, d (Sum.inl i) (Sum.inl j) ≤ Dm d i k + Dm d j k := fun i j k => by
    have h := hd.2.2 (Sum.inl i) (Sum.inr k) (Sum.inl j)
    rw [hd.2.1 (Sum.inr k) (Sum.inl j)] at h
    exact h
  have htB : ∀ i j k : Fin 3, d (Sum.inr i) (Sum.inr j) ≤ Dm d k i + Dm d k j := fun i j k => by
    have h := hd.2.2 (Sum.inr i) (Sum.inl k) (Sum.inr j)
    rw [hd.2.1 (Sum.inr i) (Sum.inl k)] at h
    exact h
  fin_cases m
  · have a1 := htA 0 1 1
    have a2 := htA 0 2 2
    have a3 := htA 1 2 0
    have b1 := htB 0 1 1
    have b2 := htB 0 2 2
    have b3 := htB 1 2 0
    simp [oddSum, Bk, SAA, SBB, SAB, Fin.sum_univ_three]
    constructor <;> linarith
  · have a1 := htA 0 1 0
    have a2 := htA 0 2 1
    have a3 := htA 1 2 2
    have b1 := htB 0 1 0
    have b2 := htB 0 2 1
    have b3 := htB 1 2 2
    simp [oddSum, Bk, SAA, SBB, SAB, Fin.sum_univ_three]
    constructor <;> linarith
  · have a1 := htA 0 1 2
    have a2 := htA 0 2 0
    have a3 := htA 1 2 1
    have b1 := htB 0 1 2
    have b2 := htB 0 2 0
    have b3 := htB 1 2 1
    simp [oddSum, Bk, SAA, SBB, SAB, Fin.sum_univ_three]
    constructor <;> linarith

/-- `P/(P + a) + P/(P + b) ≤ 1/2 + P/(a + b)` for `a, b ≥ P > 0`. -/
theorem pair_le {P a b : ℝ} (hP : 0 < P) (ha : P ≤ a) (hb : P ≤ b) :
    P / (P + a) + P / (P + b) ≤ 1 / 2 + P / (a + b) := by
  have h1 : 0 < P + a := by linarith
  have h2 : 0 < P + b := by linarith
  have h3 : 0 < a + b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ two_ne_zero h3.ne', div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (show 0 ≤ 2 * P + a + b by linarith)]

theorem gP_eq {P c : ℝ} (hP : 0 < P) (hc : P ≤ c) : gP P c = P / (P + c) := by
  unfold gP
  split_ifs with h
  · rfl
  · have hcP : c = P := le_antisymm (not_lt.mp h) hc
    rw [hcP, show P + P = P * 2 by ring, div_mul_eq_div_div, div_self hP.ne']

/-- **Eq. (sixpt-conv)**: `P_min (1/2 − P_min/(S_AB − L)) ≤ S_AB − S_AA − S_BB` if every odd permutation
sum is at most `L < S_AB`. -/
theorem sixpt_conv (hd : IsPseudometric d) (hP : IsPtolemaic d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p)
    (hpos : 0 < Pperm d 1) {L : ℝ} (hL : ∀ m, oddSum d m ≤ L) (hLS : L < SAB d) :
    Pperm d 1 * (1 / 2 - Pperm d 1 / (SAB d - L)) ≤ SAB d - SAA d - SBB d := by
  have hcoeff := sixpt_coeff hd hP hmin
  have hsum := sum_oddSum d
  have hP1 := Pperm_one d
  have ho : ∀ m, Pperm d 1 ≤ oddSum d m := fun m => by
    rw [oddSum_eq_Pperm]
    exact hmin _
  set P := Pperm d 1 with hPdef
  have hg : ∀ m, gP P (oddSum d m) = P / (P + oddSum d m) := fun m => gP_eq hpos (ho m)
  rw [Fin.sum_univ_three] at hsum
  have key : ∀ a b c : ℝ, a + b + c = SAB d → c ≤ L → P ≤ a → P ≤ b →
      P / (P + a) + P / (P + b) ≤ 1 / 2 + P / (SAB d - L) := by
    intro a b c habc hc ha hb
    have h1 := pair_le hpos ha hb
    have h2 : P / (a + b) ≤ P / (SAB d - L) :=
      div_le_div_of_nonneg_left hpos.le (by linarith) (by linarith)
    linarith
  have c0 := key (oddSum d 1) (oddSum d 2) (oddSum d 0) (by linarith) (hL 0) (ho 1) (ho 2)
  have c1 := key (oddSum d 0) (oddSum d 2) (oddSum d 1) (by linarith) (hL 1) (ho 0) (ho 2)
  have c2 := key (oddSum d 0) (oddSum d 1) (oddSum d 2) (by linarith) (hL 2) (ho 0) (ho 1)
  simp only [Fin.sum_univ_three, hg] at hcoeff
  set μ := 1 / 2 - P / (SAB d - L) with hμ
  have hx0 : 0 ≤ Dm d 0 0 := dist_nonneg hd _ _
  have hx1 : 0 ≤ Dm d 1 1 := dist_nonneg hd _ _
  have hx2 : 0 ≤ Dm d 2 2 := dist_nonneg hd _ _
  have t0 := mul_le_mul_of_nonneg_left (show μ ≤ 1 - (P / (P + oddSum d 0) + P / (P + oddSum d 1) +
    P / (P + oddSum d 2)) + P / (P + oddSum d 0) by linarith) hx0
  have t1 := mul_le_mul_of_nonneg_left (show μ ≤ 1 - (P / (P + oddSum d 0) + P / (P + oddSum d 1) +
    P / (P + oddSum d 2)) + P / (P + oddSum d 1) by linarith) hx1
  have t2 := mul_le_mul_of_nonneg_left (show μ ≤ 1 - (P / (P + oddSum d 0) + P / (P + oddSum d 1) +
    P / (P + oddSum d 2)) + P / (P + oddSum d 2) by linarith) hx2
  have e : P * μ = Dm d 0 0 * μ + Dm d 1 1 * μ + Dm d 2 2 * μ := by rw [hP1]; ring
  linarith

end BowtieSix

end PtolCAT0
