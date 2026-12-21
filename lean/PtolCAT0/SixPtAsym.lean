import PtolCAT0.Spec15
import PtolCAT0.SixPtA

/-!
# Theorem 3.1(2): the asymptotic `1/2` bound

From the coefficient form of the `c₂` bound (`SixPtA.sixpt_coeff`),
`S_AB − S_AA − S_BB ≥ ∑_m D_mm (1 − g(c_k) − g(c_l))` (`{k, l} = {0,1,2} ∖ {m}`, `c_k` the odd permutation sums,
`g(c) = P_min/(P_min + c)` if `c > P_min` and `1/2` otherwise). If every `c_k ≤ (1/2 + δ) S_AB`, then for each `m`
the other two odd sums `a ≥ b` have `a + b = S_AB − c_m ≥ (1/2 − δ) S_AB`, so `a ≥ (1 − 2δ) S_AB/4`; with
`g(a) ≤ P_min/a` (`gP_le_div`) and `g(b) ≤ 1/2` this gives `g(a) + g(b) ≤ 1/2 + (4/(1 − 2δ)) P_min/S_AB`
(`gP_pair`). Since `D_mm ≥ 0` and `∑ D_mm = P_min`, the explicit bound follows (`thm_sixpt_asym`); if `S_AB = 0`,
then `3 P_min ≤ ∑ c_k = 0`. The sequence form (`thm_sixpt_asym_lim`) takes `δ = 1/4`, `C = 8`.
-/

namespace PtolCAT0

namespace SixPtAsym

open SixPtA

/-- `g(a) ≤ P/a` for `P ≥ 0` and `a > 0`. -/
theorem gP_le_div {P a : ℝ} (hP : 0 ≤ P) (ha : 0 < a) : gP P a ≤ P / a := by
  unfold gP
  split_ifs with h
  · exact div_le_div_of_nonneg_left hP ha (by linarith)
  · rw [le_div_iff₀ ha]
    linarith [not_lt.mp h]

/-- If `a + b + c = S > 0` and `c ≤ (1/2 + δ) S`, then `g(a) + g(b) ≤ 1/2 + (4/(1 − 2δ)) P/S`. -/
theorem gP_pair {P S δ a b c : ℝ} (hP : 0 ≤ P) (hS : 0 < S) (hδ : δ < 1 / 2) (habc : a + b + c = S)
    (hc : c ≤ (1 / 2 + δ) * S) : gP P a + gP P b ≤ 1 / 2 + 4 / (1 - 2 * δ) * (P / S) := by
  have hq : 0 < 1 - 2 * δ := by linarith
  have key : ∀ x y : ℝ, y ≤ x → x + y + c = S → gP P x + gP P y ≤ 1 / 2 + 4 / (1 - 2 * δ) * (P / S) := by
    intro x y hyx hxy
    have hx' : (1 - 2 * δ) * S / 4 ≤ x := by nlinarith
    have hpos : 0 < (1 - 2 * δ) * S / 4 := by positivity
    have hx0 : 0 < x := lt_of_lt_of_le hpos hx'
    have h1 : gP P x ≤ 4 / (1 - 2 * δ) * (P / S) :=
      calc gP P x ≤ P / x := gP_le_div hP hx0
        _ ≤ P / ((1 - 2 * δ) * S / 4) := div_le_div_of_nonneg_left hP hpos hx'
        _ = 4 / (1 - 2 * δ) * (P / S) := by
          field_simp
    have h2 := gP_le_half (c := y) hP
    linarith
  rcases le_total b a with hba | hab
  · exact key a b hba habc
  · have h := key b a hab (by linarith)
    linarith

end SixPtAsym

open SixPtA SixPtAsym

/-- **Theorem 3.1(2)**, the asymptotic `1/2` bound in explicit form. -/
theorem thm_sixpt_asym : stmt_thm_sixpt_asym := by
  intro d hd hP hmin δ hδ0 hδ hmax
  have hcoeff := sixpt_coeff hd hP hmin
  have hle := sixpt_le hd hP hmin
  have hP0 := Pperm_one_nonneg hd
  have hP1 := Pperm_one d
  have hsum := sum_oddSum d
  rw [Fin.sum_univ_three] at hsum
  have ho : ∀ k, oddSum d k ≤ (1 / 2 + δ) * SAB d := fun k => by
    rw [oddSum_eq_Pperm]
    exact hmax _
  have hoP : ∀ k, Pperm d 1 ≤ oddSum d k := fun k => by
    rw [oddSum_eq_Pperm]
    exact hmin _
  have h0 := hoP 0
  have h1 := hoP 1
  have h2 := hoP 2
  rcases eq_or_lt_of_le (show 0 ≤ SAB d by linarith) with hS0 | hS
  · have hz : Pperm d 1 = 0 := by linarith
    rw [hz, mul_zero]
    linarith
  · set P := Pperm d 1 with hPdef
    set κ := 1 / 2 - 4 / (1 - 2 * δ) * (P / SAB d) with hκ
    have c0 := gP_pair hP0 hS hδ (show oddSum d 1 + oddSum d 2 + oddSum d 0 = SAB d by linarith) (ho 0)
    have c1 := gP_pair hP0 hS hδ (show oddSum d 0 + oddSum d 2 + oddSum d 1 = SAB d by linarith) (ho 1)
    have c2 := gP_pair hP0 hS hδ (show oddSum d 0 + oddSum d 1 + oddSum d 2 = SAB d by linarith) (ho 2)
    simp only [Fin.sum_univ_three] at hcoeff
    have hx0 : 0 ≤ Dm d 0 0 := dist_nonneg hd _ _
    have hx1 : 0 ≤ Dm d 1 1 := dist_nonneg hd _ _
    have hx2 : 0 ≤ Dm d 2 2 := dist_nonneg hd _ _
    have t0 : Dm d 0 0 * κ ≤ Dm d 0 0 * (1 - (gP P (oddSum d 0) + gP P (oddSum d 1) + gP P (oddSum d 2)) +
        gP P (oddSum d 0)) := mul_le_mul_of_nonneg_left (by linarith) hx0
    have t1 : Dm d 1 1 * κ ≤ Dm d 1 1 * (1 - (gP P (oddSum d 0) + gP P (oddSum d 1) + gP P (oddSum d 2)) +
        gP P (oddSum d 1)) := mul_le_mul_of_nonneg_left (by linarith) hx1
    have t2 : Dm d 2 2 * κ ≤ Dm d 2 2 * (1 - (gP P (oddSum d 0) + gP P (oddSum d 1) + gP P (oddSum d 2)) +
        gP P (oddSum d 2)) := mul_le_mul_of_nonneg_left (by linarith) hx2
    have e : κ * P = Dm d 0 0 * κ + Dm d 1 1 * κ + Dm d 2 2 * κ := by
      rw [hP1]
      ring
    show SAB d - SAA d - SBB d ≥ κ * P
    linarith

/-- **Theorem 3.1(2)**, the asymptotic `1/2` bound along sequences, with `C = 8`. -/
theorem thm_sixpt_asym_lim : stmt_thm_sixpt_asym_lim := by
  intro d hd hP hmin _hlim hmax
  refine ⟨8, ?_⟩
  filter_upwards [hmax (1 / 4) (by norm_num)] with n hn
  have h := thm_sixpt_asym (d n) (hd n) (hP n) (hmin n) (1 / 4) (by norm_num) (by norm_num) hn
  have e : (4 : ℝ) / (1 - 2 * (1 / 4)) = 8 := by norm_num
  rw [e] at h
  exact h

end PtolCAT0
