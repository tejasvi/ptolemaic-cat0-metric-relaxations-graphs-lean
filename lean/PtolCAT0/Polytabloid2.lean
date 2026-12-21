import PtolCAT0.Polytabloid1
import PtolCAT0.Sqrt2Ptol
/-!
# Theorem 6.1(2), the parts not involving CAT(0) spaces

With `m = n − k` and `δ(i) = (1 − f(i))/2`, the positive values of `d₀` have ratio at most `4/3 < √2`
(`aspect_gen`): for `0 < i < m`, `δ(i) ≤ (1 + 1/m)/2`; for `m ≥ 7`, every positive value is at least `(1 − 1/m)/2`;
for `m ∈ {5, 6}`, every positive value with index `≤ m − 2` is at least `9/20` (odd index: `δ ≥ 1/2`; even index `i`:
`C(m, i) ≥ C(m, 2) ≥ 10`, `choose_two_le`), and the index `m − 1` occurs only when it is odd. In cases (a)–(c) the
index `m` occurs only for `n = 2k`, `k` even, where `δ(m) = 0`. The case `J(4, 2)` (`δ = (0, 3/4, 0)`) is direct.
Theorem 2.2(1) (`thm_sqrt2_ptol`) then makes `d₀` Ptolemaic; with negative type, `Cq(d₀) = 1` and the edge sum from
part (1), `κ_{P,neg} ≥ (s²/4) C(n, k−1)`, and the hierarchy gives the equalities.
-/

namespace PtolCAT0

open Finset KJnKComb

namespace Polytab

/-- `C(m, 2) ≤ C(m, j)` for `2 ≤ j ≤ m − 2`. -/
theorem choose_two_le : ∀ {m j : ℕ}, 2 ≤ j → j + 2 ≤ m → m.choose 2 ≤ m.choose j := by
  intro m
  induction m with
  | zero => intro j _ h; omega
  | succ m ih =>
    intro j hj hjm
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases Nat.lt_or_ge j' 2 with h1 | h1
    · have e : j' = 1 := by omega
      subst e
      exact le_rfl
    · have e1 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ' m 1
      have e2 : (m + 1).choose (j' + 1) = m.choose j' + m.choose (j' + 1) := Nat.choose_succ_succ' m j'
      have h2 := ih h1 (by omega)
      have h3 := le_choose_of_lt (m := m) (i := j' + 1) (by omega) (by omega)
      rw [e1, e2, Nat.choose_one_right]
      omega

theorem delta_odd {m j : ℕ} (ho : Odd j) : 1 / 2 ≤ (1 - fval m j) / 2 := by
  have : 0 ≤ 1 / (m.choose j : ℝ) := by positivity
  rw [fval, ho.neg_one_pow, neg_div]
  linarith

theorem delta_mid {m j : ℕ} (hm : 5 ≤ m) (hj1 : 1 ≤ j) (hj2 : j + 2 ≤ m) : 9 / 20 ≤ (1 - fval m j) / 2 := by
  rcases Nat.even_or_odd j with he | ho
  · have hC : 10 ≤ m.choose j := by
      have h10 : Nat.choose 5 2 = 10 := by decide
      have := Nat.choose_le_choose 2 hm
      have h2 : 2 ≤ j := by
        obtain ⟨t, ht⟩ := he
        omega
      have := choose_two_le h2 hj2
      omega
    have hC' : (10 : ℝ) ≤ m.choose j := by exact_mod_cast hC
    have hinv : 1 / (m.choose j : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hC'
    rw [fval, he.neg_one_pow]
    linarith
  · have := delta_odd (m := m) ho
    linarith

/-- **The aspect bound** `δ(i) ≤ (4/3) δ(j)` for `δ(j) > 0`, under the hypotheses extracted from (a)–(c). -/
theorem aspect_gen {m k i j : ℕ} (hm5 : 5 ≤ m) (hkm : k ≤ m) (hi : i ≤ k) (hj : j ≤ k) (P2 : k = m → Even m)
    (P3 : m ≤ 6 → j + 1 = m → Odd j) (hpos : 0 < (1 - fval m j) / 2) :
    (1 - fval m i) / 2 ≤ 4 / 3 * ((1 - fval m j) / 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmm : 0 ≤ 1 / (m : ℝ) := by positivity
  have hfm : ∀ x, x = m → x ≤ k → fval m x = 1 := by
    intro x hx hxk
    have he := P2 (by omega)
    rw [hx, fval_self, he.neg_one_pow]
  have hj1 : 1 ≤ j := by
    by_contra h
    have h0 : j = 0 := by omega
    rw [h0, fval_zero] at hpos
    linarith
  have hjm : j < m := by
    by_contra h
    rw [hfm j (by omega) hj] at hpos
    linarith
  have hU : (1 - fval m i) / 2 ≤ (1 + 1 / m) / 2 := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, fval_zero]
      linarith
    by_cases him : i = m
    · rw [hfm i him hi]
      linarith
    have := (fval_bounds h0 (by omega : i < m)).1
    linarith
  rcases Nat.lt_or_ge m 7 with h7 | h7
  · have h15 : 1 / (m : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm5)
    by_cases hjm1 : j + 1 = m
    · have := delta_odd (m := m) (P3 (by omega) hjm1)
      linarith
    · have := delta_mid hm5 hj1 (by omega : j + 2 ≤ m)
      linarith
  · have h17 : 1 / (m : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h7)
    have := (fval_bounds hj1 hjm).2
    linarith

theorem aspect_k2 {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hpos : 0 < (1 - fval 2 j) / 2) :
    (1 - fval 2 i) / 2 ≤ 4 / 3 * ((1 - fval 2 j) / 2) := by
  have f1 : fval 2 1 = -1 / 2 := by
    rw [fval, Nat.choose_one_right]
    norm_num
  have f2 : fval 2 2 = 1 := by
    rw [fval, Nat.choose_self]
    norm_num
  have hj1 : j = 1 := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h | h | h
    · rw [h, fval_zero] at hpos
      norm_num at hpos
    · exact h
    · rw [h, f2] at hpos
      norm_num at hpos
  rw [hj1, f1]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with h | h | h
  · rw [h, fval_zero]
    norm_num
  · rw [h, f1]
    norm_num
  · rw [h, f2]
    norm_num

end Polytab

open Polytab KJnKComb in
/-- **Theorem 6.1(2)**, the parts not involving CAT(0) spaces. -/
theorem thm_polytabloid_2_P : stmt_thm_polytabloid_2_P := by
  intro n k hk2 hn hcase
  have hk : 1 ≤ k := by omega
  obtain ⟨-, -, -, hd, hN, -, hcap, hES, hsdp, hkM⟩ := thm_polytabloid_1 n k hk hn
  have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by linarith [KJnKAbs.sqrt_two_bounds.1]
  have haspect : ∀ A B A' B' : JV n k, 0 < polyD n k A' B' → polyD n k A B ≤ Real.sqrt 2 * polyD n k A' B' := by
    intro A B A' B' hpos
    rw [polyD_eq] at hpos
    rw [polyD_eq, polyD_eq]
    have hi := card_sdiff_le A B
    have hj := card_sdiff_le A' B'
    suffices h : (1 - fval (n - k) (A.1 \ B.1).card) / 2 ≤ 4 / 3 * ((1 - fval (n - k) (A'.1 \ B'.1).card) / 2) by
      have := mul_le_mul_of_nonneg_right h43 hpos.le
      linarith
    rcases hcase with ⟨h5, h22⟩ | ⟨hn1, ⟨h5, hodd⟩ | ⟨h6, hev⟩⟩ | ⟨hn2, hk22 | ⟨h6, hev⟩⟩
    · exact aspect_gen (by omega) (by omega) hi hj (fun h => absurd h (by omega))
        (fun _ h => absurd h (by omega)) hpos
    · refine aspect_gen (by omega) (by omega) hi hj (fun h => absurd h (by omega)) (fun _ h => ?_) hpos
      have e : (A'.1 \ B'.1).card = k := by omega
      rw [e]
      exact hodd
    · exact aspect_gen (by omega) (by omega) hi hj (fun h => absurd h (by omega))
        (fun h _ => absurd h (by omega)) hpos
    · subst hk22
      have hm : n - 2 = 2 := by omega
      rw [hm] at hpos ⊢
      exact aspect_k2 hi hj hpos
    · refine aspect_gen (by omega) (by omega) hi hj (fun _ => ?_) (fun hm6 h => ?_) hpos
      · rw [show n - k = k by omega]
        exact hev
      · have e : (A'.1 \ B'.1).card = 5 := by omega
        rw [e]
        exact ⟨2, rfl⟩
  have hP := thm_sqrt2_ptol (JV n k) (polyD n k) hd haspect
  obtain ⟨-, -, -, hV⟩ := exists_adj hk hn
  have hlow : edgeSum (johnson n k) (polyD n k) / capacity (polyD n k) ≤ kappaPneg (johnson n k) :=
    Cap.le_kappaOf (M := fun d => IsPtolemaic d ∧ IsNegType d) (johnson n k) hV hd ⟨hP, hN⟩
      (polyD_ne_zero hk hn)
  rw [hcap, div_one, hES] at hlow
  have hH := lem_hierarchy_core (JV n k) (johnson n k)
  have h1 := hH.2.2.2.1
  have h2 := hH.2.2.2.2.1
  exact ⟨haspect, by linarith, by linarith, hsdp, hkM⟩

end PtolCAT0
