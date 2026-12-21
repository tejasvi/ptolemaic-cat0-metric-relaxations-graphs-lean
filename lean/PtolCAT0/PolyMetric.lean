import PtolCAT0.Polytabloid
/-!
# Theorem 6.1(1): `d₀` is a pseudometric, and its zero set

`d₀(A, B) = δ(|A ∖ B|)` with `δ(i) = (1 − f(i))/2`, `f(i) = (−1)^i / C(m, i)`, `m = n − k ≥ k`. Since `C(m, i) ≥ m`
for `0 < i < m` (`le_choose_of_lt`), `|f(i)| ≤ 1/m` there, so `(1 − 1/m)/2 ≤ δ(i) ≤ (1 + 1/m)/2` and the triangle
inequality holds among such values when `m ≥ 3` (`tri_inner`). The only other positive index is `i = m = k`
(`n = 2k`), the complementary pairs; there `f(k − i) = (−1)^k f(i)` and `|A ∖ C| + |B ∖ C| = k` when `B = Aᶜ`
(`comp_card`), which settles the remaining cases (`tri_nat`). For the zero set: `f(i) = 1` forces `i = 0`, or
`i = m = k` with `k` even.
-/

namespace PtolCAT0

open Finset KJnKComb

namespace Polytab

variable {n k : ℕ}

/-- `C(m, i) ≥ m` for `0 < i < m`. -/
theorem le_choose_of_lt : ∀ {m i : ℕ}, 1 ≤ i → i < m → m ≤ m.choose i := by
  intro m
  induction m with
  | zero => intro i _ h; omega
  | succ m ih =>
    intro i hi him
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_zero_or_pos i' with h0 | h0
    · have e1 : m.choose i' = 1 := by rw [h0, Nat.choose_zero_right]
      have e2 : m.choose (i' + 1) = m := by rw [h0, zero_add, Nat.choose_one_right]
      omega
    · have h1 := ih h0 (by omega)
      have h2 := Nat.choose_pos (show i' + 1 ≤ m by omega)
      omega

theorem fval_bounds {m x : ℕ} (h1 : 1 ≤ x) (h2 : x < m) : -(1 / (m : ℝ)) ≤ fval m x ∧ fval m x ≤ 1 / m := by
  have hC : (m : ℝ) ≤ m.choose x := by exact_mod_cast le_choose_of_lt h1 h2
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hinv : 1 / (m.choose x : ℝ) ≤ 1 / m := one_div_le_one_div_of_le hm hC
  have hpos : (0 : ℝ) < 1 / (m.choose x : ℝ) := one_div_pos.mpr (lt_of_lt_of_le hm hC)
  unfold fval
  rcases Nat.even_or_odd x with he | ho
  · rw [he.neg_one_pow]
    constructor <;> linarith
  · rw [ho.neg_one_pow, neg_div]
    constructor <;> linarith

theorem fval_bounds_one {m x : ℕ} (h : x ≤ m) : -1 ≤ fval m x ∧ fval m x ≤ 1 := by
  have hC : (1 : ℝ) ≤ m.choose x := by exact_mod_cast Nat.choose_pos h
  have hinv : 1 / (m.choose x : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hC
  have hpos : (0 : ℝ) < 1 / (m.choose x : ℝ) := one_div_pos.mpr (by linarith)
  unfold fval
  rcases Nat.even_or_odd x with he | ho
  · rw [he.neg_one_pow]
    constructor <;> linarith
  · rw [ho.neg_one_pow, neg_div]
    constructor <;> linarith

theorem fval_self (k : ℕ) : fval k k = (-1) ^ k := by
  rw [fval, Nat.choose_self, Nat.cast_one, div_one]

/-- `f(k − x) = (−1)^k f(x)` when `m = k`. -/
theorem fval_compl {k x : ℕ} (hx : x ≤ k) : fval k (k - x) = (-1) ^ k * fval k x := by
  have h1 : (-1 : ℝ) ^ (k - x) * (-1) ^ x = (-1) ^ k := by rw [← pow_add, Nat.sub_add_cancel hx]
  have h2 : (-1 : ℝ) ^ x * (-1) ^ x = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h3 : (-1 : ℝ) ^ (k - x) = (-1) ^ k * (-1) ^ x := by
    calc (-1 : ℝ) ^ (k - x) = (-1) ^ (k - x) * ((-1) ^ x * (-1) ^ x) := by rw [h2, mul_one]
      _ = (-1) ^ k * (-1) ^ x := by rw [← mul_assoc, h1]
  unfold fval
  rw [Nat.choose_symm hx, h3]
  ring

/-- Among indices in `(0, m)`, `m ≥ 3`, the triangle inequality holds. -/
theorem tri_inner {m i j l : ℕ} (hm : 3 ≤ m) (hi : 1 ≤ i) (hi' : i < m) (hj : 1 ≤ j) (hj' : j < m)
    (hl : 1 ≤ l) (hl' : l < m) : (1 - fval m i) / 2 ≤ (1 - fval m j) / 2 + (1 - fval m l) / 2 := by
  have b1 := (fval_bounds hi hi').1
  have b2 := (fval_bounds hj hj').2
  have b3 := (fval_bounds hl hl').2
  have hm' : 1 / (m : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  linarith

/-- If `|X ∖ Y| = k` (`Y = Xᶜ`, `n = 2k`), then `|Z ∖ X| + |Z ∖ Y| = k`. -/
theorem comp_card {X Y Z : Finset (Fin n)} (hn : n = 2 * k) (hX : X.card = k) (hY : Y.card = k)
    (hZ : Z.card = k) (hXY : (X \ Y).card = k) : (Z \ X).card + (Z \ Y).card = k := by
  have h1 := card_sdiff_add_card_inter X Y
  have h2 := card_union_add_card_inter X Y
  have hU : X ∪ Y = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have h3 := card_union_add_card_inter (Z ∩ X) (Z ∩ Y)
  rw [← inter_union_distrib_left, hU, inter_univ] at h3
  have h4 : ((Z ∩ X) ∩ (Z ∩ Y)).card ≤ (X ∩ Y).card := card_le_card fun x hx => by
    simp only [mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2.2⟩
  have h5 := card_sdiff_add_card_inter Z X
  have h6 := card_sdiff_add_card_inter Z Y
  omega

/-- The case analysis for the triangle inequality `δ(i) ≤ δ(j) + δ(l)`, `i = |A ∖ C|`, `j = |A ∖ B|`,
`l = |B ∖ C|`, for distinct `A, B, C`. -/
theorem tri_nat {i j l : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (hik : i ≤ k) (hjk : j ≤ k) (hlk : l ≤ k) (cj : n = 2 * k → j = k → i + l = k)
    (cl : n = 2 * k → l = k → i + j = k) (ci : n = 2 * k → i = k → j + l = k) :
    (1 - fval (n - k) i) / 2 ≤ (1 - fval (n - k) j) / 2 + (1 - fval (n - k) l) / 2 := by
  obtain ⟨bi1, bi2⟩ := fval_bounds_one (m := n - k) (x := i) (by omega)
  obtain ⟨bj1, bj2⟩ := fval_bounds_one (m := n - k) (x := j) (by omega)
  obtain ⟨bl1, bl2⟩ := fval_bounds_one (m := n - k) (x := l) (by omega)
  rcases Nat.lt_or_ge (2 * k) n with h | h
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have e1 : i = 1 := by omega
      have e2 : j = 1 := by omega
      have e3 : l = 1 := by omega
      subst e1 e2 e3
      linarith
    · exact tri_inner (by omega) hi (by omega) hj (by omega) hl (by omega)
  have hn2 : n = 2 * k := by omega
  have hm : n - k = k := by omega
  rw [hm] at bi1 bi2 bj1 bj2 bl1 bl2 ⊢
  have hfk := fval_self k
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow] at hfk
    by_cases hi2 : i = k
    · rw [hi2, hfk]
      linarith
    by_cases hj2 : j = k
    · have e : l = k - i := by have := cj hn2 hj2; omega
      rw [e, fval_compl hik, he.neg_one_pow, one_mul]
      linarith
    by_cases hl2 : l = k
    · have e : i = k - j := by have := cl hn2 hl2; omega
      rw [e, fval_compl hjk, he.neg_one_pow, one_mul]
      linarith
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · have e1 : i = 1 := by omega
      have e2 : j = 1 := by omega
      have e3 : l = 1 := by omega
      subst e1 e2 e3
      linarith
    · exact tri_inner hk3 hi (by omega) hj (by omega) hl (by omega)
  · rw [ho.neg_one_pow] at hfk
    by_cases hi2 : i = k
    · have e : l = k - j := by have := ci hn2 hi2; omega
      rw [hi2, hfk, e, fval_compl hjk, ho.neg_one_pow]
      linarith
    by_cases hj2 : j = k
    · rw [hj2, hfk]
      linarith
    by_cases hl2 : l = k
    · rw [hl2, hfk]
      linarith
    have hk3 : 3 ≤ k := by
      obtain ⟨t, ht⟩ := ho
      omega
    exact tri_inner hk3 hi (by omega) hj (by omega) hl (by omega)

theorem card_sdiff_pos {A B : JV n k} (h : A ≠ B) : 1 ≤ (A.1 \ B.1).card := by
  refine Nat.pos_of_ne_zero fun h0 => h ?_
  have hsub : A.1 ⊆ B.1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
  exact Subtype.ext (eq_of_subset_of_card_le hsub (by rw [A.2, B.2]))

theorem card_sdiff_le (A B : JV n k) : (A.1 \ B.1).card ≤ k :=
  (card_le_card sdiff_subset).trans A.2.le

theorem polyD_eq (A B : JV n k) : polyD n k A B = (1 - fval (n - k) (A.1 \ B.1).card) / 2 := rfl

theorem polyD_nonneg (hn : 2 * k ≤ n) (A B : JV n k) : 0 ≤ polyD n k A B := by
  rw [polyD_eq]
  have := (fval_bounds_one (m := n - k) (x := (A.1 \ B.1).card) (by have := card_sdiff_le A B; omega)).2
  linarith

theorem polyD_self (A : JV n k) : polyD n k A A = 0 := by
  rw [polyD_eq, Finset.sdiff_self, card_empty, fval_zero]
  ring

/-- **`d₀` is a pseudometric.** -/
theorem polyD_pseudo (hk : 1 ≤ k) (hn : 2 * k ≤ n) : IsPseudometric (polyD n k) := by
  refine ⟨polyD_self, fun A B => by rw [polyD_eq, polyD_eq, card_sdiff_comm (A.2.trans B.2.symm)],
    fun A B C => ?_⟩
  by_cases hAC : A = C
  · rw [hAC, polyD_self]
    exact add_nonneg (polyD_nonneg hn _ _) (polyD_nonneg hn _ _)
  by_cases hAB : A = B
  · rw [hAB, polyD_self, zero_add]
  by_cases hBC : B = C
  · rw [hBC, polyD_self, add_zero]
  rw [polyD_eq, polyD_eq, polyD_eq]
  have hAk := A.2
  have hBk := B.2
  have hCk := C.2
  refine tri_nat hk hn (card_sdiff_pos hAC) (card_sdiff_pos hAB) (card_sdiff_pos hBC) (card_sdiff_le A C)
    (card_sdiff_le A B) (card_sdiff_le B C) (fun hn2 hj => ?_) (fun hn2 hl => ?_) (fun hn2 hi => ?_)
  · have := comp_card (Z := C.1) hn2 hAk hBk hCk hj
    rw [card_sdiff_comm (hCk.trans hAk.symm), card_sdiff_comm (hCk.trans hBk.symm)] at this
    exact this
  · have := comp_card (Z := A.1) hn2 hBk hCk hAk hl
    omega
  · have := comp_card (Z := B.1) hn2 hAk hCk hBk hi
    rw [card_sdiff_comm (hBk.trans hAk.symm)] at this
    exact this

/-- **The zero set of `d₀`.** -/
theorem polyD_eq_zero_iff (hk : 1 ≤ k) (hn : 2 * k ≤ n) (A B : JV n k) :
    polyD n k A B = 0 ↔ (A = B ∨ (n = 2 * k ∧ Even k ∧ B.1 = A.1ᶜ)) := by
  rw [polyD_eq]
  constructor
  · intro h0
    have hf : fval (n - k) (A.1 \ B.1).card = 1 := by linarith
    by_cases hAB : A = B
    · exact Or.inl hAB
    right
    have hpos := card_sdiff_pos hAB
    have hle := card_sdiff_le A B
    have hge : n - k ≤ (A.1 \ B.1).card := by
      by_contra hlt
      have hb := (fval_bounds hpos (by omega : (A.1 \ B.1).card < n - k)).2
      have h2 : (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - k)
      have h3 : 1 / ((n - k : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have hi : (A.1 \ B.1).card = k := by omega
    have hn2 : n = 2 * k := by omega
    have hm : n - k = k := by omega
    rw [hi, hm, fval_self] at hf
    refine ⟨hn2, ?_, ?_⟩
    · rcases Nat.even_or_odd k with he | ho
      · exact he
      · rw [ho.neg_one_pow] at hf
        norm_num at hf
    · have h1 := card_sdiff_add_card_inter A.1 B.1
      have h2 := card_union_add_card_inter A.1 B.1
      rw [hi, A.2] at h1
      rw [A.2, B.2] at h2
      have hU : A.1 ∪ B.1 = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
      have hI : A.1 ∩ B.1 = ∅ := card_eq_zero.mp (by omega)
      ext x
      rw [mem_compl]
      constructor
      · intro hxB hxA
        have : x ∈ A.1 ∩ B.1 := mem_inter.mpr ⟨hxA, hxB⟩
        rw [hI] at this
        exact absurd this (notMem_empty x)
      · intro hxA
        have : x ∈ A.1 ∪ B.1 := by rw [hU]; exact mem_univ x
        rcases mem_union.mp this with h | h
        · exact absurd h hxA
        · exact h
  · rintro (rfl | ⟨hn2, he, hB⟩)
    · rw [Finset.sdiff_self, card_empty, fval_zero]
      ring
    · have hAB : A.1 \ B.1 = A.1 := by
        rw [hB]
        ext x
        simp
      rw [hAB, A.2, show n - k = k by omega, fval_self, he.neg_one_pow]
      ring

end Polytab

end PtolCAT0
