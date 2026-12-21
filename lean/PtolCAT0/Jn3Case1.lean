import PtolCAT0.Jn3Case2

/-!
# Theorem 6.9(2), Case 1: `n = 3q` (`q ≥ 2`), profile `(q − 2, q, q)`

On `ℤ_3 × ℤ_q` with parts `A_i = {i} × ℤ_q`: a `3`-set inside one part has colour `0`; a transversal
`{(0, x), (1, y), (2, z)}` has colour `1` if `x + y + z ≡ 0`, `2` if `x + y + z ≡ 1` and `0` otherwise; a `3`-set
with two points in `A_i` and one in `A_j` has colour `1` if `j = i + 1` and `2` if `j = i − 1`. For a pair inside
`A_i` the third point is in `A_i` (`q − 2` points, colour `0`), in `A_{i+1}` (`q`, colour `1`) or in `A_{i−1}`
(`q`, colour `2`). For a pair in `A_i × A_j` the third point is in `A_i` or `A_j` (`q − 1` points each, colours
`1` and `2` in some order) or in the third part (one point of colour `1`, one of colour `2`, `q − 2` of colour `0`).
-/

namespace PtolCAT0

open Finset

namespace Jn3

section Case1

variable (q : ℕ)

/-- The colour of a `3`-set with two points in part `i` and one in part `j`. -/
def H1 (i j : Fin 3) : Fin 3 := if j = i + 1 then 1 else 2

/-- The colour of a transversal with coordinate sum `s`. -/
def T1 (s : Fin (q + 2)) : Fin 3 := if s = 0 then 1 else if s = 1 then 2 else 0

/-- The colouring of Case 1 as a symmetric function of three points. -/
def F1 (x y z : Fin 3 × Fin (q + 2)) : Fin 3 :=
  if x.1 = y.1 then (if x.1 = z.1 then 0 else H1 x.1 z.1) else if x.1 = z.1 then H1 x.1 y.1
  else if y.1 = z.1 then H1 y.1 x.1 else T1 q (x.2 + y.2 + z.2)

theorem F1_swap12 (x y z : Fin 3 × Fin (q + 2)) : F1 q x y z = F1 q y x z := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  rcases z with ⟨c, w⟩
  simp only [F1]
  by_cases h1 : a = b
  · subst h1
    simp
  · by_cases h2 : a = c
    · subst h2
      simp [h1, Ne.symm h1]
    · by_cases h3 : b = c
      · subst h3
        simp [h1, Ne.symm h1]
      · simp [h1, h2, h3, Ne.symm h1, add_comm u v]

theorem F1_swap23 (x y z : Fin 3 × Fin (q + 2)) : F1 q x y z = F1 q x z y := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  rcases z with ⟨c, w⟩
  simp only [F1]
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a = c
    · subst h2
      simp
    · simp [h2]
  · by_cases h2 : a = c
    · subst h2
      simp [h1]
    · by_cases h3 : b = c
      · subst h3
        simp [h1]
      · simp [h1, h2, h3, Ne.symm h3, add_right_comm u v w]

theorem sum_ind {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∑ z, if P z then 1 else 0) = (univ.filter P).card := (card_filter P univ).symm

/-- The transversal counts: colours `0, 1, 2` occur `q, 1, 1` times among the `q + 2` points of a part. -/
theorem sum_T1 (w : Fin (q + 2)) (c : Fin 3) :
    (∑ z : Fin (q + 2), if T1 q (z + w) = c then 1 else 0) = (![q, 1, 1] : Fin 3 → ℕ) c := by
  rw [Fintype.sum_equiv (Equiv.addRight w) (fun z => if T1 q (z + w) = c then 1 else 0)
    (fun s => if T1 q s = c then 1 else 0) (fun z => rfl), sum_ind]
  have h01 : (0 : Fin (q + 2)) ≠ 1 := by simp
  fin_cases c
  · have e : (univ.filter fun s : Fin (q + 2) => T1 q s = 0) = univ.filter fun s => s ≠ 0 ∧ s ≠ 1 := by
      refine filter_congr fun s _ => ?_
      unfold T1
      by_cases h0 : s = 0
      · simp [h0]
      · by_cases h1 : s = 1 <;> simp [h0, h1]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [e, card_ne_ne h01, Fintype.card_fin]
    omega
  · have e : (univ.filter fun s : Fin (q + 2) => T1 q s = 1) = {0} := by
      ext s
      unfold T1
      by_cases h0 : s = 0
      · simp [h0]
      · by_cases h1 : s = 1 <;> simp [h0, h1]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [e, card_singleton]
  · have e : (univ.filter fun s : Fin (q + 2) => T1 q s = 2) = {1} := by
      ext s
      unfold T1
      by_cases h0 : s = 0
      · simp [h0]
      · by_cases h1 : s = 1 <;> simp [h0, h1]
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons]
    rw [e, card_singleton]
    rfl

/-- The counts for a pair inside a part. -/
theorem countA (i : Fin 3) (x y : Fin (q + 2)) (hxy : x ≠ y) (c : Fin 3) :
    (∑ l : Fin 3, ∑ z : Fin (q + 2),
      if (l, z) ≠ (i, x) ∧ (l, z) ≠ (i, y) ∧ F1 q (l, z) (i, x) (i, y) = c then 1 else 0) =
      (![q, q + 2, q + 2] : Fin 3 → ℕ) c := by
  have hA1 : (∑ z : Fin (q + 2),
      if (i, z) ≠ (i, x) ∧ (i, z) ≠ (i, y) ∧ F1 q (i, z) (i, x) (i, y) = c then 1 else 0) =
      if c = 0 then q else 0 := by
    have hF : ∀ z, F1 q (i, z) (i, x) (i, y) = 0 := fun z => by simp [F1]
    simp only [hF]
    by_cases hc : c = 0
    · subst hc
      rw [sum_ind]
      have e : (univ.filter fun z : Fin (q + 2) => (i, z) ≠ (i, x) ∧ (i, z) ≠ (i, y) ∧ (0 : Fin 3) = 0) =
          univ.filter fun z => z ≠ x ∧ z ≠ y := filter_congr fun z _ => by simp
      rw [e, card_ne_ne hxy, Fintype.card_fin]
      simp
    · simp [Ne.symm hc, hc]
  have hA2 : ∀ l, l ≠ i → (∑ z : Fin (q + 2),
      if (l, z) ≠ (i, x) ∧ (l, z) ≠ (i, y) ∧ F1 q (l, z) (i, x) (i, y) = c then 1 else 0) =
      if H1 i l = c then q + 2 else 0 := by
    intro l hl
    have hF : ∀ z, F1 q (l, z) (i, x) (i, y) = H1 i l := fun z => by simp [F1, hl]
    have h1 : ∀ z, (l, z) ≠ (i, x) := fun z h => hl (congrArg Prod.fst h)
    have h2 : ∀ z, (l, z) ≠ (i, y) := fun z h => hl (congrArg Prod.fst h)
    simp only [hF, h1, h2, ne_eq, not_false_eq_true, true_and]
    by_cases hc : H1 i l = c
    · simp [hc]
    · simp [hc]
  have hA : ∀ l, (∑ z : Fin (q + 2),
      if (l, z) ≠ (i, x) ∧ (l, z) ≠ (i, y) ∧ F1 q (l, z) (i, x) (i, y) = c then 1 else 0) =
      if l = i then (if c = 0 then q else 0) else (if H1 i l = c then q + 2 else 0) := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [hA1]
      simp
    · rw [hA2 l hl]
      simp [hl]
  rw [Fin.sum_univ_three]
  simp only [hA]
  fin_cases i <;> fin_cases c <;> simp [H1]

/-- The counts for a pair across two parts. -/
theorem countB (i j : Fin 3) (hij : i ≠ j) (x y : Fin (q + 2)) (c : Fin 3) :
    (∑ l : Fin 3, ∑ z : Fin (q + 2),
      if (l, z) ≠ (i, x) ∧ (l, z) ≠ (j, y) ∧ F1 q (l, z) (i, x) (j, y) = c then 1 else 0) =
      (![q, q + 2, q + 2] : Fin 3 → ℕ) c := by
  have hB1 : (∑ z : Fin (q + 2),
      if (i, z) ≠ (i, x) ∧ (i, z) ≠ (j, y) ∧ F1 q (i, z) (i, x) (j, y) = c then 1 else 0) =
      if H1 i j = c then q + 1 else 0 := by
    have hF : ∀ z, F1 q (i, z) (i, x) (j, y) = H1 i j := fun z => by simp [F1, hij]
    have h2 : ∀ z, (i, z) ≠ (j, y) := fun z h => hij (congrArg Prod.fst h)
    simp only [hF, h2, ne_eq, not_false_eq_true, true_and]
    by_cases hc : H1 i j = c
    · simp only [hc, and_true, ↓reduceIte]
      rw [sum_ind]
      have e : (univ.filter fun z : Fin (q + 2) => ¬ (i, z) = (i, x)) = univ.erase x := by
        ext z
        simp
      rw [e, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
      omega
    · simp [hc]
  have hB2 : (∑ z : Fin (q + 2),
      if (j, z) ≠ (i, x) ∧ (j, z) ≠ (j, y) ∧ F1 q (j, z) (i, x) (j, y) = c then 1 else 0) =
      if H1 j i = c then q + 1 else 0 := by
    have hF : ∀ z, F1 q (j, z) (i, x) (j, y) = H1 j i := fun z => by simp [F1, Ne.symm hij]
    have h1 : ∀ z, (j, z) ≠ (i, x) := fun z h => hij (congrArg Prod.fst h).symm
    simp only [hF, h1, ne_eq, not_false_eq_true, true_and]
    by_cases hc : H1 j i = c
    · simp only [hc, and_true, ↓reduceIte]
      rw [sum_ind]
      have e : (univ.filter fun z : Fin (q + 2) => ¬ (j, z) = (j, y)) = univ.erase y := by
        ext z
        simp
      rw [e, card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin]
      omega
    · simp [hc]
  have hB3 : ∀ l, l ≠ i → l ≠ j → (∑ z : Fin (q + 2),
      if (l, z) ≠ (i, x) ∧ (l, z) ≠ (j, y) ∧ F1 q (l, z) (i, x) (j, y) = c then 1 else 0) =
      (![q, 1, 1] : Fin 3 → ℕ) c := by
    intro l hli hlj
    have hF : ∀ z, F1 q (l, z) (i, x) (j, y) = T1 q (z + (x + y)) := fun z => by
      simp [F1, hli, hlj, hij, add_assoc]
    have h1 : ∀ z, (l, z) ≠ (i, x) := fun z h => hli (congrArg Prod.fst h)
    have h2 : ∀ z, (l, z) ≠ (j, y) := fun z h => hlj (congrArg Prod.fst h)
    simp only [hF, h1, h2, ne_eq, not_false_eq_true, true_and]
    exact sum_T1 q (x + y) c
  have hB : ∀ l, (∑ z : Fin (q + 2),
      if (l, z) ≠ (i, x) ∧ (l, z) ≠ (j, y) ∧ F1 q (l, z) (i, x) (j, y) = c then 1 else 0) =
      if l = i then (if H1 i j = c then q + 1 else 0) else
        if l = j then (if H1 j i = c then q + 1 else 0) else (![q, 1, 1] : Fin 3 → ℕ) c := by
    intro l
    by_cases hli : l = i
    · subst hli
      rw [hB1]
      simp
    · by_cases hlj : l = j
      · subst hlj
        rw [hB2]
        simp [hli]
      · rw [hB3 l hli hlj]
        simp [hli, hlj]
  rw [Fin.sum_univ_three]
  simp only [hB]
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases c <;> simp [H1] <;> omega

theorem case1_count (a b : Fin 3 × Fin (q + 2)) (hab : a ≠ b) (c : Fin 3) :
    (univ.filter fun R => R ≠ a ∧ R ≠ b ∧ F1 q R a b = c).card = (![q, q + 2, q + 2] : Fin 3 → ℕ) c := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  rw [card_filter, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    exact countA q i x y (fun h => hab (by rw [h])) c
  · exact countB q i j hij x y c

theorem jn3_profile_case1' :
    ∃ π : {T : Finset (Fin (3 * (q + 2))) // T.card = 3} → Fin 3,
      JohnsonProfile (3 * (q + 2)) 3 π ![q, q + 2, q + 2] :=
  ⟨_, profile_of_count_equiv finProdFinEquiv (symΦ (F1 q)) _ fun a b hab c => by
    rw [← case1_count q a b hab c]
    exact congrArg card (filter_congr fun R _ => and_congr_right fun h1 => and_congr_right fun h2 => by
      rw [symΦ_insert (F1 q) (F1_swap12 q) (F1_swap23 q) h1 h2 hab])⟩

end Case1

end Jn3

open Jn3 in
/-- **Theorem 6.9(2), Case 1**: for `n = 3q` (`q ≥ 2`) a colouring giving every pair-clique the profile
`(q − 2, q, q)`. -/
theorem jn3_profile_case1 : ∀ q : ℕ, 2 ≤ q → ∃ π : {T : Finset (Fin (3 * q)) // T.card = 3} → Fin 3,
    ∃ m : Fin 3 → ℕ, (∀ c, m c ≤ (3 * q - 2) / 2) ∧ JohnsonProfile (3 * q) 3 π m := by
  intro q hq
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  obtain ⟨π, hπ⟩ := jn3_profile_case1' q'
  refine ⟨π, ![q', q' + 2, q' + 2], fun c => ?_, hπ⟩
  fin_cases c
  all_goals simp
  all_goals omega

end PtolCAT0
