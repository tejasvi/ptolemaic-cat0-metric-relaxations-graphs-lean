import PtolCAT0.Jn3Asm

/-!
# Theorem 6.9(2), Case 2: `n = 4k + 2`, profile `(2k, 2k, 0)` and `MAXCUT(J(n,3)) = B(n)`

A colouring of the `3`-sets is given by a symmetric function `F` of three points (`symΦ`, `symΦ_insert`), and is
transported along an equivalence `ι ≃ Fin n` (`profile_of_count_equiv`).

On `ℤ_r × ℤ_2`, `r = 2k + 1`: `F2(x, y, z) = (x_2 + y_2 + z_2) mod 2` when the first coordinates are distinct, and
`F2({(i, ·), (i, ·), (j, ·)}) = 0` iff `1 ≤ (j − i) mod r ≤ k`. For a pair `{a, b}` with `a_1 = b_1 = i` the third
point `(l, z)` has `l ≠ i` and colour `0` iff `1 ≤ (l − i) mod r ≤ k`: `2k` choices. For `a_1 = i ≠ j = b_1`, each
`l ∉ {i, j}` gives one `z` of each parity, and exactly one of `(j − i) mod r`, `(i − j) mod r` lies in `[1, k]`:
again `2k`. The colouring takes the values `0, 1` only, so it is a cut cutting `(2k)²` edges of each clique.
-/

namespace PtolCAT0

open Finset

namespace Jn3

section Sym

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The `i`-th element of a `3`-set. -/
noncomputable def enum3 (T : Finset ι) (h : T.card = 3) (i : Fin 3) : ι :=
  ((Fintype.equivFin T).symm (Fin.cast (by rw [Fintype.card_coe, h]) i)).1

omit [Fintype ι] [DecidableEq ι] in
theorem enum3_mem (T : Finset ι) (h : T.card = 3) (i : Fin 3) : enum3 T h i ∈ T :=
  ((Fintype.equivFin T).symm _).2

omit [Fintype ι] [DecidableEq ι] in
theorem enum3_inj (T : Finset ι) (h : T.card = 3) {i j : Fin 3} (hij : enum3 T h i = enum3 T h j) : i = j := by
  have h1 := (Fintype.equivFin T).symm.injective (Subtype.ext hij)
  exact Fin.ext (by simpa using congrArg Fin.val h1)

/-- The colouring of `3`-sets by a symmetric function of three points. -/
noncomputable def symΦ (F : ι → ι → ι → Fin 3) (T : Finset ι) : Fin 3 :=
  if h : T.card = 3 then F (enum3 T h 0) (enum3 T h 1) (enum3 T h 2) else 0

omit [Fintype ι] in
theorem symΦ_insert (F : ι → ι → ι → Fin 3) (hF1 : ∀ x y z, F x y z = F y x z) (hF2 : ∀ x y z, F x y z = F x z y)
    {R a b : ι} (hRa : R ≠ a) (hRb : R ≠ b) (hab : a ≠ b) : symΦ F (insert R {a, b}) = F R a b := by
  have hc : (insert R {a, b} : Finset ι).card = 3 := by
    rw [card_insert_of_notMem (by simp [hRa, hRb]), card_pair hab]
  unfold symΦ
  split_ifs
  have m0 := enum3_mem _ hc 0
  have m1 := enum3_mem _ hc 1
  have m2 := enum3_mem _ hc 2
  have d01 : enum3 _ hc 0 ≠ enum3 _ hc 1 := fun h => absurd (enum3_inj _ hc h) (by decide)
  have d02 : enum3 _ hc 0 ≠ enum3 _ hc 2 := fun h => absurd (enum3_inj _ hc h) (by decide)
  have d12 : enum3 _ hc 1 ≠ enum3 _ hc 2 := fun h => absurd (enum3_inj _ hc h) (by decide)
  generalize enum3 (insert R {a, b}) hc 0 = x at m0 d01 d02 ⊢
  generalize enum3 (insert R {a, b}) hc 1 = y at m1 d01 d12 ⊢
  generalize enum3 (insert R {a, b}) hc 2 = z at m2 d02 d12 ⊢
  simp only [mem_insert, mem_singleton] at m0 m1 m2
  rcases m0 with rfl | rfl | rfl <;> rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl
  all_goals first
    | contradiction
    | rfl
    | exact hF1 _ _ _
    | exact hF2 _ _ _
    | exact (hF2 _ _ _).trans (hF1 _ _ _)
    | exact (hF1 _ _ _).trans (hF2 _ _ _)
    | exact ((hF2 _ _ _).trans (hF1 _ _ _)).trans (hF2 _ _ _)

/-- Transport of a count along `ι ≃ Fin n`. -/
theorem profile_of_count_equiv {n : ℕ} (e : ι ≃ Fin n) (Φ : Finset ι → Fin 3) (m : Fin 3 → ℕ)
    (h : ∀ a b : ι, a ≠ b → ∀ c,
      (univ.filter fun R : ι => R ≠ a ∧ R ≠ b ∧ Φ (insert R {a, b}) = c).card = m c) :
    JohnsonProfile n 3 (fun T => Φ (T.1.map e.symm.toEmbedding)) m := by
  refine profile_of_count (fun F => Φ (F.map e.symm.toEmbedding)) m fun a b hab c => ?_
  rw [← h (e.symm a) (e.symm b) (fun h' => hab (e.symm.injective h')) c]
  exact card_equiv e.symm fun R => by simp [Finset.map_insert]

theorem card_ne_ne {a b : ι} (hab : a ≠ b) :
    (univ.filter fun R : ι => R ≠ a ∧ R ≠ b).card = Fintype.card ι - 2 := by
  have h : (univ.filter fun R : ι => R ≠ a ∧ R ≠ b) = univ \ {a, b} := by
    ext R
    simp
  rw [h, card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab]

/-- A `0/1`-valued colouring: the counts of `0` and `1` add up to the number of third points. -/
theorem count_split {F : ι → Fin 3} (hF : ∀ R, F R ≠ 2) (a b : ι) :
    (univ.filter fun R => R ≠ a ∧ R ≠ b ∧ F R = 0).card + (univ.filter fun R => R ≠ a ∧ R ≠ b ∧ F R = 1).card =
      (univ.filter fun R => R ≠ a ∧ R ≠ b).card := by
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun R _ => ?_
  have h01 : F R = 0 ∨ F R = 1 := by
    have h2 := hF R
    revert h2
    generalize F R = v
    fin_cases v <;> simp
  by_cases hA : R ≠ a ∧ R ≠ b
  · rcases h01 with h | h <;> simp [hA, h]
  · have h1 : ¬ (R ≠ a ∧ R ≠ b ∧ F R = 0) := fun h => hA ⟨h.1, h.2.1⟩
    have h2 : ¬ (R ≠ a ∧ R ≠ b ∧ F R = 1) := fun h => hA ⟨h.1, h.2.1⟩
    simp only [h1, h2, hA, ↓reduceIte, add_zero]

end Sym

/-! ### The colouring on `ℤ_{2k+1} × ℤ_2` -/

section Case2

variable (k : ℕ)

/-- `1 ≤ (j − i) mod (2k+1) ≤ k`. -/
def gK (i j : Fin (2 * k + 1)) : Bool := decide (1 ≤ (j - i).val ∧ (j - i).val ≤ k)

/-- The colour of a `3`-set with two points over `i` and one over `j`. -/
def G2 (i j : Fin (2 * k + 1)) : Fin 3 := if gK k i j then 0 else 1

/-- The colouring of Case 2 as a symmetric function of three points. -/
def F2 (x y z : Fin (2 * k + 1) × Fin 2) : Fin 3 :=
  if x.1 = y.1 then G2 k x.1 z.1 else if x.1 = z.1 then G2 k x.1 y.1 else if y.1 = z.1 then G2 k y.1 x.1
  else if x.2 + y.2 + z.2 = 0 then 0 else 1

theorem F2_swap12 (x y z : Fin (2 * k + 1) × Fin 2) : F2 k x y z = F2 k y x z := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  rcases z with ⟨c, w⟩
  simp only [F2]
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

theorem F2_swap23 (x y z : Fin (2 * k + 1) × Fin 2) : F2 k x y z = F2 k x z y := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  rcases z with ⟨c, w⟩
  simp only [F2]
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

theorem F2_ne_two (x y z : Fin (2 * k + 1) × Fin 2) : F2 k x y z ≠ 2 := by
  unfold F2 G2
  split_ifs <;> decide

/-- `#{l : 1 ≤ (l − i) mod (2k+1) ≤ k} = k`. -/
theorem card_gK (i : Fin (2 * k + 1)) : (univ.filter fun l => gK k i l = true).card = k := by
  have h1 : (univ.filter fun l => gK k i l = true).card =
      (univ.filter fun d : Fin (2 * k + 1) => 1 ≤ d.val ∧ d.val ≤ k).card :=
    card_equiv (Equiv.subRight i) fun l => by simp [gK]
  rw [h1]
  have h2 : (univ.filter fun d : Fin (2 * k + 1) => 1 ≤ d.val ∧ d.val ≤ k).map Fin.valEmbedding = Icc 1 k := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Icc]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map, h2, Nat.card_Icc]
  omega

/-- For `i ≠ j` exactly one of `(j − i) mod r`, `(i − j) mod r` lies in `[1, k]`. -/
theorem gK_xor {i j : Fin (2 * k + 1)} (hij : i ≠ j) :
    (if gK k i j then 1 else 0) + (if gK k j i then 1 else 0) = 1 := by
  have key : (1 ≤ (j - i).val ∧ (j - i).val ≤ k) ↔ ¬ (1 ≤ (i - j).val ∧ (i - j).val ≤ k) := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
      have hj := j.2
      have hlt : (i : ℕ) < j := h
      omega
    · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
      have hi := i.2
      have hlt : (j : ℕ) < i := h
      omega
  unfold gK
  by_cases hc : 1 ≤ (j - i).val ∧ (j - i).val ≤ k
  · simp [hc, key.mp hc]
  · have hc' : 1 ≤ (i - j).val ∧ (i - j).val ≤ k := not_not.mp (mt key.mpr hc)
    simp [hc, hc']

theorem sum_ite_two {r : ℕ} {i j : Fin r} (hij : i ≠ j) (A B C : ℕ) :
    (∑ l : Fin r, if l = i then A else if l = j then B else C) = A + B + (r - 2) * C := by
  have hj : j ∈ (univ : Finset (Fin r)).erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj]
  have hrest : ∀ l ∈ ((univ : Finset (Fin r)).erase i).erase j,
      (if l = i then A else if l = j then B else C) = C := by
    intro l hl
    have h1 := ne_of_mem_erase hl
    have h2 := ne_of_mem_erase (mem_of_mem_erase hl)
    simp [h1, h2]
  rw [sum_congr rfl hrest, sum_const, card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, smul_eq_mul]
  simp only [ite_true, Ne.symm hij, ite_false]
  rw [show r - 1 - 1 = r - 2 by omega]
  ring

/-- The colour-`0` count for a pair. -/
theorem count0 (hk : 1 ≤ k) (a b : Fin (2 * k + 1) × Fin 2) (hab : a ≠ b) :
    (univ.filter fun R => R ≠ a ∧ R ≠ b ∧ F2 k R a b = 0).card = 2 * k := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  rw [card_filter, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    have hxy : x ≠ y := fun h => hab (by rw [h])
    have inner : ∀ l, (∑ z : Fin 2, if (l, z) ≠ (i, x) ∧ (l, z) ≠ (i, y) ∧ F2 k (l, z) (i, x) (i, y) = 0
        then 1 else 0) = if gK k i l then 2 else 0 := by
      intro l
      by_cases hl : l = i
      · subst hl
        have hgi : gK k l l = false := by simp [gK]
        rw [hgi]
        have hz : ∀ z : Fin 2, z = x ∨ z = y := by
          intro z
          revert hxy
          fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
        refine sum_eq_zero fun z _ => ?_
        rcases hz z with h | h <;> simp [h]
      · have hz : ∀ z : Fin 2, (if (l, z) ≠ (i, x) ∧ (l, z) ≠ (i, y) ∧ F2 k (l, z) (i, x) (i, y) = 0
            then 1 else 0) = if gK k i l then 1 else 0 := by
          intro z
          have hF : F2 k (l, z) (i, x) (i, y) = G2 k i l := by simp [F2, hl]
          have h1 : (l, z) ≠ (i, x) := fun h => hl (congrArg Prod.fst h)
          have h2 : (l, z) ≠ (i, y) := fun h => hl (congrArg Prod.fst h)
          rw [hF]
          unfold G2
          cases gK k i l <;> simp [h1, h2]
        rw [Fin.sum_univ_two, hz, hz]
        cases gK k i l <;> rfl
    simp only [inner]
    calc (∑ l, if gK k i l then 2 else 0) = 2 * (univ.filter fun l => gK k i l = true).card := by
          rw [card_filter, mul_sum]
          exact sum_congr rfl fun l _ => by cases gK k i l <;> rfl
      _ = 2 * k := by rw [card_gK k i]
  · have inner : ∀ l, (∑ z : Fin 2, if (l, z) ≠ (i, x) ∧ (l, z) ≠ (j, y) ∧ F2 k (l, z) (i, x) (j, y) = 0
        then 1 else 0) = if l = i then (if gK k i j then 1 else 0) else
          if l = j then (if gK k j i then 1 else 0) else 1 := by
      intro l
      by_cases hli : l = i
      · subst hli
        have hF : ∀ z, F2 k (l, z) (l, x) (j, y) = G2 k l j := fun z => by simp [F2]
        have h2 : ∀ z, (l, z) ≠ (j, y) := fun z h => hij (congrArg Prod.fst h)
        simp only [hF, h2, ne_eq, not_false_eq_true, true_and, ite_true]
        unfold G2
        cases gK k l j <;> fin_cases x <;> simp [Fin.sum_univ_two]
      · by_cases hlj : l = j
        · subst hlj
          have hF : ∀ z, F2 k (l, z) (i, x) (l, y) = G2 k l i := fun z => by simp [F2, hli]
          have h1 : ∀ z, (l, z) ≠ (i, x) := fun z h => hli (congrArg Prod.fst h)
          simp only [hF, h1, ne_eq, not_false_eq_true, true_and, hli, ite_false, ite_true]
          unfold G2
          cases gK k l i <;> fin_cases y <;> simp [Fin.sum_univ_two]
        · have hF : ∀ z, F2 k (l, z) (i, x) (j, y) = if z + x + y = 0 then 0 else 1 := fun z => by
            simp [F2, hli, hlj, hij]
          have h1 : ∀ z, (l, z) ≠ (i, x) := fun z h => hli (congrArg Prod.fst h)
          have h2 : ∀ z, (l, z) ≠ (j, y) := fun z h => hlj (congrArg Prod.fst h)
          simp only [hF, h1, h2, ne_eq, not_false_eq_true, true_and, hli, hlj, ite_false]
          fin_cases x <;> fin_cases y <;> decide
    simp only [inner]
    rw [sum_ite_two hij, add_comm (if gK k i j = true then 1 else 0), ← add_comm, gK_xor k (Ne.symm hij)]
    omega

theorem case2_count (hk : 1 ≤ k) (a b : Fin (2 * k + 1) × Fin 2) (hab : a ≠ b) (c : Fin 3) :
    (univ.filter fun R => R ≠ a ∧ R ≠ b ∧ F2 k R a b = c).card = (![2 * k, 2 * k, 0] : Fin 3 → ℕ) c := by
  have h0 := count0 k hk a b hab
  have htot := count_split (F := fun R => F2 k R a b) (fun R => F2_ne_two k R a b) a b
  rw [card_ne_ne hab, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at htot
  fin_cases c
  · simpa using h0
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    omega
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons]
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun R _ h => F2_ne_two k R a b h.2.2)

theorem jn3_profile_case2' (hk : 1 ≤ k) :
    ∃ π : {T : Finset (Fin ((2 * k + 1) * 2)) // T.card = 3} → Fin 3,
      JohnsonProfile ((2 * k + 1) * 2) 3 π ![2 * k, 2 * k, 0] :=
  ⟨_, profile_of_count_equiv finProdFinEquiv (symΦ (F2 k)) _ fun a b hab c => by
    rw [← case2_count k hk a b hab c]
    exact congrArg card (filter_congr fun R _ => and_congr_right fun h1 => and_congr_right fun h2 => by
      rw [symΦ_insert (F2 k) (F2_swap12 k) (F2_swap23 k) h1 h2 hab])⟩

end Case2

end Jn3

open Jn3 in
/-- **Theorem 6.9(2), Case 2**: for `n = 4k + 2` (`k ≥ 1`) a colouring giving every pair-clique the profile
`(2k, 2k, 0)`. -/
theorem jn3_profile_case2 : ∀ k : ℕ, 1 ≤ k → ∃ π : {T : Finset (Fin (4 * k + 2)) // T.card = 3} → Fin 3,
    ∃ m : Fin 3 → ℕ, (∀ c, m c ≤ (4 * k + 2 - 2) / 2) ∧ JohnsonProfile (4 * k + 2) 3 π m := by
  intro k hk
  obtain ⟨π, hπ⟩ := jn3_profile_case2' k hk
  rw [show 4 * k + 2 = (2 * k + 1) * 2 by ring]
  refine ⟨π, ![2 * k, 2 * k, 0], fun c => ?_, hπ⟩
  fin_cases c
  all_goals simp
  all_goals omega

open Jn3 in
/-- **Theorem 6.9(2), Case 2**: `MAXCUT(J(4k+2, 3)) = B(4k+2)`. -/
theorem jn3_maxcut_case2 : ∀ k : ℕ, 1 ≤ k → maxcut (johnson (4 * k + 2) 3) = bJ3 (4 * k + 2) := by
  intro k hk
  obtain ⟨π, hπ⟩ := jn3_profile_case2' k hk
  rw [show 4 * k + 2 = (2 * k + 1) * 2 by ring]
  have hm : ∀ c, (![2 * k, 2 * k, 0] : Fin 3 → ℕ) c ≤ ((2 * k + 1) * 2 - 2) / 2 := by
    intro c
    fin_cases c
    all_goals simp
    all_goals omega
  have hL := tripodL_of_profile (by omega) π _ hm hπ
  have hupper : maxcut (johnson ((2 * k + 1) * 2) 3) ≤ bJ3 ((2 * k + 1) * 2) := hL ▸ Tripod.maxcut_le_tripodL _
  have hne2 : ∀ T, π T ≠ 2 := by
    intro T hT
    obtain ⟨a, ha⟩ := card_pos.mp (by rw [T.2]; norm_num : 0 < T.1.card)
    have hS : (T.1.erase a).card = 3 - 1 := by rw [card_erase_of_mem ha, T.2]
    have h0 := hπ (T.1.erase a) hS 2
    have hmem : T ∈ univ.filter (fun T' : {T : Finset (Fin ((2 * k + 1) * 2)) // T.card = 3} =>
        T.1.erase a ⊆ T'.1 ∧ π T' = 2) := mem_filter.mpr ⟨mem_univ _, erase_subset a T.1, hT⟩
    have hpos := card_pos.mpr ⟨T, hmem⟩
    rw [h0] at hpos
    simp at hpos
  let p : {T : Finset (Fin ((2 * k + 1) * 2)) // T.card = 3} → Bool := fun T => decide (π T = 0)
  have hcp : Tripod.cutPart p = π := by
    funext T
    have h2 := hne2 T
    unfold Tripod.cutPart
    by_cases h0 : π T = 0
    · simp [p, h0]
    · have h1 : π T = 1 := Fin.ext (by
        have h0' : (π T).val ≠ 0 := fun h => h0 (Fin.ext h)
        have h2' : (π T).val ≠ 2 := fun h => h2 (Fin.ext h)
        have := (π T).isLt
        show (π T).val = 1
        omega)
      simp [p, h1]
  obtain ⟨e, hK⟩ := decomp3 (n := (2 * k + 1) * 2) (by omega)
  have hcut : cutValue (johnson ((2 * k + 1) * 2) 3) p = bJ3 ((2 * k + 1) * 2) := by
    rw [Tripod.cutValue_eq, hcp, SntKs.crossEdges_profile (johnson _ 3) hK π _
      (fun a c => by rw [down_filter]; exact hπ (e a).1 (e a).2 c) (by decide : (0 : Fin 3) ≠ 1)]
    simp only [bJ3, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (2 * k + 1) * 2 - 2 = 4 * k by omega]
    push_cast
    ring
  have hlow : bJ3 ((2 * k + 1) * 2) ≤ maxcut (johnson ((2 * k + 1) * 2) 3) := by
    rw [← hcut]
    unfold maxcut
    exact le_csSup (Set.finite_range _).bddAbove ⟨p, rfl⟩
  exact le_antisymm hupper hlow

end PtolCAT0
