import PtolCAT0.KJnK
import PtolCAT0.SntKsOmega

/-!
# Proposition 6.7: `J(10,4)` and `J(11,4)` (`main.tex` l.888–900)

The `(k−1)`-subset cliques `K↓_S = {T : S ⊆ T}` (`|S| = 3`) decompose `J(n,4)` into `t = C(n,3)` cliques of size
`s = n − 3` (`KJnKComb.decomp`). A map `π` from the vertices to `Fin 3` giving every clique the same profile `m` with
`m_c ≤ s/2` yields `L(J(n,4)) = s²t/4` (`SntKs.tripodL_eq_of_profile`), and `κ_P = κ_m = s²t/4` for `n − 4 ≥ 5`
(`lem_kjnk_kkt_P`).

* `J(10,4)`, `s = 7`, `t = 120`: the `4`-subsets of `ℤ₁₀` fall into `9` orbits under `Aff(ℤ₁₀) = ⟨x ↦ x+1, x ↦ 3x⟩`;
  colouring the orbits by `0`, `1`, `2` as in `tbl10` gives every `3`-subset the profile `(2, 2, 3)`, so
  `L = κ_P = κ_m = 49 · 120/4 = 1470`.
* `J(11,4)`, `s = 8`, `t = 165`: the `4`-subsets of `𝔽₁₁` fall into `6` orbits of size `55` under
  `G₅₅ = ⟨x ↦ x+1, x ↦ 3x⟩`; the two-colouring of the orbits in `tbl11` gives every `3`-subset the profile `(4, 4, 0)`.
  It cuts `t · 4 · 4 = 2640` edges, so `2640 ≤ MAXCUT ≤ L ≤ κ_P = κ_m = 16 · 165 = 2640`.

A `4`-subset `T` is encoded by `code T = ∑_{i ∈ T} 2^i`. The members of `K↓_S` are the sets `S ∪ {x}`, `x ∉ S`, with
`code (S ∪ {x}) = code S + 2^x` (`card_filter_down`), so the constant profile is the finite statement that for all
`a < b < c` the colours of `2^a + 2^b + 2^c + 2^x`, `x ∉ {a, b, c}`, have counts `m` (`check10`, `check11`, decided
by evaluation).
-/

namespace PtolCAT0

open Finset KJnKComb

namespace J104

/-- The binary code `∑_{i ∈ T} 2^i` of a subset `T ⊆ {0, …, n−1}`. -/
def code {n : ℕ} (T : Finset (Fin n)) : ℕ := ∑ i ∈ T, 2 ^ (i : ℕ)

theorem code_insert {n : ℕ} {x : Fin n} {S : Finset (Fin n)} (hx : x ∉ S) :
    code (insert x S) = code S + 2 ^ (x : ℕ) := by
  unfold code
  rw [sum_insert hx, add_comm]

theorem code_three {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    code ({a, b, c} : Finset (Fin n)) = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (c : ℕ) := by
  have h1 : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
  unfold code
  rw [sum_insert h1, sum_insert h2, sum_singleton, add_assoc]

/-- The members of `K↓_S` of colour `k` correspond to the new elements `x ∉ S` with `f (code S + 2^x) = k`. -/
theorem card_filter_down {n : ℕ} (f : ℕ → Fin 3) {S : Finset (Fin n)} (hS : S.card = 3) (k : Fin 3) :
    ((down 4 S).filter fun T : JV n 4 => f (code T.1) = k).card =
      (univ.filter fun x : Fin n => x ∉ S ∧ f (code S + 2 ^ (x : ℕ)) = k).card := by
  symm
  refine card_bij (fun x hx => ⟨insert x S, ?_⟩) ?_ ?_ ?_
  · have := card_insert_of_notMem (mem_filter.mp hx).2.1
    omega
  · intro x hx
    obtain ⟨-, hxS, hfx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_down.mpr (subset_insert x S), ?_⟩
    show f (code (insert x S)) = k
    rw [code_insert hxS]
    exact hfx
  · intro x hx y _ hxy
    have e : insert x S = insert y S := congrArg Subtype.val hxy
    have hx' : x ∈ insert y S := by
      rw [← e]
      exact mem_insert_self x S
    rcases mem_insert.mp hx' with h | h
    · exact h
    · exact absurd h (mem_filter.mp hx).2.1
  · intro T hT
    obtain ⟨hT1, hT2⟩ := mem_filter.mp hT
    rw [mem_down] at hT1
    obtain ⟨x, hx⟩ := card_eq_one.mp (card_sdiff_down (k := 4) (by norm_num) (by omega) hT1)
    have hxT : x ∈ T.1 \ S := by
      rw [hx]
      exact mem_singleton_self x
    have hxS : x ∉ S := (mem_sdiff.mp hxT).2
    have hT' : insert x S = T.1 := by
      rw [insert_eq, ← hx, sdiff_union_of_subset hT1]
    refine ⟨x, mem_filter.mpr ⟨mem_univ x, hxS, ?_⟩, Subtype.ext hT'⟩
    rw [← code_insert hxS, hT']
    exact hT2

/-- Three distinct elements of `Fin n` in increasing order. -/
theorem exists_sorted {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : Fin n, x < y ∧ y < z ∧ ({a, b, c} : Finset (Fin n)) = {x, y, z} := by
  have e : ∀ x y z : Fin n, (∀ w, w = a ∨ w = b ∨ w = c ↔ w = x ∨ w = y ∨ w = z) →
      ({a, b, c} : Finset (Fin n)) = {x, y, z} := fun x y z h => by
    ext w
    simp only [mem_insert, mem_singleton]
    exact h w
  rcases hab.lt_or_gt with h1 | h1
  · rcases hbc.lt_or_gt with h3 | h3
    · exact ⟨a, b, c, h1, h3, rfl⟩
    · rcases hac.lt_or_gt with h2 | h2
      · exact ⟨a, c, b, h2, h3, e a c b fun w => by tauto⟩
      · exact ⟨c, a, b, h2, h1, e c a b fun w => by tauto⟩
  · rcases hac.lt_or_gt with h2 | h2
    · exact ⟨b, a, c, h1, h2, e b a c fun w => by tauto⟩
    · rcases hbc.lt_or_gt with h3 | h3
      · exact ⟨b, c, a, h3, h2, e b c a fun w => by tauto⟩
      · exact ⟨c, b, a, h3, h1, e c b a fun w => by tauto⟩

/-- A colouring `T ↦ f (code T)` gives every clique `K↓_S` the profile `m` as soon as the counts of the colours
of `2^a + 2^b + 2^c + 2^x`, `x ∉ {a, b, c}`, are `m` for all `a < b < c`. -/
theorem profile_of_check {n : ℕ} (f : ℕ → Fin 3) (m : Fin 3 → ℕ)
    (h : ∀ a b c : Fin n, a < b → b < c → ∀ k : Fin 3, (univ.filter fun x : Fin n =>
      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ f (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (c : ℕ) + 2 ^ (x : ℕ)) = k).card = m k)
    {S : Finset (Fin n)} (hS : S.card = 3) (k : Fin 3) :
    ((down 4 S).filter fun T : JV n 4 => f (code T.1) = k).card = m k := by
  rw [card_filter_down f hS k]
  obtain ⟨a₀, b₀, c₀, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS
  obtain ⟨a, b, c, h1, h2, he⟩ := exists_sorted hab hac hbc
  rw [he, code_three h1.ne (h1.trans h2).ne h2.ne, ← h a b c h1 h2 k]
  congr 1
  refine filter_congr fun x _ => ?_
  simp only [mem_insert, mem_singleton, not_or, ne_eq, and_assoc]

/-- An enumeration of the `3`-subsets of `{0, …, n−1}`. -/
theorem equiv_three (n : ℕ) {t : ℕ} (ht : n.choose (4 - 1) = t) :
    Nonempty (Fin t ≃ {S : Finset (Fin n) // S.card = 4 - 1}) :=
  ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin, ht])).symm⟩

/-! ### `J(10,4)` -/

/-- The colours of the `4`-subsets of `{0, …, 9}`: the colour of `T` is the base-`4` digit of `tbl10` at
position `code T`. -/
def tbl10 : ℕ :=
  0x000202240018080001201800248040000000021801042080022804001840800000241080280040000840800000000000 +
  (0x000000020002021000000124002804000001020001280840021024801080800000000000000201240001001802002080 <<< 384) +
  (0x000201080210248001082040248000000000000000000000000000020001021800000001000001280002000802042040 <<< 768) +
  (0x000000000000000200000002000201040000000000010210000002240018088000000001000200080001022000201840 <<< 1152) +
  (0x000000000000000200000001000201200000000000000001000000000001022800000002000000240002001802041800 <<< 1536)

/-- The colouring of the `4`-subsets of `{0, …, 9}` with code `N`. -/
def col10 (N : ℕ) : Fin 3 := ⟨(tbl10 >>> (2 * N)) % 4 % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The profile `(2, 2, 3)`. -/
def m10 (c : Fin 3) : ℕ := if c = 2 then 3 else 2

/-- Every `3`-subset `{a, b, c}` of `{0, …, 9}` has profile `(2, 2, 3)` under `col10`. -/
theorem check10 : ∀ a b c : Fin 10, a < b → b < c → ∀ k : Fin 3, (univ.filter fun x : Fin 10 =>
    x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ col10 (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (c : ℕ) + 2 ^ (x : ℕ)) = k).card = m10 k := by
  decide

/-- `L(J(10,4)) = 1470`. -/
theorem tripodL_j104 : tripodL (johnson 10 4) = 1470 := by
  obtain ⟨e⟩ := equiv_three 10 (t := 120) (by decide)
  have hK := decomp (n := 10) (k := 4) (by norm_num) (by norm_num) e
  have h := SntKs.tripodL_eq_of_profile (johnson 10 4) (by norm_num) (by norm_num) hK
    (fun T => col10 (code T.1)) m10 (by decide) (fun a c => profile_of_check col10 m10 check10 (e a).2 c)
  rw [h]
  norm_num

/-! ### `J(11,4)` -/

/-- The `4`-subsets of `{0, …, 10}` on the side `true` of the cut: the bits of `tbl11` at the positions
`code T`. -/
def tbl11 : ℕ :=
  0x000101020006046000021448122060000000010601041220011002280068408000121240140008800448600028800000 +
  (0x000000010001000400000014001216000000000401121068010606201400088000000000000100140001001001040608 <<< 384) +
  (0x000100140016060801100028024068000000000000000000000000010000011200000001000001020001001000140248 <<< 768) +
  (0x000000000000000100000001000000120000000000000110000001060114002800000000000000120001010401021440 <<< 1152) +
  (0x000000000000000100000000000101040000000000000001000000000001000600000001000001000000011200061060 <<< 1536)

/-- The cut of the `4`-subsets of `{0, …, 10}`. -/
def p11 (T : JV 11 4) : Bool := tbl11.testBit (code T.1)

/-- The two-colouring of the `4`-subsets of `{0, …, 10}` with code `N`. -/
def col11 (N : ℕ) : Fin 3 := if tbl11.testBit N then 0 else 1

/-- The profile `(4, 4, 0)`. -/
def m11 (c : Fin 3) : ℕ := if c = 2 then 0 else 4

/-- Every `3`-subset `{a, b, c}` of `{0, …, 10}` has profile `(4, 4, 0)` under `col11`. -/
theorem check11 : ∀ a b c : Fin 11, a < b → b < c → ∀ k : Fin 3, (univ.filter fun x : Fin 11 =>
    x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ col11 (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (c : ℕ) + 2 ^ (x : ℕ)) = k).card = m11 k := by
  decide

/-- `MAXCUT(J(11,4)) = L(J(11,4)) = 2640`. -/
theorem maxcut_tripodL_j114 : maxcut (johnson 11 4) = 2640 ∧ tripodL (johnson 11 4) = 2640 := by
  obtain ⟨e⟩ := equiv_three 11 (t := 165) (by decide)
  have hK := decomp (n := 11) (k := 4) (by norm_num) (by norm_num) e
  have hm : ∀ a c, ((down 4 (e a).1).filter fun T => Tripod.cutPart p11 T = c).card = m11 c :=
    fun a c => profile_of_check col11 m11 check11 (e a).2 c
  have hL := SntKs.tripodL_eq_of_profile (johnson 11 4) (by norm_num) (by norm_num) hK (Tripod.cutPart p11) m11
    (by decide) hm
  have h0 : m11 0 = 4 := by decide
  have h1 : m11 1 = 4 := by decide
  have hcut : cutValue (johnson 11 4) p11 = 2640 := by
    rw [Tripod.cutValue_eq (johnson 11 4) p11,
      SntKs.crossEdges_profile (johnson 11 4) hK (Tripod.cutPart p11) m11 hm (by decide : (0 : Fin 3) ≠ 1), h0, h1]
    norm_num
  have hL' : tripodL (johnson 11 4) = 2640 := by
    rw [hL]
    norm_num
  have hle : cutValue (johnson 11 4) p11 ≤ maxcut (johnson 11 4) := by
    unfold maxcut
    exact le_csSup (Set.finite_range _).bddAbove ⟨p11, rfl⟩
  refine ⟨le_antisymm ?_ (by rw [← hcut]; exact hle), hL'⟩
  rw [← hL']
  exact Tripod.maxcut_le_tripodL (johnson 11 4)

end J104

open J104 in
/-- **Proposition 6.7** (`prop:j104_j114`): `L(J(10,4)) = κ_P(J(10,4)) = κ_m(J(10,4)) = 1470` and
`MAXCUT(J(11,4)) = L(J(11,4)) = κ_P(J(11,4)) = κ_m(J(11,4)) = 2640`. -/
theorem prop_j104_j114 : stmt_prop_j104_j114 := by
  obtain ⟨hP10, hM10⟩ := lem_kjnk_kkt_P 10 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hP11, hM11⟩ := lem_kjnk_kkt_P 11 4 (by norm_num) (by norm_num) (by norm_num)
  have hc10 : Nat.choose 10 (4 - 1) = 120 := by decide
  have hc11 : Nat.choose 11 (4 - 1) = 165 := by decide
  rw [hc10] at hP10 hM10
  rw [hc11] at hP11 hM11
  obtain ⟨hmc, hL11⟩ := maxcut_tripodL_j114
  refine ⟨⟨tripodL_j104, ?_, ?_⟩, ⟨hmc, hL11, ?_, ?_⟩⟩
  · rw [hP10]
    norm_num
  · rw [hM10]
    norm_num
  · rw [hP11]
    norm_num
  · rw [hM11]
    norm_num

end PtolCAT0
