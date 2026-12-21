import PtolCAT0.JN3Gap

/-!
# Counting completions of a pair by gap conditions

For `0 < D < n` and `w ∈ {1, …, n−1} ∖ {D}`, the triple `{0, D, w}` is isosceles iff `w ∈ {−D, 2D, D/2}` (mod `n`).
For `n` odd with `3 ∤ n` these are three distinct admissible residues. For `n ≡ 0 (mod 4)` with `3 ∤ n` there are
`2` for `D` odd, `4` for `D` even with `2D ≠ n` (two halves of `D`), and `2` for `2D = n`.

For a set `{u, v, t}` of three distinct positive gaps with `u + v + t = n`, the triples `{0, D, w}` with gap set
`{u, v, t}` are `w ∈ {u, v, t} ∖ {n − D}` when `n − D` is a gap (then `w < D`) and `w ∈ D + ({u, v, t} ∖ {D})` when `D`
is a gap (then `w > D`), i.e. `2 [D ∈ {u,v,t}] + 2 [n − D ∈ {u,v,t}]` in total.
-/

namespace PtolCAT0

open Finset

namespace JN3

/-- Two of the gaps are equal. -/
def Iso (x y z : ℕ) : Prop := x = y ∨ y = z ∨ x = z

instance (x y z : ℕ) : Decidable (Iso x y z) := inferInstanceAs (Decidable (x = y ∨ y = z ∨ x = z))

/-- A gap predicate evaluated on the cyclic gaps of `{0, D, w}`. -/
def psiP (P : ℕ → ℕ → ℕ → Prop) (n D w : ℕ) : Prop :=
  (w < D ∧ P w (D - w) (n - D)) ∨ (¬ w < D ∧ P D (w - D) (n - w))

instance (P : ℕ → ℕ → ℕ → Prop) [∀ x y z, Decidable (P x y z)] (n D w : ℕ) : Decidable (psiP P n D w) :=
  inferInstanceAs (Decidable ((w < D ∧ P w (D - w) (n - D)) ∨ (¬ w < D ∧ P D (w - D) (n - w))))

theorem psi_eq_zero_iff (Φ : ℕ → ℕ → ℕ → Fin 3) (P : ℕ → ℕ → ℕ → Prop) (hP : ∀ x y z, Φ x y z = 0 ↔ P x y z)
    (n D w : ℕ) : psi Φ n D w = 0 ↔ psiP P n D w := by
  unfold psi psiP
  by_cases h : w < D
  · simp only [h, ↓reduceIte, hP, true_and, not_true_eq_false, false_and, or_false]
  · simp only [h, ↓reduceIte, hP, false_and, not_false_eq_true, true_and, false_or]

/-- `n` odd, `3 ∤ n`: three isosceles completions. -/
theorem iso_odd {n D : ℕ} (hn2 : n % 2 = 1) (hn3 : n % 3 ≠ 0) (hD0 : 0 < D) (hDn : D < n) :
    ((Wset n D).filter fun w => psiP Iso n D w).card = 3 := by
  obtain ⟨x2, hx2⟩ : ∃ x2, (2 * D < n ∧ x2 = 2 * D) ∨ (n ≤ 2 * D ∧ x2 + n = 2 * D) := by
    by_cases h : 2 * D < n
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨2 * D - n, Or.inr ⟨by omega, by omega⟩⟩
  obtain ⟨x3, hx3⟩ : ∃ x3, (D % 2 = 0 ∧ 2 * x3 = D) ∨ (D % 2 = 1 ∧ 2 * x3 = n + D) := by
    rcases Nat.mod_two_eq_zero_or_one D with h | h
    · exact ⟨D / 2, Or.inl ⟨h, by omega⟩⟩
    · exact ⟨(n + D) / 2, Or.inr ⟨h, by omega⟩⟩
  have hset : ((Wset n D).filter fun w => psiP Iso n D w) = {n - D, x2, x3} := by
    ext w
    simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
    simp only [psiP, Iso]
    constructor
    · intro h
      omega
    · intro h
      omega
  rw [hset, card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]

/-- `4 ∣ n`, `3 ∤ n`: two isosceles completions for `D` odd or `2D = n`, four otherwise. -/
theorem iso_four {n D : ℕ} (hn4 : n % 4 = 0) (hn3 : n % 3 ≠ 0) (hD0 : 0 < D) (hDn : D < n) :
    ((Wset n D).filter fun w => psiP Iso n D w).card = if D % 2 = 1 ∨ 2 * D = n then 2 else 4 := by
  obtain ⟨x2, hx2⟩ : ∃ x2, (2 * D < n ∧ x2 = 2 * D) ∨ (n ≤ 2 * D ∧ x2 + n = 2 * D) := by
    by_cases h : 2 * D < n
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨2 * D - n, Or.inr ⟨by omega, by omega⟩⟩
  by_cases hodd : D % 2 = 1
  · rw [ite_eq_left (Or.inl hodd)]
    have hset : ((Wset n D).filter fun w => psiP Iso n D w) = {n - D, x2} := by
      ext w
      simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
      simp only [psiP, Iso]
      constructor
      · intro h
        omega
      · intro h
        omega
    rw [hset, card_pair (by omega)]
  · by_cases hhalf : 2 * D = n
    · rw [ite_eq_left (Or.inr hhalf)]
      have hset : ((Wset n D).filter fun w => psiP Iso n D w) = {D / 2, (n + D) / 2} := by
        ext w
        simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
        simp only [psiP, Iso]
        constructor
        · intro h
          omega
        · intro h
          omega
      rw [hset, card_pair (by omega)]
    · have hne : ¬ (D % 2 = 1 ∨ 2 * D = n) := by omega
      rw [ite_eq_right hne]
      have hset : ((Wset n D).filter fun w => psiP Iso n D w) = {n - D, x2, D / 2, (n + D) / 2} := by
        ext w
        simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
        simp only [psiP, Iso]
        constructor
        · intro h
          omega
        · intro h
          omega
      rw [hset, card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]

/-- `(x, y, z)` is a permutation of `(u, v, t)`. -/
def Perm3 (u v t x y z : ℕ) : Prop :=
  (x = u ∧ y = v ∧ z = t) ∨ (x = u ∧ y = t ∧ z = v) ∨ (x = v ∧ y = u ∧ z = t) ∨
    (x = v ∧ y = t ∧ z = u) ∨ (x = t ∧ y = u ∧ z = v) ∨ (x = t ∧ y = v ∧ z = u)

instance (u v t x y z : ℕ) : Decidable (Perm3 u v t x y z) :=
  inferInstanceAs (Decidable ((x = u ∧ y = v ∧ z = t) ∨ (x = u ∧ y = t ∧ z = v) ∨ (x = v ∧ y = u ∧ z = t) ∨
    (x = v ∧ y = t ∧ z = u) ∨ (x = t ∧ y = u ∧ z = v) ∨ (x = t ∧ y = v ∧ z = u)))

theorem perm3_cyc {u v t x y z : ℕ} : Perm3 u v t y z x ↔ Perm3 u v t x y z := by
  unfold Perm3
  tauto

theorem perm3_swap {u v t x y z : ℕ} : Perm3 u v t y x z ↔ Perm3 u v t x y z := by
  unfold Perm3
  tauto

theorem perm3_tswap12 {u v t x y z : ℕ} : Perm3 u v t x y z ↔ Perm3 v u t x y z := by
  unfold Perm3
  tauto

theorem perm3_tswap23 {u v t x y z : ℕ} : Perm3 u v t x y z ↔ Perm3 u t v x y z := by
  unfold Perm3
  tauto

theorem perm3_zu {u v t x y : ℕ} (huv : u ≠ v) (hut : u ≠ t) :
    Perm3 u v t x y u ↔ (x = v ∧ y = t) ∨ (x = t ∧ y = v) := by
  unfold Perm3
  constructor
  · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h1, h2, -⟩ | ⟨-, -, h⟩ | ⟨h1, h2, -⟩)
    · exact absurd h hut
    · exact absurd h huv
    · exact absurd h hut
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd h huv
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl⟩))))

theorem perm3_zv {u v t x y : ℕ} (huv : u ≠ v) (hvt : v ≠ t) :
    Perm3 u v t x y v ↔ (x = u ∧ y = t) ∨ (x = t ∧ y = u) := by
  rw [perm3_tswap12]
  exact perm3_zu (Ne.symm huv) hvt

theorem perm3_zt {u v t x y : ℕ} (hut : u ≠ t) (hvt : v ≠ t) :
    Perm3 u v t x y t ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [perm3_tswap23, perm3_tswap12]
  exact perm3_zu (Ne.symm hut) (Ne.symm hvt)

theorem perm3_xu {u v t y z : ℕ} (huv : u ≠ v) (hut : u ≠ t) :
    Perm3 u v t u y z ↔ (y = v ∧ z = t) ∨ (y = t ∧ z = v) := by
  rw [← perm3_cyc]
  exact perm3_zu huv hut

theorem perm3_xv {u v t y z : ℕ} (huv : u ≠ v) (hvt : v ≠ t) :
    Perm3 u v t v y z ↔ (y = u ∧ z = t) ∨ (y = t ∧ z = u) := by
  rw [← perm3_cyc]
  exact perm3_zv huv hvt

theorem perm3_xt {u v t y z : ℕ} (hut : u ≠ t) (hvt : v ≠ t) :
    Perm3 u v t t y z ↔ (y = u ∧ z = v) ∨ (y = v ∧ z = u) := by
  rw [← perm3_cyc]
  exact perm3_zt hut hvt

theorem half_lt {n D u v t : ℕ} (hsum : u + v + t = n) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (huv : u ≠ v)
    (hut : u ≠ t) (hvt : v ≠ t) (hDn : D < n) :
    ((Wset n D).filter fun w => w < D ∧ Perm3 u v t w (D - w) (n - D)).card =
      2 * (if n - D = u ∨ n - D = v ∨ n - D = t then 1 else 0) := by
  by_cases h : n - D = u ∨ n - D = v ∨ n - D = t
  · rw [ite_eq_left h]
    rcases h with h | h | h
    · have hs : ((Wset n D).filter fun w => w < D ∧ Perm3 u v t w (D - w) (n - D)) = {v, t} := by
        ext w
        simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
        rw [h, perm3_zu huv hut]
        constructor
        · intro h'
          omega
        · intro h'
          omega
      rw [hs, card_pair hvt]
    · have hs : ((Wset n D).filter fun w => w < D ∧ Perm3 u v t w (D - w) (n - D)) = {u, t} := by
        ext w
        simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
        rw [h, perm3_zv huv hvt]
        constructor
        · intro h'
          omega
        · intro h'
          omega
      rw [hs, card_pair hut]
    · have hs : ((Wset n D).filter fun w => w < D ∧ Perm3 u v t w (D - w) (n - D)) = {u, v} := by
        ext w
        simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
        rw [h, perm3_zt hut hvt]
        constructor
        · intro h'
          omega
        · intro h'
          omega
      rw [hs, card_pair huv]
  · rw [ite_eq_right h]
    have hs : ((Wset n D).filter fun w => w < D ∧ Perm3 u v t w (D - w) (n - D)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ h'
      have hz : n - D = u ∨ n - D = v ∨ n - D = t := by
        unfold Perm3 at h'
        rcases h'.2 with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩ <;>
          simp only [h3, true_or, or_true]
      exact h hz
    simp only [hs, card_empty, mul_zero]

theorem half_gt {n D u v t : ℕ} (hsum : u + v + t = n) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (huv : u ≠ v)
    (hut : u ≠ t) (hvt : v ≠ t) (hDn : D < n) :
    ((Wset n D).filter fun w => ¬ w < D ∧ Perm3 u v t D (w - D) (n - w)).card =
      2 * (if D = u ∨ D = v ∨ D = t then 1 else 0) := by
  by_cases h : D = u ∨ D = v ∨ D = t
  · rw [ite_eq_left h]
    rcases h with h | h | h
    · have hs : ((Wset n D).filter fun w => ¬ w < D ∧ Perm3 u v t D (w - D) (n - w)) = {D + v, D + t} := by
        ext w
        simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
        rw [h, perm3_xu huv hut]
        constructor
        · intro h'
          omega
        · intro h'
          omega
      rw [hs, card_pair (by omega)]
    · have hs : ((Wset n D).filter fun w => ¬ w < D ∧ Perm3 u v t D (w - D) (n - w)) = {D + u, D + t} := by
        ext w
        simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
        rw [h, perm3_xv huv hvt]
        constructor
        · intro h'
          omega
        · intro h'
          omega
      rw [hs, card_pair (by omega)]
    · have hs : ((Wset n D).filter fun w => ¬ w < D ∧ Perm3 u v t D (w - D) (n - w)) = {D + u, D + v} := by
        ext w
        simp only [Wset, mem_filter, mem_range, mem_insert, mem_singleton]
        rw [h, perm3_xt hut hvt]
        constructor
        · intro h'
          omega
        · intro h'
          omega
      rw [hs, card_pair (by omega)]
  · rw [ite_eq_right h]
    have hs : ((Wset n D).filter fun w => ¬ w < D ∧ Perm3 u v t D (w - D) (n - w)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ h'
      have hz : D = u ∨ D = v ∨ D = t := by
        unfold Perm3 at h'
        rcases h'.2 with ⟨h3, -, -⟩ | ⟨h3, -, -⟩ | ⟨h3, -, -⟩ | ⟨h3, -, -⟩ | ⟨h3, -, -⟩ | ⟨h3, -, -⟩ <;>
          simp only [h3, true_or, or_true]
      exact h hz
    simp only [hs, card_empty, mul_zero]

/-- The completions of `{0, D}` with gap set `{u, v, t}`. -/
theorem perm_count {n D u v t : ℕ} (hsum : u + v + t = n) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (huv : u ≠ v)
    (hut : u ≠ t) (hvt : v ≠ t) (hDn : D < n) :
    ((Wset n D).filter fun w => psiP (Perm3 u v t) n D w).card =
      2 * ((if D = u ∨ D = v ∨ D = t then 1 else 0) + (if n - D = u ∨ n - D = v ∨ n - D = t then 1 else 0)) := by
  have hsplit : ((Wset n D).filter fun w => psiP (Perm3 u v t) n D w) =
      ((Wset n D).filter fun w => w < D ∧ Perm3 u v t w (D - w) (n - D)) ∪
        ((Wset n D).filter fun w => ¬ w < D ∧ Perm3 u v t D (w - D) (n - w)) := by
    ext w
    simp only [mem_union, mem_filter]
    simp only [psiP, and_or_left]
  have hdisj : Disjoint ((Wset n D).filter fun w => w < D ∧ Perm3 u v t w (D - w) (n - D))
      ((Wset n D).filter fun w => ¬ w < D ∧ Perm3 u v t D (w - D) (n - w)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  rw [hsplit, card_union_of_disjoint hdisj, half_lt hsum hu hv ht huv hut hvt hDn,
    half_gt hsum hu hv ht huv hut hvt hDn]
  ring

end JN3

end PtolCAT0
