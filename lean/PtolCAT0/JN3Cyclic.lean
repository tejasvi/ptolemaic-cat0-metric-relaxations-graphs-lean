import PtolCAT0.JN3Iso
import PtolCAT0.OddEven

/-!
# Theorem 6.9, Cases 3 and 4: cyclic colourings of the triples of `ℤ_n`

*Case 3* (`n ≥ 11` odd, `3 ∤ n`). Colour `T ⊂ ℤ_n` by the chirality of its cyclic gap triple: `0` if isosceles,
otherwise `1` or `2` according as the gaps increase or decrease cyclically from the smallest one. A pair `{a, b}`
has three isosceles completions and the reflection `z ↦ a + b − z` exchanges the colours `1` and `2`, so every pair
has profile `(3, (n−5)/2, (n−5)/2)`.

*Case 4* (`n = 4k`, `k ≥ 4`, `3 ∤ k`). Let `(a_j, b_j, c_j)` (`j < k`) be the triples of Lemma 6.8; as
`a_j + b_j = c_j` or `a_j + b_j + c_j = 4k`, the gap set `G_j = {a_j, b_j, 4k − a_j − b_j}` consists of three
distinct gaps with pair-distances `a_j, b_j, c_j`. Colour `T` by `0` if its gap set is some `G_j`, by chirality
otherwise. For a pair at difference `D`, the completions with gap set `G_j` number `2 [D ∈ G_j] + 2 [4k − D ∈ G_j]`,
and `[D ∈ G_j] + [4k − D ∈ G_j] = [d ∈ {a_j, b_j, c_j}]` for the distance `d = min(D, 4k − D) < 2k` (twice that for
`d = 2k`). Lemma 6.8(2) gives `2` triples containing an odd `d` and `1` containing an even `d`; with `2` isosceles
completions for `D` odd or `D = 2k` and `4` for `D` even otherwise, every pair has `6` completions of colour `0`
and profile `(6, 2k − 4, 2k − 4)`.
-/

namespace PtolCAT0

open Finset

namespace JN3

/-- The gap triple is a permutation of `(a_j, b_j, 4k − a_j − b_j)` for some `j`. -/
def Zq (k : ℕ) (a b : Fin k → ℕ) (x y z : ℕ) : Prop :=
  ∃ j : Fin k, Perm3 (a j) (b j) (4 * k - a j - b j) x y z

instance (k : ℕ) (a b : Fin k → ℕ) (x y z : ℕ) : Decidable (Zq k a b x y z) :=
  inferInstanceAs (Decidable (∃ j : Fin k, Perm3 (a j) (b j) (4 * k - a j - b j) x y z))

/-- Colour `0` on the gap sets `G_j`, chirality otherwise. -/
def phi4 (k : ℕ) (a b : Fin k → ℕ) (x y z : ℕ) : Fin 3 := if Zq k a b x y z then 0 else chir x y z

variable {k : ℕ} {a b : Fin k → ℕ}

theorem zq_cyc {x y z : ℕ} : Zq k a b y z x ↔ Zq k a b x y z := exists_congr fun _ => perm3_cyc

theorem zq_swap {x y z : ℕ} : Zq k a b y x z ↔ Zq k a b x y z := exists_congr fun _ => perm3_swap

theorem phi4_cyc : Cyc (phi4 k a b) := by
  intro x y z
  unfold phi4
  by_cases h : Zq k a b x y z
  · rw [ite_eq_left (zq_cyc.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (zq_cyc.mp h')), ite_eq_right h]
    exact chir_cyc x y z

theorem phi4_rev : Rev (phi4 k a b) := by
  intro x y z
  unfold phi4
  by_cases h : Zq k a b x y z
  · rw [ite_eq_left (zq_swap.mpr h), ite_eq_left h, show swp 0 = 0 from rfl]
  · rw [ite_eq_right (fun h' => h (zq_swap.mp h')), ite_eq_right h]
    exact chir_rev x y z

theorem phi4_eq_zero (x y z : ℕ) : phi4 k a b x y z = 0 ↔ (Iso x y z ∨ Zq k a b x y z) := by
  unfold phi4
  by_cases h : Zq k a b x y z
  · rw [ite_eq_left h]
    exact ⟨fun _ => Or.inr h, fun _ => rfl⟩
  · rw [ite_eq_right h, chir_eq_zero]
    exact ⟨fun h' => Or.inl h', fun h' => h'.resolve_right h⟩

theorem psiP_or (P Q : ℕ → ℕ → ℕ → Prop) (n D w : ℕ) :
    psiP (fun x y z => P x y z ∨ Q x y z) n D w ↔ psiP P n D w ∨ psiP Q n D w := by
  unfold psiP
  tauto

theorem perm3_not_iso {u v t x y z : ℕ} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) (h : Perm3 u v t x y z) :
    ¬ Iso x y z := by
  unfold Perm3 at h
  unfold Iso
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;> omega

theorem perm3_unique {u v t u' v' t' x y z : ℕ} (h1 : u < v) (h2 : v < t) (h1' : u' < v') (h2' : v' < t')
    (h : Perm3 u v t x y z) (h' : Perm3 u' v' t' x y z) : u = u' ∧ v = v' := by
  unfold Perm3 at h h'
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;> omega

theorem e_lt {k a b c D : ℕ} (h1 : 1 ≤ a) (h2 : a < b) (h3 : b < c) (h4 : c ≤ 2 * k)
    (hs : a + b = c ∨ a + b + c = 4 * k) (hD0 : 0 < D) (hD : D < 2 * k) :
    (if D = a ∨ D = b ∨ D = 4 * k - a - b then 1 else 0) +
        (if 4 * k - D = a ∨ 4 * k - D = b ∨ 4 * k - D = 4 * k - a - b then 1 else 0) =
      (if a = D ∨ b = D ∨ c = D then 1 else 0) := by
  split_ifs <;> omega

theorem e_gt {k a b c D : ℕ} (h1 : 1 ≤ a) (h2 : a < b) (h3 : b < c) (h4 : c ≤ 2 * k)
    (hs : a + b = c ∨ a + b + c = 4 * k) (hD : 2 * k < D) (hDn : D < 4 * k) :
    (if D = a ∨ D = b ∨ D = 4 * k - a - b then 1 else 0) +
        (if 4 * k - D = a ∨ 4 * k - D = b ∨ 4 * k - D = 4 * k - a - b then 1 else 0) =
      (if a = 4 * k - D ∨ b = 4 * k - D ∨ c = 4 * k - D then 1 else 0) := by
  split_ifs <;> omega

theorem e_eq {k a b c D : ℕ} (h1 : 1 ≤ a) (h2 : a < b) (h3 : b < c) (h4 : c ≤ 2 * k)
    (hs : a + b = c ∨ a + b + c = 4 * k) (hD : D = 2 * k) :
    (if D = a ∨ D = b ∨ D = 4 * k - a - b then 1 else 0) +
        (if 4 * k - D = a ∨ 4 * k - D = b ∨ 4 * k - D = 4 * k - a - b then 1 else 0) =
      2 * (if a = 2 * k ∨ b = 2 * k ∨ c = 2 * k then 1 else 0) := by
  split_ifs <;> omega

/-- `n = 4k`: every pair has six completions of colour `0`. -/
theorem zero_count4 (hk3 : k % 3 ≠ 0) (c : Fin k → ℕ) (hinj : Function.Injective fun j => (a j, b j, c j))
    (hrange : ∀ j, 1 ≤ a j ∧ a j < b j ∧ b j < c j ∧ c j ≤ 2 * k)
    (hsum : ∀ j, a j + b j = c j ∨ a j + b j + c j = 4 * k)
    (hodd : ∀ x < k, (univ.filter fun j => a j = 2 * x + 1 ∨ b j = 2 * x + 1 ∨ c j = 2 * x + 1).card = 2)
    (heven : ∀ i : Fin k, (univ.filter fun j => a j = 2 * (i.val + 1) ∨ b j = 2 * (i.val + 1) ∨
      c j = 2 * (i.val + 1)).card = 1)
    {D : ℕ} (hD0 : 0 < D) (hDn : D < 4 * k) :
    ((Wset (4 * k) D).filter fun w => psi (phi4 k a b) (4 * k) D w = 0).card = 6 := by
  have hG : ∀ j, 0 < a j ∧ a j < b j ∧ b j < 4 * k - a j - b j ∧ a j + b j + (4 * k - a j - b j) = 4 * k := by
    intro j
    have h1 := hrange j
    have h2 := hsum j
    omega
  have hz : ((Wset (4 * k) D).filter fun w => psi (phi4 k a b) (4 * k) D w = 0) =
      ((Wset (4 * k) D).filter fun w => psiP Iso (4 * k) D w) ∪
        ((Wset (4 * k) D).filter fun w => psiP (Zq k a b) (4 * k) D w) := by
    ext w
    simp only [mem_union, mem_filter]
    rw [psi_eq_zero_iff (phi4 k a b) (fun x y z => Iso x y z ∨ Zq k a b x y z) phi4_eq_zero, psiP_or,
      and_or_left]
  have hdisj : Disjoint ((Wset (4 * k) D).filter fun w => psiP Iso (4 * k) D w)
      ((Wset (4 * k) D).filter fun w => psiP (Zq k a b) (4 * k) D w) := by
    rw [Finset.disjoint_filter]
    intro w _ h1 h2
    unfold psiP at h1
    unfold psiP Zq at h2
    rcases h1 with ⟨hl, hi⟩ | ⟨hl, hi⟩ <;> rcases h2 with ⟨hl', j, hj⟩ | ⟨hl', j, hj⟩
    · exact perm3_not_iso (by have := hG j; omega) (by have := hG j; omega) (by have := hG j; omega) hj hi
    · exact hl' hl
    · exact hl hl'
    · exact perm3_not_iso (by have := hG j; omega) (by have := hG j; omega) (by have := hG j; omega) hj hi
  have hbU : ((Wset (4 * k) D).filter fun w => psiP (Zq k a b) (4 * k) D w) =
      univ.biUnion fun j => (Wset (4 * k) D).filter fun w =>
        psiP (Perm3 (a j) (b j) (4 * k - a j - b j)) (4 * k) D w := by
    ext w
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    unfold psiP Zq
    constructor
    · rintro ⟨hw, ⟨hl, j, hj⟩ | ⟨hl, j, hj⟩⟩
      · exact ⟨j, hw, Or.inl ⟨hl, hj⟩⟩
      · exact ⟨j, hw, Or.inr ⟨hl, hj⟩⟩
    · rintro ⟨j, hw, ⟨hl, hj⟩ | ⟨hl, hj⟩⟩
      · exact ⟨hw, Or.inl ⟨hl, j, hj⟩⟩
      · exact ⟨hw, Or.inr ⟨hl, j, hj⟩⟩
  have hpd : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint fun j => (Wset (4 * k) D).filter fun w =>
      psiP (Perm3 (a j) (b j) (4 * k - a j - b j)) (4 * k) D w := by
    intro j _ j' _ hne
    show Disjoint _ _
    refine Finset.disjoint_left.mpr fun w hw hw' => hne ?_
    obtain ⟨-, h1⟩ := mem_filter.mp hw
    obtain ⟨-, h2⟩ := mem_filter.mp hw'
    unfold psiP at h1 h2
    have hu : a j = a j' ∧ b j = b j' := by
      have g1 := hG j
      have g2 := hG j'
      rcases h1 with ⟨hl, p1⟩ | ⟨hl, p1⟩ <;> rcases h2 with ⟨hl', p2⟩ | ⟨hl', p2⟩
      · exact perm3_unique g1.2.1 g1.2.2.1 g2.2.1 g2.2.2.1 p1 p2
      · exact absurd hl hl'
      · exact absurd hl' hl
      · exact perm3_unique g1.2.1 g1.2.2.1 g2.2.1 g2.2.2.1 p1 p2
    have hc : c j = c j' := by
      have := hrange j
      have := hrange j'
      have := hsum j
      have := hsum j'
      omega
    apply hinj
    show (a j, b j, c j) = (a j', b j', c j')
    rw [hu.1, hu.2, hc]
  have hpc : ∀ j : Fin k, ((Wset (4 * k) D).filter fun w =>
      psiP (Perm3 (a j) (b j) (4 * k - a j - b j)) (4 * k) D w).card =
      2 * ((if D = a j ∨ D = b j ∨ D = 4 * k - a j - b j then 1 else 0) +
        (if 4 * k - D = a j ∨ 4 * k - D = b j ∨ 4 * k - D = 4 * k - a j - b j then 1 else 0)) := by
    intro j
    have g := hG j
    exact perm_count g.2.2.2 g.1 (by omega) (by omega) (by omega) (by omega) (by omega) hDn
  have hiso := iso_four (n := 4 * k) (by omega) (by omega) hD0 hDn
  rw [hz, card_union_of_disjoint hdisj, hiso, hbU, card_biUnion hpd, Finset.sum_congr rfl fun j _ => hpc j,
    ← Finset.mul_sum]
  have hFo : ∀ y, y % 2 = 1 → y < 2 * k → (univ.filter fun j => a j = y ∨ b j = y ∨ c j = y).card = 2 := by
    intro y hy1 hy2
    have h := hodd ((y - 1) / 2) (by omega)
    rwa [show 2 * ((y - 1) / 2) + 1 = y by omega] at h
  have hFe : ∀ y, y % 2 = 0 → 0 < y → y ≤ 2 * k →
      (univ.filter fun j => a j = y ∨ b j = y ∨ c j = y).card = 1 := by
    intro y hy1 hy2 hy3
    have hlt : y / 2 - 1 < k := by omega
    have h := heven ⟨y / 2 - 1, hlt⟩
    have e : 2 * ((⟨y / 2 - 1, hlt⟩ : Fin k).val + 1) = y := by
      show 2 * (y / 2 - 1 + 1) = y
      omega
    rwa [e] at h
  rcases lt_trichotomy D (2 * k) with hlt | heq | hgt
  · have hE : (∑ j : Fin k, ((if D = a j ∨ D = b j ∨ D = 4 * k - a j - b j then 1 else 0) +
        (if 4 * k - D = a j ∨ 4 * k - D = b j ∨ 4 * k - D = 4 * k - a j - b j then 1 else 0))) =
        (univ.filter fun j => a j = D ∨ b j = D ∨ c j = D).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ =>
        e_lt (hrange j).1 (hrange j).2.1 (hrange j).2.2.1 (hrange j).2.2.2 (hsum j) hD0 hlt
    rcases Nat.mod_two_eq_zero_or_one D with hp | hp
    · have h1 := hFe D hp hD0 (by omega)
      have h2 : ¬ (D % 2 = 1 ∨ 2 * D = 4 * k) := by omega
      have h3 : (if D % 2 = 1 ∨ 2 * D = 4 * k then 2 else 4) = 4 := ite_eq_right h2
      omega
    · have h1 := hFo D hp hlt
      have h3 : (if D % 2 = 1 ∨ 2 * D = 4 * k then 2 else 4) = 2 := ite_eq_left (Or.inl hp)
      omega
  · have hE : (∑ j : Fin k, ((if D = a j ∨ D = b j ∨ D = 4 * k - a j - b j then 1 else 0) +
        (if 4 * k - D = a j ∨ 4 * k - D = b j ∨ 4 * k - D = 4 * k - a j - b j then 1 else 0))) =
        2 * (univ.filter fun j => a j = 2 * k ∨ b j = 2 * k ∨ c j = 2 * k).card := by
      rw [Finset.card_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ =>
        e_eq (hrange j).1 (hrange j).2.1 (hrange j).2.2.1 (hrange j).2.2.2 (hsum j) heq
    have h1 := hFe (2 * k) (by omega) (by omega) le_rfl
    have h2 : D % 2 = 1 ∨ 2 * D = 4 * k := Or.inr (by omega)
    have h3 : (if D % 2 = 1 ∨ 2 * D = 4 * k then 2 else 4) = 2 := ite_eq_left h2
    omega
  · have hE : (∑ j : Fin k, ((if D = a j ∨ D = b j ∨ D = 4 * k - a j - b j then 1 else 0) +
        (if 4 * k - D = a j ∨ 4 * k - D = b j ∨ 4 * k - D = 4 * k - a j - b j then 1 else 0))) =
        (univ.filter fun j => a j = 4 * k - D ∨ b j = 4 * k - D ∨ c j = 4 * k - D).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ =>
        e_gt (hrange j).1 (hrange j).2.1 (hrange j).2.2.1 (hrange j).2.2.2 (hsum j) hgt hDn
    rcases Nat.mod_two_eq_zero_or_one D with hp | hp
    · have h1 := hFe (4 * k - D) (by omega) (by omega) (by omega)
      have h2 : ¬ (D % 2 = 1 ∨ 2 * D = 4 * k) := by omega
      have h3 : (if D % 2 = 1 ∨ 2 * D = 4 * k then 2 else 4) = 4 := ite_eq_right h2
      omega
    · have h1 := hFo (4 * k - D) (by omega) (by omega)
      have h3 : (if D % 2 = 1 ∨ 2 * D = 4 * k then 2 else 4) = 2 := ite_eq_left (Or.inl hp)
      omega

end JN3

open JN3

/-- **Theorem 6.9(2), Case 3**: for `n ≥ 11` odd with `3 ∤ n`, the chirality colouring gives every pair of `ℤ_n`
the profile `(3, (n−5)/2, (n−5)/2)`. -/
theorem jn3_profile_case3 : ∀ n : ℕ, 11 ≤ n → n % 2 = 1 → n % 3 ≠ 0 →
    ∃ π : {T : Finset (Fin n) // T.card = 3} → Fin 3, ∃ m : Fin 3 → ℕ, (∀ c, m c ≤ (n - 2) / 2) ∧
      JohnsonProfile n 3 π m := by
  intro n hn hn2 hn3
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun T => colF n chir T.1, ![3, (n - 2 - 3) / 2, (n - 2 - 3) / 2], ?_,
    profile_main chir chir_cyc chir_rev 3 fun D hD0 hDn => ?_⟩
  · intro c
    rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c with rfl | rfl | rfl
    · show 3 ≤ (n - 2) / 2
      omega
    · show (n - 2 - 3) / 2 ≤ (n - 2) / 2
      omega
    · show (n - 2 - 3) / 2 ≤ (n - 2) / 2
      omega
  · rw [Finset.filter_congr fun w _ => psi_eq_zero_iff chir Iso chir_eq_zero n D w]
    exact iso_odd hn2 hn3 hD0 hDn

/-- **Theorem 6.9(2), Case 4**: for `n = 4k` with `k ≥ 4` and `3 ∤ k`, modifying the chirality colouring by the
triples of Lemma 6.8 gives every pair of `ℤ_n` the profile `(6, 2k − 4, 2k − 4)`. -/
theorem jn3_profile_case4 : ∀ n : ℕ, 16 ≤ n → n % 4 = 0 → n % 3 ≠ 0 →
    ∃ π : {T : Finset (Fin n) // T.card = 3} → Fin 3, ∃ m : Fin 3 → ℕ, (∀ c, m c ≤ (n - 2) / 2) ∧
      JohnsonProfile n 3 π m := by
  intro n hn hn4 hn3
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
  have : NeZero (4 * k) := ⟨by omega⟩
  obtain ⟨a, b, c, hinj, hrange, -, hsum, hodd, heven⟩ := lem_oddeven k (by omega)
  refine ⟨fun T => colF (4 * k) (phi4 k a b) T.1, ![6, (4 * k - 2 - 6) / 2, (4 * k - 2 - 6) / 2], ?_,
    profile_main (phi4 k a b) phi4_cyc phi4_rev 6 fun D hD0 hDn =>
      zero_count4 (by omega) c hinj hrange hsum hodd heven hD0 hDn⟩
  intro c'
  rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c' with rfl | rfl | rfl
  · show 6 ≤ (4 * k - 2) / 2
    omega
  · show (4 * k - 2 - 6) / 2 ≤ (4 * k - 2) / 2
    omega
  · show (4 * k - 2 - 6) / 2 ≤ (4 * k - 2) / 2
    omega

end PtolCAT0
