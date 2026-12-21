import PtolCAT0.Spec7
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Colourings of `3`-subsets of `ℤ_n` by cyclic gap triples

A `3`-subset `T = {a < b < c}` of `{0, …, n−1}` has cyclic gaps `(b − a, c − b, n + a − c)`. For a colouring `Φ` of
gap triples invariant under cyclic rotation, `colF n Φ T := Φ(gaps of T)` is invariant under rotation of `ℤ_n`. For
a pair `{a < b}` with `D = b − a`, the completions `{a, b, z}` correspond to `w = z − a ∈ {1, …, n−1} ∖ {D}`, and the
gaps of `{0, D, w}` are `(w, D − w, n − D)` for `w < D` and `(D, w − D, n − w)` for `w > D`. If moreover reversing
the cyclic order of the gaps swaps the colours `1` and `2`, the reflection `w ↦ D − w (mod n)` shows that the colours
`1` and `2` occur equally often, so the profile of every pair is determined by the number of completions of colour
`0`.
-/

namespace PtolCAT0

open Finset

namespace JN3

/-- Swap of the colours `1` and `2`. -/
def swp (c : Fin 3) : Fin 3 := ![0, 2, 1] c

/-- Chirality of a gap triple: `0` if two gaps are equal, `1` if the gaps increase cyclically, `2` if they decrease
cyclically. -/
def chir (x y z : ℕ) : Fin 3 :=
  if x = y ∨ y = z ∨ x = z then 0 else if (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) then 1 else 2

/-- `Φ` is invariant under cyclic rotation of the gaps. -/
def Cyc (Φ : ℕ → ℕ → ℕ → Fin 3) : Prop := ∀ x y z, Φ y z x = Φ x y z

/-- Reversing the cyclic order of the gaps swaps the colours `1` and `2`. -/
def Rev (Φ : ℕ → ℕ → ℕ → Fin 3) : Prop := ∀ x y z, Φ y x z = swp (Φ x y z)

theorem chir_cyc : Cyc chir := by
  intro x y z
  unfold chir
  split_ifs <;> first | rfl | (exfalso; omega)

theorem chir_rev : Rev chir := by
  intro x y z
  unfold chir swp
  split_ifs <;> first | rfl | (exfalso; omega)

theorem chir_eq_zero (x y z : ℕ) : chir x y z = 0 ↔ (x = y ∨ y = z ∨ x = z) := by
  unfold chir
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

theorem phi_congr (Φ : ℕ → ℕ → ℕ → Fin 3) {x y z x' y' z' : ℕ} (h1 : x = x') (h2 : y = y') (h3 : z = z') :
    Φ x y z = Φ x' y' z' := by
  rw [h1, h2, h3]

/-- The colour of `T = {a < b < c}`: `Φ` applied to the cyclic gaps `(b − a, c − b, n + a − c)`. -/
def colF (n : ℕ) (Φ : ℕ → ℕ → ℕ → Fin 3) (T : Finset (Fin n)) : Fin 3 :=
  if h : T.card = 3 then
    Φ ((T.orderEmbOfFin h 1 : ℕ) - (T.orderEmbOfFin h 0 : ℕ))
      ((T.orderEmbOfFin h 2 : ℕ) - (T.orderEmbOfFin h 1 : ℕ))
      (n + (T.orderEmbOfFin h 0 : ℕ) - (T.orderEmbOfFin h 2 : ℕ))
  else 0

theorem orderEmb_triple {n : ℕ} {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (h : ({x, y, z} : Finset (Fin n)).card = 3) :
    ({x, y, z} : Finset (Fin n)).orderEmbOfFin h 0 = x ∧ ({x, y, z} : Finset (Fin n)).orderEmbOfFin h 1 = y ∧
      ({x, y, z} : Finset (Fin n)).orderEmbOfFin h 2 = z := by
  have m0 := Finset.orderEmbOfFin_mem ({x, y, z} : Finset (Fin n)) h 0
  have m1 := Finset.orderEmbOfFin_mem ({x, y, z} : Finset (Fin n)) h 1
  have m2 := Finset.orderEmbOfFin_mem ({x, y, z} : Finset (Fin n)) h 2
  have l01 := (({x, y, z} : Finset (Fin n)).orderEmbOfFin h).strictMono (show (0 : Fin 3) < 1 by decide)
  have l12 := (({x, y, z} : Finset (Fin n)).orderEmbOfFin h).strictMono (show (1 : Fin 3) < 2 by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at m0 m1 m2
  simp only [Fin.ext_iff]
  rw [Fin.lt_def] at l01 l12 hxy hyz
  omega

theorem colF_triple {n : ℕ} (Φ : ℕ → ℕ → ℕ → Fin 3) {x y z : Fin n} (hxy : x < y) (hyz : y < z) :
    colF n Φ {x, y, z} = Φ ((y : ℕ) - x) ((z : ℕ) - y) (n + x - z) := by
  have hT : ({x, y, z} : Finset (Fin n)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, ne_of_lt hxy, ne_of_lt (hxy.trans hyz), ne_of_lt hyz, rfl⟩
  unfold colF
  split_ifs
  obtain ⟨h0, h1, h2⟩ := orderEmb_triple hxy hyz hT
  rw [h0, h1, h2]

/-- The colour of `{0, D, w}` (`0 < w < n`, `w ≠ D`) from its cyclic gaps. -/
def psi (Φ : ℕ → ℕ → ℕ → Fin 3) (n D w : ℕ) : Fin 3 :=
  if w < D then Φ w (D - w) (n - D) else Φ D (w - D) (n - w)

theorem colF_insert {n : ℕ} (Φ : ℕ → ℕ → ℕ → Fin 3) (hc : Cyc Φ) {a b z : Fin n} (hab : a < b)
    (hza : z ≠ a) (hzb : z ≠ b) :
    colF n Φ (insert z {a, b}) = psi Φ n ((b : ℕ) - a) ((z - a : Fin n) : ℕ) := by
  have hab' : (a : ℕ) < b := hab
  have hzn := z.isLt
  have hbn := b.isLt
  rcases lt_or_gt_of_ne hza with h1 | h1
  · have h1' : (z : ℕ) < a := h1
    have hv : ((z - a : Fin n) : ℕ) = n + z - a := Fin.coe_sub_iff_lt.mpr h1
    have h3 : ¬ (n + (z : ℕ) - a < (b : ℕ) - a) := by omega
    rw [colF_triple Φ h1 hab, hv, psi, ite_eq_right h3, ← hc ((a : ℕ) - z) ((b : ℕ) - a) (n + z - b)]
    exact phi_congr Φ rfl (by omega) (by omega)
  · have h1' : (a : ℕ) < z := h1
    have hv : ((z - a : Fin n) : ℕ) = z - a := Fin.coe_sub_iff_le.mpr (le_of_lt h1)
    rcases lt_or_gt_of_ne hzb with h2 | h2
    · have h2' : (z : ℕ) < b := h2
      have hs : (insert z {a, b} : Finset (Fin n)) = {a, z, b} := Finset.insert_comm z a {b}
      have h3 : (z : ℕ) - a < (b : ℕ) - a := by omega
      rw [hs, colF_triple Φ h1 h2, hv, psi, ite_eq_left h3]
      exact phi_congr Φ rfl (by omega) (by omega)
    · have h2' : (b : ℕ) < z := h2
      have hs : (insert z {a, b} : Finset (Fin n)) = {a, b, z} := by
        rw [Finset.insert_comm z a {b}, Finset.pair_comm z b]
      have h3 : ¬ ((z : ℕ) - a < (b : ℕ) - a) := by omega
      rw [hs, colF_triple Φ hab h2, hv, psi, ite_eq_right h3]
      exact phi_congr Φ rfl (by omega) (by omega)

/-- The residues `w ∈ {1, …, n−1} ∖ {D}`. -/
def Wset (n D : ℕ) : Finset ℕ := (range n).filter fun w => w ≠ 0 ∧ w ≠ D

theorem card_Wset {n D : ℕ} (hD0 : 0 < D) (hDn : D < n) : (Wset n D).card = n - 2 := by
  have h : Wset n D = ((range n).erase D).erase 0 := by
    ext w
    simp only [Wset, mem_filter, mem_range, mem_erase]
    tauto
  rw [h, card_erase_of_mem (by simp only [mem_erase, mem_range]; omega),
    card_erase_of_mem (by simp only [mem_range]; omega), card_range]
  omega

/-- Completions of a pair correspond to `3`-subsets containing it. -/
theorem card_T_eq_card_z {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 2) (P : Finset (Fin n) → Prop)
    [DecidablePred P] :
    (univ.filter fun T : {T : Finset (Fin n) // T.card = 3} => S ⊆ T.1 ∧ P T.1).card =
      (univ.filter fun z : Fin n => z ∉ S ∧ P (insert z S)).card := by
  symm
  refine Finset.card_bij (fun z hz => ⟨insert z S, by
      rw [Finset.card_insert_of_notMem (mem_filter.mp hz).2.1, hS]⟩) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, Finset.subset_insert z S, (mem_filter.mp hz).2.2⟩
  · intro z₁ hz₁ z₂ hz₂ h
    have h' : insert z₁ S = insert z₂ S := congrArg Subtype.val h
    have hm : z₁ ∈ insert z₂ S := h' ▸ Finset.mem_insert_self z₁ S
    rcases Finset.mem_insert.mp hm with h1 | h1
    · exact h1
    · exact absurd h1 (mem_filter.mp hz₁).2.1
  · intro T hT
    obtain ⟨hST, hP⟩ := (mem_filter.mp hT).2
    have hcard : (T.1 \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hST, T.2, hS]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hzT : z ∈ T.1 \ S := hz ▸ Finset.mem_singleton_self z
    have hzS : z ∉ S := (Finset.mem_sdiff.mp hzT).2
    have hTeq : insert z S = T.1 := by
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact (Finset.mem_sdiff.mp hzT).1
        · exact hST hx
      · intro hx
        by_cases hxS : x ∈ S
        · exact Or.inr hxS
        · have : x ∈ T.1 \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
          rw [hz] at this
          exact Or.inl (Finset.mem_singleton.mp this)
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, hzS, by rw [hTeq]; exact hP⟩, Subtype.ext hTeq⟩

theorem card_z_eq_card_w {n : ℕ} [NeZero n] (Φ : ℕ → ℕ → ℕ → Fin 3) (hc : Cyc Φ) {a b : Fin n} (hab : a < b)
    (c : Fin 3) :
    (univ.filter fun z : Fin n => z ∉ ({a, b} : Finset (Fin n)) ∧ colF n Φ (insert z {a, b}) = c).card =
      ((Wset n ((b : ℕ) - a)).filter fun w => psi Φ n ((b : ℕ) - a) w = c).card := by
  have hba : ((b - a : Fin n) : ℕ) = (b : ℕ) - a := Fin.coe_sub_iff_le.mpr (le_of_lt hab)
  refine Finset.card_bij' (fun z _ => ((z - a : Fin n) : ℕ))
    (fun w hw => a + ⟨w, mem_range.mp (mem_filter.mp (mem_filter.mp hw).1).1⟩) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨-, hzS, hcol⟩ := mem_filter.mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzS
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (z - a).isLt, ?_, ?_⟩, ?_⟩
    · intro h0
      apply hzS.1
      have : z - a = 0 := Fin.ext (by simp [h0])
      exact sub_eq_zero.mp this
    · intro hD
      apply hzS.2
      have : z - a = b - a := Fin.ext (hD.trans hba.symm)
      exact sub_left_inj.mp this
    · rw [← colF_insert Φ hc hab hzS.1 hzS.2]
      exact hcol
  · intro w hw
    obtain ⟨hw1, hcol⟩ := mem_filter.mp hw
    obtain ⟨hwn, hw0, hwD⟩ := mem_filter.mp hw1
    have hwn' : w < n := mem_range.mp hwn
    have hsub : (a + ⟨w, hwn'⟩ - a : Fin n) = ⟨w, hwn'⟩ := add_sub_cancel_left a _
    have hza : a + ⟨w, hwn'⟩ ≠ a := by
      intro h
      apply hw0
      have : (a + ⟨w, hwn'⟩ - a : Fin n) = 0 := by rw [h, sub_self]
      rw [hsub] at this
      simpa using congrArg Fin.val this
    have hzb : a + ⟨w, hwn'⟩ ≠ b := by
      intro h
      apply hwD
      have : (a + ⟨w, hwn'⟩ - a : Fin n) = b - a := by rw [h]
      rw [hsub] at this
      exact (congrArg Fin.val this).trans hba
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hza, hzb⟩
    · rw [colF_insert Φ hc hab hza hzb, hsub]
      exact hcol
  · intro z _
    show a + ⟨((z - a : Fin n) : ℕ), _⟩ = z
    rw [Fin.eta, add_sub_cancel]
  · intro w hw
    show ((a + ⟨w, _⟩ - a : Fin n) : ℕ) = w
    rw [add_sub_cancel_left]

theorem card_three (s : Finset ℕ) (f : ℕ → Fin 3) :
    (s.filter fun w => f w = 0).card + (s.filter fun w => f w = 1).card + (s.filter fun w => f w = 2).card =
      s.card := by
  rw [card_eq_sum_card_fiberwise (s := s) (f := f) (t := univ) (fun _ _ => mem_univ _), Fin.sum_univ_three]

/-- The reflection `w ↦ D − w (mod n)` of `{0, D, w}`. -/
def refl (n D w : ℕ) : ℕ := if w < D then D - w else n + D - w

theorem refl_spec {n D w : ℕ} (_hDn : D < n) (hw : w ∈ Wset n D) :
    refl n D w ∈ Wset n D ∧ refl n D (refl n D w) = w := by
  obtain ⟨hwn, hw0, hwD⟩ := mem_filter.mp hw
  have hwn' := mem_range.mp hwn
  unfold refl
  by_cases h : w < D
  · have h' : D - w < D := by omega
    simp only [h, h', ↓reduceIte]
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
  · have h' : ¬ n + D - w < D := by omega
    simp only [h, h', ↓reduceIte]
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩

theorem psi_refl (Φ : ℕ → ℕ → ℕ → Fin 3) (hc : Cyc Φ) (hr : Rev Φ) {n D w : ℕ} (_hDn : D < n)
    (hw : w ∈ Wset n D) : psi Φ n D (refl n D w) = swp (psi Φ n D w) := by
  obtain ⟨hwn, hw0, _hwD⟩ := mem_filter.mp hw
  have hwn' := mem_range.mp hwn
  unfold refl psi
  by_cases h : w < D
  · have h' : D - w < D := by omega
    simp only [h, h', ↓reduceIte]
    rw [phi_congr Φ rfl (show D - (D - w) = w by omega) rfl]
    exact hr _ _ _
  · have h' : ¬ n + D - w < D := by omega
    simp only [h, h', ↓reduceIte]
    rw [phi_congr Φ rfl (show n + D - w - D = n - w by omega) (show n - (n + D - w) = w - D by omega)]
    rw [← hc D (n - w) (w - D), hr (w - D) (n - w) D, hc D (w - D) (n - w)]

theorem card_one_eq_card_two (Φ : ℕ → ℕ → ℕ → Fin 3) (hc : Cyc Φ) (hr : Rev Φ) {n D : ℕ} (hDn : D < n) :
    ((Wset n D).filter fun w => psi Φ n D w = 1).card = ((Wset n D).filter fun w => psi Φ n D w = 2).card := by
  refine Finset.card_bij' (fun w _ => refl n D w) (fun w _ => refl n D w) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw1, hcol⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨(refl_spec hDn hw1).1, ?_⟩
    rw [psi_refl Φ hc hr hDn hw1, hcol, show swp 1 = 2 from rfl]
  · intro w hw
    obtain ⟨hw1, hcol⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨(refl_spec hDn hw1).1, ?_⟩
    rw [psi_refl Φ hc hr hDn hw1, hcol, show swp 2 = 1 from rfl]
  · intro w hw
    exact (refl_spec hDn (mem_filter.mp hw).1).2
  · intro w hw
    exact (refl_spec hDn (mem_filter.mp hw).1).2

/-- If every pair has `z₀` completions of colour `0`, every pair has profile `(z₀, k, k)` with `2k = n − 2 − z₀`. -/
theorem profile_main {n : ℕ} [NeZero n] (Φ : ℕ → ℕ → ℕ → Fin 3) (hc : Cyc Φ) (hr : Rev Φ) (z₀ : ℕ)
    (h0 : ∀ D, 0 < D → D < n → ((Wset n D).filter fun w => psi Φ n D w = 0).card = z₀) :
    JohnsonProfile n 3 (fun T => colF n Φ T.1) ![z₀, (n - 2 - z₀) / 2, (n - 2 - z₀) / 2] := by
  have hD : ∀ D, 0 < D → D < n → ∀ c : Fin 3, ((Wset n D).filter fun w => psi Φ n D w = c).card =
      ![z₀, (n - 2 - z₀) / 2, (n - 2 - z₀) / 2] c := by
    intro D hD0 hDn c
    have h3 := card_three (Wset n D) (psi Φ n D)
    have h12 := card_one_eq_card_two Φ hc hr hDn
    have hW := card_Wset hD0 hDn
    have hz := h0 D hD0 hDn
    rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c with rfl | rfl | rfl
    · exact hz
    · show _ = (n - 2 - z₀) / 2
      omega
    · show _ = (n - 2 - z₀) / 2
      omega
  have hpair : ∀ a b : Fin n, a < b → ∀ c : Fin 3,
      (univ.filter fun T : {T : Finset (Fin n) // T.card = 3} => ({a, b} : Finset (Fin n)) ⊆ T.1 ∧
        colF n Φ T.1 = c).card = ![z₀, (n - 2 - z₀) / 2, (n - 2 - z₀) / 2] c := by
    intro a b hab c
    have hab' : (a : ℕ) < b := hab
    have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hab)
    have h1 := card_T_eq_card_z ({a, b} : Finset (Fin n)) hcard (fun T => colF n Φ T = c)
    have h2 := card_z_eq_card_w Φ hc hab c
    exact h1.trans (h2.trans (hD _ (by omega) (by have := b.isLt; omega) c))
  intro S hS c
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
  rcases lt_or_gt_of_ne hxy with h | h
  · exact hpair x y h c
  · rw [Finset.pair_comm]
    exact hpair y x h c

end JN3

end PtolCAT0
