import PtolCAT0.SpecPneg
import PtolCAT0.Polytabloid1
import PtolCAT0.Hierarchy

/-!
# Corollary 6.13, the `κ_{P,neg}` part: `κ_{P,neg}(J(9,4)) = 756`

The polytabloid metric `d₀ = polyD 9 4` takes the values `0, 3/5, 9/20, 11/20, 2/5` on `|A ∖ B| = 0, 1, 2, 3, 4`
(`d_le`, `d_ge`, `d_ge'`, `d_disj`, `d_three`). It is Ptolemaic (`polyD94_ptol`, the paper's case analysis): for four
distinct `4`-sets, `d₀(A,B) d₀(C,E) ≤ (3/5)² = 9/25`; a cross-pair at distance `2/5` is disjoint and every other
cross-pair is at distance `≥ 9/20`, so if at least two of `(A,C), (B,E), (A,E), (B,C)` meet, the right-hand side is
`≥ min(2 · (9/20)(2/5), (9/20)² + (2/5)²) ≥ 9/25`. If three are disjoint, say `A ∩ C = B ∩ E = A ∩ E = ∅`, then
`|C ∩ E| = 3`, `A ∪ C ∪ E = [9]`, `B ⊆ A ∪ C` meets `C` in the single point of `C ∖ E`, so `|B ∖ C| = 3` (`key`) and
the right-hand side is `(2/5)² + (2/5)(11/20) = 19/50 > 9/25`.

By Theorem 6.1(1), `d₀` is a pseudometric of negative type with `Cq(d₀) = 1` and `∑_E d₀ = 756 = SDP(J(9,4))`, so
`756 ≤ κ_{P,neg}(J(9,4)) ≤ SDP(J(9,4)) = 756` (Lemma 1.1).
-/

namespace PtolCAT0
namespace PnegJ94

open Finset KJnKComb

/-- The vertices `C([9],4)` of `J(9,4)`. -/
abbrev V94 := JV 9 4

theorem card_sdiff_le (A B : V94) : (A.1 \ B.1).card ≤ 4 := by
  have := card_le_card (sdiff_subset : A.1 \ B.1 ⊆ A.1)
  rwa [A.2] at this

theorem d_eq (A B : V94) :
    polyD 9 4 A B = (1 - (-1 : ℝ) ^ (A.1 \ B.1).card / (Nat.choose 5 (A.1 \ B.1).card : ℝ)) / 2 := rfl

theorem sdiff_ne_zero {A B : V94} (h : A ≠ B) : (A.1 \ B.1).card ≠ 0 := by
  intro h0
  have hsub : A.1 ⊆ B.1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
  exact h (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [A.2, B.2])))

theorem sdiff_four_iff {A B : V94} : (A.1 \ B.1).card = 4 ↔ Disjoint A.1 B.1 := by
  constructor
  · intro h4
    exact sdiff_eq_self_iff_disjoint.mp (eq_of_subset_of_card_le sdiff_subset (by rw [h4, A.2]))
  · intro hd
    rw [sdiff_eq_self_of_disjoint hd, A.2]

theorem d_le (A B : V94) : polyD 9 4 A B ≤ 3 / 5 := by
  rw [d_eq]
  have h := card_sdiff_le A B
  interval_cases (A.1 \ B.1).card <;> norm_num [Nat.choose]

theorem d_ge {A B : V94} (h : A ≠ B) : 2 / 5 ≤ polyD 9 4 A B := by
  rw [d_eq]
  have h4 := card_sdiff_le A B
  have h0 := sdiff_ne_zero h
  interval_cases (A.1 \ B.1).card <;> first | exact absurd rfl h0 | norm_num [Nat.choose]

theorem d_ge' {A B : V94} (h : A ≠ B) (hd : ¬ Disjoint A.1 B.1) : 9 / 20 ≤ polyD 9 4 A B := by
  rw [d_eq]
  have h4 := card_sdiff_le A B
  have h0 := sdiff_ne_zero h
  have h4' : (A.1 \ B.1).card ≠ 4 := fun e => hd (sdiff_four_iff.mp e)
  interval_cases (A.1 \ B.1).card <;> first | exact absurd rfl h0 | exact absurd rfl h4' | norm_num [Nat.choose]

theorem d_disj {A B : V94} (hd : Disjoint A.1 B.1) : polyD 9 4 A B = 2 / 5 := by
  rw [d_eq, sdiff_four_iff.mpr hd]
  norm_num [Nat.choose]

theorem d_three {A B : V94} (h : (A.1 \ B.1).card = 3) : polyD 9 4 A B = 11 / 20 := by
  rw [d_eq, h]
  norm_num [Nat.choose]

/-- Three disjoint cross-pairs force `|B ∖ C| = 3`. -/
theorem key {A B C E : Finset (Fin 9)} (hA : A.card = 4) (hB : B.card = 4) (hC : C.card = 4) (hE : E.card = 4)
    (hAB : A ≠ B) (hCE : C ≠ E) (hAC : Disjoint A C) (hBE : Disjoint B E) (hAE : Disjoint A E) :
    (B \ C).card = 3 := by
  have hd : Disjoint A (C ∪ E) := disjoint_union_right.mpr ⟨hAC, hAE⟩
  have hU : (A ∪ (C ∪ E)).card ≤ 9 := by simpa using card_le_univ (A ∪ (C ∪ E))
  rw [card_union_of_disjoint hd] at hU
  have hCE1 := card_union_add_card_inter C E
  have hCE2 : (C ∩ E).card ≠ 4 := by
    intro h4
    have e1 : C ∩ E = C := eq_of_subset_of_card_le inter_subset_left (by rw [h4, hC])
    have e2 : C ∩ E = E := eq_of_subset_of_card_le inter_subset_right (by rw [h4, hE])
    exact hCE (e1.symm.trans e2)
  have hCE3 : (C ∩ E).card ≤ 4 := hC ▸ card_le_card inter_subset_left
  have hUeq : A ∪ (C ∪ E) = univ :=
    eq_univ_of_card _ (by rw [card_union_of_disjoint hd, Fintype.card_fin]; omega)
  have hBsub : B ⊆ A ∪ C := by
    intro x hx
    have hxU : x ∈ A ∪ (C ∪ E) := hUeq ▸ mem_univ x
    have hxE : x ∉ E := disjoint_left.mp hBE hx
    simp only [mem_union] at hxU ⊢
    tauto
  have hdisj : Disjoint (B ∩ A) (B ∩ C) :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hAC)
  have hBsplit : (B ∩ A).card + (B ∩ C).card = 4 := by
    have e : (B ∩ A) ∪ (B ∩ C) = B := by rw [← inter_union_distrib_left, inter_eq_left.mpr hBsub]
    rw [← card_union_of_disjoint hdisj, e, hB]
  have hBA : (B ∩ A).card ≠ 4 := by
    intro h4
    have e1 : B ∩ A = B := eq_of_subset_of_card_le inter_subset_left (by rw [h4, hB])
    have e2 : B ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by rw [h4, hA])
    exact hAB (e2.symm.trans e1)
  have hBC : (B ∩ C).card ≤ 1 := by
    have hsub : B ∩ C ⊆ C \ E := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).2, disjoint_left.mp hBE (mem_inter.mp hx).1⟩
    have h1 := card_sdiff_add_card_inter C E
    have h2 := card_le_card hsub
    omega
  have h3 := card_sdiff_add_card_inter B C
  omega

theorem ptol_num {x y d₁ d₂ d₃ d₄ l₁ l₂ l₃ l₄ : ℝ} (hx : x ≤ 3 / 5) (hy0 : 0 ≤ y) (hy : y ≤ 3 / 5)
    (h₁ : l₁ ≤ d₁) (h₂ : l₂ ≤ d₂) (h₃ : l₃ ≤ d₃) (h₄ : l₄ ≤ d₄) (hl : 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ 0 ≤ l₄)
    (hs : 9 / 25 ≤ l₁ * l₂ + l₃ * l₄) : x * y ≤ d₁ * d₂ + d₃ * d₄ := by
  have e1 : x * y ≤ 3 / 5 * (3 / 5) := mul_le_mul hx hy hy0 (by norm_num)
  have e2 : l₁ * l₂ ≤ d₁ * d₂ := mul_le_mul h₁ h₂ hl.2.1 (hl.1.trans h₁)
  have e3 : l₃ * l₄ ≤ d₃ * d₄ := mul_le_mul h₃ h₄ hl.2.2.2 (hl.2.2.1.trans h₃)
  linarith

theorem ne1 {X Y : V94} (h : X ≠ Y) : X.1 ≠ Y.1 := fun e => h (Subtype.ext e)

end PnegJ94

end PtolCAT0
