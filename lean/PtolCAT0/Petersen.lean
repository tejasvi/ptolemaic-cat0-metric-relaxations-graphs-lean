import Mathlib.Combinatorics.Hall.Basic
import PtolCAT0.Spec

/-!
# Equitable `2`-colourings of `4`-regular multigraphs

Let `E` be a finite set of edges with ends `e₁, e₂ : E → N` (loops allowed) such that every node is an end of
exactly `4` edge-ends. Then some set of red edges has exactly `2` red edge-ends at every node (Petersen's
`2`-factor theorem for `4`-regular multigraphs). Proof by Hall's theorem, twice:

* each edge chooses one of its ends as its tail, with at most two (hence, as `|E| = 2|N|`, exactly two) tails per
  node: Hall's condition `|F| ≤ 2 |ends(F)|` holds since the `2|F|` ends of `F` lie at nodes with `4` ends each;
  then every node is also the head of exactly two edges;
* the bipartite graph "tail `a` — head `b`" is `2`-regular, so it has a perfect matching `a ↦ g a` (Hall again:
  the `2|X|` edges with tails in `X` have their heads among `≥ |X|` nodes, each the head of two edges); the
  matched edges are red: every node has one red tail and one red head.
-/

set_option linter.unusedSectionVars false

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Petersen

variable {N E : Type*} [Fintype N] [DecidableEq N] [Fintype E] [DecidableEq E]

/-- Exchanging the two ends of some edges does not change the number of ends at a node. -/
theorem swap_count (e₁ e₂ t₁ t₂ : E → N)
    (ht : ∀ e, (t₁ e = e₁ e ∧ t₂ e = e₂ e) ∨ (t₁ e = e₂ e ∧ t₂ e = e₁ e)) (P : E → Prop) [DecidablePred P]
    (a : N) :
    (univ.filter fun e => P e ∧ t₁ e = a).card + (univ.filter fun e => P e ∧ t₂ e = a).card =
      (univ.filter fun e => P e ∧ e₁ e = a).card + (univ.filter fun e => P e ∧ e₂ e = a).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases ht e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

theorem card_E (e₁ e₂ : E → N)
    (h4 : ∀ a, (univ.filter fun e => e₁ e = a).card + (univ.filter fun e => e₂ e = a).card = 4) :
    Fintype.card E = 2 * Fintype.card N := by
  have s1 := Finset.card_eq_sum_card_fiberwise (f := e₁) (s := (univ : Finset E)) (t := univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have s2 := Finset.card_eq_sum_card_fiberwise (f := e₂) (s := (univ : Finset E)) (t := univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have hsum : ∑ a : N, ((univ.filter fun e => e₁ e = a).card + (univ.filter fun e => e₂ e = a).card) =
      ∑ _a : N, 4 := Finset.sum_congr rfl fun a _ => h4 a
  rw [Finset.sum_add_distrib, ← s1, ← s2, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    smul_eq_mul] at hsum
  omega

/-- **Equitable colouring of a `4`-regular multigraph.** -/
theorem exists_red (e₁ e₂ : E → N)
    (h4 : ∀ a, (univ.filter fun e => e₁ e = a).card + (univ.filter fun e => e₂ e = a).card = 4) :
    ∃ red : E → Bool, ∀ a, (univ.filter fun e => red e = true ∧ e₁ e = a).card +
      (univ.filter fun e => red e = true ∧ e₂ e = a).card = 2 := by
  have hE := card_E e₁ e₂ h4
  -- Hall 1: tails
  let t : E → Finset (N × Fin 2) := fun e => ({e₁ e, e₂ e} : Finset N) ×ˢ univ
  have hall1 : ∀ F : Finset E, F.card ≤ (F.biUnion t).card := by
    intro F
    let U : Finset N := F.image e₁ ∪ F.image e₂
    have hsub : U ×ˢ (univ : Finset (Fin 2)) ⊆ F.biUnion t := by
      intro q hq
      rw [Finset.mem_product] at hq
      obtain ⟨hq1, -⟩ := hq
      rw [Finset.mem_biUnion]
      rcases Finset.mem_union.mp hq1 with h | h
      · obtain ⟨e, he, hee⟩ := Finset.mem_image.mp h
        exact ⟨e, he, Finset.mem_product.mpr ⟨by simp [hee], Finset.mem_univ _⟩⟩
      · obtain ⟨e, he, hee⟩ := Finset.mem_image.mp h
        exact ⟨e, he, Finset.mem_product.mpr ⟨by simp [hee], Finset.mem_univ _⟩⟩
    have hU : F.card + F.card ≤ 4 * U.card := by
      have b1 : F.card ≤ ∑ a ∈ U, (univ.filter fun e => e₁ e = a).card := by
        refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
        intro e he
        exact Finset.mem_biUnion.mpr ⟨e₁ e, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he), by simp⟩
      have b2 : F.card ≤ ∑ a ∈ U, (univ.filter fun e => e₂ e = a).card := by
        refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
        intro e he
        exact Finset.mem_biUnion.mpr ⟨e₂ e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), by simp⟩
      have b3 : ∑ a ∈ U, ((univ.filter fun e => e₁ e = a).card + (univ.filter fun e => e₂ e = a).card) =
          4 * U.card := by
        rw [Finset.sum_congr rfl fun a _ => h4 a, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_add_distrib] at b3
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨φ, hφinj, hφ⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall1
  have hφ1 : ∀ e, (φ e).1 = e₁ e ∨ (φ e).1 = e₂ e := by
    intro e
    have := (Finset.mem_product.mp (hφ e)).1
    simpa using this
  let t₁ : E → N := fun e => (φ e).1
  let t₂ : E → N := fun e => if (φ e).1 = e₁ e then e₂ e else e₁ e
  have ht : ∀ e, (t₁ e = e₁ e ∧ t₂ e = e₂ e) ∨ (t₁ e = e₂ e ∧ t₂ e = e₁ e) := by
    intro e
    by_cases h : (φ e).1 = e₁ e
    · left
      exact ⟨h, by simp only [t₂, h, ↓reduceIte]⟩
    · right
      exact ⟨(hφ1 e).resolve_left h, by simp only [t₂, h, ↓reduceIte]⟩
  -- exactly two tails per node
  have htail_le : ∀ a, (univ.filter fun e => t₁ e = a).card ≤ 2 := by
    intro a
    have := Finset.card_le_card_of_injOn φ (s := univ.filter fun e => t₁ e = a)
      (t := ({a} : Finset N) ×ˢ (univ : Finset (Fin 2)))
      (fun e he => by
        have he' : (φ e).1 = a := (Finset.mem_filter.mp he).2
        exact Finset.mem_product.mpr ⟨by simp [he'], Finset.mem_univ _⟩)
      (fun x _ y _ hxy => hφinj hxy)
    simpa using this
  have htail_sum : ∑ a : N, (univ.filter fun e => t₁ e = a).card = Fintype.card E :=
    (Finset.card_eq_sum_card_fiberwise (f := t₁) (s := (univ : Finset E)) (t := univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm
  have htail : ∀ a, (univ.filter fun e => t₁ e = a).card = 2 := by
    have hz : ∑ a : N, (2 - (univ.filter fun e => t₁ e = a).card) = 0 := by
      have h1 : ∑ a : N, (2 - (univ.filter fun e => t₁ e = a).card) +
          ∑ a : N, (univ.filter fun e => t₁ e = a).card = ∑ _a : N, 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (htail_le a)
      rw [htail_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, hE] at h1
      omega
    intro a
    have := (Finset.sum_eq_zero_iff.mp hz) a (Finset.mem_univ a)
    have := htail_le a
    omega
  have hhead : ∀ a, (univ.filter fun e => t₂ e = a).card = 2 := by
    intro a
    have := swap_count e₁ e₂ t₁ t₂ ht (fun _ => True) a
    simp only [true_and] at this
    rw [h4 a, htail a] at this
    omega
  -- Hall 2: a perfect matching tails → heads
  let t' : N → Finset N := fun a => (univ.filter fun e => t₁ e = a).image t₂
  have hall2 : ∀ X : Finset N, X.card ≤ (X.biUnion t').card := by
    intro X
    set Y := X.biUnion t' with hY
    have hdisj : (X : Set N).PairwiseDisjoint fun a => univ.filter fun e => t₁ e = a := by
      intro a _ b _ hab
      exact Finset.disjoint_filter.mpr fun e _ h1 h2 => hab (h1.symm.trans h2)
    have c1 : (X.biUnion fun a => univ.filter fun e => t₁ e = a).card = 2 * X.card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun a _ => htail a, Finset.sum_const, smul_eq_mul,
        mul_comm]
    have c2 : (X.biUnion fun a => univ.filter fun e => t₁ e = a).card ≤
        ∑ b ∈ Y, (univ.filter fun e => t₂ e = b).card := by
      refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
      intro e he
      obtain ⟨a, ha, he'⟩ := Finset.mem_biUnion.mp he
      refine Finset.mem_biUnion.mpr ⟨t₂ e, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ he'⟩, ?_⟩
      simp
    rw [Finset.sum_congr rfl fun b _ => hhead b, Finset.sum_const, smul_eq_mul] at c2
    omega
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t').mp hall2
  choose ea hea using fun a => Finset.mem_image.mp (hg a)
  have hea1 : ∀ a, t₁ (ea a) = a := fun a => (Finset.mem_filter.mp (hea a).1).2
  have hea2 : ∀ a, t₂ (ea a) = g a := fun a => (hea a).2
  have heainj : Function.Injective ea := fun a b h => by rw [← hea1 a, ← hea1 b, h]
  have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
  refine ⟨fun e => decide (e ∈ univ.image ea), fun b => ?_⟩
  rw [← swap_count e₁ e₂ t₁ t₂ ht]
  have k1 : (univ.filter fun e => decide (e ∈ univ.image ea) = true ∧ t₁ e = b).card = 1 := by
    have e1 : (univ.filter fun e => decide (e ∈ univ.image ea) = true ∧ t₁ e = b) =
        (univ.filter fun a => a = b).image ea := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, rfl⟩, h⟩
        exact ⟨a, by rw [← hea1 a, h], rfl⟩
      · rintro ⟨a, rfl, rfl⟩
        exact ⟨⟨a, rfl⟩, hea1 a⟩
    rw [e1, Finset.card_image_of_injective _ heainj]
    exact Finset.card_eq_one.mpr ⟨b, by ext x; simp⟩
  have k2 : (univ.filter fun e => decide (e ∈ univ.image ea) = true ∧ t₂ e = b).card = 1 := by
    obtain ⟨a₀, ha₀⟩ := hgbij.2 b
    have e2 : (univ.filter fun e => decide (e ∈ univ.image ea) = true ∧ t₂ e = b) = {ea a₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, rfl⟩, h⟩
        rw [hea2] at h
        rw [hginj (h.trans ha₀.symm)]
      · rintro rfl
        exact ⟨⟨a₀, rfl⟩, by rw [hea2, ha₀]⟩
    rw [e2, Finset.card_singleton]
  rw [k1, k2]

end Petersen

end PtolCAT0
