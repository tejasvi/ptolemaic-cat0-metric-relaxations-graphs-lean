import PtolCAT0.Petersen

/-!
# Equitable colourings of paired ends

Let `X` be a finite set of edge-ends, each at a node `π x`, every node carrying exactly `4` ends, and let `μ` be a
fixed-point-free involution of `X` pairing the ends into edges. Then there is a colouring `c` of the ends with
`c ∘ μ = c` and exactly `2` ends of colour `true` at every node: choose one end of each pair (the one of smaller
rank) as the edge, so that the edges form a `4`-regular multigraph, and apply `Petersen.exists_red`.
A set carrying a fixed-point-free involution has even cardinality.
-/

set_option linter.unusedSectionVars false

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Pairing

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- An injective ranking of a finite type. -/
noncomputable def rk (X : Type*) [Fintype X] : X → ℕ := fun x => (Fintype.equivFin X x : ℕ)

theorem rk_injective : Function.Injective (rk X) := fun _ _ h => (Fintype.equivFin X).injective (Fin.ext h)

/-- Splitting a `μ`-invariant count into the two ends of the edges `{x, μ x}`, `rk x < rk (μ x)`. -/
theorem card_split (μ : X → X) (hμ : ∀ x, μ (μ x) = x) (Q : X → Prop) [DecidablePred Q]
    (hQ : ∀ x, Q (μ x) ↔ Q x) (hQ' : ∀ x, Q x → μ x ≠ x) {N : Type*} [DecidableEq N] (π : X → N) (a : N) :
    (univ.filter fun x => Q x ∧ π x = a).card =
      (univ.filter fun e : {x // rk X x < rk X (μ x)} => Q e.1 ∧ π e.1 = a).card +
        (univ.filter fun e : {x // rk X x < rk X (μ x)} => Q e.1 ∧ π (μ e.1) = a).card := by
  have hne : ∀ x, Q x → rk X x ≠ rk X (μ x) := fun x hx h => hQ' x hx (rk_injective h).symm
  rw [← Finset.card_filter_add_card_filter_not (s := univ.filter fun x => Q x ∧ π x = a)
    (fun x => rk X x < rk X (μ x))]
  congr 1
  · symm
    refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e₁ _ e₂ _ h => Subtype.ext h)
      (fun x hx => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he, e.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x, hx.2⟩, by simp [hx.1], rfl⟩
  · symm
    refine Finset.card_bij (fun e _ => μ e.1) (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_) (fun x hx => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      refine ⟨⟨(hQ _).mpr he.1, he.2⟩, ?_⟩
      rw [hμ]
      exact not_lt.mpr e.2.le
    · apply Subtype.ext
      have := congrArg μ h
      rwa [hμ, hμ] at this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hlt : rk X (μ x) < rk X x := lt_of_le_of_ne (not_lt.mp hx.2) (hne x hx.1.1).symm
      refine ⟨⟨μ x, by rw [hμ]; exact hlt⟩, ?_, by simp [hμ]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hQ x).mpr hx.1.1, by rw [hμ]; exact hx.1.2⟩

/-- A finset carrying a fixed-point-free involution has even cardinality. -/
theorem even_card (μ : X → X) (hμ : ∀ x, μ (μ x) = x) (D : Finset X) (hD : ∀ x, μ x ∈ D ↔ x ∈ D)
    (hD' : ∀ x ∈ D, μ x ≠ x) : Even D.card := by
  have h := card_split μ hμ (· ∈ D) hD hD' (fun _ => ()) ()
  have e : univ.filter (fun x => x ∈ D ∧ () = ()) = D := by ext x; simp
  rw [e] at h
  rw [h]
  exact ⟨_, rfl⟩

/-- **Equitable colouring of paired ends.** -/
theorem exists_color {N : Type*} [Fintype N] [DecidableEq N] (π : X → N) (μ : X → X)
    (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x) (h4 : ∀ a, (univ.filter fun x => π x = a).card = 4) :
    ∃ c : X → Bool, (∀ x, c (μ x) = c x) ∧ ∀ a, (univ.filter fun x => c x = true ∧ π x = a).card = 2 := by
  let E := {x // rk X x < rk X (μ x)}
  let e₁ : E → N := fun e => π e.1
  let e₂ : E → N := fun e => π (μ e.1)
  have h4' : ∀ a, (univ.filter fun e : E => e₁ e = a).card + (univ.filter fun e : E => e₂ e = a).card = 4 := by
    intro a
    have h := card_split μ hμ (fun _ => True) (fun _ => Iff.rfl) (fun x _ => hμ' x) π a
    simp only [true_and] at h
    rw [← h, h4 a]
  obtain ⟨red, hred⟩ := Petersen.exists_red e₁ e₂ h4'
  have hne : ∀ x, rk X x ≠ rk X (μ x) := fun x h => hμ' x (rk_injective h).symm
  let c : X → Bool := fun x =>
    if h : rk X x < rk X (μ x) then red ⟨x, h⟩
    else red ⟨μ x, by rw [hμ]; exact lt_of_le_of_ne (not_lt.mp h) (hne x).symm⟩
  have hc : ∀ x, c (μ x) = c x := by
    intro x
    by_cases h : rk X x < rk X (μ x)
    · have h' : ¬ rk X (μ x) < rk X (μ (μ x)) := by rw [hμ]; exact not_lt.mpr h.le
      simp only [c, h, h', ↓reduceDIte]
      congr 1
      exact Subtype.ext (hμ x)
    · have h' : rk X (μ x) < rk X (μ (μ x)) := by
        rw [hμ]; exact lt_of_le_of_ne (not_lt.mp h) (hne x).symm
      simp only [c, h, h', ↓reduceDIte]
  have hcE : ∀ e : E, c e.1 = red e := by
    intro e
    simp only [c, e.2, ↓reduceDIte]
    rfl
  refine ⟨c, hc, fun a => ?_⟩
  have h := card_split μ hμ (fun x => c x = true) (fun x => by rw [hc]) (fun x _ => hμ' x) π a
  rw [h]
  simp only [hcE]
  exact hred a

end Pairing

end PtolCAT0
