import PtolCAT0.Pairing
import PtolCAT0.S4Cut

/-!
# Lemma 5.3 (degree-`≤ 2` `K_4`-decompositions are `(2,2)`-bipartitionable)

Consider the slots `(a, v)` with `v ∈ K_a`: every clique has `4` slots. Pair the two slots of every vertex lying in
two cliques, and pair the remaining slots (one for each vertex in exactly one clique; there is an even number of
them, as the total number `4t` of slots is even) arbitrarily. By `Pairing.exists_color` (Petersen's theorem for
the resulting `4`-regular multigraph on the cliques) there is a colouring of the slots, constant on pairs, with
exactly two slots of colour `true` in every clique. Colouring each vertex by the colour of its slots gives a
`(2,2)`-bipartition.
-/

set_option linter.unusedSectionVars false

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Deg2

variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} (K : Fin t → Finset V)

/-- The cliques containing `v`. -/
def cl (v : V) : Finset (Fin t) := univ.filter fun a => v ∈ K a

/-- The slots `(a, v)` with `v ∈ K a`. -/
abbrev Slot := {p : Fin t × V // p.2 ∈ K p.1}

/-- The other clique containing `v` (or `a` if there is none). -/
noncomputable def other (a : Fin t) (v : V) : Fin t :=
  if h : ((cl K v).erase a).Nonempty then ((cl K v).erase a).min' h else a

theorem eq_of_mem_of_eq_singleton {s : Finset (Fin t)} {c x : Fin t} (hs : s = {c}) (hx : x ∈ s) : x = c :=
  Finset.mem_singleton.mp (hs ▸ hx)

theorem mem_cl {a : Fin t} {v : V} (hv : v ∈ K a) : a ∈ cl K v := by simp [cl, hv]

theorem mem_other {a : Fin t} {v : V} (hv : v ∈ K a) : v ∈ K (other K a v) := by
  unfold other
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.min'_mem _ h))).2
  · exact hv

theorem other_of_card_one {a : Fin t} {v : V} (hv : v ∈ K a) (h1 : (cl K v).card = 1) : other K a v = a := by
  have h : ¬ ((cl K v).erase a).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero, Finset.card_erase_of_mem (mem_cl K hv), h1]
  unfold other
  exact dite_eq_right h

theorem other_eq_of_two {a b : Fin t} {v : V} (h2 : (cl K v).card = 2) (ha : v ∈ K a) (hb : v ∈ K b)
    (hab : a ≠ b) : other K b v = a := by
  have hc1 : ((cl K v).erase b).card = 1 := by rw [Finset.card_erase_of_mem (mem_cl K hb), h2]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
  have hac : a = c := eq_of_mem_of_eq_singleton hc (Finset.mem_erase.mpr ⟨hab, mem_cl K ha⟩)
  have hne : ((cl K v).erase b).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hab, mem_cl K ha⟩⟩
  unfold other
  rw [dite_eq_left hne, hac]
  exact eq_of_mem_of_eq_singleton hc (Finset.min'_mem _ hne)

/-- The twin slot of a vertex in two cliques (the slot itself otherwise). -/
noncomputable def twin (s : Slot K) : Slot K := ⟨(other K s.1.1 s.1.2, s.1.2), mem_other K s.2⟩

theorem card_cl_pos (s : Slot K) : 1 ≤ (cl K s.1.2).card := Finset.card_pos.mpr ⟨_, mem_cl K s.2⟩

theorem twin_of_one (s : Slot K) (h1 : (cl K s.1.2).card = 1) : twin K s = s := by
  apply Subtype.ext
  show (other K s.1.1 s.1.2, s.1.2) = s.1
  rw [other_of_card_one K s.2 h1]

theorem exists_second {a : Fin t} {v : V} (hv : v ∈ K a) (h2 : (cl K v).card = 2) :
    ∃ b, b ≠ a ∧ v ∈ K b := by
  have hc1 : ((cl K v).erase a).card = 1 := by rw [Finset.card_erase_of_mem (mem_cl K hv), h2]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc1
  have hbm : b ∈ (cl K v).erase a := by rw [hb]; exact Finset.mem_singleton_self b
  exact ⟨b, Finset.ne_of_mem_erase hbm, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbm)).2⟩

theorem twin_of_two (s : Slot K) (h2 : (cl K s.1.2).card = 2) : twin K s ≠ s ∧ twin K (twin K s) = s := by
  obtain ⟨b, hba, hb⟩ := exists_second K s.2 h2
  have ho : other K s.1.1 s.1.2 = b := other_eq_of_two K h2 hb s.2 hba
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg (fun x : Slot K => x.1.1) h
    simp only [twin, ho] at this
    exact hba this
  · apply Subtype.ext
    show (other K (other K s.1.1 s.1.2) s.1.2, s.1.2) = s.1
    rw [ho, other_eq_of_two K h2 s.2 hb (Ne.symm hba)]

theorem card_slot (hK4 : ∀ a, (K a).card = 4) : Fintype.card (Slot K) = 4 * t := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have e : ∀ a : Fin t, ∑ v : V, (if v ∈ K a then 1 else 0) = 4 := by
    intro a
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hK4 a]
    rfl
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- The number of slots of `K a` with a property `P` of the vertex. -/
theorem card_slot_at (a : Fin t) (P : V → Prop) [DecidablePred P] :
    (univ.filter fun s : Slot K => P s.1.2 ∧ s.1.1 = a).card = ((K a).filter P).card := by
  refine Finset.card_bij (fun s _ => s.1.2) (fun s hs => ?_) (fun s₁ h₁ s₂ h₂ h => ?_) (fun v hv => ?_)
  · obtain ⟨hP, ha⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨ha ▸ s.2, hP⟩
  · apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm) h
  · obtain ⟨hv, hP⟩ := Finset.mem_filter.mp hv
    exact ⟨⟨(a, v), hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, rfl⟩, rfl⟩

end Deg2

open Deg2

/-- **Lemma 5.3**: a `K_4`-decomposition in which every vertex lies in at most two cliques has a
`(2,2)`-bipartition. -/
theorem lem_deg2 : stmt_lem_deg2 := by
  intro V _ _ G _ t K ht hK hdeg
  have hK4 : ∀ a, (K a).card = 4 := fun a => (hK.1 a).1
  have hdeg' : ∀ s : Slot K, (cl K s.1.2).card = 1 ∨ (cl K s.1.2).card = 2 := by
    intro s
    have h1 := card_cl_pos K s
    have h2 := hdeg s.1.2
    have : (cl K s.1.2).card ≤ 2 := h2
    omega
  let Fr : Finset (Slot K) := univ.filter fun s => (cl K s.1.2).card = 1
  have htw_mem : ∀ s, twin K s ∈ Fr ↔ s ∈ Fr := fun s => by
    simp only [Fr, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have htw_inv : ∀ s, twin K (twin K s) = s := by
    intro s
    rcases hdeg' s with h | h
    · rw [twin_of_one K s h, twin_of_one K s h]
    · exact (twin_of_two K s h).2
  -- `Fr` has even cardinality
  have hcompl : Even (univ.filter fun s : Slot K => s ∉ Fr).card := by
    refine Pairing.even_card (twin K) htw_inv _ (fun s => by simp [htw_mem]) (fun s hs => ?_)
    have hs' : s ∉ Fr := (Finset.mem_filter.mp hs).2
    have h2 : (cl K s.1.2).card = 2 := by
      rcases hdeg' s with h | h
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩ : s ∈ Fr) hs'
      · exact h
    exact (twin_of_two K s h2).1
  have hFr_even : Even Fr.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Slot K))) (fun s => s ∈ Fr)
    have e : univ.filter (fun s : Slot K => s ∈ Fr) = Fr := by ext s; simp
    rw [e, Finset.card_univ, card_slot K hK4] at h
    obtain ⟨r, hr⟩ := hcompl
    exact ⟨2 * t - r, by omega⟩
  obtain ⟨r, hr⟩ := hFr_even
  -- pairing of the free slots
  let enum := Fr.equivFin
  let flip : Fin Fr.card → Fin Fr.card := fun k =>
    ⟨if k.1 % 2 = 0 then k.1 + 1 else k.1 - 1, by have := k.2; split_ifs <;> omega⟩
  have hflip : ∀ k, flip (flip k) = k := by
    intro k
    apply Fin.ext
    simp only [flip]
    split_ifs <;> omega
  have hflip' : ∀ k, flip k ≠ k := by
    intro k h
    have := congrArg Fin.val h
    simp only [flip] at this
    split_ifs at this <;> omega
  let μ : Slot K → Slot K := fun s => if h : s ∈ Fr then (enum.symm (flip (enum ⟨s, h⟩))).1 else twin K s
  have hμFr : ∀ s (h : s ∈ Fr), μ s = (enum.symm (flip (enum ⟨s, h⟩))).1 := fun s h => dite_eq_left h
  have hμnFr : ∀ s, s ∉ Fr → μ s = twin K s := fun s h => dite_eq_right h
  have hμinv : ∀ s, μ (μ s) = s := by
    intro s
    by_cases h : s ∈ Fr
    · have h' : μ s ∈ Fr := by rw [hμFr s h]; exact (enum.symm _).2
      rw [hμFr (μ s) h']
      have e : (⟨μ s, h'⟩ : {x // x ∈ Fr}) = enum.symm (flip (enum ⟨s, h⟩)) := Subtype.ext (hμFr s h)
      rw [e, Equiv.apply_symm_apply, hflip, Equiv.symm_apply_apply]
    · have h' : μ s ∉ Fr := by rw [hμnFr s h, htw_mem]; exact h
      rw [hμnFr (μ s) h', hμnFr s h, htw_inv]
  have hμne : ∀ s, μ s ≠ s := by
    intro s hs
    by_cases h : s ∈ Fr
    · rw [hμFr s h] at hs
      have e : enum.symm (flip (enum ⟨s, h⟩)) = ⟨s, h⟩ := Subtype.ext hs
      have := congrArg enum e
      rw [Equiv.apply_symm_apply] at this
      exact hflip' _ this
    · rw [hμnFr s h] at hs
      have h2 : (cl K s.1.2).card = 2 := by
        rcases hdeg' s with h1 | h1
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h1⟩ : s ∈ Fr) h
        · exact h1
      exact (twin_of_two K s h2).1 hs
  have h4 : ∀ a, (univ.filter fun s : Slot K => s.1.1 = a).card = 4 := by
    intro a
    have := card_slot_at K a (fun _ => True)
    simp only [true_and] at this
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, hK4 a]
  obtain ⟨c, hc, hcnt⟩ := Pairing.exists_color (fun s : Slot K => s.1.1) μ hμinv hμne h4
  -- the bipartition
  let p : V → Bool := fun v => if h : ∃ a, v ∈ K a then c ⟨(h.choose, v), h.choose_spec⟩ else false
  have hp : ∀ a v (hv : v ∈ K a), p v = c ⟨(a, v), hv⟩ := by
    intro a v hv
    have h : ∃ b, v ∈ K b := ⟨a, hv⟩
    have e : p v = c ⟨(h.choose, v), h.choose_spec⟩ := dite_eq_left h
    rw [e]
    by_cases hb : h.choose = a
    · congr 1
      exact Subtype.ext (Prod.ext hb rfl)
    · have h2 : (cl K v).card = 2 := by
        have h1 : ({a, h.choose} : Finset (Fin t)) ⊆ cl K v := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact mem_cl K hv
          · rw [Finset.mem_singleton.mp hx]; exact mem_cl K h.choose_spec
        have h3 := Finset.card_le_card h1
        rw [Finset.card_pair (Ne.symm hb)] at h3
        have : (cl K v).card ≤ 2 := hdeg v
        omega
      let sb : Slot K := ⟨(h.choose, v), h.choose_spec⟩
      have hsb : sb ∉ Fr := by
        simp only [Fr, Finset.mem_filter, Finset.mem_univ, true_and]
        show ¬ (cl K v).card = 1
        omega
      have htw : twin K sb = ⟨(a, v), hv⟩ := by
        apply Subtype.ext
        show (other K h.choose v, v) = (a, v)
        rw [other_eq_of_two K h2 hv h.choose_spec (Ne.symm hb)]
      rw [← hc sb, hμnFr sb hsb, htw]
  refine ⟨p, fun a => ?_⟩
  have htrue : ((K a).filter fun v => p v = true).card = 2 := by
    rw [← card_slot_at K a (fun v => p v = true)]
    rw [← hcnt a]
    congr 1
    refine Finset.filter_congr fun s _ => ?_
    have e : p s.1.2 = c s := by
      rw [hp s.1.1 s.1.2 s.2]
    rw [e]
  refine ⟨htrue, ?_⟩
  have e := S4.card_true_add_false p (K a)
  rw [hK4 a] at e
  omega

end PtolCAT0
