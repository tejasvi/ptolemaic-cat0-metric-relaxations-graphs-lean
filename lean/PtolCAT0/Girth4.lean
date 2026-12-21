import PtolCAT0.TwoDist
import PtolCAT0.Spec10
/-!
# Lemma 4.4 (`lem:girth4`), Ptolemaic form

Let `𝓗` be a linear `s`-uniform hypergraph (`s ≥ 7`) of girth `≥ 4` without isolated vertices, with hyperedges
`E_1, …, E_t`. By linearity the hyperedges decompose the clique expansion `G(𝓗)` (`decomp`). A vertex `T ∉ E_a` has
at most one neighbour in `E_a` (`nbr_unique`): two neighbours `w ≠ w'` reached through hyperedges `E_b ∋ T, w` and
`E_{b'} ∋ T, w'` would give either `|E_a ∩ E_b| ≥ 2` (if `b = b'`) or the `3`-cycle `E_a, E_b, E_{b'}` through
`w, T, w'`. Hence the hyperedges satisfy the hypotheses of the abstract KKT bound (`cliqueData`; the pair condition
is vacuous, and the neighbourhood of `T` is covered by the at most `t` hyperedges through `T`), and the two-distance
metric with `d₂ = s/(2(s − 1))`, `d₁ = d₂/√2` gives `κ_P(G(𝓗)) = κ_m(G(𝓗)) = (s²/4) t` (`TwoDist.kappa_eq`).
-/

namespace PtolCAT0

open Finset

namespace Girth4

variable {V : Type} [DecidableEq V] {s t : ℕ} {E : Fin t → Finset V}

/-- In a linear hypergraph, two hyperedges sharing two distinct points coincide. -/
theorem eq_of_two (hlin : ∀ a b, a ≠ b → (E a ∩ E b).card ≤ 1) {a b : Fin t} {u v : V} (huv : u ≠ v)
    (hua : u ∈ E a) (hva : v ∈ E a) (hub : u ∈ E b) (hvb : v ∈ E b) : a = b := by
  by_contra hab
  have h1 := hlin a b hab
  have h2 : 1 < (E a ∩ E b).card :=
    one_lt_card.mpr ⟨u, mem_inter.mpr ⟨hua, hub⟩, v, mem_inter.mpr ⟨hva, hvb⟩, huv⟩
  omega

/-- A vertex outside a hyperedge has at most one neighbour in it. -/
theorem nbr_unique (hlin : ∀ a b, a ≠ b → (E a ∩ E b).card ≤ 1)
    (hgirth : ∀ a b c : Fin t, a ≠ b → b ≠ c → a ≠ c → ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
      ¬ (x ∈ E a ∧ x ∈ E b ∧ y ∈ E b ∧ y ∈ E c ∧ z ∈ E c ∧ z ∈ E a))
    {a : Fin t} {T w w' : V} (hT : T ∉ E a) (hw : w ∈ E a) (hw' : w' ∈ E a)
    (h1 : (cliqueExpansion E).Adj T w) (h2 : (cliqueExpansion E).Adj T w') : w = w' := by
  by_contra hne
  obtain ⟨hTw, b, hTb, hwb⟩ := h1
  obtain ⟨hTw', b', hTb', hwb'⟩ := h2
  have hab : a ≠ b := fun h => hT (by rw [h]; exact hTb)
  have hab' : a ≠ b' := fun h => hT (by rw [h]; exact hTb')
  by_cases hbb : b = b'
  · subst hbb
    exact hab (eq_of_two hlin hne hw hw' hwb hwb')
  · exact hgirth a b b' hab hbb hab' w T w' (Ne.symm hTw) hTw' hne ⟨hw, hwb, hTb, hTb', hwb', hw'⟩

/-- The hyperedges satisfy the hypotheses of the abstract KKT bound. -/
theorem cliqueData (hs : ∀ a, (E a).card = s) (hlin : ∀ a b, a ≠ b → (E a ∩ E b).card ≤ 1)
    (hgirth : ∀ a b c : Fin t, a ≠ b → b ≠ c → a ≠ c → ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
      ¬ (x ∈ E a ∧ x ∈ E b ∧ y ∈ E b ∧ y ∈ E c ∧ z ∈ E c ∧ z ∈ E a))
    (hcov : ∀ v, ∃ a, v ∈ E a) : KJnKAbs.CliqueData (cliqueExpansion E).Adj (univ.image E) t s where
  symm := fun _ _ h => ⟨h.1.symm, let ⟨a, h1, h2⟩ := h.2; ⟨a, h2, h1⟩⟩
  irrefl := fun _ h => h.1 rfl
  clique := by
    intro C hC u hu v hv huv
    obtain ⟨a, -, rfl⟩ := mem_image.mp hC
    exact ⟨huv, a, hu, hv⟩
  card_le := by
    intro C hC
    obtain ⟨a, -, rfl⟩ := mem_image.mp hC
    rw [hs a]
  cover := fun T => let ⟨a, ha⟩ := hcov T; ⟨E a, mem_image_of_mem E (mem_univ a), ha⟩
  edge := fun _ _ h => let ⟨a, h1, h2⟩ := h.2; ⟨E a, mem_image_of_mem E (mem_univ a), h1, h2⟩
  two := by
    intro C hC T hT
    obtain ⟨a, -, rfl⟩ := mem_image.mp hC
    refine (card_le_one.mpr fun w hw w' hw' => ?_).trans (by norm_num)
    rw [mem_filter] at hw hw'
    exact nbr_unique hlin hgirth hT hw.1 hw'.1 hw.2 hw'.2
  pair := by
    intro C hC i hi j hj hij
    refine ⟨C, hC, hi, hj, fun T hT hTi hTj => ?_⟩
    obtain ⟨a, -, rfl⟩ := mem_image.mp hC
    exact absurd (nbr_unique hlin hgirth hT hi hj hTi hTj) hij
  nbr := by
    intro T
    refine ⟨(univ.filter fun a => T ∈ E a).image E, ?_, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨a, -, rfl⟩ := mem_image.mp hC
      exact mem_image_of_mem E (mem_univ a)
    · exact card_image_le.trans ((card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]))
    · intro C hC
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
      exact (mem_filter.mp ha).2
    · intro T' h
      obtain ⟨-, a, h1, h2⟩ := h
      exact ⟨E a, mem_image_of_mem E (mem_filter.mpr ⟨mem_univ a, h1⟩), h2⟩

/-- By linearity the hyperedges decompose the clique expansion. -/
theorem decomp (hs : ∀ a, (E a).card = s) (hlin : ∀ a b, a ≠ b → (E a ∩ E b).card ≤ 1) :
    IsCliqueDecomp (cliqueExpansion E) s t E := by
  refine ⟨fun a => ⟨hs a, fun u hu v hv huv => ⟨huv, a, hu, hv⟩⟩, fun u v h => ?_⟩
  obtain ⟨huv, a, hu, hv⟩ := h
  exact ⟨a, ⟨hu, hv⟩, fun b hb => (eq_of_two hlin huv hu hv hb.1 hb.2).symm⟩

end Girth4

/-- **Lemma 4.4** (`lem:girth4`), Ptolemaic form: `κ_P(G(𝓗)) = κ_m(G(𝓗)) = (s²/4) t`. -/
theorem lem_girth4_P : stmt_lem_girth4_P := by
  intro V _ _ s t E hs7 ht hs hlin hgirth hcov
  exact TwoDist.kappa_eq (Girth4.cliqueData hs hlin hgirth hcov) (by omega) (fun _ => by omega)
    (Girth4.decomp hs hlin) ht

end PtolCAT0
