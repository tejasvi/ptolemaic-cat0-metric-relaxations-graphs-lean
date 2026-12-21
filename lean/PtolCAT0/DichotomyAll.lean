import PtolCAT0.Main
import PtolCAT0.Spec16
import PtolCAT0.LUGraph

/-!
# Theorem 4.6, the failure of (3) for every `s ≥ 7` and the equivalence (1) ⇔ (3)

* `thm_dichotomy_fail_ge7`: for `s ≥ 7`, take a prime `p > s`, `C = {0, …, s − 1} ⊆ ZMod p` and the hyperedges
  `{P on ℓ : P₁ − ℓ₁ ∈ C}` of the lines `ℓ` of `D(3, p)` (`LUGraph`): `t = p³` hyperedges of size `s`, linear, of girth
  `≥ 4`, every point in exactly `s` of them. Lemma 4.4 (`lem_girth4_P`) gives `κ_P(G(𝓗)) = (s²/4) t`. A balanced
  `3`-profile would give `t m_c = s |π⁻¹(c)|`, impossible as `gcd(s, p³) = 1` and `0 ≤ m_c ≤ ⌊s/2⌋`
  (`LUGraph.no_balanced_profile`), so `L(G(𝓗)) ≠ (s²/4) t` by Theorem 4.2(2) (`thm_sntks_L`), and
  `L ≤ κ_P` (Lemma 1.1) gives `L(G(𝓗)) < (s²/4) t`. (This witness replaces the paper's `W(2^b)`; only the existence is
  claimed.)
* `thm_dichotomy_13`: (1) ⇔ (3) from `thm_dichotomy_small` ((1) ⇒ (3)), `thm_dichotomy_fail56` (`s ∈ {5, 6}`) and
  `thm_dichotomy_fail_ge7`.
-/

namespace PtolCAT0

open Finset

namespace DichotomyAll

/-- `C = {0, …, s − 1} ⊆ ZMod p` has `s` elements when `s ≤ p`. -/
theorem card_C {p s : ℕ} (hsp : s ≤ p) : (Finset.univ.image fun i : Fin s => ((i : ℕ) : ZMod p)).card = s := by
  rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro i j h
  have h' := (ZMod.natCast_eq_natCast_iff' (i : ℕ) j p).mp h
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hsp), Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hsp)] at h'
  exact Fin.ext h'

end DichotomyAll

/-- **Theorem 4.6** (`thm:dichotomy`), the failure of (3) for every `s ≥ 7`. -/
theorem thm_dichotomy_fail_ge7 : stmt_thm_dichotomy_fail_ge7 := by
  intro s hs
  obtain ⟨p, hsp, hp⟩ := Nat.exists_infinite_primes (s + 1)
  have : Fact p.Prime := ⟨hp⟩
  let C : Finset (ZMod p) := Finset.univ.image fun i : Fin s => ((i : ℕ) : ZMod p)
  have hC : C.card = s := DichotomyAll.card_C (by omega)
  let e : Fin (Fintype.card (LUGraph.Pt p)) ≃ LUGraph.Pt p := (Fintype.equivFin _).symm
  let E : Fin (Fintype.card (LUGraph.Pt p)) → Finset (LUGraph.Pt p) := fun a => LUGraph.hedge C (e a)
  have ht : 1 ≤ Fintype.card (LUGraph.Pt p) := by
    rw [LUGraph.card_pt]
    exact Nat.one_le_pow _ _ hp.pos
  have hs' : ∀ a, (E a).card = s := fun a => (LUGraph.card_hedge C (e a)).trans hC
  have hlin : ∀ a b, a ≠ b → (E a ∩ E b).card ≤ 1 := fun a b hab =>
    LUGraph.hedge_inter_card (e.injective.ne hab)
  have hgirth : ∀ a b c : Fin (Fintype.card (LUGraph.Pt p)), a ≠ b → b ≠ c → a ≠ c →
      ∀ x y z : LUGraph.Pt p, x ≠ y → y ≠ z → x ≠ z →
        ¬ (x ∈ E a ∧ x ∈ E b ∧ y ∈ E b ∧ y ∈ E c ∧ z ∈ E c ∧ z ∈ E a) := by
    intro a b c _ hbc _ x y z hxy hyz hxz ⟨hxa, hxb, hyb, hyc, hzc, hza⟩
    exact LUGraph.no_triangle (e.injective.ne hbc) hxy hyz hxz (LUGraph.mem_hedge.mp hxa).1
      (LUGraph.mem_hedge.mp hxb).1 (LUGraph.mem_hedge.mp hyb).1 (LUGraph.mem_hedge.mp hyc).1
      (LUGraph.mem_hedge.mp hzc).1 (LUGraph.mem_hedge.mp hza).1
  have hdeg : ∀ v, (Finset.univ.filter fun a => v ∈ E a).card = s := by
    intro v
    rw [Finset.card_equiv e (t := Finset.univ.filter fun l : LUGraph.Pt p => v ∈ LUGraph.hedge C l)
      (fun a => by simp [E]), LUGraph.card_lines_through, hC]
  have hcov : ∀ v, ∃ a, v ∈ E a := by
    intro v
    have h := hdeg v
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun a => v ∈ E a).card)
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  have hdec := Girth4.decomp hs' hlin
  have hk := lem_girth4_P (LUGraph.Pt p) s (Fintype.card (LUGraph.Pt p)) E hs ht hs' hlin hgirth hcov
  refine ⟨LUGraph.Pt p, inferInstance, inferInstance, cliqueExpansion E, inferInstance, _, E, ht, hdec, hk.1, ?_⟩
  have hch := lem_hierarchy_core (LUGraph.Pt p) (cliqueExpansion E)
  have hle : tripodL (cliqueExpansion E) ≤ (s : ℝ) ^ 2 / 4 * (Fintype.card (LUGraph.Pt p) : ℕ) := by
    linarith [hch.2.1, hch.2.2.1, hch.2.2.2.1, hk.1]
  refine lt_of_le_of_ne hle fun heq => ?_
  have hnbr : ∀ v, ∃ u, (cliqueExpansion E).Adj v u := by
    intro v
    obtain ⟨a, ha⟩ := hcov v
    have h1 : 1 < (E a).card := by
      rw [hs' a]
      omega
    obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne h1 v
    exact ⟨u, huv.symm, a, ha, hu⟩
  obtain ⟨π, m, hm, hprof⟩ :=
    ((thm_sntks_L (LUGraph.Pt p) (cliqueExpansion E) s _ E (by omega) ht hdec hnbr).2).mp heq
  have hcop : Nat.Coprime s (Fintype.card (LUGraph.Pt p)) := by
    rw [LUGraph.card_pt]
    refine Nat.Coprime.pow_right 3 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_))
    have := Nat.le_of_dvd (by omega) h
    omega
  exact LUGraph.no_balanced_profile E ht (by omega) hs' hdeg hcop π m hm hprof

/-- **Theorem 4.6** (`thm:dichotomy`), (1) ⇔ (3) for `κ_P`. -/
theorem thm_dichotomy_13 : stmt_thm_dichotomy_13 := by
  intro s hs
  constructor
  · intro hs234 V _ _ G _ t K ht hdec hk
    exact (thm_dichotomy_small s hs (by omega) V G t K ht hdec).1 hk
  · intro h
    by_contra hne
    rcases (show s = 5 ∨ s = 6 ∨ 7 ≤ s by omega) with h56 | h56 | h7
    · obtain ⟨V, _, _, G, _, t, K, ht, hdec, -, hk, hL⟩ := thm_dichotomy_fail56 s (Or.inl h56)
      have := h V G t K ht hdec hk
      linarith
    · obtain ⟨V, _, _, G, _, t, K, ht, hdec, -, hk, hL⟩ := thm_dichotomy_fail56 s (Or.inr h56)
      have := h V G t K ht hdec hk
      linarith
    · obtain ⟨V, _, _, G, _, t, K, ht, hdec, hk, hL⟩ := thm_dichotomy_fail_ge7 s h7
      have := h V G t K ht hdec hk
      linarith

end PtolCAT0
