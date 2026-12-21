import PtolCAT0.DichotomyAll
import PtolCAT0.Spec18
import PtolCAT0.LUConnected

/-!
# Proposition 4.5(2), the `L`, `κ_P`, `κ_m` parts: connected counterexamples for every `s ≥ 7`

For `s ≥ 7`, take a prime `p > s`, `C = {0, …, s − 1} ⊆ ZMod p` and the hyperedges `{P on ℓ : P₁ − ℓ₁ ∈ C}` of the
lines `ℓ` of `D(3, p)` (`LUGraph`), as in `thm_dichotomy_fail_ge7`: `t = p³` hyperedges of size `s`, linear, of girth
`≥ 4`, every point in exactly `s` of them.

* Lemma 4.4 (`lem_girth4_P`) gives `κ_P(G(𝓗)) = κ_m(G(𝓗)) = (s²/4) t`.
* `L(G(𝓗)) < (s²/4) t`: a balanced `3`-profile is impossible as `gcd(s, p³) = 1` (`LUGraph.no_balanced_profile`), so
  `L ≠ (s²/4) t` by Theorem 4.2(2) (`thm_sntks_L`), and `L ≤ κ_P` (Lemma 1.1).
* `G(𝓗)` is connected (`LUConnected.connected`, using `0, …, 4 ∈ C` and `p > 4`).

This witness replaces the paper's `W(2^b)` with König's theorem and the cut-vertex gluing; only the existence is
claimed.
-/

namespace PtolCAT0

open Finset

/-- **Proposition 4.5(2)** (`prop:counterex`), the `L`, `κ_P`, `κ_m` parts: for every `s ≥ 7` a connected
`K_s`-decomposed graph with `L(G) < (s²/4) t = κ_P(G) = κ_m(G)`. -/
theorem prop_counterex_ge7_P : stmt_prop_counterex_ge7_P := by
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
  have hconn : (cliqueExpansion E).Connected := by
    refine LUConnected.connected (C := C) (fun l => ⟨e.symm l, ?_⟩) (fun k hk4 => ?_) (by omega)
    · show LUGraph.hedge C (e (e.symm l)) = LUGraph.hedge C l
      rw [Equiv.apply_symm_apply]
    · exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
  refine ⟨LUGraph.Pt p, inferInstance, inferInstance, cliqueExpansion E, inferInstance, _, E, ht, hdec, hconn,
    ?_, hk.1, hk.2⟩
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

end PtolCAT0
