import PtolCAT0.Dicho2
import PtolCAT0.Dicho3
import PtolCAT0.S4Conv
import PtolCAT0.Hierarchy
import PtolCAT0.HierCat
import PtolCAT0.Spec6

/-!
# Theorem 4.6 (clique-size phase transition), the implications (1) ⇒ (3) ⇒ (2) for `s ∈ {2, 3, 4}`

By Lemma 1.1, `L(G) ≤ κ_Hilb(G) ≤ κ_{P,neg}(G) ≤ κ_P(G) ≤ κ_m(G) ≤ (s²/4) t` and `κ(G) ≤ κ_P(G)`, so it suffices to
show `L(G) ≥ (s²/4) t` when `κ_P(G) = (s²/4) t`:

* `s = 2`: `G` is bipartite, `L(G) ≥ MAXCUT(G) = |E| = t` (`Dicho.maxcut_of_kappaP_two`);
* `s = 3`: a proper `3`-colouring with `t` edges between any two colours gives `L(G) ≥ ω(t, t, t) = 9t/4`
  (`Dicho.tripodL_of_kappaP_three`);
* `s = 4`: Theorem 4.3 (`thm_s4_conv_P_of_glob`), relative to the six-point bound of Theorem 3.1(3).
-/

namespace PtolCAT0

/-- **Theorem 4.6**, the implications (1) ⇒ (3) ⇒ (2) for `s ∈ {2, 3, 4}`, relative to the six-point bound
`2√(S_AA S_BB) ≤ S_AB − (3 − 2√2) P_min` of Theorem 3.1(3) (used for `s = 4`). -/
theorem thm_dichotomy_small_of_glob
    (hglob : ∀ d : Six → Six → ℝ, IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) →
      2 * Real.sqrt (SAA d * SBB d) ≤ SAB d - (3 - 2 * Real.sqrt 2) * Pperm d 1) :
    stmt_thm_dichotomy_small := by
  intro s hs2 hs4 V _ _ G _ t K ht hK
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := lem_hierarchy_core V G
  obtain ⟨-, -, hcat, -⟩ := lem_hierarchy_cat V G
  have hκm : kappaM G ≤ (s : ℝ) ^ 2 / 4 * t := (h7 s t K hs2 ht hK).2
  have hP : kappaP G = (s : ℝ) ^ 2 / 4 * t → tripodL G = (s : ℝ) ^ 2 / 4 * t := by
    intro hκ
    have hL_le : tripodL G ≤ (s : ℝ) ^ 2 / 4 * t := by linarith
    refine le_antisymm hL_le ?_
    interval_cases s
    · have hm := Dicho.maxcut_of_kappaP_two hK hκ
      norm_num
      linarith
    · exact Dicho.tripodL_of_kappaP_three hK ht hκ
    · have hiff := (thm_s4_conv_P_of_glob lem_hierarchy_core hglob V G t K ht hK).2.2
      have hκ' : kappaP G = 4 * t := by rw [hκ]; norm_num
      have := hiff.mpr hκ'
      norm_num
      linarith
  exact ⟨hP, fun hκ => hP (le_antisymm (by linarith) (by linarith))⟩

end PtolCAT0
