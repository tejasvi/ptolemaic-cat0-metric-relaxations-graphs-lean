import PtolCAT0.SixPtA
import PtolCAT0.SixPtBFinal
import PtolCAT0.Hierarchy
import PtolCAT0.HierCat
import PtolCAT0.CatPtol
import PtolCAT0.KKT
import PtolCAT0.Diam1
import PtolCAT0.S4Conv
import PtolCAT0.Deg2
import PtolCAT0.Sqrt2
import PtolCAT0.Sqrt2Ptol
import PtolCAT0.Contrast
import PtolCAT0.Bowtie
import PtolCAT0.OddEven
import PtolCAT0.SntKs1
import PtolCAT0.SntKsL
import PtolCAT0.Dichotomy
import PtolCAT0.Divisibility
import PtolCAT0.KJnK
import PtolCAT0.JohnsonMain
import PtolCAT0.J104
import PtolCAT0.Polytabloid1
import PtolCAT0.Polytabloid2
import PtolCAT0.JN3Small
import PtolCAT0.JN3Eight
import PtolCAT0.Jn3Main
import PtolCAT0.AllJnK
import PtolCAT0.Girth4
import PtolCAT0.ApxMain
import PtolCAT0.X5Main
import PtolCAT0.SixPtR
import PtolCAT0.SixPtHalf
import PtolCAT0.SixPtRot
import PtolCAT0.SixPtAsym

/-!
# Assembly of the formalized results

Theorem 3.1 combines parts (1), (2) (`sixpt_part12`) with part (3) (`sixpt_part3`). The theorems whose proofs take
Theorem 3.1(3) or the CAT(0) ⇒ Ptolemaic theorem as an argument are instantiated with the proved results here, and
Theorem 4.3 (all five statements), Theorem 5.5(1) and Corollary 6.13 (`L`, `κ_P`, `κ_m`) are derived.
-/

namespace PtolCAT0

/-- **Theorem 3.1** (`thm:sixpt`), all five conjuncts. -/
theorem thm_sixpt : stmt_thm_sixpt :=
  ⟨sixpt_part12.1, sixpt_part12.2.1, sixpt_part12.2.2, sixpt_part3⟩

/-- **Theorem 4.3** (`thm:s4_conv`), the equivalences not involving `κ`. -/
theorem thm_s4_conv_P : stmt_thm_s4_conv_P := thm_s4_conv_P_of lem_hierarchy_core thm_sixpt

/-- **Theorem 5.1** (`thm:bowtie`). -/
theorem thm_bowtie : stmt_thm_bowtie := thm_bowtie_of thm_sixpt lem_ks_kkt

/-- **Theorem 4.6** (`thm:dichotomy`), the implications (1) ⇒ (3) ⇒ (2). -/
theorem thm_dichotomy_small : stmt_thm_dichotomy_small :=
  thm_dichotomy_small_of_glob fun d h1 h2 h3 => (thm_sixpt.2.2.2.1 d h1 h2 h3).1

/-- **Theorem 2.2(2)**, second clause (via the CAT(0) ⇒ Ptolemaic theorem). -/
theorem thm_sqrt2_sharp_cat : stmt_thm_sqrt2_sharp_cat := thm_sqrt2_sharp_cat_of cat0_ptolemaic

/-- **Theorem 4.3** (`thm:s4_conv`), all five statements, from the `κ`-free equivalences and Lemma 1.1. -/
theorem thm_s4_conv : stmt_thm_s4_conv := by
  intro V _ _ G _ t K ht hK
  obtain ⟨h1, h2, h3⟩ := thm_s4_conv_P V G t K ht hK
  obtain ⟨-, hLH, -, -, hPM, -, h7⟩ := lem_hierarchy_core V G
  obtain ⟨hHC, hCC, hCP, -⟩ := lem_hierarchy_cat V G
  have hM : kappaM G ≤ 4 * t := by
    have := (h7 4 t K (by norm_num) ht hK).2
    norm_num at this
    linarith
  have hLC : tripodL G = 4 * t → kappaCAT G = 4 * t := fun h => le_antisymm (by linarith) (by linarith)
  have hCP' : kappaCAT G = 4 * t → kappaP G = 4 * t := fun h => le_antisymm (by linarith) (by linarith)
  exact ⟨h1, h2, ⟨hLC, fun h => h3.mpr (hCP' h)⟩, ⟨hCP', fun h => hLC (h3.mpr h)⟩⟩

/-- **Corollary 6.13** (`cor:j94`), the `L`, `κ_P`, `κ_m` parts, from Theorem 6.5(2) with `L(9,4) = 6`. -/
theorem cor_j94_LP : stmt_cor_j94_LP := by
  have hL : lcmL 9 4 = 9 - 4 + 1 := by decide
  obtain ⟨h1, h2, h3⟩ := thm_divisibility_2_LP 9 4 (by norm_num) (by norm_num) (by norm_num) hL
  have hc : ((9 - 4 + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose 9 (4 - 1) : ℝ) = 756 := by
    norm_num [Nat.choose]
  rw [hc] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Theorem 5.5(1)** (`thm:apx`). -/
theorem thm_apx_1 : stmt_thm_apx_1 := thm_apx_1_of_bowtie thm_bowtie

/-- **Theorem 3.1(2)**, sharpness of the ratio `1/2` on `halfFamily ε`, `ε ∈ (0, 1/2]`. -/
theorem thm_sixpt_half : stmt_thm_sixpt_half := fun ε h0 h1 =>
  ⟨SixPtR.half_pseudo h0 h1, SixPtR.half_ptolemaic ε h0 h1, SixPtR.half_values h0 h1⟩

/-- **Theorem 3.1(2)**, the explicit bound when `c₃ = Ω(S_AB)`. -/
theorem thm_sixpt_c3 : stmt_thm_sixpt_c3 := SixPtR.c3_of_sixpt thm_sixpt

/-- **Theorem 3.1(3)**, the endpoints of the equality family. -/
theorem thm_sixpt_endpoints : stmt_thm_sixpt_endpoints := SixPtR.endpoints_holds

/-- **Theorem 3.1(3)**, `P_min = 0` when `S_AA = S_BB = S_AB/2`. -/
theorem thm_sixpt_pmin0 : stmt_thm_sixpt_pmin0 := SixPtR.pmin0_of_sixpt thm_sixpt

/-- **Theorem 3.1(2)**, the `c₃ = Ω(S_AB)` bound is sharp in the limit on a rotated planar equilateral triangle. -/
theorem thm_sixpt_rot : stmt_thm_sixpt_rot := SixPtRot.sixpt_rot

end PtolCAT0
