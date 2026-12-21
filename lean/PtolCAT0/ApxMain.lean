import PtolCAT0.Apx
import PtolCAT0.ApxGadget
import PtolCAT0.ApxStep2

/-!
# Theorem 5.5(1), relative to Theorem 5.1 (instantiated in `Main.lean`)
-/

namespace PtolCAT0

/-- **Theorem 5.5(1)** (`thm:apx`), from Theorem 5.1 and the gadget, Step 1 and Step 2 lemmas. -/
theorem thm_apx_1_of_bowtie (hbow : stmt_thm_bowtie) : stmt_thm_apx_1 :=
  thm_apx_1_of (fun χ h => gadget_no_four_coloring χ h)
    (fun _ _ _ _ hd hP hcap φ hφ hsum f hf q => gadget_lipschitz hbow hd hP hcap φ hφ hsum f hf q)
    (fun _ _ _ _ hd hP hcap _ _ _ _ hne hδ h₁ h₂ h₃ _ hQ hδQ =>
      apx_step2 hd hP hcap hne hδ h₁ h₂ h₃ hQ hδQ)

end PtolCAT0
