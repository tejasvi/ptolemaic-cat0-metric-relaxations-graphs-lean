import PtolCAT0.HilbB
import PtolCAT0.HEntA
import PtolCAT0.CounterexGe7
import PtolCAT0.Main
import PtolCAT0.Apx52C
import PtolCAT0.Nu4A

/-!
# The Hilbert-space entries `κ_Hilb`, and Theorem 5.2

Assembles the `κ_Hilb` parts of the paper's results (statements in `SpecHilb.lean`) from Theorem 4.2(2), (iii) ⇔ (i)
(`thm_sntks_hilb`, which uses the strict negative type of Hilbert spaces, `lem_snt_hilb`), and the main inequality of
Theorem 5.2(1) and Theorem 5.2(2) (statements in `Spec19.lean`) from Theorem 5.1 (`thm_bowtie`).
-/

namespace PtolCAT0

/-- **Proposition 4.5(1)**, with the `κ_Hilb` bound for the same witness. -/
theorem prop_counterex5_hilb : stmt_prop_counterex5_hilb := prop_counterex5_hilb_of thm_sntks_hilb

/-- **Proposition 4.5(2)**, with the `κ_Hilb` bound for the same witness. -/
theorem prop_counterex_ge7_hilb : stmt_prop_counterex_ge7_hilb :=
  prop_counterex_ge7_hilb_of thm_sntks_hilb prop_counterex_ge7_P

/-- **Theorem 6.5(2)**, the `κ_Hilb` bound. -/
theorem thm_divisibility_2_hilb : stmt_thm_divisibility_2_hilb := thm_divisibility_2_hilb_of thm_sntks_hilb

/-- **Theorem 6.6**, the `κ_Hilb` bound. -/
theorem thm_twoprime_hilb : stmt_thm_twoprime_hilb := thm_twoprime_hilb_of thm_sntks_hilb

/-- **Theorem 6.9(3)**, `n = 8`, the `κ_Hilb` bound. -/
theorem thm_jn3_eight_hilb : stmt_thm_jn3_eight_hilb := thm_jn3_eight_hilb_of thm_sntks_hilb

/-- **Corollary 6.13**, the `κ_Hilb` bound. -/
theorem cor_j94_hilb : stmt_cor_j94_hilb := cor_j94_hilb_of thm_sntks_hilb

/-- **Theorem 5.2(1)**, the main inequality: `κ ≤ κ_P ≤ 4t − 1/44` for every `K₄`-decomposed graph without a
`(2,2)`-bipartition, that is, `c₄* ≥ 1/44`. -/
theorem thm_uniform_main : stmt_thm_uniform_main := thm_uniform_main_of_bowtie thm_bowtie

/-- **Theorem 5.2(2)**: `4t − κ ≥ 4t − κ_P ≥ ν₄*/44` for every `K₄`-decomposed graph. -/
theorem thm_uniform_packing : stmt_thm_uniform_packing := thm_uniform_packing_of thm_uniform_main

end PtolCAT0
