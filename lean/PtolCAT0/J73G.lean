import PtolCAT0.J73F
import PtolCAT0.Lk6E
import PtolCAT0.StsC

/-!
# Theorem 6.11, Remark 6.12, Theorem 6.3 ("only if" and the equivalence) and Theorem 6.9(3) for `n = 7`

The statements of `PtolCAT0.J73F`, with Lemma 6.10 (`lem_lk6_quant`) and the finite `STS(7)` claim (`Sts.j73_sts`)
discharged.
-/

namespace PtolCAT0
namespace J73

/-- **Theorem 6.11** (`thm:j73_gap`). -/
theorem thm_j73_gap : stmt_thm_j73_gap := thm_j73_gap_of lem_lk6_quant Sts.j73_sts

/-- **Remark 6.12**. -/
theorem rem_jk4 : stmt_rem_jk4 := rem_jk4_of lem_lk6_quant Sts.j73_sts

/-- **Theorem 6.3** (`thm:all_jnk`), the "only if" direction. -/
theorem thm_all_jnk_onlyif : stmt_thm_all_jnk_onlyif := thm_all_jnk_onlyif_of lem_lk6_quant Sts.j73_sts

/-- **Theorem 6.3** (`thm:all_jnk`), the equivalence for `κ_P`, `SDP`, `κ_m`. -/
theorem thm_all_jnk_iff_P : stmt_thm_all_jnk_iff_P := thm_all_jnk_iff_P_of lem_lk6_quant Sts.j73_sts

/-- **Theorem 6.9(3)** (`thm:jn3`) for `n = 7`. -/
theorem thm_jn3_seven : stmt_thm_jn3_seven := thm_jn3_seven_of lem_lk6_quant Sts.j73_sts

end J73

end PtolCAT0
