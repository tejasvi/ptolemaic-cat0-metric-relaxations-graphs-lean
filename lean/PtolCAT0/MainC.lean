import PtolCAT0.J73G

/-!
# Lemma 6.10, Theorem 6.11, Remark 6.12 and their consequences

Assembles the statements of `SpecSts.lean`: Lemma 6.10 (`lem_lk6_quant`), the finite claim in the proof of Theorem 6.11
(no map on the triples of `[7]` gives every pair-clique the profile `(2,2,1)`; proved by a short argument instead of the
paper's computer search, `j73_sts`), Theorem 6.11 (`thm_j73_gap`), Remark 6.12 (`rem_jk4`), the "only if" direction of
Theorem 6.3 and the resulting equivalence (`thm_all_jnk_onlyif`, `thm_all_jnk_iff_P`), and Theorem 6.9(3) for `n = 7`
(`thm_jn3_seven`).
-/

namespace PtolCAT0

/-- **The finite claim in the proof of Theorem 6.11**: no colouring of the triples of `[7]` with three colours gives
every pair-clique the profile `(2,2,1)`. -/
theorem j73_sts : stmt_j73_sts := Sts.j73_sts

/-- **Theorem 6.11**: `κ(J(7,3)) ≤ κ_P(J(7,3)) ≤ 525/4 − 1/45000 < 525/4 = SDP = κ_m` and
`κ(J(8,4)) ≤ κ_P(J(8,4)) ≤ 350 − 1/16875 < 350 = SDP = κ_m`. -/
theorem thm_j73_gap : stmt_thm_j73_gap := J73.thm_j73_gap

/-- **Remark 6.12**: the bound for `J(k+4,k)`, `k ≥ 3`, and `J(7,3)`, `J(8,4)` are the only cases `n − k = 4` with
`κ_P < SDP = (25/4) C(n, k−1)`. -/
theorem rem_jk4 : stmt_rem_jk4 := J73.rem_jk4

/-- **Theorem 6.3**, the "only if" direction: on `J(7,3)`, `J(7,4)` and `J(8,4)`, `κ_P` is strictly below
`SDP = κ_m`. -/
theorem thm_all_jnk_onlyif : stmt_thm_all_jnk_onlyif := J73.thm_all_jnk_onlyif

/-- **Theorem 6.3**: `κ_P = SDP = κ_m` on `J(n,k)` if and only if `(n, min(k, n−k)) ∉ {(7,3), (8,4)}`. -/
theorem thm_all_jnk_iff_P : stmt_thm_all_jnk_iff_P := J73.thm_all_jnk_iff_P

/-- **Theorem 6.9(3)**, `n = 7`: `κ(J(7,3)) ≤ κ_P(J(7,3)) < B(7) = 525/4 = SDP = κ_m`. -/
theorem thm_jn3_seven : stmt_thm_jn3_seven := J73.thm_jn3_seven

end PtolCAT0
