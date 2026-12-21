import PtolCAT0.Jn3
import PtolCAT0.JN3Cyclic

/-!
# Theorem 6.9(2) for `J(n,3)`: all four cases
-/

namespace PtolCAT0

/-- **Theorem 6.9(2)** (`thm:jn3`): for `n ∈ {6} ∪ {n ≥ 9}`, `L = κ_P = SDP = κ_m = B(n)` on `J(n,3)`, with
`MAXCUT = B(n)` for `n ≡ 2 (mod 4)` and `MAXCUT < B(n)` for `n ≡ 0 (mod 4)`, `n ≥ 12`. -/
theorem thm_jn3_main : stmt_thm_jn3_main := thm_jn3_main_of jn3_profile_case3 jn3_profile_case4

end PtolCAT0
