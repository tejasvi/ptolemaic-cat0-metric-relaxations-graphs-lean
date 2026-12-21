import PtolCAT0.Main
import PtolCAT0.Apx2D
import PtolCAT0.PnegJ94B

/-!
# Theorem 5.5(2) (the reduction) and the `κ_{P,neg}` entry of Corollary 6.13

Assembles the gap-preserving reduction of Theorem 5.5(2) (statement in `SpecApx2.lean`) from Theorem 5.5(1) and
Theorem 4.3, and imports the `κ_{P,neg}` entry of Corollary 6.13 (`cor_j94_Pneg`, statement in `SpecPneg.lean`). The
NP-hardness conclusion of Theorem 5.5(2), which rests on [Hastad01, Theorem 6.5] and on the polynomial-time
computability of `G(Φ)`, is not stated.
-/

namespace PtolCAT0

/-- **Theorem 5.5(2)**, the reduction: for every E3-SAT formula `Φ` with `m ≥ 1` clauses, the explicit graph `G(Φ)` is
`K₄`-decomposed with `48m ≤ t ≤ 51m` cliques; if `Φ` is satisfiable then `MAXCUT = L = κ = κ_P = 4t`, and if every
assignment leaves at least `m/9` clauses unsatisfied then `κ ≤ κ_P ≤ (4 − 1/734400) t < (4 − 10⁻⁶) t`. -/
theorem thm_apx_2 : stmt_thm_apx_2 := thm_apx_2_of thm_apx_1 thm_s4_conv_P

end PtolCAT0
