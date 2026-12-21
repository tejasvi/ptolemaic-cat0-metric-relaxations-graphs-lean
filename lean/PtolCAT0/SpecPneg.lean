import PtolCAT0.Spec7

/-!
# Lean statement: Corollary 6.13, the `κ_{P,neg}` part

`κ_{P,neg}(G)` is `kappaPneg G` (`PtolCAT0.Spec`): the relaxation over nonzero Ptolemaic pseudometrics of negative
type.

* `stmt_cor_j94_Pneg` (**Corollary 6.13**, `cor:j94`, l.1041–1047, the `κ_{P,neg}` entry):
  `κ_{P,neg}(J(9,4)) = 756`.

The other entries of Corollary 6.13 are stated elsewhere: `L`, `κ_P`, `κ_m` in `stmt_cor_j94_LP` (`PtolCAT0.Spec7`),
`κ_Hilb` in `stmt_cor_j94_hilb` (`PtolCAT0.SpecHilb`), and `SDP(J(9,4)) = 756` is the case `(n, k) = (9, 4)` of
`stmt_thm_polytabloid_1` (`PtolCAT0.Spec8`). The `κ_tree`, `κ_ℍ` and `κ` entries are not stated.
-/

namespace PtolCAT0

/-- **Corollary 6.13** (`cor:j94`), the `κ_{P,neg}` part: `κ_{P,neg}(J(9,4)) = 756`. -/
def stmt_cor_j94_Pneg : Prop :=
  kappaPneg (johnson 9 4) = 756

end PtolCAT0
