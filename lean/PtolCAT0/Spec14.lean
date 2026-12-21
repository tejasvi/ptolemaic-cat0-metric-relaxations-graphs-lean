import PtolCAT0.Spec13
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Filter.Basic

/-!
# Lean statement: the rotated equilateral triangle of Theorem 3.1(2)
-/

namespace PtolCAT0

open Real

/-- The six points of the rotated planar equilateral triangle, as complex numbers: `aₖ = e^{2πik/3}` and
`bₖ = e^{i(θ + 2πk/3)}` (`k = 0, 1, 2`). -/
noncomputable def rotPt (θ : ℝ) : Six → ℂ
  | Sum.inl k => Complex.exp (((2 * π * k.val / 3 : ℝ) : ℂ) * Complex.I)
  | Sum.inr k => Complex.exp (((θ + 2 * π * k.val / 3 : ℝ) : ℂ) * Complex.I)

/-- The Euclidean distance between the points `rotPt θ`. -/
noncomputable def rotTri (θ : ℝ) : Six → Six → ℝ := fun x y => ‖rotPt θ x - rotPt θ y‖

/-- **Theorem 3.1(2)**, the `c₃ = Ω(S_AB)` bound is sharp in the limit on a rotated planar equilateral triangle: for
`0 < θ < π/3`, `rotTri θ` is a Ptolemaic pseudometric whose identity permutation attains `P_min`, every odd
permutation sum equals `S_AB/3` (so `c₃ ≥ κ S_AB` with `κ = 1/3`) and `P_min < S_AB/3`,
`S_AB − S_AA − S_BB = (1 − √3 tan(θ/4)) P_min`, and `(S_AB − S_AA − S_BB)/P_min → 1` as `θ → 0⁺`. -/
def stmt_thm_sixpt_rot : Prop :=
  (∀ θ : ℝ, 0 < θ → θ < π / 3 →
    IsPseudometric (rotTri θ) ∧ IsPtolemaic (rotTri θ) ∧ (∀ p, Pperm (rotTri θ) 1 ≤ Pperm (rotTri θ) p) ∧
    (∀ k, oddSum (rotTri θ) k = SAB (rotTri θ) / 3) ∧ Pperm (rotTri θ) 1 < SAB (rotTri θ) / 3 ∧
    SAB (rotTri θ) - SAA (rotTri θ) - SBB (rotTri θ) = (1 - Real.sqrt 3 * Real.tan (θ / 4)) * Pperm (rotTri θ) 1) ∧
  Filter.Tendsto (fun θ => (SAB (rotTri θ) - SAA (rotTri θ) - SBB (rotTri θ)) / Pperm (rotTri θ) 1)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)

end PtolCAT0
