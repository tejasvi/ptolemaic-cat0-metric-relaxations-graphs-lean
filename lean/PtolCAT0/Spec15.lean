import PtolCAT0.Spec
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lean statements: the asymptotic `1/2` bound of Theorem 3.1(2)

For a six-point Ptolemaic pseudometric whose identity permutation attains `P_min`:

* `stmt_thm_sixpt_asym` (explicit, uniform form): if `P_max ≤ (1/2 + δ) S_AB` with `0 ≤ δ < 1/2`, then
  `S_AB − S_AA − S_BB ≥ (1/2 − (4/(1 − 2δ)) P_min/S_AB) P_min`, i.e. `(S_AB − S_AA − S_BB)/P_min ≥ 1/2 − O(P_min/S_AB)`
  with the explicit constant `4/(1 − 2δ)`; it implies the limit form below with `C = 8` (`δ = 1/4`);
* `stmt_thm_sixpt_asym_lim` (the form of the paper): along a sequence `dₙ` with `P_min/S_AB → 0` and
  `P_max ≤ (1/2 + o(1)) S_AB`, there is `C` with `S_AB − S_AA − S_BB ≥ (1/2 − C P_min/S_AB) P_min` eventually.

The ratio is multiplied through by `P_min`, so `P_min = 0` is allowed.
-/

namespace PtolCAT0

/-- **Theorem 3.1(2)**, the asymptotic `1/2` bound in explicit form: if `P_max ≤ (1/2 + δ) S_AB` with
`0 ≤ δ < 1/2`, then `S_AB − S_AA − S_BB ≥ (1/2 − (4/(1 − 2δ)) P_min/S_AB) P_min`. -/
def stmt_thm_sixpt_asym : Prop :=
  ∀ d : Six → Six → ℝ, IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) →
    ∀ δ : ℝ, 0 ≤ δ → δ < 1 / 2 → (∀ p, Pperm d p ≤ (1 / 2 + δ) * SAB d) →
      SAB d - SAA d - SBB d ≥ (1 / 2 - 4 / (1 - 2 * δ) * (Pperm d 1 / SAB d)) * Pperm d 1

/-- **Theorem 3.1(2)**, the asymptotic `1/2` bound: for six-point Ptolemaic pseudometrics `dₙ` (the identity
permutation attaining `P_min`) with `P_min/S_AB → 0` and `P_max ≤ (1/2 + o(1)) S_AB`, there is a constant `C` such
that eventually `S_AB − S_AA − S_BB ≥ (1/2 − C P_min/S_AB) P_min`. -/
def stmt_thm_sixpt_asym_lim : Prop :=
  ∀ d : ℕ → Six → Six → ℝ, (∀ n, IsPseudometric (d n)) → (∀ n, IsPtolemaic (d n)) →
    (∀ n p, Pperm (d n) 1 ≤ Pperm (d n) p) →
    Filter.Tendsto (fun n => Pperm (d n) 1 / SAB (d n)) Filter.atTop (nhds 0) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ p, Pperm (d n) p ≤ (1 / 2 + ε) * SAB (d n)) →
    ∃ C : ℝ, ∀ᶠ n in Filter.atTop,
      SAB (d n) - SAA (d n) - SBB (d n) ≥ (1 / 2 - C * (Pperm (d n) 1 / SAB (d n))) * Pperm (d n) 1

end PtolCAT0
