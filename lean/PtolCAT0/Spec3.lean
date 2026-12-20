import PtolCAT0.Spec2

/-!
# Lean statements: Theorem 2.2 (the Ptolemaic consequence of part (1); parts (2) and (3): sharpness, Hilbert and
negative-type thresholds)

Of part (1) of Theorem 2.2 only the Ptolemaic consequence is stated; the isometric CAT(0) embedding through the
cubical complexes of Proposition 2.1 is not.
-/

namespace PtolCAT0

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `d` is a metric on `V` (a pseudometric with `d u v > 0` for `u ≠ v`). -/
def IsMetricOn (d : V → V → ℝ) : Prop := IsPseudometric d ∧ ∀ u v, u ≠ v → 0 < d u v

/-- The aspect ratio `d_max / d_min ≤ α` of a metric: `d u v ≤ α · d u' v'` for all `u ≠ v`, `u' ≠ v'`. -/
def AspectLE (d : V → V → ℝ) (α : ℝ) : Prop := ∀ u v u' v', u ≠ v → u' ≠ v' → d u v ≤ α * d u' v'

/-- The aspect ratio of `d` is exactly `α`: `AspectLE d α` and some ratio equals `α`. -/
def AspectEq (d : V → V → ℝ) (α : ℝ) : Prop :=
  AspectLE d α ∧ ∃ u v u' v', u ≠ v ∧ u' ≠ v' ∧ d u v = α * d u' v'

/-- `d` embeds isometrically into a Hilbert space (equivalently, for a finite set, into some `ℝ^m`). -/
def IsHilbertEmbeddable (d : V → V → ℝ) : Prop :=
  ∃ (m : ℕ) (f : V → EuclideanSpace ℝ (Fin m)), ∀ u v, d u v = dist (f u) (f v)

/-- **Theorem 2.2(2)** (`thm:sqrt2`, sharpness): for every `α > √2` there is a four-point metric of aspect ratio `α`
that violates Ptolemy's inequality. -/
def stmt_thm_sqrt2_sharp : Prop :=
  ∀ α : ℝ, Real.sqrt 2 < α → ∃ d : Fin 4 → Fin 4 → ℝ, IsMetricOn d ∧ AspectEq d α ∧ ¬ IsPtolemaic d

/-- **Theorem 2.2(2)**, second clause: such a metric is induced by no map into a CAT(0) space (by [FLS07], i.e.
`stmt_cat0_ptolemaic`). -/
def stmt_thm_sqrt2_sharp_cat : Prop :=
  ∀ α : ℝ, Real.sqrt 2 < α → ∃ d : Fin 4 → Fin 4 → ℝ, IsMetricOn d ∧ AspectEq d α ∧ ¬ IsCAT0Induced d

/-- **Theorem 2.2(3)** (contrast with Hilbert and negative-type spaces), for every even `n = 2r ≥ 4`: every `n`-point
metric of aspect ratio `≤ √(1 + 2/(n−2))` embeds isometrically into a Hilbert space, while for every
`α ∈ (√(1 + 2/(n−2)), 2]` some `n`-point metric of aspect ratio `α` does not; every `n`-point metric of aspect ratio
`≤ n/(n−2)` is of negative type, while for even `n ≥ 6` and every `α ∈ (n/(n−2), 2]` some `n`-point metric of aspect
ratio `α` is not. -/
def stmt_thm_sqrt2_contrast : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∀ d : Fin (2 * r) → Fin (2 * r) → ℝ, IsMetricOn d →
      AspectLE d (Real.sqrt (1 + 2 / (2 * (r : ℝ) - 2))) → IsHilbertEmbeddable d) ∧
    (∀ α : ℝ, Real.sqrt (1 + 2 / (2 * (r : ℝ) - 2)) < α → α ≤ 2 →
      ∃ d : Fin (2 * r) → Fin (2 * r) → ℝ, IsMetricOn d ∧ AspectEq d α ∧ ¬ IsHilbertEmbeddable d) ∧
    (∀ d : Fin (2 * r) → Fin (2 * r) → ℝ, IsMetricOn d →
      AspectLE d (2 * (r : ℝ) / (2 * (r : ℝ) - 2)) → IsNegType d) ∧
    (3 ≤ r → ∀ α : ℝ, 2 * (r : ℝ) / (2 * (r : ℝ) - 2) < α → α ≤ 2 →
      ∃ d : Fin (2 * r) → Fin (2 * r) → ℝ, IsMetricOn d ∧ AspectEq d α ∧ ¬ IsNegType d)

/-- **Theorem 2.2(1)**, the Ptolemaic consequence: a pseudometric on a finite set with `d_max ≤ √2 d_min` (`d_min` the
least positive distance) is Ptolemaic. (The CAT(0) embedding itself, through cubical complexes, is not stated.) -/
def stmt_thm_sqrt2_ptol : Prop :=
  ∀ (V : Type) [Fintype V] (d : V → V → ℝ), IsPseudometric d →
    (∀ u v u' v', 0 < d u' v' → d u v ≤ Real.sqrt 2 * d u' v') → IsPtolemaic d

end PtolCAT0
