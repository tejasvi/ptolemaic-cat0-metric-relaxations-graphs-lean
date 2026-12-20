import PtolCAT0.Spec3

/-!
# Theorem 2.2(2): sharpness of the `√2` aspect-ratio threshold (`main.tex` l.186)

On `{a, b, c, e} = Fin 4` put `d(a,b) = d(c,e) = α`, `d(a,c) = d(b,e) = 1` and `d(a,e) = d(b,c) = β`
(`sharpMetric α β`), with `β = 1` if `α ≤ 2` and `β = α − 1` if `α > 2`. Every triangle has sides `(α, 1, β)`, so `d`
is a metric of aspect ratio `α`; Ptolemy's inequality fails at `(a, b, c, e)` because `α² > 1 + β²`
(`thm_sqrt2_sharp`). Since CAT(0) spaces are Ptolemaic (`stmt_cat0_ptolemaic`), such a metric is induced by no map into
a CAT(0) space (`thm_sqrt2_sharp_cat_of`).
-/

namespace PtolCAT0

namespace Sqrt2

/-- The four-point metric `d(0,1) = d(2,3) = α`, `d(0,2) = d(1,3) = 1`, `d(0,3) = d(1,2) = β`. -/
def sharpMetric (α β : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, α, 1, β], ![α, 0, β, 1], ![1, β, 0, α], ![β, 1, α, 0]]

variable {α β : ℝ}

theorem sharpMetric_range (hβ1 : 1 ≤ β) (hβα : β ≤ α) (u v : Fin 4) (huv : u ≠ v) :
    1 ≤ sharpMetric α β u v ∧ sharpMetric α β u v ≤ α := by
  have h1α : 1 ≤ α := hβ1.trans hβα
  fin_cases u <;> fin_cases v <;> simp_all [sharpMetric]

theorem isMetricOn_sharpMetric (hβ1 : 1 ≤ β) (hβα : β ≤ α) (hαβ : α ≤ 1 + β) :
    IsMetricOn (sharpMetric α β) := by
  have h1α : 1 ≤ α := hβ1.trans hβα
  refine ⟨⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩, fun u v huv => ?_⟩
  · fin_cases x <;> simp [sharpMetric]
  · fin_cases x <;> fin_cases y <;> simp [sharpMetric]
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [sharpMetric] <;> linarith
  · linarith [(sharpMetric_range hβ1 hβα u v huv).1]

theorem aspectEq_sharpMetric (hβ1 : 1 ≤ β) (hβα : β ≤ α) : AspectEq (sharpMetric α β) α := by
  have h1α : 1 ≤ α := hβ1.trans hβα
  refine ⟨fun u v u' v' huv hu'v' => ?_, 0, 1, 0, 2, by decide, by decide, by simp [sharpMetric]⟩
  have h1 := (sharpMetric_range hβ1 hβα u v huv).2
  have h2 := (sharpMetric_range hβ1 hβα u' v' hu'v').1
  nlinarith

theorem not_isPtolemaic_sharpMetric (hpt : 1 + β ^ 2 < α ^ 2) : ¬ IsPtolemaic (sharpMetric α β) := by
  intro h
  have := h 0 1 2 3
  simp [sharpMetric] at this
  nlinarith

/-- The parameter `β` of the sharp example. -/
noncomputable def betaOf (α : ℝ) : ℝ := if α ≤ 2 then 1 else α - 1

theorem betaOf_spec (hα : Real.sqrt 2 < α) :
    1 ≤ betaOf α ∧ betaOf α ≤ α ∧ α ≤ 1 + betaOf α ∧ 1 + betaOf α ^ 2 < α ^ 2 := by
  have h2 : (2 : ℝ) < α ^ 2 := by
    have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h1 : 1 < α := by nlinarith [Real.sqrt_nonneg 2]
  unfold betaOf
  split_ifs with h
  · refine ⟨le_rfl, h1.le, by linarith, by linarith⟩
  · push Not at h
    refine ⟨by linarith, by linarith, by linarith, by nlinarith⟩

end Sqrt2

open Sqrt2

/-- **Theorem 2.2(2)**: for every `α > √2` some four-point metric of aspect ratio `α` violates Ptolemy's inequality. -/
theorem thm_sqrt2_sharp : stmt_thm_sqrt2_sharp := by
  intro α hα
  obtain ⟨hβ1, hβα, hαβ, hpt⟩ := betaOf_spec hα
  exact ⟨sharpMetric α (betaOf α), isMetricOn_sharpMetric hβ1 hβα hαβ, aspectEq_sharpMetric hβ1 hβα,
    not_isPtolemaic_sharpMetric hpt⟩

/-- **Theorem 2.2(2)**, the CAT(0) clause, from the fact that CAT(0) spaces are Ptolemaic. -/
theorem thm_sqrt2_sharp_cat_of (h : stmt_cat0_ptolemaic) : stmt_thm_sqrt2_sharp_cat := by
  intro α hα
  obtain ⟨d, hd, hasp, hnp⟩ := thm_sqrt2_sharp α hα
  refine ⟨d, hd, hasp, ?_⟩
  rintro ⟨Y, _, hY, f, hf⟩
  apply hnp
  intro a b c e
  rw [hf, hf, hf, hf, hf, hf]
  exact h Y hY (f a) (f b) (f c) (f e)

end PtolCAT0
