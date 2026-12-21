import PtolCAT0.Spec13
import PtolCAT0.SixPtA

/-!
# Theorem 3.1(2): `halfFamily ε` is Ptolemaic

For `0 < ε ≤ 1/2`, `halfFamily ε` is a pseudometric with values in `{0, ε, 2ε, 1}`, and `a₃, b₃` are at distance `0`.
By `SixPtA.isPtolemaic_of_distinct` it suffices to check Ptolemy's inequality on pairwise distinct quadruples. On
`{a₁, a₂, b₁, b₂}` the three products are `2ε², ε², ε²`; a quadruple meeting `{a₃, b₃}` in one point reduces to a
triangle inequality (all its distances to the other points are `1`); and on a quadruple containing both `a₃, b₃` the
inequality reads `0 ≤ 2` or `1 ≤ 1`. We verify all cases directly, grouped by the first point.
-/

namespace PtolCAT0

namespace SixPtHalf

variable {ε : ℝ}

theorem pseudo (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : IsPseudometric (halfFamily ε) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) <;> simp [halfFamily]
  · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [halfFamily]
  · rintro (i | i) (j | j) (k | k) <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [halfFamily] <;> linarith

/-- Ptolemy's inequality on distinct quadruples with first point `Sum.inl 0`. -/
theorem ptol_inl0 (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ∀ b c e : Six, (Sum.inl 0 : Six) ≠ b → (Sum.inl 0 : Six) ≠ c →
    (Sum.inl 0 : Six) ≠ e → b ≠ c → b ≠ e → c ≠ e →
    halfFamily ε (Sum.inl 0) b * halfFamily ε c e ≤
      halfFamily ε (Sum.inl 0) c * halfFamily ε b e + halfFamily ε (Sum.inl 0) e * halfFamily ε b c := by
  have hq : ε * ε ≤ ε / 2 := by nlinarith
  have hp : 0 < ε * ε := mul_pos h0 h0
  rintro (j | j) (k | k) (l | l) hab hac hae hbc hbe hce <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hae
    | exact absurd rfl hbc | exact absurd rfl hbe | exact absurd rfl hce
    | (simp [halfFamily]; linarith)
    | simp [halfFamily]

/-- Ptolemy's inequality on distinct quadruples with first point `Sum.inl 1`. -/
theorem ptol_inl1 (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ∀ b c e : Six, (Sum.inl 1 : Six) ≠ b → (Sum.inl 1 : Six) ≠ c →
    (Sum.inl 1 : Six) ≠ e → b ≠ c → b ≠ e → c ≠ e →
    halfFamily ε (Sum.inl 1) b * halfFamily ε c e ≤
      halfFamily ε (Sum.inl 1) c * halfFamily ε b e + halfFamily ε (Sum.inl 1) e * halfFamily ε b c := by
  have hq : ε * ε ≤ ε / 2 := by nlinarith
  have hp : 0 < ε * ε := mul_pos h0 h0
  rintro (j | j) (k | k) (l | l) hab hac hae hbc hbe hce <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hae
    | exact absurd rfl hbc | exact absurd rfl hbe | exact absurd rfl hce
    | (simp [halfFamily]; linarith)
    | simp [halfFamily]

/-- Ptolemy's inequality on distinct quadruples with first point `Sum.inl 2`. -/
theorem ptol_inl2 (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ∀ b c e : Six, (Sum.inl 2 : Six) ≠ b → (Sum.inl 2 : Six) ≠ c →
    (Sum.inl 2 : Six) ≠ e → b ≠ c → b ≠ e → c ≠ e →
    halfFamily ε (Sum.inl 2) b * halfFamily ε c e ≤
      halfFamily ε (Sum.inl 2) c * halfFamily ε b e + halfFamily ε (Sum.inl 2) e * halfFamily ε b c := by
  have hq : ε * ε ≤ ε / 2 := by nlinarith
  have hp : 0 < ε * ε := mul_pos h0 h0
  rintro (j | j) (k | k) (l | l) hab hac hae hbc hbe hce <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hae
    | exact absurd rfl hbc | exact absurd rfl hbe | exact absurd rfl hce
    | (simp [halfFamily]; linarith)
    | simp [halfFamily]

/-- Ptolemy's inequality on distinct quadruples with first point `Sum.inr 0`. -/
theorem ptol_inr0 (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ∀ b c e : Six, (Sum.inr 0 : Six) ≠ b → (Sum.inr 0 : Six) ≠ c →
    (Sum.inr 0 : Six) ≠ e → b ≠ c → b ≠ e → c ≠ e →
    halfFamily ε (Sum.inr 0) b * halfFamily ε c e ≤
      halfFamily ε (Sum.inr 0) c * halfFamily ε b e + halfFamily ε (Sum.inr 0) e * halfFamily ε b c := by
  have hq : ε * ε ≤ ε / 2 := by nlinarith
  have hp : 0 < ε * ε := mul_pos h0 h0
  rintro (j | j) (k | k) (l | l) hab hac hae hbc hbe hce <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hae
    | exact absurd rfl hbc | exact absurd rfl hbe | exact absurd rfl hce
    | (simp [halfFamily]; linarith)
    | simp [halfFamily]

/-- Ptolemy's inequality on distinct quadruples with first point `Sum.inr 1`. -/
theorem ptol_inr1 (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ∀ b c e : Six, (Sum.inr 1 : Six) ≠ b → (Sum.inr 1 : Six) ≠ c →
    (Sum.inr 1 : Six) ≠ e → b ≠ c → b ≠ e → c ≠ e →
    halfFamily ε (Sum.inr 1) b * halfFamily ε c e ≤
      halfFamily ε (Sum.inr 1) c * halfFamily ε b e + halfFamily ε (Sum.inr 1) e * halfFamily ε b c := by
  have hq : ε * ε ≤ ε / 2 := by nlinarith
  have hp : 0 < ε * ε := mul_pos h0 h0
  rintro (j | j) (k | k) (l | l) hab hac hae hbc hbe hce <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hae
    | exact absurd rfl hbc | exact absurd rfl hbe | exact absurd rfl hce
    | (simp [halfFamily]; linarith)
    | simp [halfFamily]

/-- Ptolemy's inequality on distinct quadruples with first point `Sum.inr 2`. -/
theorem ptol_inr2 (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ∀ b c e : Six, (Sum.inr 2 : Six) ≠ b → (Sum.inr 2 : Six) ≠ c →
    (Sum.inr 2 : Six) ≠ e → b ≠ c → b ≠ e → c ≠ e →
    halfFamily ε (Sum.inr 2) b * halfFamily ε c e ≤
      halfFamily ε (Sum.inr 2) c * halfFamily ε b e + halfFamily ε (Sum.inr 2) e * halfFamily ε b c := by
  have hq : ε * ε ≤ ε / 2 := by nlinarith
  have hp : 0 < ε * ε := mul_pos h0 h0
  rintro (j | j) (k | k) (l | l) hab hac hae hbc hbe hce <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hae
    | exact absurd rfl hbc | exact absurd rfl hbe | exact absurd rfl hce
    | (simp [halfFamily]; linarith)
    | simp [halfFamily]

end SixPtHalf

namespace SixPtR

open SixPtHalf

/-- **Theorem 3.1(2)**: `halfFamily ε` is Ptolemaic for `0 < ε ≤ 1/2`. -/
theorem half_ptolemaic (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : IsPtolemaic (halfFamily ε) := by
  refine SixPtA.isPtolemaic_of_distinct (pseudo h0 h1) fun a b c e hab hac hae hbc hbe hce => ?_
  rcases a with i | i <;> fin_cases i
  · exact ptol_inl0 h0 h1 b c e hab hac hae hbc hbe hce
  · exact ptol_inl1 h0 h1 b c e hab hac hae hbc hbe hce
  · exact ptol_inl2 h0 h1 b c e hab hac hae hbc hbe hce
  · exact ptol_inr0 h0 h1 b c e hab hac hae hbc hbe hce
  · exact ptol_inr1 h0 h1 b c e hab hac hae hbc hbe hce
  · exact ptol_inr2 h0 h1 b c e hab hac hae hbc hbe hce

end SixPtR

end PtolCAT0
