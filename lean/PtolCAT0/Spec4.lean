import PtolCAT0.Spec

/-!
# Lean statements: Theorem 5.1 (linear `K_4`-bowtie stability)

Setting of Section 5: `d` is a Ptolemaic pseudometric on `V` with `Cq(d) ≤ 1`. For two `4`-element sets
`K₁ = {v, x₁, x₂, x₃}` and `K₂ = {v, y₁, y₂, y₃}` sharing exactly `v`, with defects `δ₁, δ₂`, `P_min(A, B)` is the
minimum over bijections `A = {x_i} → B = {y_k}` of `∑ d(x_i, y_{π(i)})`.
-/

namespace PtolCAT0

/-- The defect `δ_Q = |Q|²/4 − ∑_{E(Q)} d` of a finite set `Q`. -/
noncomputable def defect {V : Type*} [DecidableEq V] (d : V → V → ℝ) (Q : Finset V) : ℝ :=
  ((Q.card : ℝ) ^ 2 / 4) - (∑ u ∈ Q, ∑ w ∈ Q, d u w) / 2

/-- **Theorem 5.1** (`thm:bowtie`, `main.tex` l.541–547): for `K₁ = {v, x₁, x₂, x₃}` and `K₂ = {v, y₁, y₂, y₃}`
(seven distinct points), `δ = δ₁ + δ₂`: (1) `P_min(A, B) ≤ (11/4)(3 + 2√2) δ ≤ (561/35) δ ≤ (81/5) δ`, the last two
inequalities strict when `δ > 0`; (2) if `δ ≤ 1/44`, `P_min(A, B) ≤ (9/2) δ`. -/
def stmt_thm_bowtie : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → V → ℝ), IsPseudometric d → IsPtolemaic d → capacity d ≤ 1 →
    ∀ (v : V) (x y : Fin 3 → V), Function.Injective x → Function.Injective y → (∀ i k, x i ≠ y k) →
      (∀ i, x i ≠ v) → (∀ k, y k ≠ v) →
      let δ : ℝ := defect d (insert v (Finset.univ.image x)) + defect d (insert v (Finset.univ.image y))
      let Pmin : ℝ := ⨅ p : Equiv.Perm (Fin 3), ∑ i, d (x i) (y (p i))
      Pmin ≤ 11 / 4 * (3 + 2 * Real.sqrt 2) * δ ∧
      11 / 4 * (3 + 2 * Real.sqrt 2) * δ ≤ 561 / 35 * δ ∧ 561 / 35 * δ ≤ 81 / 5 * δ ∧
      (0 < δ → 11 / 4 * (3 + 2 * Real.sqrt 2) * δ < 561 / 35 * δ ∧ 561 / 35 * δ < 81 / 5 * δ) ∧
      (δ ≤ 1 / 44 → Pmin ≤ 9 / 2 * δ)

end PtolCAT0
