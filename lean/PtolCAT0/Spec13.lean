import PtolCAT0.Spec
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Lean statements: the remaining remarks of Theorem 3.1 (six-point Ptolemaic stability)
-/

namespace PtolCAT0

/-- The six-point family of Theorem 3.1(2): `d(a₁,a₂) = 2ε`, `d(b₁,b₂) = ε`, `d(aᵢ,bⱼ) = ε` for `i, j ∈ {1,2}`,
`d(a₃,b₃) = 0`, and all remaining distances `1` (indices `0, 1, 2` here). -/
noncomputable def halfFamily (ε : ℝ) : Six → Six → ℝ
  | Sum.inl i, Sum.inl j => if i = j then 0 else if i.val + j.val = 1 then 2 * ε else 1
  | Sum.inr i, Sum.inr j => if i = j then 0 else if i.val + j.val = 1 then ε else 1
  | Sum.inl i, Sum.inr j => if i.val ≤ 1 ∧ j.val ≤ 1 then ε else if i.val = 2 ∧ j.val = 2 then 0 else 1
  | Sum.inr j, Sum.inl i => if i.val ≤ 1 ∧ j.val ≤ 1 then ε else if i.val = 2 ∧ j.val = 2 then 0 else 1

/-- **Theorem 3.1(2)**, sharpness of the ratio `1/2`: for `ε ∈ (0, 1/2]`, `halfFamily ε` is a Ptolemaic
pseudometric whose identity permutation attains `P_min = 2ε`, with `P_max ≤ S_AB/2`, `S_AB = 4 + 4ε` (so
`P_min/S_AB → 0` as `ε → 0`), and `S_AB − S_AA − S_BB = P_min/2` exactly. -/
def stmt_thm_sixpt_half : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    IsPseudometric (halfFamily ε) ∧ IsPtolemaic (halfFamily ε) ∧
    (∀ p, Pperm (halfFamily ε) 1 ≤ Pperm (halfFamily ε) p) ∧
    (∀ p, Pperm (halfFamily ε) p ≤ SAB (halfFamily ε) / 2) ∧
    Pperm (halfFamily ε) 1 = 2 * ε ∧ SAB (halfFamily ε) = 4 + 4 * ε ∧
    SAB (halfFamily ε) - SAA (halfFamily ε) - SBB (halfFamily ε) = Pperm (halfFamily ε) 1 / 2

/-- **Theorem 3.1(2)**, the ratio `1` when `c₃ = Ω(S_AB)`, in explicit form: if every odd permutation sum is at least
`κ S_AB` (`κ > 0`) and `P_min < κ S_AB`, then `S_AB − S_AA − S_BB ≥ P_min − 2 P_min² / (κ S_AB − P_min)`, i.e.
`(S_AB − S_AA − S_BB)/P_min ≥ 1 − O(P_min/S_AB)`. -/
def stmt_thm_sixpt_c3 : Prop :=
  ∀ (d : Six → Six → ℝ) (κ : ℝ), IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) → 0 < κ →
    (∀ k, κ * SAB d ≤ oddSum d k) → Pperm d 1 < κ * SAB d →
      SAB d - SAA d - SBB d ≥ Pperm d 1 - 2 * Pperm d 1 ^ 2 / (κ * SAB d - Pperm d 1)

/-- The split graph `K₃ ∨ K̄₃` on `A ⊔ B`: `B` is a clique, `A` is independent, and every `aᵢ` is adjacent to every
`bⱼ`. -/
def splitGraph : SimpleGraph Six :=
  SimpleGraph.fromRel fun x y => x.isRight ∨ y.isRight

/-- **Theorem 3.1(3)**, the endpoints of the equality family: `k33Family 1` has `u_k = v_k = √2` and `D_ij = 1`,
and `k33Family √2` is the graph metric of the split graph `K₃ ∨ K̄₃` (`(u, v) = (2, 1)`). -/
def stmt_thm_sixpt_endpoints : Prop :=
  (∀ k, uk (k33Family 1) k = Real.sqrt 2 ∧ vk (k33Family 1) k = Real.sqrt 2) ∧
  ∀ x y : Six, k33Family (Real.sqrt 2) x y = (splitGraph.dist x y : ℝ)

/-- **Theorem 3.1(3)**, consequence: if `S_AA = S_BB = S_AB/2`, then `P_min = 0`. -/
def stmt_thm_sixpt_pmin0 : Prop :=
  ∀ d : Six → Six → ℝ, IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) →
    SAA d = SAB d / 2 → SBB d = SAB d / 2 → Pperm d 1 = 0

end PtolCAT0
