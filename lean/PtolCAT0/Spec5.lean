import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lean statements: Lemma 6.8 (odd–even difference decomposition)
-/

namespace PtolCAT0

/-- **Lemma 6.8** (`lem:oddeven`, `main.tex` l.902–908): for every `m ≥ 3` there are `m` pairwise distinct triples
`(a_j, b_j, c_j)`, `1 ≤ j ≤ m`, with `1 ≤ a_j < b_j < c_j ≤ 2m`, such that each contains the even integer `2j` and two
distinct odd integers, and satisfies `a_j + b_j = c_j` or `a_j + b_j + c_j = 4m`; every odd integer `2x + 1`
(`0 ≤ x ≤ m − 1`) lies in exactly two triples and every even integer `2j` (`1 ≤ j ≤ m`) in exactly one. Triples are
indexed by `j : Fin m` (`j` standing for `j + 1`). -/
def stmt_lem_oddeven : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ a b c : Fin m → ℕ,
    Function.Injective (fun j => (a j, b j, c j)) ∧
    (∀ j, 1 ≤ a j ∧ a j < b j ∧ b j < c j ∧ c j ≤ 2 * m) ∧
    (∀ j, (a j = 2 * (j.val + 1) ∨ b j = 2 * (j.val + 1) ∨ c j = 2 * (j.val + 1)) ∧
      [a j, b j, c j].countP (fun t => t % 2 = 1) = 2) ∧
    (∀ j, a j + b j = c j ∨ a j + b j + c j = 4 * m) ∧
    (∀ x < m, (Finset.univ.filter fun j => a j = 2 * x + 1 ∨ b j = 2 * x + 1 ∨ c j = 2 * x + 1).card = 2) ∧
    (∀ i : Fin m, (Finset.univ.filter fun j => a j = 2 * (i.val + 1) ∨ b j = 2 * (i.val + 1) ∨
      c j = 2 * (i.val + 1)).card = 1)

end PtolCAT0
