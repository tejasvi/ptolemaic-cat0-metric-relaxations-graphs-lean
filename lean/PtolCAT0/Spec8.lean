import PtolCAT0.Spec7

/-!
# Lean statements: Theorem 6.1 (polytabloid metric), part (1) and the Ptolemaic, negative-type, `SDP` and `κ_m`
values of part (2)
-/

namespace PtolCAT0

open Finset

/-- The polytabloid Gram matrix `G₀(A, B) = (−1)^{|A ∖ B|} / C(n − k, |A ∖ B|)` on the `k`-subsets of `{0, …, n−1}`. -/
noncomputable def polyG (n k : ℕ) :
    Matrix {T : Finset (Fin n) // T.card = k} {T : Finset (Fin n) // T.card = k} ℝ :=
  fun A B => (-1 : ℝ) ^ (A.1 \ B.1).card / (Nat.choose (n - k) (A.1 \ B.1).card : ℝ)

/-- The polytabloid pseudometric `d₀ = (1 − G₀)/2`. -/
noncomputable def polyD (n k : ℕ) (A B : {T : Finset (Fin n) // T.card = k}) : ℝ := (1 - polyG n k A B) / 2

/-- **Theorem 6.1(1)** (`thm:polytabloid`): for `1 ≤ k ≤ n/2` and `s = n − k + 1`: `G₀ ⪰ 0` has unit diagonal and
lies in the kernel of the incidence operator (`∑_{T ⊃ S} G₀(T, B) = 0` for every `(k−1)`-set `S`); `d₀` is a
negative-type pseudometric, a metric unless `n = 2k` with `k` even, where `d₀(A, B) = 0` iff `B ∈ {A, [2k] ∖ A}`;
`Cq(d₀) = 1` and `∑_E d₀ = (s²/4) C(n, k−1)`; hence `SDP(J(n,k)) = κ_m(J(n,k)) = (s²/4) C(n, k−1)`. -/
def stmt_thm_polytabloid_1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n →
    (polyG n k).PosSemidef ∧ (∀ A, polyG n k A A = 1) ∧
    (∀ S : Finset (Fin n), S.card = k - 1 → ∀ B,
      ∑ T ∈ univ.filter (fun T : {T : Finset (Fin n) // T.card = k} => S ⊆ T.1), polyG n k T B = 0) ∧
    IsPseudometric (polyD n k) ∧ IsNegType (polyD n k) ∧
    (∀ A B, polyD n k A B = 0 ↔ (A = B ∨ (n = 2 * k ∧ Even k ∧ B.1 = A.1ᶜ))) ∧
    capacity (polyD n k) = 1 ∧
    edgeSum (johnson n k) (polyD n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    sdp (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    kappaM (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ)

/-- **Theorem 6.1(2)**, the parts not involving CAT(0) spaces: for `k ≥ 2` and (a) `n − k ≥ 5`, `n ≥ 2k + 2`, or
(b) `n = 2k + 1` with `k ≥ 5` odd or `k ≥ 6` even, or (c) `n = 2k` with `k = 2` or `k ≥ 6` even, the positive values
of `d₀` satisfy `d_max ≤ √2 d_min`, and `κ_{P,neg}(J(n,k)) = κ_P(J(n,k)) = SDP(J(n,k)) = κ_m(J(n,k)) =
(s²/4) C(n, k−1)`. (The CAT(0) realization, through Theorem 2.2(1), is not stated.) -/
def stmt_thm_polytabloid_2_P : Prop :=
  ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n →
    ((5 ≤ n - k ∧ 2 * k + 2 ≤ n) ∨ (n = 2 * k + 1 ∧ ((5 ≤ k ∧ Odd k) ∨ (6 ≤ k ∧ Even k))) ∨
      (n = 2 * k ∧ (k = 2 ∨ (6 ≤ k ∧ Even k)))) →
    (∀ A B A' B', 0 < polyD n k A' B' → polyD n k A B ≤ Real.sqrt 2 * polyD n k A' B') ∧
    kappaPneg (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    kappaP (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    sdp (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    kappaM (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ)

end PtolCAT0
