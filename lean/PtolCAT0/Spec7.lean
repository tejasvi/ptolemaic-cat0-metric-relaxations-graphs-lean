import PtolCAT0.Spec

/-!
# Lean statements: Johnson graphs (Section 6) — Theorem 6.5 (divisibility obstructions), the `κ_P` form of
Lemma 6.2 (maximal-clique KKT bound), Theorem 6.6 (two-prime separation, `L` and `κ_P` parts),
Proposition 6.7 (`J(10,4)`, `J(11,4)`), and Corollary 6.13 (`J(9,4)`, `L` and `κ_P` parts)
-/

namespace PtolCAT0

open Finset

/-- The Johnson graph `J(n,k)` on the `k`-subsets of `{0, …, n−1}`: `A ∼ B` iff `|A ∖ B| = |B ∖ A| = 1`. -/
def johnson (n k : ℕ) : SimpleGraph {T : Finset (Fin n) // T.card = k} where
  Adj A B := (A.1 \ B.1).card = 1 ∧ (B.1 \ A.1).card = 1

instance (n k : ℕ) : DecidableRel (johnson n k).Adj := fun A B =>
  inferInstanceAs (Decidable ((A.1 \ B.1).card = 1 ∧ (B.1 \ A.1).card = 1))

/-- `π` gives every `(k−1)`-subset clique `K_S = {T : S ⊂ T}` of `J(n,k)` the same profile `(m_1, m_2, m_3)`. -/
def JohnsonProfile (n k : ℕ) (π : {T : Finset (Fin n) // T.card = k} → Fin 3) (m : Fin 3 → ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = k - 1 → ∀ c, (univ.filter fun T : {T : Finset (Fin n) // T.card = k} =>
    S ⊆ T.1 ∧ π T = c).card = m c

/-- `L(n,k) = lcm_{0 ≤ r ≤ k−2} (k−r)/gcd(k−r, C(n−r, k−1−r))` (`= 1` for `k = 1`). -/
def lcmL (n k : ℕ) : ℕ :=
  (range (k - 1)).lcm fun r => (k - r) / Nat.gcd (k - r) (Nat.choose (n - r) (k - 1 - r))

/-- **Theorem 6.5(1)** (`thm:divisibility`): for `1 ≤ k ≤ n/2` and `s = n − k + 1`: `L(n,k) ∣ s`; every map giving all
`(k−1)`-subset cliques the same profile `(m_1, m_2, m_3)` has `L(n,k) ∣ m_c`; and the conditions `L(n,k) ∣ m_c` allow
no balanced profile (`m_1 + m_2 + m_3 = s`, `0 ≤ m_c ≤ ⌊s/2⌋`) iff `L(n,k) = s`. -/
def stmt_thm_divisibility_1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n →
    lcmL n k ∣ n - k + 1 ∧
    (∀ π m, JohnsonProfile n k π m → ∀ c, lcmL n k ∣ m c) ∧
    ((¬ ∃ m : Fin 3 → ℕ, ∑ c, m c = n - k + 1 ∧ (∀ c, m c ≤ (n - k + 1) / 2) ∧ ∀ c, lcmL n k ∣ m c) ↔
      lcmL n k = n - k + 1)

/-- **Theorem 6.5(3)**: for every `k ≥ 3` and every divisor `s` of `lcm(1, …, k)` with `s ≥ max(6, k+1)`,
`n := s + k − 1` satisfies `k ≤ n/2`, `n − k ≥ 5` and `L(n,k) = s`. -/
def stmt_thm_divisibility_3 : Prop :=
  ∀ k s : ℕ, 3 ≤ k → s ∣ (Icc 1 k).lcm id → max 6 (k + 1) ≤ s →
    2 * k ≤ s + k - 1 ∧ 5 ≤ s + k - 1 - k ∧ lcmL (s + k - 1) k = s

/-- **Lemma 6.2** (`lem:kjnk_kkt`), Ptolemaic form: for `1 ≤ k ≤ n/2` with `n − k ≥ 5` and `s = n − k + 1`,
`κ_P(J(n,k)) = κ_m(J(n,k)) = (s²/4) C(n, k−1)`. (The paper's metric, `d₂ = s/(2(s−1))` on edges and `d₂/√2` on
non-edges, is Ptolemaic because its aspect ratio is `√2`.) -/
def stmt_lem_kjnk_kkt_P : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → 5 ≤ n - k →
    kappaP (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    kappaM (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ)

/-- **Theorem 6.5(2)**, the `L` and `κ_P` parts: if `n − k ≥ 5`, `k ≤ n/2` and `L(n,k) = s`, then
`L(J(n,k)) < (s²/4) C(n, k−1) = κ_P(J(n,k)) = κ_m(J(n,k))`. -/
def stmt_thm_divisibility_2_LP : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → 5 ≤ n - k → lcmL n k = n - k + 1 →
    tripodL (johnson n k) < ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    kappaP (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    kappaM (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ)

/-- **Theorem 6.6** (`thm:twoprime`), the `L` and `κ_P` parts: for primes `2 ≤ q < p`, `n = pq + p − 1`,
`L(J(n,p)) < (p²q²/4) C(n, p−1) = κ_P(J(n,p)) = κ_m(J(n,p))`. -/
def stmt_thm_twoprime_LP : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    tripodL (johnson (p * q + p - 1) p) < ((p * q : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (p * q + p - 1) (p - 1) : ℝ) ∧
    kappaP (johnson (p * q + p - 1) p) = ((p * q : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (p * q + p - 1) (p - 1) : ℝ) ∧
    kappaM (johnson (p * q + p - 1) p) = ((p * q : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (p * q + p - 1) (p - 1) : ℝ)

/-- **Proposition 6.7** (`prop:j104_j114`), the `MAXCUT`, `L`, `κ_P`, `κ_m` values:
`L(J(10,4)) = κ_P(J(10,4)) = κ_m(J(10,4)) = 1470` and
`MAXCUT(J(11,4)) = L(J(11,4)) = κ_P(J(11,4)) = κ_m(J(11,4)) = 2640`. -/
def stmt_prop_j104_j114 : Prop :=
  (tripodL (johnson 10 4) = 1470 ∧ kappaP (johnson 10 4) = 1470 ∧ kappaM (johnson 10 4) = 1470) ∧
  (maxcut (johnson 11 4) = 2640 ∧ tripodL (johnson 11 4) = 2640 ∧ kappaP (johnson 11 4) = 2640 ∧
    kappaM (johnson 11 4) = 2640)

/-- **Corollary 6.13** (`cor:j94`), the `L`, `κ_P`, `κ_m` parts: `L(J(9,4)) < 756 = κ_P(J(9,4)) = κ_m(J(9,4))`. -/
def stmt_cor_j94_LP : Prop :=
  tripodL (johnson 9 4) < 756 ∧ kappaP (johnson 9 4) = 756 ∧ kappaM (johnson 9 4) = 756

end PtolCAT0
