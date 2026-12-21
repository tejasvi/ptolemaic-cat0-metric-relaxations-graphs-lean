import PtolCAT0.Spec8

/-!
# Lean statements: Theorem 6.3 (Johnson graphs), the `κ_P`, `SDP`, `κ_m` form of the "if" direction; Lemma 4.4
(girth-`≥ 4` hypergraphs), the `κ_P` form
-/

namespace PtolCAT0

open Finset

/-- **Theorem 6.3** (`thm:all_jnk`), the "if" direction for `κ_P`, `SDP` and `κ_m`: for `1 ≤ k ≤ n − 1`, with
`k' = min(k, n − k)` and `s = n − k' + 1`, if `(n, k') ∉ {(7,3), (8,4)}` then
`κ_P(J(n,k)) = SDP(J(n,k)) = κ_m(J(n,k)) = (s²/4) C(n, k' − 1)`. (The `κ` value and the "only if" direction, which
rests on the computer-assisted Theorem 6.11, are not stated.) -/
def stmt_thm_all_jnk_P : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n - 1 → ¬ ((n = 7 ∧ min k (n - k) = 3) ∨ (n = 8 ∧ min k (n - k) = 4)) →
    kappaP (johnson n k) = ((n - min k (n - k) + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (min k (n - k) - 1) : ℝ) ∧
    sdp (johnson n k) = ((n - min k (n - k) + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (min k (n - k) - 1) : ℝ) ∧
    kappaM (johnson n k) = ((n - min k (n - k) + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (min k (n - k) - 1) : ℝ)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The clique expansion `G(𝓗)` of a hypergraph with hyperedges `E a`: `u ∼ v` iff `u ≠ v` lie in a common hyperedge. -/
def cliqueExpansion {t : ℕ} (E : Fin t → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ a, u ∈ E a ∧ v ∈ E a

instance {t : ℕ} (E : Fin t → Finset V) : DecidableRel (cliqueExpansion E).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ a, u ∈ E a ∧ v ∈ E a))

/-- **Lemma 4.4** (`lem:girth4`), Ptolemaic form: for a nonempty linear `s`-uniform hypergraph (`t ≥ 1` hyperedges of
size `s ≥ 7`, any two distinct sharing at most one vertex) of girth `≥ 4` (no `3`-cycle: no three distinct
hyperedges pairwise meeting in three distinct vertices) without isolated vertices,
`κ_P(G(𝓗)) = κ_m(G(𝓗)) = (s²/4) t`. (The CAT(0) realization through the cubical complex `K_{G(𝓗)}(ρ)`, and hence
the `κ` value, is not stated; the paper's metric is Ptolemaic because its aspect ratio is `√2`. The value of `κ_m`
follows from `κ_P ≤ κ_m ≤ (s²/4) t`, Lemma 1.1.) -/
def stmt_lem_girth4_P : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s t : ℕ) (E : Fin t → Finset V), 7 ≤ s → 1 ≤ t →
    (∀ a, (E a).card = s) → (∀ a b, a ≠ b → (E a ∩ E b).card ≤ 1) →
    (∀ a b c : Fin t, a ≠ b → b ≠ c → a ≠ c → ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
      ¬ (x ∈ E a ∧ x ∈ E b ∧ y ∈ E b ∧ y ∈ E c ∧ z ∈ E c ∧ z ∈ E a)) →
    (∀ v, ∃ a, v ∈ E a) →
    kappaP (cliqueExpansion E) = (s : ℝ) ^ 2 / 4 * t ∧ kappaM (cliqueExpansion E) = (s : ℝ) ^ 2 / 4 * t

end PtolCAT0
