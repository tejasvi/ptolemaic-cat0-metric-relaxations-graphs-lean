import PtolCAT0.Spec2
import PtolCAT0.Spec9

/-!
# Lean statements: Lemma 6.10, Theorem 6.11 and Remark 6.12 (the `J(7,3)` and `J(8,4)` gaps), and the consequences
for Theorem 6.3 ("only if") and Theorem 6.9(3) (`n = 7`)

* `stmt_lem_lk6_quant` (**Lemma 6.10**, `lem:lk6_quant`, l.956–961): quantitative `1`-Lipschitz stability on
  `Λ(K_6) = J(6,2)` for Ptolemaic pseudometrics of capacity `≤ 1`.
* `stmt_j73_sts` (the finite claim in the proof of **Theorem 6.11**, l.1028): in a map `V(J(7,3)) → {1,2,3}` giving
  every pair-clique the ordered profile `(2,2,1)`, colour `3` is a Steiner triple system `STS(7)`; for no `STS(7)` `F`
  do colours `1, 2` split every `4`-set `K_ab ∖ F` as `(2,2)`; hence no such map exists. (The count of `30` Fano
  planes, cited from Cayley, is not used and not stated.)
* `stmt_thm_j73_gap` (**Theorem 6.11**, `thm:j73_gap`, l.1001–1009).
* `stmt_rem_jk4` (**Remark 6.12**, l.1037–1039).
* `stmt_thm_all_jnk_onlyif` (**Theorem 6.3**, `thm:all_jnk`, l.815–821, the "only if" direction for `κ_P`, `SDP`,
  `κ_m`, with the exceptional bounds and `κ ≤ κ_P`) and `stmt_thm_all_jnk_iff_P` (the equivalence, with the "if"
  direction `stmt_thm_all_jnk_P` of `Spec10.lean`).
* `stmt_thm_jn3_seven` (**Theorem 6.9(3)**, `thm:jn3`, l.931–934, the case `n = 7`).

`κ(G)` is `kappaCAT G` (`PtolCAT0.Spec2`). `E(K_6)` is the vertex type `{e : Finset (Fin 6) // e.card = 2}` of
`J(6,2) = Λ(K_6)`, and the vertex star `K_v = {e : v ∈ e}` of `K_6` is `starK6 v`.
-/

namespace PtolCAT0

open Finset

/-- The vertex star `K_v = {e ∈ E(K_6) : v ∈ e}`, a `5`-clique of `Λ(K_6) = J(6,2)`. -/
def starK6 (v : Fin 6) : Finset {e : Finset (Fin 6) // e.card = 2} := univ.filter fun e => v ∈ e.1

/-- **Lemma 6.10** (`lem:lk6_quant`). Let `d` be a Ptolemaic pseudometric on `E(K_6) = V(Λ(K_6))` with `Cq(d) ≤ 1`,
`δ_v = 25/4 − ∑_{E(K_v)} d` the defect of the vertex star `K_v ≅ K_5`, and `D_Λ = 75/2 − ∑_{E(Λ(K_6))} d`. Then
`δ_v ≥ 0`, `D_Λ = ∑_v δ_v ≥ 0`, and for distinct `u, v ∈ [6]` and every `1`-Lipschitz `f : E(K_6) → ℝ`,
`|∑_{K_u} f − ∑_{K_v} f| ≤ (9√3 + (25/2)√6)/(3√(6√2 − 8)) · √D_Λ + (3 + 2√2 + 5/(3√(6√2 − 8))) D_Λ`. -/
def stmt_lem_lk6_quant : Prop :=
  ∀ d : {e : Finset (Fin 6) // e.card = 2} → {e : Finset (Fin 6) // e.card = 2} → ℝ,
    IsPseudometric d → IsPtolemaic d → capacity d ≤ 1 →
      (∀ v, 0 ≤ 25 / 4 - (∑ e ∈ starK6 v, ∑ f ∈ starK6 v, d e f) / 2) ∧
      75 / 2 - edgeSum (johnson 6 2) d = ∑ v, (25 / 4 - (∑ e ∈ starK6 v, ∑ f ∈ starK6 v, d e f) / 2) ∧
      0 ≤ 75 / 2 - edgeSum (johnson 6 2) d ∧
      ∀ u v : Fin 6, u ≠ v → ∀ f : {e : Finset (Fin 6) // e.card = 2} → ℝ, (∀ x y, |f x - f y| ≤ d x y) →
        |∑ e ∈ starK6 u, f e - ∑ e ∈ starK6 v, f e| ≤
          1 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8)) * (9 * Real.sqrt 3 + 25 / 2 * Real.sqrt 6) *
              Real.sqrt (75 / 2 - edgeSum (johnson 6 2) d) +
            (3 + 2 * Real.sqrt 2 + 5 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8))) * (75 / 2 - edgeSum (johnson 6 2) d)

/-- `F` is a Steiner triple system `STS(7)` on `{0, …, 6}`: every pair lies in exactly one triple of `F`. -/
def IsSTS7 (F : Finset {T : Finset (Fin 7) // T.card = 3}) : Prop :=
  ∀ a b : Fin 7, a ≠ b → ∃! T, T ∈ F ∧ a ∈ T.1 ∧ b ∈ T.1

/-- The finite claim in the proof of **Theorem 6.11**: (1) if `π : V(J(7,3)) → {1,2,3}` gives every pair-clique
`K_ab` the ordered profile `(2,2,1)`, colour `3` is an `STS(7)`; (2) for no `STS(7)` `F` is there a `2`-colouring of the
triples outside `F` splitting every `4`-set `K_ab ∖ F` as `(2,2)`; (3) hence no such `π` exists. -/
def stmt_j73_sts : Prop :=
  (∀ π : {T : Finset (Fin 7) // T.card = 3} → Fin 3, JohnsonProfile 7 3 π ![2, 2, 1] →
    IsSTS7 (univ.filter fun T => π T = 2)) ∧
  (∀ F, IsSTS7 F → ¬ ∃ p : {T : Finset (Fin 7) // T.card = 3} → Bool, ∀ a b : Fin 7, a ≠ b →
    (univ.filter fun T => T ∉ F ∧ a ∈ T.1 ∧ b ∈ T.1 ∧ p T = true).card = 2 ∧
    (univ.filter fun T => T ∉ F ∧ a ∈ T.1 ∧ b ∈ T.1 ∧ p T = false).card = 2) ∧
  ∀ π : {T : Finset (Fin 7) // T.card = 3} → Fin 3, ¬ JohnsonProfile 7 3 π ![2, 2, 1]

/-- **Theorem 6.11** (`thm:j73_gap`):
`κ(J(7,3)) ≤ κ_P(J(7,3)) ≤ 525/4 − 1/45000 < 525/4 = SDP(J(7,3)) = κ_m(J(7,3))` and
`κ(J(8,4)) ≤ κ_P(J(8,4)) ≤ 350 − 1/16875 < 350 = SDP(J(8,4)) = κ_m(J(8,4))`. -/
def stmt_thm_j73_gap : Prop :=
  (kappaCAT (johnson 7 3) ≤ kappaP (johnson 7 3) ∧ kappaP (johnson 7 3) ≤ 525 / 4 - 1 / 45000 ∧
    (525 / 4 - 1 / 45000 : ℝ) < 525 / 4 ∧ sdp (johnson 7 3) = 525 / 4 ∧ kappaM (johnson 7 3) = 525 / 4) ∧
  (kappaCAT (johnson 8 4) ≤ kappaP (johnson 8 4) ∧ kappaP (johnson 8 4) ≤ 350 - 1 / 16875 ∧
    (350 - 1 / 16875 : ℝ) < 350 ∧ sdp (johnson 8 4) = 350 ∧ kappaM (johnson 8 4) = 350)

/-- **Remark 6.12**: (1) `κ_P(J(k+4,k)) ≤ (25/4 − 1/945000) C(k+4, k−1)` for `k ≥ 3`; (2) for `k ≥ 5`, the
`K_{k+1}`-clique bound of `J(k+4,k) ≅ J(k+4,4)` is strictly smaller: `SDP, κ_m ≤ ((k+1)²/4) C(k+4,3) <
(25/4) C(k+4,k−1)`; (3) for `k = 1, 2`, `L = κ_P = SDP = (25/4) C(k+4,k−1)`; (4) hence, among `J(k+4,k)`, `k ≥ 1`,
exactly `k = 3, 4` have `κ_P < SDP = (25/4) C(k+4,k−1)`. -/
def stmt_rem_jk4 : Prop :=
  (∀ k : ℕ, 3 ≤ k →
    kappaP (johnson (k + 4) k) ≤ (25 / 4 - 1 / 945000) * (Nat.choose (k + 4) (k - 1) : ℝ)) ∧
  (∀ k : ℕ, 5 ≤ k →
    sdp (johnson (k + 4) k) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (k + 4) 3 : ℝ) ∧
    kappaM (johnson (k + 4) k) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (k + 4) 3 : ℝ) ∧
    ((k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (k + 4) 3 : ℝ) < 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ)) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    tripodL (johnson (k + 4) k) = 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ) ∧
    kappaP (johnson (k + 4) k) = 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ) ∧
    sdp (johnson (k + 4) k) = 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ)) ∧
  ∀ k : ℕ, 1 ≤ k →
    ((kappaP (johnson (k + 4) k) < 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ) ∧
      sdp (johnson (k + 4) k) = 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ)) ↔ (k = 3 ∨ k = 4))

/-- **Theorem 6.3** (`thm:all_jnk`), the "only if" direction for `κ_P`, `SDP` and `κ_m`: for `1 ≤ k ≤ n − 1`, with
`k' = min(k, n − k)` and `s = n − k' + 1`, if `(n, k') ∈ {(7,3), (8,4)}` then `κ(J(n,k)) ≤ κ_P(J(n,k))`,
`κ_P(J(n,k)) ≤ 525/4 − 1/45000` (for `n = 7`), resp. `≤ 350 − 1/16875` (for `n = 8`), and
`κ_P(J(n,k)) < SDP(J(n,k)) = κ_m(J(n,k)) = (s²/4) C(n, k' − 1)`. -/
def stmt_thm_all_jnk_onlyif : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n - 1 → ((n = 7 ∧ min k (n - k) = 3) ∨ (n = 8 ∧ min k (n - k) = 4)) →
    kappaCAT (johnson n k) ≤ kappaP (johnson n k) ∧
    (n = 7 → kappaP (johnson n k) ≤ 525 / 4 - 1 / 45000) ∧
    (n = 8 → kappaP (johnson n k) ≤ 350 - 1 / 16875) ∧
    kappaP (johnson n k) < ((n - min k (n - k) + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (min k (n - k) - 1) : ℝ) ∧
    sdp (johnson n k) = ((n - min k (n - k) + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (min k (n - k) - 1) : ℝ) ∧
    kappaM (johnson n k) = ((n - min k (n - k) + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (min k (n - k) - 1) : ℝ)

/-- **Theorem 6.3** (`thm:all_jnk`), the equivalence for `κ_P`, `SDP` and `κ_m`: for `1 ≤ k ≤ n − 1`,
`κ_P(J(n,k)) = SDP(J(n,k)) = κ_m(J(n,k)) = (s²/4) C(n, k' − 1)` iff `(n, k') ∉ {(7,3), (8,4)}`. -/
def stmt_thm_all_jnk_iff_P : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n - 1 →
    ((kappaP (johnson n k) = ((n - min k (n - k) + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (min k (n - k) - 1) : ℝ) ∧
      sdp (johnson n k) = ((n - min k (n - k) + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (min k (n - k) - 1) : ℝ) ∧
      kappaM (johnson n k) = ((n - min k (n - k) + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (min k (n - k) - 1) : ℝ)) ↔
      ¬ ((n = 7 ∧ min k (n - k) = 3) ∨ (n = 8 ∧ min k (n - k) = 4)))

/-- **Theorem 6.9(3)** (`thm:jn3`), the case `n = 7`:
`κ(J(7,3)) ≤ κ_P(J(7,3)) ≤ 525/4 − 1/45000 < 525/4 = SDP(J(7,3)) = κ_m(J(7,3)) = B(7)`. -/
def stmt_thm_jn3_seven : Prop :=
  kappaCAT (johnson 7 3) ≤ kappaP (johnson 7 3) ∧ kappaP (johnson 7 3) ≤ 525 / 4 - 1 / 45000 ∧
    (525 / 4 - 1 / 45000 : ℝ) < 525 / 4 ∧ sdp (johnson 7 3) = 525 / 4 ∧ kappaM (johnson 7 3) = 525 / 4 ∧
    bJ3 7 = 525 / 4

end PtolCAT0
