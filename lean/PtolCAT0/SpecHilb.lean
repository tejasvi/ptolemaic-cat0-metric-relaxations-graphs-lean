import PtolCAT0.Spec6
import PtolCAT0.Spec9
import PtolCAT0.Spec12

/-!
# Lean statements: the real-Hilbert-space parts of Lemma 4.1, Theorem 4.2(2), Proposition 4.5 and Section 6

`κ_Hilb(G)` is `kappaHilb G` (`PtolCAT0.Spec`): the relaxation over pseudometrics induced by maps into `ℝ^n`, `n ∈ ℕ`
(a finite configuration in a real Hilbert space spans a finite-dimensional subspace).

* `stmt_lem_snt_hilb` (**Lemma 4.1**, `lem:snt`, l.390–392, the Hilbert-space part): every real Hilbert space has strict
  negative type (`IsStrictNegType`, `PtolCAT0.Spec6`).
* `stmt_thm_sntks_hilb` (**Theorem 4.2(2)**, `thm:sntks`, l.408–421, the equivalence (iii) ⇔ (i)): for a graph without
  isolated vertices whose edges partition into `t ≥ 1` cliques of size `s ≥ 2`, `κ_Hilb(G) = (s²/4) t` iff
  `L(G) = (s²/4) t`. Together with `stmt_thm_sntks_L` ((i) ⇔ (v) ⇔ (vi)), this adds (iii) to the equivalence.
* The `κ_Hilb` entries:
  - of **Proposition 4.5(1)** and **(2)** (`prop:counterex`, l.490–494): restated with the `L`, `κ_P`, `κ_m` parts of
    `stmt_prop_counterex5_P` and `stmt_prop_counterex_ge7_P` for the same witness;
  - of **Theorem 6.5(2)** (`thm:divisibility`, l.844–853);
  - of **Theorem 6.6** (`thm:twoprime`, l.867–874);
  - of **Proposition 6.7** (`prop:j104_j114`, l.888–893);
  - of **Theorem 6.9(2)** and the case `n = 8` of **(3)** (`thm:jn3`, l.922–934);
  - of **Corollary 6.13** (`cor:j94`, l.1041–1047).

The real-tree, hyperbolic and CAT(0) parts (`κ_tree`, `κ_ℍ`, `κ`) of these results are not stated.
-/

namespace PtolCAT0

open Finset

/-- **Lemma 4.1** (`lem:snt`), the Hilbert-space part: every real Hilbert space has strict negative type. -/
def stmt_lem_snt_hilb : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E], IsStrictNegType E

/-- **Theorem 4.2(2)** (`thm:sntks`), (iii) ⇔ (i): for a finite graph `G` without isolated vertices whose edges
partition into `t ≥ 1` cliques `K_a` of size `s ≥ 2`, `κ_Hilb(G) = (s²/4) t` if and only if `L(G) = (s²/4) t`. -/
def stmt_thm_sntks_hilb : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ) (K : Fin t → Finset V),
    2 ≤ s → 1 ≤ t → IsCliqueDecomp G s t K → (∀ v, ∃ u, G.Adj v u) →
      (kappaHilb G = (s : ℝ) ^ 2 / 4 * t ↔ tripodL G = (s : ℝ) ^ 2 / 4 * t)

/-- **Proposition 4.5(1)** (`prop:counterex`), the `L`, `κ_Hilb`, `κ_P`, `κ_m` parts: there is a connected triangle-free
`5`-regular graph `X_5` on `76` vertices whose line graph `G_5 = Λ(X_5)` satisfies
`L(G_5), κ_Hilb(G_5) < 475 = κ_P(G_5) = κ_m(G_5)`. -/
def stmt_prop_counterex5_hilb : Prop :=
  ∃ (X : SimpleGraph (Fin 76)) (_ : DecidableRel X.Adj), X.Connected ∧ X.CliqueFree 3 ∧ (∀ v, X.degree v = 5) ∧
    tripodL (lineGraphOf X) < 475 ∧ kappaHilb (lineGraphOf X) < 475 ∧ kappaP (lineGraphOf X) = 475 ∧
    kappaM (lineGraphOf X) = 475

/-- **Proposition 4.5(2)** (`prop:counterex`), the `L`, `κ_Hilb`, `κ_P`, `κ_m` parts: for every integer `s ≥ 7` there is
a connected finite simple graph whose edge set partitions into `t ≥ 1` cliques of size `s` with
`L(G), κ_Hilb(G) < (s²/4) t = κ_P(G) = κ_m(G)`. -/
def stmt_prop_counterex_ge7_hilb : Prop :=
  ∀ s : ℕ, 7 ≤ s →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (t : ℕ)
      (K : Fin t → Finset V), 1 ≤ t ∧ IsCliqueDecomp G s t K ∧ G.Connected ∧
      tripodL G < (s : ℝ) ^ 2 / 4 * t ∧ kappaHilb G < (s : ℝ) ^ 2 / 4 * t ∧
      kappaP G = (s : ℝ) ^ 2 / 4 * t ∧ kappaM G = (s : ℝ) ^ 2 / 4 * t

/-- **Theorem 6.5(2)** (`thm:divisibility`), the `κ_Hilb` part: for `1 ≤ k ≤ n/2`, `s = n − k + 1`, `n − k ≥ 5` and
`L(n,k) = s`, `κ_Hilb(J(n,k)) < (s²/4) C(n, k−1)`. -/
def stmt_thm_divisibility_2_hilb : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → 5 ≤ n - k → lcmL n k = n - k + 1 →
    kappaHilb (johnson n k) < ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ)

/-- **Theorem 6.6** (`thm:twoprime`), the `κ_Hilb` part: for primes `2 ≤ q < p` and `n = pq + p − 1`,
`κ_Hilb(J(n,p)) < (p²q²/4) C(n, p−1)`. -/
def stmt_thm_twoprime_hilb : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    kappaHilb (johnson (p * q + p - 1) p) < ((p * q : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (p * q + p - 1) (p - 1) : ℝ)

/-- **Proposition 6.7** (`prop:j104_j114`), the `κ_Hilb` values: `κ_Hilb(J(10,4)) = 1470` and
`κ_Hilb(J(11,4)) = 2640`. -/
def stmt_prop_j104_j114_hilb : Prop :=
  kappaHilb (johnson 10 4) = 1470 ∧ kappaHilb (johnson 11 4) = 2640

/-- **Theorem 6.9(2)** (`thm:jn3`), the `κ_Hilb` part: `κ_Hilb(J(n,3)) = B(n)` for `n ∈ {6} ∪ {n ≥ 9}`. -/
def stmt_thm_jn3_main_hilb : Prop :=
  ∀ n : ℕ, n = 6 ∨ 9 ≤ n → kappaHilb (johnson n 3) = bJ3 n

/-- **Theorem 6.9(3)** (`thm:jn3`), the case `n = 8`, the `κ_Hilb` part: `κ_Hilb(J(8,3)) < 252`. -/
def stmt_thm_jn3_eight_hilb : Prop :=
  kappaHilb (johnson 8 3) < 252

/-- **Corollary 6.13** (`cor:j94`), the `κ_Hilb` part: `κ_Hilb(J(9,4)) < 756`. -/
def stmt_cor_j94_hilb : Prop :=
  kappaHilb (johnson 9 4) < 756

end PtolCAT0
