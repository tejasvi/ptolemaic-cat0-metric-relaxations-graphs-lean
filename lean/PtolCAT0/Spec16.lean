import PtolCAT0.Spec

/-!
# Lean statements: Theorem 4.6, the failure of (3) for `s ≥ 7` and the equivalence (1) ⇔ (3)

Theorem 4.6 (`thm:dichotomy`, l.509–516) for the Ptolemaic relaxation `κ_P`: for an integer `s ≥ 2`,

(1) `s ∈ {2, 3, 4}`, and
(3) for every finite simple graph `G` whose edge set partitions into `t ≥ 1` cliques of size `s`,
    `κ_P(G) = (s²/4) t` implies `L(G) = (s²/4) t`,

are equivalent. The implication (1) ⇒ (3) is `stmt_thm_dichotomy_small` (`Spec6.lean`), and the failure of (3) for
`s ∈ {5, 6}` is `stmt_thm_dichotomy_fail56` (`Spec12.lean`).

* `stmt_thm_dichotomy_fail_ge7`: the failure of (3) for every `s ≥ 7`. Only the existence of some `K_s`-decomposed
  graph with `κ_P(G) = (s²/4) t` and `L(G) < (s²/4) t` is claimed; connectivity is not claimed, since (3) quantifies
  over all such graphs. (The paper's connected witnesses of Proposition 4.5(2), with `κ`, `κ_tree`, `κ_Hilb`, `κ_ℍ`,
  are not stated here.)
* `stmt_thm_dichotomy_13`: (1) ⇔ (3) for every `s ≥ 2`.
-/

namespace PtolCAT0

/-- **Theorem 4.6** (`thm:dichotomy`), the failure of (3) for `s ≥ 7`: for every integer `s ≥ 7` there is a finite
simple graph whose edge set partitions into `t ≥ 1` cliques of size `s` with `κ_P(G) = (s²/4) t` but
`L(G) < (s²/4) t`. (Connectivity is not claimed.) -/
def stmt_thm_dichotomy_fail_ge7 : Prop :=
  ∀ s : ℕ, 7 ≤ s →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (t : ℕ)
      (K : Fin t → Finset V), 1 ≤ t ∧ IsCliqueDecomp G s t K ∧
      kappaP G = (s : ℝ) ^ 2 / 4 * t ∧ tripodL G < (s : ℝ) ^ 2 / 4 * t

/-- **Theorem 4.6** (`thm:dichotomy`), the equivalence (1) ⇔ (3) for `κ_P`: for every integer `s ≥ 2`,
`s ∈ {2, 3, 4}` if and only if, for every finite simple graph `G` whose edge set partitions into `t ≥ 1` cliques of
size `s`, `κ_P(G) = (s²/4) t` implies `L(G) = (s²/4) t`. -/
def stmt_thm_dichotomy_13 : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    ((s = 2 ∨ s = 3 ∨ s = 4) ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
        (K : Fin t → Finset V), 1 ≤ t → IsCliqueDecomp G s t K →
          kappaP G = (s : ℝ) ^ 2 / 4 * t → tripodL G = (s : ℝ) ^ 2 / 4 * t)

end PtolCAT0
