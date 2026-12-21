import PtolCAT0.Spec7
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Lean statements: Proposition 4.5(1) (the `s = 5` counterexample) and Theorem 4.6, the failure of (3) for
`s ∈ {5, 6}`, in the `L`, `κ_P`, `κ_m` form
-/

namespace PtolCAT0

open Finset

/-- The line graph `Λ(X)` on the edges of `X`: distinct edges are adjacent iff they share an endpoint. -/
def lineGraphOf {W : Type*} [DecidableEq W] (X : SimpleGraph W) : SimpleGraph {e : Sym2 W // e ∈ X.edgeSet} where
  Adj e f := e ≠ f ∧ ∃ v, v ∈ e.1 ∧ v ∈ f.1

instance {W : Type*} [Fintype W] [DecidableEq W] (X : SimpleGraph W) : DecidableRel (lineGraphOf X).Adj :=
  fun e f => inferInstanceAs (Decidable (e ≠ f ∧ ∃ v, v ∈ e.1 ∧ v ∈ f.1))

/-- **Proposition 4.5(1)** (`prop:counterex`), the parts not involving trees, Hilbert or hyperbolic spaces or `κ`:
there is a connected triangle-free `5`-regular graph `X_5` on `76` vertices whose line graph `G_5 = Λ(X_5)` (`76`
cliques of size `5`, the vertex stars) satisfies `L(G_5) < (25/4)·76 = 475 = κ_P(G_5) = κ_m(G_5)` (the value of `κ_m`
follows from `κ_P ≤ κ_m ≤ 475`, Lemma 1.1). -/
def stmt_prop_counterex5_P : Prop :=
  ∃ (X : SimpleGraph (Fin 76)) (_ : DecidableRel X.Adj), X.Connected ∧ X.CliqueFree 3 ∧ (∀ v, X.degree v = 5) ∧
    tripodL (lineGraphOf X) < 475 ∧ kappaP (lineGraphOf X) = 475 ∧ kappaM (lineGraphOf X) = 475

/-- **Theorem 4.6** (`thm:dichotomy`), the failure of (3) for `s ∈ {5, 6}`: for `s = 5` and `s = 6` there is a connected
finite simple graph whose edge set partitions into `t ≥ 1` cliques of size `s` with `κ_P(G) = (s²/4) t` but
`L(G) < (s²/4) t` (witnesses `Λ(X_5)` and `J(8,3)`). -/
def stmt_thm_dichotomy_fail56 : Prop :=
  ∀ s : ℕ, s = 5 ∨ s = 6 →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (t : ℕ)
      (K : Fin t → Finset V), 1 ≤ t ∧ IsCliqueDecomp G s t K ∧ G.Connected ∧
      kappaP G = (s : ℝ) ^ 2 / 4 * t ∧ tripodL G < (s : ℝ) ^ 2 / 4 * t

end PtolCAT0
