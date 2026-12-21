import PtolCAT0.Spec

/-!
# Lean statements: Theorem 5.5(1) (anchored linear defect bound)
-/

namespace PtolCAT0

open Finset

/-- Vertices of the negation/anchor gadget `A_0 = K_{3,3,3,3} ∪ {Q_0}`: the twelve vertices `(r, a)` of
`K_{3,3,3,3}` (`r ∈ {0,1,2,3}`, `a ∈ ℤ_3`) and two fresh vertices `u`, `w`. -/
abbrev GadgetV := (Fin 4 × ZMod 3) ⊕ Fin 2

/-- The ten cliques of `A_0`: `L(a, b) = {(0,a), (1,b), (2,a+b), (3,a+2b)}` for `(a, b) ∈ ℤ_3²` (`inl (a, b)`), and
`Q_0 = {(0,0), (0,1), u, w}` (`inr ()`). -/
def gadgetClique : (ZMod 3 × ZMod 3) ⊕ Unit → Finset GadgetV
  | Sum.inl (a, b) => {Sum.inl (0, a), Sum.inl (1, b), Sum.inl (2, a + b), Sum.inl (3, a + 2 * b)}
  | Sum.inr () => {Sum.inl (0, 0), Sum.inl (0, 1), Sum.inr 0, Sum.inr 1}

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `β_4(G)`: the minimum, over maps `π : V → {0,1}`, of the number of cliques of the decomposition that `π` does not
split `(2,2)`. -/
noncomputable def beta4 {t : ℕ} (K : Fin t → Finset V) : ℕ :=
  sInf (Set.range fun p : V → Bool => (univ.filter fun a => ((K a).filter fun v => p v = true).card ≠ 2).card)

/-- **Theorem 5.5(1)** (`thm:apx`): let the edges of a finite simple graph `G` partition into `t ≥ 1` cliques
`K_1, …, K_t` of size `4`, and suppose `G` contains `m ≥ 1` pairwise clique-disjoint copies `A_0^{(1)}, …, A_0^{(m)}`
of the gadget `A_0`, each formed from `10` cliques of the partition (copy `r` is an injective map `φ_r` of the gadget
vertices into `V` together with the indices `c_r(q)` of the cliques `K_{c_r(q)} = φ_r(q)`, the `10m` indices being
distinct). Then `4t − κ_P(G) ≥ min(β_4(G)/25, m/14400)`. -/
def stmt_thm_apx_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (K : Fin t → Finset V)
    (m : ℕ) (φ : Fin m → GadgetV → V) (c : Fin m → (ZMod 3 × ZMod 3) ⊕ Unit → Fin t),
    1 ≤ t → IsCliqueDecomp G 4 t K → 1 ≤ m → (∀ r, Function.Injective (φ r)) →
    (∀ r q, K (c r q) = (gadgetClique q).image (φ r)) →
    (∀ r r' q q', (r, q) ≠ (r', q') → c r q ≠ c r' q') →
    min ((beta4 K : ℝ) / 25) ((m : ℝ) / 14400) ≤ 4 * t - kappaP G

end PtolCAT0
