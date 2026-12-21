import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Lean statements: "Ptolemaic and CAT(0) Metric Relaxations of Clique-Decomposed Graphs", Sections 1, 3 and part of 4–5

Definitions and statements (no proofs) for the paper (35 pp., `main.tex`; line numbers below refer to it):
the capacity `Cq(d) = 2 max_{λ ∈ Δ_V} λᵀDλ`, Ptolemaic and negative-type pseudometrics, the relaxations `κ_m`, `κ_P`,
`κ_{P,neg}`, `κ_Hilb`, `MAXCUT`, the tripod invariant `L(G)`, the Goemans–Williamson value `SDP(G)`, clique
decompositions, and the statements of Lemma 1.1 (the parts not involving trees, hyperbolic or CAT(0) spaces),
Theorem 3.1 (six-point Ptolemaic stability), Lemma 3.2 (single-clique KKT bounds), Theorem 3.3 (diameter-1 collapse),
Theorem 4.3 (the equivalences not involving `κ`) and Lemma 5.3 (degree-≤2 linear 4-uniform hypergraphs).
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

/-! ### Pseudometrics on a finite set -/

/-- `d` is a pseudometric on `X`. -/
def IsPseudometric {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- Ptolemy's inequality `d(a,b) d(c,e) ≤ d(a,c) d(b,e) + d(a,e) d(b,c)` for all `a, b, c, e`. -/
def IsPtolemaic {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ a b c e, d a b * d c e ≤ d a c * d b e + d a e * d b c

/-- Negative type: `∑_{u,v} w_u w_v d(u,v) ≤ 0` whenever `∑_v w_v = 0`. -/
def IsNegType {V : Type*} [Fintype V] (d : V → V → ℝ) : Prop :=
  ∀ w : V → ℝ, ∑ v, w v = 0 → ∑ u, ∑ v, w u * w v * d u v ≤ 0

/-- The probability simplex `Δ_V`. -/
def simplex (V : Type*) [Fintype V] : Set (V → ℝ) := {l | (∀ v, 0 ≤ l v) ∧ ∑ v, l v = 1}

/-- The capacity `Cq(d) = 2 max_{λ ∈ Δ_V} λᵀ D λ` (the maximum exists; encoded as a supremum). -/
noncomputable def capacity {V : Type*} [Fintype V] (d : V → V → ℝ) : ℝ :=
  2 * sSup {r | ∃ l ∈ simplex V, r = ∑ u, ∑ v, l u * l v * d u v}

/-! ### Graph quantities -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `∑_{e ∈ E} d(e)`: each edge `{u,v}` counted once. -/
noncomputable def edgeSum (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → V → ℝ) : ℝ :=
  (∑ u, ∑ v, if G.Adj u v then d u v else 0) / 2

/-- The relaxation `κ_𝓜(G)`: the supremum of `∑_E d / Cq(d)` over nonzero pseudometrics `d` in the class `𝓜`
(`0` if `|V| ≤ 1`). -/
noncomputable def kappaOf (G : SimpleGraph V) [DecidableRel G.Adj] (M : (V → V → ℝ) → Prop) : ℝ :=
  if Fintype.card V ≤ 1 then 0 else
    sSup {r | ∃ d : V → V → ℝ, IsPseudometric d ∧ M d ∧ d ≠ 0 ∧ r = edgeSum G d / capacity d}

/-- `κ_m(G)`: all pseudometrics. -/
noncomputable def kappaM (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := kappaOf G fun _ => True

/-- `κ_P(G)`: Ptolemaic pseudometrics. -/
noncomputable def kappaP (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := kappaOf G IsPtolemaic

/-- `κ_{P,neg}(G)`: Ptolemaic pseudometrics of negative type. -/
noncomputable def kappaPneg (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  kappaOf G fun d => IsPtolemaic d ∧ IsNegType d

/-- `κ_Hilb(G)`: pseudometrics induced by maps into a real Hilbert space. A finite configuration spans a
finite-dimensional subspace, so the maps are taken into `ℝ^n`, `n ∈ ℕ`. -/
noncomputable def kappaHilb (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  kappaOf G fun d => ∃ (n : ℕ) (f : V → EuclideanSpace ℝ (Fin n)), ∀ u v, d u v = dist (f u) (f v)

/-- Number of edges cut by `π : V → Bool`. -/
noncomputable def cutValue (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Bool) : ℝ :=
  edgeSum G fun u v => if p u = p v then 0 else 1

/-- `MAXCUT(G)`. -/
noncomputable def maxcut (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (Set.range (cutValue G))

/-- `ω(x, y, z)` for `x ≥ y ≥ z ≥ 0`: `(xy + yz + zx)² / (4xyz)` if `z > 0` and `(x + y)z > xy`, else `x + y`. -/
noncomputable def omegaSorted (x y z : ℝ) : ℝ :=
  if 0 < z ∧ x * y < (x + y) * z then (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) else x + y

/-- The symmetric function `ω(x, y, z)`: `omegaSorted` applied to the decreasing rearrangement. -/
noncomputable def omega (x y z : ℝ) : ℝ :=
  let a := max x (max y z)
  let c := min x (min y z)
  omegaSorted a (x + y + z - a - c) c

/-- Number of edges between the blocks `i` and `j` of `π : V → Fin 3`. -/
noncomputable def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Fin 3) (i j : Fin 3) : ℝ :=
  ((univ.filter fun uv : V × V => G.Adj uv.1 uv.2 ∧ p uv.1 = i ∧ p uv.2 = j).card : ℝ)

/-- The three-block tripod invariant `L(G) = max_{V = A ⊔ B ⊔ C} ω(e(A,B), e(A,C), e(B,C))`. -/
noncomputable def tripodL (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (Set.range fun p : V → Fin 3 => omega (crossEdges G p 0 1) (crossEdges G p 0 2) (crossEdges G p 1 2))

/-- The Goemans–Williamson relaxation `SDP(G) = max {∑_{uv ∈ E} (1 − X_uv)/2 : X ⪰ 0, X_vv = 1}`. -/
noncomputable def sdp (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {r | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ v, X v v = 1) ∧ r = edgeSum G fun u v => (1 - X u v) / 2}

/-- `K : Fin t → Finset V` is a decomposition of the edge set of `G` into `t` cliques of size `s`. -/
def IsCliqueDecomp (G : SimpleGraph V) (s t : ℕ) (K : Fin t → Finset V) : Prop :=
  (∀ a, (K a).card = s ∧ ∀ u ∈ K a, ∀ v ∈ K a, u ≠ v → G.Adj u v) ∧
    ∀ u v, G.Adj u v → ∃! a, u ∈ K a ∧ v ∈ K a

/-- A `(2,2)`-bipartition of a `K_4`-decomposition: every clique has two vertices on each side. -/
def IsTwoTwoBipartition {t : ℕ} (K : Fin t → Finset V) (p : V → Bool) : Prop :=
  ∀ a, ((K a).filter fun v => p v = true).card = 2 ∧ ((K a).filter fun v => p v = false).card = 2

/-! ### Statements -/

/-- **Lemma 1.1** (`lem:hierarchy`), the parts not involving real trees, hyperbolic spaces or CAT(0) spaces:
`MAXCUT(G) ≤ L(G) ≤ κ_Hilb(G) ≤ κ_{P,neg}(G) ≤ κ_P(G) ≤ κ_m(G)`, `κ_{P,neg}(G) ≤ SDP(G)`, and, if `E(G)` partitions
into `t ≥ 1` cliques of size `s ≥ 2`, `SDP(G) ≤ s²t/4` and `κ_m(G) ≤ s²t/4`. -/
def stmt_lem_hierarchy_core : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    maxcut G ≤ tripodL G ∧ tripodL G ≤ kappaHilb G ∧ kappaHilb G ≤ kappaPneg G ∧
    kappaPneg G ≤ kappaP G ∧ kappaP G ≤ kappaM G ∧ kappaPneg G ≤ sdp G ∧
    ∀ (s t : ℕ) (K : Fin t → Finset V), 2 ≤ s → 1 ≤ t → IsCliqueDecomp G s t K →
      sdp G ≤ (s : ℝ) ^ 2 / 4 * t ∧ kappaM G ≤ (s : ℝ) ^ 2 / 4 * t

section SixPoint

/-- The six points `a_i = inl i`, `b_k = inr k`. -/
abbrev Six := Fin 3 ⊕ Fin 3

variable (d : Six → Six → ℝ)

/-- `D_ik = d(a_i, b_k)`. -/
def Dm (i k : Fin 3) : ℝ := d (Sum.inl i) (Sum.inr k)
/-- `S_AA`. -/
def SAA : ℝ := d (Sum.inl 0) (Sum.inl 1) + d (Sum.inl 0) (Sum.inl 2) + d (Sum.inl 1) (Sum.inl 2)
/-- `S_BB`. -/
def SBB : ℝ := d (Sum.inr 0) (Sum.inr 1) + d (Sum.inr 0) (Sum.inr 2) + d (Sum.inr 1) (Sum.inr 2)
/-- `S_AB`. -/
def SAB : ℝ := ∑ i, ∑ k, Dm d i k
/-- `P_π = ∑_i D_{i,π(i)}`. -/
def Pperm (p : Equiv.Perm (Fin 3)) : ℝ := ∑ i, Dm d i (p i)
/-- `u_k = d(a_i, a_j)` for `{i, j} = {0,1,2} ∖ {k}`. -/
def uk (k : Fin 3) : ℝ := d (Sum.inl (k + 1)) (Sum.inl (k + 2))
/-- `v_k = d(b_i, b_j)`. -/
def vk (k : Fin 3) : ℝ := d (Sum.inr (k + 1)) (Sum.inr (k + 2))
/-- `A_k = D_ii + D_jj`. -/
def Ak (k : Fin 3) : ℝ := Dm d (k + 1) (k + 1) + Dm d (k + 2) (k + 2)
/-- `B_k = D_ij + D_ji`. -/
def Bk (k : Fin 3) : ℝ := Dm d (k + 1) (k + 2) + Dm d (k + 2) (k + 1)
/-- The odd permutation sums `D_kk + B_k`. -/
def oddSum (k : Fin 3) : ℝ := Dm d k k + Bk d k

end SixPoint

/-- The symmetric `K_{3,3}`-type six-point metric with `u_k = √2 t`, `v_k = √2 / t`, `D_ij = 1`. -/
noncomputable def k33Family (t : ℝ) : Six → Six → ℝ
  | Sum.inl i, Sum.inl j => if i = j then 0 else Real.sqrt 2 * t
  | Sum.inr i, Sum.inr j => if i = j then 0 else Real.sqrt 2 / t
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1

/-- **Theorem 3.1** (`thm:sixpt`, linear six-point Ptolemaic stability). For a six-point Ptolemaic pseudometric
whose identity permutation attains `P_min`:
(1) `(S_AB − S_AA − S_BB) + ∑_k (√u_k − √v_k)² ≥ (3 − 2√2) P_min`, with equality for the `K_{3,3}` metric
(`t = 1` in `k33Family`);
(2) `S_AB − S_AA − S_BB ≥ P_min − ∑_k A_k²/(A_k + B_k)` (with `0/0 = 0`); hence `S_AA + S_BB ≤ S_AB`; if `c₁ ≥ c₂ ≥ c₃`
are the odd permutation sums and `P_min < c₂`, then
`S_AB − S_AA − S_BB ≥ min((c₂ − P_min)/(2(c₂ + P_min)), 1 − P_min/(P_min + c₁) − P_min/(P_min + c₂)) P_min`; and if
`P_max ≤ S_AB/2` and `0 < P_min < S_AB/4` then `S_AB > S_AA + S_BB`;
(3) `2√(S_AA S_BB) ≤ S_AB − (3 − 2√2) P_min`; when `P_min > 0`, equality holds iff, up to a positive factor `c`,
`D_ij = c` and `u_k = √2 t c`, `v_k = √2 c / t` for some `t ∈ [1/√2, √2]`; every `k33Family t`, `t ∈ [1/√2, √2]`, is a
Ptolemaic pseudometric; and `P_min ≤ (3 + 2√2)(S_AB − S_AA − S_BB) + |S_AA − S_BB| / √(6√2 − 8)`
`≤ (204/35)(S_AB − S_AA − S_BB) + (36/25)|S_AA − S_BB|`, the last inequality strict when
`(S_AB − S_AA − S_BB) + |S_AA − S_BB| > 0`.
The remarks of parts (2) and (3) (the sharpness family for the ratio `1/2`, the case `c₃ = Ω(S_AB)`, the endpoints
`t = 1, √2` of the equality family, the consequence `P_min = 0` when `S_AA = S_BB = S_AB/2`, and the asymptotic
bound `(S_AB − S_AA − S_BB)/P_min ≥ 1/2 − O(P_min/S_AB)`) are stated in `Spec13.lean`, `Spec14.lean` and
`Spec15.lean`. -/
def stmt_thm_sixpt : Prop :=
  (∀ d : Six → Six → ℝ, IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) →
    (SAB d - SAA d - SBB d) + ∑ k, (Real.sqrt (uk d k) - Real.sqrt (vk d k)) ^ 2 ≥
      (3 - 2 * Real.sqrt 2) * Pperm d 1) ∧
  (IsPseudometric (k33Family 1) ∧ IsPtolemaic (k33Family 1) ∧
    (SAB (k33Family 1) - SAA (k33Family 1) - SBB (k33Family 1)) +
      ∑ k, (Real.sqrt (uk (k33Family 1) k) - Real.sqrt (vk (k33Family 1) k)) ^ 2 =
      (3 - 2 * Real.sqrt 2) * Pperm (k33Family 1) 1) ∧
  (∀ d : Six → Six → ℝ, IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) →
    SAB d - SAA d - SBB d ≥ Pperm d 1 - ∑ k, Ak d k ^ 2 / (Ak d k + Bk d k) ∧
    SAA d + SBB d ≤ SAB d ∧
    (∀ c₁ c₂ c₃ : ℝ, ({c₁, c₂, c₃} : Multiset ℝ) = {oddSum d 0, oddSum d 1, oddSum d 2} → c₂ ≤ c₁ → c₃ ≤ c₂ →
      Pperm d 1 < c₂ →
      SAB d - SAA d - SBB d ≥ min ((c₂ - Pperm d 1) / (2 * (c₂ + Pperm d 1)))
        (1 - Pperm d 1 / (Pperm d 1 + c₁) - Pperm d 1 / (Pperm d 1 + c₂)) * Pperm d 1) ∧
    ((∀ p, Pperm d p ≤ SAB d / 2) → 0 < Pperm d 1 → Pperm d 1 < SAB d / 4 → SAA d + SBB d < SAB d)) ∧
  (∀ d : Six → Six → ℝ, IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) →
    2 * Real.sqrt (SAA d * SBB d) ≤ SAB d - (3 - 2 * Real.sqrt 2) * Pperm d 1 ∧
    (0 < Pperm d 1 →
      (2 * Real.sqrt (SAA d * SBB d) = SAB d - (3 - 2 * Real.sqrt 2) * Pperm d 1 ↔
        ∃ c t : ℝ, 0 < c ∧ 1 / Real.sqrt 2 ≤ t ∧ t ≤ Real.sqrt 2 ∧ (∀ i k, Dm d i k = c) ∧
          ∀ k, uk d k = Real.sqrt 2 * t * c ∧ vk d k = Real.sqrt 2 * c / t)) ∧
    Pperm d 1 ≤ (3 + 2 * Real.sqrt 2) * (SAB d - SAA d - SBB d) +
        |SAA d - SBB d| / Real.sqrt (6 * Real.sqrt 2 - 8) ∧
    (3 + 2 * Real.sqrt 2) * (SAB d - SAA d - SBB d) + |SAA d - SBB d| / Real.sqrt (6 * Real.sqrt 2 - 8) ≤
        204 / 35 * (SAB d - SAA d - SBB d) + 36 / 25 * |SAA d - SBB d| ∧
    (0 < (SAB d - SAA d - SBB d) + |SAA d - SBB d| →
      (3 + 2 * Real.sqrt 2) * (SAB d - SAA d - SBB d) + |SAA d - SBB d| / Real.sqrt (6 * Real.sqrt 2 - 8) <
        204 / 35 * (SAB d - SAA d - SBB d) + 36 / 25 * |SAA d - SBB d|)) ∧
  ∀ t : ℝ, 1 / Real.sqrt 2 ≤ t → t ≤ Real.sqrt 2 → IsPseudometric (k33Family t) ∧ IsPtolemaic (k33Family t)

/-- **Lemma 3.2** (`lem:ks_kkt`, single-clique KKT bounds). For a pseudometric `d` on `V` with `Cq(d) ≤ 1` and
`Q ⊆ V` with `|Q| = s ≥ 2`, defect `δ_Q = s²/4 − ∑_{E(Q)} d ≥ 0` and `r_Q(w) = ∑_{u ∈ Q} d(u, w)`:
(1) `r_Q(w) ≤ s/2 + √δ_Q` for every `w`; (2) if `δ_Q ≤ 1/4`, `r_Q(u) ≥ s/2 − √δ_Q` for `u ∈ Q`; (3) if `s = 4` and
`δ_Q ≤ 1/4`, `|d(z₁,z₂) − d(z₃,z₄)| ≤ 2√δ_Q` for every pair of opposite edges of `Q`. -/
def stmt_lem_ks_kkt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → V → ℝ), IsPseudometric d → capacity d ≤ 1 →
    ∀ (s : ℕ) (Q : Finset V), 2 ≤ s → Q.card = s →
      let δ : ℝ := (s : ℝ) ^ 2 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2
      0 ≤ δ ∧
      (∀ w, ∑ u ∈ Q, d u w ≤ (s : ℝ) / 2 + Real.sqrt δ) ∧
      (δ ≤ 1 / 4 → ∀ u ∈ Q, (s : ℝ) / 2 - Real.sqrt δ ≤ ∑ x ∈ Q, d x u) ∧
      (s = 4 → δ ≤ 1 / 4 → ∀ z₁ z₂ z₃ z₄ : V, Q = {z₁, z₂, z₃, z₄} → z₁ ≠ z₂ → z₁ ≠ z₃ → z₁ ≠ z₄ →
        z₂ ≠ z₃ → z₂ ≠ z₄ → z₃ ≠ z₄ → |d z₁ z₂ - d z₃ z₄| ≤ 2 * Real.sqrt δ)

/-- Weighted cut value and `MAXCUT(G, w)` for symmetric nonnegative edge weights `w`. -/
noncomputable def maxcutW (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) : ℝ :=
  sSup (Set.range fun p : V → Bool => edgeSum G fun u v => if p u = p v then 0 else w u v)

/-- **Theorem 3.3** (`thm:diam1`, diameter-1 Ptolemaic collapse to MAXCUT). For edge weights `w_e ≥ 0` and a Ptolemaic
pseudometric `d` with `Cq(d) = 1`: (1) if `diam(V, d) = 1`, `∑_E w_e d(e) ≤ MAXCUT(G, w)`; (2) if
`diam(V, d) = 1 − η`, `η ∈ [0, 1)`, then `∑_E w_e d(e) ≤ (MAXCUT(G, w) + 2√η ∑_E w_e)/(1 − η)`. -/
def stmt_thm_diam1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ),
    (∀ u v, w u v = w v u) → (∀ u v, 0 ≤ w u v) →
    ∀ d : V → V → ℝ, IsPseudometric d → IsPtolemaic d → capacity d = 1 →
      ∀ η : ℝ, 0 ≤ η → η < 1 → (⨆ uv : V × V, d uv.1 uv.2) = 1 - η →
        edgeSum G (fun u v => w u v * d u v) ≤
          (maxcutW G w + 2 * Real.sqrt η * edgeSum G w) / (1 - η) ∧
        (η = 0 → edgeSum G (fun u v => w u v * d u v) ≤ maxcutW G w)

/-- **Theorem 4.3** (`thm:s4_conv`), the equivalences not involving `κ`: for a `K_4`-decomposed graph (`t ≥ 1`), a
`(2,2)`-bipartition exists iff `MAXCUT(G) = 4t` iff `L(G) = 4t` iff `κ_P(G) = 4t`. -/
def stmt_thm_s4_conv_P : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (K : Fin t → Finset V),
    1 ≤ t → IsCliqueDecomp G 4 t K →
      ((∃ p, IsTwoTwoBipartition K p) ↔ maxcut G = 4 * t) ∧
      (maxcut G = 4 * t ↔ tripodL G = 4 * t) ∧
      (tripodL G = 4 * t ↔ kappaP G = 4 * t)

/-- **Lemma 5.3** (`lem:deg2`): if every vertex lies in at most two cliques of a `K_4`-decomposition (`t ≥ 1`), the
decomposition has a `(2,2)`-bipartition. -/
def stmt_lem_deg2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (K : Fin t → Finset V),
    1 ≤ t → IsCliqueDecomp G 4 t K → (∀ v, (univ.filter fun a => v ∈ K a).card ≤ 2) →
      ∃ p, IsTwoTwoBipartition K p

end PtolCAT0
