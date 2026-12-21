import PtolCAT0.Spec11
import PtolCAT0.Spec2

/-!
# Lean statement: Theorem 5.5(2), the gap-preserving reduction from E3-SAT

An *E3-SAT formula* `Φ` on variables `x_0, …, x_{N−1}` with clauses `C_0, …, C_{m−1}` is given by
`Φ : Fin m → Fin 3 → Fin N × Bool`: the literal `Φ r j = (i, s)` is `x_i` if `s = true` and `x̄_i` if `s = false`,
and the three literals of each clause have distinct variables (repeated clauses are allowed). A truth assignment
`σ : Fin N → Bool` satisfies the literal `(i, s)` iff `σ i = s`, and the clause `C_r` iff it satisfies one of its
literals.

The graph `G(Φ)` (`satGraph Φ`) with its partition into cliques of size `4` (`satK Φ`, `satT Φ` cliques) is the
construction of the proof of Theorem 5.5(2):
* base vertices `v_{x_i}` and `v_z` (representing FALSE);
* for each clause `C_r = (ℓ_{r,0} ∨ ℓ_{r,1} ∨ ℓ_{r,2})` a private block:
  (i) a fresh vertex `z_r`, linked to `v_z` by a fresh equality gadget `K_{3,3,3,3}` (nine cliques `L(a,b)`,
  `v_z = (0,0)`, `z_r = (0,1)`);
  (ii) fresh literal vertices `w_{r,j}`, each linked to `v_{x_i}` by a fresh `K_{3,3,3,3}` (`v_{x_i} = (0,0)`,
  `w_{r,j} = (0,1)`) if `ℓ_{r,j} = x_i`, or by a fresh negation/anchor gadget `A_0` (ten cliques, `v_{x_i} = (0,0)`,
  `w_{r,j} = u`) if `ℓ_{r,j} = x̄_i`;
  (iii) fresh vertices `y_r, ȳ_r, a_r, b_r` with `y_r = (0,0)` linked to `ȳ_r = u` by a fresh gadget `A_0^{(r)}`;
  (iv) the two clause cliques `Q_{r,1} = {w_{r,0}, w_{r,1}, a_r, ȳ_r}` and `Q_{r,2} = {y_r, w_{r,2}, b_r, z_r}`;
* the edges of `G(Φ)` are the pairs of distinct vertices lying in a common clique.

`stmt_thm_apx_2` (**Theorem 5.5(2)**, the reduction): for every E3-SAT formula `Φ` with `m ≥ 1` clauses, the cliques
partition the edges of `G(Φ)` (`IsCliqueDecomp`), `48m ≤ t ≤ 51m`; if `Φ` is satisfiable, then
`MAXCUT(G) = L(G) = κ(G) = κ_P(G) = 4t`; if every truth assignment leaves at least `m/9` clauses unsatisfied, then
`κ(G) ≤ κ_P(G) ≤ (4 − 1/734400) t < (4 − 10⁻⁶) t`. The NP-hardness of distinguishing the two cases of E3-SAT
([Hastad01, Theorem 6.5]) and the polynomial-time computability of `G(Φ)`, which together give the NP-hardness
asserted in Theorem 5.5(2), are not stated.
-/

namespace PtolCAT0

open Finset

/-! ### The gadgets -/

/-- The private vertices of a gadget of polarity `s` attached at `(0,0)`: the vertices of `A_0` (`GadgetV`) other
than `(0,0)`, and, if `s = true` (the gadget is `K_{3,3,3,3}`), other than `u`, `w`. -/
abbrev LitV (s : Bool) : Type := {v : GadgetV // v ≠ Sum.inl (0, 0) ∧ (s = true → v.isLeft = true)}

/-- The cliques of a gadget of polarity `s`: `L(a, b)` (`inl (a, b)`), and `Q_0` (`inr ()`) if `s = false`. -/
abbrev LitC (s : Bool) : Type := {q : (ZMod 3 × ZMod 3) ⊕ Unit // s = true → q.isLeft = true}

instance instDecidableEqLitV (s : Bool) : DecidableEq (LitV s) := fun a b =>
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance instFintypeLitV (s : Bool) : Fintype (LitV s) := Subtype.fintype _

instance instDecidableEqLitC (s : Bool) : DecidableEq (LitC s) := fun a b =>
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance instFintypeLitC (s : Bool) : Fintype (LitC s) := Subtype.fintype _

/-- The literal vertex `w_{r,j}` of the gadget of a literal of polarity `s`: `(0,1)` if `s = true`, `u` if
`s = false`. -/
def litW (s : Bool) : GadgetV := if s = true then Sum.inl (0, 1) else Sum.inr 0

/-! ### The graph `G(Φ)` -/

variable {N m : ℕ}

/-- The private vertices of a clause block other than those of its literal gadgets: the equality gadget (`inl`),
the gadget `A_0^{(r)}` (`inr (inl ·)`), and `a_r`, `b_r` (`inr (inr ·)`). -/
def ClauseV : Type := LitV true ⊕ GadgetV ⊕ Fin 2

instance : DecidableEq ClauseV := inferInstanceAs (DecidableEq (LitV true ⊕ GadgetV ⊕ Fin 2))

instance : Fintype ClauseV := inferInstanceAs (Fintype (LitV true ⊕ GadgetV ⊕ Fin 2))

/-- The private vertices of the literal gadgets of `Φ`. -/
def LitVs (Φ : Fin m → Fin 3 → Fin N × Bool) : Type := Σ p : Fin m × Fin 3, LitV (Φ p.1 p.2).2

instance (Φ : Fin m → Fin 3 → Fin N × Bool) : DecidableEq (LitVs Φ) :=
  inferInstanceAs (DecidableEq (Σ p : Fin m × Fin 3, LitV (Φ p.1 p.2).2))

instance (Φ : Fin m → Fin 3 → Fin N × Bool) : Fintype (LitVs Φ) :=
  inferInstanceAs (Fintype (Σ p : Fin m × Fin 3, LitV (Φ p.1 p.2).2))

/-- The vertices of `G(Φ)`: `v_{x_i}` (`inl (inl i)`) and `v_z` (`inl (inr ())`); for each clause `C_r` the private
vertices of its equality gadget (`inr (inl (r, inl ·))`), of its gadget `A_0^{(r)}` (all fourteen,
`inr (inl (r, inr (inl ·)))`) and `a_r`, `b_r` (`inr (inl (r, inr (inr ·)))`); and the private vertices of the gadget of
the literal `ℓ_{r,j}` (`inr (inr ⟨(r, j), ·⟩)`). -/
abbrev SatV (Φ : Fin m → Fin 3 → Fin N × Bool) : Type := (Fin N ⊕ Unit) ⊕ ((Fin m × ClauseV) ⊕ LitVs Φ)

/-- The vertex `v` of the equality gadget `K_{3,3,3,3}` of `C_r` (`(0,0) ↦ v_z`, `z_r = (0,1)`); only the twelve
vertices `inl ·` of `K_{3,3,3,3}` are used. -/
def zVert (Φ : Fin m → Fin 3 → Fin N × Bool) (r : Fin m) (v : GadgetV) : SatV Φ :=
  if h : v ≠ Sum.inl (0, 0) ∧ (true = true → v.isLeft = true) then Sum.inr (Sum.inl (r, Sum.inl ⟨v, h⟩))
  else Sum.inl (Sum.inr ())

/-- The vertex `v` of the gadget `A_0^{(r)}` (`y_r = (0,0)`, `ȳ_r = u`). -/
def yVert (Φ : Fin m → Fin 3 → Fin N × Bool) (r : Fin m) (v : GadgetV) : SatV Φ :=
  Sum.inr (Sum.inl (r, Sum.inr (Sum.inl v)))

/-- The vertices `a_r` (`k = 0`) and `b_r` (`k = 1`). -/
def abVert (Φ : Fin m → Fin 3 → Fin N × Bool) (r : Fin m) (k : Fin 2) : SatV Φ :=
  Sum.inr (Sum.inl (r, Sum.inr (Sum.inr k)))

/-- The vertex `v` of the gadget of the literal `ℓ_{r,j} = (i, s)`, `K_{3,3,3,3}` if `s = true` and `A_0` if
`s = false` (`(0,0) ↦ v_{x_i}`); for `s = true` only the twelve vertices `inl ·` of `K_{3,3,3,3}` are used. -/
def litVert (Φ : Fin m → Fin 3 → Fin N × Bool) (r : Fin m) (j : Fin 3) (v : GadgetV) : SatV Φ :=
  if h : v ≠ Sum.inl (0, 0) ∧ ((Φ r j).2 = true → v.isLeft = true) then Sum.inr (Sum.inr (Sigma.mk (r, j) ⟨v, h⟩))
  else Sum.inl (Sum.inl (Φ r j).1)

/-- The cliques of a clause block other than those of its literal gadgets: `L(a, b)` of the equality gadget (`inl`),
the cliques of `A_0^{(r)}` (`inr (inl ·)`), and the two clause cliques (`inr (inr ·)`). -/
def ClauseC : Type := (ZMod 3 × ZMod 3) ⊕ ((ZMod 3 × ZMod 3) ⊕ Unit) ⊕ Fin 2

instance : DecidableEq ClauseC := inferInstanceAs (DecidableEq ((ZMod 3 × ZMod 3) ⊕ ((ZMod 3 × ZMod 3) ⊕ Unit) ⊕ Fin 2))

instance : Fintype ClauseC := inferInstanceAs (Fintype ((ZMod 3 × ZMod 3) ⊕ ((ZMod 3 × ZMod 3) ⊕ Unit) ⊕ Fin 2))

/-- The cliques of the literal gadgets of `Φ`. -/
def LitCs (Φ : Fin m → Fin 3 → Fin N × Bool) : Type := Σ p : Fin m × Fin 3, LitC (Φ p.1 p.2).2

instance (Φ : Fin m → Fin 3 → Fin N × Bool) : DecidableEq (LitCs Φ) :=
  inferInstanceAs (DecidableEq (Σ p : Fin m × Fin 3, LitC (Φ p.1 p.2).2))

instance (Φ : Fin m → Fin 3 → Fin N × Bool) : Fintype (LitCs Φ) :=
  inferInstanceAs (Fintype (Σ p : Fin m × Fin 3, LitC (Φ p.1 p.2).2))

/-- The cliques of `G(Φ)`: for each clause `C_r` the nine cliques `L(a, b)` of its equality gadget
(`inl (r, inl (a, b))`), the ten cliques of `A_0^{(r)}` (`inl (r, inr (inl q))`), the two clause cliques
(`inl (r, inr (inr k))`), and the cliques of the gadget of the literal `ℓ_{r,j}` (`inr ⟨(r, j), c⟩`). -/
abbrev SatC (Φ : Fin m → Fin 3 → Fin N × Bool) : Type := (Fin m × ClauseC) ⊕ LitCs Φ

/-- The clique of `G(Φ)` with index `c`; the clause cliques are `Q_{r,1} = {w_{r,0}, w_{r,1}, a_r, ȳ_r}` and
`Q_{r,2} = {y_r, w_{r,2}, b_r, z_r}`. -/
def satClique (Φ : Fin m → Fin 3 → Fin N × Bool) : SatC Φ → Finset (SatV Φ)
  | Sum.inl (r, Sum.inl p) => (gadgetClique (Sum.inl p)).image (zVert Φ r)
  | Sum.inl (r, Sum.inr (Sum.inl q)) => (gadgetClique q).image (yVert Φ r)
  | Sum.inl (r, Sum.inr (Sum.inr k)) =>
      ![{litVert Φ r 0 (litW (Φ r 0).2), litVert Φ r 1 (litW (Φ r 1).2), abVert Φ r 0, yVert Φ r (Sum.inr 0)},
        {yVert Φ r (Sum.inl (0, 0)), litVert Φ r 2 (litW (Φ r 2).2), abVert Φ r 1, zVert Φ r (Sum.inl (0, 1))}] k
  | Sum.inr (Sigma.mk (r, j) c) => (gadgetClique c.1).image (litVert Φ r j)

/-- `G(Φ)`: two distinct vertices are adjacent iff they lie in a common clique. -/
def satGraph (Φ : Fin m → Fin 3 → Fin N × Bool) : SimpleGraph (SatV Φ) where
  Adj u v := u ≠ v ∧ ∃ c, u ∈ satClique Φ c ∧ v ∈ satClique Φ c
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hc => ⟨hc.2, hc.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (Φ : Fin m → Fin 3 → Fin N × Bool) : DecidableRel (satGraph Φ).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ c, u ∈ satClique Φ c ∧ v ∈ satClique Φ c))

/-- The number `t` of cliques of `G(Φ)`. -/
def satT (Φ : Fin m → Fin 3 → Fin N × Bool) : ℕ := Fintype.card (SatC Φ)

/-- The cliques of `G(Φ)`, indexed by `Fin t`. -/
noncomputable def satK (Φ : Fin m → Fin 3 → Fin N × Bool) : Fin (satT Φ) → Finset (SatV Φ) :=
  fun a => satClique Φ ((Fintype.equivFin (SatC Φ)).symm a)

/-! ### The statement -/

/-- **Theorem 5.5(2)** (`thm:apx`), the gap-preserving reduction from E3-SAT: for every E3-SAT formula `Φ` with
`m ≥ 1` clauses, the `t` cliques of `G(Φ)` partition its edges, `48m ≤ t ≤ 51m`; if `Φ` is satisfiable, then
`MAXCUT(G) = L(G) = κ(G) = κ_P(G) = 4t`; and if every truth assignment leaves at least `m/9` clauses unsatisfied,
then `κ(G) ≤ κ_P(G) ≤ (4 − 1/734400) t < (4 − 10⁻⁶) t`. -/
def stmt_thm_apx_2 : Prop :=
  ∀ (N m : ℕ) (Φ : Fin m → Fin 3 → Fin N × Bool), 1 ≤ m → (∀ r, Function.Injective fun j => (Φ r j).1) →
    IsCliqueDecomp (satGraph Φ) 4 (satT Φ) (satK Φ) ∧ 48 * m ≤ satT Φ ∧ satT Φ ≤ 51 * m ∧
    ((∃ σ : Fin N → Bool, ∀ r, ∃ j, σ (Φ r j).1 = (Φ r j).2) →
      maxcut (satGraph Φ) = 4 * satT Φ ∧ tripodL (satGraph Φ) = 4 * satT Φ ∧
        kappaCAT (satGraph Φ) = 4 * satT Φ ∧ kappaP (satGraph Φ) = 4 * satT Φ) ∧
    ((∀ σ : Fin N → Bool, (m : ℝ) / 9 ≤ ((univ.filter fun r => ∀ j, σ (Φ r j).1 ≠ (Φ r j).2).card : ℝ)) →
      kappaCAT (satGraph Φ) ≤ kappaP (satGraph Φ) ∧ kappaP (satGraph Φ) ≤ (4 - 1 / 734400) * satT Φ ∧
        (4 - 1 / 734400 : ℝ) * satT Φ < (4 - 1 / 10 ^ 6) * satT Φ)

end PtolCAT0
