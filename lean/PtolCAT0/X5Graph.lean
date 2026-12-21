import PtolCAT0.Spec12
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The graph `X_5` of Proposition 4.5(1)

`B_5` is the balanced blow-up of `C_5` on the vertices `(c, i)` (`c ∈ ℤ_5`, `i ∈ ℤ_3`, local index `3c + i`), minus
the eight edges `(0,i)(1,i)`, `(2,i)(3,i)` (`i ∈ {0,1}`), `(1,2)(2,2)`, `(3,2)(4,2)`, `(4,0)(0,1)`, `(4,1)(0,2)`: it is
triangle-free (a triangle would give a triangle in `C_5`), with degree `4` at `(0,1)` and `5` elsewhere. `X_5` consists
of five copies of `B_5` and a vertex `v₀` joined to the degree-`4` vertex of each copy; on `Fin 76`, `v₀ = 0` and vertex
`ℓ` of copy `j` is `1 + 15 j + ℓ`. It is `5`-regular, triangle-free and connected (a spanning tree is explicit).
The vertex stars `K_v` (the edges at `v`) decompose the line graph `Λ(X_5)` into `76` cliques of size `5`.
-/

namespace PtolCAT0

open Finset

namespace X5c

/-- Adjacency in the balanced blow-up of `C_5`: the classes `a / 3`, `b / 3` are adjacent in `C_5`. -/
def blow (a b : ℕ) : Bool := (b / 3 + 5 - a / 3) % 5 == 1 || (b / 3 + 5 - a / 3) % 5 == 4

/-- The eight deleted edges, in local indices. -/
def del (a b : ℕ) : Bool :=
  [(0, 3), (1, 4), (6, 9), (7, 10), (5, 8), (11, 14), (12, 1), (13, 2)].any fun p =>
    (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

/-- Adjacency of `B_5`. -/
def b5 (a b : Fin 15) : Bool := blow a b && !del a b

theorem b5_symm : ∀ a b : Fin 15, b5 a b = b5 b a := by decide

theorem b5_irrefl : ∀ a : Fin 15, b5 a a = false := by decide

theorem blow_of_b5 {a b : Fin 15} (h : b5 a b = true) :
    (b.val / 3 + 5 - a.val / 3) % 5 = 1 ∨ (b.val / 3 + 5 - a.val / 3) % 5 = 4 := by
  unfold b5 at h
  rw [Bool.and_eq_true] at h
  have h1 := h.1
  unfold blow at h1
  simpa only [Bool.or_eq_true, beq_iff_eq] using h1

theorem b5_tri (a b c : Fin 15) (h1 : b5 a b = true) (h2 : b5 b c = true) (h3 : b5 a c = true) : False := by
  have e1 := blow_of_b5 h1
  have e2 := blow_of_b5 h2
  have e3 := blow_of_b5 h3
  have := a.isLt
  have := b.isLt
  have := c.isLt
  omega

theorem b5_deg : ∀ ℓ : Fin 15, (if ℓ = 1 then 1 else 0) + ∑ ℓ' : Fin 15, (if b5 ℓ ℓ' = true then 1 else 0) = 5 := by
  decide

/-- Parent in a spanning tree of `B_5` rooted at `(0,1)`. -/
def parB : Fin 15 → Fin 15 := ![5, 1, 3, 1, 2, 1, 3, 3, 3, 13, 13, 13, 2, 1, 1]

/-- Depth in the spanning tree. -/
def rkB : Fin 15 → ℕ := ![2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 2, 3, 1, 1]

theorem b5_tree : ∀ ℓ : Fin 15, ℓ ≠ 1 → b5 ℓ (parB ℓ) = true ∧ rkB (parB ℓ) < rkB ℓ := by decide

/-- Adjacency of `X_5` on `Option (Fin 5 × Fin 15)`: `none` is `v₀`, `some (j, ℓ)` is vertex `ℓ` of copy `j`. -/
def yb : Option (Fin 5 × Fin 15) → Option (Fin 5 × Fin 15) → Bool
  | none, none => false
  | none, some q => q.2 == 1
  | some p, none => p.2 == 1
  | some p, some q => p.1 == q.1 && b5 p.2 q.2

theorem yb_symm : ∀ x y, yb x y = yb y x
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some p, some q => by
      show (p.1 == q.1 && b5 p.2 q.2) = (q.1 == p.1 && b5 q.2 p.2)
      rw [b5_symm p.2 q.2, Bool.beq_comm]

theorem yb_irrefl : ∀ x, yb x x = false
  | none => rfl
  | some p => by
      show (p.1 == p.1 && b5 p.2 p.2) = false
      rw [b5_irrefl]
      simp

theorem yb_tri : ∀ x y z, yb x y = true → yb y z = true → yb x z = true → False := by
  rintro (_ | ⟨j1, l1⟩) (_ | ⟨j2, l2⟩) (_ | ⟨j3, l3⟩) h1 h2 h3 <;>
    simp only [yb, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h1 h2 h3
  · subst h1 h3
    rw [b5_irrefl] at h2
    exact Bool.false_ne_true h2.2
  · subst h1 h2
    rw [b5_irrefl] at h3
    exact Bool.false_ne_true h3.2
  · subst h2 h3
    rw [b5_irrefl] at h1
    exact Bool.false_ne_true h1.2
  · exact b5_tri l1 l2 l3 h1.2 h2.2 h3.2

theorem yb_deg_none : (if yb none none = true then 1 else 0) +
    ∑ j : Fin 5, ∑ ℓ : Fin 15, (if yb none (some (j, ℓ)) = true then 1 else 0) = 5 := by
  decide

theorem yb_deg_some (j : Fin 5) (ℓ : Fin 15) : (if yb (some (j, ℓ)) none = true then 1 else 0) +
    ∑ j' : Fin 5, ∑ ℓ' : Fin 15, (if yb (some (j, ℓ)) (some (j', ℓ')) = true then 1 else 0) = 5 := by
  have e1 : (if yb (some (j, ℓ)) none = true then 1 else 0) = (if ℓ = 1 then 1 else 0) := by
    simp only [yb, beq_iff_eq]
  have e2 : ∀ j' : Fin 5, ∑ ℓ' : Fin 15, (if yb (some (j, ℓ)) (some (j', ℓ')) = true then 1 else 0) =
      if j = j' then ∑ ℓ' : Fin 15, (if b5 ℓ ℓ' = true then 1 else 0) else 0 := by
    intro j'
    simp only [yb, Bool.and_eq_true, beq_iff_eq]
    by_cases h : j = j' <;> simp [h]
  rw [e1, Finset.sum_congr rfl fun j' _ => e2 j', Finset.sum_ite_eq, ite_eq_left (mem_univ j)]
  exact b5_deg ℓ

/-- Parent towards `v₀`. -/
def parY : Option (Fin 5 × Fin 15) → Option (Fin 5 × Fin 15)
  | none => none
  | some p => if p.2 = 1 then none else some (p.1, parB p.2)

/-- Depth below `v₀`. -/
def rkY : Option (Fin 5 × Fin 15) → ℕ
  | none => 0
  | some p => rkB p.2 + 1

theorem yb_tree : ∀ x, x ≠ none → yb x (parY x) = true ∧ rkY (parY x) < rkY x
  | none, h => absurd rfl h
  | some p, _ => by
      by_cases hp : p.2 = 1
      · refine ⟨?_, ?_⟩
        · simp [parY, hp, yb]
        · simp [parY, hp, rkY]
      · have ht := b5_tree p.2 hp
        refine ⟨?_, ?_⟩
        · simp [parY, hp, yb, ht.1]
        · simp [parY, hp, rkY, ht.2]

/-- `Fin 76 ≃ Option (Fin 5 × Fin 15)`: `0 ↦ none`, `1 + ℓ + 15 j ↦ some (j, ℓ)`. -/
def decE : Fin 76 ≃ Option (Fin 5 × Fin 15) :=
  (finSuccEquiv 75).trans (Equiv.optionCongr (finProdFinEquiv (m := 5) (n := 15)).symm)

end X5c

open X5c

/-- The graph `X_5` on `Fin 76`. -/
def X5 : SimpleGraph (Fin 76) where
  Adj u v := yb (decE u) (decE v) = true
  symm := ⟨fun u v h => by rw [yb_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [yb_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel X5.Adj := fun u v => inferInstanceAs (Decidable (yb (decE u) (decE v) = true))

theorem X5_adj {u v : Fin 76} : X5.Adj u v ↔ yb (decE u) (decE v) = true := Iff.rfl

/-- Reachability from a root along a parent map that decreases a rank. -/
theorem reach_of_tree {W : Type*} (G : SimpleGraph W) (r : W) (par : W → W) (rk : W → ℕ)
    (h : ∀ v, v ≠ r → G.Adj v (par v) ∧ rk (par v) < rk v) : ∀ v, G.Reachable r v := by
  have key : ∀ n, ∀ v, rk v = n → G.Reachable r v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨hadj, hlt⟩ := h v hvr
        exact (ih (rk (par v)) (hv ▸ hlt) (par v) rfl).trans hadj.symm.reachable
  exact fun v => key _ v rfl

theorem X5_connected : X5.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable X5).mpr ⟨decE.symm none,
    reach_of_tree X5 (decE.symm none) (fun u => decE.symm (parY (decE u))) (fun u => rkY (decE u)) ?_⟩
  intro u hu
  have hne : decE u ≠ none := fun h => hu (by rw [← h, Equiv.symm_apply_apply])
  have ht := yb_tree (decE u) hne
  refine ⟨?_, ?_⟩
  · show yb (decE u) (decE (decE.symm (parY (decE u)))) = true
    rw [Equiv.apply_symm_apply]
    exact ht.1
  · show rkY (decE (decE.symm (parY (decE u)))) < rkY (decE u)
    rw [Equiv.apply_symm_apply]
    exact ht.2

theorem X5_cliqueFree : X5.CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  exact yb_tri (decE a) (decE b) (decE c) hab hbc hac

theorem X5_degree : ∀ v, X5.degree v = 5 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hc : (univ.filter fun u => X5.Adj v u).card = (univ.filter fun y => yb (decE v) y = true).card := by
    refine Finset.card_bij' (fun u _ => decE u) (fun y _ => decE.symm y) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact hu
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, X5_adj, Equiv.apply_symm_apply] at hy ⊢
      exact hy
    · intro u _
      exact decE.symm_apply_apply u
    · intro y _
      exact decE.apply_symm_apply y
  rw [hc, Finset.card_filter, Fintype.sum_option, Fintype.sum_prod_type]
  rcases h : decE v with _ | ⟨j, ℓ⟩
  · exact yb_deg_none
  · exact yb_deg_some j ℓ

/-- The vertex star `K_v`: the edges of `X_5` at `v`. -/
def X5star (v : Fin 76) : Finset {e : Sym2 (Fin 76) // e ∈ X5.edgeSet} := univ.filter fun e => v ∈ e.1

/-- Vertex stars of a graph with all degrees `s` decompose its line graph into cliques of size `s`. -/
theorem star_decomp {n s : ℕ} (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (hdeg : ∀ v, X.degree v = s) :
    IsCliqueDecomp (lineGraphOf X) s n fun v => univ.filter fun e : {e : Sym2 (Fin n) // e ∈ X.edgeSet} =>
      v ∈ e.1 := by
  refine ⟨fun v => ⟨?_, ?_⟩, ?_⟩
  · rw [← hdeg v, ← SimpleGraph.card_incidenceFinset_eq_degree]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      exact SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, he⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro e he
      have he' : e ∈ X.edgeSet ∧ v ∈ e := SimpleGraph.mem_incidenceFinset.mp he
      exact ⟨⟨e, he'.1⟩, by simpa using he'.2, rfl⟩
  · intro e he f hf hef
    simp only [mem_filter, mem_univ, true_and] at he hf
    exact ⟨hef, v, he, hf⟩
  · intro e f ⟨hef, w, hwe, hwf⟩
    refine ⟨w, ⟨by simpa using hwe, by simpa using hwf⟩, ?_⟩
    intro w' ⟨hw'e, hw'f⟩
    simp only [mem_filter, mem_univ, true_and] at hw'e hw'f
    by_contra hne
    apply hef
    apply Subtype.ext
    rw [(Sym2.mem_and_mem_iff hne).mp ⟨hw'e, hwe⟩, (Sym2.mem_and_mem_iff hne).mp ⟨hw'f, hwf⟩]

theorem X5_decomp : IsCliqueDecomp (lineGraphOf X5) 5 76 X5star := star_decomp X5 X5_degree

theorem X5_line_noIsolated : ∀ e, ∃ f, (lineGraphOf X5).Adj e f := by
  rintro ⟨e, he⟩
  revert he
  refine Sym2.ind (fun x y he => ?_) e
  have hcard : (X5star x).card = 5 := (X5_decomp.1 x).1
  obtain ⟨f, hf, hfe⟩ := Finset.exists_mem_ne (by omega : 1 < (X5star x).card) ⟨s(x, y), he⟩
  refine ⟨f, fun h => hfe h.symm, x, Sym2.mem_mk_left x y, ?_⟩
  simp only [X5star, mem_filter, mem_univ, true_and] at hf
  exact hf

end PtolCAT0
