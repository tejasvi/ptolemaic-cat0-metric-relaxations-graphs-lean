import PtolCAT0.Spec10
import PtolCAT0.LUGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectivity of the clique expansion of the `D(3, p)` hypergraph

Let `p > 4` be prime, `C ⊆ ZMod p` with `0, 1, 2, 3, 4 ∈ C`, and let `E` list the hyperedges
`{P on ℓ : P₁ − ℓ₁ ∈ C}` of all lines `ℓ` of `D(3, p)` (`LUGraph.hedge`). The clique expansion `G(E)` is connected
(`connected`).

* Going from `P` through the line `lnThru P (P₁ − c)` to its point with first coordinate `P₁ − c + c'` (`c, c' ∈ C`)
  is a step of `G(E)` (`reach_stepPt`); writing `δ = c' − c`, the endpoint is
  `(P₁ + δ, P₂ + δ (P₁ − c), P₃ + δ (P₁ (P₁ − c) − P₂))` (`stepPt`).
* The two steps with offsets `(2, 2 + δ)` and `(2, 2 − δ)` give `T_δ(P) = (P₁, P₂ − δ², P₃ − δ² P₁ − δ³)`
  (`reach_T`).
* `T_1⁴(P)` and `T_2(P)` differ by `(0, 0, 4)`, so `R` and `R + (0, 0, 4)` are joined (`reach_shift3_four`); since
  `4 ≠ 0` in `ZMod p`, every `R + (0, 0, z)` is reached (`reach_shift3`).
* `T_1` followed by a third-coordinate shift gives `R + (0, −1, 0)`, hence every `R + (0, y, 0)` (`reach_shift2`); the
  step with offsets `(0, 1)` followed by such shifts gives `R + (1, 0, 0)`, hence every `R + (x, 0, 0)`
  (`reach_shift1`). So every point is reached from `(0, 0, 0)`.
-/

namespace PtolCAT0
namespace LUConnected

open LUGraph

/-- `4 ≠ 0` in `ZMod n` for `n > 4`. -/
theorem four_ne_zero_of {n : ℕ} (hn : 4 < n) : (4 : ZMod n) ≠ 0 := by
  intro h
  have h' : ((4 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

variable {p : ℕ} [Fact p.Prime] {t : ℕ} {C : Finset (ZMod p)} {E : Fin t → Finset (Pt p)}

/-- The point reached from `P` through the line `lnThru P (P₁ − c)`, leaving it at first coordinate `P₁ − c + c'`. -/
def stepPt (c c' : ZMod p) (P : Pt p) : Pt p :=
  (P.1 + (c' - c), P.2.1 + (c' - c) * (P.1 - c), P.2.2 + (c' - c) * (P.1 * (P.1 - c) - P.2.1))

omit [Fact p.Prime] in
theorem reach_of_eq {P Q Q' : Pt p} (h : (cliqueExpansion E).Reachable P Q) (e : Q = Q') :
    (cliqueExpansion E).Reachable P Q' := e ▸ h

/-- Iterating a translation. -/
theorem reach_mul {a b c : ZMod p}
    (h : ∀ R : Pt p, (cliqueExpansion E).Reachable R (R.1 + a, R.2.1 + b, R.2.2 + c)) (k : ℕ) (R : Pt p) :
    (cliqueExpansion E).Reachable R (R.1 + k * a, R.2.1 + k * b, R.2.2 + k * c) := by
  induction k with
  | zero =>
    refine reach_of_eq (SimpleGraph.Reachable.refl R) ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> simp
  | succ k ih =>
    refine reach_of_eq (ih.trans (h _)) ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> push_cast <;> ring

theorem reach_all3 (h : ∀ R : Pt p, (cliqueExpansion E).Reachable R (R.1 + 0, R.2.1 + 0, R.2.2 + 4))
    (h4 : (4 : ZMod p) ≠ 0) (z : ZMod p) (R : Pt p) : (cliqueExpansion E).Reachable R (R.1, R.2.1, R.2.2 + z) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine reach_of_eq (reach_mul h (z * 4⁻¹).val R) ?_
  rw [ZMod.natCast_zmod_val]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · ring
  · ring
  · rw [inv_mul_cancel_right₀ h4]

theorem reach_all2 (h : ∀ R : Pt p, (cliqueExpansion E).Reachable R (R.1 + 0, R.2.1 + -1, R.2.2 + 0))
    (y : ZMod p) (R : Pt p) : (cliqueExpansion E).Reachable R (R.1, R.2.1 + y, R.2.2) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine reach_of_eq (reach_mul h (-y).val R) ?_
  rw [ZMod.natCast_zmod_val]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem reach_all1 (h : ∀ R : Pt p, (cliqueExpansion E).Reachable R (R.1 + 1, R.2.1 + 0, R.2.2 + 0))
    (x : ZMod p) (R : Pt p) : (cliqueExpansion E).Reachable R (R.1 + x, R.2.1, R.2.2) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine reach_of_eq (reach_mul h x.val R) ?_
  rw [ZMod.natCast_zmod_val]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

section Steps

variable (hE : ∀ l : Pt p, ∃ a, E a = hedge C l)
include hE

/-- Two points of a common hyperedge are joined. -/
theorem reach_of_mem {l P Q : Pt p} (hP : P ∈ hedge C l) (hQ : Q ∈ hedge C l) :
    (cliqueExpansion E).Reachable P Q := by
  by_cases h : P = Q
  · subst h
    exact SimpleGraph.Reachable.refl P
  · obtain ⟨a, ha⟩ := hE l
    rw [← ha] at hP hQ
    exact SimpleGraph.Adj.reachable ⟨h, a, hP, hQ⟩

/-- **One step**: `P` and `stepPt c c' P` lie on the hyperedge of `lnThru P (P₁ − c)`. -/
theorem reach_stepPt {c c' : ZMod p} (hc : c ∈ C) (hc' : c' ∈ C) (P : Pt p) :
    (cliqueExpansion E).Reachable P (stepPt c c' P) := by
  have hP : P ∈ hedge C (lnThru P (P.1 - c)) := by
    rw [mem_hedge]
    refine ⟨inc_lnThru P _, ?_⟩
    show P.1 - (P.1 - c) ∈ C
    have e : P.1 - (P.1 - c) = c := by ring
    rw [e]
    exact hc
  have hQ : ptOn (lnThru P (P.1 - c)) (P.1 - c + c') ∈ hedge C (lnThru P (P.1 - c)) := by
    rw [mem_hedge]
    refine ⟨inc_ptOn _ _, ?_⟩
    show P.1 - c + c' - (P.1 - c) ∈ C
    have e : P.1 - c + c' - (P.1 - c) = c' := by ring
    rw [e]
    exact hc'
  refine reach_of_eq (reach_of_mem hE hP hQ) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [ptOn, lnThru, stepPt] <;> ring

/-- **`T_δ`**: the steps with offsets `(2, 2 + δ)` and `(2, 2 − δ)`. -/
theorem reach_T (h2 : (2 : ZMod p) ∈ C) {δ : ZMod p} (hp : 2 + δ ∈ C) (hm : 2 - δ ∈ C) (P : Pt p) :
    (cliqueExpansion E).Reachable P (P.1, P.2.1 - δ ^ 2, P.2.2 - δ ^ 2 * P.1 - δ ^ 3) := by
  refine reach_of_eq ((reach_stepPt hE h2 hp P).trans (reach_stepPt hE h2 hm _)) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [stepPt] <;> ring

end Steps

section Shifts

variable (hE : ∀ l : Pt p, ∃ a, E a = hedge C l) (hC : ∀ k : ℕ, k ≤ 4 → (k : ZMod p) ∈ C)
include hE hC

theorem reach_T1 (P : Pt p) : (cliqueExpansion E).Reachable P (P.1, P.2.1 - 1, P.2.2 - P.1 - 1) := by
  have h2 : (2 : ZMod p) ∈ C := by simpa using hC 2 (by norm_num)
  have h3 : (2 : ZMod p) + 1 ∈ C := by
    have e : (2 : ZMod p) + 1 = 3 := by norm_num
    rw [e]
    simpa using hC 3 (by norm_num)
  have h1 : (2 : ZMod p) - 1 ∈ C := by
    have e : (2 : ZMod p) - 1 = 1 := by norm_num
    rw [e]
    simpa using hC 1 (by norm_num)
  refine reach_of_eq (reach_T hE h2 h3 h1 P) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- `R` and `R + (0, 0, 4)` are joined: `T_1⁴(P)` and `T_2(P)` for `P = (R₁, R₂ + 4, R₃ + 4 R₁ + 8)`. -/
theorem reach_shift3_four (R : Pt p) : (cliqueExpansion E).Reachable R (R.1 + 0, R.2.1 + 0, R.2.2 + 4) := by
  have h2 : (2 : ZMod p) ∈ C := by simpa using hC 2 (by norm_num)
  have h4 : (2 : ZMod p) + 2 ∈ C := by
    have e : (2 : ZMod p) + 2 = 4 := by norm_num
    rw [e]
    simpa using hC 4 (by norm_num)
  have h0 : (2 : ZMod p) - 2 ∈ C := by
    rw [sub_self]
    simpa using hC 0 (by norm_num)
  have hA : (cliqueExpansion E).Reachable (R.1, R.2.1 + 4, R.2.2 + 4 * R.1 + 8) R := by
    refine reach_of_eq (reach_T hE h2 h4 h0 (R.1, R.2.1 + 4, R.2.2 + 4 * R.1 + 8)) ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have hB : (cliqueExpansion E).Reachable (R.1, R.2.1 + 4, R.2.2 + 4 * R.1 + 8) (R.1 + 0, R.2.1 + 0, R.2.2 + 4) := by
    refine reach_of_eq ((((reach_T1 hE hC _).trans (reach_T1 hE hC _)).trans (reach_T1 hE hC _)).trans
      (reach_T1 hE hC _)) ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  exact hA.symm.trans hB

theorem reach_shift3 (hp4 : 4 < p) (z : ZMod p) (R : Pt p) :
    (cliqueExpansion E).Reachable R (R.1, R.2.1, R.2.2 + z) :=
  reach_all3 (reach_shift3_four hE hC) (four_ne_zero_of hp4) z R

theorem reach_shift2 (hp4 : 4 < p) (y : ZMod p) (R : Pt p) :
    (cliqueExpansion E).Reachable R (R.1, R.2.1 + y, R.2.2) := by
  refine reach_all2 (fun R => ?_) y R
  refine reach_of_eq ((reach_T1 hE hC R).trans (reach_shift3 hE hC hp4 (R.1 + 1) _)) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem reach_shift1 (hp4 : 4 < p) (x : ZMod p) (R : Pt p) :
    (cliqueExpansion E).Reachable R (R.1 + x, R.2.1, R.2.2) := by
  have h0 : (0 : ZMod p) ∈ C := by simpa using hC 0 (by norm_num)
  have h1 : (1 : ZMod p) ∈ C := by simpa using hC 1 (by norm_num)
  refine reach_all1 (fun R => ?_) x R
  refine reach_of_eq (((reach_stepPt hE h0 h1 R).trans (reach_shift2 hE hC hp4 (-R.1) _)).trans
    (reach_shift3 hE hC hp4 (-(R.1 * R.1 - R.2.1)) _)) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [stepPt] <;> ring

/-- **The clique expansion of the `D(3, p)` hypergraph is connected** (`p > 4` prime, `0, …, 4 ∈ C`). -/
theorem connected (hp4 : 4 < p) : (cliqueExpansion E).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(0, 0, 0), fun w => ?_⟩
  refine reach_of_eq (((reach_shift1 hE hC hp4 w.1 _).trans (reach_shift2 hE hC hp4 w.2.1 _)).trans
    (reach_shift3 hE hC hp4 w.2.2 _)) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

end Shifts

end LUConnected
end PtolCAT0
