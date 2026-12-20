import PtolCAT0.Capacity
import PtolCAT0.NegType

/-!
# Block metrics of three-block partitions, triangles in the plane, and `MAXCUT(G) ≤ L(G)`

For `q : V → Fin 3` (the partition `V = A ⊔ B ⊔ C`) and a symmetric `D : Fin 3 → Fin 3 → ℝ` with zero diagonal, the
block pseudometric `d(u,v) = D(q u, q v)` has
* `∑_E d = D₀₁ e(A,B) + D₀₂ e(A,C) + D₁₂ e(B,C)` (`edgeSum_block`), with `e(·,·)` the cross-edge counts `crossEdges`;
* `λᵀ D λ = ∑_{a,b} D_{ab} Λ_a Λ_b` for the block masses `Λ_a = λ(q⁻¹ a)` (`qf_block`).
Any three numbers satisfying the triangle inequalities are the side lengths of a triangle in `ℝ²` (`exists_triangle`),
so block pseudometrics whose three values satisfy the triangle inequalities are Euclidean (`dist_eq_of_triangle`).
`MAXCUT(G) ≤ L(G)`: a cut is a three-block partition with an empty third block, and `ω(x, 0, 0) = x`
(`maxcut_le_tripodL`).
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Tripod

variable {V : Type*} [Fintype V]

theorem block_sum (q : V → Fin 3) (F : V → V → ℝ) (g : Fin 3 → Fin 3 → ℝ) :
    ∑ u, ∑ v, F u v * g (q u) (q v) =
      ∑ a, ∑ b, g a b * ∑ u, ∑ v, (if q u = a ∧ q v = b then F u v else 0) := by
  have e : ∀ u v, F u v * g (q u) (q v) =
      ∑ a, ∑ b, (if q u = a ∧ q v = b then g a b * F u v else 0) := by
    intro u v
    rw [Fintype.sum_eq_single (q u) (fun a ha => Finset.sum_eq_zero fun b _ => ite_eq_right fun h => ha h.1.symm),
      Fintype.sum_eq_single (q v) (fun b hb => ite_eq_right fun h => hb h.2.symm), ite_eq_left ⟨rfl, rfl⟩]
    ring
  calc ∑ u, ∑ v, F u v * g (q u) (q v)
      = ∑ u, ∑ v, ∑ a, ∑ b, (if q u = a ∧ q v = b then g a b * F u v else 0) := by simp only [e]
    _ = ∑ u, ∑ a, ∑ v, ∑ b, (if q u = a ∧ q v = b then g a b * F u v else 0) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u, ∑ a, ∑ b, ∑ v, (if q u = a ∧ q v = b then g a b * F u v else 0) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ u, ∑ b, ∑ v, (if q u = a ∧ q v = b then g a b * F u v else 0) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ u, ∑ v, (if q u = a ∧ q v = b then g a b * F u v else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum, mul_ite, mul_zero]

/-- The mass `Λ_a = ∑_{q v = a} λ_v` of the block `a`. -/
def blockMass (q : V → Fin 3) (l : V → ℝ) (a : Fin 3) : ℝ := ∑ v, if q v = a then l v else 0

theorem blockMass_nonneg (q : V → Fin 3) {l : V → ℝ} (hl : l ∈ simplex V) (a : Fin 3) : 0 ≤ blockMass q l a :=
  Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact hl.1 v
    · exact le_rfl

theorem blockMass_sum (q : V → Fin 3) {l : V → ℝ} (hl : l ∈ simplex V) :
    blockMass q l 0 + blockMass q l 1 + blockMass q l 2 = 1 := by
  rw [← Fin.sum_univ_three (blockMass q l)]
  unfold blockMass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact hl.2

theorem qf_block (q : V → Fin 3) (D : Fin 3 → Fin 3 → ℝ) (l : V → ℝ) :
    Cap.qf (fun u v => D (q u) (q v)) l = ∑ a, ∑ b, D a b * (blockMass q l a * blockMass q l b) := by
  have hb := block_sum q (fun u v => l u * l v) D
  unfold Cap.qf
  rw [hb]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  unfold blockMass
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : q u = a <;> by_cases h2 : q v = b <;> simp [h1, h2]

section Graph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem crossEdges_eq_sum (q : V → Fin 3) (a b : Fin 3) :
    crossEdges G q a b = ∑ u, ∑ v, (if q u = a ∧ q v = b then (if G.Adj u v then (1 : ℝ) else 0) else 0) := by
  unfold crossEdges
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : G.Adj u v <;> by_cases h2 : q u = a <;> by_cases h3 : q v = b <;> simp [h1, h2, h3]

theorem crossEdges_nonneg (q : V → Fin 3) (a b : Fin 3) : 0 ≤ crossEdges G q a b := Nat.cast_nonneg _

theorem crossEdges_symm (q : V → Fin 3) (a b : Fin 3) : crossEdges G q a b = crossEdges G q b a := by
  rw [crossEdges_eq_sum, crossEdges_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm v u]
  by_cases h1 : G.Adj u v <;> by_cases h2 : q u = b <;> by_cases h3 : q v = a <;> simp [h1, h2, h3]

theorem crossEdges_relabel (q : V → Fin 3) (τ τ' : Fin 3 → Fin 3) (h : ∀ a b, τ a = b ↔ a = τ' b)
    (a b : Fin 3) : crossEdges G (fun v => τ (q v)) a b = crossEdges G q (τ' a) (τ' b) := by
  unfold crossEdges
  rw [Finset.filter_congr fun uv _ => show (G.Adj uv.1 uv.2 ∧ τ (q uv.1) = a ∧ τ (q uv.2) = b) ↔
    (G.Adj uv.1 uv.2 ∧ q uv.1 = τ' a ∧ q uv.2 = τ' b) by rw [h, h]]

/-- A positive cross-edge count gives an edge between the two blocks. -/
theorem exists_adj_of_crossEdges_pos (q : V → Fin 3) {a b : Fin 3} (h : 0 < crossEdges G q a b) :
    ∃ u v, G.Adj u v ∧ q u = a ∧ q v = b := by
  unfold crossEdges at h
  obtain ⟨uv, huv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h)
  exact ⟨uv.1, uv.2, (Finset.mem_filter.mp huv).2⟩

/-- **Edge sums of block pseudometrics.** -/
theorem edgeSum_block (q : V → Fin 3) (D : Fin 3 → Fin 3 → ℝ) (hD0 : ∀ i, D i i = 0)
    (hDs : ∀ i j, D i j = D j i) :
    edgeSum G (fun u v => D (q u) (q v)) =
      D 0 1 * crossEdges G q 0 1 + D 0 2 * crossEdges G q 0 2 + D 1 2 * crossEdges G q 1 2 := by
  have e : ∀ u v, (if G.Adj u v then D (q u) (q v) else 0) =
      (if G.Adj u v then (1 : ℝ) else 0) * D (q u) (q v) := by
    intro u v
    split_ifs <;> simp
  have hb := block_sum q (fun u v => if G.Adj u v then (1 : ℝ) else 0) D
  have hc : ∀ a b, ∑ u, ∑ v, (if q u = a ∧ q v = b then (if G.Adj u v then (1 : ℝ) else 0) else 0) =
      crossEdges G q a b := fun a b => (crossEdges_eq_sum G q a b).symm
  unfold edgeSum
  simp only [e]
  rw [hb]
  simp only [hc, Fin.sum_univ_three, hD0, zero_mul, zero_add, add_zero]
  rw [crossEdges_symm G q 1 0, crossEdges_symm G q 2 0, crossEdges_symm G q 2 1, hDs 1 0, hDs 2 0, hDs 2 1]
  ring

/-- A two-block cut `π : V → Bool` as a three-block partition with empty third block. -/
def cutPart (p : V → Bool) : V → Fin 3 := fun v => if p v then 0 else 1

theorem cutValue_eq (p : V → Bool) : cutValue G p = crossEdges G (cutPart p) 0 1 := by
  have h := edgeSum_block G (cutPart p) (fun i j => if i = j then 0 else 1) (fun i => by simp)
    (fun i j => by simp [eq_comm])
  have h02 : crossEdges G (cutPart p) 0 2 = 0 := by
    unfold crossEdges
    simp [cutPart, apply_ite (fun x : Fin 3 => x = 2)]
  have h12 : crossEdges G (cutPart p) 1 2 = 0 := by
    unfold crossEdges
    simp [cutPart, apply_ite (fun x : Fin 3 => x = 2)]
  have hd : (fun u v => if cutPart p u = cutPart p v then (0 : ℝ) else 1) =
      fun u v => if p u = p v then 0 else 1 := by
    funext u v
    unfold cutPart
    cases p u <;> cases p v <;> simp
  rw [hd] at h
  unfold cutValue
  rw [h, h02, h12]
  simp

theorem omega_eq_of {x y z a b c : ℝ} (hmax : max x (max y z) = a) (hmin : min x (min y z) = c)
    (hmid : x + y + z - a - c = b) : omega x y z = omegaSorted a b c := by
  unfold omega
  simp only
  rw [hmax, hmin, hmid]

theorem omega_x00 {x : ℝ} (hx : 0 ≤ x) : omega x 0 0 = x := by
  rw [omega_eq_of (a := x) (b := 0) (c := 0) (by simp [hx]) (by simp [hx]) (by ring)]
  simp [omegaSorted]

theorem tripodL_bddAbove : BddAbove (Set.range fun p : V → Fin 3 =>
    omega (crossEdges G p 0 1) (crossEdges G p 0 2) (crossEdges G p 1 2)) :=
  (Set.finite_range _).bddAbove

/-- **`MAXCUT(G) ≤ L(G)`.** -/
theorem maxcut_le_tripodL : maxcut G ≤ tripodL G := by
  unfold maxcut
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  rw [cutValue_eq]
  have h02 : crossEdges G (cutPart p) 0 2 = 0 := by
    unfold crossEdges
    simp [cutPart, apply_ite (fun x : Fin 3 => x = 2)]
  have h12 : crossEdges G (cutPart p) 1 2 = 0 := by
    unfold crossEdges
    simp [cutPart, apply_ite (fun x : Fin 3 => x = 2)]
  have h := le_csSup (tripodL_bddAbove G) ⟨cutPart p, rfl⟩
  simp only [h02, h12, omega_x00 (crossEdges_nonneg G _ 0 1)] at h
  exact h

end Graph

/-! ### Triangles in the plane -/

/-- Three numbers satisfying the triangle inequalities are the side lengths of a triangle in `ℝ²`. -/
theorem exists_triangle {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : c ≤ a + b) (h2 : a ≤ b + c)
    (h3 : b ≤ a + c) :
    ∃ P : Fin 3 → EuclideanSpace ℝ (Fin 2), dist (P 0) (P 1) = a ∧ dist (P 0) (P 2) = b ∧ dist (P 1) (P 2) = c := by
  set p := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a) with hp_def
  have h2a : 0 < 2 * a := by linarith
  have hp1 : p ≤ b := by
    rw [div_le_iff₀ h2a]
    nlinarith [sq_nonneg (a - b), sq_nonneg c]
  have hp2 : -b ≤ p := by
    rw [le_div_iff₀ h2a]
    nlinarith
  have hpb : 0 ≤ b ^ 2 - p ^ 2 := by nlinarith
  set h := Real.sqrt (b ^ 2 - p ^ 2) with hh_def
  have hh : h ^ 2 = b ^ 2 - p ^ 2 := Real.sq_sqrt hpb
  have hap : 2 * a * p = a ^ 2 + b ^ 2 - c ^ 2 := by
    rw [hp_def]
    field_simp
  refine ⟨![!₂[0, 0], !₂[a, 0], !₂[p, h]], ?_, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.toLp_apply]
    rw [show (0 - a) ^ 2 + (0 - 0 : ℝ) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha.le]
  · rw [EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, PiLp.toLp_apply]
    rw [show (0 - p) ^ 2 + (0 - h) ^ 2 = b ^ 2 by rw [sub_sq, sub_sq, hh]; ring, Real.sqrt_sq hb]
  · rw [EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, PiLp.toLp_apply]
    rw [show (a - p) ^ 2 + (0 - h) ^ 2 = c ^ 2 by nlinarith [hh, hap], Real.sqrt_sq hc]

/-- A planar triangle realizes a symmetric `D` with zero diagonal on all pairs of vertices. -/
theorem dist_eq_of_triangle {D : Fin 3 → Fin 3 → ℝ} (hD0 : ∀ i, D i i = 0) (hDs : ∀ i j, D i j = D j i)
    {P : Fin 3 → EuclideanSpace ℝ (Fin 2)} (h01 : dist (P 0) (P 1) = D 0 1) (h02 : dist (P 0) (P 2) = D 0 2)
    (h12 : dist (P 1) (P 2) = D 1 2) : ∀ i j, dist (P i) (P j) = D i j := by
  have h10 : dist (P 1) (P 0) = D 1 0 := by rw [dist_comm, h01, hDs]
  have h20 : dist (P 2) (P 0) = D 2 0 := by rw [dist_comm, h02, hDs]
  have h21 : dist (P 2) (P 1) = D 2 1 := by rw [dist_comm, h12, hDs]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h10, h20, h21, hD0]

end Tripod

end PtolCAT0
