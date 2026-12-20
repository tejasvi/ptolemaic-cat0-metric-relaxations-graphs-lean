import PtolCAT0.Capacity

/-!
# The quadratic form `λᵀDλ`: test measures

Complements to `PtolCAT0.Capacity`:

* `2λᵀDλ ≤ Cq(d)` in expanded form; `Cq(d) ≤ c` as soon as `2λᵀDλ ≤ c` on `Δ_V` and `c ≥ 0`; a pseudometric is
  nonnegative;
* the bilinear expansion of `λᵀDλ` for symmetric `d`, and its values on the point masses `1_w` and the uniform
  measures `1_Q/|Q|`.
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace CapQ

variable {V : Type*} [Fintype V]

/-- `2 λᵀDλ ≤ Cq(d)` for every `λ ∈ Δ_V`. -/
theorem two_quad_le_capacity (d : V → V → ℝ) {l : V → ℝ} (hl : l ∈ simplex V) :
    2 * ∑ u, ∑ v, l u * l v * d u v ≤ capacity d :=
  Cap.two_qf_le_capacity d hl

/-- `Cq(d) ≤ c` if `2 λᵀDλ ≤ c` for every `λ ∈ Δ_V` and `c ≥ 0`. -/
theorem capacity_le_of {d : V → V → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ l ∈ simplex V, 2 * ∑ u, ∑ v, l u * l v * d u v ≤ c) : capacity d ≤ c := by
  unfold capacity
  have h' : sSup {r | ∃ l ∈ simplex V, r = ∑ u, ∑ v, l u * l v * d u v} ≤ c / 2 :=
    Real.sSup_le (by rintro r ⟨l, hl, rfl⟩; linarith [h l hl]) (by linarith)
  linarith

theorem pseudometric_nonneg {X : Type*} {d : X → X → ℝ} (hd : IsPseudometric d) (x y : X) : 0 ≤ d x y := by
  have h := hd.2.2 x y x
  rw [hd.1 x, hd.2.1 y x] at h
  linarith

/-! ### Bilinear expansion -/

theorem quad_add_smul {d : V → V → ℝ} (hsym : ∀ u v, d u v = d v u) (a b : V → ℝ) (c : ℝ) :
    ∑ u, ∑ v, (a u + c * b u) * (a v + c * b v) * d u v =
      ∑ u, ∑ v, a u * a v * d u v + 2 * c * ∑ u, ∑ v, a u * b v * d u v +
        c ^ 2 * ∑ u, ∑ v, b u * b v * d u v := by
  have hswap : ∑ u, ∑ v, b u * a v * d u v = ∑ u, ∑ v, a u * b v * d u v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hsym]
    ring
  have e : ∀ u v, (a u + c * b u) * (a v + c * b v) * d u v =
      a u * a v * d u v + c * (a u * b v * d u v) + c * (b u * a v * d u v) +
        c ^ 2 * (b u * b v * d u v) := by
    intro u v
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
  ring

theorem quad_smul (d : V → V → ℝ) (a : V → ℝ) (k : ℝ) :
    ∑ u, ∑ v, (k * a u) * (k * a v) * d u v = k ^ 2 * ∑ u, ∑ v, a u * a v * d u v := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

variable [DecidableEq V]

/-- The point mass `1_w`. -/
def ind (w : V) : V → ℝ := fun x => if x = w then 1 else 0

omit [Fintype V] in
theorem ind_nonneg (w x : V) : 0 ≤ ind w x := by
  unfold ind
  split_ifs <;> norm_num

theorem sum_ind (w : V) : ∑ x, ind w x = 1 := by
  simp [ind]

theorem bil_ind (d : V → V → ℝ) (a : V → ℝ) (w : V) :
    ∑ u, ∑ v, a u * ind w v * d u v = ∑ u, a u * d u w := by
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [ind]

theorem sum_ind_mul (w : V) (f : V → ℝ) : ∑ x, ind w x * f x = f w := by
  simp [ind]

theorem quad_ind (d : V → V → ℝ) (w : V) : ∑ u, ∑ v, ind w u * ind w v * d u v = d w w := by
  simp [ind]

/-- The uniform measure `1_Q/|Q|`. -/
noncomputable def unif (Q : Finset V) : V → ℝ := fun x => if x ∈ Q then 1 / (Q.card : ℝ) else 0

omit [Fintype V] in
theorem unif_nonneg (Q : Finset V) (x : V) : 0 ≤ unif Q x := by
  unfold unif
  split_ifs <;> positivity

theorem sum_unif_mul (Q : Finset V) (f : V → ℝ) :
    ∑ v, unif Q v * f v = 1 / (Q.card : ℝ) * ∑ v ∈ Q, f v := by
  have e : ∀ v, unif Q v * f v = if v ∈ Q then 1 / (Q.card : ℝ) * f v else 0 := by
    intro v
    unfold unif
    split_ifs <;> ring
  simp only [e]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]

theorem sum_unif (Q : Finset V) (hQ : Q.Nonempty) : ∑ v, unif Q v = 1 := by
  have h := sum_unif_mul Q (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [h]
  have : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
  field_simp

theorem quad_unif (d : V → V → ℝ) (Q : Finset V) :
    ∑ u, ∑ v, unif Q u * unif Q v * d u v = (1 / (Q.card : ℝ)) ^ 2 * ∑ u ∈ Q, ∑ v ∈ Q, d u v := by
  have e : ∀ u, ∑ v, unif Q u * unif Q v * d u v = unif Q u * ∑ v, unif Q v * d u v := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  simp only [e, sum_unif_mul]
  rw [← Finset.mul_sum]
  ring

end CapQ

end PtolCAT0
