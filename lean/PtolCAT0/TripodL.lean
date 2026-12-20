import PtolCAT0.Tripod

/-!
# `L(G) ≤ κ_Hilb(G)` (Lemma 1.1, `main.tex` l.97–120)

Let `V = A ⊔ B ⊔ C` have cross-edge counts `x = e(A,B) ≥ y = e(A,C) ≥ z = e(B,C)` (after relabelling the blocks,
`crossEdges_relabel`). Both pseudometrics of the proof are block pseudometrics `symD a₀₁ a₀₂ a₁₂ ∘ q` whose values
satisfy the triangle inequalities, hence are realized by planar triangles (`symD_le_kappaHilb`):

* if `(x + y) z ≤ xy` or `z = 0`: the cut metric of `(A, B ∪ C)`, with `Cq ≤ 1` (`4Λ_A(1 − Λ_A) ≤ 1`) and edge sum
  `x + y`;
* if `z > 0` and `xy < (x + y) z`: the tripod metric with legs `α_i = 1/u_i`, `u_A = (x+y)z − xy`,
  `u_B = (x+z)y − xz`, `u_C = (y+z)x − yz`; `Cq ≤ ∑ α_i − 1/H`, `H = xy + yz + zx`, by the sum-of-squares identity
  `∑ α_i − 1/H − 4 ∑ α_i Λ_i (1 − Λ_i) = 4 ∑ α_i (Λ_i − Λ_i^*)²` (`tripod_sos`), and
  `∑_E d = (H²/(4xyz)) (∑ α_i − 1/H)` (`tripod_identity`), so the ratio is at least `ω(x, y, z) = H²/(4xyz)`.
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Tripod

/-- The symmetric matrix on `Fin 3` with zero diagonal and off-diagonal entries `a₀₁, a₀₂, a₁₂`. -/
def symD (a01 a02 a12 : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, a01, a02], ![a01, 0, a12], ![a02, a12, 0]]

theorem symD_diag (a01 a02 a12 : ℝ) (i : Fin 3) : symD a01 a02 a12 i i = 0 := by
  fin_cases i <;> simp [symD]

theorem symD_symm (a01 a02 a12 : ℝ) (i j : Fin 3) : symD a01 a02 a12 i j = symD a01 a02 a12 j i := by
  fin_cases i <;> fin_cases j <;> simp [symD]

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edgeSum_symD (q : V → Fin 3) (a01 a02 a12 : ℝ) :
    edgeSum G (fun u v => symD a01 a02 a12 (q u) (q v)) =
      a01 * crossEdges G q 0 1 + a02 * crossEdges G q 0 2 + a12 * crossEdges G q 1 2 := by
  rw [edgeSum_block G q _ (symD_diag a01 a02 a12) (symD_symm a01 a02 a12)]
  simp [symD]

theorem qf_symD (q : V → Fin 3) (a01 a02 a12 : ℝ) (l : V → ℝ) :
    Cap.qf (fun u v => symD a01 a02 a12 (q u) (q v)) l =
      2 * (a01 * blockMass q l 0 * blockMass q l 1 + a02 * blockMass q l 0 * blockMass q l 2 +
        a12 * blockMass q l 1 * blockMass q l 2) := by
  rw [qf_block]
  simp only [Fin.sum_univ_three, symD]
  simp
  ring

/-- **A block pseudometric with triangle-inequality values gives a lower bound for `κ_Hilb`**: if
`2 λᵀ D λ ≤ B` on the simplex, then `∑_E d / B ≤ κ_Hilb(G)`. -/
theorem symD_le_kappaHilb (q : V → Fin 3) {a01 a02 a12 : ℝ} (ha : 0 < a01) (hb : 0 ≤ a02) (hc : 0 ≤ a12)
    (h1 : a12 ≤ a01 + a02) (h2 : a01 ≤ a02 + a12) (h3 : a02 ≤ a01 + a12) {u v : V} (hadj : G.Adj u v)
    (hu : q u = 0) (hv : q v = 1) {B : ℝ}
    (hB : ∀ l ∈ simplex V, 2 * Cap.qf (fun u v => symD a01 a02 a12 (q u) (q v)) l ≤ B) :
    (a01 * crossEdges G q 0 1 + a02 * crossEdges G q 0 2 + a12 * crossEdges G q 1 2) / B ≤ kappaHilb G := by
  obtain ⟨P, hP01, hP02, hP12⟩ := exists_triangle ha hb hc h1 h2 h3
  have hP := dist_eq_of_triangle (symD_diag a01 a02 a12) (symD_symm a01 a02 a12) (P := P)
    (by rw [hP01]; rfl) (by rw [hP02]; rfl) (by rw [hP12]; rfl)
  have hdist : (fun u v => symD a01 a02 a12 (q u) (q v)) = fun u v => dist (P (q u)) (P (q v)) := by
    funext u v
    rw [hP]
  have hd : IsPseudometric fun u v => symD a01 a02 a12 (q u) (q v) := by
    rw [hdist]
    exact NegType.isPseudometric_dist _
  have huv : symD a01 a02 a12 (q u) (q v) = a01 := by
    rw [hu, hv]
    rfl
  have hne : (fun u v => symD a01 a02 a12 (q u) (q v)) ≠ 0 := by
    intro h
    have h' := congrFun (congrFun h u) v
    simp only [Pi.zero_apply] at h'
    rw [huv] at h'
    linarith
  have hV : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨u, v, G.ne_of_adj hadj⟩⟩
  have : Nonempty V := ⟨u⟩
  have hcapB := Cap.capacity_le (fun u v => symD a01 a02 a12 (q u) (q v)) hB
  have hcap := Cap.capacity_pos hd hne
  have hk := Cap.le_kappaOf G (M := fun d => ∃ (n : ℕ) (f : V → EuclideanSpace ℝ (Fin n)),
    ∀ u v, d u v = dist (f u) (f v)) hV hd ⟨2, fun w => P (q w), fun a b => (hP _ _).symm⟩ hne
  rw [edgeSum_symD] at hk
  have hE : 0 ≤ a01 * crossEdges G q 0 1 + a02 * crossEdges G q 0 2 + a12 * crossEdges G q 1 2 := by
    have := crossEdges_nonneg G q 0 1
    have := crossEdges_nonneg G q 0 2
    have := crossEdges_nonneg G q 1 2
    positivity
  exact (div_le_div_of_nonneg_left hE hcap hcapB).trans hk

/-- The cut case: `e(A,B) + e(A,C) ≤ κ_Hilb(G)` if `e(A,B) > 0`. -/
theorem cut_le_kappaHilb (q : V → Fin 3) (hx : 0 < crossEdges G q 0 1) :
    crossEdges G q 0 1 + crossEdges G q 0 2 ≤ kappaHilb G := by
  obtain ⟨u, v, hadj, hu, hv⟩ := exists_adj_of_crossEdges_pos G q hx
  have h := symD_le_kappaHilb G q (a01 := 1) (a02 := 1) (a12 := 0) one_pos zero_le_one le_rfl (by norm_num)
    (by norm_num) (by norm_num) hadj hu hv (B := 1) fun l hl => by
      rw [qf_symD]
      have hs := blockMass_sum q hl
      have e : 2 * (2 * (1 * blockMass q l 0 * blockMass q l 1 + 1 * blockMass q l 0 * blockMass q l 2 +
          0 * blockMass q l 1 * blockMass q l 2)) =
          4 * blockMass q l 0 * (1 - blockMass q l 0) := by
        rw [show 1 - blockMass q l 0 = blockMass q l 1 + blockMass q l 2 by linarith]
        ring
      rw [e]
      nlinarith [sq_nonneg (2 * blockMass q l 0 - 1)]
  simpa using h

/-- The sum-of-squares bound for the tripod metric. -/
theorem tripod_sos {u0 u1 u2 L0 L1 L2 : ℝ} (h0 : 0 < u0) (h1 : 0 < u1) (h2 : 0 < u2) (hL : L0 + L1 + L2 = 1) :
    4 * ((1 / u0 + 1 / u1) * L0 * L1 + (1 / u0 + 1 / u2) * L0 * L2 + (1 / u1 + 1 / u2) * L1 * L2) ≤
      1 / u0 + 1 / u1 + 1 / u2 - 1 / (u0 + u1 + u2) := by
  have hH : 0 < u0 + u1 + u2 := by linarith
  have key : 1 / u0 + 1 / u1 + 1 / u2 - 1 / (u0 + u1 + u2) -
      4 * ((1 / u0 + 1 / u1) * L0 * L1 + (1 / u0 + 1 / u2) * L0 * L2 + (1 / u1 + 1 / u2) * L1 * L2) =
      4 * (1 / u0 * (L0 - (1 - u0 / (u0 + u1 + u2)) / 2) ^ 2 + 1 / u1 * (L1 - (1 - u1 / (u0 + u1 + u2)) / 2) ^ 2 +
        1 / u2 * (L2 - (1 - u2 / (u0 + u1 + u2)) / 2) ^ 2) := by
    have hL2 : L2 = 1 - L0 - L1 := by linarith
    rw [hL2]
    field_simp
    ring
  have hnn : 0 ≤ 4 * (1 / u0 * (L0 - (1 - u0 / (u0 + u1 + u2)) / 2) ^ 2 +
      1 / u1 * (L1 - (1 - u1 / (u0 + u1 + u2)) / 2) ^ 2 + 1 / u2 * (L2 - (1 - u2 / (u0 + u1 + u2)) / 2) ^ 2) := by
    positivity
  linarith

theorem tripod_identity_aux {x y z u0 u1 u2 H : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h0 : u0 ≠ 0)
    (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (hH : H ≠ 0) (e0 : u0 = (x + y) * z - x * y) (e1 : u1 = (x + z) * y - x * z)
    (e2 : u2 = (y + z) * x - y * z) (eH : H = x * y + y * z + z * x) :
    (1 / u0 + 1 / u1) * x + (1 / u0 + 1 / u2) * y + (1 / u1 + 1 / u2) * z =
      H ^ 2 / (4 * x * y * z) * (1 / u0 + 1 / u1 + 1 / u2 - 1 / H) := by
  field_simp
  subst e0 e1 e2 eH
  ring

/-- The edge sum of the tripod metric in terms of its capacity bound. -/
theorem tripod_identity {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h0 : (x + y) * z - x * y ≠ 0)
    (h1 : (x + z) * y - x * z ≠ 0) (h2 : (y + z) * x - y * z ≠ 0) (hH : x * y + y * z + z * x ≠ 0) :
    (1 / ((x + y) * z - x * y) + 1 / ((x + z) * y - x * z)) * x +
        (1 / ((x + y) * z - x * y) + 1 / ((y + z) * x - y * z)) * y +
        (1 / ((x + z) * y - x * z) + 1 / ((y + z) * x - y * z)) * z =
      (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) *
        (1 / ((x + y) * z - x * y) + 1 / ((x + z) * y - x * z) + 1 / ((y + z) * x - y * z) -
          1 / (x * y + y * z + z * x)) :=
  tripod_identity_aux hx.ne' hy.ne' hz.ne' h0 h1 h2 hH rfl rfl rfl rfl

/-- The tripod case: `ω(x,y,z) = H²/(4xyz) ≤ κ_Hilb(G)`. -/
theorem tripod_le_kappaHilb (q : V → Fin 3) (hxy : crossEdges G q 0 2 ≤ crossEdges G q 0 1)
    (hyz : crossEdges G q 1 2 ≤ crossEdges G q 0 2) (hz : 0 < crossEdges G q 1 2)
    (hlt : crossEdges G q 0 1 * crossEdges G q 0 2 < (crossEdges G q 0 1 + crossEdges G q 0 2) * crossEdges G q 1 2) :
    (crossEdges G q 0 1 * crossEdges G q 0 2 + crossEdges G q 0 2 * crossEdges G q 1 2 +
        crossEdges G q 1 2 * crossEdges G q 0 1) ^ 2 /
      (4 * crossEdges G q 0 1 * crossEdges G q 0 2 * crossEdges G q 1 2) ≤ kappaHilb G := by
  obtain ⟨u, v, hadj, hu, hv⟩ := exists_adj_of_crossEdges_pos G q (lt_of_lt_of_le hz (hyz.trans hxy))
  generalize hX : crossEdges G q 0 1 = x at *
  generalize hY : crossEdges G q 0 2 = y at *
  generalize hZ : crossEdges G q 1 2 = z at *
  have hy : 0 < y := lt_of_lt_of_le hz hyz
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have h0 : 0 < (x + y) * z - x * y := by linarith
  have h1 : 0 < (x + z) * y - x * z := by nlinarith
  have h2 : 0 < (y + z) * x - y * z := by nlinarith
  have hH : 0 < x * y + y * z + z * x := by positivity
  have hsum : (x + y) * z - x * y + ((x + z) * y - x * z) + ((y + z) * x - y * z) = x * y + y * z + z * x := by
    ring
  have i0 := one_div_pos.mpr h0
  have i1 := one_div_pos.mpr h1
  have i2 := one_div_pos.mpr h2
  have hHlt : 1 / (x * y + y * z + z * x) < 1 / ((x + y) * z - x * y) :=
    one_div_lt_one_div_of_lt h0 (by linarith)
  have hB : 0 < 1 / ((x + y) * z - x * y) + 1 / ((x + z) * y - x * z) + 1 / ((y + z) * x - y * z) -
      1 / (x * y + y * z + z * x) := by linarith
  have h := symD_le_kappaHilb G q (a01 := 1 / ((x + y) * z - x * y) + 1 / ((x + z) * y - x * z))
    (a02 := 1 / ((x + y) * z - x * y) + 1 / ((y + z) * x - y * z))
    (a12 := 1 / ((x + z) * y - x * z) + 1 / ((y + z) * x - y * z)) (by positivity) (by positivity)
    (by positivity) (by linarith) (by linarith) (by linarith) hadj hu hv
    (B := 1 / ((x + y) * z - x * y) + 1 / ((x + z) * y - x * z) + 1 / ((y + z) * x - y * z) -
      1 / (x * y + y * z + z * x)) fun l hl => by
      rw [qf_symD]
      have hs := tripod_sos h0 h1 h2 (blockMass_sum q hl)
      rw [hsum] at hs
      linarith
  rw [hX, hY, hZ, tripod_identity hx hy hz h0.ne' h1.ne' h2.ne' hH.ne', mul_div_assoc, div_self hB.ne',
    mul_one] at h
  exact h

/-- For sorted cross-edge counts `x ≥ y ≥ z`, `ω(x, y, z) ≤ κ_Hilb(G)`. -/
theorem omegaSorted_le_kappaHilb (q : V → Fin 3) (hxy : crossEdges G q 0 2 ≤ crossEdges G q 0 1)
    (hyz : crossEdges G q 1 2 ≤ crossEdges G q 0 2) :
    omegaSorted (crossEdges G q 0 1) (crossEdges G q 0 2) (crossEdges G q 1 2) ≤ kappaHilb G := by
  unfold omegaSorted
  split_ifs with hcond
  · exact tripod_le_kappaHilb G q hxy hyz hcond.1 hcond.2
  · rcases (crossEdges_nonneg G q 0 1).eq_or_lt with h | h
    · have hy : crossEdges G q 0 2 = 0 := le_antisymm (h ▸ hxy) (crossEdges_nonneg G q 0 2)
      rw [← h, hy, add_zero]
      exact Cap.kappaOf_nonneg G _
    · exact cut_le_kappaHilb G q h

theorem omega_le_of_relabel (q : V → Fin 3) (τ τ' : Fin 3 → Fin 3) (hτ : ∀ a b, τ a = b ↔ a = τ' b)
    {x y z : ℝ} (hx : crossEdges G q (τ' 0) (τ' 1) = x) (hy : crossEdges G q (τ' 0) (τ' 2) = y)
    (hz : crossEdges G q (τ' 1) (τ' 2) = z) (hxy : y ≤ x) (hyz : z ≤ y) : omegaSorted x y z ≤ kappaHilb G := by
  have h := omegaSorted_le_kappaHilb G (fun v => τ (q v))
  simp only [crossEdges_relabel G q τ τ' hτ, hx, hy, hz] at h
  exact h hxy hyz

/-- **`L(G) ≤ κ_Hilb(G)`.** -/
theorem tripodL_le_kappaHilb : tripodL G ≤ kappaHilb G := by
  unfold tripodL
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  show omega (crossEdges G q 0 1) (crossEdges G q 0 2) (crossEdges G q 1 2) ≤ kappaHilb G
  have s10 := crossEdges_symm G q 1 0
  have s20 := crossEdges_symm G q 2 0
  have s21 := crossEdges_symm G q 2 1
  generalize hX : crossEdges G q 0 1 = x at *
  generalize hY : crossEdges G q 0 2 = y at *
  generalize hZ : crossEdges G q 1 2 = z at *
  rcases le_total y x with hxy | hxy <;> rcases le_total z y with hyz | hyz <;>
    rcases le_total z x with hxz | hxz
  · rw [omega_eq_of (a := x) (b := y) (c := z) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)]
    exact omega_le_of_relabel G q id id (fun a b => Iff.rfl) hX hY hZ hxy hyz
  · rw [omega_eq_of (a := x) (b := y) (c := z) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)]
    exact omega_le_of_relabel G q id id (fun a b => Iff.rfl) hX hY hZ hxy hyz
  · rw [omega_eq_of (a := x) (b := z) (c := y) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)]
    exact omega_le_of_relabel G q ![1, 0, 2] ![1, 0, 2] (by decide) (by simp [s10]) (by simp [hZ])
      (by simp [hY]) hxz hyz
  · rw [omega_eq_of (a := z) (b := x) (c := y) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)]
    exact omega_le_of_relabel G q ![2, 0, 1] ![1, 2, 0] (by decide) (by simp [hZ]) (by simp [s10])
      (by simp [s20]) hxz hxy
  · rw [omega_eq_of (a := y) (b := x) (c := z) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)]
    exact omega_le_of_relabel G q ![0, 2, 1] ![0, 2, 1] (by decide) (by simp [hY]) (by simp [hX])
      (by simp [s21]) hxy hxz
  · rw [omega_eq_of (a := y) (b := z) (c := x) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)]
    exact omega_le_of_relabel G q ![1, 2, 0] ![2, 0, 1] (by decide) (by simp [s20]) (by simp [s21])
      (by simp [hX]) hyz hxz
  · rw [omega_eq_of (a := z) (b := y) (c := x) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)]
    exact omega_le_of_relabel G q ![2, 1, 0] ![2, 1, 0] (by decide) (by simp [s21]) (by simp [s20])
      (by simp [s10]) hyz hxy
  · rw [omega_eq_of (a := z) (b := y) (c := x) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)]
    exact omega_le_of_relabel G q ![2, 1, 0] ![2, 1, 0] (by decide) (by simp [s21]) (by simp [s20])
      (by simp [s10]) hyz hxy

end Tripod

end PtolCAT0
