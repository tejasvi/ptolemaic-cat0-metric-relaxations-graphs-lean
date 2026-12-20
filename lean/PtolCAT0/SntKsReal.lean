import PtolCAT0.SntKsOmega

/-!
# Theorem 4.2(2), (i) ⇒ (v): realizing `ω` by at most three points of the plane

The value `ω(e(A,B), e(A,C), e(B,C))` of a three-block partition is bounded above by the ratio `∑_E d / Cq(d)` of a
block pseudometric `d(u,v) = D(π u, π v)` (the cut metric or the tripod metric of `TripodL`), realized by a planar
triangle. Here we record the realizing map `g : V → ℝ²`: it takes at most three values and is not constant
(`omega_realizes`, the analogue of `Tripod.tripodL_le_kappaHilb` with the map kept).
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace SntKs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- `r` is at most the ratio `∑_E d / Cq(d)` of the pseudometric of a nonconstant map `V → ℝ²` with at most three
values. -/
def Realizes (r : ℝ) : Prop :=
  ∃ g : V → EuclideanSpace ℝ (Fin 2), (∃ u v, g u ≠ g v) ∧ (univ.image g).card ≤ 3 ∧
    r ≤ edgeSum G (fun u v => dist (g u) (g v)) / capacity (fun u v => dist (g u) (g v))

open Tripod in
theorem symD_realizes (q : V → Fin 3) {a01 a02 a12 : ℝ} (ha : 0 < a01) (hb : 0 ≤ a02) (hc : 0 ≤ a12)
    (h1 : a12 ≤ a01 + a02) (h2 : a01 ≤ a02 + a12) (h3 : a02 ≤ a01 + a12) {u v : V} (_hadj : G.Adj u v)
    (hu : q u = 0) (hv : q v = 1) {B : ℝ}
    (hB : ∀ l ∈ simplex V, 2 * Cap.qf (fun u v => symD a01 a02 a12 (q u) (q v)) l ≤ B) :
    Realizes G ((a01 * crossEdges G q 0 1 + a02 * crossEdges G q 0 2 + a12 * crossEdges G q 1 2) / B) := by
  classical
  obtain ⟨P, hP01, hP02, hP12⟩ := exists_triangle ha hb hc h1 h2 h3
  have hP := dist_eq_of_triangle (symD_diag a01 a02 a12) (symD_symm a01 a02 a12) (P := P)
    (by rw [hP01]; rfl) (by rw [hP02]; rfl) (by rw [hP12]; rfl)
  have hdist : (fun u v => dist (P (q u)) (P (q v))) = fun u v => symD a01 a02 a12 (q u) (q v) := by
    funext u v
    rw [hP]
  have hd : IsPseudometric fun u v => symD a01 a02 a12 (q u) (q v) := by
    rw [← hdist]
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
  have : Nonempty V := ⟨u⟩
  have hcapB := Cap.capacity_le (fun u v => symD a01 a02 a12 (q u) (q v)) hB
  have hcap := Cap.capacity_pos hd hne
  have hE : 0 ≤ a01 * crossEdges G q 0 1 + a02 * crossEdges G q 0 2 + a12 * crossEdges G q 1 2 := by
    have := crossEdges_nonneg G q 0 1
    have := crossEdges_nonneg G q 0 2
    have := crossEdges_nonneg G q 1 2
    positivity
  refine ⟨fun w => P (q w), ⟨u, v, fun h => ?_⟩, ?_, ?_⟩
  · have h' : dist (P (q u)) (P (q v)) = 0 := by
      have h0 : P (q u) = P (q v) := h
      rw [h0, dist_self]
    rw [hP, huv] at h'
    linarith
  · calc (univ.image fun w => P (q w)).card ≤ (univ.image P).card :=
          Finset.card_le_card fun x hx => by
            obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_image_of_mem P (mem_univ _)
      _ ≤ (univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  · rw [hdist, edgeSum_symD]
    exact div_le_div_of_nonneg_left hE hcap hcapB

open Tripod in
theorem cut_realizes (q : V → Fin 3) (hx : 0 < crossEdges G q 0 1) :
    Realizes G (crossEdges G q 0 1 + crossEdges G q 0 2) := by
  obtain ⟨u, v, hadj, hu, hv⟩ := exists_adj_of_crossEdges_pos G q hx
  have h := symD_realizes G q (a01 := 1) (a02 := 1) (a12 := 0) one_pos zero_le_one le_rfl (by norm_num)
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

open Tripod in
theorem tripod_realizes (q : V → Fin 3) (hxy : crossEdges G q 0 2 ≤ crossEdges G q 0 1)
    (hyz : crossEdges G q 1 2 ≤ crossEdges G q 0 2) (hz : 0 < crossEdges G q 1 2)
    (hlt : crossEdges G q 0 1 * crossEdges G q 0 2 < (crossEdges G q 0 1 + crossEdges G q 0 2) * crossEdges G q 1 2) :
    Realizes G ((crossEdges G q 0 1 * crossEdges G q 0 2 + crossEdges G q 0 2 * crossEdges G q 1 2 +
        crossEdges G q 1 2 * crossEdges G q 0 1) ^ 2 /
      (4 * crossEdges G q 0 1 * crossEdges G q 0 2 * crossEdges G q 1 2)) := by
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
  have h := symD_realizes G q (a01 := 1 / ((x + y) * z - x * y) + 1 / ((x + z) * y - x * z))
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

theorem omegaSorted_realizes (q : V → Fin 3) (hxy : crossEdges G q 0 2 ≤ crossEdges G q 0 1)
    (hyz : crossEdges G q 1 2 ≤ crossEdges G q 0 2)
    (hpos : 0 < omegaSorted (crossEdges G q 0 1) (crossEdges G q 0 2) (crossEdges G q 1 2)) :
    Realizes G (omegaSorted (crossEdges G q 0 1) (crossEdges G q 0 2) (crossEdges G q 1 2)) := by
  unfold omegaSorted at hpos ⊢
  split_ifs with hcond
  · exact tripod_realizes G q hxy hyz hcond.1 hcond.2
  · rw [ite_eq_right hcond] at hpos
    rcases (Tripod.crossEdges_nonneg G q 0 1).eq_or_lt with h | h
    · have hy : crossEdges G q 0 2 = 0 := le_antisymm (h ▸ hxy) (Tripod.crossEdges_nonneg G q 0 2)
      rw [← h, hy] at hpos
      linarith
    · exact cut_realizes G q h

theorem realizes_of_relabel (q : V → Fin 3) (τ τ' : Fin 3 → Fin 3) (hτ : ∀ a b, τ a = b ↔ a = τ' b)
    {x y z : ℝ} (hx : crossEdges G q (τ' 0) (τ' 1) = x) (hy : crossEdges G q (τ' 0) (τ' 2) = y)
    (hz : crossEdges G q (τ' 1) (τ' 2) = z) (hxy : y ≤ x) (hyz : z ≤ y) (hpos : 0 < omegaSorted x y z) :
    Realizes G (omegaSorted x y z) := by
  have h := omegaSorted_realizes G (fun v => τ (q v))
  simp only [Tripod.crossEdges_relabel G q τ τ' hτ, hx, hy, hz] at h
  exact h hxy hyz hpos

/-- **`ω` is realized**: a three-block partition with `ω > 0` has its `ω` bounded by the ratio of a nonconstant map
into `ℝ²` with at most three values. -/
theorem omega_realizes (q : V → Fin 3)
    (hpos : 0 < omega (crossEdges G q 0 1) (crossEdges G q 0 2) (crossEdges G q 1 2)) :
    Realizes G (omega (crossEdges G q 0 1) (crossEdges G q 0 2) (crossEdges G q 1 2)) := by
  have s10 := Tripod.crossEdges_symm G q 1 0
  have s20 := Tripod.crossEdges_symm G q 2 0
  have s21 := Tripod.crossEdges_symm G q 2 1
  generalize hX : crossEdges G q 0 1 = x at *
  generalize hY : crossEdges G q 0 2 = y at *
  generalize hZ : crossEdges G q 1 2 = z at *
  rcases le_total y x with hxy | hxy <;> rcases le_total z y with hyz | hyz <;>
    rcases le_total z x with hxz | hxz
  · rw [Tripod.omega_eq_of (a := x) (b := y) (c := z) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)] at hpos ⊢
    exact realizes_of_relabel G q id id (fun a b => Iff.rfl) hX hY hZ hxy hyz hpos
  · rw [Tripod.omega_eq_of (a := x) (b := y) (c := z) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)] at hpos ⊢
    exact realizes_of_relabel G q id id (fun a b => Iff.rfl) hX hY hZ hxy hyz hpos
  · rw [Tripod.omega_eq_of (a := x) (b := z) (c := y) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)] at hpos ⊢
    exact realizes_of_relabel G q ![1, 0, 2] ![1, 0, 2] (by decide) (by simp [s10]) (by simp [hZ])
      (by simp [hY]) hxz hyz hpos
  · rw [Tripod.omega_eq_of (a := z) (b := x) (c := y) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)] at hpos ⊢
    exact realizes_of_relabel G q ![2, 0, 1] ![1, 2, 0] (by decide) (by simp [hZ]) (by simp [s10])
      (by simp [s20]) hxz hxy hpos
  · rw [Tripod.omega_eq_of (a := y) (b := x) (c := z) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)] at hpos ⊢
    exact realizes_of_relabel G q ![0, 2, 1] ![0, 2, 1] (by decide) (by simp [hY]) (by simp [hX])
      (by simp [s21]) hxy hxz hpos
  · rw [Tripod.omega_eq_of (a := y) (b := z) (c := x) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)] at hpos ⊢
    exact realizes_of_relabel G q ![1, 2, 0] ![2, 0, 1] (by decide) (by simp [s20]) (by simp [s21])
      (by simp [hX]) hyz hxz hpos
  · rw [Tripod.omega_eq_of (a := z) (b := y) (c := x) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)] at hpos ⊢
    exact realizes_of_relabel G q ![2, 1, 0] ![2, 1, 0] (by decide) (by simp [s21]) (by simp [s20])
      (by simp [s10]) hyz hxy hpos
  · rw [Tripod.omega_eq_of (a := z) (b := y) (c := x) (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring)] at hpos ⊢
    exact realizes_of_relabel G q ![2, 1, 0] ![2, 1, 0] (by decide) (by simp [s21]) (by simp [s20])
      (by simp [s10]) hyz hxy hpos

end SntKs

end PtolCAT0
