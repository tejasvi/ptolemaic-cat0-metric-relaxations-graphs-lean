import PtolCAT0.FanoPad
import PtolCAT0.SntKsOmega
import PtolCAT0.Spec17

/-!
# The tripod bound for `G_t`

* `crossEdges_cliques`: for a decomposition into cliques, the cross edges between two colour classes are counted clique
  by clique, `e(π⁻¹ i, π⁻¹ j) = ∑_a |K_a ∩ π⁻¹ i| |K_a ∩ π⁻¹ j|` for `i ≠ j`.
* `cross01`, `cross02`, `cross12`: for `G_t` (`t = 7 + n`) and its colouring the cross-edge counts are `2t`, `2t − 1`,
  `t + 1`.
* `omega_val`: since `(x + y) z − xy = 5t − 1 > 0`, `ω(2t, 2t − 1, t + 1) = (8t² + t − 1)²/(8t(t + 1)(2t − 1))` and
  `4t − ω(2t, 2t − 1, t + 1) = 1 − (5t − 1)²/(8t(t + 1)(2t − 1))`.
* `gap_le`: hence `4t − L(G_t) ≤ 1 − (5t − 1)²/(8t(t + 1)(2t − 1))`.
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace FanoPad

/-- Cross edges of a colouring, counted clique by clique. -/
theorem crossEdges_cliques {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) (π : V → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    crossEdges G π i j = ∑ a, (((K a).filter fun v => π v = i).card : ℝ) * ((K a).filter fun v => π v = j).card := by
  rw [Tripod.crossEdges_eq_sum]
  have e1 : ∀ u v, (if π u = i ∧ π v = j then (if G.Adj u v then (1 : ℝ) else 0) else 0) =
      (if G.Adj u v then (if π u = i ∧ π v = j then (1 : ℝ) else 0) else 0) := by
    intro u v
    split_ifs <;> rfl
  simp only [e1]
  rw [SDP.clique_sum G hK]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e3 : ∀ u v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then (if π u = i ∧ π v = j then (1 : ℝ) else 0) else 0) =
      (if u ∈ K a ∧ π u = i then (1 : ℝ) else 0) * (if v ∈ K a ∧ π v = j then 1 else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      by_cases h1 : π u = i
      · have h2 : ¬ π u = j := fun h => hij (h1.symm.trans h)
        simp [h2]
      · simp [h1]
    · by_cases h1 : u ∈ K a <;> by_cases h2 : v ∈ K a <;> by_cases h3 : π u = i <;> by_cases h4 : π v = j <;>
        simp [h1, h2, h3, h4, huv]
  simp only [e3]
  rw [← Finset.sum_mul_sum, SntKs.sum_ind_and, SntKs.sum_ind_and]

variable (n : ℕ)

/-- `e(0, 1) = 14 + 2n = 2t`. -/
theorem cross01 : crossEdges (gtGraph n) (gtCol n) 0 1 = 2 * ((7 + n : ℕ) : ℝ) := by
  rw [crossEdges_cliques (gtGraph n) (decomp n) (gtCol n) (i := 0) (j := 1) (by decide), Fin.sum_univ_add]
  simp only [fano_prof, pend_card0, pend_card1]
  rw [fano_cross01]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `e(0, 2) = 13 + 2n = 2t − 1`. -/
theorem cross02 : crossEdges (gtGraph n) (gtCol n) 0 2 = 2 * ((7 + n : ℕ) : ℝ) - 1 := by
  rw [crossEdges_cliques (gtGraph n) (decomp n) (gtCol n) (i := 0) (j := 2) (by decide), Fin.sum_univ_add]
  simp only [fano_prof, pend_card0, pend_card2]
  rw [fano_cross02]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `e(1, 2) = 8 + n = t + 1`. -/
theorem cross12 : crossEdges (gtGraph n) (gtCol n) 1 2 = ((7 + n : ℕ) : ℝ) + 1 := by
  rw [crossEdges_cliques (gtGraph n) (decomp n) (gtCol n) (i := 1) (j := 2) (by decide), Fin.sum_univ_add]
  simp only [fano_prof, pend_card1, pend_card2]
  rw [fano_cross12]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `4t − ω(2t, 2t − 1, t + 1) = 1 − (5t − 1)²/(8t(t + 1)(2t − 1))` for `t ≥ 7`. -/
theorem omega_val {T : ℝ} (hT : 7 ≤ T) : 4 * T - omega (2 * T) (2 * T - 1) (T + 1) = minT7Bound T := by
  rw [Tripod.omega_eq_of (x := 2 * T) (y := 2 * T - 1) (z := T + 1) (a := 2 * T) (b := 2 * T - 1) (c := T + 1) ?_ ?_
    (by ring)]
  · have h : 0 < T + 1 ∧ 2 * T * (2 * T - 1) < (2 * T + (2 * T - 1)) * (T + 1) :=
      ⟨by linarith, by nlinarith⟩
    have h0 : T ≠ 0 := ne_of_gt (by linarith)
    have h1 : 2 * T - 1 ≠ 0 := ne_of_gt (by linarith)
    have h2 : T + 1 ≠ 0 := ne_of_gt (by linarith)
    have hD : 8 * T * (T + 1) * (2 * T - 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0) h2) h1
    have e : 4 * (2 * T) * (2 * T - 1) * (T + 1) = 8 * T * (T + 1) * (2 * T - 1) := by ring
    have hA : (2 * T * (2 * T - 1) + (2 * T - 1) * (T + 1) + (T + 1) * (2 * T)) ^ 2 =
        (4 * T - 1) * (8 * T * (T + 1) * (2 * T - 1)) + (5 * T - 1) ^ 2 := by ring
    rw [omegaSorted, ite_eq_left h, minT7Bound, e, hA, add_div, mul_div_assoc, div_self hD, mul_one]
    ring
  · exact max_eq_left (max_le (by linarith) (by linarith))
  · rw [min_eq_right (show T + 1 ≤ 2 * T - 1 by linarith), min_eq_right (show T + 1 ≤ 2 * T by linarith)]

/-- **The tripod bound**: `4t − L(G_t) ≤ 1 − (5t − 1)²/(8t(t + 1)(2t − 1))` for `t = 7 + n`. -/
theorem gap_le : 4 * ((7 + n : ℕ) : ℝ) - tripodL (gtGraph n) ≤ minT7Bound ((7 + n : ℕ) : ℝ) := by
  have hle : omega (crossEdges (gtGraph n) (gtCol n) 0 1) (crossEdges (gtGraph n) (gtCol n) 0 2)
      (crossEdges (gtGraph n) (gtCol n) 1 2) ≤ tripodL (gtGraph n) :=
    le_csSup (Tripod.tripodL_bddAbove (gtGraph n)) ⟨gtCol n, rfl⟩
  rw [cross01, cross02, cross12] at hle
  have hT : (7 : ℝ) ≤ ((7 + n : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith [omega_val hT]

end FanoPad

end PtolCAT0
