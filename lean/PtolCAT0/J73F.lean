import PtolCAT0.J73E
import PtolCAT0.AllJnK
import PtolCAT0.HierCat
import PtolCAT0.Hierarchy

/-!
# Theorem 6.11, Remark 6.12 and the consequences for Theorems 6.3 and 6.9(3), from Lemma 6.10 and the finite claim

All statements are proved from `stmt_lem_lk6_quant` (Lemma 6.10) and `stmt_j73_sts` (the finite `STS(7)` claim).
* Theorem 6.11: `κ ≤ κ_P` (Lemma 1.1), the bounds of `PtolCAT0.J73E`, and `SDP = κ_m = (s²/4) C(n,k−1)`
  (Theorem 6.1(1)).
* Remark 6.12: (1) is `PtolCAT0.J73E`; (2) the `C(k+4,3)` cliques `{T : T ∩ U = ∅}`, `|U| = 3`, of size `k + 1`
  decompose `J(k+4,k) ≅ J(k+4,4)` (complementation), so `SDP, κ_m ≤ ((k+1)²/4) C(k+4,3)` (Lemma 1.1), and
  `20 C(k+4,5) = k (k+1) C(k+4,3)` makes this `< (25/4) C(k+4,k−1)` iff `k > 4`; (3) is the computation of `L` and
  `κ_P` for `K_5` and `Λ(K_6)` in Theorem 6.3; (4) follows from (1)–(3).
* Theorem 6.3: `J(7,4) ≅ J(7,3)` by complementation; the equivalence adds the "if" direction.
-/

namespace PtolCAT0
namespace J73

open Finset KJnKComb AllJnK

theorem choose72 : Nat.choose 7 2 = 21 := by decide

theorem choose83 : Nat.choose 8 3 = 56 := by decide

/-- Theorem 6.11 for `J(7,3)`. -/
theorem j73_values (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) :
    kappaCAT (johnson 7 3) ≤ kappaP (johnson 7 3) ∧ kappaP (johnson 7 3) ≤ 525 / 4 - 1 / 45000 ∧
      (525 / 4 - 1 / 45000 : ℝ) < 525 / 4 ∧ sdp (johnson 7 3) = 525 / 4 ∧ kappaM (johnson 7 3) = 525 / 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, hsdp, hM⟩ := thm_polytabloid_1 7 3 (by norm_num) (by norm_num)
  refine ⟨(lem_hierarchy_cat (JV 7 3) (johnson 7 3)).2.2.1,
    kappaP_le_of (by norm_num) fun d hd => j73_edge h610 hsts hd, by norm_num, ?_, ?_⟩
  · rw [hsdp]
    norm_num [choose72]
  · rw [hM]
    norm_num [choose72]

/-- Theorem 6.11 for `J(8,4)`. -/
theorem j84_values (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) :
    kappaCAT (johnson 8 4) ≤ kappaP (johnson 8 4) ∧ kappaP (johnson 8 4) ≤ 350 - 1 / 16875 ∧
      (350 - 1 / 16875 : ℝ) < 350 ∧ sdp (johnson 8 4) = 350 ∧ kappaM (johnson 8 4) = 350 := by
  obtain ⟨-, -, -, -, -, -, -, -, hsdp, hM⟩ := thm_polytabloid_1 8 4 (by norm_num) (by norm_num)
  refine ⟨(lem_hierarchy_cat (JV 8 4) (johnson 8 4)).2.2.1,
    kappaP_le_of (by norm_num) fun d hd => j84_edge h610 hsts hd, by norm_num, ?_, ?_⟩
  · rw [hsdp]
    norm_num [choose83]
  · rw [hM]
    norm_num [choose83]

/-- **Theorem 6.11** (`thm:j73_gap`) from Lemma 6.10 and the finite claim. -/
theorem thm_j73_gap_of (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) : stmt_thm_j73_gap :=
  ⟨j73_values h610 hsts, j84_values h610 hsts⟩

/-! ### Remark 6.12 -/

/-- Remark 6.12(1). -/
theorem rem_jk4_one (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) (k : ℕ) (hk : 3 ≤ k) :
    kappaP (johnson (k + 4) k) ≤ (25 / 4 - 1 / 945000) * (Nat.choose (k + 4) (k - 1) : ℝ) :=
  kappaP_le_of (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (jk4_edge h610 hsts k hk)

/-- The clique bound for `J(k+4,k) ≅ J(k+4,4)`: `SDP, κ_m ≤ ((k+1)²/4) C(k+4,3)`. -/
theorem jk4_clique (k : ℕ) (hk : 1 ≤ k) :
    sdp (johnson (k + 4) k) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (k + 4) 3 : ℝ) ∧
      kappaM (johnson (k + 4) k) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (k + 4) 3 : ℝ) := by
  have hadj := complEquiv_adj (k + 4) 4 (by omega)
  have hs : sdp (johnson (k + 4) 4) = sdp (johnson (k + 4) (k + 4 - 4)) :=
    sdp_iso _ _ (complEquiv (k + 4) 4 (by omega)) hadj
  have hm : kappaM (johnson (k + 4) 4) = kappaM (johnson (k + 4) (k + 4 - 4)) :=
    kappaM_iso _ _ (complEquiv (k + 4) 4 (by omega)) hadj
  rw [Nat.add_sub_cancel] at hs hm
  rw [← hs, ← hm]
  have hdec := decomp (n := k + 4) (k := 4) (by norm_num) (by omega)
    (Fintype.equivFin {S : Finset (Fin (k + 4)) // S.card = 4 - 1}).symm
  have ht : Fintype.card {S : Finset (Fin (k + 4)) // S.card = 4 - 1} = Nat.choose (k + 4) 3 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  have hH := (lem_hierarchy_core (JV (k + 4) 4) (johnson (k + 4) 4)).2.2.2.2.2.2 _ _ _ (by omega)
    (by rw [ht]; exact Nat.choose_pos (by omega)) hdec
  rw [ht, show k + 4 - 4 + 1 = k + 1 by omega] at hH
  exact hH

/-- Remark 6.12(2). -/
theorem rem_jk4_two (k : ℕ) (hk : 5 ≤ k) :
    sdp (johnson (k + 4) k) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (k + 4) 3 : ℝ) ∧
      kappaM (johnson (k + 4) k) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (k + 4) 3 : ℝ) ∧
      ((k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose (k + 4) 3 : ℝ) < 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ) := by
  refine ⟨(jk4_clique k (by omega)).1, (jk4_clique k (by omega)).2, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  have e5 : Nat.choose (j + 5 + 4) (j + 5 - 1) = Nat.choose (j + 4 + 5) 5 :=
    Nat.choose_symm_add (a := j + 4) (b := 5)
  have hc4 := Nat.choose_succ_right_eq (j + 5 + 4) 3
  have hc5 := Nat.choose_succ_right_eq (j + 5 + 4) 4
  rw [show j + 5 + 4 - 3 = j + 6 by omega] at hc4
  rw [show j + 5 + 4 - 4 = j + 5 by omega] at hc5
  have e9 : j + 4 + 5 = j + 5 + 4 := by omega
  rw [e5, e9]
  have hc4R : (Nat.choose (j + 5 + 4) 4 : ℝ) * 4 = (Nat.choose (j + 5 + 4) 3 : ℝ) * ((j : ℝ) + 6) := by
    exact_mod_cast hc4
  have hc5R : (Nat.choose (j + 5 + 4) 5 : ℝ) * 5 = (Nat.choose (j + 5 + 4) 4 : ℝ) * ((j : ℝ) + 5) := by
    exact_mod_cast hc5
  have hC3 : (0 : ℝ) < Nat.choose (j + 5 + 4) 3 := by exact_mod_cast Nat.choose_pos (by omega)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have key : (Nat.choose (j + 5 + 4) 5 : ℝ) * 20 =
      (Nat.choose (j + 5 + 4) 3 : ℝ) * ((j : ℝ) + 6) * ((j : ℝ) + 5) := by
    linear_combination 4 * hc5R + ((j : ℝ) + 5) * hc4R
  have hpos : 0 < (Nat.choose (j + 5 + 4) 3 : ℝ) * ((j : ℝ) + 6) * ((j : ℝ) + 1) :=
    mul_pos (mul_pos hC3 (by linarith)) (by linarith)
  push_cast
  nlinarith [key, hpos]

/-- Remark 6.12(3). -/
theorem rem_jk4_three (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    tripodL (johnson (k + 4) k) = 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ) ∧
      kappaP (johnson (k + 4) k) = 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ) ∧
      sdp (johnson (k + 4) k) = 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ) := by
  interval_cases k
  · have hL := tripodL_small 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hP, hS, -⟩ := main_le 5 1 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨hL.trans (by norm_num), hP.trans (by norm_num), hS.trans (by norm_num)⟩
  · have hL := tripodL_small 6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hP, hS, -⟩ := main_le 6 2 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨hL.trans (by norm_num), hP.trans (by norm_num), hS.trans (by norm_num)⟩

/-- `SDP(J(k+4,k)) = (25/4) C(k+4,k−1)` for `k = 3, 4`. -/
theorem sdp_jk4 (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    sdp (johnson (k + 4) k) = 25 / 4 * (Nat.choose (k + 4) (k - 1) : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, hsdp, -⟩ := thm_polytabloid_1 (k + 4) k hk1 (by omega)
  rw [hsdp, show k + 4 - k + 1 = 5 by omega]
  norm_num

/-- **Remark 6.12** from Lemma 6.10 and the finite claim. -/
theorem rem_jk4_of (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) : stmt_rem_jk4 := by
  refine ⟨rem_jk4_one h610 hsts, rem_jk4_two, rem_jk4_three, fun k hk => ⟨?_, ?_⟩⟩
  · rintro ⟨hlt, hsdp⟩
    by_contra hne
    by_cases hk2 : k ≤ 2
    · rw [(rem_jk4_three k hk hk2).2.1] at hlt
      exact lt_irrefl _ hlt
    · have hk5 : 5 ≤ k := by omega
      have h := rem_jk4_two k hk5
      rw [hsdp] at h
      linarith [h.1, h.2.2]
  · intro h34
    have hk3 : 3 ≤ k := by omega
    have hk4 : k ≤ 4 := by omega
    have hC : (0 : ℝ) < Nat.choose (k + 4) (k - 1) := by exact_mod_cast Nat.choose_pos (by omega)
    refine ⟨?_, sdp_jk4 k hk hk4⟩
    have h1 := rem_jk4_one h610 hsts k hk3
    nlinarith

/-! ### Theorems 6.3 and 6.9(3) -/

/-- **Theorem 6.3**, the "only if" direction, from Lemma 6.10 and the finite claim. -/
theorem thm_all_jnk_onlyif_of (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) : stmt_thm_all_jnk_onlyif := by
  intro n k hk hkn hex
  rcases hex with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · rw [hm]
    have hv : ((7 - 3 + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose 7 (3 - 1) : ℝ) = 525 / 4 := by norm_num [choose72]
    rw [hv]
    obtain ⟨-, hP, -, hS, hM⟩ := j73_values h610 hsts
    have hk34 : k = 3 ∨ k = 4 := by omega
    rcases hk34 with rfl | rfl
    · exact ⟨(lem_hierarchy_cat (JV 7 3) (johnson 7 3)).2.2.1, fun _ => hP, fun h => absurd h (by norm_num),
        by linarith, hS, hM⟩
    · have hadj := complEquiv_adj 7 4 (by norm_num)
      have iP : kappaP (johnson 7 4) = kappaP (johnson 7 3) := kappaP_iso _ _ (complEquiv 7 4 (by norm_num)) hadj
      have iS : sdp (johnson 7 4) = sdp (johnson 7 3) := sdp_iso _ _ (complEquiv 7 4 (by norm_num)) hadj
      have iM : kappaM (johnson 7 4) = kappaM (johnson 7 3) := kappaM_iso _ _ (complEquiv 7 4 (by norm_num)) hadj
      rw [iP, iS, iM]
      refine ⟨?_, fun _ => hP, fun h => absurd h (by norm_num), by linarith, hS, hM⟩
      rw [← iP]
      exact (lem_hierarchy_cat (JV 7 4) (johnson 7 4)).2.2.1
  · have hk4 : k = 4 := by omega
    subst hk4
    rw [hm]
    have hv : ((8 - 4 + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose 8 (4 - 1) : ℝ) = 350 := by norm_num [choose83]
    rw [hv]
    obtain ⟨hC, hP, -, hS, hM⟩ := j84_values h610 hsts
    exact ⟨hC, fun h => absurd h (by norm_num), fun _ => hP, by linarith, hS, hM⟩

/-- **Theorem 6.3**, the equivalence for `κ_P`, `SDP`, `κ_m`, from Lemma 6.10 and the finite claim. -/
theorem thm_all_jnk_iff_P_of (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) : stmt_thm_all_jnk_iff_P := by
  intro n k hk hkn
  constructor
  · rintro ⟨hP, -, -⟩ hex
    have h := (thm_all_jnk_onlyif_of h610 hsts n k hk hkn hex).2.2.2.1
    rw [hP] at h
    exact lt_irrefl _ h
  · exact thm_all_jnk_P n k hk hkn

/-- **Theorem 6.9(3)** for `n = 7`, from Lemma 6.10 and the finite claim. -/
theorem thm_jn3_seven_of (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) : stmt_thm_jn3_seven := by
  obtain ⟨hC, hP, hlt, hS, hM⟩ := j73_values h610 hsts
  refine ⟨hC, hP, hlt, hS, hM, ?_⟩
  unfold bJ3
  norm_num [choose72]

end J73

end PtolCAT0
