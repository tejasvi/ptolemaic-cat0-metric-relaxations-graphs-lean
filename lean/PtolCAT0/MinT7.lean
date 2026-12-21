import PtolCAT0.FanoPadMain

/-!
# Theorem 5.4(2) and the witness clauses of Theorem 5.2(1)

For `t = 7 + n ≥ 7` the graph `G_t` (the padded Fano plane with `n` pendant cliques) is connected, decomposed into `t`
cliques of size `4` (`FanoPad.decomp`, `FanoPad.connected`), has no `(2,2)`-bipartition (`FanoPad.not_twoTwo`), and
satisfies `4t − L(G_t) ≤ 1 − (5t − 1)²/(8t(t + 1)(2t − 1))` (`FanoPad.gap_le`); `L ≤ κ_P` is Lemma 1.1
(`lem_hierarchy_core`).

* `thm_min_t7_2`: Theorem 5.4(2), without the equality at `t = 7`.
* `thm_min_t7_2_asymp`: the bound is at most `1 − 25/(16t) + 2/t²`, since
  `25/(16t) − (5t − 1)²/(8t(t + 1)(2t − 1)) = (45t − 27)/(16t(t + 1)(2t − 1)) ≤ 2/t²`.
* `thm_uniform_witness`: at `t = 7` the bound is `1 − 34²/5824 = 1167/1456`, and it is `< 1` for every `t ≥ 7`.
-/

namespace PtolCAT0

open FanoPad

/-- **Theorem 5.4(2)** (`thm:min_t7`), without the equality at `t = 7`. -/
theorem thm_min_t7_2 : stmt_thm_min_t7_2 := by
  intro t ht
  obtain ⟨n, rfl⟩ : ∃ n, t = 7 + n := ⟨t - 7, by omega⟩
  obtain ⟨-, hLH, hHP, hPP, -⟩ := lem_hierarchy_core (GtV n) (gtGraph n)
  have hT : (7 : ℝ) ≤ ((7 + n : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlt : minT7Bound ((7 + n : ℕ) : ℝ) < 1 := by
    set T : ℝ := ((7 + n : ℕ) : ℝ)
    have hden : 0 < 8 * T * (T + 1) * (2 * T - 1) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
    have hq : 0 < (5 * T - 1) ^ 2 / (8 * T * (T + 1) * (2 * T - 1)) := div_pos (pow_pos (by linarith) 2) hden
    rw [minT7Bound]
    linarith
  exact ⟨GtV n, inferInstance, inferInstance, gtGraph n, inferInstance, gtClique n, decomp n, connected n,
    not_twoTwo n, by linarith, gap_le n, hlt⟩

/-- The bound of Theorem 5.4(2) is `1 − 25/(16t) + O(t⁻²)`, with the constant `2`. -/
theorem thm_min_t7_2_asymp : stmt_thm_min_t7_2_asymp := by
  refine ⟨2, fun t ht => ?_⟩
  have hT : (7 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : 0 < (t : ℝ) := by linarith
  have hq : 0 ≤ 19 * (t : ℝ) ^ 2 + 59 * t - 32 := by nlinarith
  have hden : 0 < 8 * (t : ℝ) * (t + 1) * (2 * t - 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) h1) (by linarith)) (by linarith)
  have hb : 16 * (t : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hd : (t : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 h1.ne'
  have hbd : 0 < 16 * (t : ℝ) * (t : ℝ) ^ 2 := mul_pos (by linarith) (pow_pos h1 2)
  have key : 25 / (16 * (t : ℝ)) - 2 / (t : ℝ) ^ 2 ≤ (5 * t - 1) ^ 2 / (8 * t * (t + 1) * (2 * t - 1)) := by
    rw [div_sub_div _ _ hb hd, div_le_div_iff₀ hbd hden]
    nlinarith [mul_nonneg (mul_nonneg h1.le h1.le) hq]
  rw [minT7Bound]
  linarith

/-- **Theorem 5.2(1)** (`thm:uniform`), the witness clauses: `c₄* ≤ 1167/1456` (at `t = 7`), and `4t − κ_P(G) ≤ 1` for
connected non-`(2,2)`-bipartitionable `K₄`-decomposed graphs with arbitrarily large `t`. -/
theorem thm_uniform_witness : stmt_thm_uniform_witness := by
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨V, hV, hD, G, hG, K, hK, -, hnot, hPL, hLB, -⟩ := thm_min_t7_2 7 le_rfl
    refine ⟨V, hV, hD, G, hG, K, hK, hnot, ?_⟩
    have e7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
    have h7 : minT7Bound 7 = 1167 / 1456 := by norm_num [minT7Bound]
    rw [e7] at hPL hLB
    linarith
  · obtain ⟨V, hV, hD, G, hG, K, hK, hc, hnot, hPL, hLB, hlt⟩ := thm_min_t7_2 (max N 7) (le_max_right _ _)
    exact ⟨max N 7, V, hV, hD, G, hG, K, le_max_left _ _, hK, hc, hnot, by linarith⟩

end PtolCAT0
