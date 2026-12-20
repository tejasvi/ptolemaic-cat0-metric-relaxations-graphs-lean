import PtolCAT0.KJnK
import PtolCAT0.SntKsL
import PtolCAT0.Divisibility
import PtolCAT0.Hierarchy
/-!
# Theorem 6.5(2) and Theorem 6.6, the `L` and `κ_P` parts

Let `1 ≤ k ≤ n/2`, `n − k ≥ 5`, `s = n − k + 1` and `L(n,k) = s`. By Lemma 6.2, `κ_P(J(n,k)) = κ_m(J(n,k)) =
(s²/4) C(n,k−1)`, and `L ≤ κ_P` by the hierarchy. If `L(J(n,k)) = (s²/4) C(n,k−1)`, Theorem 4.2(2) applied to the
decomposition of `J(n,k)` into the cliques `K↓_S` (`J(n,k)` has no isolated vertices) gives `π : V → {1,2,3}` giving
every `K↓_S` the same profile `(m_1, m_2, m_3)` with `m_c ≤ ⌊s/2⌋` and `∑ m_c = |K↓_S| = s`. By Theorem 6.5(1),
`L(n,k) ∣ m_c`, and since `L(n,k) = s` no such balanced profile exists (`thm_divisibility_2_LP`).

For primes `2 ≤ q < p`, `pq ∣ lcm(1, …, p)` and `max(6, p + 1) ≤ pq`, so Theorem 6.5(3) gives, for `n = pq + p − 1`,
`2p ≤ n`, `n − p ≥ 5` and `L(n,p) = pq = n − p + 1`; Theorem 6.5(2) then applies (`thm_twoprime_LP`).
-/

namespace PtolCAT0

open Finset KJnKComb

/-- `J(n,k)` has no isolated vertices for `k ≥ 1`, `n − k ≥ 5`. -/
theorem johnson_no_isolated {n k : ℕ} (hk : 1 ≤ k) (h5 : 5 ≤ n - k) (v : JV n k) : ∃ u, (johnson n k).Adj v u := by
  obtain ⟨a, ha⟩ := card_pos.mp (by rw [v.2]; omega : 0 < v.1.card)
  have hS : (v.1.erase a).card = k - 1 := by rw [card_erase_of_mem ha, v.2]
  have hc : 1 < (down k (v.1.erase a)).card := by
    rw [card_down hk (by omega) hS]
    omega
  obtain ⟨u, hu, huv⟩ := exists_mem_ne hc v
  exact ⟨u, clique_down hS (mem_down.mpr (erase_subset a v.1)) hu (Ne.symm huv)⟩

/-- **Theorem 6.5(2)**, the `L` and `κ_P` parts: if `n − k ≥ 5`, `k ≤ n/2` and `L(n,k) = s`, then
`L(J(n,k)) < (s²/4) C(n, k−1) = κ_P(J(n,k)) = κ_m(J(n,k))`. -/
theorem thm_divisibility_2_LP : stmt_thm_divisibility_2_LP := by
  intro n k hk hn h5 hL
  obtain ⟨hP, hM⟩ := lem_kjnk_kkt_P n k hk hn h5
  have hH := lem_hierarchy_core (JV n k) (johnson n k)
  have hle : tripodL (johnson n k) ≤ ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) := by
    linarith [hH.2.1, hH.2.2.1, hH.2.2.2.1]
  refine ⟨lt_of_le_of_ne hle fun heq => ?_, hP, hM⟩
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k - 1} = n.choose (k - 1) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (Fin (n.choose (k - 1)) ≃ {S : Finset (Fin n) // S.card = k - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hK := decomp hk (by omega) e
  have ht : 1 ≤ n.choose (k - 1) := Nat.choose_pos (by omega)
  obtain ⟨π, m, hm, hπ⟩ := ((thm_sntks_L (JV n k) (johnson n k) (n - k + 1) (n.choose (k - 1)) _ (by omega) ht hK
    (johnson_no_isolated hk h5)).2).mp heq
  have hprof : JohnsonProfile n k π m := by
    intro S hS c
    have h1 := hπ (e.symm ⟨S, hS⟩) c
    simp only [Equiv.apply_symm_apply] at h1
    have e1 : (down k S).filter (fun v => π v = c) = univ.filter (fun T : JV n k => S ⊆ T.1 ∧ π T = c) := by
      ext T
      simp only [down, mem_filter, mem_univ, true_and]
    rw [← e1]
    exact h1
  obtain ⟨-, hdiv, hiff⟩ := thm_divisibility_1 n k hk hn
  apply hiff.mpr hL
  refine ⟨m, ?_, hm, hdiv π m hprof⟩
  have hsum := card_eq_sum_card_fiberwise (f := π) (s := down k (e ⟨0, ht⟩).1) (t := univ)
    (fun x _ => mem_coe.mpr (mem_univ (π x)))
  rw [card_down hk (by omega) (e ⟨0, ht⟩).2] at hsum
  rw [hsum]
  exact sum_congr rfl fun c _ => (hπ ⟨0, ht⟩ c).symm

/-- **Theorem 6.6** (`thm:twoprime`), the `L` and `κ_P` parts: for primes `2 ≤ q < p` and `n = pq + p − 1`,
`L(J(n,p)) < (p²q²/4) C(n, p−1) = κ_P(J(n,p)) = κ_m(J(n,p))`. -/
theorem thm_twoprime_LP : stmt_thm_twoprime_LP := by
  intro p q hp hq hqp
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hp3 : 3 ≤ p := by omega
  have h6 : 3 * 2 ≤ p * q := Nat.mul_le_mul hp3 hq2
  have h2p : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
  have hdvd : p * q ∣ (Icc 1 p).lcm id :=
    ((Nat.coprime_primes hp hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd
      (Finset.dvd_lcm (mem_Icc.mpr ⟨by omega, le_rfl⟩)) (Finset.dvd_lcm (mem_Icc.mpr ⟨by omega, by omega⟩))
  obtain ⟨hn, h5, hL⟩ := thm_divisibility_3 p (p * q) hp3 hdvd (max_le (by omega) (by omega))
  have hs : p * q + p - 1 - p + 1 = p * q := by omega
  have h := thm_divisibility_2_LP (p * q + p - 1) p (by omega) hn h5 (by rw [hL, hs])
  rw [hs] at h
  exact h

end PtolCAT0
