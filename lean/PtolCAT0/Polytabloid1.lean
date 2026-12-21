import PtolCAT0.PolyMetric
import PtolCAT0.KJnK
import PtolCAT0.Hierarchy
/-!
# Theorem 6.1(1)

With `G₀ ⪰ 0`, unit diagonal and `∂G₀ = 0` (`Polytabloid`), and `d₀ = (1 − G₀)/2`:

* `∑_{u,v} w_u w_v d₀(u,v) = ½ (∑ w)² − ½ wᵀ G₀ w` (`quadD`), so `d₀` has negative type and `2 λᵀ D₀ λ ≤ 1` on
  `Δ_V`; for the uniform weight `μ_S` on a clique `K↓_S`, `μ_Sᵀ G₀ μ_S = 0` by `∂G₀ = 0`, so `Cq(d₀) = 1`;
* on edges `d₀ = δ(1) = (1 + 1/m)/2 = s/(2(s − 1))`, so the cliques `K↓_S` give `∑_E d₀ = (s²/4) C(n, k−1)`;
* `G₀` is feasible for the Goemans–Williamson relaxation, so `SDP ≥ ∑_E d₀`, and `κ_m ≥ ∑_E d₀ / Cq(d₀)`; both are
  at most `(s²/4) C(n, k−1)` by the hierarchy.
-/

namespace PtolCAT0

open Finset KJnKComb

namespace Polytab

variable {n k : ℕ}

theorem quadD (w : JV n k → ℝ) :
    ∑ u, ∑ v, w u * w v * polyD n k u v =
      1 / 2 * ((∑ u, w u) * ∑ v, w v) - 1 / 2 * ∑ u, ∑ v, w u * w v * polyG n k u v := by
  rw [sum_mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold polyD
  ring

/-- **`d₀` has negative type.** -/
theorem polyD_negType (hk : 1 ≤ k) (hn : 2 * k ≤ n) : IsNegType (polyD n k) := by
  intro w hw
  rw [quadD, hw]
  linarith [NegType.quad_nonneg (polyG_psd hk hn) w]

theorem exists_set (hk : 1 ≤ k) (hn : 2 * k ≤ n) : ∃ S : Finset (Fin n), S.card = k - 1 := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k - 1)
    (by rw [card_univ, Fintype.card_fin]; omega)
  exact ⟨S, hS⟩

/-- The weight `c` on `K↓_S`. -/
noncomputable def unif (k : ℕ) (S : Finset (Fin n)) (c : ℝ) (T : JV n k) : ℝ := if T ∈ down k S then c else 0

theorem sum_unif (S : Finset (Fin n)) (c : ℝ) : ∑ T, unif k S c T = (down k S).card * c := by
  unfold unif
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

theorem col_unif (hk : 1 ≤ k) (hn : 2 * k ≤ n) {S : Finset (Fin n)} (hS : S.card = k - 1) (c : ℝ)
    (v : JV n k) : ∑ u, unif k S c u * polyG n k u v = 0 := by
  have e : ∀ u, unif k S c u * polyG n k u v = if u ∈ down k S then c * polyG n k u v else 0 := by
    intro u
    unfold unif
    split_ifs <;> ring
  rw [sum_congr rfl fun u _ => e u, sum_ite_mem, univ_inter, ← mul_sum,
    show (∑ u ∈ down k S, polyG n k u v) = 0 from clause_c hk hn hS v, mul_zero]

/-- **`Cq(d₀) = 1`.** -/
theorem polyD_cap (hk : 1 ≤ k) (hn : 2 * k ≤ n) : capacity (polyD n k) = 1 := by
  obtain ⟨S, hS⟩ := exists_set hk hn
  have hK := card_down hk (by omega) hS
  obtain ⟨T₀, -⟩ := card_pos.mp (by rw [hK]; omega : 0 < (down k S).card)
  have : Nonempty (JV n k) := ⟨T₀⟩
  apply le_antisymm
  · refine Cap.capacity_le _ fun l hl => ?_
    have hl' := Cap.mem_simplex.mp hl
    have := NegType.quad_nonneg (polyG_psd hk hn) l
    unfold Cap.qf
    rw [quadD, hl'.2]
    linarith
  · have hs0 : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((n - k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hsum : ∑ T, unif k S c T = 1 := by
      rw [sum_unif, hK, hc, mul_one_div_cancel hs0.ne']
    have hμ : unif k S c ∈ simplex (JV n k) := by
      refine ⟨fun T => ?_, hsum⟩
      unfold unif
      split_ifs
      · rw [hc]
        positivity
      · exact le_rfl
    have hQ : ∑ u, ∑ v, unif k S c u * unif k S c v * polyG n k u v = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun v _ => ?_
      have e : ∑ u, unif k S c u * unif k S c v * polyG n k u v =
          unif k S c v * ∑ u, unif k S c u * polyG n k u v := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => by ring
      rw [e, col_unif hk hn hS c v, mul_zero]
    have h2 := Cap.two_qf_le_capacity (polyD n k) hμ
    unfold Cap.qf at h2
    rw [quadD, hsum, hQ] at h2
    linarith

theorem fval_one : fval (n - k) 1 = -1 / ((n - k : ℕ) : ℝ) := by
  rw [fval, pow_one, Nat.choose_one_right]

theorem polyD_adj {A B : JV n k} (h : (johnson n k).Adj A B) : polyD n k A B = (1 - fval (n - k) 1) / 2 := by
  rw [polyD_eq, h.1]

/-- `δ(1) (s − 1) = s/2`. -/
theorem delta_one (hm : 1 ≤ n - k) :
    (1 - fval (n - k) 1) / 2 * (((n - k + 1 : ℕ) : ℝ) - 1) = ((n - k + 1 : ℕ) : ℝ) / 2 := by
  have hm0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hm
  have hmm : ((n - k : ℕ) : ℝ) * (1 / ((n - k : ℕ) : ℝ)) = 1 := mul_one_div_cancel hm0.ne'
  rw [fval_one, Nat.cast_add, Nat.cast_one]
  linear_combination (1 / 2 : ℝ) * hmm

/-- **The edge sum** `∑_E d₀ = (s²/4) C(n, k−1)`. -/
theorem polyD_edgeSum (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    edgeSum (johnson n k) (polyD n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) := by
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k - 1} = n.choose (k - 1) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (Fin (n.choose (k - 1)) ≃ {S : Finset (Fin n) // S.card = k - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hK := decomp hk (by omega) e
  have e1 : ∀ u v, (if (johnson n k).Adj u v then polyD n k u v else 0) =
      (if (johnson n k).Adj u v then (1 - fval (n - k) 1) / 2 else 0) := by
    intro u v
    by_cases h : (johnson n k).Adj u v
    · rw [ite_eq_left h, ite_eq_left h, polyD_adj h]
    · rw [ite_eq_right h, ite_eq_right h]
  have hcs := SDP.clique_sum (johnson n k) hK fun _ _ => (1 - fval (n - k) 1) / 2
  have e2 : ∀ a, ∑ u, ∑ v, (if u ∈ down k (e a).1 ∧ v ∈ down k (e a).1 ∧ u ≠ v then (1 - fval (n - k) 1) / 2
      else 0) = (1 - fval (n - k) 1) / 2 * (((n - k + 1 : ℕ) : ℝ) * (((n - k + 1 : ℕ) : ℝ) - 1)) := by
    intro a
    rw [KJnK.clique_pairs, card_down hk (by omega) (e a).2]
  unfold edgeSum
  simp only [e1]
  rw [hcs, sum_congr rfl fun a _ => e2 a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (1 - fval (n - k) 1) / 2 * (((n - k + 1 : ℕ) : ℝ) * (((n - k + 1 : ℕ) : ℝ) - 1)) =
    ((n - k + 1 : ℕ) : ℝ) * ((1 - fval (n - k) 1) / 2 * (((n - k + 1 : ℕ) : ℝ) - 1)) by ring,
    delta_one (by omega)]
  ring

theorem exists_adj (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ∃ u v : JV n k, (johnson n k).Adj u v ∧ 2 ≤ Fintype.card (JV n k) := by
  obtain ⟨S, hS⟩ := exists_set hk hn
  have hK := card_down hk (by omega) hS
  obtain ⟨u, hu⟩ := card_pos.mp (by rw [hK]; omega : 0 < (down k S).card)
  obtain ⟨v, hv, hvu⟩ := exists_mem_ne (by rw [hK]; omega : 1 < (down k S).card) u
  refine ⟨v, u, clique_down hS hv hu hvu, ?_⟩
  have := card_le_univ (down k S)
  omega

theorem polyD_ne_zero (hk : 1 ≤ k) (hn : 2 * k ≤ n) : polyD n k ≠ 0 := by
  obtain ⟨u, v, huv, -⟩ := exists_adj hk hn
  intro h0
  have h1 : polyD n k u v = 0 := by simpa using congrFun (congrFun h0 u) v
  rw [polyD_adj huv, fval_one] at h1
  have hm0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k)
  have : (0 : ℝ) < 1 / ((n - k : ℕ) : ℝ) := one_div_pos.mpr hm0
  rw [neg_div] at h1
  linarith

end Polytab

open Polytab KJnKComb in
/-- **Theorem 6.1(1)** (`thm:polytabloid`). -/
theorem thm_polytabloid_1 : stmt_thm_polytabloid_1 := by
  intro n k hk hn
  have hcap := polyD_cap hk hn
  have hES := polyD_edgeSum hk hn
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k - 1} = n.choose (k - 1) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (Fin (n.choose (k - 1)) ≃ {S : Finset (Fin n) // S.card = k - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hK := decomp hk (by omega) e
  have hH := lem_hierarchy_core (JV n k) (johnson n k)
  obtain ⟨hsdp_le, hkm_le⟩ := hH.2.2.2.2.2.2 (n - k + 1) (n.choose (k - 1)) _ (by omega)
    (Nat.choose_pos (by omega)) hK
  have hsdp_ge : edgeSum (johnson n k) (polyD n k) ≤ sdp (johnson n k) :=
    SDP.le_sdp _ (polyG_psd hk hn) polyG_diag
  obtain ⟨-, -, -, hV⟩ := exists_adj hk hn
  have hkm_ge : edgeSum (johnson n k) (polyD n k) / capacity (polyD n k) ≤ kappaM (johnson n k) :=
    Cap.le_kappaOf (M := fun _ => True) (johnson n k) hV (polyD_pseudo hk hn) trivial (polyD_ne_zero hk hn)
  rw [hcap, div_one, hES] at hkm_ge
  rw [hES] at hsdp_ge
  exact ⟨polyG_psd hk hn, polyG_diag, fun S hS B => clause_c hk hn hS B, polyD_pseudo hk hn,
    polyD_negType hk hn, polyD_eq_zero_iff hk hn, hcap, hES, by linarith, by linarith⟩

end PtolCAT0
