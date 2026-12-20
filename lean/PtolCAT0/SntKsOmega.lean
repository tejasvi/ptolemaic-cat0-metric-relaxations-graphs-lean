import PtolCAT0.SntKs1
import PtolCAT0.Hierarchy

/-!
# Theorem 4.2(2): (vi) ⇒ (i) and (v) ⇒ (vi)

* `crossEdges_profile`: if `π : V → Fin 3` gives every clique the profile `(m_0, m_1, m_2)`, then
  `e(π⁻¹ i, π⁻¹ j) = t m_i m_j` for `i ≠ j`.
* `omega_profile`: for `m_i ∈ [0, s/2]` with `m_0 + m_1 + m_2 = s`, `ω(t m_0 m_1, t m_0 m_2, t m_1 m_2) = t s²/4`
  (for the sorted values `M_1 ≥ M_2 ≥ M_3`, `(x + y) z − xy = t² M_1 M_2 M_3 (s − 2 M_1) ≥ 0`;
  `omegaSorted_profile`).
* `tripodL_eq_of_profile` ((vi) ⇒ (i)): hence `L(G) ≥ s²t/4`, and `L(G) ≤ κ_m(G) ≤ s²t/4` by Lemma 1.1.
* `exists_pack`: numbers `k_i ≤ q` with total at most `2q + 1` fit into three bins of capacity `q`: put the longest
  prefix with sum `≤ q` into bin `0`, the next item into bin `1`, the rest into bin `2` (its sum is `< 2q + 1 − q`).
* `vi_of_v` ((v) ⇒ (vi)): compose the profile map with such a packing.
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace SntKs

/-! ### Cross-edge counts of a constant profile -/

section Profile

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_ind_and (Q : Finset V) (P : V → Prop) [DecidablePred P] :
    ∑ u, (if u ∈ Q ∧ P u then (1 : ℝ) else 0) = ((Q.filter P).card : ℝ) := by
  rw [Finset.natCast_card_filter, ← Finset.sum_ite_mem_eq Q]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : u ∈ Q <;> by_cases h2 : P u <;> simp [h1, h2]

theorem crossEdges_profile {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) (π : V → Fin 3)
    (m : Fin 3 → ℕ) (hm : ∀ a c, ((K a).filter fun v => π v = c).card = m c) {i j : Fin 3} (hij : i ≠ j) :
    crossEdges G π i j = (t : ℝ) * m i * m j := by
  rw [Tripod.crossEdges_eq_sum]
  have e1 : ∀ u v, (if π u = i ∧ π v = j then (if G.Adj u v then (1 : ℝ) else 0) else 0) =
      (if G.Adj u v then (if π u = i ∧ π v = j then (1 : ℝ) else 0) else 0) := by
    intro u v
    split_ifs <;> rfl
  simp only [e1]
  rw [SDP.clique_sum G hK]
  have e2 : ∀ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then (if π u = i ∧ π v = j then (1 : ℝ) else 0) else 0) =
      (m i : ℝ) * m j := by
    intro a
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
    rw [← Finset.sum_mul_sum, sum_ind_and, sum_ind_and, hm a i, hm a j]
  simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem sum_profile {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) (ht : 1 ≤ t) {r : ℕ}
    (φ : V → Fin r) (k : Fin r → ℕ) (hk : ∀ a i, ((K a).filter fun v => φ v = i).card = k i) :
    ∑ i, k i = s := by
  have h := Finset.card_eq_sum_card_fiberwise (f := φ) (s := K ⟨0, by omega⟩) (t := univ)
    (fun v _ => Finset.mem_coe.mpr (mem_univ (φ v)))
  rw [(hK.1 ⟨0, by omega⟩).1] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => (hk _ i).symm

end Profile

/-! ### The value of `ω` at a balanced profile -/

theorem omegaSorted_profile {a b c t M1 M2 M3 s : ℝ} (ha : a = t * M1 * M2) (hb : b = t * M1 * M3)
    (hc : c = t * M2 * M3) (ht : 0 < t) (h12 : M2 ≤ M1) (h23 : M3 ≤ M2) (h3 : 0 ≤ M3) (h1 : M1 ≤ s / 2)
    (hs : M1 + M2 + M3 = s) : omegaSorted a b c = t * s ^ 2 / 4 := by
  unfold omegaSorted
  split_ifs with hcond
  · obtain ⟨hcpos, -⟩ := hcond
    have hM3 : 0 < M3 := by
      rcases h3.eq_or_lt with h | h
      · rw [hc, ← h, mul_zero] at hcpos
        exact absurd hcpos (lt_irrefl 0)
      · exact h
    have hM2 : 0 < M2 := lt_of_lt_of_le hM3 h23
    have hM1 : 0 < M1 := lt_of_lt_of_le hM2 h12
    rw [ha, hb, hc, ← hs]
    field_simp
    ring
  · have hM1 : M1 = s / 2 := by
      refine le_antisymm h1 ?_
      by_cases hc0 : 0 < c
      · have hle : (a + b) * c ≤ a * b := by
          by_contra hlt
          push Not at hlt
          exact hcond ⟨hc0, hlt⟩
        have hM3 : 0 < M3 := by
          rcases h3.eq_or_lt with h | h
          · rw [hc, ← h, mul_zero] at hc0
            exact absurd hc0 (lt_irrefl 0)
          · exact h
        have hM2 : 0 < M2 := lt_of_lt_of_le hM3 h23
        have hM1 : 0 < M1 := lt_of_lt_of_le hM2 h12
        have key : (a + b) * c - a * b = t ^ 2 * (M1 * M2 * M3) * (M2 + M3 - M1) := by
          rw [ha, hb, hc]
          ring
        have hpos : 0 < t ^ 2 * (M1 * M2 * M3) := by positivity
        have : M2 + M3 - M1 ≤ 0 := by
          by_contra hlt
          push Not at hlt
          have := mul_pos hpos hlt
          linarith
        linarith
      · push Not at hc0
        have hM3 : M3 = 0 := by
          have : t * M2 * M3 ≤ 0 := hc ▸ hc0
          by_contra hne
          have h3' : 0 < M3 := lt_of_le_of_ne h3 (Ne.symm hne)
          have := mul_pos (mul_pos ht (lt_of_lt_of_le h3' h23)) h3'
          linarith
        linarith
    rw [ha, hb, hM1]
    have hM23 : M2 + M3 = s / 2 := by linarith
    calc t * (s / 2) * M2 + t * (s / 2) * M3 = t * (s / 2) * (M2 + M3) := by ring
      _ = t * s ^ 2 / 4 := by rw [hM23]; ring

theorem omega_case {x y z a b c t M1 M2 M3 s : ℝ} (hmax : max x (max y z) = a) (hmin : min x (min y z) = c)
    (hsum3 : x + y + z = a + b + c) (ha : a = t * M1 * M2) (hb : b = t * M1 * M3) (hc : c = t * M2 * M3)
    (ht : 0 < t) (h12 : M2 ≤ M1) (h23 : M3 ≤ M2) (h3 : 0 ≤ M3) (h1 : M1 ≤ s / 2) (hs : M1 + M2 + M3 = s) :
    omega x y z = t * s ^ 2 / 4 := by
  rw [Tripod.omega_eq_of (b := b) hmax hmin (by linarith)]
  exact omegaSorted_profile ha hb hc ht h12 h23 h3 h1 hs

/-- **`ω` at a balanced profile.** -/
theorem omega_profile {t m0 m1 m2 s : ℝ} (ht : 0 < t) (h0 : 0 ≤ m0) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2)
    (b0 : m0 ≤ s / 2) (b1 : m1 ≤ s / 2) (b2 : m2 ≤ s / 2) (hs : m0 + m1 + m2 = s) :
    omega (t * m0 * m1) (t * m0 * m2) (t * m1 * m2) = t * s ^ 2 / 4 := by
  have ht' := ht.le
  rcases le_total m1 m0 with h10 | h10 <;> rcases le_total m2 m1 with h21 | h21 <;>
    rcases le_total m2 m0 with h20 | h20
  · have p1 : t * m0 * m2 ≤ t * m0 * m1 := by nlinarith [mul_nonneg ht' h0]
    have p2 : t * m1 * m2 ≤ t * m0 * m2 := by nlinarith [mul_nonneg ht' h2]
    exact omega_case (a := t * m0 * m1) (b := t * m0 * m2) (c := t * m1 * m2) (M1 := m0) (M2 := m1) (M3 := m2)
      (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring) rfl rfl rfl ht h10 h21 h2 b0 hs
  · have p1 : t * m0 * m2 ≤ t * m0 * m1 := by nlinarith [mul_nonneg ht' h0]
    have p2 : t * m1 * m2 ≤ t * m0 * m2 := by nlinarith [mul_nonneg ht' h2]
    exact omega_case (a := t * m0 * m1) (b := t * m0 * m2) (c := t * m1 * m2) (M1 := m0) (M2 := m1) (M3 := m2)
      (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring) rfl rfl rfl ht h10 h21 h2 b0 hs
  · have p1 : t * m0 * m1 ≤ t * m0 * m2 := by nlinarith [mul_nonneg ht' h0]
    have p2 : t * m1 * m2 ≤ t * m0 * m1 := by nlinarith [mul_nonneg ht' h1]
    exact omega_case (a := t * m0 * m2) (b := t * m0 * m1) (c := t * m2 * m1) (M1 := m0) (M2 := m2) (M3 := m1)
      (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring) rfl rfl rfl ht h20 h21 h1 b0
      (by linarith)
  · have p1 : t * m0 * m1 ≤ t * m1 * m2 := by nlinarith [mul_nonneg ht' h1]
    have p2 : t * m1 * m2 ≤ t * m0 * m2 := by nlinarith [mul_nonneg ht' h2]
    exact omega_case (a := t * m2 * m0) (b := t * m2 * m1) (c := t * m0 * m1) (M1 := m2) (M2 := m0) (M3 := m1)
      (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring) rfl rfl rfl ht h20
      h10 h1 b2 (by linarith)
  · have p1 : t * m1 * m2 ≤ t * m0 * m1 := by nlinarith [mul_nonneg ht' h1]
    have p2 : t * m0 * m2 ≤ t * m1 * m2 := by nlinarith [mul_nonneg ht' h2]
    exact omega_case (a := t * m1 * m0) (b := t * m1 * m2) (c := t * m0 * m2) (M1 := m1) (M2 := m0) (M3 := m2)
      (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring) rfl rfl rfl ht h10
      h20 h2 b1 (by linarith)
  · have p1 : t * m0 * m1 ≤ t * m1 * m2 := by nlinarith [mul_nonneg ht' h1]
    have p2 : t * m0 * m2 ≤ t * m0 * m1 := by nlinarith [mul_nonneg ht' h0]
    exact omega_case (a := t * m1 * m2) (b := t * m1 * m0) (c := t * m2 * m0) (M1 := m1) (M2 := m2) (M3 := m0)
      (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring) rfl rfl rfl ht h21
      h20 h0 b1 (by linarith)
  · have p1 : t * m0 * m1 ≤ t * m0 * m2 := by nlinarith [mul_nonneg ht' h0]
    have p2 : t * m0 * m2 ≤ t * m1 * m2 := by nlinarith [mul_nonneg ht' h2]
    exact omega_case (a := t * m2 * m1) (b := t * m2 * m0) (c := t * m1 * m0) (M1 := m2) (M2 := m1) (M3 := m0)
      (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring) rfl rfl rfl ht h21
      h10 h0 b2 (by linarith)
  · have p1 : t * m0 * m1 ≤ t * m0 * m2 := by nlinarith [mul_nonneg ht' h0]
    have p2 : t * m0 * m2 ≤ t * m1 * m2 := by nlinarith [mul_nonneg ht' h2]
    exact omega_case (a := t * m2 * m1) (b := t * m2 * m0) (c := t * m1 * m0) (M1 := m2) (M2 := m1) (M3 := m0)
      (by simp only [max_def]; split_ifs; all_goals linarith)
      (by simp only [min_def]; split_ifs; all_goals linarith) (by ring) rfl rfl rfl ht h21
      h10 h0 b2 (by linarith)

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **(vi) ⇒ (i)**: a balanced three-class profile gives `L(G) = s²t/4`. -/
theorem tripodL_eq_of_profile {s t : ℕ} {K : Fin t → Finset V} (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hK : IsCliqueDecomp G s t K) (π : V → Fin 3) (m : Fin 3 → ℕ) (hm_le : ∀ c, m c ≤ s / 2)
    (hm : ∀ a c, ((K a).filter fun v => π v = c).card = m c) : tripodL G = (s : ℝ) ^ 2 / 4 * t := by
  apply le_antisymm
  · exact (Tripod.tripodL_le_kappaHilb G).trans ((kappaHilb_le_kappaPneg G).trans ((kappaPneg_le_kappaP G).trans
      ((kappaP_le_kappaM G).trans (SDP.kappaM_le G hs hK))))
  · have hω : omega (crossEdges G π 0 1) (crossEdges G π 0 2) (crossEdges G π 1 2) ≤ tripodL G :=
      le_csSup (Tripod.tripodL_bddAbove G) ⟨π, rfl⟩
    rw [crossEdges_profile G hK π m hm (by decide : (0 : Fin 3) ≠ 1),
      crossEdges_profile G hK π m hm (by decide : (0 : Fin 3) ≠ 2),
      crossEdges_profile G hK π m hm (by decide : (1 : Fin 3) ≠ 2)] at hω
    have hsum := sum_profile G hK ht π m hm
    rw [Fin.sum_univ_three] at hsum
    have hsumR : (m 0 : ℝ) + m 1 + m 2 = s := by exact_mod_cast hsum
    have hb : ∀ c, (m c : ℝ) ≤ s / 2 := fun c => by
      have h1 : ((s / 2 : ℕ) : ℝ) ≤ (s : ℝ) / 2 := Nat.cast_div_le
      exact le_trans (by exact_mod_cast hm_le c) h1
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    rw [omega_profile ht0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hb 0) (hb 1) (hb 2)
      hsumR] at hω
    linarith

end Graph

/-! ### Packing into three bins -/

/-- **Three-bin packing**: numbers `k_i ≤ q` of total at most `2q + 1` fit into three bins of capacity `q`. -/
theorem exists_pack {r q : ℕ} (k : Fin r → ℕ) (hk : ∀ i, k i ≤ q) (hsum : ∑ i, k i ≤ 2 * q + 1) :
    ∃ g : Fin r → Fin 3, ∀ c, ∑ i, (if g i = c then k i else 0) ≤ q := by
  classical
  set P : ℕ → ℕ := fun j => ∑ i : Fin r, if i.val < j then k i else 0 with hP_def
  obtain ⟨J, hJdef⟩ : ∃ J, J = Nat.findGreatest (fun j => P j ≤ q) r := ⟨_, rfl⟩
  have hJ : P J ≤ q := hJdef ▸ Nat.findGreatest_spec (P := fun j => P j ≤ q) (Nat.zero_le r) (by simp [P])
  have hJr : J ≤ r := hJdef ▸ Nat.findGreatest_le r
  have hJmax : J < r → q < P (J + 1) := fun h => by
    have := Nat.findGreatest_is_greatest (P := fun j => P j ≤ q) (n := r) (k := J + 1) (by rw [← hJdef]; omega)
      (by omega)
    push Not at this
    exact this
  set g : Fin r → Fin 3 := fun i => if i.val < J then 0 else if i.val = J then 1 else 2 with hg_def
  have hg0 : ∀ i : Fin r, i.val < J → g i = 0 := fun i h => by simp [g, h]
  have hg1 : ∀ i : Fin r, i.val = J → g i = 1 := fun i h => by simp [g, h]
  have hg2 : ∀ i : Fin r, J < i.val → g i = 2 := fun i h => by
    simp [g, show ¬ i.val < J by omega, show i.val ≠ J by omega]
  have hB0 : ∑ i, (if g i = 0 then k i else 0) = P J := Finset.sum_congr rfl fun i _ => by
    rcases lt_trichotomy i.val J with h | h | h
    · rw [hg0 i h]
      simp [h]
    · rw [hg1 i h]
      simp [h]
    · rw [hg2 i h]
      simp [show ¬ i.val < J by omega]
  have hB1 : ∑ i, (if g i = 1 then k i else 0) ≤ q := by
    by_cases hJr' : J < r
    · rw [Fintype.sum_eq_single ⟨J, hJr'⟩ (fun i hi => by
        have hne : i.val ≠ J := fun h => hi (Fin.ext h)
        rcases lt_or_gt_of_ne hne with h | h
        · rw [hg0 i h]
          simp
        · rw [hg2 i h]
          simp)]
      rw [hg1 ⟨J, hJr'⟩ rfl]
      simpa using hk _
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => ?_) (Nat.zero_le q)
      rw [hg0 i (lt_of_lt_of_le i.2 (by omega))]
      simp
  have hB2 : ∑ i, (if g i = 2 then k i else 0) ≤ q := by
    by_cases hJr' : J < r
    · have hP1 : P (J + 1) = ∑ i, (if g i = 0 then k i else 0) + ∑ i, (if g i = 1 then k i else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_trichotomy i.val J with h | h | h
        · rw [hg0 i h]
          simp [show i.val < J + 1 by omega]
        · rw [hg1 i h]
          simp [h]
        · rw [hg2 i h]
          simp [show ¬ i.val < J + 1 by omega]
      have htot : ∑ i, k i = ∑ i, (if g i = 0 then k i else 0) + ∑ i, (if g i = 1 then k i else 0) +
          ∑ i, (if g i = 2 then k i else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_trichotomy i.val J with h | h | h
        · rw [hg0 i h]
          simp
        · rw [hg1 i h]
          simp
        · rw [hg2 i h]
          simp
      have := hJmax hJr'
      omega
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => ?_) (Nat.zero_le q)
      rw [hg0 i (lt_of_lt_of_le i.2 (by omega))]
      simp
  refine ⟨g, fun c => ?_⟩
  fin_cases c
  · exact hB0 ▸ hJ
  · exact hB1
  · exact hB2

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **(v) ⇒ (vi)**. -/
theorem vi_of_v {s t : ℕ} {K : Fin t → Finset V} (ht : 1 ≤ t) (hK : IsCliqueDecomp G s t K) {r : ℕ}
    (φ : V → Fin r) (k : Fin r → ℕ) (hk_le : ∀ i, k i ≤ s / 2)
    (hk : ∀ a i, ((K a).filter fun v => φ v = i).card = k i) :
    ∃ (π : V → Fin 3) (m : Fin 3 → ℕ), (∀ c, m c ≤ s / 2) ∧
      ∀ a c, ((K a).filter fun v => π v = c).card = m c := by
  have hsum := sum_profile G hK ht φ k hk
  obtain ⟨g, hg⟩ := exists_pack k hk_le (by omega)
  refine ⟨fun v => g (φ v), fun c => ∑ i, (if g i = c then k i else 0), hg, fun a c => ?_⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := φ) (s := (K a).filter fun v => g (φ v) = c)
    (t := univ.filter fun i => g i = c) (fun v hv => by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
      exact (Finset.mem_filter.mp hv).2)
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [← hk a i]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hv, -⟩, h2⟩
      exact ⟨hv, h2⟩
    · rintro ⟨hv, h2⟩
      exact ⟨⟨hv, h2 ▸ hi⟩, h2⟩
  · rfl

end Graph

end SntKs

end PtolCAT0
