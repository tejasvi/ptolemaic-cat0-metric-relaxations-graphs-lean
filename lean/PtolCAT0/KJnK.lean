import PtolCAT0.KJnKComb
import PtolCAT0.SDPBound
import PtolCAT0.SixPtA
/-!
# Lemma 6.2: `κ_P(J(n,k)) = κ_m(J(n,k)) = (s²/4) C(n, k−1)`

Let `1 ≤ k ≤ n/2`, `n − k ≥ 5` and `s = n − k + 1`. On the vertices of `J(n,k)` put `d₂ = s/(2(s − 1))` on edges and
`d₁ = d₂/√2` on distinct non-adjacent pairs (`jdist`). Since `d₁ ≤ d₂ ≤ 2 d₁` this is a pseudometric, and since
`d₂² = 2 d₁²` it is Ptolemaic (`jdist_ptol`): for distinct points the left side of Ptolemy's inequality is at most
`d₂² = 2 d₁²`, the right side at least `2 d₁²`.

**Capacity** (`cap_le_one`). Let `λ` maximize `λᵀ D λ` on `Δ_V`, with value `Q`. First-order optimality gives
`∑_w λ_w d(T, w) = Q` on the support of `λ`, and `∑_w λ_w d(T, w) = d₁ + (√2 − 1) d₁ (∑_{w ∼ T} λ_w − (1 + √2) λ_T)`.
So `g_T = ∑_{w ∼ T} λ_w − (1 + √2) λ_T` equals `M = (Q − d₁)/((√2 − 1) d₁)` on the support, and the abstract KKT bound
for the clique family of `J(n,k)` gives `M ≤ 1 − (2 + √2)/s`, i.e. `Cq(d) = 2Q ≤ 1`.

**Edge sum.** The cliques `K↓_S` decompose the edges, so `∑_E d = C(n, k−1) C(s, 2) d₂ = (s²/4) C(n, k−1)`. Hence
`κ_P ≥ ∑_E d / Cq(d) ≥ (s²/4) C(n, k−1)`, while `κ_P ≤ κ_m ≤ (s²/4) C(n, k−1)` by the clique decomposition bound.
-/

namespace PtolCAT0

open Finset

namespace KJnK

open KJnKComb

variable {n k : ℕ}

/-- The two-distance function: `b` on edges, `a` on distinct non-adjacent pairs. -/
noncomputable def jdist (n k : ℕ) (a b : ℝ) (A B : JV n k) : ℝ :=
  if A = B then 0 else if (johnson n k).Adj A B then b else a

theorem jdist_self (a b : ℝ) (A : JV n k) : jdist n k a b A A = 0 := by
  simp [jdist]

theorem jdist_bounds {a b : ℝ} (hab : a ≤ b) {A B : JV n k} (h : A ≠ B) :
    a ≤ jdist n k a b A B ∧ jdist n k a b A B ≤ b := by
  unfold jdist
  rw [ite_eq_right h]
  split_ifs
  · exact ⟨hab, le_rfl⟩
  · exact ⟨le_rfl, hab⟩

theorem jdist_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (A B : JV n k) : 0 ≤ jdist n k a b A B := by
  by_cases h : A = B
  · rw [h, jdist_self]
  · exact ha.trans (jdist_bounds hab h).1

theorem jdist_pseudo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) : IsPseudometric (jdist n k a b) := by
  refine ⟨jdist_self a b, fun A B => ?_, fun A B C => ?_⟩
  · unfold jdist
    by_cases h : A = B
    · subst h
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      by_cases hadj : (johnson n k).Adj A B
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
      · rw [ite_eq_right hadj, ite_eq_right (show ¬ (johnson n k).Adj B A from fun h' => hadj h'.symm)]
  · by_cases hAC : A = C
    · rw [hAC, jdist_self]
      exact add_nonneg (jdist_nonneg ha hab _ _) (jdist_nonneg ha hab _ _)
    by_cases hAB : A = B
    · rw [hAB, jdist_self]
      linarith
    by_cases hBC : B = C
    · rw [hBC, jdist_self]
      linarith
    have h1 := (jdist_bounds hab hAC).2
    have h2 := (jdist_bounds hab hAB).1
    have h3 := (jdist_bounds hab hBC).1
    linarith

/-- The two-distance function with `b² ≤ 2a²` is Ptolemaic. -/
theorem jdist_ptol {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hb2 : b * b ≤ 2 * (a * a)) :
    IsPtolemaic (jdist n k a b) := by
  refine SixPtA.isPtolemaic_of_distinct (jdist_pseudo ha hab hb)
    fun A B C E hAB hAC hAE hBC hBE hCE => ?_
  obtain ⟨-, h1⟩ := jdist_bounds hab hAB
  obtain ⟨h2, h2'⟩ := jdist_bounds hab hCE
  obtain ⟨h3, -⟩ := jdist_bounds hab hAC
  obtain ⟨h4, -⟩ := jdist_bounds hab hBE
  obtain ⟨h5, -⟩ := jdist_bounds hab hAE
  obtain ⟨h6, -⟩ := jdist_bounds hab hBC
  have p1 := mul_le_mul h1 h2' (ha.trans h2) (ha.trans hab)
  have p2 := mul_le_mul h3 h4 ha (ha.trans h3)
  have p3 := mul_le_mul h5 h6 ha (ha.trans h5)
  linarith

/-- `∑_w λ_w d(v, w) = a (1 − λ_v) + (b − a) ∑_{w ∼ v} λ_w`. -/
theorem row_sum {a b : ℝ} {l : JV n k → ℝ} (hl1 : ∑ w, l w = 1) (v : JV n k) :
    ∑ w, l w * jdist n k a b v w = a * (1 - l v) + (b - a) * KJnKAbs.nsum (johnson n k).Adj l v := by
  unfold KJnKAbs.nsum
  have e : ∀ w, l w * jdist n k a b v w =
      a * (l w - if w = v then l w else 0) + (b - a) * (if (johnson n k).Adj v w then l w else 0) := by
    intro w
    unfold jdist
    by_cases hvw : v = w
    · subst hvw
      simp
    · rw [ite_eq_right hvw, ite_eq_right (Ne.symm hvw)]
      by_cases hadj : (johnson n k).Adj v w
      · rw [ite_eq_left hadj, ite_eq_left hadj]
        ring
      · rw [ite_eq_right hadj, ite_eq_right hadj]
        ring
  rw [sum_congr rfl fun w _ => e w, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_ite_eq',
    ite_eq_left (mem_univ v), hl1]

/-- First-order optimality with equality on the support: `∑_w λ_w d(v, w) = λᵀ D λ` if `λ_v > 0`. -/
theorem kkt_eq {V : Type*} [Fintype V] {d : V → V → ℝ} (hd : IsPseudometric d) {l : V → ℝ} (hl : l ∈ simplex V)
    (hmax : ∀ l' ∈ simplex V, Cap.qf d l' ≤ Cap.qf d l) (v : V) (hv : 0 < l v) :
    ∑ w, l w * d v w = Cap.qf d l := by
  have hle := fun u => SDP.first_order hd hl hmax u
  have hl' := Cap.mem_simplex.mp hl
  have hq : Cap.qf d l = ∑ u, l u * ∑ w, l w * d u w := by
    unfold Cap.qf
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    ring
  have hsum : ∑ u, l u * (Cap.qf d l - ∑ w, l w * d u w) = 0 := by
    rw [sum_congr rfl fun u _ => mul_sub (l u) _ _, sum_sub_distrib, ← sum_mul, hl'.2, one_mul, ← hq, sub_self]
  have h0 := (sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hl'.1 u) (sub_nonneg.mpr (hle u))).mp hsum v
    (mem_univ v)
  rcases mul_eq_zero.mp h0 with h | h
  · linarith
  · linarith

/-- `d₂ = s/(2(s − 1))`, `s = n − k + 1`. -/
noncomputable def bval (n k : ℕ) : ℝ := ((n - k + 1 : ℕ) : ℝ) / (2 * (((n - k + 1 : ℕ) : ℝ) - 1))

/-- `d₁ = d₂/√2`. -/
noncomputable def aval (n k : ℕ) : ℝ := bval n k / Real.sqrt 2

theorem param_facts (h5 : 5 ≤ n - k) :
    (6 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) ∧ 0 < aval n k ∧ aval n k * Real.sqrt 2 = bval n k ∧
      bval n k * (2 * (((n - k + 1 : ℕ) : ℝ) - 1)) = ((n - k + 1 : ℕ) : ℝ) := by
  have hs : (6 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ n - k + 1)
  have hr0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < 2 * (((n - k + 1 : ℕ) : ℝ) - 1) := by linarith
  have hb0 : 0 < bval n k := div_pos (by linarith) hden
  exact ⟨hs, div_pos hb0 hr0, div_mul_cancel₀ _ hr0.ne', div_mul_cancel₀ _ hden.ne'⟩

theorem sqrt_facts : 0 < Real.sqrt 2 ∧ Real.sqrt 2 * Real.sqrt 2 = 2 ∧ 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  obtain ⟨h1, h2⟩ := KJnKAbs.sqrt_two_bounds
  exact ⟨Real.sqrt_pos.mpr (by norm_num), Real.mul_self_sqrt (by norm_num), by linarith, by linarith⟩

theorem dist_facts (h5 : 5 ≤ n - k) :
    0 ≤ aval n k ∧ aval n k ≤ bval n k ∧ bval n k ≤ 2 * aval n k ∧ bval n k * bval n k ≤ 2 * (aval n k * aval n k) := by
  obtain ⟨-, ha0, hbr, -⟩ := param_facts h5
  obtain ⟨-, hr2, hr1, hrb⟩ := sqrt_facts
  refine ⟨ha0.le, ?_, ?_, ?_⟩
  · rw [← hbr]
    nlinarith
  · rw [← hbr]
    nlinarith
  · have e : aval n k * Real.sqrt 2 * (aval n k * Real.sqrt 2) =
        aval n k * aval n k * (Real.sqrt 2 * Real.sqrt 2) := by ring
    rw [← hbr, e, hr2]
    linarith

/-- **`Cq(d) ≤ 1`** for the two-distance metric, via the abstract KKT bound. -/
theorem cap_le_one [Nonempty (JV n k)] (hk : 1 ≤ k) (hn : 2 * k ≤ n) (h5 : 5 ≤ n - k) :
    capacity (jdist n k (aval n k) (bval n k)) ≤ 1 := by
  obtain ⟨hs6, ha0, hbr, hb⟩ := param_facts h5
  obtain ⟨-, hr2, -, -⟩ := sqrt_facts
  obtain ⟨-, hab, hb2a, -⟩ := dist_facts h5
  have hd := jdist_pseudo (n := n) (k := k) ha0.le hab hb2a
  obtain ⟨l, hl, hcap⟩ := Cap.exists_capacity_eq (jdist n k (aval n k) (bval n k))
  have hmax : ∀ l' ∈ simplex (JV n k), Cap.qf (jdist n k (aval n k) (bval n k)) l' ≤
      Cap.qf (jdist n k (aval n k) (bval n k)) l := fun l' hl' => by
    have := Cap.two_qf_le_capacity (jdist n k (aval n k) (bval n k)) hl'
    linarith
  have hl' := Cap.mem_simplex.mp hl
  obtain ⟨Q, hQ⟩ : ∃ Q, Cap.qf (jdist n k (aval n k) (bval n k)) l = Q := ⟨_, rfl⟩
  have hc0 : 0 < (Real.sqrt 2 - 1) * aval n k := by
    have : 1 < Real.sqrt 2 := by
      obtain ⟨h, -⟩ := KJnKAbs.sqrt_two_bounds
      linarith
    exact mul_pos (by linarith) ha0
  obtain ⟨M, hM⟩ : ∃ M, M = (Q - aval n k) / ((Real.sqrt 2 - 1) * aval n k) := ⟨_, rfl⟩
  have hK : ∀ T, 0 < l T → KJnKAbs.nsum (johnson n k).Adj l T - (1 + Real.sqrt 2) * l T = M := by
    intro T hT
    have h1 := kkt_eq hd hl hmax T hT
    rw [row_sum hl'.2, hQ, ← hbr] at h1
    rw [hM, eq_div_iff hc0.ne']
    have h3 : Real.sqrt 2 * Real.sqrt 2 * (aval n k * l T) = 2 * (aval n k * l T) := by rw [hr2]
    linarith
  have hMb := KJnKAbs.kkt_bound (cliqueData hk hn) (by omega) (by omega) hl'.1 hl'.2 hK
  have hsR0 : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by linarith
  have e1 : ((n - k + 1 : ℕ) : ℝ) * ((2 + Real.sqrt 2) / ((n - k + 1 : ℕ) : ℝ)) = 2 + Real.sqrt 2 :=
    mul_div_cancel₀ _ hsR0.ne'
  have hsM : ((n - k + 1 : ℕ) : ℝ) * M ≤ ((n - k + 1 : ℕ) : ℝ) - 2 - Real.sqrt 2 := by
    have := mul_le_mul_of_nonneg_left hMb hsR0.le
    linarith
  have hMc : M * ((Real.sqrt 2 - 1) * aval n k) = Q - aval n k := by
    rw [hM]
    exact div_mul_cancel₀ _ hc0.ne'
  have h1 := mul_le_mul_of_nonneg_left hsM hc0.le
  have h2 : Real.sqrt 2 * Real.sqrt 2 * aval n k = 2 * aval n k := by rw [hr2]
  have h3 : aval n k * Real.sqrt 2 * ((n - k + 1 : ℕ) : ℝ) = bval n k * ((n - k + 1 : ℕ) : ℝ) := by rw [hbr]
  have h4 : ((n - k + 1 : ℕ) : ℝ) * (M * ((Real.sqrt 2 - 1) * aval n k)) =
      ((n - k + 1 : ℕ) : ℝ) * (Q - aval n k) := by rw [hMc]
  have h6 : ((n - k + 1 : ℕ) : ℝ) * (2 * Q) ≤ ((n - k + 1 : ℕ) : ℝ) * 1 := by linarith
  rw [hcap, hQ]
  exact le_of_mul_le_mul_left h6 hsR0

/-- `∑_{u,v ∈ K, u ≠ v} b = b |K| (|K| − 1)`. -/
theorem clique_pairs {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V) (b : ℝ) :
    ∑ u, ∑ v, (if u ∈ K ∧ v ∈ K ∧ u ≠ v then b else 0) = b * (K.card * (K.card - 1)) := by
  have e : ∀ u, ∑ v, (if u ∈ K ∧ v ∈ K ∧ u ≠ v then b else 0) = if u ∈ K then b * (K.card - 1) else 0 := by
    intro u
    by_cases hu : u ∈ K
    · rw [ite_eq_left hu]
      have hf : ∀ v, (if u ∈ K ∧ v ∈ K ∧ u ≠ v then b else 0) = if v ∈ K.erase u then b else 0 := by
        intro v
        by_cases hv : v ∈ K.erase u
        · rw [ite_eq_left hv, ite_eq_left (show u ∈ K ∧ v ∈ K ∧ u ≠ v from
            ⟨hu, (mem_erase.mp hv).2, Ne.symm (mem_erase.mp hv).1⟩)]
        · rw [ite_eq_right hv, ite_eq_right (show ¬ (u ∈ K ∧ v ∈ K ∧ u ≠ v) from
            fun h => hv (mem_erase.mpr ⟨Ne.symm h.2.2, h.2.1⟩))]
      rw [sum_congr rfl fun v _ => hf v, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      have hc : ((K.erase u).card : ℝ) + 1 = K.card := by exact_mod_cast card_erase_add_one hu
      rw [← hc]
      ring
    · rw [ite_eq_right hu]
      exact sum_eq_zero fun v _ => ite_eq_right fun h => hu h.1
  rw [sum_congr rfl fun u _ => e u, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

/-- **The edge sum** `∑_E d = (s²/4) C(n, k−1)`. -/
theorem edgeSum_eq (hk : 1 ≤ k) (hn : 2 * k ≤ n) (h5 : 5 ≤ n - k) :
    edgeSum (johnson n k) (jdist n k (aval n k) (bval n k)) =
      ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) := by
  obtain ⟨-, -, -, hb⟩ := param_facts h5
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k - 1} = n.choose (k - 1) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (Fin (n.choose (k - 1)) ≃ {S : Finset (Fin n) // S.card = k - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hK := decomp hk (by omega) e
  have e1 : ∀ u v, (if (johnson n k).Adj u v then jdist n k (aval n k) (bval n k) u v else 0) =
      (if (johnson n k).Adj u v then bval n k else 0) := by
    intro u v
    by_cases h : (johnson n k).Adj u v
    · rw [ite_eq_left h, ite_eq_left h]
      unfold jdist
      rw [ite_eq_right h.ne, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  have hcs := SDP.clique_sum (johnson n k) hK fun _ _ => bval n k
  have e2 : ∀ a, ∑ u, ∑ v, (if u ∈ down k (e a).1 ∧ v ∈ down k (e a).1 ∧ u ≠ v then bval n k else 0) =
      bval n k * (((n - k + 1 : ℕ) : ℝ) * (((n - k + 1 : ℕ) : ℝ) - 1)) := by
    intro a
    rw [clique_pairs, card_down hk (by omega) (e a).2]
  unfold edgeSum
  simp only [e1]
  rw [hcs, sum_congr rfl fun a _ => e2 a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e3 : bval n k * (((n - k + 1 : ℕ) : ℝ) - 1) = ((n - k + 1 : ℕ) : ℝ) / 2 := by linarith
  rw [show bval n k * (((n - k + 1 : ℕ) : ℝ) * (((n - k + 1 : ℕ) : ℝ) - 1)) =
    ((n - k + 1 : ℕ) : ℝ) * (bval n k * (((n - k + 1 : ℕ) : ℝ) - 1)) by ring, e3]
  ring

end KJnK

open KJnK KJnKComb in
/-- **Lemma 6.2** (`lem:kjnk_kkt`), Ptolemaic form: `κ_P(J(n,k)) = κ_m(J(n,k)) = (s²/4) C(n, k−1)` for
`1 ≤ k ≤ n/2`, `n − k ≥ 5`, `s = n − k + 1`. -/
theorem lem_kjnk_kkt_P : stmt_lem_kjnk_kkt_P := by
  intro n k hk hn h5
  obtain ⟨ha0, hab, hb2a, hb2⟩ := dist_facts h5
  obtain ⟨-, ha0', -, -⟩ := param_facts h5
  have hV : 2 ≤ Fintype.card (JV n k) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
    have := Nat.choose_le_choose k (by omega : k + 1 ≤ n)
    rw [Nat.choose_succ_self_right] at this
    omega
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (JV n k))
  have : Nonempty (JV n k) := ⟨u⟩
  have hd := jdist_pseudo (n := n) (k := k) ha0 hab hb2a
  have hne : jdist n k (aval n k) (bval n k) ≠ 0 := by
    intro h0
    have h1 := (jdist_bounds (n := n) (k := k) hab huv).1
    have h2 : jdist n k (aval n k) (bval n k) u v = 0 := by
      simpa using congrFun (congrFun h0 u) v
    linarith
  have hlow : edgeSum (johnson n k) (jdist n k (aval n k) (bval n k)) /
      capacity (jdist n k (aval n k) (bval n k)) ≤ kappaP (johnson n k) :=
    Cap.le_kappaOf (M := IsPtolemaic) (johnson n k) hV hd (jdist_ptol (n := n) (k := k) ha0 hab hb2a hb2) hne
  have hcap1 := cap_le_one hk hn h5
  have hcap0 := Cap.capacity_pos hd hne
  rw [edgeSum_eq hk hn h5] at hlow
  have hX : 0 ≤ ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) := by positivity
  have hlow' : ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ≤ kappaP (johnson n k) := by
    refine le_trans ?_ hlow
    rw [le_div_iff₀ hcap0]
    exact mul_le_of_le_one_right hX hcap1
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k - 1} = n.choose (k - 1) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (Fin (n.choose (k - 1)) ≃ {S : Finset (Fin n) // S.card = k - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hup := SDP.kappaM_le (johnson n k) (by omega : 2 ≤ n - k + 1) (decomp hk (by omega) e)
  have hPM : kappaP (johnson n k) ≤ kappaM (johnson n k) := Cap.kappaOf_mono (johnson n k) fun _ _ _ => trivial
  exact ⟨by linarith, by linarith⟩

end PtolCAT0
