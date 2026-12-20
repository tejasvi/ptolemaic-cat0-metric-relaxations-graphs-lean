import PtolCAT0.S4Cut

/-!
# Theorem 4.3: an optimal Ptolemaic pseudometric

The set of Ptolemaic pseudometrics `d` on `V` with `2λᵀDλ ≤ 1` for all `λ ∈ Δ_V` is closed and contained in
`[0, 1]^{V × V}` (`d(u, v) ≤ Cq(d) ≤ 1`), hence compact; `∑_E d` attains its maximum `m` on it. Every nonzero
Ptolemaic pseudometric `d` rescales to `d / Cq(d)` in this set, so `κ_P(G) ≤ m`. If `κ_P(G) = 4t` for a
`K_4`-decomposition, the maximizer has `∑_{u,v ∈ K_a} d = 8` (defect `0`) on every clique, and Lemma 3.2 gives
`r_{K_a}(w) ≤ 2` for all `w` and `r_{K_a}(u) = 2` for `u ∈ K_a`.
-/

set_option linter.unusedSectionVars false

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace S4

open CapQ Diam1

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Ptolemaic pseudometrics with `2λᵀDλ ≤ 1` on `Δ_V`. -/
def normSet (V : Type) [Fintype V] : Set (V → V → ℝ) :=
  {d | IsPseudometric d ∧ IsPtolemaic d ∧ ∀ l ∈ simplex V, 2 * ∑ u, ∑ v, l u * l v * d u v ≤ 1}

theorem mem_normSet_le_one {d : V → V → ℝ} (hd : d ∈ normSet V) (u v : V) : d u v ≤ 1 :=
  (Cap.le_capacity hd.1 u v).trans (capacity_le_of zero_le_one hd.2.2)

theorem continuous_eval (u v : V) : Continuous fun d : V → V → ℝ => d u v :=
  (continuous_apply v).comp (continuous_apply u)

theorem isClosed_normSet : IsClosed (normSet V) := by
  have h1 : IsClosed {d : V → V → ℝ | ∀ x, d x x = 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (continuous_eval x x) continuous_const
  have h2 : IsClosed {d : V → V → ℝ | ∀ x y, d x y = d y x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_eval x y) (continuous_eval y x)
  have h3 : IsClosed {d : V → V → ℝ | ∀ x y z, d x z ≤ d x y + d y z} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_le (continuous_eval x z) ((continuous_eval x y).add (continuous_eval y z))
  have h4 : IsClosed {d : V → V → ℝ | ∀ a b c e, d a b * d c e ≤ d a c * d b e + d a e * d b c} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c => isClosed_iInter fun e =>
      isClosed_le ((continuous_eval a b).mul (continuous_eval c e))
        (((continuous_eval a c).mul (continuous_eval b e)).add ((continuous_eval a e).mul (continuous_eval b c)))
  have h5 : IsClosed {d : V → V → ℝ | ∀ l ∈ simplex V, 2 * ∑ u, ∑ v, l u * l v * d u v ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
        continuous_const.mul (continuous_eval u v))) continuous_const
  have e : normSet V = {d : V → V → ℝ | ∀ x, d x x = 0} ∩ {d | ∀ x y, d x y = d y x} ∩
      {d | ∀ x y z, d x z ≤ d x y + d y z} ∩ {d | ∀ a b c e, d a b * d c e ≤ d a c * d b e + d a e * d b c} ∩
      {d | ∀ l ∈ simplex V, 2 * ∑ u, ∑ v, l u * l v * d u v ≤ 1} :=
    Set.ext fun d => ⟨fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩,
      fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨⟨h1, h2, h3⟩, h4, h5⟩⟩
  rw [e]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

theorem isCompact_normSet : IsCompact (normSet V) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : V => Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_normSet ?_
  intro d hd u _ v _
  exact ⟨pseudometric_nonneg hd.1 u v, mem_normSet_le_one hd u v⟩

theorem zero_mem_normSet : (fun _ _ => (0 : ℝ)) ∈ normSet V :=
  ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by norm_num⟩, fun _ _ _ _ => by norm_num,
    fun _ _ => by simp⟩

theorem continuous_edgeSum (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous fun d : V → V → ℝ => edgeSum G d := by
  unfold edgeSum
  refine Continuous.div_const (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_) _
  by_cases h : G.Adj u v
  · simp only [h, ↓reduceIte]
    exact continuous_eval u v
  · simp only [h, ↓reduceIte]
    exact continuous_const

theorem exists_max (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ d ∈ normSet V, ∀ d' ∈ normSet V, edgeSum G d' ≤ edgeSum G d := by
  obtain ⟨d, hd, hmax⟩ :=
    isCompact_normSet.exists_isMaxOn ⟨_, zero_mem_normSet⟩ (continuous_edgeSum G).continuousOn
  exact ⟨d, hd, fun d' hd' => isMaxOn_iff.mp hmax d' hd'⟩

theorem capacity_pos {d : V → V → ℝ} (hd : IsPseudometric d) (hne : d ≠ 0) : 0 < capacity d := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hne
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hu
  have hv' : d u v ≠ 0 := hv
  exact lt_of_lt_of_le (lt_of_le_of_ne (pseudometric_nonneg hd u v) (Ne.symm hv')) (Cap.le_capacity hd u v)

theorem normalize_mem {d : V → V → ℝ} (hd : IsPseudometric d) (hP : IsPtolemaic d) (hc : 0 < capacity d) :
    (fun u v => d u v / capacity d) ∈ normSet V := by
  refine ⟨⟨fun x => by simp [hd.1 x], fun x y => by simp only [hd.2.1 x y], fun x y z => ?_⟩, fun a b c e => ?_,
    fun l hl => ?_⟩
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (hd.2.2 x y z) hc.le
  · simp only
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div]
    exact div_le_div_of_nonneg_right (hP a b c e) (by positivity)
  · have e : ∑ u, ∑ v, l u * l v * (d u v / capacity d) = (∑ u, ∑ v, l u * l v * d u v) / capacity d := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    simp only
    rw [e, mul_div_assoc', div_le_one hc]
    exact two_quad_le_capacity d hl

theorem edgeSum_div (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → V → ℝ) (c : ℝ) :
    edgeSum G (fun u v => d u v / c) = edgeSum G d / c := by
  have h := edgeSum_mul G c⁻¹ d
  rw [div_eq_inv_mul, ← h]
  exact edgeSum_congr G fun u v _ => by ring

theorem edgeSum_zero (G : SimpleGraph V) [DecidableRel G.Adj] : edgeSum G (fun _ _ => (0 : ℝ)) = 0 := by
  simp [edgeSum]

theorem kappaP_le (G : SimpleGraph V) [DecidableRel G.Adj] {d₀ : V → V → ℝ}
    (hmax : ∀ d ∈ normSet V, edgeSum G d ≤ edgeSum G d₀) : kappaP G ≤ edgeSum G d₀ := by
  have h0 : 0 ≤ edgeSum G d₀ := by
    have := hmax _ zero_mem_normSet
    rwa [edgeSum_zero] at this
  unfold kappaP kappaOf
  split_ifs
  · exact h0
  · refine Real.sSup_le ?_ h0
    rintro r ⟨d, hd, hP, hne, rfl⟩
    have hc := capacity_pos hd hne
    have := hmax _ (normalize_mem hd hP hc)
    rwa [edgeSum_div] at this

/-- If `κ_P(G) = 4t`, there is `d ∈ normSet V` with `∑_{u,v ∈ K_a} d = 8` on every clique. -/
theorem exists_optimal {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {K : Fin t → Finset V}
    (hK : IsCliqueDecomp G 4 t K) (hκ : kappaP G = 4 * t) :
    ∃ d ∈ normSet V, ∀ a, ∑ u ∈ K a, ∑ v ∈ K a, d u v = 8 := by
  obtain ⟨d, hd, hmax⟩ := exists_max G
  have hge : 4 * (t : ℝ) ≤ edgeSum G d := hκ ▸ kappaP_le G hmax
  have hcap : capacity d ≤ 1 := capacity_le_of zero_le_one hd.2.2
  have hle : ∀ a, ∑ u ∈ K a, ∑ v ∈ K a, d u v ≤ 8 := by
    intro a
    have h := KKT.core_zero (d := d) (Q := K a) (Finset.card_pos.mp (by rw [(hK.1 a).1]; norm_num))
    rw [(hK.1 a).1] at h
    have h' : ((4 : ℕ) : ℝ) ^ 2 * capacity d ≤ ((4 : ℕ) : ℝ) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    norm_num at h h'
    linarith
  rw [edgeSum_decomp hK d hd.1.1] at hge
  refine ⟨d, hd, fun a => ?_⟩
  have hsum : ∑ b, (8 - ∑ u ∈ K b, ∑ v ∈ K b, d u v) = 0 := by
    have h8 : ∑ b, (8 - ∑ u ∈ K b, ∑ v ∈ K b, d u v) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    exact le_antisymm h8 (Finset.sum_nonneg fun b _ => sub_nonneg.mpr (hle b))
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sub_nonneg.mpr (hle b))).mp hsum a (Finset.mem_univ a)
  linarith

/-- Lemma 3.2 at defect `0`: `r_{K}(w) ≤ 2` for all `w` and `r_K(x) = 2` for `x ∈ K`. -/
theorem r_bounds {d : V → V → ℝ} (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {Q : Finset V}
    (hQ : Q.card = 4) (hS : ∑ u ∈ Q, ∑ v ∈ Q, d u v = 8) :
    (∀ w, ∑ u ∈ Q, d u w ≤ 2) ∧ ∀ x ∈ Q, ∑ u ∈ Q, d u x = 2 := by
  have hK := lem_ks_kkt V d hd hcap 4 Q (by norm_num) hQ
  have hδ : ((4 : ℕ) : ℝ) ^ 2 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2 = 0 := by
    rw [hS]
    norm_num
  obtain ⟨-, h1, h2, -⟩ := hK
  simp only [hδ, Real.sqrt_zero, add_zero, sub_zero] at h1 h2
  have h2' := h2 (by norm_num)
  norm_num at h1 h2'
  exact ⟨h1, fun x hx => le_antisymm (h1 x) (h2' x hx)⟩

end S4

end PtolCAT0
