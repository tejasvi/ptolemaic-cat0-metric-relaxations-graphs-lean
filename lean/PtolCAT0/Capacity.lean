import PtolCAT0.Spec
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# The capacity `Cq(d)` and the relaxations `κ_𝓜(G)`: basic facts

* `qf d l = λᵀ D λ`; `capacity d = 2 sup_{λ ∈ Δ_V} qf d l` (`capacity_eq`); the supremum is bounded
  (`qfSet_bddAbove`) and attained (`exists_capacity_eq`, compactness of `Δ_V`), so `2 qf d l ≤ Cq(d)` for
  `λ ∈ Δ_V` (`two_qf_le_capacity`) and `Cq(d) ≤ c` as soon as `2 qf d l ≤ c` on `Δ_V` (`capacity_le`);
* for a pseudometric: `d(u,v) ≤ Cq(d)` (`le_capacity`, testing `λ = (δ_u + δ_v)/2`), so `Cq(d) > 0` if `d ≠ 0`
  (`capacity_pos`), and `∑_E d ≤ |V|² Cq(d)` (`edgeSum_le_card_sq_mul`);
* `κ_𝓜(G)`: the set of ratios is bounded by `|V|²` (`ratioSet_bddAbove`); `κ_𝓜(G) ≥ 0` (`kappaOf_nonneg`); every
  ratio is at most `κ_𝓜(G)` (`le_kappaOf`); `κ_𝓜(G) ≤ c` if `∑_E d ≤ c Cq(d)` for all `d ∈ 𝓜` (`kappaOf_le`);
  `κ_𝓜` is monotone in `𝓜` (`kappaOf_mono`).
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Cap

variable {V : Type*} [Fintype V]

/-- The quadratic form `λᵀ D λ = ∑_{u,v} λ_u λ_v d(u,v)`. -/
def qf (d : V → V → ℝ) (l : V → ℝ) : ℝ := ∑ u, ∑ v, l u * l v * d u v

/-- The set of values of `λᵀ D λ` on the simplex. -/
def qfSet (d : V → V → ℝ) : Set ℝ := {r | ∃ l ∈ simplex V, r = qf d l}

theorem capacity_eq (d : V → V → ℝ) : capacity d = 2 * sSup (qfSet d) := rfl

theorem mem_simplex {l : V → ℝ} : l ∈ simplex V ↔ (∀ v, 0 ≤ l v) ∧ ∑ v, l v = 1 := Iff.rfl

theorem le_one_of_mem_simplex {l : V → ℝ} (hl : l ∈ simplex V) (v : V) : l v ≤ 1 := by
  rw [← hl.2]
  exact Finset.single_le_sum (fun w _ => hl.1 w) (Finset.mem_univ v)

theorem abs_qf_le {d : V → V → ℝ} {l : V → ℝ} (hl : l ∈ simplex V) :
    |qf d l| ≤ ∑ u, ∑ v, |d u v| := by
  unfold qf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hl.1 u), abs_of_nonneg (hl.1 v)]
  have h1 := le_one_of_mem_simplex hl u
  have h2 := le_one_of_mem_simplex hl v
  have h3 := hl.1 u
  have h4 := hl.1 v
  have h5 := abs_nonneg (d u v)
  have : l u * l v ≤ 1 := by nlinarith
  nlinarith

theorem qfSet_bddAbove (d : V → V → ℝ) : BddAbove (qfSet d) :=
  ⟨∑ u, ∑ v, |d u v|, by
    rintro _ ⟨l, hl, rfl⟩
    exact (le_abs_self _).trans (abs_qf_le hl)⟩

/-- `δ_v`, a vertex of the simplex. -/
theorem single_mem_simplex [DecidableEq V] (v : V) : Pi.single v (1 : ℝ) ∈ simplex V := by
  refine ⟨fun w => ?_, ?_⟩
  · by_cases h : w = v
    · subst h
      simp
    · simp [h]
  · simp

theorem two_qf_le_capacity (d : V → V → ℝ) {l : V → ℝ} (hl : l ∈ simplex V) : 2 * qf d l ≤ capacity d := by
  rw [capacity_eq]
  have := le_csSup (qfSet_bddAbove d) ⟨l, hl, rfl⟩
  linarith

theorem capacity_le [Nonempty V] (d : V → V → ℝ) {c : ℝ} (h : ∀ l ∈ simplex V, 2 * qf d l ≤ c) :
    capacity d ≤ c := by
  classical
  rw [capacity_eq]
  have hne : (qfSet d).Nonempty := ⟨_, Pi.single (Classical.arbitrary V) 1,
    single_mem_simplex _, rfl⟩
  have : sSup (qfSet d) ≤ c / 2 := csSup_le hne (by
    rintro _ ⟨l, hl, rfl⟩
    have := h l hl
    linarith)
  linarith

theorem isCompact_simplex : IsCompact (simplex V) := by
  have hsub : simplex V ⊆ Set.Icc (0 : V → ℝ) 1 := fun l hl => ⟨fun v => hl.1 v, fun v => le_one_of_mem_simplex hl v⟩
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  have h1 : IsClosed {l : V → ℝ | ∀ v, 0 ≤ l v} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  have h2 : IsClosed {l : V → ℝ | ∑ v, l v = 1} :=
    isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  exact h1.inter h2

theorem continuous_qf (d : V → V → ℝ) : Continuous (qf d) := by
  unfold qf
  fun_prop

/-- The maximum defining `Cq(d)` is attained. -/
theorem exists_capacity_eq [Nonempty V] (d : V → V → ℝ) : ∃ l ∈ simplex V, capacity d = 2 * qf d l := by
  classical
  have hne : (simplex V).Nonempty := ⟨_, single_mem_simplex (Classical.arbitrary V)⟩
  obtain ⟨l, hl, hmax⟩ := isCompact_simplex.exists_isMaxOn hne (continuous_qf d).continuousOn
  refine ⟨l, hl, le_antisymm (capacity_le d fun l' hl' => ?_) (two_qf_le_capacity d hl)⟩
  have := hmax hl'
  simp only [Set.mem_ofPred_eq] at this
  linarith

theorem qf_single [DecidableEq V] (d : V → V → ℝ) (v : V) : qf d (Pi.single v 1) = d v v := by
  unfold qf
  rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- `d(u,v) ≤ Cq(d)` for a pseudometric (test `λ = (δ_u + δ_v)/2`). -/
theorem le_capacity {d : V → V → ℝ} (hd : IsPseudometric d) (u v : V) : d u v ≤ capacity d := by
  classical
  by_cases huv : u = v
  · subst huv
    rw [hd.1 u]
    have := two_qf_le_capacity d (single_mem_simplex u)
    rw [qf_single, hd.1 u] at this
    linarith
  let l : V → ℝ := fun w => (if w = u then 1 / 2 else 0) + (if w = v then 1 / 2 else 0)
  have hl : l ∈ simplex V := by
    refine ⟨fun w => by simp only [l]; split_ifs <;> norm_num, ?_⟩
    simp only [l, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hlu : l u = 1 / 2 := by simp [l, huv]
  have hlv : l v = 1 / 2 := by simp [l, Ne.symm huv]
  have hl0 : ∀ w, w ≠ u ∧ w ≠ v → l w = 0 := fun w hw => by simp [l, hw.1, hw.2]
  have hq : qf d l = d u v / 2 := by
    unfold qf
    rw [Fintype.sum_eq_add u v huv (fun w hw => by simp [hl0 w hw]),
      Fintype.sum_eq_add u v huv (fun w hw => by simp [hl0 w hw]),
      Fintype.sum_eq_add u v huv (fun w hw => by simp [hl0 w hw]), hlu, hlv, hd.1 u, hd.1 v, hd.2.1 v u]
    ring
  have := two_qf_le_capacity d hl
  linarith

theorem capacity_nonneg {d : V → V → ℝ} (hd : IsPseudometric d) [Nonempty V] : 0 ≤ capacity d := by
  have := le_capacity hd (Classical.arbitrary V) (Classical.arbitrary V)
  rwa [hd.1] at this

theorem capacity_pos {d : V → V → ℝ} (hd : IsPseudometric d) (hne : d ≠ 0) : 0 < capacity d := by
  obtain ⟨u, v, huv⟩ : ∃ u v, d u v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun u => funext fun v => h u v)
  have hnn : 0 ≤ d u v := by
    have h1 := hd.2.2 u v u
    rw [hd.1 u, hd.2.1 v u] at h1
    linarith
  exact lt_of_lt_of_le (lt_of_le_of_ne hnn (Ne.symm huv)) (le_capacity hd u v)

omit [Fintype V] in
theorem nonneg_of_pseudometric {d : V → V → ℝ} (hd : IsPseudometric d) (u v : V) : 0 ≤ d u v := by
  have h1 := hd.2.2 u v u
  rw [hd.1 u, hd.2.1 v u] at h1
  linarith

section Graph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edgeSum_nonneg {d : V → V → ℝ} (h : ∀ u v, 0 ≤ d u v) : 0 ≤ edgeSum G d := by
  unfold edgeSum
  refine div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_) (by norm_num)
  split_ifs
  · exact h u v
  · exact le_rfl

theorem edgeSum_mono {d d' : V → V → ℝ} (h : ∀ u v, G.Adj u v → d u v ≤ d' u v) :
    edgeSum G d ≤ edgeSum G d' := by
  unfold edgeSum
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_) (by norm_num)
  split_ifs with hadj
  · exact h u v hadj
  · exact le_rfl

theorem edgeSum_le_card_sq_mul {d : V → V → ℝ} (hd : IsPseudometric d) :
    edgeSum G d ≤ (Fintype.card V : ℝ) ^ 2 * capacity d := by
  unfold edgeSum
  have hc : 0 ≤ capacity d := by
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [capacity_eq]
      have : qfSet d = ∅ := by
        ext r
        simp only [qfSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨l, hl, -⟩
        have := hl.2
        simp at this
      rw [this, Real.sSup_empty, mul_zero]
    · exact capacity_nonneg hd
  have hle : ∑ u, ∑ v, (if G.Adj u v then d u v else 0) ≤ ∑ _u : V, ∑ _v : V, capacity d :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      split_ifs
      · exact le_capacity hd u v
      · exact hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  nlinarith

/-- The set of ratios `∑_E d / Cq(d)` over nonzero pseudometrics in the class `M`. -/
def ratioSet (M : (V → V → ℝ) → Prop) : Set ℝ :=
  {r | ∃ d : V → V → ℝ, IsPseudometric d ∧ M d ∧ d ≠ 0 ∧ r = edgeSum G d / capacity d}

theorem kappaOf_eq (M : (V → V → ℝ) → Prop) :
    kappaOf G M = if Fintype.card V ≤ 1 then 0 else sSup (ratioSet G M) := rfl

theorem ratio_nonneg {d : V → V → ℝ} (hd : IsPseudometric d) : 0 ≤ edgeSum G d / capacity d := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : edgeSum G d = 0 := by simp [edgeSum]
    rw [this, zero_div]
  · exact div_nonneg (edgeSum_nonneg G (nonneg_of_pseudometric hd)) (capacity_nonneg hd)

theorem ratio_le_card_sq {d : V → V → ℝ} (hd : IsPseudometric d) (hne : d ≠ 0) :
    edgeSum G d / capacity d ≤ (Fintype.card V : ℝ) ^ 2 :=
  (div_le_iff₀ (capacity_pos hd hne)).mpr (edgeSum_le_card_sq_mul G hd)

theorem ratioSet_bddAbove (M : (V → V → ℝ) → Prop) : BddAbove (ratioSet G M) :=
  ⟨(Fintype.card V : ℝ) ^ 2, by
    rintro _ ⟨d, hd, -, hne, rfl⟩
    exact ratio_le_card_sq G hd hne⟩

theorem kappaOf_nonneg (M : (V → V → ℝ) → Prop) : 0 ≤ kappaOf G M := by
  rw [kappaOf_eq]
  split_ifs
  · exact le_rfl
  · rcases (ratioSet G M).eq_empty_or_nonempty with h | ⟨r, hr⟩
    · rw [h, Real.sSup_empty]
    · obtain ⟨d, hd, hM, hne, rfl⟩ := hr
      exact (ratio_nonneg G hd).trans (le_csSup (ratioSet_bddAbove G M) ⟨d, hd, hM, hne, rfl⟩)

/-- Every ratio `∑_E d / Cq(d)` with `d ∈ M` nonzero is at most `κ_M(G)` (`|V| ≥ 2`). -/
theorem le_kappaOf {M : (V → V → ℝ) → Prop} (hV : 2 ≤ Fintype.card V) {d : V → V → ℝ} (hd : IsPseudometric d)
    (hM : M d) (hne : d ≠ 0) : edgeSum G d / capacity d ≤ kappaOf G M := by
  rw [kappaOf_eq, ite_eq_right (by omega)]
  exact le_csSup (ratioSet_bddAbove G M) ⟨d, hd, hM, hne, rfl⟩

/-- `κ_M(G) ≤ c` if `∑_E d ≤ c Cq(d)` for every nonzero `d ∈ M` (`c ≥ 0`). -/
theorem kappaOf_le {M : (V → V → ℝ) → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ d : V → V → ℝ, IsPseudometric d → M d → d ≠ 0 → edgeSum G d ≤ c * capacity d) : kappaOf G M ≤ c := by
  rw [kappaOf_eq]
  split_ifs
  · exact hc
  · refine Real.sSup_le ?_ hc
    rintro _ ⟨d, hd, hM, hne, rfl⟩
    exact (div_le_iff₀ (capacity_pos hd hne)).mpr (h d hd hM hne)

/-- `κ_M(G) ≤ κ_{M'}(G)` if `M ⊆ M'` on pseudometrics. -/
theorem kappaOf_mono {M M' : (V → V → ℝ) → Prop} (h : ∀ d, IsPseudometric d → M d → M' d) :
    kappaOf G M ≤ kappaOf G M' := by
  rw [kappaOf_eq, kappaOf_eq]
  split_ifs with hV
  · exact le_rfl
  · refine Real.sSup_le ?_ ?_
    · rintro _ ⟨d, hd, hM, hne, rfl⟩
      exact le_csSup (ratioSet_bddAbove G M') ⟨d, hd, h d hd hM, hne, rfl⟩
    · have := kappaOf_nonneg G M'
      rwa [kappaOf_eq, ite_eq_right hV] at this

end Graph

end Cap

end PtolCAT0
