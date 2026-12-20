import PtolCAT0.Spec
/-!
# The maximal-clique dual-overlap KKT bound (Lemma 6.2), abstract form

Let `adj` be a symmetric irreflexive relation on a finite set `V` and `𝒞` a finite family of cliques
(`CliqueData`): every clique has at most `s` elements, every vertex and every edge lies in some clique of `𝒞`, a
vertex outside a clique `C ∈ 𝒞` has at most two neighbours in `C`, any two distinct `i, j ∈ C` lie in some
`C' ∈ 𝒞` containing every vertex outside `C` adjacent to both, and the neighbourhood of every vertex is covered by
at most `k` cliques of `𝒞` through it. For `λ ∈ Δ_V` put `g_T = ∑_{T' ∼ T} λ_{T'} − α λ_T`, `α = 1 + √2`.
If `g_T ≤ M` for all `T`, with equality when `λ_T > 0` (first-order optimality), then
`M ≤ 1 − (2 + √2)/s` (`kkt_bound`, for `s ≥ 6` and `k ≤ 5` when `s = 6`).

Proof (`main.tex` l.787–813): let `C₀ ∈ 𝒞` maximize `y_C = ∑_{T ∈ C} λ_T`, `y = y_{C₀}`, and let `D` be the
support of `λ` in `C₀`, `d = |D|`. Summing the KKT equalities over `D` gives
`d M = (d − 1 − α) y + E`, `E = ∑_{T ∉ C₀} λ_T m(T)` with `m(T) = |N(T) ∩ D|` (`sum_identity`); `m ≤ 2` gives
`E ≤ 2(1 − y)` (`E_le_two`), and `m ≤ 1 + m(m − 1)/2` with the pair property gives
`E ≤ (1 − y) + (d − 1)(d − 2) y / 2` (`E_le_pairs`). For `d = 1` all neighbours of the support point have
`λ = 0` (`E_le_zero_of_one`); for `d = 2` the neighbourhood cover gives `2M ≤ (k − α) y` (`nsum_le`). The six
cases are `final_arith`.
-/

namespace PtolCAT0

open Finset

namespace KJnKAbs

variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

/-- `∑_{w ∼ T} λ_w`. -/
def nsum (l : V → ℝ) (T : V) : ℝ := ∑ w, if adj T w then l w else 0

/-- The hypotheses on the clique family `𝒞`. -/
structure CliqueData (𝒞 : Finset (Finset V)) (k s : ℕ) : Prop where
  symm : ∀ u v, adj u v → adj v u
  irrefl : ∀ u, ¬ adj u u
  clique : ∀ C ∈ 𝒞, ∀ u ∈ C, ∀ v ∈ C, u ≠ v → adj u v
  card_le : ∀ C ∈ 𝒞, C.card ≤ s
  cover : ∀ T, ∃ C ∈ 𝒞, T ∈ C
  edge : ∀ T T', adj T T' → ∃ C ∈ 𝒞, T ∈ C ∧ T' ∈ C
  two : ∀ C ∈ 𝒞, ∀ T, T ∉ C → (C.filter (adj T)).card ≤ 2
  pair : ∀ C ∈ 𝒞, ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
    ∃ C' ∈ 𝒞, i ∈ C' ∧ j ∈ C' ∧ ∀ T, T ∉ C → adj T i → adj T j → T ∈ C'
  nbr : ∀ T, ∃ F ⊆ 𝒞, F.card ≤ k ∧ (∀ C ∈ F, T ∈ C) ∧ ∀ T', adj T T' → ∃ C ∈ F, T' ∈ C

variable {adj}

/-- `∑_{w ∉ C₀} λ_w = 1 − y_{C₀}`. -/
theorem sum_compl {l : V → ℝ} (hl1 : ∑ T, l T = 1) (C₀ : Finset V) : ∑ w ∈ C₀ᶜ, l w = 1 - ∑ w ∈ C₀, l w := by
  have := sum_add_sum_compl C₀ l
  linarith

section Sums

variable {𝒞 : Finset (Finset V)} {k s : ℕ} {l : V → ℝ}

/-- For `T` in a clique `C₀`: `∑_{w ∼ T} λ_w = (y_{C₀} − λ_T) + ∑_{w ∉ C₀, w ∼ T} λ_w`. -/
theorem nsum_split (h : CliqueData adj 𝒞 k s) {C₀ : Finset V} (hC₀ : C₀ ∈ 𝒞) {T : V} (hT : T ∈ C₀) :
    nsum adj l T = (∑ w ∈ C₀, l w - l T) + ∑ w ∈ C₀ᶜ, (if adj T w then l w else 0) := by
  unfold nsum
  rw [← sum_add_sum_compl C₀]
  congr 1
  have e : ∀ w ∈ C₀, (if adj T w then l w else 0) = l w - (if w = T then l w else 0) := by
    intro w hw
    by_cases hwT : w = T
    · subst hwT
      simp [h.irrefl]
    · rw [ite_eq_left (h.clique C₀ hC₀ T hT w hw (Ne.symm hwT)), ite_eq_right hwT, sub_zero]
  rw [sum_congr rfl e, sum_sub_distrib, sum_ite_eq' C₀ T l, ite_eq_left hT]

/-- **Summing the neighbour sums over the support `D` of `λ` in `C₀`.** -/
theorem sum_identity (h : CliqueData adj 𝒞 k s) (hl0 : ∀ T, 0 ≤ l T) {C₀ : Finset V} (hC₀ : C₀ ∈ 𝒞) :
    ∑ T ∈ C₀.filter (fun T => 0 < l T), nsum adj l T =
      ((C₀.filter (fun T => 0 < l T)).card - 1) * ∑ w ∈ C₀, l w +
        ∑ w ∈ C₀ᶜ, l w * ((C₀.filter (fun T => 0 < l T)).filter (adj w)).card := by
  set D := C₀.filter (fun T => 0 < l T) with hD
  have hy : ∑ w ∈ C₀, l w = ∑ T ∈ D, l T := by
    rw [hD, sum_filter_of_ne]
    intro x _ hx
    exact lt_of_le_of_ne (hl0 x) (Ne.symm hx)
  have h1 : ∀ T ∈ D, nsum adj l T = (∑ w ∈ C₀, l w - l T) + ∑ w ∈ C₀ᶜ, (if adj T w then l w else 0) :=
    fun T hT => nsum_split h hC₀ (mem_filter.mp hT).1
  rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← hy, sum_comm]
  have h2 : ∀ w ∈ C₀ᶜ, ∑ T ∈ D, (if adj T w then l w else 0) = l w * (D.filter (adj w)).card := by
    intro w _
    have hf : D.filter (fun T => adj T w) = D.filter (adj w) := by
      ext T
      simp only [mem_filter]
      exact ⟨fun hh => ⟨hh.1, h.symm _ _ hh.2⟩, fun hh => ⟨hh.1, h.symm _ _ hh.2⟩⟩
    rw [← sum_filter, hf, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl h2]
  ring

/-- `E ≤ 2(1 − y)`: a vertex outside `C₀` has at most two neighbours in `C₀`. -/
theorem E_le_two (h : CliqueData adj 𝒞 k s) (hl0 : ∀ T, 0 ≤ l T) (hl1 : ∑ T, l T = 1) {C₀ : Finset V}
    (hC₀ : C₀ ∈ 𝒞) (D : Finset V) (hD : D ⊆ C₀) :
    ∑ w ∈ C₀ᶜ, l w * (D.filter (adj w)).card ≤ 2 * (1 - ∑ w ∈ C₀, l w) := by
  rw [← sum_compl hl1, mul_sum]
  refine sum_le_sum fun w hw => ?_
  have hm : (D.filter (adj w)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ hD)).trans (h.two C₀ hC₀ w (mem_compl.mp hw))
  have : ((D.filter (adj w)).card : ℝ) ≤ 2 := by exact_mod_cast hm
  nlinarith [hl0 w]

omit [Fintype V] in
/-- `∑_{i ∈ D} ∑_{j ∈ D \ {i}} [w ∼ i, w ∼ j] c = c · m (m − 1)` with `m = |N(w) ∩ D|`. -/
theorem pair_count (D : Finset V) (w : V) (c : ℝ) :
    ∑ i ∈ D, ∑ j ∈ D.erase i, (if adj w i ∧ adj w j then c else 0) =
      c * ((D.filter (adj w)).card * ((D.filter (adj w)).card - 1)) := by
  have inner : ∀ i ∈ D, ∑ j ∈ D.erase i, (if adj w i ∧ adj w j then c else 0) =
      if adj w i then c * ((D.filter (adj w)).card - 1) else 0 := by
    intro i hi
    by_cases ha : adj w i
    · rw [ite_eq_left ha]
      simp only [ha, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_erase]
      have hc' : (((D.filter (adj w)).erase i).card : ℝ) + 1 = (D.filter (adj w)).card := by
        exact_mod_cast card_erase_add_one (mem_filter.mpr ⟨hi, ha⟩)
      rw [← hc']
      ring
    · rw [ite_eq_right ha]
      exact sum_eq_zero fun j _ => ite_eq_right fun hh => ha hh.1
  rw [sum_congr rfl inner, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- The pair property: `∑_{w ∉ C₀, w ∼ i, w ∼ j} λ_w ≤ y_{C₀} − λ_i − λ_j` for distinct `i, j ∈ C₀`. -/
theorem pair_term (h : CliqueData adj 𝒞 k s) (hl0 : ∀ T, 0 ≤ l T) {C₀ : Finset V} (hC₀ : C₀ ∈ 𝒞)
    (hmax : ∀ C ∈ 𝒞, ∑ w ∈ C, l w ≤ ∑ w ∈ C₀, l w) {i j : V} (hi : i ∈ C₀) (hj : j ∈ C₀) (hij : i ≠ j) :
    ∑ w ∈ C₀ᶜ, (if adj w i ∧ adj w j then l w else 0) ≤ ∑ w ∈ C₀, l w - l i - l j := by
  obtain ⟨C', hC', hiC', hjC', hT⟩ := h.pair C₀ hC₀ i hi j hj hij
  rw [← sum_filter]
  have hsub : C₀ᶜ.filter (fun w => adj w i ∧ adj w j) ⊆ (C'.erase i).erase j := by
    intro w hw
    rw [mem_filter, mem_compl] at hw
    rw [mem_erase, mem_erase]
    refine ⟨?_, ?_, hT w hw.1 hw.2.1 hw.2.2⟩
    · rintro rfl
      exact hw.1 hj
    · rintro rfl
      exact hw.1 hi
  have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hl0 x)
  have h2 := add_sum_erase C' l hiC'
  have h3 := add_sum_erase (C'.erase i) l (mem_erase.mpr ⟨Ne.symm hij, hjC'⟩)
  have h4 := hmax C' hC'
  linarith

omit [Fintype V] in
/-- `∑_{i ∈ D} ∑_{j ∈ D \ {i}} (y − λ_i − λ_j)` in closed form. -/
theorem double_sum (D : Finset V) (y : ℝ) :
    ∑ i ∈ D, ∑ j ∈ D.erase i, (y - l i - l j) =
      (D.card : ℝ) * (((D.card : ℝ) - 1) * y - ∑ i ∈ D, l i) - ((D.card : ℝ) - 2) * ∑ i ∈ D, l i := by
  have e : ∀ i ∈ D, ∑ j ∈ D.erase i, (y - l i - l j) =
      (((D.card : ℝ) - 1) * y - ∑ i ∈ D, l i) - ((D.card : ℝ) - 2) * l i := by
    intro i hi
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_erase_eq_sub hi]
    have hc' : ((D.erase i).card : ℝ) + 1 = D.card := by exact_mod_cast card_erase_add_one hi
    rw [← hc']
    ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]

/-- `E ≤ (1 − y) + (d − 1)(d − 2) y / 2`, from `m ≤ 1 + m(m − 1)/2` and the pair property. -/
theorem E_le_pairs (h : CliqueData adj 𝒞 k s) (hl0 : ∀ T, 0 ≤ l T) (hl1 : ∑ T, l T = 1) {C₀ : Finset V}
    (hC₀ : C₀ ∈ 𝒞) (hmax : ∀ C ∈ 𝒞, ∑ w ∈ C, l w ≤ ∑ w ∈ C₀, l w) {D : Finset V} (hD : D ⊆ C₀)
    (hyD : ∑ i ∈ D, l i = ∑ w ∈ C₀, l w) :
    ∑ w ∈ C₀ᶜ, l w * (D.filter (adj w)).card ≤
      (1 - ∑ w ∈ C₀, l w) + ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2) / 2 * ∑ w ∈ C₀, l w := by
  have hpt : ∀ w ∈ C₀ᶜ, l w * (D.filter (adj w)).card ≤
      l w + 1 / 2 * ∑ i ∈ D, ∑ j ∈ D.erase i, (if adj w i ∧ adj w j then l w else 0) := by
    intro w _
    rw [pair_count]
    have hm : ((D.filter (adj w)).card : ℝ) ≤
        1 + (D.filter (adj w)).card * ((D.filter (adj w)).card - 1) / 2 := by
      rcases Nat.lt_or_ge (D.filter (adj w)).card 2 with h2 | h2
      · have h3 : ((D.filter (adj w)).card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp h2
        nlinarith
      · have h3 : (2 : ℝ) ≤ (D.filter (adj w)).card := by exact_mod_cast h2
        nlinarith
    linarith [mul_le_mul_of_nonneg_left hm (hl0 w)]
  have hQ : ∑ w ∈ C₀ᶜ, ∑ i ∈ D, ∑ j ∈ D.erase i, (if adj w i ∧ adj w j then l w else 0) =
      ∑ i ∈ D, ∑ j ∈ D.erase i, ∑ w ∈ C₀ᶜ, (if adj w i ∧ adj w j then l w else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  have hb : ∑ i ∈ D, ∑ j ∈ D.erase i, ∑ w ∈ C₀ᶜ, (if adj w i ∧ adj w j then l w else 0) ≤
      ∑ i ∈ D, ∑ j ∈ D.erase i, (∑ w ∈ C₀, l w - l i - l j) :=
    sum_le_sum fun i hi => sum_le_sum fun j hj =>
      pair_term h hl0 hC₀ hmax (hD hi) (hD (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm
  rw [double_sum, hyD] at hb
  have h3 := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, hQ, sum_compl hl1] at h3
  linarith

/-- If `d = 1`, every neighbour outside `C₀` of the support point `T₁` has weight `0`, so `E ≤ 0`. -/
theorem E_le_zero_of_one (h : CliqueData adj 𝒞 k s) (hl0 : ∀ T, 0 ≤ l T) {C₀ : Finset V}
    (hmax : ∀ C ∈ 𝒞, ∑ w ∈ C, l w ≤ ∑ w ∈ C₀, l w) {T₁ : V} (hT₁ : T₁ ∈ C₀)
    (hy : l T₁ = ∑ w ∈ C₀, l w) :
    ∑ w ∈ C₀ᶜ, l w * (({T₁} : Finset V).filter (adj w)).card ≤ 0 := by
  refine sum_nonpos fun w hw => ?_
  have hwT : w ≠ T₁ := fun e => mem_compl.mp hw (by rw [e]; exact hT₁)
  by_cases ha : adj w T₁
  · obtain ⟨C, hC, hwC, hTC⟩ := h.edge w T₁ ha
    have hsub : ({w, T₁} : Finset V) ⊆ C := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hwC
      · exact hTC
    have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hl0 x)
    rw [sum_pair hwT] at h1
    have h2 := hmax C hC
    have hw0 : l w = 0 := le_antisymm (by linarith) (hl0 w)
    rw [hw0, zero_mul]
  · rw [filter_singleton, ite_eq_right ha, card_empty, Nat.cast_zero, mul_zero]

/-- The neighbourhood cover: `∑_{w ∼ T} λ_w ≤ k (y − λ_T)` for `T ∈ C₀`. -/
theorem nsum_le (h : CliqueData adj 𝒞 k s) (hl0 : ∀ T, 0 ≤ l T) {C₀ : Finset V}
    (hmax : ∀ C ∈ 𝒞, ∑ w ∈ C, l w ≤ ∑ w ∈ C₀, l w) {T : V} (hT : T ∈ C₀) :
    nsum adj l T ≤ k * (∑ w ∈ C₀, l w - l T) := by
  obtain ⟨F, hF, hFk, hFT, hFc⟩ := h.nbr T
  have hnn : ∀ w, ∀ C ∈ F, 0 ≤ (if w ∈ C.erase T then l w else 0) := fun w C _ => by
    split_ifs
    exacts [hl0 w, le_rfl]
  have hpt : ∀ w, (if adj T w then l w else 0) ≤ ∑ C ∈ F, (if w ∈ C.erase T then l w else 0) := by
    intro w
    by_cases ha : adj T w
    · rw [ite_eq_left ha]
      obtain ⟨C, hC, hwC⟩ := hFc w ha
      have hne : w ≠ T := fun e => by
        subst e
        exact h.irrefl _ ha
      have h1 := single_le_sum (hnn w) hC
      have e : (if w ∈ C.erase T then l w else 0) = l w := ite_eq_left (mem_erase.mpr ⟨hne, hwC⟩)
      linarith
    · rw [ite_eq_right ha]
      exact sum_nonneg (hnn w)
  have h1 : nsum adj l T ≤ ∑ C ∈ F, ∑ w ∈ C.erase T, l w := by
    unfold nsum
    refine (sum_le_sum fun w _ => hpt w).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun C _ => ?_
    rw [sum_ite_mem, univ_inter]
  have h2 : ∀ C ∈ F, ∑ w ∈ C.erase T, l w ≤ ∑ w ∈ C₀, l w - l T := by
    intro C hC
    rw [sum_erase_eq_sub (hFT C hC)]
    linarith [hmax C (hF hC)]
  have h3 := sum_le_sum h2
  rw [sum_const, nsmul_eq_mul] at h3
  have hyT : l T ≤ ∑ w ∈ C₀, l w := single_le_sum (fun x _ => hl0 x) hT
  have hFk' : (F.card : ℝ) ≤ k := by exact_mod_cast hFk
  linarith [mul_le_mul_of_nonneg_right hFk' (sub_nonneg.mpr hyT)]

end Sums

theorem sqrt_two_bounds : (1.41 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.42 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- The six-case arithmetic of Lemma 6.2: with `d = |D| ∈ [1, s]`, `y ∈ (0, 1]` and the bounds on `E`,
`M ≤ 1 − (2 + √2)/s`. -/
theorem final_arith {d k s : ℕ} {y M E : ℝ} (hd1 : 1 ≤ d) (hds : d ≤ s) (hs : 6 ≤ s) (hk : s = 6 → k ≤ 5)
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hkey : (d : ℝ) * M = ((d : ℝ) - 1 - (1 + Real.sqrt 2)) * y + E)
    (hE1 : E ≤ 2 * (1 - y)) (hE2 : E ≤ (1 - y) + ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * y)
    (hc1 : d = 1 → E ≤ 0) (hc2 : d = 2 → 2 * M ≤ ((k : ℝ) - (1 + Real.sqrt 2)) * y) :
    M ≤ 1 - (2 + Real.sqrt 2) / s := by
  obtain ⟨hra, hrb⟩ := sqrt_two_bounds
  have hr0 := Real.sqrt_nonneg 2
  have hry : 1.41 * y ≤ Real.sqrt 2 * y := mul_le_mul_of_nonneg_right hra.le hy0.le
  have hsR : (6 : ℝ) ≤ s := by exact_mod_cast hs
  have hc6 : (2 + Real.sqrt 2) / s ≤ (2 + Real.sqrt 2) / 6 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hsR
  rcases Nat.lt_or_ge d 6 with hd6 | hd6
  · interval_cases d
    · have h1 := hc1 rfl
      push_cast at hkey
      linarith
    · have h2 := hc2 rfl
      push_cast at hkey hE2
      rcases Nat.lt_or_ge s 7 with hs7 | hs7
      · have hkR : (k : ℝ) ≤ 5 := by exact_mod_cast hk (by omega)
        have h3 : 2 * M ≤ (4 - Real.sqrt 2) * y := by
          linarith [mul_le_mul_of_nonneg_right hkR hy0.le]
        have h4 : 2 * M ≤ 1 - (1 + Real.sqrt 2) * y := by linarith
        have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + Real.sqrt 2)
        have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 4 - Real.sqrt 2)
        linarith
      · have hs7R : (7 : ℝ) ≤ s := by exact_mod_cast hs7
        have hc7 : (2 + Real.sqrt 2) / s ≤ (2 + Real.sqrt 2) / 7 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hs7R
        linarith
    · push_cast at hkey hE2
      linarith
    · push_cast at hkey hE1 hE2
      rcases le_total y (1 / 4) with hy | hy
      · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - Real.sqrt 2) (by linarith : (0 : ℝ) ≤ 1 / 4 - y)]
      · linarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ y - 1 / 4)]
    · push_cast at hkey hE1 hE2
      rcases le_total y (1 / 7) with hy | hy
      · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 8 - Real.sqrt 2) (by linarith : (0 : ℝ) ≤ 1 / 7 - y)]
      · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 2 - 1) (by linarith : (0 : ℝ) ≤ y - 1 / 7)]
  · have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd6
    have hdsR : (d : ℝ) ≤ s := by exact_mod_cast hds
    have hdpos : (0 : ℝ) < d := by linarith
    have hdM : (d : ℝ) * M ≤ d - (2 + Real.sqrt 2) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d - 4 - Real.sqrt 2) (by linarith : (0 : ℝ) ≤ 1 - y)]
    have h1 : (2 + Real.sqrt 2) / d ≤ 1 - M := by
      rw [div_le_iff₀ hdpos]
      linarith
    have hcd : (2 + Real.sqrt 2) / s ≤ (2 + Real.sqrt 2) / d :=
      div_le_div_of_nonneg_left (by positivity) hdpos hdsR
    linarith

section Bound

variable {𝒞 : Finset (Finset V)} {k s : ℕ} {l : V → ℝ}

/-- **Lemma 6.2, abstract KKT bound.** If `λ ∈ Δ_V` satisfies `∑_{w ∼ T} λ_w − (1 + √2) λ_T = M` on its
support, then `M ≤ 1 − (2 + √2)/s`. -/
theorem kkt_bound (h : CliqueData adj 𝒞 k s) (hs : 6 ≤ s) (hk : s = 6 → k ≤ 5) (hl0 : ∀ T, 0 ≤ l T)
    (hl1 : ∑ T, l T = 1) {M : ℝ} (hK : ∀ T, 0 < l T → nsum adj l T - (1 + Real.sqrt 2) * l T = M) :
    M ≤ 1 - (2 + Real.sqrt 2) / s := by
  obtain ⟨T₀, -, hT₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := l) (by rw [hl1]; norm_num)
  have hT₀' : 0 < l T₀ := lt_of_le_of_ne (hl0 T₀) (Ne.symm hT₀)
  obtain ⟨C, hC, hT₀C⟩ := h.cover T₀
  obtain ⟨C₀, hC₀, hmax⟩ := exists_max_image 𝒞 (fun C => ∑ w ∈ C, l w) ⟨C, hC⟩
  have hy0 : 0 < ∑ w ∈ C₀, l w :=
    lt_of_lt_of_le (lt_of_lt_of_le hT₀' (single_le_sum (fun x _ => hl0 x) hT₀C)) (hmax C hC)
  have hy1 : ∑ w ∈ C₀, l w ≤ 1 := hl1 ▸ sum_le_univ_sum_of_nonneg hl0
  have hsi := sum_identity h hl0 hC₀ (l := l)
  set D := C₀.filter (fun T => 0 < l T) with hD
  have hDC : D ⊆ C₀ := filter_subset _ _
  have hyD : ∑ i ∈ D, l i = ∑ w ∈ C₀, l w := by
    rw [hD, sum_filter_of_ne]
    intro x _ hx
    exact lt_of_le_of_ne (hl0 x) (Ne.symm hx)
  have hd1 : 1 ≤ D.card := by
    rcases Nat.eq_zero_or_pos D.card with h0 | h0
    · rw [card_eq_zero] at h0
      rw [h0, sum_empty] at hyD
      linarith
    · exact h0
  have hds : D.card ≤ s := (card_le_card hDC).trans (h.card_le C₀ hC₀)
  have hkey : (D.card : ℝ) * M = ((D.card : ℝ) - 1 - (1 + Real.sqrt 2)) * ∑ w ∈ C₀, l w +
      ∑ w ∈ C₀ᶜ, l w * (D.filter (adj w)).card := by
    have e1 : ∑ T ∈ D, (nsum adj l T - (1 + Real.sqrt 2) * l T) = ∑ T ∈ D, M :=
      sum_congr rfl fun T hT => hK T (mem_filter.mp hT).2
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum, hyD, hsi] at e1
    linarith
  have hc1 : D.card = 1 → ∑ w ∈ C₀ᶜ, l w * (D.filter (adj w)).card ≤ 0 := by
    intro h1
    obtain ⟨T₁, hT₁⟩ := card_eq_one.mp h1
    have hT₁D : T₁ ∈ D := by
      rw [hT₁]
      exact mem_singleton_self T₁
    have hy : l T₁ = ∑ w ∈ C₀, l w := by rw [← hyD, hT₁, sum_singleton]
    rw [hT₁]
    exact E_le_zero_of_one h hl0 hmax (hDC hT₁D) hy
  have hc2 : D.card = 2 → 2 * M ≤ ((k : ℝ) - (1 + Real.sqrt 2)) * ∑ w ∈ C₀, l w := by
    intro h2
    obtain ⟨T₁, T₂, hne, hT⟩ := card_eq_two.mp h2
    have hT₁D : T₁ ∈ D := by
      rw [hT]
      exact mem_insert_self _ _
    have hT₂D : T₂ ∈ D := by
      rw [hT]
      exact mem_insert_of_mem (mem_singleton_self _)
    have hsum : l T₁ + l T₂ = ∑ w ∈ C₀, l w := by rw [← hyD, hT, sum_pair hne]
    have e₁ := hK T₁ (mem_filter.mp hT₁D).2
    have e₂ := hK T₂ (mem_filter.mp hT₂D).2
    have n₁ := nsum_le h hl0 hmax (hDC hT₁D)
    have n₂ := nsum_le h hl0 hmax (hDC hT₂D)
    have hk' : (k : ℝ) * (l T₁ + l T₂) = k * ∑ w ∈ C₀, l w := by rw [hsum]
    have hα : (1 + Real.sqrt 2) * (l T₁ + l T₂) = (1 + Real.sqrt 2) * ∑ w ∈ C₀, l w := by rw [hsum]
    linarith
  exact final_arith hd1 hds hs hk hy0 hy1 hkey (E_le_two h hl0 hl1 hC₀ D hDC)
    (E_le_pairs h hl0 hl1 hC₀ hmax hDC hyD) hc1 hc2

end Bound

end KJnKAbs

end PtolCAT0
