import PtolCAT0.Spec4
import PtolCAT0.Spec11
import PtolCAT0.KKT
/-!
# Theorem 5.5(1), Step 1: anchor rigidity

Let `d` be a Ptolemaic pseudometric with `Cq(d) ≤ 1` and `φ` a copy of the gadget `A_0` with total defect
`∑_{Q ∈ A_0} δ_Q ≤ 1/14400`. If the four points `p_i` of `Q_0` were pairwise more than `1/720` apart, the bump functions
`f_i = max(0, r − d(·, p_i))`, `r = 1/1440`, are `1`-Lipschitz with `∑_{Q_0} f_i = r`; the Lipschitz telescoping
bound along `A_0` (`GadgetLip`) gives `∑_Q f_i ≥ r − 9/14400 > 0` for every gadget clique `Q`, so `Q` meets each of
the four disjoint balls `B°(p_i, r)` and therefore exactly once. This is a proper `4`-colouring of `A_0`, which does
not exist (`GadgetNoColor`); hence some pair of `Q_0` is at distance `≤ 1/720` (`no_spread`). Labelling that pair
`z₀, z₀'` and the other two `z₁, z₁'`, Lemma 3.2(3) gives `d(z₁, z₁') ≤ 1/720 + 2/120 = 13/720`, and Lemma 3.2(2) with
`d ≤ Cq(d) ≤ 1` gives `d(z₀, z₁) ≥ 2 − 1/120 − 1/720 − 1 = 1 − 7/720` (`label`, `step1`).
-/

namespace PtolCAT0

open Finset

/-- The gadget `A_0` has no proper `4`-colouring (as stated in the proof of Theorem 5.5). -/
def GadgetNoColor : Prop :=
  ∀ χ : GadgetV → Fin 4, (∀ q, ∀ x ∈ gadgetClique q, ∀ y ∈ gadgetClique q, χ x = χ y → x = y) → False

/-- Lipschitz telescoping along the cliques of a copy of `A_0` (Step 1 of the proof of Theorem 5.5(1)). -/
def GadgetLip : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → V → ℝ), IsPseudometric d → IsPtolemaic d → capacity d ≤ 1 →
    ∀ φ : GadgetV → V, Function.Injective φ → ∑ q, defect d ((gadgetClique q).image φ) ≤ 1 / 44 →
      ∀ f : V → ℝ, (∀ x y, |f x - f y| ≤ d x y) → ∀ q,
        |∑ g ∈ gadgetClique q, f (φ g) - ∑ g ∈ gadgetClique (Sum.inr ()), f (φ g)| ≤
          9 * ∑ q', defect d ((gadgetClique q').image φ)

namespace Apx

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The four points of `Q_0`. -/
def q0pt : Fin 4 → GadgetV := ![Sum.inl (0, 0), Sum.inl (0, 1), Sum.inr 0, Sum.inr 1]

theorem gadgetClique_card : ∀ q, (gadgetClique q).card = 4 := by
  decide

theorem q0pt_inj : Function.Injective q0pt := by
  decide

theorem gadgetClique_q0 : gadgetClique (Sum.inr ()) = {q0pt 0, q0pt 1, q0pt 2, q0pt 3} := by
  decide

theorem defect_nonneg {d : V → V → ℝ} (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {Q : Finset V}
    (hQ : Q.card = 4) : 0 ≤ defect d Q := by
  obtain ⟨h0, -⟩ := lem_ks_kkt V d hd hcap 4 Q (by norm_num) hQ
  unfold defect
  rw [hQ]
  exact h0

omit [DecidableEq V] in
theorem dist_le_one {d : V → V → ℝ} (hd : IsPseudometric d) (hcap : capacity d ≤ 1) (u v : V) : d u v ≤ 1 :=
  (Cap.le_capacity hd u v).trans hcap

theorem sqrt_le {δ : ℝ} (h : δ ≤ 1 / 14400) : Real.sqrt δ ≤ 1 / 120 := by
  have e : Real.sqrt (1 / 14400) = 1 / 120 := by
    rw [show (1 : ℝ) / 14400 = (1 / 120) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [← e]
  exact Real.sqrt_le_sqrt h

/-- Labelling: with `d(a, b) ≤ 1/720` and `δ_{a,b,c,e} ≤ 1/14400`, `d(c, e) ≤ 13/720` and `d(a, c) ≥ 1 − 7/720`. -/
theorem label {d : V → V → ℝ} (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {a b c e : V}
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e) (hQ : defect d {a, b, c, e} ≤ 1 / 14400)
    (hab : d a b ≤ 1 / 720) : d c e ≤ 13 / 720 ∧ 1 - 7 / 720 ≤ d a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hcard : ({a, b, c, e} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [h1, h2, h3]), card_insert_of_notMem (by simp [h4, h5]),
      card_pair h6]
  obtain ⟨-, -, hlow, hopp⟩ := lem_ks_kkt V d hd hcap 4 {a, b, c, e} (by norm_num) hcard
  have hδ' : ((4 : ℕ) : ℝ) ^ 2 / 4 - (∑ u ∈ ({a, b, c, e} : Finset V), ∑ v ∈ ({a, b, c, e} : Finset V), d u v) / 2
      = defect d {a, b, c, e} := by
    unfold defect
    rw [hcard]
  rw [hδ'] at hlow hopp
  have hs := sqrt_le hQ
  have h14 : defect d {a, b, c, e} ≤ 1 / 4 := by linarith
  have ho := hopp rfl h14 a b c e rfl h1 h2 h3 h4 h5 h6
  have hl := hlow h14 a (mem_insert_self a _)
  rw [sum_insert (by simp [h1, h2, h3]), sum_insert (by simp [h4, h5]), sum_pair h6] at hl
  rw [abs_le] at ho
  have hba := hd.2.1 b a
  have hca := hd.2.1 c a
  have hea := dist_le_one hd hcap e a
  have haa := hd.1 a
  push_cast at hl
  refine ⟨by linarith [ho.1, ho.2], by linarith⟩

/-- **No spread**: some pair of `Q_0` is within `1/720`. -/
theorem no_spread (hA : GadgetNoColor) (hB : GadgetLip) {d : V → V → ℝ} (hd : IsPseudometric d)
    (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) (φ : GadgetV → V) (hφ : Function.Injective φ)
    (hsum : ∑ q, defect d ((gadgetClique q).image φ) ≤ 1 / 14400)
    (hsep : ∀ i j : Fin 4, i ≠ j → 1 / 720 < d (φ (q0pt i)) (φ (q0pt j))) : False := by
  have hsum44 : ∑ q, defect d ((gadgetClique q).image φ) ≤ 1 / 44 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 1440 := ⟨_, rfl⟩
  have hLip : ∀ i x y, |max (r - d x (φ (q0pt i))) 0 - max (r - d y (φ (q0pt i))) 0| ≤ d x y := by
    intro i x y
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    have t1 := hd.2.2 x y (φ (q0pt i))
    have t2 := hd.2.2 y x (φ (q0pt i))
    have t3 := hd.2.1 y x
    rw [abs_le]
    constructor <;> linarith
  have hval : ∀ i j, max (r - d (φ (q0pt j)) (φ (q0pt i))) 0 = if j = i then r else 0 := by
    intro i j
    by_cases hji : j = i
    · rw [ite_eq_left hji, hji, hd.1, sub_zero]
      exact max_eq_left (by rw [hr]; norm_num)
    · rw [ite_eq_right hji]
      have := hsep j i hji
      exact max_eq_right (by linarith)
  have hQ0 : ∀ i, ∑ g ∈ gadgetClique (Sum.inr ()), max (r - d (φ g) (φ (q0pt i))) 0 = r := by
    intro i
    rw [gadgetClique_q0, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
      hval, hval, hval, hval]
    fin_cases i <;> simp
  have hpos : ∀ q i, ∃ g ∈ gadgetClique q, d (φ g) (φ (q0pt i)) < r := by
    intro q i
    have h := hB V d hd hP hcap φ hφ hsum44 (fun x => max (r - d x (φ (q0pt i))) 0) (hLip i) q
    rw [hQ0 i, abs_le] at h
    by_contra hc
    have hc' : ∀ g ∈ gadgetClique q, r ≤ d (φ g) (φ (q0pt i)) :=
      fun g hg => not_lt.mp fun h' => hc ⟨g, hg, h'⟩
    have hz : ∑ g ∈ gadgetClique q, max (r - d (φ g) (φ (q0pt i))) 0 = 0 :=
      sum_eq_zero fun g hg => max_eq_right (by linarith [hc' g hg])
    rw [hz] at h
    have := h.1
    rw [hr] at this
    linarith
  classical
  let χ : GadgetV → Fin 4 := fun g =>
    if h : ∃ i, d (φ g) (φ (q0pt i)) < r then Classical.choose h else 0
  refine hA χ fun q x hx y hy hxy => ?_
  let S : Fin 4 → Finset GadgetV := fun i => (gadgetClique q).filter fun g => d (φ g) (φ (q0pt i)) < r
  have hSne : ∀ i, 1 ≤ (S i).card := by
    intro i
    obtain ⟨g, hg, hgi⟩ := hpos q i
    exact card_pos.mpr ⟨g, mem_filter.mpr ⟨hg, hgi⟩⟩
  have hdisj : ∀ i ∈ (univ : Finset (Fin 4)), ∀ j ∈ (univ : Finset (Fin 4)), i ≠ j → Disjoint (S i) (S j) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun g hgi hgj => ?_
    have a1 := (mem_filter.mp hgi).2
    have a2 := (mem_filter.mp hgj).2
    have a3 := hd.2.2 (φ (q0pt i)) (φ g) (φ (q0pt j))
    have a4 := hd.2.1 (φ (q0pt i)) (φ g)
    have a5 := hsep i j hij
    rw [hr] at a1 a2
    linarith
  have hsub : univ.biUnion S ⊆ gadgetClique q := biUnion_subset.mpr fun i _ => filter_subset _ _
  have hcardU := card_biUnion hdisj
  have hle := card_le_card hsub
  rw [hcardU, gadgetClique_card] at hle
  have h4 : ∑ _j : Fin 4, 1 ≤ ∑ j, (S j).card := sum_le_sum fun j _ => hSne j
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h4
  have hone : ∀ i, (S i).card ≤ 1 := by
    intro i
    have h1 := add_sum_erase univ (fun j => (S j).card) (mem_univ i)
    have h2 : ∑ _j ∈ univ.erase i, 1 ≤ ∑ j ∈ univ.erase i, (S j).card := sum_le_sum fun j _ => hSne j
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega
  have hU : univ.biUnion S = gadgetClique q := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [hcardU, gadgetClique_card]
    exact h4
  have hmem : ∀ g ∈ gadgetClique q, g ∈ S (χ g) := by
    intro g hg
    rw [← hU, mem_biUnion] at hg
    obtain ⟨i, -, hi⟩ := hg
    have hex : ∃ i, d (φ g) (φ (q0pt i)) < r := ⟨i, (mem_filter.mp hi).2⟩
    have hχ : χ g = Classical.choose hex := dite_eq_left hex
    rw [hχ]
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, Classical.choose_spec hex⟩
  have hx' := hmem x hx
  have hy' := hmem y hy
  rw [← hxy] at hy'
  exact card_le_one.mp (hone (χ x)) x hx' y hy'

theorem hsep_of {P : Fin 4 → Fin 4 → Prop} (hsym : ∀ i j, P i j → P j i) (h01 : P 0 1) (h02 : P 0 2)
    (h03 : P 0 3) (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) : ∀ i j, i ≠ j → P i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | assumption
    | exact hsym _ _ (by assumption)

/-- **Step 1** (anchor rigidity): a labelling `Q_0 = {z₀, z₀', z₁, z₁'}` with `d(z₀, z₀') ≤ 1/720`,
`d(z₁, z₁') ≤ 13/720`, `d(z₀, z₁) ≥ 1 − 7/720`, and `δ_{Q_0} ≤ 1/14400`. -/
theorem step1 (hA : GadgetNoColor) (hB : GadgetLip) {d : V → V → ℝ} (hd : IsPseudometric d)
    (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) (φ : GadgetV → V) (hφ : Function.Injective φ)
    (hsum : ∑ q, defect d ((gadgetClique q).image φ) ≤ 1 / 14400) :
    ∃ z₀ z₀' z₁ z₁' : V, (z₀ ≠ z₀' ∧ z₀ ≠ z₁ ∧ z₀ ≠ z₁' ∧ z₀' ≠ z₁ ∧ z₀' ≠ z₁' ∧ z₁ ≠ z₁') ∧
      defect d {z₀, z₀', z₁, z₁'} ≤ 1 / 14400 ∧ d z₀ z₀' ≤ 1 / 720 ∧ d z₁ z₁' ≤ 13 / 720 ∧
        1 - 7 / 720 ≤ d z₀ z₁ := by
  have hne : ∀ i j : Fin 4, i ≠ j → φ (q0pt i) ≠ φ (q0pt j) := fun i j h e => h (q0pt_inj (hφ e))
  have hδ0 : defect d {φ (q0pt 0), φ (q0pt 1), φ (q0pt 2), φ (q0pt 3)} ≤ 1 / 14400 := by
    have h1 : defect d ((gadgetClique (Sum.inr ())).image φ) ≤ ∑ q, defect d ((gadgetClique q).image φ) :=
      single_le_sum (f := fun q => defect d ((gadgetClique q).image φ))
        (fun q _ => defect_nonneg (Q := (gadgetClique q).image φ) hd hcap
          ((card_image_of_injective _ hφ).trans (gadgetClique_card q))) (mem_univ _)
    rw [gadgetClique_q0, image_insert, image_insert, image_insert, image_singleton] at h1
    linarith
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have h03 := hne 0 3 (by decide)
  have h12 := hne 1 2 (by decide)
  have h13 := hne 1 3 (by decide)
  have h23 := hne 2 3 (by decide)
  set p0 := φ (q0pt 0)
  set p1 := φ (q0pt 1)
  set p2 := φ (q0pt 2)
  set p3 := φ (q0pt 3)
  have hs := hd.2.1
  by_cases c01 : d p0 p1 ≤ 1 / 720
  · obtain ⟨a1, a2⟩ := label hd hcap ⟨h01, h02, h03, h12, h13, h23⟩ hδ0 c01
    exact ⟨p0, p1, p2, p3, ⟨h01, h02, h03, h12, h13, h23⟩, hδ0, c01, a1, a2⟩
  by_cases c02 : d p0 p2 ≤ 1 / 720
  · have hQ : ({p0, p2, p1, p3} : Finset V) = {p0, p1, p2, p3} := by
      rw [insert_comm p2 p1]
    rw [← hQ] at hδ0
    obtain ⟨a1, a2⟩ := label hd hcap ⟨h02, h01, h03, h12.symm, h23, h13⟩ hδ0 c02
    exact ⟨p0, p2, p1, p3, ⟨h02, h01, h03, h12.symm, h23, h13⟩, hδ0, c02, a1, a2⟩
  by_cases c03 : d p0 p3 ≤ 1 / 720
  · have hQ : ({p0, p3, p1, p2} : Finset V) = {p0, p1, p2, p3} := by
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
    rw [← hQ] at hδ0
    obtain ⟨a1, a2⟩ := label hd hcap ⟨h03, h01, h02, h13.symm, h23.symm, h12⟩ hδ0 c03
    exact ⟨p0, p3, p1, p2, ⟨h03, h01, h02, h13.symm, h23.symm, h12⟩, hδ0, c03, a1, a2⟩
  by_cases c12 : d p1 p2 ≤ 1 / 720
  · have hQ : ({p1, p2, p0, p3} : Finset V) = {p0, p1, p2, p3} := by
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
    rw [← hQ] at hδ0
    obtain ⟨a1, a2⟩ := label hd hcap ⟨h12, h01.symm, h13, h02.symm, h23, h03⟩ hδ0 c12
    exact ⟨p1, p2, p0, p3, ⟨h12, h01.symm, h13, h02.symm, h23, h03⟩, hδ0, c12, a1, a2⟩
  by_cases c13 : d p1 p3 ≤ 1 / 720
  · have hQ : ({p1, p3, p0, p2} : Finset V) = {p0, p1, p2, p3} := by
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
    rw [← hQ] at hδ0
    obtain ⟨a1, a2⟩ := label hd hcap ⟨h13, h01.symm, h12, h03.symm, h23.symm, h02⟩ hδ0 c13
    exact ⟨p1, p3, p0, p2, ⟨h13, h01.symm, h12, h03.symm, h23.symm, h02⟩, hδ0, c13, a1, a2⟩
  by_cases c23 : d p2 p3 ≤ 1 / 720
  · have hQ : ({p2, p3, p0, p1} : Finset V) = {p0, p1, p2, p3} := by
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
    rw [← hQ] at hδ0
    obtain ⟨a1, a2⟩ := label hd hcap ⟨h23, h02.symm, h12.symm, h03.symm, h13.symm, h01⟩ hδ0 c23
    exact ⟨p2, p3, p0, p1, ⟨h23, h02.symm, h12.symm, h03.symm, h13.symm, h01⟩, hδ0, c23, a1, a2⟩
  exfalso
  refine no_spread hA hB hd hP hcap φ hφ hsum (hsep_of ?_ (not_le.mp c01) (not_le.mp c02) (not_le.mp c03)
    (not_le.mp c12) (not_le.mp c13) (not_le.mp c23))
  intro i j h
  show 1 / 720 < d (φ (q0pt j)) (φ (q0pt i))
  rw [hs]
  exact h

end Apx

end PtolCAT0
