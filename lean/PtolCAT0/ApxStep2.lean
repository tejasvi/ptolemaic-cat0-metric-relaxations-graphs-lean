import PtolCAT0.Spec4
import PtolCAT0.Capacity
import PtolCAT0.KKT

/-!
# Theorem 5.5(1), Step 2: the anchor `z₀` splits every nearly tight clique `(2,2)`

Let `d` be a Ptolemaic pseudometric with `Cq(d) ≤ 1` (so `d ≤ 1`), and let `Q₀ = {z₀, z₀', z₁, z₁'}` satisfy
`δ_{Q₀} ≤ 1/14400`, `d(z₀,z₀') ≤ 1/720`, `d(z₁,z₁') ≤ 13/720` and `d(z₀,z₁) ≥ 1 − 7/720`. Lemma 3.2(1) on `Q₀`
gives `∑_{Q₀} d(·, y) ≤ 2 + 1/120`, hence `d(y, z₁) ≤ 1 − t + 1/72` for `t = d(y, z₀)`. Ptolemy on `{y, y', z₀, z₁}`
gives `(1 − 7/720) d(y, y') ≤ t + t' − 2tt' + 2/72`. For a clique `Q = {y₁, …, y₄}` with `δ_Q ≤ 1/25`, summing over
the six pairs yields `(∑ t_i − 2)² + ∑ t_i(1 − t_i) ≤ 221/900 < 1/4`. Three `t_i < 1/2` would force either
`∑ t_i ≤ 3/2` or `∑_{i ≤ 3} t_i(1 − t_i) > 1/4`, and symmetrically for three `t_i ≥ 1/2`; so exactly two `t_i` are
`< 1/2`.
-/

namespace PtolCAT0

open Finset

namespace ApxStep2

theorem card4_ne {α : Type*} [DecidableEq α] {a b c e : α} (h : ({a, b, c, e} : Finset α).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e := by
  have key : ∀ s : Finset α, ({a, b, c, e} : Finset α) ⊆ s → s.card ≤ 3 → False := fun s hs h3 => by
    have := Finset.card_le_card hs
    omega
  refine ⟨fun h1 => key {a, c, e} ?_ Finset.card_le_three, fun h1 => key {a, b, e} ?_ Finset.card_le_three,
    fun h1 => key {a, b, c} ?_ Finset.card_le_three, fun h1 => key {a, b, e} ?_ Finset.card_le_three,
    fun h1 => key {a, b, c} ?_ Finset.card_le_three, fun h1 => key {a, b, c} ?_ Finset.card_le_three⟩ <;>
  · subst h1
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto

theorem sum4 {α : Type*} [DecidableEq α] {a b c e : α} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c)
    (hbe : b ≠ e) (hce : c ≠ e) (f : α → ℝ) :
    ∑ u ∈ ({a, b, c, e} : Finset α), f u = f a + f b + f c + f e := by
  rw [Finset.sum_insert (by simp [hab, hac, hae]), Finset.sum_insert (by simp [hbc, hbe]),
    Finset.sum_insert (by simp [hce]), Finset.sum_singleton]
  ring

/-- Four numbers in `[0, 1]` with `(∑ t − 2)² + ∑ t(1 − t) < 1/4`: exactly two of them are `< 1/2`. -/
theorem two_below {ι : Type*} [DecidableEq ι] (Q : Finset ι) (hQ : Q.card = 4) (t : ι → ℝ)
    (h0 : ∀ v ∈ Q, 0 ≤ t v) (h1 : ∀ v ∈ Q, t v ≤ 1)
    (hF : (∑ v ∈ Q, t v - 2) ^ 2 + ∑ v ∈ Q, t v * (1 - t v) < 1 / 4) :
    (Q.filter fun v => t v < 1 / 2).card = 2 := by
  have hA : (Q.filter fun v => t v < 1 / 2).card ≤ 2 := by
    by_contra hc
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show 3 ≤ (Q.filter fun v => t v < 1 / 2).card by omega)
    have hTQ : T ⊆ Q := hT.trans (Finset.filter_subset _ _)
    have hlt : ∀ v ∈ T, t v < 1 / 2 := fun v hv => (Finset.mem_filter.mp (hT hv)).2
    have hrest : (Q \ T).card = 1 := by rw [Finset.card_sdiff_of_subset hTQ, hQ, hTc]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hrest
    have hxd : x ∈ Q \ T := by
      rw [hx]
      exact Finset.mem_singleton_self x
    have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxd).1
    have hsum := Finset.sum_sdiff hTQ (f := t)
    rw [hx, Finset.sum_singleton] at hsum
    have hsum2 := Finset.sum_sdiff hTQ (f := fun v => t v * (1 - t v))
    rw [hx, Finset.sum_singleton] at hsum2
    have hTt : (1 / 2) * ∑ v ∈ T, t v ≤ ∑ v ∈ T, t v * (1 - t v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v hv => by
        have := mul_nonneg (h0 v (hTQ hv)) (show (0 : ℝ) ≤ 1 / 2 - t v by linarith [hlt v hv])
        linarith
    have hx0 := h0 x hxQ
    have hx1 := h1 x hxQ
    have hxx : 0 ≤ t x * (1 - t x) := mul_nonneg hx0 (by linarith)
    have hTn : 0 ≤ ∑ v ∈ T, t v * (1 - t v) :=
      Finset.sum_nonneg fun v hv => mul_nonneg (h0 v (hTQ hv)) (by linarith [h1 v (hTQ hv)])
    rcases le_or_gt (∑ v ∈ T, t v) (1 / 2) with hc1 | hc1
    · have hS : ∑ v ∈ Q, t v ≤ 3 / 2 := by linarith
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 / 2 - ∑ v ∈ Q, t v by linarith)
        (show (0 : ℝ) ≤ 5 / 2 - ∑ v ∈ Q, t v by linarith)]
    · nlinarith [sq_nonneg (∑ v ∈ Q, t v - 2)]
  have hB : (Q.filter fun v => ¬ t v < 1 / 2).card ≤ 2 := by
    by_contra hc
    obtain ⟨T, hT, hTc⟩ :=
      Finset.exists_subset_card_eq (show 3 ≤ (Q.filter fun v => ¬ t v < 1 / 2).card by omega)
    have hTQ : T ⊆ Q := hT.trans (Finset.filter_subset _ _)
    have hge : ∀ v ∈ T, 1 / 2 ≤ t v := fun v hv => not_lt.mp (Finset.mem_filter.mp (hT hv)).2
    have hrest : (Q \ T).card = 1 := by rw [Finset.card_sdiff_of_subset hTQ, hQ, hTc]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hrest
    have hxd : x ∈ Q \ T := by
      rw [hx]
      exact Finset.mem_singleton_self x
    have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxd).1
    have hsum := Finset.sum_sdiff hTQ (f := t)
    rw [hx, Finset.sum_singleton] at hsum
    have hsum2 := Finset.sum_sdiff hTQ (f := fun v => t v * (1 - t v))
    rw [hx, Finset.sum_singleton] at hsum2
    have e : ∑ v ∈ T, (1 - t v) = 3 - ∑ v ∈ T, t v := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hTc]
      norm_num
    have hTt : (1 / 2) * (3 - ∑ v ∈ T, t v) ≤ ∑ v ∈ T, t v * (1 - t v) := by
      rw [← e, Finset.mul_sum]
      exact Finset.sum_le_sum fun v hv => by
        have := mul_nonneg (show (0 : ℝ) ≤ t v - 1 / 2 by linarith [hge v hv])
          (show (0 : ℝ) ≤ 1 - t v by linarith [h1 v (hTQ hv)])
        linarith
    have hx0 := h0 x hxQ
    have hx1 := h1 x hxQ
    have hxx : 0 ≤ t x * (1 - t x) := mul_nonneg hx0 (by linarith)
    rcases le_or_gt (5 / 2) (∑ v ∈ T, t v) with hc1 | hc1
    · have hS : 5 / 2 ≤ ∑ v ∈ Q, t v := by linarith
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ ∑ v ∈ Q, t v - 5 / 2 by linarith)
        (show (0 : ℝ) ≤ ∑ v ∈ Q, t v - 3 / 2 by linarith)]
    · nlinarith [sq_nonneg (∑ v ∈ Q, t v - 2)]
  have htot := Finset.card_filter_add_card_filter_not (s := Q) (fun v => t v < 1 / 2)
  rw [hQ] at htot
  omega

end ApxStep2

open ApxStep2

/-- For a Ptolemaic pseudometric with `Cq(d) ≤ 1` and an anchor clique `Q₀ = {z₀, z₀', z₁, z₁'}` with
`δ_{Q₀} ≤ 1/14400`, `d(z₀,z₀') ≤ 1/720`, `d(z₁,z₁') ≤ 13/720`, `d(z₀,z₁) ≥ 1 − 7/720`, every `4`-set `Q` with
`δ_Q ≤ 1/25` has exactly two points at distance `< 1/2` from `z₀`. -/
theorem apx_step2_lt {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ} (hd : IsPseudometric d)
    (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) {z₀ z₀' z₁ z₁' : V}
    (hQ₀ : ({z₀, z₀', z₁, z₁'} : Finset V).card = 4) (hδ₀ : defect d {z₀, z₀', z₁, z₁'} ≤ 1 / 14400)
    (h₁ : d z₀ z₀' ≤ 1 / 720) (h₂ : d z₁ z₁' ≤ 13 / 720) (h₃ : 1 - 7 / 720 ≤ d z₀ z₁)
    {Q : Finset V} (hQ : Q.card = 4) (hδ : defect d Q ≤ 1 / 25) :
    (Q.filter fun v => d v z₀ < 1 / 2).card = 2 := by
  have hle1 : ∀ u v, d u v ≤ 1 := fun u v => (Cap.le_capacity hd u v).trans hcap
  have hnn : ∀ u v, 0 ≤ d u v := fun u v => Cap.nonneg_of_pseudometric hd u v
  have hsymm : ∀ u v, d u v = d v u := hd.2.1
  obtain ⟨n01, n02, n03, n12, n13, n23⟩ := card4_ne hQ₀
  obtain ⟨-, hup, -, -⟩ := lem_ks_kkt V d hd hcap 4 {z₀, z₀', z₁, z₁'} (by norm_num) hQ₀
  have hδ₀' : ((4 : ℕ) : ℝ) ^ 2 / 4 - (∑ u ∈ ({z₀, z₀', z₁, z₁'} : Finset V),
      ∑ v ∈ ({z₀, z₀', z₁, z₁'} : Finset V), d u v) / 2 ≤ 1 / 14400 := by
    rw [defect, hQ₀] at hδ₀
    exact hδ₀
  have hs : Real.sqrt (((4 : ℕ) : ℝ) ^ 2 / 4 - (∑ u ∈ ({z₀, z₀', z₁, z₁'} : Finset V),
      ∑ v ∈ ({z₀, z₀', z₁, z₁'} : Finset V), d u v) / 2) ≤ 1 / 120 := by
    calc _ ≤ Real.sqrt (1 / 14400) := Real.sqrt_le_sqrt hδ₀'
      _ = 1 / 120 := by
        rw [show (1 : ℝ) / 14400 = (1 / 120) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have c4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have hz1 : ∀ y, d y z₁ ≤ 1 - d y z₀ + 1 / 72 := by
    intro y
    have h := hup y
    rw [sum4 n01 n02 n03 n12 n13 n23 (fun u => d u y)] at h
    have e1 := hd.2.2 y z₀' z₀
    have e2 := hd.2.2 y z₁' z₁
    have s1 := hsymm z₀ y
    have s2 := hsymm z₀' y
    have s3 := hsymm z₁ y
    have s4 := hsymm z₁' y
    have s5 := hsymm z₀' z₀
    have s6 := hsymm z₁' z₁
    linarith
  have hpair : ∀ y y', (1 - 7 / 720) * d y y' ≤ d y z₀ + d y' z₀ - 2 * d y z₀ * d y' z₀ + 2 / 72 := by
    intro y y'
    have hpt := hP y y' z₀ z₁
    have m1 : (1 - 7 / 720) * d y y' ≤ d z₀ z₁ * d y y' := mul_le_mul_of_nonneg_right h₃ (hnn y y')
    have m2 : d y z₀ * d y' z₁ ≤ d y z₀ * (1 - d y' z₀ + 1 / 72) :=
      mul_le_mul_of_nonneg_left (hz1 y') (hnn y z₀)
    have m3 : d y z₁ * d y' z₀ ≤ (1 - d y z₀ + 1 / 72) * d y' z₀ :=
      mul_le_mul_of_nonneg_right (hz1 y) (hnn y' z₀)
    have t1 := hle1 y z₀
    have t2 := hle1 y' z₀
    linarith
  obtain ⟨y₁, T₃, hy₁, rfl, hT₃⟩ := Finset.card_eq_succ.mp hQ
  obtain ⟨y₂, y₃, y₄, m23, m24, m34, rfl⟩ := Finset.card_eq_three.mp hT₃
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy₁
  obtain ⟨m12, m13, m14⟩ := hy₁
  obtain ⟨hδnn, -, -, -⟩ := lem_ks_kkt V d hd hcap 4 {y₁, y₂, y₃, y₄} (by norm_num) hQ
  rw [defect, hQ] at hδ
  simp only [sum4 m12 m13 m14 m23 m24 m34] at hδ hδnn
  rw [c4] at hδ hδnn
  have hF : (d y₁ z₀ + d y₂ z₀ + d y₃ z₀ + d y₄ z₀ - 2) ^ 2 + (d y₁ z₀ * (1 - d y₁ z₀) +
      d y₂ z₀ * (1 - d y₂ z₀) + d y₃ z₀ * (1 - d y₃ z₀) + d y₄ z₀ * (1 - d y₄ z₀)) ≤ 221 / 900 := by
    have p12 := hpair y₁ y₂
    have p13 := hpair y₁ y₃
    have p14 := hpair y₁ y₄
    have p23 := hpair y₂ y₃
    have p24 := hpair y₂ y₄
    have p34 := hpair y₃ y₄
    have g1 := hd.1 y₁
    have g2 := hd.1 y₂
    have g3 := hd.1 y₃
    have g4 := hd.1 y₄
    have s12 := hsymm y₂ y₁
    have s13 := hsymm y₃ y₁
    have s14 := hsymm y₄ y₁
    have s23 := hsymm y₃ y₂
    have s24 := hsymm y₄ y₂
    have s34 := hsymm y₄ y₃
    linarith
  refine two_below _ hQ (fun v => d v z₀) (fun v _ => hnn v z₀) (fun v _ => hle1 v z₀) ?_
  simp only [sum4 m12 m13 m14 m23 m24 m34]
  linarith

/-- **Theorem 5.5(1), Step 2.** For a Ptolemaic pseudometric with `Cq(d) ≤ 1` and four distinct points
`z₀, z₀', z₁, z₁'` with `δ_{Q₀} ≤ 1/14400`, `d(z₀,z₀') ≤ 1/720`, `d(z₁,z₁') ≤ 13/720`, `d(z₀,z₁) ≥ 1 − 7/720`, every
`4`-set `Q` with `δ_Q ≤ 1/25` has exactly two points at distance `≥ 1/2` from `z₀` (so `v ↦ [d(v, z₀) ≥ 1/2]` splits
`Q` into `(2,2)`). -/
theorem apx_step2 {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ} (hd : IsPseudometric d)
    (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) {z₀ z₀' z₁ z₁' : V}
    (hne : z₀ ≠ z₀' ∧ z₀ ≠ z₁ ∧ z₀ ≠ z₁' ∧ z₀' ≠ z₁ ∧ z₀' ≠ z₁' ∧ z₁ ≠ z₁')
    (hQ0 : defect d {z₀, z₀', z₁, z₁'} ≤ 1 / 14400) (h1 : d z₀ z₀' ≤ 1 / 720) (h2 : d z₁ z₁' ≤ 13 / 720)
    (h3 : 1 - 7 / 720 ≤ d z₀ z₁) {Q : Finset V} (hQ : Q.card = 4) (hδ : defect d Q ≤ 1 / 25) :
    (Q.filter fun v => (1 : ℝ) / 2 ≤ d v z₀).card = 2 := by
  obtain ⟨n01, n02, n03, n12, n13, n23⟩ := hne
  have hQ₀ : ({z₀, z₀', z₁, z₁'} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [n01, n02, n03]),
      Finset.card_insert_of_notMem (by simp [n12, n13]), Finset.card_pair n23]
  have hlt := apx_step2_lt hd hP hcap hQ₀ hQ0 h1 h2 h3 hQ hδ
  have htot := Finset.card_filter_add_card_filter_not (s := Q) (fun v => d v z₀ < 1 / 2)
  have hc : (Q.filter fun v => (1 : ℝ) / 2 ≤ d v z₀) = Q.filter fun v => ¬ d v z₀ < 1 / 2 :=
    Finset.filter_congr fun v _ => not_lt.symm
  rw [hc]
  omega

end PtolCAT0
