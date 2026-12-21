import PtolCAT0.J73A

/-!
# Theorem 6.11, the `J(7,3)` bound from a transport estimate between pair-cliques

Let `d` be a pseudometric on `V(J(7,3))` with `Cq(d) ≤ 1` such that, for every `a` and `b, b' ≠ a`, and every
`1`-Lipschitz `f`, `|∑_{K_{ab}} f − ∑_{K_{ab'}} f| ≤ C₁ √D_a + C₂ D_a` (`C₁ ≤ 22.18`, `C₂ ≤ 8.23`; Lemma 6.10 on
the star `S_a ≅ Λ(K_6)`). If no map `V(J(7,3)) → {1,2,3}` gives every pair-clique the profile `(2,2,1)`, then
`∑_{E(J(7,3))} d ≤ 525/4 − 1/45000` (`gap_of_transport`).

Proof. Suppose `Δ = 525/4 − ∑_E d < 1/45000`. Take `x₀` minimising `D_{x₀}` and `b₀` minimising `δ_{x₀ b₀}`; then
`δ₀ ≤ D_{x₀}/6 ≤ Δ/21 < 1/945000`, so `√δ₀ < 1/970`. With `τ = (1/2 − √δ₀)/2` and `r = τ/2 > 121/970`, the clique
`K_0 = K_{x₀ b₀}` splits into blocks `{a₁, a₂}`, `{b₁, b₂}`, `{c}` at mutual distance `≥ τ`. The bump functions
`f_G(w) = max_{z ∈ G} max(0, r − d(w, z))` are `1`-Lipschitz with `∑_{K_0} f_G = |G| r`. Every pair-clique `K_S` is
reached from `K_0` by at most two moves inside stars (through `K_{x₀ m}`, `m ∈ S` with the smaller `D_m`); as
`5 D_{x₀} + 2 D_m ≤ 2Δ`, Cauchy–Schwarz gives `√D_{x₀} + √D_m ≤ √(7Δ/5)` and the total error is `< r`. Hence
`∑_{K_S} f_G > (|G| − 1) r`, so the disjoint open balls `B(G, r)` meet `K_S` in exactly `2, 2, 1` vertices, and
colouring by the balls gives the forbidden profile.
-/

namespace PtolCAT0
namespace J73

open Finset KJnKComb

variable {d : V3 → V3 → ℝ}

/-! ### Bumps and balls around a block -/

/-- `w ↦ max_{z ∈ {z₁, z₂}} max(0, r − d(w, z))`. -/
noncomputable def bump2 (d : V3 → V3 → ℝ) (r : ℝ) (z₁ z₂ w : V3) : ℝ :=
  max (max 0 (r - d w z₁)) (max 0 (r - d w z₂))

/-- The open ball `B({z₁, z₂}, r)`. -/
def ball2 (d : V3 → V3 → ℝ) (r : ℝ) (z₁ z₂ w : V3) : Prop := d w z₁ < r ∨ d w z₂ < r

noncomputable instance (r : ℝ) (z₁ z₂ : V3) : DecidablePred (ball2 d r z₁ z₂) := fun w =>
  inferInstanceAs (Decidable (d w z₁ < r ∨ d w z₂ < r))

theorem bump_lip (hd : IsPseudometric d) (r : ℝ) (z x y : V3) :
    |max 0 (r - d x z) - max 0 (r - d y z)| ≤ d x y := by
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h1 := hd.2.2 x y z
  have h2 := hd.2.2 y x z
  rw [hd.2.1 y x] at h2
  rw [abs_le]
  constructor <;> linarith

theorem bump2_lip (hd : IsPseudometric d) (r : ℝ) (z₁ z₂ x y : V3) :
    |bump2 d r z₁ z₂ x - bump2 d r z₁ z₂ y| ≤ d x y :=
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le (bump_lip hd r z₁ x y) (bump_lip hd r z₂ x y))

theorem bump2_nonneg (r : ℝ) (z₁ z₂ w : V3) : 0 ≤ bump2 d r z₁ z₂ w :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem bump2_le (hd : IsPseudometric d) {r : ℝ} (hr : 0 ≤ r) (z₁ z₂ w : V3) : bump2 d r z₁ z₂ w ≤ r :=
  max_le (max_le hr (by linarith [CapQ.pseudometric_nonneg hd w z₁]))
    (max_le hr (by linarith [CapQ.pseudometric_nonneg hd w z₂]))

theorem ball2_of_pos {r : ℝ} {z₁ z₂ w : V3} (h : 0 < bump2 d r z₁ z₂ w) : ball2 d r z₁ z₂ w := by
  by_contra hc
  simp only [ball2, not_or, not_lt] at hc
  have : bump2 d r z₁ z₂ w = 0 := by
    unfold bump2
    rw [max_eq_left (by linarith [hc.1] : r - d w z₁ ≤ 0), max_eq_left (by linarith [hc.2] : r - d w z₂ ≤ 0),
      max_self]
  linarith

theorem bump2_left (hd : IsPseudometric d) {r : ℝ} (hr : 0 ≤ r) (z₁ z₂ : V3) : bump2 d r z₁ z₂ z₁ = r := by
  unfold bump2
  rw [hd.1 z₁, sub_zero, max_eq_right hr]
  exact max_eq_left (max_le hr (by linarith [CapQ.pseudometric_nonneg hd z₁ z₂]))

theorem bump2_right (hd : IsPseudometric d) {r : ℝ} (hr : 0 ≤ r) (z₁ z₂ : V3) : bump2 d r z₁ z₂ z₂ = r := by
  unfold bump2
  rw [hd.1 z₂, sub_zero, max_eq_right hr]
  exact max_eq_right (max_le hr (by linarith [CapQ.pseudometric_nonneg hd z₂ z₁]))

theorem bump2_far {r : ℝ} {z₁ z₂ w : V3} (h₁ : r ≤ d w z₁) (h₂ : r ≤ d w z₂) : bump2 d r z₁ z₂ w = 0 := by
  unfold bump2
  rw [max_eq_left (by linarith : r - d w z₁ ≤ 0), max_eq_left (by linarith : r - d w z₂ ≤ 0), max_self]

theorem sum_bump2_le (hd : IsPseudometric d) {r : ℝ} (hr : 0 ≤ r) (z₁ z₂ : V3) (K : Finset V3) :
    ∑ w ∈ K, bump2 d r z₁ z₂ w ≤ r * (K.filter (ball2 d r z₁ z₂)).card := by
  rw [← sum_filter_add_sum_filter_not K (ball2 d r z₁ z₂)]
  have h2 : ∑ w ∈ K.filter (fun w => ¬ ball2 d r z₁ z₂ w), bump2 d r z₁ z₂ w = 0 :=
    sum_eq_zero fun w hw => le_antisymm
      (not_lt.mp fun h => (mem_filter.mp hw).2 (ball2_of_pos h)) (bump2_nonneg r z₁ z₂ w)
  rw [h2, add_zero]
  calc ∑ w ∈ K.filter (ball2 d r z₁ z₂), bump2 d r z₁ z₂ w ≤ ∑ _w ∈ K.filter (ball2 d r z₁ z₂), r :=
        sum_le_sum fun w _ => bump2_le hd hr z₁ z₂ w
    _ = r * (K.filter (ball2 d r z₁ z₂)).card := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem ball2_disj (hd : IsPseudometric d) {r : ℝ} {z₁ z₂ z₃ z₄ : V3} (h13 : 2 * r ≤ d z₁ z₃)
    (h14 : 2 * r ≤ d z₁ z₄) (h23 : 2 * r ≤ d z₂ z₃) (h24 : 2 * r ≤ d z₂ z₄) (w : V3) :
    ball2 d r z₁ z₂ w → ¬ ball2 d r z₃ z₄ w := by
  rintro (h1 | h1) (h2 | h2)
  · linarith [hd.2.2 z₁ w z₃, hd.2.1 z₁ w]
  · linarith [hd.2.2 z₁ w z₄, hd.2.1 z₁ w]
  · linarith [hd.2.2 z₂ w z₃, hd.2.1 z₂ w]
  · linarith [hd.2.2 z₂ w z₄, hd.2.1 z₂ w]

/-! ### Counting -/

theorem sum5 {α : Type*} [DecidableEq α] (f : α → ℝ) {a₁ a₂ b₁ b₂ c : α} (h12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
    (h1b1 : a₁ ≠ b₁) (h1b2 : a₁ ≠ b₂) (h2b1 : a₂ ≠ b₁) (h2b2 : a₂ ≠ b₂) (h1c : a₁ ≠ c) (h2c : a₂ ≠ c)
    (hb1c : b₁ ≠ c) (hb2c : b₂ ≠ c) :
    ∑ w ∈ ({a₁, a₂, b₁, b₂, c} : Finset α), f w = f a₁ + f a₂ + f b₁ + f b₂ + f c := by
  rw [sum_insert (by simp [h12, h1b1, h1b2, h1c]), sum_insert (by simp [h2b1, h2b2, h2c]),
    sum_insert (by simp [hb12, hb1c]), sum_insert (by simp [hb2c]), sum_singleton]
  ring

theorem three_counts {α : Type*} [DecidableEq α] {K : Finset α} (hK : K.card = 5) (A B C : α → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (hAB : ∀ w, A w → ¬ B w) (hAC : ∀ w, A w → ¬ C w) (hBC : ∀ w, B w → ¬ C w)
    (hA : 2 ≤ (K.filter A).card) (hB : 2 ≤ (K.filter B).card) (hC : 1 ≤ (K.filter C).card) :
    (K.filter A).card = 2 ∧ (K.filter fun w => ¬ A w ∧ B w).card = 2 ∧
      (K.filter fun w => ¬ A w ∧ ¬ B w).card = 1 := by
  have d1 : Disjoint (K.filter A) (K.filter B) := disjoint_filter.mpr fun w _ h => hAB w h
  have d2 : Disjoint (K.filter A ∪ K.filter B) (K.filter C) :=
    disjoint_union_left.mpr ⟨disjoint_filter.mpr fun w _ h => hAC w h, disjoint_filter.mpr fun w _ h => hBC w h⟩
  have hu := card_union_of_disjoint d2
  rw [card_union_of_disjoint d1] at hu
  have hle : (K.filter A ∪ K.filter B ∪ K.filter C).card ≤ 5 := by
    rw [← hK]
    exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
  have hA2 : (K.filter A).card = 2 := by omega
  have hB2 : (K.filter B).card = 2 := by omega
  have e1 : (K.filter fun w => ¬ A w ∧ B w) = K.filter B :=
    filter_congr fun w _ => ⟨fun h => h.2, fun h => ⟨fun h' => hAB w h' h, h⟩⟩
  have e2 := card_filter_add_card_filter_not (s := K) A
  have e3 := card_filter_add_card_filter_not (s := K.filter fun w => ¬ A w) B
  rw [filter_filter, filter_filter] at e3
  rw [e1] at e3
  refine ⟨hA2, by rw [e1, hB2], ?_⟩
  omega

/-- The colouring `0` on `A`, `1` on `B ∖ A`, `2` elsewhere. -/
def colourOf (A B : V3 → Prop) [DecidablePred A] [DecidablePred B] (T : V3) : Fin 3 :=
  if A T then 0 else if B T then 1 else 2

theorem profile_of_counts (A B : V3 → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ S : Finset (Fin 7), S.card = 2 → ((down 3 S : Finset V3).filter A).card = 2 ∧
      ((down 3 S : Finset V3).filter fun w => ¬ A w ∧ B w).card = 2 ∧
      ((down 3 S : Finset V3).filter fun w => ¬ A w ∧ ¬ B w).card = 1) :
    JohnsonProfile 7 3 (colourOf A B) ![2, 2, 1] := by
  intro S hS col
  obtain ⟨h0, h1, h2⟩ := h S hS
  unfold down at h0 h1 h2
  rw [filter_filter] at h0 h1 h2
  have hcol : col = 0 ∨ col = 1 ∨ col = 2 := by fin_cases col <;> simp
  rcases hcol with rfl | rfl | rfl
  · show _ = 2
    refine Eq.trans (congrArg Finset.card (filter_congr fun T _ => ?_)) h0
    unfold colourOf
    split_ifs <;> simp_all
  · show _ = 2
    refine Eq.trans (congrArg Finset.card (filter_congr fun T _ => ?_)) h1
    unfold colourOf
    split_ifs <;> simp_all
  · show _ = 1
    refine Eq.trans (congrArg Finset.card (filter_congr fun T _ => ?_)) h2
    unfold colourOf
    split_ifs <;> simp_all

/-! ### Numerics -/

theorem five_two {D : Fin 7 → ℝ} {x m o : Fin 7} (hxm : x ≠ m) (hxo : x ≠ o) (hmo : m ≠ o)
    (hmin : ∀ a, D x ≤ D a) (hle : D m ≤ D o) : 5 * D x + 2 * D m ≤ ∑ a, D a := by
  have hsub : ({x, m, o} : Finset (Fin 7)) ⊆ univ := subset_univ _
  have h : ∑ a ∈ univ \ {x, m, o}, D a + ∑ a ∈ ({x, m, o} : Finset (Fin 7)), D a = ∑ a, D a := sum_sdiff hsub
  have hc : (univ \ {x, m, o}).card = 4 := by
    rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_fin, card_eq_three.mpr ⟨x, m, o, hxm, hxo, hmo, rfl⟩]
  have hrest : 4 * D x ≤ ∑ a ∈ univ \ {x, m, o}, D a := by
    have := card_nsmul_le_sum (univ \ {x, m, o}) D (D x) (fun a _ => hmin a)
    rw [hc, nsmul_eq_mul] at this
    exact_mod_cast this
  have h3 : ∑ a ∈ ({x, m, o} : Finset (Fin 7)), D a = D x + D m + D o := by
    rw [sum_insert (by simp [hxm, hxo]), sum_insert (by simp [hmo]), sum_singleton]
    ring
  linarith

theorem numeric {C₁ C₂ Δ p q r : ℝ} (hC₁ : C₁ ≤ 2218 / 100) (hC₂ : C₂ ≤ 823 / 100) (hΔ : Δ < 1 / 45000)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 5 * p + 2 * q ≤ 2 * Δ) (hr : 121 / 970 < r) :
    C₁ * Real.sqrt p + C₂ * p + (C₁ * Real.sqrt q + C₂ * q) < r := by
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have ht0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have ht2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have hst : (Real.sqrt p + Real.sqrt q) ^ 2 ≤ 7 / 225000 := by
    nlinarith [sq_nonneg (5 * Real.sqrt p - 2 * Real.sqrt q)]
  have hst' : Real.sqrt p + Real.sqrt q ≤ 55778 / 10000000 := by nlinarith
  have hpq' : p + q ≤ 1 / 45000 := by linarith
  have e1 : C₁ * (Real.sqrt p + Real.sqrt q) ≤ 2218 / 100 * (55778 / 10000000) :=
    mul_le_mul hC₁ hst' (add_nonneg hs0 ht0) (by norm_num)
  have e2 : C₂ * (p + q) ≤ 823 / 100 * (1 / 45000) := mul_le_mul hC₂ hpq' (by linarith) (by norm_num)
  have e3 : (2218 / 100 * (55778 / 10000000) + 823 / 100 * (1 / 45000) : ℝ) < 121 / 970 := by norm_num
  nlinarith

end J73

end PtolCAT0
