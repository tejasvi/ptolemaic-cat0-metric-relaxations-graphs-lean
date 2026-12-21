import PtolCAT0.J73B

/-!
# Theorem 6.11, the `J(7,3)` bound from a transport estimate (the assembly)

`gap_of_transport`: for a pseudometric `d` on `V(J(7,3))` with `Cq(d) ≤ 1`, if
`|∑_{K_{ab}} f − ∑_{K_{ab'}} f| ≤ C₁ √D_a + C₂ D_a` for all `a`, `b ≠ b'` in `[7] ∖ {a}` and all `1`-Lipschitz `f`
(`C₁ ≤ 22.18`, `C₂ ≤ 8.23`), and no map `V(J(7,3)) → {1,2,3}` gives every pair-clique the profile `(2,2,1)`, then
`∑_{E(J(7,3))} d ≤ 525/4 − 1/45000`. The argument is the one described in `PtolCAT0.J73B`.
-/

namespace PtolCAT0
namespace J73

open Finset KJnKComb

variable {d : V3 → V3 → ℝ}

/-- **The `J(7,3)` bound from the star transport estimate.** -/
theorem gap_of_transport (hd : IsPseudometric d) (hcap : capacity d ≤ 1)
    (hsts : ∀ π : V3 → Fin 3, ¬ JohnsonProfile 7 3 π ![2, 2, 1]) {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : C₁ ≤ 2218 / 100) (hC₂0 : 0 ≤ C₂) (hC₂ : C₂ ≤ 823 / 100)
    (htr : ∀ a b b' : Fin 7, b ≠ a → b' ≠ a → b ≠ b' → ∀ f : V3 → ℝ, (∀ x y, |f x - f y| ≤ d x y) →
      |∑ T ∈ down 3 {a, b}, f T - ∑ T ∈ down 3 {a, b'}, f T| ≤ C₁ * Real.sqrt (Dst d a) + C₂ * Dst d a) :
    edgeSum (johnson 7 3) d ≤ 525 / 4 - 1 / 45000 := by
  by_contra hlt
  push Not at hlt
  set Δ := 525 / 4 - edgeSum (johnson 7 3) d with hΔdef
  have hΔ : Δ < 1 / 45000 := by linarith
  have hD0 := Dst_nonneg hd hcap
  have hsum : ∑ a, Dst d a = 2 * Δ := sum_Dst hd.1
  have tr1 : ∀ a b b' : Fin 7, b ≠ a → b' ≠ a → ∀ f : V3 → ℝ, (∀ x y, |f x - f y| ≤ d x y) →
      |∑ T ∈ down 3 {a, b}, f T - ∑ T ∈ down 3 {a, b'}, f T| ≤ C₁ * Real.sqrt (Dst d a) + C₂ * Dst d a := by
    intro a b b' hb hb' f hf
    by_cases hbb : b = b'
    · subst hbb
      rw [sub_self, abs_zero]
      exact add_nonneg (mul_nonneg hC₁0 (Real.sqrt_nonneg _)) (mul_nonneg hC₂0 (hD0 a))
    · exact htr a b b' hb hb' hbb f hf
  -- the minimal star and the minimal pair-clique in it
  obtain ⟨x₀, -, hx₀⟩ := exists_min_image univ (Dst d) univ_nonempty
  have hx₀' : ∀ a, Dst d x₀ ≤ Dst d a := fun a => hx₀ a (mem_univ a)
  obtain ⟨j₀, -, hj₀⟩ := exists_min_image univ (fun j : Fin 6 => dl d {x₀, x₀.succAbove j}) univ_nonempty
  have hb₀ : x₀.succAbove j₀ ≠ x₀ := Fin.succAbove_ne x₀ j₀
  set b₀ := x₀.succAbove j₀
  have hj₀' : ∀ j, dl d {x₀, b₀} ≤ dl d {x₀, x₀.succAbove j} := fun j => hj₀ j (mem_univ j)
  have h6 : 6 * dl d {x₀, b₀} ≤ Dst d x₀ := by
    have h := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 6))) => hj₀' j
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact h
  have h7 : 7 * Dst d x₀ ≤ 2 * Δ := by
    have h := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin 7))) => hx₀' a
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    linarith
  set δ₀ := dl d {x₀, b₀}
  have hδ₀0 : 0 ≤ δ₀ := dl_nonneg hd hcap hb₀.symm
  have hδ₀ : δ₀ < 1 / 945000 := by linarith [hD0 x₀]
  have hσ0 : 0 ≤ Real.sqrt δ₀ := Real.sqrt_nonneg _
  have hσsq : Real.sqrt δ₀ ^ 2 = δ₀ := Real.sq_sqrt hδ₀0
  have hσ : Real.sqrt δ₀ < 1 / 970 := by nlinarith
  set τ := (1 / 2 - Real.sqrt δ₀) / 2 with hτdef
  set r := τ / 2 with hrdef
  have hr : 121 / 970 < r := by linarith
  have hr0 : 0 < r := by linarith
  -- the blocks of `K_0`
  set Q : Finset V3 := down 3 {x₀, b₀}
  have hQ : Q.card = 5 := card_down2 hb₀.symm
  have hδQ : 25 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2 = δ₀ := rfl
  have hm : ∀ p ∈ Q, ∀ q ∈ Q, ∀ s ∈ Q, p ≠ q → p ≠ s → q ≠ s → d p q < τ → d p s < τ → False := by
    intro p hp q hq s hs hpq hps hqs h1 h2
    refine no_two_close hd hcap hQ (by rw [hδQ]; linarith) hp hq hs hpq hps hqs ?_ ?_
    · rw [hδQ]
      exact h1
    · rw [hδQ]
      exact h2
  obtain ⟨a₁, a₂, b₁, b₂, c, hQeq, h12, hb12, ha1b1, ha1b2, ha2b1, ha2b2, ha1c, ha2c, hb1c, hb2c,
    n11, n12, n21, n22, n1c, n2c, nb1c, nb2c⟩ :=
    blocks (fun x y => d x y < τ) (fun x y h => show d y x < τ by rw [hd.2.1 y x]; exact h) hQ hm
  simp only [not_lt] at n11 n12 n21 n22 n1c n2c nb1c nb2c
  have m11 : τ ≤ d b₁ a₁ := by rw [hd.2.1 b₁ a₁]; exact n11
  have m12 : τ ≤ d b₂ a₁ := by rw [hd.2.1 b₂ a₁]; exact n12
  have m21 : τ ≤ d b₁ a₂ := by rw [hd.2.1 b₁ a₂]; exact n21
  have m22 : τ ≤ d b₂ a₂ := by rw [hd.2.1 b₂ a₂]; exact n22
  have m1c : τ ≤ d c a₁ := by rw [hd.2.1 c a₁]; exact n1c
  have m2c : τ ≤ d c a₂ := by rw [hd.2.1 c a₂]; exact n2c
  have mb1c : τ ≤ d c b₁ := by rw [hd.2.1 c b₁]; exact nb1c
  have mb2c : τ ≤ d c b₂ := by rw [hd.2.1 c b₂]; exact nb2c
  have far : ∀ {z₁ z₂ w : V3}, τ ≤ d w z₁ → τ ≤ d w z₂ → bump2 d r z₁ z₂ w = 0 :=
    fun h₁ h₂ => bump2_far (by linarith) (by linarith)
  -- the sums of the bumps over `K_0`
  have hsumA : ∑ w ∈ Q, bump2 d r a₁ a₂ w = 2 * r := by
    rw [hQeq, sum5 _ h12 hb12 ha1b1 ha1b2 ha2b1 ha2b2 ha1c ha2c hb1c hb2c, bump2_left hd hr0.le,
      bump2_right hd hr0.le, far m11 m21, far m12 m22, far m1c m2c]
    ring
  have hsumB : ∑ w ∈ Q, bump2 d r b₁ b₂ w = 2 * r := by
    rw [hQeq, sum5 _ h12 hb12 ha1b1 ha1b2 ha2b1 ha2b2 ha1c ha2c hb1c hb2c, bump2_left hd hr0.le,
      bump2_right hd hr0.le, far n11 n12, far n21 n22, far mb1c mb2c]
    ring
  have hsumC : ∑ w ∈ Q, bump2 d r c c w = r := by
    rw [hQeq, sum5 _ h12 hb12 ha1b1 ha1b2 ha2b1 ha2b2 ha1c ha2c hb1c hb2c, bump2_left hd hr0.le,
      far n1c n1c, far n2c n2c, far nb1c nb1c, far nb2c nb2c]
    ring
  -- transport from `K_0` to every pair-clique
  have htrans : ∀ f : V3 → ℝ, (∀ x y, |f x - f y| ≤ d x y) → ∀ S : Finset (Fin 7), S.card = 2 →
      |∑ T ∈ down 3 S, f T - ∑ T ∈ Q, f T| < r := by
    intro f hf S hS
    have key0 : ∀ v : Fin 7, v ≠ x₀ → |∑ T ∈ down 3 {x₀, v}, f T - ∑ T ∈ Q, f T| < r := by
      intro v hv
      have h2 : |∑ T ∈ down 3 {x₀, v}, f T - ∑ T ∈ Q, f T| ≤ C₁ * Real.sqrt (Dst d x₀) + C₂ * Dst d x₀ :=
        tr1 x₀ v b₀ hv hb₀ f hf
      have h5 : 5 * Dst d x₀ + 2 * 0 ≤ 2 * Δ := by linarith [hD0 x₀]
      have hn := numeric hC₁ hC₂ hΔ (hD0 x₀) le_rfl h5 hr
      simp only [Real.sqrt_zero, mul_zero, add_zero] at hn
      linarith
    have key : ∀ m o : Fin 7, m ≠ o → x₀ ≠ m → x₀ ≠ o → Dst d m ≤ Dst d o →
        |∑ T ∈ down 3 {m, o}, f T - ∑ T ∈ Q, f T| < r := by
      intro m o hmo hxm hxo hle
      have h1 := tr1 m o x₀ (Ne.symm hmo) hxm f hf
      have h2 : |∑ T ∈ down 3 {x₀, m}, f T - ∑ T ∈ Q, f T| ≤ C₁ * Real.sqrt (Dst d x₀) + C₂ * Dst d x₀ :=
        tr1 x₀ m b₀ (Ne.symm hxm) hb₀ f hf
      rw [pair_comm m x₀] at h1
      have h52 := five_two hxm hxo hmo hx₀' hle
      rw [hsum] at h52
      have hn := numeric hC₁ hC₂ hΔ (hD0 x₀) (hD0 m) h52 hr
      calc |∑ T ∈ down 3 {m, o}, f T - ∑ T ∈ Q, f T|
          ≤ |∑ T ∈ down 3 {m, o}, f T - ∑ T ∈ down 3 {x₀, m}, f T| +
              |∑ T ∈ down 3 {x₀, m}, f T - ∑ T ∈ Q, f T| := abs_sub_le _ _ _
        _ < r := by linarith
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hS
    by_cases hu : u = x₀
    · rw [hu]
      exact key0 v (fun h => huv (hu.trans h.symm))
    by_cases hv : v = x₀
    · rw [hv, pair_comm u x₀]
      exact key0 u hu
    rcases le_total (Dst d u) (Dst d v) with hle | hle
    · exact key u v huv (Ne.symm hu) (Ne.symm hv) hle
    · rw [pair_comm u v]
      exact key v u (Ne.symm huv) (Ne.symm hv) (Ne.symm hu) hle
  -- every pair-clique meets the balls in `2, 2, 1` vertices
  have hAB : ∀ w, ball2 d r a₁ a₂ w → ¬ ball2 d r b₁ b₂ w :=
    ball2_disj hd (by linarith) (by linarith) (by linarith) (by linarith)
  have hAC : ∀ w, ball2 d r a₁ a₂ w → ¬ ball2 d r c c w :=
    ball2_disj hd (by linarith) (by linarith) (by linarith) (by linarith)
  have hBC : ∀ w, ball2 d r b₁ b₂ w → ¬ ball2 d r c c w :=
    ball2_disj hd (by linarith) (by linarith) (by linarith) (by linarith)
  have hcount : ∀ S : Finset (Fin 7), S.card = 2 →
      ((down 3 S : Finset V3).filter (ball2 d r a₁ a₂)).card = 2 ∧
      ((down 3 S : Finset V3).filter fun w => ¬ ball2 d r a₁ a₂ w ∧ ball2 d r b₁ b₂ w).card = 2 ∧
      ((down 3 S : Finset V3).filter fun w => ¬ ball2 d r a₁ a₂ w ∧ ¬ ball2 d r b₁ b₂ w).card = 1 := by
    intro S hS
    have hK : (down 3 S : Finset V3).card = 5 := card_down (by norm_num) (by norm_num) hS
    have tA := abs_lt.mp (htrans _ (bump2_lip hd r a₁ a₂) S hS)
    have tB := abs_lt.mp (htrans _ (bump2_lip hd r b₁ b₂) S hS)
    have tC := abs_lt.mp (htrans _ (bump2_lip hd r c c) S hS)
    rw [hsumA] at tA
    rw [hsumB] at tB
    rw [hsumC] at tC
    have gA := sum_bump2_le hd hr0.le a₁ a₂ (down 3 S)
    have gB := sum_bump2_le hd hr0.le b₁ b₂ (down 3 S)
    have gC := sum_bump2_le hd hr0.le c c (down 3 S)
    have cA : 1 < ((down 3 S : Finset V3).filter (ball2 d r a₁ a₂)).card := by
      have : (1 : ℝ) < ((down 3 S : Finset V3).filter (ball2 d r a₁ a₂)).card :=
        lt_of_mul_lt_mul_left (by linarith) hr0.le
      exact_mod_cast this
    have cB : 1 < ((down 3 S : Finset V3).filter (ball2 d r b₁ b₂)).card := by
      have : (1 : ℝ) < ((down 3 S : Finset V3).filter (ball2 d r b₁ b₂)).card :=
        lt_of_mul_lt_mul_left (by linarith) hr0.le
      exact_mod_cast this
    have cC : 0 < ((down 3 S : Finset V3).filter (ball2 d r c c)).card := by
      have : (0 : ℝ) < ((down 3 S : Finset V3).filter (ball2 d r c c)).card :=
        lt_of_mul_lt_mul_left (by linarith) hr0.le
      exact_mod_cast this
    exact three_counts hK _ _ _ hAB hAC hBC cA cB cC
  exact hsts _ (profile_of_counts _ _ hcount)

end J73

end PtolCAT0
