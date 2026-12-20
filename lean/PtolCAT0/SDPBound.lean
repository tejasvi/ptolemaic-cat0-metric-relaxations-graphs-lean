import PtolCAT0.Capacity
import PtolCAT0.NegType

/-!
# `κ_{P,neg}(G) ≤ SDP(G)` and the clique-cover bounds (Lemma 1.1(2), `main.tex` l.122–127)

* `first_order`: at a maximizer `λ*` of `λᵀ D λ` on the simplex, `(Dλ*)_v ≤ λ*ᵀ D λ*` for every `v` (test
  `(1 − ε) λ* + ε δ_v`).
* `kappaPneg_le_sdp`: for a nonzero negative-type pseudometric `d` with `Cq(d) = c` attained at `λ*`, put
  `m = Dλ*` (`m_v ≤ c/2`), `r_v = 1 − 2 m_v / c ≥ 0` and `X_uv = 2(m_u + m_v)/c − 1 − 2 d(u,v)/c + 2 r_u [u = v]`. Then
  `X_vv = 1`, and for `w ∈ ℝ^V`, `s = ∑ w`, `z = w − s λ*` (so `∑ z = 0`):
  `wᵀ X w = −(2/c) zᵀ D z + 2 ∑ r_u w_u² ≥ 0` by negative type; and `(1 − X_uv)/2 ≥ d(u,v)/c` for `u ≠ v`.
* `kappaM_le`, `sdp_le`: if `E(G)` is the disjoint union of the edge sets of cliques `K_1, …, K_t` of size `s`, test
  `λ = 1_{K_a}/s` (resp. `1_{K_a}ᵀ X 1_{K_a} ≥ 0`) on each clique (`clique_sum`).
-/

namespace PtolCAT0

open Finset Matrix
open scoped BigOperators

namespace SDP

variable {V : Type*} [Fintype V]

/-! ### Sums -/

theorem sum_sum_mul_left (w f : V → ℝ) : ∑ u, ∑ v, w u * f u * w v = (∑ u, w u * f u) * ∑ v, w v := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]

theorem sum_sum_mul_right (w f : V → ℝ) : ∑ u, ∑ v, w u * (w v * f v) = (∑ u, w u) * ∑ v, w v * f v := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]

theorem sum_sum_mul (w : V → ℝ) : ∑ u, ∑ v, w u * w v = (∑ u, w u) ^ 2 := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]

theorem sum_sum_ite [DecidableEq V] (g : V → ℝ) : ∑ u, ∑ v, (if u = v then g u else 0) = ∑ u, g u :=
  Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_eq]; simp

/-- The bilinear form `xᵀ D y`. -/
def bil (d : V → V → ℝ) (x y : V → ℝ) : ℝ := ∑ u, ∑ w, x u * y w * d u w

theorem qf_comb (d : V → V → ℝ) (a b : ℝ) (x y : V → ℝ) :
    Cap.qf d (fun u => a * x u + b * y u) =
      a ^ 2 * Cap.qf d x + a * b * (bil d x y + bil d y x) + b ^ 2 * Cap.qf d y := by
  have e : ∀ u w, (a * x u + b * y u) * (a * x w + b * y w) * d u w =
      a ^ 2 * (x u * x w * d u w) + a * b * (x u * y w * d u w) + a * b * (y u * x w * d u w) +
        b ^ 2 * (y u * y w * d u w) := fun u w => by ring
  unfold Cap.qf bil
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem bil_single_right [DecidableEq V] (d : V → V → ℝ) (x : V → ℝ) (v : V) :
    bil d x (Pi.single v 1) = ∑ u, x u * d u v := by
  unfold bil
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_eq_single v (fun w hw => by simp [hw])]
  simp

theorem bil_single_left [DecidableEq V] (d : V → V → ℝ) (x : V → ℝ) (v : V) :
    bil d (Pi.single v 1) x = ∑ w, x w * d v w := by
  unfold bil
  rw [Fintype.sum_eq_single v (fun u hu => Finset.sum_eq_zero fun w _ => by simp [hu])]
  simp

theorem qf_nonneg {d : V → V → ℝ} (hd : IsPseudometric d) {l : V → ℝ} (hl : l ∈ simplex V) : 0 ≤ Cap.qf d l :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
    mul_nonneg (mul_nonneg (hl.1 u) (hl.1 w)) (Cap.nonneg_of_pseudometric hd u w)

/-- **First-order optimality**: at a maximizer `λ*` of `λᵀ D λ` on the simplex, `(Dλ*)_v ≤ λ*ᵀ D λ*`. -/
theorem first_order {d : V → V → ℝ} (hd : IsPseudometric d) {l : V → ℝ} (hl : l ∈ simplex V)
    (hmax : ∀ l' ∈ simplex V, Cap.qf d l' ≤ Cap.qf d l) (v : V) : ∑ w, l w * d v w ≤ Cap.qf d l := by
  classical
  have hQ0 : 0 ≤ Cap.qf d l := qf_nonneg hd hl
  have hsym : ∑ u, l u * d u v = ∑ w, l w * d v w := Finset.sum_congr rfl fun u _ => by rw [hd.2.1 u v]
  have hval : ∀ ε : ℝ, Cap.qf d (fun u => (1 - ε) * l u + ε * (Pi.single v 1 : V → ℝ) u) =
      (1 - ε) ^ 2 * Cap.qf d l + 2 * ε * (1 - ε) * ∑ w, l w * d v w := by
    intro ε
    rw [qf_comb, bil_single_right, bil_single_left, hsym, Cap.qf_single, hd.1 v]
    ring
  have hmem : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (fun u => (1 - ε) * l u + ε * (Pi.single v 1 : V → ℝ) u) ∈ simplex V := by
    intro ε h0 h1
    refine ⟨fun u => ?_, ?_⟩
    · have hu := hl.1 u
      have hs : 0 ≤ (Pi.single v 1 : V → ℝ) u := by
        by_cases h : u = v
        · subst h
          simp
        · simp [h]
      have h1' : 0 ≤ 1 - ε := by linarith
      positivity
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hl.2, Finset.sum_pi_single']
      simp
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 2 * ∑ w, l w * d v w - Cap.qf d l := by linarith
  have hε0 : 0 < (∑ w, l w * d v w - Cap.qf d l) / (2 * ∑ w, l w * d v w - Cap.qf d l) :=
    div_pos (by linarith) hpos
  have hε1 : (∑ w, l w * d v w - Cap.qf d l) / (2 * ∑ w, l w * d v w - Cap.qf d l) ≤ 1 :=
    (div_le_one hpos).mpr (by linarith)
  have h := hmax _ (hmem _ hε0.le hε1)
  rw [hval] at h
  set ε := (∑ w, l w * d v w - Cap.qf d l) / (2 * ∑ w, l w * d v w - Cap.qf d l) with hε_def
  have hεval : ε * (2 * ∑ w, l w * d v w - Cap.qf d l) = ∑ w, l w * d v w - Cap.qf d l :=
    div_mul_cancel₀ _ hpos.ne'
  have h2 : ε * ((2 * ∑ w, l w * d v w - 2 * Cap.qf d l) - ε * (2 * ∑ w, l w * d v w - Cap.qf d l)) ≤ 0 := by
    nlinarith [h]
  have h3 : (2 * ∑ w, l w * d v w - 2 * Cap.qf d l) - ε * (2 * ∑ w, l w * d v w - Cap.qf d l) ≤ 0 := by
    by_contra h4
    push Not at h4
    have := mul_pos hε0 h4
    linarith
  rw [hεval] at h3
  linarith

/-! ### Positive semidefinite matrices with unit diagonal -/

theorem posSemidef_of_quad {X : Matrix V V ℝ} (hsym : ∀ u v, X u v = X v u)
    (h : ∀ w : V → ℝ, 0 ≤ ∑ u, ∑ v, w u * w v * X u v) : X.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext u v
    rw [Matrix.conjTranspose_apply, star_trivial, hsym]
  · have e : star w ⬝ᵥ (X *ᵥ w) = ∑ u, ∑ v, w u * w v * X u v := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [e]
    exact h w

theorem neg_one_le_entry {X : Matrix V V ℝ} (hX : X.PosSemidef) (hdiag : ∀ v, X v v = 1) {u v : V}
    (huv : u ≠ v) : -1 ≤ X u v := by
  classical
  have hsym : X v u = X u v := by
    have := hX.1.apply u v
    rwa [star_trivial] at this
  have h := NegType.quad_nonneg hX (fun w => if w = u ∨ w = v then (1 : ℝ) else 0)
  have hz : ∀ w, w ≠ u ∧ w ≠ v → (if w = u ∨ w = v then (1 : ℝ) else 0) = 0 := fun w hw => by
    simp [hw.1, hw.2]
  rw [Fintype.sum_eq_add u v huv (fun w hw => by simp [hz w hw]),
    Fintype.sum_eq_add u v huv (fun w hw => by simp [hz w hw]),
    Fintype.sum_eq_add u v huv (fun w hw => by simp [hz w hw])] at h
  simp only [true_or, or_true, ↓reduceIte, one_mul, hdiag, hsym] at h
  linarith

section Graph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edgeSum_div (d : V → V → ℝ) (c : ℝ) : edgeSum G (fun u v => d u v / c) = edgeSum G d / c := by
  unfold edgeSum
  have e : ∀ u v, (if G.Adj u v then d u v / c else 0) = (if G.Adj u v then d u v else 0) / c := by
    intro u v
    split_ifs <;> simp
  simp only [e, ← Finset.sum_div]
  ring

theorem sdpSet_bddAbove : BddAbove {r | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ v, X v v = 1) ∧
    r = edgeSum G fun u v => (1 - X u v) / 2} :=
  ⟨edgeSum G fun _ _ => 1, by
    rintro _ ⟨X, hX, hdiag, rfl⟩
    refine Cap.edgeSum_mono G fun u v hadj => ?_
    have := neg_one_le_entry hX hdiag (G.ne_of_adj hadj)
    linarith⟩

theorem le_sdp {X : Matrix V V ℝ} (hX : X.PosSemidef) (hdiag : ∀ v, X v v = 1) :
    (edgeSum G fun u v => (1 - X u v) / 2) ≤ sdp G :=
  le_csSup (sdpSet_bddAbove G) ⟨X, hX, hdiag, rfl⟩

theorem sdp_nonneg [DecidableEq V] : 0 ≤ sdp G := by
  refine le_trans ?_ (le_sdp G (X := 1) PosSemidef.one fun v => Matrix.one_apply_eq v)
  refine Cap.edgeSum_nonneg G fun u v => ?_
  by_cases h : u = v
  · subst h
    simp
  · simp [Matrix.one_apply_ne h]

/-- **`κ_{P,neg}(G) ≤ SDP(G)`.** -/
theorem kappaPneg_le_sdp [DecidableEq V] : kappaPneg G ≤ sdp G := by
  refine Cap.kappaOf_le G (sdp_nonneg G) fun d hd hM hne => ?_
  obtain ⟨u0, -⟩ : ∃ u v, d u v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun u => funext fun v => h u v)
  have : Nonempty V := ⟨u0⟩
  have hc := Cap.capacity_pos hd hne
  obtain ⟨l, hl, hcl⟩ := Cap.exists_capacity_eq d
  have hmax : ∀ l' ∈ simplex V, Cap.qf d l' ≤ Cap.qf d l := fun l' hl' => by
    have := Cap.two_qf_le_capacity d hl'
    linarith
  have hQ : Cap.qf d l = capacity d / 2 := by linarith
  have hm : ∀ v, ∑ w, l w * d v w ≤ capacity d / 2 := fun v => (first_order hd hl hmax v).trans hQ.le
  set c := capacity d with hc_def
  set m : V → ℝ := fun v => ∑ w, l w * d v w with hm_def
  set X : Matrix V V ℝ := Matrix.of fun u v =>
    (2 * m u + 2 * m v) / c - 1 - 2 * d u v / c + (if u = v then 2 * (1 - 2 * m u / c) else 0) with hX_def
  have hdiag : ∀ v, X v v = 1 := by
    intro v
    simp only [X, Matrix.of_apply, ↓reduceIte, hd.1 v]
    field_simp
    ring
  have hXsym : ∀ u v, X u v = X v u := by
    intro u v
    simp only [X, Matrix.of_apply]
    by_cases h : u = v
    · subst h
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hd.2.1 u v]
      ring
  have hquad : ∀ w : V → ℝ, 0 ≤ ∑ u, ∑ v, w u * w v * X u v := by
    intro w
    have hz0 : ∑ u, (1 * w u + (-(∑ x, w x)) * l u) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hl.2]
      ring
    have hneg := hM.2 _ hz0
    have hbil1 : bil d w l = ∑ u, w u * m u := by
      unfold bil
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hbil2 : bil d l w = ∑ u, w u * m u := by
      unfold bil
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [hd.2.1 u v]; ring
    have hqz : Cap.qf d (fun u => 1 * w u + (-(∑ x, w x)) * l u) =
        Cap.qf d w - 2 * (∑ x, w x) * (∑ u, w u * m u) + (∑ x, w x) ^ 2 * (c / 2) := by
      rw [qf_comb, hbil1, hbil2, hQ]
      ring
    have e : ∀ u v, w u * w v * X u v = 2 / c * (w u * m u * w v) + 2 / c * (w u * (w v * m v)) -
        w u * w v - 2 / c * (w u * w v * d u v) +
          (if u = v then w u ^ 2 * (2 * (1 - 2 * m u / c)) else 0) := by
      intro u v
      simp only [X, Matrix.of_apply]
      by_cases h : u = v
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl]
        ring
      · rw [ite_eq_right h, ite_eq_right h]
        ring
    have hexp : ∑ u, ∑ v, w u * w v * X u v =
        -(2 / c) * Cap.qf d (fun u => 1 * w u + (-(∑ x, w x)) * l u) +
          ∑ u, w u ^ 2 * (2 * (1 - 2 * m u / c)) := by
      have hA : ∑ u, ∑ v, 2 / c * (w u * m u * w v) = 2 / c * ((∑ u, w u * m u) * ∑ v, w v) := by
        rw [← sum_sum_mul_left]
        simp only [Finset.mul_sum]
      have hB : ∑ u, ∑ v, 2 / c * (w u * (w v * m v)) = 2 / c * ((∑ u, w u) * ∑ v, w v * m v) := by
        rw [← sum_sum_mul_right]
        simp only [Finset.mul_sum]
      have hD : ∑ u, ∑ v, 2 / c * (w u * w v * d u v) = 2 / c * Cap.qf d w := by
        unfold Cap.qf
        simp only [Finset.mul_sum]
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hA, hB, hD, sum_sum_mul, sum_sum_ite, hqz]
      field_simp
      ring
    rw [hexp]
    have h1 : 0 ≤ -(2 / c) * Cap.qf d (fun u => 1 * w u + (-(∑ x, w x)) * l u) := by
      have : Cap.qf d (fun u => 1 * w u + (-(∑ x, w x)) * l u) ≤ 0 := hneg
      have hc2 : 0 < 2 / c := by positivity
      nlinarith
    have h2 : 0 ≤ ∑ u, w u ^ 2 * (2 * (1 - 2 * m u / c)) := by
      refine Finset.sum_nonneg fun u _ => mul_nonneg (sq_nonneg _) ?_
      have := hm u
      have : 2 * m u / c ≤ 1 := by
        rw [div_le_one hc]
        linarith
      linarith
    linarith
  have hpsd := posSemidef_of_quad hXsym hquad
  have hle : edgeSum G d / c ≤ edgeSum G fun u v => (1 - X u v) / 2 := by
    rw [← edgeSum_div]
    refine Cap.edgeSum_mono G fun u v hadj => ?_
    have huv := G.ne_of_adj hadj
    have hmu := hm u
    have hmv := hm v
    simp only [X, Matrix.of_apply, ite_eq_right huv]
    have e : (1 - ((2 * m u + 2 * m v) / c - 1 - 2 * d u v / c + 0)) / 2 = 1 - (m u + m v) / c + d u v / c := by
      field_simp
      ring
    rw [e]
    have : (m u + m v) / c ≤ 1 := by
      rw [div_le_one hc]
      linarith
    linarith
  have := hle.trans (le_sdp G hpsd hdiag)
  rwa [div_le_iff₀ hc] at this

/-! ### Clique decompositions -/

theorem clique_sum [DecidableEq V] {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) (f : V → V → ℝ) :
    ∑ u, ∑ v, (if G.Adj u v then f u v else 0) =
      ∑ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then f u v else 0) := by
  calc ∑ u, ∑ v, (if G.Adj u v then f u v else 0)
      = ∑ u, ∑ v, ∑ a, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then f u v else 0) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases hadj : G.Adj u v
        · obtain ⟨a, ⟨hua, hva⟩, huniq⟩ := hK.2 u v hadj
          rw [ite_eq_left hadj, Fintype.sum_eq_single a
            (fun b hb => ite_eq_right fun h => hb (huniq b ⟨h.1, h.2.1⟩)), ite_eq_left ⟨hua, hva, G.ne_of_adj hadj⟩]
        · rw [ite_eq_right hadj]
          exact (Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hadj ((hK.1 a).2 u h.1 v h.2.1 h.2.2)).symm
    _ = ∑ u, ∑ a, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then f u v else 0) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then f u v else 0) := Finset.sum_comm

theorem sum_indicator [DecidableEq V] (S : Finset V) : ∑ v, (if v ∈ S then (1 : ℝ) else 0) = S.card := by
  rw [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **`κ_m(G) ≤ s²t/4`** for a decomposition into `t` cliques of size `s`. -/
theorem kappaM_le {s t : ℕ} {K : Fin t → Finset V} (hs : 2 ≤ s) (hK : IsCliqueDecomp G s t K) :
    kappaM G ≤ (s : ℝ) ^ 2 / 4 * t := by
  classical
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  refine Cap.kappaOf_le G (by positivity) fun d hd _ _ => ?_
  have hd0 : ∀ x, d x x = 0 := hd.1
  have hclique : ∀ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0) ≤
      (s : ℝ) ^ 2 / 2 * capacity d := by
    intro a
    have hl : (fun v => 1 / (s : ℝ) * (if v ∈ K a then 1 else 0)) ∈ simplex V := by
      refine ⟨fun v => by positivity, ?_⟩
      rw [← Finset.mul_sum, sum_indicator (K a), (hK.1 a).1]
      field_simp
    have h2 := Cap.two_qf_le_capacity d hl
    have hq : Cap.qf d (fun v => 1 / (s : ℝ) * (if v ∈ K a then 1 else 0)) =
        1 / (s : ℝ) ^ 2 * ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0) := by
      unfold Cap.qf
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have e : (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0) =
          (if u ∈ K a then 1 else 0) * (if v ∈ K a then 1 else 0) * d u v := by
        split_ifs <;> first | ring1 | simp_all
      rw [e]
      ring
    rw [hq] at h2
    calc ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0)
        = (s : ℝ) ^ 2 / 2 * (2 * (1 / (s : ℝ) ^ 2 *
            ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0))) := by
          field_simp
      _ ≤ (s : ℝ) ^ 2 / 2 * capacity d := mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold edgeSum
  rw [clique_sum G hK d]
  calc (∑ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0)) / 2
      ≤ (∑ _a : Fin t, (s : ℝ) ^ 2 / 2 * capacity d) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hclique a) (by norm_num)
    _ = (s : ℝ) ^ 2 / 4 * t * capacity d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **`SDP(G) ≤ s²t/4`** for a decomposition into `t` cliques of size `s`. -/
theorem sdp_le [DecidableEq V] {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) :
    sdp G ≤ (s : ℝ) ^ 2 / 4 * t := by
  refine csSup_le ⟨_, 1, PosSemidef.one, fun v => Matrix.one_apply_eq v, rfl⟩ ?_
  rintro _ ⟨X, hX, hdiag, rfl⟩
  have hclique : ∀ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then (1 - X u v) / 2 else 0) ≤
      (s : ℝ) ^ 2 / 2 := by
    intro a
    have hq := NegType.quad_nonneg hX (fun v => if v ∈ K a then (1 : ℝ) else 0)
    have e : ∀ u v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then (1 - X u v) / 2 else 0) =
        1 / 2 * ((if u ∈ K a then (1 : ℝ) else 0) * (if v ∈ K a then 1 else 0)) -
          1 / 2 * ((if u ∈ K a then (1 : ℝ) else 0) * (if v ∈ K a then 1 else 0) * X u v) := by
      intro u v
      split_ifs <;> first | ring1 | simp_all
    have h1 : ∑ u, ∑ v, 1 / 2 * ((if u ∈ K a then (1 : ℝ) else 0) * (if v ∈ K a then 1 else 0)) =
        1 / 2 * (∑ u, (if u ∈ K a then (1 : ℝ) else 0)) ^ 2 := by
      rw [← sum_sum_mul]
      simp only [Finset.mul_sum]
    have h2 : ∑ u, ∑ v, 1 / 2 * ((if u ∈ K a then (1 : ℝ) else 0) * (if v ∈ K a then 1 else 0) * X u v) =
        1 / 2 * ∑ u, ∑ v, (if u ∈ K a then (1 : ℝ) else 0) * (if v ∈ K a then 1 else 0) * X u v := by
      simp only [Finset.mul_sum]
    simp only [e, Finset.sum_sub_distrib]
    rw [h1, h2, sum_indicator (K a), (hK.1 a).1]
    linarith
  unfold edgeSum
  rw [clique_sum G hK]
  calc (∑ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then (1 - X u v) / 2 else 0)) / 2
      ≤ (∑ _a : Fin t, (s : ℝ) ^ 2 / 2) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hclique a) (by norm_num)
    _ = (s : ℝ) ^ 2 / 4 * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Graph

end SDP

end PtolCAT0
