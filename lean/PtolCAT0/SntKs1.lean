import PtolCAT0.Spec6
import PtolCAT0.SDPBound

/-!
# Theorem 4.2(1): equal clique profiles at the clique-cover bound (`main.tex` l.408–440)

Let `E(G)` be the disjoint union of the edge sets of cliques `K_1, …, K_t` of size `s`, and let `d = f^*d_Y ≠ 0`
with `∑_E d = (s²/4) t Cq(d)` (`c = Cq(d) > 0`). For the uniform measures `μ_a = 1_{K_a}/s`:
* `2 μ_aᵀDμ_a ≤ c` for each `a` and `∑_E d = ½ ∑_a s² μ_aᵀDμ_a`, so `2 μ_aᵀDμ_a = c` for every `a`: each `μ_a` is a
  maximizer, and first-order optimality (`SDP.first_order`) gives `(Dμ_b)_u ≤ c/2`, hence `μ_aᵀDμ_b ≤ c/2`;
* for `w = μ_a − μ_b`, `wᵀDw = μ_aᵀDμ_a + μ_bᵀDμ_b − 2 μ_aᵀDμ_b ≥ 0`, and `wᵀDw` is the quadratic form of `d_Y` at the
  pushforward `f_*w` on `f(V)` (`sum_image_sum`); strict negative type on `f(V)` forces `f_*μ_a = f_*μ_b`
  (`profile_of_ratio`);
* `(Dμ_a)_v = c/2` for `v ∈ K_a`, while `(Dμ_a)_v ≤ (1 − k/s) c` with `k = |K_a ∩ f⁻¹(f v)|` (distances are at
  most `c`), so `2k ≤ s`.
A metric space with at most three points has strict negative type (`quad_neg_of_card_le_three`).
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace SntKs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The uniform measure `1_Q/s`. -/
noncomputable def unifK (s : ℕ) (Q : Finset V) : V → ℝ := fun v => 1 / (s : ℝ) * (if v ∈ Q then 1 else 0)

omit [Fintype V] in
theorem unifK_nonneg (s : ℕ) (Q : Finset V) (v : V) : 0 ≤ unifK s Q v := by
  unfold unifK
  positivity

theorem unifK_mem {s : ℕ} (hs : 0 < s) {Q : Finset V} (hQ : Q.card = s) : unifK s Q ∈ simplex V := by
  refine ⟨unifK_nonneg s Q, ?_⟩
  unfold unifK
  rw [← Finset.mul_sum, SDP.sum_indicator, hQ]
  have : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

theorem qf_unifK (s : ℕ) {d : V → V → ℝ} (hd0 : ∀ x, d x x = 0) (Q : Finset V) :
    Cap.qf d (unifK s Q) = 1 / (s : ℝ) ^ 2 * ∑ u, ∑ v, (if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then d u v else 0) := by
  unfold Cap.qf unifK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : (if u ∈ Q ∧ v ∈ Q ∧ u ≠ v then d u v else 0) =
      (if u ∈ Q then 1 else 0) * (if v ∈ Q then 1 else 0) * d u v := by
    split_ifs <;> first | ring1 | simp_all
  rw [e]
  ring

omit [DecidableEq V] in
/-- The pushforward of a bilinear form along `f`. -/
theorem sum_image_sum {Y : Type*} [DecidableEq Y] (f : V → Y) (g h : V → ℝ) (F : Y → Y → ℝ) :
    ∑ x ∈ univ.image f, ∑ y ∈ univ.image f,
        (∑ u ∈ univ.filter fun u => f u = x, g u) * (∑ v ∈ univ.filter fun v => f v = y, h v) * F x y =
      ∑ u, ∑ v, g u * h v * F (f u) (f v) := by
  have hmaps : ∀ u ∈ (univ : Finset V), f u ∈ univ.image f := fun u _ => mem_image_of_mem f (mem_univ u)
  have inner : ∀ (x : Y) (A : ℝ), ∑ y ∈ univ.image f, A * (∑ v ∈ univ.filter fun v => f v = y, h v) * F x y =
      ∑ v, A * h v * F x (f v) := by
    intro x A
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun v => A * h v * F x (f v))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(Finset.mem_filter.mp hv).2]
  simp only [inner]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun u => ∑ v, g u * h v * F (f u) (f v))]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ v, (∑ u ∈ univ.filter fun u => f u = x, g u) * h v * F x (f v)
      = ∑ v, ∑ u ∈ univ.filter (fun u => f u = x), g u * h v * F x (f v) :=
        Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ u ∈ univ.filter (fun u => f u = x), ∑ v, g u * h v * F x (f v) := Finset.sum_comm
    _ = ∑ u ∈ univ.filter (fun u => f u = x), ∑ v, g u * h v * F (f u) (f v) :=
        Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]

theorem sum_filter_unifK {Y : Type*} [DecidableEq Y] (f : V → Y) (s : ℕ) (Q : Finset V) (y : Y) :
    ∑ u ∈ univ.filter (fun u => f u = y), unifK s Q u = 1 / (s : ℝ) * (Q.filter fun u => f u = y).card := by
  unfold unifK
  rw [← Finset.mul_sum, Finset.sum_filter, ← SDP.sum_indicator]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : f u = y <;> by_cases h2 : u ∈ Q <;> simp [h1, h2]

/-- **Equal profiles** (general form of Theorem 4.2(1)): strict negative type on `f(V)` suffices. -/
theorem profile_of_ratio (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} {K : Fin t → Finset V} (hs : 2 ≤ s)
    (hK : IsCliqueDecomp G s t K) {Y : Type*} [MetricSpace Y] [DecidableEq Y] (f : V → Y)
    (hsnt : ∀ w : Y → ℝ, ∑ y ∈ univ.image f, w y = 0 → (∃ y ∈ univ.image f, w y ≠ 0) →
      ∑ x ∈ univ.image f, ∑ y ∈ univ.image f, w x * w y * dist x y < 0)
    (hne : ∃ u v, f u ≠ f v)
    (heq : edgeSum G (fun u v => dist (f u) (f v)) =
      (s : ℝ) ^ 2 / 4 * t * capacity (fun u v => dist (f u) (f v))) :
    (∀ a b (y : Y), ((K a).filter fun v => f v = y).card = ((K b).filter fun v => f v = y).card) ∧
      ∀ a v, v ∈ K a → 2 * ((K a).filter fun u => f u = f v).card ≤ s := by
  set d : V → V → ℝ := fun u v => dist (f u) (f v) with hd_def
  have hd : IsPseudometric d := ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  have hdne : d ≠ 0 := by
    obtain ⟨u, v, huv⟩ := hne
    intro h
    have h' := congrFun (congrFun h u) v
    simp only [d, Pi.zero_apply, dist_eq_zero] at h'
    exact huv h'
  have hc := Cap.capacity_pos hd hdne
  set c := capacity d with hc_def
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hμ : ∀ a, unifK s (K a) ∈ simplex V := fun a => unifK_mem (by omega) (hK.1 a).1
  -- the per-clique sums
  have hqa : ∀ a, Cap.qf d (unifK s (K a)) =
      1 / (s : ℝ) ^ 2 * ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0) :=
    fun a => qf_unifK s hd.1 (K a)
  have hSle : ∀ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0) ≤ (s : ℝ) ^ 2 / 2 * c := by
    intro a
    have h2 := Cap.two_qf_le_capacity d (hμ a)
    rw [hqa a] at h2
    calc ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0)
        = (s : ℝ) ^ 2 / 2 * (2 * (1 / (s : ℝ) ^ 2 *
            ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0))) := by
          field_simp
      _ ≤ (s : ℝ) ^ 2 / 2 * c := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsum : ∑ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0) =
      ∑ _a : Fin t, (s : ℝ) ^ 2 / 2 * c := by
    have h1 : edgeSum G d = (∑ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0)) / 2 := by
      unfold edgeSum
      rw [SDP.clique_sum G hK d]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := heq
    rw [h1] at this
    linarith
  have hSeq : ∀ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then d u v else 0) = (s : ℝ) ^ 2 / 2 * c := fun a =>
    (Finset.sum_eq_sum_iff_of_le fun a _ => hSle a).mp hsum a (mem_univ a)
  have hqmax : ∀ a, Cap.qf d (unifK s (K a)) = c / 2 := by
    intro a
    rw [hqa a, hSeq a]
    field_simp
  have hmax : ∀ a, ∀ l ∈ simplex V, Cap.qf d l ≤ Cap.qf d (unifK s (K a)) := fun a l hl => by
    have := Cap.two_qf_le_capacity d hl
    rw [hqmax a]
    linarith
  have hfo : ∀ a v, ∑ w, unifK s (K a) w * d v w ≤ c / 2 := fun a v =>
    (SDP.first_order hd (hμ a) (hmax a) v).trans (hqmax a).le
  have hbil : ∀ a b, SDP.bil d (unifK s (K a)) (unifK s (K b)) ≤ c / 2 := by
    intro a b
    have e : SDP.bil d (unifK s (K a)) (unifK s (K b)) =
        ∑ u, unifK s (K a) u * ∑ w, unifK s (K b) w * d u w := by
      unfold SDP.bil
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [e]
    calc ∑ u, unifK s (K a) u * ∑ w, unifK s (K b) w * d u w ≤ ∑ u, unifK s (K a) u * (c / 2) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hfo b u) (unifK_nonneg s (K a) u)
      _ = c / 2 := by rw [← Finset.sum_mul, (hμ a).2, one_mul]
  refine ⟨fun a b y => ?_, fun a v hv => ?_⟩
  · -- equal profiles
    set g : V → ℝ := fun u => 1 * unifK s (K a) u + (-1) * unifK s (K b) u with hg_def
    have hqg : 0 ≤ Cap.qf d g := by
      rw [hg_def, SDP.qf_comb, hqmax a, hqmax b]
      have h1 := hbil a b
      have h2 := hbil b a
      nlinarith
    set ν : Y → ℝ := fun y => ∑ u ∈ univ.filter fun u => f u = y, g u with hν_def
    have hpush : ∑ x ∈ univ.image f, ∑ y ∈ univ.image f, ν x * ν y * dist x y = Cap.qf d g := by
      rw [hν_def]
      exact sum_image_sum f g g fun x y => dist x y
    have hνsum : ∑ y ∈ univ.image f, ν y = 0 := by
      have hmaps : ∀ u ∈ (univ : Finset V), f u ∈ univ.image f := fun u _ => mem_image_of_mem f (mem_univ u)
      rw [hν_def, Finset.sum_fiberwise_of_maps_to hmaps g, hg_def]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (hμ a).2, (hμ b).2]
      ring
    have hzero : ∀ y ∈ univ.image f, ν y = 0 := by
      by_contra hcon
      push Not at hcon
      have := hsnt ν hνsum hcon
      linarith
    have hνy : ν y = 1 / (s : ℝ) * (((K a).filter fun v => f v = y).card : ℝ) -
        1 / (s : ℝ) * (((K b).filter fun v => f v = y).card : ℝ) := by
      rw [hν_def, hg_def]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_filter_unifK]
      ring
    by_cases hy : y ∈ univ.image f
    · have h0 := hzero y hy
      rw [hνy] at h0
      have hs' : (s : ℝ) ≠ 0 := hs0.ne'
      have : (((K a).filter fun v => f v = y).card : ℝ) = ((K b).filter fun v => f v = y).card := by
        field_simp at h0
        linarith
      exact_mod_cast this
    · have hemp : ∀ Q : Finset V, Q.filter (fun v => f v = y) = ∅ := fun Q => by
        rw [Finset.filter_eq_empty_iff]
        intro v _ hv
        exact hy (hv ▸ mem_image_of_mem f (mem_univ v))
      rw [hemp, hemp]
  · -- the bound `2k ≤ s`
    have hm : ∀ u, ∑ w, unifK s (K a) w * d u w ≤ c / 2 := hfo a
    have hqm : Cap.qf d (unifK s (K a)) = ∑ u, unifK s (K a) u * ∑ w, unifK s (K a) w * d u w := by
      unfold Cap.qf
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hz : ∑ u, unifK s (K a) u * (c / 2 - ∑ w, unifK s (K a) w * d u w) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hμ a).2, ← hqm, hqmax a]
      ring
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
      mul_nonneg (unifK_nonneg s (K a) u) (by linarith [hm u])).mp hz v (mem_univ v)
    have hμv : unifK s (K a) v = 1 / (s : ℝ) := by simp [unifK, hv]
    rw [hμv] at hz'
    have hmv : ∑ w, unifK s (K a) w * d v w = c / 2 := by
      have : 1 / (s : ℝ) ≠ 0 := by positivity
      have := (mul_eq_zero.mp hz').resolve_left this
      linarith
    -- `∑ w, μ_a w d(v,w) ≤ (1/s) (s − k) c`
    have hle1 : ∑ w, unifK s (K a) w * d v w ≤
        ∑ w, (if w ∈ K a ∧ ¬ f w = f v then 1 / (s : ℝ) * c else 0) := by
      refine Finset.sum_le_sum fun w _ => ?_
      unfold unifK
      by_cases hw : w ∈ K a
      · by_cases hf : f w = f v
        · have : d v w = 0 := by simp [d, hf]
          simp [hw, hf, this]
        · simp only [hw, hf, ↓reduceIte, not_false_eq_true, mul_one, true_and]
          have := Cap.le_capacity hd v w
          have hs1 : 0 ≤ 1 / (s : ℝ) := by positivity
          nlinarith
      · simp [hw]
    have hle2 : ∑ w, (if w ∈ K a ∧ ¬ f w = f v then 1 / (s : ℝ) * c else 0) =
        1 / (s : ℝ) * c * ((K a).filter fun u => ¬ f u = f v).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hf : (univ.filter fun w => w ∈ K a ∧ ¬ f w = f v) = (K a).filter fun u => ¬ f u = f v := by
        ext w
        simp
      rw [hf]
      ring
    have hle := hle1.trans hle2.le
    have hcard := Finset.card_filter_add_card_filter_not (s := K a) (fun u => f u = f v)
    rw [(hK.1 a).1] at hcard
    rw [hmv] at hle
    have hk : (((K a).filter fun u => ¬ f u = f v).card : ℝ) =
        s - ((K a).filter fun u => f u = f v).card := by
      have : (((K a).filter fun u => f u = f v).card : ℝ) + ((K a).filter fun u => ¬ f u = f v).card = s := by
        exact_mod_cast hcard
      linarith
    rw [hk] at hle
    have h2 : 2 * (((K a).filter fun u => f u = f v).card : ℝ) ≤ s := by
      have := mul_le_mul_of_nonneg_left hle hs0.le
      rw [show (s : ℝ) * (1 / (s : ℝ) * c * (s - ((K a).filter fun u => f u = f v).card)) =
        c * (s - ((K a).filter fun u => f u = f v).card) by field_simp] at this
      nlinarith
    exact_mod_cast h2

/-- A metric space with at most three points has strict negative type. -/
theorem quad_neg_of_card_le_three {Y : Type*} [MetricSpace Y] [DecidableEq Y] (S : Finset Y) (hS : S.card ≤ 3)
    (w : Y → ℝ) (hsum : ∑ y ∈ S, w y = 0) (hne : ∃ y ∈ S, w y ≠ 0) :
    ∑ x ∈ S, ∑ y ∈ S, w x * w y * dist x y < 0 := by
  obtain ⟨y₀, hy₀, hw₀⟩ := hne
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h | h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    simp at hy₀
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simp only [Finset.sum_singleton] at hsum
    simp only [Finset.mem_singleton] at hy₀
    subst hy₀
    exact absurd hsum hw₀
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    rw [Finset.sum_pair hxy] at hsum
    rw [Finset.sum_pair hxy, Finset.sum_pair hxy, Finset.sum_pair hxy]
    have hd := dist_pos.mpr hxy
    have hwx : w x ≠ 0 := by
      rcases Finset.mem_insert.mp hy₀ with h | h
      · rwa [← h]
      · rw [Finset.mem_singleton] at h
        subst h
        intro hx
        apply hw₀
        linarith
    have hwy : w y = -w x := by linarith
    rw [hwy, dist_self, dist_self, dist_comm y x]
    have := mul_pos (mul_self_pos.mpr hwx) hd
    nlinarith
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h
    have hmem : x ∉ ({y, z} : Finset Y) := by simp [hxy, hxz]
    have hmem' : y ∉ ({z} : Finset Y) := by simp [hyz]
    simp only [Finset.sum_insert hmem, Finset.sum_insert hmem', Finset.sum_singleton] at hsum ⊢
    simp only [dist_self, dist_comm y x, dist_comm z x, dist_comm z y, mul_zero, add_zero, zero_add]
    set a := dist x y
    set b := dist x z
    set c := dist y z
    have ha : 0 < a := dist_pos.mpr hxy
    have hb : 0 < b := dist_pos.mpr hxz
    have hc : 0 < c := dist_pos.mpr hyz
    have t1 : a ≤ b + c := by have := dist_triangle x z y; rw [dist_comm z y] at this; linarith
    have t2 : b ≤ a + c := dist_triangle x y z
    have t3 : c ≤ a + b := by have := dist_triangle y x z; rw [dist_comm y x] at this; linarith
    have hwz : w z = -w x - w y := by linarith
    rw [hwz]
    -- `−(1/2) wᵀDw = b w_x² + c w_y² + (b + c − a) w_x w_y > 0`
    have hdisc : 0 < 4 * b * c - (b + c - a) ^ 2 := by
      rcases (by linarith : 0 ≤ b + c - a).eq_or_lt with he | he
      · rw [← he]
        nlinarith
      · nlinarith [mul_nonneg (by linarith : 0 ≤ a + b - c) (by linarith : 0 ≤ a + c - b)]
    have hQ : 0 < b * w x ^ 2 + c * w y ^ 2 + (b + c - a) * w x * w y := by
      by_cases hy : w y = 0
      · have hx : w x ≠ 0 := by
          intro hx
          apply hw₀
          rcases Finset.mem_insert.mp hy₀ with h | h
          · rw [h, hx]
          · rcases Finset.mem_insert.mp h with h | h
            · rw [h, hy]
            · rw [Finset.mem_singleton] at h
              rw [h, hwz, hx, hy]
              ring
        rw [hy]
        have := pow_pos (abs_pos.mpr hx) 2
        rw [sq_abs] at this
        nlinarith
      · have h4 : 0 < 4 * b * (b * w x ^ 2 + c * w y ^ 2 + (b + c - a) * w x * w y) := by
          have hsq : 0 < (4 * b * c - (b + c - a) ^ 2) * w y ^ 2 := mul_pos hdisc (by positivity)
          nlinarith [sq_nonneg (2 * b * w x + (b + c - a) * w y)]
        exact pos_of_mul_pos_right h4 (by positivity)
    nlinarith

end SntKs

open SntKs

/-- **Theorem 4.2(1)**. -/
theorem thm_sntks_1 : stmt_thm_sntks_1 := by
  intro V _ _ G _ s t K hs ht hK hiso Y _ _ hY f hne heq
  have hmain := profile_of_ratio G hs hK f (fun w hw hw' => hY _ w hw hw') hne heq
  refine ⟨hmain.1, fun a v => ?_⟩
  obtain ⟨u, hadj⟩ := hiso v
  obtain ⟨b, ⟨hvb, -⟩, -⟩ := hK.2 v u hadj
  rw [hmain.1 a b (f v)]
  refine ⟨Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvb, rfl⟩⟩, ?_⟩
  have := hmain.2 b v hvb
  omega

end PtolCAT0
