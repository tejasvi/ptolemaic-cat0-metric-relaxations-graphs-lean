import PtolCAT0.KKT

/-!
# Theorem 3.3 (diameter-1 Ptolemaic collapse to `MAXCUT`)

Let `d` be a Ptolemaic pseudometric with `Cq(d) = 1` and `diam(V, d) = 1 − η`, `η ∈ [0, 1)`, attained at
`d(z₀, z₁)`. Lemma 3.2(1) for `Q = {z₀, z₁}` (defect `η`) gives `d(u, z₀) + d(u, z₁) ≤ 1 + √η`; with
`t_u = d(u, z₀) ∈ [0, 1]`, Ptolemy's inequality on `u, v, z₀, z₁` gives
`(1 − η) d(u, v) ≤ t_u(1 − t_v) + t_v(1 − t_u) + 2√η`. The weighted sum
`F(t) = ∑_{uv ∈ E} w_{uv}(t_u(1 − t_v) + t_v(1 − t_u))` is affine in each coordinate (no loops), so rounding the
coordinates one at a time to `0` or `1` does not decrease it, and at a Boolean point it is a weighted cut value.
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Diam1

open CapQ

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem edgeSum_mono {f g : V → V → ℝ} (h : ∀ u v, G.Adj u v → f u v ≤ g u v) :
    edgeSum G f ≤ edgeSum G g := by
  unfold edgeSum
  have : ∑ u, ∑ v, (if G.Adj u v then f u v else 0) ≤ ∑ u, ∑ v, (if G.Adj u v then g u v else 0) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with huv
    · exact h u v huv
    · exact le_rfl
  linarith

omit [DecidableEq V] in
theorem edgeSum_congr {f g : V → V → ℝ} (h : ∀ u v, G.Adj u v → f u v = g u v) :
    edgeSum G f = edgeSum G g :=
  le_antisymm (edgeSum_mono G fun u v huv => (h u v huv).le)
    (edgeSum_mono G fun u v huv => (h u v huv).ge)

omit [DecidableEq V] in
theorem edgeSum_add (f g : V → V → ℝ) :
    edgeSum G (fun u v => f u v + g u v) = edgeSum G f + edgeSum G g := by
  unfold edgeSum
  have e : ∀ u v, (if G.Adj u v then f u v + g u v else 0) =
      (if G.Adj u v then f u v else 0) + (if G.Adj u v then g u v else 0) := by
    intro u v
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib]
  ring

omit [DecidableEq V] in
theorem edgeSum_mul (c : ℝ) (f : V → V → ℝ) :
    edgeSum G (fun u v => c * f u v) = c * edgeSum G f := by
  unfold edgeSum
  have e : ∀ u v, (if G.Adj u v then c * f u v else 0) = c * (if G.Adj u v then f u v else 0) := by
    intro u v
    split_ifs <;> ring
  simp only [e, ← Finset.mul_sum]
  ring

/-- The multilinear relaxation `F(t) = ∑_{uv ∈ E} w_{uv}(t_u(1 − t_v) + t_v(1 − t_u))`. -/
noncomputable def relax (w : V → V → ℝ) (t : V → ℝ) : ℝ :=
  edgeSum G fun u v => w u v * (t u * (1 - t v) + t v * (1 - t u))

theorem relax_update (w : V → V → ℝ) (t : V → ℝ) (u : V) (a : ℝ) :
    relax G w (Function.update t u a) =
      (1 - a) * relax G w (Function.update t u 0) + a * relax G w (Function.update t u 1) := by
  unfold relax
  rw [← edgeSum_mul, ← edgeSum_mul, ← edgeSum_add]
  refine edgeSum_congr G fun x y hxy => ?_
  have hne : x ≠ y := G.ne_of_adj hxy
  by_cases hx : x = u <;> by_cases hy : y = u
  · exact absurd (hx.trans hy.symm) hne
  · simp only [Function.update_apply, hx, hy, ↓reduceIte]
    ring
  · simp only [Function.update_apply, hx, hy, ↓reduceIte]
    ring
  · simp only [Function.update_apply, hx, hy, ↓reduceIte]
    ring

/-- Rounding the coordinates in `S` to `0` or `1` without decreasing `F`. -/
theorem exists_round (w : V → V → ℝ) (S : Finset V) :
    ∀ t : V → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ 1) →
      ∃ t' : V → ℝ, (∀ v, 0 ≤ t' v ∧ t' v ≤ 1) ∧ (∀ v ∈ S, t' v = 0 ∨ t' v = 1) ∧
        relax G w t ≤ relax G w t' := by
  induction S using Finset.induction_on with
  | empty => exact fun t ht => ⟨t, ht, by simp, le_rfl⟩
  | insert u S hu ih =>
    intro t ht
    obtain ⟨t₁, ht₁, hS, hle⟩ := ih t ht
    have hsplit := relax_update G w t₁ u (t₁ u)
    rw [Function.update_eq_self] at hsplit
    have h0 := (ht₁ u).1
    have h1 := (ht₁ u).2
    have hb : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ relax G w t₁ ≤ relax G w (Function.update t₁ u b) := by
      rcases le_total (relax G w (Function.update t₁ u 0)) (relax G w (Function.update t₁ u 1)) with h | h
      · exact ⟨1, Or.inr rfl, by nlinarith⟩
      · exact ⟨0, Or.inl rfl, by nlinarith⟩
    obtain ⟨b, hb01, hb⟩ := hb
    refine ⟨Function.update t₁ u b, fun v => ?_, fun v hv => ?_, hle.trans hb⟩
    · by_cases hv : v = u
      · subst hv
        rw [Function.update_self]
        rcases hb01 with rfl | rfl <;> norm_num
      · rw [Function.update_of_ne hv]
        exact ht₁ v
    · by_cases hvu : v = u
      · subst hvu
        rw [Function.update_self]
        exact hb01
      · rw [Function.update_of_ne hvu]
        exact hS v ((Finset.mem_insert.mp hv).resolve_left hvu)

/-- `F(t) ≤ MAXCUT(G, w)` on `[0, 1]^V`. -/
theorem relax_le_maxcutW (w : V → V → ℝ) (t : V → ℝ) (ht : ∀ v, 0 ≤ t v ∧ t v ≤ 1) :
    relax G w t ≤ maxcutW G w := by
  obtain ⟨t', -, hB, hle⟩ := exists_round G w Finset.univ t ht
  let p : V → Bool := fun v => decide (t' v = 1)
  have hp : ∀ v, t' v = if p v then 1 else 0 := by
    intro v
    rcases hB v (Finset.mem_univ v) with h | h
    · have : p v = false := by simp [p, h]
      rw [this, h]
      rfl
    · have : p v = true := by simp [p, h]
      rw [this, h]
      rfl
  have hcut : relax G w t' = edgeSum G fun u v => if p u = p v then 0 else w u v := by
    unfold relax
    refine edgeSum_congr G fun u v _ => ?_
    rw [hp u, hp v]
    cases p u <;> cases p v <;> simp
  refine hle.trans (hcut ▸ le_csSup (Set.finite_range _).bddAbove ⟨p, rfl⟩)

end Diam1

open Diam1

/-- **Theorem 3.3** (diameter-1 Ptolemaic collapse to `MAXCUT`). -/
theorem thm_diam1 : stmt_thm_diam1 := by
  intro V _ _ G _ w hwsym hw0 d hd hP hcap η hη0 hη1 hdiam
  have hne : Nonempty (V × V) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Real.iSup_of_isEmpty] at hdiam
    linarith
  obtain ⟨⟨z₀, z₁⟩, hz⟩ := exists_eq_ciSup_of_finite (f := fun uv : V × V => d uv.1 uv.2)
  rw [hdiam] at hz
  have hle : ∀ u v, d u v ≤ 1 - η := fun u v => by
    rw [← hdiam]
    exact le_ciSup (f := fun uv : V × V => d uv.1 uv.2) (Set.finite_range _).bddAbove (u, v)
  have hz' : d z₀ z₁ = 1 - η := hz
  have hz01 : z₀ ≠ z₁ := by
    intro h
    rw [h, hd.1] at hz'
    linarith
  have hK := lem_ks_kkt V d hd hcap.le 2 {z₀, z₁} le_rfl (Finset.card_pair hz01)
  have hδ : ((2 : ℕ) : ℝ) ^ 2 / 4 - (∑ u ∈ ({z₀, z₁} : Finset V), ∑ v ∈ ({z₀, z₁} : Finset V), d u v) / 2 =
      η := by
    rw [Finset.sum_pair hz01, Finset.sum_pair hz01, Finset.sum_pair hz01, hd.1, hd.1, hd.2.1 z₁ z₀, hz']
    norm_num
  have hr : ∀ x, d z₀ x + d z₁ x ≤ 1 + Real.sqrt η := by
    intro x
    have h := hK.2.1 x
    rw [hδ, Finset.sum_pair hz01] at h
    norm_num at h
    linarith
  have hsη := Real.sqrt_nonneg η
  let t : V → ℝ := fun u => d u z₀
  have ht : ∀ v, 0 ≤ t v ∧ t v ≤ 1 := fun v =>
    ⟨CapQ.pseudometric_nonneg hd v z₀, by linarith [hle v z₀]⟩
  have hedge : ∀ u v, G.Adj u v → (1 - η) * (w u v * d u v) ≤
      w u v * (t u * (1 - t v) + t v * (1 - t u)) + 2 * Real.sqrt η * w u v := by
    intro u v _
    have hp := hP u v z₀ z₁
    rw [hz'] at hp
    have hu1 := hr u
    have hv1 := hr v
    rw [hd.2.1 z₀ u, hd.2.1 z₁ u] at hu1
    rw [hd.2.1 z₀ v, hd.2.1 z₁ v] at hv1
    obtain ⟨tu0, tu1⟩ := ht u
    obtain ⟨tv0, tv1⟩ := ht v
    have key : (1 - η) * d u v ≤ t u * (1 - t v) + t v * (1 - t u) + 2 * Real.sqrt η := by
      show (1 - η) * d u v ≤ d u z₀ * (1 - d v z₀) + d v z₀ * (1 - d u z₀) + 2 * Real.sqrt η
      have hzu := CapQ.pseudometric_nonneg hd u z₁
      have hzv := CapQ.pseudometric_nonneg hd v z₁
      nlinarith [mul_le_mul_of_nonneg_left (show d v z₁ ≤ 1 - d v z₀ + Real.sqrt η by linarith) tu0,
        mul_le_mul_of_nonneg_left (show d u z₁ ≤ 1 - d u z₀ + Real.sqrt η by linarith) tv0]
    have hw := hw0 u v
    nlinarith [mul_le_mul_of_nonneg_left key hw]
  have hsum := edgeSum_mono G hedge
  rw [edgeSum_mul, edgeSum_add, edgeSum_mul] at hsum
  have hF := relax_le_maxcutW G w t ht
  have hmain : (1 - η) * edgeSum G (fun u v => w u v * d u v) ≤
      maxcutW G w + 2 * Real.sqrt η * edgeSum G w := by
    have : relax G w t = edgeSum G fun u v => w u v * (t u * (1 - t v) + t v * (1 - t u)) := rfl
    linarith
  have hpos : 0 < 1 - η := by linarith
  refine ⟨(le_div_iff₀ hpos).mpr (by linarith), fun h0 => ?_⟩
  subst h0
  simpa using hmain

end PtolCAT0
