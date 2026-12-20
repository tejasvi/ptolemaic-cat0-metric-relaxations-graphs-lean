import PtolCAT0.Spec4
import PtolCAT0.Capacity
import PtolCAT0.BowtieSix
import PtolCAT0.BowtieReal
/-!
# Theorem 5.1 (linear `K_4`-bowtie stability), relative to Theorem 3.1(3) and Lemma 3.2

For `K₁ = {v, x₁, x₂, x₃}`, `K₂ = {v, y₁, y₂, y₃}` (seven distinct points), relabel `B` by a permutation
`σ` attaining `P_min(A, B)` and consider the six-point pseudometric `d₆` on `A ⊔ B` (`a_i = x_i`,
`b_k = y_{σ(k)}`), which is Ptolemaic with `P_min` attained by the identity.
* Testing `λ = (μ_{K₁} + μ_{K₂})/2` (weights `1/4` at `v`, `1/8` at the other six points) in
  `2 λᵀDλ ≤ Cq(d) ≤ 1` (`capacity_test`) and `r_{K₁}(v) + S_AA = 4 − δ₁`, `r_{K₂}(v) + S_BB = 4 − δ₂`
  (`defect_eq`) give `S_AB − S_AA − S_BB ≤ 2δ`.
* Lemma 3.2 (`kkt_bounds`) gives `|r_{K_i}(v) − 2| ≤ √δ_i`, hence the bounds on `S_AA`, `S_BB`.
* Theorem 3.1(3) gives `2√(S_AA S_BB) ≤ S_AB − (3 − 2√2) P_min`; Theorem 3.1(2) gives
  `S_AA + S_BB ≤ S_AB` and eq. (sixpt-conv) (`BowtieSix.sixpt_conv`, with `L = (S_AB + 2δ)/2`, as every odd
  permutation sum `c` satisfies `2c ≤ 2S_AB − S_AA − S_BB ≤ S_AB + 2δ`).
The conclusions follow from `BowtieReal.part1_core` and `BowtieReal.part2_core`.
-/

namespace PtolCAT0

open Finset SixPtA BowtieSix BowtieReal

namespace Bowtie

section Sets

variable {V : Type*} [DecidableEq V] {d : V → V → ℝ}

theorem not_mem_image {v : V} {z : Fin 3 → V} (hv : ∀ i, z i ≠ v) : v ∉ univ.image z := by
  simp only [mem_image, mem_univ, true_and, not_exists]
  exact hv

theorem sum_insert_image {v : V} {z : Fin 3 → V} (hz : Function.Injective z) (hv : ∀ i, z i ≠ v)
    (g : V → ℝ) : ∑ u ∈ insert v (univ.image z), g u = g v + ∑ i, g (z i) := by
  rw [sum_insert (not_mem_image hv), sum_image (fun i _ j _ h => hz h)]

theorem card_insert_image {v : V} {z : Fin 3 → V} (hz : Function.Injective z) (hv : ∀ i, z i ≠ v) :
    (insert v (univ.image z)).card = 4 := by
  rw [card_insert_of_notMem (not_mem_image hv), card_image_of_injective _ hz, card_univ, Fintype.card_fin]

/-- `δ_K = 4 − r_K(v) − S` for `K = {v, z₀, z₁, z₂}`, `r_K(v) = ∑ d(z_i, v)`, `S = ∑_{i<j} d(z_i, z_j)`. -/
theorem defect_eq (hd : IsPseudometric d) {v : V} {z : Fin 3 → V} (hz : Function.Injective z)
    (hv : ∀ i, z i ≠ v) :
    defect d (insert v (univ.image z)) =
      4 - (∑ i, d (z i) v + (d (z 0) (z 1) + d (z 0) (z 2) + d (z 1) (z 2))) := by
  unfold defect
  rw [card_insert_image hz hv, sum_insert_image hz hv]
  simp only [sum_insert_image hz hv, Fin.sum_univ_three, hd.1]
  have s0 := hd.2.1 v (z 0)
  have s1 := hd.2.1 v (z 1)
  have s2 := hd.2.1 v (z 2)
  have s3 := hd.2.1 (z 1) (z 0)
  have s4 := hd.2.1 (z 2) (z 0)
  have s5 := hd.2.1 (z 2) (z 1)
  push_cast
  linarith

end Sets

section Capacity

variable {V : Type*} [Fintype V] {d : V → V → ℝ}

theorem sum_comb [DecidableEq V] {J : Type*} [Fintype J] (c : J → ℝ) (z : J → V) (g : V → ℝ) :
    ∑ u, (∑ j, c j * (if u = z j then 1 else 0)) * g u = ∑ j, c j * g (z j) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.sum_ite_eq']

theorem qf_comb [DecidableEq V] {J : Type*} [Fintype J] (c : J → ℝ) (z : J → V) :
    Cap.qf d (fun u => ∑ j, c j * (if u = z j then 1 else 0)) = ∑ j, ∑ l, c j * c l * d (z j) (z l) := by
  unfold Cap.qf
  have h1 : ∀ u, ∑ w, (∑ j, c j * (if u = z j then 1 else 0)) * (∑ l, c l * (if w = z l then 1 else 0)) *
      d u w = (∑ j, c j * (if u = z j then 1 else 0)) * ∑ l, c l * d u (z l) := by
    intro u
    rw [← sum_comb c z (fun w => d u w), Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp only [h1]
  rw [sum_comb c z (fun u => ∑ l, c l * d u (z l))]
  simp only [Finset.mul_sum, mul_assoc]

theorem comb_mem_simplex [DecidableEq V] {J : Type*} [Fintype J] (c : J → ℝ) (z : J → V)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1) :
    (fun u => ∑ j, c j * (if u = z j then 1 else 0)) ∈ simplex V := by
  refine ⟨fun u => Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (by split_ifs <;> norm_num), ?_⟩
  have h := sum_comb c z (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, hs]

/-- **The capacity test** with weights `1/4` at `v` and `1/8` at the six points `f a`:
`(∑_a d(f a, v))/8 + (∑_{a,b} d(f a, f b))/32 ≤ Cq(d)`. -/
theorem capacity_test [DecidableEq V] (hd : IsPseudometric d) (v : V) (f : Six → V) :
    (∑ a, d (f a) v) / 8 + (∑ a, ∑ b, d (f a) (f b)) / 32 ≤ capacity d := by
  let zz : Option Six → V := fun o => o.elim v f
  let cc : Option Six → ℝ := fun o => o.elim (1 / 4) (fun _ => 1 / 8)
  have hc : ∀ o, 0 ≤ cc o := by rintro (_ | _) <;> norm_num [cc]
  have hs : ∑ o, cc o = 1 := by
    rw [Fintype.sum_option]
    simp only [cc, Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hsym : ∑ b, d v (f b) = ∑ a, d (f a) v := Finset.sum_congr rfl fun b _ => hd.2.1 _ _
  have hq : Cap.qf d (fun u => ∑ j, cc j * (if u = zz j then 1 else 0)) =
      (∑ a, d (f a) v) / 16 + (∑ a, ∑ b, d (f a) (f b)) / 64 := by
    rw [qf_comb]
    simp only [Fintype.sum_option, zz, cc, Option.elim, hd.1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsym]
    ring
  have h := Cap.two_qf_le_capacity d (comb_mem_simplex cc zz hc hs)
  rw [hq] at h
  linarith

end Capacity

/-- `∑_{a,b} d₆(a, b) = 2(S_AA + S_BB + S_AB)` for a six-point pseudometric. -/
theorem sum_six_six {d : Six → Six → ℝ} (hd : IsPseudometric d) :
    ∑ a, ∑ b, d a b = 2 * (SAA d + SBB d + SAB d) := by
  have hs := hd.2.1
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, hd.1, SAA, SBB, SAB, Dm]
  linarith [hs (Sum.inl 1) (Sum.inl 0), hs (Sum.inl 2) (Sum.inl 0), hs (Sum.inl 2) (Sum.inl 1),
    hs (Sum.inr 1) (Sum.inr 0), hs (Sum.inr 2) (Sum.inr 0), hs (Sum.inr 2) (Sum.inr 1),
    hs (Sum.inr 0) (Sum.inl 0), hs (Sum.inr 0) (Sum.inl 1), hs (Sum.inr 0) (Sum.inl 2),
    hs (Sum.inr 1) (Sum.inl 0), hs (Sum.inr 1) (Sum.inl 1), hs (Sum.inr 1) (Sum.inl 2),
    hs (Sum.inr 2) (Sum.inl 0), hs (Sum.inr 2) (Sum.inl 1), hs (Sum.inr 2) (Sum.inl 2)]

/-- Lemma 3.2 for `K = {v, z₀, z₁, z₂}` (`s = 4`): `0 ≤ δ_K`, `r_K(v) ≤ 2 + √δ_K`, and
`r_K(v) ≥ 2 − √δ_K` if `δ_K ≤ 1/4`. -/
theorem kkt_bounds (hkkt : stmt_lem_ks_kkt) {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {v : V} {z : Fin 3 → V} (hz : Function.Injective z)
    (hv : ∀ i, z i ≠ v) :
    0 ≤ defect d (insert v (univ.image z)) ∧
      ∑ i, d (z i) v ≤ 2 + Real.sqrt (defect d (insert v (univ.image z))) ∧
      (defect d (insert v (univ.image z)) ≤ 1 / 4 →
        2 - Real.sqrt (defect d (insert v (univ.image z))) ≤ ∑ i, d (z i) v) := by
  have hcard := card_insert_image hz hv
  obtain ⟨h0, hup, hlo, -⟩ := hkkt V d hd hcap 4 (insert v (univ.image z)) (by norm_num) hcard
  have hδ : ((4 : ℕ) : ℝ) ^ 2 / 4 - (∑ u ∈ insert v (univ.image z), ∑ w ∈ insert v (univ.image z), d u w) / 2 =
      defect d (insert v (univ.image z)) := by
    unfold defect
    rw [hcard]
  have hr : ∑ u ∈ insert v (univ.image z), d u v = ∑ i, d (z i) v := by
    rw [sum_insert_image hz hv, hd.1, zero_add]
  rw [hδ] at h0 hup hlo
  refine ⟨h0, ?_, fun h => ?_⟩
  · have := hup v
    rw [hr] at this
    push_cast at this
    linarith
  · have := hlo h v (mem_insert_self _ _)
    rw [hr] at this
    push_cast at this
    linarith

end Bowtie

open Bowtie

/-- **Theorem 5.1** (linear `K_4`-bowtie stability), relative to Theorem 3.1 and Lemma 3.2. -/
theorem thm_bowtie_of (hsix : stmt_thm_sixpt) (hkkt : stmt_lem_ks_kkt) : stmt_thm_bowtie := by
  intro V _ _ d hd hP hcap v x y hx hy hxy hxv hyv δ Pmin
  obtain ⟨σ, hσ⟩ := Finite.exists_min (fun p : Equiv.Perm (Fin 3) => ∑ i, d (x i) (y (p i)))
  have hPmin : Pmin = ∑ i, d (x i) (y (σ i)) :=
    le_antisymm (ciInf_le (Finite.bddBelow_range _) σ) (le_ciInf hσ)
  set y' : Fin 3 → V := fun k => y (σ k) with hy'
  have hy'inj : Function.Injective y' := hy.comp σ.injective
  have hy'v : ∀ k, y' k ≠ v := fun k => hyv _
  have himg : univ.image y' = univ.image y := by
    ext u
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨σ k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨σ.symm k, by simp [hy']⟩
  let f : Six → V := Sum.elim x y'
  let d6 : Six → Six → ℝ := fun a b => d (f a) (f b)
  have hd6 : IsPseudometric d6 := ⟨fun _ => hd.1 _, fun _ _ => hd.2.1 _ _, fun _ _ _ => hd.2.2 _ _ _⟩
  have hP6 : IsPtolemaic d6 := fun _ _ _ _ => hP _ _ _ _
  have hperm : ∀ p : Equiv.Perm (Fin 3), Pperm d6 p = ∑ i, d (x i) (y ((σ * p) i)) := fun p => rfl
  have hPP : Pmin = Pperm d6 1 := by rw [hPmin, hperm, mul_one]
  have hmin6 : ∀ p, Pperm d6 1 ≤ Pperm d6 p := fun p => by
    rw [← hPP, hPmin, hperm]
    exact hσ (σ * p)
  -- defects and Lemma 3.2
  have hδ₁ := defect_eq hd hx hxv
  have hδ₂ := defect_eq hd hy'inj hy'v
  rw [himg] at hδ₂
  obtain ⟨h0₁, hup₁, hlo₁⟩ := kkt_bounds hkkt hd hcap hx hxv
  obtain ⟨h0₂, hup₂, hlo₂⟩ := kkt_bounds hkkt hd hcap hy'inj hy'v
  rw [himg] at h0₂ hup₂ hlo₂
  set δ₁ := defect d (insert v (univ.image x)) with hδ₁def
  set δ₂ := defect d (insert v (univ.image y)) with hδ₂def
  -- the six-point quantities
  have hA : SAA d6 = d (x 0) (x 1) + d (x 0) (x 2) + d (x 1) (x 2) := rfl
  have hB : SBB d6 = d (y' 0) (y' 1) + d (y' 0) (y' 2) + d (y' 1) (y' 2) := rfl
  -- the testing bound
  have hct := (capacity_test hd v f).trans hcap
  have hsum1 : ∑ a, d (f a) v = ∑ i, d (x i) v + ∑ k, d (y' k) v := Fintype.sum_sum_type _
  have hsum2 : ∑ a, ∑ b, d (f a) (f b) = 2 * (SAA d6 + SBB d6 + SAB d6) := sum_six_six hd6
  rw [hsum1, hsum2] at hct
  have hlin : SAB d6 - SAA d6 - SBB d6 ≤ 2 * (δ₁ + δ₂) := by linarith
  have hAlo : 2 - δ₁ - Real.sqrt δ₁ ≤ SAA d6 := by linarith
  have hBlo : 2 - δ₂ - Real.sqrt δ₂ ≤ SBB d6 := by linarith
  have hAhi : δ₁ ≤ 1 / 4 → SAA d6 ≤ 2 - δ₁ + Real.sqrt δ₁ := fun h => by linarith [hlo₁ h]
  have hBhi : δ₂ ≤ 1 / 4 → SBB d6 ≤ 2 - δ₂ + Real.sqrt δ₂ := fun h => by linarith [hlo₂ h]
  have hglob := ((hsix.2.2.2.1 d6 hd6 hP6 hmin6).1)
  have hP3 : Pperm d6 1 ≤ 3 := by
    rw [← hPP, hPmin, Fin.sum_univ_three]
    linarith [(Cap.le_capacity hd (x 0) (y (σ 0))).trans hcap, (Cap.le_capacity hd (x 1) (y (σ 1))).trans hcap,
      (Cap.le_capacity hd (x 2) (y (σ 2))).trans hcap]
  have hP0 : 0 ≤ Pperm d6 1 := Pperm_one_nonneg hd6
  have hAB := sixpt_le hd6 hP6 hmin6
  have hconv : 0 < Pperm d6 1 → 2 * (δ₁ + δ₂) < SAB d6 →
      Pperm d6 1 * (1 / 2 - Pperm d6 1 / ((SAB d6 - 2 * (δ₁ + δ₂)) / 2)) ≤ SAB d6 - SAA d6 - SBB d6 := by
    intro hpos h2
    have hL : ∀ m, oddSum d6 m ≤ (SAB d6 + 2 * (δ₁ + δ₂)) / 2 := fun m => by
      have := oddSum_add_le hd6 m
      linarith [this.1, this.2]
    have h := sixpt_conv hd6 hP6 hmin6 hpos hL (by linarith)
    rwa [show SAB d6 - (SAB d6 + 2 * (δ₁ + δ₂)) / 2 = (SAB d6 - 2 * (δ₁ + δ₂)) / 2 by ring] at h
  have hs₁ := Real.sqrt_nonneg δ₁
  have hs₂ := Real.sqrt_nonneg δ₂
  have hs₁sq : Real.sqrt δ₁ ^ 2 = δ₁ := Real.sq_sqrt h0₁
  have hs₂sq : Real.sqrt δ₂ ^ 2 = δ₂ := Real.sq_sqrt h0₂
  have part1 := part1_core hs₁ hs₂ hs₁sq hs₂sq hAlo hBlo hAhi hBhi hlin hglob hP3
  obtain ⟨-, -, hr99, -⟩ := sqrt_two_facts
  have hr99' : Real.sqrt 2 < 99 / 70 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hδ0 : 0 ≤ δ₁ + δ₂ := add_nonneg h0₁ h0₂
  show Pmin ≤ 11 / 4 * (3 + 2 * Real.sqrt 2) * (δ₁ + δ₂) ∧ _
  rw [hPP]
  refine ⟨part1, ?_, ?_, fun hpos => ⟨?_, ?_⟩, fun hsmall => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hδ0
  · exact mul_le_mul_of_nonneg_right (by norm_num) hδ0
  · exact mul_lt_mul_of_pos_right (by linarith) hpos
  · exact mul_lt_mul_of_pos_right (by norm_num) hpos
  · exact part2_core hs₁ hs₂ hs₁sq hs₂sq hAlo hBlo hAhi hBhi hlin hglob hP0 hsmall hAB hconv

end PtolCAT0
