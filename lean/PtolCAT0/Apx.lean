import PtolCAT0.ApxStep1
import PtolCAT0.S4Cut
import PtolCAT0.SDPBound
/-!
# Theorem 5.5(1): the anchored linear defect bound, assembly

Let `d` be Ptolemaic with `Cq(d) ≤ 1`. By the clique decomposition, `4t − ∑_E d = ∑_a δ_{K_a}` with all `δ ≥ 0`
(`defect_sum`). If every gadget copy has total defect `> 1/14400`, the `10m` distinct cliques of the copies already
contribute `> m/14400`. Otherwise Step 1 labels the `Q_0` of some copy, and Step 2 (`ApxStep2Stmt`) shows that
`π(v) = [d(v, z₀) ≥ 1/2]` splits every clique of defect `≤ 1/25` evenly; the remaining cliques, at least `β_4` of
them, each have defect `> 1/25` (`core`). Finally a nonzero Ptolemaic pseudometric rescaled by its capacity has
capacity `≤ 1`, so `∑_E d ≤ (4t − min(β_4/25, m/14400)) Cq(d)`, and `κ_P(G) ≤ 4t − min(β_4/25, m/14400)`
(`thm_apx_1_of`).
-/

namespace PtolCAT0

open Finset

/-- Step 2 of Theorem 5.5(1): the anchor `z₀` splits every clique of small defect evenly. -/
def ApxStep2Stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → V → ℝ), IsPseudometric d → IsPtolemaic d → capacity d ≤ 1 →
    ∀ z₀ z₀' z₁ z₁' : V, (z₀ ≠ z₀' ∧ z₀ ≠ z₁ ∧ z₀ ≠ z₁' ∧ z₀' ≠ z₁ ∧ z₀' ≠ z₁' ∧ z₁ ≠ z₁') →
      defect d {z₀, z₀', z₁, z₁'} ≤ 1 / 14400 → d z₀ z₀' ≤ 1 / 720 → d z₁ z₁' ≤ 13 / 720 →
        1 - 7 / 720 ≤ d z₀ z₁ → ∀ Q : Finset V, Q.card = 4 → defect d Q ≤ 1 / 25 →
          (Q.filter fun v => (1 : ℝ) / 2 ≤ d v z₀).card = 2

namespace Apx

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `4t − ∑_E d = ∑_a δ_{K_a}`. -/
theorem defect_sum {d : V → V → ℝ} (hd : IsPseudometric d) {t : ℕ} {K : Fin t → Finset V}
    (hK : IsCliqueDecomp G 4 t K) : 4 * (t : ℝ) - edgeSum G d = ∑ a, defect d (K a) := by
  rw [S4.edgeSum_decomp hK d hd.1]
  have e : ∀ a, defect d (K a) = 4 - (∑ u ∈ K a, ∑ v ∈ K a, d u v) / 2 := by
    intro a
    unfold defect
    rw [(hK.1 a).1]
    norm_num
  rw [sum_congr rfl fun a _ => e a, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_div]
  ring

/-- **The core bound** for a Ptolemaic pseudometric with `Cq(d) ≤ 1`. -/
theorem core (hA : GadgetNoColor) (hB : GadgetLip) (hS : ApxStep2Stmt) {t : ℕ} {K : Fin t → Finset V}
    (hK : IsCliqueDecomp G 4 t K) {m : ℕ} (φ : Fin m → GadgetV → V) (c : Fin m → (ZMod 3 × ZMod 3) ⊕ Unit → Fin t)
    (hφ : ∀ r, Function.Injective (φ r)) (hcK : ∀ r q, K (c r q) = (gadgetClique q).image (φ r))
    (hc : ∀ r r' q q', (r, q) ≠ (r', q') → c r q ≠ c r' q')
    {d : V → V → ℝ} (hd : IsPseudometric d) (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) :
    min ((beta4 K : ℝ) / 25) ((m : ℝ) / 14400) ≤ 4 * t - edgeSum G d := by
  rw [defect_sum hd hK]
  have hnn : ∀ a, 0 ≤ defect d (K a) := fun a => defect_nonneg hd hcap (hK.1 a).1
  by_cases hcase : ∃ r, ∑ q, defect d ((gadgetClique q).image (φ r)) ≤ 1 / 14400
  · obtain ⟨r, hr⟩ := hcase
    obtain ⟨z₀, z₀', z₁, z₁', hne, hQ0, h1, h2, h3⟩ := step1 hA hB hd hP hcap (φ r) (hφ r) hr
    refine (min_le_left _ _).trans ?_
    let p : V → Bool := fun v => decide ((1 : ℝ) / 2 ≤ d v z₀)
    have hbeta : beta4 K ≤ (univ.filter fun a => ((K a).filter fun v => p v = true).card ≠ 2).card :=
      Nat.sInf_le ⟨p, rfl⟩
    have hsub : (univ.filter fun a => ((K a).filter fun v => p v = true).card ≠ 2) ⊆
        univ.filter fun a => 1 / 25 < defect d (K a) := by
      intro a ha
      rw [mem_filter] at ha ⊢
      refine ⟨mem_univ a, not_le.mp fun hle => ha.2 ?_⟩
      have h := hS V d hd hP hcap z₀ z₀' z₁ z₁' hne hQ0 h1 h2 h3 (K a) (hK.1 a).1 hle
      rw [← h]
      congr 1
    have hcard := card_le_card hsub
    have hlow : ((univ.filter fun a => 1 / 25 < defect d (K a)).card : ℝ) * (1 / 25) ≤
        ∑ a ∈ univ.filter (fun a => 1 / 25 < defect d (K a)), defect d (K a) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun a ha => (mem_filter.mp ha).2.le
    have hsub2 : ∑ a ∈ univ.filter (fun a => 1 / 25 < defect d (K a)), defect d (K a) ≤ ∑ a, defect d (K a) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => hnn a
    have hb : (beta4 K : ℝ) ≤ ((univ.filter fun a => 1 / 25 < defect d (K a)).card : ℝ) := by
      exact_mod_cast hbeta.trans hcard
    linarith
  · have hall : ∀ r, 1 / 14400 < ∑ q, defect d ((gadgetClique q).image (φ r)) :=
      fun r => not_le.mp fun h => hcase ⟨r, h⟩
    refine (min_le_right _ _).trans ?_
    have hinj : Set.InjOn (fun x : Fin m × ((ZMod 3 × ZMod 3) ⊕ Unit) => c x.1 x.2)
        ↑(univ : Finset (Fin m × ((ZMod 3 × ZMod 3) ⊕ Unit))) := by
      intro x _ y _ hxy
      by_contra hne
      exact hc x.1 y.1 x.2 y.2 hne hxy
    have e1 : ∑ x ∈ (univ : Finset (Fin m × ((ZMod 3 × ZMod 3) ⊕ Unit))).image (fun x => c x.1 x.2),
        defect d (K x) = ∑ x : Fin m × ((ZMod 3 × ZMod 3) ⊕ Unit), defect d (K (c x.1 x.2)) :=
      sum_image hinj
    have e2 : ∑ x ∈ (univ : Finset (Fin m × ((ZMod 3 × ZMod 3) ⊕ Unit))).image (fun x => c x.1 x.2),
        defect d (K x) ≤ ∑ a, defect d (K a) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hnn a
    rw [e1, Fintype.sum_prod_type] at e2
    have e3 : ∑ r : Fin m, ∑ q, defect d (K (c r q)) = ∑ r : Fin m, ∑ q, defect d ((gadgetClique q).image (φ r)) :=
      sum_congr rfl fun r _ => sum_congr rfl fun q _ => by rw [hcK]
    have e4 : ∑ _r : Fin m, (1 / 14400 : ℝ) ≤ ∑ r : Fin m, ∑ q, defect d ((gadgetClique q).image (φ r)) :=
      sum_le_sum fun r _ => (hall r).le
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e4
    linarith

end Apx

open Apx in
/-- **Theorem 5.5(1)** from the gadget lemmas and Step 2. -/
theorem thm_apx_1_of (hA : GadgetNoColor) (hB : GadgetLip) (hS : ApxStep2Stmt) : stmt_thm_apx_1 := by
  intro V _ _ G _ t K m φ c ht hK hm hφ hcK hc
  have hcore : ∀ d : V → V → ℝ, IsPseudometric d → IsPtolemaic d → capacity d ≤ 1 →
      min ((beta4 K : ℝ) / 25) ((m : ℝ) / 14400) ≤ 4 * t - edgeSum G d :=
    fun d hd hP hcap => core hA hB hS hK φ c hφ hcK hc hd hP hcap
  obtain ⟨u, -⟩ := card_pos.mp (by rw [(hK.1 ⟨0, ht⟩).1]; norm_num : 0 < (K ⟨0, ht⟩).card)
  have : Nonempty V := ⟨u⟩
  have hzero : capacity (fun _ _ : V => (0 : ℝ)) ≤ 1 :=
    Cap.capacity_le _ fun l _ => by simp [Cap.qf]
  have h0 := hcore (fun _ _ => 0) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by norm_num⟩
    (fun _ _ _ _ => by norm_num) hzero
  have hE0 : edgeSum G (fun _ _ : V => (0 : ℝ)) = 0 := by simp [edgeSum]
  rw [hE0, sub_zero] at h0
  have hk : kappaP G ≤ 4 * t - min ((beta4 K : ℝ) / 25) ((m : ℝ) / 14400) := by
    refine Cap.kappaOf_le G (by linarith) fun d hd hP hne => ?_
    have hc0 := Cap.capacity_pos hd hne
    have hd' : IsPseudometric fun u v => d u v / capacity d := by
      refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩
      · show d x x / capacity d = 0
        rw [hd.1, zero_div]
      · show d x y / capacity d = d y x / capacity d
        rw [hd.2.1]
      · show d x z / capacity d ≤ d x y / capacity d + d y z / capacity d
        rw [← add_div]
        exact div_le_div_of_nonneg_right (hd.2.2 x y z) hc0.le
    have hP' : IsPtolemaic fun u v => d u v / capacity d := by
      intro a b c' e
      show d a b / capacity d * (d c' e / capacity d) ≤
        d a c' / capacity d * (d b e / capacity d) + d a e / capacity d * (d b c' / capacity d)
      have h := hP a b c' e
      have hc2 : 0 < capacity d * capacity d := mul_pos hc0 hc0
      have e1 : d a b / capacity d * (d c' e / capacity d) = d a b * d c' e / (capacity d * capacity d) := by
        rw [div_mul_div_comm]
      have e2 : d a c' / capacity d * (d b e / capacity d) + d a e / capacity d * (d b c' / capacity d) =
          (d a c' * d b e + d a e * d b c') / (capacity d * capacity d) := by
        rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h hc2.le
    have hcap' : capacity (fun u v => d u v / capacity d) ≤ 1 := by
      refine Cap.capacity_le _ fun l hl => ?_
      have h2 := Cap.two_qf_le_capacity d hl
      have e : Cap.qf (fun u v => d u v / capacity d) l = Cap.qf d l / capacity d := by
        unfold Cap.qf
        rw [sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_div]
        refine sum_congr rfl fun y _ => ?_
        show l x * l y * (d x y / capacity d) = l x * l y * d x y / capacity d
        ring
      rw [e, mul_div_assoc', div_le_one hc0]
      exact h2
    have h := hcore _ hd' hP' hcap'
    rw [SDP.edgeSum_div] at h
    have h3 : edgeSum G d / capacity d ≤ 4 * t - min ((beta4 K : ℝ) / 25) ((m : ℝ) / 14400) := by linarith
    rwa [div_le_iff₀ hc0] at h3
  linarith

end PtolCAT0
