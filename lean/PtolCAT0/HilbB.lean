import PtolCAT0.HilbA
import PtolCAT0.S4Max
import PtolCAT0.Schoenberg
import PtolCAT0.SntKs1
import PtolCAT0.SntKsL
import PtolCAT0.Hierarchy

/-!
# Theorem 4.2(2), (iii) ⇔ (i): `κ_Hilb(G) = (s²/4) t` iff `L(G) = (s²/4) t` (`thm_sntks_hilb`)

This follows the pattern of `S4Max`, with the Hilbert condition in place of the Ptolemaic one.
* Let `normSetH` be the set of pseudometrics `d` with `d²` conditionally negative definite and `2λᵀDλ ≤ 1` on
  `Δ_V`. It is closed and lies in `[0, 1]^{V×V}`, so it is compact, and `∑_E d` attains its maximum on it at some
  `d₀` (`exists_maxH`).
* Every nonzero Hilbert-embeddable `d` has `d²` conditionally negative definite (`Schoen.sq_cnd_of_hilbert`). Its
  rescaling `d / Cq(d)` lies in `normSetH`, so `κ_Hilb(G) ≤ ∑_E d₀` (`kappaHilb_le`).
* (iii) ⇒ (i):
  - If `κ_Hilb(G) = (s²/4) t`, then `∑_E d₀ ≥ (s²/4) t`, while `Cq(d₀) ≤ 1` and
    `∑_E d₀ / Cq(d₀) ≤ κ_m(G) ≤ (s²/4) t` (Lemma 1.1). Hence `∑_E d₀ = (s²/4) t Cq(d₀)`.
  - By Schoenberg (`Schoen.hilbert_of_sq_cnd`), `d₀ = dist ∘ f` for some `f : V → ℝ^m`. The space `ℝ^m` has strict
    negative type (`lem_snt_hilb`), so Theorem 4.2(1) (`thm_sntks_1`) makes every point of `f(V)` occur with the same
    multiplicity `1 ≤ k ≤ ⌊s/2⌋` in every clique.
  - Indexing `f(V)` by `Fin r` gives (v), and Theorem 4.2(2) (`thm_sntks_L`) gives `L(G) = (s²/4) t`.
* (i) ⇒ (iii): `L ≤ κ_Hilb ≤ κ_m ≤ (s²/4) t` (Lemma 1.1).
-/

namespace PtolCAT0
namespace Hilb

open Finset CapQ Diam1

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Pseudometrics with `d²` conditionally negative definite and `2λᵀDλ ≤ 1` on `Δ_V`. -/
def normSetH (V : Type) [Fintype V] : Set (V → V → ℝ) :=
  {d | IsPseudometric d ∧ (∀ w : V → ℝ, ∑ v, w v = 0 → ∑ u, ∑ v, w u * w v * d u v ^ 2 ≤ 0) ∧
    ∀ l ∈ simplex V, 2 * ∑ u, ∑ v, l u * l v * d u v ≤ 1}

omit [Fintype V] [DecidableEq V] in
theorem ceval (u v : V) : Continuous fun d : V → V → ℝ => d u v :=
  (continuous_apply v).comp (continuous_apply u)

omit [DecidableEq V] in
theorem mem_normSetH_le_one {d : V → V → ℝ} (hd : d ∈ normSetH V) (u v : V) : d u v ≤ 1 :=
  (Cap.le_capacity hd.1 u v).trans (capacity_le_of zero_le_one hd.2.2)

omit [DecidableEq V] in
theorem isClosed_normSetH : IsClosed (normSetH V) := by
  have h1 : IsClosed {d : V → V → ℝ | ∀ x, d x x = 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (ceval x x) continuous_const
  have h2 : IsClosed {d : V → V → ℝ | ∀ x y, d x y = d y x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (ceval x y) (ceval y x)
  have h3 : IsClosed {d : V → V → ℝ | ∀ x y z, d x z ≤ d x y + d y z} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_le (ceval x z) ((ceval x y).add (ceval y z))
  have h4 : IsClosed {d : V → V → ℝ | ∀ w : V → ℝ, ∑ v, w v = 0 → ∑ u, ∑ v, w u * w v * d u v ^ 2 ≤ 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
        continuous_const.mul ((ceval u v).pow 2)) continuous_const
  have h5 : IsClosed {d : V → V → ℝ | ∀ l ∈ simplex V, 2 * ∑ u, ∑ v, l u * l v * d u v ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
        continuous_const.mul (ceval u v))) continuous_const
  have e : normSetH V = {d : V → V → ℝ | ∀ x, d x x = 0} ∩ {d | ∀ x y, d x y = d y x} ∩
      {d | ∀ x y z, d x z ≤ d x y + d y z} ∩
      {d | ∀ w : V → ℝ, ∑ v, w v = 0 → ∑ u, ∑ v, w u * w v * d u v ^ 2 ≤ 0} ∩
      {d | ∀ l ∈ simplex V, 2 * ∑ u, ∑ v, l u * l v * d u v ≤ 1} :=
    Set.ext fun d => ⟨fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩,
      fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨⟨h1, h2, h3⟩, h4, h5⟩⟩
  rw [e]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

omit [DecidableEq V] in
theorem isCompact_normSetH : IsCompact (normSetH V) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : V => Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_normSetH ?_
  intro d hd u _ v _
  exact ⟨pseudometric_nonneg hd.1 u v, mem_normSetH_le_one hd u v⟩

omit [DecidableEq V] in
theorem zero_mem_normSetH : (fun _ _ => (0 : ℝ)) ∈ normSetH V :=
  ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by norm_num⟩, fun _ _ => by simp, fun _ _ => by simp⟩

theorem exists_maxH (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ d ∈ normSetH V, ∀ d' ∈ normSetH V, edgeSum G d' ≤ edgeSum G d := by
  obtain ⟨d, hd, hmax⟩ :=
    isCompact_normSetH.exists_isMaxOn ⟨_, zero_mem_normSetH⟩ (S4.continuous_edgeSum G).continuousOn
  exact ⟨d, hd, fun d' hd' => isMaxOn_iff.mp hmax d' hd'⟩

omit [DecidableEq V] in
theorem normalize_memH {d : V → V → ℝ} (hd : IsPseudometric d)
    (hcnd : ∀ w : V → ℝ, ∑ v, w v = 0 → ∑ u, ∑ v, w u * w v * d u v ^ 2 ≤ 0) (hc : 0 < capacity d) :
    (fun u v => d u v / capacity d) ∈ normSetH V := by
  refine ⟨⟨fun x => by simp [hd.1 x], fun x y => by simp only [hd.2.1 x y], fun x y z => ?_⟩, fun w hw => ?_,
    fun l hl => ?_⟩
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (hd.2.2 x y z) hc.le
  · have e : ∑ u, ∑ v, w u * w v * (d u v / capacity d) ^ 2 =
        (∑ u, ∑ v, w u * w v * d u v ^ 2) / capacity d ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [div_pow]
      ring
    simp only
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg (hcnd w hw) (sq_nonneg _)
  · have e : ∑ u, ∑ v, l u * l v * (d u v / capacity d) = (∑ u, ∑ v, l u * l v * d u v) / capacity d := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    simp only
    rw [e, mul_div_assoc', div_le_one hc]
    exact two_quad_le_capacity d hl

/-- `κ_Hilb(G) ≤ ∑_E d₀` for a maximizer `d₀` of `∑_E` on `normSetH`. -/
theorem kappaHilb_le (G : SimpleGraph V) [DecidableRel G.Adj] {d₀ : V → V → ℝ}
    (hmax : ∀ d ∈ normSetH V, edgeSum G d ≤ edgeSum G d₀) : kappaHilb G ≤ edgeSum G d₀ := by
  have h0 : 0 ≤ edgeSum G d₀ := by
    have := hmax _ zero_mem_normSetH
    rwa [S4.edgeSum_zero] at this
  unfold kappaHilb kappaOf
  split_ifs
  · exact h0
  · refine Real.sSup_le ?_ h0
    rintro r ⟨d, hd, hH, hne, rfl⟩
    have hc := S4.capacity_pos hd hne
    have hcnd := fun (w : V → ℝ) (hw : ∑ v, w v = 0) => Schoen.sq_cnd_of_hilbert hH hw
    have := hmax _ (normalize_memH hd hcnd hc)
    rwa [S4.edgeSum_div] at this

end Hilb

/-- **Theorem 4.2(2)** (`thm:sntks`), (iii) ⇔ (i): `κ_Hilb(G) = (s²/4) t` iff `L(G) = (s²/4) t`. -/
theorem thm_sntks_hilb : stmt_thm_sntks_hilb := by
  intro V _ _ G _ s t K hs ht hdec hnbr
  classical
  have hch := lem_hierarchy_core V G
  have hkm : kappaM G ≤ (s : ℝ) ^ 2 / 4 * t := (hch.2.2.2.2.2.2 s t K hs ht hdec).2
  have hLH := hch.2.1
  have hHPn := hch.2.2.1
  have hPnP := hch.2.2.2.1
  have hPM := hch.2.2.2.2.1
  constructor
  · intro hH
    obtain ⟨d₀, hd₀, hmax⟩ := Hilb.exists_maxH G
    have hle := Hilb.kappaHilb_le G hmax
    have hs0 : (0 : ℝ) < (s : ℝ) ^ 2 / 4 := by
      have : (2 : ℝ) ≤ s := by exact_mod_cast hs
      positivity
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    have hX0 : (0 : ℝ) < (s : ℝ) ^ 2 / 4 * t := mul_pos hs0 ht0
    have hE : (s : ℝ) ^ 2 / 4 * t ≤ edgeSum G d₀ := hH ▸ hle
    have hne : d₀ ≠ 0 := by
      intro h
      have h0 : edgeSum G d₀ = 0 := by
        rw [h]
        exact S4.edgeSum_zero G
      linarith
    have hcap1 : capacity d₀ ≤ 1 := CapQ.capacity_le_of zero_le_one hd₀.2.2
    have hcap0 : 0 < capacity d₀ := S4.capacity_pos hd₀.1 hne
    let a₀ : Fin t := ⟨0, ht⟩
    have hKa₀ : (K a₀).card = s := (hdec.1 a₀).1
    have hV2 : 2 ≤ Fintype.card V := by
      have := Finset.card_le_univ (K a₀)
      omega
    have hratio : edgeSum G d₀ / capacity d₀ ≤ kappaM G := Cap.le_kappaOf G hV2 hd₀.1 trivial hne
    have h1 : edgeSum G d₀ ≤ (s : ℝ) ^ 2 / 4 * t * capacity d₀ := by
      rw [div_le_iff₀ hcap0] at hratio
      nlinarith
    have hXc : (s : ℝ) ^ 2 / 4 * t * capacity d₀ ≤ (s : ℝ) ^ 2 / 4 * t := mul_le_of_le_one_right hX0.le hcap1
    have heq : edgeSum G d₀ = (s : ℝ) ^ 2 / 4 * t * capacity d₀ := by linarith
    -- the embedding
    obtain ⟨w₀, -⟩ := Finset.card_pos.mp (by omega : 0 < (K a₀).card)
    obtain ⟨m, f, hf⟩ := Schoen.hilbert_of_sq_cnd hd₀.1 w₀ hd₀.2.1
    have hd₀f : d₀ = fun u v => dist (f u) (f v) := funext fun u => funext fun v => hf u v
    rw [hd₀f] at heq hne
    have hfne : ∃ u v, f u ≠ f v := by
      by_contra hc
      push Not at hc
      apply hne
      funext u v
      simp [hc u v]
    obtain ⟨hmult, hbd⟩ := thm_sntks_1 V G s t K hs ht hdec hnbr (EuclideanSpace ℝ (Fin m))
      (lem_snt_hilb _) f hfne heq
    -- indexing `f(V)` by `Fin r`
    let P : Finset (EuclideanSpace ℝ (Fin m)) := Finset.univ.image f
    let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
    let φ : V → Fin (Fintype.card P) := fun v => e ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩
    let k : Fin (Fintype.card P) → ℕ := fun i =>
      ((K a₀).filter fun v => f v = (e.symm i : EuclideanSpace ℝ (Fin m))).card
    have hφ : ∀ v i, φ v = i ↔ f v = (e.symm i : EuclideanSpace ℝ (Fin m)) := by
      intro v i
      simp only [φ, ← Equiv.eq_symm_apply, Subtype.ext_iff]
    have hprof : ∀ a i, ((K a).filter fun v => φ v = i).card = k i := by
      intro a i
      rw [Finset.filter_congr (fun v _ => hφ v i)]
      exact hmult a a₀ _
    have hk : ∀ i, 1 ≤ k i ∧ k i ≤ s / 2 := by
      intro i
      have hmem : (e.symm i : EuclideanSpace ℝ (Fin m)) ∈ P := (e.symm i).2
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
      have hb := hbd a₀ v
      show 1 ≤ ((K a₀).filter fun u => f u = (e.symm i : EuclideanSpace ℝ (Fin m))).card ∧
        ((K a₀).filter fun u => f u = (e.symm i : EuclideanSpace ℝ (Fin m))).card ≤ s / 2
      rw [← hv]
      exact hb
    have hr2 : 2 ≤ Fintype.card P := by
      rw [Fintype.card_coe]
      obtain ⟨u, v, huv⟩ := hfne
      exact Finset.one_lt_card.mpr ⟨f u, Finset.mem_image_of_mem f (Finset.mem_univ u), f v,
        Finset.mem_image_of_mem f (Finset.mem_univ v), huv⟩
    have hrs : Fintype.card P ≤ s := by
      have hcard : (K a₀).card = ∑ i, ((K a₀).filter fun v => φ v = i).card :=
        Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (φ v))
      rw [hKa₀] at hcard
      have hsum : ∑ _i : Fin (Fintype.card P), (1 : ℕ) ≤ ∑ i, ((K a₀).filter fun v => φ v = i).card :=
        Finset.sum_le_sum fun i _ => by rw [hprof a₀ i]; exact (hk i).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      omega
    exact (thm_sntks_L V G s t K hs ht hdec hnbr).1.mpr ⟨Fintype.card P, hr2, hrs, φ, k, hk, hprof⟩
  · intro hL
    have : (s : ℝ) ^ 2 / 4 * t ≤ kappaHilb G := hL ▸ hLH
    linarith

end PtolCAT0
