import PtolCAT0.SntKsReal

/-!
# Theorem 4.2(2): `L(G) = s²t/4` ⟺ (v) ⟺ (vi) (`main.tex` l.408–440)

* (i) ⇒ (v) (`v_of_i`): `L(G)` is attained by some `π : V → Fin 3`; its value `ω = s²t/4` is at most the ratio
  `∑_E d / Cq(d)` of a nonconstant map `g : V → ℝ²` with at most three values (`omega_realizes`), and this ratio is at
  most `κ_m(G) ≤ s²t/4`. Hence `∑_E d = (s²/4) t Cq(d)`; a metric space with at most three points has strict negative
  type, so part (1) (`profile_full`) gives the common profile of the points of `g(V)`, with multiplicities in
  `[1, ⌊s/2⌋]`; enumerate `g(V) ≅ Fin r`.
* (v) ⇒ (vi): `vi_of_v`; (vi) ⇒ (i): `tripodL_eq_of_profile`.
-/

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace SntKs

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Part (1) with the multiplicity bounds for every vertex. -/
theorem profile_full {s t : ℕ} {K : Fin t → Finset V} (hs : 2 ≤ s) (hK : IsCliqueDecomp G s t K)
    (hiso : ∀ v, ∃ u, G.Adj v u) {Y : Type*} [MetricSpace Y] [DecidableEq Y] (f : V → Y)
    (hsnt : ∀ w : Y → ℝ, ∑ y ∈ univ.image f, w y = 0 → (∃ y ∈ univ.image f, w y ≠ 0) →
      ∑ x ∈ univ.image f, ∑ y ∈ univ.image f, w x * w y * dist x y < 0)
    (hne : ∃ u v, f u ≠ f v)
    (heq : edgeSum G (fun u v => dist (f u) (f v)) =
      (s : ℝ) ^ 2 / 4 * t * capacity (fun u v => dist (f u) (f v))) :
    (∀ a b (y : Y), ((K a).filter fun v => f v = y).card = ((K b).filter fun v => f v = y).card) ∧
      ∀ a v, 1 ≤ ((K a).filter fun u => f u = f v).card ∧ ((K a).filter fun u => f u = f v).card ≤ s / 2 := by
  have hmain := profile_of_ratio G hs hK f hsnt hne heq
  refine ⟨hmain.1, fun a v => ?_⟩
  obtain ⟨u, hadj⟩ := hiso v
  obtain ⟨b, ⟨hvb, -⟩, -⟩ := hK.2 v u hadj
  rw [hmain.1 a b (f v)]
  refine ⟨Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvb, rfl⟩⟩, ?_⟩
  have := hmain.2 b v hvb
  omega

/-- **(i) ⇒ (v)**. -/
theorem v_of_i {s t : ℕ} {K : Fin t → Finset V} (hs : 2 ≤ s) (ht : 1 ≤ t) (hK : IsCliqueDecomp G s t K)
    (hiso : ∀ v, ∃ u, G.Adj v u) (hL : tripodL G = (s : ℝ) ^ 2 / 4 * t) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ s ∧ ∃ (φ : V → Fin r) (k : Fin r → ℕ), (∀ i, 1 ≤ k i ∧ k i ≤ s / 2) ∧
      ∀ a i, ((K a).filter fun v => φ v = i).card = k i := by
  classical
  obtain ⟨π, hπ⟩ := Set.Nonempty.csSup_mem (Set.range_nonempty
    (fun p : V → Fin 3 => omega (crossEdges G p 0 1) (crossEdges G p 0 2) (crossEdges G p 1 2)))
    (Set.finite_range _)
  have hπ' : omega (crossEdges G π 0 1) (crossEdges G π 0 2) (crossEdges G π 1 2) = tripodL G := hπ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hpos : 0 < omega (crossEdges G π 0 1) (crossEdges G π 0 2) (crossEdges G π 1 2) := by
    rw [hπ', hL]
    positivity
  obtain ⟨g, ⟨u₀, v₀, huv₀⟩, hcard, hratio⟩ := omega_realizes G π hpos
  rw [hπ', hL] at hratio
  have hd : IsPseudometric fun u v => dist (g u) (g v) :=
    ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  have hdne : (fun u v => dist (g u) (g v)) ≠ 0 := by
    intro h
    have h' := congrFun (congrFun h u₀) v₀
    simp only [Pi.zero_apply, dist_eq_zero] at h'
    exact huv₀ h'
  have hV : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨u₀, v₀, fun h => huv₀ (by rw [h])⟩⟩
  have hk := Cap.le_kappaOf G (M := fun _ => True) hV hd trivial hdne
  have hkm := SDP.kappaM_le G hs hK
  have hc := Cap.capacity_pos hd hdne
  have heq : edgeSum G (fun u v => dist (g u) (g v)) =
      (s : ℝ) ^ 2 / 4 * t * capacity (fun u v => dist (g u) (g v)) := by
    have h1 : edgeSum G (fun u v => dist (g u) (g v)) / capacity (fun u v => dist (g u) (g v)) =
        (s : ℝ) ^ 2 / 4 * t := le_antisymm (hk.trans hkm) hratio
    rw [div_eq_iff hc.ne'] at h1
    exact h1
  obtain ⟨hprof, hbd⟩ := profile_full G hs hK hiso g
    (fun w hw hw' => quad_neg_of_card_le_three _ hcard w hw hw') ⟨u₀, v₀, huv₀⟩ heq
  set T := univ.image g with hT
  let e := T.equivFin
  have hmem : ∀ v, g v ∈ T := fun v => Finset.mem_image_of_mem g (mem_univ v)
  have hφ : ∀ v i, e ⟨g v, hmem v⟩ = i ↔ g v = (e.symm i).1 := by
    intro v i
    rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
  have hk' : ∀ a i, ((K a).filter fun v => e ⟨g v, hmem v⟩ = i).card =
      ((K ⟨0, by omega⟩).filter fun v => g v = (e.symm i).1).card := by
    intro a i
    rw [Finset.filter_congr fun v _ => hφ v i]
    exact hprof a ⟨0, by omega⟩ _
  have hkb : ∀ i, 1 ≤ ((K ⟨0, by omega⟩).filter fun v => g v = (e.symm i).1).card ∧
      ((K ⟨0, by omega⟩).filter fun v => g v = (e.symm i).1).card ≤ s / 2 := by
    intro i
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (e.symm i).2
    rw [← hv]
    exact hbd ⟨0, by omega⟩ v
  have hsum := sum_profile G hK ht (fun v => e ⟨g v, hmem v⟩)
    (fun i => ((K ⟨0, by omega⟩).filter fun v => g v = (e.symm i).1).card) hk'
  refine ⟨T.card, ?_, ?_, fun v => e ⟨g v, hmem v⟩,
    fun i => ((K ⟨0, by omega⟩).filter fun v => g v = (e.symm i).1).card, hkb, hk'⟩
  · exact Finset.one_lt_card.mpr ⟨g u₀, hmem u₀, g v₀, hmem v₀, huv₀⟩
  · have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin T.card))) fun i _ => (hkb i).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega

end SntKs

open SntKs

/-- **Theorem 4.2(2)**: `L(G) = s²t/4` ⟺ (v) ⟺ (vi). -/
theorem thm_sntks_L : stmt_thm_sntks_L := by
  intro V _ _ G _ s t K hs ht hK hiso
  refine ⟨⟨fun hL => v_of_i G hs ht hK hiso hL, fun hv => ?_⟩, ⟨fun hL => ?_, fun hvi => ?_⟩⟩
  · obtain ⟨r, -, -, φ, k, hkb, hk⟩ := hv
    obtain ⟨π, m, hm, hπ⟩ := vi_of_v G ht hK φ k (fun i => (hkb i).2) hk
    exact tripodL_eq_of_profile G hs ht hK π m hm hπ
  · obtain ⟨r, -, -, φ, k, hkb, hk⟩ := v_of_i G hs ht hK hiso hL
    exact vi_of_v G ht hK φ k (fun i => (hkb i).2) hk
  · obtain ⟨π, m, hm, hπ⟩ := hvi
    exact tripodL_eq_of_profile G hs ht hK π m hm hπ

end PtolCAT0
