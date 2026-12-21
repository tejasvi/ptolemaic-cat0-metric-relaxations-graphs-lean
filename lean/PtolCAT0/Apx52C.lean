import PtolCAT0.Apx52B
import PtolCAT0.Apx
import PtolCAT0.S4Max
import PtolCAT0.HierCat

/-!
# Theorem 5.2(1), the main inequality (relative to Theorem 5.1, instantiated in `Main.lean`)

* `ball_core`, `ball_split`: the separating balls of the proof (l.608–614) with `r = 9/44`, see `Apx52B`.
* `obs_defect_ge`: for a Ptolemaic pseudometric `d` with `Cq(d) ≤ 1`, every nonempty collection `𝓕` of cliques of a
  `K₄`-decomposition having no `(2,2)`-bipartition relative to `𝓕` has total defect `∑_{K ∈ 𝓕} δ_K ≥ 1/44`.
  A collection `C ⊆ 𝓕` of minimal size without `(2,2)`-bipartition is connected in the clique intersection graph
  (`Apx52.reach_of_min`) and has at least three cliques (`Apx52.twoTwoOn_single`, `Apx52.twoTwoOn_pair`); if its
  total defect were `< 1/44`, a clique `K_{a₀}` of minimal defect in `C` would have `δ₀ ≤ Δ_C/3 < 1/132`, and the
  separating balls would give a `(2,2)`-bipartition of `C`.
* `thm_uniform_main_of_bowtie`: `κ(G) ≤ κ_P(G) ≤ 4t − 1/44` for non-`(2,2)`-bipartitionable `K₄`-decomposed `G`
  (`4t − ∑_E d = ∑_K δ_K` for `Cq(d) = 1`, `Apx.defect_sum`).
-/

namespace PtolCAT0

open Finset

namespace Apx52

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
  {K : Fin t → Finset V}

omit [Fintype V] [DecidableRel G.Adj] in
/-- **The separating balls**: if every edge between `{y₀, y₁}` and `{y₂, y₃}` (the minimal clique `K_{a₀}`) is longer
than `9/22` and the telescoping bound holds over `C`, then `C` has a `(2,2)`-bipartition. -/
theorem ball_core (hK : IsCliqueDecomp G 4 t K) {d : V → V → ℝ} (hd : IsPseudometric d)
    {C : Finset (Fin t)} {a₀ : Fin t} (hsum : ∑ a ∈ C, defect d (K a) < 1 / 44)
    {y₀ y₁ y₂ y₃ : V} (hQ : K a₀ = {y₀, y₁, y₂, y₃})
    (hne : y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₀ ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃)
    (hc : 9 / 22 < d y₀ y₂ ∧ 9 / 22 < d y₀ y₃ ∧ 9 / 22 < d y₁ y₂ ∧ 9 / 22 < d y₁ y₃)
    (htele : ∀ f : V → ℝ, (∀ x y, |f x - f y| ≤ d x y) →
      ∀ b ∈ C, |∑ w ∈ K a₀, f w - ∑ w ∈ K b, f w| ≤ 9 * ∑ a ∈ C, defect d (K a)) :
    IsTwoTwoOn K C := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hne
  obtain ⟨c02, c03, c12, c13⟩ := hc
  have hnn : ∀ x y, 0 ≤ d x y := CapQ.pseudometric_nonneg hd
  have hs := hd.2.1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 9 / 44 := ⟨_, rfl⟩
  have hr0 : (0 : ℝ) < r := by rw [hr]; norm_num
  let bump : V → V → V → ℝ := fun a b w => max (max (r - d w a) (r - d w b)) 0
  have hlip : ∀ a b x y, |bump a b x - bump a b y| ≤ d x y := by
    intro a b x y
    have ha : |(r - d x a) - (r - d y a)| ≤ d x y := by
      have t1 := hd.2.2 x y a
      have t2 := hd.2.2 y x a
      have t3 := hs x y
      rw [abs_le]
      constructor <;> linarith
    have hb : |(r - d x b) - (r - d y b)| ≤ d x y := by
      have t1 := hd.2.2 x y b
      have t2 := hd.2.2 y x b
      have t3 := hs x y
      rw [abs_le]
      constructor <;> linarith
    calc |bump a b x - bump a b y| ≤
          max |max (r - d x a) (r - d x b) - max (r - d y a) (r - d y b)| |(0 : ℝ) - 0| :=
          abs_max_sub_max_le_max _ _ _ _
      _ ≤ d x y := max_le ((abs_max_sub_max_le_max _ _ _ _).trans (max_le ha hb)) (by simp [hnn x y])
  have hle_r : ∀ a b w, bump a b w ≤ r := fun a b w =>
    max_le (max_le (by linarith [hnn w a]) (by linarith [hnn w b])) hr0.le
  have hzero : ∀ a b w, r ≤ d w a → r ≤ d w b → bump a b w = 0 := fun a b w h1 h2 =>
    max_eq_right (max_le (by linarith) (by linarith))
  have hvalA : ∀ a b, bump a b a = r := by
    intro a b
    show max (max (r - d a a) (r - d a b)) 0 = r
    have e1 : max r (r - d a b) = r := max_eq_left (by linarith [hnn a b])
    rw [hd.1 a, sub_zero, e1, max_eq_left hr0.le]
  have hvalB : ∀ a b, bump a b b = r := by
    intro a b
    show max (max (r - d b a) (r - d b b)) 0 = r
    have e1 : max (r - d b a) r = r := max_eq_right (by linarith [hnn b a])
    rw [hd.1 b, sub_zero, e1, max_eq_left hr0.le]
  -- the sums over the minimal clique
  have hsum0 : ∑ w ∈ K a₀, bump y₀ y₁ w = 2 * r := by
    rw [hQ, ApxStep2.sum4 h01 h02 h03 h12 h13 h23, hvalA y₀ y₁, hvalB y₀ y₁,
      hzero y₀ y₁ y₂ (by rw [hs]; linarith) (by rw [hs]; linarith),
      hzero y₀ y₁ y₃ (by rw [hs]; linarith) (by rw [hs]; linarith)]
    ring
  have hsum1 : ∑ w ∈ K a₀, bump y₂ y₃ w = 2 * r := by
    rw [hQ, ApxStep2.sum4 h01 h02 h03 h12 h13 h23, hvalA y₂ y₃, hvalB y₂ y₃,
      hzero y₂ y₃ y₀ (by linarith) (by linarith), hzero y₂ y₃ y₁ (by linarith) (by linarith)]
    ring
  -- every clique of `C` meets each ball in at least two points
  have hcount : ∀ a b : V, ∑ w ∈ K a₀, bump a b w = 2 * r → ∀ c ∈ C,
      2 ≤ ((K c).filter fun w => d w a < r ∨ d w b < r).card := by
    intro a b h2r c hc
    have ht := htele (bump a b) (hlip a b) c hc
    rw [h2r, abs_le] at ht
    have hlow : r < ∑ w ∈ K c, bump a b w := by linarith [ht.1, ht.2]
    have hsplit := sum_filter_add_sum_filter_not (K c) (fun w => d w a < r ∨ d w b < r) (bump a b)
    have hz : ∑ w ∈ (K c).filter (fun w => ¬ (d w a < r ∨ d w b < r)), bump a b w = 0 := by
      refine sum_eq_zero fun w hw => ?_
      have hw' := (mem_filter.mp hw).2
      push Not at hw'
      exact hzero a b w hw'.1 hw'.2
    have hup : ∑ w ∈ (K c).filter (fun w => d w a < r ∨ d w b < r), bump a b w ≤
        ((K c).filter fun w => d w a < r ∨ d w b < r).card • r :=
      sum_le_card_nsmul _ _ _ fun w _ => hle_r a b w
    rw [nsmul_eq_mul] at hup
    by_contra hlt
    have h1 : (((K c).filter fun w => d w a < r ∨ d w b < r).card : ℝ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp hlt)
    nlinarith
  -- the balls are disjoint
  have hdisj : ∀ w, (d w y₀ < r ∨ d w y₁ < r) → ¬ (d w y₂ < r ∨ d w y₃ < r) := by
    rintro w (h0 | h1) (h2 | h3)
    · linarith [hd.2.2 y₀ w y₂, hs y₀ w]
    · linarith [hd.2.2 y₀ w y₃, hs y₀ w]
    · linarith [hd.2.2 y₁ w y₂, hs y₁ w]
    · linarith [hd.2.2 y₁ w y₃, hs y₁ w]
  classical
  let p : V → Bool := fun w => decide (d w y₀ < r ∨ d w y₁ < r)
  refine ⟨p, fun c hc => ?_⟩
  have e1 : ((K c).filter fun w => p w = true) = (K c).filter fun w => d w y₀ < r ∨ d w y₁ < r :=
    filter_congr fun w _ => by simp [p]
  have hsub : ((K c).filter fun w => d w y₂ < r ∨ d w y₃ < r) ⊆ (K c).filter fun w => p w = false := by
    intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨hw.1, ?_⟩
    simp only [p, decide_eq_false_iff_not]
    exact fun h => hdisj w h hw.2
  have k0 := hcount y₀ y₁ hsum0 c hc
  have k1 := hcount y₂ y₃ hsum1 c hc
  have k2 := card_le_card hsub
  have k3 := S4.card_true_add_false p (K c)
  rw [(hK.1 c).1, e1] at k3
  rw [e1]
  omega

omit [DecidableRel G.Adj] in
/-- **The separating balls** at a clique `K_{a₀}` of defect `< 1/132`. -/
theorem ball_split (hK : IsCliqueDecomp G 4 t K) {d : V → V → ℝ} (hd : IsPseudometric d) (hcap : capacity d ≤ 1)
    {C : Finset (Fin t)} {a₀ : Fin t} (hsum : ∑ a ∈ C, defect d (K a) < 1 / 44)
    (hδ₀ : defect d (K a₀) < 1 / 132)
    (htele : ∀ f : V → ℝ, (∀ x y, |f x - f y| ≤ d x y) →
      ∀ b ∈ C, |∑ w ∈ K a₀, f w - ∑ w ∈ K b, f w| ≤ 9 * ∑ a ∈ C, defect d (K a)) :
    IsTwoTwoOn K C := by
  obtain ⟨z₀, hz₀⟩ := card_pos.mp (by rw [(hK.1 a₀).1]; norm_num : 0 < (K a₀).card)
  have h3 : ((K a₀).erase z₀).card = 3 := by rw [card_erase_of_mem hz₀, (hK.1 a₀).1]
  obtain ⟨z₁, z₂, z₃, -, -, -, he⟩ := card_eq_three.mp h3
  have hQ : K a₀ = {z₀, z₁, z₂, z₃} := by rw [← insert_erase hz₀, he]
  have hc4 : ({z₀, z₁, z₂, z₃} : Finset V).card = 4 := by rw [← hQ]; exact (hK.1 a₀).1
  have hne := ApxStep2.card4_ne hc4
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hne
  have hs := hd.2.1
  rw [hQ] at hδ₀
  by_cases hA : d z₀ z₁ + d z₂ z₃ ≤ d z₀ z₂ + d z₁ z₃ ∧ d z₀ z₁ + d z₂ z₃ ≤ d z₀ z₃ + d z₁ z₂
  · exact ball_core hK hd hsum hQ ⟨h01, h02, h03, h12, h13, h23⟩
      (cross_of_min hd hcap ⟨h01, h02, h03, h12, h13, h23⟩ hδ₀ hA.1 hA.2) htele
  by_cases hB : d z₀ z₂ + d z₁ z₃ ≤ d z₀ z₃ + d z₁ z₂
  · have hQ' : K a₀ = {z₀, z₂, z₁, z₃} := by rw [hQ, insert_comm z₁ z₂]
    have hδ' : defect d {z₀, z₂, z₁, z₃} < 1 / 132 := by rw [← hQ', hQ]; exact hδ₀
    have hm1 : d z₀ z₂ + d z₁ z₃ ≤ d z₀ z₁ + d z₂ z₃ := by
      by_contra h
      exact hA ⟨by linarith, by linarith⟩
    have hm2 : d z₀ z₂ + d z₁ z₃ ≤ d z₀ z₃ + d z₂ z₁ := by rw [hs z₂ z₁]; exact hB
    exact ball_core hK hd hsum hQ' ⟨h02, h01, h03, h12.symm, h23, h13⟩
      (cross_of_min hd hcap ⟨h02, h01, h03, h12.symm, h23, h13⟩ hδ' hm1 hm2) htele
  · have hQ' : K a₀ = {z₀, z₃, z₁, z₂} := by
      rw [hQ]
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
    have hδ' : defect d {z₀, z₃, z₁, z₂} < 1 / 132 := by rw [← hQ', hQ]; exact hδ₀
    have hm1 : d z₀ z₃ + d z₁ z₂ ≤ d z₀ z₁ + d z₃ z₂ := by
      rw [hs z₃ z₂]
      by_contra h
      exact hA ⟨by linarith, by linarith⟩
    have hm2 : d z₀ z₃ + d z₁ z₂ ≤ d z₀ z₂ + d z₃ z₁ := by
      rw [hs z₃ z₁]
      linarith
    exact ball_core hK hd hsum hQ' ⟨h03, h01, h02, h13.symm, h23.symm, h12⟩
      (cross_of_min hd hcap ⟨h03, h01, h02, h13.symm, h23.symm, h12⟩ hδ' hm1 hm2) htele

omit [DecidableRel G.Adj] in
/-- **The defect of an obstruction**: for a Ptolemaic pseudometric `d` with `Cq(d) ≤ 1`, every nonempty collection
`𝓕` of cliques of a `K₄`-decomposition without a `(2,2)`-bipartition relative to `𝓕` has `∑_{K ∈ 𝓕} δ_K ≥ 1/44`. -/
theorem obs_defect_ge (hbow : stmt_thm_bowtie) (hK : IsCliqueDecomp G 4 t K) {d : V → V → ℝ}
    (hd : IsPseudometric d) (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) {F : Finset (Fin t)} (hF : F.Nonempty)
    (hFn : ¬ IsTwoTwoOn K F) : 1 / 44 ≤ ∑ a ∈ F, defect d (K a) := by
  classical
  have hnn : ∀ a, 0 ≤ defect d (K a) := fun a => defect_nonneg_card4 hd hcap (hK.1 a).1
  by_contra hlt
  push Not at hlt
  -- a minimal obstruction `C ⊆ F`
  let S := (univ : Finset (Finset (Fin t))).filter fun C => C ⊆ F ∧ C.Nonempty ∧ ¬ IsTwoTwoOn K C
  have hS : S.Nonempty := ⟨F, mem_filter.mpr ⟨mem_univ _, subset_refl _, hF, hFn⟩⟩
  obtain ⟨C, hCS, hCmin⟩ := exists_min_image S card hS
  obtain ⟨-, hCF, hCne, hCn⟩ := mem_filter.mp hCS
  have hmin : ∀ C' ⊆ C, C'.Nonempty → C'.card < C.card → IsTwoTwoOn K C' := by
    intro C' hC' hne hlt'
    by_contra h
    have := hCmin C' (mem_filter.mpr ⟨mem_univ _, hC'.trans hCF, hne, h⟩)
    omega
  have hsumC : ∑ a ∈ C, defect d (K a) < 1 / 44 :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hCF fun a _ _ => hnn a) hlt
  -- a clique of minimal defect in `C`
  obtain ⟨a₀, ha₀, ha₀min⟩ := exists_min_image C (fun a => defect d (K a)) hCne
  have hreach := reach_of_min hCn hmin ha₀
  -- `C` has at least three cliques
  have hC3 : 3 ≤ C.card := by
    by_contra h3
    push Not at h3
    rcases Nat.lt_or_ge C.card 2 with h1 | h2
    · have hC1 : C = {a₀} := by
        have hc1 : C.card = 1 := by have := card_pos.mpr hCne; omega
        obtain ⟨a, ha⟩ := card_eq_one.mp hc1
        rw [ha] at ha₀ ⊢
        rw [mem_singleton.mp ha₀]
      rw [hC1] at hCn
      exact hCn (twoTwoOn_single hK a₀)
    · have hc2 : C.card = 2 := by omega
      obtain ⟨a, b, hab, hCab⟩ := card_eq_two.mp hc2
      have hbC : b ∈ C := by rw [hCab]; exact mem_insert_of_mem (mem_singleton_self b)
      have haC : a ∈ C := by rw [hCab]; exact mem_insert_self a _
      -- the two cliques share a vertex
      have hshare : ∃ v, v ∈ K a ∧ v ∈ K b := by
        obtain ⟨w⟩ := reach_of_min hCn hmin haC b hbC
        obtain ⟨dt, -, hfst, hsnd⟩ := w.exists_boundary_dart {⟨a, haC⟩} (Set.mem_singleton _)
          (fun h => hab (congrArg Subtype.val (Set.mem_singleton_iff.mp h)).symm)
        have hf : dt.fst = ⟨a, haC⟩ := Set.mem_singleton_iff.mp hfst
        obtain ⟨-, v, hv1, hv2⟩ := dt.adj
        rw [hf] at hv1
        have hsC : dt.snd.1 ∈ ({a, b} : Finset (Fin t)) := by
          rw [← hCab]
          exact dt.snd.2
        rw [mem_insert, mem_singleton] at hsC
        rcases hsC with hsa | hsb
        · exact absurd (Set.mem_singleton_iff.mpr (Subtype.ext hsa)) hsnd
        · exact ⟨v, hv1, hsb ▸ hv2⟩
      obtain ⟨v, hva, hvb⟩ := hshare
      rw [hCab] at hCn
      exact hCn (twoTwoOn_pair hK hab hva hvb)
  -- the minimal defect is `< 1/132`
  have hδ₀ : defect d (K a₀) < 1 / 132 := by
    have h1 : ∑ _a ∈ C, defect d (K a₀) ≤ ∑ a ∈ C, defect d (K a) := sum_le_sum fun a ha => ha₀min a ha
    rw [sum_const, nsmul_eq_mul] at h1
    have h3 : (3 : ℝ) ≤ C.card := by exact_mod_cast hC3
    nlinarith [hnn a₀]
  exact hCn (ball_split hK hd hcap hsumC hδ₀
    (fun f hf b hb => tele_C hbow hK hd hP hcap hsumC ha₀ hreach f hf b hb))

end Apx52

open Apx52 in
/-- **Theorem 5.2(1)**, the main inequality, from Theorem 5.1. -/
theorem thm_uniform_main_of_bowtie (hbow : stmt_thm_bowtie) : stmt_thm_uniform_main := by
  intro V _ _ G _ t K ht hK hno
  refine ⟨(lem_hierarchy_cat V G).2.2.1, ?_⟩
  have hF : ¬ IsTwoTwoOn K univ := fun ⟨p, hp⟩ => hno ⟨p, fun a => hp a (mem_univ a)⟩
  have hne : (univ : Finset (Fin t)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine Cap.kappaOf_le G (by linarith) fun d hd hP hd0 => ?_
  have hc0 := Cap.capacity_pos hd hd0
  have hmem := S4.normalize_mem hd hP hc0
  have hcap' : capacity (fun u v => d u v / capacity d) ≤ 1 := CapQ.capacity_le_of zero_le_one hmem.2.2
  have h := obs_defect_ge hbow hK hmem.1 hmem.2.1 hcap' hne hF
  have hds := Apx.defect_sum hmem.1 hK
  rw [S4.edgeSum_div] at hds
  have h2 : edgeSum G d / capacity d ≤ 4 * t - 1 / 44 := by linarith
  rwa [div_le_iff₀ hc0] at h2

end PtolCAT0
