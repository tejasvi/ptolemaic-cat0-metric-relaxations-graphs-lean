import PtolCAT0.Spec19
import PtolCAT0.Apx
import PtolCAT0.S4Max
import PtolCAT0.HierCat

/-!
# Theorem 5.2(2): `4t − κ_P(G) ≥ ν₄*(G)/44` (`main.tex` l.626–629)

Let the edges of `G` partition into the `K₄`'s `K_1, …, K_t`, and let `d` be a Ptolemaic pseudometric with
`Cq(d) ≤ 1`, so that `4t − ∑_E d = ∑_a δ_{K_a}` with every `δ_{K_a} ≥ 0` (`Apx.defect_sum`, `Apx.defect_nonneg`).

* For `𝓕 ∈ 𝒪₄(G)`, the graph `G[𝓕]` on `V` (`subG`: the cliques `K_a`, `a ∈ 𝓕`, and isolated vertices elsewhere)
  is decomposed by these cliques (`subK_decomp`) and has no `(2,2)`-bipartition (`subK_noTwoTwo`), so Theorem 5.2(1)
  gives `κ_P(G[𝓕]) ≤ 4|𝓕| − 1/44`; as `d` is a Ptolemaic pseudometric on `V` with `Cq(d) ≤ 1`, this is
  `∑_{a ∈ 𝓕} δ_{K_a} ≥ 1/44` (`defect_ge`).
* For a feasible packing `w`, `∑_a δ_{K_a} ≥ ∑_a (∑_{𝓕 ∋ a} w_𝓕) δ_{K_a} = ∑_𝓕 w_𝓕 ∑_{a ∈ 𝓕} δ_{K_a}
  ≥ (1/44) ∑_𝓕 w_𝓕` (`avg`); with `δ ≡ 1` the same computation gives `ν₄*(G) ≤ t` (`nu4_le`).
* Rescaling a nonzero Ptolemaic pseudometric by its capacity gives `κ_P(G) ≤ 4t − ν₄*(G)/44` (`kappaP_le_of`), and
  `κ(G) ≤ κ_P(G)` is Lemma 1.1 (`lem_hierarchy_cat`).
-/

namespace PtolCAT0
namespace Nu4

open Finset

variable {V : Type}

theorem mem_obs4 {t : ℕ} {K : Fin t → Finset V} {F : Finset (Fin t)} :
    F ∈ obs4 K ↔ F.Nonempty ∧ ¬ IsTwoTwoOn K F := by
  unfold obs4
  simp

/-- **Averaging** over a feasible packing: if `δ ≥ 0` and `∑_{a ∈ 𝓕} δ_a ≥ c` for every `𝓕 ∈ 𝒪₄`, then
`c ∑_𝓕 w_𝓕 ≤ ∑_a δ_a`. -/
theorem avg {t : ℕ} (K : Fin t → Finset V) (w : Finset (Fin t) → ℝ) (hw0 : ∀ F ∈ obs4 K, 0 ≤ w F)
    (hw1 : ∀ a, ∑ F ∈ (obs4 K).filter (fun F => a ∈ F), w F ≤ 1) (δ : Fin t → ℝ) (hδ : ∀ a, 0 ≤ δ a) {c : ℝ}
    (hc : ∀ F ∈ obs4 K, c ≤ ∑ a ∈ F, δ a) : c * ∑ F ∈ obs4 K, w F ≤ ∑ a, δ a := by
  have h1 : ∀ F : Finset (Fin t), w F * ∑ a ∈ F, δ a = ∑ a, if a ∈ F then w F * δ a else 0 := fun F => by
    rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∀ a, δ a * ∑ F ∈ (obs4 K).filter (fun F => a ∈ F), w F =
      ∑ F ∈ obs4 K, if a ∈ F then w F * δ a else 0 := fun a => by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs <;> ring
  have e : ∑ F ∈ obs4 K, w F * ∑ a ∈ F, δ a = ∑ a, δ a * ∑ F ∈ (obs4 K).filter (fun F => a ∈ F), w F := by
    rw [Finset.sum_congr rfl fun F _ => h1 F, Finset.sum_comm, Finset.sum_congr rfl fun a _ => h2 a]
  calc c * ∑ F ∈ obs4 K, w F = ∑ F ∈ obs4 K, w F * c := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun F _ => mul_comm _ _
    _ ≤ ∑ F ∈ obs4 K, w F * ∑ a ∈ F, δ a :=
        Finset.sum_le_sum fun F hF => mul_le_mul_of_nonneg_left (hc F hF) (hw0 F hF)
    _ = ∑ a, δ a * ∑ F ∈ (obs4 K).filter (fun F => a ∈ F), w F := e
    _ ≤ ∑ a, δ a * 1 := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hw1 a) (hδ a)
    _ = ∑ a, δ a := by simp

/-- The zero packing is feasible. -/
theorem zero_mem {t : ℕ} (K : Fin t → Finset V) :
    (0 : ℝ) ∈ {r | ∃ w : Finset (Fin t) → ℝ, (∀ F ∈ obs4 K, 0 ≤ w F) ∧
      (∀ a, ∑ F ∈ (obs4 K).filter (fun F => a ∈ F), w F ≤ 1) ∧ r = ∑ F ∈ obs4 K, w F} :=
  ⟨fun _ => 0, fun _ _ => le_rfl, fun a => by simp, by simp⟩

/-- **`ν₄*(G) ≤ t`**: every `𝓕 ∈ 𝒪₄` is nonempty. -/
theorem nu4_le {t : ℕ} (K : Fin t → Finset V) : nu4 K ≤ t := by
  refine csSup_le ⟨0, zero_mem K⟩ ?_
  rintro _ ⟨w, hw0, hw1, rfl⟩
  have h := avg K w hw0 hw1 (fun _ => 1) (fun _ => zero_le_one) (c := 1) fun F hF => by
    obtain ⟨hne, -⟩ := mem_obs4.mp hF
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hne.card_pos
  simpa using h

/-- The cliques `K_a`, `a ∈ 𝓕`, indexed by `Fin |𝓕|`. -/
noncomputable def subK {t : ℕ} (K : Fin t → Finset V) (F : Finset (Fin t)) : Fin F.card → Finset V :=
  fun i => K (F.equivFin.symm i)

theorem subK_equivFin {t : ℕ} (K : Fin t → Finset V) {F : Finset (Fin t)} {a : Fin t} (ha : a ∈ F) :
    subK K F (F.equivFin ⟨a, ha⟩) = K a := by
  unfold subK
  rw [Equiv.symm_apply_apply]

/-! ### The graph `G[𝓕]` -/

/-- `G[𝓕]` on `V`: distinct vertices are adjacent when they lie in a common `K_a`, `a ∈ 𝓕`; the vertices outside
`⋃_{a ∈ 𝓕} K_a` are isolated. -/
def subG {t : ℕ} (K : Fin t → Finset V) (F : Finset (Fin t)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ a ∈ F, u ∈ K a ∧ v ∈ K a
  symm := ⟨fun _ _ ⟨h, a, ha, hu, hv⟩ => ⟨h.symm, a, ha, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

noncomputable instance subG_dec {t : ℕ} (K : Fin t → Finset V) (F : Finset (Fin t)) :
    DecidableRel (subG K F).Adj :=
  Classical.decRel _

theorem subK_decomp {G : SimpleGraph V} {t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G 4 t K)
    (F : Finset (Fin t)) : IsCliqueDecomp (subG K F) 4 F.card (subK K F) := by
  refine ⟨fun i => ⟨(hK.1 _).1, fun u hu v hv huv => ⟨huv, _, (F.equivFin.symm i).2, hu, hv⟩⟩, fun u v huv => ?_⟩
  obtain ⟨hne, a, ha, hu, hv⟩ := huv
  have hsub : ∀ i, subK K F i = K (F.equivFin.symm i) := fun i => rfl
  refine ⟨F.equivFin ⟨a, ha⟩, ?_, ?_⟩
  · show u ∈ subK K F (F.equivFin ⟨a, ha⟩) ∧ v ∈ subK K F (F.equivFin ⟨a, ha⟩)
    rw [subK_equivFin K ha]
    exact ⟨hu, hv⟩
  · rintro j ⟨hu', hv'⟩
    rw [hsub] at hu' hv'
    obtain ⟨b, -, hb⟩ := hK.2 u v ((hK.1 a).2 u hu v hv hne)
    have h1 : (F.equivFin.symm j : Fin t) = b := hb _ ⟨hu', hv'⟩
    have h2 : a = b := hb _ ⟨hu, hv⟩
    apply F.equivFin.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext (h1.trans h2.symm)

theorem subK_noTwoTwo {t : ℕ} {K : Fin t → Finset V} {F : Finset (Fin t)} (hF : ¬ IsTwoTwoOn K F) :
    ¬ ∃ p, IsTwoTwoBipartition (subK K F) p := by
  rintro ⟨p, hp⟩
  refine hF ⟨p, fun a ha => ?_⟩
  have h := hp (F.equivFin ⟨a, ha⟩)
  rw [subK_equivFin K ha] at h
  exact h

variable [Fintype V] [DecidableEq V]

/-- **Theorem 5.2(1) on `G[𝓕]`**: for `𝓕 ∈ 𝒪₄(G)` and a Ptolemaic pseudometric with `Cq(d) ≤ 1`,
`∑_{a ∈ 𝓕} δ_{K_a} ≥ 1/44`. -/
theorem defect_ge (hmain : stmt_thm_uniform_main) {G : SimpleGraph V} {t : ℕ} {K : Fin t → Finset V}
    (hK : IsCliqueDecomp G 4 t K) {F : Finset (Fin t)} (hF : F ∈ obs4 K) {d : V → V → ℝ} (hd : IsPseudometric d)
    (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) : 1 / 44 ≤ ∑ a ∈ F, defect d (K a) := by
  obtain ⟨hne, hno⟩ := mem_obs4.mp hF
  have hdec := subK_decomp hK F
  have h1 : 1 ≤ F.card := hne.card_pos
  have hk := (hmain V (subG K F) F.card (subK K F) h1 hdec (subK_noTwoTwo hno)).2
  have hsum : 4 * (F.card : ℝ) - edgeSum (subG K F) d = ∑ a ∈ F, defect d (K a) := by
    rw [Apx.defect_sum hd hdec, ← Finset.sum_coe_sort F]
    exact F.equivFin.symm.sum_comp (fun x => defect d (K x))
  have hF1 : (1 : ℝ) ≤ F.card := by exact_mod_cast h1
  have hE : edgeSum (subG K F) d ≤ 4 * (F.card : ℝ) - 1 / 44 := by
    by_cases hd0 : d = 0
    · have h0 : edgeSum (subG K F) d = 0 := by
        rw [hd0]
        simp [edgeSum]
      rw [h0]
      linarith
    · obtain ⟨a, ha⟩ := hne
      have hV : 2 ≤ Fintype.card V := by
        have := Finset.card_le_univ (K a)
        rw [(hK.1 a).1] at this
        omega
      have hle := Cap.le_kappaOf (subG K F) (M := IsPtolemaic) hV hd hP hd0
      have hc0 := S4.capacity_pos hd hd0
      have h2 : edgeSum (subG K F) d / capacity d ≤ 4 * F.card - 1 / 44 := hle.trans hk
      rw [div_le_iff₀ hc0] at h2
      nlinarith
  linarith

/-! ### The bound on `κ_P` -/

/-- `κ_P(G) ≤ c` if `∑_E d ≤ c` for every Ptolemaic pseudometric `d` with `Cq(d) ≤ 1` (`c ≥ 0`). -/
theorem kappaP_le_of {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ d ∈ S4.normSet V, edgeSum G d ≤ c) : kappaP G ≤ c :=
  Cap.kappaOf_le G hc fun d hd hP hne => by
    have hc0 := S4.capacity_pos hd hne
    have h1 := h _ (S4.normalize_mem hd hP hc0)
    rw [S4.edgeSum_div, div_le_iff₀ hc0] at h1
    exact h1

end Nu4

open Nu4 in
/-- **Theorem 5.2(2)** (`thm:uniform`, `main.tex` l.593–597) from Theorem 5.2(1). -/
theorem thm_uniform_packing_of (hmain : stmt_thm_uniform_main) : stmt_thm_uniform_packing := by
  intro V _ _ G _ t K ht hK
  refine ⟨by linarith [(lem_hierarchy_cat V G).2.2.1], ?_⟩
  have hnu := nu4_le K
  have hcore : ∀ d ∈ S4.normSet V, edgeSum G d ≤ 4 * t - nu4 K / 44 := by
    intro d hdn
    have hd : IsPseudometric d := hdn.1
    have hcap : capacity d ≤ 1 := CapQ.capacity_le_of zero_le_one hdn.2.2
    have hsum := Apx.defect_sum hd hK
    have hnn : ∀ a, 0 ≤ defect d (K a) := fun a => Apx.defect_nonneg hd hcap (hK.1 a).1
    have hle : nu4 K ≤ 44 * ∑ a, defect d (K a) := by
      refine csSup_le ⟨0, zero_mem K⟩ ?_
      rintro _ ⟨w, hw0, hw1, rfl⟩
      have h := avg K w hw0 hw1 (fun a => defect d (K a)) hnn (c := 1 / 44) fun F hF =>
        defect_ge hmain hK hF hd hdn.2.1 hcap
      linarith
    linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hk : kappaP G ≤ 4 * t - nu4 K / 44 := kappaP_le_of (by linarith) hcore
  linarith

end PtolCAT0
