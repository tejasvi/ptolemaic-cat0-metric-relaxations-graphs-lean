import PtolCAT0.S4Max

/-!
# Theorem 4.6: optimal Ptolemaic pseudometrics for general clique size

If `E(G)` partitions into `t` cliques of size `s` and `κ_P(G) = (s²/4) t`, the maximizer of `∑_E d` over the
Ptolemaic pseudometrics with `2λᵀDλ ≤ 1` on `Δ_V` has `∑_{u,v ∈ K_a} d = s²/2` (defect `0`) on every clique, and
Lemma 3.2 gives `r_{K_a}(w) ≤ s/2` for every `w`, with equality for `w ∈ K_a`.
-/

set_option linter.unusedSectionVars false

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace Dicho

open CapQ Diam1 S4

variable {V : Type} [Fintype V] [DecidableEq V]

theorem exists_optimal_gen {G : SimpleGraph V} [DecidableRel G.Adj] {s t : ℕ} {K : Fin t → Finset V}
    (hK : IsCliqueDecomp G s t K) (hs : 1 ≤ s) (hκ : kappaP G = (s : ℝ) ^ 2 / 4 * t) :
    ∃ d ∈ normSet V, ∀ a, ∑ u ∈ K a, ∑ v ∈ K a, d u v = (s : ℝ) ^ 2 / 2 := by
  obtain ⟨d, hd, hmax⟩ := exists_max G
  have hge : (s : ℝ) ^ 2 / 4 * t ≤ edgeSum G d := hκ ▸ kappaP_le G hmax
  have hcap : capacity d ≤ 1 := capacity_le_of zero_le_one hd.2.2
  have hle : ∀ a, ∑ u ∈ K a, ∑ v ∈ K a, d u v ≤ (s : ℝ) ^ 2 / 2 := by
    intro a
    have h := KKT.core_zero (d := d) (Q := K a) (Finset.card_pos.mp (by rw [(hK.1 a).1]; omega))
    rw [(hK.1 a).1] at h
    have h' : (s : ℝ) ^ 2 * capacity d ≤ (s : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hcap (by positivity)
    linarith
  rw [edgeSum_decomp hK d hd.1.1] at hge
  refine ⟨d, hd, fun a => ?_⟩
  have hsum : ∑ b, ((s : ℝ) ^ 2 / 2 - ∑ u ∈ K b, ∑ v ∈ K b, d u v) = 0 := by
    have h8 : ∑ b, ((s : ℝ) ^ 2 / 2 - ∑ u ∈ K b, ∑ v ∈ K b, d u v) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    exact le_antisymm h8 (Finset.sum_nonneg fun b _ => sub_nonneg.mpr (hle b))
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sub_nonneg.mpr (hle b))).mp hsum a (Finset.mem_univ a)
  linarith

/-- Lemma 3.2 at defect `0`: `r_Q(w) ≤ s/2` for all `w`, with equality for `w ∈ Q`. -/
theorem r_bounds_gen {d : V → V → ℝ} (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {Q : Finset V} {s : ℕ}
    (hs : 2 ≤ s) (hQ : Q.card = s) (hS : ∑ u ∈ Q, ∑ v ∈ Q, d u v = (s : ℝ) ^ 2 / 2) :
    (∀ w, ∑ u ∈ Q, d u w ≤ (s : ℝ) / 2) ∧ ∀ x ∈ Q, ∑ u ∈ Q, d u x = (s : ℝ) / 2 := by
  have hK := lem_ks_kkt V d hd hcap s Q hs hQ
  have hδ : (s : ℝ) ^ 2 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2 = 0 := by
    rw [hS]
    ring
  obtain ⟨-, h1, h2, -⟩ := hK
  simp only [hδ, Real.sqrt_zero, add_zero, sub_zero] at h1 h2
  exact ⟨h1, fun x hx => le_antisymm (h1 x) (h2 (by norm_num) x hx)⟩

end Dicho

end PtolCAT0
