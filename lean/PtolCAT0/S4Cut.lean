import PtolCAT0.Diam1

/-!
# Theorem 4.3: cuts of a `K_4`-decomposed graph

If `E(G)` is partitioned into cliques `K_a`, then `∑_{uv ∈ E} f(u, v) = ½ ∑_a ∑_{u, v ∈ K_a} f(u, v)` for every `f`
vanishing on the diagonal. A map `p : V → Bool` cuts `k_a(4 − k_a) ≤ 4` edges of a `4`-clique `K_a` with `k_a`
vertices on the `true` side, with equality iff `k_a = 2`. Hence `MAXCUT(G) ≤ 4t`, with equality iff `G` has a
`(2,2)`-bipartition.
-/

set_option linter.unusedSectionVars false

namespace PtolCAT0

open Finset
open scoped BigOperators

namespace S4

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem card_filter_pair {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) {u v : V}
    (huv : u ≠ v) :
    ((univ.filter fun a => u ∈ K a ∧ v ∈ K a).card : ℝ) = if G.Adj u v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨a, ha, huniq⟩ := hK.2 u v h
    have e : univ.filter (fun b => u ∈ K b ∧ v ∈ K b) = {a} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [ha], fun b hb => huniq b (by simpa using hb)⟩
    rw [e, Finset.card_singleton, Nat.cast_one]
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b _ hb =>
      h ((hK.1 b).2 u hb.1 v hb.2 huv))]
    simp

theorem sum_mem_eq (S : Finset V) (g : V → ℝ) : ∑ u ∈ S, g u = ∑ u, if u ∈ S then g u else 0 :=
  (Finset.sum_ite_mem_eq S g).symm

/-- `∑_{uv ∈ E} f = ½ ∑_a ∑_{u,v ∈ K_a} f` for `f` vanishing on the diagonal. -/
theorem edgeSum_decomp {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) (f : V → V → ℝ)
    (hf : ∀ u, f u u = 0) : edgeSum G f = (∑ a, ∑ u ∈ K a, ∑ v ∈ K a, f u v) / 2 := by
  unfold edgeSum
  congr 1
  have h1 : ∀ a, ∑ u ∈ K a, ∑ v ∈ K a, f u v = ∑ u, ∑ v, if u ∈ K a ∧ v ∈ K a then f u v else 0 := by
    intro a
    rw [sum_mem_eq]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ K a
    · simp only [hu, true_and, ↓reduceIte]
      exact sum_mem_eq _ _
    · simp [hu]
  simp only [h1]
  rw [eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp [hf]
  · rw [card_filter_pair hK huv]
    split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
/-- `∑_{u, v ∈ Q} [p u ≠ p v] = 2 k (|Q| − k)` with `k` the number of `true` vertices. -/
theorem clique_cut (p : V → Bool) (Q : Finset V) :
    ∑ u ∈ Q, ∑ v ∈ Q, (if p u = p v then (0 : ℝ) else 1) =
      2 * ((Q.filter fun v => p v = true).card : ℝ) * ((Q.filter fun v => p v = false).card : ℝ) := by
  have inner : ∀ u, ∑ v ∈ Q, (if p u = p v then (0 : ℝ) else 1) =
      if p u = true then ((Q.filter fun v => p v = false).card : ℝ)
      else ((Q.filter fun v => p v = true).card : ℝ) := by
    intro u
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    cases hu : p u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine Finset.sum_congr rfl fun v _ => ?_ <;> cases p v <;> simp
  simp only [inner]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e : Q.filter (fun u => ¬ p u = true) = Q.filter (fun u => p u = false) :=
    Finset.filter_congr fun u _ => by simp
  rw [e]
  ring

omit [Fintype V] [DecidableEq V] in
theorem card_true_add_false (p : V → Bool) (Q : Finset V) :
    (Q.filter fun v => p v = true).card + (Q.filter fun v => p v = false).card = Q.card := by
  have e : Q.filter (fun v => p v = false) = Q.filter (fun v => ¬ p v = true) :=
    Finset.filter_congr fun v _ => by simp
  rw [e]
  exact Finset.card_filter_add_card_filter_not _

/-- The cut value as a sum over the cliques of `k_a(4 − k_a)`. -/
theorem cutValue_eq {t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G 4 t K) (p : V → Bool) :
    cutValue G p = ∑ a, ((((K a).filter fun v => p v = true).card : ℝ) *
      (((K a).filter fun v => p v = false).card : ℝ)) := by
  unfold cutValue
  rw [edgeSum_decomp hK _ (fun u => by simp)]
  simp only [clique_cut]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem cut_term_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 4) : x * y ≤ 4 := by
  nlinarith [sq_nonneg (x - y)]

theorem cutValue_le {t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G 4 t K) (p : V → Bool) :
    cutValue G p ≤ 4 * t := by
  rw [cutValue_eq hK]
  have h : ∀ a, (((K a).filter fun v => p v = true).card : ℝ) *
      (((K a).filter fun v => p v = false).card : ℝ) ≤ 4 := by
    intro a
    have e := card_true_add_false p (K a)
    rw [(hK.1 a).1] at e
    exact cut_term_le (by positivity) (by positivity) (by exact_mod_cast e)
  calc ∑ a, (((K a).filter fun v => p v = true).card : ℝ) * (((K a).filter fun v => p v = false).card : ℝ)
      ≤ ∑ _a : Fin t, (4 : ℝ) := Finset.sum_le_sum fun a _ => h a
    _ = 4 * t := by simp [mul_comm]

theorem maxcut_le {t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G 4 t K) : maxcut G ≤ 4 * t :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact cutValue_le hK p)

omit [DecidableEq V] in
theorem cutValue_le_maxcut (p : V → Bool) : cutValue G p ≤ maxcut G :=
  le_csSup (Set.finite_range _).bddAbove ⟨p, rfl⟩

/-- **(i) ⇔ (ii)**: a `(2,2)`-bipartition exists iff `MAXCUT(G) = 4t`. -/
theorem twoTwo_iff_maxcut {t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G 4 t K) :
    (∃ p, IsTwoTwoBipartition K p) ↔ maxcut G = 4 * t := by
  constructor
  · rintro ⟨p, hp⟩
    refine le_antisymm (maxcut_le hK) ((le_of_eq ?_).trans (cutValue_le_maxcut p))
    rw [cutValue_eq hK]
    simp only [(hp _).1, (hp _).2]
    simp
    ring
  · intro hmax
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := cutValue G)
    have hcut : cutValue G p = 4 * t := hp.trans hmax
    rw [cutValue_eq hK] at hcut
    have hle : ∀ a, (((K a).filter fun v => p v = true).card : ℝ) *
        (((K a).filter fun v => p v = false).card : ℝ) ≤ 4 := by
      intro a
      have e := card_true_add_false p (K a)
      rw [(hK.1 a).1] at e
      exact cut_term_le (by positivity) (by positivity) (by exact_mod_cast e)
    have heq : ∀ a, (((K a).filter fun v => p v = true).card : ℝ) *
        (((K a).filter fun v => p v = false).card : ℝ) = 4 := by
      have hsum : ∑ a, (4 - (((K a).filter fun v => p v = true).card : ℝ) *
          (((K a).filter fun v => p v = false).card : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hcut]
        simp [mul_comm]
      intro a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sub_nonneg.mpr (hle b))).mp hsum a
        (Finset.mem_univ a)
      linarith
    refine ⟨p, fun a => ?_⟩
    have e := card_true_add_false p (K a)
    rw [(hK.1 a).1] at e
    have e' : (((K a).filter fun v => p v = true).card : ℝ) + ((K a).filter fun v => p v = false).card = 4 := by
      exact_mod_cast e
    have h4 := heq a
    have h1 : (((K a).filter fun v => p v = true).card : ℝ) = 2 := by
      nlinarith [sq_nonneg ((((K a).filter fun v => p v = true).card : ℝ) - 2)]
    have h2 : (((K a).filter fun v => p v = false).card : ℝ) = 2 := by linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end S4

end PtolCAT0
