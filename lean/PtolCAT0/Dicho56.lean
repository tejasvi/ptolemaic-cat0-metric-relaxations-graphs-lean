import PtolCAT0.Spec12
import PtolCAT0.JN3Eight
import PtolCAT0.KJnK
import PtolCAT0.Hierarchy

/-!
# Proposition 4.5(1) and the failure of Theorem 4.6(3) for `s ∈ {5, 6}`

* `johnson_connected`: `J(n,k)` is connected (swap one element of `A ∖ B` for one of `B ∖ A` at a time).
* `star_decomp`: for an `s`-regular graph `X`, the vertex stars `{e ∋ v}` decompose `Λ(X)` into cliques of size `s`
  (two distinct edges share at most one vertex). `lineGraph_connected`: `Λ(X)` is connected if `X` is connected
  without isolated vertices (lift walks of `X`).
* `s = 6`: `J(8,3)` with its `28` cliques `K↓_S` of size `6`, `L(J(8,3)) < 252 = κ_P(J(8,3))` (Theorem 6.9(3)).
* `s = 5`: `Λ(X_5)` with the `76` stars, given the graph `X_5` with `L(Λ(X_5)) < 475` and the value
  `κ_P(Λ(X)) = (25/4)|V(X)|` for triangle-free `5`-regular `X`; then `κ_P ≤ κ_m ≤ (25/4)·76` gives `κ_m = 475`.
-/

namespace PtolCAT0

open Finset KJnKComb

namespace Dicho56

/-! ### `J(n,k)` is connected -/

theorem johnson_reachable {n k : ℕ} :
    ∀ (m : ℕ) (A B : JV n k), (A.1 \ B.1).card = m → (johnson n k).Reachable A B := by
  intro m
  induction m with
  | zero =>
    intro A B h
    have hsub : A.1 ⊆ B.1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
    have hAB : A = B := Subtype.ext (eq_of_subset_of_card_le hsub (by rw [A.2, B.2]))
    rw [hAB]
  | succ m ih =>
    intro A B h
    obtain ⟨a, ha⟩ := card_pos.mp (by rw [h]; omega : 0 < (A.1 \ B.1).card)
    have hBA : (B.1 \ A.1).card = m + 1 := by
      have h1 := card_sdiff_add_card_inter A.1 B.1
      have h2 := card_sdiff_add_card_inter B.1 A.1
      rw [inter_comm, A.2] at h1
      rw [B.2] at h2
      omega
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [hBA]; omega : 0 < (B.1 \ A.1).card)
    have haA := (mem_sdiff.mp ha).1
    have haB := (mem_sdiff.mp ha).2
    have hbB := (mem_sdiff.mp hb).1
    have hbA := (mem_sdiff.mp hb).2
    have hk : 1 ≤ k := by rw [← A.2]; exact card_pos.mpr ⟨a, haA⟩
    have hbe : b ∉ A.1.erase a := fun h => hbA (mem_of_mem_erase h)
    let A' : JV n k := ⟨insert b (A.1.erase a), by rw [card_insert_of_notMem hbe, card_erase_of_mem haA, A.2]; omega⟩
    have hinter : A.1 ∩ A'.1 = A.1.erase a := by
      ext x
      simp only [A', mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨hx, rfl | ⟨hxa, -⟩⟩
        · exact absurd hx hbA
        · exact ⟨hxa, hx⟩
      · rintro ⟨hxa, hx⟩
        exact ⟨hx, Or.inr ⟨hxa, hx⟩⟩
    have hadj : (johnson n k).Adj A A' := by
      rw [adj_iff, hinter, card_erase_of_mem haA, A.2]
      omega
    have hrest : (A'.1 \ B.1).card = m := by
      have e : A'.1 \ B.1 = (A.1 \ B.1).erase a := by
        ext x
        simp only [A', mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxa, hx⟩, hxB⟩
          · exact absurd hbB hxB
          · exact ⟨hxa, hx, hxB⟩
        · rintro ⟨hxa, hx, hxB⟩
          exact ⟨Or.inr ⟨hxa, hx⟩, hxB⟩
      rw [e, card_erase_of_mem ha, h]
      omega
    exact hadj.reachable.trans (ih A' B hrest)

/-- `J(n,k)` is connected for `1 ≤ k ≤ n`. -/
theorem johnson_connected (n k : ℕ) (hkn : k ≤ n) : (johnson n k).Connected := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (n := k) (s := (univ : Finset (Fin n)))
    (by rw [card_univ, Fintype.card_fin]; exact hkn)
  have : Nonempty (JV n k) := ⟨⟨S, hS⟩⟩
  exact (SimpleGraph.connected_iff _).mpr ⟨fun A B => johnson_reachable _ A B rfl, this⟩

/-! ### Line graphs -/

section Line

variable {W : Type} [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj]

/-- The star `{e ∈ E(X) : v ∈ e}`, a clique of `Λ(X)`. -/
def star (v : W) : Finset {e : Sym2 W // e ∈ X.edgeSet} := univ.filter fun e => v ∈ e.1

theorem card_star (v : W) : (star X v).card = X.degree v := by
  have hm : (star X v).map (Function.Embedding.subtype (· ∈ X.edgeSet)) = X.incidenceFinset v := by
    ext e
    simp only [star, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      SimpleGraph.mem_incidenceFinset]
    constructor
    · rintro ⟨e', he', rfl⟩
      exact ⟨e'.2, he'⟩
    · rintro ⟨he, hv⟩
      exact ⟨⟨e, he⟩, hv, rfl⟩
  rw [← card_map, hm, SimpleGraph.card_incidenceFinset_eq_degree]

/-- The stars decompose `Λ(X)` into cliques of size `s` when `X` is `s`-regular. -/
theorem star_decomp {s t : ℕ} (hdeg : ∀ v, X.degree v = s) (e : Fin t ≃ W) :
    IsCliqueDecomp (lineGraphOf X) s t fun a => star X (e a) := by
  refine ⟨fun a => ⟨by rw [card_star, hdeg], fun x hx y hy hxy => ⟨hxy, e a, ?_, ?_⟩⟩, fun x y hxy => ?_⟩
  · exact (mem_filter.mp hx).2
  · exact (mem_filter.mp hy).2
  · obtain ⟨hne, v, hvx, hvy⟩ := hxy
    refine ⟨e.symm v, ⟨mem_filter.mpr ⟨mem_univ _, by simpa using hvx⟩,
      mem_filter.mpr ⟨mem_univ _, by simpa using hvy⟩⟩, ?_⟩
    rintro a ⟨hxa, hya⟩
    have hx' : e a ∈ x.1 := (mem_filter.mp hxa).2
    have hy' : e a ∈ y.1 := (mem_filter.mp hya).2
    rw [Equiv.eq_symm_apply]
    by_contra hav
    have h1 := (Sym2.mem_and_mem_iff hav).mp ⟨hx', hvx⟩
    have h2 := (Sym2.mem_and_mem_iff hav).mp ⟨hy', hvy⟩
    exact hne (Subtype.ext (h1.trans h2.symm))

omit [Fintype W] [DecidableRel X.Adj] in
theorem reachable_of_mem {u : W} {x y : {e : Sym2 W // e ∈ X.edgeSet}} (hx : u ∈ x.1) (hy : u ∈ y.1) :
    (lineGraphOf X).Reachable x y := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact SimpleGraph.Adj.reachable ⟨hxy, u, hx, hy⟩

omit [Fintype W] [DecidableRel X.Adj] in
theorem reachable_of_walk {u w : W} (p : X.Walk u w) :
    ∀ x y : {e : Sym2 W // e ∈ X.edgeSet}, u ∈ x.1 → w ∈ y.1 → (lineGraphOf X).Reachable x y := by
  induction p with
  | nil => exact fun x y hx hy => reachable_of_mem X hx hy
  | cons h p ih =>
    intro x y hx hy
    let g : {e : Sym2 W // e ∈ X.edgeSet} := ⟨s(_, _), (SimpleGraph.mem_edgeSet X).mpr h⟩
    exact (reachable_of_mem X hx (Sym2.mem_mk_left _ _ : _ ∈ g.1)).trans (ih g y (Sym2.mem_mk_right _ _) hy)

/-- `Λ(X)` is connected if `X` is connected and has no isolated vertices. -/
theorem lineGraph_connected (hX : X.Connected) (hdeg : ∀ v, 0 < X.degree v) : (lineGraphOf X).Connected := by
  obtain ⟨v₀⟩ := hX.nonempty
  obtain ⟨w₀, hw₀⟩ := (SimpleGraph.degree_pos_iff_exists_adj X v₀).mp (hdeg v₀)
  have hne : Nonempty {e : Sym2 W // e ∈ X.edgeSet} := ⟨⟨s(v₀, w₀), (SimpleGraph.mem_edgeSet X).mpr hw₀⟩⟩
  refine (SimpleGraph.connected_iff _).mpr ⟨fun x y => ?_, hne⟩
  obtain ⟨p⟩ := hX.preconnected x.1.out.1 y.1.out.1
  exact reachable_of_walk X p x y (Sym2.out_fst_mem _) (Sym2.out_fst_mem _)

end Line

/-! ### The witnesses -/

/-- `J(8,3)`: connected, `28` cliques of size `6`, `L < 252 = κ_P`. -/
theorem witness6 : ∃ K : Fin 28 → Finset (JV 8 3), IsCliqueDecomp (johnson 8 3) 6 28 K := by
  have hcard : Fintype.card {S : Finset (Fin 8) // S.card = 3 - 1} = 28 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
    rfl
  obtain ⟨e⟩ : Nonempty (Fin 28 ≃ {S : Finset (Fin 8) // S.card = 3 - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  exact ⟨_, decomp (by norm_num) (by norm_num) e⟩

end Dicho56

open Dicho56 in
/-- **Proposition 4.5(1)**, the `L`, `κ_P`, `κ_m` parts, from the graph `X_5` (with `L(Λ(X_5)) < 475`) and the value of
`κ_P` on line graphs of triangle-free `5`-regular graphs. -/
theorem thm_prop_counterex5_P_of
    (h1 : ∃ (X : SimpleGraph (Fin 76)) (_ : DecidableRel X.Adj),
      X.Connected ∧ X.CliqueFree 3 ∧ (∀ v, X.degree v = 5) ∧ tripodL (lineGraphOf X) < 475)
    (h2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj],
      X.CliqueFree 3 → (∀ v, X.degree v = 5) → kappaP (lineGraphOf X) = 25 / 4 * (Fintype.card W : ℝ)) :
    stmt_prop_counterex5_P := by
  obtain ⟨X, hdec, hc, hcf, hdeg, hL⟩ := h1
  have hP : kappaP (lineGraphOf X) = 475 := by
    rw [h2 (Fin 76) X hcf hdeg, Fintype.card_fin]
    norm_num
  have hK := star_decomp X hdeg (Equiv.refl (Fin 76))
  have hM1 := SDP.kappaM_le (lineGraphOf X) (by norm_num : 2 ≤ 5) hK
  have hM2 := kappaP_le_kappaM (lineGraphOf X)
  refine ⟨X, hdec, hc, hcf, hdeg, hL, hP, le_antisymm ?_ (hP ▸ hM2)⟩
  refine hM1.trans (le_of_eq ?_)
  norm_num

open Dicho56 in
/-- **Theorem 4.6**, the failure of (3) for `s ∈ {5, 6}`, from Proposition 4.5(1). -/
theorem thm_dichotomy_fail56_of' (h : stmt_prop_counterex5_P) : stmt_thm_dichotomy_fail56 := by
  intro s hs
  rcases hs with rfl | rfl
  · obtain ⟨X, hdec, hc, -, hdeg, hL, hP, -⟩ := h
    refine ⟨{e : Sym2 (Fin 76) // e ∈ X.edgeSet}, inferInstance, inferInstance, lineGraphOf X, inferInstance, 76,
      fun a => star X ((Equiv.refl (Fin 76)) a), by norm_num, star_decomp X hdeg (Equiv.refl (Fin 76)),
      lineGraph_connected X hc fun v => by rw [hdeg]; norm_num, ?_, ?_⟩
    · rw [hP]
      norm_num
    · refine hL.trans_le (le_of_eq ?_)
      norm_num
  · obtain ⟨K, hK⟩ := witness6
    obtain ⟨hL, hP, -, -⟩ := thm_jn3_eight
    refine ⟨JV 8 3, inferInstance, inferInstance, johnson 8 3, inferInstance, 28, K, by norm_num, hK,
      johnson_connected 8 3 (by norm_num), ?_, ?_⟩
    · rw [hP]
      norm_num
    · refine hL.trans_le (le_of_eq ?_)
      norm_num

/-- **Theorem 4.6**, the failure of (3) for `s ∈ {5, 6}`, from the inputs of Proposition 4.5(1). -/
theorem thm_dichotomy_fail56_of
    (h1 : ∃ (X : SimpleGraph (Fin 76)) (_ : DecidableRel X.Adj),
      X.Connected ∧ X.CliqueFree 3 ∧ (∀ v, X.degree v = 5) ∧ tripodL (lineGraphOf X) < 475)
    (h2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj],
      X.CliqueFree 3 → (∀ v, X.degree v = 5) → kappaP (lineGraphOf X) = 25 / 4 * (Fintype.card W : ℝ)) :
    stmt_thm_dichotomy_fail56 :=
  thm_dichotomy_fail56_of' (thm_prop_counterex5_P_of h1 h2)

end PtolCAT0
