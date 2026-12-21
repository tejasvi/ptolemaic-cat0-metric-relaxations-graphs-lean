import PtolCAT0.TwoDist
import PtolCAT0.Spec12
/-!
# `κ_P(Λ(X)) = κ_m(Λ(X)) = (25/4)·|V(X)|` for a triangle-free `5`-regular graph `X`

The vertex stars `K_v = {e ∋ v}` decompose the line graph `Λ(X)` into `n = |V(X)|` cliques of size `5` (`decomp`).
Take the two-distance metric `d₂ = 5/8` on edges of `Λ(X)` and `d₁ = d₂/√2` on non-edges. For `λ ∈ Δ_{E(X)}` and
`y_w = ∑_{e ∋ w} λ_e`, the neighbour sum of `e = uv` in `Λ(X)` is `y_u + y_v − 2λ_e` (`nsum_eq`). So the first-order
conditions at a maximizer of `λᵀ D λ` read `y_u + y_v − β λ_e = M` on the support, `β = 3 + √2`. Let `v*` maximize
`y`, and let `e_i = v* u_i` (`1 ≤ i ≤ d ≤ 5`) be the edges at `v*` with `λ > 0`. Since `X` is triangle-free, no edge
contains two of the `u_i`, so `∑ y_{u_i} ≤ 1`; also `y_{u_i} ≤ y_{v*}`. Summing gives
`d M = (d − β) y_{v*} + ∑ y_{u_i}`, and the five cases give `M ≤ 1 − (2 + √2)/5` (`line_final`, `line_kkt`), i.e.
`Cq(d) ≤ 1`. The edge sum is `n C(5,2) (5/8) = 25n/4`, and the hierarchy gives the matching upper bound.
-/

namespace PtolCAT0

open Finset

namespace X5

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The edges of `X`, i.e. the vertices of `Λ(X)`. -/
abbrev EV (X : SimpleGraph W) := {e : Sym2 W // e ∈ X.edgeSet}

variable {X : SimpleGraph W} [DecidableRel X.Adj]

/-- `y_w = ∑_{e ∋ w} λ_e`. -/
noncomputable def yv (l : EV X → ℝ) (w : W) : ℝ := ∑ f : EV X, if w ∈ f.1 then l f else 0

omit [Fintype W] [DecidableEq W] [DecidableRel X.Adj] in
theorem adj_of_mem {f : EV X} {v u : W} (h : f.1 = s(v, u)) : X.Adj v u := by
  have h2 := f.2
  rw [h] at h2
  exact (SimpleGraph.mem_edgeSet X).mp h2

/-- The neighbour sum of `e = s(v, u)` in `Λ(X)` is `y_v + y_u − 2 λ_e`. -/
theorem nsum_eq (l : EV X → ℝ) {e : EV X} {v u : W} (he : e.1 = s(v, u)) :
    KJnKAbs.nsum (lineGraphOf X).Adj l e = yv l v + yv l u - 2 * l e := by
  have hvu : v ≠ u := (adj_of_mem he).ne
  have hpt : ∀ f : EV X, (if (lineGraphOf X).Adj e f then l f else 0) =
      (if v ∈ f.1 then l f else 0) + (if u ∈ f.1 then l f else 0) - 2 * (if f = e then l f else 0) := by
    intro f
    by_cases hfe : f = e
    · subst hfe
      have hv : v ∈ f.1 := by rw [he]; exact Sym2.mem_mk_left v u
      have hu : u ∈ f.1 := by rw [he]; exact Sym2.mem_mk_right v u
      rw [ite_eq_right (show ¬ (lineGraphOf X).Adj f f from fun h => h.1 rfl), ite_eq_left hv, ite_eq_left hu,
        ite_eq_left rfl]
      ring
    · rw [ite_eq_right hfe, mul_zero, sub_zero]
      have hboth : ¬ (v ∈ f.1 ∧ u ∈ f.1) := fun h =>
        hfe (Subtype.ext (((Sym2.mem_and_mem_iff hvu).mp h).trans he.symm))
      have hadj : (lineGraphOf X).Adj e f ↔ v ∈ f.1 ∨ u ∈ f.1 := by
        constructor
        · rintro ⟨-, w, hwe, hwf⟩
          rw [he, Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl
          · exact Or.inl hwf
          · exact Or.inr hwf
        · rintro (h | h)
          · exact ⟨Ne.symm hfe, v, by rw [he]; exact Sym2.mem_mk_left v u, h⟩
          · exact ⟨Ne.symm hfe, u, by rw [he]; exact Sym2.mem_mk_right v u, h⟩
      by_cases hv : v ∈ f.1
      · have hu : u ∉ f.1 := fun hu => hboth ⟨hv, hu⟩
        rw [ite_eq_left (hadj.mpr (Or.inl hv)), ite_eq_left hv, ite_eq_right hu, add_zero]
      · by_cases hu : u ∈ f.1
        · rw [ite_eq_left (hadj.mpr (Or.inr hu)), ite_eq_right hv, ite_eq_left hu, zero_add]
        · rw [ite_eq_right (fun h => (hadj.mp h).elim hv hu), ite_eq_right hv, ite_eq_right hu, add_zero]
  unfold KJnKAbs.nsum yv
  rw [sum_congr rfl fun f _ => hpt f, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq',
    ite_eq_left (mem_univ e)]

/-- `|K_v| = deg v`. -/
theorem star_card (v : W) : (univ.filter fun f : EV X => v ∈ f.1).card = X.degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext e
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
    SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.2, hf⟩
  · rintro ⟨he, hv⟩
    exact ⟨⟨e, he⟩, hv, rfl⟩

/-- **The vertex stars decompose `Λ(X)`.** -/
theorem decomp (hdeg : ∀ v, X.degree v = 5) (e : Fin (Fintype.card W) ≃ W) :
    IsCliqueDecomp (lineGraphOf X) 5 (Fintype.card W) fun a => univ.filter fun f : EV X => e a ∈ f.1 := by
  refine ⟨fun a => ⟨by rw [star_card, hdeg], fun f hf g hg hfg => ⟨hfg, e a, (mem_filter.mp hf).2,
    (mem_filter.mp hg).2⟩⟩, fun f g h => ?_⟩
  obtain ⟨hfg, w, hwf, hwg⟩ := h
  refine ⟨e.symm w, ⟨mem_filter.mpr ⟨mem_univ _, by rw [Equiv.apply_symm_apply]; exact hwf⟩,
    mem_filter.mpr ⟨mem_univ _, by rw [Equiv.apply_symm_apply]; exact hwg⟩⟩, fun b hb => ?_⟩
  have h1 := (mem_filter.mp hb.1).2
  have h2 := (mem_filter.mp hb.2).2
  rw [Equiv.eq_symm_apply]
  by_contra hne
  have e1 := (Sym2.mem_and_mem_iff hne).mp ⟨h1, hwf⟩
  have e2 := (Sym2.mem_and_mem_iff hne).mp ⟨h2, hwg⟩
  exact hfg (Subtype.ext (e1.trans e2.symm))

/-- The five cases `d = 1, …, 5` with `β = 3 + √2`. -/
theorem line_final {d : ℕ} {y M S : ℝ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hkey : (d : ℝ) * M = d * y + S - (3 + Real.sqrt 2) * y) (hS1 : S ≤ 1) (hS2 : S ≤ d * y) :
    M ≤ 1 - (2 + Real.sqrt 2) / 5 := by
  obtain ⟨hra, hrb⟩ := KJnKAbs.sqrt_two_bounds
  have hr0 : 0 ≤ Real.sqrt 2 * y := by positivity
  have hry : 1.41 * y ≤ Real.sqrt 2 * y := mul_le_mul_of_nonneg_right hra.le hy0.le
  interval_cases d
  · push_cast at hkey hS2
    linarith
  · push_cast at hkey hS2
    linarith
  · push_cast at hkey hS2
    rcases le_total y (1 / 3) with hy | hy
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - Real.sqrt 2) (by linarith : (0 : ℝ) ≤ 1 / 3 - y)]
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 2) (by linarith : (0 : ℝ) ≤ y - 1 / 3)]
  · push_cast at hkey hS2
    rcases le_total y (1 / 4) with hy | hy
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 5 - Real.sqrt 2) (by linarith : (0 : ℝ) ≤ 1 / 4 - y)]
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 2 - 1) (by linarith : (0 : ℝ) ≤ y - 1 / 4)]
  · push_cast at hkey hS2
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - Real.sqrt 2) (by linarith : (0 : ℝ) ≤ 1 - y)]

/-- **The KKT bound for line graphs of triangle-free `5`-regular graphs.** -/
theorem line_kkt (htri : X.CliqueFree 3) (hdeg : ∀ v, X.degree v = 5) {l : EV X → ℝ} (hl0 : ∀ f, 0 ≤ l f)
    (hl1 : ∑ f, l f = 1) {M : ℝ}
    (hK : ∀ f, 0 < l f → KJnKAbs.nsum (lineGraphOf X).Adj l f - (1 + Real.sqrt 2) * l f = M) :
    M ≤ 1 - (2 + Real.sqrt 2) / 5 := by
  classical
  obtain ⟨f₀, -, hf₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := l) (by rw [hl1]; norm_num)
  have hf₀' : 0 < l f₀ := lt_of_le_of_ne (hl0 f₀) (Ne.symm hf₀)
  obtain ⟨w₀, hw₀⟩ : ∃ w, w ∈ f₀.1 :=
    Sym2.ind (f := fun z : Sym2 W => ∃ w, w ∈ z) (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) f₀.1
  have : Nonempty W := ⟨w₀⟩
  obtain ⟨vs, hvs⟩ := Finite.exists_max (yv l)
  have hterm : ∀ w f, 0 ≤ (if w ∈ f.1 then l f else 0) := fun w f => by
    split_ifs
    exacts [hl0 f, le_rfl]
  have hy0 : 0 < yv l vs := by
    have h1 : l f₀ ≤ yv l w₀ := by
      unfold yv
      calc l f₀ = (if w₀ ∈ f₀.1 then l f₀ else 0) := (ite_eq_left hw₀).symm
        _ ≤ _ := single_le_sum (fun f _ => hterm w₀ f) (mem_univ f₀)
    linarith [hvs w₀]
  have hy1 : yv l vs ≤ 1 := by
    rw [← hl1]
    unfold yv
    refine sum_le_sum fun f _ => ?_
    split_ifs
    exacts [le_rfl, hl0 f]
  set D := (univ.filter fun f : EV X => vs ∈ f.1).filter fun f => 0 < l f with hD
  have hyD : ∑ f ∈ D, l f = yv l vs := by
    rw [hD, sum_filter_of_ne fun f _ h => lt_of_le_of_ne (hl0 f) (Ne.symm h)]
    unfold yv
    rw [sum_filter]
  have hd1 : 1 ≤ D.card := by
    rcases Nat.eq_zero_or_pos D.card with h0 | h0
    · rw [card_eq_zero] at h0
      rw [h0, sum_empty] at hyD
      linarith
    · exact h0
  have hd5 : D.card ≤ 5 := by
    rw [← hdeg vs, ← star_card]
    exact card_le_card (filter_subset _ _)
  let oth : EV X → W := fun f => if h : vs ∈ f.1 then Sym2.Mem.other h else vs
  have hoth : ∀ f ∈ D, f.1 = s(vs, oth f) := by
    intro f hf
    have h := (mem_filter.mp (mem_filter.mp hf).1).2
    have e : oth f = Sym2.Mem.other h := dite_eq_left h
    rw [e, Sym2.other_spec]
  have hkkt : ∀ f ∈ D, yv l vs + yv l (oth f) - (3 + Real.sqrt 2) * l f = M := by
    intro f hf
    have h1 := hK f (mem_filter.mp hf).2
    rw [nsum_eq l (hoth f hf)] at h1
    linarith
  have hkey : (D.card : ℝ) * M = D.card * yv l vs + ∑ f ∈ D, yv l (oth f) - (3 + Real.sqrt 2) * yv l vs := by
    have e : ∑ f ∈ D, M = ∑ f ∈ D, (yv l vs + yv l (oth f) - (3 + Real.sqrt 2) * l f) :=
      sum_congr rfl fun f hf => (hkkt f hf).symm
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hyD] at e
    exact e
  have hS2 : ∑ f ∈ D, yv l (oth f) ≤ D.card * yv l vs := by
    have := sum_le_sum fun f (_ : f ∈ D) => hvs (oth f)
    rwa [sum_const, nsmul_eq_mul] at this
  have hS1 : ∑ f ∈ D, yv l (oth f) ≤ 1 := by
    unfold yv
    rw [sum_comm, ← hl1]
    refine sum_le_sum fun g _ => ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hc : (D.filter fun f => oth f ∈ g.1).card ≤ 1 := by
      refine card_le_one.mpr fun f hf f' hf' => ?_
      rw [mem_filter] at hf hf'
      by_contra hne
      have e1 := hoth f hf.1
      have e2 := hoth f' hf'.1
      have hne' : oth f ≠ oth f' := fun h => hne (Subtype.ext (by rw [e1, e2, h]))
      have e3 := (Sym2.mem_and_mem_iff hne').mp ⟨hf.2, hf'.2⟩
      exact htri {vs, oth f, oth f'}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨adj_of_mem e1, adj_of_mem e2, adj_of_mem e3⟩)
    have hc' : ((D.filter fun f => oth f ∈ g.1).card : ℝ) ≤ 1 := by exact_mod_cast hc
    nlinarith [hl0 g]
  exact line_final hd1 hd5 hy0 hy1 hkey hS1 hS2

theorem param5 : 0 < TwoDist.aS 5 ∧ TwoDist.aS 5 * Real.sqrt 2 = TwoDist.bS 5 ∧ TwoDist.bS 5 * 8 = 5 ∧
    TwoDist.aS 5 ≤ TwoDist.bS 5 ∧ TwoDist.bS 5 ≤ 2 * TwoDist.aS 5 := by
  obtain ⟨hr0, -, hr1, hrb⟩ := KJnK.sqrt_facts
  have hb : TwoDist.bS 5 = 5 / 8 := by
    unfold TwoDist.bS
    norm_num
  have ha0 : 0 < TwoDist.aS 5 := by
    unfold TwoDist.aS
    rw [hb]
    positivity
  have hbr : TwoDist.aS 5 * Real.sqrt 2 = TwoDist.bS 5 := div_mul_cancel₀ _ hr0.ne'
  refine ⟨ha0, hbr, by rw [hb]; norm_num, ?_, ?_⟩
  · rw [← hbr]
    nlinarith
  · rw [← hbr]
    nlinarith

/-- **`Cq(d) ≤ 1`** for the two-distance metric on `Λ(X)`. -/
theorem cap_le_one [Nonempty (EV X)] (htri : X.CliqueFree 3) (hdeg : ∀ v, X.degree v = 5) :
    capacity (TwoDist.gdist (lineGraphOf X) (TwoDist.aS 5) (TwoDist.bS 5)) ≤ 1 := by
  obtain ⟨ha0, hbr, hb, hab, hb2a⟩ := param5
  obtain ⟨-, hr2, -, -⟩ := KJnK.sqrt_facts
  set G := lineGraphOf X
  have hd := TwoDist.gdist_pseudo (G := G) ha0.le hab hb2a
  obtain ⟨l, hl, hcap⟩ := Cap.exists_capacity_eq (TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5))
  have hmax : ∀ l' ∈ simplex (EV X), Cap.qf (TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5)) l' ≤
      Cap.qf (TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5)) l := fun l' hl' => by
    have := Cap.two_qf_le_capacity (TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5)) hl'
    linarith
  have hl' := Cap.mem_simplex.mp hl
  obtain ⟨Q, hQ⟩ : ∃ Q, Cap.qf (TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5)) l = Q := ⟨_, rfl⟩
  have hc0 : 0 < (Real.sqrt 2 - 1) * TwoDist.aS 5 := by
    have : 1 < Real.sqrt 2 := by
      obtain ⟨h, -⟩ := KJnKAbs.sqrt_two_bounds
      linarith
    exact mul_pos (by linarith) ha0
  obtain ⟨M, hM⟩ : ∃ M, M = (Q - TwoDist.aS 5) / ((Real.sqrt 2 - 1) * TwoDist.aS 5) := ⟨_, rfl⟩
  have hK : ∀ T, 0 < l T → KJnKAbs.nsum G.Adj l T - (1 + Real.sqrt 2) * l T = M := by
    intro T hT
    have h1 := KJnK.kkt_eq hd hl hmax T hT
    rw [TwoDist.row_sum hl'.2, hQ, ← hbr] at h1
    rw [hM, eq_div_iff hc0.ne']
    have h3 : Real.sqrt 2 * Real.sqrt 2 * (TwoDist.aS 5 * l T) = 2 * (TwoDist.aS 5 * l T) := by rw [hr2]
    linarith
  have hMb := line_kkt htri hdeg hl'.1 hl'.2 hK
  have hsM : 5 * M ≤ 3 - Real.sqrt 2 := by linarith
  have hMc : M * ((Real.sqrt 2 - 1) * TwoDist.aS 5) = Q - TwoDist.aS 5 := by
    rw [hM]
    exact div_mul_cancel₀ _ hc0.ne'
  have h1 := mul_le_mul_of_nonneg_left hsM hc0.le
  have h2 : Real.sqrt 2 * Real.sqrt 2 * TwoDist.aS 5 = 2 * TwoDist.aS 5 := by rw [hr2]
  have h6 : 2 * Q ≤ 1 := by linarith
  rw [hcap, hQ]
  exact h6

/-- **`κ_P(Λ(X)) = κ_m(Λ(X)) = (25/4) |V(X)|`** for a triangle-free `5`-regular graph `X`. -/
theorem kappa_eq [Nonempty W] (htri : X.CliqueFree 3) (hdeg : ∀ v, X.degree v = 5) :
    kappaP (lineGraphOf X) = 25 / 4 * Fintype.card W ∧ kappaM (lineGraphOf X) = 25 / 4 * Fintype.card W := by
  obtain ⟨ha0, hbr, hb, hab, hb2a⟩ := param5
  set G := lineGraphOf X
  have hK := decomp hdeg (Fintype.equivFin W).symm
  have ht : 1 ≤ Fintype.card W := Fintype.card_pos
  have hK0 := hK.1 ⟨0, ht⟩
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by rw [hK0.1]; omega :
    1 < (univ.filter fun f : EV X => (Fintype.equivFin W).symm ⟨0, ht⟩ ∈ f.1).card)
  have : Nonempty (EV X) := ⟨u⟩
  have hadj := hK0.2 u hu v hv huv
  have hV : 2 ≤ Fintype.card (EV X) := by
    have := card_le_univ (univ.filter fun f : EV X => (Fintype.equivFin W).symm ⟨0, ht⟩ ∈ f.1)
    rw [hK0.1] at this
    omega
  have hd := TwoDist.gdist_pseudo (G := G) ha0.le hab hb2a
  have hP : IsPtolemaic (TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5)) :=
    thm_sqrt2_ptol (EV X) _ hd (TwoDist.gdist_aspect ha0 hbr)
  have hb0 : 0 < TwoDist.bS 5 := by linarith
  have hne : TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5) ≠ 0 := by
    intro h0
    have h1 : TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5) u v = 0 := by
      simpa using congrFun (congrFun h0 u) v
    rw [TwoDist.gdist_adj _ _ hadj] at h1
    linarith
  have hlow : edgeSum G (TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5)) /
      capacity (TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5)) ≤ kappaP G :=
    Cap.le_kappaOf (M := IsPtolemaic) G hV hd hP hne
  have hcap1 := cap_le_one htri hdeg
  have hcap0 := Cap.capacity_pos hd hne
  have hES : edgeSum G (TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5)) = 25 / 4 * Fintype.card W := by
    have e1 : ∀ x y, (if G.Adj x y then TwoDist.gdist G (TwoDist.aS 5) (TwoDist.bS 5) x y else 0) =
        (if G.Adj x y then TwoDist.bS 5 else 0) := by
      intro x y
      by_cases h : G.Adj x y
      · rw [ite_eq_left h, ite_eq_left h, TwoDist.gdist_adj _ _ h]
      · rw [ite_eq_right h, ite_eq_right h]
    have hcs := SDP.clique_sum G hK fun _ _ => TwoDist.bS 5
    have e2 : ∀ a, ∑ x, ∑ y, (if x ∈ (univ.filter fun f : EV X => (Fintype.equivFin W).symm a ∈ f.1) ∧
        y ∈ (univ.filter fun f : EV X => (Fintype.equivFin W).symm a ∈ f.1) ∧ x ≠ y then TwoDist.bS 5 else 0) =
        TwoDist.bS 5 * (((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) - 1)) := by
      intro a
      rw [KJnK.clique_pairs, (hK.1 a).1]
    unfold edgeSum
    simp only [e1]
    rw [hcs, sum_congr rfl fun a _ => e2 a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (Fintype.card W : ℝ) * (TwoDist.bS 5 * 8) = (Fintype.card W : ℝ) * 5 := by rw [hb]
    push_cast
    linarith
  rw [hES] at hlow
  have hX : 0 ≤ (25 / 4 : ℝ) * Fintype.card W := by positivity
  have hlow' : (25 / 4 : ℝ) * Fintype.card W ≤ kappaP G := by
    refine le_trans ?_ hlow
    rw [le_div_iff₀ hcap0]
    exact mul_le_of_le_one_right hX hcap1
  have hH := lem_hierarchy_core (EV X) G
  have hup := (hH.2.2.2.2.2.2 5 (Fintype.card W) _ (by norm_num) ht hK).2
  have hPM := hH.2.2.2.2.1
  have e5 : ((5 : ℕ) : ℝ) ^ 2 / 4 * (Fintype.card W : ℝ) = 25 / 4 * Fintype.card W := by
    push_cast
    ring
  rw [e5] at hup
  exact ⟨by linarith, by linarith⟩

end X5

/-- **`κ_P(Λ(X)) = (25/4) |V(X)|`** for every triangle-free `5`-regular graph `X` (the empty graph included). -/
theorem kappaP_line : ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj],
    X.CliqueFree 3 → (∀ v, X.degree v = 5) → kappaP (lineGraphOf X) = 25 / 4 * (Fintype.card W : ℝ) := by
  intro W _ _ X _ htri hdeg
  rcases isEmpty_or_nonempty W with hW | hW
  · have hE : IsEmpty (X5.EV X) := ⟨fun e =>
      (Sym2.ind (f := fun z : Sym2 W => False) (fun a _ => hW.false a) e.1)⟩
    have h0 : Fintype.card (X5.EV X) ≤ 1 := by
      rw [Fintype.card_eq_zero]
      norm_num
    rw [kappaP, Cap.kappaOf_eq, ite_eq_left h0, Fintype.card_eq_zero]
    norm_num
  · exact (X5.kappa_eq htri hdeg).1

end PtolCAT0
