import PtolCAT0.Apx52A
import PtolCAT0.ApxGadget
import PtolCAT0.ApxStep2
import PtolCAT0.ApxStep1
import PtolCAT0.KKT

/-!
# Theorem 5.2(1): telescoping and the separating balls

Let `d` be a Ptolemaic pseudometric with `Cq(d) ≤ 1` and `C` a collection of cliques (from a `K₄`-decomposition)
with total defect `Δ_C = ∑_{a ∈ C} δ_{K_a} < 1/44`.

* `walk_bound`, `path_sum_le`, `tele_C` (telescoping): for a `1`-Lipschitz `f` and cliques `K_{a₀}`, `K_b` joined by a
  path in the intersection graph, Theorem 5.1(2) (`P_min ≤ (9/2)(δ + δ')` for two cliques sharing a vertex) on each
  step gives `|∑_{K_{a₀}} f − ∑_{K_b} f| ≤ 9 Δ_C` (each clique occurs in at most two steps of a path).
* `defect4`, `cross_of_min`: if the clique `K_{a₀} = {y₀, y₁, y₂, y₃}` has `δ₀ < 1/132` and `{y₀y₁, y₂y₃}` is the pair
  of opposite edges of smallest sum, then the other two pairs have sums `≥ 1 − δ₀/2` (all distances are `≤ 1`), and by
  Lemma 3.2(3) (opposite edges differ by at most `2√δ₀`) every cross edge between `{y₀, y₁}` and `{y₂, y₃}` has length
  `≥ 1/2 − δ₀/4 − √δ₀ > 1/2 − 1/528 − 47/528 = 9/22`, since `δ₀ < 1/132 < (47/528)²`.
* `ball_core`, `ball_split`: with `r = 9/44`, the `1`-Lipschitz bumps `f_i = max(r − d(·, S_i), 0)` of the two sides
  `S_0 = {y₀, y₁}`, `S_1 = {y₂, y₃}` have `∑_{K_{a₀}} f_i = 2r`, so `∑_{K_b} f_i > 2r − 9Δ_C > r` for every `b ∈ C`:
  every `K_b` meets each of the disjoint balls `B°(S_i, r)` in at least, hence exactly, two points, and
  `π = [d(·, S_0) < r]` is a `(2,2)`-bipartition of `C`.
-/

namespace PtolCAT0

open Finset

namespace Apx52

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
  {K : Fin t → Finset V}

/-! ### Telescoping along paths -/

/-- Telescoping along a walk. -/
theorem walk_bound {α : Type*} {H : SimpleGraph α} (S δ : α → ℝ) (c : ℝ)
    (hstep : ∀ a b, H.Adj a b → |S a - S b| ≤ c * (δ a + δ b)) {u v : α} (w : H.Walk u v) :
    |S u - S v| ≤ c * (w.darts.map fun e => δ e.fst + δ e.snd).sum := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, mul_add]
    exact (abs_sub_le _ _ _).trans (add_le_add (hstep _ _ h) ih)

/-- Along a path every vertex occurs at most once as a first and once as a second endpoint of a dart. -/
theorem path_sum_le {α : Type*} [Fintype α] [DecidableEq α] {H : SimpleGraph α} (δ : α → ℝ) (hδ : ∀ a, 0 ≤ δ a)
    {u v : α} (w : H.Walk u v) (hw : w.IsPath) :
    (w.darts.map fun e => δ e.fst + δ e.snd).sum ≤ 2 * ∑ a, δ a := by
  rw [List.sum_map_add]
  have h1 : (w.darts.map fun e => δ e.fst).sum = (w.support.dropLast.map δ).sum := by
    simp only [← SimpleGraph.Walk.map_fst_darts, List.map_map, Function.comp_def]
  have h2 : (w.darts.map fun e => δ e.snd).sum = (w.support.tail.map δ).sum := by
    simp only [← SimpleGraph.Walk.map_snd_darts, List.map_map, Function.comp_def]
  have hle : ∀ l : List α, l.Nodup → (l.map δ).sum ≤ ∑ a, δ a := by
    intro l hl
    rw [← List.sum_toFinset δ hl]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hδ a
  have n1 := hw.support_nodup.sublist (List.dropLast_sublist _)
  have n2 := hw.support_nodup.sublist (List.tail_sublist _)
  rw [h1, h2]
  linarith [hle _ n1, hle _ n2]

omit [DecidableRel G.Adj] in
/-- **Telescoping** over a connected collection of cliques with total defect `< 1/44`. -/
theorem tele_C (hbow : stmt_thm_bowtie) (hK : IsCliqueDecomp G 4 t K) {d : V → V → ℝ} (hd : IsPseudometric d)
    (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) {C : Finset (Fin t)} (hsum : ∑ a ∈ C, defect d (K a) < 1 / 44)
    {a₀ : Fin t} (ha₀ : a₀ ∈ C) (hreach : ∀ b (hb : b ∈ C), (cg K C).Reachable ⟨a₀, ha₀⟩ ⟨b, hb⟩)
    (f : V → ℝ) (hf : ∀ x y, |f x - f y| ≤ d x y) :
    ∀ b ∈ C, |∑ w ∈ K a₀, f w - ∑ w ∈ K b, f w| ≤ 9 * ∑ a ∈ C, defect d (K a) := by
  have hnn : ∀ a, 0 ≤ defect d (K a) := fun a => defect_nonneg_card4 hd hcap (hK.1 a).1
  let S : {a // a ∈ C} → ℝ := fun x => ∑ w ∈ K x.1, f w
  let δ : {a // a ∈ C} → ℝ := fun x => defect d (K x.1)
  have hstep : ∀ x y, (cg K C).Adj x y → |S x - S y| ≤ 9 / 2 * (δ x + δ y) := by
    rintro x y ⟨hxy, w, hwx, hwy⟩
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    obtain ⟨xs, ys, hx, hy, hxys, hxv, hyv, hxe, hye⟩ := split_share hK hne hwx hwy
    have hpair : defect d (K x.1) + defect d (K y.1) ≤ ∑ a ∈ C, defect d (K a) := by
      have h := sum_le_sum_of_subset_of_nonneg (f := fun a => defect d (K a))
        (insert_subset_iff.mpr ⟨x.2, singleton_subset_iff.mpr y.2⟩) (fun a _ _ => hnn a)
      rwa [sum_pair hne] at h
    have hδ : defect d (insert w (univ.image xs)) + defect d (insert w (univ.image ys)) ≤ 1 / 44 := by
      rw [← hxe, ← hye]
      linarith
    have hb := Apx.step_bound hbow hd hP hcap w xs ys hx hy hxys hxv hyv hδ f hf
    show |∑ z ∈ K x.1, f z - ∑ z ∈ K y.1, f z| ≤ 9 / 2 * (defect d (K x.1) + defect d (K y.1))
    rw [hxe, hye]
    exact hb
  intro b hb
  obtain ⟨wk⟩ := hreach b hb
  have h1 := walk_bound S δ (9 / 2) hstep wk.bypass
  have h2 := path_sum_le δ (fun x => hnn x.1) wk.bypass wk.bypass_isPath
  have h3 : ∑ x : {a // a ∈ C}, δ x = ∑ a ∈ C, defect d (K a) := sum_coe_sort C (fun a => defect d (K a))
  rw [h3] at h2
  have h4 : |S ⟨a₀, ha₀⟩ - S ⟨b, hb⟩| ≤ 9 * ∑ a ∈ C, defect d (K a) := by linarith
  exact h4

/-! ### The opposite pairs of the minimal clique -/

omit [Fintype V] in
/-- The defect of a `4`-clique: `δ = 4 − ∑` of the six distances. -/
theorem defect4 {d : V → V → ℝ} (hd : IsPseudometric d) {a b c e : V}
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e) :
    defect d {a, b, c, e} = 4 - (d a b + d a c + d a e + d b c + d b e + d c e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hcard : ({a, b, c, e} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [h1, h2, h3]), card_insert_of_notMem (by simp [h4, h5]), card_pair h6]
  unfold defect
  rw [hcard, ApxStep2.sum4 h1 h2 h3 h4 h5 h6, ApxStep2.sum4 h1 h2 h3 h4 h5 h6, ApxStep2.sum4 h1 h2 h3 h4 h5 h6,
    ApxStep2.sum4 h1 h2 h3 h4 h5 h6, ApxStep2.sum4 h1 h2 h3 h4 h5 h6]
  rw [hd.1 a, hd.1 b, hd.1 c, hd.1 e, hd.2.1 b a, hd.2.1 c a, hd.2.1 e a, hd.2.1 c b, hd.2.1 e b, hd.2.1 e c]
  push_cast
  ring

theorem sqrt_lt_of {δ : ℝ} (h0 : 0 ≤ δ) (h : δ < 1 / 132) : Real.sqrt δ < 47 / 528 := by
  have e : Real.sqrt ((47 / 528) ^ 2) = 47 / 528 := Real.sqrt_sq (by norm_num)
  rw [← e]
  exact Real.sqrt_lt_sqrt h0 (by linarith)

/-- **The cross edges** of the minimal clique: if `{y₀y₁, y₂y₃}` is the pair of opposite edges of smallest sum and
`δ₀ < 1/132`, every edge between `{y₀, y₁}` and `{y₂, y₃}` is longer than `9/22`. -/
theorem cross_of_min {d : V → V → ℝ} (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {y₀ y₁ y₂ y₃ : V}
    (hne : y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₀ ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃)
    (hδ : defect d {y₀, y₁, y₂, y₃} < 1 / 132)
    (hm1 : d y₀ y₁ + d y₂ y₃ ≤ d y₀ y₂ + d y₁ y₃) (hm2 : d y₀ y₁ + d y₂ y₃ ≤ d y₀ y₃ + d y₁ y₂) :
    9 / 22 < d y₀ y₂ ∧ 9 / 22 < d y₀ y₃ ∧ 9 / 22 < d y₁ y₂ ∧ 9 / 22 < d y₁ y₃ := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hne
  have hcard : ({y₀, y₁, y₂, y₃} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [h01, h02, h03]), card_insert_of_notMem (by simp [h12, h13]),
      card_pair h23]
  obtain ⟨hδ0, -, -, hopp⟩ := lem_ks_kkt V d hd hcap 4 {y₀, y₁, y₂, y₃} (by norm_num) hcard
  have hδ' : ((4 : ℕ) : ℝ) ^ 2 / 4 - (∑ u ∈ ({y₀, y₁, y₂, y₃} : Finset V),
      ∑ v ∈ ({y₀, y₁, y₂, y₃} : Finset V), d u v) / 2 = defect d {y₀, y₁, y₂, y₃} := by
    unfold defect
    rw [hcard]
  rw [hδ'] at hδ0 hopp
  set δ₀ := defect d {y₀, y₁, y₂, y₃} with hδdef
  have h14 : δ₀ ≤ 1 / 4 := by linarith
  have hQ1 : ({y₀, y₁, y₂, y₃} : Finset V) = {y₀, y₂, y₁, y₃} := by
    rw [insert_comm y₁ y₂]
  have hQ2 : ({y₀, y₁, y₂, y₃} : Finset V) = {y₀, y₃, y₁, y₂} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have o1 := hopp rfl h14 y₀ y₂ y₁ y₃ hQ1 h02 h01 h03 h12.symm h23 h13
  have o2 := hopp rfl h14 y₀ y₃ y₁ y₂ hQ2 h03 h01 h02 h13.symm h23.symm h12
  rw [abs_le] at o1 o2
  have hsum := defect4 hd ⟨h01, h02, h03, h12, h13, h23⟩
  rw [← hδdef] at hsum
  have hs := sqrt_lt_of hδ0 hδ
  have b02 := Apx.dist_le_one hd hcap y₀ y₂
  have b13 := Apx.dist_le_one hd hcap y₁ y₃
  have b03 := Apx.dist_le_one hd hcap y₀ y₃
  have b12 := Apx.dist_le_one hd hcap y₁ y₂
  refine ⟨by linarith [o1.1, o1.2], by linarith [o2.1, o2.2], by linarith [o2.1, o2.2], by linarith [o1.1, o1.2]⟩

end Apx52

end PtolCAT0
