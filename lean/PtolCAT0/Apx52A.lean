import PtolCAT0.Spec19
import PtolCAT0.S4Cut
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Theorem 5.2(1): the combinatorics of a minimal obstruction

For a decomposition `K_1, …, K_t` of the edges of a simple graph into cliques of size `4`:

* `inter_card_le_one`: two distinct cliques share at most one vertex (`split_share` writes two cliques sharing `v` as
  `{v, x₁, x₂, x₃}` and `{v, y₁, y₂, y₃}` with seven distinct points);
* `twoTwoOn_single`, `twoTwoOn_pair`: one clique, or two cliques sharing a vertex, have a `(2,2)`-bipartition;
* `twoTwoOn_union`: `(2,2)`-bipartitions of two collections of cliques without common vertices combine;
* `cg K C`: the intersection graph of the cliques `K_a`, `a ∈ C`; `reach_of_min`: if `C` has no
  `(2,2)`-bipartition but every nonempty smaller subcollection does, then every clique of `C` is reachable from every
  other in `cg K C`.
-/

namespace PtolCAT0

open Finset

namespace Apx52

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
  {K : Fin t → Finset V}

omit [Fintype V] [DecidableRel G.Adj] in
/-- Two distinct cliques of a clique decomposition share at most one vertex. -/
theorem inter_card_le_one {s : ℕ} (hK : IsCliqueDecomp G s t K) {a b : Fin t} (hab : a ≠ b) :
    (K a ∩ K b).card ≤ 1 := by
  by_contra h
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (not_le.mp h)
  rw [mem_inter] at hu hv
  obtain ⟨c, -, huniq⟩ := hK.2 u v ((hK.1 a).2 u hu.1 v hv.1 huv)
  exact hab ((huniq a ⟨hu.1, hv.1⟩).trans (huniq b ⟨hu.2, hv.2⟩).symm)

omit [Fintype V] in
/-- A `4`-set containing `v` is `{v, x₁, x₂, x₃}`. -/
theorem exists_enum {Q : Finset V} (hQ : Q.card = 4) {v : V} (hv : v ∈ Q) :
    ∃ x : Fin 3 → V, Function.Injective x ∧ (∀ i, x i ∈ Q) ∧ (∀ i, x i ≠ v) ∧ Q = insert v (univ.image x) := by
  have hc : (Q.erase v).card = 3 := by rw [card_erase_of_mem hv, hQ]
  let e := Finset.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h), fun i => ?_, fun i => ?_, ?_⟩
  · exact (mem_erase.mp (e.symm i).2).2
  · exact (mem_erase.mp (e.symm i).2).1
  · ext w
    rw [mem_insert, mem_image]
    constructor
    · intro hw
      by_cases hwv : w = v
      · exact Or.inl hwv
      · exact Or.inr ⟨e ⟨w, mem_erase.mpr ⟨hwv, hw⟩⟩, mem_univ _, by simp⟩
    · rintro (rfl | ⟨i, -, rfl⟩)
      · exact hv
      · exact (mem_erase.mp (e.symm i).2).2

omit [Fintype V] [DecidableRel G.Adj] in
/-- Two cliques sharing `v`: `K_a = {v, x₁, x₂, x₃}` and `K_b = {v, y₁, y₂, y₃}` with seven distinct points. -/
theorem split_share (hK : IsCliqueDecomp G 4 t K) {a b : Fin t} (hab : a ≠ b) {v : V} (hva : v ∈ K a)
    (hvb : v ∈ K b) :
    ∃ x y : Fin 3 → V, Function.Injective x ∧ Function.Injective y ∧ (∀ i k, x i ≠ y k) ∧ (∀ i, x i ≠ v) ∧
      (∀ k, y k ≠ v) ∧ K a = insert v (univ.image x) ∧ K b = insert v (univ.image y) := by
  obtain ⟨x, hx, hxa, hxv, hxe⟩ := exists_enum (hK.1 a).1 hva
  obtain ⟨y, hy, hyb, hyv, hye⟩ := exists_enum (hK.1 b).1 hvb
  refine ⟨x, y, hx, hy, fun i k hik => ?_, hxv, hyv, hxe, hye⟩
  have h2 : 1 < (K a ∩ K b).card :=
    one_lt_card.mpr ⟨v, mem_inter.mpr ⟨hva, hvb⟩, x i, mem_inter.mpr ⟨hxa i, hik ▸ hyb k⟩, (hxv i).symm⟩
  exact absurd (inter_card_le_one hK hab) (not_le.mpr h2)

omit [Fintype V] [DecidableRel G.Adj] in
/-- A single clique has a `(2,2)`-bipartition. -/
theorem twoTwoOn_single (hK : IsCliqueDecomp G 4 t K) (a : Fin t) : IsTwoTwoOn K {a} := by
  obtain ⟨v, hv⟩ := card_pos.mp (by rw [(hK.1 a).1]; norm_num : 0 < (K a).card)
  obtain ⟨x, -, hxa, hxv, -⟩ := exists_enum (hK.1 a).1 hv
  let p : V → Bool := fun w => decide (w = v ∨ w = x 0)
  have hset : ((K a).filter fun w => p w = true) = {v, x 0} := by
    ext w
    simp only [p, mem_filter, decide_eq_true_eq, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨hv, Or.inl rfl⟩
      · exact ⟨hxa 0, Or.inr rfl⟩
  have htrue : ((K a).filter fun w => p w = true).card = 2 := by
    rw [hset, card_pair (hxv 0).symm]
  refine ⟨p, fun b hb => ?_⟩
  rw [mem_singleton] at hb
  subst hb
  have hsum := S4.card_true_add_false p (K b)
  rw [htrue, (hK.1 b).1] at hsum
  exact ⟨htrue, by omega⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Two cliques sharing a vertex have a `(2,2)`-bipartition. -/
theorem twoTwoOn_pair (hK : IsCliqueDecomp G 4 t K) {a b : Fin t} (hab : a ≠ b) {v : V} (hva : v ∈ K a)
    (hvb : v ∈ K b) : IsTwoTwoOn K {a, b} := by
  obtain ⟨x, y, hx, hy, hxy, hxv, hyv, hxe, hye⟩ := split_share hK hab hva hvb
  let p : V → Bool := fun w => decide (w = v ∨ w = x 0 ∨ w = y 0)
  have hya : y 0 ∉ K a := by
    rw [hxe, mem_insert, mem_image]
    rintro (h | ⟨i, -, hi⟩)
    · exact hyv 0 h
    · exact hxy i 0 hi
  have hxb : x 0 ∉ K b := by
    rw [hye, mem_insert, mem_image]
    rintro (h | ⟨k, -, hk⟩)
    · exact hxv 0 h
    · exact hxy 0 k hk.symm
  have hxa : x 0 ∈ K a := by
    rw [hxe]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have hyb : y 0 ∈ K b := by
    rw [hye]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have hseta : ((K a).filter fun w => p w = true) = {v, x 0} := by
    ext w
    simp only [p, mem_filter, decide_eq_true_eq, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hw) hya
    · rintro (rfl | rfl)
      · exact ⟨hva, Or.inl rfl⟩
      · exact ⟨hxa, Or.inr (Or.inl rfl)⟩
  have hsetb : ((K b).filter fun w => p w = true) = {v, y 0} := by
    ext w
    simp only [p, mem_filter, decide_eq_true_eq, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw, h | h | h⟩
      · exact Or.inl h
      · exact absurd (h ▸ hw) hxb
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨hvb, Or.inl rfl⟩
      · exact ⟨hyb, Or.inr (Or.inr rfl)⟩
  have htrue : ∀ c ∈ ({a, b} : Finset (Fin t)), ((K c).filter fun w => p w = true).card = 2 := by
    intro c hc
    rw [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · rw [hseta, card_pair (hxv 0).symm]
    · rw [hsetb, card_pair (hyv 0).symm]
  refine ⟨p, fun c hc => ⟨htrue c hc, ?_⟩⟩
  have hsum := S4.card_true_add_false p (K c)
  rw [htrue c hc, (hK.1 c).1] at hsum
  omega

omit [Fintype V] in
/-- `(2,2)`-bipartitions of two collections of cliques without common vertices combine. -/
theorem twoTwoOn_union {C₁ C₂ : Finset (Fin t)} (hdisj : ∀ a ∈ C₁, ∀ b ∈ C₂, Disjoint (K a) (K b))
    (h₁ : IsTwoTwoOn K C₁) (h₂ : IsTwoTwoOn K C₂) : IsTwoTwoOn K (C₁ ∪ C₂) := by
  classical
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  let p : V → Bool := fun w => if ∃ a ∈ C₁, w ∈ K a then p₁ w else p₂ w
  refine ⟨p, fun c hc => ?_⟩
  rcases mem_union.mp hc with hc | hc
  · have e : ∀ w ∈ K c, p w = p₁ w := fun w hw => ite_eq_left ⟨c, hc, hw⟩
    have e1 : ((K c).filter fun w => p w = true) = (K c).filter fun w => p₁ w = true :=
      filter_congr fun w hw => by rw [e w hw]
    have e2 : ((K c).filter fun w => p w = false) = (K c).filter fun w => p₁ w = false :=
      filter_congr fun w hw => by rw [e w hw]
    rw [e1, e2]
    exact hp₁ c hc
  · have e : ∀ w ∈ K c, p w = p₂ w := by
      intro w hw
      refine ite_eq_right ?_
      rintro ⟨a, ha, hwa⟩
      exact disjoint_left.mp (hdisj a ha c hc) hwa hw
    have e1 : ((K c).filter fun w => p w = true) = (K c).filter fun w => p₂ w = true :=
      filter_congr fun w hw => by rw [e w hw]
    have e2 : ((K c).filter fun w => p w = false) = (K c).filter fun w => p₂ w = false :=
      filter_congr fun w hw => by rw [e w hw]
    rw [e1, e2]
    exact hp₂ c hc

omit [Fintype V] [DecidableEq V] in
/-- The intersection graph of the cliques `K_a`, `a ∈ C`. -/
def cg (K : Fin t → Finset V) (C : Finset (Fin t)) : SimpleGraph {a // a ∈ C} where
  Adj a b := a ≠ b ∧ ∃ w, w ∈ K a.1 ∧ w ∈ K b.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨w, h1, h2⟩ := h.2; exact ⟨w, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] in
/-- **Connectivity of a minimal obstruction**: if `C` has no `(2,2)`-bipartition but every nonempty smaller
subcollection does, every clique of `C` is reachable from `a₀` in the intersection graph. -/
theorem reach_of_min {C : Finset (Fin t)} (hC : ¬ IsTwoTwoOn K C)
    (hmin : ∀ C' ⊆ C, C'.Nonempty → C'.card < C.card → IsTwoTwoOn K C') {a₀ : Fin t} (ha₀ : a₀ ∈ C) :
    ∀ b (hb : b ∈ C), (cg K C).Reachable ⟨a₀, ha₀⟩ ⟨b, hb⟩ := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨b₀, hb₀, hnr⟩ := hne
  let R : Fin t → Prop := fun b => ∃ hb : b ∈ C, (cg K C).Reachable ⟨a₀, ha₀⟩ ⟨b, hb⟩
  let C₁ := C.filter R
  let C₂ := C.filter fun b => ¬ R b
  have hU : C₁ ∪ C₂ = C := filter_union_filter_not_eq _ _
  have hD : Disjoint C₁ C₂ := disjoint_filter_filter_not _ _ _
  have hcard : C₁.card + C₂.card = C.card := by rw [← card_union_of_disjoint hD, hU]
  have h₁ne : C₁.Nonempty := ⟨a₀, mem_filter.mpr ⟨ha₀, ha₀, SimpleGraph.Reachable.refl _⟩⟩
  have h₂ne : C₂.Nonempty := ⟨b₀, mem_filter.mpr ⟨hb₀, fun ⟨_, h⟩ => hnr h⟩⟩
  have hc₁ := card_pos.mpr h₁ne
  have hc₂ := card_pos.mpr h₂ne
  have h₁ := hmin C₁ (filter_subset _ _) h₁ne (by omega)
  have h₂ := hmin C₂ (filter_subset _ _) h₂ne (by omega)
  have hdisj : ∀ a ∈ C₁, ∀ b ∈ C₂, Disjoint (K a) (K b) := by
    intro a ha b hb
    rw [disjoint_left]
    intro w hwa hwb
    obtain ⟨haC, hra⟩ := (mem_filter.mp ha).2
    have hbC := (mem_filter.mp hb).1
    have hnrb := (mem_filter.mp hb).2
    have hab : a ≠ b := by
      rintro rfl
      exact hnrb ⟨haC, hra⟩
    have hadj : (cg K C).Adj ⟨a, haC⟩ ⟨b, hbC⟩ := ⟨fun h => hab (congrArg Subtype.val h), w, hwa, hwb⟩
    exact hnrb ⟨hbC, hra.trans hadj.reachable⟩
  have hall := twoTwoOn_union hdisj h₁ h₂
  rw [hU] at hall
  exact hC hall

end Apx52

end PtolCAT0
