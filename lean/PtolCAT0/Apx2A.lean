import PtolCAT0.SpecApx2
import PtolCAT0.ApxGadget

/-!
# Theorem 5.5(2): the gadgets

For the negation/anchor gadget `A_0 = K_{3,3,3,3} ∪ {Q_0}` (`GadgetV`, `gadgetClique`):
* `gc_inter`: two distinct cliques share at most one vertex; `gc_isLeft`: the cliques `L(a, b)` lie in
  `K_{3,3,3,3}`;
* `card_filter_four`: for four distinct vertices, the number of them coloured `true` is the sum of the indicators;
* `kcol`: the colouring giving rows `0, 1` of `K_{3,3,3,3}` the colour `c` and rows `2, 3` and `u`, `w` the colour `!c`;
  it splits every clique `(2,2)` (`kcol_split`);
* `k_force`: if a colouring splits every clique `L(a, b)` of `K_{3,3,3,3}` as `(2,2)`, then `(0,1)` and `(0,0)` have the
  same colour (summing over `b` for fixed `a` gives `3 f(0,a) + ∑_{r ≥ 1} ∑_x f(r,x) = 6`); `a_force`: if it also
  splits `Q_0`, then `u` has the colour opposite to `(0,0)`;
* `bits_yes`, `bits_no`: the two clause cliques `Q_{r,1} = {w_0, w_1, a, ȳ}`, `Q_{r,2} = {y, w_2, b, z}` (with
  `ȳ = !y`) are both split `(2,2)` for some `y, a, b` iff one of the literal colours `w_j` differs from `z`.
-/

namespace PtolCAT0

open Finset

namespace Apx2

theorem gc_inter : ∀ q q' : (ZMod 3 × ZMod 3) ⊕ Unit, q ≠ q' → (gadgetClique q ∩ gadgetClique q').card ≤ 1 := by
  decide

theorem gc_isLeft : ∀ p : ZMod 3 × ZMod 3, ∀ x ∈ gadgetClique (Sum.inl p), x.isLeft = true := by
  decide

theorem gc_eq_of_mem {q q' : (ZMod 3 × ZMod 3) ⊕ Unit} (hq : q ≠ q') {x y : GadgetV} (hx : x ∈ gadgetClique q)
    (hy : y ∈ gadgetClique q) (hx' : x ∈ gadgetClique q') (hy' : y ∈ gadgetClique q') : x = y :=
  Finset.card_le_one.mp (gc_inter q q' hq) x (mem_inter.mpr ⟨hx, hx'⟩) y (mem_inter.mpr ⟨hy, hy'⟩)

theorem card_filter_four {α : Type*} [DecidableEq α] (f : α → Bool) {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset α).filter fun v => f v = true).card =
      (f a).toNat + (f b).toNat + (f c).toNat + (f d).toNat := by
  have ht : ∀ x, (if f x = true then 1 else 0) = (f x).toNat := fun x => by
    cases f x <;> rfl
  rw [Finset.card_filter, sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_pair hcd,
    ht, ht, ht, ht]
  ring

theorem card_four {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset α).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]),
    card_pair hcd]

theorem gc_inl_filter (f : GadgetV → Bool) (a b : ZMod 3) :
    ((gadgetClique (Sum.inl (a, b))).filter fun v => f v = true).card =
      (f (Sum.inl (0, a))).toNat + (f (Sum.inl (1, b))).toNat + (f (Sum.inl (2, a + b))).toNat +
        (f (Sum.inl (3, a + 2 * b))).toNat :=
  card_filter_four f (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem gc_Q0_filter (f : GadgetV → Bool) :
    ((gadgetClique (Sum.inr ())).filter fun v => f v = true).card =
      (f (Sum.inl (0, 0))).toNat + (f (Sum.inl (0, 1))).toNat + (f (Sum.inr 0)).toNat + (f (Sum.inr 1)).toNat :=
  card_filter_four f (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The row colouring of a gadget whose vertex `(0,0)` has colour `c`. -/
def kcol (c : Bool) : GadgetV → Bool
  | Sum.inl (i, _) => if i.val ≤ 1 then c else !c
  | Sum.inr _ => !c

theorem kcol_split : ∀ (c : Bool) (q : (ZMod 3 × ZMod 3) ⊕ Unit),
    ((gadgetClique q).filter fun v => kcol c v = true).card = 2 := by
  decide

theorem kcol_anchor (c : Bool) : kcol c (Sum.inl (0, 0)) = c := rfl

/-- **The equality gadget**: a colouring splitting every `L(a, b)` gives `(0,1)` the colour of `(0,0)`. -/
theorem k_force (f : GadgetV → Bool)
    (h : ∀ p : ZMod 3 × ZMod 3, ((gadgetClique (Sum.inl p)).filter fun v => f v = true).card = 2) :
    f (Sum.inl (0, 1)) = f (Sum.inl (0, 0)) := by
  have e00 := gc_inl_filter f 0 0
  have e01 := gc_inl_filter f 0 1
  have e02 := gc_inl_filter f 0 2
  have e10 := gc_inl_filter f 1 0
  have e11 := gc_inl_filter f 1 1
  have e12 := gc_inl_filter f 1 2
  rw [h] at e00 e01 e02 e10 e11 e12
  simp only [show (0 : ZMod 3) + 0 = 0 from rfl, show (0 : ZMod 3) + 2 * 0 = 0 from rfl,
    show (0 : ZMod 3) + 1 = 1 from rfl, show (0 : ZMod 3) + 2 * 1 = 2 from rfl,
    show (0 : ZMod 3) + 2 = 2 from rfl, show (0 : ZMod 3) + 2 * 2 = 1 from rfl,
    show (1 : ZMod 3) + 0 = 1 from rfl, show (1 : ZMod 3) + 2 * 0 = 1 from rfl,
    show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) + 2 * 1 = 0 from rfl,
    show (1 : ZMod 3) + 2 = 0 from rfl, show (1 : ZMod 3) + 2 * 2 = 2 from rfl] at e00 e01 e02 e10 e11 e12
  have hb : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
  have h3 : (f (Sum.inl (0, 1))).toNat = (f (Sum.inl (0, 0))).toNat := by
    have := hb (f (Sum.inl (0, 1)))
    have := hb (f (Sum.inl (0, 0)))
    omega
  revert h3
  cases f (Sum.inl (0, 1)) <;> cases f (Sum.inl (0, 0)) <;> decide

/-- **The negation gadget**: a colouring splitting every clique of `A_0` gives `u` the colour opposite to `(0,0)`. -/
theorem a_force (f : GadgetV → Bool)
    (h : ∀ q : (ZMod 3 × ZMod 3) ⊕ Unit, ((gadgetClique q).filter fun v => f v = true).card = 2) :
    f (Sum.inr 0) = !f (Sum.inl (0, 0)) := by
  have hk := k_force f fun p => h (Sum.inl p)
  have hq := gc_Q0_filter f
  rw [h, hk] at hq
  revert hq
  cases f (Sum.inl (0, 0)) <;> cases f (Sum.inr 0) <;> cases f (Sum.inr 1) <;> decide

/-- The clause cliques can be split when the clause is satisfied (`z` coloured `false`). -/
theorem bits_yes : ∀ l0 l1 l2 : Bool, (l0 || l1 || l2) = true →
    l0.toNat + l1.toNat + (!(l0 && l1)).toNat + (!(l0 || l1)).toNat = 2 ∧
      (l0 || l1).toNat + l2.toNat + (!(l2 && (l0 || l1))).toNat + false.toNat = 2 := by
  decide

/-- If both clause cliques are split, some literal colour differs from `z`. -/
theorem bits_no : ∀ z w0 w1 w2 y a b : Bool, w0.toNat + w1.toNat + a.toNat + (!y).toNat = 2 →
    y.toNat + w2.toNat + b.toNat + z.toNat = 2 → (xor w0 z || xor w1 z || xor w2 z) = true := by
  decide

end Apx2

end PtolCAT0
