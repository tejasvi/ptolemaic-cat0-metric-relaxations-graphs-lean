import PtolCAT0.SpecSts

/-!
# Lemma 6.10: finite counts

`P01` lists the six `3`-sets `A ⊆ [6]` with `0 ∈ A` and `1 ∉ A`, one from each partition `{A, Aᶜ}` of `[6]` into
two triples separating `0` from `1`; `T3` is the set of all twenty `3`-subsets of `[6]`. For a pair `e` and a point
`x` of `[6]`:
* `cnt_step4`: `#{A ∈ P01 : e ⊆ A} − #{A ∈ P01 : e ⊆ Aᶜ} = 3·[0 ∈ e] − 3·[1 ∈ e]`;
* `cnt_mult`: `#{A ∈ P01 : x ∈ A, e ⊆ A} + #{A ∈ P01 : x ∉ A, e ⊆ Aᶜ} ≤ 1 + 2·[x ∈ e]` (`e ∪ {x}` is a triangle when
  `x ∉ e`, and lies in at most one `A` or `Aᶜ`);
* `cnt_T3`: over `T3`, `#{x ∉ A, e ⊆ A} + #{x ∈ A, e ⊆ Aᶜ} − #{x ∈ A, e ⊆ A} − #{x ∉ A, e ⊆ Aᶜ} = 4 − 12·[x ∈ e]`;
* `card_star`, `card_univ_E6`, `card_T3`: `|K_x| = 5`, `|E(K_6)| = 15`, and `|A| = |Aᶜ| = |E(A)| = |E(Aᶜ)| = 3` for
  `A ∈ T3`; `P01`, its complements and `T3`: `P01 ∪ {Aᶜ : A ∈ P01} ⊆ T3`, a disjoint union.
-/

namespace PtolCAT0

open Finset

namespace Lk6

/-- The six `3`-sets `A ∋ 0`, `A ∌ 1`. -/
def P01 : Finset (Finset (Fin 6)) := {{0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}}

/-- All `3`-subsets of `[6]`. -/
def T3 : Finset (Finset (Fin 6)) := powersetCard 3 univ

theorem card_star : ∀ x : Fin 6, (starK6 x).card = 5 := by
  decide

theorem card_univ_E6 : (univ : Finset {e : Finset (Fin 6) // e.card = 2}).card = 15 := by
  decide

theorem P01_sub : P01 ⊆ T3 := by
  decide

theorem P01c_sub : P01.image compl ⊆ T3 := by
  decide

theorem P01_disj : Disjoint P01 (P01.image compl) := by
  decide

theorem card_T3 : ∀ A ∈ T3, A.card = 3 ∧ Aᶜ.card = 3 ∧
    (univ.filter fun e : {e : Finset (Fin 6) // e.card = 2} => e.1 ⊆ A).card = 3 ∧
    (univ.filter fun e : {e : Finset (Fin 6) // e.card = 2} => e.1 ⊆ Aᶜ).card = 3 := by
  decide

theorem cnt_step4 : ∀ e : {e : Finset (Fin 6) // e.card = 2},
    (P01.filter fun A => e.1 ⊆ A).card + 3 * (if (1 : Fin 6) ∈ e.1 then 1 else 0) =
      (P01.filter fun A => e.1 ⊆ Aᶜ).card + 3 * (if (0 : Fin 6) ∈ e.1 then 1 else 0) := by
  decide

theorem cnt_mult : ∀ x : Fin 6, ∀ e : {e : Finset (Fin 6) // e.card = 2},
    (P01.filter fun A => x ∈ A ∧ e.1 ⊆ A).card + (P01.filter fun A => x ∈ Aᶜ ∧ e.1 ⊆ Aᶜ).card ≤
      1 + 2 * (if x ∈ e.1 then 1 else 0) := by
  decide

theorem cnt_T3 : ∀ x : Fin 6, ∀ e : {e : Finset (Fin 6) // e.card = 2},
    (T3.filter fun A => x ∈ Aᶜ ∧ e.1 ⊆ A).card + (T3.filter fun A => x ∈ A ∧ e.1 ⊆ Aᶜ).card +
        12 * (if x ∈ e.1 then 1 else 0) =
      (T3.filter fun A => x ∈ A ∧ e.1 ⊆ A).card + (T3.filter fun A => x ∈ Aᶜ ∧ e.1 ⊆ Aᶜ).card + 4 := by
  decide

end Lk6

end PtolCAT0
