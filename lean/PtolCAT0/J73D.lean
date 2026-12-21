import PtolCAT0.KJnKComb
import PtolCAT0.S4Max
import PtolCAT0.Bowtie

/-!
# Stars of Johnson graphs: `J(n+1,k+1)[S_a] ≅ J(n,k)`

For `a ∈ [n+1]`, the map `e ↦ {a} ∪ s_a(e)` (`s_a = Fin.succAbove a`) is a bijection from `C([n],k)` onto the star
`S_a = {T : a ∈ T}` of `J(n+1,k+1)` (`starMap`, `starMap_injective`, `exists_starMap`), and it preserves adjacency
(`adj_starMap`). Consequently:
* a Ptolemaic pseudometric `d` with `Cq(d) ≤ 1` pulls back to one on `C([n],k)` (`normSet_comp`; `Cq` cannot increase
  along any map, by pushing the weights forward);
* `∑_a ∑_{E(J(n,k))} d ∘ (s_a, s_a) = k ∑_{E(J(n+1,k+1))} d` (`sum_edgeSum_star`): an edge `TT'` of `J(n+1,k+1)` has
  `|T ∩ T'| = k` and lies in the star `S_a` iff `a ∈ T ∩ T'`.
-/

namespace PtolCAT0
namespace J73

open Finset KJnKComb

variable {n k : ℕ}

theorem notMem_map_succAbove (a : Fin (n + 1)) (s : Finset (Fin n)) : a ∉ s.map a.succAboveEmb := by
  simp [Fin.succAbove_ne]

/-- The star map `C([n],k) → S_a ⊆ C([n+1],k+1)`, `e ↦ {a} ∪ s_a(e)`. -/
def starMap (a : Fin (n + 1)) (e : JV n k) : JV (n + 1) (k + 1) :=
  ⟨insert a (e.1.map a.succAboveEmb), by rw [card_insert_of_notMem (notMem_map_succAbove a _), card_map, e.2]⟩

theorem self_mem_starMap (a : Fin (n + 1)) (e : JV n k) : a ∈ (starMap a e).1 := mem_insert_self _ _

theorem succAbove_mem_starMap (a : Fin (n + 1)) (e : JV n k) (i : Fin n) :
    a.succAbove i ∈ (starMap a e).1 ↔ i ∈ e.1 := by
  simp [starMap, Fin.succAbove_ne]

theorem starMap_injective (a : Fin (n + 1)) : Function.Injective (starMap (k := k) a) := by
  intro e e' h
  apply Subtype.ext
  ext i
  rw [← succAbove_mem_starMap a e i, ← succAbove_mem_starMap a e' i, h]

theorem map_filter_succAbove (a : Fin (n + 1)) (T : Finset (Fin (n + 1))) :
    (univ.filter fun i => a.succAbove i ∈ T).map a.succAboveEmb = T.erase a := by
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.coe_succAboveEmb, mem_erase]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Fin.succAbove_ne a i, hi⟩
  · rintro ⟨hxa, hx⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxa
    exact ⟨i, hx, rfl⟩

theorem exists_starMap (a : Fin (n + 1)) (T : JV (n + 1) (k + 1)) (h : a ∈ T.1) : ∃ e : JV n k, starMap a e = T := by
  have hc : (univ.filter fun i => a.succAbove i ∈ T.1).card = k := by
    rw [← card_map a.succAboveEmb, map_filter_succAbove, card_erase_of_mem h, T.2, Nat.add_sub_cancel]
  refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
  show insert a ((univ.filter fun i => a.succAbove i ∈ T.1).map a.succAboveEmb) = T.1
  rw [map_filter_succAbove, insert_erase h]

theorem inter_starMap (a : Fin (n + 1)) (e e' : JV n k) :
    (starMap a e).1 ∩ (starMap a e').1 = insert a ((e.1 ∩ e'.1).map a.succAboveEmb) := by
  simp only [starMap]
  rw [← insert_inter_distrib, map_inter]

theorem adj_starMap (a : Fin (n + 1)) (e e' : JV n k) :
    (johnson n k).Adj e e' ↔ (johnson (n + 1) (k + 1)).Adj (starMap a e) (starMap a e') := by
  rw [adj_iff, adj_iff, inter_starMap, card_insert_of_notMem (notMem_map_succAbove a _), card_map]
  omega

/-- Sums over `C([n],k)` along the star map are sums over the star `S_a`. -/
theorem sum_starMap (a : Fin (n + 1)) (g : JV (n + 1) (k + 1) → ℝ) :
    ∑ e : JV n k, g (starMap a e) = ∑ T, if a ∈ T.1 then g T else 0 := by
  rw [← sum_filter]
  refine sum_nbij (starMap a) (fun e _ => mem_filter.mpr ⟨mem_univ _, self_mem_starMap a e⟩)
    (fun e _ e' _ h => starMap_injective a h) (fun T hT => ?_) (fun e _ => rfl)
  obtain ⟨e, he⟩ := exists_starMap a T (mem_filter.mp hT).2
  exact ⟨e, mem_coe.mpr (mem_univ e), he⟩

/-- The pull-back of a Ptolemaic pseudometric with `Cq ≤ 1` along any map. -/
theorem normSet_comp {W V : Type} [Fintype W] [Fintype V] [DecidableEq V] (φ : W → V) {d : V → V → ℝ}
    (hd : d ∈ S4.normSet V) : (fun x y => d (φ x) (φ y)) ∈ S4.normSet W := by
  refine ⟨⟨fun x => hd.1.1 _, fun x y => hd.1.2.1 _ _, fun x y z => hd.1.2.2 _ _ _⟩,
    fun a b c e => hd.2.1 _ _ _ _, fun l hl => ?_⟩
  have h : 2 * Cap.qf d (fun u => ∑ j, l j * (if u = φ j then 1 else 0)) ≤ 1 :=
    hd.2.2 _ (Bowtie.comb_mem_simplex l φ hl.1 hl.2)
  rw [Bowtie.qf_comb] at h
  exact h

/-- `∑_a ∑_{E(J(n,k))} d ∘ (s_a, s_a) = k ∑_{E(J(n+1,k+1))} d`. -/
theorem sum_edgeSum_star (d : JV (n + 1) (k + 1) → JV (n + 1) (k + 1) → ℝ) :
    ∑ a, edgeSum (johnson n k) (fun e e' => d (starMap a e) (starMap a e')) =
      k * edgeSum (johnson (n + 1) (k + 1)) d := by
  have h1 : ∀ a : Fin (n + 1), edgeSum (johnson n k) (fun e e' => d (starMap a e) (starMap a e')) =
      (∑ T, ∑ T', (if a ∈ T.1 ∧ a ∈ T'.1 then 1 else 0) *
        (if (johnson (n + 1) (k + 1)).Adj T T' then d T T' else 0)) / 2 := by
    intro a
    unfold edgeSum
    congr 1
    simp only [adj_starMap a]
    rw [sum_starMap a (fun T => ∑ e' : JV n k,
      if (johnson (n + 1) (k + 1)).Adj T (starMap a e') then d T (starMap a e') else 0)]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_starMap a (fun T' => if (johnson (n + 1) (k + 1)).Adj T T' then d T T' else 0)]
    by_cases hT : a ∈ T.1
    · simp only [hT, true_and, ↓reduceIte]
      exact sum_congr rfl fun T' _ => by split_ifs <;> simp
    · simp [hT]
  simp only [h1]
  rw [← sum_div]
  unfold edgeSum
  rw [mul_div_assoc']
  congr 1
  rw [mul_sum, sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_sum, sum_comm]
  refine sum_congr rfl fun T' _ => ?_
  rw [← sum_mul]
  by_cases hadj : (johnson (n + 1) (k + 1)).Adj T T'
  · have hc : ∑ a : Fin (n + 1), (if a ∈ T.1 ∧ a ∈ T'.1 then (1 : ℝ) else 0) = k := by
      rw [sum_boole]
      have e : (univ.filter fun a : Fin (n + 1) => a ∈ T.1 ∧ a ∈ T'.1) = T.1 ∩ T'.1 := by
        ext x
        simp
      rw [e]
      have := adj_iff.mp hadj
      norm_cast
      omega
    rw [hc]
  · simp [hadj]

end J73

end PtolCAT0
