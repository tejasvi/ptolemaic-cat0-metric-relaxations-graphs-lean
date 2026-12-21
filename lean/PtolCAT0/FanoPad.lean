import PtolCAT0.Girth4
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The padded Fano plane with pendant cliques

The padded Fano plane `F₇` has the `14` vertices `Fin 14`: the points `0, …, 6` of `PG(2,2)` and one private vertex
`w_i = 7 + i` for each line `L_i = {i, i + 1, i + 3}` (mod `7`); its cliques are `Q_i = L_i ∪ {w_i}`. The graph
`G_{7+n}` adds `n` pendant cliques `{2, (j,0), (j,1), (j,2)}` on fresh vertices, attached at the point `2`; its vertex
type is `Fin 14 ⊕ (Fin n × Fin 3)` and it is the clique expansion of its `7 + n` cliques.

* `decomp`: two distinct cliques share at most one vertex, so the cliques decompose `G_{7+n}` (`Girth4.decomp`).
* `connected`: every vertex is joined to the point `2` through at most two cliques.
* `not_twoTwo`: every `2`-colouring of `PG(2,2)` has a monochromatic line (`fano_mono`, checked over the `2⁷`
  colourings), and a clique containing three vertices of one colour is not split `(2,2)` (`not_mono_of_twoTwo`).
* `gtCol`, `fano_prof`, `pend_prof`, `fano_cross01`, …: a `3`-colouring and the colour counts of the cliques: `Q_0`
  has profile `(1, 2, 1)` and every other clique has profile `(2, 1, 1)`, so the colour classes have `14`, `13`, `8`
  cross edges in `F₇`, and each pendant clique adds `2`, `2`, `1`.
-/

namespace PtolCAT0

open Finset

namespace FanoPad

/-! ### The cliques -/

/-- The cliques `Q_i = L_i ∪ {w_i}` of the padded Fano plane: the lines `L_i = {i, i + 1, i + 3}` (mod `7`) of
`PG(2,2)` on the points `0, …, 6`, each with its private vertex `w_i = 7 + i`. -/
def fanoQ : Fin 7 → Finset (Fin 14) :=
  ![{0, 1, 3, 7}, {1, 2, 4, 8}, {2, 3, 5, 9}, {3, 4, 6, 10}, {4, 5, 0, 11}, {5, 6, 1, 12}, {6, 0, 2, 13}]

theorem fanoQ_card : ∀ i, (fanoQ i).card = 4 := by decide

theorem fanoQ_inter : ∀ i j, i ≠ j → (fanoQ i ∩ fanoQ j).card ≤ 1 := by decide

/-- The vertices of `G_{7+n}`: the padded Fano plane and three fresh vertices for each pendant clique. -/
abbrev GtV (n : ℕ) : Type := Fin 14 ⊕ (Fin n × Fin 3)

/-- The `j`-th pendant clique: the point `2` and the fresh vertices `(j, 0)`, `(j, 1)`, `(j, 2)`. -/
def pendQ {n : ℕ} (j : Fin n) : Finset (GtV n) :=
  insert (Sum.inl 2) (univ.image fun k : Fin 3 => Sum.inr (j, k))

/-- The `7 + n` cliques of `G_{7+n}`: the cliques of the padded Fano plane, then the pendant cliques. -/
def gtClique (n : ℕ) : Fin (7 + n) → Finset (GtV n) :=
  Fin.addCases (fun i => (fanoQ i).map Function.Embedding.inl) pendQ

/-- The graph `G_{7+n}`: the clique expansion of its cliques. -/
abbrev gtGraph (n : ℕ) : SimpleGraph (GtV n) := cliqueExpansion (gtClique n)

variable {n : ℕ}

theorem gtClique_fano (i : Fin 7) : gtClique n (Fin.castAdd n i) = (fanoQ i).map Function.Embedding.inl := by
  simp only [gtClique, Fin.addCases_left]

theorem gtClique_pend (j : Fin n) : gtClique n (Fin.natAdd 7 j) = pendQ j := by
  simp only [gtClique, Fin.addCases_right]

theorem mem_pendQ {j : Fin n} {v : GtV n} : v ∈ pendQ j ↔ v = Sum.inl 2 ∨ ∃ k, Sum.inr (j, k) = v := by
  simp [pendQ]

theorem pendQ_card (j : Fin n) : (pendQ j).card = 4 := by
  have hinj : Function.Injective fun k : Fin 3 => (Sum.inr (j, k) : GtV n) := fun k k' h => by simpa using h
  have hnot : (Sum.inl 2 : GtV n) ∉ univ.image fun k : Fin 3 => (Sum.inr (j, k) : GtV n) := by simp
  rw [pendQ, card_insert_of_notMem hnot, card_image_of_injective _ hinj]
  simp

theorem inl_mem_fano {i : Fin 7} {x : Fin 14} (h : x ∈ fanoQ i) :
    (Sum.inl x : GtV n) ∈ gtClique n (Fin.castAdd n i) := by
  rw [gtClique_fano]
  exact mem_map_of_mem Function.Embedding.inl h

theorem two_mem_pend (j : Fin n) : (Sum.inl 2 : GtV n) ∈ gtClique n (Fin.natAdd 7 j) := by
  rw [gtClique_pend]
  exact mem_insert_self _ _

theorem fresh_mem_pend (j : Fin n) (k : Fin 3) : (Sum.inr (j, k) : GtV n) ∈ gtClique n (Fin.natAdd 7 j) := by
  rw [gtClique_pend, mem_pendQ]
  exact Or.inr ⟨k, rfl⟩

theorem gtClique_card (a : Fin (7 + n)) : (gtClique n a).card = 4 := by
  induction a using Fin.addCases with
  | left i => rw [gtClique_fano, card_map]; exact fanoQ_card i
  | right j => rw [gtClique_pend]; exact pendQ_card j

theorem card_le_one_of_eq {α : Type*} {s : Finset α} {x : α} (h : ∀ v ∈ s, v = x) : s.card ≤ 1 :=
  card_le_one.mpr fun a ha b hb => (h a ha).trans (h b hb).symm

theorem fano_pend_eq {i : Fin 7} {j : Fin n} :
    ∀ v ∈ (fanoQ i).map Function.Embedding.inl ∩ pendQ j, v = Sum.inl 2 := by
  intro v hv
  rw [mem_inter, mem_map, mem_pendQ] at hv
  obtain ⟨⟨x, -, rfl⟩, h | ⟨k, hk⟩⟩ := hv
  · exact h
  · simp at hk

theorem pend_pend_eq {j j' : Fin n} (h : j ≠ j') : ∀ v ∈ pendQ j ∩ pendQ j', v = Sum.inl 2 := by
  intro v hv
  rw [mem_inter, mem_pendQ, mem_pendQ] at hv
  obtain ⟨h1 | ⟨k, rfl⟩, h2 | ⟨k', hk'⟩⟩ := hv
  · exact h1
  · exact h1
  · exact h2
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at hk'
    exact absurd hk'.1.symm h

/-- Two distinct cliques of `G_{7+n}` share at most one vertex. -/
theorem gtClique_inter (a b : Fin (7 + n)) (hab : a ≠ b) : (gtClique n a ∩ gtClique n b).card ≤ 1 := by
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left k =>
      have hik : i ≠ k := fun h => hab (by rw [h])
      rw [gtClique_fano, gtClique_fano, ← map_inter, card_map]
      exact fanoQ_inter i k hik
    | right j =>
      rw [gtClique_fano, gtClique_pend]
      exact card_le_one_of_eq fano_pend_eq
  | right j =>
    induction b using Fin.addCases with
    | left i =>
      rw [gtClique_fano, gtClique_pend, inter_comm]
      exact card_le_one_of_eq fano_pend_eq
    | right j' =>
      have hjj : j ≠ j' := fun h => hab (by rw [h])
      rw [gtClique_pend, gtClique_pend]
      exact card_le_one_of_eq (pend_pend_eq hjj)

/-- The cliques decompose `G_{7+n}`: `7 + n` cliques of size `4`. -/
theorem decomp (n : ℕ) : IsCliqueDecomp (gtGraph n) 4 (7 + n) (gtClique n) :=
  Girth4.decomp gtClique_card gtClique_inter

/-! ### Connectivity -/

theorem reach_of_mem {a : Fin (7 + n)} {u v : GtV n} (hu : u ∈ gtClique n a) (hv : v ∈ gtClique n a) :
    (gtGraph n).Reachable u v := by
  by_cases h : u = v
  · subst h
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨h, a, hu, hv⟩

/-- Every vertex of `F₇` lies in a clique meeting a clique through the point `2`. -/
theorem fano_reach : ∀ x : Fin 14, ∃ i k : Fin 7, ∃ y : Fin 14,
    2 ∈ fanoQ i ∧ y ∈ fanoQ i ∧ y ∈ fanoQ k ∧ x ∈ fanoQ k := by decide

/-- `G_{7+n}` is connected. -/
theorem connected (n : ℕ) : (gtGraph n).Connected := by
  have hroot : ∀ v : GtV n, (gtGraph n).Reachable (Sum.inl 2) v := by
    rintro (x | ⟨j, k⟩)
    · obtain ⟨i, k, y, h2, hyi, hyk, hxk⟩ := fano_reach x
      exact (reach_of_mem (inl_mem_fano h2) (inl_mem_fano hyi)).trans
        (reach_of_mem (inl_mem_fano hyk) (inl_mem_fano hxk))
    · exact reach_of_mem (two_mem_pend j) (fresh_mem_pend j k)
  exact { preconnected := fun u v => (hroot u).symm.trans (hroot v), nonempty := ⟨Sum.inl 2⟩ }

/-! ### No `(2,2)`-bipartition -/

/-- A `4`-set split `(2,2)` by `p` contains no three distinct vertices of one colour. -/
theorem not_mono_of_twoTwo {α : Type*} [DecidableEq α] {Q : Finset α} {p : α → Bool} {x y z : α}
    (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : (Q.filter fun v => p v = true).card = 2 ∧ (Q.filter fun v => p v = false).card = 2) :
    ¬ (p x = p y ∧ p y = p z) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hT, hF⟩ := h
  have key : ∀ c : Bool, p x = c → 3 ≤ (Q.filter fun v => p v = c).card := by
    intro c hc
    calc 3 = ({x, y, z} : Finset α).card := (card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩).symm
      _ ≤ _ := by
        refine card_le_card fun v hv => ?_
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hx, hc⟩
        · exact mem_filter.mpr ⟨hy, h1.symm.trans hc⟩
        · exact mem_filter.mpr ⟨hz, h2.symm.trans (h1.symm.trans hc)⟩
  cases hc : p x
  · have := key false hc
    omega
  · have := key true hc
    omega

/-- Every `2`-colouring of `PG(2,2)` has a monochromatic line. -/
theorem fano_mono (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    (b0 = b1 ∧ b1 = b3) ∨ (b1 = b2 ∧ b2 = b4) ∨ (b2 = b3 ∧ b3 = b5) ∨ (b3 = b4 ∧ b4 = b6) ∨
      (b4 = b5 ∧ b5 = b0) ∨ (b5 = b6 ∧ b6 = b1) ∨ (b6 = b0 ∧ b0 = b2) := by
  revert b0 b1 b2 b3 b4 b5 b6
  decide

/-- `G_{7+n}` has no `(2,2)`-bipartition. -/
theorem not_twoTwo (n : ℕ) : ¬ ∃ p, IsTwoTwoBipartition (gtClique n) p := by
  rintro ⟨p, hp⟩
  have hline : ∀ (i : Fin 7) (x y z : Fin 14), x ∈ fanoQ i → y ∈ fanoQ i → z ∈ fanoQ i → x ≠ y → x ≠ z →
      y ≠ z → ¬ (p (Sum.inl x) = p (Sum.inl y) ∧ p (Sum.inl y) = p (Sum.inl z)) := by
    intro i x y z hx hy hz hxy hxz hyz
    exact not_mono_of_twoTwo (inl_mem_fano hx) (inl_mem_fano hy) (inl_mem_fano hz)
      (fun h => hxy (Sum.inl_injective h)) (fun h => hxz (Sum.inl_injective h))
      (fun h => hyz (Sum.inl_injective h)) (hp (Fin.castAdd n i))
  rcases fano_mono (p (Sum.inl 0)) (p (Sum.inl 1)) (p (Sum.inl 2)) (p (Sum.inl 3)) (p (Sum.inl 4))
      (p (Sum.inl 5)) (p (Sum.inl 6)) with h | h | h | h | h | h | h
  · exact hline 0 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hline 1 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hline 2 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hline 3 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hline 4 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hline 5 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hline 6 6 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h

/-! ### The colouring and the colour counts of the cliques -/

/-- The colouring of the padded Fano plane: the points `2, 4, 5, 6` (off `L_0`) get `0`, the points `0, 1` get `1`, the
point `3` gets `2`, and `w_0, …, w_6` get `0, 2, 1, 1, 2, 2, 2`. -/
def fanoCol : Fin 14 → Fin 3 := ![1, 1, 0, 2, 0, 0, 0, 0, 2, 1, 1, 2, 2, 2]

/-- The colouring of `G_{7+n}`: `fanoCol` on the padded Fano plane and `(j, k) ↦ k` on the pendant cliques. -/
def gtCol (n : ℕ) : GtV n → Fin 3 := Sum.elim fanoCol fun jk => jk.2

theorem gtCol_two : gtCol n (Sum.inl 2) = 0 := rfl

theorem gtCol_inr (j : Fin n) (k : Fin 3) : gtCol n (Sum.inr (j, k)) = k := rfl

theorem fano_prof (i : Fin 7) (c : Fin 3) :
    ((gtClique n (Fin.castAdd n i)).filter fun v => gtCol n v = c).card =
      ((fanoQ i).filter fun x => fanoCol x = c).card := by
  rw [gtClique_fano, card_filter, card_filter, sum_map]
  rfl

/-- Each pendant clique has profile `(2, 1, 1)`. -/
theorem pend_prof (j : Fin n) (c : Fin 3) :
    ((gtClique n (Fin.natAdd 7 j)).filter fun v => gtCol n v = c).card = if c = 0 then 2 else 1 := by
  have hinj : Set.InjOn (fun k : Fin 3 => (Sum.inr (j, k) : GtV n)) (univ : Finset (Fin 3)) := by
    intro k _ k' _ h
    simpa using h
  have hnot : (Sum.inl 2 : GtV n) ∉ univ.image fun k : Fin 3 => (Sum.inr (j, k) : GtV n) := by simp
  rw [gtClique_pend, card_filter, pendQ, sum_insert hnot, sum_image hinj, Fin.sum_univ_three]
  simp only [gtCol_two, gtCol_inr]
  fin_cases c <;> rfl

theorem pend_card0 (j : Fin n) : ((gtClique n (Fin.natAdd 7 j)).filter fun v => gtCol n v = 0).card = 2 :=
  pend_prof j 0

theorem pend_card1 (j : Fin n) : ((gtClique n (Fin.natAdd 7 j)).filter fun v => gtCol n v = 1).card = 1 :=
  pend_prof j 1

theorem pend_card2 (j : Fin n) : ((gtClique n (Fin.natAdd 7 j)).filter fun v => gtCol n v = 2).card = 1 :=
  pend_prof j 2

/-- The padded Fano plane has `14` cross edges between the colours `0` and `1`. -/
theorem fano_cross01 : ∑ i : Fin 7, (((fanoQ i).filter fun x => fanoCol x = 0).card : ℝ) *
    ((fanoQ i).filter fun x => fanoCol x = 1).card = 14 := by
  exact_mod_cast (by decide : ∑ i : Fin 7, ((fanoQ i).filter fun x => fanoCol x = 0).card *
    ((fanoQ i).filter fun x => fanoCol x = 1).card = 14)

/-- The padded Fano plane has `13` cross edges between the colours `0` and `2`. -/
theorem fano_cross02 : ∑ i : Fin 7, (((fanoQ i).filter fun x => fanoCol x = 0).card : ℝ) *
    ((fanoQ i).filter fun x => fanoCol x = 2).card = 13 := by
  exact_mod_cast (by decide : ∑ i : Fin 7, ((fanoQ i).filter fun x => fanoCol x = 0).card *
    ((fanoQ i).filter fun x => fanoCol x = 2).card = 13)

/-- The padded Fano plane has `8` cross edges between the colours `1` and `2`. -/
theorem fano_cross12 : ∑ i : Fin 7, (((fanoQ i).filter fun x => fanoCol x = 1).card : ℝ) *
    ((fanoQ i).filter fun x => fanoCol x = 2).card = 8 := by
  exact_mod_cast (by decide : ∑ i : Fin 7, ((fanoQ i).filter fun x => fanoCol x = 1).card *
    ((fanoQ i).filter fun x => fanoCol x = 2).card = 8)

end FanoPad

end PtolCAT0
