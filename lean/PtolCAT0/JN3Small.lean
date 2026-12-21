import PtolCAT0.KJnKComb
import PtolCAT0.S4Cut
import PtolCAT0.Hierarchy
import PtolCAT0.Spec9
/-!
# Theorem 6.9(1): `J(4,3)` and `J(5,3)`

The cliques `K↑_U = {T ⊂ U}`, `|U| = k + 1`, decompose the edges of `J(n,k)` (an edge `{T, T'}` lies only in
`K↑_{T ∪ T'}`). For `n = k + 1` this is the single clique `K↑_{[n]}` (`decomp_single`); for `n = k + 2` the cliques
are `K↑_{[n] ∖ {a}}`, `a ∈ [n]` (`decomp_erase`). So `J(4,3) ≅ K_4` and `J(5,3)` are `K_4`-decomposed, with `t = 1`
and `t = 5`. Both decompositions have a `(2,2)`-bipartition: on `J(4,3)`, split by whether the missing point is in
`{0, 1}`; on `J(5,3)`, split by whether the two missing points are cyclically consecutive in `ℤ/5` (the clique
`K↑_{[5] ∖ {c}}` consists of the complements of the pairs `{c, c ± 1}`, `{c, c ± 2}`). Hence `MAXCUT = 4t`, and the
hierarchy `MAXCUT ≤ L ≤ κ_{P,neg} ≤ κ_P ≤ κ_m ≤ 4t`, `κ_{P,neg} ≤ SDP ≤ 4t` gives all the equalities (`all_eq`).
-/

namespace PtolCAT0

open Finset KJnKComb

namespace JN3Small

variable {n k : ℕ}

/-- `|K↑_U| = k + 1` for `|U| = k + 1`. -/
theorem card_up {U : Finset (Fin n)} (hU : U.card = k + 1) : (up k U).card = k + 1 := by
  rw [← hU]
  symm
  refine card_bij (fun x hx => ⟨U.erase x, by rw [card_erase_of_mem hx, hU, Nat.add_sub_cancel]⟩) ?_ ?_ ?_
  · intro x _
    rw [mem_up]
    exact erase_subset x U
  · intro x hx y _ hxy
    have e : U.erase x = U.erase y := congrArg Subtype.val hxy
    exact (erase_inj U hx).mp e
  · intro T hT
    rw [mem_up] at hT
    obtain ⟨x, hx⟩ := card_eq_one.mp (card_sdiff_up hU hT)
    have hxU : x ∈ U \ T.1 := by
      rw [hx]
      exact mem_singleton_self x
    refine ⟨x, (mem_sdiff.mp hxU).1, Subtype.ext ?_⟩
    show U.erase x = T.1
    rw [← sdiff_singleton_eq_erase, ← hx, _root_.sdiff_sdiff_eq_self hT]

/-- For `n = k + 1`, `J(n,k)` is the single clique `K↑_{[n]}`. -/
theorem decomp_single (hn : n = k + 1) :
    IsCliqueDecomp (johnson n k) (k + 1) 1 fun _ => up k (univ : Finset (Fin n)) := by
  have hU : (univ : Finset (Fin n)).card = k + 1 := by rw [card_univ, Fintype.card_fin, hn]
  refine ⟨fun _ => ⟨card_up hU, fun u hu v hv huv => clique_up hU hu hv huv⟩, fun u v _ => ?_⟩
  exact ⟨0, ⟨mem_up.mpr (subset_univ _), mem_up.mpr (subset_univ _)⟩, fun a _ => Subsingleton.elim a 0⟩

/-- For `n = k + 2`, the cliques `K↑_{[n] ∖ {a}}` decompose `J(n,k)`. -/
theorem decomp_erase (hn : n = k + 2) :
    IsCliqueDecomp (johnson n k) (k + 1) n fun a : Fin n => up k (univ.erase a) := by
  have hU : ∀ a : Fin n, (univ.erase a).card = k + 1 := by
    intro a
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    omega
  refine ⟨fun a => ⟨card_up (hU a), fun u hu v hv huv => clique_up (hU a) hu hv huv⟩, fun u v huv => ?_⟩
  have hc := card_union_of_adj huv
  have h1 : (univ \ (u.1 ∪ v.1)).card = 1 := by
    rw [card_univ_sdiff, Fintype.card_fin, hc]
    omega
  obtain ⟨a₀, ha₀⟩ := card_eq_one.mp h1
  have hna : a₀ ∉ u.1 ∪ v.1 := by
    have h2 : a₀ ∈ univ \ (u.1 ∪ v.1) := by
      rw [ha₀]
      exact mem_singleton_self _
    exact (mem_sdiff.mp h2).2
  have hsub : ∀ w : JV n k, w.1 ⊆ u.1 ∪ v.1 → w ∈ up k (univ.erase a₀) := by
    intro w hw
    rw [mem_up]
    intro x hx
    rw [mem_erase]
    refine ⟨fun e => hna ?_, mem_univ x⟩
    rw [← e]
    exact hw hx
  refine ⟨a₀, ⟨hsub u subset_union_left, hsub v subset_union_right⟩, fun a ⟨hua, hva⟩ => ?_⟩
  have hau : a ∉ u.1 := fun h => (mem_erase.mp (mem_up.mp hua h)).1 rfl
  have hav : a ∉ v.1 := fun h => (mem_erase.mp (mem_up.mp hva h)).1 rfl
  have h3 : a ∈ univ \ (u.1 ∪ v.1) := mem_sdiff.mpr ⟨mem_univ a, fun h => (mem_union.mp h).elim hau hav⟩
  rw [ha₀] at h3
  exact mem_singleton.mp h3

/-- The cut of `J(4,3)`: the missing point lies in `{0, 1}`. -/
def p4 (T : JV 4 3) : Bool := decide (2 ∈ T.1 ∧ 3 ∈ T.1)

/-- The cut of `J(5,3)`: the two missing points are cyclically consecutive. -/
def p5 (T : JV 5 3) : Bool := decide (∃ x ∈ univ \ T.1, x + 1 ∈ univ \ T.1)

theorem tt4 : IsTwoTwoBipartition (fun _ : Fin 1 => up 3 (univ : Finset (Fin 4))) p4 := by
  unfold IsTwoTwoBipartition
  decide

theorem tt5 : IsTwoTwoBipartition (fun a : Fin 5 => up 3 (univ.erase a)) p5 := by
  unfold IsTwoTwoBipartition
  decide

/-- A `K_4`-decomposition with a `(2,2)`-bipartition forces `MAXCUT = L = κ_P = SDP = κ_m = 4t`. -/
theorem all_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    {K : Fin t → Finset V} (ht : 1 ≤ t) (hK : IsCliqueDecomp G 4 t K) (hp : ∃ p, IsTwoTwoBipartition K p) :
    maxcut G = 4 * t ∧ tripodL G = 4 * t ∧ kappaP G = 4 * t ∧ sdp G = 4 * t ∧ kappaM G = 4 * t := by
  have hmax := (S4.twoTwo_iff_maxcut hK).mp hp
  have hH := lem_hierarchy_core V G
  obtain ⟨hsdp, hkm⟩ := hH.2.2.2.2.2.2 4 t K (by norm_num) ht hK
  have e : ((4 : ℕ) : ℝ) ^ 2 / 4 * (t : ℝ) = 4 * t := by
    push_cast
    ring
  rw [e] at hsdp hkm
  have h1 := hH.1
  have h2 := hH.2.1
  have h3 := hH.2.2.1
  have h4 := hH.2.2.2.1
  have h5 := hH.2.2.2.2.1
  have h6 := hH.2.2.2.2.2.1
  exact ⟨hmax, by linarith, by linarith, by linarith, by linarith⟩

end JN3Small

open JN3Small KJnKComb in
/-- **Theorem 6.9(1)** (`thm:jn3`): `MAXCUT = L = κ_P = SDP = κ_m = 4` on `J(4,3)` and `= 20` on `J(5,3)`. -/
theorem thm_jn3_small : stmt_thm_jn3_small := by
  have hK4 : IsCliqueDecomp (johnson 4 3) 4 1 fun _ => up 3 (Finset.univ : Finset (Fin 4)) :=
    decomp_single (by norm_num)
  have hK5 : IsCliqueDecomp (johnson 5 3) 4 5 fun a : Fin 5 => up 3 (Finset.univ.erase a) :=
    decomp_erase (by norm_num)
  obtain ⟨a1, a2, a3, a4, a5⟩ := all_eq (johnson 4 3) le_rfl hK4 ⟨p4, tt4⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := all_eq (johnson 5 3) (by norm_num) hK5 ⟨p5, tt5⟩
  norm_num at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  exact ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩⟩

end PtolCAT0
