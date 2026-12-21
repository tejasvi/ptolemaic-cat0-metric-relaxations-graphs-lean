import PtolCAT0.SpecSts
import PtolCAT0.KJnKComb
import PtolCAT0.KKT
import PtolCAT0.Capacity

/-!
# Theorem 6.11, the `J(7,3)` bound: pair-clique defects and the block structure of a near-extremal clique

For a pseudometric `d` on `V(J(7,3))` with `Cq(d) ≤ 1`:
* the pair-cliques `K_S = {T : S ⊆ T}` (`|S| = 2`, `|K_S| = 5`) have defects `δ_S = 25/4 − ∑_{E(K_S)} d ≥ 0`
  (`kkt5`, Lemma 3.2 at `s = 5`), and the star defects `D_a = ∑_{b ≠ a} δ_{ab}` satisfy
  `∑_a D_a = 2 (525/4 − ∑_{E(J(7,3))} d)` (`sum_Dst`): an edge `uv` of `J(7,3)` lies in the single pair-clique
  `K_{u ∩ v}`, and non-adjacent `u ≠ v` share no pair (`pair_count`);
* in a `5`-clique `Q` of defect `δ ≤ 1/4` no vertex has two other vertices at distance `< τ = (1/2 − √δ)/2`
  (`no_two_close`): otherwise `r_Q(x) < 2τ + 2 = 5/2 − √δ`, against Lemma 3.2(2), as `d ≤ Cq(d) ≤ 1`;
* hence `Q` splits into blocks `{a₁, a₂}`, `{b₁, b₂}`, `{c}` with no pair at distance `< τ` across blocks (`blocks`).
-/

namespace PtolCAT0
namespace J73

open Finset KJnKComb

/-- The vertices `C([7],3)` of `J(7,3)`. -/
abbrev V3 := JV 7 3

/-- The defect `δ_S = 25/4 − ∑_{E(K_S)} d` of the pair-clique `K_S = {T : S ⊆ T}`. -/
noncomputable def dl (d : V3 → V3 → ℝ) (S : Finset (Fin 7)) : ℝ :=
  25 / 4 - (∑ u ∈ down 3 S, ∑ v ∈ down 3 S, d u v) / 2

/-- The defect `D_a = ∑_{b ≠ a} δ_{ab}` of the star `S_a = {T : a ∈ T}`. -/
noncomputable def Dst (d : V3 → V3 → ℝ) (a : Fin 7) : ℝ := ∑ j : Fin 6, dl d {a, a.succAbove j}

theorem card_down2 {a b : Fin 7} (hab : a ≠ b) : (down 3 ({a, b} : Finset (Fin 7)) : Finset V3).card = 5 :=
  card_down (by norm_num) (by norm_num) (card_pair hab)

variable {d : V3 → V3 → ℝ}

/-- Lemma 3.2 for a `5`-clique: `δ_Q ≥ 0`, and `r_Q(u) ≥ 5/2 − √δ_Q` for `u ∈ Q` if `δ_Q ≤ 1/4`. -/
theorem kkt5 (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {Q : Finset V3} (hQ : Q.card = 5) :
    0 ≤ 25 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2 ∧
    (25 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2 ≤ 1 / 4 → ∀ u ∈ Q,
      5 / 2 - Real.sqrt (25 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2) ≤ ∑ x ∈ Q, d x u) := by
  obtain ⟨h0, -, hlow, -⟩ := lem_ks_kkt V3 d hd hcap 5 Q (by norm_num) hQ
  have e : ((5 : ℕ) : ℝ) ^ 2 / 4 = 25 / 4 := by norm_num
  have e2 : ((5 : ℕ) : ℝ) / 2 = 5 / 2 := by norm_num
  rw [e] at h0 hlow
  rw [e2] at hlow
  exact ⟨h0, hlow⟩

theorem dl_nonneg (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {a b : Fin 7} (hab : a ≠ b) :
    0 ≤ dl d {a, b} :=
  (kkt5 hd hcap (card_down2 hab)).1

theorem Dst_nonneg (hd : IsPseudometric d) (hcap : capacity d ≤ 1) (a : Fin 7) : 0 ≤ Dst d a :=
  sum_nonneg fun j _ => dl_nonneg hd hcap (Fin.succAbove_ne a j).symm

/-! ### `∑_a D_a = 2Δ` -/

theorem sum_down (S : Finset (Fin 7)) (g : V3 → V3 → ℝ) :
    ∑ u ∈ down 3 S, ∑ v ∈ down 3 S, g u v = ∑ u, ∑ v, if S ⊆ u.1 ∧ S ⊆ v.1 then g u v else 0 := by
  unfold down
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_filter]
  by_cases hu : S ⊆ u.1
  · simp [hu]
  · simp [hu]

theorem offDiag_sum (I : Finset (Fin 7)) :
    (∑ a : Fin 7, ∑ b : Fin 7, if b ≠ a ∧ a ∈ I ∧ b ∈ I then (1 : ℝ) else 0) =
      ((I.card * I.card - I.card : ℕ) : ℝ) := by
  have h : (∑ p : Fin 7 × Fin 7, if p ∈ I.offDiag then (1 : ℝ) else 0) = (I.offDiag.card : ℝ) := by
    rw [sum_boole]
    congr 2
    ext p
    simp
  rw [← offDiag_card, ← h, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr ?_ rfl rfl
  simp only [mem_offDiag]
  tauto

/-- Two distinct vertices of `J(7,3)` share `2` ordered pairs if adjacent, none otherwise. -/
theorem pair_count {u v : V3} (huv : u ≠ v) :
    (∑ a : Fin 7, ∑ b : Fin 7,
      if b ≠ a ∧ (({a, b} : Finset (Fin 7)) ⊆ u.1 ∧ ({a, b} : Finset (Fin 7)) ⊆ v.1) then (1 : ℝ) else 0) =
      if (johnson 7 3).Adj u v then 2 else 0 := by
  have e : ∀ a b : Fin 7,
      (if b ≠ a ∧ (({a, b} : Finset (Fin 7)) ⊆ u.1 ∧ ({a, b} : Finset (Fin 7)) ⊆ v.1) then (1 : ℝ) else 0) =
        if b ≠ a ∧ a ∈ u.1 ∩ v.1 ∧ b ∈ u.1 ∩ v.1 then 1 else 0 := by
    intro a b
    refine if_congr ?_ rfl rfl
    simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
    tauto
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => e a b, offDiag_sum]
  have hlt : (u.1 ∩ v.1).card < 3 := inter_lt huv
  have hadj : (johnson 7 3).Adj u v ↔ (u.1 ∩ v.1).card = 2 := by rw [adj_iff]; omega
  obtain ⟨m, hm⟩ : ∃ m, (u.1 ∩ v.1).card = m := ⟨_, rfl⟩
  rw [hm] at hlt hadj ⊢
  rw [if_congr hadj rfl rfl]
  interval_cases m <;> norm_num

theorem sum_Dst (hd0 : ∀ u, d u u = 0) : ∑ a, Dst d a = 2 * (525 / 4 - edgeSum (johnson 7 3) d) := by
  have h1 : ∀ a : Fin 7, Dst d a = ∑ b : Fin 7, if b ≠ a then dl d {a, b} else 0 := by
    intro a
    rw [Fin.sum_univ_succAbove _ a]
    simp [Dst, Fin.succAbove_ne]
  have h2 : ∀ a b : Fin 7, (if b ≠ a then dl d {a, b} else 0) =
      (if b ≠ a then 25 / 4 else 0) - (∑ u, ∑ v,
        if b ≠ a ∧ (({a, b} : Finset (Fin 7)) ⊆ u.1 ∧ ({a, b} : Finset (Fin 7)) ⊆ v.1) then d u v else 0) / 2 := by
    intro a b
    by_cases hba : b ≠ a
    · simp only [hba, ne_eq, not_false_eq_true, true_and, ↓reduceIte, dl, sum_down]
    · simp [hba]
  have h3 : ∑ a : Fin 7, ∑ b : Fin 7, (if b ≠ a then (25 / 4 : ℝ) else 0) = 525 / 2 := by
    have : ∀ a : Fin 7, ∑ b : Fin 7, (if b ≠ a then (25 / 4 : ℝ) else 0) = 6 * (25 / 4) := by
      intro a
      rw [Fin.sum_univ_succAbove _ a]
      norm_num [Fin.succAbove_ne]
    rw [sum_congr rfl fun a _ => this a]
    norm_num
  have h4 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ u, ∑ v,
      (if b ≠ a ∧ (({a, b} : Finset (Fin 7)) ⊆ u.1 ∧ ({a, b} : Finset (Fin 7)) ⊆ v.1) then d u v else 0) =
      2 * ∑ u, ∑ v, (if (johnson 7 3).Adj u v then d u v else 0) := by
    calc _ = ∑ a : Fin 7, ∑ u, ∑ v, ∑ b : Fin 7,
          (if b ≠ a ∧ (({a, b} : Finset (Fin 7)) ⊆ u.1 ∧ ({a, b} : Finset (Fin 7)) ⊆ v.1) then d u v else 0) :=
          sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun u _ => sum_comm)
      _ = ∑ u, ∑ v, ∑ a : Fin 7, ∑ b : Fin 7,
          (if b ≠ a ∧ (({a, b} : Finset (Fin 7)) ⊆ u.1 ∧ ({a, b} : Finset (Fin 7)) ⊆ v.1) then d u v else 0) :=
          sum_comm.trans (sum_congr rfl fun u _ => sum_comm)
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun v _ => ?_
          have e : ∀ a b : Fin 7,
              (if b ≠ a ∧ (({a, b} : Finset (Fin 7)) ⊆ u.1 ∧ ({a, b} : Finset (Fin 7)) ⊆ v.1) then d u v else 0) =
                (if b ≠ a ∧ (({a, b} : Finset (Fin 7)) ⊆ u.1 ∧ ({a, b} : Finset (Fin 7)) ⊆ v.1) then 1 else 0) *
                  d u v := fun a b => by split_ifs <;> simp
          simp only [e, ← sum_mul]
          by_cases huv : u = v
          · subst huv
            simp [hd0]
          · rw [pair_count huv]
            split_ifs <;> simp
  simp only [h1, h2, sum_sub_distrib, ← sum_div, h3, h4]
  unfold edgeSum
  ring

/-! ### Blocks of a near-extremal `5`-clique -/

/-- In a `5`-clique `Q` of defect `δ ≤ 1/4`, no vertex has two other vertices at distance `< (1/2 − √δ)/2`. -/
theorem no_two_close (hd : IsPseudometric d) (hcap : capacity d ≤ 1) {Q : Finset V3} (hQ : Q.card = 5)
    (hδ : 25 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2 ≤ 1 / 4) {p q s : V3} (hp : p ∈ Q) (hq : q ∈ Q) (hs : s ∈ Q)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s)
    (h1 : d p q < (1 / 2 - Real.sqrt (25 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2)) / 2)
    (h2 : d p s < (1 / 2 - Real.sqrt (25 / 4 - (∑ u ∈ Q, ∑ v ∈ Q, d u v) / 2)) / 2) : False := by
  have hlow := (kkt5 hd hcap hQ).2 hδ p hp
  have hsub : ({p, q, s} : Finset V3) ⊆ Q := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc3 : ({p, q, s} : Finset V3).card = 3 := card_eq_three.mpr ⟨p, q, s, hpq, hps, hqs, rfl⟩
  have hsplit := sum_sdiff hsub (f := fun x => d x p)
  have hrest : ∑ x ∈ Q \ {p, q, s}, d x p ≤ 2 := by
    have hcard : (Q \ {p, q, s}).card = 2 := by rw [card_sdiff_of_subset hsub, hQ, hc3]
    calc ∑ x ∈ Q \ {p, q, s}, d x p ≤ ∑ _x ∈ Q \ {p, q, s}, (1 : ℝ) :=
          sum_le_sum fun x _ => (Cap.le_capacity hd x p).trans hcap
      _ = 2 := by rw [sum_const, hcard]; norm_num
  have h3 : ∑ x ∈ ({p, q, s} : Finset V3), d x p = d p p + d q p + d s p := by
    rw [sum_insert (by simp [hpq, hps]), sum_insert (by simp [hqs]), sum_singleton]
    ring
  rw [hd.1 p, hd.2.1 q p, hd.2.1 s p] at h3
  linarith

/-- A pair of `t` with no further `R`-neighbour in `t`, if `R` is a partial matching on `t`. -/
theorem pick_pair {α : Type*} [DecidableEq α] (R : α → α → Prop) (hR : ∀ x y, R x y → R y x) {t : Finset α}
    (ht : 2 ≤ t.card) (hm : ∀ p ∈ t, ∀ q ∈ t, ∀ s ∈ t, p ≠ q → p ≠ s → q ≠ s → R p q → R p s → False) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ∀ z ∈ t, z ≠ x → z ≠ y → ¬ R x z ∧ ¬ R y z := by
  by_cases h : ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ R x y
  · obtain ⟨x, hx, y, hy, hxy, hR'⟩ := h
    exact ⟨x, hx, y, hy, hxy, fun z hz hzx hzy =>
      ⟨fun hxz => hm x hx y hy z hz hxy (Ne.symm hzx) (Ne.symm hzy) hR' hxz,
        fun hyz => hm y hy x hx z hz (Ne.symm hxy) (Ne.symm hzy) (Ne.symm hzx) (hR x y hR') hyz⟩⟩
  · push Not at h
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < t.card)
    exact ⟨x, hx, y, hy, hxy, fun z hz hzx hzy => ⟨h x hx z hz (Ne.symm hzx), h y hy z hz (Ne.symm hzy)⟩⟩

/-- A `5`-set with a partial matching `R` splits into blocks `{a₁, a₂}`, `{b₁, b₂}`, `{c}` with no `R` across. -/
theorem blocks {α : Type*} [DecidableEq α] (R : α → α → Prop) (hR : ∀ x y, R x y → R y x) {Q : Finset α}
    (hQ : Q.card = 5) (hm : ∀ p ∈ Q, ∀ q ∈ Q, ∀ s ∈ Q, p ≠ q → p ≠ s → q ≠ s → R p q → R p s → False) :
    ∃ a₁ a₂ b₁ b₂ c : α, Q = {a₁, a₂, b₁, b₂, c} ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₂ ≠ b₁ ∧
      a₂ ≠ b₂ ∧ a₁ ≠ c ∧ a₂ ≠ c ∧ b₁ ≠ c ∧ b₂ ≠ c ∧
      ¬ R a₁ b₁ ∧ ¬ R a₁ b₂ ∧ ¬ R a₂ b₁ ∧ ¬ R a₂ b₂ ∧ ¬ R a₁ c ∧ ¬ R a₂ c ∧ ¬ R b₁ c ∧ ¬ R b₂ c := by
  obtain ⟨a₁, ha₁, a₂, ha₂, h12, hA⟩ := pick_pair R hR (by omega : 2 ≤ Q.card) hm
  have ha₂' : a₂ ∈ Q.erase a₁ := mem_erase.mpr ⟨Ne.symm h12, ha₂⟩
  set Q' := (Q.erase a₁).erase a₂ with hQ'
  have hQ'c : Q'.card = 3 := by rw [card_erase_of_mem ha₂', card_erase_of_mem ha₁, hQ]
  have hsub : Q' ⊆ Q := (erase_subset _ _).trans (erase_subset _ _)
  have hmem : ∀ z ∈ Q', z ∈ Q ∧ z ≠ a₁ ∧ z ≠ a₂ := by
    intro z hz
    simp only [hQ', mem_erase] at hz
    exact ⟨hz.2.2, hz.2.1, hz.1⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, hb12, hB⟩ := pick_pair R hR (by omega : 2 ≤ Q'.card)
    (fun p hp q hq s hs => hm p (hsub hp) q (hsub hq) s (hsub hs))
  have hb₂' : b₂ ∈ Q'.erase b₁ := mem_erase.mpr ⟨Ne.symm hb12, hb₂⟩
  set Q'' := (Q'.erase b₁).erase b₂ with hQ''
  have hQ''c : Q''.card = 1 := by rw [card_erase_of_mem hb₂', card_erase_of_mem hb₁, hQ'c]
  obtain ⟨c, hc⟩ := card_eq_one.mp hQ''c
  have hcQ'' : c ∈ Q'' := by rw [hc]; exact mem_singleton_self c
  have hcm : c ∈ Q' ∧ c ≠ b₁ ∧ c ≠ b₂ := by
    simp only [hQ'', mem_erase] at hcQ''
    exact ⟨hcQ''.2.2, hcQ''.2.1, hcQ''.1⟩
  obtain ⟨hb₁Q, hb₁a₁, hb₁a₂⟩ := hmem b₁ hb₁
  obtain ⟨hb₂Q, hb₂a₁, hb₂a₂⟩ := hmem b₂ hb₂
  obtain ⟨hcQ, hca₁, hca₂⟩ := hmem c hcm.1
  have e1 : Q' = {b₁, b₂, c} := by
    rw [← insert_erase hb₁, ← insert_erase hb₂', ← hQ'', hc]
  have hQeq : Q = {a₁, a₂, b₁, b₂, c} := by
    rw [← insert_erase ha₁, ← insert_erase ha₂', ← hQ', e1]
  refine ⟨a₁, a₂, b₁, b₂, c, hQeq, h12, hb12, Ne.symm hb₁a₁, Ne.symm hb₂a₁, Ne.symm hb₁a₂, Ne.symm hb₂a₂,
    Ne.symm hca₁, Ne.symm hca₂, Ne.symm hcm.2.1, Ne.symm hcm.2.2, ?_⟩
  exact ⟨(hA b₁ hb₁Q hb₁a₁ hb₁a₂).1, (hA b₂ hb₂Q hb₂a₁ hb₂a₂).1, (hA b₁ hb₁Q hb₁a₁ hb₁a₂).2,
    (hA b₂ hb₂Q hb₂a₁ hb₂a₂).2, (hA c hcQ hca₁ hca₂).1, (hA c hcQ hca₁ hca₂).2, (hB c hcm.1 hcm.2.1 hcm.2.2).1,
    (hB c hcm.1 hcm.2.1 hcm.2.2).2⟩

end J73

end PtolCAT0
