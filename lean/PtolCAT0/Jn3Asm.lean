import PtolCAT0.Spec9
import PtolCAT0.KJnK
import PtolCAT0.SntKsOmega
import PtolCAT0.Polytabloid1

/-!
# Theorem 6.9(2): assembly for `J(n,3)`

The pair-cliques `K↓_{ab} = {T : {a, b} ⊂ T}` decompose `J(n,3)` into `t = C(n,2)` cliques of size `s = n − 2`.

* `card_down_pair`, `profile_of_count`: the members of `K↓_{ab}` are the sets `{a, b, R}`, `R ∉ {a, b}`; so a
  constant profile is a count over `R`.
* `tripodL_of_profile`: a constant balanced profile gives `L(J(n,3)) = B(n) = s²t/4` (Theorem 4.2(2), (vi) ⇒ (i)).
* `maxcut_lt`: for `n = 4m ≥ 12`, `MAXCUT(J(n,3)) < B(n)`. A cut `p` cuts `x_a y_a ≤ s²/4` edges of the clique `a`
  (`x_a + y_a = s`); equality everywhere forces `x_a = y_a = 2m − 1`. At the vertex `v = 0` the graph
  `{b, c} ↦ p({0, b, c})` on the other `4m − 1` points is then `(2m − 1)`-regular, so the degree sum
  `(4m − 1)(2m − 1)` would be even.
* `thm_jn3_main_of'`: with `SDP = κ_m = B(n)` (Theorem 6.1(1)) and the hierarchy `L ≤ κ_P ≤ κ_m`, profiles for the
  four residue cases give Theorem 6.9(2).
-/

namespace PtolCAT0

open Finset KJnKComb

namespace Jn3

/-- The members of `K↓_{ab}` with property `P` correspond to the points `R ∉ {a, b}` with `P {a, b, R}`. -/
theorem card_down_pair {n : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] {a b : Fin n} (hab : a ≠ b) :
    (univ.filter fun T : JV n 3 => ({a, b} : Finset (Fin n)) ⊆ T.1 ∧ P T.1).card =
      (univ.filter fun R : Fin n => R ≠ a ∧ R ≠ b ∧ P (insert R {a, b})).card := by
  symm
  refine card_bij (fun R hR => ⟨insert R {a, b}, ?_⟩) ?_ ?_ ?_
  · obtain ⟨-, h1, h2, -⟩ := mem_filter.mp hR
    rw [card_insert_of_notMem (by simp [h1, h2]), card_pair hab]
  · intro R hR
    obtain ⟨-, -, -, hP⟩ := mem_filter.mp hR
    exact mem_filter.mpr ⟨mem_univ _, subset_insert _ _, hP⟩
  · intro R hR R' _ h
    have e : insert R {a, b} = insert R' ({a, b} : Finset (Fin n)) := congrArg Subtype.val h
    obtain ⟨-, h1, h2, -⟩ := mem_filter.mp hR
    have hR' : R ∈ insert R' ({a, b} : Finset (Fin n)) := e ▸ mem_insert_self R _
    rcases mem_insert.mp hR' with h3 | h3
    · exact h3
    · rcases mem_insert.mp h3 with h4 | h4
      · exact absurd h4 h1
      · exact absurd (mem_singleton.mp h4) h2
  · intro T hT
    obtain ⟨-, hsub, hP⟩ := mem_filter.mp hT
    have hc : (T.1 \ {a, b}).card = 1 := by
      have := card_sdiff_add_card_eq_card hsub
      rw [T.2, card_pair hab] at this
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hc
    have hxT : x ∈ T.1 \ {a, b} := by
      rw [hx]
      exact mem_singleton_self x
    have hxab := (mem_sdiff.mp hxT).2
    have hins : insert x {a, b} = T.1 := by rw [insert_eq, ← hx, sdiff_union_of_subset hsub]
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, fun h => hxab ?_, fun h => hxab ?_, ?_⟩, Subtype.ext hins⟩
    · rw [h]
      exact mem_insert_self a {b}
    · rw [h]
      exact mem_insert_of_mem (mem_singleton_self b)
    · rw [hins]
      exact hP

/-- A constant profile as a count over the third point. -/
theorem profile_of_count {n : ℕ} (Φ : Finset (Fin n) → Fin 3) (m : Fin 3 → ℕ)
    (h : ∀ a b : Fin n, a ≠ b → ∀ c,
      (univ.filter fun R : Fin n => R ≠ a ∧ R ≠ b ∧ Φ (insert R {a, b}) = c).card = m c) :
    JohnsonProfile n 3 (fun T => Φ T.1) m := by
  intro S hS c
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS
  rw [← h a b hab c]
  exact card_down_pair (fun F => Φ F = c) hab

/-- The pair-cliques of `J(n,3)`. -/
theorem decomp3 {n : ℕ} (hn : 3 ≤ n) :
    ∃ e : Fin (n.choose 2) ≃ {S : Finset (Fin n) // S.card = 3 - 1},
      IsCliqueDecomp (johnson n 3) (n - 3 + 1) (n.choose 2) fun a => down 3 (e a).1 := by
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = 3 - 1} = n.choose 2 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (Fin (n.choose 2) ≃ {S : Finset (Fin n) // S.card = 3 - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  exact ⟨e, decomp (by norm_num) hn e⟩

theorem down_filter {n : ℕ} (S : Finset (Fin n)) (π : JV n 3 → Fin 3) (c : Fin 3) :
    (down 3 S).filter (fun v => π v = c) = univ.filter (fun T : JV n 3 => S ⊆ T.1 ∧ π T = c) := by
  ext T
  simp only [down, mem_filter, mem_univ, true_and]

theorem bJ3_eq {n : ℕ} (hn : 3 ≤ n) : ((n - 3 + 1 : ℕ) : ℝ) ^ 2 / 4 * (n.choose 2 : ℕ) = bJ3 n := by
  unfold bJ3
  rw [show n - 3 + 1 = n - 2 by omega]

/-- A constant balanced profile gives `L(J(n,3)) = B(n)`. -/
theorem tripodL_of_profile {n : ℕ} (hn : 6 ≤ n) (π : JV n 3 → Fin 3) (m : Fin 3 → ℕ)
    (hm : ∀ c, m c ≤ (n - 2) / 2) (hπ : JohnsonProfile n 3 π m) : tripodL (johnson n 3) = bJ3 n := by
  obtain ⟨e, hK⟩ := decomp3 (n := n) (by omega)
  have h := SntKs.tripodL_eq_of_profile (johnson n 3) (by omega) (Nat.choose_pos (by omega)) hK π m
    (fun c => by have := hm c; omega) fun a c => by rw [down_filter]; exact hπ (e a).1 (e a).2 c
  rw [h, bJ3_eq (by omega)]

/-! ### Cuts -/

/-- Cross edges of a partition, summed over the cliques of a decomposition. -/
theorem crossEdges_cliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) (π : V → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    crossEdges G π i j =
      ∑ a, (((K a).filter fun v => π v = i).card : ℝ) * ((K a).filter fun v => π v = j).card := by
  rw [Tripod.crossEdges_eq_sum]
  have e1 : ∀ u v, (if π u = i ∧ π v = j then (if G.Adj u v then (1 : ℝ) else 0) else 0) =
      (if G.Adj u v then (if π u = i ∧ π v = j then (1 : ℝ) else 0) else 0) := by
    intro u v
    split_ifs <;> rfl
  simp only [e1]
  rw [SDP.clique_sum G hK]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e3 : ∀ u v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then (if π u = i ∧ π v = j then (1 : ℝ) else 0) else 0) =
      (if u ∈ K a ∧ π u = i then (1 : ℝ) else 0) * (if v ∈ K a ∧ π v = j then 1 else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      by_cases h1 : π u = i
      · have h2 : ¬ π u = j := fun h => hij (h1.symm.trans h)
        simp [h2]
      · simp [h1]
    · by_cases h1 : u ∈ K a <;> by_cases h2 : v ∈ K a <;> by_cases h3 : π u = i <;> by_cases h4 : π v = j <;>
        simp [h1, h2, h3, h4, huv]
  simp only [e3]
  rw [← Finset.sum_mul_sum, SntKs.sum_ind_and, SntKs.sum_ind_and]

/-- A symmetric `0/1` function with zero diagonal has an even total. -/
theorem even_sum_symm {n : ℕ} (f : Fin n → Fin n → ℕ) (hs : ∀ b c, f b c = f c b) (hd : ∀ b, f b b = 0) :
    Even (∑ b, ∑ c, f b c) := by
  have hsplit : ∀ b c, f b c = (if b < c then f b c else 0) + (if c < b then f b c else 0) := by
    intro b c
    rcases lt_trichotomy b c with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst h
      simp [hd]
    · simp [h, not_lt_of_gt h]
  have h2 : ∑ b, ∑ c, (if c < b then f b c else 0) = ∑ b, ∑ c, (if b < c then f b c else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [hs]
  refine ⟨∑ b, ∑ c, (if b < c then f b c else 0), ?_⟩
  calc ∑ b, ∑ c, f b c = ∑ b, ∑ c, (if b < c then f b c else 0) + ∑ b, ∑ c, (if c < b then f b c else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => hsplit b c
    _ = _ := by rw [h2]

/-- **`MAXCUT(J(4m,3)) < B(4m)`** for `m ≥ 3`. -/
theorem maxcut_lt (m : ℕ) (hm : 3 ≤ m) : maxcut (johnson (4 * m) 3) < bJ3 (4 * m) := by
  classical
  set n := 4 * m with hn
  obtain ⟨e, hK⟩ := decomp3 (n := n) (by omega)
  set K : Fin (n.choose 2) → Finset (JV n 3) := fun a => down 3 (e a).1 with hKdef
  have hs : ∀ a, (K a).card = n - 2 := fun a => by rw [(hK.1 a).1]; omega
  -- cut values through the cliques
  have hcut : ∀ p : JV n 3 → Bool, cutValue (johnson n 3) p =
      ∑ a, (((K a).filter fun v => p v = true).card : ℝ) * ((K a).filter fun v => p v = false).card := by
    intro p
    rw [Tripod.cutValue_eq, crossEdges_cliques (johnson n 3) hK _ (by decide : (0 : Fin 3) ≠ 1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.filter_congr fun v _ => (show Tripod.cutPart p v = 0 ↔ p v = true by
        unfold Tripod.cutPart; cases p v <;> simp),
      Finset.filter_congr fun v _ => (show Tripod.cutPart p v = 1 ↔ p v = false by
        unfold Tripod.cutPart; cases p v <;> simp)]
  have hxy : ∀ p : JV n 3 → Bool, ∀ a, ((K a).filter fun v => p v = true).card +
      ((K a).filter fun v => p v = false).card = n - 2 := by
    intro p a
    rw [← hs a]
    have := card_filter_add_card_filter_not (s := K a) fun v => p v = true
    simpa using this
  have hB : bJ3 n = ∑ _a : Fin (n.choose 2), (((n - 2 : ℕ) : ℝ) ^ 2 / 4) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, bJ3]
    ring
  have hle_a : ∀ p : JV n 3 → Bool, ∀ a, (((K a).filter fun v => p v = true).card : ℝ) *
      ((K a).filter fun v => p v = false).card ≤ ((n - 2 : ℕ) : ℝ) ^ 2 / 4 := by
    intro p a
    have h := hxy p a
    have h' : (((K a).filter fun v => p v = true).card : ℝ) + ((K a).filter fun v => p v = false).card =
        ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [← h']
    nlinarith [sq_nonneg ((((K a).filter fun v => p v = true).card : ℝ) -
      ((K a).filter fun v => p v = false).card)]
  -- no cut attains the bound
  have hlt : ∀ p : JV n 3 → Bool, cutValue (johnson n 3) p < bJ3 n := by
    intro p
    refine lt_of_le_of_ne ?_ fun heq => ?_
    · rw [hcut, hB]
      exact Finset.sum_le_sum fun a _ => hle_a p a
    rw [hcut, hB] at heq
    have hall := (Finset.sum_eq_sum_iff_of_le fun a _ => hle_a p a).mp heq
    -- every clique is cut evenly
    have heven : ∀ a, ((K a).filter fun v => p v = true).card = 2 * m - 1 := by
      intro a
      have h1 := hall a (mem_univ a)
      have h2 := hxy p a
      have h2' : (((K a).filter fun v => p v = true).card : ℝ) + ((K a).filter fun v => p v = false).card =
          ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [← h2'] at h1
      have h3 : ((((K a).filter fun v => p v = true).card : ℝ) - ((K a).filter fun v => p v = false).card) ^ 2
          = 0 := by linear_combination (-4 : ℝ) * h1
      have h4 : (((K a).filter fun v => p v = true).card : ℝ) = ((K a).filter fun v => p v = false).card := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
        linarith
      have h5 : ((K a).filter fun v => p v = true).card = ((K a).filter fun v => p v = false).card := by
        exact_mod_cast h4
      omega
    -- degrees at the vertex 0
    set v : Fin n := ⟨0, by omega⟩
    let pF : Finset (Fin n) → Bool := fun F => if h : F.card = 3 then p ⟨F, h⟩ else false
    have hpF : ∀ T : JV n 3, pF T.1 = p T := fun T => by simp [pF, T.2]
    have hdeg : ∀ b : Fin n, b ≠ v →
        (univ.filter fun c : Fin n => c ≠ v ∧ c ≠ b ∧ pF (insert c {v, b}) = true).card = 2 * m - 1 := by
      intro b hb
      have hvb : v ≠ b := Ne.symm hb
      rw [← card_down_pair (fun F => pF F = true) hvb]
      have hS : ({v, b} : Finset (Fin n)).card = 3 - 1 := card_pair hvb
      have h1 := heven (e.symm ⟨{v, b}, hS⟩)
      simp only [hKdef, Equiv.apply_symm_apply] at h1
      rw [← h1, down, Finset.filter_filter]
      simp only [hpF]
    let f : Fin n → Fin n → ℕ := fun b c =>
      if b ≠ v ∧ c ≠ v ∧ c ≠ b ∧ pF (insert c {v, b}) = true then 1 else 0
    have hfs : ∀ b c, f b c = f c b := by
      intro b c
      have hset : (insert c {v, b} : Finset (Fin n)) = insert b {v, c} := by
        ext x
        simp only [mem_insert, mem_singleton]
        tauto
      simp only [f, hset]
      apply if_congr ?_ rfl rfl
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, Ne.symm h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, Ne.symm h3, h4⟩⟩
    have hfd : ∀ b, f b b = 0 := fun b => by simp [f]
    have htot : ∑ b, ∑ c, f b c = (n - 1) * (2 * m - 1) := by
      have hb : ∀ b, ∑ c, f b c = if b ≠ v then 2 * m - 1 else 0 := by
        intro b
        by_cases hbv : b = v
        · subst hbv
          simp [f]
        · rw [show (if b ≠ v then 2 * m - 1 else 0) = 2 * m - 1 by simp [hbv], ← hdeg b hbv, Finset.card_filter]
          exact Finset.sum_congr rfl fun c _ => by simp [f, hbv]
      simp only [hb]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      congr 1
      rw [Finset.filter_ne', card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    obtain ⟨X, hX⟩ := even_sum_symm f hfs hfd
    have hodd : Odd ((n - 1) * (2 * m - 1)) := Nat.odd_mul.mpr ⟨⟨2 * m - 1, by omega⟩, ⟨m - 1, by omega⟩⟩
    rw [← htot, hX] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨X, rfl⟩
  have hfin : (Set.range (cutValue (johnson n 3))).Finite := Set.finite_range _
  obtain ⟨p, hp⟩ := (Set.range_nonempty _).csSup_mem hfin
  unfold maxcut
  rw [← hp]
  exact hlt p

end Jn3

open Jn3 in
/-- **Theorem 6.9(2)** from constant balanced profiles in the four residue cases (and the cut of Case 2). -/
theorem thm_jn3_main_of'
    (h1 : ∀ q : ℕ, 2 ≤ q → ∃ π : {T : Finset (Fin (3 * q)) // T.card = 3} → Fin 3, ∃ m : Fin 3 → ℕ,
      (∀ c, m c ≤ (3 * q - 2) / 2) ∧ JohnsonProfile (3 * q) 3 π m)
    (h2 : ∀ k : ℕ, 1 ≤ k → ∃ π : {T : Finset (Fin (4 * k + 2)) // T.card = 3} → Fin 3, ∃ m : Fin 3 → ℕ,
      (∀ c, m c ≤ (4 * k + 2 - 2) / 2) ∧ JohnsonProfile (4 * k + 2) 3 π m)
    (hmc : ∀ k : ℕ, 1 ≤ k → maxcut (johnson (4 * k + 2) 3) = bJ3 (4 * k + 2))
    (h3 : ∀ n : ℕ, 11 ≤ n → n % 2 = 1 → n % 3 ≠ 0 →
      ∃ π : {T : Finset (Fin n) // T.card = 3} → Fin 3, ∃ m : Fin 3 → ℕ,
        (∀ c, m c ≤ (n - 2) / 2) ∧ JohnsonProfile n 3 π m)
    (h4 : ∀ m : ℕ, 4 ≤ m → m % 3 ≠ 0 →
      ∃ π : {T : Finset (Fin (4 * m)) // T.card = 3} → Fin 3, ∃ p : Fin 3 → ℕ,
        (∀ c, p c ≤ (4 * m - 2) / 2) ∧ JohnsonProfile (4 * m) 3 π p) :
    stmt_thm_jn3_main := by
  intro n hn
  have hn6 : 6 ≤ n := by omega
  -- a constant balanced profile in every case
  have hprof : ∃ π : {T : Finset (Fin n) // T.card = 3} → Fin 3, ∃ m : Fin 3 → ℕ,
      (∀ c, m c ≤ (n - 2) / 2) ∧ JohnsonProfile n 3 π m := by
    by_cases hc1 : n % 3 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q := ⟨n / 3, by omega⟩
      exact h1 q (by omega)
    by_cases hc3 : n % 2 = 1
    · exact h3 n (by omega) hc3 hc1
    by_cases hc2 : n % 4 = 2
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
      exact h2 k (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      exact h4 m (by omega) (by omega)
  obtain ⟨π, m, hm, hπ⟩ := hprof
  have hL := tripodL_of_profile hn6 π m hm hπ
  obtain ⟨-, -, -, -, -, -, -, -, hsdp, hM⟩ := thm_polytabloid_1 n 3 (by norm_num) (by omega)
  rw [show (3 - 1 : ℕ) = 2 from rfl, bJ3_eq (by omega)] at hsdp hM
  have hH := lem_hierarchy_core (JV n 3) (johnson n 3)
  have hP : kappaP (johnson n 3) = bJ3 n := by
    apply le_antisymm
    · rw [← hM]
      exact hH.2.2.2.2.1
    · rw [← hL]
      exact hH.2.1.trans (hH.2.2.1.trans hH.2.2.2.1)
  refine ⟨hL, hP, hsdp, hM, fun h42 => ?_, fun h40 h12 => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    exact hmc k (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
    exact maxcut_lt m (by omega)

end PtolCAT0
