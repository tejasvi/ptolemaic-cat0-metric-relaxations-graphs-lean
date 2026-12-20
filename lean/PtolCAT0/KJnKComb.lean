import PtolCAT0.KJnKAbs
import PtolCAT0.Spec7
/-!
# The maximal cliques of the Johnson graph `J(n,k)`

Two `k`-subsets `A, B` of `{0, …, n−1}` are adjacent iff `|A ∩ B| = k − 1` (`adj_iff`). For `|S| = k − 1` the
family `K↓_S = {T : S ⊆ T}` is a clique with exactly `n − k + 1` vertices (`card_down`), and for `|U| = k + 1` the
family `K↑_U = {T : T ⊆ U}` is a clique with at most `k + 1` vertices. The family `𝒞` of all these cliques satisfies
the hypotheses `KJnKAbs.CliqueData` of the abstract KKT bound with clique size `s = n − k + 1` and neighbourhood
cover number `k` (`cliqueData`):

* a vertex `T ∉ K↓_S` adjacent to `w ∈ K↓_S` has `w ∖ S ⊆ T ∖ S` and `|T ∖ S| ≤ 2` (`two_down`), and dually for
  `K↑_U` (`two_up`);
* a common neighbour `T` of adjacent `i, j` satisfies `i ∩ j ⊆ T` or `T ⊆ i ∪ j` (`common_nbr`), which gives the pair
  property with `C' = K↑_{i ∪ j}` or `C' = K↓_{i ∩ j}`;
* the neighbourhood of `T` is covered by the `k` cliques `K↓_{T ∖ {a}}`, `a ∈ T`.

The cliques `K↓_S` form a clique decomposition of `J(n,k)` (`decomp`).
-/

namespace PtolCAT0

open Finset

namespace KJnKComb

/-- The vertex set of `J(n,k)`. -/
abbrev JV (n k : ℕ) := {T : Finset (Fin n) // T.card = k}

variable {n k : ℕ}

/-- `K↓_S = {T : S ⊆ T}`. -/
def down (k : ℕ) (S : Finset (Fin n)) : Finset (JV n k) := univ.filter fun T => S ⊆ T.1

/-- `K↑_U = {T : T ⊆ U}`. -/
def up (k : ℕ) (U : Finset (Fin n)) : Finset (JV n k) := univ.filter fun T => T.1 ⊆ U

/-- The cliques `K↓_S` (`|S| = k − 1`) and `K↑_U` (`|U| = k + 1`). -/
def cliques (n k : ℕ) : Finset (Finset (JV n k)) :=
  ((univ : Finset (Finset (Fin n))).filter fun S => S.card = k - 1).image (down k) ∪
    ((univ : Finset (Finset (Fin n))).filter fun U => U.card = k + 1).image (up k)

theorem mem_down {S : Finset (Fin n)} {T : JV n k} : T ∈ down k S ↔ S ⊆ T.1 := by
  unfold down
  simp

theorem mem_up {U : Finset (Fin n)} {T : JV n k} : T ∈ up k U ↔ T.1 ⊆ U := by
  unfold up
  simp

theorem down_mem {S : Finset (Fin n)} (hS : S.card = k - 1) : down k S ∈ cliques n k :=
  mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hS⟩))

theorem up_mem {U : Finset (Fin n)} (hU : U.card = k + 1) : up k U ∈ cliques n k :=
  mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hU⟩))

theorem mem_cliques {C : Finset (JV n k)} (hC : C ∈ cliques n k) :
    (∃ S : Finset (Fin n), S.card = k - 1 ∧ down k S = C) ∨ ∃ U : Finset (Fin n), U.card = k + 1 ∧ up k U = C := by
  unfold cliques at hC
  simpa only [mem_union, mem_image, mem_filter, mem_univ, true_and] using hC

/-- `A ∼ B` iff `|A ∩ B| = k − 1`. -/
theorem adj_iff {A B : JV n k} : (johnson n k).Adj A B ↔ (A.1 ∩ B.1).card + 1 = k := by
  have h1 : (A.1 \ B.1).card + (A.1 ∩ B.1).card = k := by rw [card_sdiff_add_card_inter, A.2]
  have h2 : (B.1 \ A.1).card + (A.1 ∩ B.1).card = k := by rw [inter_comm, card_sdiff_add_card_inter, B.2]
  show (A.1 \ B.1).card = 1 ∧ (B.1 \ A.1).card = 1 ↔ _
  constructor
  · rintro ⟨h3, -⟩
    omega
  · intro h
    constructor <;> omega

theorem inter_lt {A B : JV n k} (h : A ≠ B) : (A.1 ∩ B.1).card < k := by
  by_contra hc
  replace hc := not_lt.mp hc
  have e : A.1 ∩ B.1 = A.1 := eq_of_subset_of_card_le inter_subset_left (by rw [A.2]; exact hc)
  have hAB : A.1 ⊆ B.1 := by
    rw [← e]
    exact inter_subset_right
  exact h (Subtype.ext (eq_of_subset_of_card_le hAB (by rw [A.2, B.2])))

theorem adj_of {A B : JV n k} (h : A ≠ B) (hc : k ≤ (A.1 ∩ B.1).card + 1) : (johnson n k).Adj A B :=
  adj_iff.mpr (by have := inter_lt h; omega)

theorem clique_down {S : Finset (Fin n)} (hS : S.card = k - 1) {u v : JV n k} (hu : u ∈ down k S)
    (hv : v ∈ down k S) (huv : u ≠ v) : (johnson n k).Adj u v :=
  adj_of huv (by have := card_le_card (subset_inter (mem_down.mp hu) (mem_down.mp hv)); omega)

theorem clique_up {U : Finset (Fin n)} (hU : U.card = k + 1) {u v : JV n k} (hu : u ∈ up k U)
    (hv : v ∈ up k U) (huv : u ≠ v) : (johnson n k).Adj u v := by
  have h1 := card_le_card (union_subset (mem_up.mp hu) (mem_up.mp hv))
  have h2 := card_union_add_card_inter u.1 v.1
  rw [u.2, v.2] at h2
  exact adj_of huv (by omega)

theorem card_sdiff_down (hk : 1 ≤ k) {S : Finset (Fin n)} (hS : S.card = k - 1) {w : JV n k} (h : S ⊆ w.1) :
    (w.1 \ S).card = 1 := by
  have := card_sdiff_add_card_eq_card h
  rw [w.2, hS] at this
  omega

theorem card_sdiff_up {U : Finset (Fin n)} (hU : U.card = k + 1) {w : JV n k} (h : w.1 ⊆ U) :
    (U \ w.1).card = 1 := by
  have := card_sdiff_add_card_eq_card h
  rw [w.2, hU] at this
  omega

/-- `|K↓_S| = n − k + 1`. -/
theorem card_down (hk : 1 ≤ k) (hkn : k ≤ n) {S : Finset (Fin n)} (hS : S.card = k - 1) :
    (down k S).card = n - k + 1 := by
  have hc : (univ \ S).card = n - k + 1 := by
    rw [card_univ_sdiff, Fintype.card_fin, hS]
    omega
  rw [← hc]
  symm
  refine card_bij (fun x hx => ⟨insert x S, ?_⟩) ?_ ?_ ?_
  · rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hS]
    omega
  · intro x _
    rw [mem_down]
    exact subset_insert x S
  · intro x hx y _ hxy
    have e : insert x S = insert y S := congrArg Subtype.val hxy
    have hx' : x ∈ insert y S := by
      rw [← e]
      exact mem_insert_self x S
    rcases mem_insert.mp hx' with h | h
    · exact h
    · exact absurd h (mem_sdiff.mp hx).2
  · intro T hT
    rw [mem_down] at hT
    obtain ⟨x, hx⟩ := card_eq_one.mp (card_sdiff_down hk hS hT)
    have hxT : x ∈ T.1 \ S := by
      rw [hx]
      exact mem_singleton_self x
    refine ⟨x, mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hxT).2⟩, Subtype.ext ?_⟩
    show insert x S = T.1
    rw [insert_eq, ← hx, sdiff_union_of_subset hT]

/-- A subfamily of `K↓_S` whose differences `w ∖ S` lie in `X` has at most `|X|` members. -/
theorem card_le_of_down (hk : 1 ≤ k) {S : Finset (Fin n)} (hS : S.card = k - 1) {F : Finset (JV n k)}
    (hF : F ⊆ down k S) {X : Finset (Fin n)} (hX : ∀ w ∈ F, w.1 \ S ⊆ X) : F.card ≤ X.card := by
  calc F.card ≤ (X.powersetCard 1).card := by
        refine card_le_card_of_injOn (fun w => w.1 \ S) (fun w hw => ?_) (fun a ha b hb hab => ?_)
        · exact mem_powersetCard.mpr ⟨hX w hw, card_sdiff_down hk hS (mem_down.mp (hF hw))⟩
        · have haS := mem_down.mp (hF (mem_coe.mp ha))
          have hbS := mem_down.mp (hF (mem_coe.mp hb))
          have hab' : a.1 \ S = b.1 \ S := hab
          apply Subtype.ext
          rw [← sdiff_union_of_subset haS, ← sdiff_union_of_subset hbS, hab']
    _ = X.card := by rw [card_powersetCard, Nat.choose_one_right]

/-- A subfamily of `K↑_U` whose complements `U ∖ w` lie in `X` has at most `|X|` members. -/
theorem card_le_of_up {U : Finset (Fin n)} (hU : U.card = k + 1) {F : Finset (JV n k)}
    (hF : F ⊆ up k U) {X : Finset (Fin n)} (hX : ∀ w ∈ F, U \ w.1 ⊆ X) : F.card ≤ X.card := by
  calc F.card ≤ (X.powersetCard 1).card := by
        refine card_le_card_of_injOn (fun w => U \ w.1) (fun w hw => ?_) (fun a ha b hb hab => ?_)
        · exact mem_powersetCard.mpr ⟨hX w hw, card_sdiff_up hU (mem_up.mp (hF hw))⟩
        · have haU := mem_up.mp (hF (mem_coe.mp ha))
          have hbU := mem_up.mp (hF (mem_coe.mp hb))
          have hab' : U \ a.1 = U \ b.1 := hab
          apply Subtype.ext
          rw [← _root_.sdiff_sdiff_eq_self haU, ← _root_.sdiff_sdiff_eq_self hbU, hab']
    _ = X.card := by rw [card_powersetCard, Nat.choose_one_right]

/-- A vertex outside `K↓_S` has at most two neighbours in `K↓_S`. -/
theorem two_down (hk : 1 ≤ k) {S : Finset (Fin n)} (hS : S.card = k - 1) {T : JV n k} (hT : T ∉ down k S) :
    ((down k S).filter ((johnson n k).Adj T)).card ≤ 2 := by
  have hST : ¬ S ⊆ T.1 := fun h => hT (mem_down.mpr h)
  have hlt : (S ∩ T.1).card < k - 1 := by
    rw [← hS]
    refine lt_of_le_of_ne (card_le_card inter_subset_left) fun h => hST ?_
    have e := eq_of_subset_of_card_le (inter_subset_left : S ∩ T.1 ⊆ S) h.ge
    rw [← e]
    exact inter_subset_right
  rcases ((down k S).filter ((johnson n k).Adj T)).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
  · rw [h0, card_empty]
    omega
  refine (card_le_of_down hk hS (filter_subset _ _) (X := T.1 \ S) ?_).trans ?_
  · intro w hw
    rw [mem_filter, mem_down] at hw
    intro x hx
    rw [mem_sdiff] at hx ⊢
    refine ⟨?_, hx.2⟩
    by_contra hxT
    obtain ⟨z, hz⟩ := card_eq_one.mp (card_sdiff_down hk hS hw.1)
    have hsub : w.1 ∩ T.1 ⊆ S ∩ T.1 := by
      intro y hy
      rw [mem_inter] at hy ⊢
      refine ⟨?_, hy.2⟩
      by_contra hyS
      have hx' : x ∈ w.1 \ S := mem_sdiff.mpr hx
      have hy' : y ∈ w.1 \ S := mem_sdiff.mpr ⟨hy.1, hyS⟩
      rw [hz, mem_singleton] at hx' hy'
      exact hxT (by rw [hx', ← hy']; exact hy.2)
    have h1 := card_le_card hsub
    have h2 := adj_iff.mp hw.2
    rw [inter_comm] at h2
    omega
  · rw [mem_filter, mem_down] at hw₀
    have h2 := adj_iff.mp hw₀.2
    have hsub : T.1 ∩ w₀.1 ⊆ (w₀.1 \ S) ∪ (S ∩ T.1) := by
      intro y hy
      rw [mem_inter] at hy
      rw [mem_union, mem_sdiff, mem_inter]
      by_cases hyS : y ∈ S
      · exact Or.inr ⟨hyS, hy.1⟩
      · exact Or.inl ⟨hy.2, hyS⟩
    have h3 := (card_le_card hsub).trans (card_union_le _ _)
    have hc := card_sdiff_down hk hS hw₀.1
    have h4 := card_sdiff_add_card_inter T.1 S
    rw [T.2, inter_comm] at h4
    omega

/-- A vertex outside `K↑_U` has at most two neighbours in `K↑_U`. -/
theorem two_up {U : Finset (Fin n)} (hU : U.card = k + 1) {T : JV n k} (hT : T ∉ up k U) :
    ((up k U).filter ((johnson n k).Adj T)).card ≤ 2 := by
  have hTU : ¬ T.1 ⊆ U := fun h => hT (mem_up.mpr h)
  have hTk := T.2
  have hlt : (U ∩ T.1).card < T.1.card := by
    refine lt_of_le_of_ne (card_le_card inter_subset_right) fun h => hTU ?_
    have e := eq_of_subset_of_card_le (inter_subset_right : U ∩ T.1 ⊆ T.1) h.ge
    rw [← e]
    exact inter_subset_left
  rcases ((up k U).filter ((johnson n k).Adj T)).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
  · rw [h0, card_empty]
    omega
  refine (card_le_of_up hU (filter_subset _ _) (X := U \ T.1) ?_).trans ?_
  · intro w hw
    rw [mem_filter, mem_up] at hw
    intro x hx
    rw [mem_sdiff] at hx ⊢
    refine ⟨hx.1, fun hxT => ?_⟩
    have hxUT : x ∈ U ∩ T.1 := mem_inter.mpr ⟨hx.1, hxT⟩
    have hsub : w.1 ∩ T.1 ⊆ (U ∩ T.1).erase x := by
      intro y hy
      rw [mem_inter] at hy
      rw [mem_erase, mem_inter]
      refine ⟨fun e => hx.2 ?_, hw.1 hy.1, hy.2⟩
      rw [← e]
      exact hy.1
    have h1 := card_le_card hsub
    have h2 := adj_iff.mp hw.2
    have h3 := card_erase_add_one hxUT
    rw [inter_comm] at h2
    omega
  · rw [mem_filter, mem_up] at hw₀
    have h2 := adj_iff.mp hw₀.2
    have hsub : T.1 ∩ w₀.1 ⊆ U ∩ T.1 := by
      intro y hy
      rw [mem_inter] at hy ⊢
      exact ⟨hw₀.1 hy.2, hy.1⟩
    have h3 := card_le_card hsub
    have h4 := card_sdiff_add_card_inter U T.1
    rw [hU] at h4
    omega

/-- A common neighbour `T` of adjacent `i, j` contains `i ∩ j` or lies in `i ∪ j`. -/
theorem common_nbr {i j T : JV n k} (hij : (johnson n k).Adj i j) (hi : (johnson n k).Adj T i)
    (hj : (johnson n k).Adj T j) : i.1 ∩ j.1 ⊆ T.1 ∨ T.1 ⊆ i.1 ∪ j.1 := by
  by_cases h : i.1 ∩ j.1 ⊆ T.1
  · exact Or.inl h
  right
  obtain ⟨z, hz, hzT⟩ := not_subset.mp h
  have h1 := adj_iff.mp hi
  have h2 := adj_iff.mp hj
  have h3 := adj_iff.mp hij
  have h4 : (T.1 ∩ i.1) ∩ (T.1 ∩ j.1) ⊆ (i.1 ∩ j.1).erase z := by
    intro y hy
    simp only [mem_inter] at hy
    rw [mem_erase, mem_inter]
    refine ⟨fun e => hzT ?_, hy.1.2, hy.2.2⟩
    rw [← e]
    exact hy.1.1
  have h5 := card_erase_add_one hz
  have h6 := card_union_add_card_inter (T.1 ∩ i.1) (T.1 ∩ j.1)
  have h7 : (T.1 ∩ i.1) ∪ (T.1 ∩ j.1) ⊆ T.1 := union_subset inter_subset_left inter_subset_left
  have h8 := card_le_card h4
  have h9 : (T.1 ∩ i.1) ∪ (T.1 ∩ j.1) = T.1 := eq_of_subset_of_card_le h7 (by rw [T.2]; omega)
  intro y hy
  rw [← h9, mem_union, mem_inter, mem_inter] at hy
  rw [mem_union]
  rcases hy with hy | hy
  · exact Or.inl hy.2
  · exact Or.inr hy.2

theorem card_union_of_adj {i j : JV n k} (hij : (johnson n k).Adj i j) : (i.1 ∪ j.1).card = k + 1 := by
  have h1 := adj_iff.mp hij
  have h2 := card_union_add_card_inter i.1 j.1
  rw [i.2, j.2] at h2
  omega

/-- **The clique family of `J(n,k)` satisfies the hypotheses of the abstract KKT bound.** -/
theorem cliqueData (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    KJnKAbs.CliqueData (johnson n k).Adj (cliques n k) k (n - k + 1) where
  symm := fun _ _ h => ⟨h.2, h.1⟩
  irrefl := fun T h => by
    have := h.1
    simp at this
  clique := by
    intro C hC u hu v hv huv
    rcases mem_cliques hC with ⟨S, hS, rfl⟩ | ⟨U, hU, rfl⟩
    · exact clique_down hS hu hv huv
    · exact clique_up hU hu hv huv
  card_le := by
    intro C hC
    rcases mem_cliques hC with ⟨S, hS, rfl⟩ | ⟨U, hU, rfl⟩
    · exact (card_down hk (by omega) hS).le
    · exact (card_le_of_up hU subset_rfl (X := U) fun _ _ => sdiff_subset).trans (by omega)
  cover := by
    intro T
    obtain ⟨a, ha⟩ := card_pos.mp (by rw [T.2]; omega : 0 < T.1.card)
    exact ⟨down k (T.1.erase a), down_mem (by rw [card_erase_of_mem ha, T.2]),
      mem_down.mpr (erase_subset a T.1)⟩
  edge := by
    intro T T' h
    exact ⟨down k (T.1 ∩ T'.1), down_mem (by have := adj_iff.mp h; omega),
      mem_down.mpr inter_subset_left, mem_down.mpr inter_subset_right⟩
  two := by
    intro C hC T hT
    rcases mem_cliques hC with ⟨S, hS, rfl⟩ | ⟨U, hU, rfl⟩
    · exact two_down hk hS hT
    · exact two_up hU hT
  pair := by
    intro C hC i hi j hj hij
    rcases mem_cliques hC with ⟨S, hS, rfl⟩ | ⟨U, hU, rfl⟩
    · have hadj := clique_down hS hi hj hij
      refine ⟨up k (i.1 ∪ j.1), up_mem (card_union_of_adj hadj), mem_up.mpr subset_union_left,
        mem_up.mpr subset_union_right, fun T hT hTi hTj => ?_⟩
      rcases common_nbr hadj hTi hTj with h | h
      · exact absurd (mem_down.mpr ((subset_inter (mem_down.mp hi) (mem_down.mp hj)).trans h)) hT
      · exact mem_up.mpr h
    · have hadj := clique_up hU hi hj hij
      refine ⟨down k (i.1 ∩ j.1), down_mem (by have := adj_iff.mp hadj; omega),
        mem_down.mpr inter_subset_left, mem_down.mpr inter_subset_right, fun T hT hTi hTj => ?_⟩
      rcases common_nbr hadj hTi hTj with h | h
      · exact mem_down.mpr h
      · exact absurd (mem_up.mpr (h.trans (union_subset (mem_up.mp hi) (mem_up.mp hj)))) hT
  nbr := by
    intro T
    refine ⟨T.1.image fun a => down k (T.1.erase a), ?_, card_image_le.trans T.2.le, ?_, ?_⟩
    · intro C hC
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
      exact down_mem (by rw [card_erase_of_mem ha, T.2])
    · intro C hC
      obtain ⟨a, -, rfl⟩ := mem_image.mp hC
      exact mem_down.mpr (erase_subset a T.1)
    · intro T' hTT'
      obtain ⟨a, ha⟩ := card_eq_one.mp hTT'.1
      have haT : a ∈ T.1 \ T'.1 := by
        rw [ha]
        exact mem_singleton_self a
      refine ⟨down k (T.1.erase a), mem_image_of_mem _ (mem_sdiff.mp haT).1, mem_down.mpr ?_⟩
      intro b hb
      rw [mem_erase] at hb
      by_contra hbT'
      have hb' : b ∈ T.1 \ T'.1 := mem_sdiff.mpr ⟨hb.2, hbT'⟩
      rw [ha, mem_singleton] at hb'
      exact hb.1 hb'

/-- **The cliques `K↓_S` decompose `J(n,k)`.** -/
theorem decomp (hk : 1 ≤ k) (hkn : k ≤ n) {t : ℕ} (e : Fin t ≃ {S : Finset (Fin n) // S.card = k - 1}) :
    IsCliqueDecomp (johnson n k) (n - k + 1) t fun a => down k (e a).1 := by
  refine ⟨fun a => ⟨card_down hk hkn (e a).2, fun u hu v hv huv => clique_down (e a).2 hu hv huv⟩,
    fun u v huv => ?_⟩
  have hc : (u.1 ∩ v.1).card = k - 1 := by
    have := adj_iff.mp huv
    omega
  refine ⟨e.symm ⟨u.1 ∩ v.1, hc⟩, ?_, ?_⟩
  · simp only [Equiv.apply_symm_apply]
    exact ⟨mem_down.mpr inter_subset_left, mem_down.mpr inter_subset_right⟩
  · rintro a ⟨hua, hva⟩
    rw [Equiv.eq_symm_apply]
    apply Subtype.ext
    exact eq_of_subset_of_card_le (subset_inter (mem_down.mp hua) (mem_down.mp hva))
      (le_of_eq (by rw [hc, (e a).2]))

end KJnKComb

end PtolCAT0
