import PtolCAT0.Spec10
import PtolCAT0.J104
import PtolCAT0.Polytabloid1
import PtolCAT0.Jn3Main

/-!
# Theorem 6.3, the "if" direction for `κ_P`, `SDP`, `κ_m`

* `κ_P`, `SDP` and `κ_m` are invariant under graph isomorphisms (`kappaOf_iso`, `sdp_iso`): pseudometrics and
  positive semidefinite matrices are transported along the bijection, and the capacity and `∑_E d` are unchanged.
  `A ↦ Aᶜ` is an isomorphism `J(n,k) ≅ J(n,n−k)` (`complEquiv`), so we may assume `k ≤ n/2`.
* For `k ≤ n/2`, `SDP = κ_m = (s²/4) C(n,k−1)` is Theorem 6.1(1). If `n − k ≥ 5`, `κ_P` is Lemma 6.2. Otherwise
  `(n, k)` is one of `(2,1)`, `(3,1)`, `(4,1)`, `(5,1)`, `(4,2)`, `(5,2)`, `(6,2)`, `(6,3)` (the pairs `(7,3)` and
  `(8,4)` are excluded), and `L(J(n,k)) = (s²/4) C(n,k−1)`, which forces `κ_P` to the same value since
  `L ≤ κ_P ≤ κ_m`. For `k = 1` (`J(n,1) ≅ K_n`) the single clique gets a balanced profile; for `J(4,2)` the three
  perfect matchings of `K_4`, for `J(5,2)` two Hamiltonian cycles of `K_5`, for `J(6,2)` a `1`-factorization of `K_6`
  colour the pairs with a constant profile (checked by evaluation, `check_*`); `J(6,3)` is Theorem 6.9(2).
-/

namespace PtolCAT0

open Finset KJnKComb

namespace AllJnK

/-! ### Isomorphism invariance -/

section Iso

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
theorem sum2_comp (e : V ≃ W) (g : W → W → ℝ) : ∑ u, ∑ v, g (e u) (e v) = ∑ x, ∑ y, g x y := by
  rw [← e.sum_comp (fun x => ∑ y, g x y)]
  exact sum_congr rfl fun u _ => e.sum_comp (g (e u))

omit [DecidableEq V] [DecidableEq W] in
theorem edgeSum_iso (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] (e : V ≃ W)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (d : W → W → ℝ) :
    edgeSum G (fun u v => d (e u) (e v)) = edgeSum H d := by
  unfold edgeSum
  rw [← sum2_comp e]
  simp only [hadj]

omit [DecidableEq V] [DecidableEq W] in
theorem capacity_iso (e : V ≃ W) (d : W → W → ℝ) : capacity (fun u v => d (e u) (e v)) = capacity d := by
  unfold capacity
  congr 2
  ext r
  constructor
  · rintro ⟨l, ⟨hl0, hl1⟩, rfl⟩
    refine ⟨fun x => l (e.symm x), ⟨fun x => hl0 _, ?_⟩, ?_⟩
    · rw [← e.sum_comp]
      simpa using hl1
    · rw [← sum2_comp e]
      simp
  · rintro ⟨l, ⟨hl0, hl1⟩, rfl⟩
    refine ⟨fun u => l (e u), ⟨fun u => hl0 _, by rw [e.sum_comp]; exact hl1⟩, ?_⟩
    rw [← sum2_comp e]

theorem isPseudometric_comp {X Y : Type} (f : X → Y) {d : Y → Y → ℝ} (h : IsPseudometric d) :
    IsPseudometric fun u v => d (f u) (f v) :=
  ⟨fun _ => h.1 _, fun _ _ => h.2.1 _ _, fun _ _ _ => h.2.2 _ _ _⟩

omit [DecidableEq V] [DecidableEq W] in
theorem kappaOf_iso (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] (e : V ≃ W)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (MV : (V → V → ℝ) → Prop) (MW : (W → W → ℝ) → Prop)
    (hM : ∀ d : W → W → ℝ, MV (fun u v => d (e u) (e v)) ↔ MW d) : kappaOf G MV = kappaOf H MW := by
  unfold kappaOf
  rw [Fintype.card_congr e]
  split_ifs with h
  · rfl
  congr 1
  ext r
  constructor
  · rintro ⟨d, hp, hm, hne, rfl⟩
    let dW : W → W → ℝ := fun x y => d (e.symm x) (e.symm y)
    have hre : (fun u v => dW (e u) (e v)) = d := by
      funext u v
      simp [dW]
    refine ⟨dW, isPseudometric_comp e.symm hp, (hM dW).mp (by rw [hre]; exact hm), fun h0 => hne ?_, ?_⟩
    · funext u v
      have h1 := congrFun (congrFun h0 (e u)) (e v)
      simpa [dW] using h1
    · rw [← edgeSum_iso G H e hadj, ← capacity_iso e, hre]
  · rintro ⟨d, hp, hm, hne, rfl⟩
    refine ⟨fun u v => d (e u) (e v), isPseudometric_comp e hp, (hM d).mpr hm, fun h0 => hne ?_, ?_⟩
    · funext x y
      have h1 := congrFun (congrFun h0 (e.symm x)) (e.symm y)
      simpa using h1
    · rw [edgeSum_iso G H e hadj, capacity_iso e]

omit [DecidableEq V] [DecidableEq W] in
theorem sdp_iso (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] (e : V ≃ W)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) : sdp G = sdp H := by
  unfold sdp
  congr 1
  ext r
  constructor
  · rintro ⟨X, hX, hd, rfl⟩
    refine ⟨X.submatrix e.symm e.symm, hX.submatrix _, fun x => hd _, ?_⟩
    rw [← edgeSum_iso G H e hadj]
    simp [Matrix.submatrix_apply]
  · rintro ⟨X, hX, hd, rfl⟩
    exact ⟨X.submatrix e e, hX.submatrix _, fun v => hd _, (edgeSum_iso G H e hadj _).symm⟩

omit [DecidableEq V] [DecidableEq W] in
theorem kappaP_iso (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] (e : V ≃ W)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) : kappaP G = kappaP H :=
  kappaOf_iso G H e hadj _ _ fun d =>
    ⟨fun h a b c x => by simpa using h (e.symm a) (e.symm b) (e.symm c) (e.symm x),
      fun h a b c x => h (e a) (e b) (e c) (e x)⟩

omit [DecidableEq V] [DecidableEq W] in
theorem kappaM_iso (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] (e : V ≃ W)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) : kappaM G = kappaM H :=
  kappaOf_iso G H e hadj _ _ fun _ => Iff.rfl

end Iso

/-- Complementation `J(n,k) ≅ J(n,n−k)`. -/
def complEquiv (n k : ℕ) (hk : k ≤ n) : JV n k ≃ JV n (n - k) where
  toFun A := ⟨A.1ᶜ, by rw [card_compl, Fintype.card_fin, A.2]⟩
  invFun B := ⟨B.1ᶜ, by rw [card_compl, Fintype.card_fin, B.2]; omega⟩
  left_inv A := Subtype.ext (compl_compl _)
  right_inv B := Subtype.ext (compl_compl _)

theorem complEquiv_adj (n k : ℕ) (hk : k ≤ n) (A B : JV n k) :
    (johnson n k).Adj A B ↔ (johnson n (n - k)).Adj (complEquiv n k hk A) (complEquiv n k hk B) := by
  show (A.1 \ B.1).card = 1 ∧ (B.1 \ A.1).card = 1 ↔ (A.1ᶜ \ B.1ᶜ).card = 1 ∧ (B.1ᶜ \ A.1ᶜ).card = 1
  rw [compl_sdiff_compl, compl_sdiff_compl]
  exact And.comm

/-! ### `L` from a constant profile on the cliques `K↓_S` -/

/-- The members of `K↓_S` of colour `c` correspond to the new points. -/
theorem card_filter_down_gen {n k : ℕ} (hk : 1 ≤ k) (f : ℕ → Fin 3) {S : Finset (Fin n)} (hS : S.card = k - 1)
    (c : Fin 3) : ((down k S).filter fun T : JV n k => f (J104.code T.1) = c).card =
      (univ.filter fun x : Fin n => x ∉ S ∧ f (J104.code S + 2 ^ (x : ℕ)) = c).card := by
  symm
  refine card_bij (fun x hx => ⟨insert x S, ?_⟩) ?_ ?_ ?_
  · have := card_insert_of_notMem (mem_filter.mp hx).2.1
    omega
  · intro x hx
    obtain ⟨-, hxS, hfx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_down.mpr (subset_insert x S), ?_⟩
    show f (J104.code (insert x S)) = c
    rw [J104.code_insert hxS]
    exact hfx
  · intro x hx y _ hxy
    have e : insert x S = insert y S := congrArg Subtype.val hxy
    have hx' : x ∈ insert y S := by
      rw [← e]
      exact mem_insert_self x S
    rcases mem_insert.mp hx' with h | h
    · exact h
    · exact absurd h (mem_filter.mp hx).2.1
  · intro T hT
    obtain ⟨hT1, hT2⟩ := mem_filter.mp hT
    rw [mem_down] at hT1
    obtain ⟨x, hx⟩ := card_eq_one.mp (card_sdiff_down hk hS hT1)
    have hxT : x ∈ T.1 \ S := by
      rw [hx]
      exact mem_singleton_self x
    have hxS : x ∉ S := (mem_sdiff.mp hxT).2
    have hT' : insert x S = T.1 := by
      rw [insert_eq, ← hx, sdiff_union_of_subset hT1]
    refine ⟨x, mem_filter.mpr ⟨mem_univ x, hxS, ?_⟩, Subtype.ext hT'⟩
    rw [← J104.code_insert hxS, hT']
    exact hT2

/-- The colouring with code table `t`: colour `(t >>> 2N) mod 4` (reduced mod `3`) of the set with code `N`. -/
def colT (t N : ℕ) : Fin 3 := ⟨(t >>> (2 * N)) % 4 % 3, Nat.mod_lt _ (by norm_num)⟩

theorem tripodL_of_profile_k {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (f : ℕ → Fin 3) (m : Fin 3 → ℕ)
    (hm : ∀ c, m c ≤ (n - k + 1) / 2)
    (h : ∀ S : Finset (Fin n), S.card = k - 1 → ∀ c,
      (univ.filter fun x : Fin n => x ∉ S ∧ f (J104.code S + 2 ^ (x : ℕ)) = c).card = m c) :
    tripodL (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * ((n.choose (k - 1) : ℕ) : ℝ) := by
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k - 1} = n.choose (k - 1) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (Fin (n.choose (k - 1)) ≃ {S : Finset (Fin n) // S.card = k - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hK := decomp hk (by omega) e
  exact SntKs.tripodL_eq_of_profile (johnson n k) (by omega) (Nat.choose_pos (by omega)) hK
    (fun T => f (J104.code T.1)) m hm fun a c => by
      rw [card_filter_down_gen hk f (e a).2 c]
      exact h (e a).1 (e a).2 c

theorem tripodL_k1 (n : ℕ) (hn : 2 ≤ n) (f : ℕ → Fin 3) (m : Fin 3 → ℕ) (hm : ∀ c, m c ≤ n / 2)
    (h : ∀ c, (univ.filter fun x : Fin n => f (2 ^ (x : ℕ)) = c).card = m c) :
    tripodL (johnson n 1) = ((n - 1 + 1 : ℕ) : ℝ) ^ 2 / 4 * ((n.choose (1 - 1) : ℕ) : ℝ) := by
  refine tripodL_of_profile_k le_rfl (by omega) f m (fun c => by have := hm c; omega) fun S hS c => ?_
  rw [card_eq_zero.mp hS]
  simpa [J104.code] using h c

theorem tripodL_k2 (n : ℕ) (hn : 4 ≤ n) (f : ℕ → Fin 3) (m : Fin 3 → ℕ) (hm : ∀ c, m c ≤ (n - 1) / 2)
    (h : ∀ a : Fin n, ∀ c, (univ.filter fun x : Fin n => x ≠ a ∧ f (2 ^ (a : ℕ) + 2 ^ (x : ℕ)) = c).card = m c) :
    tripodL (johnson n 2) = ((n - 2 + 1 : ℕ) : ℝ) ^ 2 / 4 * ((n.choose (2 - 1) : ℕ) : ℝ) := by
  refine tripodL_of_profile_k (by norm_num) (by omega) f m (fun c => by have := hm c; omega) fun S hS c => ?_
  obtain ⟨a, rfl⟩ := card_eq_one.mp hS
  simpa [J104.code] using h a c

/-! ### The small cases -/

theorem check21 : ∀ c, (univ.filter fun x : Fin 2 => colT 0x10 (2 ^ (x : ℕ)) = c).card = ![1, 1, 0] c := by
  decide

theorem check31 : ∀ c, (univ.filter fun x : Fin 3 => colT 0x210 (2 ^ (x : ℕ)) = c).card = ![1, 1, 1] c := by
  decide

theorem check41 : ∀ c, (univ.filter fun x : Fin 4 => colT 0x10100 (2 ^ (x : ℕ)) = c).card = ![2, 2, 0] c := by
  decide

theorem check51 :
    ∀ c, (univ.filter fun x : Fin 5 => colT 0x200010100 (2 ^ (x : ℕ)) = c).card = ![2, 2, 1] c := by
  decide

theorem check42 : ∀ a : Fin 4, ∀ c,
    (univ.filter fun x : Fin 4 => x ≠ a ∧ colT 0x182400 (2 ^ (a : ℕ) + 2 ^ (x : ℕ)) = c).card = ![1, 1, 1] c := by
  decide

theorem check52 : ∀ a : Fin 5, ∀ c,
    (univ.filter fun x : Fin 5 => x ≠ a ∧ colT 0x11000140400 (2 ^ (a : ℕ) + 2 ^ (x : ℕ)) = c).card =
      ![2, 2, 0] c := by
  decide

theorem check62 : ∀ a : Fin 6, ∀ c,
    (univ.filter fun x : Fin 6 =>
      x ≠ a ∧ colT 0x2000101000000010400182040 (2 ^ (a : ℕ) + 2 ^ (x : ℕ)) = c).card = ![2, 2, 1] c := by
  decide

/-- `L(J(n,k)) = (s²/4) C(n,k−1)` for the pairs `1 ≤ k ≤ n − k ≤ 4` other than `(7,3)`, `(8,4)`. -/
theorem tripodL_small (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) (h5 : ¬ 5 ≤ n - k)
    (hex : ¬ ((n = 7 ∧ k = 3) ∨ (n = 8 ∧ k = 4))) :
    tripodL (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * ((n.choose (k - 1) : ℕ) : ℝ) := by
  have hn8 : n ≤ 8 := by omega
  have hk4 : k ≤ 4 := by omega
  interval_cases n <;> interval_cases k
  all_goals first
    | omega
    | exact tripodL_k1 2 le_rfl _ _ (by decide) check21
    | exact tripodL_k1 3 (by norm_num) _ _ (by decide) check31
    | exact tripodL_k1 4 (by norm_num) _ _ (by decide) check41
    | exact tripodL_k1 5 (by norm_num) _ _ (by decide) check51
    | exact tripodL_k2 4 le_rfl _ _ (by decide) check42
    | exact tripodL_k2 5 (by norm_num) _ _ (by decide) check52
    | exact tripodL_k2 6 (by norm_num) _ _ (by decide) check62
    | exact (thm_jn3_main 6 (Or.inl rfl)).1

/-- The case `k ≤ n/2`. -/
theorem main_le (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) (hex : ¬ ((n = 7 ∧ k = 3) ∨ (n = 8 ∧ k = 4))) :
    kappaP (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    sdp (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) ∧
    kappaM (johnson n k) = ((n - k + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n (k - 1) : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, hsdp, hM⟩ := thm_polytabloid_1 n k hk hn
  refine ⟨?_, hsdp, hM⟩
  by_cases h5 : 5 ≤ n - k
  · exact (lem_kjnk_kkt_P n k hk hn h5).1
  · have hL := tripodL_small n k hk hn h5 hex
    have hH := lem_hierarchy_core (JV n k) (johnson n k)
    apply le_antisymm
    · rw [← hM]
      exact hH.2.2.2.2.1
    · rw [← hL]
      exact hH.2.1.trans (hH.2.2.1.trans hH.2.2.2.1)

end AllJnK

open AllJnK in
/-- **Theorem 6.3** (`thm:all_jnk`), the "if" direction for `κ_P`, `SDP`, `κ_m`. -/
theorem thm_all_jnk_P : stmt_thm_all_jnk_P := by
  intro n k hk hkn hex
  by_cases hle : k ≤ n - k
  · rw [min_eq_left hle] at hex ⊢
    exact main_le n k hk (by omega) hex
  · have hmin : min k (n - k) = n - k := min_eq_right (by omega)
    rw [hmin] at hex ⊢
    have h := main_le n (n - k) (by omega) (by omega) hex
    have hadj := complEquiv_adj n k (by omega)
    rw [kappaP_iso _ _ (complEquiv n k (by omega)) hadj, sdp_iso _ _ (complEquiv n k (by omega)) hadj,
      kappaM_iso _ _ (complEquiv n k (by omega)) hadj]
    exact h

end PtolCAT0
