import PtolCAT0.X5Graph
import PtolCAT0.SntKsL
import PtolCAT0.Hierarchy

/-!
# Proposition 4.5(1): `L(Λ(X_5)) < 475`

By Theorem 4.2(2), `L(Λ(X_5)) = (25/4)·76 = 475` would give `π : E(X_5) → {1,2,3}` with a constant profile
`(m_1, m_2, m_3)` on the vertex stars, `m_i ≤ 2`, `∑ m_i = 5`; so some `m_c = 1`, i.e. the colour class `H` of `c` is
a `1`-factor. In the copy `A_j` of `B_5` (`15` vertices), `15 = ∑_{v ∈ A_j} deg_H(v) = ∑_{e ∈ H} |e ∩ A_j|`, and
`|e ∩ A_j|` is even for every edge except the bridge `e_j = v₀ w_j`; hence `e_j ∈ H` for every `j`, and `v₀` meets two
edges of `H`, a contradiction. With `L ≤ κ_m ≤ 475` (Lemma 1.1) this gives `L < 475`.
-/

namespace PtolCAT0

open Finset

namespace X5c

/-- The edges of `X_5`. -/
abbrev E5 := {e : Sym2 (Fin 76) // e ∈ X5.edgeSet}

/-- The vertex `v₀`. -/
def v0 : Fin 76 := decE.symm none

/-- The degree-`4` vertex `(0,1)` of copy `j`. -/
def wj (j : Fin 5) : Fin 76 := decE.symm (some (j, 1))

theorem adj_bridge (j : Fin 5) : X5.Adj v0 (wj j) := by
  show yb (decE (decE.symm none)) (decE (decE.symm (some (j, 1)))) = true
  simp [yb]

/-- The bridge `e_j = v₀ w_j`. -/
def bridge (j : Fin 5) : E5 := ⟨s(v0, wj j), (SimpleGraph.mem_edgeSet X5).mpr (adj_bridge j)⟩

/-- Membership in copy `j` on `Option (Fin 5 × Fin 15)`. -/
def inCopy (j : Fin 5) (x : Option (Fin 5 × Fin 15)) : Prop := ∃ ℓ, x = some (j, ℓ)

instance (j : Fin 5) (x : Option (Fin 5 × Fin 15)) : Decidable (inCopy j x) :=
  inferInstanceAs (Decidable (∃ ℓ, x = some (j, ℓ)))

/-- The vertex set of copy `j`. -/
def A (j : Fin 5) : Finset (Fin 76) := univ.filter fun v => inCopy j (decE v)

theorem card_A (j : Fin 5) : (A j).card = 15 := by
  have h : A j = univ.image fun ℓ : Fin 15 => decE.symm (some (j, ℓ)) := by
    ext v
    simp only [A, mem_filter, mem_univ, true_and, mem_image]
    unfold inCopy
    constructor
    · rintro ⟨ℓ, hℓ⟩
      exact ⟨ℓ, by rw [← hℓ, Equiv.symm_apply_apply]⟩
    · rintro ⟨ℓ, hℓ⟩
      exact ⟨ℓ, by rw [← hℓ, Equiv.apply_symm_apply]⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), card_univ, Fintype.card_fin]

theorem inCopy_none (j : Fin 5) : ¬ inCopy j none := fun ⟨_, h⟩ => Option.some_ne_none _ h.symm

theorem inCopy_some (j j' : Fin 5) (ℓ : Fin 15) : inCopy j (some (j', ℓ)) ↔ j' = j :=
  ⟨fun ⟨_, h⟩ => (Prod.mk.inj (Option.some.inj h)).1, fun h => ⟨ℓ, by rw [h]⟩⟩

/-- An edge of `X_5` with exactly one end in copy `j` is the bridge of copy `j`. -/
theorem yb_cross (j : Fin 5) : ∀ x y, yb x y = true → ¬ (inCopy j x ↔ inCopy j y) →
    (x = none ∧ y = some (j, 1)) ∨ (x = some (j, 1) ∧ y = none) := by
  rintro (_ | ⟨j1, l1⟩) (_ | ⟨j2, l2⟩) h hne
  · simp [yb] at h
  · have hl : l2 = 1 := by simpa [yb] using h
    have hj : j2 = j := by
      by_contra hj
      exact hne ⟨fun h' => absurd h' (inCopy_none j), fun h' => absurd ((inCopy_some j j2 l2).mp h') hj⟩
    subst hl hj
    exact Or.inl ⟨rfl, rfl⟩
  · have hl : l1 = 1 := by simpa [yb] using h
    have hj : j1 = j := by
      by_contra hj
      exact hne ⟨fun h' => absurd ((inCopy_some j j1 l1).mp h') hj, fun h' => absurd h' (inCopy_none j)⟩
    subst hl hj
    exact Or.inr ⟨rfl, rfl⟩
  · have h12 : j1 = j2 := by
      simp only [yb, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    exact absurd (by rw [inCopy_some, inCopy_some, h12]) hne

theorem count_mod (j : Fin 5) (e : E5) (hne : e ≠ bridge j) :
    ((A j).filter fun v => v ∈ e.1).card % 2 = 0 := by
  obtain ⟨e, he⟩ := e
  revert he hne
  refine Sym2.ind (fun x y he hne => ?_) e
  have hxy : X5.Adj x y := (SimpleGraph.mem_edgeSet X5).mp he
  have hxy' : x ≠ y := X5.ne_of_adj hxy
  have hset : ((A j).filter fun v => v ∈ s(x, y)) = ({x, y} : Finset (Fin 76)).filter fun v => v ∈ A j := by
    ext v
    simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl⟩
      · exact ⟨Or.inl rfl, hv⟩
      · exact ⟨Or.inr rfl, hv⟩
    · rintro ⟨rfl | rfl, hv⟩
      · exact ⟨hv, Or.inl rfl⟩
      · exact ⟨hv, Or.inr rfl⟩
  have hcross : (x ∈ A j ↔ y ∈ A j) := by
    by_contra hiff
    have hiff' : ¬ (inCopy j (decE x) ↔ inCopy j (decE y)) := by
      simpa only [A, mem_filter, mem_univ, true_and] using hiff
    have hc := yb_cross j (decE x) (decE y) hxy hiff'
    apply hne
    apply Subtype.ext
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ex : x = v0 := by rw [v0, ← h1, Equiv.symm_apply_apply]
      have ey : y = wj j := by rw [wj, ← h2, Equiv.symm_apply_apply]
      show s(x, y) = s(v0, wj j)
      rw [ex, ey]
    · have ex : x = wj j := by rw [wj, ← h1, Equiv.symm_apply_apply]
      have ey : y = v0 := by rw [v0, ← h2, Equiv.symm_apply_apply]
      show s(x, y) = s(v0, wj j)
      rw [ex, ey, Sym2.eq_swap]
  show ((A j).filter fun v => v ∈ s(x, y)).card % 2 = 0
  rw [hset, Finset.filter_insert, Finset.filter_singleton]
  by_cases hx : x ∈ A j
  · have hy := hcross.mp hx
    simp only [hx, hy, ↓reduceIte, Finset.card_pair hxy']
  · have hy : y ∉ A j := fun h => hx (hcross.mpr h)
    simp only [hx, hy, ↓reduceIte, Finset.card_empty]

/-- `Λ(X_5)` has no balanced `3`-profile on its vertex stars. -/
theorem X5_no_profile : ¬ ∃ (π : E5 → Fin 3) (m : Fin 3 → ℕ), (∀ c, m c ≤ 5 / 2) ∧
    ∀ a c, ((X5star a).filter fun v => π v = c).card = m c := by
  rintro ⟨π, m, hm, hprof⟩
  have hsum : m 0 + m 1 + m 2 = 5 := by
    have h := card_eq_sum_card_fiberwise (s := X5star 0) (f := π) (t := univ) (fun _ _ => mem_univ _)
    rw [Fin.sum_univ_three, (X5_decomp.1 0).1, hprof, hprof, hprof] at h
    omega
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, m c₀ = 1 := by
    by_contra hno
    push Not at hno
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    have n0 := hno 0
    have n1 := hno 1
    have n2 := hno 2
    omega
  have hH : ∀ v, ((X5star v).filter fun e => π e = c₀).card = 1 := fun v => (hprof v c₀).trans hc₀
  have hbr : ∀ j, π (bridge j) = c₀ := by
    intro j
    by_contra hbj
    have hI : ∑ v ∈ A j, ((X5star v).filter fun e => π e = c₀).card = 15 := by
      rw [Finset.sum_congr rfl fun v _ => hH v, Finset.sum_const, card_A, smul_eq_mul, mul_one]
    have hI2 : ∑ v ∈ A j, ((X5star v).filter fun e => π e = c₀).card =
        ∑ e ∈ (univ.filter fun e : E5 => π e = c₀), ((A j).filter fun v => v ∈ e.1).card := by
      have e1 : ∀ v, ((X5star v).filter fun e => π e = c₀).card =
          ∑ e ∈ (univ.filter fun e : E5 => π e = c₀), (if v ∈ e.1 then 1 else 0) := by
        intro v
        rw [← Finset.card_filter]
        congr 1
        ext e
        simp only [X5star, mem_filter, mem_univ, true_and]
        tauto
      simp only [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.card_filter]
    have hmod : (∑ e ∈ (univ.filter fun e : E5 => π e = c₀), ((A j).filter fun v => v ∈ e.1).card) % 2 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_eq_zero fun e he => count_mod j e (fun h => hbj (h ▸ (mem_filter.mp he).2)),
        Nat.zero_mod]
    omega
  have h2 : 2 ≤ ((X5star v0).filter fun e => π e = c₀).card := by
    have hsub : ({bridge 0, bridge 1} : Finset E5) ⊆ (X5star v0).filter fun e => π e = c₀ := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Sym2.mem_mk_left _ _⟩, hbr 0⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Sym2.mem_mk_left _ _⟩, hbr 1⟩
    have hne : bridge 0 ≠ bridge 1 := by
      intro h
      have h' := congrArg Subtype.val h
      simp only [bridge, Sym2.eq_iff] at h'
      have hw : wj 0 ≠ wj 1 := by simp [wj]
      have hv : v0 ≠ wj 1 := (adj_bridge 1).ne
      rcases h' with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hw h2
      · exact hv h1
    exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
  have := hH v0
  omega

end X5c

open X5c

/-- **Proposition 4.5(1)**: `L(Λ(X_5)) < (25/4)·76 = 475`. -/
theorem X5_tripodL_lt : tripodL (lineGraphOf X5) < 475 := by
  have hS := (thm_sntks_L E5 (lineGraphOf X5) 5 76 X5star (by norm_num) (by norm_num) X5_decomp
    X5_line_noIsolated).2
  obtain ⟨-, h1, h2, h3, h4, -, h6⟩ := lem_hierarchy_core E5 (lineGraphOf X5)
  have h7 := (h6 5 76 X5star (by norm_num) (by norm_num) X5_decomp).2
  have e475 : ((5 : ℕ) : ℝ) ^ 2 / 4 * ((76 : ℕ) : ℝ) = 475 := by norm_num
  have hle : tripodL (lineGraphOf X5) ≤ 475 := by linarith
  have hne : tripodL (lineGraphOf X5) ≠ 475 := by
    intro heq
    apply X5_no_profile
    apply hS.mp
    rw [heq, e475]
  exact lt_of_le_of_ne hle hne

end PtolCAT0
