import PtolCAT0.Apx2B
import PtolCAT0.Hierarchy
import PtolCAT0.HierCat

/-!
# Theorem 5.5(2): the number of cliques and the satisfiable case

* `satT_bounds`: each clause block has `9 + 10 + 2 = 21` cliques outside its literal gadgets and `9` or `10` cliques
  in each literal gadget, so `48m ≤ t ≤ 51m`.
* `split_image`: a gadget clique coloured, through its vertex map, by the row colouring `kcol c` is split `(2,2)`.
* `yes_bip`: a satisfying assignment `σ` gives a `(2,2)`-bipartition of `G(Φ)` (`yesCol`): `v_{x_i}` gets `σ(x_i)`,
  `v_z` gets `false`, every gadget gets the row colouring of its vertex `(0,0)`, so that `w_{r,j}` gets the truth
  value `ℓ_j` of `ℓ_{r,j}` and `z_r` gets `false`; then `y_r = ℓ_0 ∨ ℓ_1`, `a_r = ¬(ℓ_0 ∧ ℓ_1)` and
  `b_r = ¬(ℓ_2 ∧ (ℓ_0 ∨ ℓ_1))` split both clause cliques (`bits_yes`).
* `yes_case`: hence `MAXCUT(G) = L(G) = κ(G) = κ_P(G) = 4t` (Theorem 4.3 and Lemma 1.1).
-/

namespace PtolCAT0

open Finset

namespace Apx2

variable {N m : ℕ} {Φ : Fin m → Fin 3 → Fin N × Bool}

/-! ### The number of cliques -/

theorem card_ClauseC : Fintype.card ClauseC = 21 := by
  decide

theorem card_LitC (s : Bool) : 9 ≤ Fintype.card (LitC s) ∧ Fintype.card (LitC s) ≤ 10 := by
  cases s <;> decide

theorem satT_eq (Φ : Fin m → Fin 3 → Fin N × Bool) :
    satT Φ = 21 * m + ∑ p : Fin m × Fin 3, Fintype.card (LitC (Φ p.1 p.2).2) := by
  unfold satT
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_ClauseC,
    show Fintype.card (LitCs Φ) = Fintype.card (Σ p : Fin m × Fin 3, LitC (Φ p.1 p.2).2) from rfl,
    Fintype.card_sigma]
  ring

/-- **`48m ≤ t ≤ 51m`.** -/
theorem satT_bounds (Φ : Fin m → Fin 3 → Fin N × Bool) : 48 * m ≤ satT Φ ∧ satT Φ ≤ 51 * m := by
  rw [satT_eq]
  have h1 : ∑ _p : Fin m × Fin 3, 9 ≤ ∑ p : Fin m × Fin 3, Fintype.card (LitC (Φ p.1 p.2).2) :=
    Finset.sum_le_sum fun p _ => (card_LitC _).1
  have h2 : ∑ p : Fin m × Fin 3, Fintype.card (LitC (Φ p.1 p.2).2) ≤ ∑ _p : Fin m × Fin 3, 10 :=
    Finset.sum_le_sum fun p _ => (card_LitC _).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h1 h2
  constructor <;> omega

/-! ### Splitting -/

theorem filter_false_of_true {α : Type*} {S : Finset α} {p : α → Bool} (h4 : S.card = 4)
    (h : (S.filter fun v => p v = true).card = 2) : (S.filter fun v => p v = false).card = 2 := by
  have e := card_filter_add_card_filter_not (s := S) (fun v => p v = true)
  simp only [Bool.not_eq_true] at e
  rw [h, h4] at e
  omega

theorem split_image (f : GadgetV → SatV Φ) (D : GadgetV → Prop) (hf : ∀ x x', D x → D x' → f x = f x' → x = x')
    (q : (ZMod 3 × ZMod 3) ⊕ Unit) (hD : ∀ x ∈ gadgetClique q, D x) (col : SatV Φ → Bool) (c : Bool)
    (hcol : ∀ x ∈ gadgetClique q, col (f x) = kcol c x) :
    (((gadgetClique q).image f).filter fun v => col v = true).card = 2 := by
  rw [filter_image, card_image_of_injOn (fun x hx x' hx' e =>
    hf x x' (hD x (mem_filter.mp hx).1) (hD x' (mem_filter.mp hx').1) e)]
  have e : (gadgetClique q).filter (fun a => col (f a) = true) = (gadgetClique q).filter (fun a => kcol c a = true) :=
    Finset.filter_congr fun x hx => by rw [hcol x hx]
  rw [e]
  exact kcol_split c q

/-! ### The satisfiable case -/

theorem fin3_cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by
  decide

/-- The truth value of the literal `ℓ_{r,j}` under `σ`. -/
def lv (Φ : Fin m → Fin 3 → Fin N × Bool) (σ : Fin N → Bool) (r : Fin m) (j : Fin 3) : Bool :=
  decide (σ (Φ r j).1 = (Φ r j).2)

/-- The colour of the private vertices of clause `r` outside its literal gadgets. -/
def cvCol (Φ : Fin m → Fin 3 → Fin N × Bool) (σ : Fin N → Bool) (r : Fin m) (v : ClauseV) : Bool :=
  (Sum.elim (fun v : LitV true => kcol false v.1)
    (Sum.elim (kcol (lv Φ σ r 0 || lv Φ σ r 1))
      ![!(lv Φ σ r 0 && lv Φ σ r 1), !(lv Φ σ r 2 && (lv Φ σ r 0 || lv Φ σ r 1))]) :
    LitV true ⊕ GadgetV ⊕ Fin 2 → Bool) v

/-- The colouring of `G(Φ)` given by a satisfying assignment `σ`. -/
def yesCol (Φ : Fin m → Fin 3 → Fin N × Bool) (σ : Fin N → Bool) : SatV Φ → Bool
  | Sum.inl (Sum.inl i) => σ i
  | Sum.inl (Sum.inr _) => false
  | Sum.inr (Sum.inl (r, v)) => cvCol Φ σ r v
  | Sum.inr (Sum.inr (Sigma.mk (r, j) v)) => kcol (σ (Φ r j).1) v.1

theorem yesCol_z (σ : Fin N → Bool) (r : Fin m) {x : GadgetV} (hx : x.isLeft = true) :
    yesCol Φ σ (zVert Φ r x) = kcol false x := by
  unfold zVert
  split_ifs with h
  · rfl
  · have e : x = Sum.inl (0, 0) := by
      by_contra hne
      exact h ⟨hne, fun _ => hx⟩
    rw [e]
    rfl

theorem yesCol_lit (σ : Fin N → Bool) (r : Fin m) (j : Fin 3) {x : GadgetV}
    (hx : (Φ r j).2 = true → x.isLeft = true) : yesCol Φ σ (litVert Φ r j x) = kcol (σ (Φ r j).1) x := by
  unfold litVert
  split_ifs with h
  · rfl
  · have e : x = Sum.inl (0, 0) := by
      by_contra hne
      exact h ⟨hne, hx⟩
    rw [e]
    rfl

theorem kcol_litW : ∀ c s : Bool, kcol c (litW s) = decide (c = s) := by
  decide

theorem yesCol_w (σ : Fin N → Bool) (r : Fin m) (j : Fin 3) :
    yesCol Φ σ (litVert Φ r j (litW (Φ r j).2)) = lv Φ σ r j := by
  rw [yesCol_lit σ r j (litW_ok _).2, kcol_litW]
  rfl

/-- **A satisfying assignment gives a `(2,2)`-bipartition.** -/
theorem yes_bip (σ : Fin N → Bool) (hσ : ∀ r, ∃ j, σ (Φ r j).1 = (Φ r j).2) :
    IsTwoTwoBipartition (satK Φ) (yesCol Φ σ) := by
  have key : ∀ c : SatC Φ, ((satClique Φ c).filter fun v => yesCol Φ σ v = true).card = 2 := by
    intro c
    rcases c with ⟨r, p | q | k⟩ | ⟨⟨r, j⟩, cc⟩
    · exact split_image (zVert Φ r) (fun x => x.isLeft = true) (fun x x' hx hx' e => zVert_inj hx hx' e)
        (Sum.inl p) (gc_isLeft p) (yesCol Φ σ) false (fun x hx => yesCol_z σ r (gc_isLeft p x hx))
    · exact split_image (yVert Φ r) (fun _ => True) (fun x x' _ _ e => yVert_injective r e) q
        (fun _ _ => trivial) (yesCol Φ σ) _ (fun x _ => rfl)
    · have hl : (lv Φ σ r 0 || lv Φ σ r 1 || lv Φ σ r 2) = true := by
        obtain ⟨j, hj⟩ := hσ r
        have hj' : lv Φ σ r j = true := decide_eq_true hj
        rcases fin3_cases j with rfl | rfl | rfl <;> simp [hj']
      obtain ⟨b1, b2⟩ := bits_yes _ _ _ hl
      rcases fin2_cases k with rfl | rfl
      · rw [clique_Q1, card_filter_four _ (ne_of_loc (by simp [loc_w])) (ne_of_loc (by simp [loc_w, loc_a]))
          (ne_of_loc (by simp [loc_w, loc_yVert])) (ne_of_loc (by simp [loc_w, loc_a]))
          (ne_of_loc (by simp [loc_w, loc_yVert])) (ne_of_loc (by simp [loc_a, loc_yVert])), yesCol_w, yesCol_w]
        exact b1
      · rw [clique_Q2, card_filter_four _ (ne_of_loc (by simp [loc_w, loc_yVert]))
          (ne_of_loc (by simp [loc_b, loc_yVert])) (ne_of_loc (by simp [loc_z, loc_yVert]))
          (ne_of_loc (by simp [loc_w, loc_b])) (ne_of_loc (by simp [loc_w, loc_z]))
          (ne_of_loc (by simp [loc_b, loc_z])),
          yesCol_w, yesCol_z σ r (x := Sum.inl (0, 1)) (by decide)]
        exact b2
    · exact split_image (litVert Φ r j) (fun x => (Φ r j).2 = true → x.isLeft = true)
        (fun x x' hx hx' e => litVert_inj hx hx' e) cc.1 (lit_dom cc) (yesCol Φ σ) _
        (fun x hx => yesCol_lit σ r j (lit_dom cc x hx))
  intro a
  have h := key ((Fintype.equivFin (SatC Φ)).symm a)
  exact ⟨h, filter_false_of_true (card_clique _) h⟩

/-- **The satisfiable case**: `MAXCUT(G) = L(G) = κ(G) = κ_P(G) = 4t`. -/
theorem yes_case (hs4 : stmt_thm_s4_conv_P) (hm : 1 ≤ m) (σ : Fin N → Bool)
    (hσ : ∀ r, ∃ j, σ (Φ r j).1 = (Φ r j).2) :
    maxcut (satGraph Φ) = 4 * satT Φ ∧ tripodL (satGraph Φ) = 4 * satT Φ ∧
      kappaCAT (satGraph Φ) = 4 * satT Φ ∧ kappaP (satGraph Φ) = 4 * satT Φ := by
  have ht : 1 ≤ satT Φ := by
    have := (satT_bounds Φ).1
    omega
  obtain ⟨h1, h2, h3⟩ := hs4 (SatV Φ) (satGraph Φ) (satT Φ) (satK Φ) ht (satK_decomp Φ)
  have hmc : maxcut (satGraph Φ) = 4 * satT Φ := h1.mp ⟨_, yes_bip σ hσ⟩
  have hL := h2.mp hmc
  have hP := h3.mp hL
  obtain ⟨c1, c2, -⟩ := lem_hierarchy_core (SatV Φ) (satGraph Φ)
  obtain ⟨d1, d2, d3, -⟩ := lem_hierarchy_cat (SatV Φ) (satGraph Φ)
  exact ⟨hmc, hL, le_antisymm (d3.trans hP.le) (by linarith), hP⟩

end Apx2

end PtolCAT0
