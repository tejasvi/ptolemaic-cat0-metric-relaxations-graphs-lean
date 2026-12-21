import PtolCAT0.Apx2C

/-!
# Theorem 5.5(2): the unsatisfiable case and the reduction

* `block_forces`: if a colouring `π` splits every clique of the block of clause `C_r` as `(2,2)`, then `C_r` is
  satisfied by `σ(x_i) = π(v_{x_i}) ⊕ π(v_z)`: the equality gadget gives `π(z_r) = π(v_z)`, the literal gadgets give
  `π(w_{r,j}) = π(v_{x_i})` (positive) or `¬π(v_{x_i})` (negative), `A_0^{(r)}` gives `π(ȳ_r) = ¬π(y_r)`, and the two
  clause cliques then force a true literal (`bits_no`).
* `beta4_ge`: so every unsatisfied clause has a non-split clique in its block, and `β_4(G) ≥ m/9` if every truth
  assignment leaves at least `m/9` clauses unsatisfied.
* `no_case`: Theorem 5.5(1) for the `m` pairwise clique-disjoint copies `A_0^{(r)}` gives
  `4t − κ_P(G) ≥ min(β_4/25, m/14400) = m/14400 ≥ t/734400`, and `κ ≤ κ_P` (Lemma 1.1).
* `thm_apx_2_of`: **Theorem 5.5(2)**, the reduction, from Theorems 5.5(1) and 4.3.
-/

namespace PtolCAT0

open Finset

namespace Apx2

variable {N m : ℕ} {Φ : Fin m → Fin 3 → Fin N × Bool}

/-- The clause of a clique of `G(Φ)`. -/
def clIdx : SatC Φ → Fin m
  | Sum.inl (r, _) => r
  | Sum.inr (Sigma.mk (r, _) _) => r

theorem zVert_anchor (r : Fin m) : zVert Φ r (Sum.inl (0, 0)) = Sum.inl (Sum.inr ()) := by
  unfold zVert
  split_ifs with h
  · exact absurd rfl h.1
  · rfl

theorem litVert_anchor (r : Fin m) (j : Fin 3) : litVert Φ r j (Sum.inl (0, 0)) = Sum.inl (Sum.inl (Φ r j).1) := by
  unfold litVert
  split_ifs with h
  · exact absurd rfl h.1
  · rfl

theorem filter_image_card (f : GadgetV → SatV Φ) (D : GadgetV → Prop)
    (hf : ∀ x x', D x → D x' → f x = f x' → x = x') (q : (ZMod 3 × ZMod 3) ⊕ Unit)
    (hD : ∀ x ∈ gadgetClique q, D x) (col : SatV Φ → Bool) :
    (((gadgetClique q).image f).filter fun v => col v = true).card =
      ((gadgetClique q).filter fun x => col (f x) = true).card := by
  rw [filter_image, card_image_of_injOn (fun x hx x' hx' e =>
    hf x x' (hD x (mem_filter.mp hx).1) (hD x' (mem_filter.mp hx').1) e)]

theorem xor_lit : ∀ a s z : Bool, xor (xor a (!s)) z = true → xor a z = s := by
  decide

/-- **A block whose cliques are all split forces its clause.** -/
theorem block_forces (p : SatV Φ → Bool) (r : Fin m)
    (h : ∀ c : SatC Φ, clIdx c = r → ((satClique Φ c).filter fun v => p v = true).card = 2) :
    ∃ j, xor (p (Sum.inl (Sum.inl (Φ r j).1))) (p (Sum.inl (Sum.inr ()))) = (Φ r j).2 := by
  -- the equality gadget
  have hkz : ∀ pq, ((gadgetClique (Sum.inl pq)).filter fun x => p (zVert Φ r x) = true).card = 2 := fun pq => by
    rw [← filter_image_card (zVert Φ r) (fun x => x.isLeft = true) (fun x x' hx hx' e => zVert_inj hx hx' e)
      (Sum.inl pq) (gc_isLeft pq)]
    exact h (Sum.inl (r, Sum.inl pq)) rfl
  have hz01 : p (zVert Φ r (Sum.inl (0, 1))) = p (zVert Φ r (Sum.inl (0, 0))) :=
    k_force (fun x => p (zVert Φ r x)) hkz
  have hz : p (zVert Φ r (Sum.inl (0, 1))) = p (Sum.inl (Sum.inr ())) := by
    rw [hz01, zVert_anchor]
  -- the gadget `A_0^{(r)}`
  have hky : ∀ q, ((gadgetClique q).filter fun x => p (yVert Φ r x) = true).card = 2 := fun q => by
    rw [← filter_image_card (yVert Φ r) (fun _ => True) (fun x x' _ _ e => yVert_injective r e) q
      (fun _ _ => trivial)]
    exact h (Sum.inl (r, Sum.inr (Sum.inl q))) rfl
  have hy : p (yVert Φ r (Sum.inr 0)) = !p (yVert Φ r (Sum.inl (0, 0))) := a_force (fun x => p (yVert Φ r x)) hky
  -- the literal gadgets
  have hw : ∀ j, p (litVert Φ r j (litW (Φ r j).2)) = xor (p (Sum.inl (Sum.inl (Φ r j).1))) (!(Φ r j).2) := by
    intro j
    have hc : ∀ c : LitC (Φ r j).2, ((gadgetClique c.1).filter fun x => p (litVert Φ r j x) = true).card = 2 :=
      fun c => by
        rw [← filter_image_card (litVert Φ r j) (fun x => (Φ r j).2 = true → x.isLeft = true)
          (fun x x' hx hx' e => litVert_inj hx hx' e) c.1 (lit_dom c)]
        exact h (Sum.inr (Sigma.mk (r, j) c)) rfl
    rcases Bool.eq_false_or_eq_true (Φ r j).2 with hs | hs
    · have hn : p (litVert Φ r j (Sum.inl (0, 1))) = p (litVert Φ r j (Sum.inl (0, 0))) :=
        k_force (fun x => p (litVert Φ r j x)) fun pq => hc ⟨Sum.inl pq, fun _ => rfl⟩
      rw [hs]
      show p (litVert Φ r j (Sum.inl (0, 1))) = xor (p (Sum.inl (Sum.inl (Φ r j).1))) false
      rw [hn, litVert_anchor, Bool.xor_false]
    · have hn : p (litVert Φ r j (Sum.inr 0)) = !p (litVert Φ r j (Sum.inl (0, 0))) :=
        a_force (fun x => p (litVert Φ r j x)) fun q => hc ⟨q, fun h' => absurd (h'.symm.trans hs) (by decide)⟩
      rw [hs]
      show p (litVert Φ r j (Sum.inr 0)) = xor (p (Sum.inl (Sum.inl (Φ r j).1))) true
      rw [hn, litVert_anchor, Bool.xor_true]
  -- the clause cliques
  have hq1 := h (Sum.inl (r, Sum.inr (Sum.inr 0))) rfl
  rw [clique_Q1, card_filter_four _ (ne_of_loc (by simp [loc_w])) (ne_of_loc (by simp [loc_w, loc_a]))
    (ne_of_loc (by simp [loc_w, loc_yVert])) (ne_of_loc (by simp [loc_w, loc_a]))
    (ne_of_loc (by simp [loc_w, loc_yVert])) (ne_of_loc (by simp [loc_a, loc_yVert])), hy] at hq1
  have hq2 := h (Sum.inl (r, Sum.inr (Sum.inr 1))) rfl
  rw [clique_Q2, card_filter_four _ (ne_of_loc (by simp [loc_w, loc_yVert]))
    (ne_of_loc (by simp [loc_b, loc_yVert])) (ne_of_loc (by simp [loc_z, loc_yVert]))
    (ne_of_loc (by simp [loc_w, loc_b])) (ne_of_loc (by simp [loc_w, loc_z]))
    (ne_of_loc (by simp [loc_b, loc_z])), hz] at hq2
  have hb := bits_no _ _ _ _ _ _ _ hq1 hq2
  rw [hw 0, hw 1, hw 2] at hb
  simp only [Bool.or_eq_true] at hb
  rcases hb with (hb | hb) | hb
  · exact ⟨0, xor_lit _ _ _ hb⟩
  · exact ⟨1, xor_lit _ _ _ hb⟩
  · exact ⟨2, xor_lit _ _ _ hb⟩

/-- **`β_4(G(Φ)) ≥ m/9`** if every truth assignment leaves at least `m/9` clauses unsatisfied. -/
theorem beta4_ge (hfar : ∀ σ : Fin N → Bool,
      (m : ℝ) / 9 ≤ ((univ.filter fun r => ∀ j, σ (Φ r j).1 ≠ (Φ r j).2).card : ℝ)) :
    (m : ℝ) / 9 ≤ beta4 (satK Φ) := by
  obtain ⟨p, hp⟩ := Nat.sInf_mem (Set.range_nonempty fun p : SatV Φ → Bool =>
    (univ.filter fun a => ((satK Φ a).filter fun v => p v = true).card ≠ 2).card)
  unfold beta4
  rw [← hp]
  set σ : Fin N → Bool := fun i => xor (p (Sum.inl (Sum.inl i))) (p (Sum.inl (Sum.inr ()))) with hσ
  have hsub : (univ.filter fun r => ∀ j, σ (Φ r j).1 ≠ (Φ r j).2) ⊆
      (univ.filter fun a => ((satK Φ a).filter fun v => p v = true).card ≠ 2).image
        fun a => clIdx ((Fintype.equivFin (SatC Φ)).symm a) := by
    intro r hr
    have hr' := (mem_filter.mp hr).2
    have hex : ∃ c : SatC Φ, clIdx c = r ∧ ((satClique Φ c).filter fun v => p v = true).card ≠ 2 := by
      by_contra hcon
      obtain ⟨j, hj⟩ := block_forces p r fun c hc => by
        by_contra hne
        exact hcon ⟨c, hc, hne⟩
      exact hr' j hj
    obtain ⟨c, hc, hne⟩ := hex
    refine mem_image.mpr ⟨Fintype.equivFin (SatC Φ) c, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · show ((satClique Φ ((Fintype.equivFin (SatC Φ)).symm (Fintype.equivFin (SatC Φ) c))).filter
        fun v => p v = true).card ≠ 2
      rw [Equiv.symm_apply_apply]
      exact hne
    · rw [Equiv.symm_apply_apply, hc]
  have h1 := (card_le_card hsub).trans card_image_le
  have h2 := hfar σ
  have h3 : (((univ.filter fun r => ∀ j, σ (Φ r j).1 ≠ (Φ r j).2).card : ℕ) : ℝ) ≤
      ((univ.filter fun a => ((satK Φ a).filter fun v => p v = true).card ≠ 2).card : ℝ) := by
    exact_mod_cast h1
  exact h2.trans h3

/-- **The unsatisfiable case**: `κ(G) ≤ κ_P(G) ≤ (4 − 1/734400) t < (4 − 10⁻⁶) t`. -/
theorem no_case (h1 : stmt_thm_apx_1) (hm : 1 ≤ m)
    (hfar : ∀ σ : Fin N → Bool,
      (m : ℝ) / 9 ≤ ((univ.filter fun r => ∀ j, σ (Φ r j).1 ≠ (Φ r j).2).card : ℝ)) :
    kappaCAT (satGraph Φ) ≤ kappaP (satGraph Φ) ∧ kappaP (satGraph Φ) ≤ (4 - 1 / 734400) * satT Φ ∧
      (4 - 1 / 734400 : ℝ) * satT Φ < (4 - 1 / 10 ^ 6) * satT Φ := by
  obtain ⟨hlo, hhi⟩ := satT_bounds Φ
  have ht : 1 ≤ satT Φ := by omega
  have hA := h1 (SatV Φ) (satGraph Φ) (satT Φ) (satK Φ) m (fun r => yVert Φ r)
    (fun r q => Fintype.equivFin (SatC Φ) (Sum.inl (r, Sum.inr (Sum.inl q)))) ht (satK_decomp Φ) hm
    (fun r => yVert_injective r) (fun r q => by
      show satClique Φ ((Fintype.equivFin (SatC Φ)).symm (Fintype.equivFin (SatC Φ)
        (Sum.inl (r, Sum.inr (Sum.inl q))))) = _
      rw [Equiv.symm_apply_apply]
      rfl)
    (fun r r' q q' hne e => hne (by
      have e1 := Prod.mk.inj (Sum.inl.inj ((Fintype.equivFin (SatC Φ)).injective e))
      have e2 : (Sum.inr (Sum.inl q) : ClauseC) = Sum.inr (Sum.inl q') := e1.2
      rw [e1.1, Sum.inl.inj (Sum.inr.inj e2)]))
  have hb := beta4_ge hfar
  have hmin : min ((beta4 (satK Φ) : ℝ) / 25) ((m : ℝ) / 14400) = (m : ℝ) / 14400 :=
    min_eq_right (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  rw [hmin] at hA
  have hhi' : (satT Φ : ℝ) ≤ 51 * m := by exact_mod_cast hhi
  have htpos : (0 : ℝ) < satT Φ := by exact_mod_cast ht
  obtain ⟨-, -, d3, -⟩ := lem_hierarchy_cat (SatV Φ) (satGraph Φ)
  refine ⟨d3, by linarith, ?_⟩
  have hc : (4 - 1 / 734400 : ℝ) < 4 - 1 / 10 ^ 6 := by norm_num
  exact mul_lt_mul_of_pos_right hc htpos

end Apx2

open Apx2

/-- **Theorem 5.5(2)**, the gap-preserving reduction from E3-SAT, from Theorem 5.5(1) and Theorem 4.3. -/
theorem thm_apx_2_of (h1 : stmt_thm_apx_1) (hs4 : stmt_thm_s4_conv_P) : stmt_thm_apx_2 := by
  intro N m Φ hm _hinj
  exact ⟨satK_decomp Φ, (satT_bounds Φ).1, (satT_bounds Φ).2, fun ⟨σ, hσ⟩ => yes_case hs4 hm σ hσ,
    fun hfar => no_case h1 hm hfar⟩

end PtolCAT0
