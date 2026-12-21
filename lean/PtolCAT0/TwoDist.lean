import PtolCAT0.KJnK
import PtolCAT0.Sqrt2Ptol
import PtolCAT0.Hierarchy
/-!
# The two-distance metric of a clique-decomposed graph

For a graph `G` let `d = d₂` on edges and `d = d₁ = d₂/√2` on distinct non-adjacent pairs, with `d₂ = s/(2(s − 1))`
(`gdist`). Since `d₁ ≤ d₂ ≤ 2d₁` it is a pseudometric, and since its positive values have ratio at most `√2` it is
Ptolemaic (Theorem 2.2(1)). If the clique family `𝒞` satisfies the hypotheses `KJnKAbs.CliqueData` with clique size
`s ≥ 6` (and cover number `≤ 5` when `s = 6`), the abstract KKT bound gives `Cq(d) ≤ 1` (`cap_le_one`): at a
maximizer `λ`, first-order optimality makes `∑_{w ∼ T} λ_w − (1 + √2) λ_T` constant `= M` on the support, with
`λᵀ D λ = d₁ + (√2 − 1) d₁ M`, and `M ≤ 1 − (2 + √2)/s`. If moreover the edges decompose into `t` cliques of size `s`,
`∑_E d = t C(s,2) d₂ = (s²/4) t` and therefore `κ_P(G) = κ_m(G) = (s²/4) t` (`kappa_eq`).
-/

namespace PtolCAT0

open Finset

namespace TwoDist

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two-distance function: `b` on edges, `a` on distinct non-adjacent pairs. -/
noncomputable def gdist (a b : ℝ) (u v : V) : ℝ := if u = v then 0 else if G.Adj u v then b else a

variable {G}

theorem gdist_self (a b : ℝ) (u : V) : gdist G a b u u = 0 := by
  simp [gdist]

theorem gdist_adj (a b : ℝ) {u v : V} (h : G.Adj u v) : gdist G a b u v = b := by
  unfold gdist
  rw [ite_eq_right h.ne, ite_eq_left h]

theorem gdist_bounds {a b : ℝ} (hab : a ≤ b) {u v : V} (h : u ≠ v) :
    a ≤ gdist G a b u v ∧ gdist G a b u v ≤ b := by
  unfold gdist
  rw [ite_eq_right h]
  split_ifs
  · exact ⟨hab, le_rfl⟩
  · exact ⟨le_rfl, hab⟩

theorem gdist_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u v : V) : 0 ≤ gdist G a b u v := by
  by_cases h : u = v
  · rw [h, gdist_self (G := G)]
  · exact ha.trans (gdist_bounds (G := G) hab h).1

theorem gdist_pseudo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) : IsPseudometric (gdist G a b) := by
  refine ⟨gdist_self (G := G) a b, fun u v => ?_, fun u v w => ?_⟩
  · unfold gdist
    by_cases h : u = v
    · subst h
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      by_cases hadj : G.Adj u v
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
      · rw [ite_eq_right hadj, ite_eq_right (show ¬ G.Adj v u from fun h' => hadj h'.symm)]
  · by_cases huw : u = w
    · rw [huw, gdist_self (G := G)]
      exact add_nonneg (gdist_nonneg ha hab _ _) (gdist_nonneg ha hab _ _)
    by_cases huv : u = v
    · rw [huv, gdist_self (G := G)]
      linarith
    by_cases hvw : v = w
    · rw [hvw, gdist_self (G := G)]
      linarith
    have h1 := (gdist_bounds (G := G) hab huw).2
    have h2 := (gdist_bounds (G := G) hab huv).1
    have h3 := (gdist_bounds (G := G) hab hvw).1
    linarith

/-- The positive values of `gdist` have ratio at most `√2` when `b = √2 a`. -/
theorem gdist_aspect {a b : ℝ} (ha : 0 < a) (hb : a * Real.sqrt 2 = b) :
    ∀ u v u' v' : V, 0 < gdist G a b u' v' → gdist G a b u v ≤ Real.sqrt 2 * gdist G a b u' v' := by
  have hr1 : 1 ≤ Real.sqrt 2 := by
    obtain ⟨h, -⟩ := KJnKAbs.sqrt_two_bounds
    linarith
  have hab : a ≤ b := by
    rw [← hb]
    nlinarith
  intro u v u' v' hpos
  have hu'v' : u' ≠ v' := fun h => by
    rw [h, gdist_self (G := G)] at hpos
    exact lt_irrefl 0 hpos
  have h1 := (gdist_bounds (G := G) hab hu'v').1
  have h2 : gdist G a b u v ≤ b := by
    by_cases huv : u = v
    · rw [huv, gdist_self (G := G)]
      linarith
    · exact (gdist_bounds (G := G) hab huv).2
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ Real.sqrt 2)
  linarith

variable [Fintype V]

/-- `∑_w λ_w d(v, w) = a (1 − λ_v) + (b − a) ∑_{w ∼ v} λ_w`. -/
theorem row_sum {a b : ℝ} {l : V → ℝ} (hl1 : ∑ w, l w = 1) (v : V) :
    ∑ w, l w * gdist G a b v w = a * (1 - l v) + (b - a) * KJnKAbs.nsum G.Adj l v := by
  unfold KJnKAbs.nsum
  have e : ∀ w, l w * gdist G a b v w =
      a * (l w - if w = v then l w else 0) + (b - a) * (if G.Adj v w then l w else 0) := by
    intro w
    unfold gdist
    by_cases hvw : v = w
    · subst hvw
      simp
    · rw [ite_eq_right hvw, ite_eq_right (Ne.symm hvw)]
      by_cases hadj : G.Adj v w
      · rw [ite_eq_left hadj, ite_eq_left hadj]
        ring
      · rw [ite_eq_right hadj, ite_eq_right hadj]
        ring
  rw [sum_congr rfl fun w _ => e w, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_ite_eq',
    ite_eq_left (mem_univ v), hl1]

/-- `d₂ = s/(2(s − 1))`. -/
noncomputable def bS (s : ℕ) : ℝ := (s : ℝ) / (2 * ((s : ℝ) - 1))

/-- `d₁ = d₂/√2`. -/
noncomputable def aS (s : ℕ) : ℝ := bS s / Real.sqrt 2

theorem param_facts {s : ℕ} (hs : 6 ≤ s) :
    (6 : ℝ) ≤ s ∧ 0 < aS s ∧ aS s * Real.sqrt 2 = bS s ∧ bS s * (2 * ((s : ℝ) - 1)) = s := by
  have hs' : (6 : ℝ) ≤ s := by exact_mod_cast hs
  have hr0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < 2 * ((s : ℝ) - 1) := by linarith
  have hb0 : 0 < bS s := div_pos (by linarith) hden
  exact ⟨hs', div_pos hb0 hr0, div_mul_cancel₀ _ hr0.ne', div_mul_cancel₀ _ hden.ne'⟩

theorem dist_facts {s : ℕ} (hs : 6 ≤ s) : 0 ≤ aS s ∧ aS s ≤ bS s ∧ bS s ≤ 2 * aS s := by
  obtain ⟨-, ha0, hbr, -⟩ := param_facts hs
  obtain ⟨-, -, hr1, hrb⟩ := KJnK.sqrt_facts
  refine ⟨ha0.le, ?_, ?_⟩
  · rw [← hbr]
    nlinarith
  · rw [← hbr]
    nlinarith

/-- **`Cq(d) ≤ 1`** from the abstract KKT bound. -/
theorem cap_le_one [Nonempty V] {𝒞 : Finset (Finset V)} {k s : ℕ} (h : KJnKAbs.CliqueData G.Adj 𝒞 k s)
    (hs : 6 ≤ s) (hk : s = 6 → k ≤ 5) : capacity (gdist G (aS s) (bS s)) ≤ 1 := by
  obtain ⟨hs6, ha0, hbr, hb⟩ := param_facts hs
  obtain ⟨-, hr2, -, -⟩ := KJnK.sqrt_facts
  obtain ⟨-, hab, hb2a⟩ := dist_facts hs
  have hd := gdist_pseudo (G := G) ha0.le hab hb2a
  obtain ⟨l, hl, hcap⟩ := Cap.exists_capacity_eq (gdist G (aS s) (bS s))
  have hmax : ∀ l' ∈ simplex V, Cap.qf (gdist G (aS s) (bS s)) l' ≤ Cap.qf (gdist G (aS s) (bS s)) l :=
    fun l' hl' => by
      have := Cap.two_qf_le_capacity (gdist G (aS s) (bS s)) hl'
      linarith
  have hl' := Cap.mem_simplex.mp hl
  obtain ⟨Q, hQ⟩ : ∃ Q, Cap.qf (gdist G (aS s) (bS s)) l = Q := ⟨_, rfl⟩
  have hc0 : 0 < (Real.sqrt 2 - 1) * aS s := by
    have : 1 < Real.sqrt 2 := by
      obtain ⟨h, -⟩ := KJnKAbs.sqrt_two_bounds
      linarith
    exact mul_pos (by linarith) ha0
  obtain ⟨M, hM⟩ : ∃ M, M = (Q - aS s) / ((Real.sqrt 2 - 1) * aS s) := ⟨_, rfl⟩
  have hK : ∀ T, 0 < l T → KJnKAbs.nsum G.Adj l T - (1 + Real.sqrt 2) * l T = M := by
    intro T hT
    have h1 := KJnK.kkt_eq hd hl hmax T hT
    rw [row_sum hl'.2, hQ, ← hbr] at h1
    rw [hM, eq_div_iff hc0.ne']
    have h3 : Real.sqrt 2 * Real.sqrt 2 * (aS s * l T) = 2 * (aS s * l T) := by rw [hr2]
    linarith
  have hMb := KJnKAbs.kkt_bound h hs hk hl'.1 hl'.2 hK
  have hsR0 : (0 : ℝ) < s := by linarith
  have e1 : (s : ℝ) * ((2 + Real.sqrt 2) / s) = 2 + Real.sqrt 2 := mul_div_cancel₀ _ hsR0.ne'
  have hsM : (s : ℝ) * M ≤ s - 2 - Real.sqrt 2 := by
    have := mul_le_mul_of_nonneg_left hMb hsR0.le
    linarith
  have hMc : M * ((Real.sqrt 2 - 1) * aS s) = Q - aS s := by
    rw [hM]
    exact div_mul_cancel₀ _ hc0.ne'
  have h1 := mul_le_mul_of_nonneg_left hsM hc0.le
  have h2 : Real.sqrt 2 * Real.sqrt 2 * aS s = 2 * aS s := by rw [hr2]
  have h3 : aS s * Real.sqrt 2 * (s : ℝ) = bS s * s := by rw [hbr]
  have h4 : (s : ℝ) * (M * ((Real.sqrt 2 - 1) * aS s)) = s * (Q - aS s) := by rw [hMc]
  have h6 : (s : ℝ) * (2 * Q) ≤ s * 1 := by linarith
  rw [hcap, hQ]
  exact le_of_mul_le_mul_left h6 hsR0

/-- **The edge sum** `∑_E d = (s²/4) t` for a decomposition into `t` cliques of size `s ≥ 6`. -/
theorem edgeSum_eq {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) (hs : 6 ≤ s) :
    edgeSum G (gdist G (aS s) (bS s)) = (s : ℝ) ^ 2 / 4 * t := by
  obtain ⟨-, -, -, hb⟩ := param_facts hs
  have e1 : ∀ u v, (if G.Adj u v then gdist G (aS s) (bS s) u v else 0) = (if G.Adj u v then bS s else 0) := by
    intro u v
    by_cases h : G.Adj u v
    · rw [ite_eq_left h, ite_eq_left h, gdist_adj _ _ h]
    · rw [ite_eq_right h, ite_eq_right h]
  have hcs := SDP.clique_sum G hK fun _ _ => bS s
  have e2 : ∀ a, ∑ u, ∑ v, (if u ∈ K a ∧ v ∈ K a ∧ u ≠ v then bS s else 0) =
      bS s * ((s : ℝ) * ((s : ℝ) - 1)) := by
    intro a
    rw [KJnK.clique_pairs, (hK.1 a).1]
  unfold edgeSum
  simp only [e1]
  rw [hcs, sum_congr rfl fun a _ => e2 a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e3 : bS s * ((s : ℝ) - 1) = (s : ℝ) / 2 := by linarith
  rw [show bS s * ((s : ℝ) * ((s : ℝ) - 1)) = (s : ℝ) * (bS s * ((s : ℝ) - 1)) by ring, e3]
  ring

/-- **`κ_P(G) = κ_m(G) = (s²/4) t`** for a clique-decomposed graph whose cliques satisfy the KKT hypotheses. -/
theorem kappa_eq {𝒞 : Finset (Finset V)} {k s t : ℕ} {K : Fin t → Finset V} (h : KJnKAbs.CliqueData G.Adj 𝒞 k s)
    (hs : 6 ≤ s) (hk : s = 6 → k ≤ 5) (hK : IsCliqueDecomp G s t K) (ht : 1 ≤ t) :
    kappaP G = (s : ℝ) ^ 2 / 4 * t ∧ kappaM G = (s : ℝ) ^ 2 / 4 * t := by
  obtain ⟨-, ha0, hbr, -⟩ := param_facts hs
  obtain ⟨-, hab, hb2a⟩ := dist_facts hs
  have hK0 := hK.1 ⟨0, ht⟩
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by rw [hK0.1]; omega : 1 < (K ⟨0, ht⟩).card)
  have : Nonempty V := ⟨u⟩
  have hadj := hK0.2 u hu v hv huv
  have hV : 2 ≤ Fintype.card V := by
    have := card_le_univ (K ⟨0, ht⟩)
    rw [hK0.1] at this
    omega
  have hd := gdist_pseudo (G := G) ha0.le hab hb2a
  have hP : IsPtolemaic (gdist G (aS s) (bS s)) := thm_sqrt2_ptol V _ hd (gdist_aspect ha0 hbr)
  have hb0 : 0 < bS s := by
    rw [← hbr]
    have := KJnK.sqrt_facts.1
    positivity
  have hne : gdist G (aS s) (bS s) ≠ 0 := by
    intro h0
    have h1 : gdist G (aS s) (bS s) u v = 0 := by simpa using congrFun (congrFun h0 u) v
    rw [gdist_adj _ _ hadj] at h1
    linarith
  have hlow : edgeSum G (gdist G (aS s) (bS s)) / capacity (gdist G (aS s) (bS s)) ≤ kappaP G :=
    Cap.le_kappaOf (M := IsPtolemaic) G hV hd hP hne
  have hcap1 := cap_le_one h hs hk
  have hcap0 := Cap.capacity_pos hd hne
  rw [edgeSum_eq hK hs] at hlow
  have hX : 0 ≤ (s : ℝ) ^ 2 / 4 * t := by positivity
  have hlow' : (s : ℝ) ^ 2 / 4 * t ≤ kappaP G := by
    refine le_trans ?_ hlow
    rw [le_div_iff₀ hcap0]
    exact mul_le_of_le_one_right hX hcap1
  have hH := lem_hierarchy_core V G
  have hup := (hH.2.2.2.2.2.2 s t K (by omega) ht hK).2
  have hPM := hH.2.2.2.2.1
  exact ⟨by linarith, by linarith⟩

end TwoDist

end PtolCAT0
