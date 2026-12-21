import PtolCAT0.Spec13

/-!
# Theorem 3.1: the remaining remarks

* `half_values`, `half_pseudo`: for `0 < ε ≤ 1/2`, `halfFamily ε` is a pseudometric, the identity attains
  `P_min = 2ε`, `P_max ≤ S_AB/2`, `S_AB = 4 + 4ε`, `S_AB − S_AA − S_BB = P_min/2`.
* `c3_of_sixpt`: inequality (2) of Theorem 3.1 implies the explicit `c₃ = Ω(S_AB)` bound.
* `pmin0_of_sixpt`: inequality (3) of Theorem 3.1 implies `P_min = 0` when `S_AA = S_BB = S_AB/2`.
* `endpoint_uv`, `endpoint_split`: the endpoints of the equality family (`B` is the clique, `A` independent).
-/

namespace PtolCAT0.SixPtR

/-! ### The family `halfFamily` -/

section Half

variable {ε : ℝ}

theorem hf_low (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ∀ x y z : Fin 3,
    2 * ε ≤ Dm (halfFamily ε) 0 x + Dm (halfFamily ε) 1 y + Dm (halfFamily ε) 2 z := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [Dm, halfFamily] <;> linarith

theorem hf_up (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ∀ x y z : Fin 3, x ≠ y → y ≠ z → x ≠ z →
    Dm (halfFamily ε) 0 x + Dm (halfFamily ε) 1 y + Dm (halfFamily ε) 2 z ≤ 2 + 2 * ε := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [Dm, halfFamily] <;> linarith

theorem hf_Pperm (p : Equiv.Perm (Fin 3)) : Pperm (halfFamily ε) p =
    Dm (halfFamily ε) 0 (p 0) + Dm (halfFamily ε) 1 (p 1) + Dm (halfFamily ε) 2 (p 2) := by
  simp only [Pperm, Fin.sum_univ_three]

theorem half_values (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    (∀ p, Pperm (halfFamily ε) 1 ≤ Pperm (halfFamily ε) p) ∧
    (∀ p, Pperm (halfFamily ε) p ≤ SAB (halfFamily ε) / 2) ∧
    Pperm (halfFamily ε) 1 = 2 * ε ∧ SAB (halfFamily ε) = 4 + 4 * ε ∧
    SAB (halfFamily ε) - SAA (halfFamily ε) - SBB (halfFamily ε) = Pperm (halfFamily ε) 1 / 2 := by
  have hP1 : Pperm (halfFamily ε) 1 = 2 * ε := by
    rw [hf_Pperm]
    simp [Dm, halfFamily]
    ring
  have hS : SAB (halfFamily ε) = 4 + 4 * ε := by
    simp [SAB, Fin.sum_univ_three, Dm, halfFamily]
    ring
  have hAA : SAA (halfFamily ε) = 2 + 2 * ε := by
    simp [SAA, halfFamily]
    ring
  have hBB : SBB (halfFamily ε) = 2 + ε := by
    simp [SBB, halfFamily]
    ring
  refine ⟨fun p => ?_, fun p => ?_, hP1, hS, ?_⟩
  · rw [hP1, hf_Pperm]
    exact hf_low h0 h1 _ _ _
  · rw [hS, hf_Pperm]
    have := hf_up h0 h1 (p 0) (p 1) (p 2) (p.injective.ne (by decide)) (p.injective.ne (by decide))
      (p.injective.ne (by decide))
    linarith
  · rw [hS, hAA, hBB, hP1]
    ring

theorem half_pseudo (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : IsPseudometric (halfFamily ε) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) <;> simp [halfFamily]
  · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [halfFamily]
  · rintro (i | i) (j | j) (k | k) <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [halfFamily] <;> linarith

end Half

/-! ### Derivations from `stmt_thm_sixpt` -/

theorem nonneg_of_pseudo {d : Six → Six → ℝ} (hpm : IsPseudometric d) (x y : Six) : 0 ≤ d x y := by
  have h := hpm.2.2 x y x
  rw [hpm.1 x, hpm.2.1 y x] at h
  linarith

theorem term_le {a b q D P : ℝ} (hpos : 0 < q - P) (hab : q ≤ D + b) (hDP : D ≤ P) (ha : a + D = P) :
    a ^ 2 / (a + b) ≤ a ^ 2 / (q - P) := by
  apply div_le_div_of_nonneg_left (sq_nonneg a) hpos
  linarith

theorem c3_of_sixpt (h : stmt_thm_sixpt) : stmt_thm_sixpt_c3 := by
  intro d κ hpm hpt hmin hκ hodd hlt
  have h62 := (h.2.2.1 d hpm hpt hmin).1
  have h00 := nonneg_of_pseudo hpm (Sum.inl 0) (Sum.inr 0)
  have h11 := nonneg_of_pseudo hpm (Sum.inl 1) (Sum.inr 1)
  have h22 := nonneg_of_pseudo hpm (Sum.inl 2) (Sum.inr 2)
  have hPe : Pperm d 1 = Dm d 0 0 + Dm d 1 1 + Dm d 2 2 := by
    simp only [Pperm, Fin.sum_univ_three, Equiv.Perm.coe_one, id]
  have hD0 : (0 : ℝ) ≤ Dm d 0 0 := h00
  have hD1 : (0 : ℝ) ≤ Dm d 1 1 := h11
  have hD2 : (0 : ℝ) ≤ Dm d 2 2 := h22
  have hpos : 0 < κ * SAB d - Pperm d 1 := by linarith
  have e0 : Ak d 0 = Dm d 1 1 + Dm d 2 2 := rfl
  have e1 : Ak d 1 = Dm d 2 2 + Dm d 0 0 := rfl
  have e2 : Ak d 2 = Dm d 0 0 + Dm d 1 1 := rfl
  have t0 := term_le (a := Ak d 0) (b := Bk d 0) (D := Dm d 0 0) hpos
    (hodd 0 : κ * SAB d ≤ Dm d 0 0 + Bk d 0) (by rw [hPe]; linarith) (by rw [e0, hPe]; try ring)
  have t1 := term_le (a := Ak d 1) (b := Bk d 1) (D := Dm d 1 1) hpos
    (hodd 1 : κ * SAB d ≤ Dm d 1 1 + Bk d 1) (by rw [hPe]; linarith) (by rw [e1, hPe]; try ring)
  have t2 := term_le (a := Ak d 2) (b := Bk d 2) (D := Dm d 2 2) hpos
    (hodd 2 : κ * SAB d ≤ Dm d 2 2 + Bk d 2) (by rw [hPe]; linarith) (by rw [e2, hPe])
  have hsq : Ak d 0 ^ 2 + Ak d 1 ^ 2 + Ak d 2 ^ 2 ≤ 2 * Pperm d 1 ^ 2 := by
    rw [e0, e1, e2, hPe]
    nlinarith [mul_nonneg hD0 hD1, mul_nonneg hD1 hD2, mul_nonneg hD0 hD2]
  have hsum : ∑ k, Ak d k ^ 2 / (Ak d k + Bk d k) ≤ 2 * Pperm d 1 ^ 2 / (κ * SAB d - Pperm d 1) := by
    rw [Fin.sum_univ_three]
    calc Ak d 0 ^ 2 / (Ak d 0 + Bk d 0) + Ak d 1 ^ 2 / (Ak d 1 + Bk d 1) + Ak d 2 ^ 2 / (Ak d 2 + Bk d 2)
        ≤ Ak d 0 ^ 2 / (κ * SAB d - Pperm d 1) + Ak d 1 ^ 2 / (κ * SAB d - Pperm d 1) +
            Ak d 2 ^ 2 / (κ * SAB d - Pperm d 1) := by linarith
      _ = (Ak d 0 ^ 2 + Ak d 1 ^ 2 + Ak d 2 ^ 2) / (κ * SAB d - Pperm d 1) := by
          rw [add_div, add_div]
      _ ≤ 2 * Pperm d 1 ^ 2 / (κ * SAB d - Pperm d 1) := div_le_div_of_nonneg_right hsq hpos.le
  linarith

theorem pmin0_of_sixpt (h : stmt_thm_sixpt) : stmt_thm_sixpt_pmin0 := by
  intro d hpm hpt hmin hA hB
  have h63 := (h.2.2.2.1 d hpm hpt hmin).1
  have hnn : ∀ i k, 0 ≤ Dm d i k := fun i k => nonneg_of_pseudo hpm _ _
  have hS : 0 ≤ SAB d := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => hnn i k))
  have hP : 0 ≤ Pperm d 1 := Finset.sum_nonneg (fun i _ => hnn i _)
  rw [hA, hB, Real.sqrt_mul_self (by linarith)] at h63
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hc : 0 < 3 - 2 * Real.sqrt 2 := by nlinarith
  have : (3 - 2 * Real.sqrt 2) * Pperm d 1 ≤ 0 := by linarith
  have hle : Pperm d 1 ≤ 0 := by
    by_contra hcon
    have := mul_pos hc (lt_of_not_ge hcon)
    linarith
  linarith

/-! ### Endpoints of the equality family -/

theorem endpoint_uv : ∀ k, uk (k33Family 1) k = Real.sqrt 2 ∧ vk (k33Family 1) k = Real.sqrt 2 := by
  intro k
  fin_cases k <;> simp [uk, vk, k33Family]

theorem split_adj_inl_inr (i j : Fin 3) : splitGraph.Adj (Sum.inl i) (Sum.inr j) :=
  ⟨Sum.inl_ne_inr, Or.inl (Or.inr rfl)⟩

theorem split_adj_inr_inr (i j : Fin 3) (hij : i ≠ j) : splitGraph.Adj (Sum.inr i) (Sum.inr j) :=
  ⟨fun h => hij (Sum.inr_injective h), Or.inl (Or.inl rfl)⟩

theorem split_not_adj_inl (i j : Fin 3) : ¬ splitGraph.Adj (Sum.inl i) (Sum.inl j) := by
  rintro ⟨-, h | h⟩ <;> simp at h

theorem dist_AA (i j : Fin 3) (hij : i ≠ j) : splitGraph.dist (Sum.inl i) (Sum.inl j) = 2 := by
  let w : splitGraph.Walk (Sum.inl i) (Sum.inl j) :=
    SimpleGraph.Walk.cons (split_adj_inl_inr i 0)
      (SimpleGraph.Walk.cons (split_adj_inl_inr j 0).symm SimpleGraph.Walk.nil)
  have hle := SimpleGraph.dist_le w
  have hlen : w.length = 2 := rfl
  rw [hlen] at hle
  have hpos := (SimpleGraph.Reachable.pos_dist_of_ne ⟨w⟩ (fun h => hij (Sum.inl_injective h)))
  have hne1 : splitGraph.dist (Sum.inl i) (Sum.inl j) ≠ 1 := by
    rw [Ne, SimpleGraph.dist_eq_one_iff_adj]
    exact split_not_adj_inl i j
  omega

theorem endpoint_split : ∀ x y : Six, k33Family (Real.sqrt 2) x y = (splitGraph.dist x y : ℝ) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs' : Real.sqrt 2 / Real.sqrt 2 = 1 := div_self (Real.sqrt_pos.mpr (by norm_num)).ne'
  rintro (i | i) (j | j)
  · by_cases hij : i = j
    · subst hij
      simp [k33Family]
    · rw [dist_AA i j hij]
      simp [k33Family, hij, hs]
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (split_adj_inl_inr i j)]
    simp [k33Family]
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (split_adj_inl_inr j i).symm]
    simp [k33Family]
  · by_cases hij : i = j
    · subst hij
      simp [k33Family]
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (split_adj_inr_inr i j hij)]
      simp [k33Family, hij]

theorem endpoints_holds : stmt_thm_sixpt_endpoints := ⟨endpoint_uv, endpoint_split⟩

end PtolCAT0.SixPtR
