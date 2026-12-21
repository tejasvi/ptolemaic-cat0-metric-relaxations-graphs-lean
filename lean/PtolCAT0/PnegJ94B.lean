import PtolCAT0.PnegJ94A

/-!
# Corollary 6.13, the `κ_{P,neg}` part: the Ptolemy inequality for `d₀` on `C([9],4)` and the value `756`

`polyD94_ptol`: Ptolemy's inequality for `d₀ = polyD 9 4`, by the case analysis described in `PtolCAT0.PnegJ94A`
(coincident points are immediate; for four distinct sets, the sixteen disjointness patterns of the cross-pairs
`(A,C), (B,E), (A,E), (B,C)`). `cor_j94_Pneg`: `κ_{P,neg}(J(9,4)) = 756`.
-/

namespace PtolCAT0
namespace PnegJ94

open Finset KJnKComb

theorem polyD94_pseudo : IsPseudometric (polyD 9 4) :=
  (thm_polytabloid_1 9 4 (by norm_num) (by norm_num)).2.2.2.1

/-- **`d₀` is Ptolemaic on `C([9],4)`.** -/
theorem polyD94_ptol : IsPtolemaic (polyD 9 4) := by
  intro a b c e
  have hpm := polyD94_pseudo
  have h0 : ∀ x y : V94, 0 ≤ polyD 9 4 x y := Cap.nonneg_of_pseudometric hpm
  by_cases hab : a = b
  · rw [← hab, hpm.1, zero_mul]
    exact add_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (mul_nonneg (h0 _ _) (h0 _ _))
  by_cases hce : c = e
  · rw [← hce, hpm.1, mul_zero]
    exact add_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (mul_nonneg (h0 _ _) (h0 _ _))
  by_cases hac : a = c
  · rw [← hac, hpm.1, zero_mul, zero_add, hpm.2.1 b a]
    exact le_of_eq (mul_comm _ _)
  by_cases hae : a = e
  · rw [← hae, hpm.1, zero_mul, add_zero, hpm.2.1 c a, hpm.2.1 b a]
    exact le_of_eq (mul_comm _ _)
  by_cases hbc : b = c
  · rw [← hbc, hpm.1, mul_zero, add_zero]
  by_cases hbe : b = e
  · rw [← hbe, hpm.1, mul_zero, zero_add, hpm.2.1 c b]
  have hx := d_le a b
  have hy := d_le c e
  have hy0 := h0 c e
  have l1 := d_ge hac
  have l2 := d_ge hbe
  have l3 := d_ge hae
  have l4 := d_ge hbc
  by_cases D1 : Disjoint a.1 c.1
  · by_cases D2 : Disjoint b.1 e.1
    · by_cases D3 : Disjoint a.1 e.1
      · by_cases D4 : Disjoint b.1 c.1
        · have k := key a.2 b.2 c.2 e.2 (ne1 hab) (ne1 hce) D1 D2 D3
          rw [sdiff_eq_self_of_disjoint D4, b.2] at k
          exact absurd k (by norm_num)
        · have k := d_three (key a.2 b.2 c.2 e.2 (ne1 hab) (ne1 hce) D1 D2 D3)
          exact ptol_num hx hy0 hy l1 l2 l3 (le_of_eq k.symm) (by norm_num) (by norm_num)
      · by_cases D4 : Disjoint b.1 c.1
        · have k := d_three (key b.2 a.2 e.2 c.2 (ne1 (Ne.symm hab)) (ne1 (Ne.symm hce)) D2 D1 D4)
          exact ptol_num hx hy0 hy l1 l2 (le_of_eq k.symm) l4 (by norm_num) (by norm_num)
        · exact ptol_num hx hy0 hy l1 l2 (d_ge' hae D3) (d_ge' hbc D4) (by norm_num) (by norm_num)
    · by_cases D3 : Disjoint a.1 e.1
      · by_cases D4 : Disjoint b.1 c.1
        · have k := d_three (key a.2 b.2 e.2 c.2 (ne1 hab) (ne1 (Ne.symm hce)) D3 D4 D1)
          exact ptol_num hx hy0 hy l1 (le_of_eq k.symm) l3 l4 (by norm_num) (by norm_num)
        · exact ptol_num hx hy0 hy l1 (d_ge' hbe D2) l3 (d_ge' hbc D4) (by norm_num) (by norm_num)
      · exact ptol_num hx hy0 hy l1 (d_ge' hbe D2) (d_ge' hae D3) l4 (by norm_num) (by norm_num)
  · by_cases D2 : Disjoint b.1 e.1
    · by_cases D3 : Disjoint a.1 e.1
      · by_cases D4 : Disjoint b.1 c.1
        · have k := d_three (key b.2 a.2 c.2 e.2 (ne1 (Ne.symm hab)) (ne1 hce) D4 D3 D2)
          exact ptol_num hx hy0 hy (le_of_eq k.symm) l2 l3 l4 (by norm_num) (by norm_num)
        · exact ptol_num hx hy0 hy (d_ge' hac D1) l2 l3 (d_ge' hbc D4) (by norm_num) (by norm_num)
      · exact ptol_num hx hy0 hy (d_ge' hac D1) l2 (d_ge' hae D3) l4 (by norm_num) (by norm_num)
    · exact ptol_num hx hy0 hy (d_ge' hac D1) (d_ge' hbe D2) l3 l4 (by norm_num) (by norm_num)

theorem card_V94 : 2 ≤ Fintype.card V94 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]
  decide

end PnegJ94

open PnegJ94 in
/-- **Corollary 6.13** (`cor:j94`, `main.tex` l.1041–1047), the `κ_{P,neg}` part: `κ_{P,neg}(J(9,4)) = 756`. -/
theorem cor_j94_Pneg : stmt_cor_j94_Pneg := by
  obtain ⟨-, -, -, hpm, hneg, -, hcap, hedge, hsdp, -⟩ := thm_polytabloid_1 9 4 (by norm_num) (by norm_num)
  have hv : ((9 - 4 + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose 9 (4 - 1) : ℝ) = 756 := by norm_num [Nat.choose]
  rw [hv] at hedge hsdp
  apply le_antisymm
  · rw [← hsdp]
    exact (lem_hierarchy_core V94 (johnson 9 4)).2.2.2.2.2.1
  · have hne : polyD 9 4 ≠ 0 := by
      intro h
      rw [h] at hedge
      norm_num [edgeSum] at hedge
    have h := Cap.le_kappaOf (johnson 9 4) card_V94 hpm (M := fun d => IsPtolemaic d ∧ IsNegType d)
      ⟨polyD94_ptol, hneg⟩ hne
    rw [hcap, hedge, div_one] at h
    exact h

end PtolCAT0
