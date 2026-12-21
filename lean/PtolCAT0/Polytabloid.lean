import PtolCAT0.KJnKComb
import PtolCAT0.SDPBound
import PtolCAT0.Spec8
/-!
# Theorem 6.1(1): the polytabloid Gram matrix

Let `1 ≤ k ≤ n/2`, `m = n − k` and `f(i) = (−1)^i / C(m, i)`, so `G₀(A, B) = f(|A ∖ B|)`. The binomial identity
`(j + 1) f(j) + (m − j) f(j + 1) = 0` (`fval_rec`) gives:

* `∂G₀ = 0`: for a `(k−1)`-set `S` the `k`-sets `T ⊃ S` are `S ∪ {a}`, `a ∉ S`; with `j = |S ∖ B|`, exactly `j + 1`
  of them have `|T ∖ B| = j` and `m − j` have `|T ∖ B| = j + 1` (`clause_c`);
* with `r = n − 2k + 1` and `c = 1 + k/r`: `G₀(T, B) = c [T = B] − r⁻¹ ∑_{a ∈ T} f(|(T ∖ {a}) ∖ B|)` (`polyG_rep`).

Summing the second identity against `G₀(A, T)` and reindexing the pairs `(T, a ∈ T)` by `(S, a ∉ S)`,
`S = T ∖ {a}`, the correction term is `∑_S f(|S ∖ B|) ∑_{T ⊃ S} G₀(A, T) = 0`; hence `G₀² = c G₀` (`polyG_sq`).
As `G₀` is symmetric, `c wᵀ G₀ w = ‖G₀ w‖² ≥ 0`, so `G₀ ⪰ 0` (`polyG_psd`).
-/

namespace PtolCAT0

open Finset KJnKComb

namespace Polytab

/-- `f(i) = (−1)^i / C(m, i)`. -/
noncomputable def fval (m i : ℕ) : ℝ := (-1 : ℝ) ^ i / (Nat.choose m i : ℝ)

variable {n k : ℕ}

theorem polyG_eq (A B : JV n k) : polyG n k A B = fval (n - k) (A.1 \ B.1).card := rfl

theorem fval_zero (m : ℕ) : fval m 0 = 1 := by simp [fval]

/-- `(j + 1) f(j) + (m − j) f(j + 1) = 0`. -/
theorem fval_rec {m j : ℕ} (hj : j + 1 ≤ m) :
    ((j + 1 : ℕ) : ℝ) * fval m j + ((m - j : ℕ) : ℝ) * fval m (j + 1) = 0 := by
  have hc : ((m.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) = (m.choose j : ℝ) * ((m - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m j
  have h0 : (0 : ℝ) < m.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have h1 : (0 : ℝ) < m.choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
  have key : ((j + 1 : ℕ) : ℝ) / m.choose j = ((m - j : ℕ) : ℝ) / m.choose (j + 1) := by
    rw [div_eq_div_iff h0.ne' h1.ne']
    linarith
  unfold fval
  calc ((j + 1 : ℕ) : ℝ) * ((-1) ^ j / m.choose j) + ((m - j : ℕ) : ℝ) * ((-1) ^ (j + 1) / m.choose (j + 1))
      = (-1) ^ j * (((j + 1 : ℕ) : ℝ) / m.choose j - ((m - j : ℕ) : ℝ) / m.choose (j + 1)) := by ring
    _ = 0 := by rw [key, sub_self, mul_zero]

theorem card_sdiff_comm {A B : Finset (Fin n)} (h : A.card = B.card) : (A \ B).card = (B \ A).card := by
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h2
  omega

theorem polyG_symm (A B : JV n k) : polyG n k A B = polyG n k B A := by
  rw [polyG_eq, polyG_eq, card_sdiff_comm (A.2.trans B.2.symm)]

theorem polyG_diag (A : JV n k) : polyG n k A A = 1 := by
  rw [polyG_eq, Finset.sdiff_self, card_empty, fval_zero]

/-- With `j = |S ∖ B|`: `∑_{a ∉ S} f(|(S ∪ {a}) ∖ B|) = (j + 1) f(j) + (m − j) f(j + 1) = 0`. -/
theorem sum_insert_eq_zero (hk : 1 ≤ k) (hn : 2 * k ≤ n) {S B : Finset (Fin n)} (hS : S.card = k - 1)
    (hB : B.card = k) : ∑ a ∈ univ \ S, fval (n - k) (insert a S \ B).card = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, (S \ B).card = j := ⟨_, rfl⟩
  have hjS : j ≤ k - 1 := by
    rw [← hj, ← hS]
    exact card_le_card sdiff_subset
  have e : ∀ a ∈ univ \ S, fval (n - k) (insert a S \ B).card =
      if a ∈ B then fval (n - k) j else fval (n - k) (j + 1) := by
    intro a ha
    have haS : a ∉ S := (mem_sdiff.mp ha).2
    by_cases haB : a ∈ B
    · rw [ite_eq_left haB, insert_sdiff_of_mem S haB, hj]
    · rw [ite_eq_right haB, insert_sdiff_of_notMem S haB,
        card_insert_of_notMem fun h => haS (mem_sdiff.mp h).1, hj]
  have hf : (univ \ S).filter (fun a => a ∈ B) = B \ S := by
    ext a
    simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hc1 : ((univ \ S).filter (fun a => a ∈ B)).card = j + 1 := by
    rw [hf]
    have h1 := card_sdiff_add_card_inter B S
    have h2 := card_sdiff_add_card_inter S B
    rw [inter_comm] at h2
    omega
  have hc2 : ((univ \ S).filter (fun a => ¬ a ∈ B)).card = n - k - j := by
    have h3 := card_filter_add_card_filter_not (s := univ \ S) (fun a => a ∈ B)
    rw [card_univ_sdiff, Fintype.card_fin, hS] at h3
    omega
  rw [sum_congr rfl e, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hc1, hc2]
  exact fval_rec (by omega)

/-- `∑_{T ⊃ S} F(T) = ∑_{a ∉ S} F(S ∪ {a})` for a `(k−1)`-set `S`. -/
theorem sum_down (hk : 1 ≤ k) {S : Finset (Fin n)} (hS : S.card = k - 1) (F : Finset (Fin n) → ℝ) :
    ∑ T ∈ down k S, F T.1 = ∑ a ∈ univ \ S, F (insert a S) := by
  symm
  refine sum_bij (fun a ha => ⟨insert a S, ?_⟩) ?_ ?_ ?_ ?_
  · rw [card_insert_of_notMem (mem_sdiff.mp ha).2, hS]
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
  · intro a _
    rfl

/-- **`∂G₀ = 0`.** -/
theorem clause_c (hk : 1 ≤ k) (hn : 2 * k ≤ n) {S : Finset (Fin n)} (hS : S.card = k - 1) (B : JV n k) :
    ∑ T ∈ univ.filter (fun T : JV n k => S ⊆ T.1), polyG n k T B = 0 := by
  have h := sum_down hk hS fun T₁ => fval (n - k) (T₁ \ B.1).card
  rw [sum_insert_eq_zero hk hn hS B.2] at h
  exact h

/-- `∑_{a ∉ S} G₀(A, S ∪ {a}) = 0`. -/
theorem sum_insert_eq_zero' (hk : 1 ≤ k) (hn : 2 * k ≤ n) {S : Finset (Fin n)} (hS : S.card = k - 1)
    (A : JV n k) : ∑ a ∈ univ \ S, fval (n - k) (A.1 \ insert a S).card = 0 := by
  rw [← sum_insert_eq_zero hk hn hS A.2]
  refine sum_congr rfl fun a ha => ?_
  rw [card_sdiff_comm]
  rw [A.2, card_insert_of_notMem (mem_sdiff.mp ha).2, hS]
  omega

/-- `∑_{a ∈ T} f(|(T ∖ {a}) ∖ B|) = |T ∩ B| f(|T ∖ B|) + |T ∖ B| f(|T ∖ B| − 1)`. -/
theorem sum_erase (m : ℕ) (T B : Finset (Fin n)) :
    ∑ a ∈ T, fval m ((T.erase a) \ B).card =
      ((T ∩ B).card : ℝ) * fval m (T \ B).card + ((T \ B).card : ℝ) * fval m ((T \ B).card - 1) := by
  have e : ∀ a ∈ T, fval m ((T.erase a) \ B).card =
      if a ∈ B then fval m (T \ B).card else fval m ((T \ B).card - 1) := by
    intro a ha
    rw [erase_sdiff_comm]
    by_cases haB : a ∈ B
    · rw [ite_eq_left haB, erase_eq_of_notMem fun h => (mem_sdiff.mp h).2 haB]
    · rw [ite_eq_right haB, card_erase_of_mem (mem_sdiff.mpr ⟨ha, haB⟩)]
  have hf1 : T.filter (fun a => a ∈ B) = T ∩ B := by
    ext a
    simp only [mem_filter, mem_inter]
  have hf2 : T.filter (fun a => ¬ a ∈ B) = T \ B := by
    ext a
    simp only [mem_filter, mem_sdiff]
  rw [sum_congr rfl e, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hf1, hf2]

/-- `r = n − 2k + 1`. -/
noncomputable def rr (n k : ℕ) : ℝ := ((n - 2 * k + 1 : ℕ) : ℝ)

/-- `c = 1 + k / r`. -/
noncomputable def cc (n k : ℕ) : ℝ := 1 + k / rr n k

theorem rr_pos : 0 < rr n k := by
  unfold rr
  positivity

theorem cc_pos : 0 < cc n k := by
  unfold cc
  have := rr_pos (n := n) (k := k)
  positivity

/-- **`G₀(T, B) = c [T = B] − r⁻¹ ∑_{a ∈ T} f(|(T ∖ {a}) ∖ B|)`.** -/
theorem polyG_rep (hk : 1 ≤ k) (hn : 2 * k ≤ n) (T B : JV n k) :
    polyG n k T B = (if T = B then cc n k else 0) -
      1 / rr n k * ∑ a ∈ T.1, fval (n - k) ((T.1.erase a) \ B.1).card := by
  have hr := rr_pos (n := n) (k := k)
  rw [sum_erase, polyG_eq]
  have h1 := card_sdiff_add_card_inter T.1 B.1
  rw [T.2] at h1
  by_cases hTB : T = B
  · subst hTB
    simp only [ite_eq_left, Finset.sdiff_self, card_empty, inter_self, T.2, Nat.cast_zero, zero_mul, add_zero,
      mul_one, fval_zero]
    unfold cc
    ring
  · rw [ite_eq_right hTB]
    have hpos : 0 < (T.1 \ B.1).card := by
      refine Nat.pos_of_ne_zero fun h0 => hTB ?_
      have hsub : T.1 ⊆ B.1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
      exact Subtype.ext (eq_of_subset_of_card_le hsub (by rw [T.2, B.2]))
    obtain ⟨j, hj⟩ : ∃ j, (T.1 \ B.1).card = j + 1 := ⟨(T.1 \ B.1).card - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel]
    have hrec := fval_rec (m := n - k) (j := j) (by omega)
    have hcast : ((n - k - j : ℕ) : ℝ) = ((T.1 ∩ B.1).card : ℝ) + rr n k := by
      unfold rr
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [hcast] at hrec
    have e2 : ((T.1 ∩ B.1).card : ℝ) * fval (n - k) (j + 1) + ((j + 1 : ℕ) : ℝ) * fval (n - k) j =
        -(rr n k * fval (n - k) (j + 1)) := by linarith
    rw [e2, mul_neg, ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]
    ring

/-- The pairs `(T, a ∈ T)` and `(S, a ∉ S)` with `S = T ∖ {a}` correspond. -/
theorem sum_pairs (hk : 1 ≤ k) (H : Finset (Fin n) → Fin n → ℝ) :
    ∑ T : JV n k, ∑ a ∈ T.1, H T.1 a =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = k - 1), ∑ a ∈ univ \ S, H (insert a S) a := by
  rw [← sum_subtype (p := fun T : Finset (Fin n) => T.card = k) (univ.filter fun T : Finset (Fin n) => T.card = k)
    (fun x => by simp) (fun T₁ => ∑ a ∈ T₁, H T₁ a)]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.1.erase x.2, x.2⟩) (fun y => ⟨insert y.2 y.1, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T₁, a⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
    refine ⟨?_, mem_sdiff.mpr ⟨mem_univ a, notMem_erase a T₁⟩⟩
    rw [card_erase_of_mem h.2, h.1]
  · rintro ⟨S, a⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
    refine ⟨?_, mem_insert_self a S⟩
    rw [card_insert_of_notMem (mem_sdiff.mp h.2).2, h.1]
    omega
  · rintro ⟨T₁, a⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h
    simp only [insert_erase h.2]
  · rintro ⟨S, a⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h
    simp only [erase_insert (mem_sdiff.mp h.2).2]
  · rintro ⟨T₁, a⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h
    simp only [insert_erase h.2]

/-- **`G₀² = c G₀`.** -/
theorem polyG_sq (hk : 1 ≤ k) (hn : 2 * k ≤ n) (A B : JV n k) :
    ∑ T, polyG n k A T * polyG n k T B = cc n k * polyG n k A B := by
  have h1 : ∀ T, polyG n k A T * polyG n k T B = (if T = B then cc n k * polyG n k A T else 0) -
      1 / rr n k * (polyG n k A T * ∑ a ∈ T.1, fval (n - k) ((T.1.erase a) \ B.1).card) := by
    intro T
    rw [polyG_rep hk hn T B]
    split_ifs <;> ring
  have e : ∀ T : JV n k, polyG n k A T * ∑ a ∈ T.1, fval (n - k) ((T.1.erase a) \ B.1).card =
      ∑ a ∈ T.1, fval (n - k) (A.1 \ T.1).card * fval (n - k) ((T.1.erase a) \ B.1).card := by
    intro T
    rw [mul_sum, polyG_eq]
  have h2 : ∀ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = k - 1),
      ∑ a ∈ univ \ S, fval (n - k) (A.1 \ insert a S).card * fval (n - k) (((insert a S).erase a) \ B.1).card
        = 0 := by
    intro S hS
    have hS' : S.card = k - 1 := (mem_filter.mp hS).2
    have e2 : ∀ a ∈ univ \ S, fval (n - k) (A.1 \ insert a S).card *
        fval (n - k) (((insert a S).erase a) \ B.1).card =
          fval (n - k) (A.1 \ insert a S).card * fval (n - k) (S \ B.1).card := by
      intro a ha
      rw [erase_insert (mem_sdiff.mp ha).2]
    rw [sum_congr rfl e2, ← sum_mul, sum_insert_eq_zero' hk hn hS' A, zero_mul]
  have hD : ∑ T : JV n k, polyG n k A T * ∑ a ∈ T.1, fval (n - k) ((T.1.erase a) \ B.1).card = 0 := by
    rw [sum_congr rfl fun T _ => e T,
      sum_pairs hk (fun T₁ a => fval (n - k) (A.1 \ T₁).card * fval (n - k) ((T₁.erase a) \ B.1).card),
      sum_congr rfl h2, sum_const_zero]
  rw [sum_congr rfl fun T _ => h1 T, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ B), ← mul_sum, hD,
    mul_zero, sub_zero]

/-- **`G₀ ⪰ 0`.** -/
theorem polyG_psd (hk : 1 ≤ k) (hn : 2 * k ≤ n) : (polyG n k).PosSemidef := by
  refine SDP.posSemidef_of_quad polyG_symm fun w => ?_
  have key : cc n k * ∑ A, ∑ B, w A * w B * polyG n k A B =
      ∑ T, (∑ A, w A * polyG n k A T) ^ 2 := by
    calc cc n k * ∑ A, ∑ B, w A * w B * polyG n k A B
        = ∑ A, ∑ B, ∑ T, (w A * polyG n k A T) * (w B * polyG n k B T) := by
          rw [mul_sum]
          refine sum_congr rfl fun A _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun B _ => ?_
          rw [show cc n k * (w A * w B * polyG n k A B) = w A * w B * (cc n k * polyG n k A B) by ring,
            ← polyG_sq hk hn A B, mul_sum]
          refine sum_congr rfl fun T _ => ?_
          rw [polyG_symm T B]
          ring
      _ = ∑ A, ∑ T, ∑ B, (w A * polyG n k A T) * (w B * polyG n k B T) :=
          sum_congr rfl fun A _ => sum_comm
      _ = ∑ T, ∑ A, ∑ B, (w A * polyG n k A T) * (w B * polyG n k B T) := sum_comm
      _ = ∑ T, (∑ A, w A * polyG n k A T) ^ 2 := by
          refine sum_congr rfl fun T _ => ?_
          rw [sq, sum_mul_sum]
  have hnn : 0 ≤ ∑ T, (∑ A, w A * polyG n k A T) ^ 2 := sum_nonneg fun T _ => sq_nonneg _
  rw [← key] at hnn
  exact (mul_nonneg_iff_of_pos_left cc_pos).mp hnn

end Polytab

end PtolCAT0
