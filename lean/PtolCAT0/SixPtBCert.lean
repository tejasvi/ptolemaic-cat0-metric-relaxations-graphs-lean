import PtolCAT0.SixPtBCheck
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The degree-4 positivity certificate for the six-point bound: real consequences

From the exact checks (`cert_identity`, `cert_psd`, `cert_pos`) we derive, for every real point `x`,
`certN · Ψ₈(x) = m₂(x)ᵀ G0Z m₂(x) + ∑_t c_t g_{a_t}(x) g_{b_t}(x) g_{c_t}(x) g_{d_t}(x)`, and hence `Ψ₈(x) ≥ 0`
whenever the 21 cone forms are nonnegative at `x`.
-/

namespace PtolCAT0.SixPtB

theorem G0Z_shape : (∀ row ∈ G0Z, row.length = 45) ∧ G0Z.length = 45 := by decide

theorem gZ_shape (a : ℕ) : (gZ.getD a []).length = 9 ∨ gZ.getD a [] = [] := by
  by_cases ha : a < 21
  · left; interval_cases a <;> rfl
  · right
    have hl : gZ.length = 21 := rfl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem length_qv (a b : ℕ) : (qv a b).length = 45 := by
  simp only [qv, quadVec, List.length_map]; rfl

theorem list_nine {α : Type*} (l : List α) (h : l.length = 9) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8, l = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h
  all_goals try omega
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rfl⟩

/-- The values of the quadratic monomials. -/
def m2Val (x : ℕ → ℝ) : List ℝ := m2.map fun ab => x ab.1 * x ab.2

theorem quadVec_m2 (x : ℕ → ℝ) (α β : List ℤ) (hα : α.length = 9 ∨ α = []) (hβ : β.length = 9 ∨ β = []) :
    dotR (quadVec m2 α β) (m2Val x) = linEval x α 0 * linEval x β 0 := by
  rcases hα with hα | rfl
  · rcases hβ with hβ | rfl
    · obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rfl⟩ := list_nine α hα
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, rfl⟩ := list_nine β hβ
      simp [quadVec, m2Val, m2, dotR, linEval]
      ring
    · simp [quadVec, m2Val, m2, dotR, linEval]
  · simp [quadVec, m2Val, m2, dotR, linEval]

theorem m2Monos_eval (x : ℕ → ℝ) : m2Monos.map (mEval x) = m2Val x := by
  simp only [m2Monos, m2Val, List.map_map]
  congr 1
  funext ab
  simp only [Function.comp_apply, mEval_mMul, mEval_var]

/-- The certificate identity at a real point. -/
theorem cert_eq (x : ℕ → ℝ) :
    (certN : ℝ) * psiR x = qf G0Z (m2Val x) (m2Val x) + handEval (fun a => linEval x (gZ.getD a []) 0) hTerms := by
  have h0 := congrArg (pEval x) cert_identity
  rw [pEval_pSub, pEval_pSmul, pEval_pQuadM, m2Monos_eval, pEval_psiPoly] at h0
  simp only [pEval] at h0
  rw [show Mtot = hMat qv G0Z hTerms from rfl, (qf_hMat qv G0Z 45 length_qv G0Z_shape (m2Val x) hTerms).2] at h0
  have hq : (fun a b => dotR (qv a b) (m2Val x)) =
      fun a b => linEval x (gZ.getD a []) 0 * linEval x (gZ.getD b []) 0 := by
    funext a b; exact quadVec_m2 x _ _ (gZ_shape a) (gZ_shape b)
  rw [hq, hSum_eq_handEval] at h0
  linarith

/-- **Certificate.** If the 21 cone forms are nonnegative at `x`, then `Ψ₈(x) ≥ 0`. -/
theorem psiR_nonneg (x : ℕ → ℝ) (hg : ∀ a < 21, 0 ≤ linEval x (gZ.getD a []) 0) : 0 ≤ psiR x := by
  have h := cert_eq x
  have hq := qf_nonneg_of_bareiss 45 1 G0Z one_pos cert_psd (m2Val x)
  have hgv : ∀ a, 0 ≤ linEval x (gZ.getD a []) 0 := by
    intro a
    by_cases ha : a < 21
    · exact hg a ha
    · have hl : gZ.length = 21 := rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp [linEval]
  have hh := handEval_nonneg _ hgv hTerms cert_pos
  have hN : (0 : ℝ) < certN := by norm_num [certN]
  have h2 : 0 ≤ (certN : ℝ) * psiR x := by rw [h]; linarith
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h2) hN

end PtolCAT0.SixPtB
