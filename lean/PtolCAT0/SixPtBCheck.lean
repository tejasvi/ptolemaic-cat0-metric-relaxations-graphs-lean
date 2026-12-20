import PtolCAT0.SixPtBCertData

/-!
# The degree-4 positivity certificate for the six-point bound: exact checks

Write `x_{3i+j} = D_ij` for a real `3 × 3` matrix `D`, and let
`Ψ₈ = ‖D‖² ((50 S − 9 P_id)² − 10⁴ ∑_{k,l} P_kl) + 2·10⁴ ∑_{k<l} (P_kl P_lk − P_kk P_ll)`,
where `S` is the entry sum, `P_id` the trace and `P_kl` the `(k, l)` permanent minor. We prove `0 ≤ Ψ₈` whenever
the 21 linear forms `g_a` of the cone are nonnegative. The proof is the exact identity
`certN · Ψ₈ = m₂ᵀ G0Z m₂ + ∑_t c_t g_{a_t} g_{b_t} g_{c_t} g_{d_t}`: the right side is the quadratic form of the
integer matrix `G0Z + ∑_t c_t u_t v_tᵀ` (with `u_t, v_t` the coefficient vectors of `g_a g_b`, `g_c g_d` on the
45 quadratic monomials `m₂`), and normalising both sides as polynomials gives the same result. Together with the
positive definiteness of `G0Z` (fraction-free elimination) and `c_t > 0`, this gives the claim.
-/

namespace PtolCAT0.SixPtB

/-! ### The polynomial `Ψ₈` -/

/-- Sum of a list of polynomials. -/
def pSum : List Poly → Poly
  | [] => []
  | p :: ps => pAdd p (pSum ps)

/-- Sum of a list of reals. -/
def rSum : List ℝ → ℝ
  | [] => 0
  | a :: as => a + rSum as

theorem pEval_pSum (x : ℕ → ℝ) : ∀ ps : List Poly, pEval x (pSum ps) = rSum (ps.map (pEval x))
  | [] => by simp [pSum, rSum, pEval]
  | p :: ps => by simp only [pSum, rSum, List.map_cons, pEval_pAdd, pEval_pSum x ps]

/-- Index pairs `{i, j} = {0, 1, 2} ∖ {k}`. -/
def pr : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | 1 => (0, 2)
  | _ => (0, 1)

/-- The `(k, l)` permanent minor `x_{3i+i'} x_{3j+j'} + x_{3i+j'} x_{3j+i'}`. -/
def Pr (x : ℕ → ℝ) (k l : ℕ) : ℝ :=
  x (3 * (pr k).1 + (pr l).1) * x (3 * (pr k).2 + (pr l).2) +
    x (3 * (pr k).1 + (pr l).2) * x (3 * (pr k).2 + (pr l).1)

/-- The `(k, l)` permanent minor as a polynomial. -/
def pP (k l : ℕ) : Poly :=
  pAdd (pMul (pVar (3 * (pr k).1 + (pr l).1)) (pVar (3 * (pr k).2 + (pr l).2)))
    (pMul (pVar (3 * (pr k).1 + (pr l).2)) (pVar (3 * (pr k).2 + (pr l).1)))

theorem pEval_pP (x : ℕ → ℝ) (k l : ℕ) : pEval x (pP k l) = Pr x k l := by
  simp only [pP, Pr, pEval_pAdd, pEval_pMul, pEval_pVar]

/-- `‖D‖²`. -/
def frobR (x : ℕ → ℝ) : ℝ :=
  rSum [x 0 * x 0, x 1 * x 1, x 2 * x 2, x 3 * x 3, x 4 * x 4, x 5 * x 5, x 6 * x 6, x 7 * x 7, x 8 * x 8]

/-- `50 S − 9 P_id`. -/
def tR (x : ℕ → ℝ) : ℝ := linEval x [41, 50, 50, 50, 41, 50, 50, 50, 41] 0

/-- `∑_{k,l} P_kl`. -/
def sumPR (x : ℕ → ℝ) : ℝ :=
  rSum [Pr x 0 0, Pr x 0 1, Pr x 0 2, Pr x 1 0, Pr x 1 1, Pr x 1 2, Pr x 2 0, Pr x 2 1, Pr x 2 2]

/-- `∑_{k<l} (P_kl P_lk − P_kk P_ll)`. -/
def qR (x : ℕ → ℝ) : ℝ :=
  rSum [Pr x 0 1 * Pr x 1 0 - Pr x 0 0 * Pr x 1 1, Pr x 0 2 * Pr x 2 0 - Pr x 0 0 * Pr x 2 2,
    Pr x 1 2 * Pr x 2 1 - Pr x 1 1 * Pr x 2 2]

/-- `Ψ₈`. -/
def psiR (x : ℕ → ℝ) : ℝ := frobR x * (tR x * tR x - 10000 * sumPR x) + 20000 * qR x

/-- `‖D‖²` as a polynomial. -/
def frobPoly : Poly :=
  pSum [pMul (pVar 0) (pVar 0), pMul (pVar 1) (pVar 1), pMul (pVar 2) (pVar 2), pMul (pVar 3) (pVar 3),
    pMul (pVar 4) (pVar 4), pMul (pVar 5) (pVar 5), pMul (pVar 6) (pVar 6), pMul (pVar 7) (pVar 7),
    pMul (pVar 8) (pVar 8)]

/-- `50 S − 9 P_id` as a polynomial. -/
def tPoly : Poly := pLin [41, 50, 50, 50, 41, 50, 50, 50, 41] 0

/-- `∑_{k,l} P_kl` as a polynomial. -/
def sumPPoly : Poly :=
  pSum [pP 0 0, pP 0 1, pP 0 2, pP 1 0, pP 1 1, pP 1 2, pP 2 0, pP 2 1, pP 2 2]

/-- `∑_{k<l} (P_kl P_lk − P_kk P_ll)` as a polynomial. -/
def qPoly : Poly :=
  pSum [pSub (pMul (pP 0 1) (pP 1 0)) (pMul (pP 0 0) (pP 1 1)),
    pSub (pMul (pP 0 2) (pP 2 0)) (pMul (pP 0 0) (pP 2 2)),
    pSub (pMul (pP 1 2) (pP 2 1)) (pMul (pP 1 1) (pP 2 2))]

/-- `Ψ₈` as a polynomial. -/
def psiPoly : Poly :=
  pAdd (pMul frobPoly (pSub (pMul tPoly tPoly) (pSmul 10000 sumPPoly))) (pSmul 20000 qPoly)

theorem pEval_psiPoly (x : ℕ → ℝ) : pEval x psiPoly = psiR x := by
  simp only [psiPoly, psiR, frobPoly, frobR, tPoly, tR, sumPPoly, sumPR, qPoly, qR, pEval_pAdd, pEval_pMul,
    pEval_pSub, pEval_pSmul, pEval_pSum, pEval_pLin, pEval_pVar, pEval_pP, List.map_cons, List.map_nil,
    Int.cast_ofNat]

/-! ### The certificate checks -/

/-- The 45 quadratic monomials `x_a x_b` as exponent vectors. -/
def m2Monos : List Mono := m2.map fun ab => mMul (List.replicate ab.1 0 ++ [1]) (List.replicate ab.2 0 ++ [1])

/-- Coefficient vector of `g_a g_b` on the quadratic monomials. -/
def qv (a b : ℕ) : List ℤ := quadVec m2 (gZ.getD a []) (gZ.getD b [])

/-- The matrix `G0Z + ∑_t c_t u_t v_tᵀ`. -/
def Mtot : List (List ℤ) := hMat qv G0Z hTerms

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The polynomial identity `certN · Ψ₈ = m₂ᵀ Mtot m₂`, by normalisation. -/
theorem cert_identity : pSub (pSmul certN psiPoly) (pQuadM m2Monos Mtot m2Monos) = [] := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- `G0Z` passes the fraction-free positive-pivot elimination. -/
theorem cert_psd : bareiss 45 1 G0Z = true := rfl

/-- The Handelman coefficients are positive. -/
theorem cert_pos : (hTerms.all fun t => decide (0 < t.1)) = true := rfl

end PtolCAT0.SixPtB
