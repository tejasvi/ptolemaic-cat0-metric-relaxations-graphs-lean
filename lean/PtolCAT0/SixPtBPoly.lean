import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-!
# Exact integer polynomial arithmetic with real evaluation, and a positive semidefiniteness test

Polynomials in the variables `x₀, x₁, …` with integer coefficients are lists of terms `(m, c)`, where the
monomial `m` is an exponent vector. Addition merges lexicographically sorted term lists and multiplication
distributes; both are compatible with evaluation at every real point `x : ℕ → ℝ`, whatever the shape of the
lists. Hence a computation showing that a polynomial expression normalises to `[]` proves that the
corresponding real expression vanishes identically.

The positivity test runs fraction-free symmetric Gaussian elimination (Bareiss) on an integer matrix, with an
exact divisibility check at every step; when it succeeds, the quadratic form `yᵀ G y` is nonnegative:
with pivot `p > 0`, first row `p :: g` and previous pivot `q > 0`,
`p · yᵀ G y = (p y₀ + g · y')² + q · y'ᵀ N y'`, where `q N = p G' − g gᵀ`.
-/

namespace PtolCAT0.SixPtB

/-! ### Monomials -/

/-- Exponent vectors: `e₀ :: e₁ :: …` stands for `x₀ ^ e₀ * x₁ ^ e₁ * ⋯`. -/
abbrev Mono := List ℕ

/-- The value of a monomial at `x`. -/
def mEval : (ℕ → ℝ) → Mono → ℝ
  | _, [] => 1
  | x, e :: es => x 0 ^ e * mEval (fun i => x (i + 1)) es

/-- Product of monomials (sum of exponent vectors). -/
def mMul : Mono → Mono → Mono
  | [], b => b
  | e :: es, [] => e :: es
  | e :: es, f :: fs => (e + f) :: mMul es fs

theorem mEval_mMul (a b : Mono) (x : ℕ → ℝ) : mEval x (mMul a b) = mEval x a * mEval x b := by
  induction a generalizing b x with
  | nil => simp [mMul, mEval]
  | cons e es ih =>
    cases b with
    | nil => simp [mMul, mEval]
    | cons f fs => simp only [mMul, mEval, ih, pow_add]; ring

/-- Lexicographic comparison of exponent vectors. -/
def mCmp : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | e :: es, f :: fs => if e < f then .lt else if f < e then .gt else mCmp es fs

theorem eq_of_mCmp : ∀ a b : Mono, mCmp a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [mCmp] at h
  | _ :: _, [], h => by simp [mCmp] at h
  | e :: es, f :: fs, h => by
    simp only [mCmp] at h
    by_cases h1 : e < f
    · rw [ite_eq_left h1] at h; exact absurd h (by decide)
    · rw [ite_eq_right h1] at h
      by_cases h2 : f < e
      · rw [ite_eq_left h2] at h; exact absurd h (by decide)
      · rw [ite_eq_right h2] at h
        rw [show e = f by omega, eq_of_mCmp es fs h]

/-! ### Polynomials -/

/-- Polynomials: lists of terms `(m, c)`, read as `∑ c · m`. -/
abbrev Poly := List (Mono × ℤ)

/-- The value of a polynomial at `x`. -/
def pEval (x : ℕ → ℝ) : Poly → ℝ
  | [] => 0
  | t :: p => (t.2 : ℝ) * mEval x t.1 + pEval x p

/-- Merging the term `(m, c)` into the list `q`; `r` merges the remaining terms of the first summand. -/
def mergeGo (m : Mono) (c : ℤ) (r : Poly → Poly) : Poly → Poly
  | [] => (m, c) :: r []
  | t :: q =>
    match mCmp m t.1 with
    | .lt => (m, c) :: r (t :: q)
    | .eq => if c + t.2 = 0 then r q else (m, c + t.2) :: r q
    | .gt => t :: mergeGo m c r q

/-- Sum of polynomials. -/
def pAdd : Poly → Poly → Poly
  | [], q => q
  | t :: p, q => mergeGo t.1 t.2 (pAdd p) q

theorem pEval_mergeGo (x : ℕ → ℝ) (m : Mono) (c : ℤ) (r : Poly → Poly) (P : ℝ)
    (hr : ∀ q, pEval x (r q) = P + pEval x q) :
    ∀ q, pEval x (mergeGo m c r q) = c * mEval x m + P + pEval x q
  | [] => by simp only [mergeGo, pEval, hr]; ring
  | t :: q => by
    simp only [mergeGo]
    split
    · simp only [pEval, hr]; ring
    · rename_i h
      have hm := eq_of_mCmp _ _ h
      split_ifs with hc
      · have hc' : (c : ℝ) + t.2 = 0 := by exact_mod_cast hc
        rw [hr]; simp only [pEval]; rw [← hm]
        linear_combination (-mEval x m) * hc'
      · simp only [pEval, hr]; rw [← hm]; push_cast; ring
    · simp only [pEval, pEval_mergeGo x m c r P hr q]; ring

theorem pEval_pAdd (x : ℕ → ℝ) : ∀ p q : Poly, pEval x (pAdd p q) = pEval x p + pEval x q
  | [], q => by simp [pAdd, pEval]
  | t :: p, q => by
    simp only [pAdd]
    rw [pEval_mergeGo x t.1 t.2 (pAdd p) (pEval x p) (fun q' => pEval_pAdd x p q') q]
    simp only [pEval]

/-- Multiplication of a polynomial by the term `(m, c)`. -/
def pMulT (m : Mono) (c : ℤ) : Poly → Poly
  | [] => []
  | t :: q => (mMul m t.1, c * t.2) :: pMulT m c q

theorem pEval_pMulT (x : ℕ → ℝ) (m : Mono) (c : ℤ) : ∀ q : Poly,
    pEval x (pMulT m c q) = c * mEval x m * pEval x q
  | [] => by simp [pMulT, pEval]
  | t :: q => by
    simp only [pMulT, pEval, mEval_mMul, pEval_pMulT x m c q]; push_cast; ring

/-- Product of polynomials. -/
def pMul : Poly → Poly → Poly
  | [], _ => []
  | t :: p, q => pAdd (pMulT t.1 t.2 q) (pMul p q)

theorem pEval_pMul (x : ℕ → ℝ) : ∀ p q : Poly, pEval x (pMul p q) = pEval x p * pEval x q
  | [], q => by simp [pMul, pEval]
  | t :: p, q => by
    simp only [pMul, pEval_pAdd, pEval_pMulT, pEval_pMul x p q, pEval]; ring

/-- Multiplication by an integer. -/
def pSmul (k : ℤ) (p : Poly) : Poly := if k = 0 then [] else pMulT [] k p

theorem pEval_pSmul (x : ℕ → ℝ) (k : ℤ) (p : Poly) : pEval x (pSmul k p) = k * pEval x p := by
  unfold pSmul
  split_ifs with hk
  · simp [hk, pEval]
  · rw [pEval_pMulT]; simp [mEval]

/-- Difference of polynomials. -/
def pSub (p q : Poly) : Poly := pAdd p (pMulT [] (-1) q)

theorem pEval_pSub (x : ℕ → ℝ) (p q : Poly) : pEval x (pSub p q) = pEval x p - pEval x q := by
  simp only [pSub, pEval_pAdd, pEval_pMulT, mEval]; push_cast; ring

/-- The variable `x_v`. -/
def pVar (v : ℕ) : Poly := [(List.replicate v 0 ++ [1], 1)]

theorem mEval_var (x : ℕ → ℝ) (v : ℕ) : mEval x (List.replicate v 0 ++ [1]) = x v := by
  induction v generalizing x with
  | zero => simp [mEval]
  | succ v ih => simp only [List.replicate_succ, List.cons_append, mEval, pow_zero, one_mul, ih]

theorem pEval_pVar (x : ℕ → ℝ) (v : ℕ) : pEval x (pVar v) = x v := by
  simp [pVar, pEval, mEval_var]

/-- The linear form `∑_i c_i x_{v+i}`. -/
def pLin : List ℤ → ℕ → Poly
  | [], _ => []
  | c :: cs, v => pAdd (pSmul c (pVar v)) (pLin cs (v + 1))

/-- The value of the linear form `∑_i c_i x_{v+i}`. -/
def linEval (x : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | c :: cs, v => c * x v + linEval x cs (v + 1)

theorem pEval_pLin (x : ℕ → ℝ) : ∀ (cs : List ℤ) (v : ℕ), pEval x (pLin cs v) = linEval x cs v
  | [], _ => by simp [pLin, linEval, pEval]
  | c :: cs, v => by
    simp only [pLin, linEval, pEval_pAdd, pEval_pSmul, pEval_pVar, pEval_pLin x cs (v + 1)]

/-! ### Quadratic forms -/

/-- `∑_j c_j y_j` (over the common length). -/
def dotR : List ℤ → List ℝ → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | c :: cs, y :: ys => c * y + dotR cs ys

/-- `qf G y z = ∑_i z_i ∑_j G_ij y_j`. -/
def qf : List (List ℤ) → List ℝ → List ℝ → ℝ
  | [], _, _ => 0
  | _ :: _, _, [] => 0
  | row :: G, y, z :: zs => z * dotR row y + qf G y zs

/-! ### Sums of products of four linear forms -/

/-- The value `∑_t c_t · g_a g_b g_c g_d` for given values `gv` of the forms. -/
def handEval (gv : ℕ → ℝ) : List (ℤ × ℕ × ℕ × ℕ × ℕ) → ℝ
  | [] => 0
  | t :: ts => t.1 * (gv t.2.1 * gv t.2.2.1 * (gv t.2.2.2.1 * gv t.2.2.2.2)) + handEval gv ts

theorem handEval_nonneg (gv : ℕ → ℝ) (hg : ∀ a, 0 ≤ gv a) : ∀ ts : List (ℤ × ℕ × ℕ × ℕ × ℕ),
    (ts.all fun t => decide (0 < t.1)) = true → 0 ≤ handEval gv ts
  | [], _ => by simp [handEval]
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht : (0 : ℝ) ≤ t.1 := by exact_mod_cast h.1.le
    have ih := handEval_nonneg gv hg ts h.2
    simp only [handEval]
    exact add_nonneg (mul_nonneg ht (mul_nonneg (mul_nonneg (hg _) (hg _)) (mul_nonneg (hg _) (hg _)))) ih

/-! ### Quadratic forms on monomial lists and rank-one updates -/

/-- `∑_j c_j m_j` for monomials `m_j`, dropping zero coefficients (no merging). -/
def pRowM : List ℤ → List Mono → Poly
  | [], _ => []
  | _ :: _, [] => []
  | c :: cs, m :: ms => if c = 0 then pRowM cs ms else (m, c) :: pRowM cs ms

theorem pEval_pRowM (x : ℕ → ℝ) : ∀ (cs : List ℤ) (ms : List Mono),
    pEval x (pRowM cs ms) = dotR cs (ms.map (mEval x))
  | [], _ => by simp [pRowM, dotR, pEval]
  | _ :: _, [] => by simp [pRowM, dotR, pEval]
  | c :: cs, m :: ms => by
    simp only [pRowM, List.map_cons, dotR]
    split_ifs with hc
    · rw [pEval_pRowM x cs ms, hc]; simp
    · simp only [pEval, pEval_pRowM x cs ms]

/-- `∑_i m_i ∑_j G_ij a_j` for monomials `m_i`, `a_j`. -/
def pQuadM (a : List Mono) : List (List ℤ) → List Mono → Poly
  | [], _ => []
  | _ :: _, [] => []
  | row :: G, m :: ms => pAdd (pMulT m 1 (pRowM row a)) (pQuadM a G ms)

theorem pEval_pQuadM (x : ℕ → ℝ) (a : List Mono) : ∀ (G : List (List ℤ)) (ms : List Mono),
    pEval x (pQuadM a G ms) = qf G (a.map (mEval x)) (ms.map (mEval x))
  | [], _ => by simp [pQuadM, qf, pEval]
  | _ :: _, [] => by simp [pQuadM, qf, pEval]
  | row :: G, m :: ms => by
    simp only [pQuadM, qf, List.map_cons, pEval_pAdd, pEval_pMulT, pEval_pRowM, pEval_pQuadM x a G ms]
    push_cast; ring

/-- `r + k • w` (over the common length). -/
def rowAdd (k : ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _ :: _, [] => []
  | r :: rs, w :: ws => (r + k * w) :: rowAdd k rs ws

/-- `M + c · u vᵀ`: row `i` of `M` gets `c u_i v` added. -/
def addOuter (c : ℤ) (v : List ℤ) : List (List ℤ) → List ℤ → List (List ℤ)
  | [], _ => []
  | _ :: _, [] => []
  | row :: M, ui :: us => rowAdd (c * ui) row v :: addOuter c v M us

theorem length_rowAdd (k : ℤ) : ∀ (r w : List ℤ), r.length = w.length → (rowAdd k r w).length = r.length
  | [], _, _ => by simp [rowAdd]
  | _ :: _, [], h => by simp at h
  | r :: rs, w :: ws, h => by
    simp only [List.length_cons, add_left_inj] at h
    simp only [rowAdd, List.length_cons, length_rowAdd k rs ws h]

theorem dotR_rowAdd (k : ℤ) : ∀ (r w : List ℤ) (y : List ℝ), r.length = w.length →
    dotR (rowAdd k r w) y = dotR r y + k * dotR w y
  | [], [], _, _ => by simp [rowAdd, dotR]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, [], _ => by simp [rowAdd, dotR]
  | r :: rs, w :: ws, y :: ys, h => by
    simp only [List.length_cons, add_left_inj] at h
    simp only [rowAdd, dotR, dotR_rowAdd k rs ws ys h]; push_cast; ring

theorem qf_addOuter (c : ℤ) (v : List ℤ) : ∀ (M : List (List ℤ)) (u : List ℤ) (y z : List ℝ),
    (∀ row ∈ M, row.length = v.length) → M.length = u.length →
    qf (addOuter c v M u) y z = qf M y z + c * dotR u z * dotR v y
  | [], [], _, _, _, _ => by simp [addOuter, qf, dotR]
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, _, [], _, _ => by simp [addOuter, qf, dotR]
  | row :: M, ui :: us, y, z :: zs, hr, h => by
    simp only [List.length_cons, add_left_inj] at h
    have h1 := dotR_rowAdd (c * ui) row v y (hr row List.mem_cons_self)
    have h2 := qf_addOuter c v M us y zs (fun r hr' => hr r (List.mem_cons_of_mem _ hr')) h
    simp only [addOuter, qf, dotR]
    rw [h1, h2]; push_cast; ring

theorem shape_addOuter (c : ℤ) (v : List ℤ) : ∀ (M : List (List ℤ)) (u : List ℤ),
    (∀ row ∈ M, row.length = v.length) → M.length = u.length →
    (∀ row ∈ addOuter c v M u, row.length = v.length) ∧ (addOuter c v M u).length = M.length
  | [], _, _, _ => by simp [addOuter]
  | _ :: _, [], _, h => by simp at h
  | row :: M, ui :: us, hr, h => by
    simp only [List.length_cons, add_left_inj] at h
    obtain ⟨ih1, ih2⟩ := shape_addOuter c v M us (fun r hr' => hr r (List.mem_cons_of_mem _ hr')) h
    refine ⟨fun r hr' => ?_, ?_⟩
    · simp only [addOuter, List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · rw [length_rowAdd _ _ _ (hr _ List.mem_cons_self)]; exact hr _ List.mem_cons_self
      · exact ih1 r hr'
    · simp only [addOuter, List.length_cons, ih2]

/-- `M₀ + ∑_t c_t · vec(a_t, b_t) vec(c_t, d_t)ᵀ` over terms `t = (c_t, a_t, b_t, c_t', d_t)`. -/
def hMat (vec : ℕ → ℕ → List ℤ) (M₀ : List (List ℤ)) : List (ℤ × ℕ × ℕ × ℕ × ℕ) → List (List ℤ)
  | [] => M₀
  | t :: ts => addOuter t.1 (vec t.2.2.2.1 t.2.2.2.2) (hMat vec M₀ ts) (vec t.2.1 t.2.2.1)

/-- `∑_t c_t · q(a_t, b_t) q(c_t, d_t)`. -/
def hSum (q : ℕ → ℕ → ℝ) : List (ℤ × ℕ × ℕ × ℕ × ℕ) → ℝ
  | [] => 0
  | t :: ts => t.1 * (q t.2.1 t.2.2.1 * q t.2.2.2.1 t.2.2.2.2) + hSum q ts

theorem qf_hMat (vec : ℕ → ℕ → List ℤ) (M₀ : List (List ℤ)) (n : ℕ) (hvec : ∀ a b, (vec a b).length = n)
    (hM₀ : (∀ row ∈ M₀, row.length = n) ∧ M₀.length = n) (y : List ℝ) :
    ∀ ts : List (ℤ × ℕ × ℕ × ℕ × ℕ),
      ((∀ row ∈ hMat vec M₀ ts, row.length = n) ∧ (hMat vec M₀ ts).length = n) ∧
      qf (hMat vec M₀ ts) y y = qf M₀ y y + hSum (fun a b => dotR (vec a b) y) ts
  | [] => ⟨hM₀, by simp [hMat, hSum]⟩
  | t :: ts => by
    obtain ⟨⟨hr, hl⟩, hq⟩ := qf_hMat vec M₀ n hvec hM₀ y ts
    have hr' : ∀ row ∈ hMat vec M₀ ts, row.length = (vec t.2.2.2.1 t.2.2.2.2).length := by
      intro row h; rw [hr row h, hvec]
    have hl' : (hMat vec M₀ ts).length = (vec t.2.1 t.2.2.1).length := by rw [hl, hvec]
    obtain ⟨hs1, hs2⟩ := shape_addOuter t.1 _ _ _ hr' hl'
    refine ⟨⟨fun row h => ?_, ?_⟩, ?_⟩
    · rw [hs1 row h, hvec]
    · simp only [hMat]; rw [hs2, hl]
    · simp only [hMat, hSum]
      rw [qf_addOuter t.1 _ _ _ y y hr' hl', hq]; ring

theorem hSum_eq_handEval (gv : ℕ → ℝ) : ∀ ts : List (ℤ × ℕ × ℕ × ℕ × ℕ),
    hSum (fun a b => gv a * gv b) ts = handEval gv ts
  | [] => rfl
  | t :: ts => by simp only [hSum, handEval, hSum_eq_handEval gv ts]

/-- Coefficients of `(∑_i α_i x_i)(∑_j β_j x_j)` on the monomials `x_a x_b`, `(a, b) ∈ pairs`. -/
def quadVec (pairs : List (ℕ × ℕ)) (α β : List ℤ) : List ℤ :=
  pairs.map fun ab => if ab.1 = ab.2 then α.getD ab.1 0 * β.getD ab.1 0
    else α.getD ab.1 0 * β.getD ab.2 0 + α.getD ab.2 0 * β.getD ab.1 0

/-! ### Fraction-free elimination -/

/-- One elimination step on the tail `r` of a row with head `gᵢ`: entries `(p r_j − gᵢ g_j) / q`. -/
def bRow (p q gi : ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _ :: _, [] => []
  | r :: rs, gj :: gs => (p * r - gi * gj) / q :: bRow p q gi rs gs

/-- Equal lengths and exact divisibility in `bRow`. -/
def bRowOK (p q gi : ℤ) : List ℤ → List ℤ → Bool
  | [], [] => true
  | r :: rs, gj :: gs => decide ((p * r - gi * gj) % q = 0) && bRowOK p q gi rs gs
  | _, _ => false

/-- The next matrix of the elimination. -/
def bNext (p q : ℤ) (g : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | row :: rows => bRow p q (row.headD 0) row.tail g :: bNext p q g rows

/-- `bRowOK` for every row. -/
def bStepOK (p q : ℤ) (g : List ℤ) : List (List ℤ) → Bool
  | [] => true
  | row :: rows => bRowOK p q (row.headD 0) row.tail g && bStepOK p q g rows

/-- Fraction-free symmetric elimination with positive pivots (fuel `n`, previous pivot `q`). -/
def bareiss : ℕ → ℤ → List (List ℤ) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | _ + 1, _, [] :: _ => false
  | n + 1, q, (p :: g) :: rows =>
    decide (0 < p) && decide (rows.map (fun r => r.headD 0) = g) && bStepOK p q g rows &&
      bareiss n p (bNext p q g rows)

theorem dotR_cons_right (row : List ℤ) (y₀ : ℝ) (ys : List ℝ) :
    dotR row (y₀ :: ys) = row.headD 0 * y₀ + dotR row.tail ys := by
  cases row with
  | nil => simp [dotR]
  | cons c cs => simp [dotR]

theorem qf_cons_right : ∀ (rows : List (List ℤ)) (y₀ : ℝ) (ys z : List ℝ),
    qf rows (y₀ :: ys) z = y₀ * dotR (rows.map fun r => r.headD 0) z + qf (rows.map List.tail) ys z
  | [], _, _, _ => by simp [qf, dotR]
  | _ :: _, _, _, [] => by simp [qf, dotR]
  | row :: rows, y₀, ys, z :: zs => by
    simp only [qf, List.map_cons, dotR]
    rw [dotR_cons_right row y₀ ys, qf_cons_right rows y₀ ys zs]; ring

theorem bRow_dot (p q gi : ℤ) : ∀ (r g : List ℤ) (z : List ℝ), bRowOK p q gi r g = true →
    (q : ℝ) * dotR (bRow p q gi r g) z = p * dotR r z - gi * dotR g z
  | [], [], _, _ => by simp [bRow, dotR]
  | [], _ :: _, _, h => by simp [bRowOK] at h
  | _ :: _, [], _, h => by simp [bRowOK] at h
  | _ :: _, _ :: _, [], _ => by simp [bRow, dotR]
  | r :: rs, gj :: gs, z :: zs, h => by
    simp only [bRowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd : q * ((p * r - gi * gj) / q) = p * r - gi * gj :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.1)
    have hd' : (q : ℝ) * (((p * r - gi * gj) / q : ℤ) : ℝ) = p * r - gi * gj := by exact_mod_cast hd
    have ih := bRow_dot p q gi rs gs zs h.2
    simp only [bRow, dotR]
    linear_combination z * hd' + ih

theorem bNext_qf (p q : ℤ) (g : List ℤ) : ∀ (rows : List (List ℤ)) (y z : List ℝ),
    bStepOK p q g rows = true →
    (q : ℝ) * qf (bNext p q g rows) y z =
      p * qf (rows.map List.tail) y z - dotR (rows.map fun r => r.headD 0) z * dotR g y
  | [], _, _, _ => by simp [bNext, qf, dotR]
  | _ :: _, _, [], _ => by simp [bNext, qf, dotR]
  | row :: rows, y, z :: zs, h => by
    simp only [bStepOK, Bool.and_eq_true] at h
    have h1 := bRow_dot p q _ _ _ y h.1
    have h2 := bNext_qf p q g rows y zs h.2
    simp only [bNext, qf, List.map_cons, dotR]
    linear_combination z * h1 + h2

theorem qf_nonneg_of_bareiss : ∀ (n : ℕ) (q : ℤ) (G : List (List ℤ)), 0 < q → bareiss n q G = true →
    ∀ y : List ℝ, 0 ≤ qf G y y
  | _, _, [], _, _, y => by simp [qf]
  | 0, _, _ :: _, _, h, _ => by simp [bareiss] at h
  | _ + 1, _, [] :: _, _, h, _ => by simp [bareiss] at h
  | _ + 1, _, (_ :: _) :: _, _, _, [] => by simp [qf]
  | n + 1, q, (p :: g) :: rows, hq, h, y₀ :: ys => by
    simp only [bareiss, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hcol⟩, hstep⟩, hrec⟩ := h
    have ih := qf_nonneg_of_bareiss n p (bNext p q g rows) hp hrec ys
    have hN := bNext_qf p q g rows ys ys hstep
    rw [hcol] at hN
    have hQ : qf ((p :: g) :: rows) (y₀ :: ys) (y₀ :: ys) =
        y₀ * (p * y₀ + dotR g ys) + (y₀ * dotR g ys + qf (rows.map List.tail) ys ys) := by
      simp only [qf, dotR]
      rw [qf_cons_right, hcol]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have key : (p : ℝ) * qf ((p :: g) :: rows) (y₀ :: ys) (y₀ :: ys) =
        (p * y₀ + dotR g ys) ^ 2 + q * qf (bNext p q g rows) ys ys := by
      rw [hQ, hN]; ring
    have h2 : 0 ≤ (p : ℝ) * qf ((p :: g) :: rows) (y₀ :: ys) (y₀ :: ys) := by
      rw [key]; positivity
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h2) hp'

end PtolCAT0.SixPtB
