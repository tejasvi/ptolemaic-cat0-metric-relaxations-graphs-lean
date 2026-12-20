import PtolCAT0.Spec3
/-!
# Theorem 2.2(1), the Ptolemaic consequence

Let `d` be a pseudometric with `d(u,v) ≤ √2 d(u',v')` whenever `d(u',v') > 0`. Then `d` is Ptolemaic:
`d(a,b) d(c,e) ≤ d(a,c) d(b,e) + d(a,e) d(b,c)`.

* If the four distances on the right are positive, `d(a,b) d(c,e) ≤ (√2 d(a,c)) (√2 d(b,e)) = 2 d(a,c) d(b,e)` and
  likewise `d(a,b) d(c,e) ≤ 2 d(a,e) d(b,c)`; averaging gives the inequality.
* If one of them vanishes, say `d(x,y) = 0`, then `d(x,·) = d(y,·)` (`dist_eq_of_zero`), and both sides agree.
-/

namespace PtolCAT0

namespace Sqrt2Ptol

/-- Points at distance `0` have the same distances to every point. -/
theorem dist_eq_of_zero {V : Type*} {d : V → V → ℝ} (hd : IsPseudometric d) {x y : V} (hxy : d x y = 0) (z : V) :
    d x z = d y z := by
  have h1 := hd.2.2 x y z
  have h2 := hd.2.2 y x z
  rw [hd.2.1 y x, hxy] at h2
  rw [hxy] at h1
  linarith

theorem nonneg {V : Type*} {d : V → V → ℝ} (hd : IsPseudometric d) (x y : V) : 0 ≤ d x y := by
  have h := hd.2.2 x y x
  rw [hd.1 x, hd.2.1 y x] at h
  linarith

end Sqrt2Ptol

open Sqrt2Ptol in
/-- **Theorem 2.2(1)**, the Ptolemaic consequence: a pseudometric with `d_max ≤ √2 d_min` is Ptolemaic. -/
theorem thm_sqrt2_ptol : stmt_thm_sqrt2_ptol := by
  intro V _ d hd hasp a b c e
  have hs := hd.2.1
  by_cases hac : d a c = 0
  · rw [dist_eq_of_zero hd hac b, dist_eq_of_zero hd hac e, hac, hs c b]
    linarith
  by_cases hbe : d b e = 0
  · have h1 : d a b = d a e := by rw [hs a b, dist_eq_of_zero hd hbe a, hs e a]
    rw [h1, hbe, dist_eq_of_zero hd hbe c, hs e c]
    linarith
  by_cases hae : d a e = 0
  · rw [dist_eq_of_zero hd hae b, dist_eq_of_zero hd hae c, hae, hs e b, hs e c]
    linarith
  by_cases hbc : d b c = 0
  · have h1 : d a b = d a c := by rw [hs a b, dist_eq_of_zero hd hbc a, hs c a]
    rw [h1, ← dist_eq_of_zero hd hbc e, hbc]
    linarith
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 := Real.sqrt_nonneg 2
  have pos : ∀ x y, d x y ≠ 0 → 0 < d x y := fun x y h => lt_of_le_of_ne (nonneg hd x y) (Ne.symm h)
  have p1 := mul_le_mul (hasp a b a c (pos a c hac)) (hasp c e b e (pos b e hbe)) (nonneg hd c e)
    (mul_nonneg hr0 (nonneg hd a c))
  have p2 := mul_le_mul (hasp a b a e (pos a e hae)) (hasp c e b c (pos b c hbc)) (nonneg hd c e)
    (mul_nonneg hr0 (nonneg hd a e))
  have q1 : Real.sqrt 2 * d a c * (Real.sqrt 2 * d b e) = 2 * (d a c * d b e) := by
    rw [show Real.sqrt 2 * d a c * (Real.sqrt 2 * d b e) = Real.sqrt 2 * Real.sqrt 2 * (d a c * d b e) by ring, hr]
  have q2 : Real.sqrt 2 * d a e * (Real.sqrt 2 * d b c) = 2 * (d a e * d b c) := by
    rw [show Real.sqrt 2 * d a e * (Real.sqrt 2 * d b c) = Real.sqrt 2 * Real.sqrt 2 * (d a e * d b c) by ring, hr]
  linarith

end PtolCAT0
