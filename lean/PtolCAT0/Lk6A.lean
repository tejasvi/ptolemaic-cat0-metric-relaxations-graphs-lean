import Mathlib.Algebra.Order.Chebyshev
import PtolCAT0.SixPtA
import PtolCAT0.SixPtBFinal

/-!
# Lemma 6.10: the six-point input

For a Ptolemaic pseudometric `d` on a set `X`, triples `a, b : Fin 3 → X` and a `1`-Lipschitz function
`g : X → ℝ` (`|g x − g y| ≤ d(x,y)`), put `S_AA = s3 d a`, `S_BB = s3 d b` and `S_AB = sx d a b`.
* `six_bound`: `S_AA + S_BB ≤ S_AB` (Theorem 3.1(2)), and
  `|∑_i g(a_i) − ∑_k g(b_k)| ≤ P_min ≤ (3 + 2√2)(S_AB − S_AA − S_BB) + |S_AA − S_BB|/√(6√2 − 8)`
  (eq. (sixpt-divfree) of Theorem 3.1(3)), after relabelling `b` by a permutation attaining `P_min`.
* `sum_sqrt_le`: `∑_{i ∈ s} √δ_i ≤ √(|s| ∑_{i ∈ s} δ_i)` for `δ ≥ 0` (Cauchy–Schwarz).
-/

namespace PtolCAT0

open Finset

namespace Lk6

variable {X : Type*} {d : X → X → ℝ}

/-- `S_AA = d(a₀,a₁) + d(a₀,a₂) + d(a₁,a₂)`. -/
def s3 (d : X → X → ℝ) (a : Fin 3 → X) : ℝ := d (a 0) (a 1) + d (a 0) (a 2) + d (a 1) (a 2)

/-- `S_AB = ∑_{i,k} d(a_i, b_k)`. -/
def sx (d : X → X → ℝ) (a b : Fin 3 → X) : ℝ := ∑ i, ∑ k, d (a i) (b k)

theorem s3_eq_half (hd : IsPseudometric d) (a : Fin 3 → X) :
    s3 d a = (∑ i, ∑ j, d (a i) (a j)) / 2 := by
  simp only [s3, Fin.sum_univ_three, hd.1]
  rw [hd.2.1 (a 1) (a 0), hd.2.1 (a 2) (a 0), hd.2.1 (a 2) (a 1)]
  ring

theorem s3_perm (hd : IsPseudometric d) (a : Fin 3 → X) (σ : Equiv.Perm (Fin 3)) :
    s3 d (fun k => a (σ k)) = s3 d a := by
  have h : ∑ i, ∑ j, d (a (σ i)) (a (σ j)) = ∑ i, ∑ j, d (a i) (a j) := by
    rw [Equiv.sum_comp σ (fun i => ∑ j, d (a i) (a (σ j)))]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => d (a i) (a j))
  rw [s3_eq_half hd, s3_eq_half hd, ← h]

/-- **The six-point bound**: `S_AA + S_BB ≤ S_AB`, and for `1`-Lipschitz `g`,
`|∑_i g(a_i) − ∑_k g(b_k)| ≤ (3 + 2√2)(S_AB − S_AA − S_BB) + |S_AA − S_BB|/√(6√2 − 8)`. -/
theorem six_bound (hd : IsPseudometric d) (hP : IsPtolemaic d) {g : X → ℝ}
    (hg : ∀ x y, |g x - g y| ≤ d x y) (a b : Fin 3 → X) :
    s3 d a + s3 d b ≤ sx d a b ∧
      |∑ i, g (a i) - ∑ k, g (b k)| ≤ (3 + 2 * Real.sqrt 2) * (sx d a b - s3 d a - s3 d b) +
        |s3 d a - s3 d b| / Real.sqrt (6 * Real.sqrt 2 - 8) := by
  obtain ⟨σ, hσ⟩ := Finite.exists_min (fun p : Equiv.Perm (Fin 3) => ∑ i, d (a i) (b (p i)))
  let f : Six → X := Sum.elim a (fun k => b (σ k))
  let d6 : Six → Six → ℝ := fun x y => d (f x) (f y)
  have hd6 : IsPseudometric d6 := ⟨fun _ => hd.1 _, fun _ _ => hd.2.1 _ _, fun _ _ _ => hd.2.2 _ _ _⟩
  have hP6 : IsPtolemaic d6 := fun _ _ _ _ => hP _ _ _ _
  have hperm : ∀ p : Equiv.Perm (Fin 3), Pperm d6 p = ∑ i, d (a i) (b ((σ * p) i)) := fun p => rfl
  have hmin6 : ∀ p, Pperm d6 1 ≤ Pperm d6 p := fun p => by
    rw [hperm, hperm, mul_one]
    exact hσ (σ * p)
  have hA : SAA d6 = s3 d a := rfl
  have hB : SBB d6 = s3 d b := s3_perm hd b σ
  have hX : SAB d6 = sx d a b := by
    show ∑ i, ∑ k, d (a i) (b (σ k)) = ∑ i, ∑ k, d (a i) (b k)
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun k => d (a i) (b k))
  have hlip : |∑ i, g (a i) - ∑ k, g (b k)| ≤ Pperm d6 1 := by
    have e : ∑ k, g (b k) = ∑ i, g (b (σ i)) := (Equiv.sum_comp σ (fun k => g (b k))).symm
    rw [e, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    show _ ≤ ∑ i, d (a i) (b (σ i))
    exact Finset.sum_le_sum fun i _ => hg _ _
  have h12 := (sixpt_part12.2.2 d6 hd6 hP6 hmin6).2.1
  have h3 := (sixpt_part3.1 d6 hd6 hP6 hmin6).2.2.1
  rw [hA, hB, hX] at h12 h3
  exact ⟨h12, hlip.trans h3⟩

/-- Cauchy–Schwarz: `∑_{i ∈ s} √δ_i ≤ √(|s| ∑_{i ∈ s} δ_i)` for `δ ≥ 0`. -/
theorem sum_sqrt_le {ι : Type*} (s : Finset ι) (δ : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ δ i) :
    ∑ i ∈ s, Real.sqrt (δ i) ≤ Real.sqrt (s.card * ∑ i ∈ s, δ i) := by
  have h : (∑ i ∈ s, Real.sqrt (δ i)) ^ 2 ≤ s.card * ∑ i ∈ s, Real.sqrt (δ i) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have e : ∑ i ∈ s, Real.sqrt (δ i) ^ 2 = ∑ i ∈ s, δ i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (h0 i hi)
  rw [e] at h
  exact Real.le_sqrt_of_sq_le h

end Lk6

end PtolCAT0
