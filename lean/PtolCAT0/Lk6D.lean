import PtolCAT0.Lk6B
import PtolCAT0.Lk6C
import PtolCAT0.KKT

/-!
# Lemma 6.10 for the stars `K_0`, `K_1`

Let `d` be a Ptolemaic pseudometric on `E(K_6)` with `Cq(d) ≤ 1`, `D = D_Λ = 75/2 − ∑_E d` and
`σ_x = √δ_x`. The proof, in four steps, for `u = 0`, `v = 1`:
* `kkt_star` (Lemma 3.2(1) at `s = 5`): `δ_x ≥ 0` and `r_x(e) ≤ 5/2 + σ_x`, i.e. `τ(x,e) ≥ 0`.
* Step 1. `unif_bound` (testing `μ = 1_{E(K_6)}/15`): `4 ∑_E d + 4 ∑_{Ē} d ≤ 225`; `eps_total`:
  `∑_{A ∈ T3} ε_A = 4 ∑_{Ē} d − 2 ∑_E d` (each `ε_A ≥ 0`), so `∑_{A ∈ P01} ε_A ≤ 3D` (eq. (lk6-p10)).
* Step 2. `tau_inc`, `tau_all`: `∑_{x ∈ e} τ(x,e) = 75 + 5 ∑ σ − 2 ∑_E d = 5 ∑ σ + 2D` and
  `∑_{(x,e)} τ(x,e) = 225 + 15 ∑ σ − 4 ∑_E d − 4 ∑_{Ē} d`.
* Step 3. `part_step3`: `2|S_AA − S_BB| ≤ 3√(3D) + T(A, E(A)) + T(B, E(B))`; `mult_bound`: summed over `P01`, each
  `τ(x,e)` occurs at most three times if `x ∈ e`, at most once otherwise.
* Step 4. `step4`: `3 (∑_{K_0} f − ∑_{K_1} f) = ∑_{A ∈ P01} (∑_{E(A)} f − ∑_{E(Aᶜ)} f)`; `part_six`: each term is at
  most `(3 + 2√2) ε_A + |S_AA − S_BB|/√(6√2 − 8)` (eq. (sixpt-divfree)).
* `main01`: `|∑_{K_0} f − ∑_{K_1} f| ≤ (9√3 + (25/2)√6)/(3√(6√2 − 8)) √D + (3 + 2√2 + 5/(3√(6√2 − 8))) D`.
-/

namespace PtolCAT0

open Finset

namespace Lk6

variable {d : E6 → E6 → ℝ}

/-- Lemma 3.2(1) for the vertex stars (`s = 5`): `δ_x ≥ 0` and `r_x(w) ≤ 5/2 + √δ_x`. -/
theorem kkt_star (hd : IsPseudometric d) (hcap : capacity d ≤ 1) (x : Fin 6) :
    0 ≤ dstar d x ∧ ∀ w, rr d x w ≤ 5 / 2 + Real.sqrt (dstar d x) := by
  obtain ⟨h0, hup, -, -⟩ := lem_ks_kkt E6 d hd hcap 5 (starK6 x) (by norm_num) (card_star x)
  have hδ : ((5 : ℕ) : ℝ) ^ 2 / 4 - (∑ u ∈ starK6 x, ∑ v ∈ starK6 x, d u v) / 2 = dstar d x := by
    unfold dstar
    norm_num
  rw [hδ] at h0 hup
  refine ⟨h0, fun w => ?_⟩
  have h := hup w
  push_cast at h
  exact h

/-- Step 1: testing the uniform measure on `E(K_6)`. -/
theorem unif_bound (hd : IsPseudometric d) (hcap : capacity d ≤ 1) :
    4 * edgeSum (johnson 6 2) d + 4 * Ebar d ≤ 225 := by
  have hne : (univ : Finset E6).Nonempty := ⟨⟨{0, 1}, by decide⟩, mem_univ _⟩
  have h := KKT.core_zero (d := d) hne
  rw [card_univ_E6, total_split d hd.1] at h
  have h2 : ((15 : ℕ) : ℝ) ^ 2 * capacity d ≤ ((15 : ℕ) : ℝ) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hcap (by positivity)
  push_cast at h h2
  linarith

theorem mul_cnt4 {a b c e : ℕ} {p : Prop} [Decidable p] (t : ℝ)
    (h : a + c + 12 * (if p then 1 else 0) = b + e + 4) :
    (a : ℝ) * t - b * t + (c * t - e * t) = 4 * t - 12 * (if p then t else 0) := by
  have hc : ((a + c + 12 * (if p then 1 else 0) : ℕ) : ℝ) = ((b + e + 4 : ℕ) : ℝ) := by rw [h]
  by_cases hp : p
  · rw [ite_eq_left hp] at hc ⊢
    push_cast at hc
    linear_combination t * hc
  · rw [ite_eq_right hp] at hc ⊢
    push_cast at hc
    linear_combination t * hc

theorem mul_cnt_le {a b : ℕ} {p : Prop} [Decidable p] {t : ℝ} (ht : 0 ≤ t)
    (h : a + b ≤ 1 + 2 * (if p then 1 else 0)) :
    (a : ℝ) * t + b * t ≤ t + 2 * (if p then t else 0) := by
  have hc : ((a + b : ℕ) : ℝ) ≤ ((1 + 2 * (if p then 1 else 0) : ℕ) : ℝ) := by exact_mod_cast h
  by_cases hp : p
  · rw [ite_eq_left hp] at hc ⊢
    push_cast at hc
    nlinarith
  · rw [ite_eq_right hp] at hc ⊢
    push_cast at hc
    nlinarith

theorem mul_cnt_eq {a b : ℕ} {p q : Prop} [Decidable p] [Decidable q] (t : ℝ)
    (h : a + 3 * (if q then 1 else 0) = b + 3 * (if p then 1 else 0)) :
    (a : ℝ) * t - b * t = 3 * ((if p then t else 0) - (if q then t else 0)) := by
  have hc : ((a + 3 * (if q then 1 else 0) : ℕ) : ℝ) = ((b + 3 * (if p then 1 else 0) : ℕ) : ℝ) := by rw [h]
  by_cases hp : p <;> by_cases hq : q
  · rw [ite_eq_left hp, ite_eq_left hq] at hc
    rw [ite_eq_left hp, ite_eq_left hq]
    push_cast at hc
    linear_combination t * hc
  · rw [ite_eq_left hp, ite_eq_right hq] at hc
    rw [ite_eq_left hp, ite_eq_right hq]
    push_cast at hc
    linear_combination t * hc
  · rw [ite_eq_right hp, ite_eq_left hq] at hc
    rw [ite_eq_right hp, ite_eq_left hq]
    push_cast at hc
    linear_combination t * hc
  · rw [ite_eq_right hp, ite_eq_right hq] at hc
    rw [ite_eq_right hp, ite_eq_right hq]
    push_cast at hc
    linear_combination t * hc

/-- Eq. (lk6-p10), the identity: `∑_{A ∈ T3} ε_A = 4 ∑_{Ē} d − 2 ∑_E d`. -/
theorem eps_total (hd : IsPseudometric d) :
    ∑ A ∈ T3, eps d A = 4 * Ebar d - 2 * edgeSum (johnson 6 2) d := by
  have h4 : ∀ A, 4 * eps d A = (∑ x ∈ Aᶜ, ∑ e ∈ EA A, rr d x e - ∑ x ∈ A, ∑ e ∈ EA A, rr d x e) +
      (∑ x ∈ A, ∑ e ∈ EA Aᶜ, rr d x e - ∑ x ∈ Aᶜ, ∑ e ∈ EA Aᶜ, rr d x e) := by
    intro A
    have h1 := part_ident d hd A
    have h2 := part_ident d hd Aᶜ
    rw [compl_compl, sX_compl d hd] at h2
    unfold eps
    linarith
  have hS : 4 * ∑ A ∈ T3, eps d A =
      ∑ x, ∑ e : E6, (4 * rr d x e - 12 * (if x ∈ e.1 then rr d x e else 0)) := by
    rw [Finset.mul_sum]
    simp only [h4]
    conv_lhs => rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_T_count T3,
      sum_T_count T3, sum_T_count T3, sum_T_count T3]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => mul_cnt4 (rr d x e) (cnt_T3 x e)
  have hI : ∑ x, ∑ e : E6, (if x ∈ e.1 then rr d x e else 0) = 2 * edgeSum (johnson 6 2) d := by
    rw [← rr_inc d hd.1]
    simp only [starK6, Finset.sum_filter]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hS
  rw [rr_total d hd.1, hI] at hS
  linarith

/-- Step 2: `∑_x ∑_{e ∈ K_x} τ(x,e) = 75 + 5 ∑_x σ_x − 2 ∑_E d`. -/
theorem tau_inc (hd0 : ∀ e, d e e = 0) (σ : Fin 6 → ℝ) :
    ∑ x, ∑ e ∈ starK6 x, tau d σ x e = 75 + 5 * ∑ x, σ x - 2 * edgeSum (johnson 6 2) d := by
  have h : ∀ x, ∑ e ∈ starK6 x, tau d σ x e = 5 * (5 / 2 + σ x) - ∑ e ∈ starK6 x, rr d x e := fun x => by
    unfold tau
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_star x, nsmul_eq_mul]
    norm_num
  simp only [h]
  rw [Finset.sum_sub_distrib, rr_inc d hd0, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Step 2: `∑_x ∑_e τ(x,e) = 225 + 15 ∑_x σ_x − 4 ∑_E d − 4 ∑_{Ē} d`. -/
theorem tau_all (hd0 : ∀ e, d e e = 0) (σ : Fin 6 → ℝ) :
    ∑ x, ∑ e, tau d σ x e = 225 + 15 * ∑ x, σ x - (4 * edgeSum (johnson 6 2) d + 4 * Ebar d) := by
  have h : ∀ x, ∑ e, tau d σ x e = 15 * (5 / 2 + σ x) - ∑ e, rr d x e := fun x => by
    unfold tau
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ_E6, nsmul_eq_mul]
    norm_num
  simp only [h]
  rw [Finset.sum_sub_distrib, rr_total d hd0, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Step 3, the multiplicities over `P01`. -/
theorem mult_bound {σ : Fin 6 → ℝ} (htau : ∀ x e, 0 ≤ tau d σ x e) :
    ∑ A ∈ P01, (Tsum d σ A (EA A) + Tsum d σ Aᶜ (EA Aᶜ)) ≤
      ∑ x, ∑ e, tau d σ x e + 2 * ∑ x, ∑ e ∈ starK6 x, tau d σ x e := by
  rw [Finset.sum_add_distrib]
  unfold Tsum
  rw [sum_T_count P01, sum_T_count P01]
  simp only [starK6, Finset.sum_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => mul_cnt_le (htau x e) (cnt_mult x e)

/-- Step 4: `∑_{A ∈ P01} (∑_{E(A)} f − ∑_{E(Aᶜ)} f) = 3 (∑_{K_0} f − ∑_{K_1} f)`. -/
theorem step4 (g : E6 → ℝ) :
    ∑ A ∈ P01, (∑ e ∈ EA A, g e - ∑ e ∈ EA Aᶜ, g e) = 3 * (∑ e ∈ starK6 0, g e - ∑ e ∈ starK6 1, g e) := by
  rw [Finset.sum_sub_distrib, sum_EA_count P01, sum_EA_count P01, ← Finset.sum_sub_distrib]
  simp only [starK6, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => mul_cnt_eq (g e) (cnt_step4 e)

/-- The six-point bound for the partition `{A, Aᶜ}`: `ε_A ≥ 0` and eq. (sixpt-divfree) for `E(A)`, `E(Aᶜ)`. -/
theorem part_six (hd : IsPseudometric d) (hP : IsPtolemaic d) {g : E6 → ℝ} (hg : ∀ x y, |g x - g y| ≤ d x y)
    {A : Finset (Fin 6)} (hA : (EA A).card = 3) (hB : (EA Aᶜ).card = 3) :
    0 ≤ eps d A ∧ |∑ e ∈ EA A, g e - ∑ e ∈ EA Aᶜ, g e| ≤
      (3 + 2 * Real.sqrt 2) * eps d A + |sIn d A - sIn d Aᶜ| / Real.sqrt (6 * Real.sqrt 2 - 8) := by
  obtain ⟨a, ha⟩ := enum3 hA
  obtain ⟨b, hb⟩ := enum3 hB
  have hIn : sIn d A = s3 d a := by
    unfold sIn
    simp only [ha]
    rw [s3_eq_half hd]
  have hIn' : sIn d Aᶜ = s3 d b := by
    unfold sIn
    simp only [hb]
    rw [s3_eq_half hd]
  have hX : sX d A = sx d a b := by
    unfold sX sx
    simp only [ha, hb]
  obtain ⟨h1, h2⟩ := six_bound hd hP hg a b
  unfold eps
  rw [hIn, hIn', hX, ha g, hb g]
  exact ⟨by linarith, h2⟩

/-- Step 3 for one partition: `2|S_AA − S_BB| ≤ 3M + T(A, E(A)) + T(Aᶜ, E(Aᶜ))` when `∑_A σ, ∑_{Aᶜ} σ ≤ M`. -/
theorem part_step3 (hd : IsPseudometric d) {σ : Fin 6 → ℝ} (hσ0 : ∀ x, 0 ≤ σ x)
    (htau : ∀ x e, 0 ≤ tau d σ x e) {A : Finset (Fin 6)} (hA3 : A.card = 3) (hB3 : Aᶜ.card = 3)
    (hEA : (EA A).card = 3) (hEB : (EA Aᶜ).card = 3) (heps : 0 ≤ eps d A) {M : ℝ}
    (hMa : ∑ x ∈ A, σ x ≤ M) (hMb : ∑ x ∈ Aᶜ, σ x ≤ M) :
    2 * |sIn d A - sIn d Aᶜ| ≤ 3 * M + (Tsum d σ A (EA A) + Tsum d σ Aᶜ (EA Aᶜ)) := by
  have h1 := part_ident d hd A
  have h2 := part_ident d hd Aᶜ
  rw [compl_compl, sX_compl d hd] at h2
  rw [rr_block d σ Aᶜ (EA A), rr_block d σ A (EA A), hA3, hB3, hEA] at h1
  rw [rr_block d σ A (EA Aᶜ), rr_block d σ Aᶜ (EA Aᶜ), hA3, hB3, hEB] at h2
  push_cast at h1 h2
  have t1 := Tsum_nonneg htau Aᶜ (EA A)
  have t2 := Tsum_nonneg htau A (EA Aᶜ)
  have t3 := Tsum_nonneg htau A (EA A)
  have t4 := Tsum_nonneg htau Aᶜ (EA Aᶜ)
  have sa : 0 ≤ ∑ x ∈ A, σ x := Finset.sum_nonneg fun x _ => hσ0 x
  have sb : 0 ≤ ∑ x ∈ Aᶜ, σ x := Finset.sum_nonneg fun x _ => hσ0 x
  unfold eps at heps
  have key : |sIn d A - sIn d Aᶜ| ≤ (3 * M + (Tsum d σ A (EA A) + Tsum d σ Aᶜ (EA Aᶜ))) / 2 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  linarith

theorem card_P01 : P01.card = 6 := by
  decide

/-- **Lemma 6.10 for `u = 0`, `v = 1`.** -/
theorem main01 (hd : IsPseudometric d) (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) {g : E6 → ℝ}
    (hg : ∀ x y, |g x - g y| ≤ d x y) :
    |∑ e ∈ starK6 0, g e - ∑ e ∈ starK6 1, g e| ≤
      1 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8)) * (9 * Real.sqrt 3 + 25 / 2 * Real.sqrt 6) *
          Real.sqrt (75 / 2 - edgeSum (johnson 6 2) d) +
        (3 + 2 * Real.sqrt 2 + 5 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8))) *
          (75 / 2 - edgeSum (johnson 6 2) d) := by
  have hd0 := hd.1
  have hk := kkt_star hd hcap
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 6 → ℝ, ∀ x, σ x = Real.sqrt (dstar d x) := ⟨_, fun _ => rfl⟩
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => by
    rw [hσ]
    exact Real.sqrt_nonneg _
  have htau : ∀ x e, 0 ≤ tau d σ x e := fun x e => by
    unfold tau
    rw [hσ]
    linarith [(hk x).2 e]
  -- `D = D_Λ`
  have hsumδ := sum_dstar d hd0
  have hU := unif_bound hd hcap
  have hT := eps_total hd
  have hinc := tau_inc hd0 σ
  have hall := tau_all hd0 σ
  have hmult := mult_bound htau
  obtain ⟨E, hE⟩ : ∃ E, E = edgeSum (johnson 6 2) d := ⟨_, rfl⟩
  rw [← hE] at hsumδ hU hT hinc hall ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = 75 / 2 - E := ⟨_, rfl⟩
  rw [← hD] at hsumδ ⊢
  have hD0 : 0 ≤ D := by
    rw [← hsumδ]
    exact Finset.sum_nonneg fun x _ => (hk x).1
  -- Cauchy–Schwarz
  have hσU : ∀ U : Finset (Fin 6), ∑ x ∈ U, σ x ≤ Real.sqrt (U.card * D) := fun U => by
    have h1 : ∑ x ∈ U, σ x = ∑ x ∈ U, Real.sqrt (dstar d x) := Finset.sum_congr rfl fun x _ => hσ x
    have h2 := sum_sqrt_le U (dstar d) fun x _ => (hk x).1
    have h3 : ∑ x ∈ U, dstar d x ≤ D := by
      rw [← hsumδ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ U) fun x _ _ => (hk x).1
    rw [h1]
    exact h2.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
  have hs3 : Real.sqrt (3 * D) = Real.sqrt 3 * Real.sqrt D := Real.sqrt_mul (by norm_num) D
  have hs6 : Real.sqrt (6 * D) = Real.sqrt 6 * Real.sqrt D := Real.sqrt_mul (by norm_num) D
  have hσall : ∑ x, σ x ≤ Real.sqrt 6 * Real.sqrt D := by
    have h := hσU univ
    rw [card_univ, Fintype.card_fin] at h
    push_cast at h
    rwa [hs6] at h
  -- Step 1
  have hcT : ∀ A ∈ T3, (EA A).card = 3 ∧ (EA Aᶜ).card = 3 := fun A hA =>
    ⟨(card_T3 A hA).2.2.1, (card_T3 A hA).2.2.2⟩
  have heps : ∀ A ∈ T3, 0 ≤ eps d A := fun A hA => (part_six hd hP hg (hcT A hA).1 (hcT A hA).2).1
  have hT0 : 0 ≤ ∑ A ∈ T3, eps d A := Finset.sum_nonneg heps
  have hP2 : 2 * ∑ A ∈ P01, eps d A ≤ ∑ A ∈ T3, eps d A := by
    have hsub : P01 ∪ P01.image compl ⊆ T3 := union_subset P01_sub P01c_sub
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun A hA _ => heps A hA
    rw [sum_union P01_disj, sum_image fun A _ B _ h => compl_injective h] at h1
    have h2 : ∑ A ∈ P01, eps d Aᶜ = ∑ A ∈ P01, eps d A :=
      Finset.sum_congr rfl fun A _ => eps_compl d hd A
    linarith
  have hepsP : ∑ A ∈ P01, eps d A ≤ 3 * D := by linarith
  -- Step 3
  have hS3 : ∀ A ∈ P01, 2 * |sIn d A - sIn d Aᶜ| ≤
      3 * (Real.sqrt 3 * Real.sqrt D) + (Tsum d σ A (EA A) + Tsum d σ Aᶜ (EA Aᶜ)) := fun A hA => by
    have hA' := P01_sub hA
    obtain ⟨hA3, hB3, hEA, hEB⟩ := card_T3 A hA'
    have hMa := hσU A
    have hMb := hσU Aᶜ
    rw [hA3] at hMa
    rw [hB3] at hMb
    push_cast at hMa hMb
    rw [hs3] at hMa hMb
    exact part_step3 hd hσ0 htau hA3 hB3 hEA hEB (heps A hA') hMa hMb
  have hY : ∑ A ∈ P01, |sIn d A - sIn d Aᶜ| ≤
      (9 * Real.sqrt 3 + 25 / 2 * Real.sqrt 6) * Real.sqrt D + 5 * D := by
    have h1 := Finset.sum_le_sum hS3
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_P01, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  -- Step 4
  have hsixP : ∀ A ∈ P01, |∑ e ∈ EA A, g e - ∑ e ∈ EA Aᶜ, g e| ≤
      (3 + 2 * Real.sqrt 2) * eps d A + |sIn d A - sIn d Aᶜ| / Real.sqrt (6 * Real.sqrt 2 - 8) :=
    fun A hA => (part_six hd hP hg (hcT A (P01_sub hA)).1 (hcT A (P01_sub hA)).2).2
  have e3 : 3 * |∑ e ∈ starK6 0, g e - ∑ e ∈ starK6 1, g e| =
      |∑ A ∈ P01, (∑ e ∈ EA A, g e - ∑ e ∈ EA Aᶜ, g e)| := by
    rw [step4 g, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h5 : |∑ A ∈ P01, (∑ e ∈ EA A, g e - ∑ e ∈ EA Aᶜ, g e)| ≤
      ∑ A ∈ P01, |∑ e ∈ EA A, g e - ∑ e ∈ EA Aᶜ, g e| := Finset.abs_sum_le_sum_abs _ _
  have h6 := Finset.sum_le_sum hsixP
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h6
  set K := Real.sqrt (6 * Real.sqrt 2 - 8) with hKdef
  have h43 : (4 / 3 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by linarith)
  have hKne : K ≠ 0 := hK0.ne'
  have h7 : (3 + 2 * Real.sqrt 2) * ∑ A ∈ P01, eps d A ≤ (3 + 2 * Real.sqrt 2) * (3 * D) :=
    mul_le_mul_of_nonneg_left hepsP (by positivity)
  have h8 := div_le_div_of_nonneg_right hY hK0.le
  have hfin : 1 / (3 * K) * (9 * Real.sqrt 3 + 25 / 2 * Real.sqrt 6) * Real.sqrt D +
      (3 + 2 * Real.sqrt 2 + 5 / (3 * K)) * D =
      ((3 + 2 * Real.sqrt 2) * (3 * D) + ((9 * Real.sqrt 3 + 25 / 2 * Real.sqrt 6) * Real.sqrt D + 5 * D) / K) / 3 := by
    field_simp
    ring
  rw [hfin]
  linarith

end Lk6

end PtolCAT0
