import PtolCAT0.Spec
/-!
# Theorem 3.1 (1), (2): six-point Ptolemaic stability, square-root and rational forms

For a six-point Ptolemaic pseudometric on `A ⊔ B` whose identity permutation attains `P_min`, and
`k ∈ {0,1,2}` with `{i, j} = {0,1,2} ∖ {k}`:
* `Ak_nonneg`, `Ak_le_Bk`: `0 ≤ A_k ≤ B_k` (compare the identity with the transposition `(i j)`);
* `uk_mul_vk_le`: `u_k v_k ≤ D_ii D_jj + D_ij D_ji ≤ (A_k² + B_k²)/4` (Ptolemy on `{a_i, a_j, b_i, b_j}`
  and AM–GM);
* `sum_Bk`, `sum_Ak`: `∑ B_k = S_AB − P_min`, `∑ A_k = 2 P_min`.

Part (1) (`sixpt_part1`): `√(a² + b²) ≤ b + (√2 − 1) a` for `0 ≤ a ≤ b` gives
`2 ∑ √(u_k v_k) ≤ S_AB − (3 − 2√2) P_min`, and `S_AA + S_BB − 2 ∑ √(u_k v_k) = ∑ (√u_k − √v_k)²`.
Equality holds for the `K_{3,3}` metric (`k33_one_eq`), a Ptolemaic pseudometric (`k33_one_ptolemaic`:
its nonzero distances lie in `[1, √2]`, so for four distinct points every product of opposite distances
lies in `[1, 2]`).

Part (2): the triangle inequality gives `u_k, v_k ≤ (A_k + B_k)/2`, hence
`u_k + v_k ≤ B_k + A_k²/(A_k + B_k)` (`uk_add_vk_le`) and `sixpt_rat`; `A_k²/(A_k + B_k) ≤ A_k/2` gives
`S_AA + S_BB ≤ S_AB`. For the `c₂` bound (`sixpt_c2`), `A_k = P_min − D_kk` and
`A_k²/(A_k + B_k) ≤ A_k g(c_k)` with `g(c) = P_min/(P_min + c)` if `c > P_min` and `g(c) = 1/2`
otherwise, where `c_k = D_kk + B_k`; then `P_min − ∑ A_k g(c_k) = ∑_m D_mm (1 − g(c_k) − g(c_l))`
(`{k, l} = {0,1,2} ∖ {m}`), and each coefficient is at least the stated minimum. If `P_max ≤ S_AB/2` and
`0 < P_min < S_AB/4`, every coefficient is positive (`sixpt_strict`).
-/

namespace PtolCAT0

open Finset

namespace SixPtA

variable {d : Six → Six → ℝ}

/-! ### Elementary facts -/

theorem dist_nonneg (hd : IsPseudometric d) (x y : Six) : 0 ≤ d x y := by
  have h := hd.2.2 x y x
  rw [hd.1 x, hd.2.1 y x] at h
  linarith

theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem one_le_sqrt_two : 1 ≤ Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

variable (d) in
theorem Pperm_one : Pperm d 1 = Dm d 0 0 + Dm d 1 1 + Dm d 2 2 := by
  simp [Pperm, Fin.sum_univ_three]

variable (d) in
theorem Ak_add_Dkk (k : Fin 3) : Ak d k + Dm d k k = Pperm d 1 := by
  rw [Pperm_one]
  fin_cases k <;> simp [Ak] <;> ring

variable (d) in
theorem oddSum_eq_Pperm (k : Fin 3) : oddSum d k = Pperm d (Equiv.swap (k + 1) (k + 2)) := by
  fin_cases k <;> simp [oddSum, Bk, Pperm, Fin.sum_univ_three, Equiv.swap_apply_def] <;> ring

variable (d) in
/-- `∑ A_k = 2 P_min`. -/
theorem sum_Ak : ∑ k, Ak d k = 2 * Pperm d 1 := by
  rw [Pperm_one]
  simp [Ak, Fin.sum_univ_three]
  ring

variable (d) in
/-- `∑ B_k = S_AB − P_min`. -/
theorem sum_Bk : ∑ k, Bk d k = SAB d - Pperm d 1 := by
  rw [Pperm_one]
  simp [Bk, SAB, Fin.sum_univ_three]
  ring

variable (d) in
theorem sum_oddSum : ∑ k, oddSum d k = SAB d := by
  have h := sum_Bk d
  rw [Pperm_one] at h
  simp only [oddSum, Fin.sum_univ_three] at h ⊢
  linarith

theorem SAA_eq_sum_uk (hd : IsPseudometric d) : SAA d = ∑ k, uk d k := by
  simp [SAA, uk, Fin.sum_univ_three, hd.2.1 (Sum.inl 2) (Sum.inl 0)]
  ring

theorem SBB_eq_sum_vk (hd : IsPseudometric d) : SBB d = ∑ k, vk d k := by
  simp [SBB, vk, Fin.sum_univ_three, hd.2.1 (Sum.inr 2) (Sum.inr 0)]
  ring

/-! ### The per-`k` inequalities -/

/-- `0 ≤ A_k`. -/
theorem Ak_nonneg (hd : IsPseudometric d) (k : Fin 3) : 0 ≤ Ak d k :=
  add_nonneg (dist_nonneg hd _ _) (dist_nonneg hd _ _)

/-- `A_k ≤ B_k`: the identity permutation attains `P_min`. -/
theorem Ak_le_Bk (hmin : ∀ p, Pperm d 1 ≤ Pperm d p) (k : Fin 3) : Ak d k ≤ Bk d k := by
  have h := hmin (Equiv.swap (k + 1) (k + 2))
  rw [← oddSum_eq_Pperm, ← Ak_add_Dkk d k, oddSum] at h
  linarith

/-- Ptolemy's inequality on `{a_i, a_j, b_i, b_j}`: `u_k v_k ≤ D_ii D_jj + D_ij D_ji`. -/
theorem uk_mul_vk_le_perm (hP : IsPtolemaic d) (k : Fin 3) :
    uk d k * vk d k ≤ Dm d (k + 1) (k + 1) * Dm d (k + 2) (k + 2) +
      Dm d (k + 1) (k + 2) * Dm d (k + 2) (k + 1) :=
  hP _ _ _ _

/-- **`u_k v_k ≤ (A_k² + B_k²)/4`** (Ptolemy and AM–GM). -/
theorem uk_mul_vk_le (hP : IsPtolemaic d) (k : Fin 3) :
    uk d k * vk d k ≤ (Ak d k ^ 2 + Bk d k ^ 2) / 4 := by
  have h := uk_mul_vk_le_perm hP k
  simp only [Ak, Bk]
  nlinarith [sq_nonneg (Dm d (k + 1) (k + 1) - Dm d (k + 2) (k + 2)),
    sq_nonneg (Dm d (k + 1) (k + 2) - Dm d (k + 2) (k + 1))]

/-- `u_k ≤ (A_k + B_k)/2` (triangle inequality through `b_i` and `b_j`). -/
theorem uk_le (hd : IsPseudometric d) (k : Fin 3) : uk d k ≤ (Ak d k + Bk d k) / 2 := by
  have h1 := hd.2.2 (Sum.inl (k + 1)) (Sum.inr (k + 1)) (Sum.inl (k + 2))
  have h2 := hd.2.2 (Sum.inl (k + 1)) (Sum.inr (k + 2)) (Sum.inl (k + 2))
  rw [hd.2.1 (Sum.inr (k + 1)) (Sum.inl (k + 2))] at h1
  rw [hd.2.1 (Sum.inr (k + 2)) (Sum.inl (k + 2))] at h2
  simp only [uk, Ak, Bk, Dm]
  linarith

/-- `v_k ≤ (A_k + B_k)/2` (triangle inequality through `a_i` and `a_j`). -/
theorem vk_le (hd : IsPseudometric d) (k : Fin 3) : vk d k ≤ (Ak d k + Bk d k) / 2 := by
  have h1 := hd.2.2 (Sum.inr (k + 1)) (Sum.inl (k + 1)) (Sum.inr (k + 2))
  have h2 := hd.2.2 (Sum.inr (k + 1)) (Sum.inl (k + 2)) (Sum.inr (k + 2))
  rw [hd.2.1 (Sum.inr (k + 1)) (Sum.inl (k + 1))] at h1
  rw [hd.2.1 (Sum.inr (k + 1)) (Sum.inl (k + 2))] at h2
  simp only [vk, Ak, Bk, Dm]
  linarith

/-- `u_k + v_k ≤ B_k + A_k²/(A_k + B_k)` (with `0/0 = 0`). -/
theorem uk_add_vk_le (hd : IsPseudometric d) (hP : IsPtolemaic d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p)
    (k : Fin 3) : uk d k + vk d k ≤ Bk d k + Ak d k ^ 2 / (Ak d k + Bk d k) := by
  have hA := Ak_nonneg hd k
  have hAB := Ak_le_Bk hmin k
  have hu := uk_le hd k
  have hv := vk_le hd k
  have hu0 : 0 ≤ uk d k := dist_nonneg hd _ _
  have hv0 : 0 ≤ vk d k := dist_nonneg hd _ _
  have huv := uk_mul_vk_le hP k
  rcases eq_or_lt_of_le (add_nonneg hA (hA.trans hAB)) with h0 | hpos
  · rw [← h0, div_zero]
    linarith
  · have key : (uk d k + vk d k - Bk d k) * (Ak d k + Bk d k) ≤ Ak d k ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
    have := (le_div_iff₀ hpos).mpr key
    linarith

/-- `a²/(a + b) ≤ a/2` for `0 ≤ a ≤ b`. -/
theorem sq_div_le_half {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 / (a + b) ≤ a / 2 := by
  rcases eq_or_lt_of_le (add_nonneg ha (ha.trans hab)) with h0 | hpos
  · rw [← h0, div_zero]
    linarith
  · rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hab)]

/-! ### Part (1) -/

/-- `2 √(u_k v_k) ≤ B_k + (√2 − 1) A_k`, from `√(a² + b²) ≤ b + (√2 − 1) a` for `0 ≤ a ≤ b`. -/
theorem two_sqrt_uv_le (hd : IsPseudometric d) (hP : IsPtolemaic d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p)
    (k : Fin 3) : 2 * Real.sqrt (uk d k * vk d k) ≤ Bk d k + (Real.sqrt 2 - 1) * Ak d k := by
  set A := Ak d k
  set B := Bk d k
  set s := Real.sqrt 2
  have hA : 0 ≤ A := Ak_nonneg hd k
  have hAB : A ≤ B := Ak_le_Bk hmin k
  have hs1 : 1 ≤ s := one_le_sqrt_two
  have hs2 : s ^ 2 = 2 := sqrt_two_sq
  have hint : 0 ≤ (s - 1) * A * (B - A) := mul_nonneg (mul_nonneg (by linarith) hA) (by linarith)
  have hR : 0 ≤ (B + (s - 1) * A) / 2 := by
    have := mul_nonneg (sub_nonneg.mpr hs1) hA
    linarith
  have hsq : uk d k * vk d k ≤ ((B + (s - 1) * A) / 2) ^ 2 := by
    have e : ((B + (s - 1) * A) / 2) ^ 2 =
        (A ^ 2 + B ^ 2) / 4 + (s - 1) * A * (B - A) / 2 + (s ^ 2 - 2) * A ^ 2 / 4 := by ring
    rw [e, hs2]
    linarith [uk_mul_vk_le hP k]
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hR] at h
  linarith

/-- **Theorem 3.1(1)**: `(S_AB − S_AA − S_BB) + ∑_k (√u_k − √v_k)² ≥ (3 − 2√2) P_min`. -/
theorem sixpt_part1 (hd : IsPseudometric d) (hP : IsPtolemaic d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p) :
    (SAB d - SAA d - SBB d) + ∑ k, (Real.sqrt (uk d k) - Real.sqrt (vk d k)) ^ 2 ≥
      (3 - 2 * Real.sqrt 2) * Pperm d 1 := by
  have hsq : ∀ k, (Real.sqrt (uk d k) - Real.sqrt (vk d k)) ^ 2 =
      uk d k + vk d k - 2 * Real.sqrt (uk d k * vk d k) := by
    intro k
    have hu : 0 ≤ uk d k := dist_nonneg hd _ _
    have hv : 0 ≤ vk d k := dist_nonneg hd _ _
    rw [Real.sqrt_mul hu, sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    ring
  simp only [hsq]
  rw [SAA_eq_sum_uk hd, SBB_eq_sum_vk hd]
  have hB := sum_Bk d
  have hA := sum_Ak d
  have h0 := two_sqrt_uv_le hd hP hmin 0
  have h1 := two_sqrt_uv_le hd hP hmin 1
  have h2 := two_sqrt_uv_le hd hP hmin 2
  simp only [Fin.sum_univ_three] at hA hB ⊢
  have hA' : Real.sqrt 2 * (Ak d 0 + Ak d 1 + Ak d 2) = Real.sqrt 2 * (2 * Pperm d 1) := by rw [hA]
  nlinarith

/-! ### Part (2) -/

/-- **Theorem 3.1(2)**, eq. (sixpt-rat): `S_AB − S_AA − S_BB ≥ P_min − ∑_k A_k²/(A_k + B_k)`. -/
theorem sixpt_rat (hd : IsPseudometric d) (hP : IsPtolemaic d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p) :
    SAB d - SAA d - SBB d ≥ Pperm d 1 - ∑ k, Ak d k ^ 2 / (Ak d k + Bk d k) := by
  rw [SAA_eq_sum_uk hd, SBB_eq_sum_vk hd]
  have hB := sum_Bk d
  have h0 := uk_add_vk_le hd hP hmin 0
  have h1 := uk_add_vk_le hd hP hmin 1
  have h2 := uk_add_vk_le hd hP hmin 2
  simp only [Fin.sum_univ_three] at hB ⊢
  linarith

/-- `S_AA + S_BB ≤ S_AB`. -/
theorem sixpt_le (hd : IsPseudometric d) (hP : IsPtolemaic d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p) :
    SAA d + SBB d ≤ SAB d := by
  have h := sixpt_rat hd hP hmin
  have hA := sum_Ak d
  have hk : ∀ k, Ak d k ^ 2 / (Ak d k + Bk d k) ≤ Ak d k / 2 := fun k =>
    sq_div_le_half (Ak_nonneg hd k) (Ak_le_Bk hmin k)
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  simp only [Fin.sum_univ_three] at h hA
  linarith

/-- `g(c) = P/(P + c)` if `P < c`, and `1/2` otherwise. -/
noncomputable def gP (P c : ℝ) : ℝ := if P < c then P / (P + c) else 1 / 2

theorem gP_le_half {P c : ℝ} (hP : 0 ≤ P) : gP P c ≤ 1 / 2 := by
  unfold gP
  split_ifs with h
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · exact le_rfl

theorem gP_lt_half {P c : ℝ} (hP : 0 < P) (hc : P < c) : gP P c < 1 / 2 := by
  unfold gP
  rw [ite_eq_left hc, div_lt_iff₀ (by linarith)]
  linarith

theorem Pperm_one_nonneg (hd : IsPseudometric d) : 0 ≤ Pperm d 1 := by
  rw [Pperm_one]
  have := dist_nonneg hd (Sum.inl 0) (Sum.inr 0)
  have := dist_nonneg hd (Sum.inl 1) (Sum.inr 1)
  have := dist_nonneg hd (Sum.inl 2) (Sum.inr 2)
  simp only [Dm]
  linarith

/-- `A_k²/(A_k + B_k) ≤ A_k g(c_k)` with `c_k = D_kk + B_k`. -/
theorem term_le_g (hd : IsPseudometric d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p) (k : Fin 3) :
    Ak d k ^ 2 / (Ak d k + Bk d k) ≤ Ak d k * gP (Pperm d 1) (oddSum d k) := by
  have hA0 := Ak_nonneg hd k
  have hAB := Ak_le_Bk hmin k
  have hAeq := Ak_add_Dkk d k
  have hx : 0 ≤ Dm d k k := dist_nonneg hd _ _
  unfold gP
  split_ifs with hc
  · have hBeq : Bk d k = oddSum d k - Dm d k k := by unfold oddSum; ring
    have hpos : 0 < Ak d k + Bk d k := by rw [hBeq]; linarith
    have hPc : 0 < Pperm d 1 + oddSum d k := by linarith
    have hfrac : Ak d k * (Pperm d 1 + oddSum d k) ≤ Pperm d 1 * (Ak d k + Bk d k) := by
      rw [hBeq, show Ak d k = Pperm d 1 - Dm d k k by linarith]
      nlinarith [mul_nonneg hx (sub_pos.mpr hc).le]
    have h1 : Ak d k ≤ Pperm d 1 / (Pperm d 1 + oddSum d k) * (Ak d k + Bk d k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hPc]
      linarith
    rw [div_le_iff₀ hpos]
    calc Ak d k ^ 2 = Ak d k * Ak d k := by ring
      _ ≤ Ak d k * (Pperm d 1 / (Pperm d 1 + oddSum d k) * (Ak d k + Bk d k)) :=
          mul_le_mul_of_nonneg_left h1 hA0
      _ = Ak d k * (Pperm d 1 / (Pperm d 1 + oddSum d k)) * (Ak d k + Bk d k) := by ring
  · calc Ak d k ^ 2 / (Ak d k + Bk d k) ≤ Ak d k / 2 := sq_div_le_half hA0 hAB
      _ = Ak d k * (1 / 2) := by ring

/-- `P − ∑_k (P − x_k) g_k = ∑_m x_m (1 − ∑_k g_k + g_m)` when `P = ∑_m x_m`. -/
theorem coeff_identity (x g : Fin 3 → ℝ) (P : ℝ) (hP : P = ∑ m, x m) :
    P - ∑ k, (P - x k) * g k = ∑ m, x m * (1 - ∑ k, g k + g m) := by
  subst hP
  simp only [Fin.sum_univ_three]
  ring

/-- `S_AB − S_AA − S_BB ≥ ∑_m D_mm (1 − ∑_k g(c_k) + g(c_m))`. -/
theorem sixpt_coeff (hd : IsPseudometric d) (hP : IsPtolemaic d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p) :
    ∑ m, Dm d m m * (1 - ∑ k, gP (Pperm d 1) (oddSum d k) + gP (Pperm d 1) (oddSum d m)) ≤
      SAB d - SAA d - SBB d := by
  have hrat := sixpt_rat hd hP hmin
  have hPsum : Pperm d 1 = ∑ m, Dm d m m := by
    rw [Pperm_one]
    simp [Fin.sum_univ_three]
  have hid : Pperm d 1 - ∑ k, (Pperm d 1 - Dm d k k) * gP (Pperm d 1) (oddSum d k) =
      ∑ m, Dm d m m * (1 - ∑ k, gP (Pperm d 1) (oddSum d k) + gP (Pperm d 1) (oddSum d m)) :=
    coeff_identity _ _ _ hPsum
  have hsumT : ∑ k, Ak d k ^ 2 / (Ak d k + Bk d k) ≤
      ∑ k, (Pperm d 1 - Dm d k k) * gP (Pperm d 1) (oddSum d k) :=
    Finset.sum_le_sum fun k _ => by
      rw [show Pperm d 1 - Dm d k k = Ak d k by linarith [Ak_add_Dkk d k]]
      exact term_le_g hd hmin k
  linarith

/-- **Theorem 3.1(2)**, eq. (sixpt-c2). -/
theorem sixpt_c2 (hd : IsPseudometric d) (hP : IsPtolemaic d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p)
    (c₁ c₂ c₃ : ℝ) (hmulti : ({c₁, c₂, c₃} : Multiset ℝ) = {oddSum d 0, oddSum d 1, oddSum d 2})
    (h21 : c₂ ≤ c₁) (_h32 : c₃ ≤ c₂) (hPc : Pperm d 1 < c₂) :
    SAB d - SAA d - SBB d ≥ min ((c₂ - Pperm d 1) / (2 * (c₂ + Pperm d 1)))
      (1 - Pperm d 1 / (Pperm d 1 + c₁) - Pperm d 1 / (Pperm d 1 + c₂)) * Pperm d 1 := by
  have hP0 := Pperm_one_nonneg hd
  have hcoeff := sixpt_coeff hd hP hmin
  set P := Pperm d 1 with hPdef
  have hmem : ∀ m, oddSum d m = c₁ ∨ oddSum d m = c₂ ∨ oddSum d m = c₃ := by
    intro m
    have h : oddSum d m ∈ ({oddSum d 0, oddSum d 1, oddSum d 2} : Multiset ℝ) := by
      fin_cases m <;> simp
    rw [← hmulti] at h
    simpa only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] using h
  have hG : ∑ k, gP P (oddSum d k) = gP P c₁ + gP P c₂ + gP P c₃ := by
    have h := congrArg (fun s : Multiset ℝ => (s.map (gP P)).sum) hmulti
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton] at h
    rw [Fin.sum_univ_three]
    linarith
  have hg1 : gP P c₁ = P / (P + c₁) := by
    unfold gP
    rw [ite_eq_left (lt_of_lt_of_le hPc h21)]
  have hg2 : gP P c₂ = P / (P + c₂) := by
    unfold gP
    rw [ite_eq_left hPc]
  have hg3 : gP P c₃ ≤ 1 / 2 := gP_le_half hP0
  have hgle : P / (P + c₁) ≤ P / (P + c₂) :=
    div_le_div_of_nonneg_left hP0 (by linarith) (by linarith)
  have hX : (c₂ - P) / (2 * (c₂ + P)) = 1 / 2 - P / (P + c₂) := by
    have : c₂ + P ≠ 0 := by linarith
    have : P + c₂ ≠ 0 := by linarith
    field_simp
    ring
  set μ := min ((c₂ - P) / (2 * (c₂ + P))) (1 - P / (P + c₁) - P / (P + c₂)) with hμ
  have hcoef : ∀ m, μ ≤ 1 - ∑ k, gP P (oddSum d k) + gP P (oddSum d m) := by
    intro m
    rw [hG]
    rcases hmem m with h | h | h <;> rw [h]
    · exact (min_le_left _ _).trans (by rw [hX, hg1, hg2]; linarith)
    · exact (min_le_left _ _).trans (by rw [hX, hg1, hg2]; linarith)
    · exact (min_le_right _ _).trans (by rw [hg1, hg2]; linarith)
  have hPsum : P = ∑ m, Dm d m m := by
    rw [hPdef, Pperm_one]
    simp [Fin.sum_univ_three]
  have e1 : ∑ m, Dm d m m * μ = μ * P := by
    rw [← Finset.sum_mul, ← hPsum, mul_comm]
  have hfin : ∑ m, Dm d m m * μ ≤
      ∑ m, Dm d m m * (1 - ∑ k, gP P (oddSum d k) + gP P (oddSum d m)) :=
    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hcoef m) (dist_nonneg hd _ _)
  linarith

/-- **Theorem 3.1(2)**, the consequence: if `P_max ≤ S_AB/2` and `0 < P_min < S_AB/4`, then
`S_AA + S_BB < S_AB`. -/
theorem sixpt_strict (hd : IsPseudometric d) (hP : IsPtolemaic d) (hmin : ∀ p, Pperm d 1 ≤ Pperm d p)
    (hmax : ∀ p, Pperm d p ≤ SAB d / 2) (hpos : 0 < Pperm d 1) (hsmall : Pperm d 1 < SAB d / 4) :
    SAA d + SBB d < SAB d := by
  have hcoeff := sixpt_coeff hd hP hmin
  set P := Pperm d 1 with hPdef
  have ho : ∀ k, oddSum d k ≤ SAB d / 2 := fun k => by
    rw [oddSum_eq_Pperm]
    exact hmax _
  have hsum := sum_oddSum d
  rw [Fin.sum_univ_three] at hsum
  have hpair : ∀ a b c : ℝ, a + b + c = SAB d → c ≤ SAB d / 2 → gP P a + gP P b < 1 := by
    intro a b c habc hc
    by_cases ha : P < a
    · have h1 := gP_lt_half hpos ha
      by_cases hb : P < b
      · linarith [gP_lt_half hpos hb]
      · linarith [gP_le_half (c := b) hpos.le]
    · have hb : P < b := by linarith
      linarith [gP_lt_half hpos hb, gP_le_half (c := a) hpos.le]
  have hc0 : 0 < 1 - gP P (oddSum d 1) - gP P (oddSum d 2) := by
    linarith [hpair (oddSum d 1) (oddSum d 2) (oddSum d 0) (by linarith) (ho 0)]
  have hc1 : 0 < 1 - gP P (oddSum d 0) - gP P (oddSum d 2) := by
    linarith [hpair (oddSum d 0) (oddSum d 2) (oddSum d 1) (by linarith) (ho 1)]
  have hc2 : 0 < 1 - gP P (oddSum d 0) - gP P (oddSum d 1) := by
    linarith [hpair (oddSum d 0) (oddSum d 1) (oddSum d 2) (by linarith) (ho 2)]
  simp only [Fin.sum_univ_three] at hcoeff
  have hx0 : 0 ≤ Dm d 0 0 := dist_nonneg hd _ _
  have hx1 : 0 ≤ Dm d 1 1 := dist_nonneg hd _ _
  have hx2 : 0 ≤ Dm d 2 2 := dist_nonneg hd _ _
  have hP1 : P = Dm d 0 0 + Dm d 1 1 + Dm d 2 2 := Pperm_one d
  have t0 : 0 ≤ Dm d 0 0 * (1 - gP P (oddSum d 1) - gP P (oddSum d 2)) := mul_nonneg hx0 hc0.le
  have t1 : 0 ≤ Dm d 1 1 * (1 - gP P (oddSum d 0) - gP P (oddSum d 2)) := mul_nonneg hx1 hc1.le
  have t2 : 0 ≤ Dm d 2 2 * (1 - gP P (oddSum d 0) - gP P (oddSum d 1)) := mul_nonneg hx2 hc2.le
  have hsome : 0 < Dm d 0 0 * (1 - gP P (oddSum d 1) - gP P (oddSum d 2)) ∨
      0 < Dm d 1 1 * (1 - gP P (oddSum d 0) - gP P (oddSum d 2)) ∨
      0 < Dm d 2 2 * (1 - gP P (oddSum d 0) - gP P (oddSum d 1)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n0, n1, n2⟩ := hcon
    have e0 : Dm d 0 0 = 0 := by
      by_contra h
      exact absurd (mul_pos (lt_of_le_of_ne hx0 (Ne.symm h)) hc0) (not_lt.mpr n0)
    have e1 : Dm d 1 1 = 0 := by
      by_contra h
      exact absurd (mul_pos (lt_of_le_of_ne hx1 (Ne.symm h)) hc1) (not_lt.mpr n1)
    have e2 : Dm d 2 2 = 0 := by
      by_contra h
      exact absurd (mul_pos (lt_of_le_of_ne hx2 (Ne.symm h)) hc2) (not_lt.mpr n2)
    linarith
  rcases hsome with h | h | h <;> nlinarith

/-! ### The `K_{3,3}` metric -/

theorem k33_one_self (x : Six) : k33Family 1 x x = 0 := by
  rcases x with i | i <;> simp [k33Family]

theorem k33_one_vals (x y : Six) (hxy : x ≠ y) :
    1 ≤ k33Family 1 x y ∧ k33Family 1 x y ≤ Real.sqrt 2 := by
  have hs1 := one_le_sqrt_two
  rcases x with i | i <;> rcases y with j | j
  · have hij : i ≠ j := fun h => hxy (by rw [h])
    have e : k33Family 1 (Sum.inl i) (Sum.inl j) = Real.sqrt 2 := by simp [k33Family, hij]
    rw [e]
    exact ⟨hs1, le_rfl⟩
  · exact ⟨le_rfl, hs1⟩
  · exact ⟨le_rfl, hs1⟩
  · have hij : i ≠ j := fun h => hxy (by rw [h])
    have e : k33Family 1 (Sum.inr i) (Sum.inr j) = Real.sqrt 2 := by simp [k33Family, hij]
    rw [e]
    exact ⟨hs1, le_rfl⟩

theorem k33_one_nonneg (x y : Six) : 0 ≤ k33Family 1 x y := by
  by_cases h : x = y
  · rw [h, k33_one_self]
  · linarith [(k33_one_vals x y h).1]

theorem k33_one_symm (x y : Six) : k33Family 1 x y = k33Family 1 y x := by
  rcases x with i | i <;> rcases y with j | j
  · by_cases h : i = j
    · rw [h]
    · simp [k33Family, h, Ne.symm h]
  · rfl
  · rfl
  · by_cases h : i = j
    · rw [h]
    · simp [k33Family, h, Ne.symm h]

theorem k33_one_pseudometric : IsPseudometric (k33Family 1) := by
  refine ⟨k33_one_self, k33_one_symm, fun x y z => ?_⟩
  by_cases hxz : x = z
  · rw [hxz, k33_one_self]
    exact add_nonneg (k33_one_nonneg _ _) (k33_one_nonneg _ _)
  by_cases hxy : x = y
  · rw [hxy, k33_one_self, zero_add]
  by_cases hyz : y = z
  · rw [hyz, k33_one_self, add_zero]
  have h1 := k33_one_vals x z hxz
  have h2 := k33_one_vals x y hxy
  have h3 := k33_one_vals y z hyz
  linarith [sqrt_two_le_two]

/-- Ptolemy's inequality holds for any pseudometric as soon as two of the four points coincide. -/
theorem isPtolemaic_of_distinct {X : Type*} {d : X → X → ℝ} (hd : IsPseudometric d)
    (h : ∀ a b c e, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      d a b * d c e ≤ d a c * d b e + d a e * d b c) : IsPtolemaic d := by
  have h0 : ∀ x y, 0 ≤ d x y := fun x y => by
    have h := hd.2.2 x y x
    rw [hd.1 x, hd.2.1 y x] at h
    linarith
  intro a b c e
  by_cases hab : a = b
  · subst hab
    rw [hd.1, zero_mul]
    exact add_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (mul_nonneg (h0 _ _) (h0 _ _))
  by_cases hce : c = e
  · subst hce
    rw [hd.1, mul_zero]
    exact add_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (mul_nonneg (h0 _ _) (h0 _ _))
  by_cases hac : a = c
  · subst hac
    rw [hd.1, zero_mul, zero_add, hd.2.1 b a, mul_comm]
  by_cases hbe : b = e
  · subst hbe
    rw [hd.1, mul_zero, zero_add, hd.2.1 c b]
  by_cases hae : a = e
  · subst hae
    rw [hd.1, zero_mul, add_zero, hd.2.1 c a, hd.2.1 b a, mul_comm]
  by_cases hbc : b = c
  · subst hbc
    rw [hd.1, mul_zero, add_zero]
  exact h a b c e hab hac hae hbc hbe hce

theorem k33_one_ptolemaic : IsPtolemaic (k33Family 1) := by
  refine isPtolemaic_of_distinct k33_one_pseudometric fun a b c e hab hac hae hbc hbe hce => ?_
  have h1 := k33_one_vals a b hab
  have h2 := k33_one_vals c e hce
  have h3 := k33_one_vals a c hac
  have h4 := k33_one_vals b e hbe
  have h5 := k33_one_vals a e hae
  have h6 := k33_one_vals b c hbc
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have p1 : k33Family 1 a b * k33Family 1 c e ≤ Real.sqrt 2 * Real.sqrt 2 :=
    mul_le_mul h1.2 h2.2 (by linarith) (Real.sqrt_nonneg 2)
  have p2 : 1 ≤ k33Family 1 a c * k33Family 1 b e := one_le_mul_of_one_le_of_one_le h3.1 h4.1
  have p3 : 1 ≤ k33Family 1 a e * k33Family 1 b c := one_le_mul_of_one_le_of_one_le h5.1 h6.1
  linarith

/-- Equality in part (1) for the `K_{3,3}` metric `u_k = v_k = √2`, `D_ij = 1`. -/
theorem k33_one_eq :
    (SAB (k33Family 1) - SAA (k33Family 1) - SBB (k33Family 1)) +
      ∑ k, (Real.sqrt (uk (k33Family 1) k) - Real.sqrt (vk (k33Family 1) k)) ^ 2 =
      (3 - 2 * Real.sqrt 2) * Pperm (k33Family 1) 1 := by
  simp [SAB, SAA, SBB, uk, vk, Pperm, Dm, k33Family]
  ring

end SixPtA

open SixPtA

/-- **Theorem 3.1, parts (1) and (2)** (the first three conjuncts of `stmt_thm_sixpt`). -/
theorem sixpt_part12 :
    (∀ d : Six → Six → ℝ, IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) →
      (SAB d - SAA d - SBB d) + ∑ k, (Real.sqrt (uk d k) - Real.sqrt (vk d k)) ^ 2 ≥
        (3 - 2 * Real.sqrt 2) * Pperm d 1) ∧
    (IsPseudometric (k33Family 1) ∧ IsPtolemaic (k33Family 1) ∧
      (SAB (k33Family 1) - SAA (k33Family 1) - SBB (k33Family 1)) +
        ∑ k, (Real.sqrt (uk (k33Family 1) k) - Real.sqrt (vk (k33Family 1) k)) ^ 2 =
        (3 - 2 * Real.sqrt 2) * Pperm (k33Family 1) 1) ∧
    (∀ d : Six → Six → ℝ, IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) →
      SAB d - SAA d - SBB d ≥ Pperm d 1 - ∑ k, Ak d k ^ 2 / (Ak d k + Bk d k) ∧
      SAA d + SBB d ≤ SAB d ∧
      (∀ c₁ c₂ c₃ : ℝ, ({c₁, c₂, c₃} : Multiset ℝ) = {oddSum d 0, oddSum d 1, oddSum d 2} → c₂ ≤ c₁ →
        c₃ ≤ c₂ → Pperm d 1 < c₂ →
        SAB d - SAA d - SBB d ≥ min ((c₂ - Pperm d 1) / (2 * (c₂ + Pperm d 1)))
          (1 - Pperm d 1 / (Pperm d 1 + c₁) - Pperm d 1 / (Pperm d 1 + c₂)) * Pperm d 1) ∧
      ((∀ p, Pperm d p ≤ SAB d / 2) → 0 < Pperm d 1 → Pperm d 1 < SAB d / 4 → SAA d + SBB d < SAB d)) :=
  ⟨fun _ hd hP hmin => sixpt_part1 hd hP hmin,
    ⟨k33_one_pseudometric, k33_one_ptolemaic, k33_one_eq⟩,
    fun _ hd hP hmin => ⟨sixpt_rat hd hP hmin, sixpt_le hd hP hmin,
      fun c₁ c₂ c₃ hm h21 h32 hPc => sixpt_c2 hd hP hmin c₁ c₂ c₃ hm h21 h32 hPc,
      fun hmax hpos hsmall => sixpt_strict hd hP hmin hmax hpos hsmall⟩⟩

end PtolCAT0
