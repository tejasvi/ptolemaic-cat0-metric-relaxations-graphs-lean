import PtolCAT0.SixPtBGlobal

/-!
# Theorem 3.1(3): global linear six-point stability, equality rigidity, division-free bounds

For a six-point Ptolemaic pseudometric whose identity permutation attains `P_min`:
`2 √(S_AA S_BB) ≤ S_AB − (3 − 2√2) P_min`, with the equality characterization for `P_min > 0`, the
division-free bound `P_min ≤ (3 + 2√2) E + |S_AA − S_BB| / √(6√2 − 8)` (`E = S_AB − S_AA − S_BB`) and its
rational upper bound `(204/35) E + (36/25) |S_AA − S_BB|`, strict when `E + |S_AA − S_BB| > 0`; and every
`k33Family t`, `t ∈ [1/√2, √2]`, is a Ptolemaic pseudometric.
-/

namespace PtolCAT0.SixPtB

open Cfg

/-! ### From a six-point function to its configuration -/

/-- The configuration of `d`: `D_ik = d(a_i, b_k)`, `u_k = d(a_i, a_j)`, `v_k = d(b_i, b_j)`. -/
def cfgOf (d : Six → Six → ℝ) : Cfg where
  D00 := d (Sum.inl 0) (Sum.inr 0)
  D01 := d (Sum.inl 0) (Sum.inr 1)
  D02 := d (Sum.inl 0) (Sum.inr 2)
  D10 := d (Sum.inl 1) (Sum.inr 0)
  D11 := d (Sum.inl 1) (Sum.inr 1)
  D12 := d (Sum.inl 1) (Sum.inr 2)
  D20 := d (Sum.inl 2) (Sum.inr 0)
  D21 := d (Sum.inl 2) (Sum.inr 1)
  D22 := d (Sum.inl 2) (Sum.inr 2)
  u0 := d (Sum.inl 1) (Sum.inl 2)
  u1 := d (Sum.inl 0) (Sum.inl 2)
  u2 := d (Sum.inl 0) (Sum.inl 1)
  v0 := d (Sum.inr 1) (Sum.inr 2)
  v1 := d (Sum.inr 0) (Sum.inr 2)
  v2 := d (Sum.inr 0) (Sum.inr 1)

theorem good_of (d : Six → Six → ℝ) (hd : IsPseudometric d) (hp : IsPtolemaic d)
    (hmin : ∀ p, Pperm d 1 ≤ Pperm d p) : (cfgOf d).Good := by
  obtain ⟨h0, hs, ht⟩ := hd
  have nn : ∀ x y, 0 ≤ d x y := fun x y => by
    have := ht x y x
    rw [h0, hs y x] at this
    linarith
  have t1 : ∀ x y z, d x z ≤ d x y + d z y := fun x y z => by
    have := ht x y z
    rwa [hs y z] at this
  have t2 : ∀ x y z, d x z ≤ d y x + d y z := fun x y z => by
    have := ht x y z
    rwa [hs x y] at this
  have e1 := hmin (Equiv.swap 1 2)
  have e2 := hmin (Equiv.swap 0 2)
  have e3 := hmin (Equiv.swap 0 1)
  have e4 := hmin (Equiv.swap 0 1 * Equiv.swap 1 2)
  have e5 := hmin (Equiv.swap 1 2 * Equiv.swap 0 1)
  simp [Pperm, Fin.sum_univ_three, Equiv.swap_apply_def, Equiv.Perm.mul_apply, Dm] at e1 e2 e3 e4 e5
  refine ⟨⟨nn _ _, nn _ _, nn _ _, nn _ _, nn _ _, nn _ _, nn _ _, nn _ _, nn _ _⟩,
    ⟨nn _ _, nn _ _, nn _ _, nn _ _, nn _ _, nn _ _⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Cfg.P, q0, q1, q2, r1, r2, cfgOf]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · exact ⟨t1 _ (Sum.inr 0) _, t1 _ (Sum.inr 1) _, t1 _ (Sum.inr 2) _, t1 _ (Sum.inr 0) _,
      t1 _ (Sum.inr 1) _, t1 _ (Sum.inr 2) _, t1 _ (Sum.inr 0) _, t1 _ (Sum.inr 1) _, t1 _ (Sum.inr 2) _⟩
  · exact ⟨t2 _ (Sum.inl 0) _, t2 _ (Sum.inl 1) _, t2 _ (Sum.inl 2) _, t2 _ (Sum.inl 0) _,
      t2 _ (Sum.inl 1) _, t2 _ (Sum.inl 2) _, t2 _ (Sum.inl 0) _, t2 _ (Sum.inl 1) _, t2 _ (Sum.inl 2) _⟩
  · exact ⟨hp _ _ (Sum.inr 1) (Sum.inr 2), hp _ _ (Sum.inr 0) (Sum.inr 2), hp _ _ (Sum.inr 0) (Sum.inr 1),
      hp _ _ (Sum.inr 1) (Sum.inr 2), hp _ _ (Sum.inr 0) (Sum.inr 2), hp _ _ (Sum.inr 0) (Sum.inr 1),
      hp _ _ (Sum.inr 1) (Sum.inr 2), hp _ _ (Sum.inr 0) (Sum.inr 2), hp _ _ (Sum.inr 0) (Sum.inr 1)⟩

theorem SAB_eq (d : Six → Six → ℝ) : SAB d = (cfgOf d).S := by
  simp only [SAB, Fin.sum_univ_three, Dm, Cfg.S, cfgOf]; ring

theorem SAA_eq (d : Six → Six → ℝ) : SAA d = (cfgOf d).SA := by
  simp only [SAA, Cfg.SA, cfgOf]; ring

theorem SBB_eq (d : Six → Six → ℝ) : SBB d = (cfgOf d).SB := by
  simp only [SBB, Cfg.SB, cfgOf]; ring

theorem P_eq (d : Six → Six → ℝ) : Pperm d 1 = (cfgOf d).P := by
  simp only [Pperm, Fin.sum_univ_three, Equiv.Perm.one_apply, Dm, Cfg.P, cfgOf]

theorem uk_vals (d : Six → Six → ℝ) (hs : ∀ x y, d x y = d y x) :
    uk d 0 = (cfgOf d).u0 ∧ uk d 1 = (cfgOf d).u1 ∧ uk d 2 = (cfgOf d).u2 :=
  ⟨rfl, hs (Sum.inl 2) (Sum.inl 0), rfl⟩

theorem vk_vals (d : Six → Six → ℝ) (hs : ∀ x y, d x y = d y x) :
    vk d 0 = (cfgOf d).v0 ∧ vk d 1 = (cfgOf d).v1 ∧ vk d 2 = (cfgOf d).v2 :=
  ⟨rfl, hs (Sum.inr 2) (Sum.inr 0), rfl⟩

/-! ### The `K_{3,3}`-type family -/

/-- The six-point function with distances `U` on `A`, `V` on `B` and `1` across. -/
def kFam (U V : ℝ) : Six → Six → ℝ
  | Sum.inl i, Sum.inl j => if i = j then 0 else U
  | Sum.inr i, Sum.inr j => if i = j then 0 else V
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1

theorem k33_eq (t : ℝ) : k33Family t = kFam (Real.sqrt 2 * t) (Real.sqrt 2 / t) := by
  funext x y
  rcases x with i | i <;> rcases y with j | j <;> rfl

/-- The side (`true` for `A`, `false` for `B`) of a point. -/
def side : Six → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- The distance between distinct points with given sides. -/
def sv (U V : ℝ) : Bool → Bool → ℝ
  | true, true => U
  | true, false => 1
  | false, true => 1
  | false, false => V

theorem kFam_ne (U V : ℝ) (x y : Six) (h : x ≠ y) : kFam U V x y = sv U V (side x) (side y) := by
  rcases x with i | i <;> rcases y with j | j
  · exact ite_eq_right (fun hij => h (by rw [hij]))
  · rfl
  · rfl
  · exact ite_eq_right (fun hij => h (by rw [hij]))

theorem kFam_self (U V : ℝ) (x : Six) : kFam U V x x = 0 := by
  rcases x with i | i <;> simp [kFam]

theorem kFam_symm (U V : ℝ) (x y : Six) : kFam U V x y = kFam U V y x := by
  rcases x with i | i <;> rcases y with j | j
  · by_cases h : i = j
    · rw [h]
    · rw [kFam_ne U V _ _ (by simpa using h), kFam_ne U V _ _ (by simpa using Ne.symm h)]; rfl
  · rfl
  · rfl
  · by_cases h : i = j
    · rw [h]
    · rw [kFam_ne U V _ _ (by simpa using h), kFam_ne U V _ _ (by simpa using Ne.symm h)]; rfl

theorem kFam_nonneg (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (x y : Six) : 0 ≤ kFam U V x y := by
  by_cases h : x = y
  · rw [h, kFam_self]
  · rw [kFam_ne U V x y h]
    cases side x <;> cases side y <;> simp only [sv] <;> linarith

theorem ptol_coinc {X : Type*} (d : X → X → ℝ) (h0 : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x)
    (hn : ∀ x y, 0 ≤ d x y) (a b c e : X) (h : a = b ∨ a = c ∨ a = e ∨ b = c ∨ b = e ∨ c = e) :
    d a b * d c e ≤ d a c * d b e + d a e * d b c := by
  rcases h with h | h | h | h | h | h
  · rw [h, h0, zero_mul]
    exact add_nonneg (mul_nonneg (hn _ _) (hn _ _)) (mul_nonneg (hn _ _) (hn _ _))
  · rw [h, h0, zero_mul, zero_add, hs b c]
    exact le_of_eq (mul_comm _ _)
  · rw [h, h0, zero_mul, add_zero, hs e b, hs c e]
    exact le_of_eq (mul_comm _ _)
  · rw [h, h0, mul_zero, add_zero]
  · rw [h, h0, mul_zero, zero_add, hs c e]
  · rw [h, h0, mul_zero]
    exact add_nonneg (mul_nonneg (hn _ _) (hn _ _)) (mul_nonneg (hn _ _) (hn _ _))

theorem sv_ptol (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) (hUV : U * V = 2) (p q r w : Bool) :
    sv U V p q * sv U V r w ≤ sv U V p r * sv U V q w + sv U V p w * sv U V q r := by
  have hUU : 0 ≤ U * U := mul_nonneg (by linarith) (by linarith)
  have hVV : 0 ≤ V * V := mul_nonneg (by linarith) (by linarith)
  cases p <;> cases q <;> cases r <;> cases w <;> simp only [sv] <;> linarith

theorem sv_tri (U V : ℝ) (hU1 : 1 ≤ U) (hU2 : U ≤ 2) (hV1 : 1 ≤ V) (hV2 : V ≤ 2) (p q r : Bool) :
    sv U V p r ≤ sv U V p q + sv U V q r := by
  cases p <;> cases q <;> cases r <;> simp only [sv] <;> linarith

theorem kFam_pseudo (U V : ℝ) (hU1 : 1 ≤ U) (hU2 : U ≤ 2) (hV1 : 1 ≤ V) (hV2 : V ≤ 2) :
    IsPseudometric (kFam U V) := by
  have hn := kFam_nonneg U V (by linarith) (by linarith)
  refine ⟨kFam_self U V, kFam_symm U V, fun x y z => ?_⟩
  by_cases hxz : x = z
  · rw [hxz, kFam_self]; exact add_nonneg (hn _ _) (hn _ _)
  by_cases hxy : x = y
  · rw [hxy, kFam_self, zero_add]
  by_cases hyz : y = z
  · rw [hyz, kFam_self, add_zero]
  rw [kFam_ne U V _ _ hxz, kFam_ne U V _ _ hxy, kFam_ne U V _ _ hyz]
  exact sv_tri U V hU1 hU2 hV1 hV2 _ _ _

theorem kFam_ptol (U V : ℝ) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hUV : U * V = 2) : IsPtolemaic (kFam U V) := by
  intro a b c e
  by_cases hc : a = b ∨ a = c ∨ a = e ∨ b = c ∨ b = e ∨ c = e
  · exact ptol_coinc _ (kFam_self U V) (kFam_symm U V) (kFam_nonneg U V (by linarith) (by linarith)) a b c e hc
  · simp only [not_or] at hc
    obtain ⟨hab, hac, hae, hbc, hbe, hce⟩ := hc
    rw [kFam_ne U V _ _ hab, kFam_ne U V _ _ hce, kFam_ne U V _ _ hac, kFam_ne U V _ _ hbe,
      kFam_ne U V _ _ hae, kFam_ne U V _ _ hbc]
    exact sv_ptol U V hU1 hV1 hUV _ _ _ _

theorem k33_facts {t : ℝ} (h1 : 1 / Real.sqrt 2 ≤ t) (h2 : t ≤ Real.sqrt 2) :
    1 ≤ Real.sqrt 2 * t ∧ Real.sqrt 2 * t ≤ 2 ∧ 1 ≤ Real.sqrt 2 / t ∧ Real.sqrt 2 / t ≤ 2 ∧
      Real.sqrt 2 * t * (Real.sqrt 2 / t) = 2 := by
  obtain ⟨hs2, hs1, -⟩ := sqrt2_facts
  have hs0 : 0 < Real.sqrt 2 := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) h1
  have hst : 1 ≤ t * Real.sqrt 2 := (div_le_iff₀ hs0).1 h1
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h2 hs0.le
    linarith
  · rw [le_div_iff₀ ht0]; linarith
  · rw [div_le_iff₀ ht0]
    have := mul_le_mul_of_nonneg_left hst hs0.le
    have e : Real.sqrt 2 * (t * Real.sqrt 2) = 2 * t := by
      rw [mul_comm t, ← mul_assoc, hss]
    linarith
  · calc Real.sqrt 2 * t * (Real.sqrt 2 / t) = (Real.sqrt 2 * Real.sqrt 2) * (t / t) := by ring
      _ = 2 := by rw [hss, div_self ht0.ne', mul_one]

end PtolCAT0.SixPtB

namespace PtolCAT0

open SixPtB

/-- **Theorem 3.1(3)** (`thm:sixpt`, part (3)): the fourth and fifth conjuncts of `stmt_thm_sixpt`. -/
theorem sixpt_part3 :
    (∀ d : Six → Six → ℝ, IsPseudometric d → IsPtolemaic d → (∀ p, Pperm d 1 ≤ Pperm d p) →
      2 * Real.sqrt (SAA d * SBB d) ≤ SAB d - (3 - 2 * Real.sqrt 2) * Pperm d 1 ∧
      (0 < Pperm d 1 →
        (2 * Real.sqrt (SAA d * SBB d) = SAB d - (3 - 2 * Real.sqrt 2) * Pperm d 1 ↔
          ∃ c t : ℝ, 0 < c ∧ 1 / Real.sqrt 2 ≤ t ∧ t ≤ Real.sqrt 2 ∧ (∀ i k, Dm d i k = c) ∧
            ∀ k, uk d k = Real.sqrt 2 * t * c ∧ vk d k = Real.sqrt 2 * c / t)) ∧
      Pperm d 1 ≤ (3 + 2 * Real.sqrt 2) * (SAB d - SAA d - SBB d) +
          |SAA d - SBB d| / Real.sqrt (6 * Real.sqrt 2 - 8) ∧
      (3 + 2 * Real.sqrt 2) * (SAB d - SAA d - SBB d) + |SAA d - SBB d| / Real.sqrt (6 * Real.sqrt 2 - 8) ≤
          204 / 35 * (SAB d - SAA d - SBB d) + 36 / 25 * |SAA d - SBB d| ∧
      (0 < (SAB d - SAA d - SBB d) + |SAA d - SBB d| →
        (3 + 2 * Real.sqrt 2) * (SAB d - SAA d - SBB d) + |SAA d - SBB d| / Real.sqrt (6 * Real.sqrt 2 - 8) <
          204 / 35 * (SAB d - SAA d - SBB d) + 36 / 25 * |SAA d - SBB d|)) ∧
    ∀ t : ℝ, 1 / Real.sqrt 2 ≤ t → t ≤ Real.sqrt 2 →
      IsPseudometric (k33Family t) ∧ IsPtolemaic (k33Family t) := by
  refine ⟨fun d hd hp hmin => ?_, fun t h1 h2 => ?_⟩
  · have hg := good_of d hd hp hmin
    have hs := hd.2.1
    have hE : 0 ≤ (cfgOf d).S - (cfgOf d).SA - (cfgOf d).SB := by linarith [hg.sum_le]
    obtain ⟨hu0, hu1, hu2⟩ := uk_vals d hs
    obtain ⟨hv0, hv1, hv2⟩ := vk_vals d hs
    rw [SAB_eq, SAA_eq, SBB_eq, P_eq]
    refine ⟨hg.global, fun hP => ?_, hg.divfree, (Cfg.compare_bound _ _ hE).1, (Cfg.compare_bound _ _ hE).2⟩
    rw [hg.eq_iff hP]
    constructor
    · rintro ⟨a, t, ha, ht1, ht2, ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩, ⟨e0, e1, e2⟩, ⟨f0, f1, f2⟩⟩
      refine ⟨a, t, ha, ht1, ht2, fun i k => ?_, fun k => ?_⟩
      · fin_cases i <;> fin_cases k <;> assumption
      · fin_cases k
        · exact ⟨hu0.trans e0, hv0.trans f0⟩
        · exact ⟨hu1.trans e1, hv1.trans f1⟩
        · exact ⟨hu2.trans e2, hv2.trans f2⟩
    · rintro ⟨a, t, ha, ht1, ht2, hD, hk⟩
      exact ⟨a, t, ha, ht1, ht2, ⟨hD 0 0, hD 0 1, hD 0 2, hD 1 0, hD 1 1, hD 1 2, hD 2 0, hD 2 1, hD 2 2⟩,
        ⟨hu0.symm.trans (hk 0).1, hu1.symm.trans (hk 1).1, hu2.symm.trans (hk 2).1⟩,
        ⟨hv0.symm.trans (hk 0).2, hv1.symm.trans (hk 1).2, hv2.symm.trans (hk 2).2⟩⟩
  · obtain ⟨hU1, hU2, hV1, hV2, hUV⟩ := k33_facts h1 h2
    rw [k33_eq]
    exact ⟨kFam_pseudo _ _ hU1 hU2 hV1 hV2, kFam_ptol _ _ hU1 hV1 hUV⟩

/-- The statement of `sixpt_part3` is the conjunction of the fourth and fifth conjuncts of `stmt_thm_sixpt`. -/
theorem sixpt_part3_spec (h : stmt_thm_sixpt) : h.2.2.2 = sixpt_part3 := rfl

end PtolCAT0
