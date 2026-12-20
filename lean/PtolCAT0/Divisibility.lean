import PtolCAT0.Spec7
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Theorem 6.5(1), (3) (divisibility obstructions for Johnson graphs)

* `(k − r) C(n − r, k − r) = C(n − r, k − 1 − r) s` with `s = n − k + 1`, so every term
  `(k − r)/gcd(k − r, C(n − r, k − 1 − r))` of `L(n, k)` divides `s`.
* For a profile `π` with every `(k−1)`-subset clique having `m_c` sets of colour `c`, fix `R` with `|R| = r` and
  double count the pairs `(S, T)`, `R ⊆ S ⊂ T`, `|S| = k − 1`, `|T| = k`, `π(T) = c`:
  `C(n − r, k − 1 − r) m_c = (k − r) |{T ⊇ R : π(T) = c}|`, so every term of `L(n, k)` divides `m_c`.
* With `M = s/L`: a balanced profile of multiples of `L` exists iff `M ≥ 2` (split `M = ⌊M/3⌋ + ⌊(M+1)/3⌋ +
  ⌊(M+2)/3⌋`).
* If `p^e ∣ s ∣ lcm(1, …, k)` (`e ≥ 1`), then `p^e ≤ k`, and for `r = k − p^e` Lucas's theorem gives
  `C(s + p^e − 1, p^e − 1) ≡ 1 (mod p)`, so the `r`-th term of `L(s + k − 1, k)` is `p^e`; hence `s ∣ L`.
-/

namespace PtolCAT0

open Finset

namespace Divis

theorem div_gcd_dvd {a b c : ℕ} (ha : 0 < a) (h : a ∣ b * c) : a / Nat.gcd a b ∣ c := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have h1 : a / Nat.gcd a b ∣ b * c / Nat.gcd a b := Nat.div_dvd_div (Nat.gcd_dvd_left a b) h
  rw [Nat.mul_div_right_comm (Nat.gcd_dvd_right a b)] at h1
  exact hcop.dvd_of_dvd_mul_left h1

theorem choose_id {n k r : ℕ} (hrk : r + 1 ≤ k) (hkn : k ≤ n) :
    (k - r) * Nat.choose (n - r) (k - r) = Nat.choose (n - r) (k - 1 - r) * (n - k + 1) := by
  have h := Nat.choose_succ_right_eq (n - r) (k - 1 - r)
  have e1 : k - 1 - r + 1 = k - r := by omega
  have e2 : n - r - (k - 1 - r) = n - k + 1 := by omega
  rw [e1, e2] at h
  rw [mul_comm]
  exact h

/-- `L(n, k) ∣ n − k + 1`. -/
theorem lcmL_dvd {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) : lcmL n k ∣ n - k + 1 := by
  unfold lcmL
  refine Finset.lcm_dvd fun r hr => ?_
  rw [Finset.mem_range] at hr
  exact div_gcd_dvd (by omega) ⟨Nat.choose (n - r) (k - r), (choose_id (by omega) (by omega)).symm⟩

/-- The double count over `R ⊆ S ⊂ T`. -/
theorem term_dvd_m {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    {π : {T : Finset (Fin n) // T.card = k} → Fin 3} {m : Fin 3 → ℕ} (hprof : JohnsonProfile n k π m)
    (c : Fin 3) {r : ℕ} (hr : r + 1 < k) : (k - r) ∣ Nat.choose (n - r) (k - 1 - r) * m c := by
  obtain ⟨R, -, hR⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  let Sset : Finset (Finset (Fin n)) := univ.filter fun S => R ⊆ S ∧ S.card = k - 1
  let Tset : Finset {T : Finset (Fin n) // T.card = k} := univ.filter fun T => R ⊆ T.1 ∧ π T = c
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun (S : Finset (Fin n)) (T : {T : Finset (Fin n) // T.card = k}) => S ⊆ T.1) (s := Sset) (t := Tset)
  have hA : ∀ S ∈ Sset, (Tset.bipartiteAbove (fun S (T : {T : Finset (Fin n) // T.card = k}) => S ⊆ T.1)
      S).card = m c := by
    intro S hS
    obtain ⟨hRS, hScard⟩ := (Finset.mem_filter.mp hS).2
    rw [← hprof S hScard c]
    congr 1
    ext T
    simp only [Finset.mem_bipartiteAbove, Tset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, hc⟩, hST⟩
      exact ⟨hST, hc⟩
    · rintro ⟨hST, hc⟩
      exact ⟨⟨hRS.trans hST, hc⟩, hST⟩
  have hB : ∀ T ∈ Tset, (Sset.bipartiteBelow (fun S (T : {T : Finset (Fin n) // T.card = k}) => S ⊆ T.1)
      T).card = k - r := by
    intro T hT
    have hRT := (Finset.mem_filter.mp hT).2.1
    have hTc := T.2
    have hcard : (T.1 \ R).card = k - r := by rw [Finset.card_sdiff_of_subset hRT, hTc, hR]
    rw [← hcard]
    symm
    refine Finset.card_bij (fun x _ => T.1.erase x) (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun S hS => ?_)
    · obtain ⟨hxT, hxR⟩ := Finset.mem_sdiff.mp hx
      rw [Finset.mem_bipartiteBelow]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => Finset.mem_erase.mpr
        ⟨fun h => hxR (h ▸ hy), hRT hy⟩, ?_⟩, Finset.erase_subset x T.1⟩
      rw [Finset.card_erase_of_mem hxT, hTc]
    · by_contra hne
      have hxT := (Finset.mem_sdiff.mp hx).1
      have hmem : x ∈ T.1.erase y := Finset.mem_erase.mpr ⟨hne, hxT⟩
      rw [← hxy] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    · rw [Finset.mem_bipartiteBelow] at hS
      obtain ⟨hS', hST⟩ := hS
      obtain ⟨hRS, hSc⟩ := (Finset.mem_filter.mp hS').2
      have hd : (T.1 \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hST, hTc, hSc]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd
      have hxTS : x ∈ T.1 \ S := by rw [hx]; exact Finset.mem_singleton_self x
      obtain ⟨hxT, hxS⟩ := Finset.mem_sdiff.mp hxTS
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hxT, fun h => hxS (hRS h)⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
        by_contra hyS
        have hy' : y ∈ T.1 \ S := Finset.mem_sdiff.mpr ⟨hyT, hyS⟩
        rw [hx, Finset.mem_singleton] at hy'
        exact hyx hy'
      · rw [Finset.card_erase_of_mem hxT, hTc, hSc]
  have hS : Sset.card = Nat.choose (n - r) (k - 1 - r) := by
    have e : ((univ : Finset (Fin n)) \ R).card = n - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin, hR]
    rw [← e, ← Finset.card_powersetCard]
    refine Finset.card_bij' (fun S _ => S \ R) (fun U _ => R ∪ U) (fun S hS => ?_) (fun U hU => ?_)
      (fun S hS => ?_) (fun U hU => ?_)
    · obtain ⟨hRS, hSc⟩ := (Finset.mem_filter.mp hS).2
      rw [Finset.mem_powersetCard]
      exact ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩,
        by rw [Finset.card_sdiff_of_subset hRS, hSc, hR]⟩
    · rw [Finset.mem_powersetCard] at hU
      have hdisj : Disjoint R U := Finset.disjoint_of_subset_right hU.1 Finset.disjoint_sdiff
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.subset_union_left, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hR, hU.2]
      omega
    · exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2.1
    · rw [Finset.mem_powersetCard] at hU
      exact Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hU.1 Finset.disjoint_sdiff)
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, hS] at hdc
  exact ⟨Tset.card, by rw [hdc, mul_comm]⟩

/-- A balanced profile of multiples of `L ∣ s` exists iff `L ≠ s`. -/
theorem balanced_iff {L s : ℕ} (hLs : L ∣ s) (hs : 0 < s) :
    (¬ ∃ m : Fin 3 → ℕ, ∑ c, m c = s ∧ (∀ c, m c ≤ s / 2) ∧ ∀ c, L ∣ m c) ↔ L = s := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨M, rfl⟩ := hLs
    have hM0 : M ≠ 0 := by rintro rfl; simp at hs
    have hM1 : M ≠ 1 := by rintro rfl; exact hne (mul_one L).symm
    have hM2 : 2 ≤ M := by omega
    apply h
    refine ⟨fun c => L * ((M + c.val) / 3), ?_, fun c => ?_, fun c => Dvd.intro _ rfl⟩
    · rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
      rw [← mul_add, ← mul_add]
      congr 1
      omega
    · rw [Nat.le_div_iff_mul_le two_pos, mul_assoc]
      exact Nat.mul_le_mul_left L (by have := c.isLt; omega)
  · rintro rfl ⟨m, hsum, hle, hdvd⟩
    have hz : ∀ c, m c = 0 := fun c => Nat.eq_zero_of_dvd_of_lt (hdvd c) (by have := hle c; omega)
    simp [hz] at hsum
    omega

/-- `a b − 1 = (a − 1) + a (b − 1)` for `a, b ≥ 1`. -/
theorem mul_sub_one' {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a * b - 1 = (a - 1) + a * (b - 1) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e : (a' + 1) * (b' + 1) = (a' + (a' + 1) * b') + 1 := by ring
  rw [e, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- `C(p^e t − 1, p^e − 1) ≡ 1 (mod p)` for `t ≥ 1` (Lucas's theorem). -/
theorem lucas_aux (p : ℕ) [hp : Fact p.Prime] :
    ∀ e t, 1 ≤ t → Nat.choose (p ^ e * t - 1) (p ^ e - 1) ≡ 1 [MOD p] := by
  intro e
  induction e with
  | zero => intro t _; simp [Nat.ModEq]
  | succ e ih =>
    intro t ht
    have hp2 := hp.out.two_le
    have hpe : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by omega)
    have hpet : 1 ≤ p ^ e * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hn : p ^ (e + 1) * t - 1 = (p - 1) + p * (p ^ e * t - 1) := by
      rw [show p ^ (e + 1) * t = p * (p ^ e * t) by ring]
      exact mul_sub_one' (by omega) hpet
    have hk : p ^ (e + 1) - 1 = (p - 1) + p * (p ^ e - 1) := by
      rw [show p ^ (e + 1) = p * p ^ e by ring]
      exact mul_sub_one' (by omega) hpe
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p ^ (e + 1) * t - 1)
      (k := p ^ (e + 1) - 1) (p := p)
    rw [hn, hk] at hl ⊢
    have hmod : ∀ X : ℕ, ((p - 1) + p * X) % p = p - 1 := fun X => by
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hdiv : ∀ X : ℕ, ((p - 1) + p * X) / p = X := fun X => by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hmod, hmod, hdiv, hdiv, Nat.choose_self, one_mul] at hl
    exact hl.trans (ih t ht)

/-- A prime power dividing `lcm(1, …, k)` is at most `k`. -/
theorem pp_le_of_dvd_lcm {p e k : ℕ} (hp : p.Prime) (he : 1 ≤ e) (h : p ^ e ∣ (Icc 1 k).lcm id) :
    p ^ e ≤ k := by
  have hne : ∀ j ∈ Icc 1 k, id j ≠ 0 := fun j hj => by
    rw [Finset.mem_Icc] at hj
    simp only [id]
    omega
  have hL : (Icc 1 k).lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hne
  have h1 := (hp.pow_dvd_iff_le_factorization hL).mp h
  rw [Finset.factorization_lcm hne] at h1
  obtain ⟨j, hj, hej⟩ := (Finset.le_sup_iff (by rw [Nat.bot_eq_zero]; omega : (⊥ : ℕ) < e)).mp h1
  rw [Finset.mem_Icc] at hj
  simp only [id] at hej
  have h2 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hej
  exact (Nat.le_of_dvd (by omega) h2).trans hj.2

end Divis

open Divis

/-- **Theorem 6.5(1)** (divisibility obstructions). -/
theorem thm_divisibility_1 : stmt_thm_divisibility_1 := by
  intro n k hk hkn
  have hdvd := lcmL_dvd hk hkn
  refine ⟨hdvd, fun π m hprof c => ?_, balanced_iff hdvd (by omega)⟩
  unfold lcmL
  refine Finset.lcm_dvd fun r hr => ?_
  rw [Finset.mem_range] at hr
  exact div_gcd_dvd (by omega) (term_dvd_m hk hkn hprof c (by omega))

/-- **Theorem 6.5(3)**. -/
theorem thm_divisibility_3 : stmt_thm_divisibility_3 := by
  intro k s hk hs hs6
  have h6 : 6 ≤ s := le_of_max_le_left hs6
  have hk1 : k + 1 ≤ s := le_of_max_le_right hs6
  refine ⟨by omega, by omega, ?_⟩
  have hLs := lcmL_dvd (n := s + k - 1) (k := k) (by omega) (by omega)
  have e0 : s + k - 1 - k + 1 = s := by omega
  rw [e0] at hLs
  refine Nat.dvd_antisymm hLs ((Nat.dvd_iff_prime_pow_dvd_dvd (lcmL (s + k - 1) k) s).mpr fun p e hp hpe => ?_)
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have hp2 := hp.two_le
  have hq2 : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hqk : p ^ e ≤ k := pp_le_of_dvd_lcm hp he (hpe.trans hs)
  have hr : k - p ^ e ∈ range (k - 1) := by rw [Finset.mem_range]; omega
  unfold lcmL
  refine dvd_trans ?_ (Finset.dvd_lcm hr)
  have hsq : p ^ e * (s / p ^ e + 1) = s + p ^ e := by rw [mul_add, Nat.mul_div_cancel' hpe, mul_one]
  have e1 : k - (k - p ^ e) = p ^ e := by omega
  have e2 : s + k - 1 - (k - p ^ e) = p ^ e * (s / p ^ e + 1) - 1 := by rw [hsq]; omega
  have e3 : k - 1 - (k - p ^ e) = p ^ e - 1 := by omega
  rw [e1, e2, e3]
  have := Fact.mk hp
  have hluc := lucas_aux p e (s / p ^ e + 1) (Nat.le_add_left 1 _)
  have hndvd : ¬ p ∣ Nat.choose (p ^ e * (s / p ^ e + 1) - 1) (p ^ e - 1) := by
    intro hd
    have h1 : Nat.choose (p ^ e * (s / p ^ e + 1) - 1) (p ^ e - 1) % p = 1 % p := hluc
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt (by omega : 1 < p)] at h1
    exact absurd h1 (by norm_num)
  have hcop : Nat.Coprime (p ^ e) (Nat.choose (p ^ e * (s / p ^ e + 1) - 1) (p ^ e - 1)) :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd)
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.div_one]

end PtolCAT0
