import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Prod

/-!
# A linear `s`-uniform hypergraph of girth `≥ 4` from the Lazebnik–Ustimenko incidence structure `D(3, p)`

Points and lines are triples over `F = ZMod p` (`p` prime); the point `P` lies on the line `ℓ` iff
`ℓ₂ + P₂ = P₁ ℓ₁` and `ℓ₃ + P₃ = P₁ ℓ₂` (`Inc`).

* A line and a first coordinate determine the point (`pt_eq`); a point and a first coordinate determine the line
  (`ln_eq`). Two distinct lines share at most one point (`pt_unique`: `(P₁ − Q₁)(ℓ₁ − m₁) = 0`).
* No three distinct lines pairwise meet in three distinct points (`no_triangle`): the differences of the lines give
  `(x₁ − z₁) U + (y₁ − z₁) W = 0` and `(x₁² − z₁²) U + (y₁² − z₁²) W = 0` with `U = a₁ − b₁`, `W = b₁ − c₁`, so
  `(y₁ − z₁)(y₁ − x₁) W = 0`; the first coordinates of the three points are distinct, hence `W = 0` and two of the
  lines coincide.
* For `C ⊆ F`, the hyperedge of `ℓ` is `{P on ℓ : P₁ − ℓ₁ ∈ C}` (`hedge`): it has `|C|` points (`card_hedge`), and
  every point lies in exactly `|C|` hyperedges (`card_lines_through`).
* `no_balanced_profile`: in a hypergraph with `t` hyperedges of size `s` and all vertex degrees `s`, with
  `gcd(s, t) = 1`, no `π : V → {0, 1, 2}` gives every hyperedge the same profile `(m₀, m₁, m₂)` with `m_c ≤ ⌊s/2⌋`
  (double counting gives `t m_c = s |π⁻¹(c)|`, so `s ∣ m_c`).
-/

namespace PtolCAT0
namespace LUGraph

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Points and lines of `D(3, p)`: triples over `ZMod p`. -/
abbrev Pt (p : ℕ) : Type := ZMod p × ZMod p × ZMod p

/-- The incidence `P ∈ ℓ`: `ℓ₂ + P₂ = P₁ ℓ₁` and `ℓ₃ + P₃ = P₁ ℓ₂`. -/
def Inc (P l : Pt p) : Prop := l.2.1 + P.2.1 = P.1 * l.1 ∧ l.2.2 + P.2.2 = P.1 * l.2.1

instance (P l : Pt p) : Decidable (Inc P l) := inferInstanceAs (Decidable (_ ∧ _))

/-- A line and a first coordinate determine the point. -/
theorem pt_eq {P Q l : Pt p} (hP : Inc P l) (hQ : Inc Q l) (h1 : P.1 = Q.1) : P = Q := by
  obtain ⟨hP2, hP3⟩ := hP
  obtain ⟨hQ2, hQ3⟩ := hQ
  have e2 : P.2.1 = Q.2.1 := by linear_combination hP2 - hQ2 + l.1 * h1
  have e3 : P.2.2 = Q.2.2 := by linear_combination hP3 - hQ3 + l.2.1 * h1
  exact Prod.ext h1 (Prod.ext e2 e3)

/-- A point and a first coordinate determine the line. -/
theorem ln_eq {P l m : Pt p} (hl : Inc P l) (hm : Inc P m) (h1 : l.1 = m.1) : l = m := by
  obtain ⟨hl2, hl3⟩ := hl
  obtain ⟨hm2, hm3⟩ := hm
  have e2 : l.2.1 = m.2.1 := by linear_combination hl2 - hm2 + P.1 * h1
  have e3 : l.2.2 = m.2.2 := by linear_combination hl3 - hm3 + P.1 * e2
  exact Prod.ext h1 (Prod.ext e2 e3)

/-- **Two distinct lines share at most one point.** -/
theorem pt_unique {P Q l m : Pt p} (hl : Inc P l) (hm : Inc P m) (hlQ : Inc Q l) (hmQ : Inc Q m) (hlm : l ≠ m) :
    P = Q := by
  by_contra hPQ
  have h1 : P.1 ≠ Q.1 := fun h => hPQ (pt_eq hl hlQ h)
  have key : (P.1 - Q.1) * (l.1 - m.1) = 0 := by
    linear_combination -hl.1 + hm.1 + hlQ.1 - hmQ.1
  rcases mul_eq_zero.mp key with h | h
  · exact h1 (sub_eq_zero.mp h)
  · exact hlm (ln_eq hl hm (sub_eq_zero.mp h))

/-- **No triangle**: three distinct lines do not pairwise meet in three distinct points. -/
theorem no_triangle {a b c x y z : Pt p} (hbc : b ≠ c) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxa : Inc x a) (hxb : Inc x b) (hyb : Inc y b) (hyc : Inc y c) (hzc : Inc z c) (hza : Inc z a) : False := by
  have hxz1 : x.1 ≠ z.1 := fun h => hxz (pt_eq hxa hza h)
  have hyz1 : y.1 ≠ z.1 := fun h => hyz (pt_eq hyc hzc h)
  have hxy1 : x.1 ≠ y.1 := fun h => hxy (pt_eq hxb hyb h)
  obtain ⟨hxa2, hxa3⟩ := hxa
  obtain ⟨hxb2, hxb3⟩ := hxb
  obtain ⟨hyb2, hyb3⟩ := hyb
  obtain ⟨hyc2, hyc3⟩ := hyc
  obtain ⟨hzc2, hzc3⟩ := hzc
  obtain ⟨hza2, hza3⟩ := hza
  have e2 : (x.1 - z.1) * (a.1 - b.1) + (y.1 - z.1) * (b.1 - c.1) = 0 := by
    linear_combination -(hxa2 - hxb2) - (hyb2 - hyc2) - (hzc2 - hza2)
  have e3 : (x.1 ^ 2 - z.1 ^ 2) * (a.1 - b.1) + (y.1 ^ 2 - z.1 ^ 2) * (b.1 - c.1) = 0 := by
    linear_combination -x.1 * (hxa2 - hxb2) - (hxa3 - hxb3) - y.1 * (hyb2 - hyc2) - (hyb3 - hyc3) -
      z.1 * (hzc2 - hza2) - (hzc3 - hza3)
  have key : (y.1 - z.1) * (y.1 - x.1) * (b.1 - c.1) = 0 := by
    linear_combination e3 - (x.1 + z.1) * e2
  have hW : b.1 - c.1 = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd (sub_eq_zero.mp h') hyz1
      · exact absurd (sub_eq_zero.mp h').symm hxy1
    · exact h
  exact hbc (ln_eq ⟨hyb2, hyb3⟩ ⟨hyc2, hyc3⟩ (sub_eq_zero.mp hW))

/-! ### The hyperedges -/

/-- The point of `ℓ` with first coordinate `x`. -/
def ptOn (l : Pt p) (x : ZMod p) : Pt p := (x, x * l.1 - l.2.1, x * l.2.1 - l.2.2)

theorem inc_ptOn (l : Pt p) (x : ZMod p) : Inc (ptOn l x) l := by
  refine ⟨?_, ?_⟩ <;> simp only [ptOn] <;> ring

/-- The line through `P` with first coordinate `a`. -/
def lnThru (P : Pt p) (a : ZMod p) : Pt p := (a, P.1 * a - P.2.1, P.1 * (P.1 * a - P.2.1) - P.2.2)

theorem inc_lnThru (P : Pt p) (a : ZMod p) : Inc P (lnThru P a) := by
  refine ⟨?_, ?_⟩ <;> simp only [lnThru] <;> ring

/-- The hyperedge `{P on ℓ : P₁ − ℓ₁ ∈ C}`. -/
def hedge (C : Finset (ZMod p)) (l : Pt p) : Finset (Pt p) := C.image fun c => ptOn l (l.1 + c)

theorem mem_hedge {C : Finset (ZMod p)} {l P : Pt p} : P ∈ hedge C l ↔ Inc P l ∧ P.1 - l.1 ∈ C := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
    refine ⟨inc_ptOn l _, ?_⟩
    simp only [ptOn, add_sub_cancel_left]
    exact hc
  · rintro ⟨hP, hc⟩
    refine Finset.mem_image.mpr ⟨P.1 - l.1, hc, ?_⟩
    exact pt_eq (inc_ptOn l _) hP (by simp [ptOn])

theorem card_hedge (C : Finset (ZMod p)) (l : Pt p) : (hedge C l).card = C.card := by
  refine Finset.card_image_of_injective _ fun c c' h => ?_
  have := congrArg Prod.fst h
  simp only [ptOn, add_right_inj] at this
  exact this

/-- Every point lies in exactly `|C|` hyperedges. -/
theorem card_lines_through (C : Finset (ZMod p)) (P : Pt p) :
    (Finset.univ.filter fun l : Pt p => P ∈ hedge C l).card = C.card := by
  have e : (Finset.univ.filter fun l : Pt p => P ∈ hedge C l) = C.image fun c => lnThru P (P.1 - c) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hedge, Finset.mem_image]
    constructor
    · rintro ⟨hl, hc⟩
      refine ⟨P.1 - l.1, hc, ?_⟩
      exact ln_eq (inc_lnThru P _) hl (by simp [lnThru])
    · rintro ⟨c, hc, rfl⟩
      refine ⟨inc_lnThru P _, ?_⟩
      simp only [lnThru, sub_sub_cancel]
      exact hc
  rw [e]
  refine Finset.card_image_of_injective _ fun c c' h => ?_
  have := congrArg Prod.fst h
  simp only [lnThru, sub_right_inj] at this
  exact this

theorem hedge_inter_card {C : Finset (ZMod p)} {l m : Pt p} (hlm : l ≠ m) : (hedge C l ∩ hedge C m).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun P hP Q hQ => ?_
  rw [Finset.mem_inter, mem_hedge, mem_hedge] at hP hQ
  exact pt_unique hP.1.1 hP.2.1 hQ.1.1 hQ.2.1 hlm

theorem card_pt : Fintype.card (Pt p) = p ^ 3 := by
  simp only [Fintype.card_prod, ZMod.card]
  ring

end LUGraph

/-! ### The divisibility obstruction to balanced profiles -/

namespace LUGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Double counting: with all vertex degrees `s`, `∑_a |K_a ∩ Q| = s |Q|`. -/
theorem sum_card_filter {s t : ℕ} (K : Fin t → Finset V) (hdeg : ∀ v, (Finset.univ.filter fun a => v ∈ K a).card = s)
    (q : V → Prop) [DecidablePred q] :
    ∑ a, ((K a).filter q).card = s * (Finset.univ.filter q).card := by
  have h : ∀ a, ((K a).filter q).card = ∑ v ∈ Finset.univ.filter q, if v ∈ K a then 1 else 0 := by
    intro a
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp [and_comm]
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_comm]
  have h2 : ∀ v ∈ Finset.univ.filter q, (∑ a, if v ∈ K a then 1 else 0) = s := by
    intro v _
    rw [Finset.sum_boole, Nat.cast_id]
    exact hdeg v
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **No balanced profile** when `gcd(s, t) = 1` and all degrees are `s`. -/
theorem no_balanced_profile {s t : ℕ} (K : Fin t → Finset V) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hK : ∀ a, (K a).card = s) (hdeg : ∀ v, (Finset.univ.filter fun a => v ∈ K a).card = s)
    (hcop : Nat.Coprime s t) (π : V → Fin 3) (m : Fin 3 → ℕ) (hm : ∀ c, m c ≤ s / 2)
    (hprof : ∀ a c, ((K a).filter fun v => π v = c).card = m c) : False := by
  have hzero : ∀ c, m c = 0 := by
    intro c
    have h1 : ∑ a, ((K a).filter fun v => π v = c).card = t * m c := by
      simp [hprof, Finset.sum_const, Finset.card_univ]
    rw [sum_card_filter K hdeg] at h1
    have hdvd : s ∣ t * m c := ⟨_, h1.symm⟩
    have hdvd' : s ∣ m c := hcop.dvd_of_dvd_mul_left hdvd
    exact Nat.eq_zero_of_dvd_of_lt hdvd' (by have := hm c; omega)
  have hsum : ∑ c, m c = s := by
    rw [← hK ⟨0, ht⟩, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    exact Finset.sum_congr rfl fun c _ => (hprof ⟨0, ht⟩ c).symm
  simp [hzero] at hsum
  omega

end LUGraph
end PtolCAT0
