import PtolCAT0.SpecSts
import PtolCAT0.Lk6A

/-!
# Lemma 6.10: double counting on `E(K_6)`

`E6 = E(K_6)` is the set of `2`-subsets of `[6] = {0, …, 5}`, the vertex set of `Λ(K_6) = J(6,2)`; `d` is a
function on `E6 × E6` with `d(e,e) = 0` (symmetric where stated).
* `adj_iff`: two pairs are adjacent in `J(6,2)` iff they share exactly one point; `count_mul`, `split_pair`: a pair
  `{e,f}` of distinct elements is an edge (`|e ∩ f| = 1`) or a non-edge (`e ∩ f = ∅`).
* `star_total`: `∑_v ∑_{e,f ∈ K_v} d(e,f) = 2 ∑_E d` (every edge `{e,f}` lies in exactly one star, `v ∈ e ∩ f`);
  `total_split`: `∑_{e,f} d(e,f) = 2 ∑_E d + 2 ∑_{Ē} d`.
* With `r_x(e) = ∑_{f ∈ K_x} d(f,e)`: `rr_inc`: `∑_x ∑_{e ∈ K_x} r_x(e) = 2 ∑_E d`; `rr_total`:
  `∑_x ∑_e r_x(e) = 4 ∑_E d + 4 ∑_{Ē} d`.
* `rr_side`: for `A ⊆ [6]`, `∑_{x ∉ A} r_x(e) − ∑_{x ∈ A} r_x(e) = 2 ∑_{f ∈ E(Aᶜ)} d(f,e) − 2 ∑_{f ∈ E(A)} d(f,e)`,
  as `|f ∖ A| − |f ∩ A| = 2·[f ⊆ Aᶜ] − 2·[f ⊆ A]`; hence (`part_ident`)
  `2 S_AB − 4 S_AA = ∑_{x ∉ A, e ∈ E(A)} r_x(e) − ∑_{x ∈ A, e ∈ E(A)} r_x(e)`.
* `rr_block`: `∑_{x ∈ U, e ∈ F} r_x(e) = (5/2)|U||F| + |F| ∑_{x ∈ U} σ_x − T(U,F)` with
  `T(U,F) = ∑_{x ∈ U, e ∈ F} τ(x,e)`, `τ(x,e) = 5/2 + σ_x − r_x(e)`.
* `sum_EA_count`, `sum_T_count`: sums over a family of sets `A` as weighted sums over `e`, resp. `(x, e)`.
* `enum3`: a `3`-element set of pairs, listed as `a : Fin 3 → E6`.
-/

namespace PtolCAT0

open Finset

namespace Lk6

/-- `E(K_6)`, the vertex set of `Λ(K_6) = J(6,2)`. -/
abbrev E6 := {e : Finset (Fin 6) // e.card = 2}

/-- `∑_{Ē} d`: the sum of `d` over the unordered pairs of disjoint elements of `E(K_6)`. -/
noncomputable def Ebar (d : E6 → E6 → ℝ) : ℝ := (∑ e, ∑ f, if Disjoint e.1 f.1 then d e f else 0) / 2

/-- `δ_v = 25/4 − ∑_{E(K_v)} d`, the defect of the vertex star `K_v ≅ K_5`. -/
noncomputable def dstar (d : E6 → E6 → ℝ) (v : Fin 6) : ℝ :=
  25 / 4 - (∑ e ∈ starK6 v, ∑ f ∈ starK6 v, d e f) / 2

/-- `r_{K_x}(e) = ∑_{f ∈ K_x} d(f,e)`. -/
noncomputable def rr (d : E6 → E6 → ℝ) (x : Fin 6) (e : E6) : ℝ := ∑ f ∈ starK6 x, d f e

/-- `E(A)`: the pairs contained in `A`. -/
def EA (A : Finset (Fin 6)) : Finset E6 := univ.filter fun e => e.1 ⊆ A

/-- `S_AA = ∑_{E(A)} d`. -/
noncomputable def sIn (d : E6 → E6 → ℝ) (A : Finset (Fin 6)) : ℝ := (∑ e ∈ EA A, ∑ f ∈ EA A, d e f) / 2

/-- `S_AB = ∑_{e ∈ E(A), f ∈ E(Aᶜ)} d(e,f)`. -/
noncomputable def sX (d : E6 → E6 → ℝ) (A : Finset (Fin 6)) : ℝ := ∑ e ∈ EA A, ∑ f ∈ EA Aᶜ, d e f

/-- `ε_A = S_AB − S_AA − S_BB` for `B = Aᶜ`. -/
noncomputable def eps (d : E6 → E6 → ℝ) (A : Finset (Fin 6)) : ℝ := sX d A - sIn d A - sIn d Aᶜ

/-- `τ(x,e) = 5/2 + σ_x − r_x(e)`. -/
noncomputable def tau (d : E6 → E6 → ℝ) (σ : Fin 6 → ℝ) (x : Fin 6) (e : E6) : ℝ := 5 / 2 + σ x - rr d x e

/-- `T(U,F) = ∑_{x ∈ U, e ∈ F} τ(x,e)`. -/
noncomputable def Tsum (d : E6 → E6 → ℝ) (σ : Fin 6 → ℝ) (U : Finset (Fin 6)) (F : Finset E6) : ℝ :=
  ∑ x ∈ U, ∑ e ∈ F, tau d σ x e

/-! ### Intersections of pairs -/

theorem inter_card_le (e f : E6) : (e.1 ∩ f.1).card ≤ 2 := by
  have h := card_le_card (inter_subset_left : e.1 ∩ f.1 ⊆ e.1)
  rw [e.2] at h
  exact h

theorem adj_iff (e f : E6) : (johnson 6 2).Adj e f ↔ (e.1 ∩ f.1).card = 1 := by
  have h1 := card_sdiff_add_card_inter e.1 f.1
  have h2 := card_sdiff_add_card_inter f.1 e.1
  rw [e.2] at h1
  rw [f.2, inter_comm] at h2
  show (e.1 \ f.1).card = 1 ∧ (f.1 \ e.1).card = 1 ↔ _
  constructor
  · rintro ⟨ha, hb⟩
    omega
  · intro h
    exact ⟨by omega, by omega⟩

theorem eq_of_inter_two {e f : E6} (h : (e.1 ∩ f.1).card = 2) : e = f := by
  have h1 : e.1 ∩ f.1 = e.1 := eq_of_subset_of_card_le inter_subset_left (by rw [h]; exact e.2.le)
  have h2 : e.1 ∩ f.1 = f.1 := eq_of_subset_of_card_le inter_subset_right (by rw [h]; exact f.2.le)
  exact Subtype.ext (h1.symm.trans h2)

theorem count_mul (d : E6 → E6 → ℝ) (hd0 : ∀ e, d e e = 0) (e f : E6) :
    ((e.1 ∩ f.1).card : ℝ) * d e f = if (johnson 6 2).Adj e f then d e f else 0 := by
  have hc := inter_card_le e f
  rcases (show (e.1 ∩ f.1).card = 0 ∨ (e.1 ∩ f.1).card = 1 ∨ (e.1 ∩ f.1).card = 2 by omega) with h | h | h
  · have hna : ¬ (johnson 6 2).Adj e f := fun ha => by
      rw [adj_iff] at ha
      omega
    rw [h, ite_eq_right hna]
    simp
  · have ha : (johnson 6 2).Adj e f := (adj_iff e f).mpr h
    rw [h, ite_eq_left ha]
    simp
  · obtain rfl := eq_of_inter_two h
    rw [hd0]
    simp

theorem split_pair (d : E6 → E6 → ℝ) (hd0 : ∀ e, d e e = 0) (e f : E6) :
    d e f = (if (johnson 6 2).Adj e f then d e f else 0) + (if Disjoint e.1 f.1 then d e f else 0) := by
  have hc := inter_card_le e f
  rcases (show (e.1 ∩ f.1).card = 0 ∨ (e.1 ∩ f.1).card = 1 ∨ (e.1 ∩ f.1).card = 2 by omega) with h | h | h
  · have hdis : Disjoint e.1 f.1 := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)
    have hna : ¬ (johnson 6 2).Adj e f := fun ha => by
      rw [adj_iff] at ha
      omega
    rw [ite_eq_right hna, ite_eq_left hdis, zero_add]
  · have ha : (johnson 6 2).Adj e f := (adj_iff e f).mpr h
    have hnd : ¬ Disjoint e.1 f.1 := fun hd => by
      rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at h
      omega
    rw [ite_eq_left ha, ite_eq_right hnd, add_zero]
  · obtain rfl := eq_of_inter_two h
    rw [hd0]
    simp

/-! ### Stars -/

theorem sum_star_swap (h : Fin 6 → E6 → ℝ) :
    ∑ x, ∑ e ∈ starK6 x, h x e = ∑ e : E6, ∑ x ∈ e.1, h x e :=
  Finset.sum_comm' fun x e => by simp [starK6]

theorem sum_star_count (U : Finset (Fin 6)) (g : E6 → ℝ) :
    ∑ x ∈ U, ∑ f ∈ starK6 x, g f = ∑ f : E6, ((U ∩ f.1).card : ℝ) * g f := by
  simp only [starK6, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter]

theorem two_edgeSum (d : E6 → E6 → ℝ) :
    2 * edgeSum (johnson 6 2) d = ∑ e, ∑ f, if (johnson 6 2).Adj e f then d e f else 0 := by
  unfold edgeSum
  ring

theorem two_Ebar (d : E6 → E6 → ℝ) : 2 * Ebar d = ∑ e, ∑ f, if Disjoint e.1 f.1 then d e f else 0 := by
  unfold Ebar
  ring

theorem star_total (d : E6 → E6 → ℝ) (hd0 : ∀ e, d e e = 0) :
    ∑ x, ∑ e ∈ starK6 x, ∑ f ∈ starK6 x, d e f = 2 * edgeSum (johnson 6 2) d := by
  rw [sum_star_swap, two_edgeSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_star_count]
  exact Finset.sum_congr rfl fun f _ => count_mul d hd0 e f

theorem total_split (d : E6 → E6 → ℝ) (hd0 : ∀ e, d e e = 0) :
    ∑ e, ∑ f, d e f = 2 * edgeSum (johnson 6 2) d + 2 * Ebar d := by
  rw [two_edgeSum, two_Ebar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => split_pair d hd0 e f

theorem sum_dstar (d : E6 → E6 → ℝ) (hd0 : ∀ e, d e e = 0) :
    ∑ v, dstar d v = 75 / 2 - edgeSum (johnson 6 2) d := by
  unfold dstar
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_div, star_total d hd0, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-! ### Row sums `r_x(e)` -/

theorem rr_inc (d : E6 → E6 → ℝ) (hd0 : ∀ e, d e e = 0) :
    ∑ x, ∑ e ∈ starK6 x, rr d x e = 2 * edgeSum (johnson 6 2) d := by
  rw [← star_total d hd0]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold rr
  exact Finset.sum_comm

theorem rr_total (d : E6 → E6 → ℝ) (hd0 : ∀ e, d e e = 0) :
    ∑ x, ∑ e, rr d x e = 4 * edgeSum (johnson 6 2) d + 4 * Ebar d := by
  have e1 : ∀ x, ∑ e, rr d x e = ∑ f ∈ starK6 x, ∑ e, d f e := fun x => by
    unfold rr
    exact Finset.sum_comm
  simp only [e1]
  rw [sum_star_swap]
  have e2 : ∀ f : E6, ∑ _x ∈ f.1, ∑ e, d f e = 2 * ∑ e, d f e := fun f => by
    rw [Finset.sum_const, f.2, nsmul_eq_mul]
    norm_num
  simp only [e2]
  rw [← Finset.mul_sum, total_split d hd0]
  ring

theorem sub_iff_card (B f : Finset (Fin 6)) (hf : f.card = 2) : f ⊆ B ↔ (B ∩ f).card = 2 := by
  constructor
  · intro h
    rw [inter_eq_right.mpr h, hf]
  · intro h
    have h' := eq_of_subset_of_card_le (inter_subset_right : B ∩ f ⊆ f) (by rw [h]; exact hf.le)
    exact inter_eq_right.mp h'

theorem side_count (A : Finset (Fin 6)) (f : E6) (c : ℝ) :
    ((Aᶜ ∩ f.1).card : ℝ) * c - ((A ∩ f.1).card : ℝ) * c =
      2 * (if f.1 ⊆ Aᶜ then c else 0) - 2 * (if f.1 ⊆ A then c else 0) := by
  have h1 := card_inter_add_card_sdiff f.1 A
  rw [inter_comm f.1 A, sdiff_eq_inter_compl, inter_comm f.1 Aᶜ, f.2] at h1
  have hA := sub_iff_card A f.1 f.2
  have hB := sub_iff_card Aᶜ f.1 f.2
  rcases (show (A ∩ f.1).card = 0 ∨ (A ∩ f.1).card = 1 ∨ (A ∩ f.1).card = 2 by omega) with h | h | h
  · have hb : (Aᶜ ∩ f.1).card = 2 := by omega
    have n1 : ¬ f.1 ⊆ A := fun hh => by
      rw [hA] at hh
      omega
    rw [ite_eq_left (hB.mpr hb), ite_eq_right n1, h, hb]
    push_cast
    ring
  · have hb : (Aᶜ ∩ f.1).card = 1 := by omega
    have n1 : ¬ f.1 ⊆ A := fun hh => by
      rw [hA] at hh
      omega
    have n2 : ¬ f.1 ⊆ Aᶜ := fun hh => by
      rw [hB] at hh
      omega
    rw [ite_eq_right n2, ite_eq_right n1, h, hb]
    push_cast
    ring
  · have hb : (Aᶜ ∩ f.1).card = 0 := by omega
    have n2 : ¬ f.1 ⊆ Aᶜ := fun hh => by
      rw [hB] at hh
      omega
    rw [ite_eq_right n2, ite_eq_left (hA.mpr h), h, hb]
    push_cast
    ring

theorem rr_side (d : E6 → E6 → ℝ) (A : Finset (Fin 6)) (e : E6) :
    ∑ x ∈ Aᶜ, rr d x e - ∑ x ∈ A, rr d x e = 2 * ∑ f ∈ EA Aᶜ, d f e - 2 * ∑ f ∈ EA A, d f e := by
  unfold rr
  rw [sum_star_count Aᶜ, sum_star_count A]
  unfold EA
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun f _ => side_count A f (d f e)

theorem part_ident (d : E6 → E6 → ℝ) (hd : IsPseudometric d) (A : Finset (Fin 6)) :
    2 * sX d A - 4 * sIn d A = ∑ x ∈ Aᶜ, ∑ e ∈ EA A, rr d x e - ∑ x ∈ A, ∑ e ∈ EA A, rr d x e := by
  rw [Finset.sum_comm (s := Aᶜ), Finset.sum_comm (s := A), ← Finset.sum_sub_distrib]
  simp only [rr_side]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs : ∀ F G : Finset E6, ∑ e ∈ F, ∑ f ∈ G, d f e = ∑ e ∈ F, ∑ f ∈ G, d e f := fun F G =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => hd.2.1 f e
  rw [hs, hs]
  unfold sX sIn
  ring

theorem sX_compl (d : E6 → E6 → ℝ) (hd : IsPseudometric d) (A : Finset (Fin 6)) : sX d Aᶜ = sX d A := by
  unfold sX
  rw [compl_compl, Finset.sum_comm (s := EA Aᶜ)]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => hd.2.1 f e

theorem eps_compl (d : E6 → E6 → ℝ) (hd : IsPseudometric d) (A : Finset (Fin 6)) : eps d Aᶜ = eps d A := by
  unfold eps
  rw [sX_compl d hd, compl_compl]
  ring

theorem rr_block (d : E6 → E6 → ℝ) (σ : Fin 6 → ℝ) (U : Finset (Fin 6)) (F : Finset E6) :
    ∑ x ∈ U, ∑ e ∈ F, rr d x e = 5 / 2 * U.card * F.card + F.card * ∑ x ∈ U, σ x - Tsum d σ U F := by
  have h : ∀ x, ∑ e ∈ F, tau d σ x e = F.card * (5 / 2 + σ x) - ∑ e ∈ F, rr d x e := fun x => by
    unfold tau
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold Tsum
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

theorem Tsum_nonneg {d : E6 → E6 → ℝ} {σ : Fin 6 → ℝ} (htau : ∀ x e, 0 ≤ tau d σ x e)
    (U : Finset (Fin 6)) (F : Finset E6) : 0 ≤ Tsum d σ U F :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun e _ => htau x e

/-! ### Sums over families of `3`-sets -/

theorem sum_mem_univ {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (F : α → ℝ) :
    ∑ x ∈ s, F x = ∑ x, if x ∈ s then F x else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem sum_EA_count (P : Finset (Finset (Fin 6))) (S : Finset (Fin 6) → Finset (Fin 6)) (g : E6 → ℝ) :
    ∑ A ∈ P, ∑ e ∈ EA (S A), g e = ∑ e : E6, ((P.filter fun A => e.1 ⊆ S A).card : ℝ) * g e := by
  simp only [EA, Finset.sum_filter]
  rw [Finset.sum_comm (s := P)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem sum_T_count (P : Finset (Finset (Fin 6))) (S1 S2 : Finset (Fin 6) → Finset (Fin 6))
    (h : Fin 6 → E6 → ℝ) :
    ∑ A ∈ P, ∑ x ∈ S1 A, ∑ e ∈ EA (S2 A), h x e =
      ∑ x, ∑ e : E6, ((P.filter fun A => x ∈ S1 A ∧ e.1 ⊆ S2 A).card : ℝ) * h x e := by
  have e1 : ∀ A, ∑ x ∈ S1 A, ∑ e ∈ EA (S2 A), h x e =
      ∑ x, ∑ e : E6, if x ∈ S1 A ∧ e.1 ⊆ S2 A then h x e else 0 := by
    intro A
    rw [sum_mem_univ (S1 A)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S1 A
    · rw [ite_eq_left hx]
      unfold EA
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [hx, true_and]
    · rw [ite_eq_right hx]
      simp [hx]
  rw [Finset.sum_congr rfl fun A _ => e1 A, Finset.sum_comm (s := P)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := P)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem enum3 {F : Finset E6} (hF : F.card = 3) :
    ∃ a : Fin 3 → E6, ∀ h : E6 → ℝ, ∑ e ∈ F, h e = ∑ i, h (a i) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hF
  refine ⟨![x, y, z], fun h => ?_⟩
  have hx : x ∉ ({y, z} : Finset E6) := by simp [hxy, hxz]
  rw [Fin.sum_univ_three, sum_insert hx, sum_pair hyz]
  show h x + (h y + h z) = h x + h y + h z
  ring

end Lk6

end PtolCAT0
