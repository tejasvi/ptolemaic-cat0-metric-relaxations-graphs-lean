import PtolCAT0.Spec11
import PtolCAT0.Spec4
import PtolCAT0.KKT

/-!
# Theorem 5.5(1): the negation/anchor gadget `A_0`

* `gadget_no_proper_4col`: `A_0` has no proper `4`-colouring. Two points of `K_{3,3,3,3}` in different parts lie on a
  common line `L(a, b)`, so `(0,0)`, `(1,0)`, `(2,0)`, `(3,0)` and `(0,1)` would get five distinct colours (the pair
  `(0,0)`, `(0,1)` lies in `Q_0`).
* `gadget_lipschitz`: for a Ptolemaic pseudometric with `Cq(d) ≤ 1`, an injective copy `φ` of `A_0` with total defect
  `Δ ≤ 1/44` and a `1`-Lipschitz `f`, every clique `φ(q)` has `|∑_{φ(q)} f − ∑_{φ(Q_0)} f| ≤ 9Δ`. Two cliques sharing
  exactly one vertex `v`, `K_1 = {v, x_i}`, `K_2 = {v, y_k}`, have `|∑_{K_1} f − ∑_{K_2} f| ≤ ∑_i d(x_i, y_{p(i)})
  = P_min ≤ (9/2)(δ_1 + δ_2)` (Theorem 5.1(2), `step_bound`); telescope along `Q_0 — L(0,0)` (at `(0,0)`),
  `L(0,0) — L(a,0)` (at `(1,0)`), `L(a,0) — L(a,b)` (at `(0,a)`). Defects of `4`-sets are nonnegative
  (`defect_nonneg_card4`, the bound `δ_Q ≥ 0` of Lemma 3.2).
-/

namespace PtolCAT0

open Finset

namespace Apx

theorem pigeon5 : ∀ a b c d e : Fin 4,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) := by
  decide

end Apx

open Apx in
/-- **`A_0` has no proper `4`-colouring.** -/
theorem gadget_no_proper_4col (χ : GadgetV → Fin 4) : ¬ ∀ q, Set.InjOn χ (gadgetClique q : Set GadgetV) := by
  intro h
  have key : ∀ q (x y : GadgetV), x ∈ gadgetClique q → y ∈ gadgetClique q → x ≠ y → χ x ≠ χ y :=
    fun q x y hx hy hxy hχ => hxy (h q hx hy hχ)
  exact pigeon5 (χ (Sum.inl (0, 0))) (χ (Sum.inl (0, 1))) (χ (Sum.inl (1, 0))) (χ (Sum.inl (2, 0)))
    (χ (Sum.inl (3, 0)))
    ⟨(key (Sum.inr ()) _ _ (by decide) (by decide) (by decide)),
    (key (Sum.inl (0, 0)) _ _ (by decide) (by decide) (by decide)),
    (key (Sum.inl (0, 0)) _ _ (by decide) (by decide) (by decide)),
    (key (Sum.inl (0, 0)) _ _ (by decide) (by decide) (by decide)),
    (key (Sum.inl (1, 0)) _ _ (by decide) (by decide) (by decide)),
    (key (Sum.inl (1, 2)) _ _ (by decide) (by decide) (by decide)),
    (key (Sum.inl (1, 1)) _ _ (by decide) (by decide) (by decide)),
    (key (Sum.inl (0, 0)) _ _ (by decide) (by decide) (by decide)),
    (key (Sum.inl (0, 0)) _ _ (by decide) (by decide) (by decide)),
    (key (Sum.inl (0, 0)) _ _ (by decide) (by decide) (by decide))⟩

/-- Defects of `4`-sets are nonnegative when `Cq(d) ≤ 1`. -/
theorem defect_nonneg_card4 {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ} (hd : IsPseudometric d)
    (hC : capacity d ≤ 1) {Q : Finset V} (hQ : Q.card = 4) : 0 ≤ defect d Q := by
  have h := (lem_ks_kkt V d hd hC 4 Q (by norm_num) hQ).1
  unfold defect
  rw [hQ]
  exact h

namespace Apx

section Step

variable {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ}

omit [Fintype V] in
theorem sum_insert_image' (g : V → ℝ) {v : V} {z : Fin 3 → V} (hz : Function.Injective z) (hv : ∀ i, z i ≠ v) :
    ∑ u ∈ insert v (univ.image z), g u = g v + ∑ i, g (z i) := by
  rw [sum_insert (by simp [hv]), sum_image fun i _ j _ h => hz h]

/-- One step: two `4`-sets sharing exactly one vertex. -/
theorem step_bound (hbow : stmt_thm_bowtie) (hd : IsPseudometric d) (hP : IsPtolemaic d) (hC : capacity d ≤ 1)
    (v : V) (x y : Fin 3 → V) (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i k, x i ≠ y k)
    (hxv : ∀ i, x i ≠ v) (hyv : ∀ k, y k ≠ v)
    (hδ : defect d (insert v (univ.image x)) + defect d (insert v (univ.image y)) ≤ 1 / 44) (f : V → ℝ)
    (hf : ∀ a b, |f a - f b| ≤ d a b) :
    |∑ z ∈ insert v (univ.image x), f z - ∑ z ∈ insert v (univ.image y), f z| ≤
      9 / 2 * (defect d (insert v (univ.image x)) + defect d (insert v (univ.image y))) := by
  have hb := hbow V d hd hP hC v x y hx hy hxy hxv hyv
  have hP2 : (⨅ p : Equiv.Perm (Fin 3), ∑ i, d (x i) (y (p i))) ≤
      9 / 2 * (defect d (insert v (univ.image x)) + defect d (insert v (univ.image y))) := hb.2.2.2.2 hδ
  obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite (f := fun p : Equiv.Perm (Fin 3) => ∑ i, d (x i) (y (p i)))
  rw [sum_insert_image' f hx hxv, sum_insert_image' f hy hyv]
  have e : ∑ i, f (y i) = ∑ i, f (y (p i)) := (Equiv.sum_comp p (fun i => f (y i))).symm
  rw [e]
  calc |f v + ∑ i, f (x i) - (f v + ∑ i, f (y (p i)))| = |∑ i, (f (x i) - f (y (p i)))| := by
        rw [Finset.sum_sub_distrib]
        congr 1
        ring
    _ ≤ ∑ i, |f (x i) - f (y (p i))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, d (x i) (y (p i)) := sum_le_sum fun i _ => hf _ _
    _ = ⨅ p : Equiv.Perm (Fin 3), ∑ i, d (x i) (y (p i)) := hp
    _ ≤ _ := hP2

/-- The defect of the image of a gadget clique. -/
noncomputable def gD (d : V → V → ℝ) (φ : GadgetV → V) (q : (ZMod 3 × ZMod 3) ⊕ Unit) : ℝ :=
  defect d ((gadgetClique q).image φ)

/-- The sum of `f` over the image of a gadget clique. -/
noncomputable def gS (f : V → ℝ) (φ : GadgetV → V) (q : (ZMod 3 × ZMod 3) ⊕ Unit) : ℝ :=
  ∑ x ∈ (gadgetClique q).image φ, f x

/-- One step between gadget cliques sharing exactly one vertex. -/
theorem gadget_step (hbow : stmt_thm_bowtie) (hd : IsPseudometric d) (hP : IsPtolemaic d) (hC : capacity d ≤ 1)
    {φ : GadgetV → V} (hφ : Function.Injective φ) {q₁ q₂ : (ZMod 3 × ZMod 3) ⊕ Unit} (s : GadgetV)
    (xg yg : Fin 3 → GadgetV) (h1 : gadgetClique q₁ = insert s (univ.image xg))
    (h2 : gadgetClique q₂ = insert s (univ.image yg)) (hxi : Function.Injective xg) (hyi : Function.Injective yg)
    (hxy : ∀ i k, xg i ≠ yg k) (hxs : ∀ i, xg i ≠ s) (hys : ∀ k, yg k ≠ s) (hδ : gD d φ q₁ + gD d φ q₂ ≤ 1 / 44)
    (f : V → ℝ) (hf : ∀ a b, |f a - f b| ≤ d a b) :
    |gS f φ q₁ - gS f φ q₂| ≤ 9 / 2 * (gD d φ q₁ + gD d φ q₂) := by
  have e1 : (gadgetClique q₁).image φ = insert (φ s) (univ.image (φ ∘ xg)) := by
    rw [h1, image_insert, image_image]
  have e2 : (gadgetClique q₂).image φ = insert (φ s) (univ.image (φ ∘ yg)) := by
    rw [h2, image_insert, image_image]
  unfold gD at hδ ⊢
  unfold gS
  rw [e1, e2] at hδ ⊢
  exact step_bound hbow hd hP hC (φ s) (φ ∘ xg) (φ ∘ yg) (hφ.comp hxi) (hφ.comp hyi)
    (fun i k h => hxy i k (hφ h)) (fun i h => hxs i (hφ h)) (fun k h => hys k (hφ h)) hδ f hf

end Step

/-! ### The three kinds of steps -/

/-- `Q_0 ∖ {(0,0)}`. -/
def xA : Fin 3 → GadgetV := ![Sum.inl (0, 1), Sum.inr 0, Sum.inr 1]

/-- `L(0,0) ∖ {(0,0)}`. -/
def yA : Fin 3 → GadgetV := ![Sum.inl (1, 0), Sum.inl (2, 0), Sum.inl (3, 0)]

theorem dataA : gadgetClique (Sum.inr ()) = insert (Sum.inl (0, 0)) (univ.image xA) ∧
    gadgetClique (Sum.inl (0, 0)) = insert (Sum.inl (0, 0)) (univ.image yA) ∧ Function.Injective xA ∧
    Function.Injective yA ∧ (∀ i k, xA i ≠ yA k) ∧ (∀ i, xA i ≠ Sum.inl (0, 0)) ∧ (∀ k, yA k ≠ Sum.inl (0, 0)) := by
  decide

/-- `L(0,0) ∖ {(1,0)}`. -/
def xB : Fin 3 → GadgetV := ![Sum.inl (0, 0), Sum.inl (2, 0), Sum.inl (3, 0)]

/-- `L(a,0) ∖ {(1,0)}`. -/
def yB (a : ZMod 3) : Fin 3 → GadgetV := ![Sum.inl (0, a), Sum.inl (2, a), Sum.inl (3, a)]

theorem dataB : ∀ a : ZMod 3, a ≠ 0 →
    gadgetClique (Sum.inl (0, 0)) = insert (Sum.inl (1, 0)) (univ.image xB) ∧
    gadgetClique (Sum.inl (a, 0)) = insert (Sum.inl (1, 0)) (univ.image (yB a)) ∧ Function.Injective xB ∧
    Function.Injective (yB a) ∧ (∀ i k, xB i ≠ yB a k) ∧ (∀ i, xB i ≠ Sum.inl (1, 0)) ∧
    (∀ k, yB a k ≠ Sum.inl (1, 0)) := by
  intro a ha
  fin_cases a
  · exact absurd rfl ha
  all_goals decide

/-- `L(a,0) ∖ {(0,a)}`. -/
def xC (a : ZMod 3) : Fin 3 → GadgetV := ![Sum.inl (1, 0), Sum.inl (2, a), Sum.inl (3, a)]

/-- `L(a,b) ∖ {(0,a)}`. -/
def yC (a b : ZMod 3) : Fin 3 → GadgetV := ![Sum.inl (1, b), Sum.inl (2, a + b), Sum.inl (3, a + 2 * b)]

theorem dataC : ∀ a b : ZMod 3, b ≠ 0 →
    gadgetClique (Sum.inl (a, 0)) = insert (Sum.inl (0, a)) (univ.image (xC a)) ∧
    gadgetClique (Sum.inl (a, b)) = insert (Sum.inl (0, a)) (univ.image (yC a b)) ∧ Function.Injective (xC a) ∧
    Function.Injective (yC a b) ∧ (∀ i k, xC a i ≠ yC a b k) ∧ (∀ i, xC a i ≠ Sum.inl (0, a)) ∧
    (∀ k, yC a b k ≠ Sum.inl (0, a)) := by
  intro a b hb
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd rfl hb
    | decide

theorem card_gadgetClique : ∀ q, (gadgetClique q).card = 4 := by decide

end Apx

open Apx in
/-- **Lipschitz telescoping in a gadget copy** (sums over the image cliques). -/
theorem gadget_lipschitz_image (hbow : stmt_thm_bowtie) {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (hd : IsPseudometric d) (hP : IsPtolemaic d) (hC : capacity d ≤ 1) {φ : GadgetV → V}
    (hφ : Function.Injective φ) (hΔ : ∑ q, defect d ((gadgetClique q).image φ) ≤ 1 / 44) (f : V → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ d x y) (q : (ZMod 3 × ZMod 3) ⊕ Unit) :
    |∑ x ∈ (gadgetClique q).image φ, f x - ∑ x ∈ (gadgetClique (Sum.inr ())).image φ, f x| ≤
      9 * ∑ q', defect d ((gadgetClique q').image φ) := by
  change |gS f φ q - gS f φ (Sum.inr ())| ≤ 9 * ∑ q', gD d φ q'
  change ∑ q, gD d φ q ≤ 1 / 44 at hΔ
  have hD0 : ∀ q, 0 ≤ gD d φ q := fun q =>
    defect_nonneg_card4 hd hC (by rw [card_image_of_injective _ hφ]; exact card_gadgetClique q)
  have hsub : ∀ s : Finset ((ZMod 3 × ZMod 3) ⊕ Unit), ∑ q ∈ s, gD d φ q ≤ ∑ q, gD d φ q := fun s =>
    sum_le_sum_of_subset_of_nonneg (subset_univ s) fun q _ _ => hD0 q
  have hpair : ∀ q₁ q₂, q₁ ≠ q₂ → gD d φ q₁ + gD d φ q₂ ≤ 1 / 44 := fun q₁ q₂ hne => by
    have := hsub {q₁, q₂}
    rw [sum_pair hne] at this
    linarith
  have hΔ0 : 0 ≤ ∑ q, gD d φ q := sum_nonneg fun q _ => hD0 q
  have sA : |gS f φ (Sum.inr ()) - gS f φ (Sum.inl (0, 0))| ≤
      9 / 2 * (gD d φ (Sum.inr ()) + gD d φ (Sum.inl (0, 0))) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := dataA
    exact gadget_step hbow hd hP hC hφ _ xA yA h1 h2 h3 h4 h5 h6 h7 (hpair _ _ (by decide)) f hf
  have sB : ∀ a : ZMod 3, a ≠ 0 → |gS f φ (Sum.inl (0, 0)) - gS f φ (Sum.inl (a, 0))| ≤
      9 / 2 * (gD d φ (Sum.inl (0, 0)) + gD d φ (Sum.inl (a, 0))) := fun a ha => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := dataB a ha
    exact gadget_step hbow hd hP hC hφ _ xB (yB a) h1 h2 h3 h4 h5 h6 h7
      (hpair _ _ (by simp [Ne.symm ha])) f hf
  have sC : ∀ a b : ZMod 3, b ≠ 0 → |gS f φ (Sum.inl (a, 0)) - gS f φ (Sum.inl (a, b))| ≤
      9 / 2 * (gD d φ (Sum.inl (a, 0)) + gD d φ (Sum.inl (a, b))) := fun a b hb => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := dataC a b hb
    exact gadget_step hbow hd hP hC hφ _ (xC a) (yC a b) h1 h2 h3 h4 h5 h6 h7
      (hpair _ _ (by simp [Ne.symm hb])) f hf
  rcases q with ⟨a, b⟩ | ⟨⟩
  · have hQ0 := hD0 (Sum.inr ())
    have hL00 := hD0 (Sum.inl (0, 0))
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        have h2 := hsub {Sum.inr (), Sum.inl (0, 0)}
        rw [sum_pair (by decide)] at h2
        rw [abs_sub_comm]
        linarith
      · have h3 := hsub {Sum.inr (), Sum.inl (0, 0), Sum.inl (0, b)}
        rw [sum_insert (by simp), sum_pair (by simp [Ne.symm hb])] at h3
        have hc := sC 0 b hb
        have hL0b := hD0 (Sum.inl (0, b))
        calc |gS f φ (Sum.inl (0, b)) - gS f φ (Sum.inr ())|
            ≤ |gS f φ (Sum.inl (0, 0)) - gS f φ (Sum.inl (0, b))| +
              |gS f φ (Sum.inr ()) - gS f φ (Sum.inl (0, 0))| := by
              rw [abs_sub_comm (gS f φ (Sum.inl (0, 0))) (gS f φ (Sum.inl (0, b))),
                abs_sub_comm (gS f φ (Sum.inr ())) (gS f φ (Sum.inl (0, 0)))]
              exact abs_sub_le _ _ _
          _ ≤ _ := by linarith
    · have hLa0 := hD0 (Sum.inl (a, 0))
      have hb' := sB a ha
      by_cases hb : b = 0
      · subst hb
        have h3 := hsub {Sum.inr (), Sum.inl (0, 0), Sum.inl (a, 0)}
        rw [sum_insert (by simp), sum_pair (by simp [Ne.symm ha])] at h3
        calc |gS f φ (Sum.inl (a, 0)) - gS f φ (Sum.inr ())|
            ≤ |gS f φ (Sum.inl (0, 0)) - gS f φ (Sum.inl (a, 0))| +
              |gS f φ (Sum.inr ()) - gS f φ (Sum.inl (0, 0))| := by
              rw [abs_sub_comm (gS f φ (Sum.inl (0, 0))), abs_sub_comm (gS f φ (Sum.inr ()))]
              exact abs_sub_le _ _ _
          _ ≤ _ := by linarith
      · have hLab := hD0 (Sum.inl (a, b))
        have hc := sC a b hb
        have h4 := hsub {Sum.inr (), Sum.inl (0, 0), Sum.inl (a, 0), Sum.inl (a, b)}
        rw [sum_insert (by simp), sum_insert (by simp [Ne.symm ha]), sum_pair (by simp [Ne.symm hb])] at h4
        calc |gS f φ (Sum.inl (a, b)) - gS f φ (Sum.inr ())|
            ≤ |gS f φ (Sum.inl (a, 0)) - gS f φ (Sum.inl (a, b))| +
              (|gS f φ (Sum.inl (0, 0)) - gS f φ (Sum.inl (a, 0))| +
              |gS f φ (Sum.inr ()) - gS f φ (Sum.inl (0, 0))|) := by
              rw [abs_sub_comm (gS f φ (Sum.inl (a, 0))), abs_sub_comm (gS f φ (Sum.inl (0, 0))),
                abs_sub_comm (gS f φ (Sum.inr ()))]
              exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
          _ ≤ _ := by linarith
  · simp only [sub_self, abs_zero]
    linarith

/-- **`A_0` has no proper `4`-colouring** (pointwise form). -/
theorem gadget_no_four_coloring (χ : GadgetV → Fin 4)
    (h : ∀ q, ∀ x ∈ gadgetClique q, ∀ y ∈ gadgetClique q, χ x = χ y → x = y) : False :=
  gadget_no_proper_4col χ fun q _ hx _ hy hxy => h q _ hx _ hy hxy

/-- **Lipschitz telescoping in a gadget copy** (sums over the gadget vertices). -/
theorem gadget_lipschitz (hbow : stmt_thm_bowtie) {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (hd : IsPseudometric d) (hP : IsPtolemaic d) (hcap : capacity d ≤ 1) (φ : GadgetV → V)
    (hφ : Function.Injective φ) (hsum : ∑ q, defect d ((gadgetClique q).image φ) ≤ 1 / 44)
    (f : V → ℝ) (hf : ∀ x y, |f x - f y| ≤ d x y) (q : (ZMod 3 × ZMod 3) ⊕ Unit) :
    |∑ g ∈ gadgetClique q, f (φ g) - ∑ g ∈ gadgetClique (Sum.inr ()), f (φ g)| ≤
      9 * ∑ q', defect d ((gadgetClique q').image φ) := by
  have h := gadget_lipschitz_image hbow hd hP hcap hφ hsum f hf q
  rwa [sum_image fun x _ y _ hxy => hφ hxy, sum_image fun x _ y _ hxy => hφ hxy] at h

end PtolCAT0
