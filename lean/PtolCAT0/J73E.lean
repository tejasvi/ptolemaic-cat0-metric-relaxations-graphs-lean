import PtolCAT0.J73C
import PtolCAT0.J73D

/-!
# Theorem 6.11 and Remark 6.12(1): `κ_P(J(k+4,k)) ≤ (25/4 − 1/945000) C(k+4,k−1)` for `k ≥ 3`

* The star `S_a ⊆ J(7,3)` is `Λ(K_6) = J(6,2)` through `e ↦ {a} ∪ s_a(e)`, which maps the vertex star `K_v` of `K_6`
  onto the pair-clique `K_{a, s_a(v)}` (`sum_starK6`). So the defect `δ_v` of `K_v` for the pulled-back metric is
  `δ_{a s_a(v)}` and `D_Λ = ∑_v δ_v = D_a`, and Lemma 6.10 is the transport estimate of `PtolCAT0.J73C` with
  `C₁ = (9√3 + (25/2)√6)/(3√(6√2 − 8)) < 22.13` and `C₂ = 3 + 2√2 + 5/(3√(6√2 − 8)) < 8.23` (`transport_of_lk6`,
  `K_bounds`). With the finite claim this gives `∑_{E(J(7,3))} d ≤ 525/4 − 1/45000` (`j73_edge`).
* Averaging over the `k + 5` stars of `J(k+5,k+1)`, each `≅ J(k+4,k)`, with every edge in `k` stars
  (`sum_edgeSum_star`): `k ∑_E d ≤ (k+5) (25/4 − 1/945000) C(k+4,k−1)`, and `(k+5) C(k+4,k−1) = k C(k+5,k)`
  (`jk4_edge`, by induction from `(25/4 − 1/945000) C(7,2) = 525/4 − 1/45000`).
-/

namespace PtolCAT0
namespace J73

open Finset KJnKComb

/-- `κ_P(G) ≤ c` if `∑_E d ≤ c` for every Ptolemaic pseudometric `d` with `Cq(d) ≤ 1` (`c ≥ 0`). -/
theorem kappaP_le_of {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ d ∈ S4.normSet V, edgeSum G d ≤ c) : kappaP G ≤ c :=
  Cap.kappaOf_le G hc fun d hd hP hne => by
    have hc0 := S4.capacity_pos hd hne
    have h1 := h _ (S4.normalize_mem hd hP hc0)
    rw [S4.edgeSum_div, div_le_iff₀ hc0] at h1
    exact h1

/-! ### The stars of `J(7,3)` -/

/-- The star map sends the vertex star `K_v` of `K_6` onto the pair-clique `K_{a, s_a(v)}`. -/
theorem sum_starK6 (a : Fin 7) (v : Fin 6) (g : V3 → ℝ) :
    ∑ e ∈ starK6 v, g (starMap a e) = ∑ T ∈ down 3 {a, a.succAbove v}, g T := by
  refine sum_nbij (starMap a) ?_ (fun e _ e' _ h => starMap_injective a h) ?_ (fun e _ => rfl)
  · intro e he
    rw [mem_down, insert_subset_iff, singleton_subset_iff]
    exact ⟨self_mem_starMap a e, (succAbove_mem_starMap a e v).mpr (mem_filter.mp he).2⟩
  · intro T hT
    rw [mem_coe, mem_down, insert_subset_iff, singleton_subset_iff] at hT
    obtain ⟨e, he⟩ := exists_starMap a T hT.1
    refine ⟨e, ?_, he⟩
    rw [mem_coe, starK6, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← succAbove_mem_starMap a e v, he]
    exact hT.2

/-- The first constant of Lemma 6.10. -/
noncomputable def K1 : ℝ := 1 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8)) * (9 * Real.sqrt 3 + 25 / 2 * Real.sqrt 6)

/-- The second constant of Lemma 6.10. -/
noncomputable def K2 : ℝ := 3 + 2 * Real.sqrt 2 + 5 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8))

theorem K_bounds : 0 ≤ K1 ∧ K1 ≤ 2218 / 100 ∧ 0 ≤ K2 ∧ K2 ≤ 823 / 100 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 := Real.sqrt_nonneg 2
  have h2l : 141421 / 100000 < Real.sqrt 2 := by nlinarith
  have h2u : Real.sqrt 2 < 141422 / 100000 := by nlinarith
  have hy0 := Real.sqrt_nonneg (6 * Real.sqrt 2 - 8)
  have hy2 : Real.sqrt (6 * Real.sqrt 2 - 8) ^ 2 = 6 * Real.sqrt 2 - 8 := Real.sq_sqrt (by linarith)
  have hyl : 696 / 1000 < Real.sqrt (6 * Real.sqrt 2 - 8) := by nlinarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 := Real.sqrt_nonneg 3
  have h3u : Real.sqrt 3 < 17321 / 10000 := by nlinarith
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h60 := Real.sqrt_nonneg 6
  have h6u : Real.sqrt 6 < 24495 / 10000 := by nlinarith
  have hiu : 1 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8)) ≤ 1000 / 2088 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hi0 : 0 ≤ 1 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8)) := by positivity
  refine ⟨by unfold K1; positivity, ?_, by unfold K2; positivity, ?_⟩
  · unfold K1
    calc _ ≤ 1000 / 2088 * (9 * (17321 / 10000) + 25 / 2 * (24495 / 10000)) :=
          mul_le_mul hiu (by linarith) (by positivity) (by norm_num)
      _ ≤ 2218 / 100 := by norm_num
  · unfold K2
    have e : 5 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8)) = 5 * (1 / (3 * Real.sqrt (6 * Real.sqrt 2 - 8))) := by
      ring
    rw [e]
    linarith

/-- **Lemma 6.10 on the star `S_a`** is the transport estimate between the pair-cliques `K_{ab}`, `K_{ab'}`. -/
theorem transport_of_lk6 (h610 : stmt_lem_lk6_quant) {d : V3 → V3 → ℝ} (hd : d ∈ S4.normSet V3) (a b b' : Fin 7)
    (hb : b ≠ a) (hb' : b' ≠ a) (hbb : b ≠ b') (f : V3 → ℝ) (hf : ∀ x y, |f x - f y| ≤ d x y) :
    |∑ T ∈ down 3 {a, b}, f T - ∑ T ∈ down 3 {a, b'}, f T| ≤ K1 * Real.sqrt (Dst d a) + K2 * Dst d a := by
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hb
  obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hb'
  have huv : u ≠ v := fun h => hbb (by rw [h])
  have hd' : (fun e e' : JV 6 2 => d (starMap a e) (starMap a e')) ∈ S4.normSet (JV 6 2) :=
    normSet_comp (starMap a) hd
  obtain ⟨-, hD, -, hlip⟩ := h610 (fun e e' : JV 6 2 => d (starMap a e) (starMap a e')) hd'.1 hd'.2.1
    (CapQ.capacity_le_of zero_le_one hd'.2.2)
  have hδ : ∀ w : Fin 6, 25 / 4 - (∑ e ∈ starK6 w, ∑ f ∈ starK6 w, d (starMap a e) (starMap a f)) / 2 =
      dl d {a, a.succAbove w} := by
    intro w
    unfold dl
    rw [sum_starK6 a w (fun T => ∑ f ∈ starK6 w, d T (starMap a f))]
    simp only [sum_starK6 a w (d _)]
  have hDΛ : 75 / 2 - edgeSum (johnson 6 2) (fun e e' : JV 6 2 => d (starMap a e) (starMap a e')) = Dst d a := by
    rw [hD]
    exact sum_congr rfl fun w _ => hδ w
  have h := hlip u v huv (fun e => f (starMap a e)) (fun x y => hf _ _)
  rw [hDΛ, sum_starK6 a u f, sum_starK6 a v f] at h
  exact h

/-- **The `J(7,3)` bound** (Theorem 6.11): `∑_{E(J(7,3))} d ≤ 525/4 − 1/45000` for every Ptolemaic pseudometric
with `Cq(d) ≤ 1`. -/
theorem j73_edge (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) {d : V3 → V3 → ℝ} (hd : d ∈ S4.normSet V3) :
    edgeSum (johnson 7 3) d ≤ 525 / 4 - 1 / 45000 := by
  obtain ⟨hK1, hK1u, hK2, hK2u⟩ := K_bounds
  exact gap_of_transport hd.1 (CapQ.capacity_le_of zero_le_one hd.2.2) hsts.2.2 hK1 hK1u hK2 hK2u
    (fun a b b' hb hb' hbb f hf => transport_of_lk6 h610 hd a b b' hb hb' hbb f hf)

/-! ### Averaging over stars -/

theorem avg_step {n k : ℕ} {B : ℝ} (hB : ∀ d ∈ S4.normSet (JV n k), edgeSum (johnson n k) d ≤ B)
    (d : JV (n + 1) (k + 1) → JV (n + 1) (k + 1) → ℝ) (hd : d ∈ S4.normSet (JV (n + 1) (k + 1))) :
    k * edgeSum (johnson (n + 1) (k + 1)) d ≤ (n + 1) * B := by
  rw [← sum_edgeSum_star]
  calc ∑ a, edgeSum (johnson n k) (fun e e' => d (starMap a e) (starMap a e')) ≤ ∑ _a : Fin (n + 1), B :=
        sum_le_sum fun a _ => hB _ (normSet_comp (starMap a) hd)
    _ = (n + 1) * B := by simp

/-- **Remark 6.12(1)**, the edge form: `∑_{E(J(k+4,k))} d ≤ (25/4 − 1/945000) C(k+4,k−1)` for `k ≥ 3`. -/
theorem jk4_edge (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) :
    ∀ k : ℕ, 3 ≤ k → ∀ d ∈ S4.normSet (JV (k + 4) k),
      edgeSum (johnson (k + 4) k) d ≤ (25 / 4 - 1 / 945000) * (Nat.choose (k + 4) (k - 1) : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro d hd
    have h := j73_edge h610 hsts hd
    have hc : Nat.choose (3 + 4) (3 - 1) = 21 := by decide
    rw [hc]
    exact h.trans (le_of_eq (by norm_num))
  | succ k hk ih =>
    intro d hd
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h' : ((j + 1 : ℕ) : ℝ) * edgeSum (johnson (j + 1 + 1 + 4) (j + 1 + 1)) d ≤
        (((j + 1 + 4 : ℕ) : ℝ) + 1) * ((25 / 4 - 1 / 945000) * (Nat.choose (j + 1 + 4) j : ℝ)) :=
      avg_step ih d hd
    have hcR : ((j + 1 + 4 + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + 4) j : ℝ) =
        (Nat.choose (j + 1 + 4 + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (j + 1 + 4) j
    have e2 : (Nat.choose (j + 1 + 1 + 4) (j + 1 + 1 - 1) : ℝ) = Nat.choose (j + 1 + 4 + 1) (j + 1) := rfl
    have e3 : (((j + 1 + 4 : ℕ) : ℝ) + 1) = ((j + 1 + 4 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e2]
    rw [e3] at h'
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    linarith

/-- The `J(8,4)` bound: `∑_{E(J(8,4))} d ≤ 350 − 1/16875`. -/
theorem j84_edge (h610 : stmt_lem_lk6_quant) (hsts : stmt_j73_sts) {d : JV 8 4 → JV 8 4 → ℝ}
    (hd : d ∈ S4.normSet (JV 8 4)) : edgeSum (johnson 8 4) d ≤ 350 - 1 / 16875 := by
  have h := jk4_edge h610 hsts 4 (by norm_num) d hd
  have hc : Nat.choose (4 + 4) (4 - 1) = 56 := by decide
  rw [hc] at h
  exact h.trans (le_of_eq (by norm_num))

end J73

end PtolCAT0
