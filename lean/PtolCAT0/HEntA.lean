import PtolCAT0.SpecHilb
import PtolCAT0.JohnsonMain
import PtolCAT0.J104
import PtolCAT0.Jn3Main
import PtolCAT0.JN3Eight
import PtolCAT0.X5Main
import PtolCAT0.Spec18

/-!
# The `κ_Hilb` entries of Proposition 4.5, Theorems 6.5(2), 6.6, 6.9(2)(3) and Proposition 6.7, Corollary 6.13

By Lemma 1.1, `L(G) ≤ κ_Hilb(G) ≤ κ_P(G) ≤ κ_m(G)`, and `κ_m(G) ≤ (s²/4) t` when `E(G)` partitions into `t ≥ 1`
cliques of size `s ≥ 2`.

* **The `=` entries** (Proposition 6.7, Theorem 6.9(2)): `L(G) = κ_P(G)` forces `κ_Hilb(G)` to the common value
  (`hilb_eq_of`).
* **The `<` entries** (Proposition 4.5(1)(2), Theorems 6.5(2), 6.6, 6.9(3) for `n = 8`, Corollary 6.13): if `G` has no
  isolated vertices, Theorem 4.2(2) (`κ_Hilb(G) = (s²/4) t ⇔ L(G) = (s²/4) t`, `stmt_thm_sntks_hilb`) turns
  `L(G) < (s²/4) t` into `κ_Hilb(G) < (s²/4) t` (`hilb_lt_of`). The decompositions are the vertex stars of `Λ(X_5)`
  (`star_decomp`), the given decompositions in Proposition 4.5(2) (connected, so without isolated vertices), and the
  cliques `K↓_S` of `J(n,k)` (`decomp`, `johnson_no_isolated`).
-/

namespace PtolCAT0

open Finset

namespace HEnt

variable {V : Type} {G : SimpleGraph V}

/-- **The `<` entries**: `L(G) < (s²/4) t` gives `κ_Hilb(G) < (s²/4) t` (Theorem 4.2(2) and Lemma 1.1). -/
theorem hilb_lt_of [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (h2 : stmt_thm_sntks_hilb) {s t : ℕ}
    {K : Fin t → Finset V} (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hK : IsCliqueDecomp G s t K) (hiso : ∀ v, ∃ u, G.Adj v u) (hL : tripodL G < (s : ℝ) ^ 2 / 4 * t) :
    kappaHilb G < (s : ℝ) ^ 2 / 4 * t := by
  have hH := lem_hierarchy_core V G
  have hM := (hH.2.2.2.2.2.2 s t K hs ht hK).2
  have hle : kappaHilb G ≤ (s : ℝ) ^ 2 / 4 * t := by
    linarith [hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1]
  refine lt_of_le_of_ne hle fun heq => ?_
  have := (h2 V G s t K hs ht hK hiso).mp heq
  linarith

/-- **The `=` entries**: `L(G) = κ_P(G) = c` gives `κ_Hilb(G) = c` (Lemma 1.1). -/
theorem hilb_eq_of [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {c : ℝ} (hL : tripodL G = c)
    (hP : kappaP G = c) : kappaHilb G = c := by
  have hH := lem_hierarchy_core V G
  exact le_antisymm (by linarith [hH.2.2.1, hH.2.2.2.1]) (by linarith [hH.2.1])

/-- Every vertex of a clique of size `≥ 2` has a neighbour. -/
theorem noIso_of_cover [DecidableEq V] {s t : ℕ} {K : Fin t → Finset V} (hK : IsCliqueDecomp G s t K) (hs : 2 ≤ s)
    (hcov : ∀ v, ∃ a, v ∈ K a) : ∀ v, ∃ u, G.Adj v u := by
  intro v
  obtain ⟨a, ha⟩ := hcov v
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by rw [(hK.1 a).1]; omega : 1 < (K a).card) v
  exact ⟨u, (hK.1 a).2 v ha u hu (Ne.symm huv)⟩

/-- A connected graph with an edge has no isolated vertices. -/
theorem noIso_of_connected (hG : G.Connected) {u w : V} (huw : u ≠ w) : ∀ v, ∃ x, G.Adj v x := by
  intro v
  obtain ⟨y, hy⟩ : ∃ y, y ≠ v := by
    by_cases h : u = v
    · exact ⟨w, fun h' => huw (h.trans h'.symm)⟩
    · exact ⟨u, h⟩
  obtain ⟨p⟩ := hG.preconnected v y
  cases p with
  | nil => exact absurd rfl hy
  | cons h _ => exact ⟨_, h⟩

end HEnt

open HEnt

/-- **Proposition 4.5(1)** (`prop:counterex`), the `L`, `κ_Hilb`, `κ_P`, `κ_m` parts: `X_5` and the stars of
`Λ(X_5)`. -/
theorem prop_counterex5_hilb_of (h2 : stmt_thm_sntks_hilb) : stmt_prop_counterex5_hilb := by
  obtain ⟨X, hX, hc, hcf, hdeg, hL, hP, hM⟩ := prop_counterex5_P
  refine ⟨X, hX, hc, hcf, hdeg, hL, ?_, hP, hM⟩
  have hK := star_decomp X hdeg
  have hiso : ∀ e, ∃ f, (lineGraphOf X).Adj e f := noIso_of_cover hK (by norm_num) fun e =>
    ⟨e.1.out.1, by simp only [mem_filter, mem_univ, true_and]; exact Sym2.out_fst_mem e.1⟩
  have h := hilb_lt_of h2 (by norm_num) (by norm_num) hK hiso (by norm_num; exact hL)
  norm_num at h
  exact h

/-- **Proposition 4.5(2)** (`prop:counterex`), the `L`, `κ_Hilb`, `κ_P`, `κ_m` parts, from the `L`, `κ_P`, `κ_m`
parts for the same witnesses. -/
theorem prop_counterex_ge7_hilb_of (h2 : stmt_thm_sntks_hilb) (h7 : stmt_prop_counterex_ge7_P) :
    stmt_prop_counterex_ge7_hilb := by
  intro s hs
  obtain ⟨V, hF, hD, G, hA, t, K, ht, hK, hconn, hL, hP, hM⟩ := h7 s hs
  refine ⟨V, hF, hD, G, hA, t, K, ht, hK, hconn, hL, ?_, hP, hM⟩
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by rw [(hK.1 ⟨0, ht⟩).1]; omega : 1 < (K ⟨0, ht⟩).card)
  exact hilb_lt_of h2 (by omega) ht hK (noIso_of_connected hconn huw) hL

/-- **Theorem 6.5(2)** (`thm:divisibility`), the `κ_Hilb` part. -/
theorem thm_divisibility_2_hilb_of (h2 : stmt_thm_sntks_hilb) : stmt_thm_divisibility_2_hilb := by
  intro n k hk hn h5 hL
  obtain ⟨hLt, -, -⟩ := thm_divisibility_2_LP n k hk hn h5 hL
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k - 1} = n.choose (k - 1) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (Fin (n.choose (k - 1)) ≃ {S : Finset (Fin n) // S.card = k - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hK := KJnKComb.decomp hk (by omega) e
  exact hilb_lt_of h2 (by omega) (Nat.choose_pos (by omega)) hK (johnson_no_isolated hk h5) hLt

/-- **Theorem 6.6** (`thm:twoprime`), the `κ_Hilb` part, from Theorems 6.5(2), (3). -/
theorem thm_twoprime_hilb_of (h2 : stmt_thm_sntks_hilb) : stmt_thm_twoprime_hilb := by
  intro p q hp hq hqp
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hp3 : 3 ≤ p := by omega
  have h6 : 3 * 2 ≤ p * q := Nat.mul_le_mul hp3 hq2
  have h2p : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
  have hdvd : p * q ∣ (Icc 1 p).lcm id :=
    ((Nat.coprime_primes hp hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd
      (Finset.dvd_lcm (mem_Icc.mpr ⟨by omega, le_rfl⟩)) (Finset.dvd_lcm (mem_Icc.mpr ⟨by omega, by omega⟩))
  obtain ⟨hn, h5, hL⟩ := thm_divisibility_3 p (p * q) hp3 hdvd (max_le (by omega) (by omega))
  have hs : p * q + p - 1 - p + 1 = p * q := by omega
  have h := thm_divisibility_2_hilb_of h2 (p * q + p - 1) p (by omega) hn h5 (by rw [hL, hs])
  rw [hs] at h
  exact h

/-- **Proposition 6.7** (`prop:j104_j114`), the `κ_Hilb` values. -/
theorem prop_j104_j114_hilb : stmt_prop_j104_j114_hilb := by
  obtain ⟨⟨hL1, hP1, -⟩, ⟨-, hL2, hP2, -⟩⟩ := prop_j104_j114
  exact ⟨hilb_eq_of hL1 hP1, hilb_eq_of hL2 hP2⟩

/-- **Theorem 6.9(2)** (`thm:jn3`), the `κ_Hilb` part. -/
theorem thm_jn3_main_hilb : stmt_thm_jn3_main_hilb := fun n hn => by
  obtain ⟨hL, hP, -⟩ := thm_jn3_main n hn
  exact hilb_eq_of hL hP

/-- **Theorem 6.9(3)** (`thm:jn3`), the case `n = 8`, the `κ_Hilb` part. -/
theorem thm_jn3_eight_hilb_of (h2 : stmt_thm_sntks_hilb) : stmt_thm_jn3_eight_hilb := by
  have hcard : Fintype.card {S : Finset (Fin 8) // S.card = 3 - 1} = (8 : ℕ).choose (3 - 1) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (Fin ((8 : ℕ).choose (3 - 1)) ≃ {S : Finset (Fin 8) // S.card = 3 - 1}) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hK := KJnKComb.decomp (n := 8) (k := 3) (by norm_num) (by norm_num) e
  have hc : ((8 - 3 + 1 : ℕ) : ℝ) ^ 2 / 4 * ((8 : ℕ).choose (3 - 1) : ℝ) = 252 := by
    norm_num [Nat.choose]
  have h := hilb_lt_of h2 (by norm_num) (Nat.choose_pos (by norm_num)) hK
    (johnson_no_isolated (n := 8) (k := 3) (by norm_num) (by norm_num)) (by rw [hc]; exact thm_jn3_eight.1)
  rw [hc] at h
  exact h

/-- **Corollary 6.13** (`cor:j94`), the `κ_Hilb` part, from Theorem 6.5(2) with `L(9,4) = 6`. -/
theorem cor_j94_hilb_of (h2 : stmt_thm_sntks_hilb) : stmt_cor_j94_hilb := by
  have hL : lcmL 9 4 = 9 - 4 + 1 := by decide
  have h := thm_divisibility_2_hilb_of h2 9 4 (by norm_num) (by norm_num) (by norm_num) hL
  have hc : ((9 - 4 + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose 9 (4 - 1) : ℝ) = 756 := by
    norm_num [Nat.choose]
  rw [hc] at h
  exact h

end PtolCAT0
