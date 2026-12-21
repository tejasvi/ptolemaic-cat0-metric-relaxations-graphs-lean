# FORMALIZATION.md: Lean 4 formalization of "Ptolemaic and CAT(0) Metric Relaxations of Clique-Decomposed Graphs: Aspect-Ratio Thresholds, Sharp Phase Transition, Uniform Stability, and Johnson Graphs"

This file is the inventory of the Lean 4 formalization accompanying the paper above (Tejasvi Singh Tomar, 2026;
Zenodo 10.5281/zenodo.25464870, concept 10.5281/zenodo.25464869; aiXiv 2612.07842). Line numbers below refer to
the paper's `main.tex`. The Lean project is the folder `lean/`; paths below are relative to `lean/`.

## 1. Summary
- **Formalized:** sixty-nine Lean theorems covering twenty-eight numbered results of the paper, in full or in the parts
  listed in the table of §2 — Lemma 1.1 (without the real-tree and hyperbolic entries), the CAT(0) ⇒ Ptolemaic theorem
  [FLS07] used in Lemma 1.1, Theorem 2.2 (the Ptolemaic consequence of part (1), and parts (2), (3)), Theorem 3.1 (all
  three parts, including the computer-assisted part (3), and all its remarks), Lemma 3.2, Theorem 3.3, Lemma 4.1
  (Hilbert spaces), Theorem 4.2 (part (1); the equivalence of (i), (iii), (v), (vi) in part (2)), Theorem 4.3, Lemma 4.4
  (`κ_P`, `κ_m`), Proposition 4.5(1) and (2) (`L`, `κ_Hilb`, `κ_P`, `κ_m`), Theorem 4.6 ((1) ⇔ (3) for every `s ≥ 2`,
  and (1) ⇒ (2)), Theorem 5.1 (both parts), Theorem 5.2 (in full), Theorem 5.4(2) (for every `t ≥ 7`, without the `t =
  7` equality, with the asymptotic clause), Lemma 5.3, Theorem 5.5 (part (1); part (2) without the NP-hardness
  conclusion), Theorem 6.1 (part (1); part (2) without the CAT(0) realization), Lemma 6.2 (the `κ_P` and `κ_m` values),
  Theorem 6.3 (both directions for `κ_P`, `SDP`, `κ_m`), Theorem 6.5 (parts (1), (3), and the `L`, `κ_Hilb`, `κ_P`,
  `κ_m` parts of (2)), Theorem 6.6 (the `L`, `κ_Hilb`, `κ_P`, `κ_m` parts), Proposition 6.7 (the `MAXCUT`, `L`,
  `κ_Hilb`, `κ_P`, `κ_m` values), Lemma 6.8, Theorem 6.9 (parts (1), (2) without the tree, hyperbolic and `κ` entries,
  the case `n = 7` of part (3), and the case `n = 8` of part (3) without them), Lemma 6.10, Theorem 6.11, Remark 6.12,
  and Corollary 6.13 (the `L`, `κ_Hilb`, `κ_{P,neg}`, `κ_P`, `κ_m` parts).
- **Not formalized:** see §4.
- **Axioms.** Every theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`
  (`audit/AxiomsPtolCAT0.lean`). There is no `sorry`, no `axiom`, and no `native_decide`.
- **No extra axiom and no named premise.** Every theorem is a self-contained proof from Mathlib; no result takes an
  external theorem as a hypothesis. In particular the CAT(0) ⇒ Ptolemaic theorem [FLS07] is proved (from the CN
  inequality, by comparison along geodesics and Ptolemy's inequality in the plane), and an integer rescaling of
  the exact rational certificate `c6_sos_cert.json` of Theorem 3.1(3) is checked by the Lean kernel (§3).

## 2. Theorem table
Definitions and statements `stmt_*` live in `PtolCAT0/Spec.lean`, …, `PtolCAT0/Spec19.lean`, `PtolCAT0/SpecHilb.lean`,
`PtolCAT0/SpecSts.lean`, `PtolCAT0/SpecApx2.lean` and `PtolCAT0/SpecPneg.lean`, with no proofs. The theorems are proved
as `PtolCAT0.X : stmt_X`; `PtolCAT0/Main.lean` assembles those combining several files. `PtolCAT0/DichotomyAll.lean`,
`MinT7.lean` and `CounterexGe7.lean`, imported by the root next to `Main`, prove the last two Theorem 4.6 rows and the
Proposition 4.5(2) row (from results assembled in `Main`) and the Theorem 5.4 row and the witness-clause row of Theorem
5.2(1) (from `FanoPad`, `FanoPadMain` and the hierarchy of Lemma 1.1). `PtolCAT0/MainB.lean`, also imported by the root,
assembles the `κ_Hilb` rows and the rows of the main inequality of Theorem 5.2(1) and of Theorem 5.2(2);
`PtolCAT0/MainC.lean`, also imported by the root, assembles the rows of the finite claim in the proof of Theorem 6.11,
Theorem 6.11, Remark 6.12, the "only if" direction of Theorem 6.3 and Theorem 6.9(3) for `n = 7`; `PtolCAT0/MainD.lean`,
also imported by the root, assembles the row of Theorem 5.5(2) and imports the `κ_{P,neg}` row of Corollary 6.13
(`PnegJ94B`).

| Paper item | main.tex | Lean statement | Lean theorem | Files |
|---|---|---|---|---|
| Lemma 1.1 (without `κ_tree`, `κ_ℍ`) | l.85 | `stmt_lem_hierarchy_core`, `stmt_lem_hierarchy_cat` | `lem_hierarchy_core`, `lem_hierarchy_cat` | `Capacity`, `NegType`, `Tripod`, `TripodL`, `SDPBound`, `Hierarchy`, `HierCat` |
| CAT(0) spaces are Ptolemaic [FLS07] (used in Lemma 1.1) | l.94 | `stmt_cat0_ptolemaic` | `cat0_ptolemaic` | `CatComparison`, `CatPtol` |
| Theorem 2.2(1), the Ptolemaic consequence | l.158 | `stmt_thm_sqrt2_ptol` | `thm_sqrt2_ptol` | `Sqrt2Ptol` |
| Theorem 2.2(2) | l.163 | `stmt_thm_sqrt2_sharp`, `stmt_thm_sqrt2_sharp_cat` | `thm_sqrt2_sharp`, `thm_sqrt2_sharp_cat` | `Sqrt2`, `Main` |
| Theorem 2.2(3) | l.164 | `stmt_thm_sqrt2_contrast` | `thm_sqrt2_contrast` | `Schoenberg`, `Contrast` |
| Theorem 3.1 (1)–(3) | l.208 | `stmt_thm_sixpt` | `thm_sixpt` | `SixPtA` ((1), (2)), `SixPtB*` ((3)), `Main` |
| Theorem 3.1(2), the asymptotic bound `(S_AB − S_AA − S_BB)/P_min ≥ 1/2 − O(P_min/S_AB)`: explicit uniform form (`P_max ≤ (1/2 + δ) S_AB` gives the constant `4/(1 − 2δ)`) | l.227 | `stmt_thm_sixpt_asym` | `thm_sixpt_asym` | `SixPtAsym` |
| Theorem 3.1(2), the asymptotic bound in the limit form of the paper (`P_min/S_AB → 0`, `P_max ≤ (1/2 + o(1)) S_AB`) | l.227 | `stmt_thm_sixpt_asym_lim` | `thm_sixpt_asym_lim` | `SixPtAsym` |
| Theorem 3.1(2), sharpness of the ratio `1/2` | l.227 | `stmt_thm_sixpt_half` | `thm_sixpt_half` | `SixPtR`, `SixPtHalf`, `Main` |
| Theorem 3.1(2), the case `c₃ = Ω(S_AB)` (explicit form) | l.227 | `stmt_thm_sixpt_c3` | `thm_sixpt_c3` | `SixPtR`, `Main` |
| Theorem 3.1(2), sharpness of the `c₃` bound on a rotated equilateral triangle | l.227 | `stmt_thm_sixpt_rot` | `thm_sixpt_rot` | `SixPtRot`, `Main` |
| Theorem 3.1(3), endpoints of the equality family | l.236 | `stmt_thm_sixpt_endpoints` | `thm_sixpt_endpoints` | `SixPtR`, `Main` |
| Theorem 3.1(3), `P_min = 0` when `S_AA = S_BB = S_AB/2` (derived from part (3); the paper also proves it directly) | l.236 | `stmt_thm_sixpt_pmin0` | `thm_sixpt_pmin0` | `SixPtR`, `Main` |
| Lemma 3.2 | l.336 | `stmt_lem_ks_kkt` | `lem_ks_kkt` | `CapQuad`, `KKT` |
| Theorem 3.3 | l.360 | `stmt_thm_diam1` | `thm_diam1` | `Diam1` |
| Lemma 4.1, the Hilbert-space part: every real Hilbert space has strict negative type | l.390 | `stmt_lem_snt_hilb` | `lem_snt_hilb` | `HilbA` |
| Theorem 4.2(1) | l.408 | `stmt_thm_sntks_1` | `thm_sntks_1` | `SntKs1` |
| Theorem 4.2(2), (i) ⇔ (v) ⇔ (vi) | l.408 | `stmt_thm_sntks_L` | `thm_sntks_L` | `SntKsOmega`, `SntKsReal`, `SntKsL` |
| Theorem 4.2(2), (iii) ⇔ (i): `κ_Hilb(G) = s²t/4` iff `L(G) = s²t/4` | l.408 | `stmt_thm_sntks_hilb` | `thm_sntks_hilb` | `HilbB` |
| Theorem 4.3 | l.442 | `stmt_thm_s4_conv` (and `stmt_thm_s4_conv_P`) | `thm_s4_conv` (and `thm_s4_conv_P`) | `S4Cut`, `S4Max`, `S4Conv`, `Main` |
| Lemma 4.4 (`κ_P`, `κ_m`) | l.459 | `stmt_lem_girth4_P` | `lem_girth4_P` | `TwoDist`, `Girth4` |
| Proposition 4.5(1) (`L`, `κ_P`, `κ_m`) | l.492 | `stmt_prop_counterex5_P` | `prop_counterex5_P` | `X5Graph`, `X5`, `X5Kappa`, `Dicho56`, `X5Main` |
| Proposition 4.5(1) (`κ_Hilb`, for the same witness): `κ_Hilb(Λ(X_5)) < 475` | l.492 | `stmt_prop_counterex5_hilb` | `prop_counterex5_hilb` | `HEntA`, `MainB` |
| Proposition 4.5(2) (`L`, `κ_P`, `κ_m`): for every `s ≥ 7` a connected `K_s`-decomposed graph with `L < s²t/4 = κ_P = κ_m` (the Lean proof uses a connected restriction of the Lazebnik–Ustimenko incidence structure `D(3, p)` instead of the paper's witnesses) | l.490 | `stmt_prop_counterex_ge7_P` | `prop_counterex_ge7_P` | `LUGraph`, `DichotomyAll`, `LUConnected`, `CounterexGe7` |
| Proposition 4.5(2) (`κ_Hilb`, for the same witness): `κ_Hilb < s²t/4` | l.490 | `stmt_prop_counterex_ge7_hilb` | `prop_counterex_ge7_hilb` | `HEntA`, `MainB` |
| Theorem 4.6, (1) ⇒ (3) and (1) ⇒ (2) | l.509 | `stmt_thm_dichotomy_small` | `thm_dichotomy_small` | `DichoGen`, `Dicho2`, `Dicho3`, `Dichotomy`, `Main` |
| Theorem 4.6, failure of (3) for `s ∈ {5, 6}` | l.509 | `stmt_thm_dichotomy_fail56` | `thm_dichotomy_fail56` | `Dicho56`, `X5Main` |
| Theorem 4.6, failure of (3) for every `s ≥ 7` (a `K_s`-decomposed graph with `κ_P = s²t/4 > L`; connectivity is not claimed; the Lean proof uses the clique expansion of a restriction of the Lazebnik–Ustimenko incidence structure `D(3, p)`, `p` prime, `p > s`, instead of the witnesses of Proposition 4.5(2)) | l.509 | `stmt_thm_dichotomy_fail_ge7` | `thm_dichotomy_fail_ge7` | `LUGraph`, `DichotomyAll` |
| Theorem 4.6, (1) ⇔ (3) for every `s ≥ 2` | l.509 | `stmt_thm_dichotomy_13` | `thm_dichotomy_13` | `DichotomyAll` |
| Theorem 5.1 | l.541 | `stmt_thm_bowtie` | `thm_bowtie` | `BowtieSix`, `BowtieReal`, `Bowtie`, `Main` |
| Theorem 5.2(1), the witness clauses: `c₄* ≤ 1167/1456` (a non-(2,2) `K_4`-decomposed graph with `t = 7` and `28 − κ_P ≤ 1167/1456`), and connected non-(2,2) examples with `4t − κ_P ≤ 1` for arbitrarily large `t` | l.586 | `stmt_thm_uniform_witness` | `thm_uniform_witness` | `FanoPad`, `FanoPadMain`, `MinT7` |
| Theorem 5.2(1), the main inequality: `κ ≤ κ_P ≤ 4t − 1/44` for every `K_4`-decomposed graph without a `(2,2)`-bipartition, that is, `c₄* ≥ 1/44` (proved without Theorem 5.4(1); see below) | l.586 | `stmt_thm_uniform_main` | `thm_uniform_main` | `Apx52A`, `Apx52B`, `Apx52C`, `MainB` |
| Theorem 5.2(2): `4t − κ ≥ 4t − κ_P ≥ ν₄*/44` for every `K_4`-decomposed graph | l.594 | `stmt_thm_uniform_packing` | `thm_uniform_packing` | `Nu4A`, `MainB` |
| Theorem 5.4(2), for every `t ≥ 7` without the computer-assisted equality at `t = 7`: a connected `K_4`-decomposed graph with no `(2,2)`-bipartition and `4t − κ_P ≤ 4t − L ≤ 1 − (5t − 1)²/(8t(t + 1)(2t − 1)) < 1` | l.649 | `stmt_thm_min_t7_2` | `thm_min_t7_2` | `FanoPad`, `FanoPadMain`, `MinT7` |
| Theorem 5.4(2), the asymptotic clause: the bound is `≤ 1 − 25/(16t) + 2/t²` | l.649 | `stmt_thm_min_t7_2_asymp` | `thm_min_t7_2_asymp` | `MinT7` |
| Lemma 5.3 | l.632 | `stmt_lem_deg2` | `lem_deg2` | `Petersen`, `Pairing`, `Deg2` |
| Theorem 5.5(1) | l.680 | `stmt_thm_apx_1` | `thm_apx_1` | `ApxGadget`, `ApxStep1`, `ApxStep2`, `Apx`, `ApxMain`, `Main` |
| Theorem 5.5(2), the gap-preserving reduction: for every E3-SAT formula `Φ` with `m ≥ 1` clauses, the explicit graph `G(Φ)` of the proof is `K_4`-decomposed with `48m ≤ t ≤ 51m`; if `Φ` is satisfiable, `MAXCUT = L = κ = κ_P = 4t`; if every assignment leaves at least `m/9` clauses unsatisfied, `κ ≤ κ_P ≤ (4 − 1/734400) t < (4 − 10⁻⁶) t` (the NP-hardness conclusion is not stated) | l.684 | `stmt_thm_apx_2` | `thm_apx_2` | `Apx2A`, `Apx2B`, `Apx2C`, `Apx2D`, `MainD` |
| Theorem 6.1(1) | l.726 | `stmt_thm_polytabloid_1` | `thm_polytabloid_1` | `Polytabloid`, `PolyMetric`, `Polytabloid1` |
| Theorem 6.1(2) (`κ_{P,neg}`, `κ_P`, `SDP`, `κ_m`) | l.736 | `stmt_thm_polytabloid_2_P` | `thm_polytabloid_2_P` | `Polytabloid2` |
| Lemma 6.2 (`κ_P`, `κ_m`) | l.780 | `stmt_lem_kjnk_kkt_P` | `lem_kjnk_kkt_P` | `KJnKAbs`, `KJnKComb`, `KJnK` |
| Theorem 6.3, "if" (`κ_P`, `SDP`, `κ_m`) | l.815 | `stmt_thm_all_jnk_P` | `thm_all_jnk_P` | `AllJnK` |
| Theorem 6.3, "only if" (`κ_P`, `SDP`, `κ_m`): on `J(7,3)`, `J(7,4)`, `J(8,4)`, `κ_P` is strictly below `SDP = κ_m`; hence `κ_P = SDP = κ_m = (s²/4) C(n, k′−1)` exactly when `(n, k′) ∉ {(7,3), (8,4)}` | l.815 | `stmt_thm_all_jnk_onlyif`, `stmt_thm_all_jnk_iff_P` | `thm_all_jnk_onlyif`, `thm_all_jnk_iff_P` | `J73F`, `J73G`, `MainC` |
| Theorem 6.5(1), (3) | l.844 | `stmt_thm_divisibility_1`, `stmt_thm_divisibility_3` | `thm_divisibility_1`, `thm_divisibility_3` | `Divisibility` |
| Theorem 6.5(2) (`L`, `κ_P`, `κ_m`) | l.848 | `stmt_thm_divisibility_2_LP` | `thm_divisibility_2_LP` | `JohnsonMain` |
| Theorem 6.5(2) (`κ_Hilb`) | l.848 | `stmt_thm_divisibility_2_hilb` | `thm_divisibility_2_hilb` | `HEntA`, `MainB` |
| Theorem 6.6 (`L`, `κ_P`, `κ_m`) | l.867 | `stmt_thm_twoprime_LP` | `thm_twoprime_LP` | `JohnsonMain` |
| Theorem 6.6 (`κ_Hilb`) | l.867 | `stmt_thm_twoprime_hilb` | `thm_twoprime_hilb` | `HEntA`, `MainB` |
| Proposition 6.7 (`MAXCUT`, `L`, `κ_P`, `κ_m`) | l.888 | `stmt_prop_j104_j114` | `prop_j104_j114` | `J104` |
| Proposition 6.7 (`κ_Hilb`): `κ_Hilb = 1470` on `J(10,4)` and `2640` on `J(11,4)` | l.888 | `stmt_prop_j104_j114_hilb` | `prop_j104_j114_hilb` | `HEntA` |
| Lemma 6.8 | l.902 | `stmt_lem_oddeven` | `lem_oddeven` | `OddEven` |
| Theorem 6.9(1) | l.925 | `stmt_thm_jn3_small` | `thm_jn3_small` | `JN3Small` |
| Theorem 6.9(2) (`L`, `κ_P`, `SDP`, `κ_m`, `MAXCUT`) | l.926 | `stmt_thm_jn3_main` | `thm_jn3_main` | `Jn3Asm`, `Jn3Case1`, `Jn3Case2`, `JN3Gap`, `JN3Iso`, `JN3Cyclic`, `Jn3`, `Jn3Main` |
| Theorem 6.9(2) (`κ_Hilb`): `κ_Hilb(J(n,3)) = B(n)` for `n ∈ {6} ∪ {n ≥ 9}` | l.926 | `stmt_thm_jn3_main_hilb` | `thm_jn3_main_hilb` | `HEntA` |
| Theorem 6.9(3), `n = 8` (`L`, `κ_P`, `SDP`, `κ_m`) | l.934 | `stmt_thm_jn3_eight` | `thm_jn3_eight` | `JN3Eight` |
| Theorem 6.9(3), `n = 8` (`κ_Hilb`): `κ_Hilb(J(8,3)) < 252` | l.934 | `stmt_thm_jn3_eight_hilb` | `thm_jn3_eight_hilb` | `HEntA`, `MainB` |
| Theorem 6.9(3), `n = 7` (`κ_P`, `SDP`, `κ_m`): `κ(J(7,3)) ≤ κ_P(J(7,3)) < B(7) = 525/4 = SDP = κ_m` | l.933 | `stmt_thm_jn3_seven` | `thm_jn3_seven` | `J73F`, `J73G`, `MainC` |
| Lemma 6.10 (with its exact constants) | l.956 | `stmt_lem_lk6_quant` | `lem_lk6_quant` | `Lk6A`, `Lk6B`, `Lk6C`, `Lk6D`, `Lk6E` |
| Theorem 6.11: `κ ≤ κ_P ≤ 525/4 − 1/45000 < 525/4 = SDP = κ_m` on `J(7,3)`; `κ ≤ κ_P ≤ 350 − 1/16875 < 350 = SDP = κ_m` on `J(8,4)` | l.1001 | `stmt_thm_j73_gap` | `thm_j73_gap` | `J73A`, `J73B`, `J73C`, `J73D`, `J73E`, `J73G`, `MainC` |
| The finite claim in the proof of Theorem 6.11: no map from the triples of `[7]` to three colours gives every pair-clique the profile `(2,2,1)` (proved by a short argument; see below) | l.1028 | `stmt_j73_sts` | `j73_sts` | `StsA`, `StsB`, `StsC`, `MainC` |
| Remark 6.12: `κ_P(J(k+4,k)) ≤ (25/4 − 1/945000) C(k+4, k−1)` for `k ≥ 3`; the `K_{k+1}` bound for `k ≥ 5`; equality for `k = 1, 2`; hence `J(7,3)`, `J(8,4)` are the only cases `n − k = 4` with `κ_P < SDP = (25/4) C(n, k−1)` | l.1037 | `stmt_rem_jk4` | `rem_jk4` | `J73E`, `J73F`, `J73G`, `MainC` |
| Corollary 6.13 (`L`, `κ_P`, `κ_m`) | l.1041 | `stmt_cor_j94_LP` | `cor_j94_LP` | `Main` |
| Corollary 6.13 (`κ_Hilb`): `κ_Hilb(J(9,4)) < 756` | l.1041 | `stmt_cor_j94_hilb` | `cor_j94_hilb` | `HEntA`, `MainB` |
| Corollary 6.13 (`κ_{P,neg}`): `κ_{P,neg}(J(9,4)) = 756` | l.1041 | `stmt_cor_j94_Pneg` | `cor_j94_Pneg` | `PnegJ94A`, `PnegJ94B` |

The main inequality of Theorem 5.2(1) is proved without the computer-assisted Theorem 5.4(1). The paper uses Theorem
5.4(1) only to obtain `t ≥ 7` for a connected non-`(2,2)`-bipartitionable configuration, hence `δ₀ ≤ Δ/7` (l.602); `t ≥
3` suffices (one clique, or two cliques sharing a vertex, is `(2,2)`-bipartitionable; Lemma 5.3), since `δ₀ ≤ Δ/3 <
1/132 < (47/528)²` makes every cross edge longer than `1/2 − 1/528 − 47/528 = 9/22`, and the rest of the proof
(l.608–614) goes through with `r = 9/44`, the telescoping bound being `≤ 9Δ < 9/44 = r`. The bowtie bound used there,
Theorem 5.1(2) (computer-assisted in the paper), is `thm_bowtie`, proved in Lean. Theorem 5.2(2) follows from the main
inequality applied to each sub-configuration `𝓕 ∈ 𝒪₄`, averaged over a fractional packing (`ν₄*` is `nu4`, the supremum
of the paper's linear program, which is attained).

The finite claim in the proof of Theorem 6.11, which the paper settles by an exhaustive computer search over the Fano
planes (l.1028), is proved by a short argument instead of a search: every Steiner triple system on `[7]` is the image of
the standard Fano plane under a permutation; for the standard plane, the pair conditions force exactly two triples of
one colour in the complement of each line (a linear consequence), and counting the special points of the seven lines in
two ways gives `3W = 7` for their number `W`, a contradiction (`StsA.lean`, `StsB.lean`, `StsC.lean`). These three files
are generated by scripts of this formalization, named in their headers (the linear certificates and the case
enumerations are computed by the scripts), and are checked by the Lean kernel like the other files. The numerical part
of Theorem 6.11 bounds `√2`, `√3`, `√6` and `1/√(6√2 − 8)` by rationals directly, instead of the paper's rational bounds
for `√105` and `√210`.

The `SDP` values of Lemma 6.2, Theorem 6.5(2), Theorem 6.6, Proposition 6.7 and Corollary 6.13 are instances of
`thm_polytabloid_1`, which gives `SDP(J(n,k)) = (s²/4) C(n, k−1)` for every `1 ≤ k ≤ n/2`. In `Polytabloid.lean`,
`G₀ ⪰ 0` is proved from the identity `G₀² = c G₀` with `c = (n − k + 1)/(n − 2k + 1)` (from the recursion
`(j + 1) f(j) + (m − j) f(j + 1) = 0` for `f(j) = (−1)^j / C(m, j)` and `∂G₀ = 0`), instead of the paper's
Gram decomposition over ordered pair systems.

## 3. How the certificate of Theorem 3.1(3) is checked
`PtolCAT0/SixPtBCertData.lean` holds integer data derived from the paper's certificate `c6_sos_cert.json`: the
`G_12`-symmetric `45 × 45` Gram matrix expanded from its orbit representatives, and the 17-term Handelman
multipliers, rescaled by a common integer factor `certN`. `PtolCAT0/SixPtBCheck.lean` checks, in the
Lean kernel and over `ℤ`:
- the polynomial identity `certN · Ψ₈ = m₂ᵀ (G₀ + Σ_t c_t u_t v_tᵀ) m₂`, both sides normalized as integer
  polynomials and compared by `rfl` (each Handelman product of the case is rewritten as a product of four of the
  21 cone forms, leaving 65 distinct terms);
- `yᵀ G₀ y ≥ 0` for all `y` (all that the proof needs), by fraction-free (Bareiss) elimination with a divisibility
  check at every step and all 45 pivots positive;
- positivity of the weights `c_t`.
Soundness lemmas transfer the integer identity to the real evaluation used in `SixPtBCase34.lean`, on which
`SixPtBGlobal.lean` and `SixPtBFinal.lean` build. The two kernel checks raise `maxRecDepth` and `maxHeartbeats`
locally (`set_option … in` on exactly those two declarations); nothing else changes an option affecting what is
checked.

The finite profile checks of Proposition 6.7 (`J104.lean`: all `3`-subsets of `ℤ₁₀` and `𝔽₁₁`, with the colourings
encoded as bitmask tables) are proved by `decide` and re-checked by the Lean kernel.

## 4. Not formalized
- Proposition 2.1 and the isometric CAT(0) embedding of Theorem 2.2(1) (CAT(0) cubical complexes via Gromov's link
  condition).
- The real-tree and hyperbolic entries `κ_tree`, `κ_ℍ` of Lemma 1.1; the real-tree and hyperbolic parts of Lemma 4.1;
  items (ii) and (iv) of Theorem 4.2(2).
- The CAT(0) realization and the `κ` value in Lemma 4.4, the `κ_tree`, `κ_ℍ`, `κ` values in Proposition 4.5(1)
  and (2), the implication (2) ⇒ (1) of Theorem 4.6 (which needs the `κ` values).
- Theorem 5.4(1) and the `t = 7` equality of Theorem 5.4(2) (both computer-assisted), the NP-hardness conclusion of
  Theorem 5.5(2) (it rests on [Hastad01, Theorem 6.5] and on the polynomial-time computability of `G(Φ)`, which are not
  stated; the reduction `G(Φ)` and its two gap implications are formalized).
- The CAT(0) realization and the `κ_{CAT,neg}`, `κ` values in Theorem 6.1(2), the `κ` (CAT(0)) value of Lemma 6.2, the
  `κ` value of Theorem 6.3, Proposition 6.4, the `κ_tree`, `κ_ℍ`, `κ`, `κ_{CAT,neg}` parts of Theorem 6.5(2) and Theorem
  6.6, the `κ_tree`, `κ_ℍ`, `κ` values of Proposition 6.7, the `κ_tree`, `κ_ℍ`, `κ`, `κ_{CAT,neg}` entries of Theorem
  6.9, the `κ_tree`, `κ_ℍ`, `κ` parts of Corollary 6.13, and Section 7.
