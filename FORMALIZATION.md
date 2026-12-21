# FORMALIZATION.md: Lean 4 formalization of "Ptolemaic and CAT(0) Metric Relaxations of Clique-Decomposed Graphs: Aspect-Ratio Thresholds, Sharp Phase Transition, Uniform Stability, and Johnson Graphs"

This file is the inventory of the Lean 4 formalization accompanying the paper above (Tejasvi Singh Tomar, 2026;
Zenodo 10.5281/zenodo.25464870, concept 10.5281/zenodo.25464869; aiXiv 2612.07842). Line numbers below refer to
the paper's `main.tex`. The Lean project is the folder `lean/`; paths below are relative to `lean/`.

## 1. Summary
- **Formalized:** forty-two Lean theorems covering twenty-two numbered results of the paper, in full or in the parts
  listed in the table of §2 — Lemma 1.1 (without the real-tree and hyperbolic entries), the CAT(0) ⇒ Ptolemaic theorem
  [FLS07] used in Lemma 1.1, Theorem 2.2 (the Ptolemaic consequence of part (1), and parts (2), (3)), Theorem 3.1 (all
  three parts, including the computer-assisted part (3), and all its remarks), Lemma 3.2,
  Theorem 3.3, Theorem 4.2 (part (1); the equivalence of (i), (v), (vi) in part (2)), Theorem 4.3, Lemma 4.4 (`κ_P`,
  `κ_m`), Proposition 4.5(1) (`L`, `κ_P`, `κ_m`), Theorem 4.6 ((1) ⇒ (3) ⇒ (2), and the failure of (3) for
  `s ∈ {5, 6}`), Theorem 5.1 (both parts), Lemma 5.3, Theorem 5.5(1), Theorem 6.1 (part (1); part (2) without the CAT(0)
  realization), Lemma 6.2 (the `κ_P` and `κ_m` values), Theorem 6.3 (the "if" direction for `κ_P`, `SDP`, `κ_m`),
  Theorem 6.5 (parts (1), (3), and the `L`, `κ_P`, `κ_m` parts of (2)), Theorem 6.6 (the `L`, `κ_P`, `κ_m` parts),
  Proposition 6.7 (the `MAXCUT`, `L`, `κ_P`, `κ_m` values), Lemma 6.8, Theorem 6.9 (parts (1), (2) without the tree,
  Hilbert, hyperbolic and `κ` entries, and the case `n = 8` of part (3) without them), and Corollary 6.13 (the `L`,
  `κ_P`, `κ_m` parts).
- **Not formalized:** see §4.
- **Axioms.** Every theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`
  (`audit/AxiomsPtolCAT0.lean`). There is no `sorry`, no `axiom`, and no `native_decide`.
- **No extra axiom and no named premise.** Every theorem is a self-contained proof from Mathlib; no result takes an
  external theorem as a hypothesis. In particular the CAT(0) ⇒ Ptolemaic theorem [FLS07] is proved (from the CN
  inequality, by comparison along geodesics and Ptolemy's inequality in the plane), and an integer rescaling of
  the exact rational certificate `c6_sos_cert.json` of Theorem 3.1(3) is checked by the Lean kernel (§3).

## 2. Theorem table
Definitions and statements `stmt_*` live in `PtolCAT0/Spec.lean`, …, `PtolCAT0/Spec14.lean`, with no proofs. The
theorems are proved as `PtolCAT0.X : stmt_X`; `PtolCAT0/Main.lean` assembles those combining several files.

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
| Theorem 4.2(1) | l.408 | `stmt_thm_sntks_1` | `thm_sntks_1` | `SntKs1` |
| Theorem 4.2(2), (i) ⇔ (v) ⇔ (vi) | l.408 | `stmt_thm_sntks_L` | `thm_sntks_L` | `SntKsOmega`, `SntKsReal`, `SntKsL` |
| Theorem 4.3 | l.442 | `stmt_thm_s4_conv` (and `stmt_thm_s4_conv_P`) | `thm_s4_conv` (and `thm_s4_conv_P`) | `S4Cut`, `S4Max`, `S4Conv`, `Main` |
| Lemma 4.4 (`κ_P`, `κ_m`) | l.459 | `stmt_lem_girth4_P` | `lem_girth4_P` | `TwoDist`, `Girth4` |
| Proposition 4.5(1) (`L`, `κ_P`, `κ_m`) | l.492 | `stmt_prop_counterex5_P` | `prop_counterex5_P` | `X5Graph`, `X5`, `X5Kappa`, `Dicho56`, `X5Main` |
| Theorem 4.6, (1) ⇒ (3) ⇒ (2) | l.509 | `stmt_thm_dichotomy_small` | `thm_dichotomy_small` | `DichoGen`, `Dicho2`, `Dicho3`, `Dichotomy`, `Main` |
| Theorem 4.6, failure of (3) for `s ∈ {5, 6}` | l.509 | `stmt_thm_dichotomy_fail56` | `thm_dichotomy_fail56` | `Dicho56`, `X5Main` |
| Theorem 5.1 | l.541 | `stmt_thm_bowtie` | `thm_bowtie` | `BowtieSix`, `BowtieReal`, `Bowtie`, `Main` |
| Lemma 5.3 | l.632 | `stmt_lem_deg2` | `lem_deg2` | `Petersen`, `Pairing`, `Deg2` |
| Theorem 5.5(1) | l.680 | `stmt_thm_apx_1` | `thm_apx_1` | `ApxGadget`, `ApxStep1`, `ApxStep2`, `Apx`, `ApxMain`, `Main` |
| Theorem 6.1(1) | l.726 | `stmt_thm_polytabloid_1` | `thm_polytabloid_1` | `Polytabloid`, `PolyMetric`, `Polytabloid1` |
| Theorem 6.1(2) (`κ_{P,neg}`, `κ_P`, `SDP`, `κ_m`) | l.736 | `stmt_thm_polytabloid_2_P` | `thm_polytabloid_2_P` | `Polytabloid2` |
| Lemma 6.2 (`κ_P`, `κ_m`) | l.780 | `stmt_lem_kjnk_kkt_P` | `lem_kjnk_kkt_P` | `KJnKAbs`, `KJnKComb`, `KJnK` |
| Theorem 6.3, "if" (`κ_P`, `SDP`, `κ_m`) | l.815 | `stmt_thm_all_jnk_P` | `thm_all_jnk_P` | `AllJnK` |
| Theorem 6.5(1), (3) | l.844 | `stmt_thm_divisibility_1`, `stmt_thm_divisibility_3` | `thm_divisibility_1`, `thm_divisibility_3` | `Divisibility` |
| Theorem 6.5(2) (`L`, `κ_P`, `κ_m`) | l.848 | `stmt_thm_divisibility_2_LP` | `thm_divisibility_2_LP` | `JohnsonMain` |
| Theorem 6.6 (`L`, `κ_P`, `κ_m`) | l.867 | `stmt_thm_twoprime_LP` | `thm_twoprime_LP` | `JohnsonMain` |
| Proposition 6.7 (`MAXCUT`, `L`, `κ_P`, `κ_m`) | l.888 | `stmt_prop_j104_j114` | `prop_j104_j114` | `J104` |
| Lemma 6.8 | l.902 | `stmt_lem_oddeven` | `lem_oddeven` | `OddEven` |
| Theorem 6.9(1) | l.925 | `stmt_thm_jn3_small` | `thm_jn3_small` | `JN3Small` |
| Theorem 6.9(2) (`L`, `κ_P`, `SDP`, `κ_m`, `MAXCUT`) | l.926 | `stmt_thm_jn3_main` | `thm_jn3_main` | `Jn3Asm`, `Jn3Case1`, `Jn3Case2`, `JN3Gap`, `JN3Iso`, `JN3Cyclic`, `Jn3`, `Jn3Main` |
| Theorem 6.9(3), `n = 8` (`L`, `κ_P`, `SDP`, `κ_m`) | l.934 | `stmt_thm_jn3_eight` | `thm_jn3_eight` | `JN3Eight` |
| Corollary 6.13 (`L`, `κ_P`, `κ_m`) | l.1041 | `stmt_cor_j94_LP` | `cor_j94_LP` | `Main` |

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
- The real-tree and hyperbolic entries `κ_tree`, `κ_ℍ` of Lemma 1.1; Lemma 4.1; items (ii)–(iv) of Theorem 4.2(2).
- The CAT(0) realization and the `κ` value in Lemma 4.4, Proposition 4.5(2), the `κ_tree`, `κ_Hilb`, `κ_ℍ`, `κ` values
  in Proposition 4.5(1), the implication (2) ⇒ (1) of Theorem 4.6 (which needs the `κ` values), and (3) ⇒ (1) for `s ≥
  7`.
- Theorem 5.2, Theorem 5.4, Theorem 5.5(2) (APX-hardness, which rests on [Hastad01, Theorem 6.5]).
- The CAT(0) realization and the `κ_{CAT,neg}`, `κ` values in Theorem 6.1(2), the `κ` (CAT(0)) value of Lemma 6.2, the
  `κ` value and the "only if" direction of Theorem 6.3, Proposition 6.4, the `κ_tree`, `κ_Hilb`, `κ_ℍ`, `κ`,
  `κ_{CAT,neg}` parts of Theorem 6.5(2) and Theorem 6.6, the `κ_tree`, `κ_Hilb`, `κ_ℍ`, `κ` values of Proposition 6.7,
  the `κ_tree`, `κ_Hilb`, `κ_ℍ`, `κ`, `κ_{CAT,neg}` entries and the case `n = 7` of Theorem 6.9, Lemma 6.10, Theorem
  6.11, Remark 6.12, the `κ_tree`, `κ_Hilb`, `κ_ℍ`, `κ`, `κ_{P,neg}` parts of Corollary 6.13, and Section 7.
