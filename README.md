# Lean 4 formalization of "Ptolemaic and CAT(0) Metric Relaxations of Clique-Decomposed Graphs: Aspect-Ratio Thresholds, Sharp Phase Transition, Uniform Stability, and Johnson Graphs"

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of twenty-two numbered results of the paper above (Tejasvi Singh Tomar,
2026; Zenodo 10.5281/zenodo.25464870, concept 10.5281/zenodo.25464869; aiXiv 2612.07842), in full or in the parts
listed below, together with the theorem that CAT(0) spaces are Ptolemaic [FLS07] used in Lemma 1.1 (forty-two
Lean theorems in total). Every proof uses **no extra axiom**, no `sorry`, no `axiom`, and no `native_decide` — depending
only on `propext`, `Classical.choice`, and `Quot.sound` — and no theorem takes an external named premise. An integer
rescaling of the exact rational certificate of Theorem 3.1(3) (`c6_sos_cert.json` of the paper package) is checked
by the Lean kernel. The formalized results are:
- **Section 1:** Lemma 1.1 (`MAXCUT ≤ L ≤ κ_Hilb ≤ κ_{CAT,neg} ≤ κ ≤ κ_P ≤ κ_m`, `κ_Hilb ≤ κ_{P,neg} ≤ κ_P`,
  `κ_{CAT,neg} ≤ κ_{P,neg} ≤ SDP`, and `SDP, κ_m ≤ s²t/4` when `E(G)` partitions into `t` cliques of size `s`; the
  real-tree and hyperbolic entries are not formalized) and the theorem that every pseudometric induced by a map into a
  CAT(0) space is Ptolemaic [FLS07] (proved from the CN inequality);
- **Section 2:** Theorem 2.2 — the Ptolemaic consequence of part (1) (a finite pseudometric with
  `d_max ≤ √2 d_min` is Ptolemaic), part (2) (for every `α > √2` a four-point metric of aspect ratio `α` that is not
  Ptolemaic, hence induced by no map into a CAT(0) space), and part (3) (the sharp Hilbert-space threshold
  `√(1 + 2/(n−2))` and negative-type threshold `n/(n−2)` for even `n`);
- **Section 3:** Theorem 3.1 (six-point Ptolemaic stability, all three parts: the bound with constant `3 − 2√2` and its
  equality case, the rational and `c₂` bounds, and the computer-assisted bound `2√(S_AA S_BB) ≤ S_AB − (3 − 2√2) P_min`
  with its equality characterization and the division-free bounds; and its remarks: the asymptotic bound
  `(S_AB − S_AA − S_BB)/P_min ≥ 1/2 − O(P_min/S_AB)` (in an explicit uniform form and in the limit form of the paper),
  the family showing that the ratio `1/2` is sharp, an explicit form of the bound when `c₃ = Ω(S_AB)` and its
  sharpness on a rotated planar equilateral triangle, the endpoints of the equality family, and `P_min = 0` when
  `S_AA = S_BB = S_AB/2`),
  Lemma 3.2 (single-clique KKT bounds), Theorem 3.3 (diameter-1 collapse to MAXCUT);
- **Section 4:** Theorem 4.2(1) (constant profiles for maps into spaces of strict negative type), Theorem 4.2(2) (the
  equivalence of (i), (v), (vi): `L(G) = s²t/4` iff some map gives every clique the same profile with entries at most
  `⌊s/2⌋`), Theorem 4.3 (a `(2,2)`-bipartition exists iff `MAXCUT = 4t` iff `L = 4t` iff `κ = 4t` iff `κ_P = 4t`),
  Lemma 4.4 (for a linear `s`-uniform hypergraph of girth `≥ 4`, `s ≥ 7`, without isolated vertices, `κ_P = κ_m =
  (s²/4) t` on its clique expansion), Proposition 4.5(1) (an explicit connected triangle-free `5`-regular graph `X_5`
  on `76` vertices with `L(Λ(X_5)) < 475 = κ_P(Λ(X_5)) = κ_m(Λ(X_5))`), Theorem 4.6 (for `s ∈ {2, 3, 4}`, `κ_P =
  s²t/4` or `κ = s²t/4` implies `L = s²t/4`; for `s ∈ {5, 6}` a connected `K_s`-decomposed graph with `κ_P = s²t/4 >
  L`, so that (3) fails);
- **Section 5:** Theorem 5.1 (`K_4`-bowtie stability, both parts), Lemma 5.3 (degree-≤2 linear 4-uniform hypergraphs
  are `(2,2)`-bipartitionable), Theorem 5.5(1) (anchored linear defect bound: if `G` contains `m ≥ 1` pairwise
  clique-disjoint copies of the negation/anchor gadget `A_0`, then `4t − κ_P(G) ≥ min(β_4(G)/25, m/14400)`);
- **Section 6:** Theorem 6.1 (the polytabloid matrix `G₀ ⪰ 0` with `∂G₀ = 0`, the negative-type pseudometric `d₀ = (1
  − G₀)/2` with `Cq(d₀) = 1`, hence `SDP(J(n,k)) = κ_m(J(n,k)) = (s²/4) C(n, k−1)` for all `1 ≤ k ≤ n/2`; and, in the
  cases (a)–(c) of part (2), aspect ratio `≤ √2` and `κ_{P,neg} = κ_P = SDP = κ_m`), Lemma 6.2 (`κ_P(J(n,k)) =
  κ_m(J(n,k)) = (s²/4) C(n, k−1)` for `n − k ≥ 5`), Theorem 6.3 (the "if" direction for `κ_P`, `SDP`, `κ_m`: `κ_P =
  SDP = κ_m = (s²/4) C(n, k'−1)`, `k' = min(k, n−k)`, `s = n − k' + 1`, on every `J(n,k)` with `(n, k') ∉ {(7,3),
  (8,4)}`), Theorem 6.5 (divisibility obstructions: parts (1) and (3), and `L(J(n,k)) < (s²/4) C(n, k−1) = κ_P = κ_m`
  in part (2)), Theorem 6.6 (`L < (p²q²/4) C(pq+p−1, p−1) = κ_P = κ_m` on `J(pq+p−1, p)` for primes `q < p`),
  Proposition 6.7 (`L = κ_P = κ_m = 1470` on `J(10,4)` and `MAXCUT = L = κ_P = κ_m = 2640` on `J(11,4)`), Lemma 6.8
  (odd–even difference decomposition, every `m ≥ 3`), Theorem 6.9 (classification of `J(n,3)`: `MAXCUT = L = κ_P = SDP
  = κ_m` on `J(4,3)` and `J(5,3)`; `L = κ_P = SDP = κ_m = B(n)` for `n ∈ {6} ∪ {n ≥ 9}` by four explicit
  balanced-profile constructions, with `MAXCUT = B(n)` for `n ≡ 2 (mod 4)` and `MAXCUT < B(n)` for `n ≡ 0 (mod 4)`, `n
  ≥ 12`; and `L(J(8,3)) < 252 = κ_P = SDP = κ_m`), Corollary 6.13 (`L(J(9,4)) < 756 = κ_P = κ_m`).

Not formalized are, in particular, Proposition 2.1 and the CAT(0) embedding of Theorem 2.2(1) (cubical complexes),
Lemma 4.1 and the real-tree, Hilbert and hyperbolic items of Theorem 4.2(2), the CAT(0) value in Lemma 4.4,
Proposition 4.5(2) and the `κ_tree`, `κ_Hilb`, `κ_ℍ`, `κ` values in 4.5(1), the implication (2) ⇒ (1) of Theorem 4.6
(which needs the `κ` values) and (3) ⇒ (1) for `s ≥ 7`, Theorems 5.2, 5.4, 6.11, Theorem 5.5(2) (APX-hardness), the
"only if" direction of Theorem 6.3, Proposition 6.4, Lemma 6.10, the CAT(0) parts of the Section 6 results and their
other omitted invariants, and Section 7. The full inventory is **`FORMALIZATION.md`**.

## Layout
- `lean/PtolCAT0/Spec.lean`, `Spec2.lean`, `Spec3.lean`, `Spec4.lean`, `Spec5.lean`, `Spec6.lean`, `Spec7.lean`,
  `Spec8.lean`, `Spec9.lean`, `Spec10.lean`, `Spec11.lean`, `Spec12.lean`, `Spec13.lean`, `Spec14.lean`: definitions
  and the statements `stmt_*` (no proofs).
- `lean/PtolCAT0/Capacity.lean`, `CapQuad.lean`, `NegType.lean`, `Tripod.lean`, `TripodL.lean`, `SDPBound.lean`,
  `Hierarchy.lean`, `CatComparison.lean`, `CatPtol.lean`, `HierCat.lean`: Section 1 (Lemma 1.1, CAT(0) ⇒ Ptolemaic).
- `lean/PtolCAT0/Sqrt2Ptol.lean`, `Sqrt2.lean`, `Schoenberg.lean`, `Contrast.lean`: Section 2 (Theorem 2.2).
- `lean/PtolCAT0/SixPtA.lean` (Theorem 3.1(1),(2)); `SixPtBPoly.lean`, `SixPtBCertData.lean`, `SixPtBCheck.lean`,
  `SixPtBCert.lean`, `SixPtBCfg.lean`, `SixPtBCase34.lean`, `SixPtBGlobal.lean`, `SixPtBFinal.lean`
  (Theorem 3.1(3) and its certificate); `KKT.lean` (Lemma 3.2); `Diam1.lean` (Theorem 3.3).
- `lean/PtolCAT0/SntKs1.lean`, `SntKsOmega.lean`, `SntKsReal.lean`, `SntKsL.lean`: Theorem 4.2. `S4Cut.lean`,
  `S4Max.lean`, `S4Conv.lean`: Theorem 4.3. `DichoGen.lean`, `Dicho2.lean`, `Dicho3.lean`, `Dichotomy.lean`,
  `Dicho56.lean`: Theorem 4.6. `X5Graph.lean`, `X5.lean`, `X5Kappa.lean`, `X5Main.lean`: Proposition 4.5(1).
- `lean/PtolCAT0/BowtieSix.lean`, `BowtieReal.lean`, `Bowtie.lean`: Theorem 5.1. `Petersen.lean`, `Pairing.lean`,
  `Deg2.lean`: Lemma 5.3. `ApxGadget.lean`, `ApxStep1.lean`, `ApxStep2.lean`, `Apx.lean`, `ApxMain.lean`: Theorem
  5.5(1).
- `lean/PtolCAT0/Polytabloid.lean`, `PolyMetric.lean`, `Polytabloid1.lean`, `Polytabloid2.lean`: Theorem 6.1.
  `KJnKAbs.lean`, `KJnKComb.lean`, `KJnK.lean`: Lemma 6.2. `Divisibility.lean`, `JohnsonMain.lean`:
  Theorems 6.5, 6.6. `J104.lean`: Proposition 6.7. `OddEven.lean`: Lemma 6.8.
  `JN3Small.lean`, `Jn3Asm.lean`, `Jn3Case1.lean`, `Jn3Case2.lean`, `JN3Gap.lean`, `JN3Iso.lean`, `JN3Cyclic.lean`,
  `Jn3.lean`, `Jn3Main.lean`, `JN3Eight.lean`: Theorem 6.9. `AllJnK.lean`: Theorem 6.3. `TwoDist.lean`,
  `Girth4.lean`: Lemma 4.4.
- `lean/PtolCAT0/SixPtR.lean`, `SixPtHalf.lean`, `SixPtRot.lean`, `SixPtAsym.lean`: the remarks of Theorem 3.1.
- `lean/PtolCAT0/Main.lean` (imported by root `lean/PtolCAT0.lean`): assembles all forty-two theorems.
- `lean/audit/AxiomsPtolCAT0.lean`: `#print axioms` and identity `example` checks for all forty-two theorems.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsPtolCAT0.lean` (prints the axioms of each theorem).
- How this release was checked: every module was compiled from source with `lean` in dependency order
  (same toolchain, options, and pinned Mathlib), and `audit/AxiomsPtolCAT0.lean` was run; `lake` itself was not
  run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
