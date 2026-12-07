# Formalization of arXiv:2501.13444v2: Explicit Construction of Quantum QC-LDPC Codes with Column Weight 2 and Girth 12

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Daiki Komoto and Kenta Kasai, *Explicit
Construction of Quantum Quasi-Cyclic Low-Density Parity-Check Codes with Column Weight 2 and Girth
12* (`arXiv:2501.13444v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

The notes below record verified mathematical statement discrepancies between the compiled LaTeX
source of Daiki Komoto and Kenta Kasai, *Explicit Construction of Quantum Quasi-Cyclic Low-Density
Parity-Check Codes with Column Weight 2 and Girth 12* (`arXiv:2501.13444v2`,
[https://arxiv.org/abs/2501.13444](https://arxiv.org/abs/2501.13444)), and the formalization in
`Papers/arxiv_2501_13444/`.

### 1. Theorem 9 (`\label{thr:q_nonbiqc_withgirth_12}`, `IEEE-conference-template-062824.tex:1231-1235`)

#### Note

Theorem 9 in `IEEE-conference-template-062824.tex:1231-1235` claims that the QC-LDPC matrix pair
constructed in Definition 5 (`\label{dfn:orthogonal-QC-LDPC-matrices}`, which only assumes even
$L \ge 6$ and positive $P$) satisfies Theorem 8.
The proof in `appendix.tex:188-200` checks expressions $x + 2^l + 2^{L-l+k}$ without reducing
modulo $P$. Without a lower bound on $P$, the condition can fail even when $P \ge 2^{L/2}$ and
girth $12$ holds.

#### Counterexamples (compiled and verified in Lean 4)

- At $L = 6$ ($m = 3$), $P = 25$: $2^0 + 2^3 = 9 \equiv 34 = 2^1 + 2^5 \pmod{25}$, disproving
  `FiniteFieldExtCondition` (`not_quantum_finiteFieldExtCondition_three_twentyFive` in
  `Papers/arxiv_2501_13444/QuantumOrthogonal.lean`).
- At $L = 12$ ($m = 6$), $P = 1764 > 2^{L/2}$: $2^2 + 2^{11} = 2052 \equiv 288 = 2^5 + 2^8
  \pmod{1764}$, again violating `FiniteFieldExtCondition`
  (`not_quantum_finiteFieldExtCondition_six_1764` in
  `Papers/arxiv_2501_13444/QuantumOrthogonal.lean`).

#### Repair proved in Lean 4

Assuming $P \ge 2^L$ (`2 ^ (2 * m) ≤ P`, in particular $P \ge 2^{L+1}$ from Theorem 7), every sum
$2^a + 2^b$ satisfies $0 < 2^a + 2^b < 2^L \le P$, restoring `FiniteFieldExtCondition` and
girth-$12$ finite-field extensions over `GaloisField 2 e` (`quantum_finiteFieldExtCondition`,
`quantum_galoisField_extension`, `quantum_galoisField_extension_girth_twelve`).

### 2. Theorem 12 (`\label{thr:spatial_coupling_girth12}`, `IEEE-conference-template-062824.tex:1506-1509`)

#### Note

Theorem 12 in `IEEE-conference-template-062824.tex:1506-1509` states that for any
$P \ge P_1 := 2^L(2^L + 1)$, the spatially coupled QC-LDPC matrix $H_X$ constructed in
Definition 10 achieves girth $12$. The proof cites
`\label{thr:QC-QLDPC-achieve-girth12}` (Theorem 7) together with Appendix D Lemma 19
(`\label{lmm:adjacent-section-no8cycle}`, `appendix.tex:231-234`).

While Lemma 19 holds unconditionally for all $P \ge P_1$ (no 8-cycle spans two adjacent sections),
Theorem 12 as stated does not hold for all $P \ge P_1$. In odd coupling sections ($i_c$ odd),
every CPM shift is scaled by $2^L$, so the unreduced shift sum $c^*$ of an intra-section 8-step
block sequence takes the form $2^L b_0^*$, which can reach values up to $2^L (2^{L+1} - 1) > P_1$.
When $\gcd(P, 2^L) > 1$, the modular congruence $2^L b_0^* \equiv 0 \pmod{P}$ can hold even when
$0 < |b_0^*| < 2^{L+1}$.

#### Counterexample (compiled and verified in Lean 4)

For $L = 6$ ($m = 3$), coupling number $n_c = 2$, and $P = P_1 = 2^6(2^6 + 1) = 4160$:
- Inside the odd coupling section $i_c = 1$, the 8-step intra-section cycle visiting columns
  `(1, .inl 1, -128)`, `(1, .inr 0, -2112)`, `(1, .inr 2, -3648)`, `(1, .inr 0, -4672)` and check
  rows `(1, 0)`, `(2, -64)`, `(1, -1600)`, `(2, -2624)` modulo $4160$ forms a genuine simple
  8-cycle in both `(scHX 3 4160 2).tannerGraph` and `(scHZ 3 4160 2).tannerGraph`.
- Consequently `(scHX 3 4160 2).tannerGraph.girth ≤ 8`, so neither `scHX 3 4160 2` nor
  `scHZ 3 4160 2` has girth $12$.
- Formalized in `Papers/arxiv_2501_13444/SpatialCoupling.lean`:
  - `Papers.arxiv_2501_13444.exists_eightCycle_scHX_counterexample`
  - `Papers.arxiv_2501_13444.scHX_counterexample_girth_le_eight`
  - `Papers.arxiv_2501_13444.scHX_counterexample_girth_ne_twelve`
  - `Papers.arxiv_2501_13444.scHZ_counterexample_girth_ne_twelve`
  - `Papers.arxiv_2501_13444.not_girth_twelve_scHX_counterexample`

#### Adjusted formulation proved in Lean 4

Replacing $P \ge P_1$ by either $P \ge 2^{2L+1}$ or $(P \ge P_1 \land \gcd(P, 2^L) = 1)$ (in
particular, $P \ge P_1$ with $P$ odd) restores girth $12$ for all even $L \ge 6$ and $n_c \ge 1$
for both binary `(scHX, scHZ)` and non-binary `SCNB-QC-LDPC` pairs `(scHGamma, scHDelta)` over
`GaloisField 2 e`:
- `Papers.arxiv_2501_13444.scHX_tannerGraph_girth_eq_twelve`
- `Papers.arxiv_2501_13444.scHZ_tannerGraph_girth_eq_twelve`
- `Papers.arxiv_2501_13444.scHX_girth_eq_twelve_of_even_two_pow_le`
- `Papers.arxiv_2501_13444.scHX_girth_eq_twelve_of_even_odd`
- `Papers.arxiv_2501_13444.sc_galoisField_extension_girth_twelve` (`MainResults.lean`)

### 3. Generalized Base-$n$ Threshold Remark (`IEEE-conference-template-062824.tex:1612-1613`)

#### Note

The concluding remark at `IEEE-conference-template-062824.tex:1612-1613` asserts that extending
the exponent base to $n > 2$ (and $n > 1$) preserves girth $12$ with thresholds
$P_0 = 2 n^{L-1}$ and $P_1 = 2 n^{L-1}(n^L + 1)$. Both thresholds do not hold as stated:
- For $n = 3$, binary uniqueness of sums fails at $P_0 = 2 \cdot 3^{L-1}$ (for example $2 \cdot 3^k$
  and $3^k + 3^k$ vs higher powers, or $3^5 + 3^4 - \dots$ identities modulo $P$); explicit simple
  8-cycles exist at $L = 6$ ($m = 3$) both at $P = 486 = P_0$ and at $P = 756 > P_0$ for the
  single-section matrix, and at $P = 551124 > 354780 = P_1$ inside odd section $i_c = 1$ for the
  spatially coupled matrix. (Note also that $n = 2$ gives $2 \cdot 2^{L-1} = 2^L < 2^{L+1}$.)

#### Counterexamples (compiled and verified in Lean 4)

Formalized in `Papers/arxiv_2501_13444/MainResults.lean`:
- `Papers.arxiv_2501_13444.baseThreeFullMatrix_486_girth_le_eight` ($L = 6, P = 486 = P_0$)
- `Papers.arxiv_2501_13444.baseThreeFullMatrix_756_girth_le_eight` ($L = 6, P = 756 > P_0$)
- `Papers.arxiv_2501_13444.baseThreeSCMatrix_551124_girth_le_eight` ($L = 6, n_c = 2, P = 551124 > P_1$)

### 4. Formalization Notes on Typographical and Structural Details

- **Appendix A Theorem 14 (`\label{thr:2nCycle_myung2006combinig_thr1}`, `appendix.tex:24-33`)**:
  Minimality of returning to $(j_0, l_0)$ at step $n$ with $f^*(x_0) = x_0$ produces a closed
  Tanner-graph walk of length $2n$ (`myung_yang_park_closedWalk_iff` in `ClassicalGirth.lean`),
  not necessarily a *simple* cycle (`w.IsCycle`) when an intermediate vertex/lift is revisited
  (`not_isCycle_of_blockWalkPerm_eq_self` in `ClassicalGirth.lean`); simple-cycle equivalence
  holds via `exists_isCycle_length_eq_two_mul_iff`.
- **Dimension typo in Definition 10 (`\label{dfn:SC-QC-LDPC-matrices}`, `IEEE-conference-template-062824.tex:1404`)**:
  The prose states that the spatially coupled parity-check pair $(H_X, H_Z)$ has size
  $(n_c + 1)P/2 \times n_c P L$. Stacking $n_c$ component matrices of size $2P \times PL$ so that
  consecutive sections overlap on $P$ rows yields $(n_c + 1)P$ rows, matching the proof of
  `\label{thr:SC-H_X-H_Z-equiv}` (`appendix.tex:218`, where $Q' \in \mathcal{M}_{(n_c + 1)P}$).
  In Lean 4, `scHX` and `scHZ` have row index `Fin (n_c + 1) × ZMod P` (cardinality $(n_c + 1)P$).
- **Boundary condition $n_c \ge 1$ in Definition 10 and Theorem 12**: When $n_c = 0$, the column
  index type is empty and the Tanner graph has no cycles (girth $0$). All spatially coupled
  girth-12 theorems require `1 ≤ n_c` (`n_c ≥ 1`), as stated in Definition 10.
- **Proposition 4 (`\label{prp:L=4-exists-8cycle}`, `IEEE-conference-template-062824.tex:794-798`)**:
  Proved in `Papers/arxiv_2501_13444/MainResults.lean`
  (`exists_eight_cycle_classicalFullMatrix_two`, `classicalFullMatrix_two_girth_le_eight`,
  `exists_eight_cycle_classicalFullMatrix_two_of_le`).
- **Row-reversal parameter in `\label{thr:H_X-H_Z-equiv}` (`appendix.tex:173`)**:
  The proof defines $R \in \mathcal{M}_{PL/2}$ via $-x + PJ - 1 \in \mathcal{F}_{PL/2}$, matching
  modulo-$Pm$ cyclic reversal combined with block-row reversal ($J$ blocks), formalized directly by
  `colSwapPerm` (`cyclicNegAdd (J - 1) l` and lift reversal `-x - 1`).

## Source & Attribution

- **Title**: *Explicit Construction of Quantum Quasi-Cyclic Low-Density Parity-Check Codes with Column Weight 2 and Girth 12*
- **Author(s)**: Daiki Komoto, Kenta Kasai
- **Copyright**: Copyright © 2025 Daiki Komoto, Kenta Kasai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13444 (`arXiv:2501.13444v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axioms**: Every theorem in this directory is proved strictly under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproven
  conjectures.
- **Discrepancies & Repairs Recorded in `## Formalization Notes`**:
  - **Theorem 9 (`\label{thr:q_nonbiqc_withgirth_12}`, `IEEE-conference-template-062824.tex:1231-1235`)**:
    false without a lower bound on $P$ (disproved at $L = 6, P = 25$ and even at girth-$12$
    $L = 12, P = 1764$); proved unconditionally under $P \ge 2^L$.
  - **Theorem 12 (`\label{thr:spatial_coupling_girth12}`, `IEEE-conference-template-062824.tex:1506-1509`)**:
    not holding as written at $P = P_1 := 2^L(2^L + 1)$ (explicit simple 8-cycle counterexample at
    $L = 6, n_c = 2, P = 4160 = P_1$). Proved under the sharp amended threshold ($P \ge 2^{2L+1}$,
    or $P \ge P_1$ with $\gcd(P, 2^L) = 1$, including all odd $P \ge P_1$), both for binary
    `(scHX, scHZ)` and non-binary `SCNB-QC-LDPC` pairs `(scHGamma, scHDelta)` over `GaloisField 2 e`.
  - **Concluding Base-$n > 2$ Threshold Remark (`IEEE-conference-template-062824.tex:1612-1613`)**:
    both stated thresholds $P_0 = 2 n^{L-1}$ and $P_1 = 2 n^{L-1}(n^L + 1)$ do not hold as stated
    (disproved at $n = 3, L = 6$ via explicit 8-cycles at $P = 486, 756 > P_0$ and
    $P = 551124 > P_1$).
  - **Appendix A Theorem 14 (`\label{thr:2nCycle_myung2006combinig_thr1}`, `appendix.tex:24-33`)**:
    equates fixed points of $f^*$ with closed Tanner-graph walks (`myung_yang_park_closedWalk_iff`);
    simple cycles require lift-trace `Nodup` (`exists_isCycle_length_eq_two_mul_iff`, disproved
    without `Nodup` in `not_isCycle_of_blockWalkPerm_eq_self`).
- **Boundary of Non-Theorem Content**: Section V (*Numerical Results*, depolarizing-channel
  belief-propagation decoding experiments referenced to earlier empirical figures) and Table I
  ($P_{\min}$ computational search table) are non-theorem experimental/search summaries outside
  the formalized theorem set; the Figure 1 concrete matrix pair at $L = 6, P = 49$ is explicitly
  verified in `QuantumOrthogonal.lean`.

## Module Map

| File | Contents | Key Compiled TeX Items |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2501_13444/Defs.lean) | Permutation matrices, CPMs, `qcMatrix`, block-walk operators `f*`, classical/quantum/spatially coupled constructions, extension predicates | Sec II, `dfn:classicalQC-LDPC-matrix`, `dfn:orthogonal-QC-LDPC-matrices`, `thr:condtion-finite-field-extension`, `dfn:SC-QC-LDPC-matrices`, `align_block_route`, `dfn_f*`, `dfn:classicalQC-LDPC-matrix-half` |
| [`ClassicalGirth.lean`](Papers/arxiv_2501_13444/ClassicalGirth.lean) | Tanner-graph cycle ↔ closed-walk/block-route characterization, $4 \mid \text{length}$ for $J = 2$, signed power-of-two `halfDiff`/`fullDiff` arithmetic, classical girth $12$, and walk `Nodup` counterexample | `thr:2nCycle_myung2006combinig_thr1`, `lmm:classicalQC-LDPC-matrix-no4cycle`, `lmm:classicalQC-LDPC-matrix-no8cycle`, `thr:classicalQC-LDPC-matrix-achieve-girth12-half`, `thr:2section-classicalQC-QLDPC-matrix-achieve-girth12` |
| [`QuantumOrthogonal.lean`](Papers/arxiv_2501_13444/QuantumOrthogonal.lean) | General $(J, 2m, P)$ CSS orthogonality, involutive Tanner graph isomorphism $H_X \simeq_g H_Z$, Figure 1 ($L=6, P=49$) checks, `FiniteFieldExtCondition`, Theorem 9 ($P=25, 1764$) disproofs, and symmetric `symmGamma` lifting over `GaloisField 2 e` | Sec III-B CSS orthogonality, `thr:H_X-H_Z-equiv`, `fig:orthogonal-QC-LDPC-matrices-L6P49-label`, `thr:condtion-finite-field-extension`, `thr:q_nonbiqc_withgirth_12` |
| [`SpatialCoupling.lean`](Papers/arxiv_2501_13444/SpatialCoupling.lean) | Spatially coupled CSS orthogonality, graph isomorphism $H_X \simeq_g H_Z$, unconditional adjacent-section 8-cycle exclusion, $P = P_1 = 4160$ counterexample, repaired girth-$12$ theorems, and section `FiniteFieldExtCondition` | Sec VI CSS orthogonality, `thr:SC-H_X-H_Z-equiv`, `lmm:adjacent-section-no8cycle` (Lemma 19), `thr:spatial_coupling_girth12` (Theorem 12 counterexample + repair) |
| [`MainResults.lean`](Papers/arxiv_2501_13444/MainResults.lean) | Combined binary and non-binary girth-12 theorems, $L=4$ 8-cycle counterexample, `SCNB-QC-LDPC` pair `(scHGamma, scHDelta)` over `GaloisField 2 e`, base-$3$ counterexamples, and non-vacuity checks | `thr:QC-QLDPC-achieve-girth12`, `prp:L=4-exists-8cycle`, `thr:q_nonbiqc_withgirth_12`, `thr:spatial_coupling_girth12` (SCNB), `IEEE:1612-1613`, concrete SC-CSS witness |
| [`../arxiv-2501.13444.lean`](Papers/arxiv_2501_13444/) | Root module exporting all components under `Papers.arxiv_2501_13444` | — |

## Canonical Shared Carriers Used

- `Matrix`, `Equiv.Perm`, `Equiv.Perm.permMatrix` (`Mathlib`)
- `SimpleGraph`, `SimpleGraph.girth`, `SimpleGraph.egirth`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.Iso` (`≃g`) (`Mathlib`)
- `GaloisField 2 e`, `ZMod P` (`Mathlib`)
- `Matrix.tannerGraph` (`PaperLib.InformationTheory.Coding.CSSCode.Basic`)
- `TauCeti.IsCSSPair`, `TauCeti.CSSCode`, `TauCeti.LinearCode`, `Matrix.checkedBy` (`TauCeti` / `PaperLib.InformationTheory.QuantumCode.CSS`)

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2501_13444'
lake exe axioms --module 'Papers.arxiv_2501_13444'
```
