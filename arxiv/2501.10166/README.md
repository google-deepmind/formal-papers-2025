# *Implementing Finite Impulse Response Filters on Quantum Computers* (`arXiv:2501.10166v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Implementing Finite Impulse Response Filters on Quantum Computers*
- **Author(s)**: Aishwarya Majumdar, Bojko N. Bakalov, Dror Baron, Yuan Liu
- **Copyright**: Copyright © 2025 Aishwarya Majumdar, Bojko N. Bakalov, Dror Baron, Yuan Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10166 (`arXiv:2501.10166v1`); DOI: https://doi.org/10.1109/ICASSP49660.2025.10887919; arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical constructions, unitarity results, state-normalization
identities, filter-cascading relations, and projective measurement expectations in Section II of
`FIR_on_QC.tex` (`arXiv:2501.10166v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with every Lean declaration residing inside
`namespace Papers.arxiv_2501_10166`.

- **Source version**: Verified against `arXiv:2501.10166v1` (the latest version recorded in
  `arxiv_metadata.json`).
- **Unformalized prose & empirical sections**: Section I (historical background), Section II.B.2
  IBM Qiskit simulator shot-noise curves (`tikz/fig{1..4}.tex`, Fig. 3), Section III (qualitative
  open problems for quantum-to-classical conversion), and Section IV (discussion) contain no
  mathematical theorem statements and are outside the formalization scope; the analytical 3-tap
  high-pass filter example (`FIR_on_QC.tex:376–378`) underlying Fig. 3 is formalized in full.

## Formalization Notes

Four literal matrix/normalization formulas in Section II of
`FIR_on_QC.tex` (`arXiv:2501.10166v1`) do not hold as literally
written under the paper's standing hypotheses; each is formally refuted (under standard Lean axioms)
and paired with its sharp mathematical repair and full downstream proofs:

1. **Unscaled and Symmetric Halmos Block-Encoding of $\mathcal{U}_1$ (`FIR_on_QC.tex:298–316`)**:
   In Section II.B.2 (`\eqref{non-u1}`), $\mathcal{U}_1 \in M_4(\mathbb{C})$ is block-encoded
   directly via the symmetric matrix
   $U_1 = \begin{bmatrix} \mathcal{U}_1 & \sqrt{I - \mathcal{U}_1 \mathcal{U}_1^\dagger} \\ \sqrt{I - \mathcal{U}_1 \mathcal{U}_1^\dagger} & -\mathcal{U}_1 \end{bmatrix}$.
   Whenever $a_1 \ne 0$ and $b_1 \ne 0$:
   - $\mathcal{U}_1$ is not Hermitian (`(0, 1)` entry is $0$ whereas `(1, 0)` entry is
     $b_1 / \sqrt{\|a_1\|^2 + \|b_1\|^2} \ne 0$).
   - $\mathcal{U}_1$ is not a contraction: on $v = [1, \mathrm{sgn}(a_1 b_1), 0, 0]^T$ (real case)
     or $v = [a_1, b_1, 0, 0]^T$ (complex case),
     $v^\dagger (I_4 - \mathcal{U}_1 \mathcal{U}_1^\dagger) v = -2 \|a_1\|^2 \|b_1\|^2 / (\|a_1\|^2 + \|b_1\|^2) < 0$,
     so $I_4 - \mathcal{U}_1 \mathcal{U}_1^\dagger \not\ge 0$. By
     `contraction_of_fromBlocks_mem_unitaryGroup` and `not_isUnitaryBlockEncoding_of_not_contraction`,
     no unitary matrix over any finite ancilla register can block-encode unscaled $\mathcal{U}_1$
     with subnormalization factor $1$.
   - Even after rescaling $A = \gamma^{-1} \mathcal{U}_1$ by $\gamma \ge \sqrt{2}$ so that $A$ is a
     contraction, `halmosBlockDilation A` still fails unitarity whenever $b_1 \ne 0$, because
     unitarity forces $(I_4 - A A^\dagger)(A - A^\dagger) = 0$.
   - **Disproofs**:
     - Real (`Papers/arxiv_2501_10166/FilterCascade.lean`):
       `Papers.arxiv_2501_10166.cascadeMatrixU1_not_hermitian_of_ne_zero`,
       `Papers.arxiv_2501_10166.cascadeMatrixU1_not_contraction_of_mul_ne_zero`,
       `Papers.arxiv_2501_10166.not_exists_unitary_blockEncoding_cascadeMatrixU1`,
       `Papers.arxiv_2501_10166.not_isUnitaryBlockEncoding_cascadeMatrixU1`,
       `Papers.arxiv_2501_10166.halmosBlockDilation_cascadeMatrixU1_not_unitary`, and
       `Papers.arxiv_2501_10166.halmosBlockDilation_rescaled_cascadeMatrixU1_not_unitary`.
     - Complex (`Papers/arxiv_2501_10166/ComplexCascade.lean`):
       `Papers.arxiv_2501_10166.cascadeMatrixU1Complex_not_hermitian_of_ne_zero`,
       `Papers.arxiv_2501_10166.cascadeMatrixU1Complex_not_contraction_of_mul_ne_zero`,
       `Papers.arxiv_2501_10166.not_exists_unitary_blockEncoding_cascadeMatrixU1Complex`,
       `Papers.arxiv_2501_10166.not_isUnitaryBlockEncoding_cascadeMatrixU1Complex`,
       `Papers.arxiv_2501_10166.halmosBlockDilation_cascadeMatrixU1Complex_not_unitary`, and
       `Papers.arxiv_2501_10166.halmosBlockDilation_rescaled_cascadeMatrixU1Complex_not_unitary`.
   - **Repair**: Rescale $\mathcal{U}_1$ by $\gamma^{-1}$ with $\gamma \ge \sqrt{2}$ (yielding
     $I_4 - A A^\dagger \ge 0$ and $I_4 - A^\dagger A \ge 0$) and apply the asymmetric Halmos
     dilation `Papers.arxiv_2501_10166.asymmetricHalmosDilation`
     (`asymmetricHalmosDilation_mem_unitaryGroup`, `rescaledBlockU1_mem_unitaryGroup`,
     `rescaledBlockU1_isUnitaryBlockEncoding`, `rescaledBlockU1Complex_mem_unitaryGroup`,
     `rescaledBlockU1Complex_isUnitaryBlockEncoding`). This introduces a known scalar factor
     $\gamma^{-1}$ in output amplitudes ($\gamma^{-2}$ in measurement probabilities).

2. **Lower-Right Block of $U_2 U_1$ (`\eqref{block-u1u2}`, `FIR_on_QC.tex:348–364`)**:
   Equation `\eqref{block-u1u2}` writes $U_2 U_1$ with lower-right block $\mathcal{U}_2 \mathcal{U}_1$,
   and line 364 states that the 3rd row of both the upper-left and lower-right blocks realizes the
   3-tap cascaded filter. For the unitary asymmetric dilation of $A = \gamma^{-1} \mathcal{U}_1$,
   block multiplication (`asymmetricCascadeProduct_block`) gives lower-right block
   $\mathcal{U}_2 A^\dagger$; even without rescaling, row 3 of $\mathcal{U}_2 \mathcal{U}_1^\dagger$
   has `(2, 2)` entry $(a_1 a_2 + b_1 b_2) / (\|p_1\|_2 \|p_2\|_2)$, differing from the upper-left
   `(2, 2)` entry $a_1 a_2 / (\|p_1\|_2 \|p_2\|_2)$ whenever $b_1 b_2 \ne 0$. Because the ancilla
   qubit enters in state $|0\rangle$ (`Sum.inl`), the upper-left block $\mathcal{U}_2 A$ alone
   determines the output amplitude at $|0\rangle \otimes |2\rangle$.
   - **Disproofs** (`Papers/arxiv_2501_10166/FilterCascade.lean`):
     `Papers.arxiv_2501_10166.cascadeProduct_lowerRight_not_realize`,
     `Papers.arxiv_2501_10166.rescaledCascadeProduct_lowerRight_thirdRow`, and
     `Papers.arxiv_2501_10166.asymmetricCascadeProduct_lowerRight_not_realize`.

3. **Complex Coefficients and Complex Signal Normalization (`FIR_on_QC.tex:202, 271, 293, 298–360`)**:
   Line 271 introduces complex filter coefficients $a_1, b_1, a_2, b_2 \in \mathbb{C}$, while the
   surrounding equations omit complex moduli and complex conjugates:
   - Input normalization (`FIR_on_QC.tex:293`) writes $\sqrt{1 - (x_{n-2}^2 + x_{n-1}^2 + x_n^2)}$
     instead of $\sqrt{1 - (|x_{n-2}|^2 + |x_{n-1}|^2 + |x_n|^2)}$ (contrast `\eqref{input-state-xn}`
     on line 172). For $x_{n-2} = x_{n-1} = x_n = i$, $1 - 3i^2 = 4 > 0$ gives norm $\sqrt{7} \ne 1$,
     and even when $\sum_{j=0}^2 |x_{n-j}|^2 = 1$ ($x_{n-j} = i/\sqrt{3}$), norm is $\sqrt{3} \ne 1$.
   - Filter denominators (`FIR_on_QC.tex:202, 300–360`) divide by $\sqrt{\sum p_i^2}$ /
     $\sqrt{a_k^2 + b_k^2}$ rather than $\sqrt{\sum |p_i|^2}$ / $\sqrt{|a_k|^2 + |b_k|^2}$, which
     vanishes at $a_k = i, b_k = 1$ and breaks row normalization at $a_2 = i, b_2 = 2$.
   - Row 1 of $\mathcal{U}_2$ (`FIR_on_QC.tex:322`) requires complex conjugation
     $[0, -\overline{\tilde{a}_2}, \overline{\tilde{b}_2}, 0]$ for orthogonality against row 2 when
     $a_2 \overline{b_2} \notin \mathbb{R}$.
   - **Disproofs**:
     - Single filter (`Papers/arxiv_2501_10166/SingleFilter.lean`):
       `Papers.arxiv_2501_10166.singleFilter_complex_norm_counterexample`.
     - Complex cascade (`Papers/arxiv_2501_10166/ComplexCascade.lean`):
       `Papers.arxiv_2501_10166.literalComplexNorm_eq_zero_counterexample`,
       `Papers.arxiv_2501_10166.literalComplexNorm_eq_zero_nonzero_taps`,
       `Papers.arxiv_2501_10166.cascadeInputStateLiteral_complex_norm_ne_one`,
       `Papers.arxiv_2501_10166.cascadeInputStateLiteral_scaled_norm_ne_one`,
       `Papers.arxiv_2501_10166.cascadeMatrixU2ComplexNoConj_not_unitary`, and
       `Papers.arxiv_2501_10166.cascadeMatrixU2ComplexLiteral_not_unitary`.
   - **Repair**: Use `filterNorm` / `complexTwoTapNorm`, moduli squared $|x_{n-i}|^2$ in
     `cascadeInputStateComplex`, and conjugated row 1 in `cascadeMatrixU2Complex`.

4. **General $(d_1, d_2)$-Tap Cascade Indexing (`FIR_on_QC.tex:372–375`)**:
   Lines 372–375 state that row $d$ (1-based) of $\mathcal{U}_1$ has zeros in columns $1$ to
   $d_1 - 1$ and normalized coefficients of $p_1$ from column $d_1$ onward with $d_1$ rows fixed by
   left-shifting, and that row $d$ of $\mathcal{U}_2$ is designed like row $d$ of $\mathcal{U}_1$.
   When $d_1 \ne d_2$:
   - For $(d_1, d_2) = (2, 3)$ ($d = 4$, $N = 8$), fixing only $d_1 = 2$ rows (`r = 2, 3`) starting
     at column $d_1 - 1 = 1$ leaves column `3` (carrying $x_n$) identically zero across $\mathcal{U}_1$,
     so `(U₂ * U₁) 3 3 = 0` for every $U_2 \in M_8(\mathbb{C})$.
   - For $(d_1, d_2) = (3, 2)$ ($d = 4$, $N = 8$), row `3` starts at column $d_1 - 1 = 2$, spilling
     $p_1(0)$ into zero-padded column `4` while forcing column `1` to vanish.
   - **Disproofs** (`Papers/arxiv_2501_10166/GeneralCascade.lean`):
     `Papers.arxiv_2501_10166.literalGeneralCascade_misses_latest_tap_erratum`,
     `Papers.arxiv_2501_10166.literalGeneralCascade_3_2_index_mismatch_erratum`,
     `Papers.arxiv_2501_10166.generalCascadeMatrixU1_not_contraction`, and
     `Papers.arxiv_2501_10166.not_isUnitaryBlockEncoding_generalCascadeMatrixU1`.
   - **Repair**: `generalCascadeMatrixU1` fixes $d_2$ active rows $r \in [d_1 - 1, d_1 + d_2 - 1)$
     placing $p_1(r - c) / \|p_1\|_2$ on $0 \le r - c < d_1$, `generalCascadeRow2` places the $d_2$
     reversed normalized taps of $p_2$ in columns $[d_1 - 1, d_1 + d_2 - 1)$, and $\mathcal{U}_1$ is
     rescaled by $\gamma \ge \sqrt{d_1}$.

## Module Map

| Module | Source Reference (`FIR_on_QC.tex`) | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2501_10166.lean` | — | Root module importing all six submodules |
| `Papers/arxiv_2501_10166/SignalEncoding.lean` | Sec. II.A (`146–175, 210, 247–257`) | Signal scaling `normalizeSignalSample`, energy bounds `windowNormSq_le_one_of_bound` / `windowNormSq_le_one_of_global_bound`, rotation-gate single-qubit preparation, multi-qubit states `\eqref{input-state-xn}` on $\mathbb{C}^{2^m}$ and `QubitSpace m`, `qubitCount_sufficient`, unit-norm characterizations, and full input update |
| `Papers/arxiv_2501_10166/SingleFilter.lean` | Sec. II.B.1 (`182–245`) | Classical FIR `classicalFirOutput`, constructive unitary existence `exists_isFilterUnitary`, complex-norm counterexample, output state `\eqref{qf-input-output-U}` on $\mathbb{C}^{2^m}$ and `QubitSpace m`, $\Pi_d$-measurement expectation, completion invariance, and non-vacuity witness |
| `Papers/arxiv_2501_10166/BlockDilation.lean` | Sec. II.B.2 (`297–375`) | Symmetric (`halmosBlockDilation`) and asymmetric (`asymmetricHalmosDilation`) Halmos unitary dilations, contraction obstructions, Cauchy–Schwarz $\ell^2$ criteria, block cascade products `\eqref{block-u1u2}`, `QuantumInformation.IsUnitaryBlockEncoding` / `postSelectProb` bridges, and non-vacuity witnesses |
| `Papers/arxiv_2501_10166/FilterCascade.lean` | Sec. II.B.2 (`268–378`) | Real 2-tap cascade, $\mathcal{U}_1$ non-unitarity and symmetric Halmos obstructions, repaired $\gamma \ge \sqrt{2}$ unitary block-encoding, unscaled and rescaled lower-right block discrepancies, projective expectation, 3-tap high-pass filter realization, and non-vacuity witness |
| `Papers/arxiv_2501_10166/ComplexCascade.lean` | Sec. II.B.2 (`268–371`) | Complex-signal normalization and complex-coefficient $\mathcal{U}_1, \mathcal{U}_2$ disproofs, repaired `complexTwoTapNorm` and conjugated `cascadeMatrixU2Complex`, $\gamma \ge \sqrt{2}$ asymmetric dilation, complex measurement expectation, and non-vacuity witness |
| `Papers/arxiv_2501_10166/GeneralCascade.lean` | Sec. II.B.2 (`372–375`) | Repaired general $(d_1, d_2)$-tap cascade (`generalCascadeMatrixU1`, `generalCascadeRow2`), discrete convolution `classicalFirOutput_convolvedFirCoeffs`, $(2, 3)$ and $(3, 2)$ literal-prose disproofs, $\gamma \ge \sqrt{d_1}$ unitary block-encoding, unitary $\mathcal{U}_2$ existence, general measurement expectation, and non-vacuity witness |

## Upstream Carrier Dependencies

- `PaperLib.LinearAlgebra.QuantumInformation.Defs` (`QuantumInformation.IsNormalizedState`,
  `QuantumInformation.expectationValue`, `QuantumInformation.pauliZMat`,
  `QuantumInformation.QubitSpace`)
- `PaperLib.LinearAlgebra.QuantumInformation.Basic` (`QuantumInformation.IsNormalizedState.map_linearIsometryEquiv`)
- `PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates` (`QuantumInformation.bitsFinEquiv`,
  `QuantumInformation.rotYBool`, `QuantumInformation.phaseZBool`)
- `PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding` (`QuantumInformation.IsUnitaryBlockEncoding`,
  `QuantumInformation.halmosBlockUnitary`, `QuantumInformation.topLeftBlock`,
  `QuantumInformation.ancillaLiftVec`, `QuantumInformation.postSelectVec`,
  `QuantumInformation.postSelectProb`)
- `TauCeti.Analysis.Matrix.EuclideanLin` (`Matrix.UnitaryGroup.toLinearIsometryEquiv`)
- `TauCeti.Analysis.Matrix.FunctionalCalculus` (`Matrix.IsHermitian.cfc_mul_eq_mul_cfc`)
- `Mathlib` (`EuclideanSpace ℂ _`, `Matrix.unitaryGroup`, `Matrix.PosSemidef`, `CFC.sqrt`,
  `Matrix.fromBlocks`, `Matrix.kronecker`, `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`,
  `Nat.clog`)
