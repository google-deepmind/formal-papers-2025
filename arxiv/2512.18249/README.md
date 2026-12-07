# Hermitian Matrix Function Synthesis without Block-Encoding (`arXiv:2512.18249`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Hermitian Matrix Function Synthesis without Block-Encoding* by
Anuradha Mahasinghe, Kaushika De Silva, Xavier Cadet, Peter Chin, Frederic Cadet, and Jingbo Wang
(`arXiv:2512.18249`). Every mathematical definition, lemma, polynomial identity, GQSP
complementary-polynomial existence theorem, quantum circuit analysis, spectral/Halmos-dilation
property, exponential-unitary extension, counterexample witness, and joint non-vacuity witness is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hermitian Matrix Function Synthesis without Block-Encoding*
- **Author(s)**: Anuradha Mahasinghe, Kaushika De Silva, Xavier Cadet, Peter Chin, Frederic Cadet, Jingbo Wang
- **Copyright**: Copyright © 2025 Anuradha Mahasinghe, Kaushika De Silva, Xavier Cadet, Peter Chin, Frederic Cadet, Jingbo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18249 (`arXiv:2512.18249v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2512_18249` and are re-exported from
`Papers/arxiv_2512_18249.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2512_18249/UnitaryDecomposition.lean` | Unitary decomposition $U = A + i\sqrt{I - A^2}$ (Eqs. (1)–(3)), spectral and kernel properties of $\sqrt{I - A^2}$, Halmos unitary dilations (Section 4.1), and $e^{iA} + (e^{iA})^\dagger = 2\cos(A)$ with $\arccos$ recovery (Section 5). |
| `Papers/arxiv_2512_18249/SymmetricPolynomial.lean` | Degree-$n$ symmetric expansion polynomials $R_n(x)$, proof of $A^n = R_n(U) + R_n(U^\dagger)$ (Section 3.1 Lemma), arbitrary complex polynomial lift $P(A) = \widetilde{P}(U) + \widetilde{P}(U^\dagger)$ (Eqs. (6)–(7)), and even-case counterexamples (`main.tex:250`). |
| `Papers/arxiv_2512_18249/GQSP.lean` | GQSP normalization on the unit circle, unconditional Fejér–Riesz complementary polynomial existence (`exists_complementary_polynomial`), explicit block-unitary GQSP operator `gqspMatrix`, and normalization counterexample (`main.tex:193-195`). |
| `Papers/arxiv_2512_18249/CircuitAnalysis.lean` | Full 3-register unitary circuit `hermitianSynthesisCircuit` (Figure 1, Section 3.2), exact 3-stage state evolution, ancilla post-selection and measurement probability via `Cslib.Quantum.measure`, end-to-end synthesis theorem, normalization counterexamples (`main.tex:490-513`), and $2 \times 2$ joint non-vacuity witness. |

## Main Formalized Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2512_18249.*`) |
| :--- | :--- |
| Section 2.3 (lines 183–187): GQSP complementary polynomial existence | `IsGQSPPair`, `isGQSPPair_iff_Icc`, `exists_complementary_polynomial` |
| Section 2.3 (lines 188–197): GQSP unitary operator action | `gqspMatrix`, `gqspMatrix_mem_unitaryGroup`, `gqspMatrix_apply_ket_false` |
| Section 3.1, Eqs. (1)–(3) (lines 219–230): unitary decomposition of Hermitian contractions | `sqrtOneSubSq`, `hermitianUnitary`, `hermitianUnitary_mem_unitaryGroup`, `hermitianUnitary_conjTranspose`, `hermitianUnitary_add_conjTranspose` |
| Section 3.1, Lemma (lines 236–423): Symmetric Polynomial Expansion of Hermitian Powers | `symmetricPowerPoly`, `symmetricPowerPoly_natDegree`, `symmetric_polynomial_expansion_hermitian_powers` |
| Section 3.1, Eqs. (6)–(7) (lines 427–440): arbitrary complex matrix polynomial synthesis | `symmetricLift`, `symmetricLift_natDegree`, `aeval_symmetricLift_add_conjTranspose`, `aeval_eq_sum_symmetricPowerPoly` |
| Section 3.2 & Figure 1 (lines 444–514): quantum circuit, state evolution, post-selection, and measurement probability | `hadamardFirstQubit`, `ctrlMux`, `ctrlMux_factorization`, `hermitianSynthesisCircuit`, `hermitianSynthesisCircuit_mem_unitaryGroup`, `circuit_stage1_after_first_hadamard`, `circuit_stage2_after_ctrl_gqsp`, `circuit_final_state`, `circuit_condState_zero_zero`, `circuit_postMeasure_zero_zero`, `circuit_measure_prob_zero_zero`, `exists_hermitian_synthesis_circuit` |
| Section 4.1 (lines 531–572): spectral form of $\sqrt{I - A^2}$, low-rank kernel action, and Halmos dilation | `sqrtOneSubSq_eq_cfc`, `sqrtOneSubSq_mulVec_eigenvectorBasis`, `sqrtOneSubSq_mulVec_of_mulVec_eq_zero`, `halmosDilation_mem_unitaryGroup`, `hadamard_conj_symmetricHalmosDilation` |
| Section 5 (lines 633–641): exponential unitary $e^{iA} + (e^{iA})^\dagger = 2\cos(A)$ and $\arccos$ recovery | `expHermitianUnitary`, `expHermitianUnitary_mem_unitaryGroup`, `expHermitianUnitary_add_conjTranspose`, `cfc_arccos_half_expHermitianUnitary_add_conjTranspose` |
| Joint non-vacuity witness (all main hypotheses jointly inhabited on a $2 \times 2$ non-diagonal Hermitian contraction and non-real degree-2 polynomial) | `main_theorem_nonvacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2512.18249` (`main.tex`), two
statement-level normalization discrepancies and one minor diagram convention difference were
identified and verified against Lean counterexamples and repaired statements:

1. **Even-case constant term in Lemma (Symmetric Polynomial Expansion of Hermitian Powers)
   (`main.tex:250` vs. `main.tex:364-366`)**:
   - In the printed statement of the Lemma (`main.tex:250`), the even-$n$ formula is written as
     $R_n^{\mathrm{lit}}(x) = \frac{1}{2^n} \sum_{k=0}^{n/2 - 1} \binom{n}{k} x^{n - 2k} +
     \frac{1}{2}\binom{n}{n/2}$, omitting the factor $\frac{1}{2^n}$ on the constant term. The
     paper's own inductive proof at `main.tex:364-366` includes this factor:
     $\frac{1}{2^n} \cdot \frac{1}{2}\binom{n}{n/2} = \frac{1}{2^{n+1}}\binom{n}{n/2}$.
   - **Verified discrepancy**: `Papers.arxiv_2512_18249.literalSymmetricPowerPoly_discrepancy`
     and `Papers.arxiv_2512_18249.literalSymmetricPowerPoly_ne_pow` prove that for every even
     $n \ge 2$ and every Hermitian contraction $A$ ($\|A\| \le 1$) on a nonempty index type,
     $R_n^{\mathrm{lit}}(U) + R_n^{\mathrm{lit}}(U^\dagger) = A^n +
     (1 - 2^{-n})\binom{n}{n/2} I \neq A^n$; a concrete $2 \times 2$ non-diagonal witness for
     $n = 2$ is given by `Papers.arxiv_2512_18249.literalSymmetricPowerPoly_counterexample_two`.
   - **Repaired statement**: `Papers.arxiv_2512_18249.symmetricPowerPoly` incorporates the
     intended $\frac{1}{2^{n+1}}\binom{n}{n/2}$ constant term from `main.tex:364-366`, and
     `Papers.arxiv_2512_18249.symmetric_polynomial_expansion_hermitian_powers` and
     `Papers.arxiv_2512_18249.aeval_symmetricLift_add_conjTranspose` establish the exact
     identities for all $n \ge 0$ and all $P \in \mathbb{C}[X]$.

2. **State normalization and post-selection probability factors in GQSP and Section 3.2
   (`main.tex:193-195` and `main.tex:482-513`)**:
   - Under the GQSP unit-circle normalization $|P(e^{i\theta})|^2 + |Q(e^{i\theta})|^2 = 1$
     (`main.tex:186`), the output of a unitary GQSP transformation on $|0\rangle|\psi\rangle$ is
     $|0\rangle P(U)|\psi\rangle + |1\rangle i Q(U)|\psi\rangle$ (norm $\|\psi\|$), whereas
     `main.tex:193-195` prints an extra factor of $\frac{1}{2}$.
     `Papers.arxiv_2512_18249.literalGQSPState_norm_sq` and
     `Papers.arxiv_2512_18249.literalGQSPState_not_unitary_image` prove that the literal
     $\frac{1}{2}$-scaled vector has squared norm $\frac{1}{4}\|\psi\|^2$ and cannot be the image
     of a unit state under any unitary matrix.
   - Correspondingly, in Section 3.2 (`main.tex:482-513`), the intermediate state after the
     controlled GQSP gates carries $\frac{1}{\sqrt{2}}$ (printed as $\frac{1}{2}$ at
     `main.tex:482-485`), the final state after the second Hadamard carries $\frac{1}{2}$ (printed
     as $\frac{1}{2\sqrt{2}}$ at `main.tex:490-493`), and the exact $|00\rangle$ post-selection
     probability is $\frac{1}{4}\|(\widetilde{P}(U) + \widetilde{P}(U^\dagger))|\psi\rangle\|^2 =
     \frac{1}{4}\|P(A)|\psi\rangle\|^2$ (printed as $\frac{1}{8}\|\cdot\|^2$ at `main.tex:512`).
     `Papers.arxiv_2512_18249.literalCircuitState_norm_sq` proves that the literal
     $\frac{1}{2\sqrt{2}}$-scaled vector has squared norm $\frac{1}{2}\|\psi\|^2$, and
     `Papers.arxiv_2512_18249.literalPostSelectionProb_ne_actual` proves that the literal
     $\frac{1}{8}$ formula disagrees with the exact $\frac{1}{4}$ probability whenever
     $P(A)|\psi\rangle \neq 0$. The repaired exact evolution and measurement probability are
     proved in `circuit_stage2_after_ctrl_gqsp`, `circuit_final_state`, and
     `circuit_measure_prob_zero_zero`.

3. **Control polarity convention between Figure 1 and Section 3.2 text (`main.tex:448-452` vs.
   `main.tex:482-505`)**:
   - The `quantikz` diagram in Figure 1 draws a closed control (`\ctrl{1}`, $|1\rangle$-controlled)
     on the $U$ block and an open control (`\octrl{1}`, $|0\rangle$-controlled) on the $U^\dagger$
     block, whereas the state equations in `main.tex:482-505` attach $\widetilde{P}(U)$ to
     $|0\rangle$ and $\widetilde{P}(U^\dagger)$ to $|1\rangle$. Our formalization follows the
     equations of `main.tex:482-505` (`ctrlMux (gqspMatrix P Q U) (gqspMatrix P Q Uᴴ)`), which
     matches the explicit branch operators $F_{01}, F_{10}, F_{11}$ exactly; swapping the two
     controls negates $F_{10}$ and $F_{11}$ while leaving the $|00\rangle$ branch $P(A)|\psi\rangle$
     and its post-selection probability unchanged.
