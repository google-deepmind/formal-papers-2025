# Quantum Difference Equations for Grassmannians (`arXiv:2510.21653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xingyu Cheng, Reese Lance, Nikhil Nagabandi, and Andrey Smirnov,
*Quantum Difference Equations for Grassmannians* (`arXiv:2510.21653v1`). All formalized
statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Difference Equations for Grassmannians*
- **Author(s)**: Xingyu Cheng, Reese Lance, Nikhil Nagabandi, and Andrey Smirnov
- **Copyright**: Copyright © 2025 Xingyu Cheng, Reese Lance, Nikhil Nagabandi, Andrey Smirnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.21653 (`arXiv:2510.21653v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all definitions, propositions, lemmas, theorems, examples, and
asymptotic Bethe ansatz derivations in Sections 1–4 of `arXiv:2510.21653v1` (root module
`Papers.arxiv_2510_21653`, exported by `Papers/arxiv_2510_21653.lean`):

- **Section 1 & Subsections 3.2, 4.2 (5-Vertex $R$-Matrices, Yang–Baxter, Partition Functions & XXZ Spin Chain)**:
  Cohomological and K-theoretic attracting matrices $T^+, T^-$ on $\mathbb{P}^1$, transition
  matrices $(T^-)^{-1} T^+$, rational and trigonometric 5-vertex $R$-matrices, Yang–Baxter
  equations, $n$-site XXZ monodromy matrix $L(x) = R_{a1}(x/u_1)\cdots R_{an}(x/u_n)$, the RTT
  relation, commutativity of twisted transfer matrices $[T(x), T(y)] = 0$, the 5-vertex
  lattice-model partition function identities (`cohPartitionFunction_eq_evalFactSchur` and
  `kPartitionFunction_eq_evalDoubleGrothendieck`), spin-weight preservation of $T(x)$, the exact
  $x^{n-k}$ coefficient relation to $M(z)$ (`coeff_restrictWeight_twistedTransferPoly`), and
  $[T(y), M(z)] = 0$ on the weight-$k$ subspace
  (`restrictWeight_twistedTransferMatrix_comm_kQuantumMultMat`,
  `restrictWeight_twistedTransferMatrix_comm_qkMOperator`).
- **Section 2 (Combinatorics, Factorial Schur & Double Grothendieck Polynomials)**:
  Bijection between partitions in the $k \times (n - k)$ rectangle and $k$-element subsets of
  $\{0, \dots, n - 1\}$ (`r_i = \lambda_{k+1-i} + i`), rook strips, division-free bialternant
  identities for factorial Schur polynomials $s_\lambda(\mathbf{x}; \mathbf{u})$ and double
  Grothendieck polynomials $G_\lambda(\mathbf{x}; \mathbf{u})$, explicit evaluations on
  $\mathrm{Gr}(2, 4)$, and the algebraic rook-strip Pieri identity (`Proposition 2.6`).
- **Section 3 (Equivariant & Nonequivariant Quantum Cohomology QDE)**:
  The quantum multiplication operator $M^C(z) = -c_1(\mathcal{O}(-1)) *$ (`Proposition 3.1`),
  Gamma-series QDE solutions $\psi_\lambda^{1n}$ for $\mathrm{QH}^*_T(\mathrm{Gr}(1, n))$
  (`Proposition 3.3`), Satake determinantal and Gamma-series QDE solutions $\psi_\lambda$ for
  $\mathrm{QH}^*_T(\mathrm{Gr}(k, n))$ (`Theorem 3.4`), double-product Gamma ratio identities
  (`Lemma 3.5`), real and complex sectorial digamma saddle-point asymptotics to the
  cohomological Bethe equations (`Proposition 3.6`), Bethe eigenvectors of $M^C(z)^T$, and the
  nonequivariant specialization $u_i \to 0$ (`Subsection 3.6`).
- **Section 4 (Equivariant & Nonequivariant Quantum K-Theory QDE)**:
  The quantum multiplication operator $M(z) = \mathcal{O}(-1) \star$ (`Proposition 4.1`) and
  $\mathrm{Gr}(2, 4)$ examples (`Example 4.2`), the equivariant K-theoretic QDE solution
  $\Psi_\lambda(\mathbf{x}, z)$ solving $\Psi(qz)\mathcal{O}(-1) = M(z)\Psi(z)$
  (`Theorem 4.4`, `Subsection 4.3`), $q$-Pochhammer splitting (`Lemma 4.5`), boundary rook-strip
  splitting (`Lemma 4.6`), analytic `HasDerivAt`/logarithmic-derivative identification of
  `kLogDerivQPochC`/`kLogDerivQPoch` with $x \partial_x \ln((x, q)_\infty)$
  (`hasDerivAt_qPochhammerInf`, `mul_deriv_qPochhammerInf_div_eq_kLogDerivQPochC`,
  `mul_deriv_log_tprod_one_sub_mul_pow_succ_eq_kLogDerivQPoch`), saddle-point derivation of the
  XXZ Bethe equations (`Proposition 4.7`), complex and real $q$-Pochhammer logarithmic
  derivative asymptotics (`Lemma 4.8`), Bethe eigenvalues and eigenvectors of $M(z)^T$
  (`Subsection 4.4`), and the nonequivariant specialization $u_\ell = 1$ (`Subsection 4.5`).

## Module Map

| Module | Paper Section(s) | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2510_21653.lean` | Sections 1–4 | Top-level entry module re-exporting all submodules |
| `Papers/arxiv_2510_21653/Combinatorics.lean` | Section 2, 3.1, 4.1, 4.3 | `boxDiagramEquivPowersetCard`, `IsRookStrip`, `addBoxShapes`, `rimRemoveShapes`, `stripFirstRowCol`, `extendFirstRow` |
| `Papers/arxiv_2510_21653/SymmetricPolynomials.lean` | Section 2.1, 2.2 | `factSchurPoly`, `doubleGrothendieckPoly`, bialternant identities, `Gr(2, 4)` examples, `prod_mul_evalDoubleGrothendieck_eq_sum_rookStrips` |
| `Papers/arxiv_2510_21653/RMatrices.lean` | Section 1, 3.2, 4.2 | `cohAttractPlus`/`Minus`, `cohRMatrix`, `kAttractPlus`/`Minus`, `kRMatrix`, Yang–Baxter equations, `kMonodromyMatrix`, `twistedTransferMatrix_comm` |
| `Papers/arxiv_2510_21653/PartitionFunctions.lean` | Section 3.2, 4.2 | `fiveVertexR`, `cohPartitionFunction`, `kPartitionFunction`, `cohPartitionFunction_eq_evalFactSchur`, `kPartitionFunction_eq_evalDoubleGrothendieck`, `partitionFunctions_gr24` |
| `Papers/arxiv_2510_21653/QuantumCohomologyP1.lean` | Section 3.1, 3.3 | `mcOperator`, `mcOperator_basisVec`, `diagOne`, `cohSolP1Series`, `eulerTwistDeriv`, `cohSolP1_solves_qde` |
| `Papers/arxiv_2510_21653/QuantumCohomology.lean` | Section 3.4, 3.6 | `gamma_double_prod_ratio`, `cohNormFactor`, `cohSatakeDet_eq_cohSolGr`, `cohSolGrSeries_solves_qde`, `cohSolGrNoneqSeries_eq` |
| `Papers/arxiv_2510_21653/CohomologicalBethe.lean` | Section 3.5 | `CohBetheEq`, `tendsto_digamma_div_add_log`, `tendsto_cohComplexSaddlePointExpr`, `cohBetheEq_of_saddlePoint_limit`, `cohQuantumMultMat_transpose_mulVec_betheVector`, `mcOperator_transpose_betheVector` |
| `Papers/arxiv_2510_21653/QuantumKPieri.lean` | Section 4.1, 4.3 | `qkMOperator`, `Gr(2, 4)` examples, `qPochhammerInf`, `prod_sub_eq_inv_weightW_mul_qPochhammer`, `prod_mul_evalDoubleGrothendieck_of_rowLen_eq` |
| `Papers/arxiv_2510_21653/QuantumKTheory.lean` | Section 4.3, 4.5 | `phiKernel`, `qkSolSeries`, `qkSolSeries_solves_qde`, `qkSolNoneqSeries_eq` |
| `Papers/arxiv_2510_21653/KTheoreticBethe.lean` | Section 4.4 | `hasDerivAt_qPochhammerInf`, `mul_deriv_qPochhammerInf_div_eq_kLogDerivQPochC`, `KBetheEq`, `tendsto_log_mul_kLogDerivQPochC`, `tendsto_log_mul_kLogDerivQPoch`, `tendsto_kComplexSaddlePointExpr`, `kBetheEq_of_complex_saddlePoint_limit`, `kBetheEq_of_saddlePoint_limit` |
| `Papers/arxiv_2510_21653/KTheoreticBetheVectors.lean` | Section 4.4 | `kAlternantMat`, `one_sub_evalDoubleGrothendieck_single`, `kOffShellBetheVector`, `kQuantumMultMat_transpose_mulVec_betheVector`, `qkMOperator_transpose_betheVector` |
| `Papers/arxiv_2510_21653/TransferQuantumK.lean` | Section 1 | `PreservesSpinWeight`, `restrictWeight`, `twistedTransferPoly`, `coeff_restrictWeight_twistedTransferPoly`, `restrictWeight_twistedTransferMatrix_comm_kQuantumMultMat`, `restrictWeight_twistedTransferMatrix_comm_qkMOperator`, `exists_transferQuantumK_gr24_witness` |
| `Papers/arxiv_2510_21653/Errata.lean` | Section 3.4, 4.3, 4.4 | Counterexamples (`printed_qhtknthm_satake_counterexample`, `printed_psiCeq_summand_counterexample`, `printed_pochsplit_counterexample`, `printed_kLogDerivQPoch_remainder_counterexample`) and joint `Gr(2, 4)` witnesses |

## Formalization Notes

### Modeling Scope and Conventions

- **Pieri-based operator definitions (`Proposition 3.1`, `Proposition 4.1`)**:
  In `Papers/arxiv_2510_21653/QuantumCohomologyP1.lean` and `Papers/arxiv_2510_21653/QuantumKPieri.lean`, the quantum multiplication operators `Papers.arxiv_2510_21653.mcOperator` ($M^C(z)$) and `Papers.arxiv_2510_21653.qkMOperator` ($M(z)$) are defined directly on the Schubert basis via the Pieri formulas of Proposition 3.1 and Proposition 4.1, rather than being constructed geometrically from genus-0 Gromov–Witten invariants in $\mathrm{QH}^*_T(\mathrm{Gr}(k,n))$ and $\mathrm{QK}_T(\mathrm{Gr}(k,n))$. Consequently, `Papers.arxiv_2510_21653.mcOperator_basisVec` and `Papers.arxiv_2510_21653.qkMOperator_basisVec` unfold the defining Schubert-basis action, while nontrivial specializations, boundary cancellations, and the XXZ transfer-matrix commutation $[T(y), M(z)] = 0$ are proved from these definitions.
- **Transposed operators in Bethe eigenvector theorems (`Proposition 3.6`, `Proposition 4.7`)**:
  The Bethe eigenvector theorems (`Papers.arxiv_2510_21653.mcOperator_transpose_betheVector` and `Papers.arxiv_2510_21653.qkMOperator_transpose_betheVector`, together with their matrix forms `Papers.arxiv_2510_21653.cohQuantumMultMat_transpose_mulVec_betheVector` and `Papers.arxiv_2510_21653.kQuantumMultMat_transpose_mulVec_betheVector`) are proved for the transposed operators $M^C(z)^T$ and $M(z)^T$ acting on the off-shell Bethe vectors, making explicit the transpose convention left implicit in the source paper.
- **Torus fixed-point localization of QDE solutions (`Proposition 3.3`, `Theorem 3.4`, `Theorem 4.4`)**:
  The QDE solution theorems (`Papers.arxiv_2510_21653.cohSolP1_solves_qde`, `Papers.arxiv_2510_21653.cohSolGrSeries_solves_qde`, and `Papers.arxiv_2510_21653.qkSolSeries_solves_qde`) are formulated in formal power series over $\mathbb{C}$ via equivariant localization at non-resonant torus fixed points ($x = u_i$ for $\mathrm{Gr}(1, n)$ and $x_b = u_{l_b}$ for $\mathrm{Gr}(k, n)$), with explicit regularity hypotheses ensuring non-pole Gamma arguments or $0 < \|q\| < 1$ and nonzero equivariant parameters $u_\ell$.

### Printed Statement Discrepancies Repaired or Refuted

Three minor printed statement discrepancies in `maindraft.tex` (`arXiv:2510.21653v1`) were identified during formalization, verified via explicit counterexamples under standard Lean axioms in `Papers/arxiv_2510_21653/Errata.lean`, and repaired with all downstream theorems proved:

1. **Omitted $\Gamma$ factors in Theorem 3.4 (`maindraft.tex:597-599, 682`, Section 3.4, `arXiv:2510.21653v1`)**:
   In the displayed formula for $\psi_\lambda(\mathbf{x}, \mathbf{u}, z)$ in Theorem 3.4 (`maindraft.tex:597-599`), both the summand numerator $\prod_{b,c=1}^k \left(\frac{x_c - x_b}{\epsilon} + d_c - d_b + 1\right)$ and the normalizing factor $C = ((-1)^{k-1} z)^{(x_1+\cdots+x_k)/\epsilon} \prod_{b,c=1}^k \left(\frac{x_c}{\epsilon} - \frac{x_b}{\epsilon} + 1\right)^{-1}$ omit the $\Gamma$ function (and the omission in $C$ recurs on line 682 after line 680 divides by $\prod_{b,c=1}^k \Gamma(\frac{x_c}{\epsilon} - \frac{x_b}{\epsilon} + 1)$, while line 684 restores $\Gamma$ in the summand numerator). At $k = 2$, $\mathbf{x} = (0, 1/2)$, $\epsilon = 1$, the printed rational product `printedCohNormFactor` equals $4/3$ whereas `cohNormFactor` equals $2/\pi$ (`Papers.arxiv_2510_21653.cohNormFactor_ne_printedCohNormFactor`, `Papers.arxiv_2510_21653.printed_qhtknthm_satake_counterexample`), and at degree $\mathbf{d} = (2, 0)$ the cancelled summand ratio without $\Gamma$ equals $-5/3$ rather than $-3$ (`Papers.arxiv_2510_21653.printed_psiCeq_summand_counterexample`). Restoring $\Gamma$ in `cohNormFactor` and `cohSolGrTerm` yields both the Satake determinant identity (`Papers.arxiv_2510_21653.cohSatakeDet_eq_cohSolGr`) and the $\mathrm{QH}^*_T(\mathrm{Gr}(k,n))$ QDE (`Papers.arxiv_2510_21653.cohSolGrSeries_solves_qde`).

2. **$q$-Pochhammer indexing convention in Lemma 4.5 (`maindraft.tex:904, 924`, Section 4.3, `arXiv:2510.21653v1`)**:
   Line 904 defines $(x, q)_\infty = \prod_{a=1}^\infty (1 - x q^a)$ (which in standard $q$-Pochhammer notation is $(x q, q)_\infty$), whereas line 924 writes $\left(\frac{x_b}{x_c} q, q\right)_\infty$ following the $(x, q)_\infty = \prod_{a=0}^\infty (1 - x q^a)$ convention (while lines 938, 1141, and 1191 use the $a \ge 1$ / $q$-shifted convention). Literally substituting `printedQPochhammerInf` into line 924 at $k = 2$, $\mathbf{x} = (1, 2)$, $q = 1/2$, $\mathbf{d} = (0, 1)$ gives LHS $= 0 \neq -1/3 =$ RHS (`Papers.arxiv_2510_21653.printed_pochsplit_counterexample`). Using `qPochhammerInf x q = ∏' a : ℕ, (1 - x * q ^ (a + 1))` consistently as $(x q, q)_\infty$, both Lemma 4.5 (`Papers.arxiv_2510_21653.prod_sub_eq_inv_weightW_mul_qPochhammer`) and Theorem 4.4 (`Papers.arxiv_2510_21653.qkSolSeries_solves_qde`) hold.

3. **Remainder order in the $q$-Pochhammer asymptotic lemma (Lemma 4.8, `maindraft.tex:1185`, Section 4.4, `arXiv:2510.21653v1`)**:
   Line 1185 writes $x \frac{\partial \ln((x, q)_\infty)}{\partial x} = \frac{-\ln(1 - x)}{\ln(q)} + o(\ln(q))$ as $q \to 1$. Expanding $\frac{1}{1 - q^b} = \frac{1}{-b \ln q} + \frac{1}{2} + O(\ln q)$, the true remainder is $\Theta(1)$ rather than $o(\ln q)$: at $x = 1/2$, the difference is bounded below by $\frac{\ln 2}{4} > 0$ under `kLogDerivQPoch` ($a \ge 1$) and bounded above by $-\frac{\ln 2}{8} < 0$ under `kLogDerivQPoch₀` ($m \ge 0$), refuting the $o(\ln q)$ remainder (`Papers.arxiv_2510_21653.printed_kLogDerivQPoch_remainder_counterexample`). The sharp leading asymptotic $\ln q \cdot x \frac{\partial \ln((x, q)_\infty)}{\partial x} \to -\ln(1 - x)$ as $q \to 1^-$ is proved in `Papers.arxiv_2510_21653.tendsto_log_mul_kLogDerivQPochC`, `Papers.arxiv_2510_21653.tendsto_log_mul_kLogDerivQPoch`, and `Papers.arxiv_2510_21653.tendsto_log_mul_kLogDerivQPoch₀`, and implies the XXZ Bethe equations in `Proposition 4.7` (`Papers.arxiv_2510_21653.kBetheEq_of_complex_saddlePoint_limit`, `Papers.arxiv_2510_21653.kBetheEq_of_saddlePoint_limit`).
