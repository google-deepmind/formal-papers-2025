# From Classical to Quantum: Explicit Classical Distributions Achieving Maximal Quantum $f$-Divergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dimitri Lanier, Julien Béguinot, and Olivier Rioul, *"From Classical to
Quantum: Explicit Classical Distributions Achieving Maximal Quantum $f$-Divergence"*
(`arXiv:2501.14340v1`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`paper.tex` (`arXiv:2501.14340v1`) during formalization, together
with formal counterexamples and sharp amended formulations proved under standard Lean axioms.

---

### 1. Theorem 4 (Section III.B, Eqs. (49)–(50), `paper.tex:628–660`)

#### Statement in `arXiv:2501.14340v1`

Theorem 4 asserts that for any mixed states $\rho, \sigma$ satisfying the operator inequality
(Eq. (49))
$$|\rho - \sigma| \le \rho + \sigma,$$
every quantum $f$-divergence satisfies the reverse Pinsker inequality
(Eq. (50))
$$D_f(\rho \| \sigma) \le \frac{\|\rho - \sigma\|_1}{2} \left( \frac{f(m)}{1 - m} + \frac{f(M)}{M - 1} \right),$$
where $m = \lambda_{\min}(\sigma^{-1/2}\rho\sigma^{-1/2})$ and
$M = \lambda_{\max}(\sigma^{-1/2}\rho\sigma^{-1/2})$. The proof states that
Eq. (49) is necessary and sufficient for $D_{|x - 1|}^{\max}(\rho \| \sigma) = \|\rho - \sigma\|_1$,
citing Matsumoto (2018, Eq. (64)).

#### Obstruction and Counterexample

The operator inequality $|\rho - \sigma| \le \rho + \sigma$ does **not** imply
$D_{|x - 1|}^{\max}(\rho \| \sigma) = \|\rho - \sigma\|_1$, and Eq. (50) itself fails under
$|\rho - \sigma| \le \rho + \sigma$. Consider the positive-definite qubit density matrices
$$\rho = \frac{1}{4}\begin{pmatrix} 3 & -1 \\ -1 & 1 \end{pmatrix}, \qquad
  \sigma = \frac{1}{4}\begin{pmatrix} 3 & 0 \\ 0 & 1 \end{pmatrix}.$$
1. Both $\rho$ and $\sigma$ are positive-definite density matrices, and $\rho - \sigma =
   \frac{1}{4}\begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$ has $|\rho - \sigma| =
   \frac{1}{4} I_2$, so $\rho + \sigma - |\rho - \sigma| =
   \frac{1}{4}\begin{pmatrix} 5 & -1 \\ -1 & 1 \end{pmatrix}$ has trace $\frac{3}{2} > 0$,
   determinant $\frac{1}{4} > 0$, and eigenvalues $\frac{3 \pm \sqrt{5}}{4} > 0$; hence
   $|\rho - \sigma| \le \rho + \sigma$ holds strictly.
2. The eigenvalues of $\sigma^{-1/2}\rho\sigma^{-1/2}$ are $m = 1 - \frac{1}{\sqrt{3}}$ and
   $M = 1 + \frac{1}{\sqrt{3}}$, giving
   $$\|\rho - \sigma\|_1 = \frac{1}{2} < \frac{1}{\sqrt{3}} = D_{|x - 1|}^{\max}(\rho \| \sigma).$$
3. For the operator-convex generator $f(x) = (x - 1)^2$, the quantum $\chi^2$-divergence
   $\chi^2(\rho \| \sigma) = D_f^{\max}(\rho \| \sigma)$ satisfies
   $$\frac{\|\rho - \sigma\|_1}{2} \left( \frac{f(m)}{1 - m} + \frac{f(M)}{M - 1} \right)
     = \frac{1}{2\sqrt{3}} < \frac{1}{3} = \chi^2(\rho \| \sigma),$$
   violating Eq. (50).

#### Formal Verification and Adjusted formulation

- **Counterexamples** (`Papers/arxiv_2501_14340/ErrataCounterexamples.lean`):
  - `errataRho_posDef`, `errataSigma_posDef`, `errata_abs_sub_le_add`: verify positive
    definiteness and $|\rho - \sigma| \le \rho + \sigma$ for the qubit pair above.
  - `errata_maxFDivergence_abs_sub_one_gt_traceNorm`: proves
    $\|\rho - \sigma\|_1 < D_{|x - 1|}^{\max}(\rho \| \sigma)$.
  - `errata_theorem4_counterexample` and `errata_theorem4_quantumChiSq_counterexample`: verify that
    `quantumChiSq` is an instance of `IsQuantumFDivergence (fun x ↦ (x - 1) ^ 2)` violating
    Eq. (50) on $(\rho, \sigma)$ while all standing assumptions and Eq. (49) hold.
- **Adjusted formulations** (`Papers/arxiv_2501_14340/PinskerBounds.lean`):
  - `maxFDivergence_le_reverse_pinsker` and `maxFDivergence_reverse_pinsker`: unconditional quantum
    reverse Pinsker bound holding for all density matrices $\rho, \sigma$ ($\sigma > 0$) with
    $D_{|x - 1|}^{\max}(\rho \| \sigma)$ in place of $\|\rho - \sigma\|_1$.
  - `thm_QrevPinskerbound_repaired` and `thm_QrevPinskerbound_repaired_ereal`: Eq. (50) under the
    exact trace-norm coincidence condition $D_{|x - 1|}^{\max}(\rho \| \sigma) = \|\rho - \sigma\|_1$.
  - `thm_QrevPinskerbound_of_commute` and `thm_QrevPinskerbound_sharpness_witness`: commuting
    specialization (where the coincidence holds automatically) and qutrit sharpness witness.

---

### 2. Appendix Lemma 1 (Eqs. (57)–(59), `paper.tex:795–823`)

#### Statement in `arXiv:2501.14340v1`

Appendix Lemma 1 asserts that for any normal operators $A, B$ on a finite-dimensional Hilbert
space and any functions $f, g, h : \mathbb{C} \to \mathbb{C}$,
$$\mathrm{Tr}\bigl(g(A) f(AB) h(A)\bigr) = \mathrm{Tr}\bigl(g(A) f(BA) h(A)\bigr) \qquad \text{(Eq. (57))},$$
and its proof writes $AB = \sum_i \lambda_i |u_i\rangle\langle u_i|$ as a spectral
decomposition with nonnegative eigenvalues $\lambda_i \ge 0$ and orthonormal eigenvectors
$|u_i\rangle$, deducing $f(AB) = P(AB)$ via a Lagrange interpolation polynomial $P$ of degree
$\le n$.

#### Obstruction and Counterexample

1. The product of two Hermitian (hence normal) matrices need not be normal or even diagonalizable.
   For
   $$A = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \qquad
     B = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix},$$
   both $A$ and $B$ are Hermitian (hence normal), yet
   $$AB = \begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix}$$
   is nonzero and nilpotent ($(AB)^2 = 0$). Consequently, $AB$ is neither normal nor diagonalizable
   in an orthonormal basis, its spectrum is $\{0\}$, and the Lagrange interpolation polynomial $P$
   matching $f(z) = z$ on $\{0\}$ is $P \equiv 0$, so $P(AB) = 0 \ne AB$.
2. Even in dimension 1, for Hermitian $A_1 = (1)$ and $B_1 = (-1)$, the product $A_1 B_1 = (-1)$
   has strictly negative eigenvalue $-1 < 0$, contradicting the proof's assumption $\lambda_i \ge 0$.

#### Formal Verification and Adjusted formulation

- **Counterexamples** (`Papers/arxiv_2501_14340/ErrataCounterexamples.lean`):
  - `errataNormalAB_not_isStarNormal`, `errataNormalAB_not_orthonormal_diagonalizable`, and
    `errataNormalAB_lagrange_zero_fails`: prove that `errataNormalA` and `errataNormalB` are
    Hermitian (hence normal), while their product is nonzero, nilpotent of order 2, non-normal,
    not diagonalizable in an orthonormal basis, has spectrum $\{0\}$, and satisfies
    $P(AB) = 0 \ne AB$ for the Lagrange interpolant $P$ of $z \mapsto z$ on $\{0\}$.
  - `errataNormalAB_negative_eigenvalue_fin_one`: exhibits Hermitian $1 \times 1$ matrices whose
    product has eigenvalue $-1 < 0$.
- **Adjusted formulations** (`Papers/arxiv_2501_14340/OperatorConvexity.lean`):
  - `trace_aeval_mul_comm_of_commute`: polynomial version $\mathrm{Tr}(G \, P(AB) \, H) =
    \mathrm{Tr}(G \, P(BA) \, H)$ (Eq. (58)) for arbitrary matrices $A, B$, any matrices $G, H$
    commuting with $A$, and any polynomial $P \in \mathbb{C}[X]$.
  - `trace_cfc_mul_simCFCLeft_mul_cfc`, `trace_inv_mul_simCFCLeft_mul_self`,
    `trace_mul_simCFCLeft_eq_trace_mul_simCFCRight`, and
    `trace_mul_simCFCLeft_eq_trace_sqrt_mul_cfc_mul_sqrt`: full functional-calculus identities
    (Eqs. (57) and (59)) for $A > 0$ and $B \ge 0$ (the exact regime used in the paper's
    derivations, where $AB$ and $BA$ are similar to the positive-semidefinite Hermitian matrix
    $A^{1/2} B A^{1/2}$ via `simCFCLeft` and `simCFCRight`).

## Source & Attribution

- **Title**: *From Classical to Quantum: Explicit Classical Distributions Achieving Maximal Quantum $f$-Divergence*
- **Author(s)**: Dimitri Lanier, Julien Béguinot, Olivier Rioul
- **Copyright**: Copyright © 2025 Dimitri Lanier, Julien Béguinot, Olivier Rioul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14340 (`arXiv:2501.14340v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, theorem, corollary, displayed identity, and application proof in
  `paper.tex` (`arXiv:2501.14340v1`) is formalized strictly inside
  `namespace Papers.arxiv_2501_14340` and proved unconditionally under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.
- Two statement discrepancies found in the compiled source (Theorem 4 under
  $|\rho - \sigma| \le \rho + \sigma$ at `paper.tex:628–660`, and Appendix Lemma 1 for general
  normal operators at `paper.tex:795–823`) are documented in `## Formalization Notes`, proved via
  explicit counterexamples in `ErrataCounterexamples.lean`, and paired with sharp amended
  formulations in `PinskerBounds.lean` and `OperatorConvexity.lean`.
- Empirical numerical figures (`final_chi_bound.png` and `aud_eis_final.png`, Monte Carlo plots of
  random $4 \times 4$ states) are non-theorem experimental illustrations; their underlying
  mathematical comparisons are formalized analytically in `PinskerBounds.lean` and
  `ReversePinskerComparisons.lean`.

## Module Map

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [`ClassicalDivergence.lean`](Papers/arxiv_2501_14340/ClassicalDivergence.lean) | Section I, Def. 1, Eqs. (1)–(2); III.A–B classical prerequisites | `classicalFDiv`, `fDiv_probMeasureOfDist`, `classicalFDiv_nonneg`, `classicalFDiv_channel_le`, `classicalChiSq`, `classicalTV`, `nishiyama_sason_chiSq`, `binette_reverse_pinsker`, `binette_reverse_pinsker_min_max`, `binette_ternary_equality_witness` |
| [`OperatorConvexity.lean`](Papers/arxiv_2501_14340/OperatorConvexity.lean) | Appendix Lemmas 1–2, simultaneous diagonalization | `exists_orthonormalBasis_eigenvectors_of_commute`, `trace_aeval_mul_comm_of_commute`, `trace_cfc_mul_simCFCLeft_mul_cfc`, `trace_inv_mul_simCFCLeft_mul_self`, `IsOperatorConvex`, `hansen_pedersen_operator_jensen`, `lem_opconvex` |
| [`MaximalDivergence.lean`](Papers/arxiv_2501_14340/MaximalDivergence.lean) | Section I Def. 2; Section II.A Theorem 1 | `IsQuantumChannel`, `IsQuantumFDivergence`, `IsQuantumFDivergenceEReal`, `maxFDivergence`, `maxDivDistR`, `maxDivDistS`, `maxDivStateR`, `maxDivStateS`, `maxDivChannel`, `theorem_maintheo`, `theorem_maintheo_ereal`, `maxFDivergence_maxDivState` |
| [`DataProcessing.lean`](Papers/arxiv_2501_14340/DataProcessing.lean) | Section II.B, Theorem 2, Corollary 1 | `maxRelativeEntropy`, `quantumChiSq`, `maxFDivergence_eq_re_trace_simCFCLeft`, `maxFDivergence_mul_eq_re_trace_simCFC`, `thm_dpi_rs`, `thm_dpi_rs_maxFDivergence`, `thm_dpi_rs_le_rho_sigma`, `thm_dpi`, `isQuantumFDivergence_maxFDivergence`, `isQuantumFDivergence_measuredFDivergence`, `isQuantumFDivergence_traceNorm`, `isQuantumFDivergence_quantumChiSq_sub_one_sq`, `corollary_ctq`, `corollary_ctq_ereal` |
| [`PinskerBounds.lean`](Papers/arxiv_2501_14340/PinskerBounds.lean) | Section III.A Theorem 3; Section III.B Theorem 4 | `chiSq_pinsker`, `thm_improved_pinsker`, `traceNorm_sub_le_improved_chiSq`, `temme_decoherence_improved_bound`, `temme_decoherence_strict_improvement`, `depolarizing_gkls_temme_witness`, `maxFDivergence_le_reverse_pinsker`, `maxFDivergence_reverse_pinsker`, `thm_QrevPinskerbound_repaired`, `thm_QrevPinskerbound_repaired_ereal`, `thm_QrevPinskerbound_of_commute`, `thm_QrevPinskerbound_sharpness_witness` |
| [`ReversePinskerComparisons.lean`](Papers/arxiv_2501_14340/ReversePinskerComparisons.lean) | Sections III.C & III.D | `exp_maxRelativeEntropy_eq_maxEigenvalue`, `exp_neg_maxRelativeEntropy_eq_minEigenvalue`, `hircheTomamichelZeta`, `hircheTomamichel_second_integral_eq`, `hircheTomamichel_ibp_left`, `hircheTomamichel_ibp_right`, `hircheTomamichelZeta_eq_binette`, `relativeEntropy_eq_maxFDivergence_mul_log_of_commute`, `relativeEntropy_le_binette_of_commute`, `audenaertEisertBound`, `binette_mul_log_le_audenaertEisert`, `binette_mul_log_lt_audenaertEisert_witness` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2501_14340/ErrataCounterexamples.lean) | Formal counterexamples for Theorem 4 & Appendix Lemma 1 | `errataRho_posDef`, `errata_abs_sub_le_add`, `errata_maxFDivergence_abs_sub_one_gt_traceNorm`, `errata_theorem4_counterexample`, `errata_theorem4_quantumChiSq_counterexample`, `errataNormalAB_not_isStarNormal`, `errataNormalAB_not_orthonormal_diagonalizable`, `errataNormalAB_lagrange_zero_fails`, `errataNormalAB_negative_eigenvalue_fin_one` |

## Verification

```bash
lake build
lake exe runLinter --no-build Papers
lake exe module-system Papers
lake exe axioms --root Papers
```
