# Formalization of `arXiv:2506.03947`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jemima M. Tabeart, Selime Gürol, John W. Pearson, and Anthony T. Weaver,
*Block Alpha-Circulant Preconditioners for All-at-Once Diffusion-Based Covariance Operators*
(`arXiv:2506.03947`, compiled source `Resubmission.tex`).

All definitions, lemmas, propositions, theorems, corollaries, and counterexamples are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom
axioms or `sorry` placeholders, strictly inside `namespace Papers.arxiv_2506_03947`.

## Scope & Boundaries

- **Formalized theoretical results**: Every mathematical definition, lemma, proposition, theorem,
  corollary, remark, algorithm specification, and analytical appendix derivation in compiled
  `Resubmission.tex`:
  - Section 2.1: explicit inverse $\mathcal{A}^{-1}$, Lemma 1 (`lemma:Zalpha`), Theorem 1
    (`thm:evals`), Remark 1 (with the required hypothesis $1 \le \mu_{\min}(A)$), Theorem 2
    (explicit diagonalization of $\mathcal{P}_\alpha^{-1}\mathcal{A}$ and non-diagonalizability
    of $\mathcal{A}$ for $\ell \ge 2$), and Corollary 1 (`cor:extremeevals`).
  - Section 2.2: DFT unitarity, repaired Kronecker–DFT factorizations of $C_\alpha$,
    $\mathcal{P}_\alpha$, and $\mathcal{P}_\alpha^{-1}$ (Equations 4–5), full spatial-temporal
    simultaneous Kronecker diagonalization, and parallel block decoupling (Equations 6–7).
  - Section 3: geometry of scaled $\ell$-th roots of unity (Figure 1), normality and unitary
    diagonalization of $B_j = A - \lambda_j I_N$, amended Lemma 2 (`lem:evals`), polynomial
    operator-norm error bounds (Equations 10–11), Theorem 3 (`thm:AxelssonIteration`) and
    real-root iteration-count comparison, Proposition 1 (`prop:errorbound`), Lemma 3
    (`lem:asymptoticrate`), Theorem 4 (`thm:convergence`) and its bullet corollaries, and
    Proposition 2 (Opfer–Schober degree-$1$ minimax optimality).
  - Section 4: equivalence between complex shifted blocks and real generalized saddle-point
    systems (Equation 15 and a sign-normalized variant covering lower-half-plane roots),
    positive definiteness of $\mathcal{P}_D$ (Equation 16), indefiniteness of $\mathcal{S}$,
    Theorem 5 ($\sigma(\mathcal{P}_D^{-1}\mathcal{S}) \subset (-1, -1/\sqrt{2}] \cup
    [1/\sqrt{2}, 1)$), diagonalizability, and sharpness at $\pm 1/\sqrt{2}$.
  - Section 5 & Appendix A: exact eigendecomposition, normalized eigenvectors, extreme
    eigenvalues, and $n_x \to \infty$ asymptotics of the 2D shifted negative Dirichlet Laplacian;
    eigenvector-matrix conditioning $\kappa_2(U^* \Gamma_\alpha) = \alpha^{-(\ell-1)/\ell} \to
    \infty$ as $\alpha \to 0^+$; monotonicity and limit of $\lambda_{\max}(\mathcal{P}_\alpha^{-1}
    \mathcal{A})$ as $\ell \to \infty$; $10$-th root symmetries; and Algorithm 1
    (`alg:AssignIterations`) well-definedness, conjugate symmetry, monotonicity, equal-tolerance
    property, and budget bounds.
  - Five minor mathematical discrepancies in compiled `Resubmission.tex` are documented in
    `## Formalization Notes` with compiling counterexamples in `Errata.lean` and
    sharp amended theorems.
- **Empirical experiments boundary**: The MATLAB timing benchmarks, AMG wallclock measurements,
  and numerical iteration-count tables/plots reported in Sections 5.1–5.4 (Tables 1–8 and
  Figures 2–8, aside from the analytical formulas of Figure 2 right panel and Section 5.2) are
  experimental observations rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2506_03947.lean`: public root module importing all sub-modules below.
- `Papers/arxiv_2506_03947/Defs.lean`: core matrix, root-of-unity, DFT, Chebyshev polynomial,
  saddle-point, and 2D Dirichlet diffusion definitions.
- `Papers/arxiv_2506_03947/SpectralAnalysis.lean`: inverse of $\mathcal{A}$, Lemma 1
  (`lemma:Zalpha`), Theorem 1 (`thm:evals`), and repaired Remark 1.
- `Papers/arxiv_2506_03947/Diagonalization.lean`: Theorem 2 (diagonalizability of
  $\mathcal{P}_\alpha^{-1}\mathcal{A}$ and non-diagonalizability of $\mathcal{A}$), Corollary 1
  (`cor:extremeevals`), and $\ell$-scaling asymptotics.
- `Papers/arxiv_2506_03947/KroneckerDFT.lean`: DFT unitarity, repaired Kronecker–DFT
  decompositions (Equations 4–7), and $\kappa_2(U^* \Gamma_\alpha)$ conditioning analysis.
- `Papers/arxiv_2506_03947/ChebyshevConvergence.lean`: Section 3 (amended Lemma 2, Theorem 3,
  Proposition 1, Lemma 3, Theorem 4, and Proposition 2).
- `Papers/arxiv_2506_03947/SaddlePoint.lean`: Section 4 real saddle-point reformulation,
  sign-normalized lower-half-plane formulation, Theorem 5 spectral localization, and sharpness.
- `Papers/arxiv_2506_03947/DiffusionModelAndAlgorithm.lean`: Appendix A 2D Dirichlet Laplacian
  spectrum/eigenvectors/asymptotics, $10$-th root symmetries, and Section 5.1 Algorithm 1.
- `Papers/arxiv_2506_03947/JointWitness.lean`: Section 2.2 full simultaneous spatial-temporal
  Kronecker diagonalization and joint intended-domain instantiation on the concrete 2D diffusion
  benchmark operator ($\ell = 10$, $n_x = 2$, $D = 0.2$, $\alpha = 0.01$, $\eta = 0.2$).
- `Papers/arxiv_2506_03947/Errata.lean`: compiling counterexamples for all discrepancies in
  `## Formalization Notes`.

## Indexing Convention

Block and root indices use 0-based `Fin ℓ` rather than 1-based `{1, ..., ℓ}`:
`j = 0` corresponds to $\lambda_1 = \alpha^{1/\ell}$, and for even $\ell$, `j = ℓ / 2`
corresponds to $\lambda_{\ell/2 + 1} = -\alpha^{1/\ell}$.

## Formalization Notes

Reference source: `arXiv:2506.03947` (`Resubmission.tex`),
Jemima M. Tabeart, Selime Gürol, John W. Pearson, and Anthony T. Weaver,
*Block Alpha-Circulant Preconditioners for All-at-Once Diffusion-Based Covariance Operators*.

All counterexamples below satisfy the standing assumptions of the paper ($\ell > 2$ even, $A$ a
non-scalar symmetric positive definite matrix, and $0 < \alpha < \mu_{\min}(A)^\ell$) and are
formally verified under standard Lean axioms in `Papers/arxiv_2506_03947/Errata.lean`.

### 1. Remark 1 (Section 2.1, `Resubmission.tex`, lines 213–216): Missing Lower Bound $\mu_{\min}(A) \ge 1$

- **Compiled statement**: For any $\eta \in (0, 1)$ and $\alpha \in (0, \eta]$,
  $\max_{\lambda \in \sigma(\mathcal{P}_\alpha^{-1}\mathcal{A})} |\lambda - 1| \le \frac{\alpha}{1 - \eta}$.
- **Note**: In Lin and Ng (2021, Theorem 3.2), this clustering estimate relies on the
  normalization $\|A^{-1}\|_2 \le 1$ (equivalently $\mu_{\min}(A) \ge 1$, or more generally
  $\mu_{\min}(A)^\ell \ge 1$), which holds for the diffusion model of Section 5 and Appendix A but
  is omitted from the standing assumptions of Section 2.1. When $\mu_{\min}(A) < 1$, the bound
  fails even under Corollary 1's stronger assumption $\alpha < \mu_{\min}(A)^\ell$.
- **Counterexample** (`Papers.arxiv_2506_03947.erratum_remark1_counterexample`): Take
  $\ell = 4$, $A = \mathrm{diag}(1/2, 1) \in \mathbb{R}^{2 \times 2}$ (SPD with $\mu_{\min} = 1/2$),
  $\eta = 1/2 \in (0, 1)$, and $\alpha = 1/32 \in (0, \eta]$ with $\alpha < (1/2)^4 = \mu_{\min}^4$.
  Then $\lambda = (1/16)/(1/16 - 1/32) = 2 \in \sigma(\mathcal{P}_\alpha^{-1}\mathcal{A})$, giving
  $|\lambda - 1| = 1 > 1/16 = \alpha / (1 - \eta)$.
- **Formalized statement**: `Papers.arxiv_2506_03947.abs_sub_one_le_of_mem_spectrum_precond`
  (`SpectralAnalysis.lean`) proves $|\lambda - 1| \le \alpha / (1 - \eta)$ under the additional
  assumption $1 \le \mu_{\min}(A)$.

### 2. Equations (4)–(5) (Section 2.2, `Resubmission.tex`, lines 277–297): Swapped DFT Factors $U$ and $U^*$

- **Compiled statement**: With $C_\alpha$ having $1$ on the subdiagonal and $\alpha$ in the
  top-right entry $(1, \ell)$, and with $U_{r,j} = \ell^{-1/2} \exp(2\pi i (r-1)(j-1)/\ell)$ and
  $\lambda_j = \alpha^{1/\ell} \exp(2\pi i (j-1)/\ell)$, Equations `eq:palpha` and `eq:Paform`
  write $C_\alpha = \Gamma_\alpha^{-1} U \Lambda U^* \Gamma_\alpha$ and
  $\mathcal{P}_\alpha = (\Gamma_\alpha^{-1} U \otimes I_N)(I_\ell \otimes A - \Lambda \otimes I_N)(U^* \Gamma_\alpha \otimes I_N)$
  (and analogously for $\mathcal{P}_\alpha^{-1}$).
- **Note**: Because the $(r, c)$ entry of $U \Lambda U^*$ selects $c \equiv r + 1 \pmod{\ell}$
  (superdiagonal shift) whereas $C_\alpha$ is the subdiagonal shift $r \equiv c + 1 \pmod{\ell}$,
  the positions of $U$ and $U^*$ are swapped for every $\ell \ge 3$. (Line 283 also writes
  $\Lambda \in \mathbb{R}^{\ell \times \ell}$ in place of $\mathbb{C}^{\ell \times \ell}$.)
- **Counterexample** (`Papers.arxiv_2506_03947.erratum_kronecker_dft_swap_counterexample`):
  For $\ell = 4$, $A = \mathrm{diag}(2, 3)$, and $\alpha = 1$, the matrix identities
  $C_1 = \Gamma_1^{-1} U \Lambda U^* \Gamma_1$,
  $\mathcal{P}_1 = (\Gamma_1^{-1} U \otimes I_2)(I_4 \otimes A - \Lambda \otimes I_2)(U^* \Gamma_1 \otimes I_2)$,
  and the corresponding inverse identity all fail strictly (since $U \Lambda U^* = C_1^\top \ne C_1$).
- **Amended theorems**: `Papers.arxiv_2506_03947.alphaCirculant_eq_conj`,
  `Papers.arxiv_2506_03947.blockAlphaPrecond_kronecker_decomp`,
  `Papers.arxiv_2506_03947.blockAlphaPrecond_inv_kronecker_decomp` (`KroneckerDFT.lean`), and
  `Papers.arxiv_2506_03947.blockAlphaPrecond_full_spectral_decomp` (`JointWitness.lean`) prove
  the exact identities with $C_\alpha = \Gamma_\alpha^{-1} U^* \Lambda U \Gamma_\alpha$. Because
  both $U$ and $U^*$ are unitary, the $\ell_2$ condition number $\kappa_2(U \Gamma_\alpha) =
  \kappa_2(U^* \Gamma_\alpha) = \alpha^{-(\ell-1)/\ell}$ is unaffected.

### 3. Lemma 2 (Section 3, `Resubmission.tex`, lines 386–388): Imaginary-Part Sign of Eigenvalues of $B_j$

- **Compiled statement**: Lemma `lem:evals` states that the eigenvalues $\xi_j^{(k)}$ of
  $B_j = A - \lambda_j I_N$ "have imaginary part given by $\Im(\lambda_j)$", while immediately
  writing $S_j := [\mu_N - \Re(\lambda_j) - i\Im(\lambda_j), \mu_1 - \Re(\lambda_j) - i\Im(\lambda_j)]$.
- **Note**: Since $B_j = A - \lambda_j I_N$ with $A$ real symmetric, each eigenvalue is
  $\xi_j^{(k)} = \mu_k - \lambda_j$, whose imaginary part is $-\Im(\lambda_j)$ rather than
  $+\Im(\lambda_j)$ whenever $\Im(\lambda_j) \ne 0$.
- **Counterexample** (`Papers.arxiv_2506_03947.erratum_lemma2_imag_sign_counterexample`):
  For $\ell = 4$, $A = \mathrm{diag}(2, 3)$, $\alpha = 1$, and $j = 1$ (0-indexed, so $\lambda_1 = i$
  and $\Im(\lambda_1) = 1$), the eigenvalue $2 - i \in \sigma(B_1)$ has imaginary part $-1 \ne 1$.
- **Formalized statement**: `Papers.arxiv_2506_03947.shiftedBlock_eigenvalue_im_eq`
  (`ChebyshevConvergence.lean`) proves $\Im(\xi_j^{(k)}) = -\Im(\lambda_j)$ and
  $\xi_j^{(k)} \in S_j$.

### 4. Theorem 4 Proof (Section 3.2, `Resubmission.tex`, lines 544–549): Algebraic Simplification of the Radicand

- **Compiled proof step**: From $\sqrt{(a^2 - b^2 - 1)^2 + 4a^2 b^2} + (a^2 - b^2 - 1) > 2(a^2 - 1)$,
  the proof writes that this inequality "simplifies to
  $\sqrt{(a^2 + b^2 - 1)^2 + 4a^2 b^2} > a^2 + b^2 - 1$".
- **Note**: Moving $(a^2 - b^2 - 1)$ to the right-hand side yields
  $\sqrt{(a^2 - b^2 - 1)^2 + 4a^2 b^2} > a^2 + b^2 - 1$, where the radicand obeys the identity
  $(a^2 - b^2 - 1)^2 + 4a^2 b^2 = (a^2 + b^2 - 1)^2 + 4b^2$ rather than
  $(a^2 + b^2 - 1)^2 + 4a^2 b^2$. Whenever $a > 1$ and $b \ne 0$, the printed radicand strictly
  exceeds the true radicand. Theorem 4 itself remains valid because $4b^2 > 0$ still gives
  $\sqrt{(a^2 + b^2 - 1)^2 + 4b^2} > a^2 + b^2 - 1$.
- **Counterexample and amended identity**
  (`Papers.arxiv_2506_03947.erratum_thm4_proof_radicand_identity`): Proves
  $(a^2 - b^2 - 1)^2 + 4a^2 b^2 = (a^2 + b^2 - 1)^2 + 4b^2$ identically for all $a, b \in \mathbb{R}$,
  and verifies on the shifted block $\ell = 4$, $A = \mathrm{diag}(2, 3)$, $\alpha = 1$, $j = 1$
  ($a = 5, b = -2$) that the true radicand is $800 < 1184$. Theorem 4 is proved cleanly via the
  corrected algebra in `Papers.arxiv_2506_03947.thm_convergence_strict` (`ChebyshevConvergence.lean`).

### 5. Section 4 (`eq:saddlesystem` and Theorem 5, `Resubmission.tex`, lines 607–660): Negative Diagonal Block for Lower-Half-Plane Roots

- **Compiled statement**: Equation `eq:saddlesystem` writes the saddle-point system with
  $\Phi = \Im(\lambda_j) I_N$ and $\Psi = A - \Re(\lambda_j) I_N$, states "with $\Phi$ and $\Psi$
  symmetric positive definite", forms $\mathcal{P}_D = \mathrm{blkdiag}(\Phi + \Psi, \Phi + \Psi)$,
  and states in Theorem 5 that $\sigma(\mathcal{P}_D^{-1}\mathcal{S}) \subset
  [-1, -1/\sqrt{2}] \cup [1/\sqrt{2}, 1]$.
- **Note**: For every lower-half-plane scaled root ($\Im(\lambda_j) < 0$, i.e., the second
  half of the non-real roots), $\Phi = \Im(\lambda_j) I_N$ is negative definite rather than
  positive definite. Consequently, Theorem 5's spectral inclusion fails for the un-normalized
  blocks, and $\mathcal{P}_D$ can even become singular.
- **Counterexamples**:
  - `Papers.arxiv_2506_03947.erratum_saddle_lowerHalf_counterexample`: Take $\ell = 4$,
    $A = \mathrm{diag}(2, 3)$ ($\mu_{\min} = 2 > 1$), $\alpha = 1 < \mu_{\min}^4$, and $j = 3$
    (0-indexed, so $\lambda_3 = -i$ and $\Im(\lambda_3) = -1$). Then $\Phi = -I_2$ is not SPD and
    $\sqrt{5} \in \sigma(\mathcal{P}_D^{-1}\mathcal{S})$ lies strictly outside
    $[-1, -1/\sqrt{2}] \cup [1/\sqrt{2}, 1]$.
  - `Papers.arxiv_2506_03947.erratum_saddle_lowerHalf_singular_precond`: Take $\ell = 8$,
    $A = \mathrm{diag}(\sqrt{2}, 2)$ ($\mu_{\min} = \sqrt{2} > 1$), $\alpha = 1 < \mu_{\min}^8$,
    and $j = 7$ ($\lambda_7 = \frac{\sqrt{2}}{2} - i\frac{\sqrt{2}}{2}$). Then $\Phi + \Psi$ has
    a zero diagonal entry, so $\mathcal{P}_D$ is singular and $\mathcal{P}_D^{-1}$ does not exist.
- **Amended theorems**: In `SaddlePoint.lean`, `saddlePrecond_inv_mul_saddleSystem_eigenvalue_mem`
  and `saddlePrecond_shiftedBlock_upperHalf_spectrum` establish Theorem 5 for general SPD
  $\Phi, \Psi$ and upper-half-plane roots $\Im(\lambda_j) > 0$, while
  `complex_shifted_mulVec_iff_saddleSystem_abs` and `saddlePrecond_shiftedBlock_normalized_spectrum`
  negate the imaginary sign when $\Im(\lambda_j) < 0$ so that $\Phi = |\Im(\lambda_j)| I_N \succ 0$
  uniformly across all non-real roots.

## Source & Attribution

- **Title**: *Block Alpha-Circulant Preconditioners for All-at-Once Diffusion-Based Covariance Operators*
- **Author(s)**: Jemima M. Tabeart, Selime Gürol, John W. Pearson, Anthony T. Weaver
- **Copyright**: Copyright © 2026 Jemima M. Tabeart, Selime Gürol, John W. Pearson, Anthony T. Weaver (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03947 (`arXiv:2506.03947v4`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
