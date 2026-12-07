# Non-Orthogonal Pilot Sequence Design for Multi-Cells Interference Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of the mathematical definitions, theorems,
lemmas, constructions, and algorithmic convergence results from:

- **Authors**: Zhi Gu, Wai Ho Mow
- **Title**: *Non-Orthogonal Pilot Sequence Design for Multi-Cells Interference Networks*
- **arXiv**: `arXiv:2510.16792v1` (https://arxiv.org/abs/2510.16792)

## Source & Attribution

- **Title**: *Non-Orthogonal Pilot Sequence Design for Multi-Cells Interference Networks*
- **Author(s)**: Zhi Gu, Wai Ho Mow
- **Copyright**: Copyright © 2025 Zhi Gu, Wai Ho Mow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16792 (`arXiv:2510.16792v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, theorems, remarks, constructions,
and algorithmic convergence results of `arXiv:2510.16792v1` (`Manuscript_v6.tex`, Sections II–V)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
axiomatized pillars or unproved hypotheses. Empirical MATLAB runtime and Monte Carlo simulation
plots in Section V (Figs. 2–11) are numerical experiments outside formal proof scope; the
analytical matrix families, concrete benchmark matrices $\mathbf{B}_1, \mathbf{B}_2$, and
theoretical bounds referenced in Section V are formalized.

1. **Multi-Cell Uplink Pilot Model, Channel Estimation MSE, ETSC, PAPR, and Welch Bounds (Section II)**:
   Formalizes the complex sequence inner product $\langle \mathbf{a}, \mathbf{b}\rangle = \sum_{k=0}^{\tau-1} a[k]b^*[k]$,
   unitary discrete Fourier transform matrices $\mathbf{F}_N$, the $J$-cell Wyner-type uplink pilot
   signal model with inter-cell interference power factor matrix $\mathbf{B} = [\beta_{m,n}]$,
   least-squares channel estimation error and its probabilistic Bochner-integral MSE derivation
   $\mathrm{MSE}_{j,k}^{\mathrm{LS}} = \mathbb{E}[\|h_{j,j,k} - \hat{h}_{j,j,k}^{\mathrm{LS}}\|^2] = \Psi_{j,k} + \Upsilon_{j,k} + \sigma^2$
   (with an explicit finite probability space witness), the total intra-cell and inter-cell
   interference identities, the extended Gram matrix $\mathbf{G_B}$ (including a sufficient
   positive-semidefiniteness criterion and a counterexample on $\mathbf{B}_2$ showing $\mathbf{G_B}$
   need not be PSD for arbitrary $\mathbf{B}$), the Extended Total Squared Correlation
   $\mathrm{ETSC}(\mathcal{S}, \mathbf{B}) = \|\mathbf{G_B}\|_F^2$ (bridged to Mathlib's
   `Matrix.Norms.Frobenius`), the sum-MSE identity
   $\mathrm{MSE}^{\mathrm{LS}} = \|\mathbf{G_B}\|_F^2 - JK + JK\sigma^2$, the Peak-to-Average
   Power Ratio (PAPR) and its $0\text{ dB}$ attainment on unimodular sequences, the traditional
   Welch bound $\mathrm{TSC}(\mathcal{S}) \ge (JK)^2/\tau$, the characterization of
   Welch-Bound-Equality (WBE) sequence sets via $\mathbf{S}\mathbf{S}^H = \frac{K}{\tau}\mathbf{I}_\tau$,
   and a proof of the Wang et al. two-cell extended Welch bound (Eq. 19) for $0 < K \le \tau$ and
   $0 \le \beta \le 1$.
2. **Cross-Inner Product Theorem and New Extended Welch Bound (Section III & Section V)**:
   Formalizes Theorem 1 (the Cross-inner Product Theorem) and its reduction to the traditional Inner
   Product Theorem (Remark 1), Theorem 2 (the New Extended Welch Bound
   $\mathrm{ETSC}(\mathcal{S}, \mathbf{B}) \ge \frac{K^2}{\tau}\sum_{i,j}\beta_{i,j}$ for unimodular
   sequence sets with $\tau \le K$ and positive-definite $\mathbf{B}$), the necessary and sufficient
   condition that equality holds if and only if each cell sequence matrix $\mathbf{S}_j$ is a WBE
   sequence set, an explicit truncated-Fourier unimodular WBE construction achieving the bound for
   all $0 < \tau \le K$, the all-ones reduction to the classical Welch bound (Remark 3), and the
   positive-(semi)definiteness analysis of equicorrelation Toeplitz matrices (`Matrix.equicorr`),
   diagonally dominant symmetric matrices (`Matrix.IsRowDiagDominant` and
   `Matrix.IsStrictlyRowDiagDominant`), and the concrete $3 \times 3$ matrices $\mathbf{B}_1, \mathbf{B}_2$
   from Section V, together with intended-domain non-vacuity on $(J, K, \tau) = (3, 42, 39)$.
3. **Majorization-Minimization (MM) Framework and ETSC-MM Algorithm (Section IV)**:
   Formalizes the general MM framework (bridged to `Optimization.IsMajorizerOn`) and monotone
   convergence of bounded-below MM trajectories (Section IV-A), the Hermitian quadratic
   majorization lemma (Lemma 1, with a counterexample to the printed unscaled variant), the block
   selection matrices $\mathbf{T}_n$ and $\mathbf{U}_{ij} = \mathbf{T}_i^H \mathbf{T}_j$, the
   quartic-to-quadratic reformulation matrix $\mathbf{\Lambda}_1$ and Theorem 3 showing its full
   real spectrum and maximum eigenvalue $\lambda_{\max}(\mathbf{\Lambda}_1) = \tau$, the full
   Kronecker product characteristic polynomial, eigenvalue multiset, and spectrum lemma (Lemma 2),
   the two-step majorization surrogates $u_1$ and $u_2$, the intermediate matrix $\mathbf{\Lambda}_2$,
   its Kronecker factorization
   $\mathbf{\Lambda}_2 = (\mathbf{W} \odot ((\mathcal{S}^{(l)})^H\mathcal{S}^{(l)})^*) \otimes \mathbf{I}_\tau$,
   and the exact spectral reduction
   $\lambda_{\max}(\mathbf{\Lambda}_2) = \lambda_{\max}(\mathbf{W} \odot ((\mathcal{S}^{(l)})^H\mathcal{S}^{(l)}))$,
   the proxy vector $\mathbf{y}$ and its $\mathcal{O}(N^2 \tau)$ sparse form
   $\mathbf{y} = -\mathbf{\Lambda}_2\mathbf{x}^{(l)} + (N\lambda_1 + \lambda_2)\mathbf{x}^{(l)}$,
   the closed-form optimal block-normalization update for unit-energy sequences ($\mathcal{P}1$) and
   $1/\sqrt{\tau}$-normalized elementwise phase projection update for unimodular sequences
   ($\mathcal{P}2$, with a counterexample to the unnormalized printed formula), and the concrete
   Algorithm 1 iterations (`algorithm1Unit`, `algorithm1Unimodular`) using $\lambda_1 = \tau$ and
   $\lambda_2^{(l)} = \lambda_{\max}(\mathbf{\Lambda}_2^{(l)})$ with unconditional monotone
   descent, convergence (Section IV-D), and intended-domain non-vacuity.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Contents |
| :--- | :--- | :--- |
| Section II | `Papers/arxiv_2510_16792/SystemModel.lean` | Sequence inner product, DFT matrix $\mathbf{F}_N$, $J$-cell pilot system model, LS MSE, extended Gram matrix $\mathbf{G_B}$, ETSC, PAPR, unimodular sequences, traditional Welch bound, and WBE sequence sets |
| Section II (analytical supplements) | `Papers/arxiv_2510_16792/SystemBounds.lean` | Canonical Frobenius norm bridge, Bochner-integral derivation of Eq. (5) + probability-space witness, Wang et al. two-cell extended Welch bound (Eq. 19), and $\mathbf{G_B}$ PSD criterion + $\mathbf{B}_2$ counterexample |
| Section III & Section V | `Papers/arxiv_2510_16792/ExtendedWelchBound.lean` | Theorem 1, Remark 1, Theorem 2, WBE equality condition, truncated-Fourier optimal construction, Remark 3, and Section V matrix families ($\mathbf{B}_1, \mathbf{B}_2$) |
| Section IV-A, IV-B (Part 1), IV-C | `Papers/arxiv_2510_16792/Majorization.lean` | General MM framework (bridged to `Optimization.IsMajorizerOn`), Lemma 1, block selection matrices $\mathbf{T}_n$ and $\mathbf{U}_{ij}$, matrix $\mathbf{\Lambda}_1$, Theorem 3 ($\lambda_{\max}(\mathbf{\Lambda}_1) = \tau$ and full spectrum), and Lemma 2 (Kronecker characteristic polynomial and spectrum) |
| Section IV-B (Part 2), IV-C | `Papers/arxiv_2510_16792/ETSCMMAlgorithm.lean` | Reformulations $\mathcal{P}4$–$\mathcal{P}8$, surrogates $u_1$ and $u_2$, matrix $\mathbf{\Lambda}_2$, Kronecker form and exact $\lambda_{\max}(\mathbf{\Lambda}_2) = \lambda_{\max}(\mathbf{W} \odot (\mathcal{S}^H\mathcal{S}))$ reduction (`lambda2Max`), proxy vector $\mathbf{y}$ and sparse formula |
| Section IV-B (Part 3), IV-D | `Papers/arxiv_2510_16792/ETSCMMConvergence.lean` | Closed-form updates for $\mathcal{P}1$ and $\mathcal{P}2$ (plus Eq. 48 counterexample), composite MM surrogate, parameterized and concrete Algorithm 1 trajectories (`algorithm1Unit`, `algorithm1Unimodular`), Section IV-D convergence, and non-vacuity |
| Umbrella | `Papers/arxiv_2510_16792.lean` | Top-level re-export of all paper modules |

## Formalization Notes

Five minor repairable statement discrepancies in `Manuscript_v6.tex` (`arXiv:2510.16792v1`) are
documented with concrete standard-Lean-axioms counterexamples and sharp repaired theorems:

1. **Factor of $2$ on the Linear Real-Part Term in Lemma 1 (`Manuscript_v6.tex:478`, `arXiv:2510.16792v1`)**:
   In the printed formula of Lemma 1 on line 478, the factor of $2$ before
   $\mathrm{Re}(\mathbf{x}^H (\mathbf{L} - \mathbf{M}) \mathbf{x}_0)$ is omitted (whereas both the
   cited source Song et al., 2015, Lemma 1 and the paper's own applications of Lemma 1 in Eq. (38)
   on line 532 and Eq. (43) on line 575 include the factor of $2$). Without this factor, evaluating
   at $\mathbf{x} = \mathbf{x}_0$ yields $\mathbf{x}_0^H \mathbf{M} \mathbf{x}_0$ instead of
   $\mathbf{x}_0^H \mathbf{L} \mathbf{x}_0$, violating tangency whenever
   $\mathbf{x}_0^H (\mathbf{M} - \mathbf{L}) \mathbf{x}_0 \ne 0$.
   In `Papers/arxiv_2510_16792/Majorization.lean`, `Papers.arxiv_2510_16792.quadMajorizerUnscaled_not_majorizer`
   and `Papers.arxiv_2510_16792.quadMajorizerUnscaled_counterexample` formalize the counterexample
   on $\mathbb{C}^1$ with $\mathbf{L} = 0$, $\mathbf{M} = \mathbf{I}_1 \succeq \mathbf{L}$, and
   $x_0 = 1$, while `Papers.arxiv_2510_16792.quadMajorizer` and
   `Papers.arxiv_2510_16792.quadMajorizer_isGlobalMajorizer` prove the repaired statement with the
   factor of $2$.

2. **Boundary Case $\beta = 1$ for the Equicorrelation Toeplitz Matrix (`Manuscript_v6.tex:709-721`, Section V-A, Item 1, Eq. (51), `arXiv:2510.16792v1`)**:
   Section V-A states that the special Toeplitz matrix $\mathbf{B}$ with diagonal $1$ and
   off-diagonal $\beta$ is always positive definite for $0 \le \beta \le 1$. At the boundary
   endpoint $\beta = 1$ with $J \ge 2$, $\mathbf{B} = \mathbf{1}_{J \times J}$ has rank $1 < J$ and
   annihilates any nonzero zero-sum vector.
   In `Papers/arxiv_2510_16792/ExtendedWelchBound.lean`,
   `Papers.arxiv_2510_16792.equicorrMatrix_at_one_not_posDef` proves the counterexample at
   $\beta = 1$ and $J = 2$, while `Papers.arxiv_2510_16792.equicorrMatrix_posSemidef` ($0 \le \beta \le 1$),
   `Papers.arxiv_2510_16792.equicorrMatrix_posDef` ($0 \le \beta < 1$), and
   `Papers.arxiv_2510_16792.new_extended_welch_bound_of_posSemidef` give the sharp repaired results.

3. **Weak vs. Strict Diagonal Dominance for Positive Definiteness (`Manuscript_v6.tex:707-728`, Section V-A, Item 2, Eq. (52), `arXiv:2510.16792v1`)**:
   Section V-A lists symmetric interference matrices satisfying weak row diagonal dominance
   $1 = \beta_{i,i} \ge \sum_{j \ne i} \beta_{i,j}$ as positive definite. Weak diagonal dominance
   guarantees positive semidefiniteness (admitting singular boundary matrices such as
   $\mathbf{1}_{2 \times 2}$), while strict row diagonal dominance guarantees positive definiteness.
   In `Papers/arxiv_2510_16792/ExtendedWelchBound.lean`,
   `Papers.arxiv_2510_16792.weaklyDiagDominant_interferenceMatrix_not_posDef` proves the
   counterexample on `allOnesMatrix 2`, while
   `Papers.arxiv_2510_16792.posSemidef_of_isInterferenceMatrix_isRowDiagDominant` and
   `Papers.arxiv_2510_16792.posDef_of_isInterferenceMatrix_isStrictlyRowDiagDominant` prove the
   sharp repaired criteria via `PaperLib.LinearAlgebra.Matrix.DiagDominant`.

4. **Omitted $1/\sqrt{\tau}$ Normalization Factor in the Unimodular Update Formula Eq. (48) (`Manuscript_v6.tex:604`, `arXiv:2510.16792v1`)**:
   Problem $\mathcal{P}2$ (Eq. 16, line 277) and Eq. (15) (line 270) impose the unimodular
   constraint $|s_{j,k}[t]|^2 = 1/\tau$ (so $\|\mathbf{s}_{j,k}\|^2 = 1$), whereas Eq. (48) on
   line 604 prints $x_n[t] = e^{i\varphi(y[n\tau + t])}$ without the $1/\sqrt{\tau}$ factor. For
   every $\tau \ge 2$, the unnormalized sequence has entrywise squared modulus $1 \ne 1/\tau$ and
   total energy $\tau \ne 1$.
   In `Papers/arxiv_2510_16792/ETSCMMConvergence.lean`,
   `Papers.arxiv_2510_16792.unitPhaseSeq_not_isUnimodularSeq` and
   `Papers.arxiv_2510_16792.unitPhaseSeq_not_isUnitEnergySeq` formalize the counterexample for all
   $\tau \ge 2$, while `Papers.arxiv_2510_16792.unimodularPhaseSeq`,
   `Papers.arxiv_2510_16792.unimodularPhaseSeq_isUnimodularSeq`,
   `Papers.arxiv_2510_16792.unimodularPhaseSeq_minimizes_distSq`,
   `Papers.arxiv_2510_16792.algorithm1Unimodular_antitone`, and
   `Papers.arxiv_2510_16792.algorithm1Unimodular_tendsto` prove the repaired update and all
   downstream convergence results.

5. **Positive Semidefiniteness Claim for the Extended Gram Matrix $\mathbf{G_B}$ (`Manuscript_v6.tex:229-240`, Section II-B, Eq. (10), `arXiv:2510.16792v1`)**:
   After defining $\mathbf{G_B}$ in Eq. (10), line 240 states that $\mathbf{G_B}$ is Hermitian and
   positive semi-definite. While $\mathbf{G_B}$ is always Hermitian for symmetric $\mathbf{B}$
   (`extendedGramMatrix_isHermitian`), it is not positive semidefinite for arbitrary symmetric
   interference matrices $\mathbf{B}$ with entries in $[0, 1]$ and unit diagonal; in particular, on
   the paper's own Section V-B matrix $\mathbf{B}_2$ with $(J, K, \tau) = (3, 1, 1)$ and constant
   unimodular sequences $s_{j,0}[0] = 1$, $x = [1, -1, 1]^T$ yields
   $x^H \mathbf{G}_{\mathbf{B}_2} x = 1 - 2\sqrt{3/5} < 0$. Downstream results in the paper do not
   depend on $\mathbf{G_B} \succeq 0$.
   In `Papers/arxiv_2510_16792/SystemBounds.lean`,
   `Papers.arxiv_2510_16792.extendedGramMatrix_not_posSemidef_counterexample` proves this
   counterexample and `Papers.arxiv_2510_16792.extendedGramMatrix_posSemidef_of_sqrt_posSemidef`
   proves via the Schur product theorem that $\mathbf{G_B}$ is positive semidefinite whenever the
   entrywise square-root matrix $[\sqrt{\beta_{i,j}}]$ is positive semidefinite.
