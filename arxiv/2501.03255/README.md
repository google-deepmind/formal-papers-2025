# A Novel STAP Algorithm via Volume Cross-Correlation Function on the Grassmann Manifold

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and BGVCF-STAP space-time adaptive processing
algorithm from Jia-Mian Li, Jian-Yi Chen, and Bing-Zhao Li, *A novel STAP algorithm via volume
cross-correlation function on the Grassmann manifold* (`arXiv:2501.03255v1`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
(`elsarticle-template.tex`, `arXiv:2501.03255v1`) during formalization
in Lean 4, together with explicit counterexample witnesses and repaired formal statements.

---

### 1. Multiplicative vs. Additive Verblunsky–Barbaresco Lag Recursion (Section 3.1, Eq. (21))

- **Location**: `elsarticle-template.tex`, Section 3.1 ("Calculation of the THPD matrix"), line 312,
  Eq. (21).
- **Printed statement**:
  $$r_i = -P_{i-1}\mu_i \boldsymbol{\alpha}_{i-1}^T \mathbf{J}_{i-1} \mathbf{R}_{i-1}^{-1} \boldsymbol{\alpha}_{i-1}, \quad 2 \leqslant i \leqslant MN - 1.$$
- **Note**: In the Levinson–Durbin / Verblunsky–Barbaresco parameterization of Toeplitz
  Hermitian positive definite (THPD) covariance matrices (Barbaresco, 2013; Arnaudon, Barbaresco,
  and Le, 2013), the higher-order autocorrelation lag update is **additive**,
  $$r_i = -P_{i-1}\mu_i + \boldsymbol{\alpha}_{i-1}^T \mathbf{J}_{i-1} \mathbf{R}_{i-1}^{-1} \boldsymbol{\alpha}_{i-1},$$
  rather than multiplicative (note also that in the complex Hermitian case,
  $\boldsymbol{\alpha}_{i-1}^T \mathbf{J}_{i-1} \mathbf{R}_{i-1}^{-1} \boldsymbol{\alpha}_{i-1}$
  coincides with the complex-bilinear Schur-complement boundary coupling when
  $\boldsymbol{\alpha}_{i-1} = [r_1, \dots, r_{i-1}]^T$ is the subdiagonal lag vector). Multiplying
  $-P_{i-1}\mu_i$ by the quadratic form instead of adding it violates positive definiteness even
  when $P_0 > 0$ and $|\mu_j| < 1$ for all $j$.
- **Lean counterexample**: In `Papers.arxiv_2501_03255.ToeplitzBurg`,
  `not_posDef_printedMultToeplitz_witness` (and `not_isTHPD_printedMultToeplitz_witness`) constructs
  the `4`-sample STAP snapshot `witnessSnapshot = ![1, -1/2, 1/2, -1/2]` and positive
  regularization parameter `witnessRegParam = 1 / (64 * Real.pi ^ 2) > 0`, verifies that
  `snapshotPower witnessSnapshot = 7 / 16 > 0` and that the regularized Burg reflection
  coefficients satisfy `‖witnessReflectionSeq 1‖ = 16 / 21 < 1` and
  `‖witnessReflectionSeq 2‖ = 566 / 2771 < 1`, yet proves that the `3 × 3` matrix
  `printedMultToeplitz 3` fails positive definiteness on `v = ![1, 2, 1]` (`star v ⬝ᵥ (T *ᵥ v) =
  -1990673 / 87984792 < 0`). `Papers.arxiv_2501_03255.Algorithm.not_posDef_printedMultToeplitz_four_witness`
  extends this refutation to the `4 × 4` (`M = 2, N = 2`) ambient STAP dimension.
- **Formal repair**: `Papers.arxiv_2501_03255.ToeplitzBurg.verblunskyLag` and
  `verblunskyToeplitz` implement the additive Verblunsky–Barbaresco recursion, and
  `isTHPD_verblunskyToeplitz` (together with `det_verblunskyToeplitz`) proves via $2 \times 2$
  Schur complements that for every $n \ge 1$, $P_0 > 0$, and $|\mu_j| < 1$ ($1 \le j \le n - 1$),
  the resulting matrix is unconditionally Toeplitz, Hermitian, and positive definite with
  determinant $\prod_{k=0}^{n-1} P_k$.

---

### 2. Singular-Value Volume Order in Orthonormal Grassmann VCF (Section 3.3, Eq. (37))

- **Location**: `elsarticle-template.tex`, Section 3.3 ("Estimation of CCM based on GVCF"),
  lines 445–447, Eq. (37).
- **Printed statement**:
  $$d_G(\hat{\mathbf{R}}_i, \hat{\mathbf{R}}_j) = \text{VCF}_G(\mathbf{U}_{i,s}, \mathbf{U}_{j,s}) = \text{vol}_s([\mathbf{U}_{1,s}, \mathbf{U}_{2,s}]).$$
- **Note**: Substituting $\text{vol}_s(\mathbf{U}_{q,s}) = 1$ (Eq. (36)) into Eq. (35),
  $$\text{VCF}_G(\mathbf{U}_{i,s}, \mathbf{U}_{j,s}) = \frac{\text{vol}_{2s}([\mathbf{U}_{i,s}, \mathbf{U}_{j,s}])}{\text{vol}_s(\mathbf{U}_{i,s})\,\text{vol}_s(\mathbf{U}_{j,s})},$$
  prints the numerator volume order as $\text{vol}_s$ instead of $\text{vol}_{2s}$ (and writes
  sample indices $1, 2$ in place of $i, j$). Because $[\mathbf{U}_{i,s}, \mathbf{U}_{j,s}] \in
  \mathbb{C}^{MN \times 2s}$ has $2s$ columns, taking only the product of its first $s$ singular
  values fails to equal $\text{VCF}_G(\mathbf{U}_{i,s}, \mathbf{U}_{j,s})$ and can exceed $1$.
- **Lean counterexample**: In `Papers.arxiv_2501_03255.GrassmannVCF`,
  `errata2_printedTruncatedVol_ne_vcf_witness` (linked to `IsTHPD` in
  `Papers.arxiv_2501_03255.Algorithm.isTHPD_errata2THPDMatrix`) exhibits the $4 \times 4$ THPD
  matrix `errata2THPDMatrix` $= 3 I_4 + \mathbf{1}_4 \mathbf{1}_4^{\mathrm{T}}$ ($M = N = 2$,
  $s = 1$) with normalized dominant eigenvector `errata2UnitBasis` $= \frac{1}{2}[1, 1, 1, 1]^T$:
  its true self-VCF is $\text{vol}_2([\mathbf{U}_{1,1}, \mathbf{U}_{1,1}]) = 0$, whereas
  `printedTruncatedVol 1 [U_{1,1}, U_{1,1}]` $= \sqrt{2} > 1$.
- **Formal repair**: `Papers.arxiv_2501_03255.GrassmannVCF.vcf_orthonormal_eq_matrixVol_hcatMatrices`
  and `Papers.arxiv_2501_03255.Algorithm.thpdGrassmannDist_eq_matrixVol` prove that for any two
  orthonormal $K \times s$ frames $\mathbf{U}_{i,s}, \mathbf{U}_{j,s}$,
  $$\mathrm{VCF}(\mathbf{U}_{i,s}, \mathbf{U}_{j,s}) = \mathrm{vol}_{2s}([\mathbf{U}_{i,s}, \mathbf{U}_{j,s}]).$$

---

### 3. Formalization Notes on Notation and Indexing

- **Temporal vs. spatial dimension symbols (Section 2.1, Eq. (3))**: Line 146 introduces an array
  of $M$ elements and $N$ pulses, whereas Eq. (3) (lines 164–165) writes $\bm{v}_d$ of length $M$
  and $\bm{v}_s$ of length $N$. `SignalModel` parameterizes `dopplerSteeringVec M fd` on `Fin M`
  and `spatialSteeringVec N fs` on `Fin N`, forming `spaceTimeSteeringVec M N fd fs` on
  `Fin (M * N)` via `finProdFinEquiv`.
- **Principal submatrix notation (Section 3.1, Eq. (24))**: Line 336 writes
  $\mathbf{R}_{i-1} = \mathbf{R}(2:i, 1:k-1)$ for the $(i - 1) \times (i - 1)$ principal Toeplitz
  submatrix; `ToeplitzBurg.verblunskyLag` uses the exact $(i - 1) \times (i - 1)$ Hermitian
  Toeplitz matrix `hermitianToeplitz (m + 1) P₀ rPrev`.
- **Sample count symbol in Brauer threshold (Section 3.2, Eq. (30))**: Line 372 writes $1/M$ in
  the arithmetic and geometric mean normalization over $k = 1, \dots, K$;
  `BrauerScreening.arithMeanCenters`, `geomMeanCenters`, and `brauerClusterThreshold` normalize by
  the exact sample count $K > 0$.

## Source & Attribution

- **Title**: *A novel STAP algorithm via volume cross-correlation function on the Grassmann manifold*
- **Author(s)**: Jia-Mian Li, Jian-Yi Chen, Bing-Zhao Li
- **Copyright**: Copyright © 2024 Jia-Mian Li, Jian-Yi Chen, Bing-Zhao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.03255 (`arXiv:2501.03255v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses:

- **STAP signal model & MVDR filter (`SignalModel.lean`)**: Doppler, spatial, and Kronecker
  space-time steering vectors (`Fin (M * N) → ℂ`), clutter patch superposition, binary hypothesis
  testing snapshots (`H_0`, `H_1`), sample covariance matrix (SCM) positive semidefiniteness and
  rank deficiency for `L < K`, and minimum-variance distortionless-response (MVDR / Capon) optimal
  weight vector with exact Pythagorean excess-power decomposition and strict unique global
  optimality.
- **THPD covariance matrices & regularized Burg recursion (`ToeplitzBurg.lean`)**: Toeplitz
  Hermitian positive definite (THPD) covariance matrices (`IsTHPD`), convex cone closure, failure
  of positive definiteness under negative real scaling, exchange-matrix persymmetry, the
  regularized Burg reflection-coefficient algorithm with completing-the-square variational
  optimality and unit-disk contraction bounds, and the Verblunsky–Barbaresco recursive covariance
  construction proved THPD with exact Szegő–Verblunsky determinant.
- **Brauer disk theorem & clutter-target screening (`BrauerScreening.lean`)**: general Brauer ovals
  of Cassini for square complex matrices, specialization to Toeplitz matrices yielding concentric
  closed disks around `r_0` of radius `D = max_{i ≠ j} √(a_i(R) a_j(R))`, row-sum reversal
  symmetry reducing distinct row sums to the first `⌈n / 2⌉` rows, strict containment inside
  Gershgorin discs on a `3 × 3` tridiagonal THPD matrix (`√2 < 2`), the Brauer cluster threshold
  `T_B` with AM–GM bound `ρ ≤ T_B`, and clutter-vs-target training-sample screening.
- **Volume cross-correlation function on the Grassmann manifold (`GrassmannVCF.lean`)**: union of
  subspaces and Grassmannian point-set equivalence, $d$-dimensional singular-value volume
  $\mathrm{vol}_d(S) = \prod_{i=1}^d \sigma_i(S)$ identified with `LinearMap.normDet`,
  $\sqrt{\mathrm{Re}\,\det(S^{\mathrm{H}} S)}$, and exterior blade norms, the volume
  cross-correlation function $\mathrm{VCF}(S_1, S_2)$ with exact principal-angle sine-product
  factorization, right $\mathrm{GL}$-invariance, $[0, 1]$ bounds, boundary characterizations,
  well-definedness and continuity of $\mathrm{VCF}_G$ on `TauCeti.finiteGrassmannian ℂ s K`, and
  global minimizer attainment for the weighted Grassmann VCF objective.
- **BGVCF-STAP covariance estimation & end-to-end algorithm (`Algorithm.lean`)**: Frobenius squared
  distance, trace formula, and strict unique global optimality of the weighted Euclidean Fréchet
  mean, antitone spectral decomposition and top-$s$ dominant eigenspace extraction into
  `TauCeti.finiteGrassmannian ℂ s K`, positive-definite Grassmann covariance completion preserving
  the top-$s$ eigenspace above an isotropic noise floor, end-to-end BGVCF-STAP MVDR filtering,
  `4 × 4` formalization notes bridges, and a joint `M = 2, N = 2` intended-domain non-vacuity theorem
  exercising all stages of Algorithm 1.

Numerical radar simulations and Mountain-Top measured dataset plots reported in Section 4
(Figures 3–10) lie outside formal theorem scope.

## Module Map

- [`Papers/arxiv_2501_03255.lean`](Papers/arxiv_2501_03255/): root module re-exporting all five
  formalization files.
- [`Papers/arxiv_2501_03255/SignalModel.lean`](Papers/arxiv_2501_03255/SignalModel.lean): Section 2.1 ULA STAP signal
  model, sample covariance matrix, and MVDR optimal space-time filter (Eqs. (1)–(8)).
- [`Papers/arxiv_2501_03255/ToeplitzBurg.lean`](Papers/arxiv_2501_03255/ToeplitzBurg.lean): Section 2.2 & Section 3.1
  THPD covariance structure, regularized Burg reflection-coefficient algorithm, and
  Verblunsky–Barbaresco recursion (Eqs. (9)–(15), (20)–(24)).
- [`Papers/arxiv_2501_03255/BrauerScreening.lean`](Papers/arxiv_2501_03255/BrauerScreening.lean): Section 3.2 Brauer disk
  theorem, row-sum reversal symmetry, Gershgorin comparison, and Brauer cluster boundary screening
  (Theorem 1, Eqs. (25)–(30), Algorithm 1 Steps 2–3).
- [`Papers/arxiv_2501_03255/GrassmannVCF.lean`](Papers/arxiv_2501_03255/GrassmannVCF.lean): Section 2.3 & Section 3.3
  subspace unions, singular-value volume, VCF principal-angle identities, and weighted Grassmann
  VCF minimization (Eqs. (16)–(19), (35)–(38)).
- [`Papers/arxiv_2501_03255/Algorithm.lean`](Papers/arxiv_2501_03255/Algorithm.lean): Section 3.3 & Algorithm 1 Euclidean
  Fréchet mean, top-$s$ spectral Grassmannian embedding, positive-definite covariance completion,
  MVDR filter assembly, and `M = 2, N = 2` joint non-vacuity witness (Eqs. (31)–(38), Algorithm 1).
- `## Formalization Notes`: formal analysis, Lean counterexamples, and
  amended statements for two printed discrepancies in `arXiv:2501.03255v1`.
