# Recovering Sparse DFT from Missing Signals via Interior Point Method on GPU

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Wei Kuang, Alexis Montoison, Vishwas Rao,
François Pacaud, and Mihai Anitescu, *"Recovering sparse DFT from missing signals via interior
point method on GPU"* (`arXiv:2502.04217v1`, submitted 2025-02-06).

## Formalization Notes

The notes below record four statement discrepancies observed while formalizing Wei Kuang, Alexis
Montoison, Vishwas Rao, François Pacaud, and Mihai Anitescu, *"Recovering sparse DFT from missing
signals via interior point method on GPU"*, `arXiv:2502.04217v1` (submitted 2025-02-06). Each item
cites its location in `main.tex`, summarizes the discrepancy, gives
a compiling Lean 4 counterexample on sparse-DFT carriers satisfying the paper's standing
assumptions, and points to the amended statement proved in `Papers.arxiv_2502_04217`.

---

### 1. Adjoint Factor Order in Matrix-Free Evaluation of $\boldsymbol{\xi} = M_\perp^\top \boldsymbol{b}$

- **Compiled source location (`arXiv:2502.04217v1`)**: Section 3.1, Eq. (3.10) (`main.tex`, lines
  426–429).
- **Note**: Because the real orthogonal synthesis matrix is defined in Section 3 (line 373)
  as $A = C^H B^H$ — where $C = \mathrm{DFT}$ (`dftMatrix`) and $B : \mathcal{F} \to \mathbb{R}^n$
  (`dftToRealMatrix` / `freqToReal`) — taking the transpose/Hermitian transpose reverses the order
  of factors:
  $$A^\top = A^H = (C^H B^H)^H = B C.$$
  Eq. (3.10) instead writes $\boldsymbol{\xi} = A^\top \widehat{\boldsymbol{b}} = \mathrm{DFT}(B^H
  \widehat{\boldsymbol{b}})$, applying the inverse coordinate map $B^H: \mathbb{R}^n \to
  \mathcal{F}$ before $\mathrm{DFT}$ rather than applying the forward real-to-complex $\mathrm{DFT}$
  followed by $B$. (Note also that $B^H \widehat{\boldsymbol{b}} \in \mathcal{F}$ has complex
  entries, so $\mathrm{DFT}(B^H \widehat{\boldsymbol{b}}) \in \mathbb{C}^n$, whereas
  $\boldsymbol{\xi} = M_\perp^\top \boldsymbol{b}$ lies in $\mathbb{R}^n$.)
- **Lean counterexample**: `Papers.arxiv_2502_04217.errata_eq310_adjoint_counterexample`
  (`FourierFormulation.lean`) exhibits $n = 4$ (even), missing set $\mathcal{M} = \{0, 2, 3\}$,
  observed signal $\boldsymbol{b}$ with zero-padded extension $\widehat{\boldsymbol{b}} =
  [0, 1, 0, 0]^\top$, for which $((A^\top \widehat{\boldsymbol{b}})_2: \mathbb{C}) = 0 \neq
  1 / 2 = \mathrm{DFT}(B^H \widehat{\boldsymbol{b}})_2$.
- **Formalized statement**: `Papers.arxiv_2502_04217.realIdftMatrix_transpose_mulVec_eq` and
  `Papers.arxiv_2502_04217.observedSubmatrix_transpose_mulVec_eq` (`FourierFormulation.lean`)
  prove $A^\top \widehat{\boldsymbol{b}} = B(\mathrm{DFT}(\widehat{\boldsymbol{b}}))$ and
  $M_\perp^\top \boldsymbol{b} = B(\mathrm{DFT}(\widehat{\boldsymbol{b}}))$ for all even $n > 0$.

---

### 2. Full Column Rank vs. Full Row Rank of the Active Submatrix $N_{\mathcal{A}}$

- **Compiled source location (`arXiv:2502.04217v1`)**: Section 3.2, Proposition 3.4
  (`\label{prop:wellposedness}`, `main.tex`, lines 552–556, 596, 614) and Section 3.5, Proposition
  3.6 (`\label{prop:wrightspeed}`, line 812), Corollary 3.7 (`\label{prop:convergencespeed}`, line
  837), Proposition 3.11 (`\label{prop:limitprecond}`, line 966), and Proposition 3.12
  (`\label{prop:boundskappa}`, line 1034).
- **Note**: For an active variable subset $\mathcal{A} \subseteq [n]$ of cardinality $\ell =
  |\mathcal{A}|$ and $m = n - |\mathcal{M}|$ observed signal entries, the active submatrix
  $N_{\mathcal{A}} = (M_\perp)_{:, \mathcal{A}}$ has dimension $m \times \ell$. Proposition 3.4's
  proof (Eq. (3.22), lines 595–601) deduces $\boldsymbol{w}_1^\top M_\perp^\top
  M_\perp \boldsymbol{w}_1 = \boldsymbol{w}_{1,\mathcal{A}}^\top N_{\mathcal{A}}^\top N_{\mathcal{A}}
  \boldsymbol{w}_{1,\mathcal{A}} > 0$ for nonzero $\boldsymbol{w}_{1,\mathcal{A}}$, which holds if
  and only if $N_{\mathcal{A}}^\top N_{\mathcal{A}} \succ 0$, i.e., $N_{\mathcal{A}}$ has **full
  column rank** ($\ker N_{\mathcal{A}} = \{0\}$). The theorem statements instead write "full row
  rank". Whenever $\ell > m$ (more active frequencies than observed samples), $N_{\mathcal{A}}$ can
  have full row rank ($\mathrm{rank}(N_{\mathcal{A}}) = m$) while possessing a nontrivial nullspace
  along which the reduced Hessian vanishes on the critical cone.
- **Lean counterexamples**:
  - `Papers.arxiv_2502_04217.errata_prop34_observedSubmatrix_four_fullRowRank`
    (`CentralPathSpeed.lean`) constructs a strictly complementary KKT solution on the 4-point
    missing-signal DFT submatrix `observedSubmatrix 4 (by decide) {1, 3}` ($m = 2$ observed rows,
    $\lambda = 1 > 0$) with active set $\mathcal{A} = \{0, 1, 2\}$ ($\ell = 3$) such that
    `activeSubmatrix Mperp (activeVarSet βStar)` has surjective linear map ($2 \times 3$ full row
    rank) yet `¬ HoldsSOSC` holds.
  - `Papers.arxiv_2502_04217.fullRowRank_not_holdsSOSC_counterexample` (`KKTWellPosedness.lean`)
    gives a minimal $1 \times 2$ counterexample with non-unique global minimizers.
- **Amended statements**: `Papers.arxiv_2502_04217.slackQP_holdsSOSC_of_scs_fullColRank`
  (`KKTWellPosedness.lean`), `Papers.arxiv_2502_04217.centralPath_iterate_scaling_bounds`
  (`CentralPathSpeed.lean`), `Papers.arxiv_2502_04217.centralPath_sigma_lambda_scaling_bounds`
  and `Papers.arxiv_2502_04217.tendsto_precondKKTMatrix` (`PreconditionedLimit.lean`), and
  `Papers.arxiv_2502_04217.tendsto_spectralCondNumber_precondKKT` (`SpectralConditioning.lean`)
  prove Proposition 3.4, Proposition 3.6, Corollary 3.7, Proposition 3.11, and Proposition 3.12
  under `Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin` (full column
  rank of $N_{\mathcal{A}}$).

---

### 3. Primal Equality Residual Signs in Centrality Definition 3.5 and Newton RHS $\boldsymbol{r}_6$

- **Compiled source location (`arXiv:2502.04217v1`)**: Section 3.3, Definition 3.5, Eq. (3.26)
  (`\label{eq:centralpath}`, `main.tex`, lines 658–659) and Section 3.4 (`main.tex`, line 706,
  below Eq. (3.28)); see also the superscript notation in Eq. (3.37) (`\label{eq:convsnu}`, lines
  817–819).
- **Note**: In the slack QP (Eq. (3.12)), KKT system (Eq. (3.14)), and barrier homotopy KKT
  system (Eq. (3.23)), the primal equality constraints are $\boldsymbol{z} + \boldsymbol{\beta} -
  \boldsymbol{s}_1 = \boldsymbol{0}$ and $\boldsymbol{z} - \boldsymbol{\beta} - \boldsymbol{s}_2 =
  \boldsymbol{0}$.
  1. In Definition 3.5, Eq. (3.26) (lines 658–659) writes the primal feasibility residuals with
     swapped signs on $\boldsymbol{\beta}$: $\|\boldsymbol{z} - \boldsymbol{\beta} -
     \boldsymbol{s}_1\| \le C\mu$ and $\|\boldsymbol{z} + \boldsymbol{\beta} - \boldsymbol{s}_2\|
     \le C\mu$. Under those literal swapped signs, exact barrier KKT solutions of Eq. (3.23) with
     $\boldsymbol{\beta} \neq \boldsymbol{0}$ fail to lie in the centrality neighborhood as
     $\mu \to 0^+$, and the roles of $\boldsymbol{s}_1$ and $\boldsymbol{s}_2$ on $\mathcal{I}_+$
     and $\mathcal{I}_-$ invert relative to Proposition 3.6 (where Eq. (3.37) also prints $\star$
     superscripts on the $\mu$-dependent iterate components).
  2. In Section 3.4 (line 706), the sixth right-hand-side vector of the augmented Newton system
     (Eq. (3.27), sixth block row $\Delta\boldsymbol{\beta} - \Delta\boldsymbol{z} -
     \Delta\boldsymbol{s}_2 = \boldsymbol{r}_6$) is written $\boldsymbol{r}_6 = \boldsymbol{z} +
     \boldsymbol{\beta} - \boldsymbol{s}_2$ instead of $\boldsymbol{r}_6 = \boldsymbol{z} -
     \boldsymbol{\beta} - \boldsymbol{s}_2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2502_04217.errata_def35_swapped_signs_counterexample`
    (`CentralPathSpeed.lean`) shows on `realIdftMatrix 2 (by decide)` ($\lambda = 1 > 0$) that
    iterates satisfying the literal swapped-sign predicate `SatisfiesLiteralPaperCentrality` can
    have $s_{1,0} = \mu$ on $0 \in \mathcal{I}_+$ (violating $\Theta(1)$ scaling) while excluding
    exact barrier KKT solutions (`IsBarrierKKTSolution`) for all $\mu \in (0, 1/2)$.
  - `Papers.arxiv_2502_04217.errata_sec34_kktNewtonRHS_r6_counterexample`
    (`PreconditionedLimit.lean`) exhibits a strictly complementary KKT solution with
    full-column-rank $N_{\mathcal{A}}$ on `observedSubmatrix 4 (by decide) {3}` (nonempty missing
    set $\mathcal{M} = \{3\}$, $\lambda = 1 / 2 > 0$, $\boldsymbol{\beta}^\star = [0, 0, 1, 0]^\top$)
    at which $\boldsymbol{z}^\star - \boldsymbol{\beta}^\star - \boldsymbol{s}_2^\star =
    \boldsymbol{0}$ while $\boldsymbol{z}^\star + \boldsymbol{\beta}^\star - \boldsymbol{s}_2^\star
    \neq \boldsymbol{0}$.
- **Amended statements**: `Papers.arxiv_2502_04217.SatisfiesCentrality` and
  `Papers.arxiv_2502_04217.satisfiesCentrality_of_isBarrierKKTSolution` (`BarrierHomotopy.lean`)
  use $\|\boldsymbol{z} + \boldsymbol{\beta} - \boldsymbol{s}_1\| \le C\mu$ and
  $\|\boldsymbol{z} - \boldsymbol{\beta} - \boldsymbol{s}_2\| \le C\mu$, under which
  `centralPath_iterate_scaling_bounds` proves the $\Theta(1)$ / $\Theta(\mu)$ bounds of Eq. (3.37)
  on the central-path iterates; `Papers.arxiv_2502_04217.kktNewtonRHS` (`KKTPreconditioner.lean`)
  uses $\boldsymbol{r}_6 = \boldsymbol{z} - \boldsymbol{\beta} - \boldsymbol{s}_2$.

---

### 4. Algebraic Multiplicity of Eigenvalue $1$ in the Limiting Preconditioned KKT Matrix

- **Compiled source location (`arXiv:2502.04217v1`)**: Section 3.5 (`main.tex`, lines 1006–1008,
  following Proposition 3.11).
- **Note**: Lines 1006–1008 state that in the $\mu \to 0$ limit of $P^{-1} K$, eigenvalue $1$
  has multiplicity $2n - \ell$, where $\ell = |\mathcal{I}_+| + |\mathcal{I}_-| = |\mathcal{A}|$.
  Because the limiting $2n \times 2n$ operator is lower block-triangular with $(2, 2)$ block $I_n$
  and $(1, 1)$ block acting as the $\ell \times \ell$ active Gram matrix $Q^\star =
  N_{\mathcal{A}}^\top N_{\mathcal{A}}$ on $\mathcal{A}$ and the identity on $\mathcal{I}_0$, its
  characteristic polynomial factors as $\chi_{Q^\star}(X) (X - 1)^{2n - \ell}$. Consequently, the
  algebraic multiplicity of eigenvalue $1$ is $\mathrm{mult}_1(\chi_{Q^\star}) + (2n - \ell)$, which
  always satisfies $\ge 2n - \ell$ and equals $2n - \ell$ if and only if $1 \notin
  \mathrm{spec}(Q^\star)$. Whenever an active column of $M_\perp$ is supported away from the
  missing-signal indices $\mathcal{M}$ (for example, any real Fourier basis vector vanishing on
  $\mathcal{M}$), $Q^\star$ itself has eigenvalue $1$ and contributes additional multiplicity.
- **Lean counterexample**:
  `Papers.arxiv_2502_04217.errata_sec35_rootMultiplicity_one_counterexample`
  (`PreconditionedLimit.lean`) constructs on `observedSubmatrix 4 (by decide) {3}` (nonempty
  missing set $\mathcal{M} = \{3\}$, $\lambda = 1 / 2 > 0$) a strictly complementary KKT solution
  $\boldsymbol{\beta}^\star = [0, 0, 1, 0]^\top$ with full-column-rank $N_{\mathcal{A}}$ and
  $\ell = |\mathcal{A}| = 1$ for which $Q^\star = [1]$, so the algebraic multiplicity of $1$ in
  `limitPrecondMatrix Mperp βStar` is $8$ rather than $2n - \ell = 7$.
- **Amended statements**: `Papers.arxiv_2502_04217.charpoly_limitPrecondMatrix`,
  `Papers.arxiv_2502_04217.rootMultiplicity_one_limitPrecondMatrix`,
  `Papers.arxiv_2502_04217.two_mul_sub_card_le_rootMultiplicity_one_limitPrecondMatrix`, and
  `Papers.arxiv_2502_04217.rootMultiplicity_one_limitPrecondMatrix_eq_iff`
  (`PreconditionedLimit.lean`) prove the exact multiplicity identity
  $\mathrm{mult}_1(\chi_L) = \mathrm{mult}_1(\chi_{Q^\star}) + (2n - \ell)$, the unconditional lower
  bound $\ge 2n - \ell$, and the exactness criterion $1 \notin \mathrm{spec}(Q^\star)$.

## Source & Attribution

- **Title**: *Recovering sparse DFT from missing signals via interior point method on GPU*
- **Author(s)**: Wei Kuang, Alexis Montoison, Vishwas Rao, François Pacaud, Mihai Anitescu
- **Copyright**: Copyright © 2025 Wei Kuang, Alexis Montoison, Vishwas Rao, François Pacaud, Mihai Anitescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04217 (`arXiv:2502.04217v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, corollary, and analytical remark in Sections 2, 3
(Sections 3.1–3.5), and 4.1 of `arXiv:2502.04217v1` is formalized inside
`namespace Papers.arxiv_2502_04217` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Formalized sections**:
  - **Section 2 & Section 3.0–3.1** (Eqs. (3.1)–(3.10)): unitary 1D discrete Fourier transform and
    inverse transform, even/odd conjugate-symmetric frequency subspaces $\mathcal{F}$, unitary
    coordinate map $B$ and real orthogonal synthesis matrix $A = C^H B^H \in \mathrm{O}(n,
    \mathbb{R})$, missing-signal row submatrices $M$ and $M_\perp$, equivalence between the
    complex $\mathcal{F}$-constrained least-squares problem and the real unconstrained
    least-squares objective, mode-by-mode sparsity correspondence under $B$, the resulting real
    $\ell_1$-regularized LASSO objective, and matrix-free evaluations of $M_\perp
    \boldsymbol{\beta}$ and $M_\perp^\top \boldsymbol{b}$.
  - **Section 3.2** (Eqs. (3.6), (3.11)–(3.22), Assumptions 3.1–3.3, Proposition 3.4): coercive
    minimizer existence for $\lambda > 0$, elastic and standard-form slack quadratic program (QP)
    equivalences, convex KKT characterization and multiplier existence/uniqueness, active sets and
    sign partition $(\mathcal{I}_+, \mathcal{I}_-, \mathcal{I}_0)$, unconditional LICQ via
    invertibility of the $4n \times 4n$ affine constraint Jacobian, and SOSC plus primal uniqueness
    under strict complementarity and full column rank of $N_{\mathcal{A}}$.
  - **Section 3.3** (Eqs. (3.23)–(3.26), Definition 3.5): primal-dual barrier homotopy KKT system,
    duality measure $\mu = (\boldsymbol{s}_1^\top \boldsymbol{\nu}_1 + \boldsymbol{s}_2^\top
    \boldsymbol{\nu}_2)/(2n)$, recovery of KKT optimality as $\mu \to 0$, and the large
    neighborhood of the central path.
  - **Section 3.4** (Eqs. (3.27)–(3.33)): exact two-stage block Gaussian elimination reducing the
    $6 \times 6$ symmetric indefinite augmented Newton KKT system through the $4 \times 4$
    intermediate system to the $2 \times 2$ symmetric positive definite condensed KKT system $K$,
    with unique solvability of the full $6 \times 6$ Newton step for all interior iterates.
  - **Section 3.5** (Eqs. (3.34)–(3.50), Proposition 3.6, Corollary 3.7, Propositions 3.8–3.12,
    Remarks 1 & 2): uniform $\Theta(1)$ / $\Theta(\mu)$ / $\Theta(1/\mu)$ scaling speeds along
    central-path iterates, positive definiteness and closed-form inverse $P^{-1}$ of the block
    preconditioner $P$, lower block-triangular structure of $P^{-1} K$, $O(\mu)$ convergence of
    $P^{-1} K$ to its blockwise limit, characteristic polynomial factorization $\chi_{Q^\star}(X)
    (X - 1)^{2n - \ell}$ and spectrum $\{1\} \cup \mathrm{spec}(Q^\star)$, asymptotic limit and
    neighborhood bound on the spectral condition number $\kappa(P^{-1} K)$, Chebyshev
    preconditioned Conjugate Gradient error rate via symmetric split preconditioning
    $P^{-1/2} K P^{-1/2}$, Restricted Isometry Property (RIP) eigenvalue comparison against the
    unreduced Fountoulakis–Gondzio bound, and a 4-point missing-observation sparse-DFT non-vacuity
    witness inhabiting all hypotheses simultaneously.
  - **Section 4.1** (Eq. (4.1)): 3D separable harmonic benchmark signal and exact 2-sparsity of
    each 1D factor in the real orthogonal IDFT basis.
- **Empirical / numerical sections outside formal theorem scope**:
  - **Section 4.2** (*Recovering the 3D-$\Delta$PDF in crystals*): qualitative crystallography
    background and visual comparison slice (`Figure 1`) on experimental Molybdenum Vanadium Dioxide
    diffraction data, containing no mathematical theorems.
  - **Section 5** (*Implementation and numerical experiments*): software architecture of
    `CompressedSensingIPM.jl` / `MadNLP.jl` / `Krylov.jl` / `CUFFT` and empirical CPU vs. GPU wall
    times and iteration tables, containing no mathematical theorems.
- **Routine standing conventions**: Standard non-degeneracy hypotheses tacit in the text — such as
  strictly positive regularization $\lambda > 0$ for coercive LASSO existence and strict
  complementarity sign separation, positive signal dimension `[NeZero n]`, and nonemptiness of the
  active support $\mathcal{A} \neq \emptyset$ when forming $\lambda_1 = \lambda_{\min}(Q^\star)$ and
  $\lambda_\ell = \lambda_{\max}(Q^\star)$ in Eq. (3.46) (alongside the companion empty-support
  limit $\lim_{\mu \to 0} \kappa_\mu = 1$) — are stated explicitly on the corresponding Lean
  theorems. Four statement discrepancies in `arXiv:2502.04217v1` are documented with compiling
  counterexamples in `## Formalization Notes`.

## Module Overview & Source Mapping

| Module | Source Coverage (`arXiv:2502.04217v1`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_04217.lean` | Paper umbrella re-export | Re-exports all seven modules below |
| `Papers/arxiv_2502_04217/FourierFormulation.lean` | §2, §3.0–3.1 Eqs. (3.1)–(3.10), §4.1 Eq. (4.1) | `dftMatrix`, `dftVec`, `idftVec`, `IsConjSymmEven`, `conjSymmEquivReal`, `realIdftMatrix`, `realIdftMatrix_mem_orthogonalGroup`, `missingSubmatrix`, `observedSubmatrix`, `complexLeastSquares_image_eq_realLeastSquares_image`, `observedSubmatrix_mulVec_eq_re_idftVec`, `observedSubmatrix_transpose_mulVec_eq`, `synthSignal3D`, `synthHarmonicFactor_realIdft_two_sparse` |
| `Papers/arxiv_2502_04217/KKTWellPosedness.lean` | §3 Eq. (3.6), §3.2 Eqs. (3.11)–(3.22), Assumptions 3.1–3.3, Prop. 3.4, §3.5 Eqs. (3.34)–(3.36) | `lassoObj`, `exists_isMinOn_lassoObj`, `elasticObj`, `lassoObj_isMin_iff_slack_isMin`, `slackLagrangian`, `IsKKTSolution`, `isGlobalMin_of_isKKTSolution`, `existsUnique_multipliers_of_isGlobalMin`, `HoldsLICQ`, `slackQP_holdsLICQ`, `HoldsSOSC`, `HoldsSCS`, `scs_multiplier_characterization`, `slackQP_holdsSOSC_of_scs_fullColRank` |
| `Papers/arxiv_2502_04217/BarrierHomotopy.lean` | §3.3 Eqs. (3.23)–(3.26), Def. 3.5 | `IsBarrierKKTSolution`, `dualityMeasure`, `isKKTSolution_of_tendsto_isBarrierKKTSolution`, `SatisfiesCentrality`, `satisfiesCentrality_of_isBarrierKKTSolution` |
| `Papers/arxiv_2502_04217/CentralPathSpeed.lean` | §3.5 Prop. 3.6, Eq. (3.37) | `centralPath_iterate_scaling_bounds`, `centralPath_ratio_scaling_bounds`, `errata_prop34_observedSubmatrix_four_fullRowRank`, `errata_def35_swapped_signs_counterexample` |
| `Papers/arxiv_2502_04217/KKTPreconditioner.lean` | §3.4 Eqs. (3.27)–(3.33), §3.5 Eqs. (3.38)–(3.42), Props. 3.8–3.10 | `sigmaDiag`, `lambdaOneDiag`, `lambdaTwoDiag`, `augmentedKKTMatrix`, `intermediateKKTMatrix`, `condensedKKTMatrix`, `isAugmentedKKTStep_iff_condensedKKT`, `posDef_condensedKKTMatrix`, `existsUnique_augmentedKKTStep`, `kktPreconditioner`, `precondSchurB_posDef_and_precondDiagD_eq`, `kktPreconditioner_inv_eq`, `precondKKT_eq_fromBlocks` |
| `Papers/arxiv_2502_04217/PreconditionedLimit.lean` | §3.5 Cor. 3.7, Prop. 3.11, Eqs. (3.43a/b)–(3.45) | `centralPath_sigma_lambda_scaling_bounds`, `tendsto_lambdaOne_mul_precondDiagD_inv`, `tendsto_lambdaTwo_mul_precondDiagD_inv`, `limitPrecondMatrix`, `tendsto_precondKKTMatrix`, `activeGramMatrix`, `charpoly_limitPrecondMatrix`, `rootMultiplicity_one_limitPrecondMatrix`, `spectrum_limitPrecondMatrix_eq` |
| `Papers/arxiv_2502_04217/SpectralConditioning.lean` | §3.5 Prop. 3.12 Eq. (3.46), Remarks 1 & 2 Eqs. (3.47)–(3.50) | `spectralCondNumber`, `symmPrecondKKT`, `tendsto_spectralCondNumber_precondKKT_of_nonempty`, `exists_spectralCondNumber_precondKKT_bound`, `precondCG_error_bound_precondKKT`, `limitCond_le_of_rip_activeGram`, `fountoulakisBound`, `tendsto_fountoulakis_bound`, `sparseDFT_intended_domain_nonvacuity` |
