# Jacobi-accelerated FFT-based solver for smooth high-contrast data (`arXiv:2508.02613`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, algorithms, spectral estimates, and
analytical proofs in Martin Ladecký, Ivana Pultarová, François Bignonnet, Indre Jödicke, Jan Zeman,
and Lars Pastewka, *Jacobi-accelerated FFT-based solver for smooth high-contrast data*
(`arXiv:2508.02613`, compiled source `Ladecky_et_al_arxiv.tex`).

## Formalization Notes

Formalization notes documenting typographical and mathematical discrepancies identified in the
compiled LaTeX source `Ladecky_et_al_arxiv.tex` (`arXiv:2508.02613`)
while preserving every repaired downstream theorem under standard Lean axioms. All quantitative
counterexamples below are formally proved in
[`ErrataFormulationAndAlgs.lean`](Papers/arxiv_2508_02613/ErrataFormulationAndAlgs.lean) and
[`ErrataSpectralCounterexamples.lean`](Papers/arxiv_2508_02613/ErrataSpectralCounterexamples.lean).

### Summary of Statement Discrepancies

1. **1D midpoint diagonal quadrature formula (`Ladecky_et_al_arxiv.tex:1441-1452`)**
   - *Source expression*: Evaluates both element contributions to `K_{i, i}` using the left
     element midpoint `x_{i-1}^q` and cross-product
     `\partial \phi_i(x_{i-1}^q)/\partial x \cdot \partial \phi_{i-1}(x_{i-1}^q)`.
   - *Counterexample & repair*: Literally evaluated, this expression equals `-2 c(x_{i-1}^q) < 0`
     rather than `c(x_{i-1}^q) + c(x_i^q) > 0`
     (`Papers.arxiv_2508_02613.literalOneDMidpointDiag_ne_oneDMidpointStiffness`). The
     formalized stiffness matrix `oneDMidpointStiffness` uses the true integral over both adjacent
     elements `(x_{i-1}^n, x_i^n)` and `(x_i^n, x_{i+1}^n)`.
   - *Adjacent notation note*: Lines `1411`, `1454-1457`, and `1463` print `a(x_{i-1}^q)` /
     `a(x_i^q)` instead of `c(x_{i-1}^q)` / `c(x_i^q)`.

2. **Repeated quadrature index in `(K_J)_{i-1, i}` (`Ladecky_et_al_arxiv.tex:1501-1502`)**
   - *Source expression*: Prints the denominator factor `(c(x_{i-1}^q) + c(x_{i-1}^q))` in place
     of `(c(x_{i-1}^q) + c(x_i^q))`.
   - *Counterexample & repair*: Whenever `c(x_{i-1}^q) ≠ c(x_i^q)`, this literal expression
     differs from `oneDKJ c N (i - 1) i`
     (`Papers.arxiv_2508_02613.literalOneDKJOffDiag_ne_oneDKJ`, concrete linear witness
     `literalOneDKJOffDiag_witness`). Line `1494` also writes `(\mathbf{J}^{1/2})_{i-1,i-1}` and
     `(\mathbf{J}^{1/2})_{i,i}` with matching index order in `oneDKJOffDiag`.

3. **Taylor expansion sign reversal for `T_{i-1, i}` (`Ladecky_et_al_arxiv.tex:1511-1513` vs. the Appendix A `T_{i-1, i}` bound, `L1535-1543`)**
   - *Source expression*: The final equality at lines `1511-1513` writes `-1 + (h^2/8)(...)`,
     whose `h^2` coefficient (`paperLiteralT`) is the negative of the true Taylor expansion of
     `-1 / sqrt(1 - h^2(...) + O(h^3))`.
   - *Counterexample & repair*: `paperLiteralT = -repairedT`
     (`paperLiteralT_eq_neg_repairedT`), causing `Ω(h^2)` error rather than `O(h^3)` on both
     linear coefficients (`paperLiteralT_fails_cubic_error_linear`) and `1`-periodic smooth
     coefficients (`paperLiteralT_fails_cubic_error_periodic`). The corrected expression `repairedT`
     satisfies the Appendix A upper bound on `|T_{i-1, i}|` (`abs_repairedT_le`) and gives the
     `O(h^3)` estimate (`exists_repaired_taylor_expansion_oneDKJOffDiag`). Note also `L1547`
     prints "minimum of `a`" in place of `c`.

4. **Algorithm 1 (`Ladecky_et_al_arxiv.tex:539-550`) & Section 3.2 Jacobi assembly (`Ladecky_et_al_arxiv.tex:591, 594`)**
   - *Algorithm 1*: Step 2 initializes `\widehat{\mathbf{K}}_{\mathrm{ref}} := \mathbf{0}`
     (`L539`), loops over `(\alpha, \beta) \in \{0, \ldots, d\}^d` (`L540`, `(d+1)^d > d^2`
     iterations), and applies the FFT to `\widehat{\mathbf{K}}_{\mathrm{ref}}` instead of
     `\mathbf{K}_{\mathrm{ref}}` (`L541`), leaving `\widehat{\mathbf{K}}_{\mathrm{ref}} = 0` and
     singular for all `d ≥ 1` (`alg1_buggy_step2_singular_and_loop_mismatch`); line `548` also
     hardcodes `1, 1, 1` for arbitrary `d`. `GreenPreconditioner.lean` formalizes the repaired
     FFT over `\mathbf{K}_{\mathrm{ref}}` indexed by `Fin d × Fin d` (`alg1GreenApply`).
   - *Section 3.2 Matrix-free assembly (`L591, L594`) & Algorithm 2 (`L604-624`)*:
     Line `594` states that each strided impulse comb extracts `N_N / (d 2^d)` diagonal entries,
     whereas each comb extracts `N_N / 2^d` entries (`d 2^d` products extract all `d N_N` diagonal
     entries; `L591` likewise writes `N_N` instead of `d N_N` matvecs for naive entrywise
     extraction, while Algorithm 2 at `L604-624` itself loops over `d`
     components and `2^d` offsets). Proved via `alg2_comb_support_card_and_mismatch` and repaired
     in `alg2_extract_diag` / `alg2_num_matvecs`.

5. **Transpose placement in topology-optimization linear system (`Ladecky_et_al_arxiv.tex:987, 993`)**
   - *Source expression*: Lines `987` and `993` place the transpose on `\mathbf{W}` instead of
     `\mathbf{B}`, printing `\mathbf{B} \mathbf{W}^{\mathrm{T}} \mathbf{C} \mathbf{B}` and
     `-\mathbf{B} \mathbf{W}^{\mathrm{T}} \mathbf{C} \mathbf{E}_\gamma`.
   - *Counterexample & repair*: For `d = 2, 3`, `mandelDim d * N_Q ≠ d * N_N`, making the product
     dimensionally ill-typed; even when square (`d = 1, N_Q = N_N = 2`), `\mathbf{B} \mathbf{W}^{\mathrm{T}} \mathbf{C} \mathbf{B}`
     fails symmetry (`topOpt_transpose_dim_mismatch_and_nonsymm`). The corrected form
     `\mathbf{B}^{\mathrm{T}} \mathbf{W} \mathbf{C} \mathbf{B}` (`stiffnessMat`) is symmetric and
     positive semidefinite (`isSymm_stiffnessMat`, `posSemidef_stiffnessMat`).

6. **Periodicity omission in Appendix A, Lemma 1's Fourier-subspace proof (`Ladecky_et_al_arxiv.tex:1475-1487, 1550-1577`)**
   - *Source discrepancy*: Line `1377` assumes `c \in C^2([0, 1])` without `1`-periodicity
     `c(0) = c(1)`, while lines `1558-1577` take `V_\alpha` to be the span of non-low-frequency
     eigenvectors of periodic `K_0`. Without `c(0) = c(1)`, the boundary element coupling `x_0^q`
     and `x_{N-1}^q` produces an `O(1)` jump in `K_J - K_0` along periodic Fourier modes, making
     the Rayleigh quotient error on `V_\alpha` unbounded (`Ω(N^{1/3})`) as `N → ∞` for
     `c(x) = 1 + 3x` (`lemma1_fourierSubspace_fails_without_periodicity`).
   - *Repairs formalized*: Both valid formulations are proved in `OneDSpectralLemma.lean` and
     `OneDEigenClustering.lean`:
     1. *General `c \in C^2([0, 1])` (non-periodic)*: the existential subspace claim of Lemma 1
        holds unconditionally using the Dirichlet sine subspace `dirichletSpectralSubspace`
        (`lemma1_dirichlet`, `eigenvalues_precond_clustered_dirichlet`), which avoids the boundary
        jump by vanishing at node `0`.
     2. *`1`-periodic `c \in C^2(ℝ)`*: the periodic Fourier subspace proof via
        `fourierSpectralSubspace` holds verbatim (`lemma1_periodic_fourier`,
        `eigenvalues_precond_clustered_periodic`).
   - *Adjacent notation note*: Lines `1480` and `1560` write `V_n` instead of `V_\alpha`.

7. **Coefficient sensitivity and two-tail cutoff in Appendix A, Remark 1 (`Ladecky_et_al_arxiv.tex:1591-1592`)**
   - *Source statement*: Sets `N_N = 1000`, `\alpha = 1/3`, suggests that excluding the
     `N_N^{1/3} = 10` largest eigenvalues of the Green–Jacobi preconditioned matrix yields cluster
     radius `h^{2/3} \approx 1/100` around `1` and condition number `\approx 101/99`, while
     explicitly adding the caveat: *"However, minimum of `c` and magnitudes of `c'` and `c''`
     influence the condition number as well."*
   - *Clarification & quantitative witness*: First, the `- 1` in Lemma 1's dimension formula
     `\dim V_\alpha = 1000 - 2\lfloor 1000^{1/3} / 2 \rfloor - 1 = 989` removes the
     `1`-dimensional constant kernel mode `\ker K_0` (reducing `\mathbb{R}^{1000}` to the
     `999`-dimensional zero-mean subspace `E_0^\perp` on which `precondReducedOp` acts). Inside
     `E_0^\perp`, `V_\alpha` has codimension `m = 2\lfloor 1000^{1/3} / 2 \rfloor = 10`
     (`dirichletLowCutoff 1000 (1/3) = 10`); by two-sided Courant–Fischer
     (`eigenvalues_precond_clustered_periodic`), this excludes up to `10` eigenvalues from **each**
     tail of the `999` reduced eigenvalues (`λ_0..λ_9` and `λ_{989}..λ_{998}`, leaving `979`
     interior eigenvalues), rather than only the `10` largest. Second, illustrating Remark 1's
     explicit caveat on `c, c', c''`, on the smooth `1`-periodic coefficient
     `c(x) = 2 + \cos(4\pi x)` (`1 \le c \le 3`), literally dropping only the `10` largest
     eigenvalues (`λ_{989}..λ_{998}`) leaves `λ_0 < 3/4` (`|λ_0 - 1| > 1/4 > 1/100`) while
     `λ_{988} \ge 999/1000`, so `λ_{988} / λ_0 > 333/250 > 101/99` (`rmk1_counterexample_at_1000`).
     The general bound with explicit `c, c', c''` dependence (`C(c, c', c'') h^{2\alpha} + O(h)`)
     and its clustered CG convergence corollary are proved in
     `eigenvalues_precond_clustered_periodic` and `clusteredCG_oneDKJ_bound`.

## Source & Attribution

- **Title**: *Jacobi-accelerated FFT-based solver for smooth high-contrast data*
- **Author(s)**: Martin Ladecký, Ivana Pultarová, François Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka
- **Copyright**: Copyright © 2026 Martin Ladecký, Ivana Pultarová, François Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02613 (`arXiv:2508.02613v2`, updated 2026-02-17); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, equivalences, invariance results, spectral bounds, repairs, and counterexamples
in `Papers/arxiv_2508_02613/` are formally proved in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized
theorems.

- **Covered mathematical content**:
  - Small-strain micromechanics in Mandel notation, zero-mean periodic Sobolev spaces, continuum
    and discrete FEM weak forms, Newton linearization, stiffness matrix symmetry/PSD/kernel
    properties, and Section 4 material/density models (`ElasticityFormulation.lean`).
  - Left vs. symmetric preconditioning equivalence (Footnote 2), discrete Green's operator
    `G = K_ref⁺`, discrete torus DFT diagonalization of periodic block matrices, and Algorithm 1
    correctness (`GreenPreconditioner.lean`).
  - Jacobi preconditioner `J`, void-DOF replacement invariance in Jacobi and Green–Jacobi PCG,
    Algorithm 2 strided impulse-comb diagonal extraction on even grids, Green–Jacobi
    preconditioner `J^{1/2} G J^{1/2}`, and Section 5.3 kernel/mean-shift displacement vs.
    strain/residual equivalence (`JacobiAndGreenJacobi.lean`).
  - Appendix A 1D periodic `P_1` midpoint-quadrature FEM setup, Jacobi scaling `K_J`, repaired
    `O(h^2)` / `O(h^3)` off-diagonal Taylor expansions, discrete sine/cosine spectra, Rayleigh
    clustering Lemma 1 (both general non-periodic `C^2([0, 1])` via Dirichlet sine modes and
    `1`-periodic `C^2(ℝ)` via Fourier modes), Courant–Fischer eigenvalue clustering on `E_0^⊥`,
    Remark 1 numerical quantities, and clustered CG convergence bounds (`OneDFEMSetup.lean`,
    `OneDSpectralLemma.lean`, `OneDEigenClustering.lean`).
  - Formalized counterexamples and repairs for local source discrepancies (`## Formalization Notes`,
    `ErrataFormulationAndAlgs.lean`, `ErrataSpectralCounterexamples.lean`).
- **Scope note on numerical experiments**: Sections 4 and 5 report large-scale 2D/3D empirical
  PCG iteration counts, residual curves, and topology-optimization/nonlinear-elasticity plots
  (Figures 1 and 4–8, 10; plus Figures 2–3 illustrating the $\mathcal{T}_n$ meshes and
  $\mathcal{G}_p$ material samplings); the analytical models (`rhoLaminate`, `rhoCos`, `rhoCosVoid`,
  `rhoSharp`, `topOptStressMisfit`, `phaseFieldReg`, `powerLawDeviatoricStress`,
  `gaussianFilterKernel`) and exact solver-invariance/kernel theorems are formalized, while
  empirical floating-point benchmark runs are not re-executed inside Lean.

## Module Map

- [`Papers/arxiv_2508_02613.lean`](Papers/arxiv_2508_02613/): umbrella module exporting all
  submodules.
- [`ElasticityFormulation.lean`](Papers/arxiv_2508_02613/ElasticityFormulation.lean): Mandel vectors/tensors, periodic
  `H^1` cell problem, discrete FEM weak form, Newton tangent/stiffness matrices, and Section 4
  constitutive/density definitions.
- [`GreenPreconditioner.lean`](Papers/arxiv_2508_02613/GreenPreconditioner.lean): symmetric vs. left preconditioning,
  Moore–Penrose Green's operator `greenOp`, torus DFT block-circulant spectral theorem, and
  Algorithm 1 (`alg1GreenApply_eq_greenOp_mulVec`).
- [`JacobiAndGreenJacobi.lean`](Papers/arxiv_2508_02613/JacobiAndGreenJacobi.lean): Jacobi scaling, void-DOF PCG
  invariance (`jacobi_pcgRun_eq`, `greenJacobi_pcgRun_active_eq`), Algorithm 2 impulse-comb
  extraction (`alg2_extract_diag`, `alg2_num_matvecs`), Green–Jacobi operator
  `greenJacobiPrecond`, and Section 5.3 strain/residual/mean theorems.
- [`OneDFEMSetup.lean`](Papers/arxiv_2508_02613/OneDFEMSetup.lean): 1D midpoint FEM stiffness `oneDMidpointStiffness`,
  `oneDK0`, `oneDKJ`, `repairedT`, and quantitative `O(h^2)` / `O(h^3)` off-diagonal expansions.
- [`OneDSpectralLemma.lean`](Papers/arxiv_2508_02613/OneDSpectralLemma.lean): discrete cosine/sine eigenbases of `oneDK0`
  and `poissonTridiag`, plus `lemma1_dirichlet` and `lemma1_periodic_fourier`.
- [`OneDEigenClustering.lean`](Papers/arxiv_2508_02613/OneDEigenClustering.lean): zero-mean subspace reduction,
  Courant–Fischer eigenvalue clustering (`eigenvalues_precond_clustered_dirichlet`,
  `eigenvalues_precond_clustered_periodic`), Remark 1 quantities, and `clusteredCG_oneDKJ_bound`.
- [`ErrataFormulationAndAlgs.lean`](Papers/arxiv_2508_02613/ErrataFormulationAndAlgs.lean): formalized counterexamples for
  1D quadrature/Taylor sign typos, Algorithms 1–2 typos, and the topology-optimization transpose
  mismatch.
- [`ErrataSpectralCounterexamples.lean`](Papers/arxiv_2508_02613/ErrataSpectralCounterexamples.lean): formalized
  counterexample for the non-periodicity gap in Lemma 1
  (`lemma1_fourierSubspace_fails_without_periodicity`) and quantitative `N = 1000` illustration
  of Remark 1's two-tail cutoff and coefficient sensitivity (`rmk1_counterexample_at_1000`).
- [Formalization Notes](#formalization-notes): detailed notes on source statement discrepancies and repairs.
