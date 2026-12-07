# Competing Edge and Bulk Localisation in Non-Reciprocal Disordered Systems (`arXiv:2507.02096v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Competing edge and bulk localisation in non-reciprocal disordered systems* by Habib Ammari, Silvio Barandun, Clemens Thalhammer, and Alexander Uhlmann (`arXiv:2507.02096v2`).

## Source & Attribution

- **Title**: *Competing edge and bulk localisation in non-reciprocal disordered systems*
- **Author(s)**: Habib Ammari, Silvio Barandun, Clemens Thalhammer, Alexander Uhlmann
- **Copyright**: Copyright © 2025 Habib Ammari, Silvio Barandun, Clemens Thalhammer, Alexander Uhlmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02096 (`arXiv:2507.02096v2`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verification Status**: Every theorem in `Papers.arxiv_2507_02096` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized theorems, and zero unproved conjecture hypotheses.
- **Namespace Isolation**: All declarations reside strictly inside `namespace Papers.arxiv_2507_02096`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Formalization Scope**: All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and analytical competition/insulation results in `main.tex` (`arXiv:2507.02096v2`) are formalized. Numerical simulation plots and empirical descriptions of finite-size eigenvector envelopes are non-theorem figures outside the formal theorem scope. Four compiled statement discrepancies in `arXiv:2507.02096v2` are witnessed and resolved with sharp repaired theorems under `## Formalization Notes` below.

## Module Map

| Module | Topic |
| :--- | :--- |
| [`Papers/arxiv_2507_02096.lean`](Papers/arxiv_2507_02096/) | Umbrella module exporting all submodules |
| [`Setting.lean`](Papers/arxiv_2507_02096/Setting.lean) | `zeta`, `ResonatorChain`, gauge capacitance matrices $C^\gamma$, $J^\gamma$, $R$, $\mathcal{C}^\gamma$, $V^{1/2} J^\gamma V^{1/2}$ |
| [`CapacitancePotential.lean`](Papers/arxiv_2507_02096/CapacitancePotential.lean) | `IsCoupledResonanceSolution`, `IsCapacitancePotential`, piecewise-affine capacitance potentials $V_j$, and uniqueness (`eq_capacitancePotential_of_isCapacitancePotential`) |
| [`CapacitanceSpectrum.lean`](Papers/arxiv_2507_02096/CapacitanceSpectrum.lean) | Positive semidefiniteness, full real/distinct/nonnegative spectrum of $\mathcal{C}^\gamma$, $\lambda_0 = 0$, and constant fundamental mode |
| [`RadiationDamping.lean`](Papers/arxiv_2507_02096/RadiationDamping.lean) | Absence of nontrivial resonance modes for $\mathrm{Re}\,\omega \ne 0, \mathrm{Im}\,\omega \ge 0$ (`real_nonzero_resonance_trivial`) |
| [`BlockDisordered.lean`](Papers/arxiv_2507_02096/BlockDisordered.lean) | `ResonatorBlock`, `FiniteBlockSeq`, `BiInfiniteBlockSeq`, `unrollFiniteBlocks`, `standardBlocks`, Figure 1 and Example 2.4 chains |
| [`Transfer.lean`](Papers/arxiv_2507_02096/Transfer.lean) | `propMat`, `symmPropMat`, `symmTransferMat`, `basisChangeQ`, and total propagation factorisations |
| [`BlockPropagation.lean`](Papers/arxiv_2507_02096/BlockPropagation.lean) | Spectral characterizations via $\tilde{T}_{\mathrm{tot}}$ and $\tilde{P}_{\mathrm{tot}}$, `blockPropMat`, `blockSymmPropMat`, `totalSymmPropMat_unrollFiniteBlocks` |
| [`ResonanceAsymptotics.lean`](Papers/arxiv_2507_02096/ResonanceAsymptotics.lean) | `odeCos`, `odeSin`, `dispersionFn`, `scaledResonanceFreq`, `resonanceFreq`, and $\omega_k(\delta) = \sqrt{\delta\lambda_k} + O(\delta)$ |
| [`ResonanceMode.lean`](Papers/arxiv_2507_02096/ResonanceMode.lean) | Exact piecewise-smooth `coupledMode`, PDE solving, uniqueness (`eq_coupledMode_of_isCoupledResonanceSolution`), and $\mathrm{Im}\,\omega_k(\delta) < 0$ |
| [`ResonanceModeAsymptotics.lean`](Papers/arxiv_2507_02096/ResonanceModeAsymptotics.lean) | Leading capacitance-potential limit, sharp $O(\sqrt{\delta})$ remainder (`coupledMode_sub_capacitancePotential_isBigO_sqrt`), and $O(\delta)$ refutations |
| [`BiInfiniteJacobi.lean`](Papers/arxiv_2507_02096/BiInfiniteJacobi.lean) | Bi-infinite self-adjoint operator $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$ on $\ell^2(\mathbb{Z})$, $K$-truncations, and `truncateBlockSeq` |
| [`SpectralDistribution.lean`](Papers/arxiv_2507_02096/SpectralDistribution.lean) | `empiricalSpectralCDF`, `empiricalSpectralMeasure`, `Matrix.spectralMeasure` equivalence, Jacobi spectral invariance, and finite-rank CDF stability |
| [`SpectralConvergence.lean`](Papers/arxiv_2507_02096/SpectralConvergence.lean) | Macro-block approximations, disjoint-block SLLN, and continuous deterministic `limitingSpectralMeasure` |
| [`ErgodicConvergence.lean`](Papers/arxiv_2507_02096/ErgodicConvergence.lean) | Almost sure weak spectral convergence (via `Matrix.spectralMeasure` and `empiricalSpectralMeasure`) for $K$-truncations and finite chains $\mathcal{C}^\gamma(\chi_M)$, plus i.i.d. measure construction |
| [`BlockBandgap.lean`](Papers/arxiv_2507_02096/BlockBandgap.lean) | `InBlockPassBand`, `InBlockBandgap`, `IsHyperbolic`, source/sink eigenvalues and fixed points on $\mathbb{R}\mathbb{P}^1$, tripartite regions |
| [`ConeConjugation.lean`](Papers/arxiv_2507_02096/ConeConjugation.lean) | Projective chart conjugation (`exists_conj_pos_sl_of_sink_connected`) and `connectedComponentIn` equivalence |
| [`DichotomyEstimate.lean`](Papers/arxiv_2507_02096/DichotomyEstimate.lean) | $\ell^1(\mathbb{R}^2)$ cone expansion, explicit $\mathrm{SL}(2,\mathbb{R})$ inverse, and bi-infinite $\ell^2(\mathbb{Z})$ dichotomy |
| [`ConeDichotomy.lean`](Papers/arxiv_2507_02096/ConeDichotomy.lean) | Hilbert-space self-adjoint invertibility (`isUnit_of_isSelfAdjoint_of_forall_le_norm`) and dichotomy re-exports |
| [`SaxonHutner.lean`](Papers/arxiv_2507_02096/SaxonHutner.lean) | Nonreciprocal Saxon--Hutner bandgap theorem (`saxon_hutner_bandgap`) and `standardBlocks` spectral exclusion |
| [`StandardBlocksAlignment.lean`](Papers/arxiv_2507_02096/StandardBlocksAlignment.lean) | Explicit `standardBlocks` propagation matrices, trace identity, source--sink alignment, and bandgap witnesses |
| [`Lyapunov.lean`](Papers/arxiv_2507_02096/Lyapunov.lean) | `matNorm2`, `lyapunovExponent`, `symmLyapunovExponent`, `nonreciprocalDecayAvg`, SLLN for `blockPhase`, and positivity/boundary witnesses |
| [`SpectralRadius.lean`](Papers/arxiv_2507_02096/SpectralRadius.lean) | `blockSymmSpectralRadius`, Chebyshev pass-band bounds, and periodic/disordered Lyapunov estimates |
| [`Competition.lean`](Papers/arxiv_2507_02096/Competition.lean) | Positive-$\gamma$ unsymmetrised trace witness, periodic edge localisation, and critical-$\gamma$ bulk insulation (`exists_critical_gamma_insulation`) |

## Source Correspondence

| Compiled Source (`main.tex`) | Key Lean Declarations (`Papers.arxiv_2507_02096`) |
| :--- | :--- |
| Section 2.1, `\label{eq:ch}` | `zeta`, `ResonatorChain`, `ResonatorChain.gaugeCapacitanceMatrix`, `ResonatorChain.materialMatrix`, `ResonatorChain.genGaugeCapacitanceMatrix`, `IsCoupledResonanceSolution` |
| Section 2.1, `\label{eq: def V_i}` | `capacitancePotential`, `isCapacitancePotential_capacitancePotential`, `resonanceFreq_sub_sqrt_isBigO`, `eventually_resonanceFreq_im_neg`, `coupledMode`, `coupledMode_zero_eq_sum_capacitancePotential`, `coupledMode_sub_capacitancePotential_isBigO_sqrt` (with discrepancy witnesses in `ResonanceModeAsymptotics`) |
| Section 2.2, Corollary (`main.tex:236-247`) | `ResonatorChain.symmGaugeCapacitanceMatrix`, `ResonatorChain.transformWeight`, `ResonatorChain.transformWeight_eq_exp_decay`, `ResonatorChain.gaugeCapacitanceMatrix_mul_transformMatrix`, `ResonatorChain.symmWeightedCapacitance_similar_genGaugeCapacitance`, `ResonatorChain.genGaugeCapacitanceMatrix_diag_eq_sum_abs_offDiag`, `mem_spectrum_complex_genGaugeCapacitanceMatrix_iff`, `genGaugeCapacitanceMatrix_eigenvalues_real_distinct_nonneg` |
| Section 2.3, `\label{ex:standard_blocks}` | `ResonatorBlock`, `unrollFiniteBlocks`, `standardMonomerBlock`, `standardDimerBlock`, `standardBlocks`, `standardBlocks_phase_eq`, `fig1BlockSeq`, `example24BlockSeq` |
| Section 2.4, `\label{eq:propmatdef}` | `propMat`, `symmPropMat`, `symmTransferMat`, `basisChangeQ`, `symmPropMatAt_eq_conj_symmTransferMat`, `totalPropMat_eq_exp_smul_totalSymmPropMat` |
| Section 3, `\label{cor:spectrapconv}` | `infiniteSymmWeightedJacobi`, `operatorTruncation`, `limitingSpectralMeasure`, `ergodic_convergence_truncations`, `spectral_convergence_finite_blocks`, `exists_iid_biInfiniteBlockSeq` |
| Section 4.1, `\label{eq:symmblockprop}` | `mem_spectrum_symmGen_iff_totalSymmTransferMat`, `mem_spectrum_genGaugeCapacitance_iff_totalSymmPropMat`, `blockSymmPropMat`, `totalSymmPropMat_unrollFiniteBlocks` |
| Section 4.1, `\label{thm:saxonhutner}` & tripartite spectral regions | `InBlockPassBand`, `InBlockBandgap`, `SharedPassBand`, `SharedBandgap`, `HybridisationRegion`, `saxon_hutner_bandgap`, `standardBlocks_sharedBandgap_notMem_spectrum` |
| Section 5.1, `\label{eq:lyapunovcharact}` & `main.tex:533` | `lyapunovExponent`, `symmLyapunovExponent`, `nonreciprocalDecayAvg`, `lyapunovExponent_eq_symm_sub_nonreciprocalDecayAvg`, `IsBulkLocalised`, `IsDelocalised`, `IsEdgeLocalised`, `det_totalPropMat_lt_one_of_isEdgeLocalised` |
| Section 5.2, `main.tex:598-600` | `blockSymmSpectralRadius`, `blockSymmSpectralRadius_eq_one_of_inBlockPassBand`, `blockSymmSpectralRadius_eq_abs_sinkEigenvalue`, `symmLyapunovExponent_unrollFiniteBlocks_le`, `lyapunovExponent_unrollFiniteBlocks_le`, `ae_tendsto_nonreciprocalDecayAvg`, `ae_tendsto_nonreciprocalDecayAvg_standardBlocks`, `ae_tendsto_lyapunovEstimate_truncateBlockSeq` |
| Section 5.3, disorder-induced bulk insulation | `periodic_isEdgeLocalised_of_inBlockPassBand`, `word9Repeat`, `exists_critical_gamma_insulation`, `zero_mode_bulkLocalised_boundary_exception` |

## Formalization Notes

All notes below refer to the compiled source of Habib Ammari, Silvio Barandun, Clemens Thalhammer, and Alexander Uhlmann, *Competing edge and bulk localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`, `main.tex`). Note that `Setting.lean` also omits the redundant $\gamma \ne 0$ phrasing (`main.tex:156`) by defining $\zeta(0) = 1$ continuously for all $\gamma \in \mathbb{R}^N$, which is strictly stronger than the standing paper assumption $\gamma_i > 0$ (`main.tex:128`). Each numbered item below documents a compiled statement discrepancy in `arXiv:2507.02096v2`, exhibits a Lean-verified counterexample satisfying all standing paper hypotheses, and states the sharp repaired formalization proved under standard Lean axioms inside `namespace Papers.arxiv_2507_02096`.

### 1. Eigenmode asymptotic remainder order

- **Source location**: `main.tex:184-186` (`\label{eq:ui}` in `\label{thm:gauge}`, `arXiv:2507.02096v2`):
  $$u_i(x) = \sum_j \bm{u}_i^{(j)}V_j(x) + \mathcal{O}(\delta).$$
- **Discrepancy**: In one dimension with outgoing radiation boundary conditions, the subwavelength frequency scales as $\omega_k(\delta) = \mathcal{O}(\sqrt{\delta})$, so the outgoing wave factor $e^{\pm \mathrm{i}(\omega_k/v)(x - x_{\mathrm{bdry}})}$ and interior transfer derivatives contribute a genuine $\mathcal{O}(\sqrt{\delta})$ linear-in-$\varepsilon$ ($\varepsilon = \sqrt{\delta}$) correction both outside $\overline{\mathcal{D}}$ and inside the resonators $D_i$ (for $i \ge 1$ when $N \ge 2$). The remainder is $\mathcal{O}(\sqrt{\delta})$, not $\mathcal{O}(\delta)$.
- **Counterexamples**:
  - [`Papers.arxiv_2507_02096.eq_ui_order_delta_false`](Papers/arxiv_2507_02096/ResonanceModeAsymptotics.lean#L575) refutes the $\mathcal{O}(\delta)$ bound universally across $x \in \mathbb{R}$ for **every** $N \ge 2$, every mode $1 \le k < N$, every chain `c : ResonatorChain N`, every $v > 0$, every solution family `u delta` of `IsCoupledResonanceSolution`, and every nonzero complex eigenvector `u_eig` of $\mathcal{C}^\gamma$.
  - [`Papers.arxiv_2507_02096.eq_ui_order_delta_counterexample`](Papers/arxiv_2507_02096/ResonanceModeAsymptotics.lean#L669) exhibits an explicit $N = 2$ nonreciprocal chain (`ell = spacing = speed = gamma = v = 1`, $k = 1$) where the $\mathcal{O}(\delta)$ bound fails **even when restricted to the resonator interior domain** $x \in \mathcal{D}$ (specifically at $x_1 = 5/2 \in D_1 = (2,3)$, where $\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon=0} u_1(\varepsilon^2, 5/2) = \mathrm{i}\sqrt{\lambda_1} \frac{e^{-1}(1 - e^{-1})}{1 + e^{-1}} \ne 0$).
- **Sharp Repair**: [`Papers.arxiv_2507_02096.coupledMode_zero_eq_sum_capacitancePotential`](Papers/arxiv_2507_02096/ResonanceModeAsymptotics.lean#L281) establishes the exact $\delta \to 0^+$ limit $\sum_j (\bm{u}_k^{(j)} / \bm{u}_k^{(0)}) V_j(x)$, and [`Papers.arxiv_2507_02096.coupledMode_sub_capacitancePotential_isBigO_sqrt`](Papers/arxiv_2507_02096/ResonanceModeAsymptotics.lean#L378) proves the sharp pointwise $\mathcal{O}(\sqrt{\delta})$ remainder for all $x \in \mathbb{R}$.

### 2. Omitted tilde in the block bandgap condition of `\label{thm:saxonhutner}`

- **Source location**: `main.tex:491` (`\label{thm:saxonhutner}`, `arXiv:2507.02096v2`):
  $$\lvert \mathrm{tr}\,P_{B_d}(\lambda) \rvert > 2 \quad \text{for all } d = 1, \dots, D.$$
- **Discrepancy**: Consistent with `main.tex:475`, the bandgap hypothesis requires the symmetrised trace condition $|\mathrm{tr}\,\tilde{P}_{B_d}(\lambda)| > 2$ rather than the unsymmetrised trace $|\mathrm{tr}\,P_{B_d}(\lambda)| > 2$.
- **Counterexamples**:
  - [`Papers.arxiv_2507_02096.exists_abs_trace_blockPropMat_gt_two_and_inBlockPassBand`](Papers/arxiv_2507_02096/BlockBandgap.lean#L140-L170) constructs a monomer block ($\gamma = -2$) and frequency $\lambda$ with $|\mathrm{tr}\,P_B(\lambda)| > 2$ whose symmetrised matrix $\tilde{P}_B(\lambda)$ is elliptic with trace $1$, so $\lambda$ actually lies inside the pass band (`InBlockPassBand B lambda`).
  - [`Papers.arxiv_2507_02096.exists_pos_gamma_inBlockBandgap_abs_trace_blockPropMat_le_two`](Papers/arxiv_2507_02096/Competition.lean#L55-L76) constructs a positive-gauge monomer block (`standardMonomerBlock 2`, $\gamma = 2 > 0$) and explicit $\lambda$ strictly in the bandgap ($\mathrm{tr}\,\tilde{P}_B(\lambda) = 3 > 2$) for which $|\mathrm{tr}\,P_B(\lambda)| = 3e^{-2} \le 2$.
- **Sharp Repair**: `InBlockBandgap` and `SharedBandgap` use `blockSymmPropMat`, and [`Papers.arxiv_2507_02096.saxon_hutner_bandgap`](Papers/arxiv_2507_02096/SaxonHutner.lean#L681-L691) proves `\label{thm:saxonhutner}` under these exact hypotheses.

### 3. Strict positivity underbrace on the symmetrised Lyapunov exponent (`main.tex:533`)

- **Source location**: `main.tex:533` (`arXiv:2507.02096v2`):
  $$L(\lambda) = \underbrace{\frac{1}{N}\ln \lVert \tilde{P}_{\mathrm{tot}}(\lambda) \rVert}_{>0} \underbrace{- \frac{1}{2N}\sum_{i=1}^N \gamma_i \ell_i}_{<0}.$$
- **Discrepancy**: For any unimodular matrix $\tilde{P}_{\mathrm{tot}}(\lambda) \in \mathrm{SL}(2,\mathbb{R})$, the Euclidean operator norm satisfies $\|\tilde{P}_{\mathrm{tot}}(\lambda)\| \ge 1$, giving $\frac{1}{N}\ln \|\tilde{P}_{\mathrm{tot}}(\lambda)\| \ge 0$ rather than strict $> 0$ in full generality (e.g., an even-length periodic chain can have $\tilde{P}_{\mathrm{tot}}(\lambda) = \pm I_2$).
- **Counterexample**: [`Papers.arxiv_2507_02096.symmLyapunovExponent_eq_zero_of_monomer_pair`](Papers/arxiv_2507_02096/Lyapunov.lean#L525-L563) proves that for **every** $\gamma \in \mathbb{R}$ (including $\gamma > 0$) and **every** $k \ge 1$, the $2k$-block periodic monomer chain `unrollFiniteBlocks (fun _ ↦ standardMonomerBlock gamma) (fun _ : Fin (2 * k) ↦ 0)` at $\lambda = \frac{1 + e^{-2\gamma}}{4}\zeta(2\gamma) > 0$ has $\mathrm{tr}\,\tilde{P}_B(\lambda) = 0$, $\tilde{P}_{\mathrm{tot}}(\lambda) = (-1)^k I_2$, and `symmLyapunovExponent c lam = 0`.
- **Sharp Repair**: [`Papers.arxiv_2507_02096.symmLyapunovExponent_nonneg`](Papers/arxiv_2507_02096/Lyapunov.lean#L351-L356) proves $0 \le \tilde{L}(\lambda)$ unconditionally, and [`Papers.arxiv_2507_02096.two_lt_abs_trace_imp_symmLyapunovExponent_pos`](Papers/arxiv_2507_02096/Lyapunov.lean#L379-L386) proves strict positivity $0 < \tilde{L}(\lambda)$ whenever $|\mathrm{tr}\,\tilde{P}_{\mathrm{tot}}(\lambda)| > 2$.

### 4. Fundamental zero-mode boundary exception in finite periodic edge localisation (`main.tex:606, 615, 619, 621`)

- **Source location**: `main.tex:606` (*"for finite periodic systems consisting of repeated identical unit cells, any small $\gamma>0$ leads to complete localisation of all eigenmodes at the edge"*), `main.tex:615`, `main.tex:619`, and `main.tex:621` (`arXiv:2507.02096v2`, identifying the lower pass band by $\lambda_i \le 3/2$).
- **Discrepancy**: For every finite resonator chain ($N \ge 1$), the fundamental capacitance eigenvalue is $\lambda_0 = 0 \le 3/2$ (`gaugeCapacitanceMatrix_mulVec_one`, `capacitanceEigenvalue_zero`). Its eigenvector $\bm{u}_0$ is spatially constant (hence not exponentially decaying to an edge), and its total Lyapunov exponent $L(0)$ is strictly positive because $P_{\mathrm{tot}}(0)$ is upper-triangular with entry $(0,0) = 1$ and strictly positive upper-right entry $(0,1) > 0$, giving $\|P_{\mathrm{tot}}(0)\| > 1$ regardless of $\gamma$.
- **Counterexample**: [`Papers.arxiv_2507_02096.lyapunovExponent_zero_pos`](Papers/arxiv_2507_02096/Lyapunov.lean#L470-L477) and [`Papers.arxiv_2507_02096.zero_mode_bulkLocalised_boundary_exception`](Papers/arxiv_2507_02096/Lyapunov.lean#L482-L493) prove that for **every** nonempty chain `c : ResonatorChain N` (including every finite periodic chain with $\gamma > 0$), `capacitanceEigenvalue c ⟨0, hN⟩ = 0 ≤ 3 / 2`, `IsBulkLocalised c 0` ($L(0) > 0$), and the eigenvector `capacitanceEigenvector c ⟨0, hN⟩` is constant and nonzero.
- **Sharp Repair**: Excluding the isolated boundary mode $\lambda_0 = 0$, [`Papers.arxiv_2507_02096.periodic_isEdgeLocalised_of_inBlockPassBand`](Papers/arxiv_2507_02096/Competition.lean#L83-L91) proves that for every block `B` with positive nonreciprocal phase (`0 < blockPhase B`) and every frequency in its pass band (`InBlockPassBand B lam`), `IsEdgeLocalised` holds for all sufficiently large periodic repetition counts $M$, and [`Papers.arxiv_2507_02096.exists_critical_gamma_insulation`](Papers/arxiv_2507_02096/Competition.lean#L286-L398) establishes a critical gauge threshold $\gamma_c > 0$ below which periodic monomer and dimer chains exhibit edge localisation at $\lambda = 1/2$ for all sufficiently large repetition counts $M$, while the disordered supercell family `word9Repeat R` exhibits bulk localisation for every $R \ge 1$.
