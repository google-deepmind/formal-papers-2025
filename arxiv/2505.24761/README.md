# Formalization of `arXiv:2505.24761`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Notes on statement discrepancies and minor typographical corrections between the compiled preprint `EliasZikkos2025_H2DLambda_May30.tex` (`arXiv:2505.24761`, submitted 2025-05-30) and the Lean 4 formalization in `Papers/arxiv_2505_24761/`.

### 1. Openness and Analyticity at `0` on the Slit Disk (`L70--75`, `L119--125`, `L446`, `L625--628`)

- **Source text**: The paper defines the slit unit disk as $\mathbb{D}^* := \mathbb{D} \setminus (-1, 0)$ (and analogously $\{z : |z| < 2 / (\rho + 1)\} \setminus (-2 / (\rho + 1), 0)$ in the proof of `Theorem \ref{Spectral Synthesis}` at L625--628), stating that $f \in \overline{M_\Lambda}$ extends as an analytic function in $\mathbb{D}^*$ represented by $\sum_{n=1}^\infty c_n z^{\lambda_n}$ converging uniformly on compact subsets of $\mathbb{D}^*$.
- **Note**: Because `0 ∈ 𝔻 \ (-1, 0)` while every neighborhood of `0` intersects `(-1, 0)`, the set `paperSlitDisk := 𝔻 \ (-1, 0)` is not open in `ℂ`. Moreover, for non-integer exponents satisfying the Luxemburg--Korevaar condition (`\ref{LKcondition}`), such as $\lambda_n = (n + 1)^2 - 1/2$ (`halfShiftSqSeq` with $\lambda_0 = 1/2$), the power $z \mapsto z^{\lambda_0} = z^{1/2}$ is not complex-differentiable or analytic at `0`.
- **Lean counterexamples**: Formally verified in `Papers/arxiv_2505_24761/Biorthogonal.lean`:
  - `not_isOpen_paperSlitDisk`: `¬ IsOpen paperSlitDisk`.
  - `isMuntzExpCondition_halfShiftSq`: `MeasureTheory.IsMuntzExpCondition halfShiftSqSeq`.
  - `not_differentiableAt_zero_half_cpow`: `¬ DifferentiableAt ℂ (fun z : ℂ ↦ z ^ (halfShiftSqSeq 0 : ℂ)) 0`.
  - `not_analyticAt_zero_half_cpow`: `¬ AnalyticAt ℂ (fun z : ℂ ↦ z ^ (halfShiftSqSeq 0 : ℂ)) 0`.
- **Formalized resolution**: Complex analyticity (`AnalyticOnNhd ℂ F`) is established on the open slit disk `openSlitDisk = 𝔻 \ (-1, 0]` (and `openSlitDiskOfRadius (2 / (ρ + 1))`), while uniform convergence on compact subsets and pointwise `HasSum` hold on all of `paperSlitDisk = 𝔻 \ (-1, 0)` (including `[0, r]` for `0 ≤ r < 1`, which suffices for the $L^2(0, 1)$ proofs). When $\Lambda \subset \mathbb{N}$ (`IsNatLKCondition`), the series extends analytically across the slit to the entire open unit disk `Metric.ball 0 1` (`clarksonErdosSchwartz_nat`, `biorthogonalsystem_I_nat`).

### 2. Minor Typographical Notes

1. **Exponent in finite-rank approximations (`L657`)**: In the proof of `Theorem \ref{Spectral Synthesis}`, L657 writes $T_m(f)(x) := \sum_{n=1}^m \langle f, r_n \rangle u_n x^n$ with $x^n$ instead of $x^{\lambda_n}$, whereas L661 immediately uses $e_n(x) = x^{\lambda_n}$ in the tail estimate. The formalization (`muntzSynthFiniteApprox` in `SpectralSynthesis.lean`) uses the intended basis vectors `muntzSpanVec Λ _ n` (`x^{\lambda_n}`).
2. **Missing closing parenthesis in `Lemma \ref{L2}` (`L290`, `L305`, `L314`, `L316`)**: The source prints `|f(te^{i\theta}|^2` without a closing parenthesis; formalized faithfully as `‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2` in `HardySubspace.lean`.

## Source & Attribution

- **Title**: *On Strong Markushevich bases $\{t^{\lambda_n}\}_{n=1}^{\infty}$ in their closed span in $L^2 (0, 1)$ and characterizing a subspace of $H^2 (\mathbb{D})$*
- **Author(s)**: Elias Zikkos
- **Copyright**: Copyright © 2025 Elias Zikkos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.24761 (`arXiv:2505.24761v1`, submitted 2025-05-30; compiled LaTeX source `EliasZikkos2025_H2DLambda_May30.tex`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, and concrete examples in `EliasZikkos2025_H2DLambda_May30.tex` (`arXiv:2505.24761`, 2025-05-30) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms, inside `namespace Papers.arxiv_2505_24761`.

Two conventions in the Lean formalization:

1. **Indexing**: The paper indexes sequences by `n = 1, 2, ...`, whereas the Lean formalization uses 0-based indexing `n : ℕ`. For example, the quadratic sequence `Λ = {n²}_{n=1}^∞` is `sqExponentSeq n = (n + 1) ^ 2` and the Hardy-space example `∑_{n=1}^∞ n⁻¹ z^{n²}` is `exampleHardySq`.
2. **Inner-product linearity convention**: The paper uses physics/analysis linearity in the first argument (`⟨f, g⟩ = ∫₀¹ f(t) \overline{g(t)} dt`), whereas Mathlib uses conjugate-linearity in the first argument (`⟪g, f⟫_ℂ`). Consequently, the paper's coefficient `⟨f, r_n⟩` equals Lean's `⟪r_n, f⟫_ℂ`.

See `## Formalization Notes` for minor typographical notes and the open-vs-closed slit disk clarification at `0`.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2505_24761.lean` | Root umbrella module re-exporting the formalization |
| `Papers/arxiv_2505_24761/Defs.lean` | Canonical `L²(0, 1)`, Luxemburg--Korevaar condition, slit disks, `H²(𝔻, Λ)` subspaces, `exampleHardySq` |
| `Papers/arxiv_2505_24761/IntervalBridge.lean` | Unitary pullback `t = exp u`, distance lower bound `(1.9)`, minimality and exactness of `M_Λ` |
| `Papers/arxiv_2505_24761/ClarksonErdosSchwartz.lean` | Clarkson--Erdős--Schwartz analytic extension and compact-uniform series representation |
| `Papers/arxiv_2505_24761/Biorthogonal.lean` | `Lemma \ref{converse}`, `Lemma \ref{Bio}`, `Theorem \ref{biorthogonalsystem}` (I)--(IV), slit-disk endpoint counterexamples |
| `Papers/arxiv_2505_24761/SpectralSynthesis.lean` | `Theorem A`, `Theorem \ref{Spectral Synthesis}` (items 1--7), `Corollary` (`T_ρ`) |
| `Papers/arxiv_2505_24761/HardySubspace.lean` | `Lemma \ref{L2}`, power-series coefficient uniqueness, `Theorem \ref{HS}` across `𝔻`, `DiskHardySpace 2`, `L²(0, 1)`, and `TauCeti.HardySpace` |

## Source-to-Lean Correspondence

| Source Item (`EliasZikkos2025_H2DLambda_May30.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Eq. `\ref{LKcondition}` & `M_Λ` (L61--66) | `MeasureTheory.IsMuntzExpCondition`, `isMuntzExpCondition_iff_strictMono_iInf_pos`, `muntzUnitLp`, `muntzSpanClosure`, `muntzSpanVec` |
| Clarkson--Erdős--Schwartz Phenomenon (L67--77) | `clarksonErdosSchwartz_sub`, `clarksonErdosSchwartz`, `clarksonErdosSchwartz_nat` |
| Minimality & uniqueness of `r_Λ` (L85--95) | `isMinimalFamily_muntzSpanVec`, `isExactFamily_muntzSpanVec`, `existsUnique_biorthogonal_muntzSpanVec` |
| `Theorem \ref{biorthogonalsystem}` (I)--(IV) & Eq. `\ref{representationf}` (L113--138, L441--575) | `biorthogonalsystem_I`, `biorthogonalsystem_I_nat`, `biorthogonalsystem_II`, `isCompleteFamily_muntzDual`, `biorthogonalsystem_III`, `biorthogonalsystem_IV`, `biorthogonalsystem_IV_mixedSpan` |
| `Theorem A` (`\label{Compact}`, L182--191) | `markusTheoremA`, `markusSpectralSynthesis_muntzSpanClosure` |
| `Theorem \ref{Spectral Synthesis}` & Eq. `\ref{operator}` (L199--211, L578--747) | `muntzSynthOperator`, `muntzSynthOperator_analytic_rep`, `isCompactOperator_muntzSynthOperator`, `muntzSynthOperator_apply_muntzSpanVec`, `adjoint_muntzSynthOperator_apply_muntzDual`, `ker_muntzSynthOperator_eq_bot`, `spectrum_muntzSynthOperator`, `eigenspace_muntzSynthOperator_simple`, `eq_span_muntzSpanVec_of_eigenvector`, `not_isStarNormal_muntzSynthOperator`, `admitsSpectralSynthesis_muntzSynthOperator`, `theorem_Spectral_Synthesis` |
| `Corollary` (`T_ρ f(x) = f(ρ x)`, L213--224) | `muntzDilationOperator`, `muntzDilationOperator_apply_muntzSpanVec`, `muntzDilationOperator_ae_eq`, `corollary_muntzDilationOperator` |
| Definition of `H²(𝔻, Λ)` (L238--246) | `IsNatLKCondition`, `hardyLambdaSubmodule`, `tauCetiHardyLambdaSubmodule`, `hardyLambdaSubmoduleEquiv`, `mem_hardyLambdaSubmodule_iff_exists_hasSum` |
| Example `f(z) = ∑ n⁻¹ z^{n²}` (L249--252) | `sqExponentSeq`, `isNatLKCondition_sqExponentSeq`, `exampleHardySq`, `exampleHardySq_mem_hardyLambdaSubmodule`, `hasSum_exampleHardySq`, `exampleHardySq_satisfies_HS_characterization` |
| `Theorem \ref{HS}` & Eq. `\ref{frame}` (L266--278, L750--768) | `theorem_HS_analyticOnNhd`, `mem_hardyLambdaSubmodule_iff_exists_muntzSpanClosure`, `mem_muntzSpanClosure_and_summable_iff_exists_hardyLambda`, `mem_tauCetiHardyLambdaSubmodule_iff_exists_muntzSpanClosure`, `taylorCoeffCLM_eq_inner_muntzDual`, `norm_sq_eq_tsum_inner_muntzDual` |
| `Lemma \ref{L2}` (L284--318) | `memLp_radialSlice_of_mem_hardyLambdaSubmodule`, `integrableOn_radialSlice_norm_sq_of_mem_hardyLambdaSubmodule`, `integral_radialSlice_norm_sq_le_of_mem_hardyLambdaSubmodule`, `memLp_ofReal_of_mem_hardyLambdaSubmodule` |
| `Lemma \ref{converse}` (L322--370) | `mem_muntzSubSpanClosure_of_tendstoUniformlyOn_Ico`, `mem_muntzSpanClosure_of_tendstoUniformlyOn_Ico` |
| `Lemma \ref{Bio}` & Eq. `\ref{rnkbound}` (L374--433) | `muntzDual`, `isBiorthogonal_muntzDual`, `existsUnique_biorthogonal_muntzSpanVec`, `norm_muntzDual_le`, `norm_inner_muntzDual_le` |
