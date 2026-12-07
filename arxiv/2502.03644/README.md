# Quasi-Monte Carlo Methods: What, Why, and How? (`arXiv:2502.03644`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, identities, and error bounds
in Fred J. Hickernell, Nathan Kirk, and Aleksei G. Sorokin, *Quasi-Monte Carlo Methods: What, Why,
and How?* (`arXiv:2502.03644`, submitted 2025-02-05), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All declarations are scoped inside `namespace Papers.arxiv_2502_03644` and exported through
`Papers/arxiv_2502_03644.lean`.

## Scope

This formalization covers all formalizable compiled mathematical content in Sections 1–8 of
`HickernellMCQMC2024_QMCTutorialarxiv.tex` (lines 1–947, stopping
at `\end{document}`):

- **Included**: every mathematical definition, point-set construction, algebraic/measure-theoretic
  property, reproducing kernel Hilbert space identity and error bound, centered and
  coordinate-weighted discrepancy formula, randomization invariance and unbiasedness result,
  stopping-criterion and structured Gram matrix identity, importance-sampling / control-variate /
  multilevel QMC optimization and scaling result, and CDF/density integral representation.
- **Outside scope**: empirical numerical error curves and software-package overviews (`qmcpy`,
  `LatNet Builder`, `MatBuilder`, `MPMC`), narrative literature surveys (e.g., finance, PDEs,
  graphics, and robotics prose in Section 8), and uncompiled draft text appearing after
  `\end{document}`.
- **Axioms**: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); no extra
  axioms or external megatheorems are used.

## Module Structure

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2502_03644/Keister.lean` | §2 (`sec:practice`) | Keister integral in Euclidean, spherical, Gaussian, and $[0,1]^d$ forms; Cartesian midpoint grids, projection collapse, and non-extensibility; i.i.d. MC RMSE $\mathrm{Std}(f(\boldsymbol{X})) / \sqrt{n}$ and a.s. projection injectivity. |
| `Papers/arxiv_2502_03644/Lattice.lean` | §3.1, §3.3, §3.4 | Modulo-$1$ arithmetic and rank-$1$ lattice group structure; base-$b$ van der Corput radical inverse and extensible lattices; Halton sequences and Hammersley sets; exhaustive ($n^d$) vs. component-by-component ($dn$) search cardinalities. |
| `Papers/arxiv_2502_03644/DigitalXor.lean` | §3.2 (`sec:digital`) | Base-$2$ digitwise exclusive-or $\oplus$ on $[0, 1)$ and $[0, 1)^d$, dyadic cell translations, associativity/cancellation, and the example $3/8 \oplus 3/4 = 5/8$. |
| `Papers/arxiv_2502_03644/DigitalNet.lean` | §3.2 (`sec:digital`) | Base-$2$ digital sequences via generator matrices and generator-node expansions, van der Corput specialization, elementary dyadic boxes, $(t, m, d)$-net $\mathbb{F}_2$-linear-independence characterization, $8$-node Sobol' $(1,3,3)$- and $(0,3,2)$-net examples, and Erratum 1 counterexample. |
| `Papers/arxiv_2502_03644/Randomization.lean` | §4 (`sec:random`) | Random modulo-$1$ shifts (cosets, a.s. boundary avoidance, unbiasedness), digital shifts ($t$-value preservation, measure preservation, unbiasedness), linear matrix scrambling ($t$-value preservation and unbiasedness), and generalized van der Corput / Halton sequences under uniform digit permutations. |
| `Papers/arxiv_2502_03644/Discrepancy.lean` | §5.1, §5.3, §5.4, §5.5 | Symmetric strictly positive-definite kernels, Riesz representers, tight worst-case RKHS cubature error bound $\lvert\mu(f)-\hat{\mu}_n(f)\rvert \le \mathrm{disc} \cdot \mathrm{var}$, explicit squared discrepancy and null-set discrepancy, i.i.d. RMS discrepancy, shift-invariant filtered kernel $\widetilde{K}$ and rank-$1$ lattice single-sum collapse, and randomized worst-case error (`RERR`) comparison. |
| `Papers/arxiv_2502_03644/CenteredDiscrepancy.lean` | §5.2, §5.3, §5.4 | Unweighted and coordinate-weighted centered reproducing kernels, reflection symmetry, strict positive definiteness, anchored Sobolev inner products and reproducing property, closed-form discrepancy formulas, exact bridge to `NumberTheory.Discrepancy.l2CenteredDiscrepancySq`, shift-filtered weighted centered kernel, and Errata 2–5 counterexamples. |
| `Papers/arxiv_2502_03644/StoppingAndTransforms.lean` | §6, §7.1, §8 | Two-sided Gaussian confidence-interval width and coverage, Bessel sample variance unbiasedness, replicated qMC moments, circulant Gram matrices for shifted lattices, recursive block-Toeplitz Gram matrices for digitally shifted nets, change-of-variables importance sampling, and CDF/density integral representations. |
| `Papers/arxiv_2502_03644/Multilevel.lean` | §7.2, §7.3 | Control variates (integral invariance, RKHS bound reduction, i.i.d. RMSE), coordinate projections and telescoping multilevel integrals, multilevel QMC RKHS error bound, Cauchy–Schwarz optimal sample allocation and ceiling rounding, geometric scaling regimes ($r > d_1$ and $r < d_1$), and Erratum 6 counterexample. |
| `Papers/arxiv_2502_03644.lean` | All | Umbrella module re-exporting all nine submodules. |

## Formalization Notes

Six localized typographical discrepancies in the compiled formulas of `arXiv:2502.03644` were
identified during formalization. Each is documented in [Formalization Notes](#formalization-notes) together with a
compiling Lean counterexample and the proved repaired statement.

The following localized typographical discrepancies were observed in the compiled LaTeX source
`HickernellMCQMC2024_QMCTutorialarxiv.tex` of Fred J. Hickernell,
Nathan Kirk, and Aleksei G. Sorokin, *Quasi-Monte Carlo Methods: What, Why, and How?*
(`arXiv:2502.03644`, submitted 2025-02-05). Each entry below is verified by a compiling Lean 4
counterexample on the paper's actual objects together with the proved repaired theorem.

### 1. Volume exponent in the $(t, m, d)$-net characterization (Section 3.2, line 341)

- **Source location**: Section 3.2, `HickernellMCQMC2024_QMCTutorialarxiv.tex`, line 341 (`arXiv:2502.03644`).
- **Discrepancy**: In the equivalent volume characterization of a $(t, m, d)$-net, the text states that $t$ is the smallest value for which every elementary box of the form `\eqref{eq:element_box}` with volume $2^{\lVert \boldsymbol{k} \rVert_1 - m}$ contains its fair share of $2^t$ nodes. Since an elementary box with parameter vector $\boldsymbol{k}$ has volume $2^{-\lVert \boldsymbol{k} \rVert_1}$, setting $\lVert \boldsymbol{k} \rVert_1 = m - t$ gives volume $2^{t - m}$ (rather than $2^{\lVert \boldsymbol{k} \rVert_1 - m} = 2^{-t}$).
- **Lean counterexample**: `Papers.arxiv_2502_03644.erratum_tmdNet_volume_exponent_counterexample` (`Papers/arxiv_2502_03644/DigitalNet.lean`) exhibits the paper's own $8$-node $(1, 3, 3)$-net `smallSobolGen` ($m = 3$, $t = 1$), where the elementary dyadic box $[0, 1/2) \times [0, 1) \times [0, 1)$ has volume $2^{2 - 3} = 1/2$ yet contains $4 \ne 2^1$ nodes.
- **Repaired statement**: `Papers.arxiv_2502_03644.isTMDNet_iff_sum_eq` (`Papers/arxiv_2502_03644/DigitalNet.lean`), using $\lVert \boldsymbol{k} \rVert_1 = m - t$ (volume $2^{t - m}$).

### 2. Cross-term exponent and missing `$+$` sign in `\eqref{eq:ctrdisc}` (Section 5.2, lines 670–672)

- **Source location**: Section 5.2, `\eqref{eq:ctrdisc}`, `HickernellMCQMC2024_QMCTutorialarxiv.tex`, lines 670–672 (`arXiv:2502.03644`).
- **Discrepancy**: The closed-form squared centered discrepancy prints $|x_{i\ell} - 1/2|^d$ in the single-sum cross term instead of $|x_{i\ell} - 1/2|^2$, and omits the `$+$` sign before the double-sum term $n^{-2} \sum_{i,j=0}^{n-1} \prod_{\ell=1}^d [\cdots]$.
- **Lean counterexample**: `Papers.arxiv_2502_03644.erratum_ctrdisc_exponent_counterexample` (`Papers/arxiv_2502_03644/CenteredDiscrepancy.lean`) verifies that for $d = 3, n = 1, P_0 = (0, 0, 0) \in [0, 1)^3$, the literal exponent $|x_{i\ell} - 1/2|^3$ (even with `$+$` restored) disagrees with `kernelDiscrepancySq (centeredKernel 3) 1 P₃`, and that for $d = 2, n = 1, P_0 = (0, 0) \in [0, 1)^2$ (where the exponent $d = 2$ matches the true formula, isolating the omitted `$+$`), the standard-precedence juxtaposition $A - B \cdot C$ also disagrees with `kernelDiscrepancySq (centeredKernel 2) 1 P₂`.
- **Repaired statement**: `Papers.arxiv_2502_03644.kernelDiscrepancySq_centeredKernel` and `Papers.arxiv_2502_03644.kernelDiscrepancySq_centeredKernel_eq_l2CenteredDiscrepancySq` (`Papers/arxiv_2502_03644/CenteredDiscrepancy.lean`).

### 3. Weight exponent in the coordinate-weighted Sobolev inner product (Section 5.3, line 694)

- **Source location**: Section 5.3, `HickernellMCQMC2024_QMCTutorialarxiv.tex`, line 694 (`arXiv:2502.03644`).
- **Discrepancy**: The inner product $\langle f, g \rangle_{\mathcal{H}_{K_{\boldsymbol{\gamma}}}}$ prints the coordinate weight factor as $\prod_k \gamma_{\ell_k}^2$ rather than the reciprocal $\prod_k \gamma_{\ell_k}^{-2}$ (the reciprocal weight $\prod_k \gamma_{\ell_k}^{-2}$ appears in `\eqref{eq:wtctrvariation}` two lines below). With $\gamma^2$ in the numerator of both $K_{\boldsymbol{\gamma}}$ and the inner product, the reproducing property $\langle K_{\boldsymbol{\gamma}}(\cdot, \boldsymbol{x}), f \rangle = f(\boldsymbol{x})$ fails whenever $\gamma_\ell^2 \ne 1$.
- **Lean counterexample**: `Papers.arxiv_2502_03644.erratum_wtctr_inner_weight_counterexample` (`Papers/arxiv_2502_03644/CenteredDiscrepancy.lean`) evaluates the literal expression at $d = 1$, $\gamma = 2$, $x = 0$, $f(t) = t$, obtaining $-15/2 \ne 0 = f(0)$, while the reciprocal weight $\gamma^{-2}$ reproduces $f(0) = 0$.
- **Repaired statement**: `Papers.arxiv_2502_03644.centeredSobolevInner1D_reproducing` and `Papers.arxiv_2502_03644.weightedCenteredSobolevInner_reproducing_prod` (`Papers/arxiv_2502_03644/CenteredDiscrepancy.lean`).

### 4. Inclusion of the empty subset in `\eqref{eq:wtctrvariation}` (Section 5.3, line 696)

- **Source location**: Section 5.3, `\eqref{eq:wtctrvariation}`, `HickernellMCQMC2024_QMCTutorialarxiv.tex`, line 696 (`arXiv:2502.03644`).
- **Discrepancy**: The coordinate-weighted variation formula sums over all subsets $\boldsymbol{\ell} \subseteq \{1, \dots, d\}$ instead of nonempty subsets $\emptyset \ne \boldsymbol{\ell} \subseteq \{1, \dots, d\}$ (in contrast to the unweighted variation formula on line 638). Including $\boldsymbol{\ell} = \emptyset$ contributes $f(1/2, \dots, 1/2)^2$ and therefore assigns nonzero variation to nonzero constant functions, contrary to the definition $\mathrm{variation}(f, K) = \inf_{c \in \mathbb{R}} \lVert f - c \rVert_{\mathcal{H}_K}$ in `\eqref{eq:cuberrbd}`.
- **Lean counterexample**: `Papers.arxiv_2502_03644.erratum_wtctrvariation_empty_subset_counterexample` (`Papers/arxiv_2502_03644/CenteredDiscrepancy.lean`) shows that for $d = 1$, $\gamma = (1)$, and $f \equiv 1$, the full sum evaluates to $1$, whereas both `weightedCenteredVariation` (excluding $\emptyset$) and `rkhsVariation` vanish.
- **Repaired statement**: `Papers.arxiv_2502_03644.weightedCenteredVariation_eq_sInf_shift` (`Papers/arxiv_2502_03644/CenteredDiscrepancy.lean`).

### 5. Extraneous outer power `^d`, cross-term exponent `^d`, and missing `$+$` in `\eqref{eq:wt-ctrdisc}` (Section 5.3, lines 701–703)

- **Source location**: Section 5.3, `\eqref{eq:wt-ctrdisc}`, `HickernellMCQMC2024_QMCTutorialarxiv.tex`, lines 701–703 (`arXiv:2502.03644`).
- **Discrepancy**: The leading double-integral term is printed as $\prod_{\ell=1}^d (1 + \gamma_\ell^2 / 12)^d$ with an extraneous power `$d$` inside the product, instead of $\prod_{\ell=1}^d (1 + \gamma_\ell^2 / 12)$; the single-sum cross term prints $|x_{i\ell} - 1/2|^d$ instead of $|x_{i\ell} - 1/2|^2$; and the `$+$` sign before $n^{-2} \sum_{i,j=0}^{n-1}$ is omitted.
- **Lean counterexample**: `Papers.arxiv_2502_03644.erratum_wtctrdisc_outer_power_counterexample` (`Papers/arxiv_2502_03644/CenteredDiscrepancy.lean`) evaluates the literal formula (with the cross term and `$+$` repaired) at $d = 2$, $\boldsymbol{\gamma} = (1, 1)$, $n = 1$, $P_0 = (1/2, 1/2) \in [0, 1)^2$, where the extraneous power `$2$` yields $(13/12)^4 - 1 \ne (13/12)^2 - 1 = \mathrm{kernelDiscrepancySq}$.
- **Repaired statement**: `Papers.arxiv_2502_03644.kernelDiscrepancySq_weightedCenteredKernel` (`Papers/arxiv_2502_03644/CenteredDiscrepancy.lean`).

### 6. Unfavorable-regime multilevel cost lower bound (Section 7.3, line 910)

- **Source location**: Section 7.3, `HickernellMCQMC2024_QMCTutorialarxiv.tex`, line 910 (`arXiv:2502.03644`).
- **Discrepancy**: In the regime $r < d_1$, evaluating the lower bound $V_L C_L / \varepsilon$ with $C_L = \alpha d_1^L$ and $V_L = \beta r^{-L}$ gives $\alpha \beta (d_1 / r)^L / \varepsilon$, which grows exponentially with $L$ and inversely with $\varepsilon$. The source prints $\alpha \beta (d_1 / r)^{-L} \varepsilon$, inverting both the sign of the exponent and the division by $\varepsilon$; for $0 < r < d_1$, the printed expression converges to $0$ as $L \to \infty$.
- **Lean counterexample**: `Papers.arxiv_2502_03644.erratum_ml_unfavorable_cost_counterexample` and `Papers.arxiv_2502_03644.tendsto_erratum_unfavorable_cost_zero` (`Papers/arxiv_2502_03644/Multilevel.lean`) verify that at $\alpha = \beta = 1$, $d_1 = 2$, $r = 1$, $L = 1$, $\varepsilon = 1/2$, we have $V_1 C_1 / \varepsilon = 4 \ne 1/4 = \alpha \beta (d_1 / r)^{-1} \varepsilon$, and that the printed expression tends to $0$ as $L \to \infty$ for all $0 < r < d_1$.
- **Repaired statement**: `Papers.arxiv_2502_03644.mlOptimalCost_ge_unfavorable` and `Papers.arxiv_2502_03644.tendsto_unfavorable_cost_atTop` (`Papers/arxiv_2502_03644/Multilevel.lean`).

## Source & Attribution

- **Title**: *Quasi-Monte Carlo Methods: What, Why, and How?*
- **Author(s)**: Fred J. Hickernell, Nathan Kirk, Aleksei G. Sorokin
- **Copyright**: Copyright © 2025 Fred J. Hickernell, Nathan Kirk, Aleksei G. Sorokin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03644 (`arXiv:2502.03644v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
