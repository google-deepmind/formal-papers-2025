# Tikhonov Well-Posedness and Differentiability on Asymmetrically Normed Spaces (`arXiv:2504.00675v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Tikhonov Well-Posedness and Differentiability on Asymmetrically Normed Spaces*
- **Author(s)**: Jan Fischer, Jobst Ziebell
- **Copyright**: Copyright © 2025 Jan Fischer, Jobst Ziebell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00675 (`arXiv:2504.00675v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, remarks, and examples from Sections 2–5 of the compiled source (`document.tex`, `arXiv:2504.00675v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`document.tex:78-291`)**: normed cones, asymmetric norms, dual cones, continuous linear evaluation functionals, Hahn–Banach norm attainment, asymmetric Fenchel conjugates ($f^{**} \le f$), and right Gâteaux and Fréchet derivatives on normed cones.
- **Section 3 (`document.tex:292-598`)**: the Fréchet duality theorem (`thm:FrechetCase`) and symmetric-norm specialization remark (`rem:WhyNotLeftDiffability`).
- **Section 4 (`document.tex:599-839`)**: the Gâteaux duality theorem and symmetric-norm specialization remark.
- **Section 5, Example 1 (`document.tex:844-935`)**: positive-part asymmetric norm $p(x) = \sqrt{\sum \max(0, x_n)^2}$ on $\ell^2(\mathbb{N}, \mathbb{R})$, the repaired closed nonpositive dual cone $\{y \in \ell^2 : \forall n,\ y_n \le 0\}$ with refutations of the literal strict-inequality statement, $f^*(y) = \bar{p}(y)^2 / 4$, right Fréchet differentiability, and joint-hypothesis non-vacuity.
- **Section 5, Example 2 (`document.tex:940-1116`)**: cumulant-generating functions $V_\mu, \overline{W}_\mu, W_\mu$ of scalarly first-order mean-zero Borel probability measures on real locally convex spaces, Properties `(1)`–`(5)`, the sharp repaired reduction of $W_\mu^*(y)$ to $\mathcal{K}(\mu)$ together with a counterexample to the unguarded claim, the main attainment and $\bar{p}_\mu$-weak convergence theorem proved via Komlós' theorem and Vitali's convergence theorem, right Gâteaux differentiability of $W_\mu^*$, non-vacuity on the Rademacher measure, and a concrete example showing $(\mathcal{L}(\mu), p_\mu)$ is not $T_1$ in general.

Two statement discrepancies in Section 5 (`document.tex:860-868` and `document.tex:979`) are formalized with public standard-Lean-axioms counterexamples and sharp repairs preserving all downstream results, as recorded in [Formalization Notes](#formalization-notes).

## Formalization Notes

### 1. Conjugate dual cone in Example 1 (`document.tex:860-868`, `arXiv:2504.00675v2`)

At `document.tex:860-868` (`arXiv:2504.00675v2`), equation `(56)` writes
$\bar{X}^* = \{x \in l^2 \mid \forall n \in \mathbb{N} : x_n < 0\}$ with strict coordinatewise
inequality $x_n < 0$. However, $\bar{X}^* = \mathrm{DualCone}(\bar{p})$ consists of all
continuous linear functionals $\varphi$ bounded above by a nonnegative multiple of
$\bar{p}(x) = \sqrt{\sum_n \max\{0, -x_n\}^2}$, which under the $\ell^2$ inner product corresponds
to the **non-strict** closed nonpositive cone $\{y \in \ell^2(\mathbb{N}, \mathbb{R}) \mid \forall n \in \mathbb{N} : y_n \le 0\}$: both $y = 0$ and finitely supported nonpositive sequences such as $y = -e_0$ belong to $\bar{X}^*$ while failing $\forall n,\, y_n < 0$. The identity $\|\cdot\|_{\bar{X}^*} = \bar{p}$ and minimizer $y/2$ remain valid on the repaired closed cone.

- **Disproofs (`Papers/arxiv_2504_00675/L2Example.lean`)**:
  - `Papers.arxiv_2504_00675.l2ConjDual_not_strict_neg_zero` (exhibits $y = 0 \in \bar{X}^*$).
  - `Papers.arxiv_2504_00675.l2ConjDual_not_strict_neg_basis` (exhibits nonzero $y = -e_0 \in \bar{X}^*$ with $y_1 = 0$).
  - `Papers.arxiv_2504_00675.l2ConjDual_ne_strict_neg_cone` (negates the literal strict-inequality characterization).
- **Sharp repair and downstream results (`Papers/arxiv_2504_00675/L2Example.lean`)**:
  - `Papers.arxiv_2504_00675.l2ConjDualEquiv`, `Papers.arxiv_2504_00675.mem_l2ConjDual_iff_exists_nonpos`, and `Papers.arxiv_2504_00675.l2ConjDualNorm_eq` establish $\bar{X}^* \simeq_{\mathbb{R}_{\ge 0}} \{y \in \ell^2(\mathbb{N}, \mathbb{R}) : \forall n,\, y_n \le 0\}$ and $\|\cdot\|_{\bar{X}^*} = \bar{p}$, and all subsequent Example 1 results (`fenchelConj_l2NegNormSq`, `l2Example_frechetCondII`, `l2Example_frechetCondI`, `fenchelConj_l2NegNormSq_hasRightFrechetDerivAt`, `frechetCase_nonvacuity_l2`) are proved on this cone.

### 2. Reduction of $W_\mu^*$ to $\mathcal{K}(\mu)$ in Example 2 (`document.tex:979`, `arXiv:2504.00675v2`)

At `document.tex:979` (`arXiv:2504.00675v2`), immediately after Properties `(1)`–`(5)` for a scalarly first-order mean-zero Borel probability measure $\mu$ on a real locally convex space $X$, the text asserts: *"Moreover, $W_\mu^*$ can be determined by taking the supremum over $\mathcal{K}(\mu)$ instead of $\mathcal{L}(\mu)$."* As noted at `document.tex:953`, unless $\mu$ is scalarly centred at zero, $\mathcal{L}(\mu) = \mathcal{M}(\mu) \cap L^1(\mu)$ can contain nonzero constant classes $c\mathbf{1} \notin \mathcal{K}(\mu)$. By Property `(4)` (`document.tex:974`), $\mathrm{gr}\,V_\mu$ is dense in $\mathrm{gr}\,W_\mu$ in $(\mathcal{L}(\mu), \bar{p}_\mu) \times \mathbb{R}$; however, an arbitrary $y \in \mathrm{DualCone}(\bar{p}_\mu)$ is only guaranteed to be $\bar{p}_\mu$-upper semicontinuous ($y(\phi) \le C\,\bar{p}_\mu(\phi)$), which has the opposite inequality direction from what is needed to pass $y(T) - W_\mu(T)$ to the limit along $U_n \to T$ in $\bar{p}_\mu$. Passing to the supremum over $\mathcal{K}(\mu)$ requires $y$ to be $\bar{p}_\mu$-lower semicontinuous. Without this hypothesis, on $X = \ell^2(\mathbb{N}, \mathbb{R})$ with $\mu = \sum_{j=0}^\infty 2^{-(j+1)} \delta_{v_j}$ ($v_0 = e_0$, $v_{j+1} = e_{j+1} - 2e_j$), the functional $y(T) = 2\int_X T\,d\mu \in \overline{\mathcal{L}(\mu)}^*$ vanishes identically on $\mathcal{K}(\mu)$ (giving $\sup_{U \in \mathcal{K}(\mu)} [y(U) - V_\mu(U)] = 0$) while $W_\mu(c\mathbf{1}) \le c$ for $c \ge 0$ forces $W_\mu^*(y) = +\infty$. The main attainment and differentiability theorem (`document.tex:984-1114`) does not depend on `document.tex:979` and holds verbatim under its coercivity hypothesis.

- **Disproofs (`Papers/arxiv_2504_00675/CumulantCounterexample.lean`)**:
  - `Papers.arxiv_2504_00675.cumulantW_fenchelConj_ne_iSup_cumulantK_counterexample` (exhibits concrete Hilbert space $X = \ell^2(\mathbb{N}, \mathbb{R})$, scalarly first-order mean-zero Borel probability measure $\mu$, and $y \in \overline{\mathcal{L}(\mu)}^*$ with $\sup_{\mathcal{K}(\mu)} (y - V_\mu) = 0$ and $W_\mu^*(y) = +\infty$).
  - `Papers.arxiv_2504_00675.not_forall_fenchelConj_cumulantW_eq_iSup_cumulantK` (direct negation of the unguarded universal claim at `document.tex:979` under all standing assumptions).
- **Sharp repair (`Papers/arxiv_2504_00675/CumulantProperties.lean`)**:
  - `Papers.arxiv_2504_00675.fenchelConj_cumulantW_eq_iSup_cumulantK` establishes $W_\mu^*(y) = \sup_{U \in \mathcal{K}(\mu)} [y(U) - V_\mu(U)]$ under the $\bar{p}_\mu$-lower semicontinuity hypothesis on $y$.

## Module Map

### Supporting Reusable Modules (`PaperLib/`)

- `PaperLib.Analysis.AsymmetricNorm.Cone` (`namespace Metric`): `Metric.NormedCone`, `Metric.AsymmetricNorm`, conjugate asymmetric norm `.conj`, symmetrized norm `.symmNorm`, induced ball neighborhood topology, and symmetrized normed space structure.
- `PaperLib.Analysis.AsymmetricNorm.DualCone` (`namespace Metric`): `Metric.AsymmetricNorm.DualCone`, `Metric.AsymmetricNorm.dualConeNorm`, `.toStrongDual`, Hahn–Banach norm attainment (`exists_dualCone_norm_le_one_apply_eq`), continuity of evaluation (`continuous_eval_dualCone`, `continuous_eval_dualCone_conj`), `WeakTendsto`, and `SeqWeakLowerSemicontinuousAt`.
- `PaperLib.Analysis.AsymmetricNorm.FenchelConjugate` (`namespace Metric`): `Metric.IsEpigraphConvex`, `Metric.IsProperEReal`, `Metric.fenchelConj`, `Metric.fenchelPreconj`, `fenchelPreconj_fenchelConj_le`, `Metric.HasRightGateauxDerivAt`, and `Metric.HasRightFrechetDerivAt`.
- `PaperLib.MeasureTheory.Integral.Komlos` (`namespace MeasureTheory`): finite-partition step approximation and Hilbert-space Cesàro $L^2$ preliminaries for Komlós' theorem.
- `PaperLib.MeasureTheory.Integral.KomlosL1` (`namespace MeasureTheory`): Vitali's $L^1(\mu)$ convergence theorem (`tendsto_integral_of_uniformIntegrable_tendsto_ae`), exponential-moment uniform integrability (`uniformIntegrable_posPart_of_exp_integral_le`), symmetric truncation bounds, and finite-partition conditional expectations.
- `PaperLib.MeasureTheory.Integral.KomlosFiltration` (`namespace MeasureTheory`): inductive finite-partition filtration truncation and Doob's $L^2$ submartingale maximal inequality.
- `PaperLib.MeasureTheory.Integral.KomlosBiting` (`namespace MeasureTheory`): full proof of Komlós' $L^1(\mu)$ Cesàro almost-everywhere subsequence convergence theorem (`exists_subseq_cesaro_tendsto_ae`, `exists_subseq_cesaro_tendsto_ae_of_eLpNorm_one_le`) plus non-convergence and unboundedness sharpness examples.

### Paper Modules (`Papers/arxiv_2504_00675/`)

- `Papers.arxiv_2504_00675` (`Papers/arxiv_2504_00675.lean`): top-level umbrella module re-exporting all eight paper submodules.
- `Papers.arxiv_2504_00675.Preliminaries`: Section 2 definitions and lemmas (`evalMap`, `continuous_evalMap_dualCone`, `exists_dualCone_norm_le_one_apply_eq`, `WeakConverges`, `IsConvexFunc`, `IsProperFunc`, `fenchelConj`, `fenchelPreconj`, `double_conjugate_le`, `HasRightGateauxDerivAt`, `HasRightFrechetDerivAt`).
- `Papers.arxiv_2504_00675.FrechetCase`: Section 3 (`FrechetCondI`, `FrechetCondII`, `FrechetCondIII`, `frechetCase_one_imp_two`, `frechetCase_two_imp_three`, `frechetCase_two_imp_one`, `frechetCase`, `frechetCase_symmetric_of_lsc_deriv`, `tendsto_symmNorm_of_tendsto_norm_and_conj`).
- `Papers.arxiv_2504_00675.GateauxCase`: Section 4 (`GateauxCondI`, `GateauxCondII`, `GateauxCondIII`, `gateauxCase_one_imp_two`, `gateauxCase_two_imp_three`, `gateauxCase_two_imp_one`, `gateauxCase`, `gateauxCase_symmetric_of_seqWeakLsc_deriv`).
- `Papers.arxiv_2504_00675.L2Example`: Section 5, Example 1 (`l2PosAsymmetricNorm`, `l2NegNormSq`, `l2NonposSubcone`, `l2ConjDualRep`, `l2ConjDualEquiv`, `l2ConjDualNorm_eq`, `mem_l2ConjDual_iff_exists_nonpos`, `fenchelConj_l2NegNormSq`, `l2Example_frechetCondII`, `l2Example_frechetCondI`, `l2NegNormSq_lowerSemicontinuousAt`, `fenchelConj_l2NegNormSq_hasRightFrechetDerivAt`, `frechetCase_nonvacuity_l2`, and dual-cone strict-inequality counterexamples `l2ConjDual_not_strict_neg_zero`, `l2ConjDual_not_strict_neg_basis`, `l2ConjDual_ne_strict_neg_cone`).
- `Papers.arxiv_2504_00675.CumulantSpaces`: Section 5, Example 2, Part I (`cumulantK`, `cumulantM`, `cumulantL`, `cumulantAsymmNorm`, `expCumulant`, `cumulantV`, `cumulantWbar`, `cumulantW`, Properties `(1)` and `(2)` via `cumulant_eq_on_K` and `cumulantWbar_eq_expCumulant_of_lt_top`).
- `Papers.arxiv_2504_00675.CumulantProperties`: Section 5, Example 2, Part II (Properties `(3)`–`(5)` via `cumulantWbar_mem_cumulantL_and_integral_nonneg`, `dense_graph_cumulantV_in_graph_cumulantW`, `cumulantW_ge_max_log_l1_zero`, and sharp dual reduction `fenchelConj_cumulantW_eq_iSup_cumulantK`).
- `Papers.arxiv_2504_00675.CumulantExample`: Section 5, Example 2, Part III (`cumulantW_example_attainment_and_weak_tendsto`, `fenchelConj_cumulantW_hasRightGateauxDerivAt`, and joint-hypothesis witness `cumulantW_example_nonvacuity`).
- `Papers.arxiv_2504_00675.CumulantCounterexample`: Section 5, Example 2 counterexamples (`cumulantW_fenchelConj_ne_iSup_cumulantK_counterexample`, `not_forall_fenchelConj_cumulantW_eq_iSup_cumulantK`, and non-$T_1$ example `cumulantL_not_t1Space_counterexample`).
