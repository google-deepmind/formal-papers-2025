# Formalization of `arXiv:2508.01452`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: *On the regularity of generic Hausdorff-type transformations*
- **Author**: A. R. Mirotin
- **Identifier**: `arXiv:2508.01452v1` (single staged version on arXiv; published in *Lobachevskii Journal of Mathematics*, Vol. 47, No. 3, pp. 1074–1082, 2026; DOI: [`10.1134/S1995080225616108`](https://doi.org/10.1134/S1995080225616108))
- **Namespace**: `Papers.arxiv_2508_01452`

## Overview & Scope

This formalization covers all definitions, propositions, theorems, corollaries, examples, and analytical remarks in A. R. Mirotin's paper (`arXiv:2508.01452v1`), including:

- Generic Hausdorff-type operators $(\mathcal{H}_{\Phi, A, \mu} f)(x) = \int_\Omega \Phi(u, x) f(A(u)(x))\,d\mu(u)$ acting on Banach-space-valued functions between arbitrary sets, one-variable (broad) kernels, Bochner integrability criteria, discrete specializations, and Hausdorff-type operators of the second kind.
- Filter regularity, filter agreement, the general regularity theorem for countably generated filters, second-kind operator regularity, and all supporting remarks (necessity of filter agreement, discrete necessity via Toeplitz–Schur–Silverman vs. omission of `(i)(a)` for atomless measures, finite-measure and bounded-kernel simplifications, and dominated kernels).
- Discrete regularity corollaries under `(i_d)`–`(iv_d)` and `(v_d)`, and Rogosinski's regularity theorem for the continuous Hausdorff operator on $(0, \infty)$ with Cesàro `(C, 1)` and Dirac benchmarks.
- Hausdorff-type operators over locally compact $\sigma$-compact groups indexed by continuous families of automorphisms in the Braconnier topology, Delsarte's generalized shift operator on compact automorphism subgroups, Moore–Smith net regularity, and positive-orthant affine matrix Hausdorff-type operators on $(0, \infty)^n$.

Two statements at the end of Section 2 (Theorem 2.11 and the unnumbered $\mathbb{R}^n_{>0}$ Corollary) admit counterexamples under their literal single-net and subspace-cocompact wording; both counterexamples and their sharp repaired formulations are formalized in [`GroupsAndNets.lean`](Papers/arxiv_2508_01452/GroupsAndNets.lean) and [`PositiveOrthant.lean`](Papers/arxiv_2508_01452/PositiveOrthant.lean) and documented under [Formalization Notes](#formalization-notes) below.

## Module Map

### Paper Modules (`Papers/arxiv-2508.01452/`)

- [`Papers/arxiv-2508.01452.lean`](Papers/arxiv_2508_01452/) — Root umbrella importing all modules of the formalization.
- [`Basic.lean`](Papers/arxiv_2508_01452/Basic.lean) — Generic Hausdorff-type operators (`hausdorffTypeOp`), one-variable kernels (`broadHausdorffOp`), Bochner integrability criteria (`integrable_hausdorffTypeOp_integrand`), discrete specialization (`discreteHausdorffTypeOp`) and matrix transforms, second-kind operators (`hausdorffTypeSecondKindOp`), filter regularity (`IsRegularHausdorff`, `IsRegularHausdorffSecondKind`), and filter agreement (`AgreesWithFilters`, `AgreesWithFilter`).
- [`Regularity.lean`](Papers/arxiv_2508_01452/Regularity.lean) — Kernel conditions `(i)`–`(v)` (`HasHausdorffCondIa`, `HasHausdorffCondIb`, `HasHausdorffCondI`, `HasHausdorffCondII`, `HasHausdorffCondIII`, `HasHausdorffCondV`), main regularity theorem (`hausdorff_isRegular_of_conds`, `isRegularHausdorff_iff_tendsto_integral_one`), second-kind regularity (`hausdorffSecondKind_isRegular_of_conds`, `isRegularHausdorffSecondKind_iff_tendsto_integral`), all remarks (Remark 3 on filter agreement, Remark 4 on condition `(i)` including `condI_of_isRegularMatrixTransform` and `isRegularHausdorff_iff_tendsto_integral_one_of_isAtomless`, Remark 5 on finite measures, Remark 6 on bounded kernels, and Remark 7 on `(v) ⇒ (i)–(iii)`), and non-degenerate witnesses (`hausdorff_isRegular_nontrivial_witness`, `hausdorffSecondKind_nontrivial_witness`).
- [`DiscreteAndHardy.lean`](Papers/arxiv_2508_01452/DiscreteAndHardy.lean) — Discrete regularity corollaries (`discreteHausdorff_isRegular_of_conds`, `isRegularDiscreteHausdorff_iff`, `discreteHausdorff_isRegular_of_condV`, `isRegularDiscreteHausdorff_iff_of_condV`, `discreteHausdorff_nontrivial_witness`), continuous Hausdorff (Rogosinski) operator (`hardyHausdorffOp`, `hardyHausdorffOpReal`), Rogosinski's regularity theorem (`rogosinski_isRegular_of_prob_of_zero`, `rogosinski_isRegular_iff`), and Cesàro/Dirac benchmarks.
- [`GroupsAndNets.lean`](Papers/arxiv_2508_01452/GroupsAndNets.lean) — Braconnier automorphism regularity on locally compact $\sigma$-compact groups (`hausdorff_isRegular_braconnierAut`, `isRegularHausdorff_braconnierAut_iff`, `tendsto_hausdorffTypeOp_braconnierAut_iff`, `braconnierAut_nontrivial_witness`), Delsarte generalized shifts (`delsarteAvgOp`, `delsarteShiftOp`, `tendsto_delsarteShiftOp_cocompact`, `delsarteShiftOp_nontrivial_witness`), and Moore–Smith net regularity (`counterexample_net_singleNetLimit`, `hausdorff_net_tendsto_of_tendsto_cocompact`, `hausdorff_net_tendsto_of_ae_net_tendsto`, `hausdorff_net_tendsto_of_forall_net_tendsto`, `hausdorff_net_iff`, `hausdorff_net_forall_iff`).
- [`PositiveOrthant.lean`](Papers/arxiv_2508_01452/PositiveOrthant.lean) — Positive-orthant affine matrix Hausdorff-type operators on $(0, \infty)^n$ (`PosOrthant`, `posOrthantAffine`, `posOrthantAtTop`), counterexample under the subspace cocompact filter (`counterexample_posOrthant_cocompact`), repaired filter/sequential regularity characterizations (`posOrthant_affine_isRegular`, `posOrthant_affine_isRegular_iff`, `posOrthant_affine_tendsto_iff`, `posOrthant_affine_tendsto_measurable_iff_of_nontrivial`), and non-degenerate witness (`posOrthant_affine_nontrivial_witness`).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Analysis/SequenceSpace/Basic.lean` and `PaperLib/Analysis/SequenceSpace/MatrixClass.lean` — Sequence spaces, $\beta$-duals, matrix transformations, and the Toeplitz–Schur–Silverman matrix class `(c, c)` characterization.
- `PaperLib/MeasureTheory/Measure/Atomless.lean` — Atomless measures and Sierpiński–Bogachev decomposition API.
- `PaperLib/MeasureTheory/Integral/VitaliFilter.lean` — Filter-generalized Vitali $L^p$ and Bochner $L^1$ convergence theorems over countably generated filters and Bogachev's uniform $L^p$ bound on atomless finite measure spaces.
- `PaperLib/Topology/Algebra/Group/Braconnier.lean` — The Braconnier (bilateral compact-open) topology on continuous automorphism groups `TopologicalGroup.BraconnierAut`, topological group structure, joint evaluation, and Hewitt–Ross/Hochschild neighborhood filter bases.
- `PaperLib/Topology/Compactness/MooreSmithNet.lean` — Directed relations, tail filters, and Moore–Smith net convergence.

## Source Correspondence

| Paper Reference | Formalized Declarations (`Papers.arxiv_2508_01452.*`) |
| :--- | :--- |
| Eqs. (1.1), (1.4) (`tm`, `discrete`) | `discreteHausdorffTypeOp`, `hausdorffTypeOp_discreteMeasure_eq`, `discreteHausdorffTypeOp_constMap`, `discreteHausdorffTypeOp_eq_matrixTransform` |
| Eq. (1.2), Theorem 1.1 (`hardy`, `th:1`) | `hardyMulMap`, `hardyHausdorffOp`, `hardyHausdorffOpReal`, `IsRegularHardy`, `rogosinski_isRegular_of_prob_of_zero`, `rogosinski_isRegular_iff`, `rogosinski_isRegular_continuous_iff_of_nontrivial`, `rogosinski_tendsto_real_iff_of_nontrivial` |
| Definition 1.2, Eq. (1.3) (`general1`, `general`) | `hausdorffTypeOp`, `hausdorffTypeOp_def`, `hausdorffTypeOp_apply` |
| Remark 1 (`rem:1`) | `integrable_hausdorffTypeOp_integrand`, `integrable_hausdorffTypeOp_integrand_of_measurable`, `norm_hausdorffTypeOp_le_mul_integral_norm` |
| Remark 2 (`rem:10`) | `broadHausdorffOp`, `broadHausdorffOp_def`, `broadHausdorffOp_apply`, `hausdorffTypeOp_oneVar` |
| Definition 2.3 (`df:regular`) | `IsRegularHausdorff`, `isRegularHausdorff_def`, `isRegularHausdorff_iff`, `IsRegularHausdorff.tendsto_integral_one` |
| Definition 2.4 (`df:filter`) | `AgreesWithFilters`, `agreesWithFilters_iff_image_basis`, `agreesWithFilters_iff_hasBasis`, `AgreesWithFilter` |
| Theorem 2.5 (`th:2`) | `HasHausdorffCondIa`, `HasHausdorffCondIb`, `HasHausdorffCondI`, `HasHausdorffCondII`, `HasHausdorffCondIII`, `hausdorff_isRegular_of_conds`, `isRegularHausdorff_iff_tendsto_integral_one_of_nontrivial`, `isRegularHausdorff_iff_tendsto_integral_one`, `hausdorff_isRegular_nontrivial_witness` |
| Corollary 2.6 (`cor:discrete1`) | `HasDiscreteHausdorffCondI`, `HasDiscreteHausdorffCondII`, `HasDiscreteHausdorffCondIII`, `discreteHausdorff_isRegular_of_conds`, `isRegularDiscreteHausdorff_iff` |
| Corollary 2.7 (`cor:discrete2`) | `HasDiscreteHausdorffCondV`, `discreteHausdorff_isRegular_of_condV`, `isRegularDiscreteHausdorff_iff_of_condV`, `discreteHausdorff_nontrivial_witness` |
| Definition 2.8, Eq. (2.7), Corollary 2.9 (`df:T`, `eq:Ta`, `cor:T`) | `hausdorffTypeSecondKindOp`, `IsRegularHausdorffSecondKind`, `hausdorffSecondKind_isRegular_of_conds`, `isRegularHausdorffSecondKind_iff_tendsto_integral`, `hausdorffSecondKind_nontrivial_witness` |
| Remark 3 (`on(agree)`) | `agreesWithFilters_mul_Icc_zero_one_iff`, `rogosinski_regularity_iff_agreesWithFilters`, `exists_not_agreesWithFilter_not_isRegularHausdorff` |
| Remark 4 (`on(i)`) | `condI_of_isRegularHausdorff_count`, `condI_of_isRegularMatrixTransform`, `exists_discrete_not_condIa_not_isRegularHausdorff`, `hasHausdorffCondIa_of_isFiniteMeasure_of_isAtomless`, `hausdorff_isRegular_of_isAtomless`, `isRegularHausdorff_iff_tendsto_integral_one_of_isAtomless` |
| Remarks 5–6 (`on(ii)`, `on(iii)`) | `hasHausdorffCondII_of_isFiniteMeasure`, `hasHausdorffCondIII_of_bdd` |
| Remark 7: `(v) ⇒ (i)–(iii)` | `HasHausdorffCondV`, `hasHausdorffCond_of_dominated`, `hausdorff_isRegular_of_dominated` |
| Example 1 (`ex:hardy`) | `example_hardy` |
| Theorem 2.10 (`group`) | `cocompact_isCountablyGenerated`, `agreesWithFilter_braconnierAut`, `hausdorff_isRegular_braconnierAut`, `isRegularHausdorff_braconnierAut_iff`, `tendsto_hausdorffTypeOp_braconnierAut_iff`, `braconnierAut_nontrivial_witness` |
| Example 2 (`delsarte`) | `delsarteAvgOp`, `delsarteShiftOp`, `delsarteAvgOp_isRegular_of_sigmaCompact`, `tendsto_delsarteAvgOp_cocompact`, `tendsto_delsarteShiftOp_cocompact`, `delsarteShiftOp_nontrivial_witness` |
| Theorem 2.11 (`th:3`) | `IsNetTendstoInfinity`, `HasCountableCofinal`, `MapsInfinityToInfinity`, `counterexample_net_singleNetLimit`, `hausdorff_net_tendsto_of_tendsto_cocompact`, `hausdorff_net_tendsto_of_ae_net_tendsto`, `hausdorff_net_tendsto_of_forall_net_tendsto`, `hausdorff_net_iff`, `hausdorff_net_forall_iff` |
| Corollary 2.12 (unnumbered $\mathbb{R}^n_{>0}$ Corollary) | `PosOrthant`, `posOrthantAffine`, `posOrthantAtTop`, `counterexample_posOrthant_cocompact`, `posOrthant_affine_isRegular`, `posOrthant_affine_isRegular_iff`, `posOrthant_affine_tendsto_iff`, `posOrthant_affine_tendsto_measurable_iff_of_nontrivial`, `posOrthant_affine_nontrivial_witness` |

## Formalization Notes

Two statements at the end of Section 2 (`ArXiv_Mirotin_Hausd_regular.tex:446–480`, `arXiv:2508.01452v1`) require minor clarifications relative to their literal wording under the paper's standing definitions. Both concrete counterexamples (proved under standard Lean axioms) and their sharp repaired formulations are formalized in Lean.

1. **Theorem 2.11 (`\label{th:3}`, `ArXiv_Mirotin_Hausd_regular.tex:446–460`, `arXiv:2508.01452v1`) — single-net limit vs. cocompact/universal-net limit:**
   - *Clarification:* Assuming $\lim_{i \in I} f(x_i) = l$ along a single directed net $(x_i)_{i \in I}$ with $x_i \to \infty$ (and countable cofinal part) does not control $f(A(u)(x_i))$, because $(A(u)(x_i))_{i \in I}$ is a different net approaching infinity in $S$ and $f$ need not converge along `cocompact S`.
   - *Counterexample (`Papers.arxiv_2508_01452.counterexample_net_singleNetLimit`):* With $S = \mathbb{R}$, $\Omega = \{*\}$, $\mu = \delta_*$, $\Phi(*, x) \equiv 1$, $A(*)(x) = x + 1$, $f(y) = \frac{1}{2}(1 + \cos(\pi y))$, and $x_k = 2k$, every standing and local hypothesis holds (including $A(*)(\infty) = \infty$, $x_k \to \infty$, and $\lim_{k \to \infty} f(x_k) = 1$), while $(\mathcal{H}_{\Phi, A, \mu} f)(x_k) = f(2k + 1) = 0 \to 0 \ne 1$.
   - *Sharp repair:* Assuming convergence along `cocompact S` (`Papers.arxiv_2508_01452.hausdorff_net_tendsto_of_tendsto_cocompact`, `Papers.arxiv_2508_01452.hausdorff_net_iff`), universal convergence across all directed nets with a countable cofinal part (`Papers.arxiv_2508_01452.hausdorff_net_tendsto_of_forall_net_tendsto`, `Papers.arxiv_2508_01452.hausdorff_net_forall_iff`), or $\mu$-a.e. convergence of $f(A(u)(x_i)) \to l$ (`Papers.arxiv_2508_01452.hausdorff_net_tendsto_of_ae_net_tendsto`) restores the equivalence.

2. **Unnumbered Corollary on $\mathbb{R}^n_{>0}$ (`ArXiv_Mirotin_Hausd_regular.tex:464–480`, `arXiv:2508.01452v1`) — subspace cocompact filter vs. ambient norm infinity:**
   - *Clarification:* Line 441 defines $x_i \to \infty$ in a topological space $S$ via the cocompact filter `cocompact S`, whereas the proof on line 477 uses the Euclidean norm bound $|A_u x| \ge \|A_u^{-1}\|^{-1}|x|$ corresponding to $|x| \to +\infty$ in ambient $\mathbb{R}^n$. Under the subspace cocompact filter `cocompact (0, +\infty)^n`, sequences approaching $0 \in \partial(0, +\infty)^n$ exit every compact subset of $(0, +\infty)^n$, while $A_u x_k + b(u) \to b(u)$ stays in a compact subset of $(0, +\infty)^n$.
   - *Counterexample (`Papers.arxiv_2508_01452.counterexample_posOrthant_cocompact`):* For every $n \ge 1$, taking $\Omega = \{*\}$, $\mu = \delta_*$, $\Phi(*, x) \equiv 1$, $A_* = I_n + J_n \in \mathrm{GL}(n, \mathbb{R})$ (entrywise positive with inverse $I_n - \frac{1}{n+1} J_n$), $b(*) = (1, \dots, 1)$, $x_k = ((k+1)^{-1}, \dots, (k+1)^{-1})$, and $f(y) = \min(1, 2\|y - (1, \dots, 1)\|_2)$ satisfies every hypothesis of the corollary with $f(y) \to 1$ along `cocompact (0, +\infty)^n`, yet $(H_{\Phi, A, \mu} f)(x_k) \to 0 \ne 1$.
   - *Sharp repair:* Interpreting $x \to +\infty$ on $\mathbb{R}^n_{>0}$ via the pullback filter `Papers.arxiv_2508_01452.posOrthantAtTop` of `cocompact ℝ^n` (equivalently $\|x\|_2 \to +\infty$ in $(0, +\infty)^n$) yields the sharp filter and sequential characterizations `Papers.arxiv_2508_01452.posOrthant_affine_isRegular`, `Papers.arxiv_2508_01452.posOrthant_affine_isRegular_iff`, `Papers.arxiv_2508_01452.posOrthant_affine_tendsto_iff`, and `Papers.arxiv_2508_01452.posOrthant_affine_tendsto_measurable_iff_of_nontrivial`.

## Source & Attribution

- **Title**: *On the regularity of generic Hausdorff-type transformations*
- **Author(s)**: A. R. Mirotin
- **Copyright**: Copyright © 2025 A. R. Mirotin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.01452 (`arXiv:2508.01452v1`); DOI: https://doi.org/10.1134/S1995080225616108; Lobachevskii J. Math, 2026, Vol. 47, No. 3, pp. 1074-1082
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
