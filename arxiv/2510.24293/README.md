# Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked Hawkes Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk, *Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked Hawkes Processes* (`arXiv:2510.24293v1`, `BJNS-FLT-2025-arXiv.tex`).

## Formalization Notes

The notes below record minor mathematical/notational discrepancies encountered while formalizing Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk, *Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked Hawkes Processes* (`arXiv:2510.24293v1`, `BJNS-FLT-2025-arXiv.tex`).

### 1. Missing $T^{-1}$ Scaling Factor in Display `(4.18)` (Section 4.3)

- **Location**: `BJNS-FLT-2025-arXiv.tex`, Section 4.3, proof of Theorem 4.6, display `(4.18)`.
- **Printed statement**: To deduce display `(4.11)` ($T^{-1}\varphi_{\mathbb{Q}} \int_0^{Tv} \lambda(s)\,ds \to \psi(v)$ where $\psi(v) = \varphi_{\mathbb{Q}} v m (\|R\|_{L^1} + 1)$) from Lemma 3.2 (equation `(3.13)`, restated as `(4.17)`), the preprint writes
  $$\int_0^{Tv} s R(Tv - s)\,ds \longrightarrow \psi(v) \quad \text{as } T \to \infty,$$
  omitting the $T^{-1}$ scaling factor (as well as the prefactor $\varphi_{\mathbb{Q}} m$ and the linear $Tv$ term from Lemma 3.2).
- **Counterexample to the unscaled statement**: Consider the subcritical exponential kernel $f(t, x) = \frac{1}{2} e^{-t} \mathbf{1}_{[0, \infty)}(t)$ with $m = 1$, $v = 1$, and any probability measure $\mathbb{Q}$, so $\|F\|_{L^1} = \frac{1}{2} < 1$. Its resolvent on $[0, \infty)$ is $R(t) = \frac{1}{2} e^{-t/2}$ (`Papers.arxiv_2510_24293.hawkesResolvent_half_exp_eq`). Direct integration (`Papers.arxiv_2510_24293.setIntegral_Icc_mul_half_exp_resolvent_sub`) gives
  $$\int_0^T s R(T - s)\,ds = T - 2 + 2 e^{-T/2},$$
  which diverges to $+\infty$ as $T \to \infty$ (`Papers.arxiv_2510_24293.tendsto_setIntegral_Icc_mul_hawkesResolvent_half_exp_sub_atTop`).
- **Formalized statement**: Dividing by $T$ yields
  $$T^{-1} \int_0^{Tv} s R(Tv - s)\,ds \longrightarrow v \|R\|_{L^1} \quad \text{as } T \to \infty$$
  (`Papers.arxiv_2510_24293.tendsto_inv_mul_setIntegral_Icc_mul_resolvent_sub`), which together with Lemma 3.2 establishes display `(4.11)` and completes the proof of Theorem 4.6 (`Papers.arxiv_2510_24293.IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_markWeightedCount`).

### 2. Redundant Resolvent-Excitation Integrability Assumption `(4.9)` (Section 4.3)

- **Location**: `BJNS-FLT-2025-arXiv.tex`, Section 4.3, Theorem 4.6, condition `(4.9)`.
- **Observation**: Theorem 4.6 assumes both the standing mark-space square-integrability condition `(2.4)` ($\int_{\mathcal{X}} \|f(\cdot, x)\|_{L^1}^2\,\mathbb{Q}(dx) < \infty$) and
  $$\int_{\mathcal{X}} \left[\int_0^\infty \left(f(u, x) + \int_0^u R(u - r) f(r, x)\,dr\right) du\right]^2 \mathbb{Q}(dx) < \infty.$$
  Since $f \ge 0$ and $R \ge 0$, Tonelli's theorem (`Papers.arxiv_2510_24293.setIntegral_Ici_add_halfLineConv_hawkesResolvent`) shows that for every $x \in \mathcal{X}$ with $f(\cdot, x) \in L^1([0, \infty))$ (which holds $\mathbb{Q}$-almost surely under the standing boundedness and $F \in L^1([0, \infty))$ hypotheses),
  $$\int_0^\infty \left(f(u, x) + \int_0^u R(u - r) f(r, x)\,dr\right) du = (1 + \|R\|_{L^1}) \|f(\cdot, x)\|_{L^1},$$
  so condition `(4.9)` holds automatically whenever `(2.4)` holds (`Papers.arxiv_2510_24293.integrable_sq_setIntegral_Ici_add_halfLineConv_hawkesResolvent`). In `Papers.arxiv_2510_24293.IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_markWeightedCount`, condition `(4.9)` is retained explicitly as a hypothesis to preserve direct 1-to-1 correspondence with the theorem statement in `arXiv:2510.24293v1`.

## Source & Attribution

- **Title**: *Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked Hawkes Processes*
- **Author(s)**: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
- **Copyright**: Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24293 (`arXiv:2510.24293v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All definitions, auxiliary Volterra renewal and martingale estimates, and functional laws of large numbers from Sections 2–4 of `arXiv:2510.24293v1` are formalized inside `namespace Papers.arxiv_2510_24293` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Mark space and marked point processes (Section 2.1)**: An arbitrary measurable space $(\mathcal{X}, \mathbfcal{X})$ (`[MeasurableSpace 𝒳]`) serves as the mark space (with `[MeasurableSpace.CountablyGenerated 𝒳]` in the thinning fixed-point and predictable Kabanov–Itô lemmas, and `[MeasurableSingletonClass 𝒳]` for singleton-mark claims $\{x_k\}$ in Example 4.4 and Remark 4.5). A marked point process $N = ((T_n, X_n))_{n \ge 1}$ (`MarkedPointProcess Ω 𝒳`) is represented with `ENNReal`-valued jump times $T_n$ and `Option 𝒳`-valued marks (`none` serving as the external cemetery $\partial$ iff $T_n = \infty$), explosion time $T_\infty = \sup_n T_n$, integer-valued random point measure $N(dt, dx)$, and counting processes $N(t, A)$ and $N(t)$.
- **Poisson thinning representation (Section 2.3)**: Rather than assuming the thinning representation externally, the formalization builds the monotone Picard thinning operator on configuration space (`hawkesThinnedMeasureCfg`), proves its Giry measurability and strict-past history predictability (`HawkesThinningMeasurability.lean`), proves uniqueness of locally finite integer-valued fixed points (`hawkesThinnedMeasureCfg_eq_of_fixedPoint`), and derives the Kabanov–Itô first-moment and $L^2$-isometry identities (`HawkesKabanov.lean`) directly for any thinned marked Hawkes process (`IsMarkedHawkesThinning`).
- **Strengthened compound FLLN (Section 4.2)**: In Theorem 4.3, Example 4.4, and Remark 4.5, the source preprint assumes the jump sequence $(Z^A_n)$ is independent of $N$ (citing Gut 2009, Theorem 2.2). Our formalization establishes the in-probability limits unconditionally for any i.i.d. integrable sequence $(Z^A_n)$ without requiring independence from $N$.
- **Source discrepancy repair (Section 4.3)**: Display `(4.18)` in the proof of Theorem 4.6 omits the $T^{-1}$ scaling factor; see `## Formalization Notes` for details and a compiling counterexample.

## Module Overview

- `Papers/arxiv_2510_24293/VolterraKernel.lean` — Mean Hawkes kernel $F(t) = \int_{\mathcal{X}} f(t, x)\,\mathbb{Q}(dx)$, mark $L^1$ norm $H(x) = \int_0^\infty f(t, x)\,dt$, iterated convolutions $F_n$, and subcritical resolvent $R = \sum_{n \ge 1} F_n$.
- `Papers/arxiv_2510_24293/VolterraRenewal.lean` — Neumann-series convergence, Gripenberg signed resolvent equations, causal convolution associativity, unique Volterra renewal solutions, and Cauchy–Schwarz $L^2$ convolution bounds.
- `Papers/arxiv_2510_24293/ScalingAsymptotics.lean` — Uniform scaling remainders on $[0, b]$, exponential resolvent divergence witness for `(4.18)`, and the mark-fiber resolvent-excitation $L^1$ identity.
- `Papers/arxiv_2510_24293/MarkedPointProcess.lean` — Marked point processes $((T_n, X_n))_{n \ge 1}$, explosion times, integer-valued random point measures, counting processes, and sample-path right-continuity.
- `Papers/arxiv_2510_24293/MartingaleDoob.lean` — Continuous-time Doob $L^2$ maximal inequality for almost-surely right-continuous martingales and random-index SLLN transfer in probability.
- `Papers/arxiv_2510_24293/HawkesThinning.lean` — Causal Hawkes intensity and kernel, monotone Picard thinning on configuration space, and fixed-point uniqueness.
- `Papers/arxiv_2510_24293/HawkesThinningMeasurability.lean` — Giry measurability and strict-past history predictability of the Picard thinning construction.
- `Papers/arxiv_2510_24293/HawkesKabanov.lean` — `IsMarkedHawkesThinning` predicate and Kabanov–Itô first-moment and $L^2$-isometry identities.
- `Papers/arxiv_2510_24293/HawkesMeanIntensity.lean` — Uniform $L^1(\mathbb{P})$ bound $\sup_{t \ge 0} \mathbb{E}[\lambda(t)] < \infty$ and the Volterra renewal equation for $\mathbb{E}[\lambda(t)]$.
- `Papers/arxiv_2510_24293/HawkesFirstMoment.lean` — Lemma 3.1, Lemma 3.2, Lemma 3.3, and Remark 3.4.
- `Papers/arxiv_2510_24293/HawkesMartingale.lean` — Compensated counting martingale $M(t, A)$ and Doob $L^2$ maximal inequality (`(3.30)`).
- `Papers/arxiv_2510_24293/HawkesPredictableL2.lean` — Predictable stochastic integral $L^2$ bounds of Lemma 3.5.
- `Papers/arxiv_2510_24293/HawkesL2Convergence.lean` — Centered count renewal decomposition and $L^2(\mathbb{P})$ convergence of Lemma 3.6.
- `Papers/arxiv_2510_24293/FunctionalLaw.lean` — Theorem 4.1, Remark 4.2, and definitions of $C^A_t$, $\mathcal{R}_t$, and $D^\varphi_t$.
- `Papers/arxiv_2510_24293/CompoundFunctionalLaw.lean` — Theorem 4.3, Example 4.4, Remark 4.5, and Theorem 4.6.

## Correspondence with Source Preprint

| Preprint Item (`BJNS-FLT-2025-arXiv.tex`) | Lean Declaration(s) (`Papers.arxiv_2510_24293`) |
|:--- |:--- |
| Section 2.1, `(2.1)`–`(2.2)` | `MarkedPointProcess`, `MarkedPointProcess.explosionTime`, `MarkedPointProcess.pointMeasure`, `MarkedPointProcess.countNat`, `MarkedPointProcess.count` |
| Section 2.1, `(2.3)`–`(2.4)` | `hawkesIntensityOfMeasure`, `hawkesKernelOfMeasure`, `hawkesMarkL1Norm` |
| Section 2.2, `(2.6)`–`(2.8)` | `compoundMarkedCount`, `compoundHawkesSurplus`, `markWeightedCount` |
| Section 2.3, `(2.9)`–`(2.11)` | `hawkesAcceptSet`, `hawkesThinnedMeasureCfg`, `hawkesIntensityCfg`, `IsMarkedHawkesThinning` |
| Section 3, `(3.1)`–`(3.9)` | `hawkesMeanKernel`, `hawkesKernelIter`, `hawkesResolvent`, `setIntegral_Ici_hawkesResolvent`, `IsMarkedHawkesThinning.integral_hawkesIntensity_le`, `IsMarkedHawkesThinning.integral_hawkesIntensity_eq_volterra`, `IsMarkedHawkesThinning.integral_hawkesIntensity_eq_resolvent` |
| Lemma 3.1, `(3.10)` | `IsMarkedHawkesThinning.integral_count_eq_volterra` |
| Lemma 3.2, `(3.13)` | `IsMarkedHawkesThinning.integral_count_eq_resolvent` |
| Lemma 3.3, `(3.14)`–`(3.17)` | `setIntegral_Ici_mul_id_hawkesResolvent_le`, `IsMarkedHawkesThinning.tendsto_sSup_inv_mul_integral_count_sub` |
| Remark 3.4, `(3.18)` | `IsMarkedHawkesThinning.tendsto_sSup_inv_mul_integral_intensity_sub` |
| Section 3, `(3.20)` | `compensatedCount`, `IsMarkedHawkesThinning.martingale_compensatedCountCfg` |
| Lemma 3.5, `(3.22)`–`(3.23)` | `IsMarkedHawkesThinning.integral_sq_predict_meanKernel_at_le`, `IsMarkedHawkesThinning.integral_sq_predict_kernel_at_le` |
| Lemma 3.6, `(3.24)`–`(3.30)` | `centeredCount`, `hawkesInnovation`, `centeredCount_eq_innovation_add_resolvent`, `IsMarkedHawkesThinning.integral_sSup_Icc_sq_compensatedCount_le`, `IsMarkedHawkesThinning.tendsto_integral_sq_inv_mul_centeredCount` |
| Theorem 4.1 | `IsMarkedHawkesThinning.tendsto_integral_sq_inv_mul_count_sub`, `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_count_sub` |
| Remark 4.2, `(4.1)`–`(4.3)` | `hawkesInnovation_unit_eq_compensatedCount`, `IsMarkedHawkesThinning.integral_sSup_Icc_sq_centeredCount_unit_le`, `IsMarkedHawkesThinning.tendsto_integral_sSup_Icc_sq_inv_mul_centeredCount_unit`, `IsMarkedHawkesThinning.tendsto_integral_sSup_Icc_sq_inv_mul_count_unit_sub`, `IsMarkedHawkesThinning.tendsto_sSup_Icc_integral_sq_inv_mul_count_unit_sub` |
| Theorem 4.3 | `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_compoundMarkedCount` |
| Example 4.4, `(4.4)`–`(4.5)` | `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_compoundHawkesSurplus` |
| Remark 4.5, `(4.6)`–`(4.8)` | `integral_hawkesMarkL1Norm_eq_setIntegral_Ici_hawkesMeanKernel`, `one_add_setIntegral_Ici_hawkesResolvent`, `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_compoundHawkesSurplus_markIndependent` |
| Theorem 4.6, `(4.9)`–`(4.10)` | `integrable_sq_setIntegral_Ici_add_halfLineConv_hawkesResolvent`, `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_markWeightedCount` |
