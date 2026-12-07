# Formalization of *Polling on a circle with non-uniform batch arrivals* (`arXiv:2503.04448`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing, *Polling on a circle with non-uniform batch arrivals* (`arXiv:2503.04448`, dated 2025-03-06).

## Formalization Notes

All references below are to `main.tex` from Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing, *Polling on a circle with non-uniform batch arrivals* (`arXiv:2503.04448`, dated 2025-03-06). Every discrepancy documented here is proved using genuine `PollingCircle` instances satisfying all standing hypotheses of the paper, proved under standard Lean axioms.

### 1. Section 4.3, Examples 1 and 2 (`main.tex`, lines 698, 705–706)

- **Printed statement**: Specializing Proposition 7 to single-customer batches ($K \equiv 1$), Example 1 (uniform density $\pi \equiv 1$, line 698) and Example 2 (power density $\pi(x) = n x^{n-1}$, lines 705–706) omit a factor of $\rho$ from the numerator of the third term (the factor $\rho \mathbb{E}[B^2]/((1-\rho)\mathbb{E}[B])$ in $f_{B^R}$ multiplies $\rho \pi(y)/(\rho\pi(y) + 1 - \rho)$, yielding $\rho^2$ in the uniform numerator and $\rho$ in the power-law numerator factor).
- **Amended formalization**: `Papers/arxiv-2503.04448/ExhaustiveFPE.lean` (`PollingCircle.fSolution_eq_of_batchLaw_dirac_one_of_pi_eq_one`, `PollingCircle.fSolution_eq_of_batchLaw_dirac_one_of_pi_eq_power`, and `power_single_formula_one_eq_uniform_formula`).
- **Counterexamples**:
  - `uniform_single_printed_formula_counterexample` and `exists_pollingCircle_uniform_single_counterexample` (`ExhaustiveFPE.lean`): for $\alpha = 1$, $\lambda = 1/2$, $K \equiv 1$, $B \equiv 1$, $\pi \equiv 1$ ($\rho = 1/2$), the unique `InCPi` fixed-point solution evaluates at $(0, 1/2)$ to $3/4$, whereas the printed formula gives $7/8$ and fails `IsFPESolution`.
  - `power_two_printed_formula_counterexample` and `exists_pollingCircle_power_two_counterexample` (`ExhaustiveFPE.lean`): for $n = 2$ ($\pi(u) = 2u$), $\alpha = 1$, $\lambda = 1/2$, $K \equiv 1$, $B \equiv 1$, the unique solution at $(1/4, 3/4)$ equals $2/5$, whereas the printed formula gives $19/40$ and fails `IsFPESolution`.

### 2. Section 6, Theorem 10 and Appendix B (`main.tex`, lines 886 and 1812)

- **Printed statement**: In the middle spread integral of $\mathbb{E}[D_K]$ (Theorem 10 at line 886 and its Appendix B counterpart at line 1812), the factor multiplying $\exp(\rho \int_{\xi=z}^1 \pi(\xi)\,\mathrm{d}\xi)$ is printed as $\rho \int_{\omega=z}^1 \pi(z)\,\mathrm{d}\omega$ rather than $\rho \int_{\omega=z}^1 \pi(\omega)\,\mathrm{d}\omega$ (cf. Appendix B, lines 1625–1626 and 1801–1802 / `DeliveryBranching.lean`).
- **Amended formalization**: `Papers/arxiv-2503.04448/TimeToDelivery.lean` (`PollingCircle.deliverySpreadTerm` and `PollingCircle.meanEXDelivery_eq`).
- **Counterexamples**: `PollingCircle.printedDeliveryFormula_sub_meanEXDelivery_eq`, `quadraticBatchCircle_meanEXDelivery_lt_printed`, `quadraticBatchCircle_meanEXDelivery_ne_printed`, and `exists_pollingCircle_thm_del_printed_counterexample` (`TimeToDelivery.lean`) prove exact integral separation on `quadraticBatchCircle` ($\pi(x) = 3x^2$, $K \in \{1, 2\}$, $B \in \{1, 2\}$), where `meanEXDelivery < printedDeliveryFormula`.

### 3. Section 7.2, Light-Traffic Auxiliary Remark (`main.tex`, line 934)

- **Printed statement**: Prose states $\mathbb{E}[T(x, y)] = d(x, y) + O(\lambda)$ as $\lambda \downarrow 0$, dropping the full-circle travel time $\alpha$ from Lemma 6 (cf. line 948 where $\alpha d(u, y)$ appears).
- **Amended formalization**: `Papers/arxiv-2503.04448/AsymptoticLightTraffic.lean` (`PollingCircle.tendsto_lightTraffic_expectedT`, establishing $\mathbb{E}[T(x, y)] \to \alpha d(x, y)$).
- **Counterexample**: `exists_pollingCircle_lightTraffic_expectedT_ne_circleDist` (`AsymptoticLightTraffic.lean`) constructs a `PollingCircle` with $\alpha = 2$ for which $\lim_{\lambda \downarrow 0} \mathbb{E}[T(0, 1/2)] = 1 \ne 1/2 = d(0, 1/2)$.

### 4. Section 7.2, Light-Traffic Comparison Remark (`main.tex`, line 999)

- **Printed statement**: Prose following Theorem 12 states that the light-traffic limit of $\mathbb{E}[D_{\mathrm{EX}}]$ equals that of $\mathbb{E}[S^B_{\mathrm{GG}}]$, and infers from $S^B \le D$ that exhaustive service is preferred in light traffic. While the two limits coincide for uniform or reflection-symmetric $\pi$, they replace $\int_0^1 \tilde{K}(\Pi(x))\,\mathrm{d}x$ (globally gated) with $\int_0^1 \tilde{K}(\int_u^1 \pi(x)\,\mathrm{d}x)\,\mathrm{d}u$ (exhaustive) and differ for general $\pi$. (The preference $\mathbb{E}[S^B_{\mathrm{EX}}] \le \mathbb{E}[S^B_{\mathrm{GG}}]$ in light traffic still holds via the light-traffic comparison remark, `main.tex` line 1006, rather than via $\mathbb{E}[D_{\mathrm{EX}}] = \mathbb{E}[S^B_{\mathrm{GG}}]$.)
- **Amended formalization**: `Papers/arxiv-2503.04448/AsymptoticLightTraffic.lean` (`PollingCircle.tendsto_lightTraffic_meanGGBatchSojourn`) and `Papers/arxiv-2503.04448/LightTrafficPerformance.lean` (`PollingCircle.tendsto_lightTraffic_meanEXDelivery`, `PollingCircle.tendsto_lightTraffic_meanGGBatchSojourn_sub_meanEXBatchSojourn`).
- **Counterexamples**:
  - `quadraticBatchCircle_lightTraffic_delivery_ne_GG_batchSojourn` (`LightTrafficPerformance.lean`): on `quadraticBatchCircle` ($\pi(x) = 3x^2$), $\lim_{\lambda \downarrow 0} \mathbb{E}[D_{\mathrm{EX}}] = 171/56 \ne 199/56 = \lim_{\lambda \downarrow 0} \mathbb{E}[S^B_{\mathrm{GG}}]$.
  - `exists_pollingCircle_lightTraffic_delivery_gt_GG_batchSojourn` (`LightTrafficPerformance.lean`): for $\pi(x) = 2(1 - x)$, $K \equiv 1$, $B \equiv 1$, $\alpha = 1$, $\lim_{\lambda \downarrow 0} \mathbb{E}[D_{\mathrm{EX}}] = 13/6 > 11/6 = \lim_{\lambda \downarrow 0} \mathbb{E}[S^B_{\mathrm{GG}}]$, disproving both the equality and the $S^B \le D$ dominance deduction.

### 5. Section 7.2, Corollary 4 (`main.tex`, lines 1097–1099)

- **Printed statement**: Under heavy-traffic scaling $\lambda \uparrow \lambda_{\mathrm{crit}} = (\mathbb{E}[K]\mathbb{E}[B])^{-1}$, the printed formula for $\lim_{\rho \uparrow 1}(1 - \rho) f(x, y)$ retains $\lambda \mathbb{E}[K]$ at the initial subcritical rate $\lambda$ instead of evaluating at $\lambda_{\mathrm{crit}} \mathbb{E}[K] = 1/\mathbb{E}[B]$, and relies on the derivation condition $\pi(y) > 0$ (line 1027) when dividing by $\rho \pi(y) + 1 - \rho \to \pi(y)$.
- **Amended formalization**: `Papers/arxiv-2503.04448/HeavyTrafficSpread.lean`:
  - `PollingCircle.tendsto_heavyTraffic_serverDensity_mul_fSolution`: unconditional limit for $(1 - \rho)[\rho \pi(y) + 1 - \rho] f(x, y)$ valid for all $x, y \in [0, 1]$;
  - `PollingCircle.tendsto_heavyTraffic_fSolution_eq_inv` and `PollingCircle.tendsto_heavyTraffic_fSolution`: limit of $(1 - \rho) f(x, y)$ using $\lambda_{\mathrm{crit}}\mathbb{E}[K] = 1/\mathbb{E}[B]$ whenever $\pi(y) > 0$;
  - `PollingCircle.tendsto_heavyTraffic_fSolution_of_pi_eq_zero`: boundary limit when $\pi(y) = 0$.
- **Counterexamples**: `cor_heavytrafficf_subcritical_lam_counterexample` ($1/2 \ne 1$ for uniform $K \equiv 1, B \equiv 1$ at $\lambda = 1/2$) and `cor_heavytrafficf_pi_zero_counterexample` ($3/4 \ne 3/2$ at $y = 0$ for $\pi(u) = 2u$) in `HeavyTrafficSpread.lean`.

### 6. Section 7.2, Heavy-Traffic Comparison Remark (`main.tex`, line 1193)

- **Printed statement**: In the heavy-traffic comparison for the mean time to delivery, line 1193 prints extraneous factors of `2` in the denominators of $\frac{\mathbb{E}[B^2]}{2\mathbb{E}[B]} + \frac{\mathbb{E}[B]\mathbb{E}[K(K-1)]}{2\mathbb{E}[K]}$ multiplying $(1/4 - \mathbb{E}[K/(K+1)])$. Subtracting Theorem 14 (`main.tex` line 1109) from the globally gated limit (`main.tex` line 926) yields $\frac{3}{4} - (\mathbb{E}[\frac{K}{K+1}] + \frac{1}{2}) = \frac{1}{4} - \mathbb{E}[\frac{K}{K+1}]$ on the unhalved $\mathbb{E}[B^2]/\mathbb{E}[B] + \mathbb{E}[B]\mathbb{E}[K(K-1)]/\mathbb{E}[K]$ coefficient.
- **Amended formalization**: `Papers/arxiv-2503.04448/AsymptoticHeavyTraffic.lean` (`PollingCircle.tendsto_heavyTraffic_meanGGDelivery_sub_meanEXDelivery`).
- **Counterexamples**: `PollingCircle.heavyTraffic_delivery_diff_lt_printed` and `PollingCircle.not_tendsto_heavyTraffic_printedHeavyCompDeliveryDiff` (`AsymptoticHeavyTraffic.lean`) prove that the printed value strictly exceeds the true limit on **every** `PollingCircle` (since $K \ge 1$ a.s. implies $\mathbb{E}[K/(K+1)] \ge 1/2 > 1/4$ and $\mathbb{E}[B^2] > 0$), specialized to $1/4 < 3/8$ in `uniformSingleCircle_heavyTraffic_delivery_diff` and `exists_pollingCircle_rem_heavy_comp_printed_counterexample`.

### 7. Appendix C.1, Lemma 17 and Proposition 18 (`main.tex`, lines 2268–2287 and 2378–2389)

- **Printed statement**:
  1. In Lemma 17, the first-coordinate difference bound (`main.tex`, lines 2270–2276) takes $\sup_{v \in [x, y]} |b(x, v) - b(u, v)|$ on line 2275 (which vanishes identically as $\sup \emptyset = 0$ when $y < x \le u$) instead of the $[0, 1]$-slice supremum `supDiffFirst` $= \sup_{v \in [0, 1]} |b(x, v) - b(u, v)|$, and omits the circular arc-crossing guard $y \notin [x, u)$; the second-coordinate difference bound (`main.tex`, lines 2279–2287, which already uses $\sup_{v \in [0, 1]} |b(u, v) - b(y, v)|$ and pointwise $|b(x, y) - b(x, u)|$) omits the circular arc-crossing guard $x \notin (y, u]$.
  2. In Proposition 18, line 2380 states the left-hand side as the global supremum norm $\|g^* - g_n\|_\infty$ over $[0, 1]^2$ rather than the grid-point error $|g^*(i/N, j/N) - g_n(i/N, j/N)|$ (whereas the right-hand side vanishes wherever $\pi(j/N) = 0$); line 2381 duplicates a factor of $\rho$ in the middle numerator, $2\rho\pi(j/N)\epsilon \cdot \frac{\rho}{N}\sum_{m=0}^{N-1}\pi(m/N)$, instead of $2\rho\pi(j/N)\epsilon \cdot \frac{1}{N}\sum_{m=0}^{N-1}\pi(m/N)$; and line 2387 multiplies the third term of $\epsilon$, $\frac{4\rho^2(1+\rho)}{1-\rho}\|b\|_\infty \sum_{m=0}^{N-1}\int_{m/N}^{(m+1)/N}|\pi(m/N)-\pi(u)|\,\mathrm{d}u$, by a spurious factor $1/N$.
- **Amended formalization**: `Papers/arxiv-2503.04448/NumericalError.lean` (`PollingCircle.abs_picardLimit_sub_first_le`, `PollingCircle.abs_picardLimit_sub_second_le`, `PollingCircle.riemannErrorEps`, `PollingCircle.abs_picardLimit_sub_discPicardLimit_le`, and `PollingCircle.abs_picardLimit_sub_discPicardIter_le`).
- **Counterexamples**: `Papers/arxiv-2503.04448/NumericalErrorCounterexamples.lean` (`counterexample_bounddiffxg_interior`, `counterexample_bounddiffxg_empty_Icc`, `counterexample_bounddiffyg_interior`, `counterexample_prop_error_global_supnorm`, `counterexample_prop_error_spurious_rho`, and `counterexample_prop_error_spurious_invN`).

## Source & Attribution

- **Title**: *Polling on a circle with non-uniform batch arrivals*
- **Author(s)**: Tim Engels, Ivo Adan, Onno Boxma, Jacques Resing
- **Copyright**: Copyright © 2025 Tim Engels, Ivo Adan, Onno Boxma, Jacques Resing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04448v1 (`arXiv:2503.04448v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All model definitions (Section 2), globally gated Laplace–Stieltjes transforms, cycle moments, means, and policy comparisons (Section 3), exhaustive branching processes, Little's law integral equations, Picard existence/uniqueness, analytical splitting, and single-arrival closed forms (Section 4), exhaustive mean batch sojourn time and mean time to delivery (Sections 5–6, Appendices A–B), light- and heavy-traffic asymptotics and uniform-coupling estimates (Section 7), and discretization convergence and error bounds (Appendix C, D) are formalized in `Papers/arxiv-2503.04448/`.
- **Statement discrepancies**: Minor statement discrepancies found in the preprint during formalization are documented with amended statements and concrete counterexamples in `## Formalization Notes`.
- **Simulation plots**: Section 8 presents numerical case studies and simulation plots (`Figures 2–11`) rather than formal mathematical theorems; those empirical plots are outside the theorem scope, while the underlying arrival densities (`uniformSingleCircle`, `quadraticBatchCircle`, `powerDensityCircle`, `shiftedUniformCircle`, `betaDensityCircle`) are instantiated as non-degenerate `PollingCircle` parameters in `Witnesses.lean`.

## Module Map (`Papers.arxiv_2503_04448`)

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| `CircleCalculus.lean` | Preliminaries | Circular arc integral `circleIntegral`, circular distance `circleDist`, circular Fubini identities |
| `CircleTransforms.lean` | Preliminaries | Circular probability-integral change of variables and 2D Fubini kernel identities |
| `Defs.lean` | §2, §4.2 | `PollingCircle` carrier, moments, load `rho`, `serverDensity`, `arrivalCDF`, `InCPi`, `IsFPESolution` |
| `ModelTransforms.lean` | §2–§3 | Batch-size PGF `pgfK`, derivatives `pgfKDeriv`/`pgfKDeriv2`, service LST `lstB`, moment identities |
| `FPEBalance.lean` | App D (Lemma 20), §2 | Integral balance law (Lemma 20) and sharpness of subcritical stability `rho < 1` |
| `Witnesses.lean` | §4.3, §8 | Non-degenerate `PollingCircle` witnesses (`uniformSingleCircle`, `quadraticBatchCircle`, `powerDensityCircle`, `shiftedUniformCircle`, `betaDensityCircle`) |
| `WorkLaws.lean` | §3 | Service-time convolution powers, batch-work laws, thinned compound Poisson arrival work laws |
| `BatchLocation.lean` | §3 | Batch maximum-location measure `maxLocationMeasure`, joint measure `batchMaxJointMeasure`, density |
| `GloballyGatedCycle.lean` | §3 | Markov cycle kernel `ggCycleKernel`, cycle LST `ggCycleLST`, stationary `cycleLaw`, `meanCycle`, `secondCycle` |
| `CycleRenewal.lean` | §3 (Eq. (4)) | Size-biased cycle renewal and joint stationary age–residual law |
| `GloballyGatedPerformance.lean` | §3 (Thms 1–2, Cors 1–2, Rems 1–3) | Globally gated `D` and `S^B` laws, LSTs, exact means, spatial invariance, comparison identities |
| `ExhaustiveWaiting.lean` | §4.1–§4.2 (Lemmas 3, 5, 6) | FCFS queue-length coupling, branching waiting times `expectedS`, `expectedSR`, `expectedT`, `condWait`, general Little's law equivalence |
| `ExhaustivePicard.lean` | §4.3, §4.4 (Lemma 8, Cor 3) | Bounded measurable space `BddMeasIcc2`, analytical Picard contraction `picardLimit`, stopping bounds, `bK`, `gKSolution`, `fKSolution` |
| `NumericalConvergence.lean` | App C (Lemmas 15–16) | Discretized left-Riemann Picard algorithm `discPicardIter`, convergence and stopping error |
| `ExhaustiveFPE.lean` | §4.2 (Prop 4), §4.3 (Prop 7, Ex 1–2) | Analytical splitting `fSolution = fAlpha + fBR + fKSolution`, existence-uniqueness in `InCPi`, spatial invariance of `expectedQueueLength`, repaired single-arrival examples & counterexamples |
| `DeliveryBranching.lean` | App B (Prop B.1, Lemma B.1) | Trimmed delivery branching expectations `expectedSD`, `expectedSDR`, `expectedTD`, `condDelivery`, `expectedDeliveryOfSpread` |
| `BatchSojourn.lean` | §5 (Thm 9), App A, App C.2 | Deconditioned mean batch sojourn time `meanEXBatchSojourn_eq`, $\alpha$-term simplification, surrogate sensitivity bound |
| `TimeToDelivery.lean` | §6 (Thm 10), App B | Repaired mean time to delivery `meanEXDelivery_eq`, printed discrepancy and `quadraticBatchCircle` counterexample |
| `NumericalError.lean` | App C.1 (Lemma 17, Prop 18) | Repaired slice continuity bounds on `picardLimit` and left-Riemann discretization error bounds |
| `NumericalErrorCounterexamples.lean` | App C.1 | Genuine `PollingCircle` counterexamples for unguarded Lemma 17 and Proposition 18 claims |
| `HeavyTrafficSpread.lean` | §7.1 (heavy), §7.2 (Lemma 13, Cor 4) | Rate-scaling API (`critLam`, `withRate`), GG heavy-traffic limits, uniform coupling bound, repaired Corollary 4 & counterexamples |
| `AsymptoticLightTraffic.lean` | §7.1 (light), §7.2 (Prop 11, Ex 3) | GG light-traffic limits, auxiliary limits (`E[L]`, `E[S]`, `E[T]`), normalized spread limits, `main.tex:934` counterexample |
| `LightTrafficPerformance.lean` | §7.2 (Thm 12) | Exhaustive light-traffic `E[S^B]` and `E[D]`, GG-vs-exhaustive light-traffic comparisons, `main.tex:999` counterexamples |
| `AsymptoticHeavyTraffic.lean` | §7.2 (Thm 14) | Unconditional heavy-traffic limits for exhaustive `E[S^B]` and `E[D]`, repaired heavy-traffic comparison & counterexamples |

The top-level entry point [Papers/arxiv-2503.04448.lean](Papers/arxiv_2503_04448/) publicly re-exports all 24 modules above.
