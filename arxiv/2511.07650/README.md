# Fluid Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations (`arXiv:2511.07650v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mingrui Wang and Prakash Chakraborty, *"Fluid Limits for Time-Varying
Many-Server Loss Systems via Discontinuous Volterra Equations"* (`arXiv:2511.07650v2`, compiled
source `queue_loss_v2.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies found in the compiled source
`queue_loss_v2.tex` (`arXiv:2511.07650v2`) under its own standing
assumptions, together with compiling counterexamples and adjusted formulations in
`Papers/arxiv-2511.07650/OperationalOptimization.lean`.

### 1. Zero-Buffer Staffing Optimization: Minimum Attainment and Bisection Root (`Section 5.2.1`)

- **Source location**: `queue_loss_v2.tex` (`arXiv:2511.07650v2`),
  Section 5.2.1, lines 2317–2321.
- **Source statement**: Formulates
  $$\min c, \quad \text{such that } \inf_{t \in [0,T]} w_c(t) \geq 1-\alpha,$$
  and writes: *"Since the infimum of the acceptance probability $w$ increases as the capacity $c$
  increases, the problem admits a unique optimal solution to the above constrained optimization
  problem. Therefore we can apply standard root-finding techniques (e.g. the bisection method) to
  obtain the optimal server capacity $c^\ast$. ... and stop searching once
  $\inf_{t \in [0,T]} w_{c^\ast}(t) = 1 - \alpha$."*
- **Note**: Even under the paper's standing assumptions (`λ` bounded/integrable and smooth,
  `G` having a positive Lebesgue density on `(0, ∞)`, empty start), neither minimum attainment nor
  existence of a root to `inf w_c = 1 - α` holds in general, because the canonical acceptance
  probability `w_c(t)` can jump downward as soon as `ρ_c(t)` reaches `c`.
- **Counterexample (`zbExample_opt_no_min_no_root`)**: Take `T = 1`, constant arrival rate
  `λ ≡ 2`, unit-rate exponential service `G = expMeasure 1` (`g = exponentialPDFReal 1`), and
  blocking threshold `α = 1/5` (`1 - α = 4/5`), with `c₀ := 2(1 - exp(-1))`.
  - For every `0 < c ≤ c₀`, `ρ_c(1) = c`, so `w_c(1) = min (c/2) 1 ≤ 1 - exp(-1) < 2/3 < 4/5`.
  - For every `c > c₀`, `ρ_c(t) < c` throughout `[0, 1]`, so `w_c(t) = 1` on `[0, 1]`.
  - Hence the feasible staffing set is the open interval `(c₀, ∞)`, which has **no minimum**, and
    **no** `c > 0` satisfies either `sInf (w_c '' [0, 1]) = 4/5` or
    `essInf w_c (volume.restrict [0, 1]) = 4/5` (at `c = c₀`, pointwise `sInf = 1 - exp(-1) < 4/5`
    while `essInf = 1`).
- **Formalization**: Replace `min` by `sInf` (`zbOptimalCapacity` in
  `Papers/arxiv-2511.07650/OperationalOptimization.lean`), which equals `c₀ = 2(1 - exp(-1))` and
  is antitone in `α` (`zbOptimalCapacity_antitone`).

### 2. Joint Staffing-and-Buffer Optimization: Minimum Attainment and Fixed-`c` Root (`Section 5.2.2`)

- **Source location**: `queue_loss_v2.tex` (`arXiv:2511.07650v2`),
  Section 5.2.2, lines 2386–2390.
- **Source statement**: Formulates
  $$\min v \cdot c + (1-v) \cdot \beta, \quad \text{such that } \inf_{t \in [0,T]} w_{c,\beta}^3(t) \geq 1-\alpha,$$
  and writes: *"For each $c$, the infimum of the acceptance probability $w^3$ increases with buffer
  size $\beta$. Thus, there exists a unique $\beta_c$ such that
  $\inf_{t \in [0,T]} w^3_{c,\beta_c}(t) = 1-\alpha$."*
- **Note**: For the same regular model (`T = 1`, `λ ≡ 2`, `G = expMeasure 1`, `α = 1/5`),
  both the fixed-`c` root claim and attainment of the constrained minimum fail:
  - At fixed `c = 1`, `w^3_{1, β}(t) = 1` for `t < log 2 + β` and `1/2` for `t ≥ log 2 + β`.
    Thus `β` is feasible iff `β > 1 - log 2`, giving an open feasible set `(1 - log 2, ∞)` with
    no minimum, and **no** `β > 0` solves `sInf (w^3_{1,β} '' [0, 1]) = 4/5` or
    `essInf w^3_{1,β} (volume.restrict [0, 1]) = 4/5`.
  - For the joint problem at weight `v = 1/2`, every feasible `(c, β)` satisfies
    `β > (2 - c)(1 + log(1 - c/2))` when `0 < c < c₀` (giving cost `1/2 · (c + β) > 1 + u log u > 1 - exp(-1)`
    for `u = 1 - c/2 ≠ exp(-1)`) and `β > 0` when `c ≥ c₀` (giving cost `> 1 - exp(-1)`), while
    taking `c = c₀` and `β ↓ 0` approaches `1 - exp(-1)`. Hence the feasible cost set is
    `(1 - exp(-1), ∞)`, which has **no minimum**.
- **Formalization**: Replace `min` by `sInf` (`fbOptimalCost` in
  `Papers/arxiv-2511.07650/OperationalOptimization.lean`), proved equal to `1 - exp(-1)` on this
  example (`fbExample_opt_no_min_no_root`) and antitone in `α` (`fbOptimalCost_antitone`).

## Source & Attribution

- **Title**: *Fluid Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations*
- **Author(s)**: Mingrui Wang, Prakash Chakraborty
- **Copyright**: Copyright © 2025 Mingrui Wang, Prakash Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07650v2 (`arXiv:2511.07650v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All compiled mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries,
  numerical algorithms (Algorithms 1 and 2), Section 5.2 scaling limits and operational
  optimization problems, and the five mathematical remarks (Remarks 3.6, 3.7, 3.11, 4.5, and 4.9)
  from `queue_loss_v2.tex` are formalized. The three expository prose
  remarks (`queue_loss_v2.tex:429-431, 462-464, 2268-2270`), brief Section 5.2 prose mentions of
  piecewise-constant time-varying capacities, and external simulation plots
  (`fig:periodic-zero`–`fig:c*-b*-fin`) are non-theorem expository commentary / external plots.
- Two statement discrepancies in Section 5.2.1–5.2.2 concerning attained optimization minima and
  existence of bisection roots `inf w = 1 - α` are documented with compiling counterexamples and
  `sInf` repairs in `## Formalization Notes` and
  `Papers/arxiv-2511.07650/OperationalOptimization.lean`.
- In Proposition 3.3 / Proposition 4.2, the paper's reference to the Dvoretzky–Kiefer–Wolfowitz
  inequality for empirical survival functions with random sample size `K n / n → ρ₀` is proved
  directly from Hoeffding's inequality and quantile bracketing in
  `Papers/arxiv-2511.07650/EmpiricalSurvival.lean`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Volterra` | Sec 2.2–2.3 (Def 2.3, Lemma 2.5) | `essInfLim`, `essSupLim`, `IsDiscontinuousVolterraSol`, `sup_sub_le_grid_of_monotoneOn`, `exists_subseq_weakStar_Icc`, `integral_Ioc_mul_kernelIntegral_ibp` |
| `PointProcessQueue` | Sec 2.1 (Def 2.1, Thm 2.2) | `intensityMeasure`, `HasIntensityFunction`, `campbell_lintegral`, `isOrderlyCountingMeasure_of_isPoissonRandomMeasure`, `markedCountingMeasure` |
| `DensityLaws` | Assms 3.1, 3.3, 4.1, 4.3 shared density/modulus API | `HasDensityOnPos`, `uniformContinuous_cdf_of_nullSingleton`, `survival_conv_uniformModulus`, `survival_conv_tendstoUniformlyOn` |
| `EmpiricalSurvival` | Poisson 3rd/4th moments, Borel–Cantelli, empirical survival | `integral_sub_mean_pow_four_poissonMeasure`, `tendsto_zero_ae_of_integral_pow_four_le`, `tendsto_sup_empiricalSurvival_ae` |
| `MarkedCountingHelpers`, `MarkedMartingaleStep`, `CountingMartingale` | Dyadic predictable approximation & `L^4` BDG martingale bound | `integral_pow_four_marked_sub_intensity_le` |
| `ZeroBufferQueue`, `ZeroBufferMeasurability`, `ZeroBufferMartingale` | Sec 3.1 zero-buffer $M_t/G/c_n/c_n$ queue, decomposition, and uniform martingale convergence | `zeroBufferCount`, `zeroBufferBlocked`, `zeroBufferLeftCount`, `zeroBuffer_decomposition_ae`, `zeroBuffer_martingale_tendsto_zero_ae` |
| `ZeroBufferModel` | Prop 3.2, Prop 3.3 | `zeroBuffer_subseq_fluidLimit_empty`, `zeroBuffer_subseq_fluidLimit`, `zeroBuffer_subseq_fluidLimit_of_cap_empty` |
| `ZeroBufferVolterra` | Thm 3.4, Thm 3.5, Thm 3.8, Cors 3.9–3.10, §5.2.1 | `zeroBuffer_volterra_unique`, `zeroBuffer_volterra_exists`, `zeroBuffer_volterra_char`, `zeroBuffer_fluidLimit`, `zeroBuffer_fluidLimit_of_cap_empty`, `zeroBuffer_tendsto_departed_ae_of_cap_empty`, `zeroBuffer_tendsto_acceptProb_weak`, `zeroBuffer_tendsto_blocked_ae` |
| `FiniteBufferQueue`, `FiniteBufferPrefix`, `FiniteBufferAdaptedness`, `FiniteBufferMeasurability` | Sec 4.1–4.2 FIFO $M_t/G/c_n/(c_n+b_n)$ discrete-event state machine & measurability | `fbSrvCount`, `fbBufCount`, `fbDepCount`, `fbBlockedCount`, `fbStateAt_prefix_eq` |
| `FiniteBufferArrivals`, `FiniteBufferArrivalIntegrals`, `FiniteBufferArrivalMartingale` | Sec 4.3 arrival-side counting decomposition & compensated `L^4` BDG convergence | `finiteBuffer_arrival_compensated_tendsto_zero_ae` |
| `FiniteBufferDepStep`, `FiniteBufferDepFiltr`, `FiniteBufferDepMartingale`, `FiniteBufferDepUniform` | Sec 4.3 event-step filtration `M_r^{n,t}` martingale & uniform `X^{n,D}` convergence | `fbDepMartingale_sub_eq`, `finiteBuffer_dep_compensated_tendsto_zero_ae` |
| `FiniteBufferDecomposition`, `FiniteBufferSubseqHelpers`, `FiniteBufferModel` | Sec 4.3, Prop 4.1, Prop 4.2 | `finiteBuffer_subseq_fluidLimit_empty`, `finiteBuffer_subseq_fluidLimit`, `finiteBuffer_subseq_fluidLimit_of_cap_gen` |
| `FiniteBufferVolterraDet` | Thm 4.3, Thm 4.4, Remark 4.5 | `IsFiniteBufferVolterraSol`, `fbCanonicalZ1`, `fbCanonicalZ2`, `fbCanonicalZ3`, `finiteBuffer_volterra_unique_of_cap`, `finiteBuffer_volterra_char_of_cap`, `finiteBuffer_state4_rightExit_iff` |
| `FiniteBufferVolterra` | Thm 4.3 existence, Thm 4.6, Cors 4.7–4.8 | `finiteBuffer_volterra_exists_of_cap`, `finiteBuffer_fluidLimit`, `finiteBuffer_tendsto_acceptProb_weak`, `finiteBuffer_tendsto_blocked_ae` |
| `OperationalAlgorithms` | Remarks 3.6 & 3.7, Sec 5.1 Alg 1–2, Sec 5.2 empty-start corollaries | `zeroBuffer_rightExit_iff`, `algZeroBufferRho`, `algFiniteBufferRho`, `zeroBuffer_tendsto_acceptProb_weak_of_cap_empty`, `finiteBuffer_tendsto_acceptProb_weak_of_cap_empty` |
| `Operational` | Non-vacuity domain witness & Remarks 3.11, 4.9 | `hasDensityOnPos_expMeasure`, `lossSystem_nonvacuity_witness`, `zeroBuffer_canonical_discontinuous_continuous_lambda`, `finiteBuffer_canonical_discontinuous_continuous_lambda` |
| `OperationalOptimization` | Sec 5.2.1–5.2.2 operational optimization, formalization notes counterexamples & `sInf` repairs | `zbCanonicalW`, `zbOptimalCapacity`, `fbCanonicalW3`, `fbOptimalCost`, `zbExample_opt_no_min_no_root`, `fbExample_opt_no_min_no_root` |

## Build & Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2511_07650
```
