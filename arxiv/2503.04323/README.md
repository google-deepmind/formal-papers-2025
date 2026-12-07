# Fredholm Approach to Nonlinear Propagator Models (`arXiv:2503.04323v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, analytical infrastructure, theorems, propositions, lemmas, corollaries, and model specifications from *Fredholm Approach to Nonlinear Propagator Models* (`arXiv:2503.04323v1`), placed entirely inside `namespace Papers.arxiv_2503_04323`.

## Formalization Notes

The notes below record formalization notes regarding statement discrepancies discovered while formalizing
*Fredholm Approach to Nonlinear Propagator Models* (`arXiv:2503.04323v1`, compiled source:
`Nonlinear_Impact_paper.tex`).

### 1. Section 9 A Priori Estimate (Lemma 9.1)

* **Source location**: Section 9 (`Nonlinear_Impact_paper.tex`), Lemma 9.1 (lines 1575–1606), specifically `(9.1)` (lines 1581–1586), `(9.3)` (lines 1593–1597), `(9.5)` (lines 1603–1605), and proof line 1673.
* **Note**:
  In the proof at line 1673, the pathwise `L²([0, T])` norm of `(𝐇_{φ,ϱ} + 𝐇_{φ,ϱ}^*) û` is bounded `ℙ`-almost surely by `2 √(T C_H) ‖û‖_{L²([0, T])}`, treating the progressive Hilbert adjoint `𝐇_{φ,ϱ}^*` as if it were pathwise rather than taking conditional expectations `𝔼_t[|û_r|]` (`r > t`). While the forward Volterra operator satisfies `‖𝐇_{φ,ϱ} û(ω)‖_{L²([0, T])} ≤ √(T C_H) ‖û(ω)‖_{L²([0, T])}` pathwise, the backward operator `(𝐇_{φ,ϱ}^* û)_t = ∫_t^T H_{φ,ϱ}(s, t) 𝔼_t[û_s] ds` couples paths `ω` across `Ω` through `𝔼_t[·]`. Consequently, `√(C_H^*)` is omitted from the third term of `(9.3)` (giving `‖h'‖_∞ √(C_G^*)` in place of `√(C_H^*) + ‖h'‖_∞ √(C_G^*)`), and `√(T C_H^*)` is omitted from `(9.5)` and `(9.1)`.
* **Formalized counterexample**:
  `Papers.arxiv_2503_04323.counterexample_unamended_apriori_lemma` (`Papers/arxiv-2503.04323/AprioriCounterexample.lean`) constructs an explicit two-state filtered probability space `(Bool, P, ℱ)` (`P {false} = P {true} = 1 / 2`, right-continuous and `P`-complete filtration `ℱ_t = ⊥` for `t < 1 / 2` and `⊤` for `t ≥ 1 / 2`) with `T = 1`, `X₀ = 1`, `γ = 3`, `φ = 0`, `ϱ = 1`, `G = 0`, `g = 0`, and smooth nonnegative strictly sublinear admissible impact `h(x) = x² / (1 + x²)`. All standing assumptions and the unamended slippage bound `(9.1)` hold (`C_H = C_H^* = 1`, `C_G = C_G^* = 0`, `C̃_{H,G} = 1`, unamended denominator `C̃_γ = 3 - 2 = 1 > 0`). The unique optimal control and nonlinear Fredholm solution `û` satisfies `‖û(false)‖_{L²([0, 1])} = 5 / 7 > 0`, whereas the unamended right-hand side of `(9.3)` vanishes at `ω = false` (`P {false} = 1 / 2`).
* **Amended statement and downstream validity**:
  Bounding `(𝐇_{φ,ϱ}^* |û|)_t ≤ √(C_H^*) ‖m^{(t)}‖_{L²([0, T])}` alongside `(𝐆^* |û|)_t ≤ √(C_G^*) ‖m^{(t)}‖_{L²([0, T])}` replaces `‖h'‖_∞ √(C_G^*)` in `(9.3)` and `(9.5)` by `D_{H,G}^* := √(C_H^*) + ‖h'‖_∞ √(C_G^*)` (`aprioriDualConst` and `aprioriDenomConst` in `AprioriHelpers.lean`). This amended estimate is proved in `Papers.arxiv_2503_04323.ae_pathL2Norm_le_of_isFredholmSolution` (`Papers/arxiv-2503.04323/AprioriEstimates.lean`). Corollary 9.2 (`memProgLinftyL2_of_isFredholmSolution`), Remark 2.14 (`memProgL4L2_of_isFredholmSolution`), and Theorem 2.11 (`existsUnique_optimalStrategy_beyond_monotonicity`) all remain valid as stated for sufficiently large `γ`.

## Source & Attribution

- **Title**: *Fredholm Approach to Nonlinear Propagator Models*
- **Author(s)**: Eduardo Abi Jaber, Alessandro Bondi, Nathan De Carvalho, Eyal Neuman, Sturmius Tuschmann
- **Copyright**: Copyright © 2025 Eduardo Abi Jaber, Alessandro Bondi, Nathan De Carvalho, Eyal Neuman, Sturmius Tuschmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04323 (`arXiv:2503.04323v1`); arXiv q-fin.MF (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Mathematical coverage vs. empirical plots**: All compiled mathematical definitions, propositions, lemmas, theorems, and corollaries in Sections 1–9 of `arXiv:2503.04323v1` are formalized, including the Section 3 mathematical definitions (`fredholmResidualSq`, `impactSpec`, `expKernel`, `sumExpKernel`, `shiftedFracKernel`, Proposition 3.1, Remark 3.2, and exact fractional approximation loss `(3.20)`). Empirical simulation experiments, LSMC/Nyström numerical tables, and Figures 1–9 in Sections 3.1, 3.3, 3.4, and Appendix A are empirical illustrations rather than mathematical theorems and are out of scope.
* **Notational scope (Definition 2.3)**: `arXiv:2503.04323v1` (line 388) prints `h : ℝ ↦ ℝ_+` in Definition 2.3 before immediately writing `|h(x)|` (line 393), specializing to `h(x) = x` (Remark 2.5), defining odd `h_{x₀, c}` (Proposition 3.1), and stating Lemma 4.2 for `h : ℝ → ℝ`. The formalization models impact functions as `h : ℝ → ℝ` throughout.
* **Section 9 statement discrepancy**: Lemma 9.1 (`(9.3)`) in `arXiv:2503.04323v1` omits a `√(C_H^*)` factor from the adjoint penalty constant; see `## Formalization Notes` and [`AprioriCounterexample.lean`](Papers/arxiv_2503_04323/AprioriCounterexample.lean) for a genuine two-state filtered counterexample and [`AprioriEstimates.lean`](Papers/arxiv_2503_04323/AprioriEstimates.lean) for the repaired sharp bound. Downstream Corollary 9.2, Remark 2.14, and Theorem 2.11 hold unchanged for sufficiently large `γ`.
* **Non-vacuity**: [`NonmonotoneExistence.lean`](Papers/arxiv_2503_04323/NonmonotoneExistence.lean) verifies joint satisfiability of the hypotheses of Theorems 2.6, 2.10, 2.11 and Propositions 2.13, 2.15, 2.16 on a non-degenerate two-state filtered probability space with strictly positive slippage, nonzero signals, and nonzero optimal controls.

## Paper Results Map

| Compiled Paper Item | Lean Declaration(s) | Module |
| --- | --- | --- |
| Section 2 progressive spaces `ℒᵖ`, `ℒ^∞`, `ℒ⁴` | `ProgLp`, `ProgL2`, `MemProgLinftyL2`, `MemProgL4L2`, `ae_time_progCondExp_ae_eq_condExp` | `ProgressiveSpace.lean` |
| Definition 2.1, `𝐆`, `𝐆^*`, PSD | `IsAdmissibleKernel`, `IsAdmissibleDualKernel`, `volterraOp`, `volterraAdjoint`, `IsPosSemidefKernel` | `VolterraOperators.lean` |
| Definition 2.3, `𝒥`, `𝐀`, eq. `(2.18)` | `IsAdmissibleImpact`, `rawGainFunctional_eq_gainFunctional`, `nonlinearOp`, `IsOptimalStrategy`, `IsFredholmSolution` | `Defs.lean` |
| Theorem 2.6, Remark 2.5 | `existsUnique_optimalStrategy_mainNonlinear`, `existsUnique_optimalStrategy_of_isMonotoneOp`, `isMonotoneOp_id_iff_isPosSemidefKernel` | `Optimality.lean`, `Defs.lean` |
| Theorem 4.1, Lemma 4.2, Lemma 4.3 | `existsUnique_isMaxOn_univ_of_strongConcaveOn`, `hasGateauxDerivAt_gainFunctional`, `strongConcaveOn_gainFunctional_of_isMonotoneOp` | `Optimality.lean` |
| Lemma 6.1 | `isNormCoercive_neg_gainFunctional_of_strictSublinear`, `coercive_neg_gainFunctional` | `Optimality.lean` |
| Lemma 6.2 | `isWeakSeqLowerSemicontinuous_neg_gainFunctional_of_eq_top`, `neg_gainFunctional_le_liminf_of_tendsto_toWeakSpace` | `WeakContinuity.lean` |
| Examples (`expKernel`, `sumExpKernel`, `shiftedFracKernel`), Remark 5.1, eq. `(3.20)` | `isPosSemidefKernel_expKernel`, `not_multiExpMonotoneCond_id_two`, `integral_sq_shiftedFracLag_sub_sumExpLag` | `KernelExamples.lean` |
| Proposition 2.8, Remark 2.9 (eq. `(2.20)`) | `inner_nonlinearOp_expKernel_sub_eq`, `isMonotoneOp_expKernel`, `monotone_mul_deriv_iff_arrowPrattRatio_le_one` | `ExponentialMonotonicity.lean` |
| Section 3.2 `h_{x₀, c}`, Proposition 3.1, Remark 3.2 | `impactSpec`, `impactSpec_odd_concaveOn_hasBoundedDeriv_and_arrowPrattRatio`, `isMonotoneOp_expKernel_impactSpec`, `impactSpec_one`, `impactSpec_one_half` | `ExponentialMonotonicity.lean` |
| Proposition 2.16 | `linearFredholmEquiv`, `schemeIter`, `norm_schemeIter_sub_le`, `tendsto_schemeIter_of_ratio_lt` | `IterativeScheme.lean` |
| Proposition 2.13, Proposition 2.15 | `stability_optimalStrategy_kernel`, `tendsto_iSup_gainFunctional_of_tendsto_signals` | `Stability.lean` |
| Lemma 9.1, Corollary 9.2, Remark 2.14 | `counterexample_unamended_apriori_lemma`, `ae_pathL2Norm_le_of_isFredholmSolution`, `memProgLinftyL2_of_isFredholmSolution`, `memProgL4L2_of_isFredholmSolution` | `AprioriCounterexample.lean`, `AprioriEstimates.lean` |
| Theorem 2.10, Theorem 2.11 | `exists_optimalStrategy_and_isFredholmSolution_beyond_monotonicity`, `existsUnique_optimalStrategy_beyond_monotonicity` | `NonmonotoneExistence.lean` |
| Joint non-vacuity checks | `nonvacuity_mainNonlinear`, `nonvacuity_existence_beyond_monotonicity`, `nonvacuity_existenceUnique_beyond_monotonicity`, `nonvacuity_stability_kernel`, `nonvacuity_stability_signals` | `NonmonotoneExistence.lean` |

## Module Structure

* [`../arxiv-2503.04323.lean`](Papers/arxiv_2503_04323/) — Umbrella module re-exporting all 14 submodules.
* [`ProgressiveSpace.lean`](Papers/arxiv_2503_04323/ProgressiveSpace.lean) — Progressive `σ`-algebra, `ProgLp` / `ProgL2`, `ℒ^∞` / `ℒ⁴` spaces, and slicewise conditional expectation theorem.
* [`VolterraOperators.lean`](Papers/arxiv_2503_04323/VolterraOperators.lean) — Admissible Volterra kernels, forward operator `𝐆`, progressive adjoint `𝐆^*`, and positive semi-definiteness.
* [`Defs.lean`](Papers/arxiv_2503_04323/Defs.lean) — Inventory dynamics, distortion process, impact admissibility, `𝒥(u)` equivalence, `𝐀`, soft penalty kernel `H_{φ,ϱ}`, optimality, and Fredholm equation.
* [`Optimality.lean`](Papers/arxiv_2503_04323/Optimality.lean) — Gâteaux differentiability of `𝒥`, strong concavity under monotone `𝐀`, coercivity, and Theorem 2.6.
* [`KernelExamples.lean`](Papers/arxiv_2503_04323/KernelExamples.lean) — Exponential, multi-exponential, and shifted fractional kernels, monotonicity countercheck, and `(3.20)` Gamma loss.
* [`WeakContinuity.lean`](Papers/arxiv_2503_04323/WeakContinuity.lean) — Sequential weak lower semicontinuity of `-𝒥` on countable discrete probability spaces.
* [`IterativeScheme.lean`](Papers/arxiv_2503_04323/IterativeScheme.lean) — Shifted Fredholm operator, Lax–Milgram solver, contraction scheme convergence, and uniqueness by-product.
* [`ExponentialMonotonicity.lean`](Papers/arxiv_2503_04323/ExponentialMonotonicity.lean) — Single-exponential integration by parts, Arrow–Pratt monotonicity criterion, and specification `h_{x₀, c}`.
* [`Stability.lean`](Papers/arxiv_2503_04323/Stability.lean) — `ℒ²`-stability in the kernel `G` and optimal-value continuity in `(α, g)`.
* [`AprioriHelpers.lean`](Papers/arxiv_2503_04323/AprioriHelpers.lean) — Amended Section 9 constants, deterministic Volterra path bounds, and conditional-expectation measurability helpers.
* [`AprioriCounterexample.lean`](Papers/arxiv_2503_04323/AprioriCounterexample.lean) — Counterexample proving unamended `(9.3)` fails on a two-state filtered probability space.
* [`AprioriPointwise.lean`](Papers/arxiv_2503_04323/AprioriPointwise.lean) — Pointwise adjoint bounds and future-tail `m^{(t)}` `L²` estimates.
* [`AprioriEstimates.lean`](Papers/arxiv_2503_04323/AprioriEstimates.lean) — Amended Lemma 9.1, Corollary 9.2 (`ℒ^∞` regularity), uniform large-`γ` bound, and Remark 2.14 (`ℒ⁴` regularity).
* [`NonmonotoneExistence.lean`](Papers/arxiv_2503_04323/NonmonotoneExistence.lean) — Theorems 2.10 and 2.11 plus joint non-vacuity checks.
* `## Formalization Notes` — Section 9 statement discrepancy note, counterexample summary, and repair.

## Verification

* `lake build`
* `lake exe runLinter --no-build`
* `lake exe module-system 'Papers.arxiv_2503_04323'`
* `lake exe axioms --module 'Papers.arxiv_2503_04323'` (verifies only `propext`, `Classical.choice`, `Quot.sound`)
