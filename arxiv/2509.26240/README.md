# A Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth Approximation

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qichao Cao, Shangzhi Zeng, and Jin Zhang,
*A Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth Approximation*
(`arXiv:2509.26240`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

None. All formalizable definitions, standing assumptions, lemmas, propositions, theorems,
corollaries, algorithmic updates, and closed-form analytical examples in
`neurips_2025.tex` and
`appendix.tex` (`arXiv:2509.26240`) hold as stated when formalized
in Lean 4.

## Source & Attribution

- **Title**: *A Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth Approximation*
- **Author(s)**: Qichao Cao, Shangzhi Zeng, Jin Zhang
- **Copyright**: Copyright © 2026 Qichao Cao, Shangzhi Zeng, Jin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26240 (`arXiv:2509.26240v4`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, assumptions, lemmas, propositions,
theorems, corollaries, algorithmic updates, and closed-form analytical examples in the compiled
TeX source (`neurips_2025.tex` and `appendix.tex`,
`arXiv:2509.26240`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external axioms:

1. **Standing Assumptions, Value Functions & Saddle Operator (`Basic.lean`, `SaddlePoint.lean`)**:
   - Standing Assumptions 1 and 2 (`IsUpperPboObjective`, `IsLowerPboObjective`) on real Hilbert
     spaces `(E₁, E₂)` with `L²` product spaces `WithLp 2 (E₁ × E₂)` and `WithLp 2 (E₂ × E₂)`.
   - Lower-level solution map `lowerSolSet` (`S(x)`), pessimistic value function `pboValue`
     (`φ(x)`), unique upper-level maximizer `upperOpt` (`y*(x)`), regularized minimax objective
     `regPsi` (`ψ_{ρ,σ}`), smoothed value function `smoothPhi` (`φ_{ρ,σ}`), and saddle-point
     gradient operator `saddleOp` (`T_{ρ,σ}`).
   - Closedness and convexity of `S(x)`, existence and uniqueness of `y*(x)`, strong concavity/convexity
     of `ψ_{ρ,σ}`, strong monotonicity (`saddleOp_strongMonotone_ineq`) and Lipschitz continuity
     (`norm_saddleOp_sub_le`) of `T_{ρ,σ}`, saddle-point existence and uniqueness
     (`existsUnique_saddlePoint`), and minimax–maximin interchange (`smoothPhi_eq_maximin`).
2. **Smooth Approximation & Gradient Formula (`SmoothApprox.lean`)**:
   - Equivalent constrained minimax reformulation of `φ(x)` (`pboValue_eq_constrainedMinimax`,
     Eq. (2) and Appendix A.1).
   - Lipschitz stability of `u*_{ρ,σ}(x)` in `x` (`norm_uStar_sub_le`, Appendix Lemma B.2).
   - Fréchet differentiability and explicit gradient formula
     `∇ φ_{ρ,σ}(x) = ∇_x F(x, y*_{ρ,σ}(x)) - ρ ∇_x f(x, y*_{ρ,σ}(x)) + ρ ∇_x f(x, z*_{ρ,σ}(x))`
     (`hasFDerivWithinAt_smoothPhi`, `hasGradientAt_smoothPhi_of_mem_nhds`, Theorem 2.1), plus
     `L_{φ_{ρ,σ}}`-Lipschitz continuity of `∇ φ_{ρ,σ}` (`norm_gradSmoothPhi_sub_le`, Appendix
     Lemma B.4) and the smooth descent inequality on convex `X`.
3. **Asymptotic Convergence (`Asymptotic.lean`)**:
   - Uniform boundedness and quadratic lower bound (`exists_norm_yStar_zStar_le`,
     `exists_norm_upperOpt_le`, `pboValue_sub_half_norm_sq_le_smoothPhi`, Lemmas A.2, A.4, A.5)
     and asymptotic lower-level optimality of `y*_{ρ_k,σ_k}(x_k)` (`tendsto_eval_yStar_sInf`,
     Lemma A.3).
   - Pointwise and optimal-value convergence (`limsup_smoothPhi_le_pboValue`,
     `tendsto_iInf_smoothPhi`, `tendsto_sInf_smoothPhi`, Lemma 2.2 and Proposition 2.3).
   - Sequential lower semicontinuity and inner semicontinuity sufficient condition
     (`lowerSemicontinuousWithinAt_pboValue_of_innerSemicontinuous`, Assumption 3 and Appendix A.5).
   - Epi-convergence (`pboValue_le_liminf_smoothPhi`, Lemma 2.4), subsequential convergence of
     minimizers (`isMinOn_pboValue_of_clusterPt`, Theorem 2.5), saddle-point trajectory convergence
     (`tendsto_yStar_zStar_upperOpt`, Theorem 2.6), and uniform upper approximation on compact `X`
     (`eventually_smoothPhi_le_pboValue_add`, Appendix Lemma B.11).
4. **SiPBA Algorithm & Non-Asymptotic Convergence Analysis (`Algorithm.lean`, `Convergence.lean`)**:
   - Single-loop Pessimistic Bilevel Algorithm (`sipbaSeq`, `IsSipbaSeq`, Algorithm 1), one-step
     contraction (`norm_sipbaU_sub_uStar_sq_le`, Lemma B.1), parameter-shift sensitivity
     (`norm_uStar_succ_sub_le`, Lemma B.3), tracking-error and smoothed-value descent recursions
     (`sipba_tracking_error_step`, `smoothPhi_succ_sub_le`, `sipba_value_step`, Lemmas B.5–B.7),
     and uniform lower boundedness of `φ_k` (`exists_lowerBound_smoothPhi`, Lemma B.8).
   - Dynamic merit function `V_k` descent (`sipbaMerit_descent_of_ratio_lt`, Proposition 4.1),
     non-asymptotic `O(1 / K^{1 - 2s})` and `O(1 / K^{1 - 6p - 7q})` best-iterate rates and
     `liminf = 0` stationarity (`sipba_convergence_of_ratio_lt`, Theorem 4.2), and approximate
     `(ε, ε̃)`-Fréchet stationarity of `φ` along a SiPBA subsequence
     (`sipba_subseq_approx_stationary_of_ratio_lt`, Corollary 4.3).
5. **Non-Vacuity Witness & Synthetic PBO Example (`Examples.lean`)**:
   - Concrete two-dimensional witness on `EuclideanSpace ℝ (Fin 2)` simultaneously satisfying all
     standing assumptions with genuinely non-singleton lower-level solution sets `S(x)`.
   - Complete closed-form analysis of the `n`-dimensional synthetic PBO problem in Section 5.1 /
     Appendix A.1 (`synthetic_upperOpt_eq`, `synthetic_pboValue_eq`, `existsUnique_synthetic_opt`),
     proving unique global optimality of `(x*, y*) = (e / 2, e / (2 √n))` for `n ≥ 2`.

Empirical benchmark plots and runtime/accuracy tables on synthetic, spam classification, MNIST,
and FashionMNIST datasets (Section 5 and Appendix A) are numerical experiments rather than
mathematical theorems and are outside the formalization scope.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2509_26240'
lake exe axioms --module 'Papers.arxiv_2509_26240'
```
