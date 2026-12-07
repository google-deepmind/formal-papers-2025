# Symmetric Rank-One Quasi-Newton Methods for Deep Learning Using Cubic Regularization (`arXiv:2502.12298v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Symmetric Rank-One Quasi-Newton Methods for Deep Learning Using Cubic Regularization*
- **Author(s)**: Aditya Ranganath, Mukesh Singhal, Roummel Marcia
- **Copyright**: Copyright © 2025 Aditya Ranganath, Mukesh Singhal, Roummel Marcia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12298 (`arXiv:2502.12298v1`); submitted 2025-02-17, arXiv `math.OC` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancies

All formalizable mathematical definitions, constructions, closed-form subproblem derivations,
Algorithm 1 (`ARCs-LSR1`), Lemma 2.1, Theorem 2.2, Corollary 2.3, and Theorem 2.4 from the
compiled LaTeX manuscript (`main.tex` -> `Sections/Intro.tex`, `Sections/LimitedSimRank1.tex`,
`arXiv:2502.12298v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2502_12298` and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Compiled vs. uncompiled source scope**: Only the active `\input` sections in `main.tex` up to
  `\end{document}` are formalized. Experimental deep-learning training plots and tables
  (`Sections/Experiments.tex`, `Sections/Results.tex`) contain empirical evaluations with no
  mathematical theorem statements, and unused repository draft files under `Appendix/` and
  un-included `Sections/` are excluded from the compiled manuscript.
- **Discrepancies & repairs**: Seven repairable statement-level omissions and sign/window
  discrepancies discovered during formalization (full-memory vs. limited-memory SR1 windows in
  Lemma 2.1, the `g = 0, λ < 0` subproblem degeneracy, the acceptance ratio sign in Algorithm 1
  line 12, strict batch-size increase in **A4**, and standing hypotheses in Theorem 2.4) are
  documented in [`## Formalization Notes`](#formalization-notes) below with concrete
  finite-dimensional counterexamples in [`Papers/arxiv_2502_12298/Errata.lean`](Papers/arxiv_2502_12298/Errata.lean) and
  repaired theorems in `Papers.arxiv_2502_12298`; no compiled claims are omitted.
- **Canonical carriers**: Statements are phrased directly over `EuclideanSpace ℝ (Fin n)`,
  `ProbabilityTheory.miniBatchAvg`, `Optimization.bfgsUpdate`, `Optimization.lbfgsInvMatrix`,
  `Optimization.sr1Update`, `Optimization.sr1Window`, `Optimization.sr1CompactMatrix`,
  `Optimization.shapeNorm`, `Optimization.cubicModel`, `Optimization.cubicPracticalStep`,
  `Optimization.hilbertCubicModel`, and `Optimization.hilbert_arcs_liminf_eq_zero` /
  `Optimization.hilbert_arcs_tendsto_zero`.

## Formalization Notes

All seven items below are repairable statement-level omissions or sign/window discrepancies
encountered when formalizing `arXiv:2502.12298v1` (submitted 2025-02-17, compiled `main.tex` ->
`Sections/Intro.tex`, `Sections/LimitedSimRank1.tex`). Every compiled lemma, proposition,
theorem, and corollary is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and concrete finite-dimensional counterexamples to the unguarded literal statements
are proved in [`Papers/arxiv_2502_12298/Errata.lean`](Papers/arxiv_2502_12298/Errata.lean).

1. **Full-memory SR1 recurrence vs. limited-memory Frobenius bound**
   - **Source location**: `Sections/LimitedSimRank1.tex:15-20`,
     `581-599`, `arXiv:2502.12298v1`.
   - **Note**: The statement of Lemma 2.1 refers to the full-memory recursive SR1 matrix
     `B_{k+1}` in `\label{eq:SR1_B0}`, whereas its proof sums only over the limited-memory sliding
     window `j = k - m + 1, ..., k`. For the literal full-memory recurrence (`sr1Seq`), even when
     every step satisfies both the denominator safeguard `\label{eq:acceptance1}` (`ε = 1/2`) and
     the lower step-to-residual ratio `ε̃ ‖r_j‖₂ ≤ ‖s_j‖₂` (`ε̃ = 1/2`), summing unboundedly many
     rank-1 updates yields `‖B_{k+1}‖_F ≥ k + 2 → ∞`.
   - **Formal repair & counterexample**: Lemma 2.1 (`Papers.arxiv_2502_12298.lemma_lsr1_frobenius_bound`,
     `Papers.arxiv_2502_12298.lemma_lsr1_frobenius_bound_at`,
     `Papers.arxiv_2502_12298.lemma_lsr1_opNorm_bound`) is proved for the limited-memory window
     `Papers.arxiv_2502_12298.lsr1ApproxMatrix` of length `min m k`;
     `Papers.arxiv_2502_12298.erratum_full_memory_sr1_unbounded` exhibits `Fin 2` full-memory
     sequences showing unbounded growth both with `sr1Accept` alone and with both `sr1Accept` and
     `ε̃ ‖r_j‖₂ ≤ ‖s_j‖₂`.

2. **Missing window-wide `ε̃ ‖r_j‖₂ ≤ ‖s_j‖₂`, acceptance hypotheses, and `|δ_k|` norm bound in
   Lemma 2.1**
   - **Source location**: `Sections/LimitedSimRank1.tex:581-612`, `arXiv:2502.12298v1`.
   - **Note**: The formal statement of Lemma 2.1 omits `0 < ε`, `0 < ε̃`, `|δ_k| ≤ δ_max`, and
     step-wise acceptance, and the proof (`line 608`) invokes `‖s_k‖₂ ≥ ε̃ ‖y_k - B_k s_k‖₂`
     only at index `k` rather than for every index `j` in the limited-memory window. In addition,
     `line 603` writes `‖B_0‖_F = √n δ_max` instead of `‖B_0‖_F = √n |δ_k| ≤ √n δ_max`.
   - **Formal repair & counterexample**: `Papers.arxiv_2502_12298.lemma_lsr1_frobenius_bound_at`
     requires `sr1WindowAccepted ε εtilde (δ • 1) (lsr1WindowPairs s y m k)` across all window
     pairs; `Papers.arxiv_2502_12298.erratum_lemma1_requires_window_step_lower_bound` constructs
     a length-`2` window (`m = 2`) where every step satisfies `\label{eq:acceptance1}` and index
     `k = 1` satisfies `ε̃ ‖r_1‖₂ ≤ ‖s_1‖₂`, yet `j = 0` violates `ε̃ ‖r_0‖₂ ≤ ‖s_0‖₂` and drives
     `‖lsr1ApproxMatrix I₂ s y 2 2‖_F > 2 √2 + 2 / ((1/2) * (1/2))`.

3. **Unconstrained generalized-eigenvalue `δ_k = min{λ̂_i}` in Algorithm 1 line 4 vs.
   `0 < δ_k < δ_max`**
   - **Source location**: `Sections/LimitedSimRank1.tex:77-78`, `346`, `433-434`, `602`, `arXiv:2502.12298v1`.
   - **Note**: Algorithm 1 line 4 sets `δ_k = min{λ̂_i}` directly from the generalized eigenvalue
     problem `S_kᵀ Y_k u = λ̂ S_kᵀ S_k u`, whereas Section 2 requires `0 < δ_k < δ_max` both for
     uniqueness of `m_⊥` minimizers and for Lemma 2.1. On non-convex or
     steep regions, `min{λ̂_i}` can be strictly negative or exceed any fixed `δ_max`.
   - **Formal repair & counterexample**: `Papers.arxiv_2502_12298.thm_arcs_lsr1_liminf_practical`,
     `Papers.arxiv_2502_12298.cor_arcs_lsr1_tendsto_zero_practical`, and
     `Papers.arxiv_2502_12298.paperPracticalCubicStep_isMin` keep `0 < δ_k < δ_max` (or
     `|δ_k| ≤ δ_max`) explicit;
     `Papers.arxiv_2502_12298.erratum_alg1_min_gen_eigenvalue_not_in_Ioo` exhibits
     non-degenerate `Fin 2` `(S, Y)` pairs whose minimal generalized eigenvalue is `-2 < 0`
     (making `practicalAlphaStar (-2) 1 0 = 0`) or exceeds any prescribed `δ_max`.

4. **Sign/zero-gradient degeneracy of `\label{eq:Ck}`–`\label{eq:sstar}` and
   `\label{eq:Cparallel}`–`\label{eq:sparallelstar}` when `ḡ_i = 0` and `λ_i < 0`**
   - **Source location**: `Sections/LimitedSimRank1.tex:259-273`, `323-329`, `450-453`,
     `arXiv:2502.12298v1`.
   - **Note**: The closed-form coordinate formula `-2 ḡ / (λ + √(λ² + 4 |ḡ| μ))` returns `0`
     (a strict local maximum with `m̄(0) = 0`) whenever `ḡ = 0` and `λ < 0` (triggering division
     by zero when `-λ + |λ| = 0`), instead of the true global minimizer `± (-λ / μ)` with value
     `λ³ / (6 μ²) < 0`. This affects both `Papers.arxiv_2502_12298.paperFullCubicStep` and
     `Papers.arxiv_2502_12298.paperPracticalCubicStep` (and `line 324` also prints `c_n` in
     place of `c_k` and `λ_i` in place of `δ_k + λ̂_i`).
   - **Formal repair & counterexample**: `Papers.arxiv_2502_12298.arcsLsr1TrialStep` uses
     `Optimization.cubicPracticalStep` (built on `Optimization.cubic1DMin`, which branches
     explicitly on `ḡ = 0 ∧ λ < 0`), while unconditional Cauchy-ray optimality is proved directly
     for `paperFullCubicStep` (`Papers.arxiv_2502_12298.paperFullCubicStep_le_ray`) and
     `paperPracticalCubicStep` (`Papers.arxiv_2502_12298.paperPracticalCubicStep_le_ray`);
     `Papers.arxiv_2502_12298.erratum_paper_cubic_steps_fail_zero_grad_neg_curv` gives an
     explicit `Fin 2` indefinite counterexample where `cubicModel` evaluates to `0` at both
     paper formulas and `-4 / 3 < 0` at `cubicPracticalStep`.

5. **Ratio sign error in Algorithm 1 line 12 and `f(Θ_{k+1})` ordering**
   - **Source location**: `Sections/LimitedSimRank1.tex:159-165`, `454-455`
     (`\label{alg:LSR1ARC}` line 12), `arXiv:2502.12298v1`.
   - **Note**: Because the model `\label{eq:cr}` omits `f(Θ_k)`, its value `m_k(s^*)` at a
     decreasing step is strictly negative (`m_k(s^*) < 0`). Consequently, the paper's ratio
     `(f(Θ_k) - f(Θ_{k+1})) / m_k(s^*)` is negative whenever `f` strictly decreases (`< η₁`),
     rejecting successful steps; line 12 also writes `f(Θ_{k+1})` before `Θ_{k+1}` is assigned
     in line 13, intending the trial evaluation `f(Θ_k + s^*)`.
   - **Formal repair & counterexample**: `Papers.arxiv_2502_12298.arcsLsr1Step` uses the signed
     ratio `Optimization.arcsRatio f θ mVal s = (f θ - f (θ + s)) / (-mVal)`;
     `Papers.arxiv_2502_12298.erratum_alg1_ratio_sign_rejects_decreasing_step` exhibits an exact
     cubic-model minimizer on `EuclideanSpace ℝ (Fin 2)` achieving strict decrease where the
     unsigned formula is `< 0 < η₁`.

6. **Missing positivity (`0 < γ₁`) and expansion (`2 < γ₁ + γ₂`) constraints in Algorithm 1
   lines 1 and 13**
   - **Source location**: `Sections/LimitedSimRank1.tex:429`, `471-482`,
     `arXiv:2502.12298v1`.
   - **Note**: Algorithm 1 line 1 states only `γ₂ ≥ γ₁`, omitting both `γ₁ > 0` (needed to keep
     `μ_k > 0`) and `γ₁ + γ₂ > 2` (needed for unsuccessful steps `(1/2) μ_k (γ₁ + γ₂)` to expand
     `μ_k` strictly). Line 1 also writes `σ_0 > 0` while lines 9–13 use `μ_k` (`μ` in line 10).
   - **Formal repair & counterexample**: `Papers.arxiv_2502_12298.thm_arcs_lsr1_liminf` and
     `Papers.arxiv_2502_12298.cor_arcs_lsr1_tendsto_zero` require `0 < γ₁ ≤ γ₂` and
     `2 < γ₁ + γ₂`; `Papers.arxiv_2502_12298.erratum_alg1_gamma_bounds_necessary` proves that
     negative `γ₁` breaks `μ₁ > 0` and that `γ₁ = γ₂ = 1` (`0 < δ = 1 < 2`) traps the entire
     Algorithm 1 trajectory at a non-stationary point `‖∇ f(Θ_k)‖ = 12`.

7. **Assumption A4 monotonicity wording, omitted Theorem 2.4 hypotheses,
   and missing-negation typo in proof**
   - **Source location**: `Sections/LimitedSimRank1.tex:661-696`, `arXiv:2502.12298v1`.
   - **Note**:
     (a) **A4** states that the batch size `d` is increased "monotonically" when
     `f(Θ_{J_ℓ}) > f(Θ_{J_{ℓ-1}}) - τ`; non-strict integer monotonicity (`d_{ℓ} ≥ d_{ℓ-1}`) allows
     constant batches `d = 1 < |𝒟|` indefinitely without reaching full batch.
     (b) The statement of Theorem 2.4 omits **A1**, **A2**, **A3**, **A4**, component
     differentiability, and L-SR1 window boundedness (all used in its proof via Corollary 2.3).
     (c) Line 693 prints *"If `d → |𝒟|`, then `ι_k → ∞`"* where the negation *"If `d ↛ |𝒟|`"*
     is intended.
   - **Formal repair & counterexample**: `Papers.arxiv_2502_12298.IsStochasticBatchSchedule`
     enforces strict integer increase `#(batch J_ℓ) < #(batch J_{ℓ+1})` whenever
     `#(batch J_ℓ) < |α|` and `f(θ_{J_ℓ}) - τ < f(θ_{J_{ℓ+1}})`, and
     `Papers.arxiv_2502_12298.thm_stochastic_arcs_lsr1_tendsto_zero` includes the explicit
     hypotheses needed to invoke Corollary 2.3;
     `Papers.arxiv_2502_12298.erratum_A4_and_thm24_missing_hypotheses` exhibits `Fin 2`
     counterexamples for non-strict batch size constancy and for the omission of **A2**.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2502_12298`](Papers/arxiv_2502_12298/) | Public root umbrella re-exporting all formalization modules |
| [`Papers.arxiv_2502_12298.Defs`](Papers/arxiv_2502_12298/Defs.lean) | Empirical risk `\label{eq:emp}`, minibatch gradient, L-SR1 window pairs, generalized eigenproblem, subproblem formulas, Algorithm 1 transition and bounded loop, and assumptions **A1**–**A4** |
| [`Papers.arxiv_2502_12298.WindowSpectral`](Papers/arxiv_2502_12298/WindowSpectral.lean) | Secant equation, BFGS/L-BFGS vs. indefinite SR1 contrast, compact representation `\label{eqn:compactSR1}`, partial eigendecomposition, and Lemma 2.1 Frobenius/operator bounds |
| [`Papers.arxiv_2502_12298.Subproblem`](Papers/arxiv_2502_12298/Subproblem.lean) | Shape-changing $\ell_3$-rotated norm equivalence, positive/negative-gradient 1D branches, global & Cauchy-ray optimality of subproblem steps, and Algorithm 1 invariants |
| [`Papers.arxiv_2502_12298.Convergence`](Papers/arxiv_2502_12298/Convergence.lean) | Theorem 2.2, Corollary 2.3, batch saturation (`exists_full_batch_of_A4`), and Theorem 2.4 |
| [`Papers.arxiv_2502_12298.Errata`](Papers/arxiv_2502_12298/Errata.lean) | Concrete `Fin 2` counterexamples demonstrating each of the 7 discrepancies in [`## Formalization Notes`](#formalization-notes) |
| [`Papers.arxiv_2502_12298.Witnesses`](Papers/arxiv_2502_12298/Witnesses.lean) | Concrete non-convex `N = 2` empirical risk problem (`sampleLoss`) jointly verifying **A1**–**A4**, aligned complements, indefinite L-SR1 updates, and full trajectory convergence |

## Source-to-Lean Result Index

- **Empirical risk & secant contrast (`Sections/Intro.tex`)**: `empiricalRisk`,
  `empiricalRiskWithData`, `secant_eq_sr1Update_of_accept`, `bfgs_posDef_descent_contrast`,
  `lbfgs_posDef_descent_contrast`, `sr1_indefinite_ascent_witness`.
- **Limited-memory SR1 & partial spectral factorization (`Sections/LimitedSimRank1.tex`)**:
  `lsr1ApproxMatrix_eq_sr1Seq_of_le`, `isSymm_lsr1ApproxMatrix`, `lsr1ApproxMatrix_compact_of_le`,
  `lsr1ApproxMatrix_compact_shifted`, `lsr1ApproxMatrix_partial_eigendecomp`.
- **Shape-changing norm & cubic subproblems (`Sections/LimitedSimRank1.tex`)**:
  `shapeNorm_equiv_l2`, `paperCubicCoeff`, `paperCubic1DStep`,
  `paperCubic1DStep_eq_cubic1DMin_of`, `cubic1D_zero_neg_paperCubic1DStep`,
  `cubic1D_paperCubic1DStep_le_ray`, `paperCubic1DStep_of_pos`, `paperCubic1DStep_of_neg`,
  `paperFullCubicStep_isMin_of_smooth`, `paperFullCubicStep_le_ray`,
  `cubicModel_paperStep_le_ray`, `cubicModel_eq_parallel_add_perp`,
  `paperPracticalCubicStep_isMin`, `paperPracticalCubicStep_le_ray`, `arcsLsr1TrialStep_isMin`.
- **Algorithm 1**: `arcsLsr1Step`, `arcsLsr1BoundedIter`,
  `arcsLsr1Step_f_antitone`, `arcsLsr1Step_mu_pos`, `arcsLsr1BoundedIter_mu_pos`,
  `arcsLsr1BoundedIter_antitone`, `arcsLsr1BoundedIter_stabilizes`.
- **Lemma 2.1**: `lemma_lsr1_frobenius_bound_at`, `lemma_lsr1_frobenius_bound`,
  `lemma_lsr1_frobenius_bound_of_Ioo`, `lemma_lsr1_prefix_eq_sr1Seq`,
  `lemma_lsr1_opNorm_bound_at`, `lemma_lsr1_opNorm_bound`.
- **Theorem 2.2**: `thm_arcs_lsr1_liminf`,
  `thm_arcs_lsr1_liminf_practical`.
- **Corollary 2.3**: `subseqGradEquicont_of_lipschitz`,
  `cor_arcs_lsr1_tendsto_zero`, `cor_arcs_lsr1_tendsto_zero_practical`.
- **Theorem 2.4**: `exists_full_batch_of_A4`,
  `batchGradient_univ_eq_gradient_empiricalRisk`,
  `stochasticSecantDiff_eq_secantGradDiff_of_univ`, `thm_stochastic_arcs_lsr1_tendsto_zero`.
