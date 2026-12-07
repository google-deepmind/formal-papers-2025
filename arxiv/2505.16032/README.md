# CUR Matrix Approximation through Convex Optimization for Feature Selection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the convex-optimization CUR matrix approximation framework, critical
regularization theory, and surrogate-functional convergence theorems of Kathryn Linehan and Radu
Balan (*CUR Matrix Approximation through Convex Optimization for Feature Selection*,
`arXiv:2505.16032v1`).

## Formalization Notes

Formalization notes for Kathryn Linehan and Radu Balan, *CUR Matrix Approximation through Convex
Optimization for Feature Selection* (`arXiv:2505.16032v1`, `main.tex`),
covering every discrepancy observed when translating the compiled statements into Lean 4 under
standard Lean axioms. Counterexamples on genuine matrix carriers are formalized in
[`Errata.lean`](Papers/arxiv_2505_16032/Errata.lean).

### 1. Missing Fixed-Point / Bounded-Orbit Hypothesis in Lemma 4.7

- **Source location**: `main.tex:487-490`, Lemma 4.7.
- **Source statement**: For any nonexpansive and asymptotically regular mapping
  `T : ℝ^{n × m} → ℝ^{n × m}`, the iterate sequence `{W^k = T^k(W^0)}_{k ∈ ℕ}` converges to a
  fixed point of `T`.
- **Note**: In finite dimensions, nonexpansiveness (`IsNonexpansiveOn Set.univ T`) and
  asymptotic regularity (`IsAsymptoticallyRegularOn Set.univ T`) do not by themselves imply that
  `T` possesses a fixed point or a bounded orbit. Without an existence-of-fixed-point or bounded-orbit
  hypothesis, iterates can diverge to infinity even on `Matrix (Fin 2) (Fin 2) ℝ`.
- **Counterexample (`Errata.lean`)**: For any nonempty `n`, `m` (and concretely `n = m = Fin 2` in
  `unrepaired_lemma47_counterexample_fin2`), the entrywise map
  `nonexpansiveNoFixedPtMap W := Matrix.of fun i j ↦ (W i j + Real.sqrt ((W i j) ^ 2 + 1)) / 2`
  satisfies `IsNonexpansiveOn Set.univ` (`isNonexpansiveOn_nonexpansiveNoFixedPtMap`) and
  `IsAsymptoticallyRegularOn Set.univ` (`isAsymptoticallyRegularOn_nonexpansiveNoFixedPtMap`), yet
  `Function.fixedPoints nonexpansiveNoFixedPtMap = ∅`
  (`fixedPoints_nonexpansiveNoFixedPtMap_eq_empty`) and no iterate sequence converges
  (`not_exists_tendsto_nonexpansiveNoFixedPtMap`).
- **Repair (`OperatorBounds.lean`, `Convergence.lean`)**: Adding `(Function.fixedPoints T).Nonempty`
  (shown equivalent to the existence of a bounded orbit in
  `fixedPoints_nonempty_iff_exists_isBounded_orbit`) yields convergence of `T^[k] W₀` to a fixed
  point (`tendsto_iterate_of_nonexpansive_of_asymptoticallyRegular`). Theorem 4.1(a) remains
  completely valid because for `0 ≤ λ_C` and `0 < μ` with `‖X‖_2^4 ≤ μ`, `colObjective X λ_C`
  admits a global minimizer (`exists_isMinOn_colObjective`), every global minimizer is a fixed point
  of `surrogateStep X μ λ_C` (`isFixedPt_surrogateStep_of_isMinOn`), and thus
  `(Function.fixedPoints (surrogateStep X μ λ_C)).Nonempty` holds unconditionally
  (`fixedPoints_surrogateStep_nonempty`), as does the row-selection counterpart
  (`fixedPoints_rowSurrogateStep_nonempty`).

### 2. Factor-of-2 Omission in Algorithm 1 Lines 1 and 15

- **Source location**: `main.tex:193, 207`, Algorithm 1, lines 1 and 15.
- **Source statement**: Line 1 initializes the column-selection bisection upper bound as
  `λ_C^* = ‖Xᵀ X Xᵀ‖_∞` and line 15 initializes the row-selection bisection upper bound as
  `λ_R^* = ‖Cᵀ X Xᵀ‖_1`, whereas Theorem 3.2 (`main.tex:145, 149`) proves that the critical values
  forcing `W = 0` are `λ_C^* = 2 ‖M‖_∞ = 2 ‖Xᵀ X Xᵀ‖_∞` and `λ_R^* = 2 ‖N‖_1 = 2 ‖Cᵀ X Xᵀ‖_1`.
- **Note**: Dropping the factor of `2` cuts the critical regularization thresholds in half.
  For every nonzero `X` (`linftyOpNorm_colGradient_lt_criticalLambdaC`), `W = 0` is not a global
  minimizer of `colObjective X ‖Xᵀ X Xᵀ‖_∞` (`not_isMinOn_colObjective_zero_at_alg1_line1`), and
  whenever `Cᵀ X ≠ 0` (`l1OpNorm_rowGradient_lt_criticalLambdaR`), `W = 0` is not a global
  minimizer of `rowObjective X C ‖Cᵀ X Xᵀ‖_1` (`not_isMinOn_rowObjective_zero_at_alg1_line15`).
- **Counterexample (`Errata.lean`)**: For `X = Matrix.diagonal ![6 / 5, 1]` with target `c = 1 > 0`
  (`alg1_line1_bisection_failure_fin2`), the true critical threshold is
  `criticalLambdaC X = 432 / 125` and every `λ_C ∈ [2, 432 / 125)` admits a global minimizer `W`
  with `(nonzeroRowIndices W).card = 1`. However, line 1 sets `λ_max = ‖Xᵀ X Xᵀ‖_∞ = 216 / 125 < 2`,
  and for every `λ_C ∈ [0, 216 / 125]`, every global minimizer `W` of `colObjective X λ_C` has
  `(nonzeroRowIndices W).card = 2 ≠ 1`, so bisection on `[0, 216 / 125]` misses the entire
  `n_c = 1` interval `[2, 432 / 125)`. Analogously, for `X = C = Matrix.diagonal ![6 / 5, 1]` with
  target `r = 1 > 0` (`alg1_line15_bisection_failure_fin2`), `λ_R ∈ [2, 432 / 125)` attains
  `n_r = 1`, whereas line 15 sets `λ_max = 216 / 125 < 2` where every global minimizer has
  `(nonzeroColIndices W).card = 2 ≠ 1`.
- **Repair (`Defs.lean`, `CriticalLambda.lean`)**: `criticalLambdaC X = 2 * linftyOpNorm (colGradientMatrix X)`
  and `criticalLambdaR X C = 2 * l1OpNorm (rowGradientMatrix X C)` match Theorem 3.2 and are proven to
  be the sharp least thresholds (`isLeast_criticalLambdaC`, `isLeast_criticalLambdaR`,
  `isMinOn_colObjective_iff_eq_zero_of_criticalLambdaC_le`,
  `isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_le`).

### 3. Inverted Bisection Update Branches in Algorithm 1 Lines 8–12 and 22–26

- **Source location**: `main.tex:200-204, 214-218`, Algorithm 1, lines 8–12 and 22–26.
- **Source statement**: After evaluating `n_c = |I_C|` at `λ_C = (λ_max + λ_min) / 2`, lines 8–12
  state `If c > n_c then λ_min = λ_C elsif c < n_c then λ_max = λ_C`, and lines 22–26 state
  `If r > n_r then λ_min = λ_R elsif r < n_r then λ_max = λ_R`.
- **Note**: Increasing the regularization weight shrinks the `ℓ_∞` penalty (`main.tex:107, 118`;
  `rowLinftyPenalty_le_of_isMinOn_colObjective`, `colLinftyPenalty_le_of_isMinOn_rowObjective`), so
  the selected support count decreases as `λ` increases (down to `0` at `λ^*`). Consequently,
  `c > n_c` (`n_c < c`, too few columns selected) indicates `λ_C` is too large and requires
  lowering `λ_max = λ_C`, whereas `c < n_c` (too many columns selected) indicates `λ_C`
  is too small and requires raising `λ_min = λ_C` (and analogously for `r, n_r, λ_R`). The printed
  branches have both directions inverted, discarding the valid sub-interval on the first step even
  when `[0, λ^*]` is initialized with the corrected factor of `2`.
- **Counterexamples (`Errata.lean`)**:
  - *Too many selected indices (`c < n_c`, lines 10–11 & 24–25)*: For `X = Matrix.diagonal ![5 / 4, 1]`
    with `c = 1` (`alg1_inverted_bisection_too_many_col_fin2`; row counterpart `C = X` in
    `alg1_inverted_bisection_too_many_row_fin2`), `criticalLambdaC X = 125 / 32`, and `n_c = 1` holds
    for every `λ ∈ [2, 125 / 32)`. At step 1, `λ_mid = 125 / 64 < 2` gives `n_c = 2 > 1 = c`; the
    literal update `literalAlg1BisectionStep` sets `(0, 125 / 64)`, where every minimizer has
    `n_c = 2 ≠ 1`, whereas the repaired `curBisectionStep` sets `(125 / 64, 125 / 32)` and retains
    `[2, 125 / 32)`.
  - *Too few selected indices (`c > n_c`, lines 8–9 & 22–23)*: For `X = Matrix.diagonal ![2, 1]` with
    `c = 2` (`alg1_inverted_bisection_too_few_col_fin2`; row counterpart `C = X` in
    `alg1_inverted_bisection_too_few_row_fin2`), `criticalLambdaC X = 16`, and `n_c = 2` holds on
    `[0, 2)`. At step 1, `λ_mid = 8 ∈ [2, 16)` gives `n_c = 1 < 2 = c`; the literal update
    `literalAlg1BisectionStep` sets `(8, 16)`, where every minimizer has `n_c ≤ 1 ≠ 2`, whereas the
    repaired `curBisectionStep` sets `(0, 8)` and retains `[0, 2)`.
- **Repair (`CriticalLambda.lean`)**: `curBisectionStep target count p` sets `(p.1, mid)` when
  `count < target` and `(mid, p.2)` when `target < count`, proven to preserve both bracketing
  endpoints (`bracket_curBisectionStep_of_antitoneOn`) and every target-achieving parameter for
  any antitone selection count (`mem_Icc_curBisectionStep_of_antitoneOn`).

### 4. Column-Major Subscript Stride in Eq. (6)

- **Source location**: `main.tex:124-127, 184`, Eq. (6).
- **Source statement**: For `W ∈ ℝ^{c × m}` and `w = vec(W) ∈ ℝ^{mc}`, the penalty term is written
  `λ_R ∑_{j=1}^m max_{1 ≤ i ≤ c} |w_{i + (j - 1)n}|`.
- **Note**: For a `c × m` matrix, column `j` has length `c`, so its 1-based column-major
  offset is `i + (j - 1) c` rather than `i + (j - 1) n` (copied from Eq. (5) at
  `main.tex:119-121`). Whenever `c < n` and `2 ≤ m` (`rowReshaped_literal_index_ne`,
  `rowReshaped_literal_index_out_of_bounds`), the subscript `i + (j - 1) n` mis-indexes `w` and
  exceeds the dimension `m * c` (for example, `c = 1, m = 3, n = 2` yields `5 > 3` in
  `rowReshaped_index_mismatch_concrete`).
- **Repair (`Defs.lean`)**: `rowReshapedObjective` indexes `w : m × c → ℝ` directly over pairs
  `(j, i)`, proving exact agreement `rowReshapedObjective_vec : rowReshapedObjective X C lamR W.vec = rowObjective X C lamR W`.

### 5. Nonemptiness and Positive-Threshold Guards in Lemma 3.1 and Theorem 3.2

- **Source location**: `main.tex:130-158`, Lemma 3.1 and Theorem 3.2.
- **Note**:
  - *Implicit nonempty dimensions (`[Nonempty m]`, `[Nonempty n]`, `[Nonempty c]`)*:
    `main.tex:102, 130-151` writes `v ∈ ℝ^m`, `X ∈ ℝ^{m × n}`, and `max_{1 ≤ k ≤ m}` under the
    standing linear-algebra convention `m, n, c ≥ 1`. In type theory, over empty index types (`Fin 0`)
    the dual bound in Lemma 3.1 (`two_mul_l1_le_of_dotProduct_le_half_mul_linfty`) and the
    critical-threshold equivalences in Theorem 3.2 (`isMinOn_colObjective_zero_iff`,
    `isLeast_criticalLambdaC`, `isMinOn_rowObjective_zero_iff`, `isLeast_criticalLambdaR`) would
    fail for negative `λ` because `0 ≤ (λ / 2) * 0` and `IsMinOn _ Set.univ 0` hold vacuously
    (`literal_lemma31_empty_false`, `literal_isMinOn_colObjective_zero_iff_empty_false`,
    `literal_isMinOn_rowObjective_zero_iff_empty_false` in `Errata.lean`).
  - *Nonzero threshold (`X ≠ 0` and `Cᵀ X ≠ 0`)*: In the proof of Theorem 3.2 (`main.tex:158`),
    the paper seeks `λ_C^* > 0` such that `W = 0` is the unique minimizer for all `λ ≥ λ_C^*`.
    When `X = 0` (`λ_C^* = 0`) or `Cᵀ X = 0` (`λ_R^* = 0`), `W = 0` is not the unique global
    minimizer at `λ = 0` (`colObjective_zero_nonunique_at_criticalLambdaC`,
    `rowObjective_zero_nonunique_at_criticalLambdaR` in `Errata.lean`). Accordingly, the
    non-strict characterizations (`isMinOn_colObjective_iff_eq_zero_of_criticalLambdaC_le`,
    `isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_le`) carry `X ≠ 0` and
    `rowGradientMatrix X C ≠ 0` (equivalently `Cᵀ X ≠ 0`), while the strict-threshold counterparts
    `isMinOn_colObjective_iff_eq_zero_of_criticalLambdaC_lt` (`λ_C^* < λ_C`) and
    `isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_lt` (`λ_R^* < λ_R`) in
    `CriticalLambda.lean` establish unique `W = 0` optimality with no nonzero hypothesis.

## Source & Attribution

- **Title**: *CUR Matrix Approximation through Convex Optimization for Feature Selection*
- **Author(s)**: Kathryn Linehan, Radu Balan
- **Copyright**: Copyright © 2025 Kathryn Linehan, Radu Balan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.16032 (`arXiv:2505.16032v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in Sections 3 and 4 of `main.tex`
(including row-selection counterparts noted in Sections 3.3 and 4, and the amended forms of the
statement discrepancies documented in `## Formalization Notes`) are formalized and verified strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms or unproven hypotheses.

Sections 5 and 6 of the paper present empirical numerical experiments on document-term, gene
expression, and mouse protein expression datasets with no mathematical theorems, and Section 3.3
briefly discusses potential `ℓ_p` penalty generalizations for future work; those experimental
sections are outside the formal theorem inventory.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2505_16032/Defs.lean) | Mixed `(1, ∞)` penalties, column/row CUR objectives & Kronecker forms, submatrix & `U = C⁺ X R⁺` factors, `λ_C^*`/`λ_R^*`, surrogate functional, `ℓ_∞` proximal operator, and surrogate iterates |
| [`CriticalLambda.lean`](Papers/arxiv_2505_16032/CriticalLambda.lean) | Lemma 3.1, Theorem 3.2 critical thresholds `λ_C^*` and `λ_R^*`, minimum-norm least-squares optimality of `U = C⁺ X R⁺`, and repaired Algorithm 1 bisection & path monotonicity |
| [`OperatorBounds.lean`](Papers/arxiv_2505_16032/OperatorBounds.lean) | Lemmas 4.2–4.5 (Kronecker Gram PSD & spectral bound, `‖ℒ‖ ≤ μ`, proximal firm nonexpansiveness & step nonexpansiveness) and amended Lemma 4.7 fixed-point convergence |
| [`SurrogateMinimizer.lean`](Papers/arxiv_2505_16032/SurrogateMinimizer.lean) | Surrogate trace/rowwise decoupling (Section 3.2) and Lemmas 4.8–4.10 (piecewise-affine convexity, nonnegativity, and quadratic growth for column & row surrogates) |
| [`Convergence.lean`](Papers/arxiv_2505_16032/Convergence.lean) | Lemma 4.6 asymptotic regularity, global minimizer existence (`λ ≥ 0`), Theorem 4.1(a)–(c) and row-selection counterparts, and a `2 × 2` end-to-end CUR witness |
| [`Errata.lean`](Papers/arxiv_2505_16032/Errata.lean) | Compiling genuine-carrier counterexamples for unmodified Lemma 4.7, Algorithm 1 lines 1, 8–12, 15, and 22–26, Eq. (6), and Lemma 3.1 / Theorem 3.2 boundary cases |
