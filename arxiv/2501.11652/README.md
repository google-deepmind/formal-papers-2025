# Lean 4 Formalization of `arXiv:2501.11652v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Alberto Cabada and Paula Cambeses-Franco, *"Reflection equation with piecewise constant
arguments"*, `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`).

The notes below record mathematical statement discrepancies in the compiled source text where the
printed formula or hypothesis disagrees with the equation under study under the paper's standing
assumptions, together with the corresponding Lean 4 counterexamples and amended statements in
`namespace Papers.arxiv_2501_11652`.

1. **Section 3, compiled line 308 (`a_{l, k}` integration domain for positive indices `k > 0`)**:
   In the definition of the matrix entries following Eq. (3.2), line 308 prints
   `a_{l, k} ≡ ∫_{k-1}^k G_m(l, s) ds` for `k ∈ {[-T]+1, ..., [T]-1} \ {0}`. Under the standing
   truncation-toward-zero definition `[t]` (lines 227–234), `[s] = k` holds on `(-n-1, -n]` for
   `k = -n < 0`, on `(-1, 1)` for `k = 0`, and on `[k, k+1)` (rather than `(k-1, k)`) for `k > 0`
   (as already used on line 293 for `∫_1^2 G_m(l, s) v([1]) ds` and line 387 for `χ_{[1, 2)}`).
   - *Counterexample*: `Papers.arxiv_2501_11652.pieceInterval_line308_discrepancy`
     (`KernelReduction.lean`), showing for `T = 5 / 2` and `k = 1` that `3 / 2 ∈ pieceInterval
     (5 / 2) 1` lies outside `(0, 1)`, whereas `1 / 2 ∈ (0, 1)` satisfies `[1 / 2] = 0 ≠ 1`.
   - *Amended statement*: `pieceMatrix` integrates over `pieceInterval T k = {s ∈ [-T, T] |
     truncZero s = k}` for every `k: PieceIndex T`.

2. **Section 4.3, Remark 4.7 at compiled lines 911–913 (scope of Proposition 4.6)**:
   Following Proposition 4.6 for `H_{m, M}(t, s) = G_m(t, s) -
   (M / (m + M)) G_m(0, s)` (Eq. (4.17)), Remark 4.7 on lines 911–913 states that Proposition
   4.6 holds for every `T > 0`, not only `T ∈ (0, 1]`. When `T > 1` and `t ∈ [1, T]`, `[t] ≥ 1 ≠ 0`,
   so the rank-one formula (4.17) satisfies `∂_t H_{m, M}(t, s) + m H_{m, M}(t, s) +
   M H_{m, M}(0, s) = 0` rather than Proposition 4.6(3) (`... + M H_{m, M}([t], s) = 0`).
   - *Counterexample*: `Papers.arxiv_2501_11652.simplePieceGreen_remark911_discrepancy`
     (`KnownProblem.lean`), verifying at `T = 2, m = 1, M = 1, (t, s) = (3 / 2, 1 / 2)` that
     `[3 / 2] = 1`, `G_1(1, 1 / 2) ≠ G_1(0, 1 / 2)`, and `∂_t H_{1, 1}(3 / 2, 1 / 2) +
     H_{1, 1}(3 / 2, 1 / 2) + H_{1, 1}([3 / 2], 1 / 2) ≠ 0`.
   - *Amended statement*: Proposition 4.6(3) and the solution equivalence for Problem (4.13)
     are proved for `0 < T ≤ 1` (`deriv_fst_simplePieceGreen_ode`,
     `existsUnique_isSimplePiecewiseSolution`), while the structural properties of Eq. (4.17) not
     involving `[t] = 0` (`hasDerivAt_simplePieceGreen_fst`, jump, periodicity, and symmetry
     `simplePieceGreen_symm` on `[0, T] × [0, T]`) hold for all `T > 0`. (Note also that line 919
     of Proposition 4.8 prints `(t, s) ∈ \hat{J} × \hat{J}` in place of `I × I`, which line 946 of
     its proof writes as `I = [0, T]`.)

3. **Section 5.1, Eq. (5.4) at compiled lines 1188–1197 (explicit formula for
   `\overline{G}_m`)**:
   Eq. (5.4) prints the prefactor `1 / (2 m sin(m T))` (carried over from the
   second-order Green's function `G_m` on line 1178) instead of `1 / (2 sin(m T))`, and writes the
   third branch condition as `|-t| > s` instead of `s < -|t|`. Since `\overline{G}_m(t, s) =
   m G_m(t, -s) - ∂_s G_m(t, s)` (Proposition 5.3), differentiating `G_m`
   cancels the factor `m` in the denominator, and `|-t| > s` overlaps with the first branch
   `-t ≤ s < t` whenever `t > 0` and `-t < s < t`.
   - *Counterexample*: `Papers.arxiv_2501_11652.reflGreen_formulag_discrepancy`
     (`SecondOrderGreen.lean`), showing at `T = 1, m = 1 / 2` that the literal prefactor gives a
     diagonal jump of `2 ≠ 1` (violating Proposition 5.4(2)), disagrees with `m G_m(t, -s) -
     ∂_s G_m(t, s)` at `(t, s) = (1 / 2, 0)`, and has overlapping branch guards at `(1 / 2, 0)`.
   - *Amended statement*: `reflGreen` (`reflGreenLower` for `s < t`, `reflGreenUpper` for `t ≤ s`)
     uses prefactor `1 / (2 sin(m T))` and satisfies `reflGreen_eq_secondOrderGreen_sub_deriv_snd`
     and all four repaired quadrant formulas (`reflGreen_quadrant_one` through
     `reflGreen_quadrant_four` with `s < -|t|` in quadrant three).

4. **Section 5.1, Theorem 5.5, item 4 at compiled line 1208 (boundary zero
   set of `\overline{G}_m` at `m T = -π / 4`)**:
   Item 4 states that when `m T = -π / 4`, `\overline{G}_m` vanishes at
   `P := {(-T, -T), (0, 0), (T, T), (T, -T)}` and is strictly negative on `(\hat{J} × \hat{J}) \ P`.
   By the reflection anti-symmetry `\overline{G}_m(t, s) = -\overline{G}_{-m}(-t, -s)` (Proposition
   5.4(6)), negating `m` maps the corner zero `(T, -T) ∈ P` to `(-T, T) ∈ -P`.
   - *Counterexample*: `Papers.arxiv_2501_11652.positividadg_part4_counterexample`
     (`ReflectionGreenSign.lean`), showing at `T = 1, m = -π / 4` that `(1, -1) ∈ P` has
     `\overline{G}_{-\pi/4}(1, -1) = -1 ≠ 0`, whereas `(-1, 1) ∉ P` has
     `\overline{G}_{-\pi/4}(-1, 1) = 0`.
   - *Amended statement*: `reflGreen_leftCont_eq_zero_iff_of_eq_neg_pi_div_four` and
     `reflGreen_eq_zero_iff_off_diag_of_eq_neg_pi_div_four` characterize the exact zero set at
     `m T = -π / 4` as `reflGreenZeroSetNeg T = {(-T, -T), (0, 0), (T, T), (-T, T)}` (accounting
     for the `(0, 0)` branch convention on the diagonal).

5. **Section 5.3, Remark 5.16 at compiled line 1574 (sign of the jump at `(0, 0)`)**:
   Line 1574 writes `\overline{H}_{m, M}(0, 0^+) - \overline{H}_{m, M}(0, 0^-) = m / (m + M)` by
   substituting `\overline{G}_m(0, 0^+) - \overline{G}_m(0, 0^-) = 1`, whereas Proposition 5.4(2)
   states `\overline{G}_m(t, t^-) - \overline{G}_m(t, t^+) = 1`, so `\overline{G}_m(0, 0^+) -
   \overline{G}_m(0, 0^-) = -1` and `\overline{H}_{m, M}(0, 0^+) - \overline{H}_{m, M}(0, 0^-) =
   -(m / (m + M))`.
   - *Counterexample*: `Papers.arxiv_2501_11652.salto_remark_sign_discrepancy`
     (`ConstantSignUnit.lean`), showing at `T = 1, m = 1, M = 1` that the right-minus-left limit at
     `s = 0` is `-1 / 2 ≠ 1 / 2`.
   - *Amended statement*: `tendsto_reflPieceGreen_snd_jump_zero` proves both `L_- - L_+ =
     m / (m + M)` and `L_+ - L_- = -(m / (m + M))`.

6. **Section 5.3, compiled lines 1664–1668 / 1798 and Proposition 5.17(4) at lines
   1677 / 1717–1739 (second derivative and endpoint derivatives of `\overline{q}`)**:
   - In lines 1664–1668 (reused at line 1798), `\overline{H}_{m, M}((-s)^+, -s)` is replaced by
     `\overline{G}_m(s, -s) - (M / (m + M)) \overline{G}_m(0, -s) = \overline{H}_{m, M}((-s)^-, -s)`,
     omitting the unit diagonal jump `\overline{H}_{m, M}((-s)^+, -s) - \overline{H}_{m, M}((-s)^-,
     -s) = 1` for `s ∈ (-T, T) \ {0}` and thus dropping `-2 m^2` from `\overline{q}''(s)` (note the
     missing term `-2 m^2 < 0` reinforces strict concavity `\overline{q}'' < 0` in the proof of
     Proposition 5.18).
   - In Proposition 5.17(4) (line 1677, proof lines 1720–1739), line 1721 evaluates
     `\overline{q}'(T)` using `\overline{H}_{m, M}(T, -T) - \overline{G}_m(-T, T)` and cancels
     `\overline{G}_m(T, -T)` with `\overline{G}_m(-T, T)`, whereas `\overline{G}_m(T^-, -T) -
     \overline{G}_m(-T, T^-) = -1` and `\overline{G}_m((-T)^+, T) - \overline{G}_m(T, (-T)^+) = 1`,
     giving `\overline{q}'(-T^+) - \overline{q}'(T^-) = 2 m ≠ 0` for `m ≠ 0` (`ConstantSignUnitMin.lean`
     proves Proposition 5.18, `isGlb_qBar_of_le_one`, without relying on Proposition 5.17(4),
     instead discarding `s = ±T` by direct comparison `\overline{q}(0^-) < \overline{q}(T)`
     (`M > 0`) and `\overline{q}(0^+) < \overline{q}(T)` (`M < 0`), while at `M = 0` one has
     `\overline{q}(0^+) = \overline{q}(T)`; note also lines 1757–1758 swap the subscripts
     `s → 0^+` and `s → 0^-` relative to lines 1818–1819).
   - *Counterexamples*: `Papers.arxiv_2501_11652.qBar_secondDeriv_discrepancy` and
     `Papers.arxiv_2501_11652.carq_part4_discrepancy` (`ConstantSignUnit.lean`).
   - *Amended statements*: `hasDerivAt_deriv_qBar_of_le_one`, `hasDerivWithinAt_qBar_T`, and
     `hasDerivWithinAt_qBar_neg_T` (`ConstantSignUnit.lean`), with Proposition 5.18
     proved completely in `isGlb_qBar_of_le_one` (`ConstantSignUnitMin.lean`).

7. **Section 5.3.2, compiled lines 1945–1946 (signs in the negative constant-sign boundary curve)**:
   Applying Lemma 5.9 (`\overline{H}_{m, M}(t, s) =
   -\overline{H}_{-m, -M}(-t, -s)`) to the positive boundary curve (`M = (1 / 2) m (-1 + cot(m T))`
   for `M > 0`, and `m = π / (4 T)` for `M < 0`, lines 1935–1936) negates *both* `m` and `M`,
   yielding `M = -(1 / 2) m (1 + cot(m T))` for `M < 0` and `m = -π / (4 T)` for `M > 0`. Lines
   1945–1946 instead leave `M > 0`, `m = π / (4 T)`, and `M < 0` un-negated (whereas the
   Section 5.3.2 sign-region figure plots the negated red curve in `m < 0, M > 0` and `M < 0`).
   - *Counterexample*: `Papers.arxiv_2501_11652.neg_boundary_curve_sign_discrepancy`
     (`ConstantSignUnitRegions.lean`), proving that `-(1 / 2) m (1 + cot(m T)) < 0` for all
     `m T ∈ (-π / 4, π / 4) \ {0}` (so no `M > 0` lies on line 1945) and that at `T = 1, m = π / 4,
     M = -π / 2 < 0`, `\overline{H}_{m, M}` takes strictly positive values on `(-1, 1)^2`.
   - *Amended statement*: `reflPieceGreen_neg_iff_of_le_one`,
     `reflPieceGreen_pointwise_neg_iff_of_le_one`, and `reflPieceGreen_zero_at_pi_div_four`
     (`ConstantSignUnitRegions.lean`).

8. **Section 4.2, Eq. (4.10) at compiled lines 705–713 (omitted lower guard
   `M > \overline{M}`)**:
   Lines 705–713 state that whenever `H_{m, \overline{M}}` is well-defined and positive on
   `\hat{J} × \hat{J}`, the positivity-threshold parameter `M₀` satisfies Eq. (4.10):
   `M₀ = inf { M | M = \overline{T}_m^0(M, t, s) for some (t, s) ∈ int(\hat{J} × \hat{J}) }`,
   without requiring `M > \overline{M}`. Because the perturbed Green's function `H_{m, M}` can change
   sign and vanish again for sufficiently negative parameters `M < -m`, the unguarded fixed-point set
   can extend to `-\infty` and fail to have `M₀` as its infimum.
   - *Counterexample*: `Papers.arxiv_2501_11652.igualdadM_unguarded_discrepancy`
     (`ComparisonApplications.lean`), proving at `T = 1`, `m = π / 6`, `\overline{M} = 0`, and
     `M₀ = (π / 12)(-1 + \sqrt{3})` that `\overline{H}_{m, M} > 0` on `[-1, 1]^2` for all
     `M ∈ (0, M₀]`, whereas for every `M ≤ -2` we have
     `IsUnit (pieceMatrix 1 M (reflGreen 1 m)).det` and `M = fixedPointOpZero 1 (reflGreen 1 m)
     (\overline{H}_{m, M}) t (1 / 2)` for some `t ∈ (-1, 1)`. Consequently the unguarded set
     `S_unguarded` is not bounded below, `M₀ ∉ S_unguarded`, and `¬ IsGLB S_unguarded M₀`.
   - *Amended statement*: `isGLB_fixedPoint_guarded` and `isGLB_fixedPoint_guarded_inf`
     (`Comparison.lean`), adding the guard `M > \overline{M}`, together with
     `igualdadM_unguarded_discrepancy` (`ComparisonApplications.lean`) proving
     `IsGLB S_guarded M₀ ∧ M₀ ∉ S_guarded` under `0 < M`.

## Source & Attribution

- **Title**: *Reflection equation with piecewise constant arguments*
- **Author(s)**: Alberto Cabada, Paula Cambeses-Franco
- **Copyright**: Copyright © 2025 Alberto Cabada, Paula Cambeses-Franco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11652 (`arXiv:2501.11652v2`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, corollary, analytical example, and
open-conjecture predicate in the compiled LaTeX source of `arXiv:2501.11652v2`
(`Artigo-reflection-piecewise-periodico-v2.tex`, Sections 2–6) is formalized inside
`namespace Papers.arxiv_2501_11652` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

- **Open conjectures formulated in the paper**: Section 5.4.1 formulates an analytical conjecture on
  the global infimum of `\overline{H}_{m, M}` for arbitrary `T > 1` (TeX lines 2152–2154), and
  Examples 6.5 and 6.6 conjecture uniqueness of solutions in the sector for two particular
  nonlinear periodic problems based on numerical plots (TeX lines 2404 and 2491). Following standard
  formalization practice, these three unproved conjectures are recorded as `Prop` definitions
  (`reflPieceGreenMinConjecture`, `example1UniqueSolutionConjecture`, and
  `example2UniqueSolutionConjecture`, together with unconditional verifications of
  `reflPieceGreenMinConjecture` for `0 < T ≤ 1` and at the Example 6.6 parameters `(T, m, M) =
  (8 / 5, 21 / 100, 1 / 5)`) and are not assumed by any proved theorem.
- **Numerical illustrations vs. analytical claims**: Plotting scripts in the unnumbered Appendix
  (TeX lines 2496–2770), numerical contour plots, and Remark 5.12 (TeX lines 1455–1457, an
  observational comment on Figure 10 for `M = m, T = 2.1` noting that the vertical asymptotes of
  `\det A(m, m)` coincide with the spectrum `m = k π / T` of Problem (5.2)) are non-theorem
  illustrations not formalized as Lean theorems; meanwhile, the concrete positivity claim in
  Example 6.6 (`T = 1.6`, `m = 0.21`, `M = 0.2`) that the paper checks numerically is proved
  analytically under standard Lean axioms via rational interval bounds in `Example2Cert.lean`.
- **Statement discrepancies**: Eight typographical or sign/domain discrepancies in the compiled
  source text are documented with Lean counterexamples and amended statements in
  `## Formalization Notes`.

## Module Map (`Papers/arxiv_2501_11652/`)

- `Defs.lean` — Section 2 preliminaries: truncation-toward-zero piecewise constant argument
  `truncZero` (`[t]`), finite index set `PieceIndex T` and measurable partition `pieceInterval T k`,
  involutions (`IsInvolutionOn`, `IsStrongInvolution`), Sobolev/piecewise-continuous spaces
  (`InSobolevW1`, `IsPiecewiseRightCont`, `InOmega`, `continuousOn_boundary_of_inOmega`,
  `integrableOn_of_isPiecewiseRightCont`, `inOmega_one_of_absolutelyContinuous_ae_hasDerivAt`),
  `n`-th order linear differential operators `LinearDiffOp`, two-point boundary conditions
  `TwoPointBC`, and axiomatic Green's functions `IsGreenFunctionOn` and `IsGreenKernelFor`
  (Definitions 2.1–2.2 and Remark 2.3).
- `KernelReduction.lean` — Section 3 reduction of Fredholm equations with piecewise constant
  arguments to the finite linear system `pieceMatrix` (`A c = b`), indicator weights `alphaWeight`,
  explicit combined kernel `combinedKernel` (`H_{m, M}`), equivalence theorems, and `T ∈ (0, 1]`
  rank-one specialization.
- `IntervalComparison.lean` — Remark 4.4 comparison framework for non-reflection nonlocal BVPs on
  general intervals `[a, b]` closed under `[·]` (`IsIntervalNonlocalBVPSol`,
  `IsIntervalParamBVPSystem`, `operator_eq_of_isIntervalParamBVPSystem`,
  `greenKernel_interval_param_variation_*`, `greenKernel_interval_strictAnti_in_M_*`, and
  `param_lt_of_interval_greenKernel_neg_pos_M`).
- `Comparison.lean` — Sections 4.1–4.2 general `n`-th order (`n ≥ 1`) parameter-variation integral
  identities (Eqs. (4.3) and (4.4)) derived directly from `IsGeneralParamBVPSystem`
  (`IsGeneralNonlocalBVPSol`, `operator_eq_of_isGeneralParamBVPSystem`,
  `greenKernel_general_param_variation_ae`, `greenKernel_param_variation_*`), general `n`-th order
  strict monotonicity and sign separation in `M⁰` and `m⁰` (Propositions 4.1–4.2), fixed-point
  boundary operators `fixedPointOp` (`\overline{T}_m`) and `fixedPointOpZero` (`\overline{T}_m^0`)
  with critical-point derivative identities, and the guarded infimum characterization for `M₀`
  (`isGLB_fixedPoint_guarded`, `isGLB_fixedPoint_guarded_inf`; the `m₀` case is analogous).
- `FirstOrderComparison.lean` — First-order (`n = 1`) specializations of Sections 4.1–4.2
  (`IsParamBVPSystem`, `IsParamBVPSystem.toGeneral`, `greenKernel_firstOrder_*`,
  `param_lt_of_firstOrder_*`, `param_eq_of_isParamBVPSystem`, `fixedPointOp_firstOrder_*`,
  `hasDerivAt_firstOrder_fixedPointOpZero_*`, `isGLB_firstOrder_fixedPoint_guarded*`).
- `KnownProblem.lean` — Section 4.3 application to the first-order periodic piecewise-constant
  problem `v'(t) + m v(t) + M v([t]) = σ(t)` on `[0, T]`: Green's functions `simpleGreen` and
  `simplePieceGreen` (with `IsGreenKernelFor` and `IsGreenFunctionOn` instances), Propositions 4.6
  and 4.8, Remark 4.7, Lemma 4.9, `qSimple` and fixed-point analysis, complete constant-sign
  characterizations, and Lemma 4.3.
- `SecondOrderGreen.lean` — Section 5.1 second-order periodic Green's function `secondOrderGreen`
  (Remark 5.1, Proposition 5.2) and four-quadrant definition, symmetries,
  measurability, and periodicity of the first-order reflection periodic Green's function
  `reflGreen` (`\overline{G}_m`, Eq. (5.4)).
- `ReflectionGreen.lean` — Section 5.1 existence, uniqueness, and integral representation for
  `v'(t) + m v(-t) = h(t)` (Proposition 5.3), constant-forcing identity
  `∫_{-T}^T \overline{G}_m(t, s) ds = 1 / m`, structural properties of `\overline{G}_m`
  (Proposition 5.4), `isGreenKernelFor_secondOrderGreen`,
  `derivWithin_integral_secondOrderGreen`, and the `Ω^1` bridge for `M = 0`.
- `ReflectionGreenSign.lean` — Section 5.1 complete five-regime sign classification of
  `\overline{G}_m` in terms of `m T` relative to `[-π / 4, π / 4]` (Theorem 5.5).
- `PeriodicPiecewise.lean` — Section 5.2 periodic reflection-piecewise problem and
  explicit Green's function `reflPieceGreen` (`\overline{H}_{m, M}`): matrix-invertibility
  equivalence (Proposition 5.6), continuity/jump/ODE/periodicity properties
  (Proposition 5.7), Remark 5.8, reflection-parameter anti-symmetry and
  constant-sign duality (Lemma 5.9 and Corollary 5.10), centrosymmetry of
  `pieceMatrix` (Proposition 5.11), singular line `m + M = 0` and necessary
  constant-sign conditions (Lemma 5.13 and Corollary 5.14), and `s`-derivative
  identity (Proposition 5.15).
- `ConstantSignUnit.lean` — Section 5.3 (`T ∈ (0, 1]`): closed-form rank-one representation of
  `\overline{H}_{m, M}`, Remark 5.16 (lines 1541–1588),
  `t`-derivative and diagonal minimum reduction to `qBar` (`\overline{q}`), and Proposition 5.17.
- `ConstantSignUnitMin.lean` — Section 5.3 (`T ∈ (0, 1]`): global infimum of `\overline{q}` at
  `0^-` / `0^+` (Proposition 5.18) and fixed-point boundary limits of
  `\overline{T}_m^0`.
- `ConstantSignUnitRegions.lean` — Section 5.3 (`T ∈ (0, 1]`): sign-change outside `[-π / 4, π / 4]`
  (Lemma 5.19) and exact necessary and sufficient parameter regions for
  positivity and negativity of `\overline{H}_{m, M}` (`reflPieceGreen_pos_iff_of_le_one`,
  `reflPieceGreen_neg_iff_of_le_one`).
- `ConstantSignGeneral.lean` — Section 5.4 (general `T > 0`): endpoint `s`-periodicity, integer
  `s`-discontinuities (Remark 5.20) and nonzero jump existence, and general lateral limits and
  periodicity of `qBar`.
- `ConstantSignGeneralMin.lean` — Section 5.4: strict concavity `\overline{q}'' < 0` on subintervals
  for `m > 0, M ≥ 0` and finite candidate minimum theorem `reflPieceGreen_min_candidates_of_pos_params`
  (Proposition 5.21, lines 1985–1987).
- `ConstantSignGeneralAnalysis.lean` — Section 5.4: candidate minimum restriction for `m < 0` and
  `m > 0` (Proposition 5.22, lines 2016–2028), Conjecture 5.23 (`reflPieceGreenMinConjecture`) and
  its `T ≤ 1` proof, and Section 5.4.2 fixed-point piecewise sum and Cases 1–3
  bounds.
- `MonotoneMethod.lean` — Section 6.1 monotone iterative method for nonlinear periodic reflection
  problems with piecewise constant arguments: Carathéodory nonlinearities
  `IsCaratheodoryFun`, lower/upper solutions (`IsLowerSolution`, `IsUpperSolution`), monotone
  integral operator `monotoneIterOp`, and uniform convergence to extremal solutions for positive and
  negative Green's kernels (Definitions 6.1–6.2, Theorems 6.3 and 6.4).
- `Example2Cert.lean` — Analytical rational-interval certification of `det A ≠ 0` and uniform strict
  positivity `1 / 20 ≤ \overline{H}_{21/100, 1/5}(t, s)` on `[-8 / 5, 8 / 5]^2` for Example 6.6.
- `Examples.lean` — Section 6 practical nonlinear hyperbolic-tangent examples (Examples 6.5 and 6.6,
  both general `λ` ranges and particular parameter specializations) and sector-uniqueness conjecture
  definitions.
- `ComparisonApplications.lean` — Sections 4.1–4.2 and 5.2 concrete applications: equivalences
  linking `IsReflPiecewiseSolution` to `IsGeneralNonlocalBVPSol`, `InOmega 1 T`, and
  `IsReflPieceBVPSolution`; `IsParamBVPSystem`, `IsIntervalParamBVPSystem`, and second-order
  (`n = 2`) `IsGeneralParamBVPSystem` instantiations on `reflPieceGreen`, `reflGreen`,
  `secondOrderGreen`, `simplePieceGreen`, and `simpleGreen`; concrete parameter-variation,
  monotonicity, sign-separation (`param_lt_of_reflPieceGreen_neg_pos_{M,m}`), and fixed-point
  theorems; and the guarded-vs-unguarded Eq. (4.10) discrepancy
  `igualdadM_unguarded_discrepancy`.
