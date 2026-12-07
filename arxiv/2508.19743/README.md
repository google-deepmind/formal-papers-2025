# Superoptimal Continued Fractions (`arXiv:2508.19743v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Slade Sanderson, *Superoptimal continued fractions*, `arXiv:2508.19743v2`,
DOI [`10.1090/proc/17626`](https://doi.org/10.1090/proc/17626), *Proceedings of the American
Mathematical Society*.

## Formalization Notes

The following notes record two exact statement discrepancies identified while formalizing the
compiled source (`superoptimal_continued_fractions.tex`,
`arXiv:2508.19743v2`), together with compiling counterexamples satisfying all standing assumptions
of the paper and adjusted formulations in Lean 4.

### 1. Contraction Initial Convention (Definition 2.1, Theorem 2.2, line 215)

- **Source statement**: In Definition 2.1, for an irrational `x = [a_0; a_1, a_2, …]`
  and a strictly increasing sequence `(n_k)_{k ≥ 0}`, the auxiliary convention
  `q_{[0, n_0]} := p_{[1, n_0]}` is given (`= p_{n_0}` only when `a_0 = 0`, where `p_{[1, n_0]}` is
  the numerator of `[0; a_1, …, a_{n_0}]`).
- **Note**: When `a_0 ≠ 0`, `p_n(x) = a_0 * q_n(x) + p_{[1, n]}(x)` (as in `\S 2.1`, lines
  199–205). Setting `q_{[0, n_0]} := p_{[1, n_0]}` drops `a_0 * q_{n_0}`, giving leading term
  `β_0 = p_{[1, n_0]} / q_{n_0}` instead of `p_{n_0} / q_{n_0}` and shifting every convergent of the
  contraction by `-a_0`, so the contraction converges to `x - a_0 ≠ x`.
- **Compiling counterexample**: `Papers.arxiv_2508_19743.erratum_contraction_nonzero_head_disproof`
  in `Papers/arxiv-2508.19743/HurwitzExample.lean` (built on
  `GenContFract.contraction_nonzero_head_sharpness_witness`) exhibits `x = √2 = [1; 2, 2, …]`
  (`a_0 = 1`) and `n_k = 2 * k`, showing that the literal `p_{[1, n_0]}` convention yields
  `β_0 = 0 ≠ 1`, convergents `0, 2/5, 12/29, …`, and limit `√2 - 1 ≠ √2`.
- **Formalization**: Setting `q_{[0, n_0]} := p_{n_0}(x) = a_0 * q_{[1, n_0]} + p_{[1, n_0]}` makes
  Seidel's convergent identity and convergence theorem (`GenContFract.convs_contractionReal`,
  `GenContFract.tendsto_convs_contractionReal`) hold unconditionally for every integer `a_0 : ℤ` and
  every strictly increasing `(n_k)_{k ≥ 0}`.

### 2. Bottom-Boundary Escape at `y = 0` in Jump Regions ((17), lines 428–437)

- **Source statement**: For integer `b > 1`, `Δ = [0, 1) × [0, 1/b]`, `W ∈ \mathcal{W}_b`, and
  `a ≥ b`, (17) asserts that `\mathcal{G}_Δ(z) = \mathcal{G}^{|W| + 1}(z)` and
  `M_Δ(z) = [[p(W), p(Wa)], [q(W), q(Wa)]]` for every `z ∈ Δ_W(a)`.
- **Note**: When `y = 0`, `|W| ≥ 2`, and `W` begins with `[1, b - 1]`, the second iterate
  `\mathcal{G}^2(x, 0)` has `y_2 = (b - 1 + 1/(1 + 0))^{-1} = 1/b`, which already lies in
  `Δ = [0, 1) × [0, 1/b]`, so the hitting time is `j_Δ(x, 0) = 2 < |W| + 1`.
- **Compiling counterexample**: `Papers.arxiv_2508_19743.erratum_jump_zero_y_disproof` in
  `Papers/arxiv-2508.19743/JumpExample.lean` (and `jumpCF_erratum_guard_witness` in
  `Papers/arxiv-2508.19743/JumpCF.lean`) exhibits the irrational periodic point
  `x = [0; 1, 1, 2, 1, 1, 2, …] ∈ (0, 1)` for `b = 2`, `W = [1, 1] ∈ \mathcal{W}_2`, and `a = 2`:
  `(x, 0)` enters `Δ` infinitely often and lies in `Δ_{[1, 1]}(2)`, yet
  `hittingTime (jumpRegion 2) (x, 0) = 2 ≠ 3`,
  `inducedNakadaMap (jumpRegion 2) (x, 0) ≠ nakadaMap^[3] (x, 0)`, and
  `inducedMatrix (jumpRegion 2) (x, 0) ≠ [[p([1, 1]), p([1, 1, 2])], [q([1, 1]), q([1, 1, 2])]]`.
- **Formalization**: Requiring either `0 < z.2` or that `W` does not begin with `[1, b - 1]` (of
  length `≥ 2`) restores exact equality in `hittingTime_jumpRegion_eq`,
  `inducedNakadaMap_jumpRegion_eq`, `inducedMatrix_jumpRegion_eq`, and `inducedMatrix_fib_eq`. For
  every point `(x, 0) ∈ Δ`, every forward induced iterate `k ≥ 1` has `0 < (z_k^Δ).2`, so the
  condition holds automatically for all `k ≥ 1`.

## Source & Attribution

- **Title**: *Superoptimal continued fractions*
- **Author(s)**: Slade Sanderson
- **Copyright**: Copyright © 2026 Slade Sanderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19743 (`arXiv:2508.19743v2`); DOI:
  https://doi.org/10.1090/proc/17626; *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All definitions, propositions, theorems, corollaries, and worked numerical examples in the compiled
source (`superoptimal_continued_fractions.tex`, lines 1–693,
formalized from `arXiv:2508.19743v2`) are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or unproved hypotheses. Two compiled
statement discrepancies (together with compiling counterexamples on genuine continued-fraction and
Nakada-extension objects) are documented and amended in `## Formalization Notes`. No
external `megatheorem` axioms or unproved conjecture binders are used; only concrete numerical plot
visualizations (Figures 1–5, including Figure 4 / `figures/approx_coefs.png`) are outside the
formalization scope as graphical assets, while all mathematical regions, branch equations, and
transfer-matrix formulas shown in Figures 1–5 are proved.

## Module Architecture

### Paper Modules (`Papers/arxiv-2508.19743/`)

All paper-specific declarations live strictly inside `namespace Papers.arxiv_2508_19743` and are
re-exported by [`Papers/arxiv-2508.19743.lean`](Papers/arxiv_2508_19743/):

- [`Basic.lean`](Papers/arxiv_2508_19743/Basic.lean):
  - **Superoptimal continued fractions**: unique denominator index `rcfDenIndex`, GCF-expansion
    predicate `IsGcfExpansion` (with explicit nonzero-denominator and `convs = convs'` guards), and
    `EReal`-valued `liminf` definition `IsSuperoptimal` (handling infinite acceleration rate
    `n(k) / k → +∞`).
  - **Induced Nakada system**: hitting time `hittingTime`, induced map `inducedNakadaMap`,
    conditional measure `inducedNakadaMeasure`, induced orbit `inducedOrbit`, cumulative return
    sum `hitTimeSum`, infinite-entry predicate `EntersInfinitelyOften`, measure preservation and
    ergodicity (`ergodic_inducedNakadaMap`), and Abramov's entropy formula
    (`kolmogorovSinaiEntropy_inducedNakadaMap` and `kolmogorovSinaiEntropy_inducedNakadaMap_toReal`).
  - **Möbius matrices and induced contractions**: guarded matrix iterate formula
    `iterate_nakadaMap_eq_mobius`, induced contraction `inducedContraction`, transfer matrix
    `inducedMatrix`, induced GCF coefficients `inducedAlpha`/`inducedBeta`, Seidel convergent
    identities, and `induced_determines_cf_alg`.
- [`Superoptimal.lean`](Papers/arxiv_2508_19743/Superoptimal.lean):
  - Approximation-coefficient function `approxFunc` (`g(x, y) = y / (1 + x * y)`), orbit identity
    `approxCoeff_eq_approxFunc_iterate_nakadaMap`, main `(ε, C)`-superoptimality theorem
    `ae_isSuperoptimal_inducedContraction`, metric-entropy Lévy laws
    `ae_tendsto_log_cfDenSeq_and_error_entropy`, and induced-contraction Lévy growth and error
    rates (`ae_tendsto_log_inducedContraction_den_and_error_entropy` and
    `ae_tendsto_log_inducedContraction_den_and_error`).
- [`JumpCF.lean`](Papers/arxiv_2508_19743/JumpCF.lean):
  - Jump regions `jumpRegion b = [0, 1) × [0, 1 / b]` (`b > 1`), `(1 / b, log 2 / log (1 + 1 / b))`
    superoptimality (`ae_isSuperoptimal_jumpCF`), strict speed improvement over Bosma's optimal
    continued fraction at `b = 2` (`jumpCF_two_faster_than_optimalCF`), symbolic word partitions
    `jumpRegionWord` and `jumpRegionWordDigit`, induced map/matrix/GCF formulas, the 1D
    jump-transformation factor measure `map_fst_inducedNakadaMeasure_jumpRegion`, and Fibonacci
    continued fractions (`fibRegion`, `fibRegionDigit`, `inducedMatrix_fib_eq`, golden-ratio
    tail domain characterization, and infinite-entry theorem for transcendental `x ∈ (0, 1)`).
- [`JumpFactor.lean`](Papers/arxiv_2508_19743/JumpFactor.lean):
  - First-entry times `gaussEntryTime` and jump transformations `jumpTransform A` of the Gauss
    map, the 1D factor map `jumpFactorMap b` satisfying `jumpFactorMap b ∘ π = π ∘ 𝒢_Δ` on
    `nakadaIrrDomain` and `ν̄_Δ`-a.e., measure preservation and ergodicity of
    `(jumpFactorMap b, genGaussMeasure b)`, explicit Figure 2 branch formulas (`b = 2`) on every
    Fibonacci cell `fibRegionDigit n a`, and the generalized `J_A` theorem for
    `Δ = nakadaMap '' (A ×ˢ [0, 1])` establishing `jumpInducedMeasure A = π_*(ν̄_Δ)` as an ergodic
    ACIP for `jumpTransform A`.
- [`PiDigits.lean`](Papers/arxiv_2508_19743/PiDigits.lean):
  - Machin's identity (`machin_formula`), alternating `arctan` Taylor bounds, 26-digit rational
    enclosure of `π`, irrationality of `piFrac = π - 3`, and certification of the first 21 RCF
    partial quotients and convergents of `π - 3`.
- [`JumpExample.lean`](Papers/arxiv_2508_19743/JumpExample.lean):
  - Explicit cumulative hitting times (`[0, 1, 2, 4, 8, 10, 12, 13, 16, 17, 18, 19, 21]`), orbit
    regions, GCF digits, and first 12 convergents of the Fibonacci continued fraction of `π - 3`,
    plus `erratum_jump_zero_y_disproof`.
- [`LegendreHurwitzCF.lean`](Papers/arxiv_2508_19743/LegendreHurwitzCF.lean):
  - Legendre `(ε₀, log 2 / ε₀)`-superoptimal continued fractions (`0 < ε₀ ≤ 1 / 2`,
    `legendre_socf`), Hurwitz–Borel `(1 / √5, √5 * log 2)`-superoptimal continued fractions defined
    for every irrational `x ∈ (0, 1)` (`hurwitz_socf`), iterated `approxFunc` identity, explicit
    hitting-time partition (`Δ_1, Δ_{2,1}, Δ_{2,2}, Δ_3`), dynamical proofs of Borel's and Hurwitz's
    theorems from `j(z) ≤ 3` (`borel_of_hittingTime_hurwitzRegion_le_three` and
    `hurwitz_of_hittingTime_hurwitzRegion_le_three`), emptiness of `Δ_{2,2}(a)` for `a ∈ {1, 2, 3}`,
    nonemptiness of all remaining cells, and cell-wise transfer matrices.
- [`HurwitzExample.lean`](Papers/arxiv_2508_19743/HurwitzExample.lean):
  - Hurwitz–Borel continued fraction orbit regions, GCF digits, and first 12 convergents of `π - 3`
    (with proof that they exhaust `{q : ℚ | Real.approxCoeff (π - 3) q < 1 / √5}`), compiling
    counterexample `erratum_contraction_nonzero_head_disproof`, and
    `superoptimal_legendre_hurwitz_nonvacuity`.

### Reusable Library Modules (`PaperLib/`)

Paper-independent mathematical infrastructure added under `PaperLib/` and proved strictly under
standard Lean axioms:

- `PaperLib.Algebra.ContinuedFractions.Contraction`: Möbius actions on `ℝ`, continued-fraction
  step and block matrices, Plücker splitting identities, and Seidel's 1855 contraction theorem for
  general sequences.
- `PaperLib.Algebra.ContinuedFractions.DiophantineOptimality`: approximation coefficient
  `Real.approxCoeff`, Legendre's theorem with optimality of `1 / 2`, and Borel's three-convergent
  and Hurwitz's `1 / √5` theorems with golden-ratio sharpness.
- `PaperLib.Algebra.GeneralisedGaussKuzmin.Levy`: Gauss-measure integral of `log x`, Gauss
  orbit product identities, and Lévy's First and Second Theorems.
- `PaperLib.Algebra.GeneralisedGaussKuzmin.NakadaExtension`: Nakada's planar natural extension
  `(nakadaDomain, nakadaMeasure, nakadaMap)` and measure-preserving marginals.
- `PaperLib.Algebra.GeneralisedGaussKuzmin.NakadaErgodicity`: bimeasurable irrational core
  `nakadaIrrEquiv`, ergodicity of `(nakadaMap, nakadaMeasure)` via bilateral natural extensions,
  Jager's equidistribution along `[0, 1) × {0}`, and cumulative return-time asymptotics.
- `PaperLib.Algebra.GeneralisedGaussKuzmin.Entropy`: Rohlin's formula
  `kolmogorovSinaiEntropy gaussMap gaussMeasure = π ^ 2 / (6 * log 2)` and Nakada natural
  extension entropy `kolmogorovSinaiEntropy nakadaMap nakadaMeasure = π ^ 2 / (6 * log 2)`.
- `PaperLib.Dynamics.Flow.SuspensionMeasure.InducedEntropy` & `InducedEntropyWitnesses`: Kac's
  return-time integral formula, conditional ergodicity, and Abramov's entropy formula for
  Kakutani's induced transformation `kolmogorovSinaiEntropy (inducedMap e A) (μ[|A])`.
