# Formalization of `arXiv:2512.13185`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dominik Geißler and Tobias Winkler,
*Probabilistic Programming Meets Automata Theory: Exact Inference using Weighted Automata*
(`arXiv:2512.13185`).

## Source & Attribution

- **Title**: *Probabilistic Programming Meets Automata Theory: Exact Inference using Weighted Automata*
- **Author(s)**: Dominik Geißler, Tobias Winkler
- **Copyright**: Copyright © 2025 Dominik Geißler, Tobias Winkler (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2512.13185 (`arXiv:2512.13185v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, automata-theoretic constructions, operational soundness theorems, equations,
examples, and figures from the compiled source (`main.tex`) are
formalized inside `namespace Papers.arxiv_2512_13185` and proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical upstream carriers
from `Mathlib` (`MvPowerSeries`, `Matrix`, `OmegaCompletePartialOrder`, `PMF`,
`ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.geometricMeasure`) and `CslibFrontier`
(`Cslib.Probability.MarkovChain`, `Cslib.Probability.tsum_option_eq`).

### Modules

| Module | Summary |
| :--- | :--- |
| [Semiring.lean](Papers/arxiv_2512_13185/Semiring.lean) | `ω`-continuous semirings (`OmegaContinuousSemiring`), countable sums, Kleene star, block-matrix star identities, and `WeightedAutomaton` semantics `‖A‖ = I M* F` (`main.tex:587-589`). |
| [PathSemantics.lean](Papers/arxiv_2512_13185/PathSemantics.lean) | Admissible PGA labels (`r`, `r · X`), total probability mass, `IsPGF`, `IsNormalizedPGF`, `IsPGA`, `PMF` bridge, and multi-counter path-weight semantics (`main.tex:591-594, 609-610`). |
| [Operations.lean](Papers/arxiv_2512_13185/Operations.lean) | Exponent pushforward, transition substitution `A[X/1]`, two-step variable copying `X := Y`, Dirac/Bernoulli/Geometric PGAs, scaling, disjoint union, probabilistic choice, concatenation, and constant assignment (`Eq. (2)`) (`main.tex:596-608, 614, 630-678`). |
| [GuardProduct.lean](Papers/arxiv_2512_13185/GuardProduct.lean) | Commutative guard DFA product `guardProd` and PGA normalization `normalizePGA`, with `PMF.normalize` and `PMF.filter` bridges (`main.tex:614, 678-680, 719`). |
| [Semantics.lean](Papers/arxiv_2512_13185/Semantics.lean) | Rectangular guards (`RectGuard`), `FinGuardDFA` compilation, bundled `FinPGA`, loop-free `ReDiP` programs (`ReDiPProg`), automaton-transformer semantics `progSemantics`, small-step Markov chain `operationalMC` (`Cslib.Probability.MarkovChain`), and soundness (`main.tex:584-586, 612-616, 719`). |
| [Examples.lean](Papers/arxiv_2512_13185/Examples.lean) | Equation (1) geometric `1/2` PGA, Section 3 assignment `X := 1` on geometric `1/2`, Figure 1 Goldfish-Piranha program and 5-state posterior PGA (`P(P = 1 \| R = 1) = 2/3`), plus joint non-vacuity and sharpness witnesses (`main.tex:596-608, 620-627, 637-677, 682-714`). |
| [../arxiv-2512.13185.lean](Papers/arxiv_2512_13185/) | Top-level re-export module for `Papers.arxiv_2512_13185`. |

### Implementation Notes

- **Extended nonnegative coefficients for `ω`-continuity**: Section 2 (`main.tex:587-593`) instantiates weighted automata over an `ω`-continuous semiring of formal power series with nonnegative real coefficients. Because an `ω`-continuous semiring requires unconditional countable sums (so `M* = ∑_{i ∈ ℕ} M^i` is always defined even before imposing the PGF condition), we use `MvPowerSeries V ℝ≥0∞` as the ambient `ω`-continuous semiring, while restricting `admissibleLabels V` strictly to finite nonnegative real coefficients `r : ℝ≥0` (`r` and `r · X`) and defining `IsPGF f` by `totalMass f ≤ 1` (which guarantees every coefficient of a PGF is finite and in `[0, 1]`, as proved in `IsPGF.coeff_le_one` and `IsPGF.coeff_ne_top`).
- **Variable-to-variable assignment (`main.tex:678`)**: Section 3 lists variable-to-variable assignment as transition substitution; in the PGA model with admissible labels `r` and `r · Z`, preserving both source and target variables in `X := Y` (`X ≠ Y`) is realized by erasing `X` (`substOne x`) followed by two-step transition splitting (`copyVar y x`, replacing each `r · Y` edge by `p →^{r·Y} (p, q) →^X q`), while single-step transition renaming `A[X/Y]` is also provided as `substVar`.
- **Source copyright placeholder**: The compiled source preamble (`main.tex:428-431`) retains default `acmart` template commands (`\setcopyright{none}`, `\copyrightyear{2018}`); the attribution notice above records the 2025 preprint authors under the CC BY 4.0 license from `formalization.yaml`.

## Main Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2512_13185.*`) |
| :--- | :--- |
| `ω`-continuous semiring & weighted automaton semantics `‖A‖ = I M* F` (`L587-589`) | `OmegaContinuousSemiring`, `WeightedAutomaton`, `WeightedAutomaton.semantics`, `WeightedAutomaton.semantics_eq_matrix_mul` |
| Formal power series, admissible labels, PGF & PGA (`L591-594`) | `instOmegaContinuousSemiringMvPowerSeries`, `admissibleLabels`, `IsPGF`, `IsNormalizedPGF`, `IsPGA` |
| Multi-counter path-weight interpretation (`L609-610`) | `coeff_semantics_eq_path_sum`, `marginal_prob_eq_path_sum`, `pathInc_eq_card_var_transitions` |
| Eq. (1) (`eq:geom`, `L596-608`): Geometric(`1/2`) PGA & infinite support | `geomHalfExamplePGA`, `geomHalfExamplePGA_isPGA`, `geomHalfExamplePGA_infinite_support`, `eq_geom_coeff`, `eq_geom_first_three_terms`, `eq_geom_geometricMeasure` |
| Eq. (2) (`eq:semantics`, `L630-636`): Constant assignment `A[X/1] • A_{Dirac_X(n)}` | `assignConstPGA`, `assignConstPGA_semantics`, `coeff_assignConstPGA`, `concat_semantics`, `substOne_semantics` |
| Section 3 worked calculation (`L637-677`): `⟦X := 1⟧(Geom(1/2)) = X` | `assign_geom_one_substOne`, `assign_geom_one_semantics` |
| Automata-theoretic operations & normalization (`L614, 678-680, 719`) | `disjointUnion_semantics`, `probChoice_semantics`, `copyVar_semantics`, `guardProd_semantics`, `RectGuard.toFinGuardDFA_accepts`, `coeff_normalizePGA`, `normalize_guardProd_toPMF_eq_filter` |
| Soundness w.r.t. discrete-time Markov chain operational semantics (`L616`) | `operationalMC`, `operationalMC_pow_eq_bigStep`, `pgaTransformer_sound_operationalMC`, `pgaTransformer_normalized_posterior_sound` |
| Figure 1 (`fig:example-pga`, `L620-627, 682-714`): Goldfish-Piranha problem | `goldfishPiranhaProg`, `goldfishPiranhaFigPGA`, `goldfishPiranhaFigPGA_isPGA`, `goldfishPiranhaFigPGA_semantics`, `goldfishPiranhaProg_normalized_eq_figPGA`, `goldfishPiranha_posterior_piranha_prob`, `goldfishPiranha_operationalMC_posterior` |
