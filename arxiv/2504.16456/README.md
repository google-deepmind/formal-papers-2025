# Formalization of *A measure-theoretic expansion exponent*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Example 4 (`main.tex`, lines 185–195; `arXiv:2504.16456`)**

   - **Compiled source statement**: *"If $T:X\to X$ is a distance-preserving map of a Lindelöf metric space, then $E_\mu(T)\leq 0$ for all Borel probability measure $\mu$."*
   - **Note**: In the proof (line 193), the assumption $0 < E_\mu(T)$ with witnesses $k > 1$ and $\varepsilon > 0$ gives
     $$\mu\bigl(\{y \in B(x, \varepsilon) \mid d(T(x), T(y)) < k\, d(x, y)\}\bigr) = 0$$
     for all $x \in X$. For a distance-preserving map $T$ and $k > 1$, the strict inequality $d(x, y) < k\, d(x, y)$ holds for $y \in B(x, \varepsilon)$ if and only if $y \neq x$, because at the center $y = x$ one has $0 < k \cdot 0$ false. Hence the failure set equals the punctured ball $B(x, \varepsilon) \setminus \{x\}$, rather than the full open ball $B(x, \varepsilon)$. On a space with isolated points and an atomic measure, the conclusion $E_\mu(T) \le 0$ fails.
   - **Lean counterexample**: In `Papers/arxiv_2504_16456/Examples.lean`, `Papers.arxiv_2504_16456.erratum_example_4_twoPt_dirac` exhibits the compact (hence Lindelöf) metric space $X = \{0, 1\} \subseteq \mathbb{R}$ with its Borel $\sigma$-algebra, the distance-preserving identity map $T = \mathrm{id}_X$, and the Borel probability measure $\mu = \delta_0$, proving `expansionExponentMeasure id μ = ⊤` and `0 < expansionExponentMeasure id μ`.
   - **Amended statements**: In `Papers/arxiv_2504_16456/Examples.lean`, the claim holds under either of two sharp hypotheses ruling out mass on isolated points:
     - `Papers.arxiv_2504_16456.example_4_of_nullSingletonClass`, adding `[NullSingletonClass μ]` ($\mu(\{x\}) = 0$ for all $x \in X$, matching the nonatomic setting noted in line 238);
     - `Papers.arxiv_2504_16456.example_4_of_perfectSpace`, adding `[PerfectSpace X]` ($X$ has no isolated points, so every $z \in X$ lies in $B(x, \varepsilon) \setminus \{x\}$ for a nearby $x$).

## Source & Attribution

- **Title**: *A measure-theoretic expansion exponent*
- **Author(s)**: C. A. Morales
- **Copyright**: Copyright © 2025 C. A. Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16456 (`arXiv:2504.16456v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, examples, theorems, and corollaries of C. A. Morales, *"A measure-theoretic expansion exponent"* (`arXiv:2504.16456`, submitted April 23, 2025). Every theorem and example is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `sorry`s.

- **Example 4 hypothesis repair**: The unguarded statement of Example 4 in `arXiv:2504.16456` fails when the measure has isolated atoms (`erratum_example_4_twoPt_dirac`). Both sharp amended versions (`example_4_of_nullSingletonClass` assuming `NullSingletonClass μ`, and `example_4_of_perfectSpace` assuming `PerfectSpace X`) are formalized; see `## Formalization Notes`.
- **Empty-space edge case in Theorem A**: The infimum identity `expansionExponent_eq_iInf_measure` holds on every pseudometric measurable space, whereas attainment by a probability measure (`theorem_A`) requires `[Nonempty X]` (since no probability measure exists on an empty space).

All declarations in `Papers/arxiv_2504_16456/` live inside `namespace Papers.arxiv_2504_16456`, built over canonical types and theorems from `Mathlib` and reusable library modules in `PaperLib`.

## Section-to-Module Mapping

| Source section / result (`main.tex`) | Lean module & declarations |
|:--- |:--- |
| Section 1 (`E(T)`, `E_μ(T)`, local expansion, uniform `μ`-discreteness, countable convex combinations of Diracs, expanding small distances) | [`Papers/arxiv_2504_16456/ExpansionExponent.lean`](Papers/arxiv_2504_16456/ExpansionExponent.lean): `expansionExponent`, `expansionExponentMeasure`, `ExpandsSmallDistances`, `IsLocallyExpandingPt`, `IsUniformlyMeasureDiscrete`, `IsCountableConvexCombDirac` |
| Section 1, Example 1 | [`Papers/arxiv_2504_16456/Examples.lean`](Papers/arxiv_2504_16456/Examples.lean): `example_1_dirac`, `example_1_continuous_witness` |
| Section 1, Example 2 | [`Papers/arxiv_2504_16456/Examples.lean`](Papers/arxiv_2504_16456/Examples.lean): `example_2_const_iff`, `example_2_separable_convexCombDirac` |
| Section 1, Example 3 | [`Papers/arxiv_2504_16456/Examples.lean`](Papers/arxiv_2504_16456/Examples.lean): `example_3_convexComb`, `example_3_min_le_convexComb`, `example_3_convex_superlevel`, `example_3_mono_ac` |
| Section 1, Example 4 | [`Papers/arxiv_2504_16456/Examples.lean`](Papers/arxiv_2504_16456/Examples.lean): `example_4_of_nullSingletonClass`, `example_4_of_perfectSpace`, `erratum_example_4_twoPt_dirac` |
| Section 1–2, Theorem A & Corollary 1 | [`Papers/arxiv_2504_16456/MinimumTheorem.lean`](Papers/arxiv_2504_16456/MinimumTheorem.lean): `expansionExponentMeasure_sum_le`, `expansionExponent_eq_iInf_measure`, `theorem_A`, `corollary_1` |
| Section 1–2, Theorem B & Corollary 2 | [`Papers/arxiv_2504_16456/ExpansiveMeasure.lean`](Papers/arxiv_2504_16456/ExpansiveMeasure.lean): `theorem_B_with`, `theorem_B`, `corollary_2`; reuses `Dynamics.IsPositivelyExpansiveMeasure`, `Dynamics.IsPositivelyExpansive.isPositivelyExpansiveMeasure`, and `Dynamics.not_isPositivelyExpansiveMeasure_of_equicontinuousAt_prob` from `PaperLib.Dynamics.Topological.MeasureExpansive` |
| Section 1–2, Ergodicity, Theorem C & Corollary 3 | [`Papers/arxiv_2504_16456/EntropyCapacity.lean`](Papers/arxiv_2504_16456/EntropyCapacity.lean): `ergodic_iff_measurePreserving_and_strictInvariant`, `theorem_C`, `corollary_3`; reuses `MeasureTheory.upperCapacity`, `MeasureTheory.limsup_log_div_negLog_comp_inv_pow_sub_one_eq` (`PaperLib.MeasureTheory.Measure.UpperCapacity`) and `MeasureTheory.tendsto_katokNonStrictUpperScaleEntropy_eq_kolmogorovSinaiEntropy` (`PaperLib.Dynamics.Ergodic.KolmogorovSinai.NonStrictKatok`) |

## Building & Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2504_16456'
lake exe runLinter --no-build
```
