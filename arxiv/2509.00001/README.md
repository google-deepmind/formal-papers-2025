# Continuous Donoho–Elad Spark Uncertainty Principle (`arXiv:2509.00001`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **K. Mahesh Krishna**, *Continuous Donoho-Elad Spark Uncertainty Principle* (`arXiv:2509.00001v1`, `CONTINUOUS_SPARK.tex`).

## Formalization Notes

No mathematical statement discrepancies were found in the compiled LaTeX source (`CONTINUOUS_SPARK.tex`) of K. Mahesh Krishna, *Continuous Donoho-Elad Spark Uncertainty Principle* (`arXiv:2509.00001v1`, 2025).

### Formalization Notes on Standing Mathematical Conventions

1. **Distinctness in Problem 1.1 and Problem 2.2 (`CONTINUOUS_SPARK.tex`, lines 121–124 and 206–211)**: When characterizing a unique $\ell^0$-minimization solution $c$ to $\theta_\tau^* d = h$ (respectively $f$ to $Ag = v$), the informal statement writes that every feasible $d$ satisfies $\|d\|_0 > \|c\|_0$, leaving $d \neq c$ implicit (explicitly supplied as $g \neq f$ in the proof of Theorem 2.3(ii) on line 243). Both `FiniteFrame.IsUniqueFrameL0Solution` and `Papers.arxiv_2509_00001.IsUniqueMeasureL0Solution` include the explicit $d \neq c$ (respectively $g \neq f$) guard.
2. **Extended value `⊤` (`∞`) for injective operators and linearly independent families (Definition 1.2, Theorem 1.3, Theorem 1.4, Theorem 2.3)**: When $\{\tau_j\}$ is linearly independent or $\ker(A) = \{0\}$, the infimum over nonzero kernel elements is over the empty set, yielding `⊤` (`∞`) in `ℕ∞` (for `FiniteFrame.frameSpark`) and `ℝ≥0∞` (for `continuousSpark`). All uncertainty and sparsity theorems hold uniformly in `ℕ∞` and `ℝ≥0∞`, including the `⊤` case.
3. **Theorem 1.4(i) generality (`CONTINUOUS_SPARK.tex`, lines 144–154)**: Both `FiniteFrame.exists_atmost_one_l0Encard_le_iff_lt_frameSpark` (`donoho_elad_spark_sparsity_iff`) and the restricted range version `donoho_elad_spark_sparsity_iff_finRange` (`1 ≤ k ≤ Fintype.card ι`) hold unconditionally for every `τ : ι → E` in any inner product space over `𝕜` (`[RCLike 𝕜]`).

## Source & Attribution

- **Title**: *Continuous Donoho-Elad Spark Uncertainty Principle*
- **Author(s)**: K. Mahesh Krishna (School of Mathematics and Natural Sciences, Chanakya University Global Campus)
- **Copyright**: Copyright © 2025 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2509.00001](https://arxiv.org/abs/2509.00001) (`arXiv:2509.00001v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2509_00001.lean`, `Papers/arxiv_2509_00001/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, bridges, and concrete witnesses are proved unconditionally in **Lean under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorems and no unproven conjecture assumptions.

- **Section 1 — Discrete Frame Spark & Donoho–Elad Theory**:
  - Normalized finite frames (`FiniteFrame.IsNormalized`), pointwise unit normalization (`FiniteFrame.normalizeFrame`), preservation of frame bounds under normalization, the Han–Kornelson span characterization in finite dimension, adjointness of `TauCeti.synthesisMap` to `TauCeti.analysisMap`, and surjectivity of the synthesis map for finite frames.
  - Extended-natural frame spark `FiniteFrame.frameSpark` (`⨅` over linearly dependent finite subfamilies in `ℕ∞`), equivalence with the synthesis-kernel `ℓ⁰`-infimum and with `Matrix.spark` (Definition 1.2), and the discrete Donoho–Elad Spark Uncertainty Principle (Theorem 1.3) and Spark Sparsity Theorem parts (i)–(ii) (Theorem 1.4) for Problem 1.1, built on `PaperLib.Analysis.InnerProductSpace.FrameSpark`.
- **Section 2 — Continuous Spark & Measure-Space `ℓ⁰`-Recovery**:
  - The `𝕜`-submodule `measurableFunctions Ω 𝕜` ($\mathcal{M}(\Omega, \mu)$) of Borel-measurable functions $\Omega \to \mathbb{K}$ over any `[RCLike 𝕜]` scalar field (`ℝ` or `ℂ`).
  - Continuous spark `continuousSpark μ A : ℝ≥0∞` for any `𝕜`-linear map $A : \mathcal{W} \to \mathcal{V}$ from a subspace $\mathcal{W} \le \mathcal{M}(\Omega, \mu)$, the Continuous Donoho–Elad Spark Uncertainty Principle (Theorem 2.1, `continuousSpark_le_measure_support_add`), unique `ℓ⁰`-solution predicate `IsUniqueMeasureL0Solution` (Problem 2.2), and both parts of the Continuous Donoho–Elad Spark Sparsity Theorem (Theorem 2.3), including the `ℝ≥0∞` case `continuousSpark μ A = ⊤`.
- **Bridges, Concrete Witnesses & Open Converse Question**:
  - Exact counting-measure bridge (`continuousSpark_count_synthesisMap_eq_frameSpark`, `isUniqueMeasureL0Solution_count_synthesisMap_iff`) showing Section 2 generalizes Section 1 on finite discrete measure spaces.
  - Non-degenerate `(ℝ, volume)` piecewise-constant witness (`stepThreeSubspace`, `stepThreeMomentMap`) with `continuousSpark volume (stepThreeMomentMap 𝕜) = 3`, jointly verifying Theorem 2.3(i)–(ii) and threshold sharpness.
  - Explicit counterexamples addressing the open question at the end of Section 2 (`CONTINUOUS_SPARK.tex`, line 260) showing why the converse of Theorem 2.3(i) fails both under discrete counting measure at non-integral `r = 1 / 2`, on a non-splittable subspace of `(ℝ, volume)`, and even on the full space `W = ⊤` over `(ℝ, volume)` via an unattained-infimum quotient map.

## Section-to-Module Mapping

| Paper Section (`arXiv:2509.00001`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Entrypoint export | `Papers/arxiv_2509_00001.lean` | Re-exports all four submodules below |
| §1 Introduction (frames, normalization, Problem 1.1, Definition 1.2, Theorem 1.3, Theorem 1.4) | `Papers/arxiv_2509_00001/DiscreteBackground.lean` | `discrete_isFrame_iff_span_range_eq_top`, `discrete_normalization_preserves_frame`, `discrete_synthesis_adjoint_and_surjective`, `discrete_spark_eq_ker_synthesisMap`, `donoho_elad_spark_uncertainty_principle`, `donoho_elad_spark_sparsity_iff`, `donoho_elad_spark_sparsity_iff_finRange`, `donoho_elad_spark_sparsity_uniqueSolution` |
| §2 Continuous Spark ($\mathcal{M}(\Omega, \mu)$, `Spark(A)`, Theorem 2.1, Problem 2.2, Theorem 2.3) | `Papers/arxiv_2509_00001/ContinuousSpark.lean` | `measurableFunctions`, `continuousSpark`, `continuousSpark_le_measure_support_add`, `IsUniqueMeasureL0Solution`, `eq_of_apply_eq_of_measure_support_le`, `exists_atmost_one_measure_support_le_nnreal`, `exists_atmost_one_measure_support_le`, `isUniqueMeasureL0Solution_of_measure_support_lt_half` |
| Counting-measure bridge & `(ℝ, volume)` non-vacuity and sharpness witnesses | `Papers/arxiv_2509_00001/Witnesses.lean` | `continuousSpark_count_synthesisMap_eq_frameSpark`, `isUniqueMeasureL0Solution_count_synthesisMap_iff`, `stepThreeSubspace`, `stepThreeMomentMap`, `continuousSpark_stepThreeMomentMap`, `exists_atmost_one_stepThreeMomentMap_le_one`, `isUniqueMeasureL0Solution_stepThreeMomentMap_one`, `not_isUniqueMeasureL0Solution_stepThreeMomentMap_two` |
| §2 Converse-failure witnesses (open question at `CONTINUOUS_SPARK.tex:260`) | `Papers/arxiv_2509_00001/ConverseFailure.lean` | `exists_count_converse_failure`, `exists_volume_converse_failure_subspace`, `exists_volume_converse_failure_top` |

Reusable finite-frame spark and normalization infrastructure extending `PaperLib.Analysis.InnerProductSpace.FiniteFrame` resides in `PaperLib/Analysis/InnerProductSpace/FrameSpark.lean`.

See `## Formalization Notes` for formalization notes on `arXiv:2509.00001`.
