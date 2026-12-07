# Formalization of *Average Kernel Sizes -- Computable Sharp Accuracy Bounds for Inverse Problems*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, corollaries, and model
instantiations from:

- **Authors**: Nina M. Gottschling, David Iagaru, Jakob Gawlikowski, Ioannis Sgouralis
- **Title**: *Average Kernel Sizes -- Computable Sharp Accuracy Bounds for Inverse Problems*
- **Source**: `arXiv:2510.10229v2` (`arxivedited.tex`), `CC BY 4.0`

## Source & Attribution

- **Title**: *Average Kernel Sizes -- Computable Sharp Accuracy Bounds for Inverse Problems*
- **Author(s)**: Nina M. Gottschling, David Iagaru, Jakob Gawlikowski, Ioannis Sgouralis
- **Copyright**: Copyright © 2025 Nina M. Gottschling, David Iagaru, Jakob Gawlikowski, Ioannis Sgouralis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10229 (`arXiv:2510.10229v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers.arxiv_2510_10229` (together with the supporting library module
`PaperLib.Probability.Concentration.UStatisticHoeffding`) are verified with zero `sorry`s
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero external
axioms or `megatheorem`s are used.

Every compiled mathematical definition, construction, lemma, theorem, corollary, and model
setup in `arxivedited.tex` is formalized. Numerical tables,
empirical benchmark plots (`demo_A2_A3_A4_A5.png`, Table 1, Table 2, and RMSE scatter plots),
an externally referenced supplementary manuscript (`Section SM` / companion GitHub code) that
is not part of the compiled LaTeX source, and Python simulation pipelines are outside the
compiled proof scope (though the exact linear-algebraic sharpness witness and Moore--Penrose
reflection identity referenced in `Section SM` are formalized directly). Four minor
statement discrepancies in the source preprint are repaired in the main theorems and equipped
with explicit counterexamples under standard Lean axioms in
[`Papers/arxiv_2510_10229/ErrataWitnesses.lean`](Papers/arxiv_2510_10229/ErrataWitnesses.lean), as documented below
under `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2510_10229.lean`](Papers/arxiv_2510_10229/): root barrel exporting all submodules
  in `namespace Papers.arxiv_2510_10229`.
- [`Papers/arxiv_2510_10229/Defs.lean`](Papers/arxiv_2510_10229/Defs.lean): forward problems, feasible sets
  (`eq:feasset`), noise models (`eq:noisemodels`), Hausdorff empirical reconstruction error
  (`eq:empiricalerror`), accuracy limits (`eq:empiricalerrorlimit`), regularized decoders
  (`eq:regsolvers`), Algorithm 1 (`alg:feasset`), block reindexing maps (`eq:mapindiexdown`,
  `eq:mapindices2`), and average kernel size (`eq:lowerboundogboiz0`, `eq:lowerboundogboiz`).
- [`Papers/arxiv_2510_10229/AccuracyBounds.lean`](Papers/arxiv_2510_10229/AccuracyBounds.lean): Theorem
  `thm:lowerboundapprx` (unconditional lower bound for set-valued, nonempty-bounded,
  single-valued, and `ℝ≥0∞` decoders; `IsNonemptyBoundedDecoder` characterization of
  `accuracyLimit`; existence of optimal minimizers via `SeparationQuotient` compactness;
  singleton attainment with explicit block `IsMinOn` characterization and upper bound under
  distinct measurements; Lipschitz-on-`M₂` and regularized decoder corollaries including `F(z, 0)`;
  Remark 3.4 on finite datasets including injective `N_max = |M₁|`; and a nondegenerate witness
  on `EuclideanSpace ℝ (Fin 2)`).
- [`Papers/arxiv_2510_10229/FastLowerBound.lean`](Papers/arxiv_2510_10229/FastLowerBound.lean): Theorem `lem:lemmasym`
  (Moore--Penrose kernel projection, symmetrized dataset `eq:reflected_null`, average symmetric
  kernel size lower bound, and factor-2 sharp upper bounds for both single-valued and set-valued
  decoders), Section 4.1.1 localization microscopy (`eq:forwardmicro`, `eq:illposedmicro`, and
  spatial-projection pseudo-metric `microscopySpatialPseudoMetric` with `SeparationQuotient`
  properness), Section 4.2.1 multi-spectral satellite downsampling (`sec:satsr`), and exact
  linear-algebraic sharpness witness (`Section SM 1`).
- [`Papers/arxiv_2510_10229/Disintegration.lean`](Papers/arxiv_2510_10229/Disintegration.lean): Section 5
  measure-disintegration setup (`normSignalMeasure`, `normMeasMeasure`, `restrictedForward`),
  asymptotic average kernel size (`eq:kersizegudd`) and domain-restricted set-integral identities,
  direct proof of the asymptotic lower bound `(1/2) * Γ ≤ E(φ)`
  (`[Gottschling et al. 2023, Theorem 3.9]`), and Figure `fig:comaprisondiag` scaling identities.
- [`Papers/arxiv_2510_10229/KernelConvergence.lean`](Papers/arxiv_2510_10229/KernelConvergence.lean): Theorem
  `thm:convavgalgnon` via U-statistic Hoeffding concentration (`UStatisticHoeffding`),
  per-block concentration, both tail (`≤ c`) and event-probability (`≥ 1 - c`) forms for
  `sampleAverageKernelSizePow` and `averageKernelSize`, sample-complexity sufficiency with
  repaired `⌊N₀/2⌋` threshold, union-bound convergence under `N(K) / log K → ∞`, and
  unconditional block-independent convergence valid for every `N(K) ≥ 2`.
- [`Papers/arxiv_2510_10229/EmpiricalErrorConvergence.lean`](Papers/arxiv_2510_10229/EmpiricalErrorConvergence.lean):
  Lemma `lem:avererrconv` (both tail and `1 - c` probability bounds plus convergence in
  probability), Corollary `thm:finitesampleconsistency` (union-bound and block-independent
  double-limit consistency both from abstract convergence in probability and directly from
  i.i.d. sampling), and a joint non-vacuity instantiation on `M₁ = [-1, 1]²`, `E = [-1, 1]`.
- [`Papers/arxiv_2510_10229/ErrataWitnesses.lean`](Papers/arxiv_2510_10229/ErrataWitnesses.lean): formal counterexamples
  under standard Lean axioms for the four discrepancies documented under `## Formalization Notes`.
- [`PaperLib/Probability/Concentration/UStatisticHoeffding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/UStatisticHoeffding.lean):
  paper-independent Hoeffding exponential MGF and tail concentration bounds for complete ordered
  U-statistics (`ProbabilityTheory.orderedUStatistic`).

## Formalization Notes

During formalization of `arxivedited.tex` (`arXiv:2510.10229v2`),
four minor statement discrepancies were observed, proved via explicit counterexamples under
standard Lean axioms in [`Papers/arxiv_2510_10229/ErrataWitnesses.lean`](Papers/arxiv_2510_10229/ErrataWitnesses.lean),
and paired with sharp repaired theorems:

1. **Theorem `thm:lowerboundapprx` — Distinct Measurements (`arxivedited.tex:457-472, 1742`)**:
   - *Observation*: The theorem statement does not explicitly list pairwise distinctness of
     `y_1, ..., y_K`, though the proof at `arxivedited.tex:1742` begins `"For each distinct y_k ∈ M_2..."`.
     While `(1 / 2) * averageKernelSize A p ≤ empiricalReconError A.dataset φ p` holds without
     distinctness, both optimal-map attainment and `accuracyLimit A.dataset p ≤ averageKernelSize A p`
     can fail when two blocks share `y_1 = y_2`.
   - *Counterexample*: [`Papers.arxiv_2510_10229.erratum_thm1_requires_distinct_measurements`](Papers/arxiv_2510_10229/ErrataWitnesses.lean)
     constructs `M₁ = [0, 11]`, `E = {0}`, `F(x, e) = 0 + e`, `p = 1`, `K = 2`, `N(0) = N(1) = 2`,
     `y_0 = y_1 = 0`, and block signals `(0, 1)`, `(10, 11)`, proving `averageKernelSize A 1 = 1`
     while `5 ≤ accuracyLimit A.dataset 1`.
   - *Repaired formalization*: [`Papers.arxiv_2510_10229.accuracyBounds_sandwich`](Papers/arxiv_2510_10229/AccuracyBounds.lean)
     and [`Papers.arxiv_2510_10229.exists_singleOptimalDecoder_isMinOn_attains`](Papers/arxiv_2510_10229/AccuracyBounds.lean)
     explicitly assume `Function.Injective A.y`.

2. **Theorem `thm:lowerboundapprx` — Singleton Selection vs. Full `argmin` Set (`arxivedited.tex:469-471`)**:
   - *Observation*: Under Hausdorff distance `d_X^H({x_{k,n}}, θ(y_k)) = sup_{z ∈ θ(y_k)} d_X(x_{k,n}, z)`,
     taking `θ(y_k)` to be the full set of minimizers `argmin_z ∑_n d_X(x_{k,n}, z)^p` can strictly
     increase the error whenever `argmin` is not a singleton. Attainment and the upper bound hold
     for a singleton choice `{z*_k}` (and for the full `argmin` set when each block's `argmin` set
     is a subsingleton).
   - *Counterexample*: [`Papers.arxiv_2510_10229.erratum_thm1_argmin_set_requires_singleton`](Papers/arxiv_2510_10229/ErrataWitnesses.lean)
     on `M₁ = [0, 4]`, `E = {0}`, `p = 1`, `K = 1`, `x = (0, 1, 3, 4)` proves `argmin` is
     `[1, 3]`, `accuracyLimit A.dataset 1 = 3 / 2`, `averageKernelSize A 1 = 7 / 3`, and
     `empiricalReconError A.dataset θ_set 1 = 5 / 2`.
   - *Repaired formalization*: [`Papers.arxiv_2510_10229.exists_singleOptimalDecoder_attains`](Papers/arxiv_2510_10229/AccuracyBounds.lean)
     provides an optimal singleton decoder `{θ y}`, and
     [`Papers.arxiv_2510_10229.argmin_set_attains_accuracyLimit_of_subsingleton`](Papers/arxiv_2510_10229/AccuracyBounds.lean)
     establishes full-set attainment under the subsingleton condition.

3. **Sample-Complexity Threshold Below Theorem `thm:convavgalgnon` (`arxivedited.tex:1620-1626, 1990-1994`)**:
   - *Observation*: Taking logarithms in `2 K exp(-⌊N(K)/2⌋ δ^2 / (2 v_max^2)) ≤ η / 2`
     (`arxivedited.tex:1990-1992`) yields `⌊N(K)/2⌋ ≥ (2 v_max^2 / δ^2) log(4 K / η)`, whereas
     `arxivedited.tex:1625, 1993-1994` omits the `⌊· / 2⌋` step and writes
     `N(K) ≥ (2 v_max^2 / δ^2) log(4 K / η)`.
   - *Counterexample*: [`Papers.arxiv_2510_10229.erratum_sampleComplexity_missing_half`](Papers/arxiv_2510_10229/ErrataWitnesses.lean)
     constructs `M₁ = [0, 1]`, `E = {0}`, `F(x, e) = 0`, `μ = (volume|_{[0,1]}) × δ_0`, `p = 2`
     (`v_max = 1`), `δ = 1`, `η = 4 e^{-2}`, `K = 4`, `N₀ = 7`, where both literal thresholds hold
     yet `⌊N₀/2⌋ = 3` fails the logarithmic inequality and `c(K, δ) > η`.
   - *Repaired formalization*: [`Papers.arxiv_2510_10229.convAvgAlg_sampleComplexity_sufficient`](Papers/arxiv_2510_10229/KernelConvergence.lean)
     and [`Papers.arxiv_2510_10229.convAvgAlg_sampleComplexity_sufficient_prob_ge`](Papers/arxiv_2510_10229/KernelConvergence.lean)
     use `((N₀ / 2 : ℕ) : ℝ)`.

4. **Growth Hypothesis in Union-Bound Proof of Theorem `thm:convavgalgnon` (`arxivedited.tex:1612, 1965`)**:
   - *Observation*: Because `c̃(K, δ) = 2 K exp(-2 ⌊N(K)/2⌋ δ^2 / v_max^2) + 2 exp(-2 K δ^2 / v_max^2)`
     contains the factor `K`, assuming only `N(K) → ∞` (monotonically) does not force
     `c̃(K, δ) → 0`; the union-bound argument requires `N(K) / log K → ∞`. Alternatively, assuming
     independence across the `K` sampled blocks yields convergence directly for any `N(K) ≥ 2`.
   - *Counterexample*: [`Papers.arxiv_2510_10229.erratum_unionBound_requires_superlogarithmic_inner_samples`](Papers/arxiv_2510_10229/ErrataWitnesses.lean)
     shows that for `N_slow K = 2 * ⌊√(log₂ K)⌋` (monotone and tending to `∞`), `c̃(K, δ) → +∞`
     for every `δ > 0, v > 0`.
   - *Repaired formalization*: [`Papers.arxiv_2510_10229.convAvgAlg_union_bound_tendsto_zero`](Papers/arxiv_2510_10229/KernelConvergence.lean)
     establishes the union-bound limit under `N(K) / log K → ∞`, and
     [`Papers.arxiv_2510_10229.convAvgAlg_blockIndep_tendsto_zero`](Papers/arxiv_2510_10229/KernelConvergence.lean)
     establishes the block-independent limit for all `N(K) ≥ 2` (both carried through to Corollary
     `thm:finitesampleconsistency` in
     [`Papers/arxiv_2510_10229/EmpiricalErrorConvergence.lean`](Papers/arxiv_2510_10229/EmpiricalErrorConvergence.lean)).

- *Notation and range remarks*: Corollary `thm:finitesampleconsistency` (`arxivedited.tex:1697, 1700`)
  writes `L(φ, D_M, p)` with the first two arguments swapped relative to `L(D_M, φ, p)` at
  `arxivedited.tex:233`; the formalization uses the uniform argument order `singleEmpiricalReconError D φ p`.
  In Section 4.2.1 (`arxivedited.tex:1134`), the target box for `DS(x) + e` with `e ∈ B(0, 1 ε)` is
  written `[0, r_max + ε]`, whereas additive noise in a centered ball takes values in
  `[-ε, r_max + ε]` as proved in
  [`Papers.arxiv_2510_10229.satDownsample_additive_mem_Icc`](Papers/arxiv_2510_10229/FastLowerBound.lean).
