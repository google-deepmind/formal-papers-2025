# A Demigod's Number for the Rubik's Cube (`arXiv:2501.00144v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Arturo Merino and Bernardo Subercaseaux, *A Demigod's Number for the Rubik's Cube* (`arXiv:2501.00144v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below concern compiled LaTeX statements before `\end{document}` in `main.tex` (`arXiv:2501.00144v1`). Each entry provides a verified Lean counterexample under the paper's standing assumptions together with the amended theorem proved in the formalization.

### 1. Uniform vs. Distinct-Pair Mean Distance in the Proof of `thm:main-1`

- **Source location (`arXiv:2501.00144v1`)**: `sections/demigod.tex`, line 24 (proof of Theorem `thm:main-1`).
- **Note**: For a uniformly random state $X_i$ sampled from all $|V|$ vertices of $G_{\mathcal{R}}$ (including the solved state $s^\star$ itself, which contributes distance $0$), the proof writes $\mathbb{E}[X_i] = \mu$. Because the graph mean distance $\mu$ averages only over $\binom{|V|}{2}$ unordered pairs of *distinct* vertices (dividing the vertex sum by $|V| - 1$), we actually have
  $$\mathbb{E}[X_i] = \frac{|V| - 1}{|V|} \, \mu < \mu.$$
- **Lean counterexample**: `RubiksCube.erratum_uniformAvgDist_lt_meanDist` in [DemigodProbability.lean](Papers/arxiv_2501_00144/DemigodProbability.lean) proves `rubiksUniformAvgDist < rubiksGraph.meanDist` and `rubiksUniformAvgDist ≠ rubiksGraph.meanDist`.
- **Formalized statement**: The vertex-transitive diameter inequality remains valid directly for the uniform single-vertex average (`RubiksCube.rubiksGraph_diam_le_two_mul_uniformAvgDist`: $D \le 2\mathbb{E}[X_i]$), which suffices to establish Theorem `thm:main-1` cleanly as `RubiksCube.rubiks_main_one`.

### 2. Hoeffding Deviation Parameter $t = 0.1$ vs. $t = 0.18$ in `thm:main-1`

- **Source location (`arXiv:2501.00144v1`)**: `sections/demigod.tex`, lines 25–27 (proof of Theorem `thm:main-1`; note also a minor typographical omission of the factor $2$ before $\widehat{\mu}$ on line 31).
- **Note**: The proof applies Hoeffding's inequality (`lem:hoeffding`) to bound $\Pr[\mu \ge \widehat{\mu} + 0.18]$ while setting $t = 0.1$, and asserts the intermediate inequality
  $$2\exp\!\left(\frac{-2|S| \cdot 0.1^2}{205^2}\right) < 2\exp\!\left(\frac{-|S|}{1\,541\,939}\right).$$
  Because $2 \cdot 0.1^2 / 205^2 = 1 / 2{,}101{,}250 < 1 / 1{,}541{,}939$, that inequality is reversed for every sample size $|S| \ge 1$.
- **Lean counterexample**: `RubiksCube.erratum_hoeffding_point_one_false` in [DemigodProbability.lean](Papers/arxiv_2501_00144/DemigodProbability.lean) proves `2 * Real.exp (-(s : ℝ) / 1541939) < 2 * Real.exp (-2 * (s : ℝ) * (0.1 : ℝ) ^ 2 / 205 ^ 2)` for every `s ≥ 1`.
- **Formalized statement**: Applying `lem:hoeffding` with $t = 0.18 = 0.36 / 2$ yields $2 \cdot 0.18^2 / 205^2 > 1 / 1{,}541{,}939$, making the step valid and proving `RubiksCube.rubiks_main_one`.

### 3. Numerical Sample-Complexity Estimates for `thm:main-1`

- **Source location (`arXiv:2501.00144v1`)**: `sections/intro.tex`, line 54, and `sections/demigod.tex`, line 226.
- **Note**:
  1. `intro.tex` line 54 states that at $|S| = 10^7$, the tail bound $2\exp(-|S|/1{,}541{,}939)$ is less than $10^{-7}$; in fact $2\exp(-10^7/1{,}541{,}939) \approx 3.05 \times 10^{-3} > 10^{-7}$.
  2. `demigod.tex` line 226 estimates $1{,}541{,}939 \log(200) \approx 3 \times 10^8$; in fact $1{,}541{,}939 \log(200) \approx 8.17 \times 10^6 < 10^7$.
- **Lean counterexample**: `RubiksCube.intro_L54_and_demigod_L226_counterexamples` in [DemigodProbability.lean](Papers/arxiv_2501_00144/DemigodProbability.lean) proves both `1e-7 < 2 * Real.exp (-10 ^ 7 / 1541939)` and `1541939 * Real.log 200 < 10 ^ 7`.
- **Amended note**: The main bound `RubiksCube.rubiks_main_one` itself holds unconditionally for all `s ≥ 1`; for error probability $\le 0.01$, $|S| \ge 8{,}170{,}000$ suffices, while achieving $< 10^{-7}$ requires $|S| \ge 2.6 \times 10^7$.

### 4. Unnormalized Sum in the Definition of $\mu_{\mathrm{close}}$

- **Source location (`arXiv:2501.00144v1`)**: `sections/demigod.tex`, line 254 (Section 4.3, before `lem:concentration`).
- **Note**: The definition of the close-pair mean is written without normalizing by the number of close pairs:
  $$\mu_{\mathrm{close}} := \sum_{\substack{u, v \in \binom{V}{2} \\ u, v \text{ close}}} d(u, v).$$
  On $G_{\mathcal{R}}$, this unnormalized sum strictly exceeds $20.1$ (already the $18$ generator-adjacent pairs from $1$ together with $\{1, RU\}$, $\{1, RD\}$, $\{1, RL\}$ contribute at least $21$ — in fact $24$). Consequently, the concentration inequality in `lem:concentration` fails with probability $1$ when $\mu_{\mathrm{close}}$ is left unnormalized.
- **Lean counterexamples**: `RubiksCube.erratum_unnormalizedCloseSum_rubiks_gt` and `RubiksCube.erratum_unnormalizedCloseSum_concentration_false` in [DemigodProbability.lean](Papers/arxiv_2501_00144/DemigodProbability.lean) prove `20.1 < unnormalizedCloseSum rubiksGraph` and `(closeSampleMeasure 500000).real {S | (0.1 : ℝ) ≤ |empiricalCloseMean S - unnormalizedCloseSum rubiksGraph|} = 1`.
- **Formalized statement**: Dividing by the number of close pairs (`RubiksCube.closeMeanDist`) makes `lem:concentration` (`RubiksCube.concentration_close_lemma`), `eq:final-eq` (`RubiksCube.meanDist_le_closeMeanDist_add_far`), and the `< 10⁻¹⁰` plausibility bound (`RubiksCube.plausibility_bound_of_diam_gt_36`) hold verbatim.

### 5. Asymptotic Constant Term for the Mean Distance of the Even Cycle $C_{2n}$

- **Source location (`arXiv:2501.00144v1`)**: `sections/results.tex`, line 242 (Section 3).
- **Note**: After correctly computing $\mu(C_{2n}) = \frac{n^2}{2n-1}$, the text writes $\frac{n^2}{2n-1} = \frac{n}{2} + o(1)$. Because $\frac{n^2}{2n-1} - \frac{n}{2} = \frac{n}{4n-2} = \frac{1}{4} + \frac{1}{4(2n-1)}$, the difference converges to $\frac{1}{4}$ rather than $0$. (The subsequent hypercube formula $\mu(Q_n) = \frac{n 2^{n-1}}{2^n - 1} = \frac{n}{2} + o(1)$ on line 247 is exact, as proved by `RubiksCube.tendsto_meanDist_hypercubeGraph_sub_half`.)
- **Lean counterexample**: `RubiksCube.not_tendsto_meanDist_cycleGraph_sub_half_zero` in [GraphBounds.lean](Papers/arxiv_2501_00144/GraphBounds.lean) proves `¬ Filter.Tendsto (fun n : ℕ ↦ (SimpleGraph.cycleGraph (2 * n)).meanDist - (n : ℝ) / 2) Filter.atTop (nhds 0)`.
- **Formalized statement**: `RubiksCube.meanDist_cycleGraph_two_mul_eq_half_add`, `RubiksCube.tendsto_meanDist_cycleGraph_sub_half`, and `RubiksCube.tendsto_meanDist_cycleGraph_sub_half_sub_quarter` establish $\mu(C_{2n}) = \frac{n}{2} + \frac{1}{4} + o(1)$, and `RubiksCube.tendsto_diam_div_meanDist_cycleGraph` proves the intended asymptotic ratio $D / \mu \to 2$.

### 6. Sum of Step Bounds in the Appendix Summary Table for `lem:human`

- **Source location (`arXiv:2501.00144v1`)**: `sections/beginner.tex`, lines 662–677 (summary table for `lem:human`).
- **Note**: The listed per-step move bounds `20, 60, 80, 18, 21, 24, 42` sum to `265`, rather than the reported total `205` (which Lemma `lem:human` states).
- **Lean counterexample**: `RubiksCube.erratum_beginner_table_sum_ne_205` in [DemigodProbability.lean](Papers/arxiv_2501_00144/DemigodProbability.lean) verifies `20 + 60 + 80 + 18 + 21 + 24 + 42 = 265` and `≠ 205`.
- **Formalized statement**: Lemma `lem:human` (`205` moves) itself is unconditionally true: `RubiksCube.rubiksGraph_dist_one_le_199` and `RubiksCube.rubiksGraph_diam_le_205` in [SolverBound.lean](Papers/arxiv_2501_00144/SolverBound.lean) construct an explicit 3-stage half-turn solver solving every valid cube state in at most `199 ≤ 205` moves.

## Source & Attribution

- **Title**: *A Demigod's Number for the Rubik's Cube*
- **Authors**: Arturo Merino, Bernardo Subercaseaux
- **Copyright**: Copyright © 2024 Arturo Merino, Bernardo Subercaseaux (retained by the authors under CC BY 4.0)
- **Source**: [arXiv:2501.00144v1](https://arxiv.org/abs/2501.00144) (`arXiv math.CO`, published 2024-12-30; LaTeX source staged from the source archive)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([full legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 formalization modules (`Papers/arxiv_2501_00144.lean`, `Papers/arxiv_2501_00144/*.lean`, and `PaperLib/Combinatorics/SimpleGraph/MeanDistance.lean`), together with `README.md`, are an AI-generated formalization adapted from the source preprint (mathematical definitions, theorems, proofs, and statement-discrepancy counterexamples translated into Lean 4). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Experimental Boundary

Every mathematical definition, lemma, proposition, theorem, constructive solver bound, concentration inequality, and histogram arithmetic verification appearing in the compiled LaTeX source before `\end{document}` (`main.tex` and its `\input`ted `sections/*.tex`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Scope exclusions from draft comments**: Material commented out with `%` in the source TeX (`thm:d-m-antipodal`, `lemma:dist-transitive-layers`, `def:overwhelmingly-likely`, and the informal Demigod theorem block) does not appear in the compiled paper and is excluded.
- **Computational experiment boundary (Section 4.2, `fig:hist`)**: As explained in the paper itself, `rubiksGraph.diam ≤ 36` is not a deterministic theorem. Section 4.2 (`demigod.tex`, `fig:hist`) summarizes an external experiment running Elias Frantar's `rob-twophase` Two-Phase solver on 500,000 pseudorandomly sampled cube states. Those external C++/solver computations and PRNG sequences are **not** re-executed inside Lean; instead, Lean verifies the exact sample count (`500000`) and empirical mean (`9159441 / 500000 = 18.318882 ≤ 18.3189`) of the reported histogram (`histCounts_total`, `histCounts_mean`), and proves unconditionally that if `36 < rubiksGraph.diam`, then sampling 500,000 independent uniform state pairs that are all close (`≤ 20` moves) with empirical mean `≤ 18.3189` occurs with probability strictly less than `10⁻¹⁰` (`RubiksCube.plausibility_bound_of_diam_gt_36`).

## Section-to-Module Mapping

| Paper Section / Topic | Compiled Labels Covered | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Reusable graph theory | `def` of `μ`, `lemma:dist-auto`, `lemma:dist-vertex-transitivity`, `thm:d-m-vertex-transitive`, `prop` on `C_{2n}`/`Q_n`, `lemma:clique` | [MeanDistance.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/MeanDistance.lean): `SimpleGraph.meanDist`, `SimpleGraph.IsVertexTransitive.meanDist_eq_sum_dist_div`, `SimpleGraph.IsVertexTransitive.diam_lt_two_mul_meanDist`, `SimpleGraph.diam_cycleGraph_two_mul`, `SimpleGraph.meanDist_cycleGraph_two_mul`, `SimpleGraph.meanDist_hypercubeGraph`, `SimpleGraph.cliquePathGraph`, `SimpleGraph.exists_simpleGraph_card_diam_div_meanDist_ge` |
| Section 2 & Appendix A: Preliminaries & Example | `fig:cube-group`, `lemma:cayley`, `fig:non-commutativity` | [RubiksGroup.lean](Papers/arxiv_2501_00144/RubiksGroup.lean): `RubiksCube.example_perm_comp`, `RubiksCube.moveR`–`moveB`, `RubiksCube.RubiksGroup`, `RubiksCube.rubiksGroupEmbedding48`, `RubiksCube.rubiksGraph`, `RubiksCube.rubiksGraph_isVertexTransitive`, `RubiksCube.rubiksGraph_connected`, `RubiksCube.moveR_mul_moveD_inv_ne` |
| Section 2 & 3: Diameter vs. Mean Distance & Tightness | `lemma:dist-auto`, `lemma:dist-vertex-transitivity`, `thm:d-m-vertex-transitive`, `lemma:clique`, `fig:clique` | [GraphBounds.lean](Papers/arxiv_2501_00144/GraphBounds.lean): `RubiksCube.rubiksGraph_dist_mul_left`, `RubiksCube.rubiksGraph_meanDist_eq_sum_dist_div`, `RubiksCube.rubiksGraph_diam_lt_two_mul_meanDist`, `RubiksCube.rubiksGraph_diam_le_36_of_meanDist_le`, `RubiksCube.tendsto_diam_div_meanDist_cycleGraph`, `RubiksCube.tendsto_diam_div_meanDist_hypercubeGraph`, `RubiksCube.tendsto_meanDist_hypercubeGraph_sub_half`, `RubiksCube.cliquePathGraph_fig_nine_witness`, `RubiksCube.cliquePathGap_paper_witness` |
| Section 4.1: Cubology & 1-of-12 Sampling | `fig:cube-group`, forward `thm:fundamental-thm`, `fig:operations` | [Cubology.lean](Papers/arxiv_2501_00144/Cubology.lean): `RubiksCube.CornerWreath`, `RubiksCube.EdgeWreath`, `RubiksCube.CubieGroup`, `RubiksCube.cubieStickerEquiv`, `RubiksCube.rubiksCubieEquiv`, `RubiksCube.IsValidCubology`, `RubiksCube.validCubologySubgroup`, `RubiksCube.rubiksCubieSubgroup_le_valid`, `RubiksCube.opFlipEdgeUF`, `RubiksCube.opSwapUflUfr`, `RubiksCube.opTwistCornerDFR`, `RubiksCube.existsUnique_validCubology_ops`, `RubiksCube.card_validCubologySubgroup` |
| Section 4.1 & Appendix A: Constructive Solver & Human's Number | converse & equivalence of `thm:fundamental-thm`, `lem:human` (`205` moves) | [SolverBound.lean](Papers/arxiv_2501_00144/SolverBound.lean): `RubiksCube.exists_word_length_le_199_of_isValidCubology`, `RubiksCube.validCubologySubgroup_le_rubiksCubieSubgroup`, `RubiksCube.mem_rubiksGroup_iff_exists_isValidCubology`, `RubiksCube.rubiksGraph_dist_one_le_199`, `RubiksCube.rubiksGraph_diam_le_199`, `RubiksCube.rubiksGraph_dist_one_le_205`, `RubiksCube.rubiksGraph_diam_le_205` |
| Section 1 & 4: State Count, Hoeffding, `thm:main-1`, Histogram & Plausibility | `intro.tex` line 2, `lem:hoeffding`, `thm:main-1`, `fig:hist`, `lem:evidence`, `lem:concentration`, `eq:final-eq`, plausibility `< 10⁻¹⁰` | [DemigodProbability.lean](Papers/arxiv_2501_00144/DemigodProbability.lean): `RubiksCube.card_rubiksGroup`, `RubiksCube.forty_three_mul_pow_lt_card_rubiksGroup`, `RubiksCube.hoeffding_ineq`, `RubiksCube.rubiks_main_one`, `RubiksCube.CubePair`, `RubiksCube.evidence_lemma`, `RubiksCube.concentration_close_lemma`, `RubiksCube.meanDist_le_closeMeanDist_add_far`, `RubiksCube.diam_le_36_of_far_and_close_bound`, `RubiksCube.histCounts_total`, `RubiksCube.histCounts_mean`, `RubiksCube.plausibility_bound_of_diam_gt_36` |
