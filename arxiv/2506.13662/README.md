# Elementary Existence and Uniqueness of Stationary Distributions for Irreducible Markov Chains (`arXiv:2506.13662v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rinaldo B. Schinazi, *"An elementary proof of existence and uniqueness of stationary distributions for irreducible Markov chains"* (`arXiv:2506.13662v1`, compiled source `main_13.tex`, lines 1–159).

## Source & Attribution

- **Title**: *An elementary proof of existence and uniqueness of stationary distributions for irreducible Markov chains*
- **Author(s)**: Rinaldo B. Schinazi
- **Copyright**: Copyright © 2025 Rinaldo B. Schinazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13662 (`arXiv:2506.13662v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical claim, intermediate step, and proof in the compiled preprint (`main_13.tex`, lines 1–159) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Standing nonemptiness hypothesis**: In Section 2, the state space $\{1, \dots, n\}$ is implicitly nonempty ($n \ge 1$), since no probability distribution summing to $1$ exists on the empty set; this is represented by `[Nonempty ι]` on general finite state spaces and `[NeZero n]` on `Fin n`. Sharpness for $n = 0$ is verified in `Papers.arxiv_2506_13662.not_exists_sum_eq_one_of_isEmpty` and `Papers.arxiv_2506_13662.not_exists_stationary_fin_zero`.
- **Canonical carriers & library bridges**: Stated both in explicit matrix/row-vector form and using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.rowStochastic`, `Matrix.IsIrreducible`, `ProbabilityTheory.IsStochasticMatrix`, `ProbabilityTheory.IsProbDist`, `ProbabilityTheory.IsStationaryMeasure`, `ProbabilityTheory.uniformDist`, `PMF`, `Matrix.stationaryDist`, `Matrix.treeWeightSum`, `ProbabilityTheory.Kernel.Invariant`, and `TauCeti.Probability.markovChainLaw`).

## Formalization Notes

Two minor typographical and terminological discrepancies in the compiled preprint (`main_13.tex`, `arXiv:2506.13662v1`) are resolved collegially with formal counterexamples and repairs in `Papers.arxiv_2506_13662.MainTheorem` and `Papers.arxiv_2506_13662.CesaroExistence`:

1. **Stationarity equation printed as $vP = P$ instead of $vP = v$ (`main_13.tex:51, 79, 82`)**:
   - In the Abstract (`main_13.tex:51`), the Theorem statement (`main_13.tex:79`), and the stationarity definition (`main_13.tex:82`), the source prints $vP = P$ rather than $vP = v$, whereas Section 3 (Steps 2–4, `main_13.tex:109–142`) consistently solves $vP = v$ and $\pi P = \pi$.
   - Even if $vP = P$ is interpreted row-by-row as equating the $1 \times n$ row vector $vP$ with every row of $P$, it fails whenever $P$ has two distinct rows (`Papers.arxiv_2506_13662.not_exists_vecMul_eq_broadcast_of_ne_row`), and in particular for the irreducible $2 \times 2$ row-stochastic swap matrix $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (`ProbabilityTheory.swapMatrixFinTwo`), as proved in `Papers.arxiv_2506_13662.not_exists_vecMul_eq_broadcast_swapMatrixFinTwo`.
   - All stationarity statements in `Papers.arxiv_2506_13662` use the intended equation `v ᵥ* P = v` (equivalently `ProbabilityTheory.IsStationaryMeasure P v`), with `Papers.arxiv_2506_13662.irreducibleStationaryDist_swapMatrixFinTwo` verifying $\pi = (1/2, 1/2)$ for `ProbabilityTheory.swapMatrixFinTwo`.
2. **"Only positive entries" for $P^j$ meaning nonnegative entries (`main_13.tex:119`)**:
   - In Section 3, Step 3 (`main_13.tex:119`), the text writes that *"for all $j\geq 1$ the matrix $P^j$ has only positive entries and the sum of each row is 1"*, using "positive" in the non-strict sense ($\ge 0$, matching *"positive or $0$"* in lines 51, 82, and 127).
   - Interpreted literally as strict entrywise positivity ($> 0$), this fails for periodic irreducible transition matrices such as `ProbabilityTheory.swapMatrixFinTwo`: `Papers.arxiv_2506_13662.not_forall_pow_pos_swapMatrixFinTwo` refutes $\forall j \ge 1, \forall a\, b, (P^j)_{a,b} > 0$, with $P^1 = P$ having $(0,0)$-entry $0$ (`Papers.arxiv_2506_13662.swapMatrixFinTwo_pow_one_zero_zero`) and $P^2 = I_2$ having $(0,1)$-entry $0$ (`Papers.arxiv_2506_13662.swapMatrixFinTwo_pow_two_zero_one`).
   - `Papers.arxiv_2506_13662.nonneg_pow_and_sum_row_pow_eq_one` establishes the intended nonnegativity $0 \le (P^j)_{a,b}$ and unit row sums $\sum_b (P^j)_{a,b} = 1$ for all $j \ge 0$, while `Papers.arxiv_2506_13662.uniformDist_vecMul_pow_pos_of_isIrreducible` proves strict coordinatewise positivity $(u P^j)_i > 0$ for all $j \ge 0$ when $P$ is irreducible.

## Module Map

- [`Papers/arxiv-2506.13662.lean`](Papers/arxiv_2506_13662/): Umbrella export module (`Papers.arxiv_2506_13662`).
- [`Papers/arxiv-2506.13662/KernelRank.lean`](Papers/arxiv_2506_13662/KernelRank.lean): Walk-product equivalence for entrywise positivity of $P^k$ and irreducibility (Section 2, Hypothesis (3)), characterization of $\ker(P - I)$ as constant column vectors of dimension $1$ (Section 3, Step 1), and rank $n - 1$ of $P - I$ and $(P - I)^\top$ with $\dim \{v \mid v P = v\} = 1$ (Section 3, Step 2).
- [`Papers/arxiv-2506.13662/CesaroExistence.lean`](Papers/arxiv_2506_13662/CesaroExistence.lean): Cesàro averages $v_k = k^{-1} \sum_{j=0}^{k-1} u P^j$ starting from `ProbabilityTheory.uniformDist`, sup-norm bound $\|v_k\| \le 1$, telescoping bound $\|v_k P - v_k\| \le 2/k \to 0$, Bolzano–Weierstrass subsequence limit for existence of a stationary probability distribution (Section 3, Step 3), and strict entrywise positivity $\pi(i) > 0$ (Section 3, Step 4).
- [`Papers/arxiv-2506.13662/MainTheorem.lean`](Papers/arxiv_2506_13662/MainTheorem.lean): Uniqueness of the stationary probability distribution in Step 3, the Main Theorem of Section 2 on general nonempty finite types, `Fin n`, `IsStochasticMatrix`/`IsStationaryMeasure`, and `PMF`, the `irreducibleStationaryDist` / `irreducibleStationaryPMF` API, a non-degenerate $3 \times 3$ asymmetric witness, sharpness witnesses for $n = 0$, and formal counterexamples for the discrepancies noted above.
- [`Papers/arxiv-2506.13662/Bridges.lean`](Papers/arxiv_2506_13662/Bridges.lean): Agreement of `irreducibleStationaryDist` and `irreducibleStationaryPMF` with `Matrix.stationaryDist`, `Matrix.treeWeightSum`, `ProbabilityTheory.Kernel.Invariant`, `TauCeti.Probability.markovChainLaw` time-`n` marginals, and total-variation mixing rates.

## Source Correspondence

| Compiled Source (`main_13.tex`) | Lean Declaration (`Papers.arxiv_2506_13662.*`) | Summary |
| :--- | :--- | :--- |
| Section 2, Properties (1)–(3) (lines 67–70) | `pow_apply_pos_iff_exists_walk_seq`, `isIrreducible_iff_exists_ge_one_pow_pos`, `isIrreducible_iff_exists_nat_pow_pos_of_mem_rowStochastic`, `isIrreducible_iff_exists_nat_pow_pos_of_isStochasticMatrix` | Walk-product characterization of $(P^k)_{ij} > 0$ and equivalence of `Matrix.IsIrreducible` with $\forall i, j, \exists k \in \mathbb{N}, (P^k)_{ij} > 0$ for row-stochastic matrices |
| Section 2, Theorem & rephrasing (lines 78–83) | `existsUnique_pos_probDist_vecMul_eq`, `existsUnique_pos_isProbDist_isStationaryMeasure`, `existsUnique_pos_stationary_pmf`, `existsUnique_pos_probDist_vecMul_eq_of_paper_hyps`, `existsUnique_stationary_fin`, `irreducibleStationaryDist`, `irreducibleStationaryPMF` | Existence and uniqueness of a strictly positive stationary probability distribution (`v ᵥ* P = v` / `IsStationaryMeasure P v`) |
| Section 3, Step 1 (lines 87–105) | `mem_ker_sub_one_mulVecLin_iff_forall_eq`, `ker_sub_one_mulVecLin_eq_span_one`, `finrank_ker_sub_one_mulVecLin_eq_one`, `finrank_ker_sub_one_mulVecLin_of_isEmpty` | $\ker(P - I)$ consists of constant column vectors and has dimension $1$ (and dimension $0$ on empty state spaces) |
| Section 3, Step 2 (lines 109–111) | `rank_sub_one_add_one_eq_card`, `rank_sub_one_eq_card_sub_one`, `rank_transpose_sub_one_eq_card_sub_one`, `mem_ker_transpose_sub_one_mulVecLin_iff`, `kerSubOneVecMulLinearEquivKerTranspose`, `finrank_ker_sub_one_vecMulLinear_eq_one`, `finrank_ker_sub_one_vecMulLinear_eq_one_of_isStochasticMatrix` | $\mathrm{rank}(P - I) = \mathrm{rank}((P - I)^\top) = n - 1$ and $\dim \{v \mid v P = v\} = 1$ |
| Section 3, Step 3 (lines 115–128) | `cesaroRowDist`, `norm_cesaroRowDist_le_one`, `norm_cesaroRowDist_vecMul_sub_le`, `tendsto_cesaroRowDist_vecMul_sub_zero`, `exists_subseq_tendsto_cesaroRowDist`, `exists_probDist_vecMul_eq`, `exists_isProbDist_isStationaryMeasure`, `unique_probDist_of_vecMul_eq`, `existsUnique_probDist_vecMul_eq`, `existsUnique_isProbDist_vecMul_eq`, `existsUnique_isProbDist_isStationaryMeasure` | Cesàro averages, $\|v_k P - v_k\| \le 2/k$, Bolzano–Weierstrass convergent subsequence, and uniqueness of stationary probability distribution |
| Section 3, Step 4 (lines 132–142) | `vecMul_pow_eq_self_of_vecMul_eq_self`, `pos_of_probDist_vecMul_eq_of_isIrreducible`, `pos_of_isProbDist_isStationaryMeasure_of_isIrreducible` | Power invariance $\pi P^k = \pi$ and strict positivity $\pi(i) > 0$ for every coordinate |
