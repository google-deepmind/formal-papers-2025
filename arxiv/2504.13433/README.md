# A Recursive Block–Pillar Structure in the Kolakoski Sequence K(1,3)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of William Cook's preprint *"A Recursive Block--Pillar Structure in the Kolakoski Sequence K(1,3)"* (`arXiv:2504.13433v2`).

## Formalization Notes

1. **Indexing and Sequence Carriers**: The source paper indexes finite words from $1$ ($S[1..n]$) and leaves the ambient sequence space implicit. In Lean 4, finite words and run-length vectors are modeled as `List ℕ` (with zero-based indexing), the infinite Kolakoski sequence $K(1,3)$ is modeled as a function `ℕ → ℕ` in the product topology (`tendsto_extendBlock_kolakoski13`), and the blocks $B_n$ and pillars $P_n$ ($n \ge 1$) are extended by `block 0 = []` and `pillar 0 = []` at $n = 0$ with all theorems explicitly quantified over `1 ≤ n`.
2. **Explicit Density-Limit Hypothesis in Proposition 5.2**: In Proposition 5.2, the paper's proof that the pillar lengths $m_n = |P_n|$ grow exponentially relies on the cited result of Baake and Sing (2004) that the limiting symbol density exists and satisfies $d < 1/2$. In Lean 4, `blockLen_ge_eleven_mul_two_pow` establishes $L_n \ge 11 \cdot 2^{n-1}$ unconditionally, while `pillarLen_exponential_growth` and `pillarLen_exponential_growth_of_tendsto_blockDensity` make the density-limit assumption ($\delta_n \to d < 1/2$ and $d_n \to d < 1/2$, respectively) an explicit hypothesis.
3. **Asymptotic Growth Rate Derivation (Section 5.5)**: Alongside formalizing the time-varying linear system $X_{n+1} = M_n X_n$, entrywise convergence $M_n \to M$, characteristic polynomial $\det(\lambda I - M) = (\lambda - \alpha)(\lambda - 2)$, and separation of eigenvalue moduli $\|2\| < \|\alpha\|$ for the Pisot root $\alpha$ of $x^3 - 2x^2 - 1 = 0$, the theorem `tendsto_blockLen_ratio_of_tendsto_blockDensity` proves $\lim_{n \to \infty} L_{n+1} / L_n = \alpha$ directly from the exact identity $L_{n+1} / L_n = 3 - 2 d_n$ and the limiting density $d = (3 - \alpha)/2$ under standard Lean axioms.

## Source & Attribution

- **Title**: *A Recursive Block Pillar Structure in the Kolakoski Sequence K(1,3)*
- **Author(s)**: William Cook
- **Copyright**: Copyright © 2025 William Cook (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.13433 (`arXiv:2504.13433v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

All declarations live inside `namespace Papers.arxiv_2504_13433` and are re-exported by [`Papers/arxiv_2504_13433.lean`](Papers/arxiv_2504_13433/):

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Definition 2.1 (`def:gen_op`, generation operator $\mathcal{G}(R, s)$) | [`Defs.lean`](Papers/arxiv_2504_13433/Defs.lean) | `altSkeleton13`, `genOp`, `genOp_eq_expandRuns`, `runLengths_genOp`, `genOp_append`, `count_genOp_three_one`, `getLast?_genOp` |
| Definition 2.2 (`def:B-P`, blocks $B_n$ and pillars $P_n$) | [`Defs.lean`](Papers/arxiv_2504_13433/Defs.lean) | `r0`, `block`, `pillar`, `blockLen`, `pillarLen`, `blockOneCount`, `pillarOneCount`, `blockThreeCount`, `pillarThreeCount` |
| Lemma 3.1 (`lem:basic-properties`, parity and terminal symbols) | [`Defs.lean`](Papers/arxiv_2504_13433/Defs.lean) | `odd_pillarLen`, `getLast?_block`, `getLast?_pillar` |
| Consistency-check remark (Section 3) | [`Defs.lean`](Papers/arxiv_2504_13433/Defs.lean) | `odd_blockLen`, `getLast?_genOp_block_consistent` |
| Section 1 & Theorem 4.1 (`thm:main`, connection to $K(1,3)$ and limit) | [`MainTheorem.lean`](Papers/arxiv_2504_13433/MainTheorem.lean) | `IsKolakoski13`, `kolakoski13`, `block_eq_prefix_kolakoski13`, `block_succ_eq_genOp`, `extendBlock`, `tendsto_extendBlock_kolakoski13`, `isKolakoski13_kolakoski13`, `kolakoski13_unique`, `existsUnique_isKolakoski13` |
| Section 5.1 & 5.4 (recurrences and values for $1 \le n \le 6$) | [`Quantitative.lean`](Papers/arxiv_2504_13433/Quantitative.lean) | `initial_counts_one`, `blockLen_succ`, `pillarLen_succ_nat`, `pillarLen_succ_int`, `blockOneCount_succ`, `pillarOneCount_succ`, `numerical_counts_one_to_six` |
| Proposition 5.1 (`prop:identity`, fundamental identity $m_n = L_n - 2c_n$) | [`Quantitative.lean`](Papers/arxiv_2504_13433/Quantitative.lean) | `fundamental_identity_nat`, `fundamental_identity_int`, `fundamental_identity_counts_nat`, `fundamental_identity_counts_int` |
| Proposition 5.2 (`prop:growth`, exponential growth of $L_n$ and $m_n$) | [`Quantitative.lean`](Papers/arxiv_2504_13433/Quantitative.lean) | `blockLen_ge_eleven_mul_two_pow`, `pillarLen_exponential_growth`, `pillarLen_exponential_growth_of_tendsto_blockDensity` |
| Sections 5.3–5.4 & Theorem 5.3 (`thm:density_limit`, density recurrence and $\delta = d$) | [`Quantitative.lean`](Papers/arxiv_2504_13433/Quantitative.lean) | `blockDensity`, `pillarDensity`, `pillarBlockRatio`, `pillarBlockRatio_eq`, `blockDensity_succ`, `blockDensity_succ_sub`, `tendsto_pillarDensity_of_tendsto_blockDensity` |
| Section 5.5 (`sec:growth_rate`, Pisot root $\alpha$, system $X_{n+1} = M_n X_n$, and growth rate) | [`Quantitative.lean`](Papers/arxiv_2504_13433/Quantitative.lean) | `pisotAlpha`, `pisotAlpha_cube`, `pisotAlpha_eq_of_cube`, `isPisot_pisotAlpha`, `limitOneDensity`, `stateVec`, `stepMatrix`, `limitMatrix`, `stepMatrix_mulVec_stateVec`, `tendsto_stepMatrix`, `limitMatrix_charpoly`, `limitMatrix_eigenvalue_moduli`, `tendsto_blockLen_ratio_of_tendsto_blockDensity` |
