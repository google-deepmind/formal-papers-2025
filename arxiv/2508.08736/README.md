# Optimum 1-Step Majority-Logic Decoding of Binary Reed–Muller Codes (`arXiv:2508.08736v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *Optimum 1-Step Majority-Logic Decoding of Binary Reed--Muller Codes* by Hoang Ly and Emina Soljanin (`arXiv:2508.08736v3`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two scope clarifications identified while formalizing the compiled LaTeX source `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`).

### 1. Boundary Case $\ell = r$ in Theorem 5 and Theorem 6

- **Source location**: `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`), Section 4, Theorem 5 and Theorem 6.
- **Note**:
  1. In Theorem 5, for a degree-$\ell$ message symbol $a_{\sigma^\ell}$ with $\ell = r$, the text states that the canonical subspace recovery set $S$ has size $2^r$, matching the size of all other recovery sets for $a_{\sigma^r}$. While $2^r$ is the sharp *minimum* size of any recovery set for $a_{\sigma^r}$ (by Reed's partition and the minimum distance $2^{r+1}$ of the dual code $\mathrm{RM}(m-r-1, m)$), minimal recovery sets of cardinality $2^r$ are not the only minimal recovery sets whenever $m \ge r + 2$, because minimal recovery sets of strictly larger cardinality exist.
  2. In Theorem 6, the statement is phrased for all $\ell$ without restricting to $\ell < r$, asserting that there are $\binom{m-\ell}{r+1-\ell}_2$ recovery sets of size $2^{r+1} - 2^\ell$, each arising as the complement of $\mathscr{S}$ in an $(r+1)$-dimensional subspace containing $\mathscr{S}$. When $\ell = r$, $2^{r+1} - 2^r = 2^r$ and $\binom{m-r}{1}_2 = 2^{m-r} - 1$ counts the $2^{m-r} - 1$ affine coset complements of $\mathscr{S}$ (as noted in Remark 2), whereas the kernel subspace $\mathscr{S}$ itself is an additional minimal recovery set of size $2^r$, giving $2^{m-r} = 1 + \binom{m-r}{1}_2$ minimal recovery sets of size $2^r$ in total.
- **Lean counterexample witnesses** (`Papers/arxiv_2508_08736/Examples.lean`):
  - `Papers.arxiv_2508_08736.rm13_nonoptimal_minimal_recovery_set`: in $\mathrm{RM}(1, 3)$ ($r = 1$, $m = 3$) for $a_1$ ($\ell = 1$), the set $T = \{100, 110, 101, 011\}$ is a minimal recovery set (`TauCeti.IsMinimalRecoverySet`) of size $4 > 2^1$.
  - `Papers.arxiv_2508_08736.rm13_count_minimal_recovery_sets_size_two`: in $\mathrm{RM}(1, 3)$ for $a_1$, there are $4 = 1 + \binom{2}{1}_2$ minimal recovery sets (`TauCeti.IsMinimalRecoverySet`) of size $2^1 = 2$ (the kernel $\{000, 100\}$ together with its three affine cosets).
- **Repaired formalization** (`Papers/arxiv_2508_08736/RecoverySets.lean`):
  - `Papers.arxiv_2508_08736.recovery_set_size_lt`: for $\ell < r$, every recovery set distinct from $S$ has cardinality at least $2^{r+1} - 2^\ell$.
  - `Papers.arxiv_2508_08736.recovery_set_size_eq_lower_bound`: for $\ell = r$, every recovery set has cardinality at least $2^r$.
  - `Papers.arxiv_2508_08736.mem_rmPetalFamily_iff_isMinimalRecoverySet` and `Papers.arxiv_2508_08736.recovery_set_count_and_design`: prove that the subspace-complement family `rmPetalFamily` has cardinality $\binom{m-\ell}{r+1-\ell}_2$, consists of minimal recovery sets of size $2^{r+1} - 2^\ell$, forms a $1$-design on the complement of $S$, and characterizes all minimal recovery sets of size $2^{r+1} - 2^\ell$ distinct from the kernel `rmKernelFinset S.1` (hence all minimal recovery sets of size $2^{r+1} - 2^\ell$ whenever $\ell < r$).

### 2. Orthogonal vs. Overlapping 1-Step Majority-Logic Decoding in Theorem 2 and Equation (7)

- **Source location**: `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`), Section 3, Theorem 2 and intermediate proof step Equation (7) of Proposition 1.
- **Note**: Theorem 2 (citing Peterson and Weldon, *Error-Correcting Codes*, 2nd ed., 1972, Thm. 10.2) states that any 1-step majority-logic decoder (1S-MLD) for an $(n, k)$ linear code with dual minimum distance $d^\perp$ can correct at most
  $$t \le \frac{n - 1}{2(d^\perp - 1)}$$
  errors, and the proof of Proposition 1 applies this bound in Equation (7) to every $\mathrm{RM}(r, m)$. The classical Peterson–Weldon bound applies specifically to *orthogonal* 1S-MLD parity-check families (where check sums for each message symbol are pairwise disjoint outside the target coordinate). When overlapping recovery sets are permitted—as in the paper's own decoder `boxRecoveryFamily`—the guaranteed error-correction radius for an individual code can strictly exceed $\frac{n - 1}{2(d^\perp - 1)}$. (By contrast, the universal conclusion of Proposition 1 across all $m \ge r + 1$ remains valid unconditionally without orthogonality, as proved in `Papers.arxiv_2508_08736.prop_MLD_limit`.)
- **Lean counterexample witnesses** (`Papers/arxiv_2508_08736/RM15Bound.lean`):
  - `Papers.arxiv_2508_08736.rm15_peterson_weldon_bound_lt_six`: for $\mathrm{RM}(1, 5)$ ($n = 32$, $d^\perp = 4$), the orthogonal bound evaluates to $\frac{32 - 1}{2(4 - 1)} = \frac{31}{6} < 6$.
  - `Papers.arxiv_2508_08736.rm15_box_recovery_six_errors`: for $\mathrm{RM}(1, 5)$, the paper's overlapping 1-step majority-logic decoder `rmOneStepErrorMLD 1 5` corrects every error pattern of Hamming weight $t \le 6$ across all message symbols ($a_0$ and $a_1, \dots, a_5$).
- **Repaired formalization** (`Papers/arxiv_2508_08736/Basic.lean`):
  - `Papers.arxiv_2508_08736.peterson_weldon_orthogonal_1smld_bound` and `Papers.arxiv_2508_08736.rm_exact_1smld_bound` establish the Peterson–Weldon bound and Equation (7) under the explicit orthogonality hypothesis `IsOrthogonalCheckFamily`, while `Papers.arxiv_2508_08736.prop_MLD_limit` proves the universal $d_{\min}/4$ limitation of Proposition 1 unconditionally across all (orthogonal or overlapping) decoders.

## Source & Attribution

- **Title**: *Optimum 1-Step Majority-Logic Decoding of Binary Reed--Muller Codes*
- **Author(s)**: Hoang Ly, Emina Soljanin
- **Copyright**: Copyright © 2026 Hoang Ly, Emina Soljanin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08736 (`arXiv:2508.08736v3`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All compiled theorems, propositions, lemmas, corollaries, remarks, and worked examples in `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`) are formalized on canonical binary Reed–Muller, recovery-set, subspace-counting, and block-design carriers.
- **Scope refinements**: Two boundary/hypothesis clarifications in the preprint are documented with Lean counterexamples and sharp statements in `## Formalization Notes`:
  1. The $\ell = r$ boundary case in Theorem 5 and Theorem 6 (witnessed on $\mathrm{RM}(1, 3)$).
  2. The orthogonality hypothesis in Peterson–Weldon's single-code bound (Theorem 2 and intermediate step Equation (7)) versus overlapping 1-step majority-logic decoding (witnessed on $\mathrm{RM}(1, 5)$), while proving the universal Proposition 1 bound unconditionally for all decoders.

## Module Overview

| Source Reference (`RM_Decoding_arxiv.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3 (Definition 1, Equation (1), Theorem 1, Theorem 2, Proposition 1, Remark 1) | [`Basic.lean`](Papers/arxiv_2508_08736/Basic.lean) | `rmGenMatrix`, `rmEncode`, `minWeightCodewords_reedMullerCode_iff`, `peterson_weldon_orthogonal_1smld_bound`, `prop_MLD_limit`, `prop_MLD_limit_orthogonal_1smld` |
| Section 5 (Theorem 8, Remark 3) | [`Transversal.lean`](Papers/arxiv_2508_08736/Transversal.lean) | `truncatedSubspaces`, `IsTransversal`, `transversalNumber`, `optimal_transversal`, `transversalNumber_truncatedSubspaces_eq_of_lt`, `transversalNumber_truncatedSubspaces_bot` |
| Section 4 (Theorem 3, Theorem 4, Theorem 5, Theorem 6, Remark 2) | [`RecoverySets.lean`](Papers/arxiv_2508_08736/RecoverySets.lean) | `rmKernelFinset`, `isMinimalRecoverySet_rmKernelFinset`, `thm_reed_decoding`, `recovery_set_size_lt`, `recovery_set_size_eq_lower_bound`, `rmPetalFamily`, `recovery_set_count_and_design` |
| Section 5 (Box 1, Theorem 7, Theorem 9, Corollary 1) | [`Decoder.lean`](Papers/arxiv_2508_08736/Decoder.lean) | `boxRecoveryFamily`, `rmOneStepErrorMLD`, `optimal_error_decoder`, `rmOneStepErasureMLD`, `optimal_erasure_decoder`, `errorCorrectionRatio`, `erasure_vs_error_corollary` |
| Sections 3, 4, 5 (Equation (6), Table 2, Example 1, Figure 1, Example 2, $\mathrm{RM}(1, 3)$ witnesses) | [`Examples.lean`](Papers/arxiv_2508_08736/Examples.lean) | `rm12Pair_isMinimalRecoverySet`, `rm24_flower_properties`, `rm24_two_error_failure_a1`, `rm24_four_erasure_blocking_and_three_unblocked`, `rm13_nonoptimal_minimal_recovery_set`, `rm13_count_minimal_recovery_sets_size_two` |
| Section 3 (Theorem 2 / Proposition 1 $\mathrm{RM}(1, 5)$ witness) | [`RM15Bound.lean`](Papers/arxiv_2508_08736/RM15Bound.lean) | `rm15_peterson_weldon_bound_lt_six`, `rm15_box_recovery_six_errors` |
