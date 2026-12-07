# Formalization of *A 60-Addition, Rank-23 Scheme for Exact 3×3 Matrix Multiplication* (`arXiv:2508.03857v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A 60-Addition, Rank-23 Scheme for Exact 3x3 Matrix Multiplication*
- **Author(s)**: Joshua Stapleton
- **Copyright**: Copyright © 2025 Joshua Stapleton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03857 (`arXiv:2508.03857v2`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the constructive algebraic results of Joshua Stapleton's *A 60-Addition, Rank-23 Scheme for Exact 3×3 Matrix Multiplication* (`arXiv:2508.03857v2`).

Specifically, we formalize:
- **Straight-Line Arithmetic Circuit Model**: Sequential register evaluation over arbitrary (possibly noncommutative) associative rings `R`, counting binary scalar multiplications (`mulCount`), binary scalar additions/subtractions (`addCount`), and total binary scalar arithmetic operations (`arithCount = mulCount + addCount`).
- **Exactness and Operation Counts of the 60-Addition, Rank-23 Scheme**: Both the direct evaluation `fast3x3Rank23` and the causal straight-line circuit `stapleton60Program` corresponding to Section 5 and Appendix A Listing 1 (`fast_3x3_rank23`), proving `stapleton60Program.mulCount = 23`, `stapleton60Program.addCount = 60`, `stapleton60Program.arithCount = 83`, and `fast3x3Rank23 A B = A * B` identically for all `3 × 3` matrices `A, B` over every associative ring `R` without a change of basis.
- **Ternary Trilinear Tensor Decomposition and Addition Reduction**: Extraction of the ternary weight matrices `(W_A, W_B, W_C)` with entries in `{-1, 0, 1}` (`stapleton60Scheme`), equivalence with `fast3x3Rank23`, verification of all `729` Brent trilinear tensor equations, and comparison between the naive unshared addition cost (`97`) and the shared straight-line addition count (`60`).
- **Constructive Upper Bounds and Concrete Witnesses**: The universal constructive existence theorem (`exists_exact_noncomm_3x3_scheme_rank23_add60`), comparison with prior records (`61` and `62` additions), and concrete evaluations over `ℤ`, `ℚ`, and the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`.

Stochastic neural network training runs (AdamW optimization, temperature-annealed ternarization schedules, and empirical wall-clock timings) are algorithmic discovery procedures used to find the scheme rather than mathematical theorems; the resulting scheme and all of its algebraic and complexity properties are proved unconditionally.

## Module Map

- [`Papers/arxiv_2508_03857.lean`](Papers/arxiv_2508_03857/): root export module re-exporting all submodules.
- [`Papers/arxiv_2508_03857/StraightLineProgram.lean`](Papers/arxiv_2508_03857/StraightLineProgram.lean): straight-line arithmetic circuits, well-formedness, register evaluation over `[Ring R]`, and binary operation counters.
- [`Papers/arxiv_2508_03857/Scheme60.lean`](Papers/arxiv_2508_03857/Scheme60.lean): `fast3x3Rank23`, `stapleton60Program`, operation-count proofs (`23` multiplications, `60` additions/subtractions, `83` total operations), and noncommutative exactness `fast3x3Rank23 A B = A * B`.
- [`Papers/arxiv_2508_03857/TensorDecomposition.lean`](Papers/arxiv_2508_03857/TensorDecomposition.lean): ternary weight matrices `(W_A, W_B, W_C)` (`stapleton60Scheme`), equivalence with `fast3x3Rank23`, Brent trilinear identity proof, and naive-vs-shared addition cost comparison (`60 < 97`).
- [`Papers/arxiv_2508_03857/Verification.lean`](Papers/arxiv_2508_03857/Verification.lean): headline constructive upper-bound theorem (`exists_exact_noncomm_3x3_scheme_rank23_add60`) and concrete verification witnesses over `ℤ`, `ℚ`, and `Matrix (Fin 2) (Fin 2) ℤ`.
- [`PaperLib/LinearAlgebra/Matrix/BilinearScheme.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/BilinearScheme.lean): reusable theory of integer-weighted bilinear matrix multiplication schemes over associative rings and the Brent trilinear equations.
