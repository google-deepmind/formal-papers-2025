# Formalization of *PCP-free APX-Hardness of Nearest Codeword and Minimum Distance*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *PCP-free APX-Hardness of Nearest Codeword and Minimum Distance*
- **Author(s)**: Vijay Bhattiprolu, Venkatesan Guruswami, Xuandi Ren
- **Copyright**: Copyright © 2025 Vijay Bhattiprolu, Venkatesan Guruswami, Xuandi Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11131 (`arXiv:2503.11131v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package completely formalizes every definition, lemma, proposition, theorem, and complexity-theoretic reduction in `arXiv:2503.11131` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

The formalization establishes deterministic polynomial-time and quasipolynomial-time Karp reductions on explicit multi-tape Turing machine models (`CslibFrontier.Computability.Machines.Turing.MultiTape.*`) starting from `CircuitSAT` (`CslibFrontier.Computability.Complexity.Problems.CircuitSAT.CircuitSAT_npHard`), reusing canonical linear-code tensor product infrastructure from `PaperLib.InformationTheory.Coding.TensorProduct` and Hamming-distance APIs from `Mathlib`.

## Theorem Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2503_11131.*`) | Module |
| :--- | :--- | :--- |
| Definitions 1–2 (`main.tex:112–122`) | `NCPInstance`, `MDPInstance`, `GapNCP`, `GapMDP`, `QuasiGapNCP`, `QuasiGapMDP` | `Defs.lean` |
| Theorem `thm:mdp` (lines 129–135, constant gap) | `gapMDP_npHard`, `not_exists_polyTime_approxMDP_of_P_ne_NP` | `MDPHardness.lean` |
| Theorem `thm:mdp` (lines 129–135, quasi-poly gap) | `quasiGapMDP_quasiNPHard`, `not_exists_polyTime_quasiApproxMDP_of_NP_not_subset_QP` | `MDPHardness.lean` |
| Theorem `thm:ncp` (lines 136–145, constant gap) | `gapNCP_npHard`, `not_exists_polyTime_approxNCP_of_P_ne_NP` | `MDPHardness.lean` |
| Theorem `thm:ncp` (lines 136–145, quasi-poly gap) | `quasiGapNCP_quasiNPHard`, `not_exists_polyTime_quasiApproxNCP_of_NP_not_subset_QP` | `MDPHardness.lean` |
| Proposition `prop:quadeq` (lines 179–188, Appendix A) | `homQuadEq_npHard`, `distHomQuadEq_npHard`, `polyTimeReducible_circuitSAT_distHomQuadEq` | `QuadEqHardness.lean` |
| Observation `mult:dist` (lines 202–214) | `matrixTensorCode`, `hammingMinDist_matrixTensorCode` | `TensorRank.lean` |
| Observation `tensoring` (lines 216–220) | `tensorPowCode`, `hammingMinDist_tensorPowCode` | `TensorRank.lean` |
| Lemma `rk2hw` (lines 239–247) | `matrixHammingWeight_ge_of_rank_ge_two`, `matrixHammingWeight_ge_of_rank_ge_two_of_bound` | `TensorRank.lean` |
| Fact `lem:overlap` (lines 249–260) | `card_union_vecSupport_ge`, `mul_card_union_vecSupport_ge` | `TensorRank.lean` |
| Definition `def:eps-balanced` (lines 267–276) | `IsEpsBalanced`, `isEpsBalanced_iff` | `Defs.lean` |
| Lemma `lem:eps-biased` (lines 281–293) | `exists_eps_biased_code`, `balancedCodeMatrix_spec`, `computableInPolyTime_balancedCodeMatrix` | `BalancedCode.lean`, `BalancedCodePolyTime.lean` |
| Lemma `rk1test` (lines 298–316) | `rank_one_testing` | `TensorRank.lean` |
| Section 4 base reduction (lines 331–363) | `quadEqToBaseDistMDP`, `quadEqToBaseDistMDP_yes`, `quadEqToBaseDistMDP_no`, `polyTimeReducible_distHomQuadEq_baseDistGapMDP` | `BaseMDPReduction.lean`, `BaseMDPPolyTime.lean` |
| Proposition `dist:mdp` (lines 373–381, Appendix B) | `distGapMDP_npHard`, `distQuasiGapMDP_quasiNPHard` | `MDPHardness.lean` |
| Section 5 MDP-to-NCP Karp reduction (lines 387–395) | `distMdpToNcp`, `distMdpToNcp_mapsTo`, `polyTimeReducible_distGapMDP_gapNCP` | `TensorPolyTime.lean` |
| Remark 14 (`RNC^(1 + ε)`, lines 403–410) | `gapRNC_base_npHard`, `exactRNC_npHard` | `MDPHardness.lean` |

## Formalization Notes

Two minor edge-case statements in the compiled preprint (`arXiv:2503.11131`) require mild domain hypotheses to hold literally as written; both are repaired cleanly without affecting any downstream proof, and compiling counterexamples under standard Lean axioms are included:

1. **Fact `lem:overlap` (`main.tex:249-260`, `arXiv:2503.11131`)**: The printed statement writes `x, y ∈ F_q^n` linearly independent and concludes `|supp(x) ∪ supp(y)| ≥ (1 + 1 / q) ‖U‖₀` without explicitly restating the standing hypothesis `x, y ∈ U` (where `U ⊆ F_q^n` is the code from Lemma `rk2hw`), even though the proof immediately uses `‖x - c y‖₀ ≥ ‖U‖₀` for every nonzero `c ∈ F_q`. Over `F_q^n` without membership in `U`, the literal statement fails (witnessed by standard basis vectors `e₀, e₁ ∈ (ZMod 2) ^ 3` and the repetition code `U = span {1}` of distance `3`, where `|supp(e₀) ∪ supp(e₁)| = 2 < (1 + 1 / 2) * 3`, proved in `Papers.arxiv_2503_11131.not_overlap_literal_ambient`). Restoring the intended hypothesis `x, y ∈ U` yields the exact bound (`Papers.arxiv_2503_11131.card_union_vecSupport_ge` and `Papers.arxiv_2503_11131.mul_card_union_vecSupport_ge`), which feeds directly into Lemma `rk2hw` and all downstream theorems.

2. **Lemma `lem:eps-biased` (`main.tex:281-293`, `arXiv:2503.11131`)**: The printed statement quantifies over all `ε > 0` and asserts a linear code `C : F_q^n → F_q^N` with `N ≤ (q * n / ε)^2` whose nonzero codewords satisfy `‖C x‖₀ ∈ [(1 - ε)(1 - 1/q)N, (1 - 1/q)N]` (implicitly requiring `ε < 1`, and in the proof at `main.tex:286` implicitly assuming `q ^ m ≥ n / ε` with `ε < 1`). For `ε = 2`, `F = ZMod 2`, and `n = 1`, the bound `N ≤ (2 * 1 / 2)^2 = 1` forces `(1 - 1 / 2) * N ≤ 1 / 2 < 1`, so no injective linear code `C : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)` satisfies the upper weight bound (proved in `Papers.arxiv_2503_11131.not_eps_biased_injective_of_eps_two`). Restricting to `0 < ε < 1` (as used in Section 4, where `ε = 1 / (9 * q) < 1`) makes the lower bound strictly positive and guarantees injectivity (`Papers.arxiv_2503_11131.exists_eps_biased_code`, `Papers.arxiv_2503_11131.balancedCodeMatrix_spec`).

## Module Structure

- `Papers/arxiv_2503_11131/Defs.lean` — Problem instances (`QuadEqSystem`, `MDPInstance`, `GapMDPInstance`, `NCPInstance`, `GapNCPInstance`), multi-tape TM encodings, promise problems (`HomQuadEqPromise`, `DistHomQuadEqPromise`, `GapMDP`, `DistGapMDP`, `QuasiGapMDP`, `DistQuasiGapMDP`, `GapNCP`, `QuasiGapNCP`, `GapRNC`), `IsEpsBalanced`, `ApproximatesMDP`/`ApproximatesNCP`, and `QP`/`QuasiPolyReducible`/`QuasiNPHard`.
- `Papers/arxiv_2503_11131/TensorRank.lean` — Matrix and flattened tensor codes (`PaperLib.InformationTheory.Coding.TensorProduct`), Fact `tensoring`, Lemma `overlap` (+ `not_overlap_literal_ambient`), Lemma `rk2hw`, and Lemma `rk1test` (`rank_one_testing`).
- `Papers/arxiv_2503_11131/BalancedCode.lean` & `BalancedCodePolyTime.lean` — Existence of monic irreducibles over `F_q`, explicit Reed–Solomon + Hadamard `ε`-balanced code `balancedCodeMatrix` (Lemma `lem:eps-biased`, + `not_eps_biased_injective_of_eps_two`), and its polynomial-time certificate.
- `Papers/arxiv_2503_11131/QuadEqHardness.lean` — `CircuitSAT` to `DistHomQuadEqPromise`/`HomQuadEqPromise` reduction (Proposition `prop:quadeq`, Appendix A) and `circuitToQuadEq_last_ne_zero`.
- `Papers/arxiv_2503_11131/LinearAlgebraPolyTime.lean` — Structure encoding rules and polynomial-time Gaussian elimination kernel basis (`nonzeroKernelBasisList`).
- `Papers/arxiv_2503_11131/TensorPolyTime.lean` — Executable Kronecker tensoring (`tensorMDP`, `tensorPowMDP`, `tensorPowMDPBudget`) and polynomial-time `distMdpToNcp` Karp reduction.
- `Papers/arxiv_2503_11131/BaseMDPReduction.lean` & `BaseMDPPolyTime.lean` — Section 4 / Appendix B base reduction `quadEqToBaseDistMDP` with gap `1 + 2 / (3 * |F| + 1)`, zero-last-coordinate slice bound for Remark 14, and polynomial-time certificate.
- `Papers/arxiv_2503_11131/MDPHardness.lean` — Constant-factor tensoring, Remark 14 (`GapRNC`), master quasipolynomial tensoring, `QuasiNPHard` theorems, and direct `ApproximatesMDP`/`ApproximatesNCP` inapproximability corollaries.
- `Papers/arxiv_2503_11131/Witnesses.lean` — Concrete non-degenerate YES/NO witnesses and `ZMod 2` / `ZMod 3` specializations.
- `Papers/arxiv_2503_11131.lean` — Top-level umbrella re-exporting all package modules.
