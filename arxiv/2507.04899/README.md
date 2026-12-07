# Formalization of arXiv:2507.04899v2 — *Total sequences and the lower frame inequality*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Narutaka Ozawa's paper *Total sequences and the lower frame inequality* (`arXiv:2507.04899v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms or unproved external pillars. The formalization covers the entire compiled document (`lower_frame.tex`, lines 1–139 before `\end{document}`) using canonical `PaperLib` carriers (`InnerProductSpace.IsTotalFamily` and `InnerProductSpace.IsLowerSemiFrame`) and the decreasing tail-subspace orthonormal basis library (`PaperLib.Analysis.InnerProductSpace.TailSubspaceBasis`).

## Source & Attribution

- **Title**: *Total sequences and the lower frame inequality*
- **Author / Creator**: Narutaka Ozawa
- **Retained Copyright**: Copyright © 2025 Narutaka Ozawa (retained by the author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2507.04899](https://arxiv.org/abs/2507.04899) (`arXiv:2507.04899v2`, publication date 2025-07-10; `lower_frame.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2507_04899.lean`, `Papers/arxiv_2507_04899/*.lean`, `PaperLib/Analysis/InnerProductSpace/TailSubspaceBasis.lean`, and `README.md`) is an AI-generated adaptation of the source preprint, translating and formalizing its mathematical definitions, theorem statements, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Overview

1. **Canonical Carrier Bridges & Strong-Operator-Topology Rank-One Sums (`Defs.lean`)**:
   - Reuses `InnerProductSpace.IsTotalFamily` (density of `Submodule.span 𝕜 (Set.range v)`) and `InnerProductSpace.IsLowerSemiFrame` from `PaperLib.Analysis.InnerProductSpace.SemiFrame`, providing `ℕ+`-sequence totality characterizations (`isTotalFamily_pnat_iff_topologicalClosure_eq_top`, `isTotalFamily_pnat_iff_orthogonal_eq_bot`, `eq_zero_of_forall_inner_eq_zero_of_isTotalFamily`).
   - Bridges `IsLowerSemiFrame 𝕜 (fun n ↦ (√(lam n) : 𝕜) • v n) 1` to the `ℝ≥0∞` lower frame inequality `‖x‖ₑ ^ 2 ≤ ∑' n, ENNReal.ofReal (lam n) * ‖⟪v n, x⟫_𝕜‖ₑ ^ 2` (`isLowerSemiFrame_one_sqrt_smul_iff`, `isLowerSemiFrame_one_sqrt_smul_iff_ofReal`) and its summable real specialization (`norm_sq_le_tsum_of_isLowerSemiFrame`).
   - Bridges strong-operator-topology convergence of rank-one operators `InnerProductSpace.rankOne 𝕜 (w n) (z n)` in Mathlib's `PointwiseConvergenceCLM` (`H →Lₚₜ[𝕜] H`) to pointwise unconditional `HasSum` expansions (`hasSum_toPointwiseConvergenceCLM_rankOne_iff`) and ordered `Finset.Iic N` partial sums (`tendsto_sum_Iic_of_hasSum`).
2. **Extended-Real Dyadic Cauchy–Schwarz Inequalities (`DyadicCauchySchwarz.lean`)**:
   - Proves the `ℝ≥0∞` dyadic Cauchy–Schwarz inequalities `ennreal_tsum_sq_le_tsum_two_pow_mul_sq` and `ennreal_sum_tail_sq_le` (allowing `∞`) together with `tsum_pnat_three_inv_pow`.
3. **Decreasing Tail Subspaces & Interleaved Orthonormal Basis (`TailSubspaces.lean`, `PaperLib.Analysis.InnerProductSpace.TailSubspaceBasis`)**:
   - Develops and recalls inside `Papers.arxiv_2507_04899` the closed tail spans `tailSpan 𝕜 v n` ($H_n$) and intersection `tailInfty 𝕜 v` ($H_\infty$), automatic separability (`IsTotalFamily.separableSpace`), and finite-dimensionality / one-dimensional step bounds $\dim(H_n \cap H_{n+1}^\perp) \le 1$ (`finiteDimensional_tailSpan_inf_orthogonal_succ`, `rank_tailSpan_inf_orthogonal_succ_le_one`, `finrank_tailSpan_inf_orthogonal_succ_le_one`).
   - Extracts the orthogonal step sequence `stepOrthoVec 𝕜 v` ($x_n$) spanning $H_\infty^\perp$, extracts a countable orthonormal sequence `tailInftyOrthoSeq 𝕜 v` ($y_n$) spanning $H_\infty$, and interleaves them into `interleavedOrthoSeq 𝕜 v` ($u_n$) satisfying $u_n \in H_{\lceil n/2 \rceil}$, $\|u_n\| \le 1$, and unconditional expansion `hasSum_inner_smul_interleavedOrthoSeq`.
4. **Perturbation Rank-One SOT Expansion (`PerturbationExpansion.lean`)**:
   - Chooses finite-tail span approximations `approxSeq 𝕜 v` ($z_n \in \mathrm{span}\{v_k : k \ge n / 2\}$ with $\|u_n - z_n\| < 3^{-n}$), proves `‖perturbationOp 𝕜 v‖ ≤ 1 / 2 < 1`, inverts $\mathrm{id}_H - T$ (`oneSubPerturbationEquiv`), sets $w_n = (\mathrm{id}_H - T)^{-1} u_n$ (`dualFrameVec`), and proves strong-operator-topology rank-one expansion `exists_rankOne_sot_sum_eq_id`.
5. **Ozawa's Lower Frame Inequality & Infinite-Dimensional `ℓ²` Witnesses (`LowerFrameTheorem.lean`)**:
   - Proves existence of strictly positive rescaling weights satisfying the lower frame inequality (`exists_pos_lower_frame_inequality_of_rankOne_sum`, `exists_pos_lower_frame_inequality`).
   - Provides the combined main theorem over `[RCLike 𝕜]` (`exists_rankOne_sot_sum_and_lower_frame_inequality`), the `ℂ`-Hilbert-space specialization (`exists_rankOne_sot_sum_and_lower_frame_inequality_complex`), and the `0`-indexed `ℕ` variant (`exists_rankOne_sot_sum_and_lower_frame_inequality_nat`).
   - Verifies joint hypothesis satisfiability and necessity of rescaling on genuine infinite-dimensional sequences in `lp (fun _ : ℕ+ ↦ ℂ) 2`, including `shrinkingCoordSeq` ($v_n = n^{-1} e_n$) and `nontrivialTailInftySeq` (for which both $H_\infty \ne \{0\}$ and $H_\infty^\perp \ne \{0\}$).

## Source-to-Lean Correspondence

| Compiled Source Item (`lower_frame.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2507_04899` unless noted) |
| :--- | :--- | :--- |
| Preliminaries: column vectors, `vw^*`, `total` sequence (lines 50–63) | `PaperLib.Analysis.InnerProductSpace.SemiFrame`, `Defs.lean` | `InnerProductSpace.IsTotalFamily`, `InnerProductSpace.IsTotalFamily.separableSpace`, `isTotalFamily_pnat_iff_topologicalClosure_eq_top` |
| Lower frame inequality in `[0, ∞]` (lines 78–84) | `PaperLib.Analysis.InnerProductSpace.SemiFrame`, `Defs.lean` | `InnerProductSpace.IsLowerSemiFrame`, `isLowerSemiFrame_one_sqrt_smul_iff`, `norm_sq_le_tsum_of_isLowerSemiFrame` |
| Strong-operator-topology rank-one sum (lines 75–76) | `Defs.lean` | `hasSum_toPointwiseConvergenceCLM_rankOne_iff`, `tendsto_sum_Iic_of_hasSum` |
| Decreasing `H_n`, `H_∞`, `\dim(H_n ∩ H_{n+1}^\perp) ≤ 1` (lines 88–90) | `PaperLib.Analysis.InnerProductSpace.TailSubspaceBasis`, `TailSubspaces.lean` | `tailSpan`, `tailInfty`, `tailSpan_one_eq_top`, `tailSpan_antitone`, `finiteDimensional_tailSpan_inf_orthogonal_succ`, `rank_tailSpan_inf_orthogonal_succ_le_one`, `finrank_tailSpan_inf_orthogonal_succ_le_one` |
| Orthonormal bases `(x_n)`, `(y_n)`, interleaved `(u_n)` (lines 91–101) | `PaperLib.Analysis.InnerProductSpace.TailSubspaceBasis`, `TailSubspaces.lean` | `stepOrthoVec`, `tailInftyOrthoSeq`, `interleavedOrthoSeq`, `interleavedOrthoSeq_mem_tailSpan`, `hasSum_inner_smul_interleavedOrthoSeq` |
| Perturbation `T = ∑ u_n (u_n - z_n)^*`, `‖T‖ < 1`, `w_n = (\id - T)^{-1} u_n` (lines 102–109) | `PerturbationExpansion.lean` | `approxSeq`, `perturbationOp`, `norm_perturbationOp_le_half`, `oneSubPerturbationEquiv`, `dualFrameVec`, `exists_rankOne_sot_sum_eq_id` |
| Dyadic Cauchy–Schwarz & positive lower-frame weights `λ_k` (lines 111–135) | `DyadicCauchySchwarz.lean`, `LowerFrameTheorem.lean` | `ennreal_tsum_sq_le_tsum_two_pow_mul_sq`, `ennreal_sum_tail_sq_le`, `exists_pos_lower_frame_inequality` |
| Main Theorem (lines 71–85) | `LowerFrameTheorem.lean` | `exists_rankOne_sot_sum_and_lower_frame_inequality`, `exists_rankOne_sot_sum_and_lower_frame_inequality_complex`, `exists_rankOne_sot_sum_and_lower_frame_inequality_nat` |
| Infinite-dimensional `ℓ²` non-vacuity & sharpness witnesses | `LowerFrameTheorem.lean` | `shrinkingCoordSeq`, `not_isLowerSemiFrame_shrinkingCoordSeq`, `shrinkingCoordSeq_joint_main_theorem_witness`, `nontrivialTailInftySeq`, `nontrivial_tailInfty_nontrivialTailInftySeq`, `nontrivial_orthogonal_tailInfty_nontrivialTailInftySeq`, `not_isLowerSemiFrame_nontrivialTailInftySeq`, `nontrivialTailInftySeq_joint_main_theorem_witness` |

## Formalization Notes

None.

## Module Breakdown

| Module | Role |
| :--- | :--- |
| `PaperLib/Analysis/InnerProductSpace/TailSubspaceBasis.lean` | Paper-independent decreasing tail subspaces and interleaved orthonormal decomposition |
| `Papers/arxiv_2507_04899/Defs.lean` | Canonical-carrier bridges (`IsTotalFamily`, `IsLowerSemiFrame`) and SOT rank-one `HasSum` / `Iic` lemmas |
| `Papers/arxiv_2507_04899/DyadicCauchySchwarz.lean` | Extended-real dyadic Cauchy–Schwarz inequalities and geometric series identity |
| `Papers/arxiv_2507_04899/TailSubspaces.lean` | 1-to-1 recalls inside `Papers.arxiv_2507_04899` of decreasing tail spans and interleaved orthonormal basis |
| `Papers/arxiv_2507_04899/PerturbationExpansion.lean` | Perturbation operator `T`, invertibility of `id - T`, dual vectors `w_n`, and SOT rank-one expansion |
| `Papers/arxiv_2507_04899/LowerFrameTheorem.lean` | Positive lower-frame weights `λ_k`, main theorem variants, and infinite-dimensional `ℓ²` witnesses |
| `Papers/arxiv_2507_04899.lean` | Root umbrella (`Papers.arxiv_2507_04899`) |
