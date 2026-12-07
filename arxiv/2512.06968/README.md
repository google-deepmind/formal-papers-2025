# Alternating Weighted Residual Flows and the Non-Commutative Gap (`arXiv:2512.06968v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All compiled mathematical statements in `iwr.tex` (`arXiv:2512.06968v1`) hold as stated without hypothesis additions or conclusion modifications.

### Formalization Note on Indexing in Section 4

In Section 2 (`thm:it`) and Section 3, the alternating sequence starts with $P_0 = P_B$ at $n = 0$ ($R_{n+1} = \Phi_{P_B}(R_n)$ for $n$ even and $\Phi_{P_A}(R_n)$ for $n$ odd). In Section 4 (`iwr.tex`, lines 500–542), where $P_B = 0$ makes $\Phi_{P_B}$ the identity, the exposition writes the reduced single-projection orbit $R_{n+1} = \Phi_{P_A}(R_n)$ directly ($R_n = 2^{-(n-1)} R_1$ for $n \ge 1$). Under the strict even/odd schedule of `thm:it`, the identity step at even indices shifts the index by stuttering ($R_1 = R_0$ and $R_{2k} = R_{2k+1} = 2^{-(k-1)} R_1$ for $k \ge 1$) with the identical strong limit $R_\infty = 0$. Both the reduced $\Phi_{P_A}$ orbit (`iterate_weightedResidual_exPA_exR0`) and the exact alternating sequence (`altWRSeq_ex_one`, `altWRSeq_ex_two_mul`, `altWRSeq_ex_two_mul_add_one`, `altWRLimit_ex_eq_zero`) are proved in `Papers/arxiv_2512_06968/Example.lean`.

## Source & Attribution

- **Title**: *Alternating Weighted Residual Flows and the Non-Commutative Gap*
- **Author(s)**: James Tian
- **Copyright**: Copyright © 2025 James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06968 (`arXiv:2512.06968v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2512.06968v1` (`iwr.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero conditional conjecture assumptions. Every definition, lemma, proposition, theorem, corollary, concrete $2 \times 2$ computation, and discussion counterexample in Sections 1–5 of the preprint is formalized over an arbitrary Hilbert space `H` over `RCLike 𝕜` (real or complex), with the two-dimensional example of Section 4 formalized on `EuclideanSpace ℝ (Fin 2)`.

Reusable positive-operator prerequisites are developed in `PaperLib`:
- `PaperLib/Analysis/PositiveOperator/SqrtLimit.lean`: Löwner–Heinz operator monotonicity at exponent $1/2$ (`ContinuousLinearMap.posSqrt_mono`), commutant preservation (`Commute.posSqrt_left`, `Commute.posSqrt_right`), and strong-operator-topology continuity of `posSqrt` along monotone and antitone nets (`ContinuousLinearMap.tendsto_posSqrt_of_antitone`, `ContinuousLinearMap.tendsto_posSqrt_of_monotone`).
- `PaperLib/Analysis/PositiveOperator/DouglasSqrt.lean`: square-root range closure `ContinuousLinearMap.sqrtRangeClosure`, support projection `ContinuousLinearMap.supportProj`, canonical square-root Douglas contraction `ContinuousLinearMap.sqrtFactor`, and intrinsic pushforward/pullback correspondence `ContinuousLinearMap.intrinsicOp` / `ContinuousLinearMap.intrinsicPull` (`ContinuousLinearMap.existsUnique_intrinsicOp_eq`).
- `PaperLib/Analysis/PositiveOperator/Shorted.lean`: Anderson–Duffin–Trapp shorted subspace `ContinuousLinearMap.shortedSubspace` and shorted operator `ContinuousLinearMap.shorted`, Loewner-greatest admissibility (`ContinuousLinearMap.isGreatest_shorted`), the variational quadratic-form infimum (`ContinuousLinearMap.re_inner_shorted_eq_sInf`), vanishing criteria (`ContinuousLinearMap.shorted_eq_zero_tfae`), and the commuting projection formula (`ContinuousLinearMap.shorted_eq_comp_starProjection_of_commute`).

## Module Guide

All paper declarations reside inside `namespace Papers.arxiv_2512_06968` and are exported via `Papers/arxiv_2512_06968.lean`:

- `Papers/arxiv_2512_06968/Residual.lean`:
  - Defines the nonlinear weighted residual map $\Phi_P(R) = R^{1/2}(I - P)R^{1/2}$ (`weightedResidual`), proving positivity (`weightedResidual_nonneg`), Loewner decrease $\Phi_P(R) \le R$ (`weightedResidual_le_self`), positive homogeneity (`weightedResidual_smul_of_nonneg`), fixed-point equivalence $\Phi_P(R) = R \iff \mathrm{ran}(R) \subseteq \ker P$ (`weightedResidual_eq_self_iff`), and equivalence with linear compression $(I - P)R(I - P) \iff R P = P R$ (`weightedResidual_eq_compression_iff_commute`).
- `Papers/arxiv_2512_06968/Flow.lean`:
  - Formalizes Section 2 (`thm:it` and unlabelled Corollary) and Section 3 (`thm:4-1` and `cor:4-2`): the alternating projection selector `altWRProj`, sequence `altWRSeq`, and strong-operator-topology limit `altWRLimit`; monotone convergence and simultaneous fixed-point/kernel support (`alternating_residual_flow_thm`); characterization of attainable limits as the positive cone on $K = \ker P_A \cap \ker P_B$ (`range_altWRLimit_eq_cone`, `range_altWRLimit_eq_subspace_cone`); step-wise dissipated operators `altWRDissip`, global energy balance $R_0 = R_\infty + \sum_{n=0}^\infty D_n$ (`hasSum_altWRDissip_eq_init`), and the vanishing-limit criterion (`altWRLimit_eq_zero_iff_tendsto_sum_altWRDissip`, `altWRLimit_eq_zero_iff_hasSum_altWRDissip`).
- `Papers/arxiv_2512_06968/Example.lean`:
  - Formalizes Section 4 on `EuclideanSpace ℝ (Fin 2)` for $R_0 = \begin{pmatrix} 5 & 3 \\ 3 & 2 \end{pmatrix}$, $P_A = |e_1\rangle\langle e_1|$, and $P_B = 0$: determinant characterization and Schur-complement calculation $R_0|_K = \begin{pmatrix} 0 & 0 \\ 0 & 1/5 \end{pmatrix} > 0$ (`shorted_exR0_eq_exShorted`, `shorted_exR0_pos`), variational infimum check (`sInf_inner_exR0_single_one_add_orthogonal`), explicit square root $R_0^{1/2} = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ (`posSqrt_exR0`), geometric decay of both the pure $\Phi_{P_A}$ orbit (`iterate_weightedResidual_exPA_exR0`) and the alternating sequence (`altWRSeq_ex_two_mul`, `altWRSeq_ex_two_mul_add_one`), strict Loewner gap $R_\infty = 0 < R_0|_K$ (`altWRLimit_ex_lt_shorted`), and two-dimensional counterexamples to additivity, Loewner monotonicity, midpoint concavity, and the Kubo–Ando transformer inequality.
- `Papers/arxiv_2512_06968/Comparison.lean`:
  - Formalizes Section 5 (`lem:5-2`, `cor:f-3`, `prop:f-4`, unlabelled Corollary, Proposition on intrinsic residual maps, `prop:5-7`, `cor:5-8`, and `prop:5-9`): square-root Douglas contraction factorization (`sqrt_factor_of_le`, `altWRLimit_posSqrt_factor`), unique intrinsic factorization on $H_{R_0} = \overline{\mathrm{ran}(R_0^{1/2})}$ (`existsUnique_intrinsicOp_eq_of_le`), intrinsic shorted representation $S = R_0^{1/2} P_M R_0^{1/2}$ (`shorted_inf_ker_eq_intrinsicOp_starProjection`), dominance $R_\infty \le S$ and saturation equivalence $R_\infty = S \iff T_\infty = P_M$ (`altWRLimit_le_shorted`, `altWRLimit_eq_shorted_iff_intrinsicPull_eq_starProjection`), vanishing equivalences for $S = 0$ (`shorted_inf_ker_eq_zero_tfae`), intrinsic residual pullback maps $\Psi_P$ and strong convergence $T_n \to T_\infty$ (`intrinsicResidual`, `intrinsicAltWRSeq`, `tendsto_intrinsicAltWRSeq_intrinsicPull_altWRLimit`), gap localization $G = P_M - T_\infty$ (`altWRGap`, `shorted_sub_altWRLimit_eq_intrinsicOp_altWRGap`), kernel and support projection comparisons (`shorted_ker_le_altWRLimit_ker`, `altWRLimit_supportProj_le_shorted_supportProj`), and two-step stabilization $R_\infty = S = R_0 P_K$ when $R_0$, $P_A$, and $P_B$ commute (`altWRSeq_eq_of_two_le_of_commute`, `altWRLimit_eq_shorted_of_commute`).
