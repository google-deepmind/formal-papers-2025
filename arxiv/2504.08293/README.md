# Skew Plücker Relations (`arXiv:2504.08293v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Skew Plücker Relations** by Kazuya Aokage, Eriko Shinkawa, and
Hiro-Fumi Yamada, SIGMA 21 (2025), 080, 19 pages (`arXiv:2504.08293v2`).

## Scope

- **Scope**: Formalizes all mathematical definitions, propositions, theorems, corollaries, and
  worked examples across Sections 1, 2, and 3 of `arXiv:2504.08293v2` (matrix relative Plücker
  relations, block-determinant Laplace expansion, Jacobi–Trudi Schur polynomials in variables
  `u = (u_1, u_2, ...)`, hook-derivative formula, Theorem 2.1, Propositions 3.1–3.3, Corollary 3.4,
  Theorem 3.5, and Example 3.6). In Corollary 3.4(3) (`line 772`), the formalization includes the
  sharp boundary condition on $(m, r_1, r_2)$ and provides explicit non-vanishing counterexamples in
  every excluded boundary case (see `## Formalization Notes`).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2504_08293` and
  exported via `Papers/arxiv_2504_08293.lean`.

## Formalization Notes

### 1. Boundary Side Condition in Corollary 3.4(3) (`arXiv:2504.08293v2`, Section 3, `line 772`)

- **Source location**: Kazuya Aokage, Eriko Shinkawa, and Hiro-Fumi Yamada, *"Skew Plücker Relations"*,
  SIGMA 21 (2025), 080 (`arXiv:2504.08293v2`), Section 3, Corollary 3.4(3) (`sigma25-080.tex`,
  line 772; following the remark on line 763 that $m = 0$ is included).
- **Note**: Corollary 3.4(3) states that for all $r_1, r_2 \ge 0$ (with $m \ge 0$ tacitly
  included by line 763),
  $$\sum_{i = 0}^{n + m} (-1)^i S_{r_1}(-\tilde{\partial}) S_{k_0 \dots k_{n-2} \ell_i}(u)
    \cdot S_{r_2}(\tilde{\partial}) S_{\ell_0 \dots \widehat{\ell_i} \dots \ell_{n+m}}(u) = 0.$$
  Using the hook-derivative actions
  $S_{r_1}(-\tilde{\partial}) S_L(u) = (-1)^{r_1} S_{L / H^0_{r_1 - 1}}(u)$ (for $r_1 \ge 1$) and
  $S_{r_2}(\tilde{\partial}) S_L(u) = S_{L / H^{r_2 - 1}_0}(u)$ (for $r_2 \ge 1$), the case
  $r_1, r_2 \ge 1$ reduces (up to the sign $(-1)^{r_1}$) to $\xi(H^0_{r_1 - 1}, H^{r_2 - 1}_0)$,
  corresponding to hook parameters $(a, b, c, d) = (1, r_1 - 1, r_2, 0)$ in Proposition 3.3(4).
  However, Proposition 3.3(4) requires $0 < a \le m$, $0 \le d \le m - 1$, and $a + d \ne m$:
  - When $m = 0$ and $r_1, r_2 \ge 1$, the bounds $0 < a \le m$ and $0 \le d \le m - 1$ both fail
    at $(a, b, c, d) = (1, r_1 - 1, r_2, 0)$. Similarly, when $m = 0$ and exactly one of $r_1, r_2$
    is positive, the sum reduces to $\xi(H^0_{r_1 - 1}, 0)$ (with $a = 1$) or
    $\xi(0, H^{r_2 - 1}_0)$ (with $d = 0$), where the hypotheses $1 \le a \le m$ and
    $0 \le d \le m - 1$ of Proposition 3.1(1)–(2) fail.
  - When $m = 1$ and $r_1, r_2 \ge 1$, the hook parameters $(a, b, c, d) = (1, r_1 - 1, r_2, 0)$
    satisfy $a + d = 1 + 0 = m$, violating the side condition $a + d \ne m$ of Proposition 3.3(4).
  - When $m \ge 2$, or $m = 1$ with $r_1 = 0$ or $r_2 = 0$ (via Proposition 3.1(1)–(2) and the
    ordinary relative Plücker relation), or $m = 0$ with $r_1 = r_2 = 0$, the identity holds
    unconditionally for all $n \ge 1$ and all index tuples $K, L$.
- **Lean counterexamples** (in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_08293/ErrataCounterexamples.lean), on
  genuine Schur polynomials $S_L(u) \in R[u_1, u_2, \dots]$ with strictly decreasing index tuples
  $K, L$):
  - `differentialRelativePlucker_3_counterexample_m0_left`: for $n = 1, m = 0, r_1 = 1, r_2 = 0$,
    $K = \emptyset$, and $L = (1, 0)$, the alternating sum equals $-1 \ne 0$.
  - `differentialRelativePlucker_3_counterexample_m0_right`: for $n = 1, m = 0, r_1 = 0, r_2 = 1$,
    $K = \emptyset$, and $L = (1, 0)$, the alternating sum equals $-1 \ne 0$.
  - `differentialRelativePlucker_3_counterexample_m0_both_pos`: for $n = 2, m = 0, r_1 = 2, r_2 = 1$,
    $K = (5)$, and $L = (4, 3, 2)$, the alternating sum has $(u_3)^3$ coefficient $1 \ne 0$.
  - `differentialRelativePlucker_3_counterexample_m1`: for $n = 2, m = 1, r_1 = 2, r_2 = 1$,
    $K = (1)$, and $L = (4, 3, 2, 0)$, the alternating sum equals $2 u_1 u_2 \ne 0$.
- **Sharp amended theorem**: Formalized in [`DifferentialRelativePlucker.lean`](Papers/arxiv_2504_08293/DifferentialRelativePlucker.lean)
  as `differentialRelativePlucker_3` under the exact necessary and sufficient condition
  $m \ge 2 \lor (m = 1 \land (r_1 = 0 \lor r_2 = 0)) \lor (m = 0 \land r_1 = 0 \land r_2 = 0)$.

## Source & Attribution

- **Title**: *Skew Plücker Relations*
- **Authors**: Kazuya Aokage, Eriko Shinkawa, Hiro-Fumi Yamada
- **Source**: SIGMA 21 (2025), 080, 19 pages (`arXiv:2504.08293v2`,
  https://arxiv.org/abs/2504.08293, DOI: https://doi.org/10.3842/SIGMA.2025.080)
- **Copyright**: Original paper copyright (c) 2025 the author(s).
- **License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
- **Modifications**: Mathematical definitions, statements, and proofs translated and formalized in
  Lean 4; no endorsement by the original authors is implied.

## Section-to-Module Mapping

| Paper Section / Result | Source Location (`sigma25-080.tex`) | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 1: Matrix minors & `m`-relative Plücker relation | `lines 55–125` | [`MatrixPlucker.lean`](Papers/arxiv_2504_08293/MatrixPlucker.lean): `matrixMinor`, `topMinor`, `blockMatrix`, `blockDet`, `blockDet_eq_sum`, `blockDet_add_mul`, `blockDet_eq_zero_of_eq_leftCols`, `relativePlucker_matrix`, `relativePlucker_grassmann24`, `relativePlucker_m1_n2` |
| Section 2: Generating-function Schur polynomials & hook derivatives | `lines 127–200` | [`DifferentialPlucker.lean`](Papers/arxiv_2504_08293/DifferentialPlucker.lean): `uHomPoly`, `pderiv_uHomPoly`, `schurPolyU`, `skewSchurPolyU`, `skewSchurHookU`, `relativePlucker_schurU`, `relativePlucker_schurU_example`, `pderiv_schurPolyU` |
| Section 2: Jacobi–Trudi Schur bridge & concrete example `S_{1,3}` | `lines 128–131` | [`HookBlockDet.lean`](Papers/arxiv_2504_08293/HookBlockDet.lean): `padSeq`, `seqSkewDet`, `seqSkewDet_comp_perm_left`, `seqSkewDet_pad_elim0`, `schurSeq_example_13`, `seqSkewDet_betaNumber_eq_diagramSchurPoly`, `seqSkewDet_betaNumber_eq_schurPoly` |
| Section 2, Theorem 2.1: Differential Plücker relations | `lines 202–207` | [`DifferentialPlucker.lean`](Papers/arxiv_2504_08293/DifferentialPlucker.lean): `uDeriv`, `differentialPlucker` |
| Section 3: Hook skew Schur determinants & block-determinant identity (equation (3.1)) | `lines 209–255` | [`HookBlockDet.lean`](Papers/arxiv_2504_08293/HookBlockDet.lean): `hookSeq`, `hookColSeq`, `seqSkewHook`, `xiHookSum`, `hookBlockMatrix`, `hookBlockDet`, `xi_eq_hookBlockDet`, `xiHookSum_eq_hookBlockDet`, `hookBlockDet_succ_eq_sum`, `hookBlockDet_eq_sum_filter` |
| Section 3, Propositions 3.1, 3.2(1)–(4), 3.3(1)–(4) & non-proportionality | `lines 257–761` | [`HookRelations.lean`](Papers/arxiv_2504_08293/HookRelations.lean): `xiHookSum_prop31_left`, `xiHookSum_prop31_right`, `xiHookSum_prop32_1`..`4`, `xiHookSum_prop33_1`..`4`, `xiHookSum_nonproportional_witness` |
| Section 3, Corollary 3.4(1)–(3): Differential relative Plücker relations | `lines 763–774` | [`DifferentialRelativePlucker.lean`](Papers/arxiv_2504_08293/DifferentialRelativePlucker.lean): `sHookTildeDeriv`, `sHookNegTildeDeriv`, `sHookTildeDeriv_schurPolyU`, `sHookNegTildeDeriv_schurPolyU`, `differentialRelativePlucker_1`, `differentialRelativePlucker_2`, `differentialRelativePlucker_3` |
| Section 3, Corollary 3.4(3): Boundary counterexamples | `lines 763–772` | [`ErrataCounterexamples.lean`](Papers/arxiv_2504_08293/ErrataCounterexamples.lean): `differentialRelativePlucker_3_counterexample_m0_left`, `differentialRelativePlucker_3_counterexample_m0_right`, `differentialRelativePlucker_3_counterexample_m0_both_pos`, `differentialRelativePlucker_3_counterexample_m1` |
| Section 3, Theorem 3.5: Skew Plücker relations for even `m` | `lines 777–871` | [`SkewPlucker.lean`](Papers/arxiv_2504_08293/SkewPlucker.lean): `isHookPair`, `hookPairsOfSize`, `hookPairsBiSum`, `hookCell1`..`hookCell9`, `skewPlucker_four_mul_even`, `skewPlucker_even` |
| Section 3, Example 3.6: Worked case `n = 3, m = 2, N = 5` | `lines 875–958` | [`SkewPlucker.lean`](Papers/arxiv_2504_08293/SkewPlucker.lean): `example36_card_cells`, `example36_skewPlucker` |
