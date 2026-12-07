# A Characterization of a Subclass of Separate Ratio-Type Copulas (`arXiv:2505.14058v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Ziad Adwan and Nicola Sottocornola,
*A Characterization of a Subclass of Separate Ratio-Type Copulas* (`arXiv:2505.14058v1`,
`2025-05-20`, `math.ST`).

## Formalization Notes

Source formalized: Ziad Adwan and Nicola Sottocornola, *A Characterization of a Subclass of Separate
Ratio-Type Copulas*, `arXiv:2505.14058v1` (`2025-05-20`).

All definitions, remarks, examples, and theorems in the main body of the paper (Sections 1–7) and
all `B1`, `B3`, and `B4` classifications in Appendix Table 1 hold as stated under $C^1([0, 1])$
generator regularity. In the auxiliary `A3` column ($f(u) g(v) \le 1 - u v$) and Row 9 `B2`/`A3`
entries of Appendix Table 1, as well as a few minor proof-text remarks in the main body, we record
the following notes along with their Lean 4 formalizations and counterexamples in
[`Papers/arxiv_2505_14058/Benchmarks.lean`](Papers/arxiv_2505_14058/Benchmarks.lean):

1. **Appendix Table 1, Rows 2 and 4 — Transposed `b ≤ 41` / `41 < b` cutoff for `A3`**:
   - **Printed table**: Row 2 ($f(u) = \log_b(u + b(1 - u))$, $g(v) = \log_b(v + b(1 - v))$) lists
     `A3 = T` for all $1 < b$, while Row 4 ($f(u) = 1 - u$, $g(v) = \log_b(v + b(1 - v))$) splits
     at $1 < b \le 41$ (`A3 = T`) versus $41 < b$ (`A3 = F`).
   - **Mathematical behavior**: For Row 4, since $0 \le \log_b(v + b(1 - v)) \le 1$ and $u v \le u$
     on $[0, 1]^2$, $(1 - u) \log_b(v + b(1 - v)) \le 1 - u \le 1 - u v$ holds for **every**
     $1 < b$ (including $b = 42 > 41$). Conversely, for the symmetric pair in Row 2, `A3` holds for
     $1 < b \le 41$ (up to $b_* \approx 41.64$) and fails for larger bases: at $b = 64 > 1$ and
     $u = v = 7 / 8$, $u + b(1 - u) = 71 / 8 > 8 = 64^{1/2}$ implies $f(7 / 8)^2 > 1 / 4 > 15 / 64
     = 1 - (7 / 8)^2$. Thus the $1 < b \le 41$ / $41 < b$ split belongs to Row 2 rather than Row 4.
   - **Lean declarations**: `Papers.arxiv_2505_14058.not_logBenchGen_A3_sixty_four`,
     `Papers.arxiv_2505_14058.logBenchGen_A3_of_le_forty_one`,
     `Papers.arxiv_2505_14058.affineBenchGen_logBenchGen_A3`, and
     `Papers.arxiv_2505_14058.affineBenchGen_logBenchGen_A3_forty_two`.

2. **Appendix Table 1, Row 6 — Upper parameter bound for `A3` on
   $(\log_b(u + b(1 - u)), \cos(\pi v / 2))$**:
   - **Printed table**: Row 6 (written with variable $v$ in the first column as
     $\log_b(v + b(1 - v))$ paired with $\cos(\pi v / 2)$) lists `A3 = T` for all $1 < b$.
   - **Mathematical behavior**: While `B1`, `B2`, `B3`, and `B4` hold for all $1 < b$ and `A3`
     holds on $1 < b \le 41$, as $b \to \infty$ we have $\log_b(u + b(1 - u)) \to 1$ for every
     fixed $u \in [0, 1)$; in particular, at $b = 2^{20} > 1$, $u = 3 / 4$, and $v = 1 / 2$,
     $\log_b(u + b(1 - u)) > 9 / 10$ and $\cos(\pi / 4) = \sqrt{2} / 2$, so
     $f(3 / 4) g(1 / 2) > 9 \sqrt{2} / 20 > 5 / 8 = 1 - (3 / 4)(1 / 2)$, violating `A3`.
   - **Lean declarations**: `Papers.arxiv_2505_14058.not_logBenchGen_cosBenchGen_A3_large` and
     `Papers.arxiv_2505_14058.logBenchGen_cosBenchGen_A3_of_le_forty_one` (with `B4` for all
     $1 < b$ in `Papers.arxiv_2505_14058.logBenchGen_cosBenchGen_B4`).

3. **Appendix Table 1, Row 8 — Rounded `3.7` decimal threshold for `A3` on
   $((e^{a u} - e^a)/(1 - e^a), (e^{a v} - e^a)/(1 - e^a))$**:
   - **Printed table**: Row 8 lists `A3 = T` for $0 < a \le 3.7$ and `A3 = F` for $3.7 < a$.
   - **Mathematical behavior**: The exact threshold where $\max_{[0, 1]} ((e^{a u} - e^a)/(1 - e^a)
     - \sqrt{1 - u^2}) = 0$ is $a_* \approx 3.729$, so `3.7` is a one-decimal-place rounding: `A3`
     holds for all $0 < a \le 37 / 10$ and continues to hold at $a = 93 / 25 = 3.72 > 3.7$, while
     failing for $a = 4 > 3.7$ (at $u = v = 1 / 2$).
   - **Lean declarations**: `Papers.arxiv_2505_14058.expRatioBenchGen_A3_of_le`,
     `Papers.arxiv_2505_14058.expRatioBenchGen_A3_ninety_three_twenty_fifths`, and
     `Papers.arxiv_2505_14058.not_expRatioBenchGen_A3_four`.

4. **Appendix Table 1, Row 9 — Flat segment (`B2`) and `A3` on $(h_M(u), h_M(v))$ for $1 < M < 2$**:
   - **Printed table**: Row 9 ($h_M(u), h_M(v)$ with $1 < M < 2$) lists `B1 = T`, `B2 = T`,
     `A3 = T`, `B3 = T`, and `B4 = F`.
   - **Mathematical behavior**: By definition (Eq. (7)), $h_M(u) = 1$ on the non-degenerate
     interval $[0, 1 - 1 / M]$ when $M > 1$, so $h_M$ is nonincreasing (`AntitoneOn`) rather than
     strictly decreasing (`B2`), and at $u = v = 1 - 1 / M \in (0, 1)$ we have
     $h_M(u) h_M(v) = 1 > 1 - (1 - 1 / M)^2 = 1 - u v$, so `A3` does not hold (instead, the scaled
     bound $h_M(u) h_M(v) \le M(1 - u v)$ established in Remark 4.2 holds). Meanwhile `B1`, `B3`,
     and the failure of `B4` hold as tabulated, and
     [`Papers/arxiv_2505_14058/ConcaveCharacterization.lean`](Papers/arxiv_2505_14058/ConcaveCharacterization.lean)
     additionally provides a $C^\infty([0, 1])$ strictly decreasing concave smoothing
     (`hyperbolicCapGen`) satisfying `B1`, `B2`, and `B3` directly with $1 < \max\{a, b\} < 2$ and
     $\max_{\partial S} G < \alpha_2$.
   - **Lean declarations**: `Papers.arxiv_2505_14058.piecewiseLinearCap_B1`,
     `Papers.arxiv_2505_14058.antitoneOn_piecewiseLinearCap_Icc`,
     `Papers.arxiv_2505_14058.concaveOn_piecewiseLinearCap_Icc`,
     `Papers.arxiv_2505_14058.not_piecewiseLinearCap_B2`,
     `Papers.arxiv_2505_14058.not_piecewiseLinearCap_A3`,
     `Papers.arxiv_2505_14058.not_piecewiseLinearCap_B4`, and
     `Papers.arxiv_2505_14058.separateRatioBoundaryMax_lt_alphaMax_hyperbolicCapGen`.

5. **Minor proof-text clarifications in Remark 3.2 (Eq. (6)), Remark 4.2, and Example 6.1**:
   - **Remark 3.2 / Eq. (6)**: On the boundary edge $u = 1$, $G(1, v) = -f'(1)(g(v) + v g'(v))$,
     whose maximum over $v \in [0, 1]$ is $-f'(1)$ (attained at $v = 0$; the printed display writes
     $G(1, v) = -f'(1)$ as shorthand for $\max_v G(1, v) = -f'(1)$). The stated identity Eq. (6),
     $\max_{\partial S}(G) = \max\{M, N\}$, holds as printed.
   - **Remark 4.2**: The proof compares $f \le h_M$ and $g \le h_N$ with $M = -f'(1)$ and
     $N = -g'(1)$, assuming without loss of generality $M \ge N$ and writing $\alpha_2 = M$. Under
     B1–B3 alone, $M = \max_{\partial S}(G)$ need not equal $\alpha_2 = \max_S(G)$, but
     $\max\{M, N\} = \max_{\partial S}(G) \le \alpha_2$ always holds, so the piecewise-linear
     comparison directly yields $f(u) g(v) \le \max\{M, N\}(1 - u v) \le \alpha_2(1 - u v)$ as
     stated.
   - **Example 6.1**: The printed display has minor typographical slips ($f(x) = 1 - u^n$ for
     $f(u) = 1 - u^n$, and "condition B5" for condition B4), and when $m = 1$ or $n = 1$ the
     stationary point $((m - 1)/(n + m))^{1/n}, ((n - 1)/(n + m))^{1/m}$ lies on the boundary of
     $S$ rather than the strict interior. In all cases $1 \le m \le n$, $\max_S(H) = n + 1 =
     \max\{a, b\} + 1$ holds as stated.

## Source & Attribution

- **Title**: A Characterization of a Subclass of Separate Ratio-Type Copulas
- **Authors**: Ziad Adwan and Nicola Sottocornola
- **Copyright**: Copyright © 2025 Ziad Adwan and Nicola Sottocornola (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2505.14058> (`arXiv:2505.14058v1`, `2025-05-20`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This formalization (`Papers/arxiv_2505_14058/`,
  `Papers/arxiv_2505_14058.lean`, and `README.md`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating the mathematical definitions, remarks, examples, theorems,
  proofs, and benchmark generator tables into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2505_14058.lean`](Papers/arxiv_2505_14058/)
  (`Papers.arxiv_2505_14058`, declarations in `namespace Papers.arxiv_2505_14058`).
- Every formalizable definition, remark, example, theorem, and benchmark entry in the paper is
  formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero `sorry`s and zero extra axioms.
- Bivariate copulas are modeled directly via `ProbabilityTheory.IsCopula` and
  `ProbabilityTheory.Copula` on `unitInterval × unitInterval` from
  `PaperLib.Statistics.Dependence.Copula.Basic`. Following the paper's use of endpoint slopes
  $-f'(1), -g'(1)$ and compact extrema $\min_S G, \max_S G$, univariate generators
  $f, g : \mathbb{R} \to \mathbb{R}$ are given explicit $C^1([0, 1])$ regularity
  (`ContDiffOn ℝ 1 _ (Set.Icc 0 1)`) using derivatives within `[0, 1]`
  (`derivWithin _ (Set.Icc 0 1)`).

| Module | Source correspondence | Key Lean declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2505_14058/Basic.lean`](Papers/arxiv_2505_14058/Basic.lean) | Sections 1–3: Eqs. (1)–(4), Definition 2.1, Eq. (5), Remarks 3.1–3.2 (with Eq. (6)), Theorem 3.3 | `ratioCopulaFun`, `separateRatioFun`, `separateRatioG`, `separateRatioAlphaMin`, `separateRatioAlphaMax`, `separateRatioAlphaMin_lt_zero`, `one_le_separateRatioAlphaMax`, `unitSquareBoundary`, `mem_unitSquareBoundary_iff_mem_frontier`, `separateRatioBoundaryMax`, `separateRatioIneqLHS`, `hasDerivWithinAt_separateRatioFun_mixed`, `isCopula_separateRatioFun_iff_ineq`, `separateRatioFun_rescale`, `separateRatioBoundaryMax_eq_max`, `isCopula_separateRatioFun_of_mem_Icc`, `Copula.separateRatio`, `isCopula_separateRatioFun_of_mem_Icc_unnormalized` |
| [`Papers/arxiv_2505_14058/ConcaveCharacterization.lean`](Papers/arxiv_2505_14058/ConcaveCharacterization.lean) | Sections 4–7: Example 4.1, Eq. (7), Remark 4.2, Theorem 5.1 (with Eqs. (8)–(9)), Eq. (10), Condition B4, Example 6.1, Theorem 7.1 (with Eq. (11)), Remark 7.2 | `cubicRatioGen`, `separateRatioAlphaMin_cubicRatioGen`, `separateRatioAlphaMax_cubicRatioGen`, `isCopula_separateRatioFun_neg_thirty_cubicRatioGen`, `exists_isCopula_separateRatioFun_notMem_Icc`, `le_piecewiseLinearCap_of_concaveOn`, `piecewiseLinearCap_mul_le`, `mul_le_alphaMax_mul_one_sub_mul`, `separateRatioBoundaryMax_eq_max_neg_deriv_one`, `separateRatioAlphaMin_eq_neg_mul_deriv_one`, `mem_Icc_of_isCopula_separateRatioFun_of_alphaMax_eq_boundaryMax`, `hyperbolicCapGen`, `separateRatioBoundaryMax_lt_alphaMax_hyperbolicCapGen`, `separateRatioH_one_sub_rpow_le`, `separateRatioH_one_sub_rpow_crit`, `sSup_separateRatioH_one_sub_rpow`, `separateRatioAlphaMax_eq_boundaryMax_of_B4`, `isCopula_separateRatioFun_iff`, `Copula.ofSeparateRatioConcave`, `sSup_separateRatioH_eq_max_add_one`, `exists_concave_B4_not_A3` |
| [`Papers/arxiv_2505_14058/Benchmarks.lean`](Papers/arxiv_2505_14058/Benchmarks.lean) | Appendix Table 1 | `powerBenchGen`, `logBenchGen`, `cosBenchGen`, `affineBenchGen`, `expProdBenchGen`, `expRatioBenchGen`, univariate `B1–B3` and $-f'(1)$ formulas, pairwise `B4` and `A3` theorems across all nine benchmark rows, plus sharp parameter-range refinements and counterexamples |
| [`Papers/arxiv_2505_14058/BenchmarkCopulas.lean`](Papers/arxiv_2505_14058/BenchmarkCopulas.lean) | Closed-form instantiations of Theorem 7.1 on Example 6.1 and Appendix Table 1 | `isCopula_separateRatioFun_iff_neg_derivWithin_one`, `isCopula_separateRatioFun_powerBenchGen_pair_iff`, `isCopula_separateRatioFun_powerBenchGen_iff`, `isCopula_separateRatioFun_logBenchGen_iff`, `isCopula_separateRatioFun_cosBenchGen_iff`, `isCopula_separateRatioFun_affine_logBenchGen_iff`, `isCopula_separateRatioFun_cos_affineBenchGen_iff`, `isCopula_separateRatioFun_log_cosBenchGen_iff`, `isCopula_separateRatioFun_expProdBenchGen_iff`, `isCopula_separateRatioFun_expRatioBenchGen_iff` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2505_14058
lake exe axioms --module Papers.arxiv_2505_14058
```
