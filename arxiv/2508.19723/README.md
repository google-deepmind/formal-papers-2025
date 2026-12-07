# `arXiv:2508.19723`: Sturdiness and Cross-$t$-Intersecting Separated Families

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, theorems, examples, and
counterexamples in Yongjiang Wu, Zhiyi Liu, Lihua Feng, and Yongtao Li, *Two results on set
families: Sturdiness and intersection*, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Formalization Notes

Notes on `Frankl_sProblem.tex` (`arXiv:2508.19723`; no explicit `vN`
version suffix is recorded in the local source archive).

### Section 3.3, Proof of Theorem `\label{t3}` (`lines 672–679`)

#### Statement discrepancy in intermediate proof steps

In `Frankl_sProblem.tex` Section 3.3 (`lines 666–680`), the proof defines
$$
f(a) = \omega_1(\mathcal{K}_k(a, \ell, t)) + \omega_2(\mathcal{S}_k(a, \ell')), \qquad
g(a) = \omega_1(\mathcal{S}_k(a, \ell)) + \omega_2(\mathcal{K}_k(a, \ell', t)),
$$
for weights $\omega_1(j) = \binom{k - j}{\ell - j}(n - 1)^{\ell - j}$ and
$\omega_2(j) = \binom{k - j}{\ell' - j}(n - 1)^{\ell' - j}$, and asserts three intermediate
inequalities under the standing hypotheses $n \ge 2$ and $k \ge \ell \ge \ell' \ge t \ge 1$:

1. **Line 672**: $\omega_1(j + t) \ge \omega_2(j + t)$ for $j \in [0, \ell' - a]$.
   When $n = 2$, $k = 3$, $\ell = 3$, $\ell' = 2$, $t = 1$, and $j = 0$, one obtains
   $\omega_1(1) = \binom{2}{2} 1^2 = 1 < 2 = \binom{2}{1} 1^1 = \omega_2(1)$.
2. **Lines 673–674**: $f(a + 1) - f(a) \ge 0$ for all $a \in [t, \ell' - 1]$ (concluding
   $f(\ell') = \max_{a \in [t, \ell']} f(a)$).
   At $(n, k, \ell, \ell', t) = (2, 3, 3, 2, 1)$ and $a = 1 \in [1, 1]$, direct evaluation gives
   $f(1) = 8 > 7 = f(2)$, so $f(2) - f(1) = -1 < 0$.
3. **Lines 677–679**: $f(a) \ge g(a)$ for all $a \in [t, \ell']$, deduced from
   $\mathcal{K}_k(a, \ell', t) \setminus \mathcal{S}_k(a, \ell') \subseteq
   \mathcal{K}_k(a, \ell, t) \setminus \mathcal{S}_k(a, \ell)$ (which compares unweighted set
   inclusions without accounting for the reversed weight ordering $\omega_1(1) < \omega_2(1)$).
   At $(n, k, \ell, \ell', t) = (2, 3, 3, 2, 1)$ and $a = 2$, one has $f(2) = 7 < 9 = g(2)$.

#### Compiling Lean counterexamples

Formalized in `Papers/arxiv_2508_19723/SeparatedApplications.lean` on the exact definitions
`Papers.arxiv_2508_19723.sepWeight`, `Papers.arxiv_2508_19723.fPrefixWeight`, and
`Papers.arxiv_2508_19723.gPrefixWeight`:

- `Papers.arxiv_2508_19723.sepWeight_not_le_at_3_2_3_2`: proves
  `sepWeightNat 3 2 3 1 < sepWeightNat 3 2 2 1` and `sepWeight 3 2 3 1 < sepWeight 3 2 2 1`
  (`1 < 2`).
- `Papers.arxiv_2508_19723.fPrefixWeight_gt_succ_at_3_2_3_2_1`: proves
  `fPrefixWeight 3 2 3 2 1 2 < fPrefixWeight 3 2 3 2 1 1` with `fPrefixWeight 3 2 3 2 1 2 = 7` and
  `fPrefixWeight 3 2 3 2 1 1 = 8`.
- `Papers.arxiv_2508_19723.fPrefixWeight_lt_gPrefixWeight_at_3_2_3_2_1`: proves
  `fPrefixWeight 3 2 3 2 1 2 < gPrefixWeight 3 2 3 2 1 2` with `fPrefixWeight 3 2 3 2 1 2 = 7` and
  `gPrefixWeight 3 2 3 2 1 2 = 9`.

#### Proof of the theorem statement

The statement of Theorem `\label{t3}` itself remains true as written, including at $(2, 3, 3, 2, 1)$
where $\max\{f(2), g(3)\} = \max\{7, 10\} = 10$ still dominates $f(1) = 8$ and $g(2) = 9$.
`Papers/arxiv_2508_19723/SeparatedFamilies.lean`
(`Papers.arxiv_2508_19723.card_add_le_max_separated`) proves Theorem `\label{t3}` in full
generality via discrete convexity:

- Using $\Delta^+_{\mathcal{K}}(a) \le 2\Delta^+_{\mathcal{K}}(a + 1)$ and
  $2\Delta^-_{\mathcal{S}}(a + 1) \le \Delta^-_{\mathcal{S}}(a)$ (`prefixAddDiff_le_two_mul_succ`,
  `two_mul_prefixDropDiff_succ_le`), both $f$ on $[t, \ell']$ and $g$ on $[t, \ell]$ satisfy the
  implication $u(a) \le u(a + 1) \implies u(a + 1) \le u(a + 2)$ (`fPrefixWeight_mono_step`,
  `gPrefixWeight_mono_step`), so each attains its maximum at its interval endpoints
  (`seq_le_max_endpoints`).
- At the common left endpoint $a = t$, $f(t) = g(t)$ (`fPrefixWeight_at_t`) and
  $2 f(t) \le f(t + 1) + g(t + 1)$ (`two_mul_fPrefixWeight_at_t_le`), so at least one of $f$ or
  $g$ does not strictly decrease at $t$; discrete convexity pushes that step monotonically to the
  right endpoint $f(\ell')$ or $\max_{a \in [\ell' + 1, \ell]} g(a)$ (`prefix_max_bound_t3`).

## Source & Attribution

- **Title**: *Two results on set families: Sturdiness and intersection*
- **Authors**: Yongjiang Wu, Zhiyi Liu, Lihua Feng, Yongtao Li
- **Copyright**: Copyright © 2025–2026 Yongjiang Wu, Zhiyi Liu, Lihua Feng, and Yongtao Li
  (retained under the CC BY 4.0 license)
- **Source**: [arXiv:2508.19723v2](https://arxiv.org/abs/2508.19723) (archived snapshot without
  explicit `vN` revision tag in local the source archive); published in *Journal
  of Combinatorial Theory, Series A* 220 (2026) 106153, DOI
  [https://doi.org/10.1016/j.jcta.2025.106153](https://doi.org/10.1016/j.jcta.2025.106153)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The licensed material is provided as-is and as-available, without
  warranties or representations of any kind (see Section 5 of the CC BY 4.0 Legal Code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2508_19723.lean`,
  `Papers/arxiv_2508_19723/*.lean`, and `README.md`) is an AI-generated adaptation
  translating and formalizing the mathematical definitions, statements, and proofs of the source
  paper into Lean 4 (including an explicit discrete-convexity proof of Theorem `\label{t3}` in
  `SeparatedFamilies.lean` bypassing the intermediate proof-step gaps documented in `## Formalization Notes`).
  No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Contents

All sections of `Frankl_sProblem.tex` (`lines 1–859`, up to
`\end{document}`) are formalized under standard Lean axioms inside
`namespace Papers.arxiv_2508_19723`:

1. **Sturdiness of IU-families (`Sturdiness.lean`)**
   - Set-family invariants: `IsSUnion`, `avoid`, `linkAvoid`, `distinctPairs`, `sturdiness`, `IsIU`,
     `IsCrossSperner`, plus Section 1 characterizations on canonical `Finset.linkAt`,
     `Finset.maxDegreeAt`, and `Finset.diversity` (`mem_linkAt_singleton`,
     `maxDegreeAt_one_eq_sup_linkAt`, `diversity_eq_inf'_avoid`).
   - Section 2: $p$-biased correlation inequality `pBiasedMeasure_inter_le_mul`,
     cross-Sperner square-root product-measure inequality `sqrt_pBiasedMeasure_add_sqrt_le_one`, the IU-Theorem (`four_mul_card_le_two_pow_of_isIU`,
     `card_le_two_pow_zpow_of_isIU`), and Theorem `\label{t1}`
     (`sixteen_mul_sturdiness_le_two_pow_of_isIU` / `sturdiness_le_two_pow_zpow_of_isIU` /
     `sturdiness_le_two_pow_sub_four_of_isIU_fin`), confirming Conjecture `\label{cj1}` of Frankl
     and Wang.
2. **Shifting and necessary intersection points (`NecessaryIntersection.lean`)**
   - Section 3.1: cross $t$-intersection (`IsCrossTIntersecting`), coordinate shifting
     (`IsCrossTIntersecting.coordShift`, `IsCrossTIntersecting.coordShift_of_lt`),
     and left compression termination (`exists_leftCompressed_pair`).
   - Section 3.2: necessary intersection points (`necPoints`, `maxNecPoint`), Lemmas `\label{34}`
     (`le_card_initSeg_pred_of_maxNecPoint`, `maxNecPoint_coordShift_le`) and `\label{35}`
     (`exists_shifted_pair_necPoint_lt`), and Theorem `\label{n1}` (`weight_add_le_max_prefix`,
     slightly generalized by omitting the unused hypothesis $\ell \le k$).
3. **Separated families and reduction lemma (`ReductionLemma.lean`)**
   - Sections 1.2 & 3.1: `BlockPartition` (with concrete `Fin (k * n)` partition
     `finBlockPartition`), `separatedPowerset`, allowed intra-block shifting (`IsAllowedShifted`,
     `exists_allowed_shifted_pair`), and the Reduction Lemma (`\label{4}`,
     `minBlockIndicesFamily_isCrossTIntersecting`).
4. **Extremal separated families and fiber counting (`SeparatedFiberCounting.lean`)**
   - Sections 1.2 & 3.3: extremal separated families `sepFamZeroLeft`, `sepFamZeroRight`,
     `sepFamLeft`, `sepFamRight`, weights `sepWeightNat`, `sepWeight`, `familyWeightNat`, and
     exact fiber counting (`card_separatedPowerset_filter_minBlockIndices_eq`,
     `card_separated_le_familyWeight`, `card_sepFamZeroLeft`, `card_sepFamZeroRight`,
     `card_sepFamLeft`, `card_sepFamRight`).
5. **Theorem `\label{t3}` via discrete convexity (`SeparatedFamilies.lean`)**
   - Sections 1.2 & 3.3: prefix-weight functions `fPrefixWeight` and `gPrefixWeight`, discrete
     convexity along $[t, \ell']$ and $[t, \ell]$, and the sharp upper bound
     `card_add_le_max_separated` plus equal-uniformity specialization
     `card_add_le_separated_of_eq`.
6. **Theorem `\label{F23}`, Example `\label{ex1}`, Problem `\label{p1}`, and formalization notes witnesses (`SeparatedApplications.lean`)**
   - Section 3.3 intermediate proof-step counterexamples at $(n, k, \ell, \ell', t) = (2, 3, 3, 2, 1)$:
     `sepWeight_not_le_at_3_2_3_2`, `fPrefixWeight_gt_succ_at_3_2_3_2_1`, and
     `fPrefixWeight_lt_gPrefixWeight_at_3_2_3_2_1`.
   - Section 1.2: closed-form binomial sum identity `card_sepFamZeroLeft_add_sepFamZeroRight_one`,
     Theorem `\label{F23}` for $n > 3\ell$ (`card_add_le_separated_of_gt_three_mul`), Example
     `\label{ex1}` (`example_ex1_two_three_three_two`, `example_ex1_two_four_four_two`), and the
     negative resolution of Problem `\label{p1}` (`not_problem_p1_universal`).

## Module Map

| File | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2508_19723.lean](Papers/arxiv_2508_19723/) | Umbrella | Re-exports all 6 submodules |
| [Sturdiness.lean](Papers/arxiv_2508_19723/Sturdiness.lean) | Sections 1, 1.1, 2 | `pBiasedMeasure_inter_le_mul`, `sqrt_pBiasedMeasure_add_sqrt_le_one`, `sixteen_mul_sturdiness_le_two_pow_of_isIU` |
| [NecessaryIntersection.lean](Papers/arxiv_2508_19723/NecessaryIntersection.lean) | Sections 3.1, 3.2 | `IsCrossTIntersecting.coordShift`, `maxNecPoint`, `weight_add_le_max_prefix` |
| [ReductionLemma.lean](Papers/arxiv_2508_19723/ReductionLemma.lean) | Sections 1.2, 3.1 | `BlockPartition`, `finBlockPartition`, `separatedPowerset`, `minBlockIndicesFamily_isCrossTIntersecting` |
| [SeparatedFiberCounting.lean](Papers/arxiv_2508_19723/SeparatedFiberCounting.lean) | Sections 1.2, 3.3 | `sepFamZeroLeft`, `sepFamLeft`, `sepWeight`, `card_separatedPowerset_filter_minBlockIndices_eq` |
| [SeparatedFamilies.lean](Papers/arxiv_2508_19723/SeparatedFamilies.lean) | Sections 1.2, 3.3 | `fPrefixWeight`, `gPrefixWeight`, `card_add_le_max_separated` |
| [SeparatedApplications.lean](Papers/arxiv_2508_19723/SeparatedApplications.lean) | Sections 1.2, 3.3 | `card_add_le_separated_of_gt_three_mul`, `example_ex1_two_three_three_two`, `not_problem_p1_universal` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module 'Papers.arxiv_2508_19723'`
- `lake exe module-system 'Papers.arxiv_2508_19723'`
