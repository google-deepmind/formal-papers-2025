# De Bruijn Tori Without Zeros: A Field-Theoretic Perspective

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ming Hsuan Kang and Yu Hsuan Hsieh, *De Bruijn Tori Without Zeros: A Field-Theoretic Perspective* (`arXiv:2506.19605v1`), covering all definitions, constructions, examples, lemmas, theorems, and corollaries compiled in `DeBruijn_Torus.tex`.

## Formalization Notes

All references below are to the compiled text of `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`). Compiling counterexamples and repairs on canonical finite-field carriers are proved under standard Lean axioms in [ErrataCounterexamples.lean](Papers/arxiv_2506_19605/ErrataCounterexamples.lean), [TraceColumn.lean](Papers/arxiv_2506_19605/TraceColumn.lean), [LocalUpdate.lean](Papers/arxiv_2506_19605/LocalUpdate.lean), and [PlanarExtension.lean](Papers/arxiv_2506_19605/PlanarExtension.lean).

### 1. Occurrence and Multiplicity Criterion (Section 3.4, lines 344–363)

- **Source statement**: Theorem 3.4 (lines 355–363) states that $\mathsf{DB}_\beta^{[r]}$ appears as a column of the trace De Bruijn torus over $\mathbb{F}_{p^n} / \mathbb{F}_{p^m}$ if and only if $-\beta^r$ occurs as the second-leading coefficient of an irreducible factor $m_{\mathcal{O}}(x)$ of $x^t - 1 \in \mathbb{F}_{p^m}[x]$, and that the number of such columns equals the sum of $\deg m_{\mathcal{O}}(x)$ over those factors. Earlier, line 353 states that $-\beta^r$ is the trace $\mathrm{tr}_{\mathbb{F}_{p^n}/\mathbb{F}_{p^m}}(\gamma^j)$ of any $\gamma^j \in \mathcal{O}$.
- **Note**: For an element $\gamma^j$ whose Frobenius orbit $\mathcal{O}$ over $K = \mathbb{F}_{p^m}$ has degree $d = \deg m_{\mathcal{O}}(x)$ dividing $k = [E : K] = n / m$, the relative trace from $E = \mathbb{F}_{p^n}$ to $K$ satisfies
  $$\mathrm{tr}_{E/K}(\gamma^j) = \frac{k}{d} \mathrm{tr}_{K(\gamma^j)/K}(\gamma^j) = -\frac{k}{d} \cdot c_{d-1},$$
  where $c_{d-1}$ is the coefficient of $x^{d-1}$ in $m_{\mathcal{O}}(x)$. The literal formula omits the multiplicity factor $k / d = [E : K] / \deg m_{\mathcal{O}}(x)$ (which vanishes modulo $p$ whenever $p \mid k / d$) and carries a sign typo relative to the preceding paragraph (line 353 vs. line 356: the trace of a root of a monic irreducible factor $x^d + c_{d-1} x^{d-1} + \cdots$ is $-c_{d-1}$, not $+c_{d-1}$, when $d$ is replaced by its trace sum; specifically for $f(x) = x - 1$, $c_0 = -1$ and the $K(\gamma^j)/K$-trace is $+1$, whereas $-c_0$ is $+1$ and the paper tests whether the second-leading coefficient $c_{d-1}$ equals $-\beta^r$, matching $-c_{d-1} = \beta^r$ only when $k / d \equiv 1 \pmod p$).
- **Counterexample (`example21_erratum_thm34_counterexample`)**: Take $F = \mathbb{F}_2$, $K = \mathbb{F}_4$ (`Example21F4`), $E = \mathbb{F}_{16}$ (`Example21F16`), $s = 3$, $t = 5$, primitive element $\alpha$ with $\alpha^2 + \alpha + \beta = 0$, $\beta = \alpha^5$, and $\gamma = \alpha^3$. All standing assumptions hold ($s t = 15$, $\gcd(3, 5) = 1$, $\mathrm{ord}(\gamma) = 5$). The linear factor $f(x) = x - 1 \in \mathbb{F}_4[x]$ is monic, irreducible, divides $x^5 - 1$, and has second-leading coefficient $-1 = -\beta^0$, yet $\mathrm{tr}_{\mathbb{F}_{16}/\mathbb{F}_4}(\gamma^0) = \mathrm{tr}(1) = 2 = 0 \ne \beta^0$, and no column of the $3 \times 5$ trace De Bruijn torus equals $\mathsf{DB}_\beta^{[0]}$ (confirmed also in Section 5, where column $0$ is identically zero and the nonzero columns are $\mathsf{DB}_\beta^{[1]}$ and $\mathsf{DB}_\beta^{[2]}$).
- **Repair (`trace_pow_eq_neg_finrank_div_natDegree_mul_minpoly_coeff`, `occurs_shiftedDBSeq_iff`, `card_traceTorusColumn_eq_shiftedDBSeq`)**: Replace the condition $f.\mathrm{coeff}(d - 1) = -\beta^r$ by
  $$-\bigl((\mathrm{finrank}_K E / \deg f : \mathbb{N}) : K\bigr) \cdot f.\mathrm{coeff}(\deg f - 1) = \beta^r.$$

### 2. Element Order in Degree-2 Extensions (Section 3.5, lines 367 and 379)

- **Source statement**: For $n = 2m$ ($E = \mathbb{F}_{2^n}$ over $K = \mathbb{F}_{2^m}$), lines 367 and 379 write that $\gamma \in \mathbb{F}_{2^n}^\times$ has order $2^n + 1$ (while line 377 uses $\gamma^{2^m} = \gamma^{-1}$ and line 387 sums over $2^m + 1$ powers of $\gamma$).
- **Discrepancy and counterexample (`not_exists_orderOf_two_pow_add_one`, `example21_erratum_sec35_counterexample`)**: No element of $\mathbb{F}_{2^{2m}}$ can have multiplicative order $2^{2m} + 1$, because every nonzero element has order dividing $|\mathbb{F}_{2^{2m}}^\times| = 2^{2m} - 1 < 2^{2m} + 1$. Over `Example21F16` ($m = 2$, $n = 4$), there is no element of order $17$; the intended order is $2^m + 1$ ($= 5$ in $\mathbb{F}_{16}$).
- **Formalization**: Section 3.5 (`TraceColumn.lean`, declarations `algebraMap_trace_gamma_pow`, `occurs_shiftedDBSeq_iff_irreducible_quadratic`, `card_traceTorusColumn_eq_shiftedDBSeq_of_irreducible_quadratic`) uses `orderOf γ = Nat.card K + 1` ($= 2^m + 1$).

### 3. Horizontal vs. Vertical Generator Labels for Rectangular Updates (Section 4.3, lines 443–444)

- **Source statement**: In an $s \times t$ torus $A_{i,j} = \beta^i \gamma^j$ (row index $i \in \mathbb{Z}_s$, column index $j \in \mathbb{Z}_t$) with an $m \times (n/m)$ Kronecker pattern, lines 443–444 state that a left/right shift multiplies by $\beta^{\pm 1}$ (updating $m$ values in the new column) and an up/down shift multiplies by $\gamma^{\pm 1}$ (updating $n/m$ values in the new row).
- **Discrepancy and counterexample (`erratum_sec43_axis_asymmetry`, `erratum_sec43_concrete_three_eightyfive`)**: Under the paper's row/column indexing $A_{i,j} = \beta^i \gamma^j$ (confirmed in Section 5, lines 458–470 and 628–663), shifting horizontally along columns $(i, j \pm 1)$ multiplies by $\gamma^{\pm 1}$ and refreshes $m$ boundary entries, while shifting vertically along rows $(i \pm 1, j)$ multiplies by $\beta^{\pm 1}$ and refreshes $n/m$ boundary entries. Whenever $m \ne n/m$ (e.g., $\mathbb{F}_{2^8}$ with $s = 3$, $t = 85$, $m = 2$, $k = 4$), the two generator actions and boundary sizes ($2 \ne 4$) are swapped in the prose labels.
- **Formalization**: Formalized in [LocalUpdate.lean](Papers/arxiv_2506_19605/LocalUpdate.lean) with exact generator assignments (`valuePattern_torusShift_{right,left,down,up}` and `valuePattern_kroneckerPattern_*_update`).

### 4. Planar Extension Array Dimensions (Section 6.1, line 712)

- **Source statement**: Line 712 states that a toroidal sampling pattern $S$ normalized so that $\min i = \min j = 0$, $I = \max i$, and $J = \max j$ is handled without wrapping by extending the $s \times t$ torus to an $(s + I - 1) \times (t + J - 1)$ planar array $B'_{i,j} = B_{i \bmod s,\, j \bmod t}$.
- **Discrepancy and counterexample (`not_planar_sub_one_bijective`, `example_planar_sub_one_three_five`, `erratum_sec61_example21_three_five`)**: An $(s + I - 1) \times (t + J - 1)$ grid holds at most $(s - 1)(t - 1) < s t$ non-wrapping translates of $S$, which cannot realize all $s t = p^n - 1$ nonzero patterns. Indeed, the paper's own worked planar tables on lines 717–743 for the $3 \times 5$ binary torus ($s = 3$, $t = 5$) have dimensions $4 \times 6 = (3 + 1) \times (5 + 1)$ for $I = J = 1$ and $4 \times 7 = (3 + 1) \times (5 + 2)$ for $I = 1, J = 2$ (whereas $(3 + 1 - 1) \times (5 + 1 - 1) = 3 \times 5$ has at most $8 < 15$ non-wrapping $2 \times 2$ windows).
- **Repair (`planarExtendTorus`, `isSamplingPattern_planarWindow`, `exists_shifted_planarWindow_unique`)**: Extend to size $(s + I) \times (t + J)$, which recovers every nonzero pattern at a unique non-wrapping anchor $(a, b) \in \{0, \dots, s - 1\} \times \{0, \dots, t - 1\}$.

### 5. Minor Prose Typo Without Mathematical Impact (Section 5, line 632)

- Line 632 writes "compute the next row via a right shift" when evaluating the next column entries $B_{i, j+2}$ and $B_{i+1, j+2}$; the formulas and TikZ figure (lines 634–663) are consistent and formalized faithfully in `section5B_right_update` in [SixteenFieldExample.lean](Papers/arxiv_2506_19605/SixteenFieldExample.lean).

## Source & Attribution

- **Title**: *De Bruijn Tori Without Zeros: A Field-Theoretic Perspective*
- **Author(s)**: Ming Hsuan Kang, Yu Hsuan Hsieh
- **Copyright**: Copyright © 2025 Ming Hsuan Kang, Yu Hsuan Hsieh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19605 (`arXiv:2506.19605v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Complete formalization of Sections 2–6 of `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`). Four minor statement/index discrepancies in the source preprint are documented with genuine-carrier counterexamples and exact repairs in `## Formalization Notes`.

## Module Map

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| [DeBruijnStrip.lean](Papers/arxiv_2506_19605/DeBruijnStrip.lean) | Sec. 2.1, 2.2, 3.1, 3.4 | `IsPrimitiveElement`, `deBruijnSeq`, `traceDeBruijnSeq`, `deBruijnWindowEquiv`, `deBruijnSeq_add_finrank`, `existsUnique_shift_eq_traceDeBruijnSeq`, `deBruijnStripWindowEquiv`, `torusShift`, `deBruijnTorusElemEquiv`, `deBruijnTorus`, `traceDeBruijnTorus`, `existsUnique_torusShift_eq_traceDeBruijnTorus` |
| [Example21.lean](Papers/arxiv_2506_19605/Example21.lean) | Sec. 2.2 (Example 2.1) | `Example21F4`, `Example21F16`, `isPrimitiveElement_example21Alpha`, `traceDeBruijnSeq_example21Alpha_eq`, `example21FullStrip`, `bijective_example21FullStrip_submatrix` |
| [SamplingPattern.lean](Papers/arxiv_2506_19605/SamplingPattern.lean) | Sec. 3.2, 3.3 | `IsSamplingPattern`, `IsBasisPattern`, `isSamplingPattern_iff_isBasisPattern` (Thm. 3.1), `kroneckerBasis`, `isSamplingPattern_kroneckerPattern`, `exists_mul_disjoint_of_finrank_add_le` (Lem. 3.1), `exists_torusShift_union_isLinearlyIndependentPattern` (Thm. 3.2), `exists_repetitions_isSamplingPattern` (Cor. 3.1) |
| [TraceColumn.lean](Papers/arxiv_2506_19605/TraceColumn.lean) | Sec. 3.4, 3.5 | `traceTorusColumn`, `traceTorusColumn_dichotomy` (Thm. 3.3), `traceTorusColumn_eq_of_frobenius_conj`, `X_pow_sub_one_eq_prod_normalizedFactors`, `occurs_shiftedDBSeq_iff` & `card_traceTorusColumn_eq_shiftedDBSeq` (repaired Thm. 3.4), `card_nonzero_trace_gamma_pow`, `occurs_shiftedDBSeq_iff_irreducible_quadratic` & `card_traceTorusColumn_eq_shiftedDBSeq_of_irreducible_quadratic` (Thm. 3.5) |
| [LocalUpdate.lean](Papers/arxiv_2506_19605/LocalUpdate.lean) | Sec. 4.1, 4.2, 4.3 | `localUpdateMatrix`, `patternUpdateMatrix`, `valuePattern_torusShift_eq_mulVec`, `localUpdateMatrix_powerBasis_eq_companion`, `transpose_companion_mulVec_deBruijnWindow`, cardinal `kroneckerPattern` overlap/boundary counts and update rules |
| [PlanarExtension.lean](Papers/arxiv_2506_19605/PlanarExtension.lean) | Sec. 6.1 | `planarExtendTorus`, `planarWindow`, `isSamplingPattern_planarWindow`, `exists_shifted_planarWindow_unique`, `not_planar_sub_one_bijective`, `example_planar_sub_one_three_five` |
| [HigherDimTorus.lean](Papers/arxiv_2506_19605/HigherDimTorus.lean) | Sec. 6.2 | `nTorusHat`, `deBruijnNTorusElemEquiv`, `deBruijnNTorus`, `isNTorusSamplingPattern_iff_isNTorusBasisPattern`, `nTorus_three_dim_witness` |
| [SixteenFieldExample.lean](Papers/arxiv_2506_19605/SixteenFieldExample.lean) | Sec. 5, Sec. 6.1 | `Section5F16`, `section5F16EquivExample21F16`, `section5A_eq`, `section5B_eq`, `section5B_columns_eq`, all 7 `tikzPattern*` patterns, `section5MRight`, `section5B_right_update`, `section5MRight_eq_submatrix_patternUpdateMatrix`, `section61KroneckerArray_eq`, `section61LShapeArray_eq` |
| [ErrataCounterexamples.lean](Papers/arxiv_2506_19605/ErrataCounterexamples.lean) | Sec. 3.4, 3.5, 4.3, 6.1 | `example21_erratum_thm34_counterexample`, `not_exists_orderOf_two_pow_add_one`, `example21_erratum_sec35_counterexample`, `erratum_sec43_axis_asymmetry`, `erratum_sec43_concrete_three_eightyfive`, `erratum_sec61_example21_three_five` |

Umbrella entrypoint: [Papers/arxiv_2506_19605.lean](Papers/arxiv_2506_19605/).
