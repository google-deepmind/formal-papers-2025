# Formalization of arXiv:2504.18489 — *Tight Lower Bound for Multicolor Discrepancy*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Pasin Manurangsi and Raghu Meka, *Tight Lower Bound for Multicolor Discrepancy* ([arXiv:2504.18489](https://arxiv.org/abs/2504.18489))
- **Source**: `main.tex` and `content.tex`
- **Root umbrella**: `Papers/arxiv_2504_18489.lean` (`Papers.arxiv_2504_18489`)
- **`PaperLib` prerequisites authored/extended**:
  - `PaperLib.Combinatorics.Discrepancy.Hadamard` (`PaperLib/Combinatorics/Discrepancy`)
  - `PaperLib.Combinatorics.Discrepancy.WeightedColoring` (`PaperLib/Combinatorics/Discrepancy`)
  - `PaperLib.Combinatorics.Discrepancy.LinearDiscrepancy` (`PaperLib/Combinatorics/Discrepancy`)
  - `PaperLib.Combinatorics.Discrepancy` (umbrella updated to export the new modules)
- **Reused `PaperLib` foundations**:
  - `PaperLib.Combinatorics.Discrepancy.{Basic,BeckSpencer,PartialColoring,SetSystem}`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

None.

All formalizable theorems, propositions, observations, lemmas, and corollaries in
`content.tex` (*Tight Lower Bound for Multicolor Discrepancy*,
Pasin Manurangsi and Raghu Meka) are formalized faithfully (or in strictly stronger generality)
without requiring any mathematical repair hypotheses.

*(Note: three minor typographical slips in surrounding display/proof prose—writing
$u(g) = 1 - u(g)$ instead of $u(g) = 1 - u'(g)$ on line 178, $A = (A_1, \dots, A_g)$ instead of
$A = (A_1, \dots, A_k)$ on line 181, and $n_1 \le \dots \le n_{k'}$ instead of
$n_1 \ge \dots \ge n_{k'}$ inside the induction hypothesis `\label{eq:prop-induction}` on line 288
whereas `\label{thm:odisc-ub}` on line 274 explicitly states $n_1 \ge \dots \ge n_k$—are recorded in
`Allocation.lean` and `MulticolorDiscrepancy.lean` and do not affect any theorem statement.)*

## Source & Attribution

- **Title**: *Tight Lower Bound for Multicolor Discrepancy*
- **Author(s)**: Pasin Manurangsi, Raghu Meka
- **Copyright**: Copyright © 2026 Pasin Manurangsi, Raghu Meka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.18489 (`arXiv:2504.18489v4`); DOI: https://doi.org/10.46298/theoretics.26.18; TheoretiCS, Volume 5 (2026), Article 18, 1-13
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Sylvester $\{0, 1\}$-Hadamard Energy & Lovász–Spencer–Vesztergombi Upper Bounds (`PaperLib.Combinatorics.Discrepancy.{Hadamard,WeightedColoring,LinearDiscrepancy}`)**:
   - Constructs Sylvester $\{0, 1\}$-valued Hadamard matrices `Matrix.sylvesterZeroOne` of order $2^j$ and proves Chazelle–Charikar–Newman–Nikolov's quadratic energy inequality `Matrix.exists_zeroOne_matrix_mulVec_sq_ge`: $\|W z\|_2^2 \ge \frac{n}{4} \sum_{i \neq 0} z_i^2$.
   - Develops real-weighted discrepancy buckets, sub-Gaussian Rademacher MGF bounds, weighted Matoušek–Spencer entropy partial coloring, Spencer $160\sqrt{n}$ matrix subset coloring, rank–nullity floating-coordinate reduction, and dyadic bit-peeling to prove the unconditional $O(\sqrt{n})$ Lovász–Spencer–Vesztergombi linear and $p$-weighted matrix discrepancy upper bound `Discrepancy.exists_ge_one_maxWeightedDiscrepancy_le` (`\label{thm:wdisc-ub}`: $\mathrm{exwdisc}_p(n) \le 161\sqrt{n}$ for all $p \in [0, 1]$, $n \in \mathbb{N}$).
2. **Tight $\Omega(\sqrt{n})$ Lower Bounds for $p$-Weighted & $k$-Color Discrepancy (`MulticolorDiscrepancy.lean`)**:
   - Defines `Discrepancy.multicolorDiscrepancy` (`\disc`), `Discrepancy.maxMulticolorDiscrepancy` (`\exdisc`), `Discrepancy.asymDiscrepancy` (`\odisc`), and `Discrepancy.maxAsymDiscrepancy` (`\exodisc`).
   - Proves the comparison observation `Discrepancy.maxWeightedDiscrepancy_le_maxMulticolorDiscrepancy` and exact $k = 2$ coincidence `multicolorDiscrepancy_two`.
   - Replicates Sylvester matrices `t = ⌊1/(2p)⌋₊` times horizontally (reducing $p > 1/2$ via $1 - p$ complement symmetry and arbitrary $n \ge 1$ via $2^{\lfloor \log_2 n \rfloor} \le n < 2 \cdot 2^{\lfloor \log_2 n \rfloor}$) to prove the explicit $\{0, 1\}$-hypergraph lower bounds `sqrt_sub_one_div_sixteen_le_maxWeightedDiscrepancy` (`\label{thm:main-weighted}`: $\sqrt{n - 1}/16 \le \mathrm{exwdisc}_p(n)$) and `sqrt_sub_one_div_sixteen_le_maxMulticolorDiscrepancy` (`\label{cor:main-multicolor}`: $\sqrt{n - 1}/16 \le \mathrm{exdisc}(n, k)$ for $k \ge 2$).
   - Proves the $O(\sqrt{n_1})$ recursive asymmetric discrepancy upper bound `exists_pos_maxAsymDiscrepancy_le` with explicit factor $16100(1 - 1/\sqrt{k})\sqrt{n_1}$.
3. **Group Fair Division Model & Complementary Proportionality Lemma (`Allocation.lean`)**:
   - Formalizes `bundleUtility`, `IsBundlePartition`, `IsEFAllocation`, `IsPROPAllocation` (with $B \subseteq G \setminus A_i$), `IsConsensusDivAllocation`, finite-type equivalence (`isEFBound_iff_forall_fintype`, `isPROPBound_iff_forall_fintype`, `isCDBound_iff_forall_fintype`), worst-case thresholds `cEF`, `cPROP`, `cCD`, EF-to-PROP implication (`cPROP_le_cEF`), and the complementary-agent discrepancy bound `abs_sub_bundleUtility_div_le_of_isPROPAllocation_complement`.
4. **Existence Upper Bounds, Strengthened Reductions & Fair Division Lower Bounds (`LowerBounds.lean`)**:
   - Proves Manurangsi–Suksompong (2022) threshold nonemptiness and $O(\sqrt{n})$ existence upper bounds (`cCD_le_const_mul_sqrt`, `cEF_le_const_mul_sqrt_sum`, `cPROP_le_const_mul_sqrt_sum`), together with the known reductions `known_fair_division_reductions`.
   - Proves the strengthened weighted-discrepancy reductions `cPROP_ge_div_mul_maxWeightedDiscrepancy` / `cPROP_ge_sup'_div_mul_maxWeightedDiscrepancy` and `maxWeightedDiscrepancy_div_two_le_cEF`.
   - Derives explicit and asymptotic fair division lower bounds `exists_pos_le_cCD` (`\label{cor:cd}`: $\frac{1}{32}\sqrt{n} \le c^{\mathrm{CD}}_k(n)$), `exists_pos_le_cEF` (`\label{cor:ef}`: $\frac{1}{128}\sqrt{n_1} \le c^{\mathrm{EF}}$), and `exists_pos_le_cPROP` (`\label{cor:prop}`: $\frac{1}{64}\max_{i^*} \frac{i^*+1}{k}\sqrt{n_{i^*}} \le c^{\mathrm{PROP}}$), verified by joint intended-domain witnesses (`witness_cCD_lower_bound`, `witness_fair_division_lower_bounds`).
5. **Improved $O(\sqrt{n_1})$ Upper Bound on Proportionality (`PropUpperBound.lean`)**:
   - Proves the small-good asymmetric-discrepancy reduction `cPROP_le_two_mul_ceil_maxAsymDiscrepancy` (`\label{thm:odisc-to-prop}`: $c^{\mathrm{PROP}} \le 2\lceil\mathrm{exodisc}\rceil$) via zero-padded top-$2H$/$kH$ item splits, deriving `cPROP_le_const_mul_sqrt` ($c^{\mathrm{PROP}} \le 32202\sqrt{n_1}$), `exists_pos_cPROP_le_mul_sqrt`, and the equal-group tight specialization `cPROP_const_le_const_mul_sqrt_div` ($O(\sqrt{n/k})$).

## Source-to-Lean Correspondence

| Paper Item (`content.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Def. `\label{def:k-disc}`, `\exdisc` (lines 8–18) | `MulticolorDiscrepancy.lean` | `Discrepancy.multicolorDiscrepancy`, `Discrepancy.maxMulticolorDiscrepancy` |
| Sec. 2, Thm. `\label{thm:wdisc-ub}` (lines 48–51) | `PaperLib/Combinatorics/Discrepancy/LinearDiscrepancy.lean` | `Discrepancy.weightedMatrixDiscrepancy`, `Discrepancy.maxWeightedDiscrepancy`, `Discrepancy.maxWeightedDiscrepancy_le_lsvConst_mul_sqrt`, `Discrepancy.exists_ge_one_maxWeightedDiscrepancy_le` |
| Sec. 2, Obs. `\label{obs:color-v-weighted}` (lines 53–56) | `MulticolorDiscrepancy.lean` | `Discrepancy.weightedMatrixDiscrepancy_le_multicolorDiscrepancy`, `Discrepancy.maxWeightedDiscrepancy_le_maxMulticolorDiscrepancy` |
| Sec. 3, Lemma `\label{lem:hadamard-discrepancy}` (lines 64–66) | `PaperLib/Combinatorics/Discrepancy/Hadamard.lean` | `Matrix.sylvesterZeroOne`, `Matrix.mul_sum_sq_erase_zero_le_sum_sq_sylvesterZeroOne_mulVec`, `Matrix.exists_zeroOne_matrix_mulVec_sq_ge` |
| Sec. 3, Thm. `\label{thm:main-weighted}`, Cor. `\label{cor:main-multicolor}` (lines 70–93) | `MulticolorDiscrepancy.lean` | `Discrepancy.exists_zeroOne_matrix_sqrt_sub_one_div_sixteen_le_weightedMatrixDiscrepancy`, `Discrepancy.sqrt_sub_one_div_sixteen_le_maxWeightedDiscrepancy`, `Discrepancy.exists_zeroOne_matrix_sqrt_sub_one_div_sixteen_le_multicolorDiscrepancy`, `Discrepancy.sqrt_sub_one_div_sixteen_le_maxMulticolorDiscrepancy` |
| Sec. 4, Group Fair Division Definitions ($\mathrm{EF}c$, $\mathrm{PROP}c$, $\mathrm{CD}_k c$, $\cef$, $\cprop$, $\ccdiv$, lines 99–109, 237) | `Allocation.lean` | `FairDivision.bundleUtility`, `FairDivision.IsBundlePartition`, `FairDivision.IsEFAllocation`, `FairDivision.IsPROPAllocation`, `FairDivision.IsConsensusDivAllocation`, `FairDivision.IsEFAllocation.isPROPAllocation`, `FairDivision.cEF`, `FairDivision.cPROP`, `FairDivision.cCD`, `FairDivision.cPROP_le_cEF` |
| Sec. 4, Cor. `\label{cor:cd}`, `\label{cor:prop}` (lines 113–124, 156, 174) | `LowerBounds.lean` | `FairDivision.sqrt_sub_one_div_sixteen_le_cCD`, `FairDivision.inv_thirtytwo_mul_sqrt_le_cCD`, `FairDivision.exists_pos_le_cCD`, `FairDivision.one_div_128_mul_sqrt_le_cEF`, `FairDivision.exists_pos_le_cEF`, `FairDivision.one_div_64_mul_div_mul_sqrt_le_cPROP`, `FairDivision.one_div_64_mul_sup'_div_mul_sqrt_le_cPROP`, `FairDivision.exists_pos_le_cPROP` |
| Sec. 4.1, MS22 Upper Bounds & Thm. `\label{thm:known-red}` (lines 146–154) | `LowerBounds.lean` | `FairDivision.nonempty_isCDBound_set`, `FairDivision.cCD_le_const_mul_sqrt`, `FairDivision.exists_pos_cEF_le_sqrt_sum`, `FairDivision.exists_pos_cPROP_le_sqrt_sum`, `FairDivision.maxMulticolorDiscrepancy_le_cCD`, `FairDivision.maxWeightedDiscrepancy_div_le_cPROP`, `FairDivision.maxWeightedDiscrepancy_div_le_cEF`, `FairDivision.known_fair_division_reductions` |
| Sec. 4.2, Thms. `\label{thm:prop-reduction}`, `\label{thm:ef-reduction}` (lines 164–172, 210–243) | `LowerBounds.lean` | `FairDivision.cPROP_ge_div_mul_maxWeightedDiscrepancy`, `FairDivision.cPROP_ge_sup'_div_mul_maxWeightedDiscrepancy`, `FairDivision.maxWeightedDiscrepancy_div_two_le_cEF` |
| Sec. 4.2, Lemma `\label{lem:prop-to-disc}` (lines 178–202) | `Allocation.lean` | `FairDivision.bundleUtility_univ_div_sub_eq_sum`, `FairDivision.abs_bundleUtility_sub_univ_div_eq_abs_sum`, `FairDivision.abs_sub_bundleUtility_div_le_of_isPROPAllocation_complement` |
| Sec. 5, Def. `\label{def:k-odisc}` & Sec. 5.1, Thm. `\label{thm:odisc-ub}`, `\label{eq:prop-induction}` (lines 256–263, 273–349) | `MulticolorDiscrepancy.lean` | `Discrepancy.asymDiscrepancy`, `Discrepancy.maxAsymDiscrepancy`, `Discrepancy.asymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt`, `Discrepancy.maxAsymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt`, `Discrepancy.maxAsymDiscrepancy_le_const_mul_sqrt`, `Discrepancy.exists_pos_maxAsymDiscrepancy_le` |
| Sec. 5 & 5.2, Cor. `\label{cor:prop-ub-main}` & Thm. `\label{thm:odisc-to-prop}` (lines 249–252, 267–269, 352–397) | `PropUpperBound.lean` | `FairDivision.isPROPBound_two_mul_ceil_maxAsymDiscrepancy`, `FairDivision.cPROP_le_two_mul_ceil_maxAsymDiscrepancy`, `FairDivision.cPROP_le_const_mul_sqrt`, `FairDivision.exists_pos_cPROP_le_mul_sqrt`, `FairDivision.cPROP_const_le_const_mul_sqrt_div` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Combinatorics/Discrepancy/Hadamard.lean` | 520 |
| `PaperLib/Combinatorics/Discrepancy/WeightedColoring.lean` | 1,187 |
| `PaperLib/Combinatorics/Discrepancy/LinearDiscrepancy.lean` | 997 |
| `PaperLib/Combinatorics/Discrepancy.lean` | 213 |
| `Papers/arxiv_2504_18489/MulticolorDiscrepancy.lean` | 1,006 |
| `Papers/arxiv_2504_18489/Allocation.lean` | 998 |
| `Papers/arxiv_2504_18489/LowerBounds.lean` | 1,105 |
| `Papers/arxiv_2504_18489/PropUpperBound.lean` | 574 |
| `Papers/arxiv_2504_18489.lean` | 113 |
| **Total (`Papers/arxiv-2504.18489*`)** | **3,796** |
| **Total including new/extended Layer 3 `PaperLib` modules** | **6,713** |
