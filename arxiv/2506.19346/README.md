# Two classes of NMDS codes from Roth-Lempel codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhonghao Liang and Qunying Liao, *"Two classes of NMDS codes from Roth-Lempel codes"*, `arXiv:2506.19346v1` (`Two.tex`).

All definitions, preliminary coding-theoretic and subset-sum lemmas, main NMDS and boundary MDS theorems, exact minimum-weight multiplicities, worked examples, and the Section 5 classification summary table are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four statement discrepancies in `arXiv:2506.19346v1` (three boundary discrepancies in Lemmas 2.4 and 2.5 and Corollary 3.1, plus misplaced MDS checkmarks on Theorem 4.1 rows in Section 5 Table 1) are documented with compiling finite-field counterexamples and sharp repaired characterizations in `## Formalization Notes`.

## Formalization Notes

The notes below record four statement discrepancies identified during the formalization of Zhonghao Liang and Qunying Liao, *"Two classes of NMDS codes from Roth-Lempel codes"* (`arXiv:2506.19346v1`, compiled source `Two.tex`), together with compiling finite-field counterexamples and sharp repaired characterizations.

---

### 1. Boundary `k = q - 2` over $\mathbb{F}_q^*$ in Lemma 2.4 (`Two.tex:229–231`)

- **Compiled source statement (`Two.tex:229–231`)**:
  > If $k \geq 2$ and $D=\mathbb{F}_{q}^{*}$ or $\mathbb{F}_{q}$, then $\# N\left(k, b,D\right)=0$ if and only if $2 | q$ and $(k, b) \in\{(2,0),(q-2,0)\}$.

- **Note**:
  When $D = \mathbb{F}_q^*$ (of cardinality $q - 1$), $k = q - 2$ is within the valid subset-size range $2 \le k \le q - 2$ whenever $q \ge 4$. Because $\sum_{x \in \mathbb{F}_q^*} x = 0$ for every finite field $\mathbb{F}_q$ with $q \ge 3$, every $(q - 2)$-element subset $\mathbb{F}_q^* \setminus \{y\}$ has sum $-y \neq 0$, so $\#N(q - 2, 0, \mathbb{F}_q^*) = 0$ for **all** $q \ge 4$, including odd $q \ge 5$ where $2 \nmid q$.

- **Counterexample (`Papers/arxiv_2506_19346/SubsetSumVanishing.lean`)**:
  `Papers.arxiv_2506_19346.errata_lemma2_4_counterexample` proves over $\mathbb{F}_5 = \mathrm{ZMod}\ 5$ ($q = 5$, odd) with $k = 3 = q - 2$ and $b = 0$:
  ```lean
  subsetSumCount (Finset.univ.filter (· ≠ (0 : ZMod 5))) 3 (0 : ZMod 5) = 0 ∧
    ¬ Even (Fintype.card (ZMod 5))
  ```

- **Formalization**:
  - Over $D = \mathbb{F}_q$ (`2 ≤ k ≤ q - 2`), `Papers.arxiv_2506_19346.subsetSumCount_field_eq_zero_iff` proves `#N(k, b, 𝔽_q) = 0 ↔ Even q ∧ ((k = 2 ∧ b = 0) ∨ (k = q - 2 ∧ b = 0))` (note that outside the `k ≤ q - 2` range, at `k = q` with `q ≥ 3`, `#N(q, b, 𝔽_q) = 0` whenever `b ≠ 0` since `∑_{x ∈ 𝔽_q} x = 0`).
  - Over $D = \mathbb{F}_q^*$ (`2 ≤ k ≤ q - 3`), `Papers.arxiv_2506_19346.subsetSumCount_units_eq_zero_iff` proves `#N(k, b, 𝔽_q^*) = 0 ↔ Even q ∧ ((k = 2 ∧ b = 0) ∨ (k = q - 3 ∧ b = 0))`, while `Papers.arxiv_2506_19346.subsetSumCount_units_ne_zero_of_ne_zero` establishes `#N(k, b, 𝔽_q^*) ≠ 0` for all `1 ≤ k ≤ q - 2` and `b ≠ 0`.

---

### 2. Boundary `k = 2` in Even Characteristic in Lemma 2.5 (`Two.tex:234–236`)

- **Compiled source statement (`Two.tex:234–236`)**:
  > $\# N(k-1, 0, \mathbb{F}_q^*) = 0$ if and only if $k \in \{3, q-2, q-1\}$ and $p=2$, or $k \in \{2, q-1\}$ and $p \neq 2$.

- **Note**:
  When $k = 2$, the subset size is $k - 1 = 1$, and $\#N(1, 0, \mathbb{F}_q^*) = 0$ unconditionally because $0 \notin \mathbb{F}_q^*$. In characteristic $p = 2$ with $q \ge 8$, $k = 2$ does not belong to $\{3, q - 2, q - 1\}$, so the forward implication omits $k = 2$ when $p = 2$. (In Section 3 of the paper, Lemma 2.5 is applied only for $k \ge 3$.)

- **Counterexample (`Papers/arxiv_2506_19346/SubsetSumVanishing.lean`)**:
  `Papers.arxiv_2506_19346.errata_lemma2_5_counterexample` proves over $\mathbb{F}_8 = \mathrm{GaloisField}\ 2\ 3$ ($q = 8$, $p = 2$) at $k = 2$:
  ```lean
  let F := GaloisField 2 3
  let _ : Fintype F := Fintype.ofFinite (GaloisField 2 3)
  let _ : DecidableEq F := Classical.decEq (GaloisField 2 3)
  subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (2 - 1) (0 : F) = 0 ∧
    ringChar F = 2 ∧
    ¬ (2 = 3 ∨ 2 = Fintype.card F - 2 ∨ 2 = Fintype.card F - 1)
  ```

- **Formalization**:
  - For $2 \le k \le q - 1$, `Papers.arxiv_2506_19346.subsetSumCount_units_zero_eq_zero_iff` proves `#N(k - 1, 0, 𝔽_q^*) = 0 ↔ (p = 2 ∧ k ∈ {2, 3, q - 2, q - 1}) ∨ (p ≠ 2 ∧ k ∈ {2, q - 1})`.
  - Under the Section 3 hypothesis $3 \le k \le q - 1$, `Papers.arxiv_2506_19346.subsetSumCount_units_zero_eq_zero_iff_of_three_le` recovers the exact condition `(p = 2 ∧ k ∈ {3, q - 2, q - 1}) ∨ (p ≠ 2 ∧ k = q - 1)`.

---

### 3. Matrix Structure Condition in Corollary 3.1 (`Two.tex:659–661`)

- **Compiled source statement (`Two.tex:659–661`)**:
  > If $k\in\left\{3,q-2,q-1\right\}$ and $p=2$, or $q-1$ and $p\neq 2$, then $\mathrm{RL}_{k}\left(\mathbb{F}_{q}^{*},\boldsymbol{M}_{2\times 2}\right)$ is MDS.

- **Note**:
  Throughout Section 3, $\boldsymbol{M}_{2\times 2} = (a_{ij}) \in \mathrm{GL}_2(\mathbb{F}_q)$ is an arbitrary invertible $2 \times 2$ matrix. In the boundary regime $k \in \{3, q - 2, q - 1\}$ ($p = 2$) or $k = q - 1$ ($p \neq 2$), we have $\#N(k - 1, 0, \mathbb{F}_q^*) = 0$, whereas $\#N(k - 1, b, \mathbb{F}_q^*) > 0$ for every $b \in \mathbb{F}_q^*$. By the exact dual weight-$k$ formula (`Lemma 3.3`–`3.4`, `\label{existcodewords}`–`\label{C1dualweight}`),
  $$A_k^\perp = (q - 1)\sum_{\substack{s \in \{1, 2\} \\ a_{1s} \neq 0}} \#N\!\left(k - 1, \frac{a_{2s}}{a_{1s}}, \mathbb{F}_q^*\right).$$
  Thus $A_k^\perp = 0$ (making $\mathrm{RL}_k(\mathbb{F}_q^*, \boldsymbol{M}_{2\times 2})$ MDS) **if and only if** $a_{11} a_{21} = 0$ and $a_{12} a_{22} = 0$, i.e., $\boldsymbol{M}_{2\times 2}$ is diagonal or anti-diagonal (such as $\boldsymbol{M}_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$). Whenever either column has both entries nonzero, $a_{2s}/a_{1s} \neq 0$ implies $A_k^\perp > 0$, so $\mathrm{RL}_k(\mathbb{F}_q^*, \boldsymbol{M}_{2\times 2})$ is NMDS rather than MDS.

- **Counterexample (`Papers/arxiv_2506_19346/UnitsRL.lean`)**:
  `Papers.arxiv_2506_19346.errata_corollary3_1_counterexample` proves over $\mathbb{F}_5 = \mathrm{ZMod}\ 5$ ($q = 5$, $p = 5 \neq 2$) at $k = 4 = q - 1$ with $\boldsymbol{M}_{2\times 2} = \begin{pmatrix} 1 & 1 \\ 2 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{F}_5)$ ($\det(\boldsymbol{M}_{2\times 2}) = -1 \neq 0$):
  ```lean
  M.det ≠ 0 ∧ ¬ TauCeti.IsMDS (rothLempelCode (Units.val : (ZMod 5)ˣ → ZMod 5) 4 M)
  ```

- **Formalization**:
  - `Papers.arxiv_2506_19346.isMDS_rothLempelCode_units_iff_of_boundary` and `Papers.arxiv_2506_19346.isMDS_rothLempelCode_units_iff_diag_or_antiDiag_of_boundary` establish the exact biconditional `TauCeti.IsMDS (rothLempelCode (Units.val : Fˣ → F) k M) ↔ (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0)` for `M ∈ GL_2(𝔽_q)` in the boundary regime.
  - `Papers.arxiv_2506_19346.isMDS_rothLempelCode_units_of_diag_or_antiDiag` and `Papers.arxiv_2506_19346.isMDS_rothLempelCode_units_rothLempelZeroMat` specialize the sufficiency direction to diagonal/anti-diagonal matrices and $\boldsymbol{M}_0$.

---

### 4. Misplaced MDS Checkmarks for Theorem 4.1 Rows in Table 1 (`Two.tex:1240–1252`)

- **Compiled source statement (`Two.tex:1240–1252`)**:
  In Section 5 Table 1, for $\boldsymbol{\alpha} = \mathbb{F}_q$ in the three rows citing Theorem 4.1 — namely even characteristic with $4 \le k \le q - 2$ (both $\boldsymbol{M}_0$ and $\mathrm{GL}_2(\mathbb{F}_q) \setminus \{\boldsymbol{M}_0\}$) and odd characteristic with $3 \le k \le q$ ($\mathrm{GL}_2(\mathbb{F}_q)$) — the `\checkmark (Theorem \ref{RL2})` mark is placed in the `MDS` column instead of the `NMDS` column.

- **Note**:
  Theorem 4.1 (`\label{RL2}`, `Two.tex:897–922`) proves that $\mathrm{RL}_k(\mathbb{F}_q, \boldsymbol{M}_{2\times 2})$ is **NMDS** with parameters $[q + 2, k, q + 2 - k]_q$ in all three regimes. Because an NMDS code has singleton defect $1$ (in particular it is AMDS), it is strictly non-MDS (`TauCeti.IsNMDS.not_isMDS`).

- **Counterexample (`Papers/arxiv_2506_19346/ExamplesAndSummary.lean`)**:
  `Papers.arxiv_2506_19346.errata_table1_counterexample` exhibits explicit counterexamples over $\mathbb{F}_8 = \mathrm{GaloisField}\ 2\ 3$ ($p = 2$, $q = 8$, $k = 4 \in [4, q - 2]$, for both $\boldsymbol{M}_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $\boldsymbol{M}_1 = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{F}_8) \setminus \{\boldsymbol{M}_0\}$) and over $\mathbb{F}_9 = \mathrm{GaloisField}\ 3\ 2$ ($p = 3 \neq 2$, $q = 9$, $k = 4 \in [3, q]$, for $\boldsymbol{M}_0$), proving `¬ TauCeti.IsMDS` and `TauCeti.IsNMDS` in each case.

- **Formalization**:
  - `Papers.arxiv_2506_19346.classification_summary_table1` formalizes the corrected Table 1 classification, proving `TauCeti.IsNMDS` (via `isNMDS_rothLempelCode_field`) for all Theorem 4.1 rows while retaining `TauCeti.IsMDS` on the boundary $k \in \{3, q - 1\}$ characteristic-2 rows and $\mathbb{F}_8$ witnesses.

## Source & Attribution

- **Title**: *Two classes of NMDS codes from Roth-Lempel codes*
- **Author(s)**: Zhonghao Liang, Qunying Liao
- **Copyright**: Copyright © 2025 Zhonghao Liang, Qunying Liao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19346 (`arXiv:2506.19346v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2506_19346.lean`](Papers/arxiv_2506_19346/): Top-level umbrella module exporting all formalized modules in `Papers.arxiv_2506_19346`.
- [`Defs.lean`](Papers/arxiv_2506_19346/Defs.lean): Singleton-defect and `[n, k, n - k]` NMDS characterizations (`isAMDS_iff_singletonDefect_eq_one`, `isNMDS_iff_hammingMinDist_eq`) over canonical `TauCeti.singletonDefect`, `TauCeti.IsAMDS`, and `TauCeti.IsNMDS` (`PaperLib.InformationTheory.Coding.{MDSDefect,AlmostMDS}`), Generalized Roth-Lempel evaluation map and codes (`grlEvalLinearMap`, `grlCode`), classical 2-column Roth-Lempel specialization (`rothLempelCode`, `rothLempelMat`, `rothLempelZeroMat`), generator/parity-check matrix characterizations, and code dimensions.
- [`CodingPrelims.lean`](Papers/arxiv_2506_19346/CodingPrelims.lean): MDS equivalences (`mds_tfae`), equality $A_{n-k} = A_k^\perp$ and closed-form weight distributions of NMDS codes and their Euclidean duals (`weightDistribution_min_eq_euclideanDual`, `weightDistribution_eq_of_isNMDS`, `weightDistribution_euclideanDual_eq_of_isNMDS`), and skipped-Vandermonde determinants (`vandermondeSkipLast`, `det_vandermondeSkipLast`).
- [`SubsetSum.lean`](Papers/arxiv_2506_19346/SubsetSum.lean): Subset-sum counting function `#N(k, b, D)` (`subsetSumCount`), Li–Wan indicator weight `v(b)` (`liWanWeight`), and Li–Wan closed-form counting formulas over $\mathbb{F}_q$ and $\mathbb{F}_q^*$ (`subsetSumCount_field_eq`, `subsetSumCount_units_eq`).
- [`SubsetSumVanishing.lean`](Papers/arxiv_2506_19346/SubsetSumVanishing.lean): Vanishing characterizations for `#N(k, b, 𝔽_q)`, `#N(k, b, 𝔽_q^*)`, and `#N(k - 1, 0, 𝔽_q^*)`, together with boundary counterexamples (`errata_lemma2_4_counterexample`, `errata_lemma2_5_counterexample`).
- [`DualWeightCount.lean`](Papers/arxiv_2506_19346/DualWeightCount.lean): Parametric minimum-distance bounds, weight-$k$ dual codeword support classification, exact $A_k^\perp$ multiplicity formula, and MDS/NMDS dichotomy for `rothLempelCode α k M` over arbitrary injective evaluation maps `α : ι → F`.
- [`UnitsRL.lean`](Papers/arxiv_2506_19346/UnitsRL.lean): Section 3 NMDS theorem and exact minimum-weight multiplicity for $\mathrm{RL}_k(\mathbb{F}_q^*, \boldsymbol{M}_{2\times 2})$, sharp diagonal/anti-diagonal boundary MDS characterization, and boundary counterexample (`errata_corollary3_1_counterexample`).
- [`FieldRL.lean`](Papers/arxiv_2506_19346/FieldRL.lean): Section 4 NMDS theorem and exact 7-case minimum-weight multiplicity for $\mathrm{RL}_k(\mathbb{F}_q, \boldsymbol{M}_{2\times 2})$, and characteristic-2 boundary MDS theorem for $\mathrm{RL}_k(\mathbb{F}_q, \boldsymbol{M}_0)$ at $k \in \{3, q - 1\}$.
- [`ExamplesAndSummary.lean`](Papers/arxiv_2506_19346/ExamplesAndSummary.lean): Worked examples in characteristic 3 and characteristic 2 (`\label{RL1example}`, `\label{k3Fqexample1}`–`\label{RL2Fqq-1example2}`), the Section 5 classification summary (`classification_summary_table1`), and the Table 1 counterexample (`errata_table1_counterexample`).

## Source Correspondence

| Compiled TeX Item (`Two.tex`) | Lean Declaration(s) in `Papers.arxiv_2506_19346` |
|:--- |:--- |
| Section 1 Singleton defect, AMDS, NMDS (`Two.tex:60–62`) | `TauCeti.singletonDefect`, `TauCeti.singletonDefect_eq_zero_iff_isMDS`, `TauCeti.IsAMDS`, `TauCeti.IsNMDS`, `TauCeti.isNMDS_euclideanDual_iff`, `isAMDS_iff_singletonDefect_eq_one`, `isNMDS_iff_hammingMinDist_eq` |
| Definition 2.1 (`\label{EGRLdefinition}`, `Two.tex:143–153`) | `grlEvalLinearMap`, `grlCode`, `rothLempelCode`, `rothLempelMat`, `rothLempelZeroMat` |
| Remark 2.1 (`\label{generatormatrix}`, `Two.tex:154–178`) & `FirstNMDS` (`Two.tex:266–276`) | `grlGeneratorMatrix`, `isGeneratorMatrix_grlGeneratorMatrix`, `isParityCheckMatrix_grlGeneratorMatrix`, `finrank_grlCode`, `rothLempelGeneratorMatrix`, `finrank_rothLempelCode` |
| Lemma 2.1 (`\label{MDSdefinition}`, `Two.tex:180–192`) | `mds_tfae` |
| Lemma 2.2 (`\label{NMDSweight}`, `Two.tex:195–205`) | `weightDistribution_min_eq_euclideanDual`, `weightDistribution_eq_of_isNMDS`, `weightDistribution_euclideanDual_eq_of_isNMDS` |
| Lemma 2.3 (`\label{subsetsum}`, `Two.tex:214–228`) | `subsetSumCount`, `liWanWeight`, `subsetSumCount_field_eq`, `subsetSumCount_units_eq` |
| Lemma 2.4 (`\label{subsetsumneq0}`, `Two.tex:229–231`) | `subsetSumCount_field_eq_zero_iff`, `subsetSumCount_units_eq_zero_iff`, `subsetSumCount_units_ne_zero_of_ne_zero`, `errata_lemma2_4_counterexample` |
| Lemma 2.5 (`\label{subsetsum0}`, `Two.tex:234–236`) | `subsetSumCount_units_zero_eq_zero_iff`, `subsetSumCount_units_zero_eq_zero_iff_of_three_le`, `errata_lemma2_5_counterexample` |
| Lemma 2.6 (`\label{Vandermonde}`, `Two.tex:238–250`) | `vandermondeSkipLast`, `det_vandermondeSkipLast` |
| Lemma 3.1 (`\label{C1dualdistance}`, `Two.tex:262–264`) | `le_hammingMinDist_rothLempelCode_units_euclideanDual` |
| Lemma 3.2 (`\label{noexistcodewords}`, `Two.tex:362–368`) | `no_weight_k_dual_units_of_inr_zero`, `no_weight_k_dual_units_of_inr_ne_zero` |
| Lemma 3.3 (`\label{existcodewords}`, `Two.tex:422–436`) | `card_supports_weight_k_dual_units_left`, `no_supports_weight_k_dual_units_left`, `card_supports_weight_k_dual_units_right`, `no_supports_weight_k_dual_units_right` |
| Lemma 3.4 (`\label{C1dualweight}`, `Two.tex:504–515`) | `hammingMinDist_rothLempelCode_units_euclideanDual`, `weightDistribution_rothLempelCode_units_euclideanDual_eq` |
| Theorem 3.1 (`\label{RL1}`, `Two.tex:579–590`) | `isNMDS_rothLempelCode_units`, `weightDistribution_min_rothLempelCode_units_eq` |
| Corollary 3.1 (`\label{Fq0MDS}`, `Two.tex:659–661`) | `isMDS_rothLempelCode_units_iff_of_boundary`, `isMDS_rothLempelCode_units_iff_diag_or_antiDiag_of_boundary`, `isMDS_rothLempelCode_units_of_diag_or_antiDiag`, `isMDS_rothLempelCode_units_rothLempelZeroMat`, `errata_corollary3_1_counterexample` |
| Example 3.1 (`\label{RL1example}`, `Two.tex:670–705`) | `example_3_1_weightDistribution`, `example_3_1_q9` |
| Lemma 4.1 (`\label{C3dualweight}`, `Two.tex:715–740`) | `hammingMinDist_rothLempelCode_field_euclideanDual`, `weightDistribution_rothLempelCode_field_euclideanDual_eq_of_not_dvd`, `weightDistribution_rothLempelCode_field_euclideanDual_eq_of_dvd` |
| Theorem 4.1 (`\label{RL2}`, `Two.tex:897–922`) | `isNMDS_rothLempelCode_field`, `weightDistribution_min_rothLempelCode_field_eq_of_not_dvd`, `weightDistribution_min_rothLempelCode_field_eq_of_dvd` |
| Examples 4.1–4.2 (`\label{RL2example3}`, `Two.tex:929–999`) | `example_4_1_weightDistribution`, `example_4_1_q9`, `example_4_2_weightDistribution`, `example_4_2_q9` |
| Theorem 4.2 (`\label{k3q-1p2FqMDS}`, `Two.tex:1007–1012`) | `isMDS_rothLempelCode_field_of_antiDiag`, `isMDS_rothLempelCode_field_three_of_char_two`, `isMDS_rothLempelCode_field_pred_of_char_two`, `isMDS_rothLempelCode_field_rothLempelZeroMat` |
| Examples 4.3–4.8 (`\label{k3Fqexample1}`–`\label{RL2Fqq-1example2}`, `Two.tex:1101–1213`) | `example_4_3_k3_M0`, `example_4_4_k7_M0`, `example_4_5_k3_MDS`, `example_4_6_k3_NMDS`, `example_4_7_k7_MDS`, `example_4_8_k7_NMDS` |
| Section 5 Table 1 (`\label{table_example7.1}`, `Two.tex:1221–1255`) | `classification_summary_table1`, `errata_table1_counterexample` |
