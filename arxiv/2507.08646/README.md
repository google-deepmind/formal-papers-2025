# Additive Sumset Sizes with Tetrahedral Differences (`arXiv:2507.08646`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2507_08646/Errata.lean) for four minor statement and proof-index discrepancies observed when formalizing `arXiv:2507.08646`.

All references below refer to the compiled LaTeX source `Nathanson-Tetrahedral_differences.tex` (`arXiv:2507.08646`, dated August 27, 2025). Compiling Lean counterexamples and amended statements are formalized in [`Errata.lean`](Papers/arxiv_2507_08646/Errata.lean) inside `namespace Papers.arxiv_2507_08646`.

### 1. Arithmetic-Progression Lower-Endpoint Characterization at $h = 1$ (Section 1, line 214)

- **Source text**: Following `\eqref{h-adic:basicIneq}` (`h(k - 1) + 1 \leq |hA| \leq \binom{h + k - 1}{k - 1}`), line 214 states: *"We have $|hA| = h(k - 1) + 1$ if and only if $A$ is an arithmetic progression of length $k$."*
- **Note**: When $h = 1$ and $k \ge 3$, every $k$-element subset $A \subseteq \mathbf{Z}$ satisfies $|1A| = |A| = k = 1(k - 1) + 1$, regardless of whether $A$ is an arithmetic progression.
- **Counterexample (`Errata.lean`)**:
  - `counterexample_lower_endpoint_h_one`: the $3$-element set `A = ({0, 1, 3} : Finset ℤ)` satisfies `#A = 3` and `#(1 • A) = 1 * (#A - 1) + 1`, yet `¬ IsIntArithProg A`.
  - `exists_counterexample_lower_endpoint_h_one`: for every `3 ≤ k`, the set `insert (k : ℤ) (Finset.Icc 0 ((k : ℤ) - 2))` has cardinality `k`, satisfies `#(1 • A) = 1 * (k - 1) + 1`, and is not an arithmetic progression.
- **Amended statement (`Errata.lean`, `SumsetSizes.lean`)**: `repaired_lower_endpoint_iff` (`card_nsmul_eq_iff_isIntArithProg`) proves `#(h • A) = h * (#A - 1) + 1 ↔ IsIntArithProg A` under the sharp hypothesis `1 ≤ h`, `1 ≤ #A`, and `2 ≤ h ∨ #A ≤ 2`.

### 2. Parameter $i_0$ in the $h = 1$ Base Case (Section 2 proof, line 364)

- **Source text**: The statement of `\label{h-adic:theorem:main}` (line 344) quantifies over $h \ge 1$ and $i_0 \in [0, h - 1]$. In the first paragraph of the proof (line 364), the text writes: *"If $h = 1$, then $i_0 = 1$ and $A = \{0, 1, 2, 4\}$."*
- **Note**: For $h = 1$, the standing range $i_0 \in [0, h - 1] = [0, 0]$ forces $i_0 = 0$, not $i_0 = 1$. Substituting $(h, i_0) = (1, 1)$ into the construction $p = 1 + (i_0 - 1)(h + 1)$, $c = (h + 1 - i_0)(h + 1)$, $A = \{0, 1, h + 1, c\}$ produces $c = 2$ and $A = \{0, 1, 2\}$ of cardinality $3 \neq 4$, whereas $i_0 = 0$ produces $p = -1$, $c = 4$, and $A = \{0, 1, 2, 4\}$ with $|1A| = 4 = \binom{4}{3} - \binom{2}{3}$.
- **Counterexample and repair (`Errata.lean`)**:
  - `i0_eq_zero_of_lt_one` proves `i₀ < 1 → i₀ = 0`.
  - `counterexample_h_one_i0_one` verifies `hadicTopElem 1 1 = 2`, `hadicFourSet 1 1 = {0, 1, 2}`, `#(hadicFourSet 1 1) = 3 ≠ 4`, and `#(1 • ({0, 1, 2, 4} : Finset ℤ)) ≠ (1 + 3).choose 3 - (1 + 2).choose 3`.
  - `repaired_h_one_i0_zero` verifies that at `i₀ = 0`, `hadicShiftParam 1 0 = -1`, `hadicTopElem 1 0 = 4`, `hadicFourSet 1 0 = {0, 1, 2, 4}`, `#(hadicFourSet 1 0) = 4`, and `#(1 • hadicFourSet 1 0) = 4 = (1 + 3).choose 3 - (0 + 2).choose 3`.

### 3. "$B_4$-set" Versus "$B_h$-set" in the $i_0 = 0$ Case (Section 2 proof, line 374)

- **Source text**: For $h \ge 2$ and $i_0 = 0$, lines 370–376 write that $A = \{0, 1, h + 1, (h + 1)^2\}$ *"is a $B_4$-set and so $|hA| = \binom{h + 3}{3} = \binom{h + 3}{3} - \binom{2}{3}$."*
- **Note**: The set $A = \{0, 1, h + 1, (h + 1)^2\}$ is not in general a $B_4$-set for $h \ge 2$ (for $h = 2$, $0 + 1 + 1 + 1 = 0 + 0 + 0 + 3$), and conversely being a $4$-element $B_4$-set guarantees $|4A| = \binom{7}{3}$ at order $4$, not $|hA| = \binom{h + 3}{3}$ for $h \ge 5$; the property that holds and yields $|hA| = \binom{h + 3}{3}$ is that $A$ is a $B_h$-set.
- **Counterexamples (`Errata.lean`)**:
  - `counterexample_h_two_not_B4`: at $h = 2, i_0 = 0$, `hadicFourSet 2 0 = {0, 1, 3, 9}` has cardinality `4` and is an additive $B_2[1]$ set with `#(2 • hadicFourSet 2 0) = (2 + 3).choose 3`, yet is not an additive $B_4[1]$ set ($0 + 1 + 1 + 1 = 0 + 0 + 0 + 3$).
  - `counterexample_B4_not_Bh`: `hadicFourSet 4 0 = {0, 1, 5, 25}` has cardinality `4` and is an additive $B_4[1]$ set, yet is not an additive $B_5[1]$ set (e.g., $1 + 1 + 1 + 1 + 1 = 0 + 0 + 0 + 0 + 5$ and $5 + 5 + 5 + 5 + 5 = 0 + 0 + 0 + 0 + 25$) and satisfies `#(5 • hadicFourSet 4 0) = 54 ≠ 56 = (5 + 3).choose 3`.
- **Amended statement (`Errata.lean`, `TetrahedralFamily.lean`)**: `repaired_i0_zero_Bh` (`isAddSidonOfOrder_hadicFourSet_zero` and `card_nsmul_hadicFourSet`) proves that `hadicFourSet h 0` is an additive $B_h[1]$ set for every $h \ge 1$ and therefore attains `#(h • hadicFourSet h 0) = (h + 3).choose 3 - (0 + 2).choose 3`.

### 4. Slice-Intersection Index Range at $i = 0$ (Section 2 proof, lines 471, 499–507, 514)

- **Source text**: Line 471 introduces the intersection computation for $L_i \cap L_{i + t}$ *"for all $i \in [1, h - 1]$ and $t \in [1, h - i]$"*, while line 514 applies the resulting formula for $i \in [0, i_0]$ (which includes $i = 0$ for all $i_0 \ge 0$). In addition, lines 499, 503, and 507 write $A_i, A_{i + t}$ instead of $L_i, L_{i + t}$.
- **Formalization note and repair (`Errata.lean`, `TetrahedralFamily.lean`)**: The proof of `hadicSlice_inter_eq` and `card_hadicSlice_inter_succ` establishes the interval-union and consecutive-intersection identities uniformly for $0 \le i$ (with $i + t \le h$ and $i \le i_0 < h$ respectively); `repaired_slice_inter_at_zero` and `repaired_slice_inter_succ_at_zero` record the $i = 0$ boundary cases explicitly.

## Source & Attribution

- **Title**: Additive sumset sizes with tetrahedral differences
- **Author**: Melvyn B. Nathanson (Department of Mathematics, Lehman College (CUNY))
- **Source**: [`arXiv:2507.08646v2`](https://arxiv.org/abs/2507.08646) (`Nathanson-Tetrahedral_differences.tex`, manuscript dated August 27, 2025; arXiv publication date August 28, 2025)
- **Copyright**: Copyright © 2025 Melvyn B. Nathanson (retained under the source license)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint (`arXiv:2507.08646`), translating and formalizing its mathematical definitions, theorems, proofs, and open-problem families into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview and Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Melvyn B. Nathanson's paper *"Additive sumset sizes with tetrahedral differences"* (`arXiv:2507.08646`), proved entirely in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axioms. All formalization declarations live inside `namespace Papers.arxiv_2507_08646`.

- **Sections 1 and 2**: Every definition, bound, exact small-parameter evaluation ($\mathcal{R}_{\mathbf{Z}}(h, 1)$, $\mathcal{R}_{\mathbf{Z}}(1, k)$, $\mathcal{R}_{\mathbf{Z}}(h, 2)$, $\mathcal{R}_{\mathbf{Z}}(2, k)$ due to Erdős–Szemerédi, $\mathcal{R}_{\mathbf{Z}}(h, 3)$ due to Nathanson, and $\mathcal{R}_{\mathbf{Z}}(3, 3) = \{7, 9, 10\}$), intermediate slice/interval decomposition, and the main theorem constructing $h$-adic $4$-element sets realizing all $h$ tetrahedral differences $\binom{h+3}{3} - \binom{i_0+2}{3}$ ($0 \le i_0 < h$) is formalized and proved in full.
- **Section 3 (Open Problems)**: Because Problems 1–3 pose open classification questions, the formalization defines their parameterized sumset-size families and missing-size sets (`hadicParamSumsetSizeSet`, `twoStepSumsetSizeSet`, `missingSumsetSizes`), proves all structural inclusions, connects Problem 1 to all $h$ tetrahedral differences for $h \ge 3$, proves universal non-realizability of $h(k - 1) + 2$ for $h \ge 3, k \ge 2$, and gives complete evaluations at $h = 3$.

## Module Structure & Section Mapping

| Module | Source section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2507_08646.lean`](Papers/arxiv_2507_08646/) | Full paper | Umbrella module re-exporting all submodules |
| [`Basic.lean`](Papers/arxiv_2507_08646/Basic.lean) | Section 1 preliminaries | `sumsetSizeRange` (aliasing `Finset.nsmulSumsetSizeSet`), `sumsetSizeRange_eq_sumsetSizeSet` (`Finset.sumsetSizeSet`), affine invariance (`Finset.IsAffineEquiv`), `Sym` stars-and-bars bound and $B_h[1]$ equality (`Set.IsAddSidonOfOrder`), binomial union expansions, `tetrahedral` |
| [`SumsetSizes.lean`](Papers/arxiv_2507_08646/SumsetSizes.lean) | Section 1 | `IsIntArithProg` (aliasing `Finset.IsArithProgression`), `\eqref{h-adic:basicIneq}`, `\eqref{h-adic:basicSubset}`, affine normalization recalls, small-parameter evaluations ($\mathcal{R}_{\mathbf{Z}}(h, 1)$, $\mathcal{R}_{\mathbf{Z}}(1, k)$, $\mathcal{R}_{\mathbf{Z}}(h, 2)$, $\mathcal{R}_{\mathbf{Z}}(2, k)$, $\mathcal{R}_{\mathbf{Z}}(h, 3)$, $\mathcal{R}_{\mathbf{Z}}(3, 3) = \{7, 9, 10\}$) |
| [`TetrahedralFamily.lean`](Papers/arxiv_2507_08646/TetrahedralFamily.lean) | Section 2 & Main Target | `hadicFourSet`, `hadicSlice`, `hadicInterval`, `\eqref{h-adic:Li}`–`\eqref{h-adic:L1-intersect}`, main theorem `\label{h-adic:theorem:main}`, concrete witness `card_nsmul_hadicFourSet_three_two`, tetrahedral-difference inclusion in $\mathcal{R}_{\mathbf{Z}}(h, 4)$ |
| [`OpenProblems.lean`](Papers/arxiv_2507_08646/OpenProblems.lean) | Section 3 (Problems 1–3) | `hadicParamFourSet`, `hadicParamSumsetSizeSet`, `twoStepFourSet`, `twoStepSumsetSizeSet`, `missingSumsetSizes`, universal gap $h(k - 1) + 2$, exact $h = 3$ evaluations |
| [`Errata.lean`](Papers/arxiv_2507_08646/Errata.lean) | Formalization notes | Compiling counterexamples (including `counterexample_h_two_not_B4`) and sharp amended statements for four minor compiled-source discrepancies |
| [Formalization Notes](#formalization-notes) | Formalization notes | Understated documentation of the four source discrepancies anchored to `Errata.lean` |

## Main Results

All declarations below are in `namespace Papers.arxiv_2507_08646`:

- **Fundamental bounds and endpoint characterizations** (`SumsetSizes.lean`, `Basic.lean`):
  - `basicIneq_int`: for $|A| = k \ge 1$ and $h \in \mathbb{N}$, $h(k - 1) + 1 \le |hA| \le \binom{h + k - 1}{k - 1}$.
  - `card_nsmul_eq_iff_isIntArithProg`: $|hA| = h(|A| - 1) + 1 \iff A$ is an integer arithmetic progression (`Finset.IsArithProgression`, under the sharp condition $h \ge 2 \vee |A| \le 2$).
  - `card_nsmul_eq_choose_iff_isAddSidonOfOrder`: $|hA| = \binom{h + |A| - 1}{|A| - 1} \iff A$ is an additive $B_h[1]$ set.
  - `exists_isNormalized_isAffineEquiv_int` and `isAffineEquiv_zero_one_of_card_two`: affine normalization recalls for $|A| \ge 2$ and $|A| = 2$.
- **Exact evaluations of $\mathcal{R}_{\mathbf{Z}}(h, k)$** (`SumsetSizes.lean`):
  - `sumsetSizeRange_int_one_right`, `sumsetSizeRange_int_one_left`, `sumsetSizeRange_int_two_right`, `sumsetSizeRange_int_two_left` (Erdős–Szemerédi), `sumsetSizeRange_int_three_right` (Nathanson), and `sumsetSizeRange_int_three_three` ($\mathcal{R}_{\mathbf{Z}}(3, 3) = \{7, 9, 10\}$).
- **$h$-adic tetrahedral difference theorem** (`TetrahedralFamily.lean`):
  - `card_nsmul_hadicFourSet`: for all $h \ge 1$ and $0 \le i_0 < h$, the set $A = \{0, 1, h + 1, (h + 1 - i_0)(h + 1)\}$ satisfies $|A| = 4$ and $|hA| = \binom{h + 3}{3} - \binom{i_0 + 2}{3}$ (illustrated concretely by `card_nsmul_hadicFourSet_three_two`).
  - `tetrahedral_diff_subset_sumsetSizeRange`: all $h$ tetrahedral differences $\binom{h + 3}{3} - \binom{i_0 + 2}{3}$ ($0 \le i_0 < h$) belong to $\mathcal{R}_{\mathbf{Z}}(h, 4)$.
- **Open Problems 1–3 analysis** (`OpenProblems.lean`):
  - `tetrahedral_diff_subset_hadicParamSumsetSizeSet`: for all $h \ge 3$, all $h$ tetrahedral differences belong to the Open Problem 1 family (`hadicParamSumsetSizeSet h`, using $p = 0$ for $i_0 = 0$ and $p = 1 + (i_0 - 1)(h + 1)$ for $1 \le i_0 < h$).
  - `hadicParamSumsetSizeSet_three` ($= \{16, 17, 19, 20\}$), `twoStepSumsetSizeSet_three` ($= \{10, 12, 13, 14, 15, 16, 17, 18, 19\}$), `sumsetSizeRange_int_three_four` ($= \{10, 12, \dots, 20\}$), and `missingSumsetSizes_int_three_four` ($= \{11\}$).
  - `mul_sub_one_add_two_mem_missingSumsetSizes`: $h(k - 1) + 2 \in \mathrm{missingSumsetSizes}(h, k)$ for all $h \ge 3, k \ge 3$.
