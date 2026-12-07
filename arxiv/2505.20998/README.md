# Formalization of `arXiv:2505.20998v2` (*Compression and complexity for sumset sizes in additive number theory*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Compression and complexity for sumset sizes in additive number theory*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2026 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20998 (`arXiv:2505.20998v2`); DOI: https://doi.org/10.1016/j.jnt.2025.09.025; Journal of Number Theory (Rank #80)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version & compiled range**: Covers the entire compiled manuscript in `Compression_of_sumsets.tex` (`arXiv:2505.20998v2`, Journal of Number Theory accepted manuscript dated September 15, 2025; `\maketitle` through `\end{document}`, lines 1–1434). Lines 1435–1605 follow `\end{document}` as uncompiled draft open-problem notes and are intentionally excluded from formalization.
- **Verification status**: Every theorem in Sections 1–5—including the base-$g$ Freiman isomorphism, Euclidean/lattice compression, $N(2, k) \le 2^k$, $\mathcal{R}_{\mathbb{Z}}(3, 3) = \{7, 9, 10\}$, $N(3, 3) = 5$, and the Kravitz–Nathanson upper bound $N(h, k) < 4(8h)^{k-1}$—is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Architecture & Module Map

### Reusable Shared Carriers

Four paper-independent `PaperLib` leaf modules provide the shared carriers:

* [`PaperLib/Combinatorics/Additive/SumsetSizes.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/SumsetSizes.lean) — Canonical positive-order semigroup sumsets `Finset.pnatSumset`, sumset-size sets `Finset.sumsetSizeSet` ($\mathcal{R}_X(h, k)$), $\mathcal{R}_{\mathbb{Z}}(2, k) = [2k - 1, \binom{k+1}{2}]$, and $\mathcal{R}_{\mathbb{Z}}(3, 3) = \{7, 9, 10\}$.
* [`PaperLib/Combinatorics/Additive/SumsetCompression/Threshold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/SumsetCompression/Threshold.lean) — Domain-equivalence, extremal, small-parameter, and complexity-threshold bridges (`Finset.sumsetSizeSet_eq_nsmulSumsetSizeSet`, `Finset.sumsetSizeThreshold_spec_pnat`, `Finset.sumsetSizeSet_int_eq_Ico_sumsetSizeThreshold_pnat`, `Finset.sumsetSizeThreshold_le_pnat`) connecting `Finset.sumsetSizeSet` with `Finset.sumsetSizeThreshold`.
* [`PaperLib/Combinatorics/Additive/SumsetSize/Threshold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/SumsetSize/Threshold.lean) — Sumset-size complexity threshold `Finset.sumsetSizeThreshold` ($N(h, k)$), exact/cited small threshold values ($N(1, k) = k$, $N(h, 0) = 0$, $N(h, 1) = 1$, $N(h, 2) = 2$, $N(2, k) \le 2^k$, $N(3, 3) = 5$), centered modular $\ell^\infty$ norm `ZMod.piLinfNorm`, and modular boxes `ZMod.piLinfBox`.
* [`PaperLib/Combinatorics/Additive/SumsetSize/InnerSlab.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/SumsetSize/InnerSlab.lean) — Inner-product hyperplanes `Set.innerHyperplane`, closed slabs `Set.innerSlab`, convexity/disjointness/additivity, pairwise disjoint shifted-slab sumset decomposition, and directional diameter `Finset.dirDiam`.

### Paper Modules (`namespace Papers.arxiv_2505_20998`)

All paper-specific declarations are isolated inside `namespace Papers.arxiv_2505_20998`:

* [`Papers/arxiv_2505_20998.lean`](Papers/arxiv_2505_20998/) — Root entry module re-exporting all five paper leaf modules.
* [`Papers/arxiv_2505_20998/BasicProperties.lean`](Papers/arxiv_2505_20998/BasicProperties.lean) — Section 1 identities (`compression:1-dim`, `compression:n-dim`, `compression:Z-min`, `compression:Z-max`), affine invariance, metric diameter (`Metric.diam`), small parameters, and all Section 1 five-element numerical examples (`{0, 1, 3, 20, b}`, shifts $c \in [0, 7]$, and $c = 8$).
* [`Papers/arxiv_2505_20998/IntegerCompression.lean`](Papers/arxiv_2505_20998/IntegerCompression.lean) — Section 2 direct proofs of integer compression theorems (`compression:theorem:Delta-1`, `compression:theorem:Delta-ak`, `compression:theorem:Delta`, `compression:theorem:ShortForm`), compiling counterexamples and sharp repairs for the two statement discrepancies in Section 2, the Section 2 seven-element worked example (`{0, 2, 7, 11, 70, 85, 91}`), and the `{0, 1, 3, 20, 200}` compression witness.
* [`Papers/arxiv_2505_20998/LatticeReduction.lean`](Papers/arxiv_2505_20998/LatticeReduction.lean) — Section 3 tuple-sum Freiman characterization, $\ell^\infty$ norm on $\mathbb{R}^n$, direct base-$g$ Freiman $h$-isomorphism construction, lattice reduction (`compression:theorem:LatticePoints`), and $n = 0$ sharpness.
* [`Papers/arxiv_2505_20998/EuclideanCompression.lean`](Papers/arxiv_2505_20998/EuclideanCompression.lean) — Section 4 inner-product slabs, convexity, disjointness, additivity, directional diameter, direct proofs of slab compression (`compression:theorem:big`, on arbitrary real inner product spaces and `EuclideanSpace ℝ (Fin n)`), coordinatewise lattice compression (`compression:theorem:bigger`), $h = 0$ sharpness, and a $\mathbb{Z}^2$ witness.
* [`Papers/arxiv_2505_20998/ComplexityBound.lean`](Papers/arxiv_2505_20998/ComplexityBound.lean) — Section 1 complexity threshold $N(h, k)$ (`Finset.sumsetSizeThreshold`) and exact/cited small values, Section 5 direct proofs of the modular Freiman lemma (`N:lemma` parts (a) and (b)), odd-prime modular $\ell^\infty$ box bounds, Kravitz–Nathanson bound $N(h, k) < 4(8h)^{k-1}$, joint non-vacuity witness, and sharpness counterexamples.

## Formalization Notes

### Statement Discrepancies & Sharp Repairs (Section 2)

1. **Uniqueness of the compression index in Theorem `compression:theorem:Delta-1` (`Compression_of_sumsets.tex:369–398`, `arXiv:2505.20998v2`)**:
   - **Literal statement vs. counterexample**: Lines 372–377 state that for any positive integer $h \ge 1$ and $k \ge 3$, if $a_{j+1} - a_j = 1 + \delta_j + (h - 1)\max(a_j - a_1, a_k - a_{j+1})$ for some $j \in [1, k - 1]$ and $\delta_j > 0$, then $j$ is unique. At $h = 1$, the $(h - 1)\max(\dots)$ term vanishes identically, so $a_{j+1} - a_j = 1 + \delta_j \ge 2$ can hold at multiple indices simultaneously. Specifically, for $k = 3$, $h = 1$, and $A = \{0, 2, 4\}$, both $j = 0$ ($\delta = 1$) and $j = 1$ ($\delta = 1$) satisfy the gap equality.
   - **Formalized counterexample & sharp repair**:
     - Disproof of the literal $h \ge 1$ uniqueness claim (under standard Lean axioms): `Papers.arxiv_2505_20998.disproof_unique_compression_index_one_left`.
     - Compression construction for all $h \ge 1$ and $j + 1 < k$: `Papers.arxiv_2505_20998.compress_delta_one_int`.
     - Sharp repaired uniqueness for $h \ge 2$: `Papers.arxiv_2505_20998.unique_compression_index_delta_one` (consistent with Theorem `compression:theorem:big` at `Compression_of_sumsets.tex:834`, which assumes $h \ge 2$).

2. **Index range $j \in [1, h - 1]$ vs. $j \in [1, k - 1]$ in Theorem `compression:theorem:ShortForm` (`Compression_of_sumsets.tex:594–609`, `arXiv:2505.20998v2`)**:
   - **Literal statement vs. counterexample**: Line 600 assumes the compression inequality only for $j \in [1, h - 1]$ (`j + 1 < h` in 0-based indexing), leaving gaps at indices $j \ge h$ unconstrained whenever $h < k$. Taking $k = 4$, $h = 2$, and $A = \{0, 1, 2, 10\}$ ($a_0 = 0$), the compression inequality holds for $j \in [1, h - 1] = \{1\}$ (0-based $j = 0$), $r = 2$ (1-based $3 \in [2, 3]$) is the unique index with $a_1 + a_2 = 3 < 10 \le 2 + 10 = a_2 + a_3$, yet at $j = 2$ (1-based $3 \in [r, k - 1]$) the bound requires $10 \le 1 + 2 \cdot 2 = 5$, which fails. (At `Compression_of_sumsets.tex:674`, the worked example for $k = 7, h = 3$ explicitly verifies $j \in [1, 6]$, confirming $j \in [1, k - 1]$ was intended.)
   - **Formalized counterexample & sharp repair**:
     - Disproof of the literal $j \in [1, h - 1]$ statement (under standard Lean axioms): `Papers.arxiv_2505_20998.disproof_shortForm_of_lt_h`.
     - Sharp repaired theorem assuming the compression inequality for all $j + 1 < k$ (1-based $j \in [1, k - 1]$): `Papers.arxiv_2505_20998.shortForm_int_repaired`.

### Standing Conventions, Generalizations & Proof-Text Notes

- **Standing positivity convention $h \ge 1$ in `compression:theorem:bigger` (`Compression_of_sumsets.tex:1017–1031`)**: Consistent with the paper's standing convention in Sections 1–4 that $h$ is a positive integer, Theorem `compression:theorem:bigger` writes $1 + (h - 1)\max(\dots)$ without restating $h \ge 1$ inside the theorem header. The formalization (`Papers.arxiv_2505_20998.exists_compressed_lattice_set`, `Papers.arxiv_2505_20998.exists_compressed_euclideanSpace_lattice`, and `Papers.arxiv_2505_20998.exists_compressed_euclideanSpace_lattice_of_perm`) makes `hh : 1 ≤ h` explicit and proves sharpness at $h = 0$ in `Papers.arxiv_2505_20998.not_compressed_lattice_zero_left`.
- **Parameter generalizations**: Where hypotheses in `Compression_of_sumsets.tex` are strictly stronger than needed for mathematical truth (avoiding unused propositional binders):
  - Section 1 identities (`sumsetSizeSet_nat_eq_int_eq_rat`, `sumsetSizeSet_pi_nat_eq_int_eq_rat`, `sumsetSizeSet_int_small_cases`), threshold characterizations (`isLeast_sumsetSizeThreshold`, `isLeast_sumsetSizeThreshold_eq`, `sumsetSizeThreshold_small_values`), and `sumsetSizeSet_pi_int_eq_int_of_pos` use the canonical positive-order carrier `Finset.sumsetSizeSet` (`h : ℕ+`) and generalize `1 ≤ k` to all `k : ℕ` (while `isLeast_sumsetSizeSet_int_and_real`, `isGreatest_sumsetSizeSet_int_and_real`, and the `h = 2` branch of `sumsetSizeSet_int_small_cases` retain `1 ≤ k` where `k - 1` appears).
  - `compress_delta_one_int`, `unique_compression_index_delta_one`, and `exists_compressed_int_of_pos` generalize `3 ≤ k` to `j + 1 < k` (or all `k : ℕ`).
  - `shortForm_int_repaired` holds for all `h : ℕ` (the case `h = 0` is vacuous once `3 ≤ k` and `a₀ = 0`).
  - `isAddFreimanIso_mul_left_of_prime` holds for all `h : ℕ`; `isAddFreimanIso_intCast_of_abs_lt_div` holds for `1 ≤ h` without requiring primality of `p`; `piLinfNorm_triangle` holds for any `[Fintype ι]`.
  - `compress_inner_step` (`compression:theorem:big`) holds on arbitrary real inner product spaces `E`, alongside the `EuclideanSpace ℝ (Fin n)` specialization `compress_euclideanSpace_step`.
- **Minor proof-text typos in `Compression_of_sumsets.tex` (do not alter theorem statements)**:
  - Line 556: `a_{k-1} - 1` instead of `a_{k-1} - a_1` (where $a_1 = 0$).
  - Line 561: `1 + h a_k` instead of `1 + h a_{k-1}`.
  - Line 874: `$j \in [1, h - 1]$` instead of `$j \in [1, k - 1]$`.
  - Line 992: `$\sum_{i=1}^h$` instead of `$\sum_{i=0}^h$`.
  - Line 1100: `$\mathbf{a}_{j+1}^{(1)}$` instead of `$\mathbf{a}_{j+1}^{(p+1)}$`, and dropped $\sigma_{p+1}$.
  - Line 1325: `$j \in [1, h]$` instead of `$j \in [1, k]$`.
  - Line 1341: `$M \le 2r \le 2 p^{1 - (1/k)}$` (actually $2r \le p^{1 - 1/k} + 1 < 2 p^{1 - 1/k}$).

## Verification Commands

```bash
lake build \
  PaperLib.Combinatorics.Additive.SumsetSizes \
  PaperLib.Combinatorics.Additive.SumsetCompression.Threshold \
  PaperLib.Combinatorics.Additive.SumsetSize.Threshold \
  PaperLib.Combinatorics.Additive.SumsetSize.InnerSlab
lake exe runLinter --no-build \
  PaperLib.Combinatorics.Additive.SumsetCompression.Threshold
lake env .lake/build/bin/module-system 'Papers.arxiv_2505_20998' \
  PaperLib.Combinatorics.Additive.SumsetCompression.Threshold
```
