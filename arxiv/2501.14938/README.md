# Nearly Tight Weighted 2-Designs in Complex Projective Spaces of Every Dimension

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of John Jasper and Dustin G. Mixon, *Nearly tight weighted 2-designs in complex projective spaces of every dimension* (`arXiv:2501.14938v1`, `main.tex`).

## Source & Attribution

- **Title**: *Nearly tight weighted 2-designs in complex projective spaces of every dimension*
- **Author(s)**: John Jasper, Dustin G. Mixon
- **Copyright**: Copyright © 2025 John Jasper, Dustin G. Mixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14938 (`arXiv:2501.14938v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Discrepancy (Repaired)**: In Proposition 9, part (c) Bose (`main.tex:268-271`), the literal trace-zero unit set $\{x \in \mathbb{F}_{q^2}^\times : \mathrm{tr}\,x = 0\}$ has cardinality $q - 1 \neq q$ for every prime power $q$ and fails the Sidon property for every prime power $q \ge 3$. `Papers/arxiv_2501_14938/DenseSidon.lean` formalizes this counterexample (with a concrete witness at $q = 3$) together with the sharp trace-$1$ repair $\{x \in \mathbb{F}_{q^2}^\times : \mathrm{tr}\,x = 1\}$ (`boseTraceOneSet`), which carries all downstream consequences (`minSidonGroupSize_le_bose`, Proposition 3(d), and the comparison `bose_card_lt_erdosTuran_card`). See [Formalization Notes](#formalization-notes).
- **Standing Domain Conventions**: Throughout the paper $\mathbb{N}$ denotes $\{1, 2, \dots\}$ (where $\mathbb{CP}^{d-1}$ is well-defined); accordingly, Lean theorem statements take explicit `1 ≤ d` (and `1 ≤ k` in Proposition 3(b)), and Theorem 7 includes the tacit `S.Nonempty` hypothesis required for $\mathbb{C}^S$ normalization (`|S| ≥ 1`).
- **Survey Table & Discussion Remarks**: Table 1 (`main.tex:446-601`) is a numerical literature comparison across $1 \le d \le 150$. All structural theorems referenced in the discussion of Table 1 (`bose_card_lt_erdosTuran_card`, `bose_exists_smaller_group_than_erdosTuran`, `minSidonGroupSize_le_hughes_of_le`, `minWeightedTwoDesignSize_le_singer_tie`, `minWeightedTwoDesignSize_le_bose_tie`, and `minWeightedTwoDesignSize_le_spence_tie`) and the Section 4 lower bounds (`d^2 - d + 1 ≤ m(d)` and `d^2 + 1 ≤ m(d) + d`) are formalized for general `d`. The Section 4 remark regarding Cramér's conjecture (`main.tex:329-332`) is presented as a heuristic comment rather than a formal theorem.

## Module Structure

All modules reside under `Papers/arxiv_2501_14938/` in `namespace Papers.arxiv_2501_14938`:

- [`Papers/arxiv_2501_14938/Defs.lean`](Papers/arxiv_2501_14938/Defs.lean): Symmetric tensor projection `symmetricProj`, weighted `2`-designs (`IsWeightedTwoDesignOn`, `IsWeightedTwoDesign`, `minWeightedTwoDesignSize`), Pandey channel `pandeyChannel` (`IsCPTP`), entanglement breaking rank (`IsEntanglementBreakingWithRank`, `entanglementBreakingRank`), Bodmann--Haas vectors (`bodmannHaasVectors`), `Sym2` Sidon characterization, and `minSidonGroupSize`.
- [`Papers/arxiv_2501_14938/BodmannHaas.lean`](Papers/arxiv_2501_14938/BodmannHaas.lean): Theorem 7 via the matrix decomposition $P = \frac{1}{2}A + B$, $X = \frac{|G|}{|S|^2}(A + B)$, $E = B$; binary-powers Sidon nonemptiness witnesses; Corollary 8 (`n(d) ≤ m(d) + d`); Equation (1); and Section 4 lower bounds.
- [`Papers/arxiv_2501_14938/ZaunerBound.lean`](Papers/arxiv_2501_14938/ZaunerBound.lean): Frame-operator identity, weighted Welch sum-of-squares identity, Proposition 1 (`d^2 ≤ n(d)` with equality iff `Projectivization.ZaunerConjectureFor d`), and Proposition 3(a).
- [`Papers/arxiv_2501_14938/ChannelRank.lean`](Papers/arxiv_2501_14938/ChannelRank.lean): Equivalence `entanglementBreakingRank (pandeyChannel d) = minWeightedTwoDesignSize d` (`main.tex:54, 64`).
- [`Papers/arxiv_2501_14938/KnownConstructions.lean`](Papers/arxiv_2501_14938/KnownConstructions.lean): Proposition 3(b) (Roy--Scott) and Proposition 3(e) (Iverson--King--Mixon via Carathéodory's theorem on trace-one Hermitian operators over $\mathrm{Sym}^2(\mathbb{C}^d)$).
- [`Papers/arxiv_2501_14938/DenseSidon.lean`](Papers/arxiv_2501_14938/DenseSidon.lean): Proposition 9(a)–(e) (Erdős--Turán, Singer, literal Bose refutation + trace-`1` repair, Spence, Hughes) and the Erdős--Turán vs. Bose comparison (`main.tex:313`).
- [`Papers/arxiv_2501_14938/MainBounds.lean`](Papers/arxiv_2501_14938/MainBounds.lean): Entanglement breaking rank restatement of Proposition 1, Proposition 3(c)–(d) and unified summaries, subset monotonicity and Table 1 parameter-tie bounds, and Theorem 4 ($n(d) \le d^2 + O(d^{1.525})$).
- [Formalization Notes](#formalization-notes): Details of the statement discrepancy on Bose's Sidon set and its formal repair.

## Canonical Upstream Carriers Reused

- `TauCeti.symmetricTensors` (`TauCeti.LinearAlgebra.TensorProduct.Symmetric`), `Submodule.HasOrthogonalProjection` (`TauCeti.Analysis.InnerProductSpace.Projection.Completeness`), `Submodule.starProjection`, `InnerProductSpace.rankOne`, `TensorProduct.instInnerProductSpace`, `EuclideanSpace`.
- `Matrix.partialTraceRight`, `Matrix.PosSemidef.partialTraceRight` (`TauCeti.LinearAlgebra.Matrix.Trace.Partial`), `Matrix.PosSemidef.kronecker`.
- `Projectivization.ZaunerConjectureFor`, `Projectivization.zaunerConjectureFor_iff_exists_unitVectors`, `Projectivization.IsComplexEquiangularConfiguration.sum_norm_inner_pow_four` (`PaperLib.Geometry.SpherePacking.ComplexEquiangular`).
- `Set.IsAddSidon`, `Set.IsMulSidon`, `Finset.parabolaSidonFinset`, `Set.isAddSidon_parabolaSidon`, `Finset.card_mul_pred_add_one_le_card_of_isAddSidon` (`PaperLib.Combinatorics.Additive.Sidon`).
- `AddChar`, `AddChar.sum_char_star_mul_eq_ite` (`PaperLib.Analysis.Fourier.FiniteAbelian`).
- `FiniteField.trace_surjective`, `FiniteField.finrank_ker_trace`, `FiniteField.natCard_trace_fiber`, `FiniteField.algebraMap_trace_eq_sum_pow` (`PaperLib.FieldTheory.Finite.SubfieldLattice`), `GaloisField`.
- `PaperLib.Nat.exists_prime_Ioc_add_two_mul_rpow` (`PaperLib.NumberTheory.Sieve.ShortIntervalPrimes`, backed by the `@[megatheorem]` `PaperLib.Nat.baker_harman_pintz_short_interval_primes`).

## Formalization Notes

Source evaluated: `main.tex` (`arXiv:2501.14938v1`, John Jasper and Dustin G. Mixon, *Nearly tight weighted 2-designs in complex projective spaces of every dimension*, CC BY 4.0).

### 1. Statement Discrepancy (Repaired): Bose Sidon Set Trace Condition

- **Location**: Proposition 9, part (c) **Bose** (`main.tex:268-271`, `arXiv:2501.14938v1`).
- **Compiled source statement**: For a prime power $q$, $G = \mathbb{F}_{q^2}^\times$ and
  $$S = \{x \in \mathbb{F}_{q^2}^\times : \mathrm{tr}\, x = 0\}$$
  are reported as having parameters $(|G|, |S|) = (q^2 - 1, q)$ and forming a Sidon set in $G$.
- **Discrepancy**: For every quadratic extension $\mathbb{F}_{q^2}/\mathbb{F}_q$, the kernel $\ker(\mathrm{Tr}_{\mathbb{F}_{q^2}/\mathbb{F}_q})$ has cardinality $q$ in $\mathbb{F}_{q^2}$, and necessarily contains $0 \in \mathbb{F}_{q^2}$. Excluding $0$ to lie in $\mathbb{F}_{q^2}^\times$ leaves $q - 1$ elements rather than $q$. Moreover, for every prime power $q \ge 3$, the unit trace-zero set $S_0 = \{x \in \mathbb{F}_{q^2}^\times : \mathrm{Tr}_{\mathbb{F}_{q^2}/\mathbb{F}_q}(x) = 0\}$ is closed under scalar multiplication by $\mathbb{F}_q^\times$ and is not a multiplicative Sidon set in $\mathbb{F}_{q^2}^\times$:
  - if $\mathrm{char}(\mathbb{F}_q) \ne 2$, any $u \in S_0$ gives $-u \in S_0$ with $-u \ne u$ and $u \cdot u = (-u) \cdot (-u)$;
  - if $\mathrm{char}(\mathbb{F}_q) = 2$ (so $q \ge 4$), any $c \in \mathbb{F}_q^\times \setminus \{1\}$ and $u \in S_0$ give $cu, c^{-1}u \in S_0$ with $cu \ne u$ and $(cu)(c^{-1}u) = u \cdot u$.
  (At $q = 2$, $S_0$ is a singleton of cardinality $1 \ne 2$.)
- **Formal refutation (under standard Lean axioms)**: In `Papers/arxiv_2501_14938/DenseSidon.lean`:
  - `Papers.arxiv_2501_14938.boseZeroTraceSet` defines $\{x \in K^\times : \mathrm{Tr}_{K/F}(x) = 0\}$.
  - `Papers.arxiv_2501_14938.boseZeroTraceSet_card_eq_sub_one` proves $|S_0| = q - 1$.
  - `Papers.arxiv_2501_14938.boseZeroTraceSet_card_ne` proves $|S_0| \ne q$.
  - `Papers.arxiv_2501_14938.boseZeroTraceSet_not_isMulSidon` proves $\neg \mathrm{IsMulSidon}(S_0)$ for every quadratic finite-field extension with $q \ge 3$.
  - `Papers.arxiv_2501_14938.boseErratum_nonvacuity` exhibits a concrete non-vacuity witness at $q = 3$ ($F = \mathbb{Z}/3\mathbb{Z}$, $K = \mathbb{F}_9$).
- **Sharp repair and downstream restoration**: Replacing $\mathrm{tr}\,x = 0$ by the nonzero trace condition $\mathrm{tr}\,x = 1$ (corresponding to the affine trace-hyperplane Bose--Chowla construction, up to fixing a unit base element in $\mathbb{F}_{q^2}^\times$; note that for $\mathrm{tr}\,x = 1$ every fiber element is automatically nonzero) restores exact parameters $(q^2 - 1, q)$ and the multiplicative Sidon property in $\mathbb{F}_{q^2}^\times$ for every prime power $q$:
  - `Papers.arxiv_2501_14938.boseTraceOneSet` defines $\{x \in K^\times : \mathrm{Tr}_{K/F}(x) = 1\}$.
  - `Papers.arxiv_2501_14938.card_boseTraceOneSet` proves $|S_1| = q$.
  - `Papers.arxiv_2501_14938.isMulSidon_boseTraceOneSet` proves $\mathrm{IsMulSidon}(S_1)$ for every quadratic finite-field extension $K/F$ (including $\mathrm{char} = 2$).
  - All downstream claims — `Papers.arxiv_2501_14938.minSidonGroupSize_le_bose`, `Papers.arxiv_2501_14938.bose_card_lt_erdosTuran_card`, `Papers.arxiv_2501_14938.bose_exists_smaller_group_than_erdosTuran`, and `Papers.arxiv_2501_14938.minWeightedTwoDesignSize_le_sq_add_sub_one_of_isPrimePow` (Proposition 3(d)) — are proved unconditionally using `boseTraceOneSet`.
