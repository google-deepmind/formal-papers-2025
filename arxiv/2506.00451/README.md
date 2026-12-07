# A Formula for Connected Bosonic $n$-Point Functions for the BKP Hierarchy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record claims in Xuhui Zhang and Jian Zhou, *A Formula for Connected Bosonic $n$-Point Functions for the BKP Hierarchy* (`arXiv:2506.00451v1`, `Zhang_Type_B.tex`) that do not hold as stated under the paper's standing assumptions, together with Lean 4 counterexamples over `ℚ` and proved repairs in [`TheoremEQ.lean`](Papers/arxiv_2506_00451/TheoremEQ.lean).

### 1. Missing $z_1 \cdots z_n$ factor in Theorem 1.2 / Theorem 4.2

- **Compiled location**: `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Section 1 (Theorem 1.2, lines 226–234, displayed equation lines 229–232) and Section 4 restatement (Theorem 4.2, lines 693–701, displayed equation lines 696–700).
- **Issue**: Both statements write
  $$\sum_{\substack{\sigma:\,n\text{-cycles}\\\epsilon_2,\ldots,\epsilon_n \in \{\pm 1\}}} (-\epsilon_2\cdots\epsilon_n) \prod_{i=1}^n \xi\bigl(\epsilon_{\sigma^{i-1}(1)} z_{\sigma^{i-1}(1)},\, -\epsilon_{\sigma^i(1)} z_{\sigma^i(1)}\bigr) = \frac{(-1)^{n-1}}{2^{n+1}} \sum_{\substack{\sigma:\,n\text{-cycles}\\\epsilon_1,\ldots,\epsilon_n \in \{\pm 1\}}} \prod_{i=1}^n \hat{A}^{KP}\bigl(\epsilon_{\sigma^{i-1}(1)} z_{\sigma^{i-1}(1)},\, \epsilon_{\sigma^i(1)} z_{\sigma^i(1)}\bigr),$$
  omitting the overall factor $z_1 \cdots z_n$ on the right-hand side. Note that the paper itself includes $z_1 \cdots z_n$ in the 1-point identity (line 572) and in line 580 of (4.2), matching the homogeneity difference between the two generating series (`nPointSeriesOddShift` vs. `nPointSeriesOdd`).
- **Counterexamples**:
  1. `thm_EQ_unmultiplied_counterexample_vacuum_two`: at `K = ℚ`, `n = 2`, and `aBKP = 0` (`skew-symmetric`), the left-hand side `wyCycleSum ℚ 0 2` equals `(zVar ℚ 2 0 * zVar ℚ 2 1) * bkpTwoPtCorrection ℚ`, whereas the un-multiplied right-hand side equals `bkpTwoPtCorrection ℚ ≠ 0`, and `zVar ℚ 2 0 * zVar ℚ 2 1 ≠ 1` in the field `LSeries ℚ 2`.
  2. `thm_EQ_unmultiplied_counterexample_one`: at `K = ℚ`, `n = 1`, and skew-symmetric `errataTestCoord` (`a_{1,0} = 1`, `a_{0,1} = -1`, else `0`), `(wyCycleSum ℚ errataTestCoord 1).coeff (toLex (Finsupp.single 0 1)) = -1 ≠ 0`, contradicting `(zVar ℚ 1 0 - 1) * wyCycleSum ℚ errataTestCoord 1 = 0`.
- **Formalized statement**: Restoring `(∏ k : Fin n, zVar K n k)` on the right-hand side makes the identity hold for every field `K` of characteristic `0`, every skew-symmetric `aBKP`, and every `n ≥ 1` (`thm_EQ`, with `n = 1` specialization `thm_EQ_one_point`, yielding Wang–Yang's formula `thm_NPFBKP1`).

### 2. Dropped $(-1)^n$ sign and extraneous $\prod_{k=1}^n \epsilon_k$ in (4.2) line 581

- **Compiled location**: `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Section 4, (4.2) line 581 (`originalLine581RHS`).
- **Issue**: Line 581 rewrites the right-hand side of line 580 as
  $$-\frac{1}{2^{n+1}} \sum_{\substack{\sigma:\,n\text{-cycles}\\\epsilon_1,\ldots,\epsilon_n \in \{\pm 1\}}} \prod_{i=1}^n \Bigl(\epsilon_{\sigma^i(1)} z_{\sigma^i(1)} \hat{A}^{KP}\bigl(\epsilon_{\sigma^{i-1}(1)} z_{\sigma^{i-1}(1)},\, \epsilon_{\sigma^i(1)} z_{\sigma^i(1)}\bigr)\Bigr),$$
  which omits the factor $(-1)^n$ relative to $(-1)^{n-1}$ and multiplies each $(\epsilon_1,\ldots,\epsilon_n)$-summand by $\prod_{k=1}^n \epsilon_k$.
- **Counterexamples**:
  1. `original_line581_counterexample_vacuum_two`: at `K = ℚ`, `n = 2`, and `aBKP = 0`, `originalLine581RHS ℚ 0 2` equals `z_0^2 z_1^2 / (z_0^2 - z_1^2)^2`, whereas `wyCycleSum ℚ 0 2` equals `z_0 z_1 (z_0^2 + z_1^2) / (2 (z_0^2 - z_1^2)^2)`; after clearing `2 (z_0^2 - z_1^2)^2`, their coefficients at `toLex (Finsupp.single 0 (-3) + Finsupp.single 1 (-1))` are `0` and `1` respectively.
  2. `original_line581_counterexample_one`: at `K = ℚ`, `n = 1`, and `errataTestCoord`, `originalLine581RHS ℚ errataTestCoord 1 = 0`, whereas `(wyCycleSum ℚ errataTestCoord 1).coeff (toLex (Finsupp.single 0 1)) = -1`.
- **Formalized statement**: Retaining the line-580 expression `((-1 : K) ^ (n - 1) / (2 ^ (n + 1) : K)) • ((∏ k : Fin n, zVar K n k) * kpDoubledCycleSum K aBKP n)` gives `thm_EQ`.

## Source & Attribution

- **Title**: *A Formula for Connected Bosonic \(n\)-Point Functions for the BKP Hierarchy*
- **Author(s)**: Xuhui Zhang, Jian Zhou
- **Copyright**: Copyright © 2025 Xuhui Zhang, Jian Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.00451 (`arXiv:2506.00451v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes every compiled definition, construction, lemma, proposition, theorem, and proof in Xuhui Zhang and Jian Zhou, *A Formula for Connected Bosonic $n$-Point Functions for the BKP Hierarchy* (`arXiv:2506.00451v1`, `Zhang_Type_B.tex`, 1,089 compiled lines, 0 figures). All declarations reside strictly inside `namespace Papers.arxiv_2506_00451`, build over canonical shared carriers (`PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.FermionFock`, `PaperLib.RingTheory.MvPowerSeries.ExpLog`, `HahnSeries (Lex (Fin n →₀ ℤ)) K`, and `Equiv.Perm (Fin n)`), and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external `megatheorem` axioms, and zero unproved hypotheses.

## Module Map

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2506.00451.lean` | Root export | Exports all ten submodules below. |
| [`Defs.lean`](Papers/arxiv_2506_00451/Defs.lean) | §§1–4 | `psi`, `psiStar`, `phi`, `phiHat`, `hamiltonianB`, `tauKP`, `tauBKP`, `tauKPDoubled`, `affKPOfBKP`, `oddRestrict`, `LSeries`, `zVar`, `genSeriesKP`, `genSeriesBKP`, `hatAKP`, `hatABKP`, `xiBKP`, `IsFullCycle`, `SnPrime`, `cycleOfSnPrimeEquiv`, `nPointSeries`, `nPointSeriesOdd`, `avgE`, `avgO`, `avgOTilde`. |
| [`FockTau.lean`](Papers/arxiv_2506_00451/FockTau.lean) | §§2.1–2.2 | `mayaDeg_insertSite`, `phi_mul_phi_add`, `phiHat_mul_phiHat_add`, `phi_mul_phiHat_add`, `tauKP_cutoff_eq`, `tauBKP_cutoff_eq`, `tauKPDoubled_cutoff_eq`. |
| [`FockDoubling.lean`](Papers/arxiv_2506_00451/FockDoubling.lean) | §§2.2, 3 | `fermJ_eq_hamiltonianB_add_hamiltonianBHat`, `oddRestrict_tauKPDoubled`, `oddRestrict_logTauKPDoubled` (DJKM82), `tauKP_affKPOfBKP`, `oddRestrict_tauKP_affKPOfBKP` (Glauber). |
| [`KPnPoint.lean`](Papers/arxiv_2506_00451/KPnPoint.lean) | §§2.1, 2.3 | `akpTrunc_pow_succ_eq_zero`, `expTrunc_neg_mul_expTrunc`, `psiTilde`, `psiStarTilde`, `det_submatrix_eq_sum_finpartition`, `constantCoeff_iterPderiv_tauKP`. |
| [`KPCorrelators.lean`](Papers/arxiv_2506_00451/KPCorrelators.lean) | §2.3 | `vacuumPairing_prod_psiTilde_mul_psiStarTilde`, `thm_nPFKP2`, `thm_nPFKP2_all` (Zhou's KP $n$-point theorem). |
| [`CombinatorialLemma.lean`](Papers/arxiv_2506_00451/CombinatorialLemma.lean) | §1 & App. A | `fComb`, `gComb`, `OffDiagCompat`, `lemma_GEQ_abstract` (inductive proof of $W = 2^k Z$). |
| [`CombinatorialInst.lean`](Papers/arxiv_2506_00451/CombinatorialInst.lean) | §§1, 4 | `s0BKP`, `sBKP`, `t0BKP`, `fKernelLSeries`, `gKernelLSeries`, `lemma_GEQ`, `lemma_GNCi`, `lemma_GEQ_zVar`, `lemma_GEQ_bkp`. |
| [`BKPComputation.lean`](Papers/arxiv_2506_00451/BKPComputation.lean) | §§1, 3 | `nPointSeriesOdd_logTauBKP_eq_half`, `avgE_eq_sum_signEval`, `avgE_nPointSeries`, `avgE_kpTwoPtCorrection`, `thm_CNPFBKP_part1`, `thm_CNPFBKP_part3`, `pderiv_two_rescale_half`, `constantCoeff_pderiv_two_rescale_half`. |
| [`Equivalence.lean`](Papers/arxiv_2506_00451/Equivalence.lean) | §§1, 4 | `genSeriesBKP_eq_quarter_sub` (Theorem 3.1 (2)), `genSeriesBKP_one_point`, `genSeriesBKP_eq_skew_split`, `neg_four_smul_xiBKP_eq_fKernelLSeries`, `zVar_mul_hatAKP_eq_gKernelLSeries`. |
| [`TheoremEQ.lean`](Papers/arxiv_2506_00451/TheoremEQ.lean) | §§1, 4 | `avgO_eq_sum_signs`, `avgOTilde_eq_sum_signs`, `wySnTerm_rev`, `wyLHS_eq_neg_swap_first`, `avgO_wySum_eq_two_mul_avgOTilde`, `eq_st`, `eq_tO_O`, repaired `thm_EQ`, `thm_EQ_one_point`, bundled `thm_CNPFBKP`, `thm_NPFBKP1`, and `ℚ` counterexamples. |

## Verification & Scope

- **Axioms**: Every theorem in `Papers.arxiv_2506_00451` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: Two typographical omissions/sign discrepancies in `arXiv:2506.00451v1` (Theorem 1.2 / Theorem 4.2 missing the factor $z_1 \cdots z_n$ and (4.2) line 581 dropping $(-1)^n$ and inserting $\prod_{k=1}^n \epsilon_k$) are formally refuted over `ℚ` and proved in amended form; see [`## Formalization Notes`](#formalization-notes).
