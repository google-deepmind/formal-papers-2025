# Limit Profiles and Cutoff for the Burnside Process on Sylow Double Cosets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Michael Howes, *"Limit profiles and cutoff for the Burnside process on Sylow double cosets"* (`arXiv:2511.01058`, Journal of Theoretical Probability), placed entirely inside `namespace Papers.arxiv_2511_01058`.

## Formalization Notes

The notes below document cases where an assumption needed for a statement in `main.tex` (`arXiv:2511.01058`, DOI `10.1007/s10959-026-01488-3`) is omitted in the compiled source text, together with verified Lean 4 counterexamples on genuine objects satisfying the source's standing assumptions and the amended theorems.

### 1. Small-prime boundary ($p = 2, 3$) in the $k = 1$ eigendecomposition (Lemma B.2, Table 1, and Lemma B.3)

#### Source location

`main.tex` (`arXiv:2511.01058`):

- Section 5.1 (lines 722–723): summary of the four eigenvalues of $P$ and their multiplicities.
- Appendix B, Lemma B.2 and Table 1 (lines 1099–1142): eigendecomposition and multiplicity table for the $k = 1$ Sylow–Burnside matrix $P$ on $S_p$.
- Appendix B, Lemma B.3 (lines 1143–1184): spectral expansion of $P^t_\sigma$ (for both $|H\sigma H| = p$ and $|H\sigma H| = p^2$) using $\tilde{\psi} = \frac{1}{pn_1}\mathbf{1}_A - \frac{1}{p^2 n_2}\mathbf{1}_B$ (under the standing convention $t \ge 1$ from `main.tex:86`).

#### Note

Section 5.1 treats the $k = 1$ case for prime $p$ ($k = 1 < p$ holds for every prime $p \ge 2$). However, the eigendecomposition table (Table 1) and spectral expansion (Lemma B.3) omit the lower bound $p \ge 5$:

1. For $p = 2$ ($n_1 = 1$, $n_2 = 0$) and $p = 3$ ($n_1 = 2$, $n_2 = 0$), every Sylow $p$-double coset in $S_p$ has cardinality $p$, so $B = \emptyset$ and $n_2 = 0$. The denominators $n_2$ and $p^2 n_2$ in $\frac{1}{n_1}\mathbf{1}_A - \frac{1}{n_2}\mathbf{1}_B$ and $\tilde{\psi} = \frac{1}{pn_1}\mathbf{1}_A - \frac{1}{p^2 n_2}\mathbf{1}_B$ vanish (and under totalized division $1/0 = 0$, the vector $\frac{1}{n_1}\mathbf{1}_A$ is a nonzero $1$-eigenvector of $P$ rather than a $\lambda_3$-eigenvector).
2. At $p = 2$ and $p = 3$, $\lambda_3 = 1 - \frac{1}{p} - \frac{p-1}{p(p-2)!} = 0$, colliding with the eigenvalue $0$:
   - When $p = 2$, $P$ is the uniform $\frac{1}{2}$ matrix on $S_2$ ($|S_2| = 2$), which has eigenvalues $1$ (multiplicity $1$) and $0$ (multiplicity $1$), whereas Table 1 lists $1 - \frac{1}{2}$ with multiplicity $n_1 - 1 = 0$, $\lambda_3 = 0$ with multiplicity $1$, and $0$ with multiplicity $2! - 2 = 0$; in fact $\dim \ker(P) = 1 \neq 0$.
   - When $p = 3$, $P$ has rank $2$ on $S_3$ ($|S_3| = 6$) with eigenvalues $1$ (multiplicity $1$), $\frac{2}{3}$ (multiplicity $1$), and $0$ (multiplicity $4$), whereas Table 1 lists multiplicity $3! - 3 = 3$ for $0$ and separate multiplicity $1$ for $\lambda_3 = 0$; in fact $\dim \ker(P) = 4 \neq 3$.

Note that the final total-variation formula Eq. (22) (Lemma B.4; lines 724–729 and 1185–1191) nevertheless evaluates to the exact total-variation distance for $p = 2$ ($0$) and $p = 3$ ($\frac{1}{2}(2/3)^t$), because the $n_2 = 0$ factor eliminates the $\tilde{\psi}$ term on the $p$-element double cosets $A = S_p$.

#### Lean 4 counterexamples and amended statements

- **Verified counterexamples**:
  - `kOne_eigendecomp_two_counterexample` in [KOneExact.lean](Papers/arxiv_2511_01058/KOneExact.lean) proves for $p = 2$ and `P2 = sylowBlock 2 1` that `kOneCountLarge 2 = 0`, `largeFiberFinset P2 = ∅`, `kOneEigValThree 2 = 0`, `M *ᵥ kOneRightVecThree P2 = (1 : ℝ) • kOneRightVecThree P2` with `kOneRightVecThree P2 ≠ 0`, and `Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) = 1 ≠ 2! - 2`.
  - `kOne_eigendecomp_three_counterexample` in [KOneKernel.lean](Papers/arxiv_2511_01058/KOneKernel.lean) proves for $p = 3$ and `P3 = sylowBlock 3 1` that `kOneCountLarge 3 = 0`, `largeFiberFinset P3 = ∅`, `kOneEigValThree 3 = 0`, `M *ᵥ kOneRightVecThree P3 = (1 : ℝ) • kOneRightVecThree P3` with `kOneRightVecThree P3 ≠ 0`, and `Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) = 4 ≠ 3! - 3`.
- **Amended theorems**:
  - `eigenspace_sylowBurnsideMatrix_k_one`, `eigenspace_sylowBurnsideMatrix_transpose_k_one`, and `exists_conj_diagonal_sylowBurnsideMatrix_k_one` in [KOneEigenspaces.lean](Papers/arxiv_2511_01058/KOneEigenspaces.lean) establish the full right/left eigenspaces, multiplicities, and diagonalizability under the explicit hypothesis `5 ≤ p`.
  - `sylowBurnsideMatrix_pow_k_one_of_card_eq_p` and `sylowBurnsideMatrix_pow_k_one_of_card_eq_sq` in [KOneExact.lean](Papers/arxiv_2511_01058/KOneExact.lean) prove the two $P^t_\sigma$ spectral expansion formulas of Lemma B.3 under `5 ≤ p` (and `1 ≤ t`).
  - `tvDistVec_sylowBurnsideMatrix_k_one_eq` in [KOneExact.lean](Papers/arxiv_2511_01058/KOneExact.lean) proves Eq. (22) (Lemma B.4) unconditionally for **all** primes `p` (`p = 2`, `p = 3`, and `5 ≤ p`) and all `1 ≤ t`.

## Source & Attribution

- **Title**: *Limit profiles and cutoff for the Burnside process on Sylow double cosets*
- **Author(s)**: Michael Howes
- **Copyright**: Copyright © 2026 Michael Howes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01058 (`arXiv:2511.01058v1`); DOI: https://doi.org/10.1007/s10959-026-01488-3; Journal of Theoretical Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems and lemmas are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external axioms.

The formalization covers all mathematical definitions, combinatorial bijections, Markov-chain lumpability theorems, finite-time mixing bounds, asymptotic limit profiles, cutoff dichotomy, exact $k = 1$ spectral/total-variation analysis, and Section 7 open problems/conjectures from `main.tex` (Sections 1–7 and Appendices A–B), with the following explicit boundaries:

- **Empirical simulation plots (Section 5.2, Figure 1)**: The Monte Carlo simulation figures (`double_cosets_p_11.pdf` and `double_cosets_p_23.pdf`) generated from external Julia scripts are empirical plots and are outside the scope of this formalization.
- **Non-Abelian conjectures (Section 7, Conjecture 7.2, Conjecture 7.3)**: Both open conjectures for general $n \ge p^2$ are formalized as `Prop` predicates (`SylowLumpingNonAbelianConjecture` and `MostSylowDoubleCosetsLargeConjecture`); Remark 7.4(1) and Conjecture 7.2 are proved in the Abelian regime $k < p$ (`isStronglyLumpable_interConjTypeMap_abelian`).
- **Domain condition $p \ge 5$ in `k = 1` spectral decomposition (Section 5.1 & Appendix B)**: Lemma B.2 / Table 1 and Lemma B.3 require $p \ge 5$ (see `## Formalization Notes` for verified boundary counterexamples at $p = 2, 3$); the exact $k = 1$ total-variation formula Eq. (22) (Lemma B.4, `tvDistVec_sylowBurnsideMatrix_k_one_eq`) is proved for **all** primes $p$.

## Section-to-Module Mapping

| Source section / item | Module | Main declarations |
|:--- |:--- |:--- |
| §1, §2.2, Eqs. (12), (13), (14) | [SylowSubgroup.lean](Papers/arxiv_2511_01058/SylowSubgroup.lean) | `sylowBlockSubgroup`, `sylowBlockMulEquiv`, `sylowBlock`, `doubleCosetAction`, `stabilizerEquivInterConj`, `card_doubleCoset_mul_card_inter_conj` |
| §2.2, §3.1.1, Eq. (7), Algorithm 1 | [BlockConj.lean](Papers/arxiv_2511_01058/BlockConj.lean) | `blockConjSet`, `doubleCosetSizeLog`, `stabilizerEquivBlockConjFun`, `card_doubleCoset_sylowBlockSubgroup`, `card_doubleCoset_sylow_eq_pow`, `exists_doubleCosetSizeLog_eq` |
| §3.1.2, Eqs. (18), (15), Algorithm 2 | [SylowFixedBy.lean](Papers/arxiv_2511_01058/SylowFixedBy.lean) | `cycleSupportCount`, `cycleSupportCount_eq_of_nonempty_fixedBy`, `fixedByEquiv`, `card_fixedBy_sylowBlockSubgroup`, `doubleCosetSizeLog_fixedByEquiv` |
| §2.2, Theorem 2.1, Eq. (11) | [DoubleCosetCount.lean](Papers/arxiv_2511_01058/DoubleCosetCount.lean) | `doubleCosetCount`, `totalDoubleCosetCount`, `doubleCosetCount_eq_numCosets`, `sylow_doubleCosetCount_eq_numCosets` |
| §2.2, App. A, Lemmas A.1–A.3, Theorem 2.2, Proposition 2.3 | [DoubleCosetBounds.lean](Papers/arxiv_2511_01058/DoubleCosetBounds.lean) | `doubleCosetCount_le`, `doubleCosetCount_top_bounds`, `doubleCosetCount_le_of_lt`, `doubleCosetCount_div_top_le`, `doubleCosetCount_top_div_total_bounds`, `sylow_doubleCosetCount_top_div_total_bounds` |
| §4.1, Eq. (19), Lemma 4.5 | [BinomialApprox.lean](Papers/arxiv_2511_01058/BinomialApprox.lean) | `maxCosetLogIcc`, `binomialAbsorbingMatrix`, `binomialAbsorbingMatrix_pow_apply`, `tvDistVec_binomialAbsorbingMatrix_pow_eq` |
| §4.2, Lemma 4.6 | [LimitAsymptotics.lean](Papers/arxiv_2511_01058/LimitAsymptotics.lean) | `tendsto_geomMax_fixed`, `tendsto_geomMax_diverging`, `tendsto_burnsideError_linear`, `tendsto_burnsideError_cutoff` |
| §1, §2.1, Eqs. (1), (10) | [SylowBurnsideChain.lean](Papers/arxiv_2511_01058/SylowBurnsideChain.lean) | `sylowBurnsideMatrix`, `sylowBurnsideStatDist`, `isStochasticMatrix_sylowBurnsideMatrix`, `isStationaryMeasure_sylowBurnsideMatrix`, `maxTvDist_sylowBurnsideMatrix_sylow_eq` |
| §1.2.1, §3.2, Lemmas 3.1–3.2, Theorem 1.6, Eqs. (8), (9) | [LumpedChain.lean](Papers/arxiv_2511_01058/LumpedChain.lean) | `prob_inter_conj_cycleSupportCount`, `prob_fixedBy_doubleCosetSizeLog`, `sylowLumpedMatrix`, `sylowLumpedStatDist`, `isStronglyLumpable_sylowBurnsideMatrix`, `isStronglyLumpable_sylowBurnsideMatrix_sylow` |
| §4.1, Lemmas 4.1–4.2 | [FiberComparison.lean](Papers/arxiv_2511_01058/FiberComparison.lean) | `sylowBurnsideMatrix_pow_cond_top_eq`, `sylowBurnsideStatDist_cond_top_eq`, `tvDistVec_lumped_le_sylow`, `tvDistVec_sylow_le_lumped_add`, `maxTvDist_sylow_le_lumped_add` |
| §1.1, §4.1, Lemmas 4.3–4.4, Theorem 1.3, Eqs. (5), (6) | [MixingBounds.lean](Papers/arxiv_2511_01058/MixingBounds.lean) | `tvDistVec_sylowLumpedMatrix_pow_binomialAbsorbingMatrix_pow_le`, `tvDistVec_sylowLumpedStatDist_single_le`, `abs_tvDistVec_sylow_pow_sub_le`, `abs_maxTvDist_sylow_pow_sub_le`, `maxTvDist_sylow_mul_le_pow`, `burnsideError_eleven_lt` |
| §1, §4.2, Theorem 1.1, Eqs. (3), (4), Remark 1.2(2), Remark 1.4(3) | [LimitProfile.lean](Papers/arxiv_2511_01058/LimitProfile.lean) | `tendsto_maxTvDist_sylow_fixed`, `tendsto_maxTvDist_sylow_cutoff`, `hasCutoff_sylowBurnside`, `not_exists_hasCutoff_sylowBurnside_fixed`, `tendsto_tvDistVec_sylow_fixed`, `tendsto_tvDistVec_sylow_cutoff` |
| §7 (coset-monotonicity question), Remark 7.4(1), Conjectures 7.2–7.3 | [NonAbelianExtensions.lean](Papers/arxiv_2511_01058/NonAbelianExtensions.lean) | `IsCosetMonotoneKernel`, `liftedBinomialKernel`, `isCosetMonotoneKernel_liftedBinomialKernel`, `SubgroupConjType`, `isStronglyLumpable_interConjTypeMap_abelian`, `SylowLumpingNonAbelianConjecture`, `MostSylowDoubleCosetsLargeConjecture` |
| §5.1, App. B, Lemma B.1 | [KOneKernel.lean](Papers/arxiv_2511_01058/KOneKernel.lean) | `kOneCountSmall`, `kOneCountLarge`, `sylowBurnsideMatrix_k_one_eq`, `kOneEigValTwo`, `kOneEigValThree`, `kOne_eigendecomp_three_counterexample` |
| §5.1, App. B, Lemma B.2, Table 1 | [KOneEigenspaces.lean](Papers/arxiv_2511_01058/KOneEigenspaces.lean) | `kOneEigSpaceTwo`, `kOneEigSpaceZero`, `eigenspace_sylowBurnsideMatrix_k_one`, `eigenspace_sylowBurnsideMatrix_transpose_k_one`, `exists_conj_diagonal_sylowBurnsideMatrix_k_one` |
| §5.1, App. B, Lemmas B.3–B.4, Eq. (22) | [KOneExact.lean](Papers/arxiv_2511_01058/KOneExact.lean) | `sylowBurnsideMatrix_pow_k_one_of_card_eq_p`, `sylowBurnsideMatrix_pow_k_one_of_card_eq_sq`, `tvDistVec_sylowBurnsideMatrix_k_one_eq`, `kOne_eigendecomp_two_counterexample` |

## Upstream Carriers

The formalization states its definitions and theorems directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Symmetric groups, Sylow subgroups, and double cosets**: `Equiv.Perm (Fin (p * k))`, `Sylow p G`, `DoubleCoset.doubleCoset`, `DoubleCoset.Quotient`, `DoubleCoset.quotToDoubleCoset`, and symmetric-group wreath-product `p`-adic valuation results.
- **Finite Markov chains, lumpability, and cutoff**: `ProbabilityTheory.burnsideMatrix`, `ProbabilityTheory.orbitUniformDist`, `ProbabilityTheory.tvDistVec`, `ProbabilityTheory.IsStochasticMatrix`, `ProbabilityTheory.IsReversibleMeasure`, `ProbabilityTheory.IsStationaryMeasure`, `Matrix.maxTvDist`, `ProbabilityTheory.IsStronglyLumpable`, `ProbabilityTheory.lumpedMatrix`, `ProbabilityTheory.lumpedDist`, and `ProbabilityTheory.HasCutoff`.
- **Linear algebra**: `Module.End.eigenspace`, `Module.End.IsSemisimple`, and direct-sum rank additivity.

## Verification

Build and check the full paper target:

```bash
lake build
lake exe axioms --module Papers.arxiv_2511_01058
```
