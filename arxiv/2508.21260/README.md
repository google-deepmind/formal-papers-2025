# Remarks on Stochastic Cloning and Delayed-State Filtering

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tara Mina, Lindsey Marinello, and John Christian, *"Remarks on stochastic cloning and delayed-state filtering"*, `arXiv:2508.21260v2` (2026). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

All items below concern compiled LaTeX equations and tables in Tara Mina, Lindsey Marinello, and John Christian, *"Remarks on stochastic cloning and delayed-state filtering"*, `arXiv:2508.21260v2`. Each discrepancy is minor and repairable while preserving all main equivalence, optimality, sparse-reduction, and asymptotic results. Counterexamples under the paper's full standing assumptions are proved under standard Lean axioms in `Papers.arxiv_2508_21260.Errata`.

### 1. Section 11 Appendix: Extra Transpose on $\mathcal{M}_k$

- **Source location**: `sections/11_appendix.tex:102,108,123,132,148,153` (`arXiv:2508.21260v2`).
- **Source text**: Line 102 writes $(\mathcal{H}_k P_k^- - \mathcal{N}_k) = \mathcal{M}_k^\top$, and lines 108, 123, 132, 148, and 153 write $P_k^+ = P_k^- - \mathcal{K}_k^\rightarrow \mathcal{M}_k^\top$.
- **Mathematical note**: Since $\mathcal{H}_k, \mathcal{N}_k, \mathcal{M}_k \in \mathbb{R}^{m \times n}$ and $\mathcal{K}_k^\rightarrow \in \mathbb{R}^{n \times m}$, the transpose on $\mathcal{M}_k$ produces incompatible matrix dimensions ($m \times n$ vs. $n \times m$, and $(n \times m)(n \times m)$) whenever $m \ne n$, and fails even when $m = n$. The exact identities without the transpose are $\mathcal{H}_k P_k^- - \mathcal{N}_k = \mathcal{M}_k$ and $P_k^+ = P_k^- - \mathcal{K}_k^\rightarrow \mathcal{M}_k$, matching Eq. (44) of Section 6 (`eq:fwdDSKFStateUpdateCov_final`).
- **Lean repair & counterexample**:
  - Amended theorems in `Papers.arxiv_2508_21260.Equivalence`: `bwdH_mul_predCov_sub_bwdN_eq_fwdM`, `bwdCovUpdate_eq_fwdCovUpdate`, and `bwdCovUpdate_predCov_eq_fwdCovUpdate`.
  - Standing-hypothesis counterexample in `Papers.arxiv_2508_21260.Errata`: `appendix_transpose_counterexample_fin_two` constructs coupled positive-definite $(P_0, Q, R)$ and invertible $(\Phi, \Phi^{-1})$ on `Fin 2` where both transposed identities fail (and $P_k^- - \mathcal{K}_k^\rightarrow \mathcal{M}_k^\top$ is not even symmetric), while the un-transposed forms hold.

### 2. Section 8: Sparse Prior-State Notation and Row-vs.-Column Statement

- **Source location**: `sections/8_fewerClonedStates.tex:20,39,46,68` (`arXiv:2508.21260v2`).
- **Source text & mathematical notes**:
  1. **Cross-covariance matrix order (`sections/8_fewerClonedStates.tex:39`)**: Defines $P_j^{(:,\ell)} \triangleq \Pi_\ell P_j^+ \in \mathbb{R}^{n \times \ell}$. Since $\Pi_\ell \in \mathbb{R}^{\ell \times n}$ and $P_j^+ \in \mathbb{R}^{n \times n}$, the product $\Pi_\ell P_j^+$ lies in $\mathbb{R}^{\ell \times n}$; the $n \times \ell$ cross-covariance $\mathrm{Cov}(\delta\hat{x}_j^+, \Pi_\ell \delta\hat{x}_j^+)$ matching Eqs. (64) and (69) is $P_j^+ \Pi_\ell^\top \in \mathbb{R}^{n \times \ell}$.
  2. **Augmented measurement codomain (`sections/8_fewerClonedStates.tex:46`)**: Writes $\bar{H}_{a,k} \triangleq [H_{j,k}^{(\ell)} \ \ H_{k,k}] \in \mathbb{R}^{m \times \ell}$. Because $H_{j,k}^{(\ell)} \in \mathbb{R}^{m \times \ell}$ and $H_{k,k} \in \mathbb{R}^{m \times n}$, the concatenated matrix lies in $\mathbb{R}^{m \times (\ell + n)}$.
  3. **Vanishing rows vs. columns (`sections/8_fewerClonedStates.tex:20,68`)**: States that in the $\ell$-prior-state setting the last $n - \ell$ *rows* of $H_{j,k}$ (or multiple all-zero rows) become zero. Because $H_{j,k} = H_{j,k}^{(\ell)} \Pi_\ell$ right-multiplies by $\Pi_\ell = [I_\ell \ \ 0]$, the exact characterization is vanishing of the last $n - \ell$ *columns* of $H_{j,k}$.
- **Lean repairs & counterexamples**:
  - Amended definitions and characterizations in `Papers.arxiv_2508_21260.Sparse`: `sparseColCov` ($P_j^+ \Pi_\ell^\top$), `sparseScAugMeasMat` ($\mathbb{R}^{m \times (\ell + n)}$), `mul_sparseProj_iff_zero_right`, `exists_mul_sparseProj_nonzero_last_row`, and `exists_zero_last_row_not_mul_sparseProj`.
  - Standing-hypothesis verifications and counterexamples in `Papers.arxiv_2508_21260.Errata`: `vecCov_cross_sparseProj`, `sparseColCov_eq_transpose_proj_mul`, `sparseColCov_proj_mul_ne`, `sparseScAugMeasMat_col_card`, and `sparse_row_vs_col_filter_counterexample_fin_two` (showing on coupled PD `Fin 2` filters that zero last column preserves `fwdCovUpdate` even with a nonzero last row, whereas zero last row breaks both factorization and `fwdCovUpdate`).

### 3. Section 9: Printed Polynomials in Tables 1 and 2

- **Source location**: `sections/9_computationsMemory.tex:166,170,271-273` (`arXiv:2508.21260v2`).
- **Source text & mathematical notes**:
  1. **Table 1 SC `# Adds` and `Total Flops` (`sections/9_computationsMemory.tex:166,170`)**: Prints `- 2n^2 + n` in the stochastic cloning covariance `# Adds` and `Total Flops` cells. Counting dense operations across the SC covariance update $(U - K \breve{H}) \breve{P}^- (U - K \breve{H})^\top + K R K^\top$ (with diagonal $U - K\breve{H}$ subtraction, matching the paper's own backward-DSKF `- 3n^2 + n` count) yields `- 3n^2 + n`, so the printed Table 1 SC entries exceed the step-wise operation count by $n^2$. Both `exactScTotalFlops` and `printedScTotalFlops` satisfy the Fig. 1 inequality (`fwdTotalFlops < ·`) and the Eq. (84) asymptotic bound.
  2. **Table 2 SC `Total` memory (`sections/9_computationsMemory.tex:271-273`)**: Defines `\scTotmemThree` as `+ 1` at line 212, but renders only `\scTotmemOne` and `\scTotmemTwo` in the `Total` row of Table 2, omitting `+ 1` relative to the column sum `scGainMem + scStateMem + scCovMem`. All Fig. 2 comparison inequalities (`fwdTotalMem_lt_printedScTotalMem`, `fwdTotalMem_lt_exactScTotalMem`, `exactScTotalMem_lt_fwdTotalMem`, `printedScTotalMem_lt_fwdTotalMem`) and Eq. (87) asymptotic bounds hold for both the printed and exact totals.
- **Lean proofs & discrepancy bounds**: `scCovAddsSeq_eq`, `scTotalFlopsSeq_eq`, `printedScCovAdds_sub_exactScCovAdds`, `printedScTotalFlops_sub_exactScTotalFlops`, `scTotalMemSeq_eq`, and `exactScTotalMem_sub_printedScTotalMem` in `Papers.arxiv_2508_21260.Complexity`, together with `table1_scCovAdds_lt_printed`, `table1_scTotalFlops_lt_printed`, and `table2_printedScTotalMem_lt_exact` in `Papers.arxiv_2508_21260.Errata`.

## Source & Attribution

- **Title**: *Remarks on stochastic cloning and delayed-state filtering*
- **Author(s)**: Tara Mina, Lindsey Marinello, John Christian
- **Copyright**: Copyright © 2026 Tara Mina, Lindsey Marinello, John Christian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21260 (`arXiv:2508.21260v2`); arXiv cs.RO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Dependencies

- **Formalization scope**: Covers every mathematical model, operator, derivation, conditional-independence theorem, equivalence theorem, sparse prior-state reduction, operation/memory polynomial, comparison inequality, and asymptotic bound across Sections 3–9 and the Section 11 Appendix of `arXiv:2508.21260v2` (with minor typographical discrepancies in Sections 8, 9, and 11 repaired and documented in [Formalization Notes](#formalization-notes)). Sections 1–2 and 10 are historical/expository overview; Figs. 1–2 (`arith_all.png`, `mem_all.png`) visualize the algebraic flop and memory bounds proved in `Complexity.lean`.
- **Axioms**: Every theorem across the paper modules and upstream filtering modules compiles strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Upstream canonical foundations**: Reuses `PaperLib.Probability.Filtering.KalmanRecursion` for linear-Gaussian trajectory/realization models (`stateTrajectory`, `IsSecondOrderRealization`, `IsGaussianRealization`) and standard Kalman operators, `PaperLib.Probability.Filtering.CorrelatedNoiseKalman` for correlated-noise Kalman optimality and Fréchet trace calculus (`quadGainLoss`, `kalmanCorrFilterGain`, `kalmanCorrJosephCov`), and `Mathlib` / `TauCeti` conditional independence (`CondIndepFun`).

## Module Map

| Module | Source Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2508_21260` (`Papers/arxiv_2508_21260.lean`) | Umbrella | Re-exports all paper modules under `namespace Papers.arxiv_2508_21260` |
| `Papers.arxiv_2508_21260.Defs` | Sections 3–7 | Operators (`predState`, `predCov`, `scAug*`, `fwd*`, `bwd*`) and sequential recursions (`scSeq*`, `fwdDskfSeq*`, `bwdDskfSeq*`) |
| `Papers.arxiv_2508_21260.MarkovAndSC` | Sections 3–5 | Second-order KF moments & `KalmanRecursion` equivalence, Markov/HMM theorems, `delayed_meas_not_hmm_fin_two`, `scAugState_markov`, `scAugMeas_hmm`, SC positivity & submatrix extraction |
| `Papers.arxiv_2508_21260.DSKF` | Section 6 | Bidirectional innovations, forward & backward DSKF covariance derivations, reduction to `CorrelatedNoiseKalman`, Loewner/trace/Fréchet optimality, and `Hprev = 0` traditional KF recovery |
| `Papers.arxiv_2508_21260.Equivalence` | Section 7 & Appendix | Single-step and inductive multi-step equivalence of SC, forward DSKF, and backward DSKF (`scSeq*`, `fwdDskfSeq*`, `bwdDskfSeq*`), plus the non-degenerate `Fin 2` witness `exists_coupled_fin_two_filter_realization` |
| `Papers.arxiv_2508_21260.Sparse` | Section 8 | Canonical projection `sparseProj`, column-vanishing factorization `mul_sparseProj_iff_zero_right`, positivity, and reduced SC/forward/backward DSKF equivalences |
| `Papers.arxiv_2508_21260.Complexity` | Section 9 | Exact step-sequence flop and float-memory counts matching Tables 1–2, exact vs. printed SC count comparisons, Figs. 1–2 inequality regimes, and Eqs. (84)–(89) `IsBigO` scaling |
| `Papers.arxiv_2508_21260.Errata` | Sections 8, 9, Appendix | Standing-hypothesis counterexamples and discrepancy bounds verifying all items in `## Formalization Notes` |
