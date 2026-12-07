# Capacity of MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matteo Nerini and Bruno Clerckx, *Capacity of MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)* (`arXiv:2506.05983v1`).

## Formalization Notes

Reference: Matteo Nerini and Bruno Clerckx, *Capacity of MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)*, `arXiv:2506.05983v1` (`main.tex`).

### 1. Relaxed Precoder Norm Constraint in Section IV-C, Eqs. (47)–(49)

- **Compiled location**: `main.tex`, Section IV-C, lines 476–501 (`\label{eq:prob4-ini}`–`\label{eq:prob4-fin}`).
- **Note**: Line 476 observes that because $\bar{\mathbf{F}} = [\boldsymbol{\Theta}_F]_{N_S+\mathcal{N}_T,\mathcal{N}_S}$ is a block of a unitary matrix $\boldsymbol{\Theta}_F$, each of its $N_S$ columns has $\ell_2$-norm at most $1$, which implies $\|\bar{\mathbf{F}}\|_F^2 \le N_S$. However, Eqs. (47)–(49) (lines 478–484) retain only the aggregate Frobenius constraint $\|\bar{\mathbf{F}}\|_F^2 \le N_S$ while dropping the per-column bound $\|[\bar{\mathbf{F}}]_{:,s}\|^2 \le 1$, and lines 485–501 state that $\bar{\mathbf{F}}^\star = \bar{\mathbf{V}}$ with water-filling power allocation $p_s^\star$ is globally optimal for Eqs. (47)–(49) with optimal value $C = \sum_{s=1}^{N_S} \log_2(1 + P_T p_s^\star \lambda_s / (4\sigma^2))$.
- **Counterexample**: For $N_R = N_T = N_S = 2$, $\mathbf{H} = \mathbf{I}_2$, $P_T = 4$, and $\sigma^2 = 1$, water-filling gives $p_1^\star = p_2^\star = 1/2$ and $C = \log_2(9/4)$. Under the Frobenius-only constraint $\|\bar{\mathbf{F}}\|_F^2 \le 2$ without per-column norm bounds, choosing
  $$\bar{\mathbf{F}} = \begin{bmatrix} 1 & 0 \\ 1 & 0 \end{bmatrix}, \qquad \mathbf{p} = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$$
  satisfies $\|\bar{\mathbf{F}}\|_F^2 = 2 \le N_S$ and $p_1 + p_2 = 1$, while concentrating all Frobenius norm on the active stream and achieving objective value $\log_2 3 > \log_2(9/4) = C$.
  - Formalized in `Papers/arxiv_2506_05983/RateUpperBound.lean` as `Papers.arxiv_2506_05983.relaxedProblem_frobeniusOnly_counterexample`.
- **Formalization**: Retaining the per-column unit $\ell_2$-norm bound $\|[\bar{\mathbf{F}}]_{:,s}\|^2 \le 1$ established in line 476 (proved for any unitary scattering matrix $\boldsymbol{\Theta}_F$ in `colNormSq_txPrecoderOfScattering_le`) yields the power-weighted norm bound $\sum_{s=1}^{N_S} p_s \|[\bar{\mathbf{F}}]_{:,s}\|^2 \le \sum_{s=1}^{N_S} p_s = 1$. Under this condition, $\bar{\mathbf{F}}^\star = \bar{\mathbf{V}}$ with water-filling $p_s^\star$ is globally optimal with value $C$.
  - Formalized in `Papers/arxiv_2506_05983/RateUpperBound.lean` as `Papers.arxiv_2506_05983.relaxedObjective_le_milacCapacity` (and `logDet_precoder_le_milacCapacity`).

### 2. Minor Notational Typos in Prose

- **Section V-A, lines 522–523 and 610**: The submatrix subscript of $\boldsymbol{\Theta}_F \in \mathbb{C}^{(N_S+N_T)\times(N_S+N_T)}$ is printed as $[\boldsymbol{\Theta}_F]_{N_R+\mathcal{N}_S,\mathcal{N}_R}$ instead of $[\boldsymbol{\Theta}_F]_{N_S+\mathcal{N}_T,\mathcal{N}_S}$ (as written in Eqs. (4), (31), (37), and (44)).
- **Section V-A, lines 562 and 596**: The dimension of $\mathbf{X}_2$ in Eqs. (57) and (65) (`\label{eq:prob6-ini}` and `\label{eq:prob7-ini}`) is printed as $\mathbb{C}^{N_S \times N_S}$ instead of $\mathbb{C}^{N_T \times N_T}$ (as stated on line 531).
- **Section V-C, line 742**: The text following Eq. (81) refers to $\Re\{\mathbf{U}\}$ and $\Im\{\mathbf{V}\}$ where Eq. (81) expresses $\mathbf{B}_F^\star$ in terms of $\Re\{\mathbf{V}\}$ and $\Im\{\mathbf{V}\}$.

## Source & Attribution

- **Title**: *Capacity of MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)*
- **Author(s)**: Matteo Nerini, Bruno Clerckx
- **Copyright**: Copyright © 2025 Matteo Nerini, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.05983 (`arXiv:2506.05983v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, and main theorems from Sections II–VI and the Appendix of `arXiv:2506.05983v1` are formalized and proved in Lean 4. Section VII consists solely of Monte Carlo numerical simulations (Figs. 7–8 in the preprint) rather than mathematical theorems (and Section VIII summarizes conclusions), so both are outside the scope of theorem formalization.

A minor statement discrepancy in the intermediate relaxed problem of Section IV-C, Eqs. (47)–(49) (`\label{eq:prob4-ini}`–`\label{eq:prob4-fin}`, `main.tex`, lines 478–484) is documented in `## Formalization Notes`, together with a compiling counterexample (`relaxedProblem_frobeniusOnly_counterexample`) and an adjusted formulation (`relaxedObjective_le_milacCapacity`).

## Module Map

- **`Papers/arxiv_2506_05983.lean`**: Root module re-exporting all five submodules below.
- **`Papers/arxiv_2506_05983/SystemModel.lean`** (Sections II, III & IV-A, Eqs. (1)–(41)):
  - Lossless and reciprocal multiport admittance matrices $\mathbf{Y} = j\mathbf{B}$ (`isLosslessReciprocalAdmittance`, `isLosslessReciprocalAdmittance_iff_conjTranspose_and_isSymm`), synthesis from shunt/series components (`admittanceOfComponents`), and nonsingularity of $Y_0\mathbf{I} + \mathbf{Y}$ for $Y_0 > 0$ (`det_smul_one_add_ne_zero_of_isLosslessReciprocal`).
  - Unitary symmetric scattering parameter matrices (`isLosslessReciprocalScattering`), forward/inverse Cayley transforms (`scatteringOfAdmittance`, `admittanceOfScattering`), and equivalence between admittance-domain and scattering-domain precoders/combiners (`txPrecoderOfAdmittance_eq_ofScattering`, `rxCombinerOfAdmittance_eq_ofScattering`).
  - End-to-end baseband signal model (`milacEndToEndOutput`), per-stream interference-as-noise sum rate (`achievableRate`), row-norm invariance (`achievableRate_eq_normalized_row`), and design feasibility predicates (`IsFeasibleAdmittanceDesign`, `IsFeasibleScatteringDesign`).
- **`Papers/arxiv_2506_05983/RateUpperBound.lean`** (Sections IV-B & IV-C, Eqs. (42)–(52)):
  - MIMO mutual-information upper bound $R \le \mathcal{I}(\mathbf{s}, \mathbf{y})$ for arbitrary linear combiners (`mimoMutualInfoBound`, `achievableRate_le_mimoMutualInfoBound`).
  - Hadamard determinant inequality (`hadamard_det_posSemidef_le`), column $\ell_2$-norm bound for blocks of unitary scattering matrices (`colNormSq_txPrecoderOfScattering_le`), guarded water-filling power allocation (`waterfillingPower`, `existsUnique_waterfillingLevel` requiring $\forall s, \lambda_s > 0$), closed-form capacity (`milacCapacity`), global optimality of eigenmode water-filling under power-weighted column norms (`logDet_precoder_le_milacCapacity`, `relaxedObjective_le_milacCapacity`), and counterexample for the Frobenius-only relaxation (`relaxedProblem_frobeniusOnly_counterexample`).
- **`Papers/arxiv_2506_05983/OptimalScattering.lean`** (Sections V-A & V-B, Eqs. (53)–(69)):
  - Singular-vector block partitions (`txLeftSingularBlock`, `txNullSingularBlock`, `rxLeftSingularBlock`, `rxNullSingularBlock`) and general symmetric unitary matrix completion family (`isLosslessReciprocalScattering_fromBlocks_zero_left`, `isLosslessReciprocalScattering_generalTxCompletion`, `isLosslessReciprocalScattering_posTxScattering`).
  - Closed-form optimal scattering matrices $\boldsymbol{\Theta}_F^\star, \boldsymbol{\Theta}_G^\star$ (`optimalTxScattering`, `optimalRxScattering`), exact channel diagonalization $\mathbf{G}^\star\mathbf{H}\mathbf{F}^\star = [\mathbf{\Sigma}]_{1:N_S,1:N_S}/4$ (`optimal_channel_diagonalization`), and closed-form optimal rate (`achievableRate_optimalScattering`).
- **`Papers/arxiv_2506_05983/OptimalAdmittance.lean`** (Sections V-B, V-C & VI, Eqs. (69)–(93), (98)–(99)):
  - Symmetry of $\Im\{\mathbf{V}\}^{-1}\Re\{\mathbf{V}\}$ and $\Re\{\mathbf{V}\}\Im\{\mathbf{V}\}^{-1}$ for unitary $\mathbf{V}$, closed-form optimal susceptance and admittance matrices $\mathbf{B}_F^\star, \mathbf{B}_G^\star, \mathbf{Y}_F^\star, \mathbf{Y}_G^\star$ (`optimalTxSusceptance`, `optimalRxSusceptance`, `optimalTxAdmittance`, `optimalRxAdmittance`), and exact Cayley inversions (`optimalTxScattering_add_one_mul_resolvent`, `optimalRxScattering_add_one_mul_resolvent`, `admittanceOfScattering_optimalTxScattering_eq`, `admittanceOfScattering_optimalRxScattering_eq`).
  - Global optimality theorems for scattering-domain MiLAC optimization (`globalOptimal_scatteringRateMaximization`), admittance-domain MiLAC optimization (`globalOptimal_milacRateMaximization`), and digital beamforming (`globalOptimal_digitalRateMaximization`), capacity equivalence (`milacCapacity_eq_maxDigitalRate`), and a concrete non-degenerate $2 \times 2$ domain witness (`exists_nondegenerate_milac_witness`).
- **`Papers/arxiv_2506_05983/DigitalComparison.lean`** (Section VI & Appendix, Eqs. (94)–(99), Figs. 6 & 9):
  - Thevenin equivalent matched voltage divider model (`matchedVoltageDivider`, `matchedTxAntennaSignal`, `matchedRxRfSignal`, `digitalEndToEndOutput_of_matched_circuits`), digital MIMO achievable rate (`digitalAchievableRate`), optimal digital precoder $\mathbf{W}^\star = \bar{\mathbf{V}}\mathbf{P}^{\star 1/2}$ (`optimalDigitalPrecoder`), and rate equivalence with MiLAC-aided beamforming (`achievableRate_eq_digitalAchievableRate`).
