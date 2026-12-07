# Rate Analysis and Optimization of LoS Beyond Diagonal RIS-Assisted MIMO Systems (`arXiv:2504.07647v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, remarks, algorithmic optimality and convergence results, and channel geometry from `arXiv:2504.07647v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or unproven assumptions.

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing `arXiv:2504.07647v1` (*"Rate Analysis and Optimization of LoS Beyond Diagonal RIS-assisted MIMO Systems"*, Ignacio Santamaria, Jesus Gutierrez, Mohammad Soleymani, and Eduard Jorswieck) under standard Lean axioms, together with the corresponding Lean formulations and counterexample witnesses in `Papers/arxiv_2504_07647/`.

---

### 1. Proposition 2 (`Main.tex`, lines 207–220 & 243): Degenerate Rank-1 Case of `T = f_d g_aᴴ + (f_d g_aᴴ)^T` and Typographical Subscript Swap

- **Source statement (`arXiv:2504.07647v1`, `Main.tex`, Proposition 2, lines 209–219)**:
  Proposition 2 defines `T = f_d g_aᴴ + (f_d g_aᴴ)^T`, refers to it as a rank-2 matrix, takes an arbitrary singular value decomposition `T = U Λ Vᴴ` partitioned into the first two columns `U = [U_1, U_2]`, `V = [V_1, V_2]`, and states that
  $$\Theta_{\mathrm{opt}} = e^{j \theta_{\mathrm{opt}}} \left( U_1 V_1^H + V_2^* Q_{\mathrm{rot}}^* Q_{\mathrm{rot}}^H V_2^H \right)$$
  is an optimal feasible solution in $\mathcal{T} = \{ \Theta = \Theta^T, \Theta^H \Theta = I_M \}$ for any unitary $Q_{\mathrm{rot}} \in \mathcal{U}(M - 2)$. In addition, line 243 of the proof writes `T = f_a g_dᴴ + (f_a g_dᴴ)^T` (which would mix vectors of dimensions $N_R$ and $N_T$ rather than $M \times M$), a typographical swap of `f_d` and `g_a` relative to line 209 and Algorithm 1 line 261.

- **Note**:
  When `f_d` and `g_a^*` are collinear nonzero $M$-vectors—for instance, in the paper's own pure-LoS ULA model (Eq. (3), `Main.tex` line 165) when `f_d = g_a = \bar{f}_d(0)` at broadside angle $\phi = 0$—the matrix `T = f_d g_aᴴ + (f_d g_aᴴ)^T = 2 f_d f_d^T` has rank `1` rather than rank `2`. Its singular value `0` then has multiplicity $M - 1$, so the second column of `U_1` and `V_1` lies in the nullspace of `T` where left and right singular vectors are not coupled by `U_1 = V_1^*`. Choosing singular vectors in the $(M - 1)$-dimensional nullspace with `u_2 ≠ v_2^*` yields a matrix `U_1 V_1ᴴ + V_2^* Q_rot^* Q_rotᴴ V_2ᴴ` that fails to be complex-symmetric (`Θᵀ ≠ Θ`) and therefore lies outside the BD-RIS feasible set $\mathcal{T}$.

- **Counterexample witness**:
  `Papers.arxiv_2504_07647.errata_collinear_ula_rank_one_svd_fails` (`ArchitecturesAndWitnesses.lean`) instantiates unit-norm ULA steering vectors `fd = ga = ulaSteeringVector 4 0` ($M = 4$), proves `rank(T) = 1`, exhibits an explicit ordered unitary SVD `T = U * diag(2, 0, 0, 0) * Vᴴ` for which `Θ_literal = optBdRisMatrix hr U V 0 1` satisfies `Θ_literalᵀ ≠ Θ_literal` and `Θ_literal ∉ bdRisFeasibleSet (Fin 4)`, and verifies that Takagi factorization still produces a valid rate-optimal `Θopt ∈ bdRisFeasibleSet (Fin 4)`.

- **Formalization resolution**:
  1. `Papers.arxiv_2504_07647.prop2_optimal_bdris_rate` (`RateOptimization.lean`) includes the explicit non-collinearity hypothesis `hrank : (Matrix.symmOuterProduct fd ga).rank = 2` implicit in the prose phrase *"define the rank-2 matrix ${\bf T}$"*, under which every ordered SVD `T = U Λ Vᴴ` produces a symmetric unitary `optBdRisMatrix` attaining the maximum rate for every `Qrot ∈ unitaryGroup (Fin (M - 2)) ℂ`.
  2. `Papers.arxiv_2504_07647.prop2_optimal_bdris_takagi` (`RateOptimization.lean`) proves unconditional closed-form optimality for arbitrary `fd, ga : M → ℂ` (covering `rank(T) ∈ {0, 1, 2}` including collinear ULA steering vectors) via the Autonne–Takagi factorization of `T = f_d g_aᴴ + (f_d g_aᴴ)^T`.

---

### 2. Proof of Proposition 2 (`Main.tex`, lines 232–237): Non-Strict Inequality `Z ≥ 0` under Rank-Deficient Transmit Covariance

- **Source statement (`arXiv:2504.07647v1`, `Main.tex`, lines 232–237)**:
  In the proof of Proposition 2, after defining `g = Rxx^{H/2} g_d / σ` and `f = f_a`, the text states: *"Next, we prove that $Z > 0$. Both $|\gamma_3|^2$ and $\gamma_1$, given by (6a), are positive values, so we only have to show that $\gamma_2 \leq \|\g\|^2$ ... thus proving that $Z > 0$. Note that this result is valid for any Tx covariance matrix ${\bf R}_{xx}$."*

- **Note**:
  For general positive semidefinite transmit covariance matrices `Rxx` (for example, single-stream beamforming or waterfilling at low/moderate SNR where inactive eigenmodes receive zero power, as noted on `Main.tex` line 319), `Rxx^{H/2} g_d` can be the zero vector even when `Hd` has full rank and `Rxx ≠ 0`, `f_a ≠ 0`, and `g_d ≠ 0`. When `g = 0` (or when `f_a = 0`), both `γ_3 = 0` and `‖g‖² - γ_2 = 0`, giving `Z = 0` rather than `Z > 0`.

- **Counterexample witness**:
  `Papers.arxiv_2504_07647.errata_prop2_zero_vector_Z_eq_zero` (`ArchitecturesAndWitnesses.lean`) constructs a full-rank `2 × 2` direct channel `Hd = I_2`, a nonzero single-stream positive semidefinite covariance `Rxx = diag(1, 0)`, and nonzero vectors `fa = ![1, 0]` and `gd = ![0, 1]`, proving `absorpTxVec 1 gd Rxx = 0` and `rankOneZ A fa g = 0` (`¬ 0 < Z`), while confirming that `0 ≤ Z` and Proposition 2's optimal BD-RIS rate identity still hold.

- **Formalization resolution**:
  `Papers.arxiv_2504_07647.prop1_rankOneDetExpansion` (`RankOneDeterminant.lean`) proves `0 ≤ Z` unconditionally for all `A, f, g` and proves strict positivity `0 < γ₁ ∧ γ₂ < ‖g‖₂² ∧ 0 < Z` under `f ≠ 0` and `g ≠ 0`; `prop2_optimal_bdris_rate` and `prop2_optimal_bdris_takagi` use only `0 ≤ Z`, so Proposition 2 holds without restriction for every positive semidefinite `Rxx`.

## Source & Attribution

- **Title**: *Rate Analysis and Optimization of LoS Beyond Diagonal RIS-assisted MIMO Systems*
- **Author(s)**: Ignacio Santamaria, Jesus Gutierrez, Mohammad Soleymani, Eduard Jorswieck
- **Copyright**: Copyright © 2025 Ignacio Santamaria, Jesus Gutierrez, Mohammad Soleymani, Eduard Jorswieck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07647 (`arXiv:2504.07647v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2504_07647/` live in `namespace Papers.arxiv_2504_07647` and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Reusable matrix-analytic prerequisites on the Autonne–Takagi factorization of complex symmetric matrices and complex-symmetric unitary Procrustes alignment of symmetrized outer products are developed in `PaperLib/Analysis/Matrix/TakagiFactorization/{Basic,Alignment}.lean`.

Monte Carlo fading curves in Section 4 (`Fig/Rate4x4Pt30_Revised.pdf` and `Fig/R2x2M64P10bis.pdf`) are empirical numerical evaluations; all mathematical channel models, path-loss and thermal-noise formulas, Rician power-conservation identities, and three-dimensional deployment distance inequalities stated in Section 4 are formalized analytically in `ChannelModel.lean`.

## Module Structure & Main Results

- **`Papers/arxiv_2504_07647/ChannelModel.lean`** (Sections 2 and 4):
  - Equivalent MIMO channel `mimoEquivalentChannel` (`H = Hd + F * Θ * Gᴴ`, Eq. (1)) and passive reciprocal BD-RIS scattering manifold `bdRisFeasibleSet` (`Θᵀ = Θ` and `Θᴴ * Θ = I`).
  - Rank-one pure-LoS forward and backward channels `pureLoSForwardChannel` (`G = g_d g_aᴴ`) and `pureLoSBackwardChannel` (`F = f_a f_dᴴ`, Eq. (2)), scalar reflection reduction `mimoEquivalentChannel_pureLoS` / `mimoEquivalentChannel_pureLoS_polar` (Eq. (4)), and Cauchy–Schwarz gain bound `norm_dotProduct_mulVec_le_of_mem_bdRisFeasibleSet`.
  - Half-wavelength uniform linear array response `ulaSteeringVector` (Eq. (3)), unit Euclidean norm `norm_ulaSteeringVector`, and Hadamard $\ell_1$ identity `sum_norm_mul_ulaSteeringVector`.
  - Gaussian MIMO receive covariance Gram matrix `mimoReceiveGram`, positive definiteness `mimoReceiveGram_posDef`, achievable rate `mimoAchievableRate` (`log det(I + σ⁻² H Rxx Hᴴ)`), nonnegativity `mimoAchievableRate_nonneg`, Rician channel `ricianChannel` (Eq. (14)) with power conservation `ricianChannel_power_conservation`, log-distance path loss `logDistancePathLossDb`, noise power `noisePowerDbm`, and 3D deployment geometry `deployment_ris_closer_than_direct`.

- **`Papers/arxiv_2504_07647/RankOneDeterminant.lean`** (Section 3 and Appendix A):
  - **Proposition 1 & Appendix A** (`\label{prop1new}`, Eq. (5), Eq. (6a)–(6c), Eq. (15)–(19)): `rankOneGamma1`, `rankOneGamma2`, `rankOneGamma3`, `rankOneZ`, `rankOneDelta`, Appendix A auxiliary determinant and Sherman–Morrison identities `appendixA_det_auxMatrix` and `appendixA_inv_auxMatrix`, capacitance identity `rankOneCapacitanceMatrix_eq`, and full determinant and log-determinant expansion `prop1_rankOneDetExpansion` (`det(I + B Bᴴ) = det(I + A Aᴴ)(1 + Δ)` with `0 ≤ γ₁`, `0 ≤ γ₂ ≤ ‖g‖₂²`, `0 ≤ Z`, `0 < Z` when `f ≠ 0` and `g ≠ 0`, and `0 < 1 + Δ`).
  - **Covariance absorption & optimal phase** (Eq. (9)–(11)): `absorpMatrix`, `absorpTxVec`, `mimoReceiveGram_eq_one_add_absorp`, `mimoReceiveGram_pureLoS_eq`, `optBdRisPhase`, `optBdRisPhase_eq_neg_arg_gamma3`, and `mimoAchievableRate_pureLoS_polar`.

- **`Papers/arxiv_2504_07647/RateOptimization.lean`** (Section 3, Proposition 2):
  - **Proposition 2, Eq. (8) & Eq. (12)**: rate gain bound `optBdRisGainUpperBound` and `mimoAchievableRate_pureLoS_le_optBound`, closed-form SVD scattering matrix `optBdRisMatrix` and optimality theorem `prop2_optimal_bdris_rate` when `rank(T) = 2`, unconditional general-rank optimality `prop2_optimal_bdris_takagi` via Autonne–Takagi factorization, rank-two lossy truncation `prop2_lossy_truncation_rate` (`Q_rot = 0`), and `prop2_two_by_two_fin_four_witness`.

- **`Papers/arxiv_2504_07647/Waterfilling.lean`** (Section 3, Algorithm 1):
  - Transmit covariance constraint set `txCovarianceSet`, isotropic initialization `isotropicCovariance`, Hadamard eigenmode inequality `mimoAchievableRate_le_sum_log`, intermediate-value water level `waterLevel` (`waterLevel_pos_and_sum_eq`), KKT power allocation `waterfillingPower` (`sum_log_le_sum_log_waterfillingPower`), and closed-form optimal transmit covariance `waterfillingCovariance` (`waterfillingCovariance_optimal`).
  - Phase-step optimality `mimoAchievableRate_phase_le_optBdRisPhase`, alternating optimization step `algBDRISStep`, iterate sequence `algBDRISIter`, uniform LoS channel energy ceiling `mimoAchievableRate_pureLoS_le_uniform`, and feasibility plus monotone rate convergence `algBDRISIter_feasible_and_converges`.

- **`Papers/arxiv_2504_07647/ArchitecturesAndWitnesses.lean`** (Section 3 Remarks 1–2, Algorithm 1 SVD instantiation, and formalization notes):
  - **Remark 1 (Diagonal RIS)**: `diagRisFeasibleSet`, Hadamard $\ell_1$ gain `hadamardL1Norm`, closed-form phase-aligned diagonal RIS `optDiagRisMatrix`, rate optimality `remark1_optimal_diagRis_rate`, pure-LoS ULA rate equality `remark1_ula_diagRis_eq_bdRis`, and strict BD-RIS gain over diagonal RIS on non-constant-modulus channels `exists_bdRis_strictly_beats_diagRis`.
  - **Remark 2 (Group-connected BD-RIS)**: block-diagonal architecture `groupBdRisFeasibleSet`, coherent group decomposition `mimoEquivalentChannel_groupBdRis` (Eq. (13)), group gain bound `groupGainBound_le_bdRisGain`, general-rank Takagi optimality `remark2_optimal_groupBdRis_rate`, and rank-two per-group SVD optimality `remark2_optimal_groupBdRis_svd`.
  - **Algorithm 1 concrete SVD**: `alg1_svd_bdris_converges` combining `optBdRisMatrix` and `waterfillingCovariance`.
  - **Statement discrepancy counterexamples**: `errata_collinear_ula_rank_one_svd_fails` and `errata_prop2_zero_vector_Z_eq_zero` (documented in `## Formalization Notes`).
