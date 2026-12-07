# A Simpler Gaussian State-Preparation (`arXiv:2508.03987v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Parker Kuklinski, Benjamin Rempfer, Kevin Obenland, and Justin
Elenewski, *"A simpler Gaussian state-preparation"* (`arXiv:2508.03987v1`). All definitions, circuit
constructions, identities, and optimization theorems are verified under standard Lean axioms using
the quantum circuit and state representations of `CslibFrontier.Computability.Circuit.Quantum` and
Mathlib.

## Source & Attribution

- **Title**: *A simpler Gaussian state-preparation*
- **Author(s)**: Parker Kuklinski, Benjamin Rempfer, Kevin Obenland, Justin Elenewski
- **Copyright**: Copyright © 2025 Massachusetts Institute of Technology (MIT Lincoln Laboratory) (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03987v1 (`arXiv:2508.03987v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves all mathematical definitions, equations (1)–(16), quantum circuit
constructions (Figures 1–9 and 12), and circuit optimization theorems in `arXiv:2508.03987v1`
(`main.tex`) under standard Lean axioms. The empirical simulation plots and heatmaps in Section 5
(`Figures/scatter.jpg`, `Figures/var_alpha_heat.jpg`, `Figures/psiquantum_heat.jpg`) are numerical
experiments and are not formalized; the algebraic T-gate cost identities (`main.tex:88, 293`) and
fixed-window `β`-Gaussian reparameterization (`main.tex:122, 311`) underlying Section 5 are proved
in full.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2508_03987.Defs` | Binary expansions (Eqs. 5–7 and degree `d`), rotation and multi-controlled gates (Eqs. 2–4, 12), `IsStatePreparation` (Eq. 1), and target states (Eqs. 8, 10, 13). |
| `Papers.arxiv_2508_03987.Gates` | Exact matrix entries, asymptotic limits, Euclidean norm bounds, Figure 2 controlled (`YZ`-plane axes including `R_y` and symmetric `R_z`, plus `R_x` impossibility) and doubly-controlled decompositions with synthesis error bounds, T-gate cost formulas, and RUS expected T-depth. |
| `Papers.arxiv_2508_03987.PhaseAndExp` | Universal fresh-ancilla diagonal block-encoding theorem, linear/quadratic/degree-`d` polynomial-phase circuits (Eqs. 8–9), 1-ancilla LCU sinusoid circuit, exponential state circuit (Eqs. 10–11), and stretched-exponential circuit. |
| `Papers.arxiv_2508_03987.Gaussian` | Half-Gaussian window and circuit (Fig. 6), single-qubit merge equivalence (Fig. 7), main full symmetric `n`-qubit Gaussian circuit and subnormalization boost (Eq. 13, Fig. 8), and fixed-window `β`-Gaussian equivalence. |
| `Papers.arxiv_2508_03987.Optimizations` | Threshold elimination (Eqs. 14–15), constructive round-robin edge coloring and ancilla-reused parallel Gaussian protocol with linear T-depth (Section 4.3, Fig. 9), expected T-depth renewal derivation, Smith-rule / probability-order global optimality (Section 4.4, Eq. 16), and concrete non-degenerate witnesses. |
| `Papers.arxiv_2508_03987.TwoDimGaussian` | Fresh-ancilla and merged ancilla-reused two-dimensional zero-covariance (`α^{x² + y²}`) and correlated (`α^{x² + x y + y²}`) Gaussian circuits (Section 6, Fig. 12), subnormalization boosts, negative-exponent counterexample, and 6-qubit Figure 12 witness. |

## Upstream Carriers Reused

- `CslibFrontier.Computability.Circuit.Quantum.Basic`: `Cslib.Quantum.Qubits`, `Gate`,
  `PlacedGate`, `Circuit`, `Circuit.matrix`, `Circuit.eval`, `Circuit.run`, `unitaryEquiv`,
  `Gate.hadamard`, `Gate.not`, `Gate.cnot`, `Gate.toffoli`, `Gate.ofInvolutive`.
- `CslibFrontier.Computability.Circuit.Quantum.PhaseGates`: `Cslib.Quantum.Gate.controlled`.
- `CslibFrontier.Computability.Circuit.Quantum.Approximation`:
  `Cslib.Quantum.Circuit.norm_matrix_sub_matrix_le`.
- `CslibFrontier.Foundations.Quantum.Measurement`: `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2508_03987`) |
| :--- | :--- |
| §2.1, Eq. (1) (`main.tex:75-77`) | `IsStatePreparation`, `IsStatePreparation.clean_prob_one`, `IsStatePreparation.success_prob`, `IsStatePreparation.postselect_data`, `rus_expected_trials`, `rus_expected_tDepth` |
| §2.2, Fig. 2 & T-costs (`main.tex:88, 112, 293`) | `cnotConjCircuit_matrix`, `controlledYzCircuit_matrix`, `controlledRyCircuit_matrix`, `controlledSymRzCircuit_matrix`, `controlledRx_cnotConj_impossible`, `controlledYzCircuit_approx_error`, `controlledRyCircuit_approx_error`, `doublyControlledCircuit_eval_clean`, `controlledRotTCost_eq`, `doublyControlledRotTCost_eq`, `doublyControlledRotTCost_two_delta` |
| §2.2, Eqs. (2)–(4) (`main.tex:95-106`) | `aGate_apply`, `aGate_eq_ry_arccos`, `aGate_arccos_ne_matrix_neg`, `bGate_apply`, `zGate_apply`, `aGate_tendsto_xh`, `bGate_tendsto_one`, `aGate_tendsto_one_atTop`, `bGate_tendsto_ryPi_atTop`, `bGate_ket_false_tendsto_ket_true`, `norm_aGateOfRatio_sub_one_le`, `norm_aGate_sub_xh`, `norm_bGate_sub_one` |
| §2.3, Fixed-window `β` (`main.tex:122`) | `betaGaussianUnnorm_eq_gaussianUnnorm`, `betaGaussian_endpoint_amplitude` |
| §3.1, Eqs. (5)–(7) & degree `d` (`main.tex:136-150`) | `natOfBits`, `bitsFinEquiv`, `pow_natOfBits`, `rpow_natOfBits`, `natOfBits_sq`, `pow_natOfBits_sq`, `natOfBits_pow_eq_sum`, `card_boundedNonemptySubsets`, `natOfBits_twoDim_correlated` |
| §3.2, Eqs. (8)–(9), Figs. 3–4 (`main.tex:159-177`) | `linearPhaseOpCircuit_eval`, `linearPhaseCircuit_isStatePreparation`, `quadraticPhaseOpCircuit_eval`, `quadraticPhaseOpCircuit_length`, `quadraticPhaseCircuit_isStatePreparation`, `polyPhaseOpCircuit_eval`, `polyPhaseOpCircuit_length`, `polyPhaseCircuit_isStatePreparation` |
| §1, LCU sinusoids (`main.tex:59`) | `lcuSinusoidCircuit_run` |
| §3.3, Eqs. (10)–(11), Fig. 5 (`main.tex:187-197`) | `expStateCircuit_run`, `expStateCircuit_isStatePreparation`, `expState_paper_norm_ne`, `stretchedExpCircuit_isStatePreparation` |
| §3.4, Eq. (12), Fig. 6 (`main.tex:207-214`) | `cbGate_apply`, `halfGaussWindow_eval`, `halfGaussianCircuit_isStatePreparation` |
| §3.4, Fig. 7 (`main.tex:223-228`) | `aGateReal_logb_add_eq`, `mergePairCircuit_isStatePreparation` |
| §3.4, Eq. (13), Fig. 8, Abstract (`main.tex:35, 219-238`) | `symmetrize_gaussian_exponent`, `fullGaussianCircuit_length`, `fullGaussianCircuit_isStatePreparation`, `fullGaussSubnorm_gt_unmerged`, `witness_fig8_six_qubit_gaussian` |
| §4.2, Eqs. (14)–(15) (`main.tex:255-262`) | `uncontrolledThreshold_ge_iff`, `uncontrolledThreshold_gt_iff`, `controlledThreshold_lt_iff`, `controlledThreshold_paper_false` |
| §4.3, Fig. 9 (`main.tex:268-273`) | `numPairLayers_mul_half`, `layerPairs_partition`, `layerPairs_vertex_disjoint`, `card_layerPairs`, `reusedLayerCircuit_disjoint_wires`, `reusedGaussian_final_eq`, `reusedGaussian_successProb_eq`, `reusedGaussian_tDepth_linear`, `witness_fig9_seven_qubit_reused` |
| §4.4, Eq. (16) (`main.tex:279-285`) | `failed_attempt_cost_identity`, `expectedTDepth_renewal_eq`, `expectedTDepth_le_standardRUS`, `expectedTDepth_swap_adj_le`, `expectedTDepth_perm_ge_of_smith_sorted`, `expectedTDepth_perm_ge_of_prob_sorted`, `expectedTDepth_smaller_cost_first_example` |
| §6, Fig. 12 (`main.tex:324-330`) | `twoDimUncorrelatedCircuit_isStatePreparation`, `twoDimCorrelatedCircuit_isStatePreparation`, `twoDimUncorrReusedLayerSpecs_no_cross`, `twoDimUncorrReusedLayerCircuit_disjoint_wires`, `twoDimUncorrReusedFinal_eq`, `twoDimUncorrMergedSubnorm_gt_unmerged`, `twoDimCorrReusedLayerCircuit_disjoint_wires`, `twoDimCorrReusedFinal_eq`, `twoDimCorrMergedSubnorm_gt_unmerged`, `twoDimGaussian_neg_exponent_false`, `witness_fig12_six_qubit_2d_gaussian` |

## Formalization Notes

During formalization of `arXiv:2508.03987v1` (`main.tex`), we recorded five localized formula
discrepancies in the compiled preprint together with their exact repairs and compiling
counterexamples (including two figure-caption typos/axis restrictions), as well
as three minor prose clarifications:

1. **Equation (2) (`main.tex:95`) sign convention for negative `α` at `m = 0`**: Section 2.2 states
   `|α| < 1` and writes `A_m = R_y(2 arccos(1 / √(1 + α^(2^(m+1))))) = (1 / √(1 + α^(2^(m+1))))
   [[1, -α^(2^m)], [α^(2^m), 1]]`. Since `arccos` maps into `[0, π / 2]` for positive arguments,
   `sin(arccos(...))` is always non-negative, whereas at `m = 0` and `α < 0` the explicit matrix has
   negative `(1, 0)` entry (`aGate_arccos_ne_matrix_neg` verifies this at `α = -1/2, m = 0`). The
   two expressions agree whenever `0 ≤ α^(2^m)` — in particular for all `0 ≤ α` (as used throughout
   Gaussian state preparation) and for all `m ≥ 1` (`aGate_eq_ry_arccos`,
   `aGate_eq_ry_arccos_of_nonneg`, `aGate_eq_ry_arccos_of_pos`) — while defining
   `A_m = R_y(2 arctan(α^(2^m)))` matches the explicit matrix for all real `α` and all `m`
   (`aGate_apply`).
2. **Figure 2 (Top) (`main.tex:88, 112`) rotation-axis restriction for two-rotation CNOT conjugation**:
   The caption of Figure 2 describes decomposing a controlled rotation "with respect to an arbitrary
   axis `α`" into two uncontrolled single-qubit rotations and two CNOT gates (`cnotConjCircuit`).
   Because `X`-conjugation negates rotations in the `YZ`-plane (`X R_{(0, n_y, n_z)}(-θ/2) X =
   R_{(0, n_y, n_z)}(θ/2)`) while commuting with `X`-rotations, the two-rotation CNOT-conjugated
   decomposition holds exactly for every unit axis `(0, n_y, n_z)` orthogonal to `X`
   (`controlledYzCircuit_matrix`, covering `R_y` in `controlledRyCircuit_matrix` and symmetric `R_z`
   in `controlledSymRzCircuit_matrix`, with `ε/2 + ε/2 ≤ ε` error bound in
   `controlledYzCircuit_approx_error`), whereas no pair of `R_x`-rotations in `cnotConjCircuit` can
   implement controlled `R_x(π)` (`controlledRx_cnotConj_impossible`).
3. **Equation (11) (`main.tex:192`) normalization exponent `2k` vs. `2^k`**: Equation (11) prints
   `∏_{k=1}^n (1 + α^(2k))^{-1/2}` as the normalization prefactor of `A_{n-1} ⊗ ... ⊗ A_0 |0...0⟩`.
   Because each gate `A_m` (`m = 0, ..., n - 1`) contributes factor `(1 + α^(2^(m+1)))^{-1/2}`, the
   exact product has exponent `2^k` rather than `2k`. The counterexample `expState_paper_norm_ne`
   verifies the discrepancy at `n = 3, α = 1/2`, and `expStateCircuit_run` /
   `expStateCircuit_isStatePreparation` prove the exact identity with `∏_{k=1}^n (1 + α^(2^k))^{-1/2}`.
4. **Equation (15) (`main.tex:261`) threshold argument `log δ` vs. `log(1 - δ)`**: Solving the
   condition `1 - α^(2^(k + n - 1)) < δ` from `main.tex:259` for `0 < α < 1` and `0 < δ < 1` gives
   `α^(2^(k + n - 1)) > 1 - δ`, hence `k < log₂(log(1 - δ) / log α) + 1 - n`
   (`controlledThreshold_lt_iff`), rather than `log δ / log α` as printed in Equation (15). The
   counterexample `controlledThreshold_paper_false` verifies at `α = 1/2, δ = 1/4, n = 1` that the
   printed formula yields `k = 1`, for which `1 - (1/2)^(2^1) = 3/4 ≥ 1/4`.
5. **Figure 12 (`main.tex:324-330`) sign typo and merged ancilla-reused 2D circuits**: The caption
   of Figure 12 prints `∑_{x,y=0}^7 α^{-(x² + y²)} |x⟩|y⟩` (Top) and
   `∑_{x,y=0}^7 α^{-(x² + x y + y²)} |x⟩|y⟩` (Bottom) with a leading minus sign in the exponent.
   Throughout the paper, however, `|α| ≤ 1` (and `0 < α < 1`) serves as the decaying base so that
   `α^{x²}` decreases as `x` grows (`twoDimGaussian_neg_exponent_false` verifies at `α = 1/2` that
   `α^{-(1²+0²)} = 2 > 1`, whereas `α^{1²+0²} = 1/2`). The formalization establishes both the
   fresh-ancilla circuits (`twoDimUncorrelatedCircuit_isStatePreparation`,
   `twoDimCorrelatedCircuit_isStatePreparation`) and the merged ancilla-reused parallel layouts
   (`twoDimUncorrReusedFinal_eq`, `twoDimCorrReusedFinal_eq`, with strict subnormalization boosts and
   the 6-qubit Figure 12 witness `witness_fig12_six_qubit_2d_gaussian`).
6. **Additional prose clarifications**:
   - At `main.tex:103`, as `m → ∞` for `|α| < 1`, the matrix `B_m` converges to `R_y(π) = [[0, -1],
     [1, 0]]` (`bGate_tendsto_ryPi_atTop`), which acts identically to the Pauli `X` gate on the
     ancilla initial state `|0⟩` (`bGate_ket_false_tendsto_ket_true`).
   - At `main.tex:122`, for the fixed-window distribution `β^{(x / (N - 1) - 1/2)²}`, the endpoint
     `x = 0` has unnormalized amplitude `β^(1/4)` and squared-amplitude probability weight `√β`
     (`betaGaussian_endpoint_amplitude`), so `1 / √β` is the center-to-endpoint probability ratio.
   - At `main.tex:285`, optimizing Equation (16) over layer permutations follows Smith's rule
     `(1 - p_j) n_i ≤ (1 - p_i) n_j` (`expectedTDepth_perm_ge_of_smith_sorted`): when all layer
     costs are equal this sorts layers by increasing success probability
     (`expectedTDepth_perm_ge_of_prob_sorted`, matching `main.tex:285, 293`), whereas when layer
     costs differ at equal probability, executing the *smaller* T-depth first minimizes Equation (16)
     (`expectedTDepth_smaller_cost_first_example`).
