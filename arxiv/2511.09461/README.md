# Shorter Width Truncated Taylor Series for Hamiltonian Dynamics Simulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical constructions, circuit equivalences,
qubit/gate complexity bounds, mid-circuit measurement runtime analysis, BLISS symmetry-shift
invariance, and 1D transverse-field Ising model instantiations in Michelle Wynne Sze, David Zsolt
Manrique, David Muñoz Ramo, and Nathan Fitzpatrick, *Shorter width truncated Taylor series for
Hamiltonian dynamics simulations* (`arXiv:2511.09461v1`).

All mathematical statements, circuit identities, complexity comparisons, symmetry-shift proofs, and
non-degenerate joint witnesses are proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms. The
empirical `Guppy` statevector simulation plots (Figs. 3, 4, 6) and molecular Hartree-energy
optimization tables (Table II) are computational benchmarks; their underlying analytical formulas,
Ising Hamiltonian parameters, and BLISS $\ell_1$-norm amplification mechanism are formalized.

## Source & Attribution

- **Title**: *Shorter width truncated Taylor series for Hamiltonian dynamics simulations*
- **Author(s)**: Michelle Wynne Sze, David Zsolt Manrique, David Muñoz Ramo, Nathan Fitzpatrick
- **Copyright**: Copyright © 2025 Michelle Wynne Sze, David Zsolt Manrique, David Muñoz Ramo, Nathan Fitzpatrick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.09461 (`arXiv:2511.09461v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2511_09461` and are re-exported by
[`Papers/arxiv_2511_09461.lean`](Papers/arxiv_2511_09461/):

- [`Papers/arxiv_2511_09461/Hamiltonian.lean`](Papers/arxiv_2511_09461/Hamiltonian.lean): Single-qubit Pauli operators (`PauliOp`), phased
  $n$-qubit Pauli strings (`pauliStringMatrix`, `phasedPauliString`), general LCU Hamiltonians
  (`LCUHamiltonian`, `pauliLCU`), rescaled operator $\widetilde{H}$, truncated Taylor operator
  $U_{\tau, K}$, contraction and Taylor remainder bounds, and the Fig. 5 caption counterexample.
- [`Papers/arxiv_2511_09461/BlockEncoding.lean`](Papers/arxiv_2511_09461/BlockEncoding.lean): Constructive Householder $\mathrm{PREPARE}$ unitaries
  (`exists_prepare_unitary`), $\mathrm{SELECT}(\widetilde{H})$, single-block LCU unitary
  $U_{\widetilde{H}}$ (`lcuBlockUnitary`), Eq. (6) open-controlled Toffoli+$X$ mid-circuit
  measurement identity (`openCtrlToffoliX`), Fig. 7 three-way circuit equivalence for
  $\widetilde{H}^k$ (`midCircuitBlockPow`, `extraAncillaPowUnitary`, `deferredRegisterPowUnitary`),
  and Eq. (7) multiplicative postselection probability (`prod_stepSuccessProb_eq`).
- [`Papers/arxiv_2511_09461/ShorterWidthCircuit.lean`](Papers/arxiv_2511_09461/ShorterWidthCircuit.lean): Little-endian binary encoding
  (`bitsToNat`, `natToBits`), Eq. (11) binary parallelization identity
  (`binary_parallelization_eq`), postselected $\mathrm{SELECT}(\widetilde{V})$ (`selectVtildeOp`),
  shorter-width circuit $\widetilde{W}$ (`wTildeOp`), Eq. (12) orthogonal state decomposition
  (`wTildeOp_state_decomp`), and Eq. (13) success probability (`wTildeOp_successProb`).
- [`Papers/arxiv_2511_09461/BerryEquivalence.lean`](Papers/arxiv_2511_09461/BerryEquivalence.lean): Berry et al.'s unary deferred-measurement
  circuit $W$ (`berryCircuitW`, Fig. 5), exact state and success-probability equivalence with
  $\widetilde{W}$ (`berryCircuitW_condState_zero`, `berryCircuitW_successProb_eq_wTilde`), Table I
  qubit counts (`berryQubits`, `shorterWidthQubits`), controlled-block count identity
  (`controlled_block_count_eq`), piecewise-linear cutoff property (`piecewise_linear_cutoff_eq`),
  and the $\lceil \log_2 K \rceil$ vs. $\lceil \log_2(K + 1) \rceil$ boundary analysis.
- [`Papers/arxiv_2511_09461/RuntimeAnalysis.lean`](Papers/arxiv_2511_09461/RuntimeAnalysis.lean): Spectral lower bound
  $(\lambda_0 / \|\alpha\|_1)^{2k}$ (`successProb_Hk_ge_spectral`), deferred runtime upper bound
  (`deferredRuntime_Hk_le_spectral`), Eq. (15) mid-circuit runtime advantage for $\widetilde{H}^k$
  (`midCircuitTotalRuntime_Hk_le_deferred`, `midCircuitTotalRuntime_Hk_eq_of_unitary`,
  `midCircuitTotalRuntime_Hk_lt_of_prob_lt_one`), exact Algorithm 1 step survival probabilities
  (`wTildeStepSurvivalProb`, `wTildeStepOneFailProb_eq`), sharp repaired Eq. (16) runtime upper
  bound (`wTildeAvgRuntime_le_firstOrder_sharp`, `wTildeAvgRuntime_lt_firstOrder_sharp`),
  large-$\tau$ unscaled regime (`wTildeAvgRuntime_literal_eq16_of_large_tau`), and explicit
  Pauli-Hamiltonian counterexamples to literal Eq. (16) at $K = 1$ and $K = 3$.
- [`Papers/arxiv_2511_09461/BlissSymmetry.lean`](Papers/arxiv_2511_09461/BlissSymmetry.lean): Jordan–Wigner fermionic creation/annihilation
  operators (`jwAnnihilate`, `jwCreate`), Pauli-string encoding (`jwAnnihilate_eq_pauli`), CAR
  identities, electron number operator $\hat{N}_e$ (`electronNumberOp`), Eq. (14) BLISS shift
  $H(\xi_0, \boldsymbol{\xi})$ (`blissHamiltonian`), $N_e$-sector invariance for powers,
  truncated Taylor series, and $\exp(-i\tau H)$, strict success-probability amplification via
  $\ell_1$-norm reduction (`bliss_successProb_gt_of_l1Norm_lt`), and a concrete 2-orbital witness
  (`bliss_concrete_l1Norm_reduction`).
- [`Papers/arxiv_2511_09461/Examples.lean`](Papers/arxiv_2511_09461/Examples.lean): Open-chain $n$-site 1D transverse-field Ising model
  (`ising1DHamiltonian`), Fig. 3/4 4-site parameters (`ising1DHamiltonian_fourSite_params`), and
  an unconditional non-degenerate 2-site Ising joint non-vacuity witness instantiating the entire
  pipeline (`ising_twoSite_full_pipeline_witness`).

## Main Results

Every declaration below is prefixed by `Papers.arxiv_2511_09461.`:

| Source Reference (`arXiv:2511.09461v1`, `main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Eq. (1) (`eq:qubit_H`, L100–102): Pauli-string LCU Hamiltonian $H = \sum_\ell \alpha_\ell H_\ell$ | `PauliOp`, `pauliStringMatrix`, `phasedPauliString`, `LCUHamiltonian`, `pauliLCU`, `phasedPauliString_mem_unitaryGroup` |
| Eqs. (2)–(3) (L127–130): $U_{\tau, K}$, $\widetilde{\beta}_k$, $\widetilde{H}$ & Taylor approximation | `LCUHamiltonian.rescaledHamiltonian`, `LCUHamiltonian.taylorCoeff`, `LCUHamiltonian.truncatedTaylor`, `LCUHamiltonian.truncatedTaylor_eq_exp_partialSum`, `LCUHamiltonian.norm_rescaledHamiltonian_mulVec_le`, `LCUHamiltonian.norm_exp_sub_truncatedTaylor_mulVec_le` |
| Eqs. (4)–(5) (`eq:selectHnorm`, L132–136): $\mathrm{PREPARE}(\alpha)$, $\mathrm{SELECT}(\widetilde{H})$, $U_{\widetilde{H}}$ | `IsPrepareUnitary`, `exists_prepare_unitary`, `prepareVec`, `selectRescaledH`, `lcuBlockUnitary`, `lcuBlockUnitary_condState_zero`, `lcuBlockUnitary_measureProb_zero` |
| Eq. (6) (L140–150): Open-controlled Toffoli+$X$ vs. direct $|\bar{0}\rangle$ mid-circuit measurement | `openCtrlToffoliX`, `openCtrlToffoliX_postselect_eq_midCircuit`, `openCtrlToffoliX_postselect_prob_eq_midCircuit` |
| Eq. (7) (`eq:success_probability_Hk`, L152–155) & Fig. 1 (L158–177): $W_{\widetilde{H}^k}$ and $p_k \cdots p_1 = \langle\psi_0|(\widetilde{H}^k)^\dagger \widetilde{H}^k|\psi_0\rangle$ | `midCircuitBlockPow`, `midCircuitBlockPow_apply`, `iterPostState`, `stepSuccessProb`, `prod_stepSuccessProb_eq`, `prod_stepSuccessProb_rescaled_eq_inner` |
| Fig. 7 (`fig:lcu_Hk_normalized`, L537–565): Three-way circuit equivalence for $\widetilde{H}^k$ | `midCircuitBlockPow_apply`, `extraAncillaPowUnitary_condState_zero`, `deferredRegisterPowUnitary_condState_zero` |
| Eqs. (8)–(10) (`eq:lcu_W2`, `equation:selectVtilde`, L180–193) & Fig. 2 (L200–217): $\widetilde{B}$, $\mathrm{SELECT}(\widetilde{V})$, $\widetilde{W}$ | `taylorPrepareVec`, `norm_taylorPrepareVec`, `selectVtildeOp`, `selectVtildeOp_apply_ket`, `wTildeOp`, `wTildeOp_condState_zero` |
| Eq. (11) (L195–197): Binary parallelization identity $\sum_{k=0}^{2^\kappa - 1} |k\rangle\langle k| \otimes U^k = \prod_{i=1}^\kappa [\dots]$ | `bitsToNat`, `natToBits`, `singlyCtrlMatrix`, `multiCtrlPowMatrix`, `binary_parallelization_eq`, `binary_parallelization_repeated_eq` |
| Eq. (12) (L270–272): Orthogonal state decomposition of $\widetilde{W}|\bar{0}\rangle_k|\bar{0}\rangle_\ell|\psi\rangle$ | `wTildeOp_midCircuitProb`, `wTildeOp_state_decomp` |
| Eq. (13) (`eq:success_probability_U`, L277–280): $p_{\widetilde{W}} = \langle\psi| U_{\tau,K}^\dagger U_{\tau,K} |\psi\rangle / \|\widetilde{\beta}\|_1^2$ | `wTildeOp_successProb`, `wTildeOp_successProb_eq_inner` |
| Fig. 5 (`fig:U_lcu_berry1`, L442–461) & Table I (`tab:SpaceTimeComplexity`, L109–121, L198, L406, L417): Equivalence of $W$ and $\widetilde{W}$, qubit & controlled-block counts | `berryCircuitW`, `berryCircuitW_condState_zero`, `berryCircuitW_successProb_eq_wTilde`, `berryQubits`, `shorterWidthQubits`, `shorterWidthQubits_le_berryQubits`, `shorterWidthQubits_lt_berryQubits`, `controlled_block_count_eq`, `piecewise_linear_cutoff_eq` |
| Eq. (14) & Table II discussion (L316–327): Jordan–Wigner CAR, BLISS shift $H(\xi_0, \boldsymbol{\xi})$, $N_e$-sector invariance, and $\ell_1$-norm amplification | `jwAnnihilate`, `jwCreate`, `jwAnnihilate_eq_pauli`, `jw_anticomm_annihilate`, `jw_anticomm_create`, `jw_anticomm_annihilate_create`, `electronNumberOp`, `blissHamiltonian`, `blissHamiltonian_isHermitian`, `blissHamiltonian_mulVec_eq`, `blissHamiltonian_pow_mulVec_eq`, `blissHamiltonian_truncatedTaylor_mulVec_eq`, `blissHamiltonian_exp_mulVec_eq`, `lcu_successProb_ratio_of_equiv`, `bliss_successProb_gt_of_l1Norm_lt`, `bliss_concrete_l1Norm_reduction` |
| Spectral bound & deferred runtime (L331–333) | `successProb_Hk_ge_spectral`, `deferredRuntime_Hk_le_spectral` |
| Single-shot expansion (L337–339) & Eq. (15) (`eq:runtime_Hk`, L342–346): Mid-circuit runtime advantage for $\widetilde{H}^k$ | `midCircuitSingleShotRuntime`, `midCircuitSingleShotRuntime_eq`, `midCircuitTotalRuntime_Hk_le_deferred`, `midCircuitTotalRuntime_Hk_eq_of_unitary`, `midCircuitTotalRuntime_Hk_lt_of_prob_lt_one` |
| Algorithm 1 (L568–594), step-1 failure (L410–412), and repaired Eq. (16) (L414–416) | `algoControlSeq`, `selectVtildePrefix`, `wTildeStepSurvivalProb`, `wTildeStepSurvivalProb_eq_prefix_norm_sq`, `wTildeStepOneFailProb_eq`, `wTildeAvgRuntime`, `wTildeAvgRuntime_le_firstOrder_sharp`, `wTildeAvgRuntime_lt_firstOrder_sharp`, `wTildeAvgRuntime_literal_eq16_of_large_tau` |
| Figs. 3, 4, 6 (L286, L406, L484): 1D transverse-field Ising model & full-pipeline witness | `ising1DHamiltonian`, `ising1DHamiltonian_isHermitian`, `ising1DHamiltonian_l1Norm`, `ising1DHamiltonian_fourSite_params`, `ising_twoSite_full_pipeline_witness` |

## Formalization Notes

Three minor formula discrepancies in `arXiv:2511.09461v1` (`main.tex`)
were identified during formalization. Each is accompanied by a compiling counterexample theorem
under all standing hypotheses and a sharp repaired theorem proved under standard Lean axioms:

1. **Missing $(K - 1) / K$ factor in Eq. (16) (`arXiv:2511.09461v1`, `main.tex:413-416`).**
   The unnumbered display at `main.tex:410-412` gives the exact step-1 failure probability
   $p_{\mathrm{fail},1} = \frac{1 - p_1}{\|\widetilde{\beta}\|_1} \sum_{m=0}^{(K-1)/2} \widetilde{\beta}_{2m+1}$
   (proved in `Papers.arxiv_2511_09461.wTildeStepOneFailProb_eq`). However, aborting after the
   first controlled-$U_{\widetilde{H}}$ block saves $(K - 1)\widetilde{d}$ out of $K\widetilde{d}$
   time units — a relative reduction factor of $(K - 1)/K$, not $1$. Consequently, Eq. (16) at
   `main.tex:415`,
   $RT_{\mathrm{ave}} < \frac{K\widetilde{d}}{p_{\widetilde{W}}}[1 - \frac{\tau\|\alpha\|_1}{\|\widetilde{\beta}\|_1}(1 - p_1)]$,
   does not hold unconditionally: for the 1-qubit Pauli-string Hamiltonian
   $H = \frac{1}{2} I + \frac{1}{2} Z$ with $|\psi\rangle = |1\rangle$ ($p_1 = 0$, $p_{\widetilde{W}} > 0$),
   it fails for $K = 1$ at every $\tau > 0$ (`Papers.arxiv_2511_09461.wTildeAvgRuntime_literal_eq16_counterexample_K1`)
   and for $K = 3$ at $\tau = 0.05$ (`Papers.arxiv_2511_09461.wTildeAvgRuntime_literal_eq16_counterexample_K3`).
   Retaining the exact $(K - 1)/K$ factor yields the unconditional sharp bounds
   `Papers.arxiv_2511_09461.wTildeAvgRuntime_le_firstOrder_sharp` (for all $\kappa \ge 1$) and
   `Papers.arxiv_2511_09461.wTildeAvgRuntime_lt_firstOrder_sharp` (strict for all $\kappa \ge 2$,
   i.e., $K \ge 3$). In addition, `Papers.arxiv_2511_09461.wTildeAvgRuntime_literal_eq16_of_large_tau`
   proves that the unscaled literal Eq. (16) holds whenever higher-order odd Taylor terms compensate
   for the $(K - 1)/K$ factor.

2. **Taylor-register qubit count $\lceil \log_2 K \rceil$ vs. $\lceil \log_2(K + 1) \rceil$ (`arXiv:2511.09461v1`, `main.tex:88, 116, 187` vs. `main.tex:215, 417`).**
   The Abstract (`main.tex:88`), Table I (`main.tex:116`), and prose (`main.tex:187`) state
   $\lceil \log K \rceil + \lceil \log L \rceil + n$ qubits, whereas the caption of Fig. 2
   (`main.tex:215`) and the runtime discussion (`main.tex:417`) state $\kappa = \lceil \log(K + 1) \rceil$.
   Because the Taylor series contains $K + 1$ terms ($k \in \{0, \dots, K\}$), $\lceil \log_2 K \rceil$
   qubits admit only $2^{\lceil \log_2 K \rceil} = K < K + 1$ basis states whenever $K = 2^m$
   (`Papers.arxiv_2511_09461.ceilLog2_K_insufficient_counterexample`). The sharp repair
   `Papers.arxiv_2511_09461.ceilLog2_K_add_one_minimal` confirms that $\lceil \log_2(K + 1) \rceil$
   is the exact minimum register width for all $K \in \mathbb{N}$ and coincides with
   $\lceil \log_2 K \rceil$ for every Mersenne cutoff $K = 2^\kappa - 1$ with $\kappa \ge 2$.

3. **Power formula in the caption of Fig. 5 (`arXiv:2511.09461v1`, `main.tex:459`).**
   The caption of Fig. 5 (`fig:U_lcu_berry1`) writes
   $\widetilde{H}^K |\psi\rangle = \frac{H^K}{\|\alpha\|_1^{2K}} |\psi\rangle$. From Eq. (3)
   (`main.tex:129`), the exact power is $\widetilde{H}^K = \frac{(-i)^K}{\|\alpha\|_1^K} H^K$
   (`Papers.arxiv_2511_09461.LCUHamiltonian.rescaledHamiltonian_pow`); the exponent $2K$ appears
   instead in the postselection probability $\langle\psi|(\widetilde{H}^K)^\dagger \widetilde{H}^K|\psi\rangle$.
   `Papers.arxiv_2511_09461.fig5_caption_formula_counterexample` refutes the literal caption
   formula on the 1-qubit Pauli Hamiltonian $H = 2 I$ at $K = 1$.

## Upstream Libraries Reused

This formalization builds directly on canonical `Mathlib` and `CslibFrontier` declarations:

- `CslibFrontier.Foundations.Quantum.Pauli` & `Clifford`: `Cslib.Quantum.pauliX`,
  `Cslib.Quantum.pauliY`, `Cslib.Quantum.pauliZ`, along with their Hermiticity, involution, and
  unitarity lemmas.
- `CslibFrontier.Foundations.Quantum.Measurement` & `Bipartite`: `Cslib.Quantum.ket`,
  `Cslib.Quantum.measureProb`, `Cslib.Quantum.measure`, `Cslib.Quantum.prodState`,
  `Cslib.Quantum.condState`, `Cslib.Quantum.postMeasure`, and their norm/Kronecker identities.
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup` & `Kronecker`:
  `Matrix.IsHermitian.mem_unitaryGroup_of_mul_self`,
  `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`, and `Matrix.kronecker_mulVec_mul`.
- `CslibFrontier.Foundations.Analysis.ODE.LinearFlow`: `Matrix.toEuclideanCLM_exp`.
- `Mathlib`: `Matrix.toEuclideanCLM`, `Matrix.IsHermitian.eigenvalues`,
  `Matrix.IsHermitian.eigenvectorBasis`, `NormedSpace.exp`, and `Nat.clog`.
