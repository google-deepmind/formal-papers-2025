module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Zhanwei Wang,
   Kaibin Huang, "Realizing Quantum Wireless Sensing Without Extra Reference Sources:
   Architecture, Algorithm, and Sensitivity Maximization", arXiv:2504.21234 (v2),
   https://arxiv.org/abs/2504.21234. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Self-Heterodyne Quantum Wireless Sensing: Physical Model and Signal Equations

This file formalizes Sections II and III of Cui, Zeng, Wang, and Huang (`arXiv:2504.21234v2`),
covering the four-level Rydberg atomic receiver (RARE) Lindblad master equation, steady-state
density matrix solution (under the lossless-Rydberg regime $\gamma_3 = \gamma_4 = 0$), optical
readout voltage $\Pi(\Omega, \Delta)$ and intrinsic gain derivative
$\Upsilon(\Omega, \Delta) = \partial_\Omega \Pi(\Omega, \Delta)$, the linear-frequency-modulated
(LFM) self-heterodyne architecture, the atomic autocorrelator phase relation, noise spectral
densities (ETN and ITN), normalized signal gain $\varrho(t)$, SNR decompositions, and
explicit counterexamples documenting verified typographical discrepancies in `arXiv:2504.21234v2`.

## Main declarations

- `RydbergFourLevel`, `RydbergReceiver`, `LfmLink`, `PdsIterate`: physical parameter and
  algorithm iterate structures.
- `fourLevelHamiltonianNorm`, `relaxationOp`, `lindbladRHS`: four-level Lindblad master equation.
- `steadyStateDensity`: exact analytical steady-state density matrix ($\gamma_3 = \gamma_4 = 0$),
  proven Hermitian, positive semidefinite, trace-1 (`isDensityMatrix_steadyStateDensity`), and a
  steady-state root of `lindbladRHS` (`lindbladRHS_steadyStateDensity`).
- `piReadout`, `upsilonGain`: optical voltage readout and intrinsic gain, with
  `hasDerivAt_piReadout` proving $\partial_\Omega \Pi(\Omega, \Delta) = \Upsilon(\Omega, \Delta)$.
- `lfmPhase`, `selfHetPhaseDiff`, `selfHetInstDetuning`: self-heterodyne atomic autocorrelator
  waveform and signal quantities.
- `etnSpectralDensity`, `itnSpectralDensity`, `totalNoiseSpectralDensity`, `normalizedGain`:
  ETN/ITN spectral densities, $\varrho(t)$, and SNR harmonic-sum law `snr_eq_harmonic_sum`.
- `erratum_rho12_discrepancy`, `erratum_selfHetPhaseOffset_discrepancy`,
  `erratum_itnSNR_loadImpedance_discrepancy`: counterexamples to typos in `arXiv:2504.21234v2`.

## Source correspondence

- Section II-A (`sec:2.1`), eqs. `(eq:LFM)`, `(eq:y0)`, `(eq:SNR0)`:
  `lfmPhase`, `targetChannelFading`, `classicSNR`.
- Section II-B (`eq:lindblad`)–(`eq:Upsilon`):
  `fourLevelHamiltonianNorm`, `relaxationOp`, `lindbladRHS`, `steadyStateDensity`,
  `piReadout`, `upsilonGain`, `hasDerivAt_piReadout`.
- Section III-A (`sec:3.1`), eqs. `(eq:LFM2)`–(`eq:noise_shs`):
  `selfHetPhaseDiff_eq`, `selfHetInstDetuning_eq`, `totalNoiseSpectralDensity`, `normalizedGain`.
- Section V-A (`eq:SNR`)–(`eq:SNR_int`):
  `etnSNR`, `itnSNR`, `totalSNR`, `snr_eq_harmonic_sum`.
-/

public section

namespace Papers.arxiv_2504_21234

open Complex Real Matrix
open scoped ComplexOrder

/-! ### Section II-B: Four-Level Rydberg Quantum System and Steady-State Lindblad Solution -/

/-- Parameters of the resonant probe/coupling four-level Rydberg system with RF Rabi frequency
`omegaRF` ($\Omega_{\rm RF}$), RF detuning `deltaRF` ($\Delta_{\rm RF}$), probe/coupling Rabi
frequencies `omegaP`, `omegaC`, and upper-level decay rates `gamma2`, `gamma3`, `gamma4`. -/
@[ext]
structure RydbergFourLevel where
  /-- Probe laser Rabi frequency $\Omega_p$. -/
  omegaP : ℝ
  /-- Coupling laser Rabi frequency $\Omega_c$. -/
  omegaC : ℝ
  /-- Incident RF Rabi frequency $\Omega_{\rm RF}$. -/
  omegaRF : ℝ
  /-- Incident RF detuning $\Delta_{\rm RF} = \omega_{\rm RF} - \omega_{34}$. -/
  deltaRF : ℝ
  /-- Decay rate $\gamma_2$ of level $|2\rangle$. -/
  gamma2 : ℝ
  /-- Decay rate $\gamma_3$ of level $|3\rangle$. -/
  gamma3 : ℝ
  /-- Decay rate $\gamma_4$ of level $|4\rangle$. -/
  gamma4 : ℝ

/-- Paper coefficient $A_1 = 2\Omega_p \Omega_c^2$. -/
def coeffA1 (p : RydbergFourLevel) : ℝ := 2 * p.omegaP * p.omegaC ^ 2

lemma coeffA1_def (p : RydbergFourLevel) :
    coeffA1 p = 2 * p.omegaP * p.omegaC ^ 2 := by rfl

/-- Paper coefficient $B_1 = \gamma_2 \Omega_p$. -/
def coeffB1 (p : RydbergFourLevel) : ℝ := p.gamma2 * p.omegaP

lemma coeffB1_def (p : RydbergFourLevel) :
    coeffB1 p = p.gamma2 * p.omegaP := by rfl

/-- Paper coefficient $C_1 = 2\Omega_p^2 + \gamma_2^2$. -/
def coeffC1 (p : RydbergFourLevel) : ℝ := 2 * p.omegaP ^ 2 + p.gamma2 ^ 2

lemma coeffC1_def (p : RydbergFourLevel) :
    coeffC1 p = 2 * p.omegaP ^ 2 + p.gamma2 ^ 2 := by rfl

/-- Paper coefficient $C_2 = 2\Omega_p^2(\Omega_c^2 + \Omega_p^2)$. -/
def coeffC2 (p : RydbergFourLevel) : ℝ :=
  2 * p.omegaP ^ 2 * (p.omegaC ^ 2 + p.omegaP ^ 2)

lemma coeffC2_def (p : RydbergFourLevel) :
    coeffC2 p = 2 * p.omegaP ^ 2 * (p.omegaC ^ 2 + p.omegaP ^ 2) := by rfl

/-- Paper coefficient $C_3 = 4(\Omega_c^2 + \Omega_p^2)^2$. -/
def coeffC3 (p : RydbergFourLevel) : ℝ := 4 * (p.omegaC ^ 2 + p.omegaP ^ 2) ^ 2

lemma coeffC3_def (p : RydbergFourLevel) :
    coeffC3 p = 4 * (p.omegaC ^ 2 + p.omegaP ^ 2) ^ 2 := by rfl

/-- Normalization denominator
$C_1 \Omega_{\rm RF}^4 + C_2 \Omega_{\rm RF}^2 + C_3 \Delta_{\rm RF}^2$
of the steady-state solution. -/
def steadyDenom (p : RydbergFourLevel) : ℝ :=
  coeffC1 p * p.omegaRF ^ 4 + coeffC2 p * p.omegaRF ^ 2 + coeffC3 p * p.deltaRF ^ 2

lemma steadyDenom_def (p : RydbergFourLevel) :
    steadyDenom p =
      coeffC1 p * p.omegaRF ^ 4 + coeffC2 p * p.omegaRF ^ 2 + coeffC3 p * p.deltaRF ^ 2 := by rfl

lemma steadyDenom_nonneg (p : RydbergFourLevel) : 0 ≤ steadyDenom p := by
  rw [steadyDenom_def, coeffC1_def, coeffC2_def, coeffC3_def]
  positivity

/-- The steady-state denominator is strictly positive whenever $\Omega_p \ne 0$
and $\Omega_{\rm RF} \ne 0$. -/
lemma steadyDenom_pos_of_omegaP_omegaRF (p : RydbergFourLevel)
    (hp : p.omegaP ≠ 0) (hrf : p.omegaRF ≠ 0) : 0 < steadyDenom p := by
  rw [steadyDenom_def, coeffC1_def, coeffC2_def, coeffC3_def]
  have hp2 : 0 < p.omegaP ^ 2 := sq_pos_of_ne_zero hp
  have hrf2 : 0 < p.omegaRF ^ 2 := sq_pos_of_ne_zero hrf
  have hrf4 : 0 < p.omegaRF ^ 4 := by
    have hpow : p.omegaRF ^ 4 = (p.omegaRF ^ 2) ^ 2 := by ring
    rw [hpow]
    positivity
  have h1 : 0 < (2 * p.omegaP ^ 2 + p.gamma2 ^ 2) * p.omegaRF ^ 4 := by positivity
  have h2 : 0 ≤ 2 * p.omegaP ^ 2 * (p.omegaC ^ 2 + p.omegaP ^ 2) * p.omegaRF ^ 2 := by positivity
  have h3 : 0 ≤ 4 * (p.omegaC ^ 2 + p.omegaP ^ 2) ^ 2 * p.deltaRF ^ 2 := by positivity
  linarith

/-- Normalized system Hamiltonian $\mathbf{H} / \hbar$ from eq. `(eq:hamiltonian)`. -/
noncomputable def fourLevelHamiltonianNorm (p : RydbergFourLevel) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => (p.omegaP / 2 : ℝ)
    | 1, 0 => (p.omegaP / 2 : ℝ)
    | 1, 2 => (p.omegaC / 2 : ℝ)
    | 2, 1 => (p.omegaC / 2 : ℝ)
    | 2, 3 => (p.omegaRF / 2 : ℝ)
    | 3, 2 => (p.omegaRF / 2 : ℝ)
    | 3, 3 => (-p.deltaRF : ℝ)
    | _, _ => 0

lemma fourLevelHamiltonianNorm_apply (p : RydbergFourLevel) (i j : Fin 4) :
    fourLevelHamiltonianNorm p i j =
      match i, j with
      | 0, 1 => (p.omegaP / 2 : ℝ)
      | 1, 0 => (p.omegaP / 2 : ℝ)
      | 1, 2 => (p.omegaC / 2 : ℝ)
      | 2, 1 => (p.omegaC / 2 : ℝ)
      | 2, 3 => (p.omegaRF / 2 : ℝ)
      | 3, 2 => (p.omegaRF / 2 : ℝ)
      | 3, 3 => (-p.deltaRF : ℝ)
      | _, _ => 0 := by rfl

lemma isHermitian_fourLevelHamiltonianNorm (p : RydbergFourLevel) :
    (fourLevelHamiltonianNorm p).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourLevelHamiltonianNorm_apply]

/-- Decay rate $\gamma_i$ for level $i \in \mathrm{Fin}\,4$ with $\gamma_1 = 0$. -/
def levelDecay (p : RydbergFourLevel) : Fin 4 → ℝ
  | 0 => 0
  | 1 => p.gamma2
  | 2 => p.gamma3
  | 3 => p.gamma4

lemma levelDecay_apply (p : RydbergFourLevel) (i : Fin 4) :
    levelDecay p i =
      match i with
      | 0 => 0
      | 1 => p.gamma2
      | 2 => p.gamma3
      | 3 => p.gamma4 := by
  fin_cases i <;> rfl

/-- Relaxation superoperator $\mathcal{L}[\boldsymbol{\rho}]$ from eq. `(eq:decay)` with
$\gamma_{ij} = \gamma_i + \gamma_j$. -/
noncomputable def relaxationOp (p : RydbergFourLevel) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = j then
      match i with
      | 0 => (p.gamma2 : ℂ) * ρ 1 1 + (p.gamma4 : ℂ) * ρ 3 3
      | 1 => (p.gamma3 : ℂ) * ρ 2 2 - (p.gamma2 : ℂ) * ρ 1 1
      | 2 => -(p.gamma3 : ℂ) * ρ 2 2
      | 3 => -(p.gamma4 : ℂ) * ρ 3 3
    else
      (-((levelDecay p i + levelDecay p j) / 2 : ℝ) : ℂ) * ρ i j

lemma relaxationOp_apply (p : RydbergFourLevel) (ρ : Matrix (Fin 4) (Fin 4) ℂ)
    (i j : Fin 4) :
    relaxationOp p ρ i j =
      if i = j then
        match i with
        | 0 => (p.gamma2 : ℂ) * ρ 1 1 + (p.gamma4 : ℂ) * ρ 3 3
        | 1 => (p.gamma3 : ℂ) * ρ 2 2 - (p.gamma2 : ℂ) * ρ 1 1
        | 2 => -(p.gamma3 : ℂ) * ρ 2 2
        | 3 => -(p.gamma4 : ℂ) * ρ 3 3
      else
        (-((levelDecay p i + levelDecay p j) / 2 : ℝ) : ℂ) * ρ i j := by rfl

/-- Total Lindblad right-hand side
$-i[\mathbf{H}/\hbar, \boldsymbol{\rho}] + \mathcal{L}[\boldsymbol{\rho}]$
governing $\partial \boldsymbol{\rho}/\partial t$ in eq. `(eq:lindblad)`. -/
noncomputable def lindbladRHS (p : RydbergFourLevel) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  -Complex.I • (fourLevelHamiltonianNorm p * ρ - ρ * fourLevelHamiltonianNorm p) +
    relaxationOp p ρ

lemma lindbladRHS_def (p : RydbergFourLevel) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    lindbladRHS p ρ =
      -Complex.I • (fourLevelHamiltonianNorm p * ρ - ρ * fourLevelHamiltonianNorm p) +
        relaxationOp p ρ := by rfl

/-- Trace of the relaxation superoperator is identically zero (population conservation). -/
lemma trace_relaxationOp (p : RydbergFourLevel) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    (relaxationOp p ρ).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, relaxationOp_apply, ↓reduceIte]
  ring

/-- Trace of the Lindblad RHS is identically zero. -/
lemma trace_lindbladRHS (p : RydbergFourLevel) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    (lindbladRHS p ρ).trace = 0 := by
  rw [lindbladRHS_def, Matrix.trace_add, Matrix.trace_smul, trace_relaxationOp, add_zero,
    Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]

/-- Rank-4 Cholesky vectors $v_1, v_2, v_3, v_4 \in \mathbb{C}^4$ whose outer products
$\sum_{k=1}^4 v_k v_k^H$ reconstruct the steady-state numerator matrix for
$\gamma_3 = \gamma_4 = 0$. -/
def choleskyVec (p : RydbergFourLevel) (k : Fin 4) (i : Fin 4) : ℂ :=
  let op : ℂ := p.omegaP
  let oc : ℂ := p.omegaC
  let orf : ℂ := p.omegaRF
  let drf : ℂ := p.deltaRF
  let g2 : ℂ := p.gamma2
  match k, i with
  | 0, 0 => 2 * oc ^ 2 * drf + Complex.I * g2 * orf ^ 2
  | 0, 1 => op * orf ^ 2
  | 0, 2 => -2 * op * oc * drf
  | 0, 3 => -op * oc * orf
  | 1, 0 => 2 * op * oc * drf
  | 1, 1 => 0
  | 1, 2 => -2 * op ^ 2 * drf
  | 1, 3 => -op ^ 2 * orf
  | 2, 0 => op * oc * orf
  | 2, 1 => 0
  | 2, 2 => -op ^ 2 * orf
  | 2, 3 => 0
  | 3, 0 => op * orf ^ 2
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 0

lemma choleskyVec_apply (p : RydbergFourLevel) (k i : Fin 4) :
    choleskyVec p k i =
      let op : ℂ := p.omegaP
      let oc : ℂ := p.omegaC
      let orf : ℂ := p.omegaRF
      let drf : ℂ := p.deltaRF
      let g2 : ℂ := p.gamma2
      match k, i with
      | 0, 0 => 2 * oc ^ 2 * drf + Complex.I * g2 * orf ^ 2
      | 0, 1 => op * orf ^ 2
      | 0, 2 => -2 * op * oc * drf
      | 0, 3 => -op * oc * orf
      | 1, 0 => 2 * op * oc * drf
      | 1, 1 => 0
      | 1, 2 => -2 * op ^ 2 * drf
      | 1, 3 => -op ^ 2 * orf
      | 2, 0 => op * oc * orf
      | 2, 1 => 0
      | 2, 2 => -op ^ 2 * orf
      | 2, 3 => 0
      | 3, 0 => op * orf ^ 2
      | 3, 1 => 0
      | 3, 2 => 0
      | 3, 3 => 0 := by rfl

/-- Exact unnormalized steady-state numerator matrix
$M = \sum_{k=0}^3 v_k v_k^H \in \mathbb{C}^{4\times 4}$ for $\gamma_3 = \gamma_4 = 0$. -/
def steadyStateNumerator (p : RydbergFourLevel) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ ∑ k : Fin 4, choleskyVec p k i * star (choleskyVec p k j)

lemma steadyStateNumerator_apply (p : RydbergFourLevel) (i j : Fin 4) :
    steadyStateNumerator p i j =
      ∑ k : Fin 4, choleskyVec p k i * star (choleskyVec p k j) := by rfl

lemma posSemidef_steadyStateNumerator (p : RydbergFourLevel) :
    (steadyStateNumerator p).PosSemidef := by
  have hsum : steadyStateNumerator p =
      (Matrix.of fun i j ↦ choleskyVec p 0 i * star (choleskyVec p 0 j)) +
      (Matrix.of fun i j ↦ choleskyVec p 1 i * star (choleskyVec p 1 j)) +
      (Matrix.of fun i j ↦ choleskyVec p 2 i * star (choleskyVec p 2 j)) +
      (Matrix.of fun i j ↦ choleskyVec p 3 i * star (choleskyVec p 3 j)) := by
    ext i j
    simp [steadyStateNumerator_apply, Fin.sum_univ_four, add_assoc]
  rw [hsum]
  have hrank1 : ∀ k : Fin 4,
      (Matrix.of fun i j ↦ choleskyVec p k i * star (choleskyVec p k j)).PosSemidef := by
    intro k
    let v : Matrix (Fin 4) (Fin 1) ℂ := Matrix.of fun i _ ↦ choleskyVec p k i
    have hv : Matrix.of (fun i j ↦ choleskyVec p k i * star (choleskyVec p k j)) = v * vᴴ := by
      ext i j
      simp [v, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hv]
    exact Matrix.posSemidef_self_mul_conjTranspose v
  exact (((hrank1 0).add (hrank1 1)).add (hrank1 2)).add (hrank1 3)

lemma trace_steadyStateNumerator (p : RydbergFourLevel) :
    (steadyStateNumerator p).trace = (steadyDenom p : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, steadyStateNumerator_apply,
    steadyDenom_def, coeffC1_def, coeffC2_def, coeffC3_def]
  dsimp [choleskyVec]
  simp only [map_add, map_mul, map_neg, map_ofNat, map_pow, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Normalized exact steady-state density matrix $\boldsymbol{\rho}_{\rm ss} = D^{-1} M$
of the four-level Lindblad master equation `(eq:lindblad)` when $\gamma_3 = \gamma_4 = 0$. -/
noncomputable def steadyStateDensity (p : RydbergFourLevel) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((steadyDenom p)⁻¹ : ℝ) • steadyStateNumerator p

lemma steadyStateDensity_def (p : RydbergFourLevel) :
    steadyStateDensity p = ((steadyDenom p)⁻¹ : ℝ) • steadyStateNumerator p := by rfl

/-- Exact $(1,2)$ coherence entry (indices `(0,1)`) of `steadyStateDensity`:
$\rho_{12} = (A_1 \Omega_{\rm RF}^2 \Delta_{\rm RF} + i B_1 \Omega_{\rm RF}^4) / D$
(note the exponent $1$, not $2$, on $\Delta_{\rm RF}$ compared to eq. `(399)`). -/
theorem steadyStateDensity_0_1 (p : RydbergFourLevel) :
    steadyStateDensity p 0 1 =
      ((coeffA1 p * p.omegaRF ^ 2 * p.deltaRF : ℝ) +
        Complex.I * (coeffB1 p * p.omegaRF ^ 4 : ℝ)) / (steadyDenom p : ℂ) := by
  rw [steadyStateDensity_def, Matrix.smul_apply, steadyStateNumerator_apply,
    Fin.sum_univ_four]
  simp only [Complex.real_smul]
  dsimp [choleskyVec]
  simp only [map_mul, map_pow, Complex.conj_ofReal, mul_zero, add_zero, map_zero]
  rw [coeffA1_def, coeffB1_def]
  by_cases hd : (steadyDenom p : ℂ) = 0
  · simp [hd]
  · rw [eq_div_iff hd]
    push_cast
    calc
      (steadyDenom p : ℂ)⁻¹ *
          ((2 * (p.omegaC : ℂ) ^ 2 * (p.deltaRF : ℂ) +
            Complex.I * (p.gamma2 : ℂ) * (p.omegaRF : ℂ) ^ 2) *
            ((p.omegaP : ℂ) * (p.omegaRF : ℂ) ^ 2)) * (steadyDenom p : ℂ)
        = ((steadyDenom p : ℂ)⁻¹ * (steadyDenom p : ℂ)) *
          ((2 * (p.omegaC : ℂ) ^ 2 * (p.deltaRF : ℂ) +
            Complex.I * (p.gamma2 : ℂ) * (p.omegaRF : ℂ) ^ 2) *
            ((p.omegaP : ℂ) * (p.omegaRF : ℂ) ^ 2)) := by ring
      _ = 1 * ((2 * (p.omegaC : ℂ) ^ 2 * (p.deltaRF : ℂ) +
            Complex.I * (p.gamma2 : ℂ) * (p.omegaRF : ℂ) ^ 2) *
            ((p.omegaP : ℂ) * (p.omegaRF : ℂ) ^ 2)) := by rw [inv_mul_cancel₀ hd]
      _ = 2 * (p.omegaP : ℂ) * (p.omegaC : ℂ) ^ 2 * (p.omegaRF : ℂ) ^ 2 * (p.deltaRF : ℂ) +
            Complex.I * ((p.gamma2 : ℂ) * (p.omegaP : ℂ) * (p.omegaRF : ℂ) ^ 4) := by ring

/-- The imaginary part of $\rho_{12}$ matches eq. `(399)` whenever $\gamma_3 = \gamma_4 = 0$:
$\Im(\rho_{12}) = B_1 \Omega_{\rm RF}^4 /
(C_1 \Omega_{\rm RF}^4 + C_2 \Omega_{\rm RF}^2 + C_3 \Delta_{\rm RF}^2)$. -/
theorem steadyStateDensity_0_1_im (p : RydbergFourLevel) :
    (steadyStateDensity p 0 1).im = coeffB1 p * p.omegaRF ^ 4 / steadyDenom p := by
  rw [steadyStateDensity_0_1]
  have h1 :
      (((coeffA1 p * p.omegaRF ^ 2 * p.deltaRF : ℝ) : ℂ) +
        Complex.I * ((coeffB1 p * p.omegaRF ^ 4 : ℝ) : ℂ)) / ((steadyDenom p : ℝ) : ℂ) =
      (((coeffA1 p * p.omegaRF ^ 2 * p.deltaRF / steadyDenom p : ℝ) : ℂ) +
        ((coeffB1 p * p.omegaRF ^ 4 / steadyDenom p : ℝ) : ℂ) * Complex.I) := by
    by_cases hd : steadyDenom p = 0
    · simp [hd]
    · have hdc : ((steadyDenom p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
      rw [div_eq_iff hdc]
      push_cast
      have hi1 : (((coeffA1 p : ℂ) * (p.omegaRF : ℂ) ^ 2 * (p.deltaRF : ℂ)) /
          (steadyDenom p : ℂ)) * (steadyDenom p : ℂ) =
          (coeffA1 p : ℂ) * (p.omegaRF : ℂ) ^ 2 * (p.deltaRF : ℂ) := div_mul_cancel₀ _ hdc
      have hi2 : (((coeffB1 p : ℂ) * (p.omegaRF : ℂ) ^ 4) / (steadyDenom p : ℂ)) *
          (steadyDenom p : ℂ) = (coeffB1 p : ℂ) * (p.omegaRF : ℂ) ^ 4 := div_mul_cancel₀ _ hdc
      calc
        ((coeffA1 p : ℂ) * (p.omegaRF : ℂ) ^ 2 * (p.deltaRF : ℂ)) +
            Complex.I * ((coeffB1 p : ℂ) * (p.omegaRF : ℂ) ^ 4)
          = (((coeffA1 p : ℂ) * (p.omegaRF : ℂ) ^ 2 * (p.deltaRF : ℂ)) / (steadyDenom p : ℂ)) *
              (steadyDenom p : ℂ) +
            Complex.I * ((((coeffB1 p : ℂ) * (p.omegaRF : ℂ) ^ 4) / (steadyDenom p : ℂ)) *
              (steadyDenom p : ℂ)) := by rw [hi1, hi2]
        _ = ((((coeffA1 p : ℂ) * (p.omegaRF : ℂ) ^ 2 * (p.deltaRF : ℂ)) / (steadyDenom p : ℂ)) +
              (((coeffB1 p : ℂ) * (p.omegaRF : ℂ) ^ 4) / (steadyDenom p : ℂ)) * Complex.I) *
              (steadyDenom p : ℂ) := by ring
  rw [h1, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `steadyStateDensity` is a valid quantum density matrix (positive semidefinite and trace 1)
whenever `0 < steadyDenom p`. -/
theorem isDensityMatrix_steadyStateDensity (p : RydbergFourLevel)
    (hden : 0 < steadyDenom p) : (steadyStateDensity p).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [steadyStateDensity_def]
    exact (posSemidef_steadyStateNumerator p).smul (by positivity)
  · rw [steadyStateDensity_def, Matrix.trace_smul, trace_steadyStateNumerator,
      Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hden.ne', Complex.ofReal_one]

/-- When $\gamma_3 = \gamma_4 = 0$, the unnormalized numerator matrix annihilates the
Lindblad RHS entrywise. -/
lemma lindbladRHS_steadyStateNumerator (p : RydbergFourLevel)
    (hg3 : p.gamma3 = 0) (hg4 : p.gamma4 = 0) :
    lindbladRHS p (steadyStateNumerator p) = 0 := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  ext i j
  rw [lindbladRHS_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply, relaxationOp_apply]
  fin_cases i <;> fin_cases j
  all_goals
    simp only [Fin.sum_univ_four, fourLevelHamiltonianNorm_apply,
      steadyStateNumerator_apply, smul_eq_mul, Matrix.zero_apply,
      choleskyVec, levelDecay, hg3, hg4]
    norm_num [Complex.star_def]
  all_goals ring_nf
  all_goals simp only [Complex.I_sq, hI3]
  all_goals ring

/-- When $\gamma_3 = \gamma_4 = 0$, `steadyStateDensity p` satisfies the steady-state Lindblad
master equation $\mathcal{L}_{\rm tot}(\boldsymbol{\rho}_{\rm ss}) = 0$. -/
theorem lindbladRHS_steadyStateDensity (p : RydbergFourLevel)
    (hg3 : p.gamma3 = 0) (hg4 : p.gamma4 = 0) :
    lindbladRHS p (steadyStateDensity p) = 0 := by
  have hlin : ∀ (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ),
      lindbladRHS p (c • M) = c • lindbladRHS p M := by
    intro c M
    rw [lindbladRHS_def, lindbladRHS_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
      smul_comm]
    have hrel : relaxationOp p (c • M) = c • relaxationOp p M := by
      ext i j
      rw [Matrix.smul_apply, relaxationOp_apply, relaxationOp_apply]
      split_ifs
      · fin_cases i <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring
      · simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [hrel, smul_add]
  have hsmul : steadyStateDensity p = (((steadyDenom p)⁻¹ : ℝ) : ℂ) • steadyStateNumerator p := by
    rw [steadyStateDensity_def]
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
  rw [hsmul, hlin, lindbladRHS_steadyStateNumerator p hg3 hg4, smul_zero]

/-! ### Section II-B(ii): Optical Readout $\Pi(\Omega, \Delta)$ and Intrinsic Gain
$\Upsilon(\Omega, \Delta)$ -/

/-- Optical and electronic readout parameters of a Rydberg atomic receiver (Section II-B). -/
@[ext]
structure RydbergReceiver where
  /-- Base four-level atomic parameters (using `omegaP`, `omegaC`, `gamma2`). -/
  atomic : RydbergFourLevel
  /-- Optical depth constant
  $C_0 = \frac{2 N_0 \mu_{12}^2 k_p d}{\varepsilon_0 \hbar \Omega_p}$. -/
  constC0 : ℝ
  /-- Equivalent input voltage $V_{\rm in} = \frac{R_T q \eta}{\hbar \omega_p} P_{\rm in}$. -/
  vIn : ℝ
  /-- Transition dipole moment $\mu_{34}$ of $|3\rangle \to |4\rangle$. -/
  mu34 : ℝ
  /-- Reduced Planck constant $\hbar$. -/
  hbar : ℝ
  /-- Elementary charge $q$. -/
  chargeQ : ℝ
  /-- Trans-impedance amplifier load resistance $R_T$. -/
  loadImpedance : ℝ
  /-- External noise electric field variance $\langle E_I^2 \rangle$. -/
  etnFieldSq : ℝ

/-- Auxiliary fraction
$u(\Omega, \Delta) = \frac{B_1 C_0 \Omega^4}{C_1 \Omega^4 + C_2 \Omega^2 + C_3 \Delta^2}$
appearing inside the exponent of $\Pi(\Omega, \Delta)$ in eq. `(eq:Pi)`. -/
noncomputable def readoutExponent (r : RydbergReceiver) (Ω Δ : ℝ) : ℝ :=
  coeffB1 r.atomic * r.constC0 * Ω ^ 4 /
    (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2)

lemma readoutExponent_def (r : RydbergReceiver) (Ω Δ : ℝ) :
    readoutExponent r Ω Δ =
      coeffB1 r.atomic * r.constC0 * Ω ^ 4 /
        (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2) := by rfl

/-- Optical readout voltage $\Pi(\Omega, \Delta)$ from eq. `(eq:Pi)`. -/
noncomputable def piReadout (r : RydbergReceiver) (Ω Δ : ℝ) : ℝ :=
  r.vIn * Real.exp (-readoutExponent r Ω Δ)

lemma piReadout_def (r : RydbergReceiver) (Ω Δ : ℝ) :
    piReadout r Ω Δ = r.vIn * Real.exp (-readoutExponent r Ω Δ) := by rfl

/-- Intrinsic gain partial derivative
$\Upsilon(\Omega, \Delta) = \partial_\Omega \Pi(\Omega, \Delta)$ from eq. `(eq:Upsilon)`. -/
noncomputable def upsilonGain (r : RydbergReceiver) (Ω Δ : ℝ) : ℝ :=
  -2 * r.vIn * coeffB1 r.atomic * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
    (Ω ^ 3 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) /
      (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2) ^ 2

lemma upsilonGain_def (r : RydbergReceiver) (Ω Δ : ℝ) :
    upsilonGain r Ω Δ =
      -2 * r.vIn * coeffB1 r.atomic * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
        (Ω ^ 3 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) /
          (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2) ^ 2 := by
  rfl

/-- `piReadout r Ω Δ` is always positive whenever `0 < r.vIn`. -/
lemma piReadout_pos (r : RydbergReceiver) (hv : 0 < r.vIn) (Ω Δ : ℝ) :
    0 < piReadout r Ω Δ := by
  rw [piReadout_def]
  exact mul_pos hv (Real.exp_pos _)

/-- `piReadout` equals `vIn * exp(-C_0 * Im(rho_12))` when using `steadyStateDensity`. -/
theorem piReadout_eq_exp_neg_im (r : RydbergReceiver) (Ω Δ : ℝ) :
    piReadout r Ω Δ =
      r.vIn * Real.exp (-r.constC0 *
        (steadyStateDensity { r.atomic with omegaRF := Ω, deltaRF := Δ } 0 1).im) := by
  rw [piReadout_def, readoutExponent_def, steadyStateDensity_0_1_im]
  have hB1 : coeffB1 { r.atomic with omegaRF := Ω, deltaRF := Δ } = coeffB1 r.atomic := by rfl
  have hden : steadyDenom { r.atomic with omegaRF := Ω, deltaRF := Δ } =
      coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2 := by
    simp [steadyDenom_def, coeffC1_def, coeffC2_def, coeffC3_def]
  rw [hB1, hden]
  congr 2
  ring

/-- Rigorous differentiation identity from eq. `(eq:Upsilon)`:
$\frac{\partial \Pi(\Omega, \Delta)}{\partial \Omega} = \Upsilon(\Omega, \Delta)$ whenever
$D(\Omega, \Delta) = C_1 \Omega^4 + C_2 \Omega^2 + C_3 \Delta^2 \ne 0$. -/
theorem hasDerivAt_piReadout (r : RydbergReceiver) (Ω Δ : ℝ)
    (hden : coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ piReadout r x Δ) (upsilonGain r Ω Δ) Ω := by
  let D : ℝ → ℝ := fun x ↦
    coeffC1 r.atomic * x ^ 4 + coeffC2 r.atomic * x ^ 2 + coeffC3 r.atomic * Δ ^ 2
  let D' : ℝ := 4 * coeffC1 r.atomic * Ω ^ 3 + 2 * coeffC2 r.atomic * Ω
  have hD : HasDerivAt D D' Ω := by
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * Ω ^ 3) Ω := by
      simpa using hasDerivAt_pow 4 Ω
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * Ω) Ω := by
      simpa using hasDerivAt_pow 2 Ω
    have hsum := ((h4.const_mul (coeffC1 r.atomic)).add (h2.const_mul (coeffC2 r.atomic))).add
      (hasDerivAt_const Ω (coeffC3 r.atomic * Δ ^ 2))
    convert hsum using 1
    dsimp [D']
    ring
  have hnum : HasDerivAt (fun x ↦ coeffB1 r.atomic * r.constC0 * x ^ 4)
      (coeffB1 r.atomic * r.constC0 * (4 * Ω ^ 3)) Ω :=
    (hasDerivAt_pow 4 Ω).const_mul _
  have hu : HasDerivAt (fun x ↦ readoutExponent r x Δ)
      ((coeffB1 r.atomic * r.constC0 * (4 * Ω ^ 3) * D Ω -
        coeffB1 r.atomic * r.constC0 * Ω ^ 4 * D') / D Ω ^ 2) Ω := by
    have hdiv := hnum.div hD hden
    have heq : (fun x ↦ readoutExponent r x Δ) =
        (fun x ↦ coeffB1 r.atomic * r.constC0 * x ^ 4) / D := by
      ext x
      simp [readoutExponent_def, D]
    rw [heq]
    exact hdiv
  have hexp : HasDerivAt (fun x ↦ Real.exp (-readoutExponent r x Δ))
      (Real.exp (-readoutExponent r Ω Δ) *
        (-((coeffB1 r.atomic * r.constC0 * (4 * Ω ^ 3) * D Ω -
          coeffB1 r.atomic * r.constC0 * Ω ^ 4 * D') / D Ω ^ 2))) Ω :=
    hu.neg.exp
  have hpi : HasDerivAt (fun x ↦ piReadout r x Δ)
      (r.vIn * (Real.exp (-readoutExponent r Ω Δ) *
        (-((coeffB1 r.atomic * r.constC0 * (4 * Ω ^ 3) * D Ω -
          coeffB1 r.atomic * r.constC0 * Ω ^ 4 * D') / D Ω ^ 2)))) Ω := by
    have heq : (fun x ↦ piReadout r x Δ) =
        (fun x ↦ r.vIn * Real.exp (-readoutExponent r x Δ)) := by
      ext x; simp [piReadout_def]
    rw [heq]
    exact hexp.const_mul r.vIn
  convert hpi using 1
  rw [upsilonGain_def]
  dsimp [D, D']
  field_simp [hden]
  ring

/-! ### Section III-A: LFM Waveform and Self-Heterodyne Atomic Autocorrelator -/

/-- System parameters for LFM self-heterodyne range sensing (Sections II-A and III-A). -/
@[ext]
structure LfmLink where
  /-- Symbol duration $T$. -/
  durationT : ℝ
  /-- LFM start angular frequency $\omega_0$. -/
  omega0 : ℝ
  /-- LFM chirp slope $\alpha$. -/
  alpha : ℝ
  /-- Atomic transition angular frequency $\omega_{34}$. -/
  omega34 : ℝ
  /-- Speed of light $c$. -/
  speedOfLight : ℝ
  /-- Vacuum impedance $Z_0$. -/
  vacuumImpedance : ℝ
  /-- Transmitter-to-target antenna gain $G_{\rm tx}$. -/
  txGainTarget : ℝ
  /-- Transmitter-to-RARE antenna gain $G_{\rm tx}'$. -/
  txGainRef : ℝ
  /-- Target radar cross-section area $A_c$. -/
  targetCrossSection : ℝ
  /-- Transmitter-to-RARE link distance $L'$. -/
  refDistance : ℝ

/-- Sweep bandwidth $B = \frac{\alpha T}{2\pi}$ of the LFM waveform. -/
noncomputable def lfmBandwidth (s : LfmLink) : ℝ := s.alpha * s.durationT / (2 * Real.pi)

lemma lfmBandwidth_def (s : LfmLink) :
    lfmBandwidth s = s.alpha * s.durationT / (2 * Real.pi) := by rfl

/-- LFM phase modulation function $\vartheta_s(t) = \frac{1}{2}\alpha t^2 + \omega_0 t$. -/
noncomputable def lfmPhase (s : LfmLink) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s.alpha * t ^ 2 + s.omega0 * t

lemma lfmPhase_def (s : LfmLink) (t : ℝ) :
    lfmPhase s t = (1 / 2 : ℝ) * s.alpha * t ^ 2 + s.omega0 * t := by rfl

/-- Instantaneous angular frequency
$\frac{\mathrm{d}\vartheta_s}{\mathrm{d}t}(t) = \alpha t + \omega_0$. -/
lemma hasDerivAt_lfmPhase (s : LfmLink) (t : ℝ) :
    HasDerivAt (lfmPhase s) (s.alpha * t + s.omega0) t := by
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h1 : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * s.alpha * x ^ 2 + s.omega0 * x)
      ((1 / 2 : ℝ) * s.alpha * (2 * t) + s.omega0 * 1) t :=
    (h2.const_mul ((1 / 2 : ℝ) * s.alpha)).add ((hasDerivAt_id t).const_mul s.omega0)
  have heq : lfmPhase s = fun x ↦ (1 / 2 : ℝ) * s.alpha * x ^ 2 + s.omega0 * x := by
    ext x; simp [lfmPhase_def]
  rw [heq]
  convert h1 using 1
  ring

/-- Self-heterodyne phase difference function
$\vartheta_{\rm ss}(t; \tau, \tau') = \vartheta_s(t - \tau) - \vartheta_s(t - \tau')$. -/
noncomputable def selfHetPhaseDiff (s : LfmLink) (τ τ' t : ℝ) : ℝ :=
  lfmPhase s (t - τ) - lfmPhase s (t - τ')

lemma selfHetPhaseDiff_def (s : LfmLink) (τ τ' t : ℝ) :
    selfHetPhaseDiff s τ τ' t = lfmPhase s (t - τ) - lfmPhase s (t - τ') := by rfl

/-- Target beat frequency $\omega = (\tau - \tau')\alpha$ encoding the target delay $\tau$. -/
def selfHetBeatFreq (s : LfmLink) (τ τ' : ℝ) : ℝ := (τ - τ') * s.alpha

lemma selfHetBeatFreq_def (s : LfmLink) (τ τ' : ℝ) :
    selfHetBeatFreq s τ τ' = (τ - τ') * s.alpha := by rfl

/-- Exact self-heterodyne phase offset
$\varphi = (\tau - \tau')(\omega_0 - \frac{1}{2}(\tau + \tau')\alpha)$
(correcting the typo in eq. `(794)–(797)`). -/
noncomputable def selfHetPhaseOffset (s : LfmLink) (τ τ' : ℝ) : ℝ :=
  (τ - τ') * (s.omega0 - (1 / 2 : ℝ) * (τ + τ') * s.alpha)

lemma selfHetPhaseOffset_def (s : LfmLink) (τ τ' : ℝ) :
    selfHetPhaseOffset s τ τ' =
      (τ - τ') * (s.omega0 - (1 / 2 : ℝ) * (τ + τ') * s.alpha) := by rfl

/-- Atomic autocorrelator identity from eq. `(eq:Rabi)` / Section III-A:
$\vartheta_{\rm ss}(t; \tau, \tau') = -\omega t - \varphi$. -/
theorem selfHetPhaseDiff_eq (s : LfmLink) (τ τ' t : ℝ) :
    selfHetPhaseDiff s τ τ' t =
      -(selfHetBeatFreq s τ τ') * t - selfHetPhaseOffset s τ τ' := by
  rw [selfHetPhaseDiff_def, lfmPhase_def, lfmPhase_def, selfHetBeatFreq_def,
    selfHetPhaseOffset_def]
  ring

/-- Instantaneous bandwidth relation $\frac{\omega}{2\pi} = \frac{\tau - \tau'}{T} B$
(Section III-B(iii), Bandwidth). -/
theorem selfHetBeatFreq_div_two_pi (s : LfmLink) (hT : s.durationT ≠ 0) (τ τ' : ℝ) :
    selfHetBeatFreq s τ τ' / (2 * Real.pi) = ((τ - τ') / s.durationT) * lfmBandwidth s := by
  rw [selfHetBeatFreq_def, lfmBandwidth_def]
  field_simp [hT]

/-- Self-heterodyne time-varying reference frequency detuning
$\Delta_r(t) = \frac{\mathrm{d}}{\mathrm{d}t}\vartheta_s(t - \tau') - \omega_{34}$. -/
noncomputable def selfHetInstDetuning (s : LfmLink) (τ' t : ℝ) : ℝ :=
  deriv (fun u ↦ lfmPhase s (u - τ')) t - s.omega34

/-- Closed form $\Delta_r(t) = \alpha t + \gamma$ with
$\gamma = -\alpha \tau' + \omega_0 - \omega_{34}$ from eq. `(eq:Delta)`. -/
theorem selfHetInstDetuning_eq (s : LfmLink) (τ' t : ℝ) :
    selfHetInstDetuning s τ' t = s.alpha * t + (-s.alpha * τ' + s.omega0 - s.omega34) := by
  have hsub : HasDerivAt (fun u : ℝ ↦ u - τ') 1 t :=
    (hasDerivAt_id t).sub_const τ'
  have hcomp : HasDerivAt (lfmPhase s ∘ fun u ↦ u - τ')
      ((s.alpha * (t - τ') + s.omega0) * 1) t :=
    (hasDerivAt_lfmPhase s (t - τ')).comp t hsub
  have heq : (fun u ↦ lfmPhase s (u - τ')) = lfmPhase s ∘ fun u ↦ u - τ' := by rfl
  rw [selfHetInstDetuning, heq, hcomp.deriv]
  ring

/-! ### Channel Fading, Rabi Frequencies, Noise Densities, Normalized Gain, and SNR -/

/-- Roundtrip target channel fading amplitude $h = \sqrt{\frac{A_c}{16\pi^2 L^4}}$
(Section II-A). -/
noncomputable def targetChannelFading (s : LfmLink) (L : ℝ) : ℝ :=
  Real.sqrt (s.targetCrossSection / (16 * Real.pi ^ 2 * L ^ 4))

lemma targetChannelFading_def (s : LfmLink) (L : ℝ) :
    targetChannelFading s L = Real.sqrt (s.targetCrossSection / (16 * Real.pi ^ 2 * L ^ 4)) := by
  rfl

/-- Reference link free-space channel fading $h' = \frac{1}{\sqrt{4\pi (L')^2}}$
(Section III-A). -/
noncomputable def refChannelFading (s : LfmLink) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * s.refDistance ^ 2)

lemma refChannelFading_def (s : LfmLink) :
    refChannelFading s = 1 / Real.sqrt (4 * Real.pi * s.refDistance ^ 2) := by rfl

/-- Received sensing electric field amplitude $|E_s(t)| = \sqrt{2 Z_0 P_{\rm tx}(t) G_{\rm tx} h^2}$
(Section III-A). -/
noncomputable def sensingFieldAmp (s : LfmLink) (Ptx h : ℝ) : ℝ :=
  Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget * h ^ 2)

lemma sensingFieldAmp_def (s : LfmLink) (Ptx h : ℝ) :
    sensingFieldAmp s Ptx h = Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget * h ^ 2) := by
  rfl

/-- Received reference electric field amplitude
$|E_r(t)| = \sqrt{2 Z_0 P_{\rm tx}(t) G_{\rm tx}' (h')^2}$. -/
noncomputable def refFieldAmp (s : LfmLink) (Ptx : ℝ) : ℝ :=
  Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainRef * refChannelFading s ^ 2)

lemma refFieldAmp_def (s : LfmLink) (Ptx : ℝ) :
    refFieldAmp s Ptx =
      Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainRef * refChannelFading s ^ 2) := by rfl

/-- Reference Rabi frequency $\Omega_r(t) = \frac{\mu_{34}}{\hbar} |E_r(t)|$
from eq. `(772)` and eq. `(1384)`. -/
noncomputable def refRabiFreq (r : RydbergReceiver) (s : LfmLink) (Ptx : ℝ) : ℝ :=
  (r.mu34 / r.hbar) * refFieldAmp s Ptx

lemma refRabiFreq_def (r : RydbergReceiver) (s : LfmLink) (Ptx : ℝ) :
    refRabiFreq r s Ptx = (r.mu34 / r.hbar) * refFieldAmp s Ptx := by rfl

/-- Inverse mapping recovering transmission power $P_{\rm tx}$ from $\Omega_r$ via eq. `(1407)`:
$P_{\rm tx} = \frac{\hbar^2}{2 \mu_{34}^2 Z_0 G_{\rm tx}' (h')^2} \Omega_r^2$. -/
noncomputable def powerFromRefRabi (r : RydbergReceiver) (s : LfmLink) (Ωr : ℝ) : ℝ :=
  r.hbar ^ 2 * Ωr ^ 2 /
    (2 * r.mu34 ^ 2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2)

lemma powerFromRefRabi_def (r : RydbergReceiver) (s : LfmLink) (Ωr : ℝ) :
    powerFromRefRabi r s Ωr =
      r.hbar ^ 2 * Ωr ^ 2 /
        (2 * r.mu34 ^ 2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2) := by rfl

/-- Roundtrip identity between `powerFromRefRabi` and `refRabiFreq` under positive parameters. -/
theorem powerFromRefRabi_refRabiFreq (r : RydbergReceiver) (s : LfmLink) (Ptx : ℝ)
    (hP : 0 ≤ Ptx) (hmu : r.mu34 ≠ 0) (hhb : r.hbar ≠ 0)
    (hZ : 0 ≤ s.vacuumImpedance) (hG : 0 ≤ s.txGainRef)
    (hZne : s.vacuumImpedance ≠ 0) (hGne : s.txGainRef ≠ 0) (hhne : refChannelFading s ≠ 0) :
    powerFromRefRabi r s (refRabiFreq r s Ptx) = Ptx := by
  rw [powerFromRefRabi_def, refRabiFreq_def, refFieldAmp_def]
  have hnn : 0 ≤ 2 * s.vacuumImpedance * Ptx * s.txGainRef * refChannelFading s ^ 2 := by
    positivity
  rw [mul_pow, Real.sq_sqrt hnn]
  field_simp [hmu, hhb, hZne, hGne, hhne]

/-- Inverse roundtrip identity: `refRabiFreq (powerFromRefRabi Ωr) = Ωr` for `0 ≤ Ωr`. -/
theorem refRabiFreq_powerFromRefRabi (r : RydbergReceiver) (s : LfmLink) (Ωr : ℝ)
    (hΩ : 0 ≤ Ωr) (hmu : 0 < r.mu34) (hhb : 0 < r.hbar)
    (hZ : 0 < s.vacuumImpedance) (hG : 0 < s.txGainRef) (hh : refChannelFading s ≠ 0) :
    refRabiFreq r s (powerFromRefRabi r s Ωr) = Ωr := by
  rw [refRabiFreq_def, refFieldAmp_def, powerFromRefRabi_def]
  have hden : 0 < 2 * r.mu34 ^ 2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2 := by
    positivity
  have hcancel :
      2 * s.vacuumImpedance *
        (r.hbar ^ 2 * Ωr ^ 2 /
          (2 * r.mu34 ^ 2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2)) *
        s.txGainRef * refChannelFading s ^ 2 = (r.hbar / r.mu34 * Ωr) ^ 2 := by
    field_simp [hmu.ne', hhb.ne', hZ.ne', hG.ne', hh]
  rw [hcancel, Real.sqrt_sq (by positivity)]
  field_simp [hmu.ne', hhb.ne']

/-- External noise spectral density $\sigma_{\rm etn}^2(t) =
\frac{\mu_{34}^2}{\hbar^2}\Upsilon^2(\Omega_r, \Delta_r)\langle E_I^2 \rangle$
from eq. `(eq:noise_shs)`. -/
noncomputable def etnSpectralDensity (r : RydbergReceiver) (Ωr Δr : ℝ) : ℝ :=
  (r.mu34 / r.hbar) ^ 2 * upsilonGain r Ωr Δr ^ 2 * r.etnFieldSq

lemma etnSpectralDensity_def (r : RydbergReceiver) (Ωr Δr : ℝ) :
    etnSpectralDensity r Ωr Δr =
      (r.mu34 / r.hbar) ^ 2 * upsilonGain r Ωr Δr ^ 2 * r.etnFieldSq := by rfl

/-- Internal photon shot noise spectral density
$\sigma_{\rm itn}^2(t) = q R_T \Pi(\Omega_r, \Delta_r)$ from eq. `(eq:noise_shs)`. -/
noncomputable def itnSpectralDensity (r : RydbergReceiver) (Ωr Δr : ℝ) : ℝ :=
  r.chargeQ * r.loadImpedance * piReadout r Ωr Δr

lemma itnSpectralDensity_def (r : RydbergReceiver) (Ωr Δr : ℝ) :
    itnSpectralDensity r Ωr Δr = r.chargeQ * r.loadImpedance * piReadout r Ωr Δr := by rfl

/-- Total noise spectral density $\sigma^2(t) = \sigma_{\rm etn}^2(t) + \sigma_{\rm itn}^2(t)$
from eq. `(eq:noise_shs)`. -/
noncomputable def totalNoiseSpectralDensity (r : RydbergReceiver) (Ωr Δr : ℝ) : ℝ :=
  etnSpectralDensity r Ωr Δr + itnSpectralDensity r Ωr Δr

lemma totalNoiseSpectralDensity_def (r : RydbergReceiver) (Ωr Δr : ℝ) :
    totalNoiseSpectralDensity r Ωr Δr =
      etnSpectralDensity r Ωr Δr + itnSpectralDensity r Ωr Δr := by rfl

/-- Normalized time-varying amplitude $\varrho(t)$ from eq. `(eq:varrho)`:
$\varrho = \frac{\mu_{34}\Upsilon(\Omega_r, \Delta_r)
\sqrt{2 Z_0 P_{\rm tx} G_{\rm tx}}}{\hbar\sigma}$. -/
noncomputable def normalizedGain (r : RydbergReceiver) (s : LfmLink)
    (Ptx Ωr Δr : ℝ) : ℝ :=
  r.mu34 * upsilonGain r Ωr Δr * Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget) /
    (r.hbar * Real.sqrt (totalNoiseSpectralDensity r Ωr Δr))

lemma normalizedGain_def (r : RydbergReceiver) (s : LfmLink) (Ptx Ωr Δr : ℝ) :
    normalizedGain r s Ptx Ωr Δr =
      r.mu34 * upsilonGain r Ωr Δr * Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget) /
        (r.hbar * Real.sqrt (totalNoiseSpectralDensity r Ωr Δr)) := by rfl

/-- ETN-limited SNR: $\mathrm{SNR}_{\rm etn} = \frac{T}{\langle E_I^2\rangle} |E_s|^2$
from eq. `(eq:SNR_ext)`. -/
noncomputable def etnSNR (r : RydbergReceiver) (s : LfmLink) (Ptx h : ℝ) : ℝ :=
  s.durationT / r.etnFieldSq * sensingFieldAmp s Ptx h ^ 2

lemma etnSNR_def (r : RydbergReceiver) (s : LfmLink) (Ptx h : ℝ) :
    etnSNR r s Ptx h = s.durationT / r.etnFieldSq * sensingFieldAmp s Ptx h ^ 2 := by rfl

/-- Exact ITN-limited SNR from eq. `(eq:SNR_int)` retaining load impedance $R_T$ from
$\sigma_{\rm itn}^2 = q R_T \Pi$ (correcting the omitted $R_T$ in eq. `(1276)–(1278)`):
$\mathrm{SNR}_{\rm itn} =
\frac{\mu_{34}^2 \Upsilon(\Omega_r, \Delta_r)^2 T}{q R_T \hbar^2 \Pi(\Omega_r, \Delta_r)}
|E_s|^2$. -/
noncomputable def itnSNR (r : RydbergReceiver) (s : LfmLink)
    (Ptx h Ωr Δr : ℝ) : ℝ :=
  (r.mu34 / r.hbar) ^ 2 * upsilonGain r Ωr Δr ^ 2 * sensingFieldAmp s Ptx h ^ 2 * s.durationT /
    itnSpectralDensity r Ωr Δr

lemma itnSNR_def (r : RydbergReceiver) (s : LfmLink) (Ptx h Ωr Δr : ℝ) :
    itnSNR r s Ptx h Ωr Δr =
      (r.mu34 / r.hbar) ^ 2 * upsilonGain r Ωr Δr ^ 2 * sensingFieldAmp s Ptx h ^ 2 *
        s.durationT / itnSpectralDensity r Ωr Δr := by rfl

/-- Total received SNR from eq. `(eq:SNR)`: $\mathrm{SNR}(t) = \varrho(t)^2 h^2 T$. -/
noncomputable def totalSNR (r : RydbergReceiver) (s : LfmLink)
    (Ptx h Ωr Δr : ℝ) : ℝ :=
  normalizedGain r s Ptx Ωr Δr ^ 2 * h ^ 2 * s.durationT

lemma totalSNR_def (r : RydbergReceiver) (s : LfmLink) (Ptx h Ωr Δr : ℝ) :
    totalSNR r s Ptx h Ωr Δr = normalizedGain r s Ptx Ωr Δr ^ 2 * h ^ 2 * s.durationT := by rfl

/-- Exact SNR harmonic-sum law from eq. `(eq:SNR)`:
$\mathrm{SNR} =
\frac{\mathrm{SNR}_{\rm etn}\,\mathrm{SNR}_{\rm itn}}
{\mathrm{SNR}_{\rm etn} + \mathrm{SNR}_{\rm itn}}$. -/
theorem snr_eq_harmonic_sum (r : RydbergReceiver) (s : LfmLink)
    (Ptx h Ωr Δr : ℝ) (hP : 0 ≤ Ptx) (hZ : 0 ≤ s.vacuumImpedance) (hG : 0 ≤ s.txGainTarget)
    (hmu : r.mu34 ≠ 0) (hhb : r.hbar ≠ 0) (hups : upsilonGain r Ωr Δr ≠ 0)
    (hetn : 0 < r.etnFieldSq) (hitn : 0 < itnSpectralDensity r Ωr Δr)
    (hfield : 0 < sensingFieldAmp s Ptx h ^ 2) (hT : 0 < s.durationT) :
    totalSNR r s Ptx h Ωr Δr =
      etnSNR r s Ptx h * itnSNR r s Ptx h Ωr Δr /
        (etnSNR r s Ptx h + itnSNR r s Ptx h Ωr Δr) := by
  have hetns : 0 < etnSpectralDensity r Ωr Δr := by
    rw [etnSpectralDensity_def]
    positivity
  have htot : 0 < totalNoiseSpectralDensity r Ωr Δr := by
    rw [totalNoiseSpectralDensity_def]; linarith
  have hEs : sensingFieldAmp s Ptx h ^ 2 =
      2 * s.vacuumImpedance * Ptx * s.txGainTarget * h ^ 2 := by
    rw [sensingFieldAmp_def, Real.sq_sqrt (by positivity)]
  have hsq : Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget) ^ 2 * h ^ 2 =
      sensingFieldAmp s Ptx h ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hEs]
  have hetn_eq : etnSNR r s Ptx h =
      (r.mu34 / r.hbar) ^ 2 * upsilonGain r Ωr Δr ^ 2 * sensingFieldAmp s Ptx h ^ 2 * s.durationT /
        etnSpectralDensity r Ωr Δr := by
    rw [etnSNR_def, etnSpectralDensity_def]
    field_simp [hmu, hhb, hups, hetn.ne']
  rw [totalSNR_def, normalizedGain_def, div_pow, mul_pow]
  have hden_sq : (r.hbar * Real.sqrt (totalNoiseSpectralDensity r Ωr Δr)) ^ 2 =
      r.hbar ^ 2 * totalNoiseSpectralDensity r Ωr Δr := by
    rw [mul_pow, Real.sq_sqrt htot.le]
  have hlhs :
      (r.mu34 * upsilonGain r Ωr Δr) ^ 2 *
        Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget) ^ 2 /
        (r.hbar * Real.sqrt (totalNoiseSpectralDensity r Ωr Δr)) ^ 2 * h ^ 2 * s.durationT =
      ((r.mu34 / r.hbar) ^ 2 * upsilonGain r Ωr Δr ^ 2 *
        sensingFieldAmp s Ptx h ^ 2 * s.durationT) / totalNoiseSpectralDensity r Ωr Δr := by
    rw [hden_sq, mul_pow]
    calc
      r.mu34 ^ 2 * upsilonGain r Ωr Δr ^ 2 *
        Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget) ^ 2 /
        (r.hbar ^ 2 * totalNoiseSpectralDensity r Ωr Δr) * h ^ 2 * s.durationT
          = (r.mu34 / r.hbar) ^ 2 * upsilonGain r Ωr Δr ^ 2 *
            (Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget) ^ 2 * h ^ 2) * s.durationT /
              totalNoiseSpectralDensity r Ωr Δr := by ring
      _ = ((r.mu34 / r.hbar) ^ 2 * upsilonGain r Ωr Δr ^ 2 * sensingFieldAmp s Ptx h ^ 2 *
          s.durationT) / totalNoiseSpectralDensity r Ωr Δr := by rw [hsq]
  rw [hlhs, hetn_eq, itnSNR_def, totalNoiseSpectralDensity_def]
  have hsum_pos : 0 < etnSpectralDensity r Ωr Δr + itnSpectralDensity r Ωr Δr := by linarith
  have hnum_ne : (r.mu34 / r.hbar) ^ 2 * upsilonGain r Ωr Δr ^ 2 * sensingFieldAmp s Ptx h ^ 2 *
      s.durationT ≠ 0 := by positivity
  field_simp [hetns.ne', hitn.ne', hsum_pos.ne', hnum_ne]
  ring

/-- Classical wireless sensing SNR from eq. `(eq:SNR0)`:
$\mathrm{SNR}_0 = \frac{P_{\rm tx} G_0 A_e h^2}{\sigma_0^2}$. -/
noncomputable def classicSNR (Ptx G0 Ae h sigma0Sq : ℝ) : ℝ :=
  Ptx * G0 * Ae * h ^ 2 / sigma0Sq

lemma classicSNR_def (Ptx G0 Ae h sigma0Sq : ℝ) :
    classicSNR Ptx G0 Ae h sigma0Sq = Ptx * G0 * Ae * h ^ 2 / sigma0Sq := by rfl

/-! ### Verified Errata Counterexamples on Genuine Carriers -/

/-- Counterexample to eq. `(399)`: with $\Omega_p = 1$, $\Omega_c = 1$, $\Omega_{\rm RF} = 1$,
$\Delta_{\rm RF} = 2$, $\gamma_2 = 1$, $\gamma_3 = \gamma_4 = 0$, the exact Lindblad steady-state
density matrix `steadyStateDensity p` satisfies all standing assumptions (`IsDensityMatrix`,
`lindbladRHS = 0`), yet its real coherence `(steadyStateDensity p 0 1).re` differs from the
paper's `coeffA1 * omegaRF^2 * deltaRF^2 / steadyDenom` expression (`4/71` vs `8/71`). -/
theorem erratum_rho12_discrepancy :
    ∃ p : RydbergFourLevel,
      p.omegaP > 0 ∧ p.omegaC > 0 ∧ p.omegaRF > 0 ∧ p.gamma2 > 0 ∧
      p.gamma3 = 0 ∧ p.gamma4 = 0 ∧
      (steadyStateDensity p).IsDensityMatrix ∧
      lindbladRHS p (steadyStateDensity p) = 0 ∧
      (steadyStateDensity p 0 1).re ≠
        coeffA1 p * p.omegaRF ^ 2 * p.deltaRF ^ 2 / steadyDenom p := by
  let p : RydbergFourLevel := ⟨1, 1, 1, 2, 1, 0, 0⟩
  have hden : 0 < steadyDenom p := by
    rw [steadyDenom_def, coeffC1_def, coeffC2_def, coeffC3_def]
    norm_num [p]
  refine ⟨p, by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p], rfl, rfl,
    isDensityMatrix_steadyStateDensity p hden,
    lindbladRHS_steadyStateDensity p rfl rfl, ?_⟩
  rw [steadyStateDensity_0_1]
  have hdenval : steadyDenom p = 71 := by
    rw [steadyDenom_def, coeffC1_def, coeffC2_def, coeffC3_def]
    norm_num [p]
  have hA1 : coeffA1 p = 2 := by rw [coeffA1_def]; norm_num [p]
  have hB1 : coeffB1 p = 1 := by rw [coeffB1_def]; norm_num [p]
  have hre : (((coeffA1 p * p.omegaRF ^ 2 * p.deltaRF : ℝ) +
      Complex.I * (coeffB1 p * p.omegaRF ^ 4 : ℝ)) / (steadyDenom p : ℂ)).re = 4 / 71 := by
    have hnum : (((coeffA1 p * p.omegaRF ^ 2 * p.deltaRF : ℝ) : ℂ) +
        Complex.I * ((coeffB1 p * p.omegaRF ^ 4 : ℝ) : ℂ)) = (4 : ℂ) + Complex.I := by
      rw [hA1, hB1]; norm_num [p]
    rw [hnum, hdenval]
    norm_num [Complex.div_re, Complex.normSq]
  rw [hre, hA1, hdenval]
  norm_num [p]

/-- Counterexample to eq. `(794)–(797)`: for positive system parameters ($\alpha = 1$,
$\omega_0 = 10$, $\tau = 3$, $\tau' = 1$, $t = 0$), the paper's formula
$\frac{1}{2}(\tau - \tau')(\omega_0 - \tau - \tau')\alpha$ fails to satisfy
$\vartheta_{\rm ss}(t; \tau, \tau') = -\omega t - \varphi$. -/
theorem erratum_selfHetPhaseOffset_discrepancy :
    ∃ (s : LfmLink) (τ τ' : ℝ),
      0 < s.alpha ∧ 0 < s.omega0 ∧ 0 < τ' ∧ τ' < τ ∧
      selfHetPhaseDiff s τ τ' 0 ≠
        -(selfHetBeatFreq s τ τ') * 0 -
          (1 / 2 : ℝ) * (τ - τ') * (s.omega0 - τ - τ') * s.alpha := by
  let s : LfmLink := ⟨1, 10, 1, 1, 1, 1, 1, 1, 1, 1⟩
  refine ⟨s, 3, 1, by norm_num [s], by norm_num [s], by norm_num, by norm_num, ?_⟩
  rw [selfHetPhaseDiff_def, lfmPhase_def, lfmPhase_def, selfHetBeatFreq_def]
  norm_num [s]

/-- Counterexample to eq. `(1276)–(1278)`: for physical parameters with $R_T = 2 \ne 1$,
the ratio `itnSNR` dividing by $\sigma_{\rm itn}^2 = q R_T \Pi$ differs from the formula omitting
$R_T$ in the denominator. -/
theorem erratum_itnSNR_loadImpedance_discrepancy :
    ∃ (r : RydbergReceiver) (s : LfmLink) (Ptx h Ωr Δr : ℝ),
      0 < r.vIn ∧ 0 < r.mu34 ∧ 0 < r.hbar ∧ 0 < r.chargeQ ∧
      0 < r.loadImpedance ∧ r.loadImpedance ≠ 1 ∧
      0 < Ptx ∧ 0 < h ∧ 0 < Ωr ∧ 0 < s.durationT ∧ 0 < s.vacuumImpedance ∧ 0 < s.txGainTarget ∧
      upsilonGain r Ωr Δr ≠ 0 ∧
      itnSNR r s Ptx h Ωr Δr ≠
        r.mu34 ^ 2 * upsilonGain r Ωr Δr ^ 2 * s.durationT /
          (r.chargeQ * r.hbar ^ 2 * piReadout r Ωr Δr) * sensingFieldAmp s Ptx h ^ 2 := by
  let a : RydbergFourLevel := ⟨1, 1, 1, 1, 1, 0, 0⟩
  let r : RydbergReceiver := ⟨a, 1, 1, 1, 1, 1, 2, 1⟩
  let s : LfmLink := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
  refine ⟨r, s, 1, 1, 1, 1,
    by norm_num [r], by norm_num [r], by norm_num [r], by norm_num [r],
    by norm_num [r], by norm_num [r], by norm_num, by norm_num, by norm_num,
    by norm_num [s], by norm_num [s], by norm_num [s], ?_, ?_⟩
  · rw [upsilonGain_def]
    have hexp : Real.exp (-readoutExponent r 1 1) ≠ 0 := (Real.exp_pos _).ne'
    have hC1 : coeffC1 r.atomic = 3 := by simp [r, a, coeffC1_def]; norm_num
    have hC2 : coeffC2 r.atomic = 4 := by simp [r, a, coeffC2_def]; norm_num
    have hC3 : coeffC3 r.atomic = 16 := by simp [r, a, coeffC3_def]; norm_num
    have hB1 : coeffB1 r.atomic = 1 := by simp [r, a, coeffB1_def]
    simp only [r, hC1, hC2, hC3, hB1]
    positivity
  · rw [itnSNR_def, itnSpectralDensity_def]
    have hpi : 0 < piReadout r 1 1 := piReadout_pos r (by norm_num [r]) 1 1
    have hups : upsilonGain r 1 1 ≠ 0 := by
      rw [upsilonGain_def]
      have hexp : Real.exp (-readoutExponent r 1 1) ≠ 0 := (Real.exp_pos _).ne'
      have hC1 : coeffC1 r.atomic = 3 := by simp [r, a, coeffC1_def]; norm_num
      have hC2 : coeffC2 r.atomic = 4 := by simp [r, a, coeffC2_def]; norm_num
      have hC3 : coeffC3 r.atomic = 16 := by simp [r, a, coeffC3_def]; norm_num
      have hB1 : coeffB1 r.atomic = 1 := by simp [r, a, coeffB1_def]
      simp only [r, hC1, hC2, hC3, hB1]
      positivity
    have hfield : sensingFieldAmp s 1 1 ^ 2 = 2 := by
      rw [sensingFieldAmp_def, Real.sq_sqrt (by norm_num [s])]
      norm_num [s]
    rw [hfield]
    have hnormL : (r.mu34 / r.hbar) ^ 2 * upsilonGain r 1 1 ^ 2 * 2 * s.durationT /
        (r.chargeQ * r.loadImpedance * piReadout r 1 1) =
        upsilonGain r 1 1 ^ 2 / piReadout r 1 1 := by
      simp [r, s]; ring
    have hnormR : r.mu34 ^ 2 * upsilonGain r 1 1 ^ 2 * s.durationT /
        (r.chargeQ * r.hbar ^ 2 * piReadout r 1 1) * 2 =
        2 * (upsilonGain r 1 1 ^ 2 / piReadout r 1 1) := by
      simp [r, s]; ring
    rw [hnormL, hnormR]
    have hpos : 0 < upsilonGain r 1 1 ^ 2 / piReadout r 1 1 := by positivity
    linarith

/-- State of the Primal-Dual Subgradient (PDS) iteration $(\mathbf{p}^i, \upsilon^i,
\boldsymbol{\nu}^i)$ in Appendix D. -/
@[ext]
structure PdsIterate (S : ℕ) where
  /-- Current power trajectory $\mathbf{p}$. -/
  power : Fin S → ℝ
  /-- Multiplier $\upsilon$ for the average power constraint `(C1)`. -/
  upsilon : ℝ
  /-- Multiplier vector $\boldsymbol{\nu}$ for the nonnegativity constraints `(C2)`. -/
  nu : Fin S → ℝ

end Papers.arxiv_2504_21234
