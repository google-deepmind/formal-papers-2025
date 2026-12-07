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

public import Papers.arxiv_2504_21234.Defs
public import Papers.arxiv_2504_21234.Algorithm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Heterodyne Quantum Wireless Sensing: Physical Bridges and Linearization

Formalizes the physical-layer signal bridges, linearization derivations, bandwidth comparison,
and NLS/CRLB analytic derivative justifications in Sections II, III, and IV of Cui, Zeng, Wang,
and Huang (`arXiv:2504.21234v2`) under standard Lean axioms.

## Source correspondence

- Section II-A (`sec:2.1`), eqs. `(eq:LFM)`–`(eq:SNR0)`:
  `wavelength`, `roundtripDelay`, `lfmSignal`.
- Section II-B (`eq:lindblad`)–`(eq:signal_model)`:
  `fourLevelHamiltonian`, `lindblad_eq_lindbladRHS`, `opticalDepthConst`,
  `equivInputVoltage`, `probeOutPower`, `photocurrent`, `tiaOutputVoltage_eq`,
  `tiaOutputVoltage_eq_piReadout`, `boseEinsteinOccupation`, `etnVacuumFieldSq`,
  `hetPhaseDiff`, `norm_add_mul_exp_I_mul`, `hasDerivAt_piReadout_superposition`,
  `hasDerivAt_piReadout_fieldLinearization`, `example1_singleTone_phaseDiff`,
  `example1_unambiguous_range_iff`.
- Section III-A/B (`eq:Rabi`)–`(eq:ybar)`:
  `heterodyne_instBandwidth_le_half`, `selfHet_instBandwidth_lt_half`,
  `singleTargetLinearizedVoltage`, `singleTargetLinearizedVoltage_normalized_eq`.
- Section II-B (`eq:lindblad`), (`399`) erratum verification:
  `lindbladRHS_unique_at_erratum_witness`, `erratum_rho12_unique_steadyState_discrepancy`,
  `erratum_rho12_nonzero_gamma3_gamma4`, `exists_steadyState_nonzero_gamma3_gamma4`.
- Section IV (`eq:P0`), `(eq:h_opt)`, `(eq:P2)`, `(eq:phi)`, `(eq:FIM)`:
  `integral_mul_cos_sq_pos`, `hasDerivAt_nlsObjective_h`, `deriv_nlsObjective_h_eq_zero_iff`,
  `hasDerivAt_coarseObjectiveP2_phi`, `deriv_coarseObjectiveP2_phi_eq_zero`,
  `selfHetSignalModel`, `hasDerivAt_selfHetSignal_params`.

## Formalization Notes

1. `lindbladRHS_unique_at_erratum_witness` and `erratum_rho12_unique_steadyState_discrepancy`
   establish that at `p = ⟨1, 1, 1, 2, 1, 0, 0⟩`, `steadyStateDensity p` is the unique
   trace-1 solution of `lindbladRHS p ρ = 0`, so no steady-state solution matches the
   $\Delta_{\rm RF}^2$ numerator printed in eq. `(399)`.
2. `erratum_rho12_nonzero_gamma3_gamma4` and `exists_steadyState_nonzero_gamma3_gamma4` verify
   that at `p = ⟨1, 1, 1, 0, 1, 1, 1⟩` (with $\gamma_2, \gamma_3, \gamma_4 > 0$), a genuine
   trace-1 density-matrix steady state exists and satisfies `(ρ 0 1).im = 2/7 ≠ 1/7`.
-/

public section

namespace Papers.arxiv_2504_21234

open Complex Real Matrix MeasureTheory Filter
open scoped Topology ComplexOrder

/-! ### Section II-A & II-B: Waveform, Hamiltonian, Optical Readout, and Noise Bridges -/

/-- Carrier wavelength $\lambda_0 = \frac{2\pi c}{\omega_0}$ at start frequency $\omega_0$. -/
noncomputable def wavelength (c omega0 : ℝ) : ℝ := 2 * Real.pi * c / omega0

lemma wavelength_def (c omega0 : ℝ) :
    wavelength c omega0 = 2 * Real.pi * c / omega0 := by rfl

/-- Roundtrip target propagation delay $\tau = \frac{2L}{c}$ (Section II-A). -/
noncomputable def roundtripDelay (s : LfmLink) (L : ℝ) : ℝ := 2 * L / s.speedOfLight

lemma roundtripDelay_def (s : LfmLink) (L : ℝ) :
    roundtripDelay s L = 2 * L / s.speedOfLight := by rfl

/-- Recovering range $L$ from roundtrip delay $\tau = \frac{2L}{c}$. -/
theorem estimatedRangeFromDelay_roundtripDelay (s : LfmLink) (L : ℝ)
    (hc : s.speedOfLight ≠ 0) :
    estimatedRangeFromDelay s (roundtripDelay s L) = L := by
  rw [estimatedRangeFromDelay_def, roundtripDelay_def]
  field_simp [hc]

/-- Transmitted LFM complex baseband signal $s_0(t) = \sqrt{P_{\rm tx}} e^{j\vartheta_0(t)}$
from eq. `(eq:LFM)`. -/
noncomputable def lfmSignal (Ptx : ℝ) (s : LfmLink) (t : ℝ) : ℂ :=
  (Real.sqrt Ptx : ℂ) * Complex.exp (Complex.I * (lfmPhase s t : ℂ))

lemma lfmSignal_def (Ptx : ℝ) (s : LfmLink) (t : ℝ) :
    lfmSignal Ptx s t = (Real.sqrt Ptx : ℂ) * Complex.exp (Complex.I * (lfmPhase s t : ℂ)) := by
  rfl

/-- Instantaneous envelope magnitude of the LFM signal equals $\sqrt{P_{\rm tx}}$. -/
theorem norm_lfmSignal (Ptx : ℝ) (s : LfmLink) (t : ℝ) :
    ‖lfmSignal Ptx s t‖ = Real.sqrt Ptx := by
  rw [lfmSignal_def, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (Real.sqrt_nonneg Ptx)]

/-- Instantaneous power of the LFM signal equals $P_{\rm tx}$ when $0 \le P_{\rm tx}$. -/
theorem norm_sq_lfmSignal (Ptx : ℝ) (s : LfmLink) (t : ℝ) (hP : 0 ≤ Ptx) :
    ‖lfmSignal Ptx s t‖ ^ 2 = Ptx := by
  rw [norm_lfmSignal, Real.sq_sqrt hP]

/-- Full system Hamiltonian $\mathbf{H} = \hbar (\mathbf{H}/\hbar)$
from eq. `(eq:hamiltonian)`. -/
noncomputable def fourLevelHamiltonian (hbar : ℝ) (p : RydbergFourLevel) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (hbar : ℂ) • fourLevelHamiltonianNorm p

lemma fourLevelHamiltonian_def (hbar : ℝ) (p : RydbergFourLevel) :
    fourLevelHamiltonian hbar p = (hbar : ℂ) • fourLevelHamiltonianNorm p := by rfl

/-- `fourLevelHamiltonian` is Hermitian for any real $\hbar$. -/
theorem isHermitian_fourLevelHamiltonian (hbar : ℝ) (p : RydbergFourLevel) :
    (fourLevelHamiltonian hbar p).IsHermitian := by
  rw [fourLevelHamiltonian_def]
  change ((hbar : ℂ) • fourLevelHamiltonianNorm p)ᴴ = (hbar : ℂ) • fourLevelHamiltonianNorm p
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isHermitian_fourLevelHamiltonianNorm p).eq]

/-- Equivalence between the unnormalized Lindblad master equation `(eq:lindblad)`
$\frac{-j}{\hbar}[\mathbf{H}, \boldsymbol{\rho}] + \mathcal{L}$ and `lindbladRHS p ρ`
whenever $\hbar \ne 0$. -/
theorem lindblad_eq_lindbladRHS (hbar : ℝ) (p : RydbergFourLevel)
    (ρ : Matrix (Fin 4) (Fin 4) ℂ) (hhb : hbar ≠ 0) :
    (-Complex.I / (hbar : ℂ)) •
        (fourLevelHamiltonian hbar p * ρ - ρ * fourLevelHamiltonian hbar p) +
      relaxationOp p ρ =
      lindbladRHS p ρ := by
  have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhb
  rw [fourLevelHamiltonian_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul,
    div_mul_cancel₀ _ hhc, lindbladRHS_def]

/-- Optical depth constant
$C_0 = \frac{2 N_0 \mu_{12}^2 k_p d}{\varepsilon_0 \hbar \Omega_p}$ (Section II-B(ii)). -/
noncomputable def opticalDepthConst (N0 mu12 kp d eps0 hbar omegaP : ℝ) : ℝ :=
  2 * N0 * mu12 ^ 2 * kp * d / (eps0 * hbar * omegaP)

lemma opticalDepthConst_def (N0 mu12 kp d eps0 hbar omegaP : ℝ) :
    opticalDepthConst N0 mu12 kp d eps0 hbar omegaP =
      2 * N0 * mu12 ^ 2 * kp * d / (eps0 * hbar * omegaP) := by rfl

/-- Equivalent input voltage $V_{\rm in} = \frac{R_T q \eta}{\hbar \omega_p} P_{\rm in}$
(Section II-B(ii)). -/
noncomputable def equivInputVoltage (RT q eta hbar omegaP Pin : ℝ) : ℝ :=
  RT * q * eta / (hbar * omegaP) * Pin

lemma equivInputVoltage_def (RT q eta hbar omegaP Pin : ℝ) :
    equivInputVoltage RT q eta hbar omegaP Pin = RT * q * eta / (hbar * omegaP) * Pin := by rfl

/-- Probe output power $P_{\rm out} = P_{\rm in} \exp(-C_0 \Im(\rho_{12}))$ from eq. `(409)`. -/
noncomputable def probeOutPower (Pin C0 imRho12 : ℝ) : ℝ :=
  Pin * Real.exp (-C0 * imRho12)

lemma probeOutPower_def (Pin C0 imRho12 : ℝ) :
    probeOutPower Pin C0 imRho12 = Pin * Real.exp (-C0 * imRho12) := by rfl

/-- Photodetector photocurrent $I_{\rm out} = \frac{q \eta}{\hbar \omega_p} P_{\rm out}$. -/
noncomputable def photocurrent (q eta hbar omegaP Pout : ℝ) : ℝ :=
  q * eta / (hbar * omegaP) * Pout

lemma photocurrent_def (q eta hbar omegaP Pout : ℝ) :
    photocurrent q eta hbar omegaP Pout = q * eta / (hbar * omegaP) * Pout := by rfl

/-- TIA output voltage algebraic bridge `(409)`–`(418)`:
$R_T I_{\rm out} = V_{\rm in} \exp(-C_0 \Im(\rho_{12}))$. -/
theorem tiaOutputVoltage_eq (RT q eta hbar omegaP Pin C0 imRho12 : ℝ) :
    RT * photocurrent q eta hbar omegaP (probeOutPower Pin C0 imRho12) =
      equivInputVoltage RT q eta hbar omegaP Pin * Real.exp (-C0 * imRho12) := by
  rw [photocurrent_def, probeOutPower_def, equivInputVoltage_def]
  ring

/-- Equality between the physical TIA output voltage and `piReadout r Ω Δ` when
$C_0 = r.\mathrm{constC0}$, $V_{\rm in} = r.\mathrm{vIn}$, and $\Im(\rho_{12})$ equals the
steady-state density coherence entry `(0, 1)` (eqs. `(409)`–`(424)`). -/
theorem tiaOutputVoltage_eq_piReadout (r : RydbergReceiver)
    (RT q eta hbar omegaP Pin C0 imRho12 Ω Δ : ℝ)
    (hC0 : C0 = r.constC0) (hv : r.vIn = equivInputVoltage RT q eta hbar omegaP Pin)
    (him : imRho12 = (steadyStateDensity { r.atomic with omegaRF := Ω, deltaRF := Δ } 0 1).im) :
    RT * photocurrent q eta hbar omegaP (probeOutPower Pin C0 imRho12) = piReadout r Ω Δ := by
  rw [tiaOutputVoltage_eq, hC0, ← hv, him, piReadout_eq_exp_neg_im]

/-- Bose-Einstein thermal photon occupation number
$n_{\rm th} = 1 / (\exp(\hbar \omega_0 / (k_B T_E)) - 1)$ (Section II-B(ii), line `553`). -/
noncomputable def boseEinsteinOccupation (hbar omega0 kB TE : ℝ) : ℝ :=
  1 / (Real.exp (hbar * omega0 / (kB * TE)) - 1)

lemma boseEinsteinOccupation_def (hbar omega0 kB TE : ℝ) :
    boseEinsteinOccupation hbar omega0 kB TE =
      1 / (Real.exp (hbar * omega0 / (kB * TE)) - 1) := by rfl

/-- External thermal and vacuum electric field variance
$\langle E_I^2 \rangle = \frac{\hbar \omega_0^3}{\pi \varepsilon_0 c^3}(2 n_{\rm th} + 1)$
(line `553`). -/
noncomputable def etnVacuumFieldSq (hbar omega0 eps0 c kB TE : ℝ) : ℝ :=
  hbar * omega0 ^ 3 / (Real.pi * eps0 * c ^ 3) *
    (2 * boseEinsteinOccupation hbar omega0 kB TE + 1)

lemma etnVacuumFieldSq_def (hbar omega0 eps0 c kB TE : ℝ) :
    etnVacuumFieldSq hbar omega0 eps0 c kB TE =
      hbar * omega0 ^ 3 / (Real.pi * eps0 * c ^ 3) *
        (2 * boseEinsteinOccupation hbar omega0 kB TE + 1) := by rfl

/-- Positivity of `boseEinsteinOccupation` and `etnVacuumFieldSq` under physical positivity
assumptions. -/
theorem etnVacuumFieldSq_pos (hbar omega0 eps0 c kB TE : ℝ)
    (hhb : 0 < hbar) (hω : 0 < omega0) (hε : 0 < eps0) (hc : 0 < c)
    (hk : 0 < kB) (hT : 0 < TE) :
    0 < boseEinsteinOccupation hbar omega0 kB TE ∧
      0 < etnVacuumFieldSq hbar omega0 eps0 c kB TE := by
  have hexp : 1 < Real.exp (hbar * omega0 / (kB * TE)) := Real.one_lt_exp_iff.mpr (by positivity)
  have hnth : 0 < boseEinsteinOccupation hbar omega0 kB TE := by
    rw [boseEinsteinOccupation_def]
    exact one_div_pos.mpr (sub_pos.mpr hexp)
  refine ⟨hnth, ?_⟩
  rw [etnVacuumFieldSq_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-! ### Section II-B(iii) & III-A/B: Superposition Norm, Taylor Linearization, Example 1,
Bandwidth, and Single-Target `(eq:ybar)` -/

/-- Heterodyne phase difference function
$\vartheta_{\rm sr}(t; \tau, \tau') = \vartheta_{\rm s}(t - \tau) - \omega_{\rm r} t +
\omega_{\rm r} \tau'$ from eq. `(eq:Omega_RF)`. -/
def hetPhaseDiff (omegaR τ τ' : ℝ) (ϑs : ℝ → ℝ) (t : ℝ) : ℝ :=
  ϑs (t - τ) - omegaR * t + omegaR * τ'

lemma hetPhaseDiff_def (omegaR τ τ' : ℝ) (ϑs : ℝ → ℝ) (t : ℝ) :
    hetPhaseDiff omegaR τ τ' ϑs t = ϑs (t - τ) - omegaR * t + omegaR * τ' := by rfl

/-- Law-of-cosines complex superposition norm identity from eqs. `(eq:Omega_RF)` and `(eq:Rabi)`:
$\|\Omega_r + \Omega_s e^{j\vartheta}\| = \sqrt{\Omega_r^2 + 2\Omega_r\Omega_s\cos\vartheta +
\Omega_s^2}$. -/
theorem norm_add_mul_exp_I_mul (Ωr Ωs ϑ : ℝ) :
    ‖(Ωr : ℂ) + (Ωs : ℂ) * Complex.exp (Complex.I * (ϑ : ℂ))‖ =
      Real.sqrt (Ωr ^ 2 + 2 * Ωr * Ωs * Real.cos ϑ + Ωs ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hre : ((Ωr : ℂ) + (Ωs : ℂ) * Complex.exp (Complex.I * (ϑ : ℂ))).re =
      Ωr + Ωs * Real.cos ϑ := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
  have him : ((Ωr : ℂ) + (Ωs : ℂ) * Complex.exp (Complex.I * (ϑ : ℂ))).im =
      Ωs * Real.sin ϑ := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
  rw [hre, him]
  congr 1
  have htrig : Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2 = 1 := Real.cos_sq_add_sin_sq ϑ
  nlinarith [sq (Ωs * Real.cos ϑ), sq (Ωs * Real.sin ϑ)]

/-- Factoring the reference carrier phase out of the complex superposition norm in
eqs. `(eq:Omega_RF)` and `(eq:Rabi)`. -/
theorem norm_superposition_exp_I (Er Es φr φs : ℝ) :
    ‖(Er : ℂ) * Complex.exp (Complex.I * (φr : ℂ)) +
        (Es : ℂ) * Complex.exp (Complex.I * (φs : ℂ))‖ =
      ‖(Er : ℂ) + (Es : ℂ) * Complex.exp (Complex.I * ((φs - φr : ℝ) : ℂ))‖ := by
  have hfac :
      (Er : ℂ) * Complex.exp (Complex.I * (φr : ℂ)) +
          (Es : ℂ) * Complex.exp (Complex.I * (φs : ℂ)) =
        Complex.exp (Complex.I * (φr : ℂ)) *
          ((Er : ℂ) + (Es : ℂ) * Complex.exp (Complex.I * ((φs - φr : ℝ) : ℂ))) := by
    rw [mul_add, mul_comm (Complex.exp _) (Er : ℂ), mul_left_comm (Complex.exp _),
      ← Complex.exp_add]
    congr 2
    rw [← mul_add, ← Complex.ofReal_add, add_sub_cancel]
  rw [hfac, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Rigorous first-order Taylor linearization `(a)` in `(eq:signal_model)` and `(eq:shsy)` with
respect to weak sensing Rabi frequency $\varepsilon = \Omega_{\rm s} \to 0$. -/
theorem hasDerivAt_piReadout_superposition (r : RydbergReceiver) (Ωr Δr ϑ : ℝ)
    (hΩ : 0 < Ωr)
    (hden : coeffC1 r.atomic * Ωr ^ 4 + coeffC2 r.atomic * Ωr ^ 2 +
      coeffC3 r.atomic * Δr ^ 2 ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ piReadout r ‖(Ωr : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (ϑ : ℂ))‖ Δr)
      (upsilonGain r Ωr Δr * Real.cos ϑ) 0 := by
  let g : ℝ → ℝ := fun ε ↦ Ωr ^ 2 + 2 * Ωr * ε * Real.cos ϑ + ε ^ 2
  have hg0 : g 0 = Ωr ^ 2 := by simp [g]
  have hgne : g 0 ≠ 0 := by rw [hg0]; exact pow_ne_zero 2 hΩ.ne'
  have hg_deriv : HasDerivAt g (2 * Ωr * Real.cos ϑ) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ (2 * Ωr * Real.cos ϑ) * ε) (2 * Ωr * Real.cos ϑ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Ωr * Real.cos ϑ)
    have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hsum := ((hasDerivAt_const (0 : ℝ) (Ωr ^ 2)).add h1).add h2
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
    · dsimp [g]; ring
    · ring
  have hsqrt : HasDerivAt (fun ε : ℝ ↦ Real.sqrt (g ε)) (Real.cos ϑ) 0 := by
    have hs := hg_deriv.sqrt hgne
    rw [hg0, Real.sqrt_sq hΩ.le] at hs
    refine hs.congr_deriv ?_
    field_simp [hΩ.ne']
  have hpi : HasDerivAt (fun ε ↦ piReadout r (Real.sqrt (g ε)) Δr)
      (upsilonGain r Ωr Δr * Real.cos ϑ) 0 := by
    have hg_sqrt : Real.sqrt (g 0) = Ωr := by rw [hg0, Real.sqrt_sq hΩ.le]
    have h1 : HasDerivAt (fun x ↦ piReadout r x Δr) (upsilonGain r (Real.sqrt (g 0)) Δr)
        (Real.sqrt (g 0)) := by
      rw [hg_sqrt]
      exact hasDerivAt_piReadout r Ωr Δr hden
    have hcomp := h1.comp (0 : ℝ) hsqrt
    rwa [hg_sqrt] at hcomp
  have heq :
      (fun ε : ℝ ↦ piReadout r ‖(Ωr : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (ϑ : ℂ))‖ Δr) =
        (fun ε : ℝ ↦ piReadout r (Real.sqrt (g ε)) Δr) :=
    funext fun ε ↦ by rw [norm_add_mul_exp_I_mul]
  rw [heq]
  exact hpi

/-- Electric-field-amplitude first-order linearization `(a)` in `(eq:signal_model)` and
`(eq:shsy)` at $E_{\rm s} = 0$:
$\partial_{E_{\rm s}} \Pi(|\Omega_r + \frac{\mu_{34}}{\hbar} E_{\rm s} e^{j\vartheta}|, \Delta_r)
\big|_{E_{\rm s}=0} = \frac{\mu_{34}}{\hbar}\Upsilon(\Omega_r, \Delta_r)\cos\vartheta$. -/
theorem hasDerivAt_piReadout_fieldLinearization (r : RydbergReceiver) (Ωr Δr ϑ : ℝ)
    (hΩ : 0 < Ωr)
    (hden : coeffC1 r.atomic * Ωr ^ 4 + coeffC2 r.atomic * Ωr ^ 2 +
      coeffC3 r.atomic * Δr ^ 2 ≠ 0) :
    HasDerivAt
      (fun Es : ℝ ↦
        piReadout r ‖(Ωr : ℂ) + (((r.mu34 / r.hbar) * Es : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ϑ : ℂ))‖ Δr)
      ((r.mu34 / r.hbar) * upsilonGain r Ωr Δr * Real.cos ϑ) 0 := by
  have hlin : HasDerivAt (fun Es : ℝ ↦ (r.mu34 / r.hbar) * Es) (r.mu34 / r.hbar) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (r.mu34 / r.hbar)
  have hbase := hasDerivAt_piReadout_superposition r Ωr Δr ϑ hΩ hden
  rw [← show (r.mu34 / r.hbar) * 0 = 0 by ring] at hbase
  exact (hbase.comp (0 : ℝ) hlin).congr_deriv (by ring)

/-- Example 1 (`579`–`583`): single-tone sensing phase difference
$\vartheta_{\rm sr}(t; \tau, \tau') = (\omega_{\rm s} - \omega_{\rm r})t - \omega_{\rm s}\tau +
\omega_{\rm r}\tau'$. -/
theorem example1_singleTone_phaseDiff (omegaR ωs τ τ' t : ℝ) :
    hetPhaseDiff omegaR τ τ' (fun u ↦ ωs * u) t = (ωs - omegaR) * t - ωs * τ + omegaR * τ' := by
  rw [hetPhaseDiff_def]
  ring

/-- Example 1 (`586`–`592`): single-tone unambiguous range inequality
$\frac{2 L \omega_{\rm s}}{c} < 2\pi \iff L < \frac{\pi c}{\omega_{\rm s}}$ for
$\omega_{\rm s} > 0$ and $c > 0$. -/
theorem example1_unambiguous_range_iff (ωs c L : ℝ) (hω : 0 < ωs) (hc : 0 < c) :
    2 * L * ωs / c < 2 * Real.pi ↔ L < Real.pi * c / ωs := by
  rw [div_lt_iff₀ hc, lt_div_iff₀ hω]
  constructor <;> intro h <;> linarith

/-- Heterodyne instantaneous bandwidth bound (`907`–`914`): with reference frequency
$\omega_{\rm r} = \omega_0 + \frac{1}{2}\alpha T$ centered in the LFM sweep, the instantaneous
heterodyne frequency gap satisfies $|\alpha t + \omega_0 - \omega_{\rm r}|/(2\pi) \le B / 2$
for all $t \in [0, T]$ and attains $B / 2$ at $t = 0$ and $t = T$. -/
theorem heterodyne_instBandwidth_le_half (s : LfmLink) (hα : 0 ≤ s.alpha)
    (hT : 0 < s.durationT) :
    let ωr := s.omega0 + (1 / 2 : ℝ) * s.alpha * s.durationT
    (∀ t ∈ Set.Icc 0 s.durationT, |s.alpha * t + s.omega0 - ωr| / (2 * Real.pi) ≤
        lfmBandwidth s / 2) ∧
      |s.alpha * 0 + s.omega0 - ωr| / (2 * Real.pi) = lfmBandwidth s / 2 ∧
      |s.alpha * s.durationT + s.omega0 - ωr| / (2 * Real.pi) = lfmBandwidth s / 2 := by
  dsimp only
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have heq : ∀ t : ℝ, s.alpha * t + s.omega0 - (s.omega0 + (1 / 2 : ℝ) * s.alpha * s.durationT) =
      s.alpha * (t - s.durationT / 2) := fun t ↦ by ring
  refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
  · rw [heq, abs_mul, abs_of_nonneg hα, lfmBandwidth_def]
    have habs : |t - s.durationT / 2| ≤ s.durationT / 2 :=
      abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmul : s.alpha * |t - s.durationT / 2| ≤ s.alpha * (s.durationT / 2) :=
      mul_le_mul_of_nonneg_left habs hα
    rw [div_le_div_iff₀ hpi two_pos, div_mul_cancel₀ _ hpi.ne']
    linarith
  · rw [heq, zero_sub, abs_mul, abs_neg, abs_of_nonneg hα, abs_of_pos (half_pos hT),
      lfmBandwidth_def]
    ring
  · rw [heq, show s.durationT - s.durationT / 2 = s.durationT / 2 by ring, abs_mul,
      abs_of_nonneg hα, abs_of_pos (half_pos hT), lfmBandwidth_def]
    ring

/-- Self-heterodyne instantaneous bandwidth contraction (`915`–`926`): using
`selfHetBeatFreq_div_two_pi`, whenever $|\tau - \tau'| < T / 2$ and $\alpha > 0$, the atomic
autocorrelator beat frequency satisfies $|\omega| / (2\pi) < B / 2$. -/
theorem selfHet_instBandwidth_lt_half (s : LfmLink) (τ τ' : ℝ)
    (hα : 0 < s.alpha) (hT : 0 < s.durationT) (hτ : |τ - τ'| < s.durationT / 2) :
    |selfHetBeatFreq s τ τ'| / (2 * Real.pi) < lfmBandwidth s / 2 := by
  have hdiv : selfHetBeatFreq s τ τ' / (2 * Real.pi) =
      ((τ - τ') / s.durationT) * lfmBandwidth s :=
    selfHetBeatFreq_div_two_pi s hT.ne' τ τ'
  have hB : 0 < lfmBandwidth s := by rw [lfmBandwidth_def]; positivity
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  calc |selfHetBeatFreq s τ τ'| / (2 * Real.pi)
      = |selfHetBeatFreq s τ τ' / (2 * Real.pi)| := by
          rw [abs_div, abs_of_pos hpi]
    _ = |((τ - τ') / s.durationT) * lfmBandwidth s| := by rw [hdiv]
    _ = (|τ - τ'| / s.durationT) * lfmBandwidth s := by
          rw [abs_mul, abs_div, abs_of_pos hT, abs_of_pos hB]
    _ < (1 / 2 : ℝ) * lfmBandwidth s := by
          have hfrac : |τ - τ'| / s.durationT < 1 / 2 := by
            rw [div_lt_div_iff₀ hT two_pos]
            linarith
          exact mul_lt_mul_of_pos_right hfrac hB
    _ = lfmBandwidth s / 2 := by ring

/-- Single-target linearized output voltage `(eq:shsy)`. -/
noncomputable def singleTargetLinearizedVoltage (r : RydbergReceiver) (s : LfmLink)
    (Ptx Ωr Δr h τ τ' t noise : ℝ) : ℝ :=
  piReadout r Ωr Δr +
    (r.mu34 / r.hbar) * upsilonGain r Ωr Δr * sensingFieldAmp s Ptx h *
      Real.cos (selfHetPhaseDiff s τ τ' t) + noise

lemma singleTargetLinearizedVoltage_def (r : RydbergReceiver) (s : LfmLink)
    (Ptx Ωr Δr h τ τ' t noise : ℝ) :
    singleTargetLinearizedVoltage r s Ptx Ωr Δr h τ τ' t noise =
      piReadout r Ωr Δr +
        (r.mu34 / r.hbar) * upsilonGain r Ωr Δr * sensingFieldAmp s Ptx h *
          Real.cos (selfHetPhaseDiff s τ τ' t) + noise := by rfl

/-- Single-target `singleTargetLinearizedVoltage` coincides with the $M = 1$ specialization of
`multiTargetReadoutVoltage`. -/
theorem singleTargetLinearizedVoltage_eq_multiTarget (r : RydbergReceiver) (s : LfmLink)
    (Ptx Ωr Δr h τ τ' t noise : ℝ) :
    singleTargetLinearizedVoltage r s Ptx Ωr Δr h τ τ' t noise =
      multiTargetReadoutVoltage r s Ptx Ωr Δr τ' t (fun _ : Fin 1 ↦ h) (fun _ : Fin 1 ↦ τ)
        noise := by
  rw [singleTargetLinearizedVoltage_def, multiTargetReadoutVoltage_def, Fin.sum_univ_one]
  ring

/-- Normalization of the single-target linearized voltage `(eq:shsy)` to `(eq:ybar)`. -/
theorem singleTargetLinearizedVoltage_normalized_eq (r : RydbergReceiver) (s : LfmLink)
    (Ptx Ωr Δr h τ τ' t noise : ℝ)
    (hP : 0 ≤ Ptx) (hZ : 0 ≤ s.vacuumImpedance) (hG : 0 ≤ s.txGainTarget)
    (hh : 0 ≤ h) (hhb : r.hbar ≠ 0) (hσ : 0 < totalNoiseSpectralDensity r Ωr Δr) :
    (singleTargetLinearizedVoltage r s Ptx Ωr Δr h τ τ' t noise - piReadout r Ωr Δr) /
        Real.sqrt (totalNoiseSpectralDensity r Ωr Δr) =
      normalizedGain r s Ptx Ωr Δr * h *
          Real.cos (selfHetBeatFreq s τ τ' * t + selfHetPhaseOffset s τ τ') +
        noise / Real.sqrt (totalNoiseSpectralDensity r Ωr Δr) := by
  have hσs : Real.sqrt (totalNoiseSpectralDensity r Ωr Δr) ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  rw [singleTargetLinearizedVoltage_def, normalizedGain_def, sensingFieldAmp_def,
    selfHetPhaseDiff_eq]
  have hfield : Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget * h ^ 2) =
      Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget) * h := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh]
  have hcos : Real.cos (-(selfHetBeatFreq s τ τ') * t - selfHetPhaseOffset s τ τ') =
      Real.cos (selfHetBeatFreq s τ τ' * t + selfHetPhaseOffset s τ τ') := by
    rw [show -(selfHetBeatFreq s τ τ') * t - selfHetPhaseOffset s τ τ' =
        -(selfHetBeatFreq s τ τ' * t + selfHetPhaseOffset s τ τ') by ring, Real.cos_neg]
  rw [hfield, hcos]
  field_simp [hhb, hσs]
  ring

/-! ### Erratum #1: Steady-State Uniqueness and Nonzero $\gamma_3, \gamma_4$ Verification -/

private lemma lindbladRHS_sub (p : RydbergFourLevel) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    lindbladRHS p (A - B) = lindbladRHS p A - lindbladRHS p B := by
  have hrel : relaxationOp p (A - B) = relaxationOp p A - relaxationOp p B := by
    ext i j
    simp only [Matrix.sub_apply, relaxationOp_apply]
    split_ifs
    · fin_cases i <;> ring
    · ring
  rw [lindbladRHS_def, lindbladRHS_def, lindbladRHS_def, Matrix.mul_sub, Matrix.sub_mul, hrel]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma lindbladRHS_entry_eq {p : RydbergFourLevel} {ρ : Matrix (Fin 4) (Fin 4) ℂ}
    (h : lindbladRHS p ρ = 0) (i j : Fin 4) :
    -Complex.I *
        (∑ k : Fin 4, fourLevelHamiltonianNorm p i k * ρ k j -
          ∑ k : Fin 4, ρ i k * fourLevelHamiltonianNorm p k j) +
      relaxationOp p ρ i j = 0 := by
  have h0 := congrFun (congrFun h i) j
  rwa [lindbladRHS_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, Matrix.zero_apply] at h0

/-- Uniqueness of the trace-1 steady-state solution of `lindbladRHS` at the Erratum #1 witness
`p = ⟨1, 1, 1, 2, 1, 0, 0⟩`. -/
theorem lindbladRHS_unique_at_erratum_witness :
    let p : RydbergFourLevel := ⟨1, 1, 1, 2, 1, 0, 0⟩
    ∀ ρ : Matrix (Fin 4) (Fin 4) ℂ, lindbladRHS p ρ = 0 → ρ.trace = 1 →
      ρ = steadyStateDensity p := by
  intro p ρ hρ htr
  have hden : 0 < steadyDenom p := by
    rw [steadyDenom_def, coeffC1_def, coeffC2_def, coeffC3_def]
    norm_num [p]
  have hdm := (Matrix.isDensityMatrix_iff).mp (isDensityMatrix_steadyStateDensity p hden)
  let Δ : Matrix (Fin 4) (Fin 4) ℂ := ρ - steadyStateDensity p
  have hLΔ : lindbladRHS p Δ = 0 := by
    dsimp [Δ]
    rw [lindbladRHS_sub, hρ, lindbladRHS_steadyStateDensity p rfl rfl, sub_zero]
  have hTrΔ : Δ.trace = 0 := by
    dsimp [Δ]
    rw [Matrix.trace_sub, htr, hdm.2, sub_self]
  have htr_sum : Δ 0 0 + Δ 1 1 + Δ 2 2 + Δ 3 3 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four, add_assoc] using hTrΔ
  have hentry : ∀ i j : Fin 4,
      -Complex.I *
          (∑ k : Fin 4, fourLevelHamiltonianNorm p i k * Δ k j -
            ∑ k : Fin 4, Δ i k * fourLevelHamiltonianNorm p k j) +
        relaxationOp p Δ i j = 0 := fun i j ↦ lindbladRHS_entry_eq hLΔ i j
  have e00 := hentry 0 0
  have e01 := hentry 0 1
  have e02 := hentry 0 2
  have e03 := hentry 0 3
  have e10 := hentry 1 0
  have e11 := hentry 1 1
  have e12 := hentry 1 2
  have e13 := hentry 1 3
  have e20 := hentry 2 0
  have e21 := hentry 2 1
  have e22 := hentry 2 2
  have e23 := hentry 2 3
  have e30 := hentry 3 0
  have e31 := hentry 3 1
  have e32 := hentry 3 2
  have e33 := hentry 3 3
  simp only [Fin.sum_univ_four, fourLevelHamiltonianNorm_apply, relaxationOp_apply,
    levelDecay_apply] at e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23 e30 e31 e32 e33
  norm_num [p] at e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23 e30 e31 e32 e33
  have h32 : Δ 3 2 = Δ 2 3 := by linear_combination -2 * e33
  have h21 : Δ 2 1 = Δ 1 2 := by linear_combination -2 * e22 - 2 * e33
  have h13_31 : Δ 1 3 = Δ 3 1 := by linear_combination 2 * e23 + 2 * e32 + 4 * h32
  have h33 : Δ 3 3 = Δ 2 2 - Δ 1 3 - 4 * Δ 2 3 := by linear_combination 2 * e23
  have h03 : Δ 0 3 = Δ 1 2 - Δ 0 1 := by linear_combination -2 * e02
  have h30 : Δ 3 0 = Δ 1 2 - Δ 1 0 := by linear_combination 2 * e20 + h21
  have h11 : 2 * Δ 1 1 = Complex.I * (Δ 1 0 - Δ 0 1) := by linear_combination 2 * e00
  have h13_val : Δ 1 3 = Δ 0 2 - 4 * Δ 0 3 := by linear_combination 2 * e03
  have h31_val : Δ 3 1 = Δ 2 0 - 4 * Δ 3 0 := by linear_combination -2 * e30
  have mulI : ∀ {z : ℂ}, z = 0 → Complex.I * z = 0 := fun h ↦ by rw [h, mul_zero]
  have f01 := mulI e01
  have f10 := mulI e10
  have f12 := mulI e12
  have f21 := mulI e21
  have f13 := mulI e13
  have f31 := mulI e31
  ring_nf at f01 f10 f12 f21 f13 f31
  simp only [Complex.I_sq] at f01 f10 f12 f21 f13 f31
  have h02 : Δ 0 2 = -Δ 0 0 + Δ 1 1 - Complex.I * Δ 0 1 := by linear_combination -2 * f01
  have h20 : Δ 2 0 = -Δ 0 0 + Δ 1 1 + Complex.I * Δ 1 0 := by linear_combination 2 * f10
  have h12 : 2 * Δ 1 2 = -(Δ 0 1 + Δ 1 0) := by
    have h12_20 : 2 * Δ 1 2 = -Complex.I * (Δ 0 2 - Δ 2 0) := by
      linear_combination -2 * e12 - 2 * e21 - h21 + Complex.I * h13_31
    rw [h12_20, h02, h20]
    ring_nf; simp [Complex.I_sq]; ring
  have h13_neg : Δ 1 3 = -Δ 1 1 := by
    have h13_rel : 2 * Δ 1 3 = Complex.I * (Δ 0 1 - Δ 1 0) := by
      linear_combination -2 * e13 - 2 * e31 + h13_31 + Complex.I * h32 -
        Complex.I * h21 - 4 * Complex.I * h13_31 - Complex.I * h03 + Complex.I * h30
    linear_combination (h13_rel + h11) / 2
  have h_diff : 4 * (Δ 1 0 - Δ 0 1) = -Complex.I * (Δ 0 1 + Δ 1 0) := by
    linear_combination -h13_31 + h13_val - h31_val - 4 * h03 + 4 * h30 + h02 - h20
  have h23 : Δ 2 3 = -Δ 1 2 - 4 * Δ 1 3 := by
    linear_combination f13 - f31 + (Complex.I / 2 + 2) * h13_31 + 1 / 2 * h21 -
      1 / 2 * h32 - 1 / 2 * h03 - 1 / 2 * h30 + 1 / 2 * h12
  have h22 : Δ 2 2 = Δ 0 0 - 2 * Δ 1 1 := by
    have h22_02 : 2 * Δ 2 2 = -(Δ 0 2 + Δ 2 0) := by
      linear_combination 2 * f12 - 2 * f21 - Complex.I * h21 + 2 * h13_neg - h13_31
    have h2_11 : 2 * Δ 2 2 = 2 * Δ 0 0 - 4 * Δ 1 1 := by
      linear_combination h22_02 - h02 - h20 + h11
    linear_combination h2_11 / 2
  have h00 : Δ 0 0 = 3 * Δ 1 1 + 4 * (Δ 0 1 + Δ 1 0) := by
    have hsum : 2 * Δ 0 0 - 6 * Δ 1 1 - 8 * (Δ 0 1 + Δ 1 0) = 0 := by
      linear_combination h13_val + h31_val + h13_31 - 2 * h13_neg + h02 + h20 - h11 -
        4 * h03 - 4 * h30 - 4 * h12
    linear_combination hsum / 2
  have h11_sum : 8 * Δ 1 1 = Δ 0 1 + Δ 1 0 := by
    calc 8 * Δ 1 1 = Complex.I * (4 * (Δ 1 0 - Δ 0 1)) := by linear_combination 4 * h11
      _ = Complex.I * (-Complex.I * (Δ 0 1 + Δ 1 0)) := by rw [h_diff]
      _ = Δ 0 1 + Δ 1 0 := by ring_nf; simp [Complex.I_sq]
  have hd11 : Δ 1 1 = 0 := by
    have h142 : 142 * Δ 1 1 = 0 := by
      linear_combination 2 * htr_sum - 2 * h33 + 8 * h23 - 30 * h13_neg - 4 * h22 -
        6 * h00 - 4 * h12 + 20 * h11_sum
    exact (mul_eq_zero.mp h142).resolve_left (by norm_num)
  have hS : Δ 0 1 + Δ 1 0 = 0 := by linear_combination -h11_sum + 8 * hd11
  have hD : Δ 1 0 - Δ 0 1 = 0 := by
    have h4 : 4 * (Δ 1 0 - Δ 0 1) = 0 := by linear_combination h_diff - Complex.I * hS
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have hd01 : Δ 0 1 = 0 := by linear_combination (hS - hD) / 2
  have hd10 : Δ 1 0 = 0 := by linear_combination (hS + hD) / 2
  have hd00 : Δ 0 0 = 0 := by linear_combination h00 + 3 * hd11 + 4 * hS
  have hd12 : Δ 1 2 = 0 := by
    have h2 : 2 * Δ 1 2 = 0 := by linear_combination h12 - hS
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hd21 : Δ 2 1 = 0 := by linear_combination h21 + hd12
  have hd13 : Δ 1 3 = 0 := by linear_combination h13_neg - hd11
  have hd31 : Δ 3 1 = 0 := by linear_combination -h13_31 + hd13
  have hd02 : Δ 0 2 = 0 := by linear_combination h02 - hd00 + hd11 - Complex.I * hd01
  have hd20 : Δ 2 0 = 0 := by linear_combination h20 - hd00 + hd11 + Complex.I * hd10
  have hd03 : Δ 0 3 = 0 := by linear_combination h03 + hd12 - hd01
  have hd30 : Δ 3 0 = 0 := by linear_combination h30 + hd12 - hd10
  have hd22 : Δ 2 2 = 0 := by linear_combination h22 + hd00 - 2 * hd11
  have hd23 : Δ 2 3 = 0 := by linear_combination h23 - hd12 - 4 * hd13
  have hd32 : Δ 3 2 = 0 := by linear_combination h32 + hd23
  have hd33 : Δ 3 3 = 0 := by linear_combination h33 + hd22 - hd13 - 4 * hd23
  have hΔ0 : Δ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  exact sub_eq_zero.mp hΔ0

/-- Corollary of `lindbladRHS_unique_at_erratum_witness`: at `p = ⟨1, 1, 1, 2, 1, 0, 0⟩`, NO
trace-1 steady-state solution of `lindbladRHS p ρ = 0` satisfies the real part printed in eq.
`(399)`. -/
theorem erratum_rho12_unique_steadyState_discrepancy :
    let p : RydbergFourLevel := ⟨1, 1, 1, 2, 1, 0, 0⟩
    ∀ ρ : Matrix (Fin 4) (Fin 4) ℂ, lindbladRHS p ρ = 0 → ρ.trace = 1 →
      (ρ 0 1).re ≠ coeffA1 p * p.omegaRF ^ 2 * p.deltaRF ^ 2 / steadyDenom p := by
  intro p ρ hρ htr
  rw [lindbladRHS_unique_at_erratum_witness ρ hρ htr, steadyStateDensity_0_1]
  have hden : steadyDenom p = 71 := by
    rw [steadyDenom_def, coeffC1_def, coeffC2_def, coeffC3_def]
    norm_num [p]
  have hA1 : coeffA1 p = 2 := by rw [coeffA1_def]; norm_num [p]
  have hB1 : coeffB1 p = 1 := by rw [coeffB1_def]; norm_num [p]
  have hre : (((coeffA1 p * p.omegaRF ^ 2 * p.deltaRF : ℝ) +
      Complex.I * (coeffB1 p * p.omegaRF ^ 4 : ℝ)) / (steadyDenom p : ℂ)).re = 4 / 71 := by
    have hnum : (((coeffA1 p * p.omegaRF ^ 2 * p.deltaRF : ℝ) : ℂ) +
        Complex.I * ((coeffB1 p * p.omegaRF ^ 4 : ℝ) : ℂ)) = (4 : ℂ) + Complex.I := by
      rw [hA1, hB1]; norm_num [p]
    rw [hnum, hden]
    norm_num [Complex.div_re, Complex.normSq]
  rw [hre, hA1, hden]
  norm_num [p]

/-- Diagnostic verification for Erratum #1: at `p = ⟨1, 1, 1, 0, 1, 1, 1⟩` (with strictly
positive $\gamma_2, \gamma_3, \gamma_4$), NO trace-1 matrix `ρ` satisfies both
`lindbladRHS p ρ = 0` and the steady-state coherence imaginary-part formula (every trace-1
steady-state solution satisfies `(ρ 0 1).im = 2/7`, whereas
`coeffB1 p * p.omegaRF ^ 4 / steadyDenom p = 1/7`). -/
theorem erratum_rho12_nonzero_gamma3_gamma4 :
    ∃ p : RydbergFourLevel,
      p.omegaP > 0 ∧ p.omegaC > 0 ∧ p.omegaRF > 0 ∧
      p.gamma2 > 0 ∧ p.gamma3 > 0 ∧ p.gamma4 > 0 ∧
      ∀ ρ : Matrix (Fin 4) (Fin 4) ℂ,
        lindbladRHS p ρ = 0 → ρ.trace = 1 →
          (ρ 0 1).im ≠ coeffB1 p * p.omegaRF ^ 4 / steadyDenom p := by
  let p : RydbergFourLevel := ⟨1, 1, 1, 0, 1, 1, 1⟩
  refine ⟨p, by norm_num [p], by norm_num [p], by norm_num [p],
    by norm_num [p], by norm_num [p], by norm_num [p], fun ρ hρ htr ↦ ?_⟩
  have hform : coeffB1 p * p.omegaRF ^ 4 / steadyDenom p = 1 / 7 := by
    rw [coeffB1_def, steadyDenom_def, coeffC1_def, coeffC2_def, coeffC3_def]
    norm_num [p]
  have htr_re : (ρ 0 0).re + (ρ 1 1).re + (ρ 2 2).re + (ρ 3 3).re = 1 := by
    have ht := congrArg Complex.re htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Complex.add_re,
      Complex.one_re] at ht
    exact ht
  have hentry : ∀ i j : Fin 4,
      -Complex.I *
          (∑ k : Fin 4, fourLevelHamiltonianNorm p i k * ρ k j -
            ∑ k : Fin 4, ρ i k * fourLevelHamiltonianNorm p k j) +
        relaxationOp p ρ i j = 0 := fun i j ↦ lindbladRHS_entry_eq hρ i j
  have e11 := hentry 1 1
  have e22 := hentry 2 2
  have e33 := hentry 3 3
  have e01 := hentry 0 1
  have e10 := hentry 1 0
  have e02 := hentry 0 2
  have e20 := hentry 2 0
  have e03 := hentry 0 3
  have e30 := hentry 3 0
  have e12 := hentry 1 2
  have e21 := hentry 2 1
  have e13 := hentry 1 3
  have e31 := hentry 3 1
  have e23 := hentry 2 3
  have e32 := hentry 3 2
  simp only [Fin.sum_univ_four, fourLevelHamiltonianNorm_apply, relaxationOp_apply,
    levelDecay_apply] at e11 e22 e33 e01 e10 e02 e20 e03 e30 e12 e21 e13 e31 e23 e32
  norm_num [p] at e11 e22 e33 e01 e10 e02 e20 e03 e30 e12 e21 e13 e31 e23 e32
  have to_re : ∀ {z : ℂ}, z = 0 → z.re = 0 := fun h ↦ by rw [h, Complex.zero_re]
  have to_im : ∀ {z : ℂ}, z = 0 → z.im = 0 := fun h ↦ by rw [h, Complex.zero_im]
  have r11 := to_re e11
  have r22 := to_re e22
  have r33 := to_re e33
  have i01 := to_im e01
  have i10 := to_im e10
  have r02 := to_re e02
  have r20 := to_re e20
  have i03 := to_im e03
  have i30 := to_im e30
  have i12 := to_im e12
  have i21 := to_im e21
  have r13 := to_re e13
  have r31 := to_re e31
  have i23 := to_im e23
  have i32 := to_im e32
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] at r11 r22 r33 i01 i10 r02 r20 i03 i30 i12 i21 r13 r31 i23 i32
  norm_num at r11 r22 r33 i01 i10 r02 r20 i03 i30 i12 i21 r13 r31 i23 i32
  have hu1 : (ρ 0 1).im + (ρ 1 0).im = (ρ 0 2).re - (ρ 2 0).re := by linarith [i01, i10]
  have hu2 : ((ρ 1 2).im + (ρ 2 1).im) - ((ρ 0 1).im + (ρ 1 0).im) -
      ((ρ 0 3).im + (ρ 3 0).im) - ((ρ 0 2).re - (ρ 2 0).re) = 0 := by linarith [r02, r20]
  have hu3 : (ρ 0 3).im + (ρ 3 0).im = ((ρ 0 2).re - (ρ 2 0).re) - ((ρ 1 3).re - (ρ 3 1).re) := by
    linarith [i03, i30]
  have hu4 : 2 * ((ρ 1 2).im + (ρ 2 1).im) =
      ((ρ 1 3).re - (ρ 3 1).re) - ((ρ 0 2).re - (ρ 2 0).re) := by linarith [i12, i21]
  have hu5 : ((ρ 0 3).im + (ρ 3 0).im) + ((ρ 2 3).im + (ρ 3 2).im) -
      ((ρ 1 2).im + (ρ 2 1).im) - 2 * ((ρ 1 3).re - (ρ 3 1).re) = 0 := by linarith [r13, r31]
  have hu6 : 2 * ((ρ 2 3).im + (ρ 3 2).im) = -((ρ 1 3).re - (ρ 3 1).re) := by
    linarith [i23, i32]
  have hs01 : (ρ 0 1).im + (ρ 1 0).im = 0 := by
    linear_combination (31 * hu1 - 16 * hu2 - 10 * hu3 + 5 * hu4 - 6 * hu5 + 3 * hu6) / 47
  have hd02 : (ρ 0 2).re - (ρ 2 0).re = 0 := by linear_combination -hu1 + hs01
  have hd13 : (ρ 1 3).re - (ρ 3 1).re = 0 := by
    linear_combination (2 * hu2 + 2 * hu3 - hu4 - 5 * hu1 + 7 * hs01) / 3
  have hs12 : (ρ 1 2).im + (ρ 2 1).im = 0 := by linear_combination (hu4 + hd13 - hd02) / 2
  have hs23 : (ρ 2 3).im + (ρ 3 2).im = 0 := by linear_combination (hu6 - hd13) / 2
  have hs1 : (ρ 1 0).im = -(ρ 0 1).im := by linear_combination hs01
  have hs4 : (ρ 2 1).im = -(ρ 1 2).im := by linear_combination hs12
  have hs6 : (ρ 3 2).im = -(ρ 2 3).im := by linear_combination hs23
  have hx33 : (ρ 3 3).re = (ρ 2 3).im := by linear_combination -r33 - 1 / 2 * hs6
  have hx22 : (ρ 2 2).re = (ρ 1 2).im - (ρ 2 3).im := by
    linear_combination -r22 + 1 / 2 * hs6 - 1 / 2 * hs4
  have hx11 : (ρ 1 1).re = (ρ 0 1).im - (ρ 2 3).im := by
    linear_combination -r11 + hx22 + 1 / 2 * hs4 - 1 / 2 * hs1
  have hx00 : (ρ 0 0).re = 1 - (ρ 0 1).im - (ρ 1 2).im + (ρ 2 3).im := by
    linear_combination htr_re - hx11 - hx22 - hx33
  have hy1 : (ρ 0 2).re = 3 * (ρ 0 1).im + (ρ 1 2).im - 2 * (ρ 2 3).im - 1 := by
    linear_combination 2 * i01 - hx00 + hx11
  have hx4 : (ρ 0 3).im = 1 - 4 * (ρ 0 1).im + 2 * (ρ 2 3).im := by
    linear_combination -2 * r02 - hy1
  have hy2 : (ρ 1 3).re = (ρ 1 2).im - 4 * (ρ 2 3).im := by
    linear_combination -2 * i23 - hx33 + hx22
  have him01 : (ρ 0 1).im = 2 / 7 := by
    linear_combination (2 * i03 + hy2 - hy1 + hx4) / 7
  rw [him01, hform]
  norm_num

private noncomputable def rank1Herm (c : ℝ) (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  c • (Matrix.of (fun (i : Fin 4) (_ : Fin 1) ↦ v i) *
    (Matrix.of (fun (i : Fin 4) (_ : Fin 1) ↦ v i))ᴴ)

private lemma posSemidef_rank1Herm {c : ℝ} (hc : 0 ≤ c) (v : Fin 4 → ℂ) :
    (rank1Herm c v).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose _).smul hc

/-- Non-vacuity witness at `p = ⟨1, 1, 1, 0, 1, 1, 1⟩`: there exists a genuine quantum density
matrix (`IsDensityMatrix`) satisfying `lindbladRHS p ρ = 0`. -/
theorem exists_steadyState_nonzero_gamma3_gamma4 :
    let p : RydbergFourLevel := ⟨1, 1, 1, 0, 1, 1, 1⟩
    ∃ ρ : Matrix (Fin 4) (Fin 4) ℂ, ρ.IsDensityMatrix ∧ lindbladRHS p ρ = 0 := by
  intro p
  let ρ0 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 176 / 273
    | 0, 1 => 2 / 7 * Complex.I
    | 0, 2 => -32 / 273
    | 0, 3 => -5 / 91 * Complex.I
    | 1, 0 => -2 / 7 * Complex.I
    | 1, 1 => 22 / 91
    | 1, 2 => 31 / 273 * Complex.I
    | 1, 3 => -17 / 273
    | 2, 0 => -32 / 273
    | 2, 1 => -31 / 273 * Complex.I
    | 2, 2 => 19 / 273
    | 2, 3 => 4 / 91 * Complex.I
    | 3, 0 => 5 / 91 * Complex.I
    | 3, 1 => -17 / 273
    | 3, 2 => -4 / 91 * Complex.I
    | 3, 3 => 4 / 91
  let v0 : Fin 4 → ℂ
    | 0 => 1
    | 1 => -39 / 88 * Complex.I
    | 2 => -2 / 11
    | 3 => 15 / 176 * Complex.I
  let v1 : Fin 4 → ℂ
    | 0 => 0
    | 1 => 1
    | 2 => -740 / 1383 * Complex.I
    | 3 => -911 / 2766
  let v2 : Fin 4 → ℂ
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => -10327 / 11570 * Complex.I
  let v3 : Fin 4 → ℂ
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 1
  have hconj : ∀ (n : ℕ) [Nat.AtLeastTwo n],
      (starRingEnd ℂ) (OfNat.ofNat n : ℂ) = OfNat.ofNat n := fun n _ ↦ by
    simpa using map_natCast (starRingEnd ℂ) (OfNat.ofNat n)
  have hρeq : ρ0 = (273 : ℝ)⁻¹ •
      (rank1Herm 176 v0 + rank1Herm (1383 / 44) v1 +
        rank1Herm (5785 / 1383) v2 + rank1Herm (92087 / 23140) v3) := by
    ext i j
    simp only [rank1Herm, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_one, Complex.real_smul,
      Complex.star_def, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat]
    fin_cases i <;> fin_cases j <;> (
      dsimp [ρ0, v0, v1, v2, v3]
      repeat first
        | rw [map_mul]
        | rw [map_div₀]
        | rw [map_neg]
        | rw [map_one]
        | rw [map_zero]
        | rw [Complex.conj_I]
        | rw [hconj]
      ring_nf)
    all_goals
      rw [Complex.I_sq]
      ring
  refine ⟨ρ0, (Matrix.isDensityMatrix_iff).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [hρeq]
    exact ((((posSemidef_rank1Herm (by norm_num) v0).add
      (posSemidef_rank1Herm (by norm_num) v1)).add
      (posSemidef_rank1Herm (by norm_num) v2)).add
      (posSemidef_rank1Herm (by norm_num) v3)).smul (by norm_num)
  · simp only [ρ0, Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.of_apply]
    norm_num
  · rw [lindbladRHS_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      relaxationOp_apply, Fin.sum_univ_four, fourLevelHamiltonianNorm_apply, levelDecay_apply,
      smul_eq_mul, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> (dsimp [p, ρ0]; norm_num; ring_nf)
    all_goals
      rw [Complex.I_sq]
      ring

/-! ### Section IV: Positivity of NLS Denominator and Derivative Justifications -/

private lemma exists_nonzero_open_subinterval_of_continuousOn {ϱ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ ∀ t ∈ Set.Ioo a b, ϱ t ≠ 0 := by
  obtain ⟨t₀, ht₀, hϱ0⟩ := hne
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀) |ϱ t₀| (abs_pos.mpr hϱ0)
  have hsub : ∀ t ∈ Set.Icc 0 T, |t - t₀| < δ → ϱ t ≠ 0 := fun t ht hd hz ↦ by
    have := hball ht (by simpa [Real.dist_eq] using hd)
    rw [hz, Real.dist_eq, zero_sub, abs_neg] at this; exact lt_irrefl _ this
  rcases eq_or_lt_of_le ht₀.2 with hT0 | hlt
  · refine ⟨max 0 (T - δ / 2), T, le_max_left _ _, max_lt hT (by linarith), le_rfl,
      fun t ⟨ht1, ht2⟩ ↦ hsub t ⟨(le_max_left _ _).trans ht1.le, ht2.le⟩ ?_⟩
    rw [hT0, abs_of_neg (sub_neg.mpr ht2), neg_sub]; linarith [(le_max_right _ _).trans_lt ht1]
  · refine ⟨t₀, min T (t₀ + δ / 2), ht₀.1, lt_min hlt (by linarith), min_le_left _ _,
      fun t ⟨ht1, ht2⟩ ↦ hsub t ⟨ht₀.1.trans ht1.le, ht2.le.trans (min_le_left _ _)⟩ ?_⟩
    rw [abs_of_pos (sub_pos.mpr ht1)]
    exact (sub_lt_iff_lt_add'.mpr (ht2.trans_le (min_le_right _ _))).trans_le (by linarith)

/-- Strict positivity of the compressed NLS denominator
$\int_0^T (\varrho(t)\cos(\omega t + \varphi))^2\,\mathrm{d}t > 0$ under non-vanishing
continuous $\varrho$ on $[0, T]$ and $\omega \ne 0 \vee \cos\varphi \ne 0$. -/
theorem integral_mul_cos_sq_pos (ϱ : ℝ → ℝ) (T ω φ : ℝ) (hT : 0 < T)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0)
    (hcos : ω ≠ 0 ∨ Real.cos φ ≠ 0) :
    0 < ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2 := by
  have hfc : ContinuousOn (fun t ↦ (ϱ t * Real.cos (ω * t + φ)) ^ 2) (Set.Icc 0 T) :=
    (hcont.mul (Real.continuous_cos.comp (by fun_prop)).continuousOn).pow 2
  by_cases hω : ω = 0
  · have hcosφ : Real.cos φ ≠ 0 := hcos.resolve_left (not_not.mpr hω)
    obtain ⟨t₀, ht₀, hϱ0⟩ := hne
    refine intervalIntegral.integral_pos hT hfc (fun _ _ ↦ sq_nonneg _) ⟨t₀, ht₀, ?_⟩
    rw [hω, zero_mul, zero_add]
    exact sq_pos_of_ne_zero (mul_ne_zero hϱ0 hcosφ)
  · obtain ⟨a, b, ha0, hab, hbT, hϱ_ab⟩ :=
      exists_nonzero_open_subinterval_of_continuousOn hT hcont hne
    let tm : ℝ := (a + b) / 2
    have htm : tm ∈ Set.Ioo a b := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
    have hcos_ex : ∃ t₁ ∈ Set.Ioo a b, Real.cos (ω * t₁ + φ) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hc0 : (fun t ↦ Real.cos (ω * t + φ)) =ᶠ[𝓝 tm] fun _ ↦ 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htm) hnone
      have hderiv : HasDerivAt (fun t ↦ Real.cos (ω * t + φ))
          (-Real.sin (ω * tm + φ) * ω) tm := by
        simpa using (((hasDerivAt_id tm).const_mul ω).add_const φ).cos
      have hsin0 : Real.sin (ω * tm + φ) = 0 := by
        have hd := Filter.EventuallyEq.deriv_eq hc0
        rw [hderiv.deriv, deriv_const, neg_mul, neg_eq_zero, mul_eq_zero] at hd
        exact hd.resolve_right hω
      have hcs := Real.cos_sq_add_sin_sq (ω * tm + φ)
      rw [hnone tm htm, hsin0] at hcs
      norm_num at hcs
    obtain ⟨t₁, ht₁, hcos_t₁⟩ := hcos_ex
    refine intervalIntegral.integral_pos hT hfc (fun _ _ ↦ sq_nonneg _)
      ⟨t₁, ⟨ha0.trans ht₁.1.le, ht₁.2.le.trans hbT⟩,
        sq_pos_of_ne_zero (mul_ne_zero (hϱ_ab t₁ ht₁) hcos_t₁)⟩

private lemma nlsObjective_eq_quadratic (ybar ϱ : ℝ → ℝ) (T h ω φ : ℝ)
    (hy2 : IntervalIntegrable (fun t ↦ ybar t ^ 2) volume 0 T)
    (hs2 : IntervalIntegrable (fun t ↦ (ϱ t * Real.cos (ω * t + φ)) ^ 2) volume 0 T)
    (hys : IntervalIntegrable (fun t ↦ ybar t * ϱ t * Real.cos (ω * t + φ)) volume 0 T) :
    nlsObjective ybar ϱ T h ω φ =
      (∫ t in (0 : ℝ)..T, ybar t ^ 2) -
        2 * h * (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ)) +
        h ^ 2 * (∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2) := by
  have hexp : (fun t ↦ (ybar t - ϱ t * h * Real.cos (ω * t + φ)) ^ 2) = fun t ↦
      ybar t ^ 2 - 2 * h * (ybar t * ϱ t * Real.cos (ω * t + φ)) +
        h ^ 2 * (ϱ t * Real.cos (ω * t + φ)) ^ 2 := funext fun t ↦ by ring
  rw [nlsObjective_def, hexp,
    intervalIntegral.integral_add (hy2.sub (hys.const_mul (2 * h))) (hs2.const_mul (h ^ 2)),
    intervalIntegral.integral_sub hy2 (hys.const_mul (2 * h)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Exact derivative of `nlsObjective` with respect to the amplitude `h'`, justifying
`(eq:h_opt)`. -/
theorem hasDerivAt_nlsObjective_h (ybar ϱ : ℝ → ℝ) (T h ω φ : ℝ)
    (hy2 : IntervalIntegrable (fun t ↦ ybar t ^ 2) volume 0 T)
    (hs2 : IntervalIntegrable (fun t ↦ (ϱ t * Real.cos (ω * t + φ)) ^ 2) volume 0 T)
    (hys : IntervalIntegrable (fun t ↦ ybar t * ϱ t * Real.cos (ω * t + φ)) volume 0 T) :
    HasDerivAt (fun h' ↦ nlsObjective ybar ϱ T h' ω φ)
      (2 * (h * (∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2) -
        ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ))) h := by
  set I0 := ∫ t in (0 : ℝ)..T, ybar t ^ 2
  set I1 := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ)
  set I2 := ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2
  have heq : (fun h' ↦ nlsObjective ybar ϱ T h' ω φ) =
      fun h' ↦ I0 - 2 * h' * I1 + h' ^ 2 * I2 :=
    funext fun h' ↦ nlsObjective_eq_quadratic ybar ϱ T h' ω φ hy2 hs2 hys
  rw [heq]
  have h1 : HasDerivAt (fun h' : ℝ ↦ 2 * h' * I1) (2 * I1) h := by
    simpa using ((hasDerivAt_id h).const_mul 2).mul_const I1
  have h2 : HasDerivAt (fun h' : ℝ ↦ h' ^ 2 * I2) ((2 * h) * I2) h := by
    simpa using (hasDerivAt_pow 2 h).mul_const I2
  have hd := ((hasDerivAt_const h I0).sub h1).add h2
  exact hd.congr_deriv (by ring)

/-- Stationarity equivalence for `(eq:h_opt)`: $\partial_h J(h, \omega, \varphi) = 0$ if and only
if $h = \hat{h}(\omega, \varphi)$ whenever the denominator is nonzero. -/
theorem deriv_nlsObjective_h_eq_zero_iff (ybar ϱ : ℝ → ℝ) (T h ω φ : ℝ)
    (hy2 : IntervalIntegrable (fun t ↦ ybar t ^ 2) volume 0 T)
    (hs2 : IntervalIntegrable (fun t ↦ (ϱ t * Real.cos (ω * t + φ)) ^ 2) volume 0 T)
    (hys : IntervalIntegrable (fun t ↦ ybar t * ϱ t * Real.cos (ω * t + φ)) volume 0 T)
    (hden : ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2 ≠ 0) :
    deriv (fun h' ↦ nlsObjective ybar ϱ T h' ω φ) h = 0 ↔
      h = optAmplitude ybar ϱ T ω φ := by
  rw [(hasDerivAt_nlsObjective_h ybar ϱ T h ω φ hy2 hs2 hys).deriv, optAmplitude_def]
  constructor <;> intro heq
  · have hmul : h * (∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2) =
        ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ) := by linarith
    exact (eq_div_iff hden).mpr hmul
  · rw [heq, div_mul_cancel₀ _ hden, sub_self, mul_zero]

private lemma coarseObjectiveP2_eq_trig_model (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T) :
    coarseObjectiveP2 ybar ϱ T ω φ =
      ((∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)) * Real.cos φ -
        (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)) * Real.sin φ) ^ 2 := by
  have hpt : (fun t ↦ ybar t * ϱ t * Real.cos (ω * t + φ)) = fun t ↦
      Real.cos φ * (ybar t * ϱ t * Real.cos (ω * t)) -
        Real.sin φ * (ybar t * ϱ t * Real.sin (ω * t)) := funext fun t ↦ by
    rw [Real.cos_add]; ring
  have hc : IntervalIntegrable (fun t ↦ ybar t * ϱ t * Real.cos (ω * t)) volume 0 T :=
    hyϱ.mul_continuousOn (Real.continuous_cos.comp (by fun_prop)).continuousOn
  have hs : IntervalIntegrable (fun t ↦ ybar t * ϱ t * Real.sin (ω * t)) volume 0 T :=
    hyϱ.mul_continuousOn (Real.continuous_sin.comp (by fun_prop)).continuousOn
  rw [coarseObjectiveP2_def, hpt,
    intervalIntegral.integral_sub (hc.const_mul (Real.cos φ)) (hs.const_mul (Real.sin φ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Exact derivative of the coarse NLS objective `coarseObjectiveP2` with respect to phase `φ'`,
justifying the stationarity condition `(eq:phi)`. -/
theorem hasDerivAt_coarseObjectiveP2_phi (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T) :
    let A := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)
    let B := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)
    HasDerivAt (fun φ' ↦ coarseObjectiveP2 ybar ϱ T ω φ')
      (-2 * (A * Real.cos φ - B * Real.sin φ) * (A * Real.sin φ + B * Real.cos φ)) φ := by
  dsimp only
  set A := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)
  set B := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)
  have heq : (fun φ' ↦ coarseObjectiveP2 ybar ϱ T ω φ') =
      fun φ' ↦ (A * Real.cos φ' - B * Real.sin φ') ^ 2 :=
    funext fun φ' ↦ coarseObjectiveP2_eq_trig_model ybar ϱ T ω φ' hyϱ
  rw [heq]
  have hg : HasDerivAt (fun φ' ↦ A * Real.cos φ' - B * Real.sin φ')
      (-(A * Real.sin φ + B * Real.cos φ)) φ := by
    have hd := ((Real.hasDerivAt_cos φ).const_mul A).sub ((Real.hasDerivAt_sin φ).const_mul B)
    exact hd.congr_deriv (by ring)
  exact (hg.pow 2).congr_deriv (by simp; ring)

/-- Vanishing of the coarse phase derivative whenever the phase alignment condition `(eq:phi)`
`A * sin φ + B * cos φ = 0` holds. -/
theorem deriv_coarseObjectiveP2_phi_eq_zero (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T)
    (hstat : (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)) * Real.sin φ +
      (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)) * Real.cos φ = 0) :
    deriv (fun φ' ↦ coarseObjectiveP2 ybar ϱ T ω φ') φ = 0 := by
  rw [(hasDerivAt_coarseObjectiveP2_phi ybar ϱ T ω φ hyϱ).deriv, hstat, mul_zero]

/-- Noise-free normalized self-heterodyne signal model
$\mu(t; h, \omega, \varphi) = \varrho(t) h \cos(\omega t + \varphi)$ from `(1184)`. -/
noncomputable def selfHetSignalModel (ϱ : ℝ → ℝ) (h ω φ t : ℝ) : ℝ :=
  ϱ t * h * Real.cos (ω * t + φ)

lemma selfHetSignalModel_def (ϱ : ℝ → ℝ) (h ω φ t : ℝ) :
    selfHetSignalModel ϱ h ω φ t = ϱ t * h * Real.cos (ω * t + φ) := by rfl

/-- Partial derivatives of `selfHetSignalModel` with respect to `(h, ω, φ)` equal the score
components `selfHetScoreComp ϱ h ω φ 0/1/2 t` entering `(eq:FIM)`. -/
theorem hasDerivAt_selfHetSignal_params (ϱ : ℝ → ℝ) (h ω φ t : ℝ) :
    HasDerivAt (fun h' ↦ selfHetSignalModel ϱ h' ω φ t) (selfHetScoreComp ϱ h ω φ 0 t) h ∧
      HasDerivAt (fun ω' ↦ selfHetSignalModel ϱ h ω' φ t) (selfHetScoreComp ϱ h ω φ 1 t) ω ∧
      HasDerivAt (fun φ' ↦ selfHetSignalModel ϱ h ω φ' t) (selfHetScoreComp ϱ h ω φ 2 t) φ := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun h' ↦ selfHetSignalModel ϱ h' ω φ t) =
        fun h' ↦ (ϱ t * Real.cos (ω * t + φ)) * h' := funext fun h' ↦ by
      rw [selfHetSignalModel_def]; ring
    rw [heq, selfHetScoreComp_zero]
    simpa using (hasDerivAt_id h).const_mul (ϱ t * Real.cos (ω * t + φ))
  · have hlin : HasDerivAt (fun ω' : ℝ ↦ ω' * t + φ) t ω := by
      simpa using ((hasDerivAt_id ω).mul_const t).add_const φ
    have hd := (hlin.cos).const_mul (ϱ t * h)
    have heq : (fun ω' ↦ selfHetSignalModel ϱ h ω' φ t) =
        fun ω' ↦ (ϱ t * h) * Real.cos (ω' * t + φ) := funext fun ω' ↦ by
      rw [selfHetSignalModel_def]
    rw [heq, selfHetScoreComp_one]
    exact hd.congr_deriv (by ring)
  · have hlin : HasDerivAt (fun φ' : ℝ ↦ ω * t + φ') 1 φ := by
      simpa using (hasDerivAt_id φ).const_add (ω * t)
    have hd := (hlin.cos).const_mul (ϱ t * h)
    have heq : (fun φ' ↦ selfHetSignalModel ϱ h ω φ' t) =
        fun φ' ↦ (ϱ t * h) * Real.cos (ω * t + φ') := funext fun φ' ↦ by
      rw [selfHetSignalModel_def]
    rw [heq, selfHetScoreComp_two]
    exact hd.congr_deriv (by ring)

end Papers.arxiv_2504_21234
