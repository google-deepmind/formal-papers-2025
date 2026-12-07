module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke He, Le He, Lisheng Fan, Xianfu Lei,
   Thang X. Vu, George K. Karagiannidis, Symeon Chatzinotas, "SCA-LLM: Spectral-Attentive
   LLM-Based Wireless World Modeling for Agentic Communications", arXiv:2509.08139 (v2),
   https://arxiv.org/abs/2509.08139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# MIMO-OFDM Multipath Channel Model, TDD Reciprocity, and CSI Vectorization

This module formalizes the physical wireless channel model, time-division duplexing (TDD)
channel reciprocity, uplink pilot reception and least-squares (LS) channel estimation,
historical/future channel state information (CSI) time-series windows, and complex-to-real
matrix vectorization for `arXiv:2509.08139v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_08139.OFDMGrid`, `Papers.arxiv_2509_08139.subcarrierWave`,
  `Papers.arxiv_2509_08139.subcarrierWave_orthogonality`: OFDM frequency grid, continuous-time
  subcarrier waveforms, and exact continuous-time $L^2([0, 1/\Delta f])$ orthogonality over one
  OFDM symbol interval.
* `Papers.arxiv_2509_08139.sphericalArrivalDir`,
  `Papers.arxiv_2509_08139.dopplerShiftOfVelocity`: 3D unit arrival direction vector from zenith
  and azimuth angles of arrival and physical velocity-induced Doppler frequency shift with its
  Euclidean Cauchy–Schwarz bound.
* `Papers.arxiv_2509_08139.RayPath`, `Papers.arxiv_2509_08139.GSCMChannel`,
  `Papers.arxiv_2509_08139.rayPhase`,
  `Papers.arxiv_2509_08139.vecMulVec_star_eq_replicateCol_mul_conjTranspose`,
  `Papers.arxiv_2509_08139.uplinkCSI`: 3GPP TR 38.901 geometry-based stochastic channel model
  (GSCM) multipath channel response, rank-one array outer-product representation, joint
  $C^\infty$ smoothness in $(t, f)$, zero-Doppler time invariance, zero-delay frequency flatness,
  and Frobenius norm triangle bound.
* `Papers.arxiv_2509_08139.downlinkCSI`, `Papers.arxiv_2509_08139.reciprocityEquiv`,
  `Papers.arxiv_2509_08139.pilotReceivedSignal`, `Papers.arxiv_2509_08139.IsOrthogonalPilot`,
  `Papers.arxiv_2509_08139.lsChannelEstimate`: TDD UL/DL transpose reciprocity as a complex
  linear equivalence preserving the Frobenius norm, uplink pilot reception, and LS channel
  estimation error decomposition and Frobenius error bounds.
* `Papers.arxiv_2509_08139.pastCSIWindow`, `Papers.arxiv_2509_08139.futureCSIWindow`,
  `Papers.arxiv_2509_08139.predictDLSeq`: discrete-time past and future CSI windows, endpoint
  and contiguous window-gluing identities, and reciprocal downlink sequence prediction.
* `Papers.arxiv_2509_08139.vecColMajorEquiv`, `Papers.arxiv_2509_08139.csiRealDim`,
  `Papers.arxiv_2509_08139.csiToRealEquiv`, `Papers.arxiv_2509_08139.mergeSubcarrierBatchEquiv`:
  column-major matrix vectorization, stacked real/imaginary representation in $\mathbb{R}^N$ with
  $N = 2 N_{\mathrm{BS}} N_{\mathrm{UE}}$ conserving Euclidean-to-Frobenius squared norm,
  subcarrier-into-batch tensor merging, and concrete $4 \times 4$ MIMO-OFDM benchmark witnesses.

## Source correspondence

* Section I-C (`manuscript.tex`, lines 153–155): transpose, conjugate, Hermitian transpose,
  real/imaginary parts, column-stacking $\mathrm{vec}(\cdot)$, and squared Frobenius norm.
* Section II-A (`manuscript.tex`, lines 157–164) and Section IV (`manuscript.tex`, lines 261–263):
  OFDM bandwidth $B = K \Delta f$, orthogonal subcarriers $k = 0, \dots, K - 1$, and parallel
  subcarrier batching.
* Section II-B, Eq. (1) (`manuscript.tex`, lines 165–187):
  3GPP TR 38.901 GSCM uplink channel matrix $\mathbf{H}_{\mathrm{UL}}(t, f)$.
* Section III-A, Eq. (2) (`manuscript.tex`, lines 193–200): TDD channel
  reciprocity $\mathbf{H}_{\mathrm{DL}} = \mathbf{H}_{\mathrm{UL}}^T$.
* Section III-B, Eqs. (3)–(7) (`manuscript.tex`, lines 202–237): uplink pilot signal model,
  LS estimation, historical and future CSI windows, and reciprocal downlink prediction.
* Section IV, Eq. (8) (`manuscript.tex`, lines 254–263) and Section V-A
  (`manuscript.tex`, lines 414–420): real-valued CSI vectorization $\mathbf{h}(t) \in \mathbb{R}^N$
  with $N = 2 N_{\mathrm{BS}} N_{\mathrm{UE}}$ and $4 \times 4$ MIMO-OFDM benchmark parameters.

## Formalization Notes

- In the concrete analytic non-vacuity witness `benchmarkOFDMGrid`, `fBase = 2.4 GHz` sets
  subcarrier `k = 0` at `2,400,000,000 Hz` (with `12` subcarriers spaced by `120 kHz` for
  `1.44 MHz` bandwidth) rather than centering the band around `2.4 GHz` (`fBase = 2,399,340,000 Hz`
  for symmetric `(f_0 + f_11) / 2 = 2.4 GHz`), so that `f_0 * tau = 240` gives an exact integer
  phase cycle in `benchmarkGSCMChannel4x4_uplinkCSI_fBase_zero_zero`. All general OFDM and GSCM
  theorems quantify over an arbitrary `OFDMGrid`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2509_08139

/-! ### OFDM Subcarrier Grid and Continuous-Time Orthogonality -/

/-- Frequency-domain parameters of an orthogonal frequency-division multiplexing (OFDM) grid
with base carrier frequency `fBase`, subcarrier spacing `deltaF`, and `numSubcarriers` orthogonal
subcarriers indexed by `0, ..., numSubcarriers - 1`. -/
@[ext]
structure OFDMGrid where
  /-- Base frequency (Hz) of subcarrier `k = 0`. -/
  fBase : ℝ
  /-- Subcarrier frequency spacing $\Delta f$ (Hz). -/
  deltaF : ℝ
  /-- Number of orthogonal subcarriers $K$. -/
  numSubcarriers : ℕ

/-- Carrier frequency $f_k = f_{\mathrm{base}} + k \Delta f$ of the $k$-th OFDM subcarrier. -/
def OFDMGrid.subcarrierFreq (G : OFDMGrid) (k : Fin G.numSubcarriers) : ℝ :=
  G.fBase + (k : ℝ) * G.deltaF

theorem OFDMGrid.subcarrierFreq_def (G : OFDMGrid) (k : Fin G.numSubcarriers) :
    G.subcarrierFreq k = G.fBase + (k : ℝ) * G.deltaF := by
  cases G; rfl

@[simp, grind =]
theorem OFDMGrid.subcarrierFreq_zero (G : OFDMGrid) (hK : 0 < G.numSubcarriers) :
    G.subcarrierFreq ⟨0, hK⟩ = G.fBase := by
  simp [G.subcarrierFreq_def]

theorem OFDMGrid.subcarrierFreq_sub (G : OFDMGrid) (k k' : Fin G.numSubcarriers) :
    G.subcarrierFreq k - G.subcarrierFreq k' = (((k : ℤ) - (k' : ℤ) : ℤ) : ℝ) * G.deltaF := by
  simp only [G.subcarrierFreq_def, Int.cast_sub, Int.cast_natCast]
  ring

theorem OFDMGrid.subcarrierFreq_strictMono (G : OFDMGrid) (hΔ : 0 < G.deltaF) :
    StrictMono G.subcarrierFreq := by
  intro k k' hkk'
  simp only [G.subcarrierFreq_def]
  have hk : (k : ℝ) < (k' : ℝ) := Nat.cast_lt.mpr hkk'
  linarith [mul_lt_mul_of_pos_right hk hΔ]

theorem OFDMGrid.subcarrierFreq_injective (G : OFDMGrid) (hΔ : 0 < G.deltaF) :
    Function.Injective G.subcarrierFreq :=
  (G.subcarrierFreq_strictMono hΔ).injective

/-- Total OFDM bandwidth $B = K \Delta f$ across all $K$ subcarriers. -/
def OFDMGrid.totalBandwidth (G : OFDMGrid) : ℝ :=
  (G.numSubcarriers : ℝ) * G.deltaF

theorem OFDMGrid.totalBandwidth_def (G : OFDMGrid) :
    G.totalBandwidth = (G.numSubcarriers : ℝ) * G.deltaF := by
  cases G; rfl

theorem OFDMGrid.totalBandwidth_nonneg (G : OFDMGrid) (hΔ : 0 ≤ G.deltaF) :
    0 ≤ G.totalBandwidth :=
  mul_nonneg (Nat.cast_nonneg G.numSubcarriers) hΔ

theorem OFDMGrid.totalBandwidth_pos (G : OFDMGrid)
    (hK : 0 < G.numSubcarriers) (hΔ : 0 < G.deltaF) :
    0 < G.totalBandwidth := by
  rw [G.totalBandwidth_def]; exact mul_pos (Nat.cast_pos.mpr hK) hΔ

/-- Continuous-time complex exponential waveform $t \mapsto e^{2\pi i f_k t}$ of the $k$-th
OFDM subcarrier. -/
def subcarrierWave (G : OFDMGrid) (k : Fin G.numSubcarriers) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * G.subcarrierFreq k * t)

theorem subcarrierWave_def (G : OFDMGrid) (k : Fin G.numSubcarriers) (t : ℝ) :
    subcarrierWave G k t = Complex.exp (2 * Real.pi * Complex.I * G.subcarrierFreq k * t) := by
  cases G; rfl

@[simp, grind =]
theorem subcarrierWave_zero_time (G : OFDMGrid) (k : Fin G.numSubcarriers) :
    subcarrierWave G k 0 = 1 := by
  simp [subcarrierWave_def G]

@[simp, grind =]
theorem norm_subcarrierWave (G : OFDMGrid) (k : Fin G.numSubcarriers) (t : ℝ) :
    ‖subcarrierWave G k t‖ = 1 := by
  rw [subcarrierWave]
  have hexp :
      (2 : ℂ) * Real.pi * Complex.I * G.subcarrierFreq k * t =
        ((2 * Real.pi * G.subcarrierFreq k * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I _

theorem subcarrierWave_contDiff (G : OFDMGrid) (k : Fin G.numSubcarriers) :
    ContDiff ℝ ⊤ (subcarrierWave G k) := by
  rw [funext (subcarrierWave_def G k)]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- Pointwise Hermitian product of two OFDM subcarrier waveforms as a complex exponential at the
integer harmonic difference $(k - k') \Delta f$. -/
theorem subcarrierWave_mul_star (G : OFDMGrid) (k k' : Fin G.numSubcarriers) (t : ℝ) :
    subcarrierWave G k t * star (subcarrierWave G k' t) =
      Complex.exp
        ((2 * Real.pi * Complex.I * (((k : ℤ) - (k' : ℤ) : ℤ) : ℂ) * G.deltaF) * t) := by
  rw [subcarrierWave, subcarrierWave, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have hfreq :
      (G.subcarrierFreq k : ℂ) - (G.subcarrierFreq k' : ℂ) =
        (((k : ℤ) - (k' : ℤ) : ℤ) : ℂ) * G.deltaF := by
    exact_mod_cast G.subcarrierFreq_sub k k'
  calc
    2 * (Real.pi : ℂ) * Complex.I * G.subcarrierFreq k * t +
        conj (2 * (Real.pi : ℂ) * Complex.I * G.subcarrierFreq k' * t)
      = 2 * (Real.pi : ℂ) * Complex.I *
          ((G.subcarrierFreq k : ℂ) - (G.subcarrierFreq k' : ℂ)) * t := by
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
    _ = (2 * Real.pi * Complex.I * (((k : ℤ) - (k' : ℤ) : ℤ) : ℂ) * G.deltaF) * t := by
        rw [hfreq]
        ring

/-- Exact continuous-time $L^2([0, 1 / \Delta f])$ orthogonality of the OFDM subcarriers over one
useful OFDM symbol interval $[0, 1 / \Delta f]$. -/
theorem subcarrierWave_orthogonality (G : OFDMGrid) (hΔ : 0 < G.deltaF)
    (k k' : Fin G.numSubcarriers) :
    (∫ t in (0 : ℝ)..(1 / G.deltaF),
      subcarrierWave G k t * star (subcarrierWave G k' t)) =
      if k = k' then ((1 / G.deltaF : ℝ) : ℂ) else 0 := by
  simp_rw [subcarrierWave_mul_star]
  split_ifs with hkk'
  · subst hkk'
    simp
  · let m : ℤ := (k : ℤ) - (k' : ℤ)
    have hm : m ≠ 0 := by
      intro hm0
      apply hkk'
      ext
      omega
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) * G.deltaF
    have hΔc : (G.deltaF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_) hΔc
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.I_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    change (∫ t in (0 : ℝ)..(1 / G.deltaF), Complex.exp (c * t)) = 0
    rw [integral_exp_mul_complex hc]
    have hperiod : c * ((1 / G.deltaF : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]
      push_cast
      field_simp [hΔc]
    rw [hperiod, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, zero_div]

/-! ### 3GPP TR 38.901 GSCM Multipath Channel Model -/

/-- Three-dimensional Cartesian unit arrival direction vector
$[\sin \theta_{\mathrm{ZOA}} \cos \phi_{\mathrm{AOA}},
  \sin \theta_{\mathrm{ZOA}} \sin \phi_{\mathrm{AOA}},
  \cos \theta_{\mathrm{ZOA}}]^T$ associated with zenith angle $\theta_{\mathrm{ZOA}}$ and azimuth
angle $\phi_{\mathrm{AOA}}$. -/
def sphericalArrivalDir (zoa aoa : ℝ) : Fin 3 → ℝ :=
  ![Real.sin zoa * Real.cos aoa, Real.sin zoa * Real.sin aoa, Real.cos zoa]

theorem sphericalArrivalDir_def (zoa aoa : ℝ) :
    sphericalArrivalDir zoa aoa =
      ![Real.sin zoa * Real.cos aoa, Real.sin zoa * Real.sin aoa, Real.cos zoa] := by
  rfl

@[simp, grind =]
theorem sphericalArrivalDir_zero (zoa aoa : ℝ) :
    sphericalArrivalDir zoa aoa 0 = Real.sin zoa * Real.cos aoa := by
  rfl

@[simp, grind =]
theorem sphericalArrivalDir_one (zoa aoa : ℝ) :
    sphericalArrivalDir zoa aoa 1 = Real.sin zoa * Real.sin aoa := by
  rfl

@[simp, grind =]
theorem sphericalArrivalDir_two (zoa aoa : ℝ) :
    sphericalArrivalDir zoa aoa 2 = Real.cos zoa := by
  rfl

/-- The spherical arrival direction vector has unit squared Euclidean norm for all arrival
angles. -/
@[simp]
theorem sphericalArrivalDir_sum_sq (zoa aoa : ℝ) :
    ∑ i : Fin 3, (sphericalArrivalDir zoa aoa i) ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  simp only [sphericalArrivalDir_zero, sphericalArrivalDir_one, sphericalArrivalDir_two]
  calc
    (Real.sin zoa * Real.cos aoa) ^ 2 + (Real.sin zoa * Real.sin aoa) ^ 2 + Real.cos zoa ^ 2
      = Real.sin zoa ^ 2 * (Real.cos aoa ^ 2 + Real.sin aoa ^ 2) + Real.cos zoa ^ 2 := by ring
    _ = Real.sin zoa ^ 2 * 1 + Real.cos zoa ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by
      rw [mul_one]
      exact Real.sin_sq_add_cos_sq zoa

@[simp, grind =]
theorem norm_toLp_sphericalArrivalDir (zoa aoa : ℝ) :
    ‖WithLp.toLp 2 (sphericalArrivalDir zoa aoa)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (sphericalArrivalDir zoa aoa)‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Physical Doppler shift $\nu = (\hat{\mathbf{r}}(\theta_{\mathrm{ZOA}}, \phi_{\mathrm{AOA}})
\cdot \mathbf{v}) / \lambda$ induced by a 3D user velocity vector $\mathbf{v}$ at carrier
wavelength $\lambda$. -/
def dopplerShiftOfVelocity (zoa aoa wavelength : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, sphericalArrivalDir zoa aoa i * v i) / wavelength

theorem dopplerShiftOfVelocity_def (zoa aoa wavelength : ℝ) (v : Fin 3 → ℝ) :
    dopplerShiftOfVelocity zoa aoa wavelength v =
      (∑ i : Fin 3, sphericalArrivalDir zoa aoa i * v i) / wavelength := by
  rfl

@[simp, grind =]
theorem dopplerShiftOfVelocity_zero (zoa aoa wavelength : ℝ) :
    dopplerShiftOfVelocity zoa aoa wavelength 0 = 0 := by
  simp [dopplerShiftOfVelocity]

@[simp, grind =]
theorem dopplerShiftOfVelocity_neg (zoa aoa wavelength : ℝ) (v : Fin 3 → ℝ) :
    dopplerShiftOfVelocity zoa aoa wavelength (-v) =
      -dopplerShiftOfVelocity zoa aoa wavelength v := by
  simp only [dopplerShiftOfVelocity, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_div]

/-- Cauchy–Schwarz bound on the velocity-induced Doppler shift: $|\nu| \le \|\mathbf{v}\|_2 /
\lambda$ for every 3D velocity vector $\mathbf{v}$ and positive carrier wavelength $\lambda > 0$. -/
theorem abs_dopplerShiftOfVelocity_le (zoa aoa wavelength : ℝ) (hw : 0 < wavelength)
    (v : Fin 3 → ℝ) :
    |dopplerShiftOfVelocity zoa aoa wavelength v| ≤ ‖WithLp.toLp 2 v‖ / wavelength := by
  rw [dopplerShiftOfVelocity, abs_div, abs_of_pos hw]
  refine div_le_div_of_nonneg_right ?_ hw.le
  have hinner :
      ∑ i : Fin 3, sphericalArrivalDir zoa aoa i * v i =
        ⟪WithLp.toLp 2 (sphericalArrivalDir zoa aoa), WithLp.toLp 2 v⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hinner]
  calc
    |⟪WithLp.toLp 2 (sphericalArrivalDir zoa aoa), WithLp.toLp 2 v⟫_ℝ|
      ≤ ‖WithLp.toLp 2 (sphericalArrivalDir zoa aoa)‖ * ‖WithLp.toLp 2 v‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖WithLp.toLp 2 v‖ := by
        rw [norm_toLp_sphericalArrivalDir, one_mul]

/-- Physical propagation parameters of an individual ray within a scattering cluster of a
geometry-based stochastic channel model (GSCM). -/
@[ext]
structure RayPath where
  /-- Complex path gain $\alpha_{n,m} \in \mathbb{C}$. -/
  alpha : ℂ
  /-- Propagation delay $\tau_{n,m} \in \mathbb{R}$ (s). -/
  tau : ℝ
  /-- Doppler frequency shift $\nu_{n,m} \in \mathbb{R}$ (Hz). -/
  doppler : ℝ
  /-- Zenith angle of arrival $\theta_{n,m,\mathrm{ZOA}}$. -/
  zoa : ℝ
  /-- Azimuth angle of arrival $\phi_{n,m,\mathrm{AOA}}$. -/
  aoa : ℝ
  /-- Zenith angle of departure $\theta_{n,m,\mathrm{ZOD}}$. -/
  zod : ℝ
  /-- Azimuth angle of departure $\phi_{n,m,\mathrm{AOD}}$. -/
  aod : ℝ

/-- Geometry-based stochastic channel model (GSCM) with $N_{\mathrm{BS}}$ base-station antennas,
$N_{\mathrm{UE}}$ user-equipment antennas, $N$ scattering clusters, and $M$ rays per cluster. -/
@[ext]
structure GSCMChannel (nBS nUE nClusters nRays : ℕ) where
  /-- Base-station antenna array response vector $\mathbf{a}_{\mathrm{BS}}(\theta, \phi)$. -/
  aBS : ℝ → ℝ → (Fin nBS → ℂ)
  /-- User-equipment antenna array response vector $\mathbf{a}_{\mathrm{UE}}(\theta, \phi)$. -/
  aUE : ℝ → ℝ → (Fin nUE → ℂ)
  /-- Ray parameters indexed by cluster $n$ and intra-cluster ray $m$. -/
  rays : Fin nClusters → Fin nRays → RayPath

/-- Delay-Doppler phase factor $e^{-i 2\pi f \tau_{n,m}} e^{i 2\pi \nu_{n,m} t}$ of a propagation
ray at time $t$ and carrier frequency $f$. -/
def rayPhase (R : RayPath) (t f : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * f * R.tau)) *
    Complex.exp (Complex.I * (2 * Real.pi * R.doppler * t))

theorem rayPhase_def (R : RayPath) (t f : ℝ) :
    rayPhase R t f =
      Complex.exp (-Complex.I * (2 * Real.pi * f * R.tau)) *
        Complex.exp (Complex.I * (2 * Real.pi * R.doppler * t)) := by
  cases R; rfl

theorem rayPhase_eq_exp (R : RayPath) (t f : ℝ) :
    rayPhase R t f =
      Complex.exp (((2 * Real.pi * (R.doppler * t - f * R.tau) : ℝ) : ℂ) * Complex.I) := by
  rw [rayPhase_def R, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp, grind =]
theorem rayPhase_zero_zero (R : RayPath) : rayPhase R 0 0 = 1 := by
  simp [rayPhase_def R]

@[simp, grind =]
theorem norm_rayPhase (R : RayPath) (t f : ℝ) : ‖rayPhase R t f‖ = 1 := by
  rw [rayPhase_eq_exp R]
  exact Complex.norm_exp_ofReal_mul_I _

theorem rayPhase_of_doppler_zero (R : RayPath) (h : R.doppler = 0) (t f : ℝ) :
    rayPhase R t f = rayPhase R 0 f := by
  simp [rayPhase_def R, h]

theorem rayPhase_of_tau_zero (R : RayPath) (h : R.tau = 0) (t f : ℝ) :
    rayPhase R t f = rayPhase R t 0 := by
  simp [rayPhase_def R, h]

theorem rayPhase_contDiff (R : RayPath) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ rayPhase R p.1 p.2) := by
  have h₁ : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ -Complex.I * ((2 * (Real.pi : ℂ) * p.2) * R.tau)) :=
    contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const)
  have h₂ : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ Complex.I * ((2 * (Real.pi : ℂ) * R.doppler) * p.1)) :=
    contDiff_const.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  exact (Complex.contDiff_exp.comp h₁).mul (Complex.contDiff_exp.comp h₂)

private theorem rayPhase_contDiff_time (R : RayPath) (f : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ rayPhase R t f) := by
  have h₂ : ContDiff ℝ ⊤
      (fun t : ℝ ↦ Complex.I * ((2 * (Real.pi : ℂ) * R.doppler) * t)) :=
    contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff)
  exact contDiff_const.mul (Complex.contDiff_exp.comp h₂)

private theorem rayPhase_contDiff_freq (R : RayPath) (t : ℝ) :
    ContDiff ℝ ⊤ (fun f : ℝ ↦ rayPhase R t f) := by
  have h₁ : ContDiff ℝ ⊤
      (fun f : ℝ ↦ -Complex.I * ((2 * (Real.pi : ℂ) * f) * R.tau)) :=
    contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)
  exact (Complex.contDiff_exp.comp h₁).mul contDiff_const

/-- Equivalence between the rank-one Hermitian outer product `Matrix.vecMulVec u (star v)` and the
column-matrix product $\mathbf{u} \mathbf{v}^H$. -/
theorem vecMulVec_star_eq_replicateCol_mul_conjTranspose {m n ι : Type*} [Unique ι]
    (u : m → ℂ) (v : n → ℂ) :
    Matrix.vecMulVec u (star v) =
      Matrix.replicateCol ι u * (Matrix.replicateCol ι v)ᴴ := by
  rw [Matrix.conjTranspose_replicateCol, ← Matrix.vecMulVec_eq ι]

/-- Exact Frobenius norm of a complex rank-one outer product $\mathbf{u} \mathbf{v}^H$:
$\|\mathbf{u} \mathbf{v}^H\|_F = \|\mathbf{u}\|_2 \|\mathbf{v}\|_2$. -/
theorem frobenius_norm_vecMulVec_star {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (v : n → ℂ) :
    ‖Matrix.vecMulVec u (star v)‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hnonneg : 0 ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.normSq_eq_norm_sq, norm_mul,
    norm_star, mul_pow]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Uplink MIMO channel matrix $\mathbf{H}_{\mathrm{UL}}(t, f) \in
\mathbb{C}^{N_{\mathrm{BS}} \times N_{\mathrm{UE}}}$ at time $t$ and carrier frequency $f$ under
the GSCM multipath sum over $N$ clusters and $M$ rays per cluster. -/
def GSCMChannel.uplinkCSI {nBS nUE nClusters nRays : ℕ}
    (C : GSCMChannel nBS nUE nClusters nRays) (t f : ℝ) :
    Matrix (Fin nBS) (Fin nUE) ℂ :=
  ∑ n : Fin nClusters, ∑ m : Fin nRays,
    ((C.rays n m).alpha * rayPhase (C.rays n m) t f) •
      Matrix.vecMulVec (C.aBS (C.rays n m).zoa (C.rays n m).aoa)
        (star (C.aUE (C.rays n m).zod (C.rays n m).aod))

theorem GSCMChannel.uplinkCSI_def {nBS nUE nClusters nRays : ℕ}
    (C : GSCMChannel nBS nUE nClusters nRays) (t f : ℝ) :
    C.uplinkCSI t f =
      ∑ n : Fin nClusters, ∑ m : Fin nRays,
        ((C.rays n m).alpha * rayPhase (C.rays n m) t f) •
          Matrix.vecMulVec (C.aBS (C.rays n m).zoa (C.rays n m).aoa)
            (star (C.aUE (C.rays n m).zod (C.rays n m).aod)) := by
  cases C; rfl

@[simp, grind =]
theorem GSCMChannel.uplinkCSI_apply {nBS nUE nClusters nRays : ℕ}
    (C : GSCMChannel nBS nUE nClusters nRays) (t f : ℝ) (i : Fin nBS) (j : Fin nUE) :
    C.uplinkCSI t f i j =
      ∑ n : Fin nClusters, ∑ m : Fin nRays,
        (C.rays n m).alpha * rayPhase (C.rays n m) t f *
          (C.aBS (C.rays n m).zoa (C.rays n m).aoa i *
            star (C.aUE (C.rays n m).zod (C.rays n m).aod j)) := by
  simp [C.uplinkCSI_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Joint $C^\infty$ smoothness of the GSCM uplink channel response $(t, f) \mapsto
\mathbf{H}_{\mathrm{UL}}(t, f)$. -/
theorem GSCMChannel.uplinkCSI_contDiff {nBS nUE nClusters nRays : ℕ}
    (C : GSCMChannel nBS nUE nClusters nRays) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ C.uplinkCSI p.1 p.2) := by
  unfold GSCMChannel.uplinkCSI
  refine ContDiff.sum fun n _ ↦ ContDiff.sum fun m _ ↦ ?_
  exact (contDiff_const.mul (rayPhase_contDiff (C.rays n m))).smul contDiff_const

theorem GSCMChannel.uplinkCSI_contDiff_time {nBS nUE nClusters nRays : ℕ}
    (C : GSCMChannel nBS nUE nClusters nRays) (f : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ C.uplinkCSI t f) := by
  unfold GSCMChannel.uplinkCSI
  refine ContDiff.sum fun n _ ↦ ContDiff.sum fun m _ ↦ ?_
  exact (contDiff_const.mul (rayPhase_contDiff_time (C.rays n m) f)).smul contDiff_const

theorem GSCMChannel.uplinkCSI_contDiff_freq {nBS nUE nClusters nRays : ℕ}
    (C : GSCMChannel nBS nUE nClusters nRays) (t : ℝ) :
    ContDiff ℝ ⊤ (fun f : ℝ ↦ C.uplinkCSI t f) := by
  unfold GSCMChannel.uplinkCSI
  refine ContDiff.sum fun n _ ↦ ContDiff.sum fun m _ ↦ ?_
  exact (contDiff_const.mul (rayPhase_contDiff_freq (C.rays n m) t)).smul contDiff_const

/-- Under static mobility (zero Doppler shift on every ray), the GSCM uplink channel is strictly
time-invariant. -/
theorem GSCMChannel.uplinkCSI_time_invariant_of_doppler_zero {nBS nUE nClusters nRays : ℕ}
    (C : GSCMChannel nBS nUE nClusters nRays)
    (hStatic : ∀ n m, (C.rays n m).doppler = 0) (t f : ℝ) :
    C.uplinkCSI t f = C.uplinkCSI 0 f := by
  unfold GSCMChannel.uplinkCSI
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [rayPhase_of_doppler_zero (C.rays n m) (hStatic n m) t f]

/-- When all ray delays vanish, the GSCM uplink channel is strictly flat across frequency. -/
theorem GSCMChannel.uplinkCSI_freq_flat_of_tau_zero {nBS nUE nClusters nRays : ℕ}
    (C : GSCMChannel nBS nUE nClusters nRays)
    (hFlat : ∀ n m, (C.rays n m).tau = 0) (t f : ℝ) :
    C.uplinkCSI t f = C.uplinkCSI t 0 := by
  unfold GSCMChannel.uplinkCSI
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [rayPhase_of_tau_zero (C.rays n m) (hFlat n m) t f]

/-- Uniform time-frequency Frobenius norm upper bound on $\mathbf{H}_{\mathrm{UL}}(t, f)$ in terms
of the ray gain magnitudes and Euclidean array response norms. -/
theorem GSCMChannel.frobenius_norm_uplinkCSI_le {nBS nUE nClusters nRays : ℕ}
    (C : GSCMChannel nBS nUE nClusters nRays) (t f : ℝ) :
    ‖C.uplinkCSI t f‖ ≤
      ∑ n : Fin nClusters, ∑ m : Fin nRays,
        ‖(C.rays n m).alpha‖ *
          ‖WithLp.toLp 2 (C.aBS (C.rays n m).zoa (C.rays n m).aoa)‖ *
          ‖WithLp.toLp 2 (C.aUE (C.rays n m).zod (C.rays n m).aod)‖ := by
  rw [C.uplinkCSI_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_smul, norm_mul, norm_rayPhase, mul_one, frobenius_norm_vecMulVec_star, mul_assoc]

/-! ### TDD Channel Reciprocity and Uplink Pilot / LS Estimation -/

/-- Downlink MIMO channel matrix $\mathbf{H}_{\mathrm{DL}} = \mathbf{H}_{\mathrm{UL}}^T \in
\mathbb{C}^{N_{\mathrm{UE}} \times N_{\mathrm{BS}}}$ obtained from the uplink channel matrix via
time-division duplexing (TDD) reciprocity. -/
def downlinkCSI {nBS nUE : ℕ} (H : Matrix (Fin nBS) (Fin nUE) ℂ) :
    Matrix (Fin nUE) (Fin nBS) ℂ :=
  H.transpose

theorem downlinkCSI_def {nBS nUE : ℕ} (H : Matrix (Fin nBS) (Fin nUE) ℂ) :
    downlinkCSI H = H.transpose := by
  rfl

@[simp, grind =]
theorem downlinkCSI_apply {nBS nUE : ℕ} (H : Matrix (Fin nBS) (Fin nUE) ℂ)
    (j : Fin nUE) (i : Fin nBS) :
    downlinkCSI H j i = H i j := by
  rfl

@[simp, grind =]
theorem downlinkCSI_downlinkCSI {nBS nUE : ℕ} (H : Matrix (Fin nBS) (Fin nUE) ℂ) :
    downlinkCSI (downlinkCSI H) = H := by
  rfl

@[simp, grind =]
theorem downlinkCSI_zero {nBS nUE : ℕ} :
    downlinkCSI (0 : Matrix (Fin nBS) (Fin nUE) ℂ) = 0 := by
  exact Matrix.transpose_zero

@[simp, grind =]
theorem downlinkCSI_add {nBS nUE : ℕ} (H₁ H₂ : Matrix (Fin nBS) (Fin nUE) ℂ) :
    downlinkCSI (H₁ + H₂) = downlinkCSI H₁ + downlinkCSI H₂ := by
  exact Matrix.transpose_add H₁ H₂

@[simp, grind =]
theorem downlinkCSI_sub {nBS nUE : ℕ} (H₁ H₂ : Matrix (Fin nBS) (Fin nUE) ℂ) :
    downlinkCSI (H₁ - H₂) = downlinkCSI H₁ - downlinkCSI H₂ := by
  exact Matrix.transpose_sub H₁ H₂

@[simp, grind =]
theorem downlinkCSI_smul {nBS nUE : ℕ} (c : ℂ) (H : Matrix (Fin nBS) (Fin nUE) ℂ) :
    downlinkCSI (c • H) = c • downlinkCSI H := by
  exact Matrix.transpose_smul c H

/-- TDD channel reciprocity bundled as a $\mathbb{C}$-linear equivalence between uplink and
downlink CSI spaces. -/
def reciprocityEquiv (nBS nUE : ℕ) :
    Matrix (Fin nBS) (Fin nUE) ℂ ≃ₗ[ℂ] Matrix (Fin nUE) (Fin nBS) ℂ where
  toFun := downlinkCSI
  map_add' := downlinkCSI_add
  map_smul' := downlinkCSI_smul
  invFun := downlinkCSI
  left_inv := downlinkCSI_downlinkCSI
  right_inv := downlinkCSI_downlinkCSI

@[simp, grind =]
theorem reciprocityEquiv_apply {nBS nUE : ℕ} (H : Matrix (Fin nBS) (Fin nUE) ℂ) :
    reciprocityEquiv nBS nUE H = downlinkCSI H := by
  rfl

@[simp, grind =]
theorem reciprocityEquiv_symm (nBS nUE : ℕ) :
    (reciprocityEquiv nBS nUE).symm = reciprocityEquiv nUE nBS := by
  rfl

/-- TDD reciprocity preserves the Frobenius norm identically. -/
@[simp, grind =]
theorem frobenius_norm_downlinkCSI {nBS nUE : ℕ} (H : Matrix (Fin nBS) (Fin nUE) ℂ) :
    ‖downlinkCSI H‖ = ‖H‖ := by
  exact Matrix.frobenius_norm_transpose H

theorem frobenius_norm_downlinkCSI_sub {nBS nUE : ℕ}
    (H₁ H₂ : Matrix (Fin nBS) (Fin nUE) ℂ) :
    ‖downlinkCSI H₁ - downlinkCSI H₂‖ = ‖H₁ - H₂‖ := by
  rw [← downlinkCSI_sub, frobenius_norm_downlinkCSI]

/-- Uplink pilot observation $\mathbf{Y}_p = \mathbf{H}_{\mathrm{UL}} \mathbf{X}_p + \mathbf{N}$
received across $N_{\mathrm{BS}}$ base-station antennas over $T_p$ pilot symbol durations. -/
def pilotReceivedSignal {nBS nUE T_p : ℕ}
    (H_UL : Matrix (Fin nBS) (Fin nUE) ℂ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ)
    (N_noise : Matrix (Fin nBS) (Fin T_p) ℂ) :
    Matrix (Fin nBS) (Fin T_p) ℂ :=
  H_UL * X_p + N_noise

theorem pilotReceivedSignal_def {nBS nUE T_p : ℕ}
    (H_UL : Matrix (Fin nBS) (Fin nUE) ℂ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ)
    (N_noise : Matrix (Fin nBS) (Fin T_p) ℂ) :
    pilotReceivedSignal H_UL X_p N_noise = H_UL * X_p + N_noise := by
  rfl

@[simp, grind =]
theorem pilotReceivedSignal_zero_noise {nBS nUE T_p : ℕ}
    (H_UL : Matrix (Fin nBS) (Fin nUE) ℂ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ) :
    pilotReceivedSignal H_UL X_p 0 = H_UL * X_p := by
  exact add_zero _

/-- Row-orthogonality condition $\mathbf{X}_p \mathbf{X}_p^H = P_{\mathrm{pilot}} \mathbf{I}$ for a
known uplink pilot matrix $\mathbf{X}_p \in \mathbb{C}^{N_{\mathrm{UE}} \times T_p}$ with per-port
pilot energy $P_{\mathrm{pilot}}$. -/
def IsOrthogonalPilot {nUE T_p : ℕ} (pilotPower : ℝ) (X_p : Matrix (Fin nUE) (Fin T_p) ℂ) : Prop :=
  X_p * X_pᴴ = (pilotPower : ℂ) • (1 : Matrix (Fin nUE) (Fin nUE) ℂ)

theorem isOrthogonalPilot_iff {nUE T_p : ℕ} (pilotPower : ℝ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ) :
    IsOrthogonalPilot pilotPower X_p ↔
      X_p * X_pᴴ = (pilotPower : ℂ) • (1 : Matrix (Fin nUE) (Fin nUE) ℂ) := by
  rfl

/-- Any scaled identity pilot matrix $\sqrt{P_{\mathrm{pilot}}} \mathbf{I}_{N_{\mathrm{UE}}}$ with
$P_{\mathrm{pilot}} \ge 0$ satisfies row-orthogonality with pilot energy $P_{\mathrm{pilot}}$. -/
theorem isOrthogonalPilot_sqrt_smul_one (nUE : ℕ) {pilotPower : ℝ} (hp : 0 ≤ pilotPower) :
    IsOrthogonalPilot pilotPower
      ((Real.sqrt pilotPower : ℂ) • (1 : Matrix (Fin nUE) (Fin nUE) ℂ)) := by
  rw [IsOrthogonalPilot, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_one, smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hp]

/-- Squared Frobenius norm of an orthogonal pilot matrix: $\|\mathbf{X}_p\|_F^2 =
N_{\mathrm{UE}} P_{\mathrm{pilot}}$. -/
theorem frobenius_norm_sq_of_isOrthogonalPilot {nUE T_p : ℕ} {pilotPower : ℝ}
    {X_p : Matrix (Fin nUE) (Fin T_p) ℂ} (hOrth : IsOrthogonalPilot pilotPower X_p) :
    ‖X_p‖ ^ 2 = (nUE : ℝ) * pilotPower := by
  have htrace : (((‖X_pᴴ‖ ^ 2 : ℝ) : ℂ)) = ((X_pᴴ)ᴴ * X_pᴴ).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_conjTranspose, hOrth,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htrace
  exact Complex.ofReal_injective (by simpa [mul_comm] using htrace)

theorem frobenius_norm_of_isOrthogonalPilot {nUE T_p : ℕ} {pilotPower : ℝ}
    {X_p : Matrix (Fin nUE) (Fin T_p) ℂ}
    (hOrth : IsOrthogonalPilot pilotPower X_p) :
    ‖X_p‖ = Real.sqrt ((nUE : ℝ) * pilotPower) := by
  rw [← frobenius_norm_sq_of_isOrthogonalPilot hOrth, Real.sqrt_sq (norm_nonneg X_p)]

/-- Least-squares (LS) matched-filter uplink channel estimator $\hat{\mathbf{H}}_{\mathrm{UL}} =
P_{\mathrm{pilot}}^{-1} \mathbf{Y}_p \mathbf{X}_p^H$ for orthogonal pilots. -/
def lsChannelEstimate {nBS nUE T_p : ℕ}
    (pilotPower : ℝ)
    (Y_p : Matrix (Fin nBS) (Fin T_p) ℂ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ) :
    Matrix (Fin nBS) (Fin nUE) ℂ :=
  ((pilotPower : ℂ)⁻¹) • (Y_p * X_pᴴ)

theorem lsChannelEstimate_def {nBS nUE T_p : ℕ}
    (pilotPower : ℝ)
    (Y_p : Matrix (Fin nBS) (Fin T_p) ℂ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ) :
    lsChannelEstimate pilotPower Y_p X_p = ((pilotPower : ℂ)⁻¹) • (Y_p * X_pᴴ) := by
  rfl

/-- Exact signal-plus-noise decomposition of the LS channel estimator under orthogonal pilots:
$\hat{\mathbf{H}}_{\mathrm{UL}} = \mathbf{H}_{\mathrm{UL}} + P_{\mathrm{pilot}}^{-1}
\mathbf{N} \mathbf{X}_p^H$. -/
theorem lsChannelEstimate_pilotReceivedSignal {nBS nUE T_p : ℕ}
    (pilotPower : ℝ) (hp : pilotPower ≠ 0)
    (H_UL : Matrix (Fin nBS) (Fin nUE) ℂ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ)
    (hOrth : IsOrthogonalPilot pilotPower X_p)
    (N_noise : Matrix (Fin nBS) (Fin T_p) ℂ) :
    lsChannelEstimate pilotPower (pilotReceivedSignal H_UL X_p N_noise) X_p =
      H_UL + ((pilotPower : ℂ)⁻¹) • (N_noise * X_pᴴ) := by
  have hpc : (pilotPower : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  rw [lsChannelEstimate, pilotReceivedSignal, Matrix.add_mul, Matrix.mul_assoc, hOrth,
    Matrix.mul_smul, Matrix.mul_one, smul_add, inv_smul_smul₀ hpc]

/-- In the absence of additive noise, the LS estimator recovers the true uplink channel matrix
exactly. -/
theorem lsChannelEstimate_noiseless {nBS nUE T_p : ℕ}
    (pilotPower : ℝ) (hp : pilotPower ≠ 0)
    (H_UL : Matrix (Fin nBS) (Fin nUE) ℂ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ)
    (hOrth : IsOrthogonalPilot pilotPower X_p)
    (N_noise : Matrix (Fin nBS) (Fin T_p) ℂ)
    (hN : N_noise = 0) :
    lsChannelEstimate pilotPower (pilotReceivedSignal H_UL X_p N_noise) X_p = H_UL := by
  rw [lsChannelEstimate_pilotReceivedSignal pilotPower hp H_UL X_p hOrth N_noise, hN,
    Matrix.zero_mul, smul_zero, add_zero]

/-- Frobenius norm bound on the LS channel estimation error in terms of noise and pilot Frobenius
norms. -/
theorem frobenius_norm_lsChannelEstimate_sub_le {nBS nUE T_p : ℕ}
    (pilotPower : ℝ) (hp : pilotPower ≠ 0)
    (H_UL : Matrix (Fin nBS) (Fin nUE) ℂ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ)
    (hOrth : IsOrthogonalPilot pilotPower X_p)
    (N_noise : Matrix (Fin nBS) (Fin T_p) ℂ) :
    ‖lsChannelEstimate pilotPower (pilotReceivedSignal H_UL X_p N_noise) X_p - H_UL‖ ≤
      |pilotPower|⁻¹ * (‖N_noise‖ * ‖X_p‖) := by
  rw [lsChannelEstimate_pilotReceivedSignal pilotPower hp H_UL X_p hOrth N_noise,
    add_sub_cancel_left, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg pilotPower))
  simpa only [Matrix.frobenius_norm_conjTranspose] using Matrix.frobenius_norm_mul N_noise X_pᴴ

/-- Closed-form Frobenius norm bound on the LS estimation error in terms of $\sqrt{N_{\mathrm{UE}}
/ P_{\mathrm{pilot}}} \|\mathbf{N}\|_F$ for positive pilot power. -/
theorem frobenius_norm_lsChannelEstimate_sub_le_sqrt {nBS nUE T_p : ℕ}
    (pilotPower : ℝ) (hp : 0 < pilotPower)
    (H_UL : Matrix (Fin nBS) (Fin nUE) ℂ)
    (X_p : Matrix (Fin nUE) (Fin T_p) ℂ)
    (hOrth : IsOrthogonalPilot pilotPower X_p)
    (N_noise : Matrix (Fin nBS) (Fin T_p) ℂ) :
    ‖lsChannelEstimate pilotPower (pilotReceivedSignal H_UL X_p N_noise) X_p - H_UL‖ ≤
      (Real.sqrt (nUE : ℝ) / Real.sqrt pilotPower) * ‖N_noise‖ := by
  refine (frobenius_norm_lsChannelEstimate_sub_le pilotPower hp.ne' H_UL X_p hOrth N_noise).trans
    (le_of_eq ?_)
  rw [abs_of_pos hp, frobenius_norm_of_isOrthogonalPilot hOrth,
    Real.sqrt_mul (Nat.cast_nonneg nUE)]
  have hsqrt : Real.sqrt pilotPower ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : Real.sqrt pilotPower * Real.sqrt pilotPower = pilotPower := Real.mul_self_sqrt hp.le
  calc
    pilotPower⁻¹ * (‖N_noise‖ * (Real.sqrt (nUE : ℝ) * Real.sqrt pilotPower))
      = (Real.sqrt pilotPower * Real.sqrt pilotPower)⁻¹ *
          (‖N_noise‖ * (Real.sqrt (nUE : ℝ) * Real.sqrt pilotPower)) := by rw [hsq]
    _ = (Real.sqrt (nUE : ℝ) / Real.sqrt pilotPower) * ‖N_noise‖ := by
      field_simp [hsqrt]

/-! ### Historical and Future CSI Windows and Reciprocal Downlink Prediction -/

/-- Historical uplink CSI window $\mathcal{H}_{\mathrm{past}} = \{\mathbf{H}_{\mathrm{UL}}(t_0 - L
+ 1), \dots, \mathbf{H}_{\mathrm{UL}}(t_0)\}$ of length $L$ ending at discrete time $t_0$. -/
def pastCSIWindow {nBS nUE : ℕ} (L : ℕ) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) :
    Fin L → Matrix (Fin nBS) (Fin nUE) ℂ :=
  fun l ↦ seq (t₀ - (L : ℤ) + 1 + (l : ℤ))

theorem pastCSIWindow_def {nBS nUE : ℕ} (L : ℕ) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) :
    pastCSIWindow L t₀ seq = fun (l : Fin L) ↦ seq (t₀ - (L : ℤ) + 1 + (l : ℤ)) := by
  rfl

@[simp, grind =]
theorem pastCSIWindow_apply {nBS nUE : ℕ} (L : ℕ) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) (l : Fin L) :
    pastCSIWindow L t₀ seq l = seq (t₀ - (L : ℤ) + 1 + (l : ℤ)) := by
  rfl

@[grind =]
theorem pastCSIWindow_zero {nBS nUE L : ℕ} (hL : 0 < L) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) :
    pastCSIWindow L t₀ seq ⟨0, hL⟩ = seq (t₀ - (L : ℤ) + 1) := by
  simp [pastCSIWindow]

@[grind =]
theorem pastCSIWindow_last {nBS nUE L : ℕ} (hL : 0 < L) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) :
    pastCSIWindow L t₀ seq ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = seq t₀ := by
  simp only [pastCSIWindow]
  congr 1
  omega

/-- Future uplink CSI target window $\mathcal{H}_{\mathrm{future}} = \{\mathbf{H}_{\mathrm{UL}}(t_0
+ 1), \dots, \mathbf{H}_{\mathrm{UL}}(t_0 + P)\}$ of horizon length $P$ starting at $t_0 + 1$. -/
def futureCSIWindow {nBS nUE : ℕ} (P : ℕ) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) :
    Fin P → Matrix (Fin nBS) (Fin nUE) ℂ :=
  fun p ↦ seq (t₀ + 1 + (p : ℤ))

theorem futureCSIWindow_def {nBS nUE : ℕ} (P : ℕ) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) :
    futureCSIWindow P t₀ seq = fun (p : Fin P) ↦ seq (t₀ + 1 + (p : ℤ)) := by
  rfl

@[simp, grind =]
theorem futureCSIWindow_apply {nBS nUE : ℕ} (P : ℕ) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) (p : Fin P) :
    futureCSIWindow P t₀ seq p = seq (t₀ + 1 + (p : ℤ)) := by
  rfl

@[grind =]
theorem futureCSIWindow_zero {nBS nUE P : ℕ} (hP : 0 < P) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) :
    futureCSIWindow P t₀ seq ⟨0, hP⟩ = seq (t₀ + 1) := by
  simp [futureCSIWindow]

@[grind =]
theorem futureCSIWindow_last {nBS nUE P : ℕ} (hP : 0 < P) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) :
    futureCSIWindow P t₀ seq ⟨P - 1, Nat.sub_lt hP Nat.one_pos⟩ = seq (t₀ + (P : ℤ)) := by
  simp only [futureCSIWindow]
  congr 1
  omega

/-- Concatenating the past CSI window of length $L$ at $t_0$ with the future CSI window of length
$P$ at $t_0$ yields the single contiguous CSI window of length $L + P$ ending at $t_0 + P$. -/
theorem append_pastCSIWindow_futureCSIWindow {nBS nUE : ℕ} (L P : ℕ) (t₀ : ℤ)
    (seq : ℤ → Matrix (Fin nBS) (Fin nUE) ℂ) :
    Fin.append (pastCSIWindow L t₀ seq) (futureCSIWindow P t₀ seq) =
      pastCSIWindow (L + P) (t₀ + (P : ℤ)) seq := by
  ext k
  refine Fin.addCases (fun l ↦ ?_) (fun p ↦ ?_) k
  · rw [Fin.append_left, pastCSIWindow_apply, pastCSIWindow_apply]
    congr 1
    simp only [Fin.val_castAdd, Nat.cast_add]
    ring
  · rw [Fin.append_right, futureCSIWindow_apply, pastCSIWindow_apply]
    congr 1
    simp only [Fin.val_natAdd, Nat.cast_add]
    ring

/-- Reciprocal future downlink CSI sequence $\hat{\mathbf{H}}_{\mathrm{DL}}(t_0 + p) =
(\hat{\mathbf{H}}_{\mathrm{UL}}(t_0 + p))^T$ obtained step-wise from a predicted uplink CSI
sequence. -/
def predictDLSeq {nBS nUE P : ℕ}
    (predUL : Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    Fin P → Matrix (Fin nUE) (Fin nBS) ℂ :=
  fun p ↦ downlinkCSI (predUL p)

theorem predictDLSeq_def {nBS nUE P : ℕ}
    (predUL : Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    predictDLSeq predUL = fun p ↦ downlinkCSI (predUL p) := by
  rfl

@[simp, grind =]
theorem predictDLSeq_apply {nBS nUE P : ℕ}
    (predUL : Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) (p : Fin P) :
    predictDLSeq predUL p = downlinkCSI (predUL p) := by
  rfl

/-- Step-wise Frobenius prediction error is identical between the reciprocal downlink prediction
and the underlying uplink prediction. -/
@[grind =]
theorem frobenius_norm_predictDLSeq_sub {nBS nUE P : ℕ}
    (predUL trueUL : Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) (p : Fin P) :
    ‖predictDLSeq predUL p - predictDLSeq trueUL p‖ = ‖predUL p - trueUL p‖ := by
  exact frobenius_norm_downlinkCSI_sub (predUL p) (trueUL p)

/-- Horizon-summed squared Frobenius prediction error is identical between the reciprocal downlink
prediction sequence and the uplink prediction sequence. -/
theorem sum_frobenius_norm_sq_predictDLSeq_sub {nBS nUE P : ℕ}
    (predUL trueUL : Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    ∑ p : Fin P, ‖predictDLSeq predUL p - predictDLSeq trueUL p‖ ^ 2 =
      ∑ p : Fin P, ‖predUL p - trueUL p‖ ^ 2 := by
  simp only [frobenius_norm_predictDLSeq_sub]

theorem sum_frobenius_norm_sq_predictDLSeq {nBS nUE P : ℕ}
    (seqUL : Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    ∑ p : Fin P, ‖predictDLSeq seqUL p‖ ^ 2 = ∑ p : Fin P, ‖seqUL p‖ ^ 2 := by
  simp only [predictDLSeq_apply, frobenius_norm_downlinkCSI]

/-! ### Column-Major Vectorization, Complex-to-Real Representation, and Subcarrier Batching -/

/-- Row index bound $i \bmod N_{\mathrm{BS}} < N_{\mathrm{BS}}$ for a column-major linear index
$i \in \{0, \dots, N_{\mathrm{BS}} N_{\mathrm{UE}} - 1\}$. -/
theorem colMajorRow_lt {nBS nUE : ℕ} (idx : Fin (nBS * nUE)) : idx.val % nBS < nBS := by
  have hnBS : 0 < nBS := by
    by_contra h
    have h0 : nBS = 0 := Nat.eq_zero_of_not_pos h
    exact Nat.not_lt_zero idx.val (by simpa [h0] using idx.isLt)
  exact Nat.mod_lt idx.val hnBS

/-- Column index bound $i / N_{\mathrm{BS}} < N_{\mathrm{UE}}$ for a column-major linear index
$i \in \{0, \dots, N_{\mathrm{BS}} N_{\mathrm{UE}} - 1\}$. -/
theorem colMajorCol_lt {nBS nUE : ℕ} (idx : Fin (nBS * nUE)) : idx.val / nBS < nUE := by
  have hnBS : 0 < nBS := by
    by_contra h
    have h0 : nBS = 0 := Nat.eq_zero_of_not_pos h
    exact Nat.not_lt_zero idx.val (by simpa [h0] using idx.isLt)
  rw [Nat.div_lt_iff_lt_mul hnBS]
  exact idx.isLt.trans_eq (Nat.mul_comm nBS nUE)

/-- Linear index bound $c N_{\mathrm{BS}} + r < N_{\mathrm{BS}} N_{\mathrm{UE}}$ for $(r, c) \in
\mathrm{Fin}\,N_{\mathrm{BS}} \times \mathrm{Fin}\,N_{\mathrm{UE}}$. -/
theorem colMajorLinear_lt {nBS nUE : ℕ} (r : Fin nBS) (c : Fin nUE) :
    c.val * nBS + r.val < nBS * nUE := by
  calc
    c.val * nBS + r.val < c.val * nBS + nBS := Nat.add_lt_add_left r.isLt (c.val * nBS)
    _ = (c.val + 1) * nBS := by ring
    _ ≤ nUE * nBS := Nat.mul_le_mul_right nBS (Nat.succ_le_of_lt c.isLt)
    _ = nBS * nUE := Nat.mul_comm nUE nBS

/-- Column-major matrix vectorization $\mathrm{vec} : R^{N_{\mathrm{BS}} \times N_{\mathrm{UE}}}
\xrightarrow{\sim} R^{N_{\mathrm{BS}} N_{\mathrm{UE}}}$ stacking columns $c = 0, \dots,
N_{\mathrm{UE}} - 1$ sequentially so matrix entry $(r, c)$ maps to linear index
$c N_{\mathrm{BS}} + r$. -/
def vecColMajorEquiv (nBS nUE : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin nBS) (Fin nUE) R ≃ₗ[R] (Fin (nBS * nUE) → R) where
  toFun H idx := H ⟨idx.val % nBS, colMajorRow_lt idx⟩ ⟨idx.val / nBS, colMajorCol_lt idx⟩
  map_add' H₁ H₂ := by
    ext idx
    rfl
  map_smul' c H := by
    ext idx
    rfl
  invFun v := Matrix.of fun r c ↦ v ⟨c.val * nBS + r.val, colMajorLinear_lt r c⟩
  left_inv H := by
    ext r c
    have hnBS : 0 < nBS := Nat.zero_le r.val |>.trans_lt r.isLt
    have hmod : (c.val * nBS + r.val) % nBS = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hdiv : (c.val * nBS + r.val) / nBS = c.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnBS, Nat.div_eq_of_lt r.isLt, zero_add]
    simp only [Matrix.of_apply]
    congr
  right_inv v := by
    ext idx
    simp only [Matrix.of_apply]
    congr 1
    ext
    dsimp only
    rw [Nat.mul_comm _ nBS]
    exact Nat.div_add_mod idx.val nBS

theorem vecColMajorEquiv_apply (nBS nUE : ℕ) (R : Type*) [Semiring R]
    (H : Matrix (Fin nBS) (Fin nUE) R) (idx : Fin (nBS * nUE)) :
    vecColMajorEquiv nBS nUE R H idx =
      H ⟨idx.val % nBS, colMajorRow_lt idx⟩ ⟨idx.val / nBS, colMajorCol_lt idx⟩ := by
  rfl

@[simp, grind =]
theorem vecColMajorEquiv_apply_mul_add (nBS nUE : ℕ) (R : Type*) [Semiring R]
    (H : Matrix (Fin nBS) (Fin nUE) R) (r : Fin nBS) (c : Fin nUE)
    (h : (c : ℕ) * nBS + (r : ℕ) < nBS * nUE) :
    vecColMajorEquiv nBS nUE R H ⟨(c : ℕ) * nBS + (r : ℕ), h⟩ = H r c := by
  have hsymm := (vecColMajorEquiv nBS nUE R).symm_apply_apply H
  exact congr_fun₂ hsymm r c

@[simp, grind =]
theorem vecColMajorEquiv_symm_apply (nBS nUE : ℕ) (R : Type*) [Semiring R]
    (v : Fin (nBS * nUE) → R) (r : Fin nBS) (c : Fin nUE) :
    (vecColMajorEquiv nBS nUE R).symm v r c =
      v ⟨(c : ℕ) * nBS + (r : ℕ), colMajorLinear_lt r c⟩ := by
  rfl

private def colMajorIndexEquiv (nBS nUE : ℕ) : Fin nBS × Fin nUE ≃ Fin (nBS * nUE) where
  toFun rc := ⟨rc.2.val * nBS + rc.1.val, colMajorLinear_lt rc.1 rc.2⟩
  invFun idx := (⟨idx.val % nBS, colMajorRow_lt idx⟩, ⟨idx.val / nBS, colMajorCol_lt idx⟩)
  left_inv := fun ⟨r, c⟩ ↦ by
    have hnBS : 0 < nBS := Nat.zero_le r.val |>.trans_lt r.isLt
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnBS, Nat.div_eq_of_lt r.isLt, zero_add]
  right_inv idx := by
    ext
    dsimp only
    rw [Nat.mul_comm _ nBS]
    exact Nat.div_add_mod idx.val nBS

/-- Summing any function across the column-major vectorized entries equals the double sum across
rows and columns of the original matrix. -/
theorem sum_comp_vecColMajorEquiv {M : Type*} [AddCommMonoid M]
    (nBS nUE : ℕ) (R : Type*) [Semiring R]
    (H : Matrix (Fin nBS) (Fin nUE) R) (f : R → M) :
    (∑ idx : Fin (nBS * nUE), f (vecColMajorEquiv nBS nUE R H idx)) =
      ∑ r : Fin nBS, ∑ c : Fin nUE, f (H r c) := by
  rw [← Equiv.sum_comp (colMajorIndexEquiv nBS nUE), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [colMajorIndexEquiv, Equiv.coe_fn_mk]
  rw [vecColMajorEquiv_apply_mul_add]

/-- Real-valued vectorized CSI feature dimension $N = 2 N_{\mathrm{BS}} N_{\mathrm{UE}}$. -/
abbrev csiRealDim (nBS nUE : ℕ) : ℕ :=
  2 * (nBS * nUE)

/-- Real-part block index bound $i < 2 N_{\mathrm{BS}} N_{\mathrm{UE}}$ for $i \in
\mathrm{Fin}(N_{\mathrm{BS}} N_{\mathrm{UE}})$. -/
theorem csiRealRe_lt {nBS nUE : ℕ} (idx : Fin (nBS * nUE)) :
    idx.val < csiRealDim nBS nUE := by
  change idx.val < 2 * (nBS * nUE)
  have h := idx.isLt
  omega

/-- Imaginary-part block index bound $N_{\mathrm{BS}} N_{\mathrm{UE}} + i <
2 N_{\mathrm{BS}} N_{\mathrm{UE}}$ for $i \in \mathrm{Fin}(N_{\mathrm{BS}} N_{\mathrm{UE}})$. -/
theorem csiRealIm_lt {nBS nUE : ℕ} (idx : Fin (nBS * nUE)) :
    nBS * nUE + idx.val < csiRealDim nBS nUE := by
  change nBS * nUE + idx.val < 2 * (nBS * nUE)
  have h := idx.isLt
  omega

private theorem csiRealSub_lt {nBS nUE : ℕ} (i : Fin (csiRealDim nBS nUE))
    (h : ¬ i.val < nBS * nUE) : i.val - nBS * nUE < nBS * nUE := by
  have hi : i.val < 2 * (nBS * nUE) := i.isLt
  omega

/-- Real-linear isomorphism $\mathbb{C}^{N_{\mathrm{BS}} \times N_{\mathrm{UE}}}
\simeq_{\mathbb{R}} \mathbb{R}^{2 N_{\mathrm{BS}} N_{\mathrm{UE}}}$ mapping
$\mathbf{H}_{\mathrm{UL}}$ to the stacked real vector
$[\mathrm{Re}(\mathrm{vec}(\mathbf{H}_{\mathrm{UL}}))^T,
\mathrm{Im}(\mathrm{vec}(\mathbf{H}_{\mathrm{UL}}))^T]^T$. -/
def csiToRealEquiv (nBS nUE : ℕ) :
    Matrix (Fin nBS) (Fin nUE) ℂ ≃ₗ[ℝ] (Fin (csiRealDim nBS nUE) → ℝ) where
  toFun H i :=
    if h : i.val < nBS * nUE then
      (vecColMajorEquiv nBS nUE ℂ H ⟨i.val, h⟩).re
    else
      (vecColMajorEquiv nBS nUE ℂ H ⟨i.val - nBS * nUE, csiRealSub_lt i h⟩).im
  map_add' H₁ H₂ := by
    ext i
    by_cases h : i.val < nBS * nUE <;> simp [h]
  map_smul' r H := by
    ext i
    by_cases h : i.val < nBS * nUE <;>
      simp [h, vecColMajorEquiv_apply]
  invFun x :=
    (vecColMajorEquiv nBS nUE ℂ).symm fun idx ↦
      ⟨x ⟨idx.val, csiRealRe_lt idx⟩, x ⟨nBS * nUE + idx.val, csiRealIm_lt idx⟩⟩
  left_inv H := by
    apply (vecColMajorEquiv nBS nUE ℂ).injective
    rw [LinearEquiv.apply_symm_apply]
    ext idx
    have hlt : idx.val < nBS * nUE := idx.isLt
    have hnlt : ¬ nBS * nUE + idx.val < nBS * nUE := by omega
    simp [hlt, hnlt]
  right_inv x := by
    ext i
    dsimp only
    by_cases h : i.val < nBS * nUE
    · simp [h, LinearEquiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, LinearEquiv.apply_symm_apply]
      have hi :
          (⟨nBS * nUE + (i.val - nBS * nUE),
            csiRealIm_lt ⟨i.val - nBS * nUE, csiRealSub_lt i h⟩⟩ :
            Fin (csiRealDim nBS nUE)) = i := by
        ext
        dsimp only
        omega
      exact congr_arg x hi

@[simp, grind =]
theorem csiToRealEquiv_apply_re (nBS nUE : ℕ) (H : Matrix (Fin nBS) (Fin nUE) ℂ)
    (idx : Fin (nBS * nUE)) (h : idx.val < csiRealDim nBS nUE := csiRealRe_lt idx) :
    csiToRealEquiv nBS nUE H ⟨idx.val, h⟩ = (vecColMajorEquiv nBS nUE ℂ H idx).re := by
  simp [csiToRealEquiv, idx.isLt]

@[simp, grind =]
theorem csiToRealEquiv_apply_im (nBS nUE : ℕ) (H : Matrix (Fin nBS) (Fin nUE) ℂ)
    (idx : Fin (nBS * nUE)) (h : nBS * nUE + idx.val < csiRealDim nBS nUE := csiRealIm_lt idx) :
    csiToRealEquiv nBS nUE H ⟨nBS * nUE + idx.val, h⟩ =
      (vecColMajorEquiv nBS nUE ℂ H idx).im := by
  have hnlt : ¬ nBS * nUE + idx.val < nBS * nUE := by omega
  simp only [csiToRealEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hnlt,
     ↓reduceDIte]
  have hidx :
      (⟨nBS * nUE + idx.val - nBS * nUE,
        csiRealSub_lt ⟨nBS * nUE + idx.val, h⟩ hnlt⟩ : Fin (nBS * nUE)) = idx := by
    ext
    dsimp only
    omega
  rw [hidx]

@[simp, grind =]
theorem csiToRealEquiv_symm_apply (nBS nUE : ℕ) (x : Fin (csiRealDim nBS nUE) → ℝ)
    (r : Fin nBS) (c : Fin nUE) :
    (csiToRealEquiv nBS nUE).symm x r c =
      ⟨x ⟨c.val * nBS + r.val, csiRealRe_lt ⟨c.val * nBS + r.val, colMajorLinear_lt r c⟩⟩,
       x ⟨nBS * nUE + (c.val * nBS + r.val),
          csiRealIm_lt ⟨c.val * nBS + r.val, colMajorLinear_lt r c⟩⟩⟩ := by
  rfl

private def splitTwoMulEquiv (M : ℕ) : Fin M ⊕ Fin M ≃ Fin (2 * M) where
  toFun
    | Sum.inl idx => ⟨idx.val, by omega⟩
    | Sum.inr idx => ⟨M + idx.val, by omega⟩
  invFun i :=
    if h : i.val < M then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - M, by omega⟩
  left_inv
    | Sum.inl idx => by simp [idx.isLt]
    | Sum.inr idx => by
        have hnlt : ¬ M + idx.val < M := by omega
        simp [hnlt]
  right_inv i := by
    dsimp only
    split_ifs with h
    · rfl
    · ext
      dsimp only
      omega

/-- Exact Euclidean-to-Frobenius energy conservation: the squared Euclidean norm of the stacked
real CSI vector $\mathbf{h}(t) \in \mathbb{R}^{2 N_{\mathrm{BS}} N_{\mathrm{UE}}}$ equals the
squared Frobenius norm of the complex MIMO channel matrix $\mathbf{H}_{\mathrm{UL}}(t)$. -/
theorem sum_sq_csiToRealEquiv (nBS nUE : ℕ) (H : Matrix (Fin nBS) (Fin nUE) ℂ) :
    (∑ i : Fin (csiRealDim nBS nUE), (csiToRealEquiv nBS nUE H i) ^ 2) = ‖H‖ ^ 2 := by
  rw [← Equiv.sum_comp (splitTwoMulEquiv (nBS * nUE)), Fintype.sum_sum_type]
  simp only [splitTwoMulEquiv, Equiv.coe_fn_mk, csiToRealEquiv_apply_re, csiToRealEquiv_apply_im,
    ← Finset.sum_add_distrib]
  have hnormSq :
      ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = Complex.normSq z := fun z ↦ by
    rw [Complex.normSq_apply]
    ring
  simp_rw [hnormSq]
  rw [sum_comp_vecColMajorEquiv, Matrix.frobenius_norm_sq_eq_sum_normSq]

theorem sum_sq_csiToRealEquiv_sub (nBS nUE : ℕ)
    (H₁ H₂ : Matrix (Fin nBS) (Fin nUE) ℂ) :
    (∑ i : Fin (csiRealDim nBS nUE),
      (csiToRealEquiv nBS nUE H₁ i - csiToRealEquiv nBS nUE H₂ i) ^ 2) =
      ‖H₁ - H₂‖ ^ 2 := by
  simpa only [map_sub, Pi.sub_apply] using sum_sq_csiToRealEquiv nBS nUE (H₁ - H₂)

@[simp, grind =]
theorem norm_toLp_csiToRealEquiv (nBS nUE : ℕ) (H : Matrix (Fin nBS) (Fin nUE) ℂ) :
    ‖WithLp.toLp 2 (csiToRealEquiv nBS nUE H)‖ = ‖H‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_sq_csiToRealEquiv nBS nUE H

/-- Outer batch index bound $i / K < B_0$ for merged subcarrier-batch index $i \in
\mathrm{Fin}(B_0 K)$. -/
theorem batchDiv_lt {B₀ K : ℕ} (bk : Fin (B₀ * K)) : bk.val / K < B₀ := by
  have hK : 0 < K := by
    by_contra h
    have h0 : K = 0 := Nat.eq_zero_of_not_pos h
    exact Nat.not_lt_zero bk.val (by simpa [h0] using bk.isLt)
  exact (Nat.div_lt_iff_lt_mul hK).mpr bk.isLt

/-- Subcarrier remainder bound $i \bmod K < K$ for merged subcarrier-batch index $i \in
\mathrm{Fin}(B_0 K)$. -/
theorem batchMod_lt {B₀ K : ℕ} (bk : Fin (B₀ * K)) : bk.val % K < K := by
  have hK : 0 < K := by
    by_contra h
    have h0 : K = 0 := Nat.eq_zero_of_not_pos h
    exact Nat.not_lt_zero bk.val (by simpa [h0] using bk.isLt)
  exact Nat.mod_lt bk.val hK

/-- Merged subcarrier-batch index bound $b K + k < B_0 K$ for $(b, k) \in \mathrm{Fin}\,B_0 \times
\mathrm{Fin}\,K$. -/
theorem batchMulAdd_lt {B₀ K : ℕ} (b : Fin B₀) (k : Fin K) :
    b.val * K + k.val < B₀ * K := by
  calc
    b.val * K + k.val < b.val * K + K := Nat.add_lt_add_left k.isLt (b.val * K)
    _ = (b.val + 1) * K := by ring
    _ ≤ B₀ * K := Nat.mul_le_mul_right K (Nat.succ_le_of_lt b.isLt)

/-- Real-linear isomorphism rearranging per-subcarrier CSI histories of shape
$(B_0, K, L, N)$ into a merged subcarrier-batch tensor of shape $(B_0 K, L, N)$ for parallel
subcarrier processing. -/
def mergeSubcarrierBatchEquiv (B₀ K L N : ℕ) :
    (Fin B₀ → Fin K → Fin L → Fin N → ℝ) ≃ₗ[ℝ] (Fin (B₀ * K) → Fin L → Fin N → ℝ) where
  toFun X bk l i := X ⟨bk.val / K, batchDiv_lt bk⟩ ⟨bk.val % K, batchMod_lt bk⟩ l i
  map_add' X₁ X₂ := by
    ext bk l i
    rfl
  map_smul' r X := by
    ext bk l i
    rfl
  invFun Y b k l i := Y ⟨b.val * K + k.val, batchMulAdd_lt b k⟩ l i
  left_inv X := by
    ext b k l i
    dsimp only
    have hK : 0 < K := Nat.zero_le k.val |>.trans_lt k.isLt
    have hb :
        (⟨(b.val * K + k.val) / K,
          batchDiv_lt ⟨b.val * K + k.val, batchMulAdd_lt b k⟩⟩ : Fin B₀) = b := by
      ext
      dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt k.isLt, zero_add]
    have hk :
        (⟨(b.val * K + k.val) % K,
          batchMod_lt ⟨b.val * K + k.val, batchMulAdd_lt b k⟩⟩ : Fin K) = k := by
      ext
      dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    rw [hb, hk]
  right_inv Y := by
    ext bk l i
    dsimp only
    have hbk :
        (⟨(bk.val / K) * K + bk.val % K,
          batchMulAdd_lt ⟨bk.val / K, batchDiv_lt bk⟩ ⟨bk.val % K, batchMod_lt bk⟩⟩ :
          Fin (B₀ * K)) = bk := by
      ext
      dsimp only
      rw [Nat.mul_comm _ K]
      exact Nat.div_add_mod bk.val K
    rw [hbk]

@[simp, grind =]
theorem mergeSubcarrierBatchEquiv_apply_mul_add (B₀ K L N : ℕ)
    (X : Fin B₀ → Fin K → Fin L → Fin N → ℝ)
    (b : Fin B₀) (k : Fin K) (h : b.val * K + k.val < B₀ * K) (l : Fin L) (i : Fin N) :
    mergeSubcarrierBatchEquiv B₀ K L N X ⟨b.val * K + k.val, h⟩ l i = X b k l i := by
  have hsymm := (mergeSubcarrierBatchEquiv B₀ K L N).symm_apply_apply X
  exact congr_fun (congr_fun (congr_fun (congr_fun hsymm b) k) l) i

@[simp, grind =]
theorem mergeSubcarrierBatchEquiv_symm_apply (B₀ K L N : ℕ)
    (Y : Fin (B₀ * K) → Fin L → Fin N → ℝ)
    (b : Fin B₀) (k : Fin K) (l : Fin L) (i : Fin N) :
    (mergeSubcarrierBatchEquiv B₀ K L N).symm Y b k l i =
      Y ⟨b.val * K + k.val, batchMulAdd_lt b k⟩ l i := by
  rfl

private def batchSubcarrierIndexEquiv (B₀ K : ℕ) : Fin B₀ × Fin K ≃ Fin (B₀ * K) where
  toFun bk := ⟨bk.1.val * K + bk.2.val, batchMulAdd_lt bk.1 bk.2⟩
  invFun idx := (⟨idx.val / K, batchDiv_lt idx⟩, ⟨idx.val % K, batchMod_lt idx⟩)
  left_inv := fun ⟨b, k⟩ ↦ by
    have hK : 0 < K := Nat.zero_le k.val |>.trans_lt k.isLt
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt k.isLt, zero_add]
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  right_inv idx := by
    ext
    dsimp only
    rw [Nat.mul_comm _ K]
    exact Nat.div_add_mod idx.val K

/-- Merging subcarriers into the batch dimension preserves any elementwise additive aggregate
(including total sum and total squared Euclidean energy). -/
theorem sum_comp_mergeSubcarrierBatchEquiv {M : Type*} [AddCommMonoid M]
    (B₀ K L N : ℕ) (X : Fin B₀ → Fin K → Fin L → Fin N → ℝ) (f : ℝ → M) :
    (∑ bk : Fin (B₀ * K), ∑ l : Fin L, ∑ i : Fin N,
      f (mergeSubcarrierBatchEquiv B₀ K L N X bk l i)) =
      ∑ b : Fin B₀, ∑ k : Fin K, ∑ l : Fin L, ∑ i : Fin N, f (X b k l i) := by
  rw [← Equiv.sum_comp (batchSubcarrierIndexEquiv B₀ K), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [batchSubcarrierIndexEquiv, Equiv.coe_fn_mk]
  rw [mergeSubcarrierBatchEquiv_apply_mul_add]

/-- Merging subcarriers into the batch dimension preserves total squared Euclidean energy. -/
theorem sum_sq_mergeSubcarrierBatchEquiv (B₀ K L N : ℕ)
    (X : Fin B₀ → Fin K → Fin L → Fin N → ℝ) :
    (∑ bk : Fin (B₀ * K), ∑ l : Fin L, ∑ i : Fin N,
      (mergeSubcarrierBatchEquiv B₀ K L N X bk l i) ^ 2) =
      ∑ b : Fin B₀, ∑ k : Fin K, ∑ l : Fin L, ∑ i : Fin N, (X b k l i) ^ 2 :=
  sum_comp_mergeSubcarrierBatchEquiv B₀ K L N X fun r ↦ r ^ 2

/-! ### Non-Degenerate $4 \times 4$ MIMO-OFDM Benchmark Instantiation -/

/-- Half-wavelength uniform linear array (ULA) steering vector
$a_r(\theta, \phi) = e^{-i \pi r \sin \theta \cos \phi}$ for $r \in \{0, \dots, N_{\mathrm{ant}}
- 1\}$. -/
def ulaSteeringVec (nAnt : ℕ) (zoa aoa : ℝ) : Fin nAnt → ℂ :=
  fun r ↦ Complex.exp (-Complex.I * Real.pi * (r : ℝ) * Real.sin zoa * Real.cos aoa)

lemma ulaSteeringVec_def (nAnt : ℕ) (zoa aoa : ℝ) :
    ulaSteeringVec nAnt zoa aoa =
      fun r : Fin nAnt ↦
        Complex.exp (-Complex.I * Real.pi * (r : ℝ) * Real.sin zoa * Real.cos aoa) := by rfl

@[grind =]
lemma ulaSteeringVec_apply (nAnt : ℕ) (zoa aoa : ℝ) (r : Fin nAnt) :
    ulaSteeringVec nAnt zoa aoa r =
      Complex.exp (-Complex.I * Real.pi * (r : ℝ) * Real.sin zoa * Real.cos aoa) := by rfl

@[grind =]
lemma ulaSteeringVec_zero {nAnt : ℕ} (h : 0 < nAnt) (zoa aoa : ℝ) :
    ulaSteeringVec nAnt zoa aoa ⟨0, h⟩ = 1 := by
  simp [ulaSteeringVec_apply]

@[simp, grind =]
theorem norm_ulaSteeringVec_apply (nAnt : ℕ) (zoa aoa : ℝ) (r : Fin nAnt) :
    ‖ulaSteeringVec nAnt zoa aoa r‖ = 1 := by
  rw [ulaSteeringVec_apply]
  have hexp :
      -Complex.I * Real.pi * (r : ℝ) * Real.sin zoa * Real.cos aoa =
        ((-Real.pi * (r : ℝ) * Real.sin zoa * Real.cos aoa : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp, grind =]
theorem norm_toLp_ulaSteeringVec (nAnt : ℕ) (zoa aoa : ℝ) :
    ‖WithLp.toLp 2 (ulaSteeringVec nAnt zoa aoa)‖ = Real.sqrt (nAnt : ℝ) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg nAnt)]
  simp

/-- Benchmark $2.4\;\mathrm{GHz}$, $12$-subcarrier, $120\;\mathrm{kHz}$-spaced OFDM grid with
$1.44\;\mathrm{MHz}$ total bandwidth, placing subcarrier $k = 0$ at `fBase = 2.4 GHz` for
closed-form phase cancellation in the analytic non-vacuity witness (whereas Section V-A centers the
band at `2.4 GHz`, corresponding to `fBase = 2,399,340,000 Hz`). -/
@[expose]
def benchmarkOFDMGrid : OFDMGrid where
  fBase := 2400000000
  deltaF := 120000
  numSubcarriers := 12

@[simp, grind =]
lemma benchmarkOFDMGrid_fBase : benchmarkOFDMGrid.fBase = 2400000000 := by rfl

@[simp, grind =]
lemma benchmarkOFDMGrid_deltaF : benchmarkOFDMGrid.deltaF = 120000 := by rfl

@[simp, grind =]
lemma benchmarkOFDMGrid_numSubcarriers : benchmarkOFDMGrid.numSubcarriers = 12 := by rfl

theorem benchmarkOFDMGrid_deltaF_pos : 0 < benchmarkOFDMGrid.deltaF := by
  norm_num [benchmarkOFDMGrid]

theorem benchmarkOFDMGrid_totalBandwidth :
    benchmarkOFDMGrid.totalBandwidth = 1440000 := by
  norm_num [benchmarkOFDMGrid, OFDMGrid.totalBandwidth]

/-- Concrete non-degenerate $4 \times 4$ MIMO GSCM channel with half-wavelength ULA responses at
both BS and UE and $2 \times 2$ multipath cluster-ray structure. -/
def benchmarkGSCMChannel4x4 : GSCMChannel 4 4 2 2 where
  aBS := ulaSteeringVec 4
  aUE := ulaSteeringVec 4
  rays c r :=
    { alpha := if c.val = 0 ∧ r.val = 0 then 1 else (1 / 2 : ℂ)
      tau := (c.val + 1 : ℝ) * 1e-7
      doppler := (r.val + 1 : ℝ) * 50
      zoa := Real.pi / 3
      aoa := (c.val : ℝ) * (Real.pi / 4)
      zod := Real.pi / 4
      aod := (r.val : ℝ) * (Real.pi / 6) }

lemma benchmarkGSCMChannel4x4_def :
    benchmarkGSCMChannel4x4 =
      { aBS := ulaSteeringVec 4
        aUE := ulaSteeringVec 4
        rays := fun c r ↦
          { alpha := if c.val = 0 ∧ r.val = 0 then 1 else (1 / 2 : ℂ)
            tau := (c.val + 1 : ℝ) * 1e-7
            doppler := (r.val + 1 : ℝ) * 50
            zoa := Real.pi / 3
            aoa := (c.val : ℝ) * (Real.pi / 4)
            zod := Real.pi / 4
            aod := (r.val : ℝ) * (Real.pi / 6) } } := by rfl

@[simp, grind =]
lemma benchmarkGSCMChannel4x4_aBS : benchmarkGSCMChannel4x4.aBS = ulaSteeringVec 4 := by rfl

@[simp, grind =]
lemma benchmarkGSCMChannel4x4_aUE : benchmarkGSCMChannel4x4.aUE = ulaSteeringVec 4 := by rfl

@[simp, grind =]
lemma benchmarkGSCMChannel4x4_rays (c r : Fin 2) :
    benchmarkGSCMChannel4x4.rays c r =
      { alpha := if c.val = 0 ∧ r.val = 0 then 1 else (1 / 2 : ℂ)
        tau := (c.val + 1 : ℝ) * 1e-7
        doppler := (r.val + 1 : ℝ) * 50
        zoa := Real.pi / 3
        aoa := (c.val : ℝ) * (Real.pi / 4)
        zod := Real.pi / 4
        aod := (r.val : ℝ) * (Real.pi / 6) } := by rfl

@[simp, grind =]
theorem csiRealDim_four_four : csiRealDim 4 4 = 32 := by rfl

/-- Closed-form $(0, 0)$ antenna entry of `benchmarkGSCMChannel4x4.uplinkCSI` at base subcarrier
frequency $f_0 = 2.4\;\mathrm{GHz}$ as a function of time $t \in \mathbb{R}$. -/
theorem benchmarkGSCMChannel4x4_uplinkCSI_fBase_zero_zero (t : ℝ) :
    benchmarkGSCMChannel4x4.uplinkCSI t
        (benchmarkOFDMGrid.subcarrierFreq ⟨0, by decide⟩) 0 0 =
      (3 / 2 : ℂ) * Complex.exp (((2 * Real.pi * 50 * t : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((2 * Real.pi * 50 * t : ℝ) : ℂ) * Complex.I) ^ 2 := by
  have hf : benchmarkOFDMGrid.subcarrierFreq ⟨0, by decide⟩ = 2400000000 := by
    norm_num [OFDMGrid.subcarrierFreq_def]
  rw [hf, GSCMChannel.uplinkCSI_apply, Fin.sum_univ_two]
  have hz0 : ∀ zoa aoa : ℝ, ulaSteeringVec 4 zoa aoa 0 = 1 := ulaSteeringVec_zero (by decide)
  simp only [Fin.sum_univ_two, benchmarkGSCMChannel4x4_aBS, benchmarkGSCMChannel4x4_aUE,
    benchmarkGSCMChannel4x4_rays, Fin.val_zero, Fin.val_one, hz0, rayPhase_def, star_one, mul_one,
    and_self, ↓reduceIte, one_ne_zero, false_and, and_false, Nat.cast_zero, Nat.cast_one]
  have htau0 :
      Complex.exp
          (-Complex.I * (2 * (Real.pi : ℂ) * (2400000000 : ℝ) * ((0 + 1 : ℝ) * 1e-7 : ℝ))) = 1 := by
    have heq : -Complex.I * (2 * (Real.pi : ℂ) * (2400000000 : ℝ) * ((0 + 1 : ℝ) * 1e-7 : ℝ)) =
        ((-240 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I (-240)
  have htau1 :
      Complex.exp
          (-Complex.I * (2 * (Real.pi : ℂ) * (2400000000 : ℝ) * ((1 + 1 : ℝ) * 1e-7 : ℝ))) = 1 := by
    have heq : -Complex.I * (2 * (Real.pi : ℂ) * (2400000000 : ℝ) * ((1 + 1 : ℝ) * 1e-7 : ℝ)) =
        ((-480 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I (-480)
  have hdop0 :
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((0 + 1 : ℝ) * 50 : ℝ) * t)) =
        Complex.exp (((2 * Real.pi * 50 * t : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have hdop1 :
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((1 + 1 : ℝ) * 50 : ℝ) * t)) =
        Complex.exp (((2 * Real.pi * 50 * t : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [htau0, htau1, hdop0, hdop1]
  ring

/-- At $t = 0$ and base subcarrier $f_0 = 2.4\;\mathrm{GHz}$, the $(0, 0)$ entry of
`benchmarkGSCMChannel4x4.uplinkCSI` equals $5 / 2$. -/
theorem benchmarkGSCMChannel4x4_uplinkCSI_zero_fBase :
    benchmarkGSCMChannel4x4.uplinkCSI 0
      (benchmarkOFDMGrid.subcarrierFreq ⟨0, by decide⟩) 0 0 = (5 / 2 : ℂ) := by
  rw [benchmarkGSCMChannel4x4_uplinkCSI_fBase_zero_zero]; simp; norm_num

/-- At $t = 1 / 100\;\mathrm{s}$ and base subcarrier $f_0 = 2.4\;\mathrm{GHz}$, Doppler evolution
shifts the $(0, 0)$ entry of `benchmarkGSCMChannel4x4.uplinkCSI` from $5 / 2$ to $-1 / 2$. -/
theorem benchmarkGSCMChannel4x4_uplinkCSI_centisec_fBase :
    benchmarkGSCMChannel4x4.uplinkCSI (1 / 100)
      (benchmarkOFDMGrid.subcarrierFreq ⟨0, by decide⟩) 0 0 = (-1 / 2 : ℂ) := by
  rw [benchmarkGSCMChannel4x4_uplinkCSI_fBase_zero_zero]
  have hpi : (((2 * Real.pi * 50 * (1 / 100) : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_pi_mul_I]; norm_num

/-- Uniform non-degeneracy across all times $t \in \mathbb{R}$: on base subcarrier
$f_0 = 2.4\;\mathrm{GHz}$, `benchmarkGSCMChannel4x4.uplinkCSI` has Frobenius norm at least $1 / 2$
at every instant $t$. -/
theorem one_half_le_norm_benchmarkGSCMChannel4x4_uplinkCSI_fBase (t : ℝ) :
    (1 / 2 : ℝ) ≤
      ‖benchmarkGSCMChannel4x4.uplinkCSI t
        (benchmarkOFDMGrid.subcarrierFreq ⟨0, by decide⟩)‖ := by
  set z : ℂ := Complex.exp (((2 * Real.pi * 50 * t : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have htri : (3 / 2 : ℝ) ≤ ‖(3 / 2 : ℂ) + z‖ + ‖z‖ := by
    calc
      (3 / 2 : ℝ) = ‖(3 / 2 : ℂ)‖ := by norm_num
      _ = ‖((3 / 2 : ℂ) + z) + (-z)‖ := by ring_nf
      _ ≤ ‖(3 / 2 : ℂ) + z‖ + ‖-z‖ := norm_add_le _ _
      _ = ‖(3 / 2 : ℂ) + z‖ + ‖z‖ := by rw [norm_neg]
  have hsum : (1 / 2 : ℝ) ≤ ‖(3 / 2 : ℂ) + z‖ := by linarith
  have hentry :
      ‖benchmarkGSCMChannel4x4.uplinkCSI t
          (benchmarkOFDMGrid.subcarrierFreq ⟨0, by decide⟩) 0 0‖ = ‖(3 / 2 : ℂ) + z‖ := by
    rw [benchmarkGSCMChannel4x4_uplinkCSI_fBase_zero_zero]
    have hfac : (3 / 2 : ℂ) * z + z ^ 2 = z * ((3 / 2 : ℂ) + z) := by ring
    rw [hfac, norm_mul, hz, one_mul]
  calc
    (1 / 2 : ℝ) ≤ ‖(3 / 2 : ℂ) + z‖ := hsum
    _ = ‖benchmarkGSCMChannel4x4.uplinkCSI t
          (benchmarkOFDMGrid.subcarrierFreq ⟨0, by decide⟩) 0 0‖ := hentry.symm
    _ ≤ ‖benchmarkGSCMChannel4x4.uplinkCSI t
          (benchmarkOFDMGrid.subcarrierFreq ⟨0, by decide⟩)‖ :=
      Matrix.norm_apply_le_frobenius_norm _ 0 0

/-- Concrete non-vacuity witness: the $4 \times 4$ GSCM benchmark channel has strictly positive
Frobenius norm and strictly positive 32-dimensional real Euclidean energy at $(t, f) = (0, 0)$. -/
theorem benchmarkGSCMChannel4x4_energy_pos :
    0 < ∑ i : Fin 32,
      (csiToRealEquiv 4 4 (benchmarkGSCMChannel4x4.uplinkCSI 0 0) i) ^ 2 := by
  change 0 < ∑ i : Fin (csiRealDim 4 4),
    (csiToRealEquiv 4 4 (benchmarkGSCMChannel4x4.uplinkCSI 0 0) i) ^ 2
  rw [sum_sq_csiToRealEquiv]
  have hentry : benchmarkGSCMChannel4x4.uplinkCSI 0 0 0 0 = (5 / 2 : ℂ) := by
    simp [GSCMChannel.uplinkCSI_apply, benchmarkGSCMChannel4x4, ulaSteeringVec,
      Fin.sum_univ_two]
    norm_num
  have hnorm_entry : (5 / 2 : ℝ) ≤ ‖benchmarkGSCMChannel4x4.uplinkCSI 0 0‖ := by
    calc
      (5 / 2 : ℝ) = ‖(5 / 2 : ℂ)‖ := by norm_num
      _ = ‖benchmarkGSCMChannel4x4.uplinkCSI 0 0 0 0‖ := by rw [← hentry]
      _ ≤ ‖benchmarkGSCMChannel4x4.uplinkCSI 0 0‖ :=
        Matrix.norm_apply_le_frobenius_norm _ 0 0
  have hpos : 0 < ‖benchmarkGSCMChannel4x4.uplinkCSI 0 0‖ := by linarith
  exact sq_pos_of_pos hpos

end Papers.arxiv_2509_08139
