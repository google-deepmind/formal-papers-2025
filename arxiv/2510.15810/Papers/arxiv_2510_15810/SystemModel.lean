module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Resilient Full-Duplex ISAC in the Face of Imperfect SI Cancellation: Globally Optimal
   Timeslot Allocation and Beam Selection", arXiv:2510.15810 (v2),
   https://arxiv.org/abs/2510.15810v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# System Model and Semi-Infinite MINLP Formulation for Full-Duplex ISAC

Formalizes Section II (`sec:system-model-problem-formulation`) of
`arXiv:2510.15810v2` (Abanto-Leon and Maghsudi, 2025), modeling joint timeslot allocation
and transmit/receive beam selection for a full-duplex integrated sensing and communication
(ISAC) base station subject to bounded residual self-interference uncertainty.

## Main declarations

- `Papers.arxiv_2510_15810.SystemParams`: Physical and codebook parameters for the
  full-duplex ISAC base station, user channel, target radar channel, and residual SI model.
- `Papers.arxiv_2510_15810.SystemParams.IsWellPosed`: Standing physical non-degeneracy
  conditions (positive noise variances, nonzero target reflection coefficient, unit-norm
  codewords, nonnegative uncertainty bounds, and feasible sensing slot count).
- `Papers.arxiv_2510_15810.OriginalVars`: Decision variables $\boldsymbol{\Omega}$
  comprising binary slot indicators $(\kappa_s, \zeta_s, \gamma_s)$, binary codeword
  selectors $(\chi_{b,s}, \rho_{c,s})$, and beamformers $(\mathbf{t}_s, \mathbf{r}_s)$.
- `Papers.arxiv_2510_15810.IsOrigFeasible`: Feasible domain $\mathcal{X}$ defined by
  constraints $\mathrm{C}_1$--$\mathrm{C}_{13}$.
- `Papers.arxiv_2510_15810.throughputObj`: Communication throughput objective
  $f(\boldsymbol{\Omega}) = \sum_{s \in \mathcal{S}} W T \log_2(1 + \mathsf{SNR}_{\mathrm{com}}^s)$.
- `Papers.arxiv_2510_15810.benchmarkParams` and `Papers.arxiv_2510_15810.benchmark_feasible`:
  Non-degenerate parameter instantiation and feasibility witness confirming non-vacuity.

## Source correspondence

- `sections/system-model.tex` (`sec:system-model-problem-formulation`):
  - Preliminaries & Example (`sec:system-model-problem-formulation`): `SystemParams`
  - Timeslot allocation (`C1`--`C4`): `c1_binaryCom`, `c2_binarySen`, `c3_activeOr`,
    `c4_slotHorizon`
  - Beam selection (`sec:beam-selection`, `C5`--`C10`): `c5_binaryTx`, `c6_oneHotTx`,
    `c7_txBeam`, `c8_binaryRx`, `c9_oneHotRx`, `c10_rxBeam`
  - Communication metric: `commSnr`
  - Sensing metric (`eqn:signal-received-bs`, `eqn:signal-received-bs-rsi`, `C11`--`C13`):
    `steeringVec`, `sensingSteeringMatrix`, `sensingChannel`, `directSiChannel`,
    `residualSiSet`, `residualSiChannel`, `sensingSinr`, `c12_sensingSinr`, `c13_minSenSlots`
  - Objective function & Problem $\mathcal{P}(\boldsymbol{\Omega})$: `throughputObj`,
    `IsOrigFeasible`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15810

open scoped BigOperators

/-- Binary membership predicate $x \in \{0, 1\} \subset \mathbb{R}$. -/
@[expose] def IsBinary (x : ℝ) : Prop :=
  x = 0 ∨ x = 1

lemma isBinary_def (x : ℝ) : IsBinary x = (x = 0 ∨ x = 1) := rfl

@[simp]
lemma isBinary_iff {x : ℝ} : IsBinary x ↔ x = 0 ∨ x = 1 := Iff.rfl

lemma IsBinary.nonneg {x : ℝ} (hx : IsBinary x) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

lemma IsBinary.le_one {x : ℝ} (hx : IsBinary x) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

lemma IsBinary.mul_self {x : ℝ} (hx : IsBinary x) : x * x = x := by
  rcases hx with rfl | rfl <;> norm_num

/-- Binary logical OR on $\{0, 1\} \subset \mathbb{R}$, given by $\max(a, b)$. -/
@[expose] def binaryOr (a b : ℝ) : ℝ :=
  max a b

lemma binaryOr_def (a b : ℝ) : binaryOr a b = max a b := rfl

@[simp]
lemma binaryOr_apply (a b : ℝ) : binaryOr a b = max a b := rfl

lemma IsBinary.binaryOr {a b : ℝ} (ha : IsBinary a) (hb : IsBinary b) :
    IsBinary (binaryOr a b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

lemma binaryOr_eq_one_iff {a b : ℝ} (ha : IsBinary a) (hb : IsBinary b) :
    binaryOr a b = 1 ↔ a = 1 ∨ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- Uniform linear array steering vector
$\mathbf{a}_l(\theta) = \frac{1}{\sqrt{N}} \mathrm{e}^{\mathrm{j}\boldsymbol{\phi}_l \cos(\theta)}$
with $\boldsymbol{\phi}_l = \frac{2\pi d}{\lambda} [(-N+1)/2, \dots, (N-1)/2]^{\mathrm{T}}$. -/
@[expose] noncomputable def steeringVec (N : ℕ) (wavelength spacing angle : ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun k : Fin N ↦
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
      Complex.exp
        (Complex.I *
          ((2 * Real.pi * spacing / wavelength *
              (((-(N : ℝ) + 1) / 2 + (k : ℝ)) * Real.cos angle) : ℝ) : ℂ))

lemma steeringVec_def (N : ℕ) (wavelength spacing angle : ℝ) :
    steeringVec N wavelength spacing angle =
      WithLp.toLp 2 fun k : Fin N ↦
        ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          Complex.exp
            (Complex.I *
              ((2 * Real.pi * spacing / wavelength *
                  (((-(N : ℝ) + 1) / 2 + (k : ℝ)) * Real.cos angle) : ℝ) : ℂ)) :=
  rfl

@[simp]
lemma steeringVec_apply (N : ℕ) (wavelength spacing angle : ℝ) (k : Fin N) :
    steeringVec N wavelength spacing angle k =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        Complex.exp
          (Complex.I *
            ((2 * Real.pi * spacing / wavelength *
                (((-(N : ℝ) + 1) / 2 + (k : ℝ)) * Real.cos angle) : ℝ) : ℂ)) :=
  rfl

/-- Near-field spherical-wave direct self-interference channel matrix $\mathbf{Q}$ with entries
$[\mathbf{Q}]_{\bar{m},\bar{n}} = \frac{\lambda}{4\pi \bar{d}_{\bar{m},\bar{n}}}
\frac{1}{\sqrt{N_{\mathrm{rx}} N_{\mathrm{tx}}}}
\mathrm{e}^{-\mathrm{j}\frac{2\pi}{\lambda}\bar{d}_{\bar{m},\bar{n}}}$. -/
@[expose] noncomputable def directSiChannel (Nrx Ntx : ℕ) (wavelength : ℝ)
    (dist : Fin Nrx → Fin Ntx → ℝ) : Matrix (Fin Nrx) (Fin Ntx) ℂ :=
  Matrix.of fun m n ↦
    (((wavelength / (4 * Real.pi * dist m n)) *
        (1 / Real.sqrt ((Nrx * Ntx : ℕ) : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((2 * Real.pi / wavelength * dist m n : ℝ) : ℂ))

lemma directSiChannel_def (Nrx Ntx : ℕ) (wavelength : ℝ) (dist : Fin Nrx → Fin Ntx → ℝ) :
    directSiChannel Nrx Ntx wavelength dist =
      Matrix.of fun m n ↦
        (((wavelength / (4 * Real.pi * dist m n)) *
            (1 / Real.sqrt ((Nrx * Ntx : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi / wavelength * dist m n : ℝ) : ℂ)) :=
  rfl

@[simp]
lemma directSiChannel_apply (Nrx Ntx : ℕ) (wavelength : ℝ)
    (dist : Fin Nrx → Fin Ntx → ℝ) (m : Fin Nrx) (n : Fin Ntx) :
    directSiChannel Nrx Ntx wavelength dist m n =
      (((wavelength / (4 * Real.pi * dist m n)) *
          (1 / Real.sqrt ((Nrx * Ntx : ℕ) : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi / wavelength * dist m n : ℝ) : ℂ)) :=
  rfl

/-- System parameters for the full-duplex ISAC resource allocation problem $\mathcal{P}$. -/
@[ext]
structure SystemParams where
  /-- Number of discrete timeslots $S$. -/
  S : ℕ
  /-- Number of transmit antennas $N_{\mathrm{tx}}$. -/
  Ntx : ℕ
  /-- Number of receive antennas $N_{\mathrm{rx}}$. -/
  Nrx : ℕ
  /-- Number of transmit angular directions $D_{\mathrm{tx}}$. -/
  Dtx : ℕ
  /-- Number of transmit beamwidths per direction $B_{\mathrm{tx}}$. -/
  Btx : ℕ
  /-- Number of receive angular directions $D_{\mathrm{rx}}$. -/
  Drx : ℕ
  /-- Number of receive beamwidths per direction $B_{\mathrm{rx}}$. -/
  Brx : ℕ
  /-- Transmit beamforming codebook $\{\mathbf{b}_b\}_{b \in \mathcal{L}_{\mathrm{tx}}}$. -/
  txCodebook : Fin (Dtx * Btx) → EuclideanSpace ℂ (Fin Ntx)
  /-- Receive beamforming codebook $\{\mathbf{c}_c\}_{c \in \mathcal{L}_{\mathrm{rx}}}$. -/
  rxCodebook : Fin (Drx * Brx) → EuclideanSpace ℂ (Fin Nrx)
  /-- Base station to user communication channel $\mathbf{h} \in \mathbb{C}^{N_{\mathrm{tx}}}$. -/
  commChannel : EuclideanSpace ℂ (Fin Ntx)
  /-- Communication AWGN noise power $\sigma_{\mathrm{com}}^2$. -/
  noiseCom : ℝ
  /-- Target angle of departure / arrival $\theta$. -/
  targetAngle : ℝ
  /-- Target reflection coefficient $\psi \in \mathbb{C}$. -/
  reflectionCoeff : ℂ
  /-- Carrier wavelength $\lambda$. -/
  wavelength : ℝ
  /-- Transmit antenna element spacing $d_{\mathrm{tx}}$. -/
  txSpacing : ℝ
  /-- Receive antenna element spacing $d_{\mathrm{rx}}$. -/
  rxSpacing : ℝ
  /-- Direct self-interference channel matrix
  $\mathbf{Q} \in \mathbb{C}^{N_{\mathrm{rx}} \times N_{\mathrm{tx}}}$. -/
  siChannel : Matrix (Fin Nrx) (Fin Ntx) ℂ
  /-- Estimated residual self-interference factor $\bar{\upsilon}_{\mathrm{si}}$. -/
  estSiFactor : ℝ
  /-- Residual self-interference uncertainty radius $\epsilon$. -/
  siErrorBound : ℝ
  /-- Sensing AWGN noise power $\sigma_{\mathrm{sen}}^2$. -/
  noiseSen : ℝ
  /-- Sensing SINR threshold $\Lambda_{\mathrm{sinr}}$. -/
  sinrThreshold : ℝ
  /-- Minimum required number of sensing timeslots $M_{\mathrm{sen}}$. -/
  minSenSlots : ℕ
  /-- System bandwidth $W$. -/
  bandwidth : ℝ
  /-- Timeslot duration $T$. -/
  slotDuration : ℝ

namespace SystemParams

/-- Total number of transmit codewords $L_{\mathrm{tx}} = D_{\mathrm{tx}} B_{\mathrm{tx}}$. -/
abbrev Ltx (P : SystemParams) : ℕ := P.Dtx * P.Btx

/-- Total number of receive codewords $L_{\mathrm{rx}} = D_{\mathrm{rx}} B_{\mathrm{rx}}$. -/
abbrev Lrx (P : SystemParams) : ℕ := P.Drx * P.Brx

/-- Standing physical well-posedness assumptions on the system parameters. -/
structure IsWellPosed (P : SystemParams) : Prop where
  /-- Communication noise variance is strictly positive ($\sigma_{\mathrm{com}}^2 > 0$). -/
  noiseCom_pos : 0 < P.noiseCom
  /-- Sensing noise variance is strictly positive ($\sigma_{\mathrm{sen}}^2 > 0$). -/
  noiseSen_pos : 0 < P.noiseSen
  /-- Target reflection coefficient is nonzero ($\psi \neq 0$). -/
  reflectionCoeff_ne_zero : P.reflectionCoeff ≠ 0
  /-- Estimated residual SI factor is nonnegative ($\bar{\upsilon}_{\mathrm{si}} \geq 0$). -/
  estSiFactor_nonneg : 0 ≤ P.estSiFactor
  /-- Residual SI uncertainty bound is nonnegative ($\epsilon \geq 0$). -/
  siErrorBound_nonneg : 0 ≤ P.siErrorBound
  /-- Sensing SINR threshold is nonnegative ($\Lambda_{\mathrm{sinr}} \geq 0$). -/
  sinrThreshold_nonneg : 0 ≤ P.sinrThreshold
  /-- Bandwidth is strictly positive ($W > 0$). -/
  bandwidth_pos : 0 < P.bandwidth
  /-- Timeslot duration is strictly positive ($T > 0$). -/
  slotDuration_pos : 0 < P.slotDuration
  /-- Every transmit codeword has unit $\ell_2$-norm ($\|\mathbf{b}_b\|_2 = 1$). -/
  txCodebook_norm : ∀ b : Fin P.Ltx, ‖P.txCodebook b‖ = 1
  /-- Every receive codeword has unit $\ell_2$-norm ($\|\mathbf{c}_c\|_2 = 1$). -/
  rxCodebook_norm : ∀ c : Fin P.Lrx, ‖P.rxCodebook c‖ = 1
  /-- Minimum sensing timeslots do not exceed the horizon ($M_{\mathrm{sen}} \leq S$). -/
  minSenSlots_le : P.minSenSlots ≤ P.S
  /-- At least one transmit codeword is available ($L_{\mathrm{tx}} > 0$). -/
  ltx_pos : 0 < P.Ltx
  /-- At least one receive codeword is available ($L_{\mathrm{rx}} > 0$). -/
  lrx_pos : 0 < P.Lrx

/-- Transmit steering vector $\mathbf{a}_{\mathrm{tx}}(\theta)$. -/
@[expose] noncomputable def txSteering (P : SystemParams) : EuclideanSpace ℂ (Fin P.Ntx) :=
  steeringVec P.Ntx P.wavelength P.txSpacing P.targetAngle

lemma txSteering_def (P : SystemParams) :
    P.txSteering = steeringVec P.Ntx P.wavelength P.txSpacing P.targetAngle := rfl

/-- Receive steering vector $\mathbf{a}_{\mathrm{rx}}(\theta)$. -/
@[expose] noncomputable def rxSteering (P : SystemParams) : EuclideanSpace ℂ (Fin P.Nrx) :=
  steeringVec P.Nrx P.wavelength P.rxSpacing P.targetAngle

lemma rxSteering_def (P : SystemParams) :
    P.rxSteering = steeringVec P.Nrx P.wavelength P.rxSpacing P.targetAngle := rfl

/-- Outer-product sensing steering matrix
$\mathbf{A}(\theta) =
\mathbf{a}_{\mathrm{rx}}(\theta)\mathbf{a}_{\mathrm{tx}}^{\mathrm{H}}(\theta)$. -/
@[expose] noncomputable def sensingSteeringMatrix (P : SystemParams) :
    Matrix (Fin P.Nrx) (Fin P.Ntx) ℂ :=
  Matrix.vecMulVec P.rxSteering.ofLp (star P.txSteering.ofLp)

lemma sensingSteeringMatrix_def (P : SystemParams) :
    P.sensingSteeringMatrix = Matrix.vecMulVec P.rxSteering.ofLp (star P.txSteering.ofLp) :=
  rfl

@[simp]
lemma sensingSteeringMatrix_apply (P : SystemParams) (m : Fin P.Nrx) (n : Fin P.Ntx) :
    P.sensingSteeringMatrix m n = P.rxSteering m * star (P.txSteering n) :=
  rfl

/-- Monostatic radar sensing channel $\mathbf{G} = \psi \cdot \mathbf{A}(\theta)$. -/
@[expose] noncomputable def sensingChannel (P : SystemParams) :
    Matrix (Fin P.Nrx) (Fin P.Ntx) ℂ :=
  P.reflectionCoeff • P.sensingSteeringMatrix

lemma sensingChannel_def (P : SystemParams) :
    P.sensingChannel = P.reflectionCoeff • P.sensingSteeringMatrix := rfl

@[simp]
lemma sensingChannel_apply (P : SystemParams) (m : Fin P.Nrx) (n : Fin P.Ntx) :
    P.sensingChannel m n = P.reflectionCoeff * P.sensingSteeringMatrix m n :=
  rfl

/-- Residual self-interference uncertainty interval ($\mathrm{C}_{11}$):
$\Upsilon \triangleq \{\upsilon_{\mathrm{si}} \in \mathbb{R} \mid
\upsilon_{\mathrm{si}} = \bar{\upsilon}_{\mathrm{si}} + \Delta\upsilon_{\mathrm{si}},\,
|\Delta\upsilon_{\mathrm{si}}|^2 \leq \epsilon^2\}$. -/
@[expose] def residualSiSet (P : SystemParams) : Set ℝ :=
  {υ : ℝ | ∃ Δυ : ℝ, υ = P.estSiFactor + Δυ ∧ Δυ ^ 2 ≤ P.siErrorBound ^ 2}

lemma residualSiSet_def (P : SystemParams) :
    P.residualSiSet =
      {υ : ℝ | ∃ Δυ : ℝ, υ = P.estSiFactor + Δυ ∧ Δυ ^ 2 ≤ P.siErrorBound ^ 2} :=
  rfl

@[simp]
lemma mem_residualSiSet_iff (P : SystemParams) (υ : ℝ) :
    υ ∈ P.residualSiSet ↔ ∃ Δυ : ℝ, υ = P.estSiFactor + Δυ ∧ Δυ ^ 2 ≤ P.siErrorBound ^ 2 :=
  Iff.rfl

/-- Residual self-interference channel $\mathbf{R} = \upsilon_{\mathrm{si}} \mathbf{Q}$. -/
@[expose] noncomputable def residualSiChannel (P : SystemParams) (υ : ℝ) :
    Matrix (Fin P.Nrx) (Fin P.Ntx) ℂ :=
  (υ : ℂ) • P.siChannel

lemma residualSiChannel_def (P : SystemParams) (υ : ℝ) :
    P.residualSiChannel υ = (υ : ℂ) • P.siChannel := rfl

@[simp]
lemma residualSiChannel_apply (P : SystemParams) (υ : ℝ) (m : Fin P.Nrx) (n : Fin P.Ntx) :
    P.residualSiChannel υ m n = (υ : ℂ) * P.siChannel m n :=
  rfl

end SystemParams

/-- Decision variables $\boldsymbol{\Omega}$ of the original semi-infinite MINLP $\mathcal{P}$. -/
@[ext]
structure OriginalVars (P : SystemParams) where
  /-- Communication slot activation indicators $\kappa_s$. -/
  κ : Fin P.S → ℝ
  /-- Sensing slot activation indicators $\zeta_s$. -/
  ζ : Fin P.S → ℝ
  /-- Overall slot activity indicators $\gamma_s$. -/
  γ : Fin P.S → ℝ
  /-- Transmit codeword selection indicators $\chi_{b,s}$. -/
  χ : Fin P.Ltx → Fin P.S → ℝ
  /-- Receive codeword selection indicators $\rho_{c,s}$. -/
  ρ : Fin P.Lrx → Fin P.S → ℝ
  /-- Effective transmit beamformer $\mathbf{t}_s$ in timeslot $s$. -/
  t : Fin P.S → EuclideanSpace ℂ (Fin P.Ntx)
  /-- Effective receive beamformer $\mathbf{r}_s$ in timeslot $s$. -/
  r : Fin P.S → EuclideanSpace ℂ (Fin P.Nrx)

/-- Constraint $\mathrm{C}_1$: $\kappa_s \in \{0, 1\}$ for all $s \in \mathcal{S}$. -/
@[expose] def c1_binaryCom (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ s : Fin P.S, IsBinary (Ω.κ s)

/-- Constraint $\mathrm{C}_2$: $\zeta_s \in \{0, 1\}$ for all $s \in \mathcal{S}$. -/
@[expose] def c2_binarySen (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ s : Fin P.S, IsBinary (Ω.ζ s)

/-- Constraint $\mathrm{C}_3$: $\gamma_s = \kappa_s \lor \zeta_s$ for all $s \in \mathcal{S}$. -/
@[expose] def c3_activeOr (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ s : Fin P.S, Ω.γ s = binaryOr (Ω.κ s) (Ω.ζ s)

/-- Constraint $\mathrm{C}_4$: $\sum_{s \in \mathcal{S}} \gamma_s \leq S$. -/
@[expose] def c4_slotHorizon (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∑ s : Fin P.S, Ω.γ s ≤ (P.S : ℝ)

lemma c4_slotHorizon_iff (P : SystemParams) (Ω : OriginalVars P) :
    c4_slotHorizon P Ω ↔ ∑ s : Fin P.S, Ω.γ s ≤ (P.S : ℝ) := Iff.rfl

/-- Constraint $\mathrm{C}_5$: $\chi_{b,s} \in \{0, 1\}$ for all $b \in \mathcal{L}_{\mathrm{tx}}$,
$s \in \mathcal{S}$. -/
@[expose] def c5_binaryTx (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ (b : Fin P.Ltx) (s : Fin P.S), IsBinary (Ω.χ b s)

/-- Constraint $\mathrm{C}_6$: $\sum_{b \in \mathcal{L}_{\mathrm{tx}}} \chi_{b,s} = \gamma_s$
for all $s \in \mathcal{S}$. -/
@[expose] def c6_oneHotTx (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ s : Fin P.S, ∑ b : Fin P.Ltx, Ω.χ b s = Ω.γ s

/-- Constraint $\mathrm{C}_7$:
$\mathbf{t}_s = \sum_{b \in \mathcal{L}_{\mathrm{tx}}} \mathbf{b}_b \chi_{b,s}$
for all $s \in \mathcal{S}$. -/
@[expose] def c7_txBeam (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ s : Fin P.S, Ω.t s = ∑ b : Fin P.Ltx, (Ω.χ b s : ℂ) • P.txCodebook b

/-- Constraint $\mathrm{C}_8$: $\rho_{c,s} \in \{0, 1\}$ for all $c \in \mathcal{L}_{\mathrm{rx}}$,
$s \in \mathcal{S}$. -/
@[expose] def c8_binaryRx (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ (c : Fin P.Lrx) (s : Fin P.S), IsBinary (Ω.ρ c s)

/-- Constraint $\mathrm{C}_9$: $\sum_{c \in \mathcal{L}_{\mathrm{rx}}} \rho_{c,s} = \zeta_s$
for all $s \in \mathcal{S}$. -/
@[expose] def c9_oneHotRx (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ s : Fin P.S, ∑ c : Fin P.Lrx, Ω.ρ c s = Ω.ζ s

/-- Constraint $\mathrm{C}_{10}$:
$\mathbf{r}_s = \sum_{c \in \mathcal{L}_{\mathrm{rx}}} \mathbf{c}_c \rho_{c,s}$
for all $s \in \mathcal{S}$. -/
@[expose] def c10_rxBeam (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ s : Fin P.S, Ω.r s = ∑ c : Fin P.Lrx, (Ω.ρ c s : ℂ) • P.rxCodebook c

/-- Communication SNR in timeslot $s$:
$\mathsf{SNR}_{\mathrm{com}}^s =
|\mathbf{h}^{\mathrm{H}} \mathbf{t}_s \kappa_s|^2 / \sigma_{\mathrm{com}}^2$. -/
@[expose] noncomputable def commSnr (P : SystemParams) (Ω : OriginalVars P) (s : Fin P.S) : ℝ :=
  ‖inner ℂ P.commChannel (Ω.t s) * (Ω.κ s : ℂ)‖ ^ 2 / P.noiseCom

lemma commSnr_def (P : SystemParams) (Ω : OriginalVars P) (s : Fin P.S) :
    commSnr P Ω s = ‖inner ℂ P.commChannel (Ω.t s) * (Ω.κ s : ℂ)‖ ^ 2 / P.noiseCom :=
  rfl

/-- Target sensing SINR in timeslot $s$ at residual SI factor $\upsilon_{\mathrm{si}}$:
$\mathsf{SINR}_{\mathrm{sen}}^s = |\mathbf{r}_s^{\mathrm{H}} \mathbf{G} \mathbf{t}_s \zeta_s|^2 /
(|\mathbf{r}_s^{\mathrm{H}} \mathbf{R} \mathbf{t}_s \zeta_s|^2 +
\sigma_{\mathrm{sen}}^2 \|\mathbf{r}_s\|_2^2)$. -/
@[expose] noncomputable def sensingSinr (P : SystemParams) (Ω : OriginalVars P)
    (υ : ℝ) (s : Fin P.S) : ℝ :=
  ‖inner ℂ (Ω.r s) (P.sensingChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2) *
      (Ω.ζ s : ℂ)‖ ^ 2 /
    (‖inner ℂ (Ω.r s) ((P.residualSiChannel υ).mulVec (Ω.t s).ofLp |> WithLp.toLp 2) *
        (Ω.ζ s : ℂ)‖ ^ 2 +
      P.noiseSen * ‖Ω.r s‖ ^ 2)

lemma sensingSinr_def (P : SystemParams) (Ω : OriginalVars P) (υ : ℝ) (s : Fin P.S) :
    sensingSinr P Ω υ s =
      ‖inner ℂ (Ω.r s) (P.sensingChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2) *
          (Ω.ζ s : ℂ)‖ ^ 2 /
        (‖inner ℂ (Ω.r s) ((P.residualSiChannel υ).mulVec (Ω.t s).ofLp |> WithLp.toLp 2) *
            (Ω.ζ s : ℂ)‖ ^ 2 +
          P.noiseSen * ‖Ω.r s‖ ^ 2) :=
  rfl

/-- Semi-infinite sensing SINR constraint ($\mathrm{C}_{11}$--$\mathrm{C}_{12}$):
$\forall \upsilon_{\mathrm{si}} \in \Upsilon,\, \forall s \in \mathcal{S},\,
\mathsf{SINR}_{\mathrm{sen}}^s(\upsilon_{\mathrm{si}}) \geq \Lambda_{\mathrm{sinr}} \zeta_s$. -/
@[expose] def c12_sensingSinr (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∀ υ ∈ P.residualSiSet, ∀ s : Fin P.S, sensingSinr P Ω υ s ≥ P.sinrThreshold * Ω.ζ s

/-- Minimum sensing timeslots constraint $\mathrm{C}_{13}$:
$\sum_{s \in \mathcal{S}} \zeta_s \geq M_{\mathrm{sen}}$. -/
@[expose] def c13_minSenSlots (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  ∑ s : Fin P.S, Ω.ζ s ≥ (P.minSenSlots : ℝ)

/-- Throughput objective function
$f(\boldsymbol{\Omega}) =
\sum_{s \in \mathcal{S}} W T \log_2(1 + \mathsf{SNR}_{\mathrm{com}}^s)$. -/
@[expose] noncomputable def throughputObj (P : SystemParams) (Ω : OriginalVars P) : ℝ :=
  ∑ s : Fin P.S, P.bandwidth * P.slotDuration * Real.logb 2 (1 + commSnr P Ω s)

lemma throughputObj_def (P : SystemParams) (Ω : OriginalVars P) :
    throughputObj P Ω =
      ∑ s : Fin P.S, P.bandwidth * P.slotDuration * Real.logb 2 (1 + commSnr P Ω s) :=
  rfl

/-- Feasible set $\mathcal{X}$ of the original problem $\mathcal{P}(\boldsymbol{\Omega})$
defined by constraints $\mathrm{C}_1$--$\mathrm{C}_{13}$. -/
@[expose] def IsOrigFeasible (P : SystemParams) (Ω : OriginalVars P) : Prop :=
  c1_binaryCom P Ω ∧
  c2_binarySen P Ω ∧
  c3_activeOr P Ω ∧
  c4_slotHorizon P Ω ∧
  c5_binaryTx P Ω ∧
  c6_oneHotTx P Ω ∧
  c7_txBeam P Ω ∧
  c8_binaryRx P Ω ∧
  c9_oneHotRx P Ω ∧
  c10_rxBeam P Ω ∧
  c12_sensingSinr P Ω ∧
  c13_minSenSlots P Ω

lemma isOrigFeasible_iff (P : SystemParams) (Ω : OriginalVars P) :
    IsOrigFeasible P Ω ↔
      c1_binaryCom P Ω ∧ c2_binarySen P Ω ∧ c3_activeOr P Ω ∧ c4_slotHorizon P Ω ∧
      c5_binaryTx P Ω ∧ c6_oneHotTx P Ω ∧ c7_txBeam P Ω ∧ c8_binaryRx P Ω ∧
      c9_oneHotRx P Ω ∧ c10_rxBeam P Ω ∧ c12_sensingSinr P Ω ∧ c13_minSenSlots P Ω :=
  Iff.rfl

/-- Concrete non-degenerate parameter configuration ($S = 4$, $N_{\mathrm{tx}} = 2$,
$N_{\mathrm{rx}} = 2$, $L_{\mathrm{tx}} = 2$, $L_{\mathrm{rx}} = 2$, $M_{\mathrm{sen}} = 2$,
zero residual SI $\mathbf{Q} = \mathbf{0}$) verifying non-vacuity of $\mathcal{P}$. -/
noncomputable def benchmarkParams : SystemParams where
  S := 4
  Ntx := 2
  Nrx := 2
  Dtx := 2
  Btx := 1
  Drx := 2
  Brx := 1
  txCodebook := fun b ↦ EuclideanSpace.single ⟨b.val, by omega⟩ 1
  rxCodebook := fun c ↦ EuclideanSpace.single ⟨c.val, by omega⟩ 1
  commChannel := WithLp.toLp 2 ![1, 1]
  noiseCom := 1
  targetAngle := Real.pi / 2
  reflectionCoeff := 1
  wavelength := 1
  txSpacing := 1 / 2
  rxSpacing := 1 / 2
  siChannel := 0
  estSiFactor := 0
  siErrorBound := 0
  noiseSen := 1
  sinrThreshold := 1 / 4
  minSenSlots := 2
  bandwidth := 200
  slotDuration := 1

private lemma norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℂ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ x : Fin n, ‖(EuclideanSpace.single i (1 : ℂ)) x‖ ^ 2 =
        if x = i then (1 : ℝ) else 0 := by
      intro x
      simp only [PiLp.single_apply]
      split_ifs <;> norm_num
    simp_rw [hpt]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℂ))]

lemma benchmarkParams_wellPosed : benchmarkParams.IsWellPosed where
  noiseCom_pos := by norm_num [benchmarkParams]
  noiseSen_pos := by norm_num [benchmarkParams]
  reflectionCoeff_ne_zero := by norm_num [benchmarkParams]
  estSiFactor_nonneg := by norm_num [benchmarkParams]
  siErrorBound_nonneg := by norm_num [benchmarkParams]
  sinrThreshold_nonneg := by norm_num [benchmarkParams]
  bandwidth_pos := by norm_num [benchmarkParams]
  slotDuration_pos := by norm_num [benchmarkParams]
  txCodebook_norm := fun b ↦ by
    dsimp [benchmarkParams]
    exact norm_euclideanSpace_single_one ⟨b.val, by omega⟩
  rxCodebook_norm := fun c ↦ by
    dsimp [benchmarkParams]
    exact norm_euclideanSpace_single_one ⟨c.val, by omega⟩
  minSenSlots_le := by norm_num [benchmarkParams]
  ltx_pos := by norm_num [benchmarkParams]
  lrx_pos := by norm_num [benchmarkParams]

/-- Explicit feasible allocation for `benchmarkParams` assigning slots `0, 1` to sensing
and slots `2, 3` to communication. -/
noncomputable def benchmarkOrigVars : OriginalVars benchmarkParams where
  κ := fun s ↦ if s.val < 2 then 0 else 1
  ζ := fun s ↦ if s.val < 2 then 1 else 0
  γ := fun _ ↦ 1
  χ := fun b _ ↦ if b.val = 0 then 1 else 0
  ρ := fun c s ↦ if c.val = 0 ∧ s.val < 2 then 1 else 0
  t := fun _ ↦ benchmarkParams.txCodebook ⟨0, by norm_num [benchmarkParams]⟩
  r := fun s ↦
    if s.val < 2 then benchmarkParams.rxCodebook ⟨0, by norm_num [benchmarkParams]⟩ else 0

lemma benchmark_feasible : IsOrigFeasible benchmarkParams benchmarkOrigVars := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    dsimp [benchmarkOrigVars]
    split_ifs <;> simp
  · intro s
    dsimp [benchmarkOrigVars]
    split_ifs <;> simp
  · intro s
    fin_cases s <;> simp [benchmarkOrigVars]
  · simp [c4_slotHorizon, benchmarkOrigVars]
  · intro b s
    dsimp [benchmarkOrigVars]
    split_ifs <;> simp
  · intro s
    dsimp [benchmarkOrigVars]
    change ∑ b : Fin (2 * 1), (if b.val = 0 then (1 : ℝ) else 0) = 1
    rw [Fin.sum_univ_two]
    norm_num
  · intro s
    ext i
    dsimp [benchmarkOrigVars, benchmarkParams]
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp i =
      (∑ b : Fin (2 * 1),
        ((if b.val = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) •
          EuclideanSpace.single (⟨b.val, by omega⟩ : Fin 2) (1 : ℂ)).ofLp i
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp
  · intro c s
    dsimp [benchmarkOrigVars]
    split_ifs <;> simp
  · intro s
    dsimp [benchmarkOrigVars]
    change (∑ c : Fin (2 * 1), if c.val = 0 ∧ s.val < 2 then (1 : ℝ) else 0) =
      if s.val < 2 then 1 else 0
    rw [Fin.sum_univ_two]
    fin_cases s <;> norm_num
  · intro s
    ext i
    dsimp [benchmarkOrigVars, benchmarkParams]
    change (if s.val < 2 then EuclideanSpace.single (0 : Fin 2) (1 : ℂ) else 0).ofLp i =
      (∑ c : Fin (2 * 1),
        ((if c.val = 0 ∧ s.val < 2 then (1 : ℝ) else 0 : ℝ) : ℂ) •
          EuclideanSpace.single (⟨c.val, by omega⟩ : Fin 2) (1 : ℂ)).ofLp i
    rw [Fin.sum_univ_two]
    fin_cases s <;> fin_cases i <;> simp
  · intro υ _ s
    have hsi0 : benchmarkParams.residualSiChannel υ = 0 := by
      ext m n
      rw [SystemParams.residualSiChannel_apply]
      dsimp [benchmarkParams]
      exact mul_zero _
    have hsteer :
        ‖inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
          (WithLp.toLp 2 (benchmarkParams.sensingChannel.mulVec
            (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp))‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.inner_single_left]
      have hmul :
          (WithLp.toLp 2 (benchmarkParams.sensingChannel.mulVec
            (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp)) (0 : Fin 2) =
            benchmarkParams.sensingChannel ⟨0, by norm_num [benchmarkParams]⟩
              ⟨0, by norm_num [benchmarkParams]⟩ := by
        dsimp [Matrix.mulVec, dotProduct]
        change (∑ i : Fin 2,
          benchmarkParams.sensingChannel ⟨0, by norm_num [benchmarkParams]⟩
            ⟨i.val, by dsimp [benchmarkParams]; omega⟩ *
            (if i = 0 then (1 : ℂ) else 0)) =
          benchmarkParams.sensingChannel ⟨0, by norm_num [benchmarkParams]⟩
            ⟨0, by norm_num [benchmarkParams]⟩
        rw [Fin.sum_univ_two]
        simp
      rw [hmul, SystemParams.sensingChannel_apply, SystemParams.sensingSteeringMatrix_apply]
      dsimp [benchmarkParams, SystemParams.rxSteering, SystemParams.txSteering, steeringVec]
      simp only [map_one, one_div, Complex.ofReal_inv, div_one, CharP.cast_eq_zero, add_zero,
        Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, map_inv₀,
        Complex.conj_ofReal, one_mul, Complex.norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hnorm0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 :=
      norm_euclideanSpace_single_one 0
    have hsensing01 : ∀ (hs : s.val < 2),
        sensingSinr benchmarkParams benchmarkOrigVars υ s ≥
          benchmarkParams.sinrThreshold * benchmarkOrigVars.ζ s := by
      intro hs
      rw [sensingSinr_def, hsi0]
      have hzeta : benchmarkOrigVars.ζ s = 1 := by
        dsimp [benchmarkOrigVars]
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs)
      have hrx : benchmarkOrigVars.r s =
          benchmarkParams.rxCodebook ⟨0, by norm_num [benchmarkParams]⟩ := by
        dsimp [benchmarkOrigVars]
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs)
      rw [hzeta, hrx]
      change (benchmarkParams.sinrThreshold : ℝ) * 1 ≤
        ‖inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
            (WithLp.toLp 2 (benchmarkParams.sensingChannel.mulVec
              (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp)) * 1‖ ^ 2 /
          (‖inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
              (WithLp.toLp 2 ((0 : Matrix (Fin 2) (Fin 2) ℂ).mulVec
                (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp)) * 1‖ ^ 2 +
            benchmarkParams.noiseSen * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ ^ 2)
      simp only [Matrix.zero_mulVec, WithLp.toLp_zero, inner_zero_right, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_one, hsteer,
        hnorm0]
      norm_num [benchmarkParams]
    fin_cases s
    · exact hsensing01 (by decide)
    · exact hsensing01 (by decide)
    · simp [sensingSinr, benchmarkOrigVars]
    · simp [sensingSinr, benchmarkOrigVars]
  · dsimp [c13_minSenSlots, benchmarkOrigVars, benchmarkParams]
    change (2 : ℝ) ≤ ∑ s : Fin 4, if s.val < 2 then 1 else 0
    rw [Fin.sum_univ_four]
    norm_num

lemma benchmarkOrigVars_throughputObj :
    throughputObj benchmarkParams benchmarkOrigVars = 400 := by
  rw [throughputObj_def]
  have hsnr : ∀ s : Fin benchmarkParams.S,
      commSnr benchmarkParams benchmarkOrigVars s = if s.val < 2 then 0 else 1 := by
    intro s
    rw [commSnr_def]
    by_cases hs : s.val < 2
    · have hκ : benchmarkOrigVars.κ s = 0 := by
        dsimp [benchmarkOrigVars]
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs)
      simp [hs, hκ]
    · have hκ : benchmarkOrigVars.κ s = 1 := by
        dsimp [benchmarkOrigVars]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)
      rw [hκ, Complex.ofReal_one, mul_one]
      have hin : inner ℂ benchmarkParams.commChannel (benchmarkOrigVars.t s) = 1 := by
        dsimp [benchmarkOrigVars, benchmarkParams]
        change inner ℂ (WithLp.toLp 2 (![(1 : ℂ), 1]))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 1
        rw [EuclideanSpace.inner_single_right]
        simp
      rw [hin, norm_one]
      simp [hs, benchmarkParams]
  simp_rw [hsnr]
  change (∑ s : Fin 4, (200 : ℝ) * 1 *
      Real.logb 2 (1 + if s.val < 2 then (0 : ℝ) else 1)) = 400
  rw [Fin.sum_univ_four]
  norm_num

end Papers.arxiv_2510_15810
