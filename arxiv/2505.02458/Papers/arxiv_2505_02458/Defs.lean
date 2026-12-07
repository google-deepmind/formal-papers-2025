module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Chokri Manai, Simone
   Warzel, "The Quantum Random Energy Model is the Limit of Quantum $ p $-Spin Glasses",
   arXiv:2505.02458 (v2), https://arxiv.org/abs/2505.02458. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IsPSpinProcess.Basic

/-!
# Definitions for the Quantum $p$-Spin to QREM Limit

Core mathematical objects for Kouraich, Manai, and Warzel,
*The Quantum Random Energy Model is the Limit of Quantum $p$-Spin Glasses*
(`arXiv:2505.02458v2`): Ising configuration space $\mathcal{Q}_N = \{-1, 1\}^N$, normalized spin
overlap, centered Gaussian $p$-spin energy landscapes, pure $p$-spin realization, classical and
quantum $p$-spin pressures, the limiting (quantum) random energy model pressures, critical
temperature and transverse field, and pressure self-averaging.

General textbook definitions and basic properties of $p$-spin processes, classical REM pressure,
and quantum QREM pressure are imported from
`PaperLib.Analysis.SpecialFunctions.IsPSpinProcess.Basic` and re-exported transparently inside
`namespace Papers.arxiv_2505_02458`.

## Main declarations

- `SpinConfig`, `spinVal`, `overlap`, `one_sub_overlap_eq_two_div_hammingDist`.
- `IsPSpinProcess`, `purePSpinCouplingIndices`, `purePSpinEnergy`.
- `classicalPartition`, `classicalPressure`, `betaCrit`, `remPressure`,
  `continuous_remPressure`.
- `spinFlip`, `transverseField`, `quantumPSpinHamiltonian`, `quantumPartition`,
  `quantumPressure`, `qremPressure`, `gammaCrit`, `qremPressure_eq_ln_cosh_iff`.
- `SatisfiesPressureSelfAveraging`.

## Source correspondence

`PSpinLimit_v2.tex`:
- Section 1.1 (`\label{eq:cov}`, `\label{eq:ass}`, `\label{eq:pspin}`, `\label{eq:clpressure}`):
  `SpinConfig`, `spinVal`, `overlap`, `IsPSpinProcess`, `purePSpinEnergy`,
  `classicalPressure`, `betaCrit`, `remPressure`.
- Section 1.2 (`\label{eq:PressureQREM}`, `\label{eq:selfaveraging}`):
  `spinFlip`, `transverseField`, `quantumPSpinHamiltonian`, `quantumPressure`, `qremPressure`,
  `gammaCrit`, `SatisfiesPressureSelfAveraging`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02458

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Topology

noncomputable section

/-! ### Section 1: Ising Configurations, Overlap, and Hamming Distance -/

/-- The Ising configuration space $\mathcal{Q}_N \cong \{-1, 1\}^N$ of $N$ spin-$1/2$ sites,
represented canonically as `Fin N → Bool`. -/
abbrev SpinConfig (N : ℕ) : Type := ProbabilityTheory.PSpin.SpinConfig N

/-- Spin value $s(\sigma_j) \in \{-1, +1\} \subseteq \mathbb{R}$ (`true ↦ 1`, `false ↦ -1`). -/
def spinVal (b : Bool) : ℝ := isingSpin b

theorem spinVal_def (b : Bool) : spinVal b = isingSpin b := rfl

@[simp] theorem spinVal_true : spinVal true = 1 := rfl
@[simp] theorem spinVal_false : spinVal false = -1 := rfl
@[simp] theorem spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := isingSpin_not b
@[simp] theorem spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := isingSpin_sq b

/-- Spin-flip operator $F_j \sigma$ negating the $j$-th spin coordinate of $\sigma$. -/
abbrev spinFlip {N : ℕ} (j : Fin N) (σ : SpinConfig N) : SpinConfig N :=
  ProbabilityTheory.PSpin.spinFlip j σ

theorem spinFlip_def {N : ℕ} (j : Fin N) (σ : SpinConfig N) :
    spinFlip j σ = Function.update σ j (!σ j) :=
  ProbabilityTheory.PSpin.spinFlip_def j σ

theorem spinFlip_apply_self {N : ℕ} (j : Fin N) (σ : SpinConfig N) :
    spinFlip j σ j = !σ j :=
  ProbabilityTheory.PSpin.spinFlip_apply_self j σ

theorem spinFlip_apply_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (σ : SpinConfig N) :
    spinFlip j σ i = σ i :=
  ProbabilityTheory.PSpin.spinFlip_apply_of_ne hij σ

theorem spinFlip_involutive {N : ℕ} (j : Fin N) (σ : SpinConfig N) :
    spinFlip j (spinFlip j σ) = σ :=
  ProbabilityTheory.PSpin.spinFlip_involutive j σ

theorem hammingDist_spinFlip_self {N : ℕ} (j : Fin N) (σ : SpinConfig N) :
    hammingDist (spinFlip j σ) σ = 1 :=
  ProbabilityTheory.PSpin.hammingDist_spinFlip_self j σ

theorem eq_spinFlip_iff_hammingDist_eq_one {N : ℕ} (σ τ : SpinConfig N) :
    (∃ j : Fin N, τ = spinFlip j σ) ↔ hammingDist σ τ = 1 :=
  ProbabilityTheory.PSpin.eq_spinFlip_iff_hammingDist_eq_one σ τ

/-- Normalized spin overlap $r_N(\sigma, \tau) = \frac{1}{N} \sum_{j=1}^N \sigma_j \tau_j$. -/
abbrev overlap (N : ℕ) (σ τ : SpinConfig N) : ℝ :=
  ProbabilityTheory.PSpin.overlap N σ τ

theorem overlap_def (N : ℕ) (σ τ : SpinConfig N) :
    overlap N σ τ = (N : ℝ)⁻¹ * ∑ j : Fin N, spinVal (σ j) * spinVal (τ j) :=
  ProbabilityTheory.PSpin.overlap_def N σ τ

theorem overlap_comm (N : ℕ) (σ τ : SpinConfig N) : overlap N σ τ = overlap N τ σ :=
  ProbabilityTheory.PSpin.overlap_comm N σ τ

theorem overlap_self {N : ℕ} (hN : 0 < N) (σ : SpinConfig N) : overlap N σ σ = 1 :=
  ProbabilityTheory.PSpin.overlap_self hN σ

/-- Exact identity relating normalized overlap and Hamming distance:
$1 - r_N(\sigma, \tau) = \frac{2}{N} \mathrm{dist}(\sigma, \tau)$ for $N > 0$. -/
theorem one_sub_overlap_eq_two_div_hammingDist {N : ℕ} (hN : 0 < N) (σ τ : SpinConfig N) :
    1 - overlap N σ τ = 2 * (hammingDist σ τ : ℝ) / (N : ℝ) :=
  ProbabilityTheory.PSpin.one_sub_overlap_eq_two_div_hammingDist hN σ τ

theorem overlap_eq_one_sub_two_div_hammingDist {N : ℕ} (hN : 0 < N) (σ τ : SpinConfig N) :
    overlap N σ τ = 1 - 2 * (hammingDist σ τ : ℝ) / (N : ℝ) :=
  ProbabilityTheory.PSpin.overlap_eq_one_sub_two_div_hammingDist hN σ τ

theorem overlap_mem_Icc {N : ℕ} (hN : 0 < N) (σ τ : SpinConfig N) :
    overlap N σ τ ∈ Set.Icc (-1 : ℝ) 1 :=
  ProbabilityTheory.PSpin.overlap_mem_Icc hN σ τ

/-! ### Section 2: Centered Gaussian $p$-Spin Energy Landscapes -/

/-- Dependent-dimension family of centered Gaussian $p$-spin processes
$U_{p,N} : \mathcal{Q}_N \to \Omega \to \mathbb{R}$ indexed by $p, N \in \mathbb{N}$ with
covariance functions $c_{p,N} : \mathbb{R} \to \mathbb{R}$ satisfying Equations (1.1) and (1.3). -/
abbrev IsPSpinProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ) (c : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ProbabilityTheory.PSpin.IsPSpinProcess P U c

/-- Strictly increasing $p$-tuples of spin indices $1 \le j_1 < \dots < j_p \le N$ in
Equation (1.4). -/
abbrev purePSpinCouplingIndices (p N : ℕ) : Type :=
  ProbabilityTheory.PSpin.purePSpinCouplingIndices p N

/-- Explicit pure $p$-spin interaction energy
$$U_p(\sigma) = \sqrt{\frac{p!}{N^{p-1}}} \sum_{1 \le j_1 < \dots < j_p \le N}
g_{j_1,\dots,j_p} \sigma_{j_1} \cdots \sigma_{j_p}$$
from Equation (1.4), given coupling variables $g_J(\omega)$. -/
abbrev purePSpinEnergy {Ω : Type*} (p N : ℕ) (g : purePSpinCouplingIndices p N → Ω → ℝ)
    (σ : SpinConfig N) (ω : Ω) : ℝ :=
  ProbabilityTheory.PSpin.purePSpinEnergy p N g σ ω

theorem purePSpinEnergy_def {Ω : Type*} (p N : ℕ) (g : purePSpinCouplingIndices p N → Ω → ℝ)
    (σ : SpinConfig N) (ω : Ω) :
    purePSpinEnergy p N g σ ω =
      Real.sqrt ((p.factorial : ℝ) / (N : ℝ) ^ (p - 1)) *
        ∑ J : purePSpinCouplingIndices p N, g J ω * ∏ k : Fin p, spinVal (σ (J.1 k)) :=
  ProbabilityTheory.PSpin.purePSpinEnergy_def p N g σ ω

/-! ### Section 3: Classical Pressure and Limiting REM Pressure -/

/-- Classical normalized partition function
$Z_{p,N}^{\mathrm{cl}}(\beta) = \frac{1}{2^N} \sum_{\sigma \in \mathcal{Q}_N}
\exp(-\beta U(\sigma))$ from Equation (1.5). -/
abbrev classicalPartition (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) : ℝ :=
  ProbabilityTheory.PSpin.classicalPartition N U β

theorem classicalPartition_def (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) :
    classicalPartition N U β = ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, Real.exp (-β * U σ) :=
  ProbabilityTheory.PSpin.classicalPartition_def N U β

theorem classicalPartition_pos (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) :
    0 < classicalPartition N U β :=
  ProbabilityTheory.PSpin.classicalPartition_pos N U β

/-- Classical finite-volume pressure
$\Phi_{p,N}(\beta, 0) = \frac{1}{N} \ln \left(\frac{1}{2^N} \sum_{\sigma \in \mathcal{Q}_N}
\exp(-\beta U(\sigma))\right)$ from Equation (1.5). -/
abbrev classicalPressure (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) : ℝ :=
  ProbabilityTheory.PSpin.classicalPressure N U β

theorem classicalPressure_def (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) :
    classicalPressure N U β = (N : ℝ)⁻¹ * Real.log (classicalPartition N U β) :=
  ProbabilityTheory.PSpin.classicalPressure_def N U β

theorem classicalPressure_zero_beta (N : ℕ) (U : SpinConfig N → ℝ) :
    classicalPressure N U 0 = 0 :=
  ProbabilityTheory.PSpin.classicalPressure_zero_beta N U

/-- Critical inverse temperature $\beta_c = \sqrt{2 \ln 2}$ of the random energy model. -/
abbrev betaCrit : ℝ := ProbabilityTheory.PSpin.betaCrit

theorem betaCrit_def : betaCrit = Real.sqrt (2 * Real.log 2) :=
  ProbabilityTheory.PSpin.betaCrit_def

theorem betaCrit_pos : 0 < betaCrit :=
  ProbabilityTheory.PSpin.betaCrit_pos

theorem betaCrit_sq : betaCrit ^ 2 = 2 * Real.log 2 :=
  ProbabilityTheory.PSpin.betaCrit_sq

/-- Limiting quenched pressure of the classical random energy model (Equation (1.6)):
$\Phi_\infty(\beta, 0) = \frac{1}{2} \beta^2$ for $\beta \le \beta_c$ and
$\beta \beta_c - \frac{1}{2} \beta_c^2$ for $\beta > \beta_c$. -/
abbrev remPressure (β : ℝ) : ℝ := ProbabilityTheory.PSpin.remPressure β

theorem remPressure_def (β : ℝ) :
    remPressure β =
      if β ≤ betaCrit then (1 / 2 : ℝ) * β ^ 2 else β * betaCrit - (1 / 2 : ℝ) * betaCrit ^ 2 :=
  ProbabilityTheory.PSpin.remPressure_def β

theorem remPressure_of_le {β : ℝ} (hβ : β ≤ betaCrit) :
    remPressure β = (1 / 2 : ℝ) * β ^ 2 :=
  ProbabilityTheory.PSpin.remPressure_of_le hβ

theorem remPressure_of_gt {β : ℝ} (hβ : betaCrit < β) :
    remPressure β = β * betaCrit - (1 / 2 : ℝ) * betaCrit ^ 2 :=
  ProbabilityTheory.PSpin.remPressure_of_gt hβ

theorem remPressure_zero : remPressure 0 = 0 :=
  ProbabilityTheory.PSpin.remPressure_zero

theorem remPressure_betaCrit : remPressure betaCrit = Real.log 2 :=
  ProbabilityTheory.PSpin.remPressure_betaCrit

theorem remPressure_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ remPressure β :=
  ProbabilityTheory.PSpin.remPressure_nonneg hβ

theorem continuous_remPressure : Continuous remPressure :=
  ProbabilityTheory.PSpin.continuous_remPressure

/-! ### Section 4: Transverse Field Hamiltonian, Quantum Pressure, and QREM Pressure -/

/-- Transverse magnetic field operator $T$ on $\ell^2(\mathcal{Q}_N)$ (Equation (1.8)):
$T_{\sigma, \sigma'} = 1$ if $\mathrm{dist}(\sigma, \sigma') = 1$ and $0$ otherwise. -/
abbrev transverseField (N : ℕ) : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
  ProbabilityTheory.PSpin.transverseField N

theorem transverseField_def (N : ℕ) :
    transverseField N = Matrix.of fun σ σ' ↦ if hammingDist σ σ' = 1 then 1 else 0 :=
  ProbabilityTheory.PSpin.transverseField_def N

theorem transverseField_apply (N : ℕ) (σ σ' : SpinConfig N) :
    transverseField N σ σ' = if hammingDist σ σ' = 1 then 1 else 0 :=
  ProbabilityTheory.PSpin.transverseField_apply N σ σ'

theorem isHermitian_transverseField (N : ℕ) : (transverseField N).IsHermitian :=
  ProbabilityTheory.PSpin.isHermitian_transverseField N

/-- Quantum $p$-spin glass Hamiltonian $H_{p,N} = U_p - \Gamma T$ on $\ell^2(\mathcal{Q}_N)$
(Equation (1.7)), where $U_p$ acts diagonally and $\Gamma \ge 0$ is the transverse field strength.
-/
abbrev quantumPSpinHamiltonian (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ) :
    Matrix (SpinConfig N) (SpinConfig N) ℂ :=
  ProbabilityTheory.PSpin.quantumPSpinHamiltonian N U Γ

theorem quantumPSpinHamiltonian_def (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ) :
    quantumPSpinHamiltonian N U Γ =
      Matrix.diagonal (fun σ ↦ (U σ : ℂ)) - Γ • transverseField N :=
  ProbabilityTheory.PSpin.quantumPSpinHamiltonian_def N U Γ

theorem isHermitian_quantumPSpinHamiltonian (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ) :
    (quantumPSpinHamiltonian N U Γ).IsHermitian :=
  ProbabilityTheory.PSpin.isHermitian_quantumPSpinHamiltonian N U Γ

/-- Quantum normalized partition function
$Z_{p,N}(\beta, \Gamma) = \frac{1}{2^N} \mathrm{Re}\mathrm{Tr} \exp(-\beta H_{p,N})$.
-/
abbrev quantumPartition (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) : ℝ :=
  ProbabilityTheory.PSpin.quantumPartition N U β Γ

theorem quantumPartition_def (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) :
    quantumPartition N U β Γ =
      ((2 : ℝ) ^ N)⁻¹ *
        Complex.re (NormedSpace.exp (-(β • quantumPSpinHamiltonian N U Γ))).trace :=
  ProbabilityTheory.PSpin.quantumPartition_def N U β Γ

theorem quantumPartition_pos (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) :
    0 < quantumPartition N U β Γ :=
  ProbabilityTheory.PSpin.quantumPartition_pos N U β Γ

/-- Quantum finite-volume pressure
$\Phi_{p,N}(\beta, \Gamma) = \frac{1}{N} \ln \left(\frac{1}{2^N}
\mathrm{Re}\mathrm{Tr} \exp(-\beta H_{p,N})\right)$ from Equation (1.9). -/
abbrev quantumPressure (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) : ℝ :=
  ProbabilityTheory.PSpin.quantumPressure N U β Γ

theorem quantumPressure_def (N : ℕ) (U : SpinConfig N → ℝ) (β Γ : ℝ) :
    quantumPressure N U β Γ = (N : ℝ)⁻¹ * Real.log (quantumPartition N U β Γ) :=
  ProbabilityTheory.PSpin.quantumPressure_def N U β Γ

theorem quantumPressure_zero_beta (N : ℕ) (U : SpinConfig N → ℝ) (Γ : ℝ) :
    quantumPressure N U 0 Γ = 0 :=
  ProbabilityTheory.PSpin.quantumPressure_zero_beta N U Γ

/-- At $\Gamma = 0$, the quantum pressure reduces identically to the classical pressure
$\Phi_{p,N}(\beta, 0)$. -/
theorem quantumPressure_zero_gamma (N : ℕ) (U : SpinConfig N → ℝ) (β : ℝ) :
    quantumPressure N U β 0 = classicalPressure N U β :=
  ProbabilityTheory.PSpin.quantumPressure_zero_gamma N U β

/-- Limiting quenched pressure of the quantum random energy model (Equation (1.10)):
$\Phi_\infty(\beta, \Gamma) = \max \{ \Phi_\infty(\beta, 0), \ln \cosh(\beta \Gamma) \}$. -/
abbrev qremPressure (β Γ : ℝ) : ℝ := ProbabilityTheory.PSpin.qremPressure β Γ

theorem qremPressure_def (β Γ : ℝ) :
    qremPressure β Γ = max (remPressure β) (Real.log (Real.cosh (β * Γ))) :=
  ProbabilityTheory.PSpin.qremPressure_def β Γ

theorem qremPressure_zero_gamma (β : ℝ) :
    qremPressure β 0 = remPressure β :=
  ProbabilityTheory.PSpin.qremPressure_zero_gamma β

/-- Critical transverse field strength
$\Gamma_c(\beta) = \beta^{-1} \mathrm{arcosh}(\exp(\Phi_\infty(\beta, 0)))$
for $\beta > 0$ (Equation (1.11)). -/
abbrev gammaCrit (β : ℝ) : ℝ := ProbabilityTheory.PSpin.gammaCrit β

theorem gammaCrit_def (β : ℝ) :
    gammaCrit β = β⁻¹ * Real.arcosh (Real.exp (remPressure β)) :=
  ProbabilityTheory.PSpin.gammaCrit_def β

/-- First-order quantum phase transition threshold: for $\beta > 0$ and $\Gamma \ge 0$,
$\Phi_\infty(\beta, \Gamma) = \ln \cosh(\beta \Gamma)$ if and only if $\Gamma \ge \Gamma_c(\beta)$.
-/
theorem qremPressure_eq_ln_cosh_iff {β Γ : ℝ} (hβ : 0 < β) (hΓ : 0 ≤ Γ) :
    qremPressure β Γ = Real.log (Real.cosh (β * Γ)) ↔ gammaCrit β ≤ Γ :=
  ProbabilityTheory.PSpin.qremPressure_eq_ln_cosh_iff hβ hΓ

/-! ### Section 5: Self-Averaging Property of the Pressure -/

/-- Gaussian self-averaging concentration of the quantum pressure $\Phi_{p,N}(\beta, \Gamma)$
(Equation (1.13)):
$$\mathbb{P}\left( \left| \Phi_{p,N}(\beta, \Gamma) - \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] \right|
> \frac{t \beta}{\sqrt{N}} \right) \le 2 \exp\left( - \frac{t^2}{4} \right) \quad \forall t > 0.$$
-/
def SatisfiesPressureSelfAveraging {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N → ∀ β ≥ 0, ∀ Γ ≥ 0, ∀ t > 0,
    P.real {ω | t * β / Real.sqrt (N : ℝ) <
      |quantumPressure N (U p N · ω) β Γ -
        ∫ ω', quantumPressure N (U p N · ω') β Γ ∂P|} ≤
      2 * Real.exp (-t ^ 2 / 4)

end

end Papers.arxiv_2505_02458
