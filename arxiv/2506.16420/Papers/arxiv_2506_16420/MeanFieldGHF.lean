module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2506_16420.ElectronicIntegrals
public import Papers.arxiv_2506_16420.GrassmannBlockDiag
public import Papers.arxiv_2506_16420.GrassmannDynamics
public import Papers.arxiv_2506_16420.GrassmannKahler
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mean-Field Models: General Hartree–Fock, TDHF, Darboux Frame, and GHF Hessian (Section 3.4)

Formalization under standard Lean axioms of the core General Hartree–Fock (GHF) framework of
Section 3.4 ("Mean-field models (TDHF and adiabatic TDDFT)") of Laura Grazioli, Yukuan Hu, and
Eric Cancès (`arXiv:2506.16420v2`, `LR_Kahler_v2.tex` lines
603–646). See `OrbitalFrames` for Dirac bra-ket / `O(N_b)` MO orbital frames and
`CasidaResponseGHF` for the Casida `A, B` block decomposition, symplectic eigenvalues, and
non-vacuity witness.

## Main declarations

* `ghfFockMatrix_isHermitian`, `ghfEnergyDerivCLM`, `hasFDerivAt_ghfEnergy`,
  `ghfEnergy_differentiable`, `ghfEnergy_contDiff`, `fderiv_ghfEnergy_apply`,
  `hasFDerivAt_ghfFockMatrix`, `fderiv_ghfFockMatrix_apply`: smoothness and first and second
  Fréchet derivatives of `ghfEnergy` (`\nabla E^{\mathrm{GHF}}(\gamma) = H_\gamma`,
  `D^2 E^{\mathrm{GHF}}(\gamma)(Q) = G(Q)`).
* `ghf_grassmannGrad_eq`, `ghf_tdhf_iff`, `ghf_tdhf_energy_conserved`,
  `ghf_mcweeny_critical_iff`: equivalence with TDHF and McWeeny Hartree–Fock equations.
* `ghfAufbauProjector`, `IsNonUnfilledShell`, `ghfBasisU`, `ghfDarbouxVectors`,
  `kahlerHermitian_ghfBasisU`, `orthonormal_ghfDarbouxVectors`, `span_ghfDarbouxVectors`:
  Aufbau/no-unfilled-shell projector and canonical Darboux basis of `T_{\gamma_\star}\mathcal{M}`.
* `ghfHessian`, `ghfHessian_def`, `coe_ghfHessian`, `ghfHessian_eq_grassmannProj_fderiv`,
  `ghf_secondDeriv_exp`, `ghf_linearized_dynamics_eq`: GHF Riemannian Hessian, second-order
  Taylor formula along `Exp`, and linearized TDHF dynamics.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.4
  (`\label{subsec:mean-field_models}`, lines 603–646).

## Formalization Notes

None.
-/

public section
open Complex Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace Papers.arxiv_2506_16420

/-! ### 1. Smoothness, First Derivative, and Second Derivative of `ghfEnergy` -/

section Derivatives

/-- Hermiticity of the GHF Fock matrix `H_\gamma = h + G(\gamma)` for Hermitian `h` and `\gamma`.
-/
theorem ghfFockMatrix_isHermitian {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    {h γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hh : h.IsHermitian) (hγ : γ.IsHermitian) :
    (ghfFockMatrix h V γ).IsHermitian := by
  rw [ghfFockMatrix_def]
  exact hh.add (ghfTwoBodyMatrix_isHermitian V hγ)

private def reTraceMulCLM {Nb : ℕ} (A : Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (A * M).trace.re
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun c M ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul,
          smul_eq_mul] }

@[simp]
private theorem reTraceMulCLM_apply {Nb : ℕ} (A M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    reTraceMulCLM A M = (A * M).trace.re := rfl

private def ghfTwoBodyBilin {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ reTraceMulCLM (ghfTwoBodyMatrix V M)
      map_add' := fun M N ↦ by
        ext P
        simp only [add_apply, reTraceMulCLM_apply, ghfTwoBodyMatrix_add, Matrix.add_mul,
          Matrix.trace_add, Complex.add_re]
      map_smul' := fun c M ↦ by
        ext P
        rw [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          reTraceMulCLM_apply, reTraceMulCLM_apply, ghfTwoBodyMatrix_real_smul,
          RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul] }

@[simp]
private theorem ghfTwoBodyBilin_apply {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfTwoBodyBilin V M N = (ghfTwoBodyMatrix V M * N).trace.re := rfl

/-- Continuous `ℝ`-linear functional `M \mapsto \mathrm{Re}\,\mathrm{Tr}(H_\gamma M)`, representing
the Fréchet derivative of `ghfEnergy h V` at `\gamma`. -/
def ghfEnergyDerivCLM {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (ghfFockMatrix h V γ * M).trace.re
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun c M ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul,
          smul_eq_mul] }

@[simp, grind =]
theorem ghfEnergyDerivCLM_apply {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (γ M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfEnergyDerivCLM h V γ M = (ghfFockMatrix h V γ * M).trace.re := by rfl

/-- First Fréchet derivative of `ghfEnergy h V` at any `\gamma`:
`D E^{\mathrm{GHF}}(\gamma)(M) = \mathrm{Re}\,\mathrm{Tr}(H_\gamma M)`. -/
theorem hasFDerivAt_ghfEnergy {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    HasFDerivAt (ghfEnergy h V) (ghfEnergyDerivCLM h V γ) γ := by
  let B := ghfTwoBodyBilin V
  have hlin : HasFDerivAt (fun M ↦ reTraceMulCLM h M) (reTraceMulCLM h) γ :=
    (reTraceMulCLM h).hasFDerivAt
  have hbilin := B.hasFDerivAt_of_bilinear (hasFDerivAt_id γ) (hasFDerivAt_id γ)
  have hsum := hlin.add (hbilin.const_smul (1 / 2 : ℝ))
  have hsum' := hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun M ↦ by
    change ghfEnergy h V M = reTraceMulCLM h M + (1 / 2 : ℝ) * B M M
    rw [ghfEnergy_def, reTraceMulCLM_apply, ghfTwoBodyBilin_apply])
  refine hsum'.congr_fderiv ?_
  ext M
  change reTraceMulCLM h M + (1 / 2 : ℝ) * (B γ M + B M γ) = ghfEnergyDerivCLM h V γ M
  rw [reTraceMulCLM_apply, ghfTwoBodyBilin_apply, ghfTwoBodyBilin_apply,
    ghfEnergyDerivCLM_apply, ghfFockMatrix_def, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
    trace_ghfTwoBodyMatrix_mul_comm V M γ]
  ring

theorem ghfEnergy_differentiable {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) : Differentiable ℝ (ghfEnergy h V) :=
  fun γ ↦ (hasFDerivAt_ghfEnergy h V γ).differentiableAt

theorem ghfEnergy_contDiff {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) : ContDiff ℝ ⊤ (ghfEnergy h V) := by
  let B := ghfTwoBodyBilin V
  have hfun : ghfEnergy h V = fun M ↦ reTraceMulCLM h M + (1 / 2 : ℝ) * B M M := by
    ext1 M; simp [ghfEnergy_def, B]
  rw [hfun]
  exact (reTraceMulCLM h).contDiff.add (contDiff_const.mul (B.contDiff.clm_apply contDiff_id))

theorem ghfEnergy_contDiff_two {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) : ContDiff ℝ 2 (ghfEnergy h V) :=
  (ghfEnergy_contDiff h V).of_le le_top

@[simp]
theorem fderiv_ghfEnergy {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    fderiv ℝ (ghfEnergy h V) γ = ghfEnergyDerivCLM h V γ :=
  (hasFDerivAt_ghfEnergy h V γ).fderiv

theorem fderiv_ghfEnergy_apply {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (γ M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    fderiv ℝ (ghfEnergy h V) γ M = (ghfFockMatrix h V γ * M).trace.re := by
  rw [fderiv_ghfEnergy, ghfEnergyDerivCLM_apply]

/-- Fréchet derivative of the GHF Fock map `H_\gamma = h + G(\gamma)`
(`D^2 E^{\mathrm{GHF}}(\gamma)(Q) = G(Q)`, `LR_Kahler_v2.tex` line 643). -/
theorem hasFDerivAt_ghfFockMatrix {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    HasFDerivAt (ghfFockMatrix h V) (ghfTwoBodyCLM V) γ := by
  have hfun : ghfFockMatrix h V = fun M ↦ h + ghfTwoBodyCLM V M := by
    ext1 M; simp [ghfFockMatrix_def]
  rw [hfun]
  exact ((ghfTwoBodyCLM V).hasFDerivAt.const_add h)

theorem ghfFockMatrix_differentiable {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) : Differentiable ℝ (ghfFockMatrix h V) :=
  fun γ ↦ (hasFDerivAt_ghfFockMatrix h V γ).differentiableAt

theorem ghfFockMatrix_contDiff {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) : ContDiff ℝ ⊤ (ghfFockMatrix h V) := by
  have hfun : ghfFockMatrix h V = fun M ↦ h + ghfTwoBodyCLM V M := by
    ext1 M; simp [ghfFockMatrix_def]
  rw [hfun]
  exact contDiff_const.add (ghfTwoBodyCLM V).contDiff

@[simp]
theorem fderiv_ghfFockMatrix {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    fderiv ℝ (ghfFockMatrix h V) γ = ghfTwoBodyCLM V :=
  (hasFDerivAt_ghfFockMatrix h V γ).fderiv

theorem fderiv_ghfFockMatrix_apply {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (γ Q : Matrix (Fin Nb) (Fin Nb) ℂ) :
    fderiv ℝ (ghfFockMatrix h V) γ Q = ghfTwoBodyMatrix V Q := by
  rw [fderiv_ghfFockMatrix, ghfTwoBodyCLM_apply]

end Derivatives

/-! ### 2. Time-Dependent Hartree–Fock (TDHF) & McWeeny HF Equations -/

section TDHFAndMcWeeny

/-- The Grassmann Riemannian gradient of `E^{\mathrm{GHF}}` at `\gamma` equals
`P_\gamma(H_\gamma)`. -/
theorem ghf_grassmannGrad_eq {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ} (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (γ : GrassmannProjector N Nb) :
    (grassmannGrad γ (ghfFockMatrix h V γ.1)
      (ghfFockMatrix_isHermitian V hh γ.isHermitian) : Matrix (Fin Nb) (Fin Nb) ℂ) =
      grassmannProj γ (ghfFockMatrix h V γ.1) := rfl

/-- The Grassmann Riemannian gradient of `E^{\mathrm{GHF}}` represents `fderiv ℝ (ghfEnergy h V)`.
-/
theorem ghf_grassmannMetric_grad {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ} (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (γ : GrassmannProjector N Nb) (Q : grassmannTangentSpace γ) :
    grassmannMetric γ
      (grassmannGrad γ (ghfFockMatrix h V γ.1) (ghfFockMatrix_isHermitian V hh γ.isHermitian)) Q =
      fderiv ℝ (ghfEnergy h V) γ.1 Q.1 :=
  grassmannMetric_grassmannGrad γ (ghfEnergy h V) (ghfFockMatrix h V γ.1)
    (ghfFockMatrix_isHermitian V hh γ.isHermitian)
    (fun M _ ↦ (fderiv_ghfEnergy_apply h V γ.1 M).symm) Q

theorem ghf_grassmannJ_grad {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ} (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (γ : GrassmannProjector N Nb) :
    (grassmannJ γ (grassmannGrad γ (ghfFockMatrix h V γ.1)
      (ghfFockMatrix_isHermitian V hh γ.isHermitian)) : Matrix (Fin Nb) (Fin Nb) ℂ) =
      (-Complex.I) • commutator (ghfFockMatrix h V γ.1) γ.1 :=
  grassmannJ_grassmannGrad γ (ghfFockMatrix h V γ.1)
    (ghfFockMatrix_isHermitian V hh γ.isHermitian)

/-- Equivalence of the Kähler Grassmann dynamics `d\gamma/dt = J_\gamma \mathrm{grad}\,E`
with the TDHF equation `d\gamma/dt = -i [H_\gamma, \gamma]` (`LR_Kahler_v2.tex` line 629). -/
theorem ghf_tdhf_iff {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ} (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (γ : ℝ → GrassmannProjector N Nb) (t : ℝ) :
    HasDerivAt (fun s ↦ (γ s).1)
        (grassmannJ (γ t) (grassmannGrad (γ t) (ghfFockMatrix h V (γ t).1)
          (ghfFockMatrix_isHermitian V hh (γ t).isHermitian))).1 t ↔
      HasDerivAt (fun s ↦ (γ s).1)
        ((-Complex.I) • commutator (ghfFockMatrix h V (γ t).1) (γ t).1) t := by
  rw [ghf_grassmannJ_grad hh V (γ t)]

/-- Conservation of `ghfEnergy` along any TDHF trajectory on `GrassmannProjector N Nb`. -/
theorem ghf_tdhf_energy_conserved {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (γ : ℝ → GrassmannProjector N Nb)
    (htdhf : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1)
      ((-Complex.I) • commutator (ghfFockMatrix h V (γ t).1) (γ t).1) t) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ghfEnergy h V (γ s).1) 0 t ∧
      ghfEnergy h V (γ t).1 = ghfEnergy h V (γ 0).1 :=
  grassmann_energy_conserved_along_flow (fun s ↦ (γ s).1) (ghfEnergy h V) (ghfFockMatrix h V)
    htdhf (fun s ↦ ghfFockMatrix_isHermitian V hh (γ s).isHermitian)
    (fun s ↦ ghfEnergy_differentiable h V (γ s).1)
    (fun s M _ ↦ (fderiv_ghfEnergy_apply h V (γ s).1 M).symm) (γ 0) rfl t

/-- Equivalence between Grassmann criticality of `E^{\mathrm{GHF}}` and the McWeeny
Hartree–Fock equation `[H_\gamma, \gamma] = 0` (`LR_Kahler_v2.tex` line 629). -/
theorem ghf_mcweeny_critical_iff {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ} (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (γ : GrassmannProjector N Nb) :
    grassmannGrad γ (ghfFockMatrix h V γ.1) (ghfFockMatrix_isHermitian V hh γ.isHermitian) = 0 ↔
      commutator (ghfFockMatrix h V γ.1) γ.1 = 0 := by
  rw [Subtype.ext_iff, Submodule.coe_zero, coe_grassmannGrad]
  exact grassmann_critical_iff_commutator_zero γ (ghfFockMatrix h V γ.1)

theorem ghf_critical_iff_fderiv_zero {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (γ : GrassmannProjector N Nb) :
    commutator (ghfFockMatrix h V γ.1) γ.1 = 0 ↔
      ∀ Q : grassmannTangentSpace γ, fderiv ℝ (ghfEnergy h V) γ.1 Q.1 = 0 := by
  rw [← ghf_mcweeny_critical_iff hh V γ]
  constructor
  · intro hgrad Q
    rw [← ghf_grassmannMetric_grad hh V γ Q, hgrad, grassmannMetric_def, grassmannHermitian_def]
    simp
  · intro hzero
    rw [← grassmannMetric_self_eq_zero_iff γ, ghf_grassmannMetric_grad hh V γ]
    exact hzero _

end TDHFAndMcWeeny

/-! ### 3. Aufbau / NUS Molecular-Orbital Frame & Canonical Darboux Basis -/

section AufbauAndDarboux

/-- Standard rank-`N` projector `\gamma_\star = \mathrm{blockDiag}(I_N, 0_m)` in the Aufbau MO
basis (`Eq. eq:Aufbau`, `LR_Kahler_v2.tex` line 632). -/
def ghfAufbauProjector {N m Nb : ℕ} (hdim : N + m = Nb) : GrassmannProjector N Nb :=
  ⟨blockProj N m hdim,
    by rw [Matrix.IsHermitian, blockProj_def, conjTranspose_blockMatrix]; simp,
    by simp [blockProj_def], by simp [blockProj_def]⟩

@[simp]
theorem coe_ghfAufbauProjector {N m Nb : ℕ} (hdim : N + m = Nb) :
    (ghfAufbauProjector hdim).1 = blockProj N m hdim := by rfl

private theorem ghfAufbauProjector_eq_one_conj {N m Nb : ℕ} (hdim : N + m = Nb) :
    (ghfAufbauProjector hdim).1 =
      (1 : Matrix.unitaryGroup (Fin Nb) ℂ).1 * blockProj N m hdim *
        star (1 : Matrix.unitaryGroup (Fin Nb) ℂ).1 := by
  simp [coe_ghfAufbauProjector]

/-- No-unfilled-shell (NUS) eigenvalue ordering (`Eq. eq:NUS`, `LR_Kahler_v2.tex` line 633):
`\varepsilon_1 \le \cdots \le \varepsilon_N < \varepsilon_{N+1} \le \cdots \le \varepsilon_{N_b}`.
-/
def IsNonUnfilledShell {N m Nb : ℕ} (hdim : N + m = Nb) (ε : Fin Nb → ℝ) : Prop :=
  Monotone ε ∧
    ∀ (i : Fin N) (a : Fin m),
      ε (blockSumEquiv hdim (Sum.inl i)) < ε (blockSumEquiv hdim (Sum.inr a))

theorem isNonUnfilledShell_def {N m Nb : ℕ} (hdim : N + m = Nb) (ε : Fin Nb → ℝ) :
    IsNonUnfilledShell hdim ε ↔
      Monotone ε ∧
        ∀ (i : Fin N) (a : Fin m),
          ε (blockSumEquiv hdim (Sum.inl i)) < ε (blockSumEquiv hdim (Sum.inr a)) := Iff.rfl

@[simp, grind =]
theorem isNonUnfilledShell_iff {N m Nb : ℕ} (hdim : N + m = Nb) (ε : Fin Nb → ℝ) :
    IsNonUnfilledShell hdim ε ↔
      Monotone ε ∧
        ∀ (i : Fin N) (a : Fin m),
          ε (blockSumEquiv hdim (Sum.inl i)) < ε (blockSumEquiv hdim (Sum.inr a)) := Iff.rfl

theorem IsNonUnfilledShell.gap_pos {N m Nb : ℕ} {hdim : N + m = Nb} {ε : Fin Nb → ℝ}
    (hNUS : IsNonUnfilledShell hdim ε) (i : Fin N) (a : Fin m) :
    0 < ε (blockSumEquiv hdim (Sum.inr a)) - ε (blockSumEquiv hdim (Sum.inl i)) :=
  sub_pos.mpr (hNUS.2 i a)

private theorem blockProj_apply_of_ne {N m Nb : ℕ} (hdim : N + m = Nb) {p q : Fin Nb}
    (hpq : p ≠ q) : blockProj N m hdim p q = 0 := by
  obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
  obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
  have hne : sp ≠ sq := fun h ↦ hpq (congrArg (blockSumEquiv hdim) h)
  rcases sp with i | a <;> rcases sq with j | b
  · have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
    simp [blockProj_def, blockMatrix_def, hij]
  · simp [blockProj_def, blockMatrix_def]
  · simp [blockProj_def, blockMatrix_def]
  · simp [blockProj_def, blockMatrix_def]

/-- Any diagonal Aufbau Fock matrix commutes with `\gamma_\star`, so `\gamma_\star` satisfies the
McWeeny stationary condition `[H_{\gamma_\star}, \gamma_\star] = 0`. -/
theorem commutator_ghfFockMatrix_aufbau_eq_zero {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) (ε : Fin Nb → ℝ)
    (hAufbau : ghfFockMatrix h V (ghfAufbauProjector hdim).1 =
      Matrix.diagonal (fun p ↦ (ε p : ℂ))) :
    commutator (ghfFockMatrix h V (ghfAufbauProjector hdim).1) (ghfAufbauProjector hdim).1 = 0 := by
  rw [hAufbau, coe_ghfAufbauProjector, commutator_def, sub_eq_zero]
  ext p q
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hpq : p = q
  · subst hpq; ring
  · rw [blockProj_apply_of_ne hdim hpq, mul_zero, zero_mul]

theorem ghfAufbauProjector_critical {N m Nb : ℕ} (hdim : N + m = Nb)
    {h : Matrix (Fin Nb) (Fin Nb) ℂ} (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb)
    (ε : Fin Nb → ℝ) (hAufbau : ghfFockMatrix h V (ghfAufbauProjector hdim).1 =
      Matrix.diagonal (fun p ↦ (ε p : ℂ))) :
    grassmannGrad (ghfAufbauProjector hdim)
      (ghfFockMatrix h V (ghfAufbauProjector hdim).1)
      (ghfFockMatrix_isHermitian V hh (ghfAufbauProjector hdim).isHermitian) = 0 :=
  (ghf_mcweeny_critical_iff hh V (ghfAufbauProjector hdim)).mpr
    (commutator_ghfFockMatrix_aufbau_eq_zero hdim h V ε hAufbau)

/-- Canonical real tangent basis vector `u_{[ia]}` of `T_{\gamma_\star} \mathcal{M}_\mathbb{R}`
(`LR_Kahler_v2.tex` line 640). -/
def ghfBasisU {N m Nb : ℕ} (hdim : N + m = Nb) (p : Fin N × Fin m) :
    grassmannTangentSpace (ghfAufbauProjector hdim) :=
  grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj hdim)
    ((1 / Real.sqrt 2 : ℂ) • Matrix.single p.1 p.2 1)

private theorem conjTranspose_single_one {N m : ℕ} (i : Fin N) (a : Fin m) :
    (Matrix.single i a (1 : ℂ))ᴴ = Matrix.single a i 1 := by
  ext r s; simp [Matrix.single_apply, and_comm]

private theorem conj_ofReal_inv_sqrt2 :
    starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) = (1 / (Real.sqrt 2 : ℂ)) := by
  have h1 : (1 / (Real.sqrt 2 : ℂ)) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [h1, Complex.conj_ofReal]

theorem coe_ghfBasisU {N m Nb : ℕ} (hdim : N + m = Nb) (p : Fin N × Fin m) :
    (ghfBasisU hdim p : Matrix (Fin Nb) (Fin Nb) ℂ) =
      blockMatrix hdim 0 ((1 / Real.sqrt 2 : ℂ) • Matrix.single p.1 p.2 1)
        ((1 / Real.sqrt 2 : ℂ) • Matrix.single p.2 p.1 1) 0 := by
  rw [ghfBasisU, coe_grassmannTangentBlockEquiv_apply, Matrix.UnitaryGroup.one_val,
    Matrix.one_mul, star_one, Matrix.mul_one, Matrix.conjTranspose_smul, RCLike.star_def,
    conj_ofReal_inv_sqrt2, conjTranspose_single_one]

theorem coe_grassmannJ_ghfBasisU {N m Nb : ℕ} (hdim : N + m = Nb) (p : Fin N × Fin m) :
    (grassmannJ (ghfAufbauProjector hdim) (ghfBasisU hdim p) :
      Matrix (Fin Nb) (Fin Nb) ℂ) =
      blockMatrix hdim 0 ((Complex.I / Real.sqrt 2 : ℂ) • Matrix.single p.1 p.2 1)
        (((-Complex.I) / Real.sqrt 2 : ℂ) • Matrix.single p.2 p.1 1) 0 := by
  rw [ghfBasisU, grassmannJ_block, coe_grassmannTangentBlockEquiv_apply,
    Matrix.UnitaryGroup.one_val, Matrix.one_mul, star_one, Matrix.mul_one, smul_smul,
    mul_one_div, Matrix.conjTranspose_smul, conjTranspose_single_one, RCLike.star_def,
    map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div]

theorem coe_neg_grassmannJ_ghfBasisU {N m Nb : ℕ} (hdim : N + m = Nb) (p : Fin N × Fin m) :
    (-grassmannJ (ghfAufbauProjector hdim) (ghfBasisU hdim p) :
      Matrix (Fin Nb) (Fin Nb) ℂ) =
      blockMatrix hdim 0 (((-Complex.I) / Real.sqrt 2 : ℂ) • Matrix.single p.1 p.2 1)
        ((Complex.I / Real.sqrt 2 : ℂ) • Matrix.single p.2 p.1 1) 0 := by
  rw [coe_grassmannJ_ghfBasisU, ← neg_one_smul ℂ (blockMatrix _ _ _ _ _), blockMatrix_smul]
  simp only [smul_zero, smul_smul, neg_one_mul, neg_div, neg_neg]

private theorem trace_single_conjTranspose_mul_single {N m : ℕ} (i j : Fin N) (a b : Fin m) :
    ((Matrix.single i a (1 : ℂ))ᴴ * Matrix.single j b (1 : ℂ)).trace =
      if (i, a) = (j, b) then 1 else 0 := by
  rw [conjTranspose_single_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Prod.mk.injEq]
  by_cases hia : i = j ∧ a = b
  · rcases hia with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, rfl⟩)), Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · exact fun hk ↦ False.elim (hk (Finset.mem_univ _))
    · intro c _ hca
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hca.symm]
    · exact fun hc ↦ False.elim (hc (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hia h))]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h1 : a = c ∧ i = l
    · rcases h1 with ⟨rfl, rfl⟩
      have h2 : ¬ (j = i ∧ b = a) := fun ⟨hj, hb⟩ ↦ hia ⟨hj.symm, hb.symm⟩
      simp [h2]
    · simp [h1]

/-- Complex orthonormality
`\langle u_{[ia]}, u_{[jb]} \rangle_{\gamma_\star} = \delta_{ij}\delta_{ab}` with respect to
`grassmannHermitian`. -/
theorem kahlerHermitian_ghfBasisU {N m Nb : ℕ} (hdim : N + m = Nb) (p q : Fin N × Fin m) :
    grassmannHermitian (ghfAufbauProjector hdim) (ghfBasisU hdim p) (ghfBasisU hdim q) =
      if p = q then 1 else 0 := by
  rw [ghfBasisU, ghfBasisU, grassmannHermitian_eq_block, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, RCLike.star_def, conj_ofReal_inv_sqrt2, trace_single_conjTranspose_mul_single]
  have h2 : (2 : ℂ) * ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) = 1 := by
    have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
    field_simp [hne]; rw [sq, hsq]
  split_ifs with hpq
  · simpa [mul_assoc] using h2
  · simp

/-- Canonical Darboux real orthonormal basis
`(u_{[ia]}, -J_{\gamma_\star} u_{[ia]})` of `T_{\gamma_\star} \mathcal{M}_\mathbb{R}`
indexed by `Fin (N * m) ⊕ Fin (N * m)`. -/
def ghfDarbouxVectors {N m Nb : ℕ} (hdim : N + m = Nb) :
    Fin (N * m) ⊕ Fin (N * m) → grassmannTangentSpace (ghfAufbauProjector hdim) :=
  Sum.elim (fun k ↦ ghfBasisU hdim (finProdFinEquiv.symm k))
    (fun k ↦ -grassmannJ (ghfAufbauProjector hdim) (ghfBasisU hdim (finProdFinEquiv.symm k)))

@[simp]
theorem ghfDarbouxVectors_inl {N m Nb : ℕ} (hdim : N + m = Nb) (k : Fin (N * m)) :
    ghfDarbouxVectors hdim (Sum.inl k) = ghfBasisU hdim (finProdFinEquiv.symm k) := by rfl

@[simp]
theorem ghfDarbouxVectors_inr {N m Nb : ℕ} (hdim : N + m = Nb) (k : Fin (N * m)) :
    ghfDarbouxVectors hdim (Sum.inr k) =
      -grassmannJ (ghfAufbauProjector hdim) (ghfBasisU hdim (finProdFinEquiv.symm k)) := by rfl

/-- Real orthonormality of the GHF Darboux basis `(u_{[ia]}, -J_{\gamma_\star} u_{[ia]})` for
`grassmannMetric`. -/
theorem orthonormal_ghfDarbouxVectors {N m Nb : ℕ} (hdim : N + m = Nb) :
    Orthonormal ℝ (ghfDarbouxVectors hdim) := by
  rw [orthonormal_iff_ite]
  let γ := ghfAufbauProjector hdim
  have hre : ∀ p q : Fin N × Fin m,
      grassmannMetric γ (ghfBasisU hdim p) (ghfBasisU hdim q) = if p = q then 1 else 0 := by
    intro p q; rw [grassmannMetric_def, kahlerHermitian_ghfBasisU]; split_ifs <;> simp
  have him : ∀ p q : Fin N × Fin m,
      grassmannSymplectic γ (ghfBasisU hdim p) (ghfBasisU hdim q) = 0 := by
    intro p q; rw [grassmannSymplectic_def, kahlerHermitian_ghfBasisU]; split_ifs <;> simp
  rintro (k | k) (l | l)
  · simp only [inner_grassmannTangentSpace_eq, ghfDarbouxVectors_inl]
    refine (hre _ _).trans ?_
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (finProdFinEquiv.symm.injective.ne hkl h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hkl (Sum.inl.inj h)).elim)]
  · simp only [inner_grassmannTangentSpace_eq, ghfDarbouxVectors_inl, ghfDarbouxVectors_inr,
      grassmannMetric_neg_right, reduceCtorEq, ↓reduceIte]
    rw [← grassmannSymplectic_eq_neg_grassmannMetric_J, him]
  · simp only [inner_grassmannTangentSpace_eq, ghfDarbouxVectors_inr, ghfDarbouxVectors_inl,
      grassmannMetric_neg_left, reduceCtorEq, ↓reduceIte]
    rw [grassmannMetric_symm, ← grassmannSymplectic_eq_neg_grassmannMetric_J, him]
  · simp only [inner_grassmannTangentSpace_eq, ghfDarbouxVectors_inr, neg_neg,
      grassmannMetric_neg_left, grassmannMetric_neg_right, grassmannMetric_J_J]
    refine (hre _ _).trans ?_
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (finProdFinEquiv.symm.injective.ne hkl h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hkl (Sum.inr.inj h)).elim)]

/-- Spanning property `T_{\gamma_\star}\mathcal{M}_\mathbb{R} =
\mathrm{Span}_\mathbb{R}(E_{ia}, J_{\gamma_\star} E_{ia})` (`LR_Kahler_v2.tex` line 664). -/
theorem span_ghfDarbouxVectors {N m Nb : ℕ} (hdim : N + m = Nb) :
    Submodule.span ℝ (Set.range (ghfDarbouxVectors hdim)) = ⊤ := by
  rw [eq_top_iff]
  intro Q _
  let e := grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj hdim)
  let X := e.symm Q
  have hsqrt : (Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = 1 := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
    field_simp [hne]
  have hX : X = ∑ i : Fin N, ∑ a : Fin m,
      (((X i a).re * Real.sqrt 2) • ((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1) +
        ((-(X i a).im) * Real.sqrt 2) •
          ((-Complex.I) • ((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1))) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      Complex.real_smul, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp only [and_self, ↓reduceIte, mul_one]
        have h1 : (↑((X r s).re * Real.sqrt 2) : ℂ) * (1 / (Real.sqrt 2 : ℂ)) = (X r s).re := by
          rw [Complex.ofReal_mul, mul_assoc, hsqrt, mul_one]
        have h2 : (↑((-(X r s).im) * Real.sqrt 2) : ℂ) *
            (-Complex.I * (1 / (Real.sqrt 2 : ℂ))) = (X r s).im * Complex.I := by
          rw [Complex.ofReal_mul, Complex.ofReal_neg]
          calc (-(X r s).im : ℂ) * Real.sqrt 2 * (-Complex.I * (1 / (Real.sqrt 2 : ℂ)))
              = ((X r s).im : ℂ) * Complex.I * (Real.sqrt 2 * (1 / (Real.sqrt 2 : ℂ))) := by ring
            _ = (X r s).im * Complex.I := by rw [hsqrt, mul_one]
        rw [h1, h2, Complex.re_add_im]
      · intro a _ has; simp [has]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · intro i _ hir
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [hir]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hQ : Q = ∑ i : Fin N, ∑ a : Fin m,
      (((X i a).re * Real.sqrt 2) • ghfDarbouxVectors hdim (Sum.inl (finProdFinEquiv (i, a))) +
        ((-(X i a).im) * Real.sqrt 2) •
          ghfDarbouxVectors hdim (Sum.inr (finProdFinEquiv (i, a)))) := by
    conv_lhs => rw [← e.apply_symm_apply Q, show e.symm Q = X from rfl, hX]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_add, e.map_smul, e.map_smul]
    have h1 : e ((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1) =
        ghfDarbouxVectors hdim (Sum.inl (finProdFinEquiv (i, a))) := by
      rw [ghfDarbouxVectors_inl, finProdFinEquiv.symm_apply_apply]; rfl
    have h2 : e ((-Complex.I) • ((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1)) =
        ghfDarbouxVectors hdim (Sum.inr (finProdFinEquiv (i, a))) := by
      rw [ghfDarbouxVectors_inr, finProdFinEquiv.symm_apply_apply, ghfBasisU, grassmannJ_block,
        neg_smul, ← map_neg]
    rw [h1, h2]
  rw [hQ]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun a _ ↦
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end AufbauAndDarboux

/-! ### 4. GHF Riemannian Hessian, Second Derivative, and Linearized TDHF Dynamics -/

section GHFHessian

/-- Riemannian Hessian of `E^{\mathrm{GHF}}` on `T_\gamma \mathcal{M}_\mathbb{R}`:
`\mathrm{Hess}_{\mathcal{M}} E^{\mathrm{GHF}}(\gamma)(Q) =
[\gamma, [Q, H_\gamma]] + P_\gamma(G(Q))` (`LR_Kahler_v2.tex` line 643). -/
def ghfHessian {N Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (γ : GrassmannProjector N Nb)
    (Q : grassmannTangentSpace γ) : grassmannTangentSpace γ :=
  grassmannHessian γ (ghfFockMatrix h V γ.1) (ghfFockMatrix_isHermitian V hh γ.isHermitian)
    (ghfTwoBodyMatrix V)
    (fun Q' ↦ ghfTwoBodyMatrix_isHermitian V (grassmannTangentSpace.isHermitian Q')) Q

theorem ghfHessian_def {N Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (γ : GrassmannProjector N Nb)
    (Q : grassmannTangentSpace γ) :
    ghfHessian h hh V γ Q =
      grassmannHessian γ (ghfFockMatrix h V γ.1) (ghfFockMatrix_isHermitian V hh γ.isHermitian)
        (ghfTwoBodyMatrix V)
        (fun Q' ↦ ghfTwoBodyMatrix_isHermitian V (grassmannTangentSpace.isHermitian Q')) Q := by
  rfl

@[simp]
theorem coe_ghfHessian {N Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (γ : GrassmannProjector N Nb)
    (Q : grassmannTangentSpace γ) :
    (ghfHessian h hh V γ Q : Matrix (Fin Nb) (Fin Nb) ℂ) =
      commutator γ.1 (commutator Q.1 (ghfFockMatrix h V γ.1)) +
        grassmannProj γ (ghfTwoBodyMatrix V Q.1) := by rfl

/-- Bridge from `grassmannHessian_eq` (`GrassmannDynamics.lean`) at any GHF critical point. -/
theorem ghfHessian_eq_grassmannProj_fderiv {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (γs : GrassmannProjector N Nb)
    (hcrit : commutator (ghfFockMatrix h V γs.1) γs.1 = 0) (Q : grassmannTangentSpace γs) :
    grassmannProj γs (fderiv ℝ (grassmannGradExt (ghfFockMatrix h V)) γs.1 Q.1) =
      (ghfHessian h hh V γs Q : Matrix (Fin Nb) (Fin Nb) ℂ) := by
  rw [grassmannHessian_eq γs (ghfFockMatrix h V) hcrit
    (ghfFockMatrix_differentiable h V γs.1) Q, fderiv_ghfFockMatrix_apply, coe_ghfHessian]

private theorem ghfTwoBodyMatrix_conjTranspose {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (ghfTwoBodyMatrix V M)ᴴ = ghfTwoBodyMatrix V Mᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, ghfTwoBodyMatrix_apply, star_sum, star_mul',
    RCLike.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [V.antisym_swap_both p q s r]

private theorem re_trace_conjTranspose_mul {Nb : ℕ} (A N : Matrix (Fin Nb) (Fin Nb) ℂ)
    (hN : N.IsHermitian) : (Aᴴ * N).trace.re = (A * N).trace.re := by
  have h1 : (A * N)ᴴ = N * Aᴴ := by rw [Matrix.conjTranspose_mul, hN.eq]
  calc (Aᴴ * N).trace.re = (N * Aᴴ).trace.re := by rw [Matrix.trace_mul_comm]
    _ = ((A * N)ᴴ).trace.re := by rw [h1]
    _ = (A * N).trace.re := by rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

private def symPartCLM {Nb : ℕ} :
    Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (1 / 2 : ℂ) • (M + Mᴴ)
      map_add' := fun M N ↦ by rw [Matrix.conjTranspose_add, ← smul_add]; congr 1; abel
      map_smul' := fun c M ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
          RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.conjTranspose_smul, RCLike.star_def,
          RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal, ← smul_add, smul_comm] }

@[simp]
private theorem symPartCLM_apply {Nb : ℕ} (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    symPartCLM M = (1 / 2 : ℂ) • (M + Mᴴ) := rfl

private theorem symPartCLM_isHermitian {Nb : ℕ} (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (symPartCLM M).IsHermitian := by
  rw [Matrix.IsHermitian, symPartCLM_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, RCLike.star_def,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal, add_comm]

private theorem symPartCLM_eq_self {Nb : ℕ} {M : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hM : M.IsHermitian) : symPartCLM M = M := by
  rw [symPartCLM_apply, hM.eq, ← two_smul ℂ M, smul_smul]; norm_num

/-- Second-order Taylor formula along `Exp_{\gamma_\star}(t Q)` for `ghfEnergy`. -/
theorem ghf_secondDeriv_exp {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ} (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (γs : GrassmannProjector N Nb)
    (hcrit : commutator (ghfFockMatrix h V γs.1) γs.1 = 0) (Q : grassmannTangentSpace γs) :
    iteratedDeriv 2 (fun t : ℝ ↦ ghfEnergy h V (grassmannExp γs (t • Q)).1) 0 =
      grassmannMetric γs Q (ghfHessian h hh V γs Q) := by
  let H_herm : Matrix (Fin Nb) (Fin Nb) ℂ → Matrix (Fin Nb) (Fin Nb) ℂ :=
    fun M ↦ ghfFockMatrix h V (symPartCLM M)
  have hH_herm : ∀ M, (H_herm M).IsHermitian := fun M ↦
    ghfFockMatrix_isHermitian V hh (symPartCLM_isHermitian M)
  have hH_eq : ∀ M, H_herm M = (1 / 2 : ℂ) • (ghfFockMatrix h V M + (ghfFockMatrix h V M)ᴴ) := by
    intro M
    dsimp only [H_herm]
    rw [ghfFockMatrix_def, symPartCLM_apply, ghfTwoBodyMatrix_smul, ghfTwoBodyMatrix_add,
      ghfFockMatrix_def, Matrix.conjTranspose_add, hh.eq, ghfTwoBodyMatrix_conjTranspose, smul_add]
    calc h + ((1 / 2 : ℂ) • ghfTwoBodyMatrix V M + (1 / 2 : ℂ) • ghfTwoBodyMatrix V Mᴴ)
        = (1 / 2 : ℂ) • (h + h) +
            ((1 / 2 : ℂ) • ghfTwoBodyMatrix V M + (1 / 2 : ℂ) • ghfTwoBodyMatrix V Mᴴ) := by
            rw [← two_smul ℂ h, smul_smul]; norm_num
      _ = (1 / 2 : ℂ) • ((h + ghfTwoBodyMatrix V M) + (h + ghfTwoBodyMatrix V Mᴴ)) := by
            simp only [smul_add]; abel
  have hgrad : ∀ M N : Matrix (Fin Nb) (Fin Nb) ℂ, N.IsHermitian →
      (H_herm M * N).trace.re = fderiv ℝ (ghfEnergy h V) M N := by
    intro M N hN
    rw [hH_eq M, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      Complex.add_re, re_trace_conjTranspose_mul _ N hN, fderiv_ghfEnergy_apply]
    ring
  have hHs : H_herm γs.1 = ghfFockMatrix h V γs.1 := by
    dsimp only [H_herm]; rw [symPartCLM_eq_self γs.isHermitian]
  have hcrit' : commutator (H_herm γs.1) γs.1 = 0 := by rw [hHs]; exact hcrit
  have hHdiff : HasFDerivAt H_herm ((ghfTwoBodyCLM V).comp symPartCLM) γs.1 :=
    (hasFDerivAt_ghfFockMatrix h V (symPartCLM γs.1)).comp γs.1 symPartCLM.hasFDerivAt
  have h0 := iteratedDeriv_two_comp_grassmannExp (ghfEnergy h V) H_herm
    (ghfEnergy_contDiff_two h V) hH_herm hgrad γs hcrit' hHdiff.differentiableAt Q
  rw [h0]
  congr 1
  ext1
  rw [coe_grassmannHessian, coe_ghfHessian, hHs, hHdiff.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ghfTwoBodyCLM_apply,
    symPartCLM_eq_self (grassmannTangentSpace.isHermitian Q)]

/-- Linearized TDHF dynamics (Eq. `eq:linearized_dynamics_GM`) at a GHF critical point:
`J_{\gamma_\star} \mathrm{Hess}\, E^{\mathrm{GHF}}(\gamma_\star)(Q) =
-i [H_{\gamma_\star}, Q] - i [G(Q), \gamma_\star]`. -/
theorem ghf_linearized_dynamics_eq {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (γs : GrassmannProjector N Nb)
    (hcrit : commutator (ghfFockMatrix h V γs.1) γs.1 = 0) (Q : grassmannTangentSpace γs) :
    (grassmannJ γs (ghfHessian h hh V γs Q) : Matrix (Fin Nb) (Fin Nb) ℂ) =
      (-Complex.I) • commutator (ghfFockMatrix h V γs.1) Q.1 -
        Complex.I • commutator (ghfTwoBodyMatrix V Q.1) γs.1 :=
  grassmann_linearized_dynamics_eq γs (ghfFockMatrix h V γs.1)
    (ghfFockMatrix_isHermitian V hh γs.isHermitian) hcrit (ghfTwoBodyMatrix V)
    (fun Q' ↦ ghfTwoBodyMatrix_isHermitian V (grassmannTangentSpace.isHermitian Q')) Q

end GHFHessian

end Papers.arxiv_2506_16420
