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
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2506_16420.ElectronicIntegrals
public import Papers.arxiv_2506_16420.FockSpinSector
public import Papers.arxiv_2506_16420.GrassmannChart
public import Papers.arxiv_2506_16420.OrbitalFrames
public import TauCeti.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Critical-Point Unrestricted Hartree-Fock (CP-UHF) Branches and Excitation Energies

Formalizes Section 4.2 (`CP-UHF`) and Appendix A.2 of Laura Grazioli, Yukuan Hu, and Eric Cancès
(`arXiv:2506.16420v2`) under standard Lean axioms:
* Formalizes UHF effective Fock matrices `uhfFockAlpha` / `uhfFockBeta`, Fréchet derivative of
  `uhfEnergy`, critical-point characterization, and intrinsic Riemannian Hessian `uhfHessian`.
* Downstream `CriticalPointUHFBranches` and `CriticalPointUHFEnergies` formalize the `(Nb.choose
  Np)^2` non-interacting classification, `O(N_b)` equivariance, real-analytic IFT branches, global
  completeness, RHF/reality ground-state symmetry, perturbative excitation energies, and `Np = 1,
  Nb = 2` source discrepancy counterexamples (lines 783, 1059, 1067, and 1070–1072).

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (lines 737–795) and Appendix A.2 (lines 1055–1079).

## Formalization Notes

None (see `CriticalPointUHFEnergies.lean` and `README.md#formalization-notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. UHF Effective Fock Matrices, Fréchet Derivative, Critical Points, and Hessian -/

section UHFFockAndHessian

theorem isHermitian_real_smul {n : ℕ} (c : ℝ) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.conjTranspose_smul,
    RCLike.star_def, RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal, hM.eq]

/-- `\alpha`-spin UHF effective Fock matrix
`H_\alpha(\gamma_\alpha, \gamma_\beta) = h + \eta (J(\gamma_\alpha + \gamma_\beta) -
K(\gamma_\alpha))`. -/
def uhfFockAlpha {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  h + η • (coulombMatrix V (γα + γβ) - exchangeMatrix V γα)

/-- `\beta`-spin UHF effective Fock matrix
`H_\beta(\gamma_\alpha, \gamma_\beta) = h + \eta (J(\gamma_\alpha + \gamma_\beta) -
K(\gamma_\beta))`. -/
def uhfFockBeta {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  h + η • (coulombMatrix V (γα + γβ) - exchangeMatrix V γβ)

theorem uhfFockAlpha_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfFockAlpha h V η γα γβ =
      h + η • (coulombMatrix V (γα + γβ) - exchangeMatrix V γα) := by rfl

theorem uhfFockBeta_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfFockBeta h V η γα γβ =
      h + η • (coulombMatrix V (γα + γβ) - exchangeMatrix V γβ) := by rfl

@[simp]
theorem uhfFockAlpha_zero {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) : uhfFockAlpha h V 0 γα γβ = h := by
  simp [uhfFockAlpha_def]

@[simp]
theorem uhfFockBeta_zero {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) : uhfFockBeta h V 0 γα γβ = h := by
  simp [uhfFockBeta_def]

theorem uhfFockAlpha_swap {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfFockAlpha h V η γβ γα = uhfFockBeta h V η γα γβ := by
  rw [uhfFockAlpha_def, uhfFockBeta_def, add_comm γβ γα]

theorem uhfFockBeta_swap {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfFockBeta h V η γβ γα = uhfFockAlpha h V η γα γβ := by
  rw [uhfFockBeta_def, uhfFockAlpha_def, add_comm γβ γα]

theorem uhfEnergy_swap {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfEnergy h V η γβ γα = uhfEnergy h V η γα γβ := by
  simp only [uhfEnergy_def, add_comm γβ γα]; ring

theorem uhfFockAlpha_diag_eq_rhfFockMatrix {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfFockAlpha h V η γ γ = rhfFockMatrix h V η γ := by
  rw [uhfFockAlpha_def, rhfFockMatrix_def, coulombMatrix_add, ← two_smul ℝ (coulombMatrix V γ),
    smul_sub, smul_smul, mul_comm η 2]
  abel

theorem uhfFockBeta_diag_eq_rhfFockMatrix {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfFockBeta h V η γ γ = rhfFockMatrix h V η γ := by
  rw [← uhfFockAlpha_swap, uhfFockAlpha_diag_eq_rhfFockMatrix]

theorem uhfFockAlpha_isHermitian {Nb : ℕ} {h γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (hγα : γα.IsHermitian) (hγβ : γβ.IsHermitian) :
    (uhfFockAlpha h V η γα γβ).IsHermitian := by
  rw [uhfFockAlpha_def]
  exact hh.add (isHermitian_real_smul η
    ((coulombMatrix_isHermitian V (hγα.add hγβ)).sub (exchangeMatrix_isHermitian V hγα)))

theorem uhfFockBeta_isHermitian {Nb : ℕ} {h γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (hγα : γα.IsHermitian) (hγβ : γβ.IsHermitian) :
    (uhfFockBeta h V η γα γβ).IsHermitian := by
  rw [← uhfFockAlpha_swap]
  exact uhfFockAlpha_isHermitian hh V η hγβ hγα

private def reTraceMulCLM {Nb : ℕ} (A : Matrix (Fin Nb) (Fin Nb) ℂ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun M ↦ (A * M).trace.re
       map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
       map_smul' := fun c M ↦ by
         rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
           Matrix.trace_smul, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul,
           smul_eq_mul] } : Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] ℝ)

@[simp]
private theorem reTraceMulCLM_apply {Nb : ℕ} (A M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    reTraceMulCLM A M = (A * M).trace.re := rfl

private def coulombFrobCLM {Nb : ℕ} (V : TwoElectronIntegrals Nb) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := coulombMatrix V
       map_add' := coulombMatrix_add V
       map_smul' := fun c M ↦ coulombMatrix_real_smul V c M } :
      Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ)

@[simp]
private theorem coulombFrobCLM_apply {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    coulombFrobCLM V M = coulombMatrix V M := rfl

private def exchangeFrobCLM {Nb : ℕ} (V : TwoElectronIntegrals Nb) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := exchangeMatrix V
       map_add' := exchangeMatrix_add V
       map_smul' := fun c M ↦ exchangeMatrix_real_smul V c M } :
      Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ)

@[simp]
private theorem exchangeFrobCLM_apply {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    exchangeFrobCLM V M = exchangeMatrix V M := rfl

private def commutatorCLMLeft {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun B ↦ commutator A B
       map_add' := commutator_add_right A
       map_smul' := fun c B ↦ by
         rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), commutator_smul_right,
           ← RCLike.real_smul_eq_coe_smul (K := ℂ)] } :
      Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)

@[simp]
private theorem commutatorCLMLeft_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    commutatorCLMLeft A B = commutator A B := rfl

private def entryCLM {r m : ℕ} (i : Fin r) (j : Fin m) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin r) (Fin m) ℂ →ₗ[ℝ] ℂ)

@[simp]
private theorem entryCLM_apply {r m : ℕ} (i : Fin r) (j : Fin m) (A : Matrix (Fin r) (Fin m) ℂ) :
    entryCLM i j A = A i j := rfl

private theorem analyticAt_finset_sum {α E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset α) {f : α → E → F} {x₀ : E}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x₀) :
    AnalyticAt ℝ (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def frobFst (n : ℕ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.fst ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ))

@[simp]
private theorem frobFst_apply {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) : frobFst n p = p.1 := rfl

private def frobSnd (n : ℕ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.snd ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ))

@[simp]
private theorem frobSnd_apply {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) : frobSnd n p = p.2 := rfl

private theorem hasFDerivAt_reTraceMul_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {L g : E → Matrix (Fin n) (Fin n) ℂ} {L' g'} {x₀ : E}
    (hL : HasFDerivAt L L' x₀) (hg : HasFDerivAt g g' x₀) :
    HasFDerivAt (fun x ↦ (L x * g x).trace.re)
      ((reTraceMulCLM (L x₀)).comp g' + (reTraceMulCLM (g x₀)).comp L') x₀ := by
  have hm := hL.mul' hg
  have hc := (reTraceMulCLM (1 : Matrix (Fin n) (Fin n) ℂ)).hasFDerivAt.comp x₀ hm
  change HasFDerivAt (fun x ↦ (1 * (L x * g x)).trace.re) _ x₀ at hc
  simp_rw [Matrix.one_mul] at hc
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change reTraceMulCLM 1 ((L x₀ • g' + MulOpposite.op (g x₀) • L') v) =
    reTraceMulCLM (L x₀) (g' v) + reTraceMulCLM (g x₀) (L' v)
  simp only [add_apply, smul_apply, op_smul_eq_mul,
    smul_eq_mul, reTraceMulCLM_apply, Matrix.one_mul, Matrix.trace_add, Complex.add_re,
    Matrix.trace_mul_comm (L' v) (g x₀)]

/-- Continuous `ℝ`-linear functional representing the Fréchet derivative of `uhfEnergy h V η`
at `(γα, γβ)`: `(Mα, Mβ) ↦ Re Tr(H_α Mα) + Re Tr(H_β Mβ)`. -/
def uhfEnergyDerivCLM {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (uhfFockAlpha h V η γα γβ * p.1).trace.re +
        (uhfFockBeta h V η γα γβ * p.2).trace.re
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        ring
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
          RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul, Matrix.trace_smul,
          RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul]
        ring }

@[simp, grind =]
theorem uhfEnergyDerivCLM_apply {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα γβ Mα Mβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfEnergyDerivCLM h V η γα γβ (Mα, Mβ) =
      (uhfFockAlpha h V η γα γβ * Mα).trace.re +
        (uhfFockBeta h V η γα γβ * Mβ).trace.re := by rfl

/-- First Fréchet derivative of `(γα, γβ) ↦ uhfEnergy h V η γα γβ`. -/
theorem hasFDerivAt_uhfEnergy {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    HasFDerivAt (fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
        uhfEnergy h V η p.1 p.2)
      (uhfEnergyDerivCLM h V η γα γβ) (γα, γβ) := by
  let fstL := frobFst Nb
  let sndL := frobSnd Nb
  let sumL := fstL + sndL
  have h1 := ((reTraceMulCLM h).comp fstL).hasFDerivAt (x := (γα, γβ))
  have h2 := ((reTraceMulCLM h).comp sndL).hasFDerivAt (x := (γα, γβ))
  have hJ := (hasFDerivAt_reTraceMul_quad
    (((coulombFrobCLM V).comp sumL).hasFDerivAt (x := (γα, γβ)))
    (sumL.hasFDerivAt (x := (γα, γβ)))).const_smul (η / 2)
  have hKα := (hasFDerivAt_reTraceMul_quad
    (((exchangeFrobCLM V).comp fstL).hasFDerivAt (x := (γα, γβ)))
    (fstL.hasFDerivAt (x := (γα, γβ)))).const_smul (η / 2)
  have hKβ := (hasFDerivAt_reTraceMul_quad
    (((exchangeFrobCLM V).comp sndL).hasFDerivAt (x := (γα, γβ)))
    (sndL.hasFDerivAt (x := (γα, γβ)))).const_smul (η / 2)
  have hcomb := (((h1.add h2).add hJ).sub hKα).sub hKβ
  have heq : (fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
        uhfEnergy h V η p.1 p.2) =
      fun p ↦ (reTraceMulCLM h (fstL p) + reTraceMulCLM h (sndL p) +
        (η / 2) • (coulombFrobCLM V (sumL p) * sumL p).trace.re) -
        (η / 2) • (exchangeFrobCLM V (fstL p) * fstL p).trace.re -
        (η / 2) • (exchangeFrobCLM V (sndL p) * sndL p).trace.re := by
    ext p; simp [uhfEnergy_def, fstL, sndL, sumL, smul_eq_mul]
  rw [heq]
  refine hcomb.congr_fderiv (ContinuousLinearMap.ext fun ⟨Mα, Mβ⟩ ↦ ?_)
  change (h * Mα).trace.re + (h * Mβ).trace.re +
      (η / 2) * ((coulombMatrix V (γα + γβ) * (Mα + Mβ)).trace.re +
        ((γα + γβ) * coulombMatrix V (Mα + Mβ)).trace.re) -
      (η / 2) * ((exchangeMatrix V γα * Mα).trace.re + (γα * exchangeMatrix V Mα).trace.re) -
      (η / 2) * ((exchangeMatrix V γβ * Mβ).trace.re + (γβ * exchangeMatrix V Mβ).trace.re) =
    (uhfFockAlpha h V η γα γβ * Mα).trace.re + (uhfFockBeta h V η γα γβ * Mβ).trace.re
  have hJ1 : ((γα + γβ) * coulombMatrix V (Mα + Mβ)).trace.re =
      (coulombMatrix V (γα + γβ) * (Mα + Mβ)).trace.re := by
    rw [Matrix.trace_mul_comm, trace_coulombMatrix_mul_comm]
  have hK1 : (γα * exchangeMatrix V Mα).trace.re = (exchangeMatrix V γα * Mα).trace.re := by
    rw [Matrix.trace_mul_comm, trace_exchangeMatrix_mul_comm]
  have hK2 : (γβ * exchangeMatrix V Mβ).trace.re = (exchangeMatrix V γβ * Mβ).trace.re := by
    rw [Matrix.trace_mul_comm, trace_exchangeMatrix_mul_comm]
  simp only [uhfFockAlpha_def, uhfFockBeta_def, coulombMatrix_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, RCLike.ofReal_eq_complex_ofReal,
    Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at hJ1 hK1 hK2 ⊢
  rw [hJ1, hK1, hK2]; ring

@[simp]
theorem fderiv_uhfEnergy {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    fderiv ℝ (fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
        uhfEnergy h V η p.1 p.2) (γα, γβ) = uhfEnergyDerivCLM h V η γα γβ :=
  (hasFDerivAt_uhfEnergy h V η γα γβ).fderiv

theorem fderiv_uhfEnergy_apply {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα γβ Mα Mβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    fderiv ℝ (fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
        uhfEnergy h V η p.1 p.2) (γα, γβ) (Mα, Mβ) =
      (uhfFockAlpha h V η γα γβ * Mα).trace.re +
        (uhfFockBeta h V η γα γβ * Mβ).trace.re := by
  rw [fderiv_uhfEnergy, uhfEnergyDerivCLM_apply]

theorem analyticAt_uhfEnergy_prod {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb)
    (p₀ : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ) :
    AnalyticAt ℝ (fun p : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
      uhfEnergy h V p.1 p.2.1 p.2.2) p₀ := by
  have hη : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
      p.1 * (1 / 2 : ℝ)) p₀ := analyticAt_fst.mul analyticAt_const
  have hα : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
      p.2.1) p₀ := analyticAt_fst.comp analyticAt_snd
  have hβ : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
      p.2.2) p₀ := analyticAt_snd.comp analyticAt_snd
  have hE₁ : ∀ i j, AnalyticAt ℝ
      (fun p : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦ p.2.1 i j) p₀ :=
    fun i j ↦ ((entryCLM i j).analyticAt _).comp hα
  have hE₂ : ∀ i j, AnalyticAt ℝ
      (fun p : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦ p.2.2 i j) p₀ :=
    fun i j ↦ ((entryCLM i j).analyticAt _).comp hβ
  have hS : ∀ i j, AnalyticAt ℝ
      (fun p : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
        (p.2.1 + p.2.2) i j) p₀ :=
    fun i j ↦ (hE₁ i j).add (hE₂ i j)
  have hht : ∀ f : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ →
      Matrix (Fin Nb) (Fin Nb) ℂ,
      (∀ i j, AnalyticAt ℝ (fun p ↦ f p i j) p₀) →
      AnalyticAt ℝ (fun p ↦ (h * f p).trace.re) p₀ := fun f hf ↦ by
    have htr : AnalyticAt ℝ (fun p ↦ (h * f p).trace) p₀ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact analyticAt_finset_sum Finset.univ fun p _ ↦
        analyticAt_finset_sum Finset.univ fun q _ ↦ analyticAt_const.mul (hf q p)
    exact (Complex.reCLM.analyticAt _).comp htr
  have hJ : AnalyticAt ℝ
      (fun p : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
        (coulombMatrix V (p.2.1 + p.2.2) * (p.2.1 + p.2.2)).trace.re) p₀ := by
    have htr : AnalyticAt ℝ (fun p ↦
        (coulombMatrix V (p.2.1 + p.2.2) * (p.2.1 + p.2.2)).trace) p₀ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, coulombMatrix_apply]
      exact analyticAt_finset_sum Finset.univ fun p _ ↦
        analyticAt_finset_sum Finset.univ fun q _ ↦
          (analyticAt_finset_sum Finset.univ fun r _ ↦
            analyticAt_finset_sum Finset.univ fun s _ ↦
              analyticAt_const.mul (hS s r)).mul (hS q p)
    exact (Complex.reCLM.analyticAt _).comp htr
  have hK : ∀ f : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ →
      Matrix (Fin Nb) (Fin Nb) ℂ,
      (∀ i j, AnalyticAt ℝ (fun p ↦ f p i j) p₀) →
      AnalyticAt ℝ (fun p ↦ (exchangeMatrix V (f p) * f p).trace.re) p₀ := fun f hf ↦ by
    have htr : AnalyticAt ℝ (fun p ↦ (exchangeMatrix V (f p) * f p).trace) p₀ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, exchangeMatrix_apply]
      exact analyticAt_finset_sum Finset.univ fun p _ ↦
        analyticAt_finset_sum Finset.univ fun q _ ↦
          (analyticAt_finset_sum Finset.univ fun r _ ↦
            analyticAt_finset_sum Finset.univ fun s _ ↦
              analyticAt_const.mul (hf s r)).mul (hf q p)
    exact (Complex.reCLM.analyticAt _).comp htr
  have hfun : (fun p : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
      uhfEnergy h V p.1 p.2.1 p.2.2) = fun p ↦
        (h * p.2.1).trace.re + (h * p.2.2).trace.re +
          (p.1 * (1 / 2 : ℝ)) * (coulombMatrix V (p.2.1 + p.2.2) * (p.2.1 + p.2.2)).trace.re -
          (p.1 * (1 / 2 : ℝ)) * (exchangeMatrix V p.2.1 * p.2.1).trace.re -
          (p.1 * (1 / 2 : ℝ)) * (exchangeMatrix V p.2.2 * p.2.2).trace.re := by
    ext p; simp only [uhfEnergy_def]; ring
  rw [hfun]
  exact ((((hht _ hE₁).add (hht _ hE₂)).add (hη.mul hJ)).sub (hη.mul (hK _ hE₁))).sub
    (hη.mul (hK _ hE₂))

/-- Critical-point characterization of `uhfEnergy h V η` on `Gr(Np, Nb) × Gr(Np, Nb)`. -/
theorem uhf_critical_iff_commutator_zero {Np Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (γα γβ : GrassmannProjector Np Nb) :
    (commutator (uhfFockAlpha h V η γα.1 γβ.1) γα.1 = 0 ∧
        commutator (uhfFockBeta h V η γα.1 γβ.1) γβ.1 = 0) ↔
      ∀ (Qα : grassmannTangentSpace γα) (Qβ : grassmannTangentSpace γβ),
        fderiv ℝ (fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
          uhfEnergy h V η p.1 p.2) (γα.1, γβ.1) (Qα.1, Qβ.1) = 0 := by
  let Hα := uhfFockAlpha h V η γα.1 γβ.1
  let Hβ := uhfFockBeta h V η γα.1 γβ.1
  have hHα : Hα.IsHermitian := uhfFockAlpha_isHermitian hh V η γα.isHermitian γβ.isHermitian
  have hHβ : Hβ.IsHermitian := uhfFockBeta_isHermitian hh V η γα.isHermitian γβ.isHermitian
  let gα := grassmannGrad γα Hα hHα
  let gβ := grassmannGrad γβ Hβ hHβ
  have hgα : ∀ Qα : grassmannTangentSpace γα,
      grassmannMetric γα gα Qα = (Hα * Qα.1).trace.re := fun Qα ↦ by
    rw [grassmannMetric_eq_trace, coe_grassmannGrad]
    have ho := grassmannProj_orthogonal γα Hα Qα
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_eq_zero] at ho
    exact ho.symm
  have hgβ : ∀ Qβ : grassmannTangentSpace γβ,
      grassmannMetric γβ gβ Qβ = (Hβ * Qβ.1).trace.re := fun Qβ ↦ by
    rw [grassmannMetric_eq_trace, coe_grassmannGrad]
    have ho := grassmannProj_orthogonal γβ Hβ Qβ
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_eq_zero] at ho
    exact ho.symm
  constructor
  · rintro ⟨hcα, hcβ⟩ Qα Qβ
    have hzα : gα = 0 := Subtype.ext (by
      rw [Submodule.coe_zero, coe_grassmannGrad, grassmann_critical_iff_commutator_zero]; exact hcα)
    have hzβ : gβ = 0 := Subtype.ext (by
      rw [Submodule.coe_zero, coe_grassmannGrad, grassmann_critical_iff_commutator_zero]; exact hcβ)
    rw [fderiv_uhfEnergy_apply, ← hgα Qα, ← hgβ Qβ, hzα, hzβ]
    simp [grassmannMetric_def, grassmannHermitian_def]
  · intro hzero
    have hα0 : gα = 0 := by
      rw [← grassmannMetric_self_eq_zero_iff γα gα, hgα gα]
      have hz := hzero gα 0
      simpa [fderiv_uhfEnergy_apply, Hα] using hz
    have hβ0 : gβ = 0 := by
      rw [← grassmannMetric_self_eq_zero_iff γβ gβ, hgβ gβ]
      have hz := hzero 0 gβ
      simpa [fderiv_uhfEnergy_apply, Hβ] using hz
    rw [← grassmann_critical_iff_commutator_zero γα Hα,
      ← grassmann_critical_iff_commutator_zero γβ Hβ]
    exact ⟨congrArg Subtype.val hα0, congrArg Subtype.val hβ0⟩

/-- Intrinsic Riemannian Hessian of `uhfEnergy h V η` on `T_{γα} Gr × T_{γβ} Gr`. -/
def uhfHessian {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα γβ : GrassmannProjector Np Nb) :
    (grassmannTangentSpace γα × grassmannTangentSpace γβ) →ₗ[ℝ]
      (grassmannTangentSpace γα × grassmannTangentSpace γβ) where
  toFun Q :=
    let Hα := uhfFockAlpha h V η γα.1 γβ.1
    let Hβ := uhfFockBeta h V η γα.1 γβ.1
    let dHα := η • (coulombMatrix V (Q.1.1 + Q.2.1) - exchangeMatrix V Q.1.1)
    let dHβ := η • (coulombMatrix V (Q.1.1 + Q.2.1) - exchangeMatrix V Q.2.1)
    (grassmannHessian γα Hα (uhfFockAlpha_isHermitian hh V η γα.isHermitian γβ.isHermitian)
        (fun _ ↦ dHα) (fun _ ↦ isHermitian_real_smul η
          ((coulombMatrix_isHermitian V
              ((grassmannTangentSpace.isHermitian Q.1).add
                (grassmannTangentSpace.isHermitian Q.2))).sub
            (exchangeMatrix_isHermitian V (grassmannTangentSpace.isHermitian Q.1)))) Q.1,
     grassmannHessian γβ Hβ (uhfFockBeta_isHermitian hh V η γα.isHermitian γβ.isHermitian)
        (fun _ ↦ dHβ) (fun _ ↦ isHermitian_real_smul η
          ((coulombMatrix_isHermitian V
              ((grassmannTangentSpace.isHermitian Q.1).add
                (grassmannTangentSpace.isHermitian Q.2))).sub
            (exchangeMatrix_isHermitian V (grassmannTangentSpace.isHermitian Q.2)))) Q.2)
  map_add' Q₁ Q₂ := by
    ext1 <;> ext1 <;>
      simp only [Prod.fst_add, Prod.snd_add, coe_grassmannHessian, Submodule.coe_add,
        coulombMatrix_add, exchangeMatrix_add, grassmannProj_eq_commutator]
    · simp only [commutator_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]
      abel
    · simp only [commutator_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]
      abel
  map_smul' c Q := by
    ext1 <;> ext1 <;>
      simp only [Prod.smul_fst, Prod.smul_snd, coe_grassmannHessian, Submodule.coe_smul,
        RingHom.id_apply, grassmannProj_eq_commutator]
    · rw [coulombMatrix_add, coulombMatrix_real_smul, coulombMatrix_real_smul,
        exchangeMatrix_real_smul, ← smul_add, ← coulombMatrix_add, ← smul_sub, smul_comm η c]
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), commutator_smul_left,
        commutator_smul_right, smul_add]
    · rw [coulombMatrix_add, coulombMatrix_real_smul, coulombMatrix_real_smul,
        exchangeMatrix_real_smul, ← smul_add, ← coulombMatrix_add, ← smul_sub, smul_comm η c]
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), commutator_smul_left,
        commutator_smul_right, smul_add]

@[simp]
theorem coe_uhfHessian_fst {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα γβ : GrassmannProjector Np Nb)
    (Q : grassmannTangentSpace γα × grassmannTangentSpace γβ) :
    ((uhfHessian h hh V η γα γβ Q).1 : Matrix (Fin Nb) (Fin Nb) ℂ) =
      commutator γα.1 (commutator Q.1.1 (uhfFockAlpha h V η γα.1 γβ.1)) +
        grassmannProj γα (η • (coulombMatrix V (Q.1.1 + Q.2.1) - exchangeMatrix V Q.1.1)) := by rfl

@[simp]
theorem coe_uhfHessian_snd {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα γβ : GrassmannProjector Np Nb)
    (Q : grassmannTangentSpace γα × grassmannTangentSpace γβ) :
    ((uhfHessian h hh V η γα γβ Q).2 : Matrix (Fin Nb) (Fin Nb) ℂ) =
      commutator γβ.1 (commutator Q.2.1 (uhfFockBeta h V η γα.1 γβ.1)) +
        grassmannProj γβ (η • (coulombMatrix V (Q.1.1 + Q.2.1) - exchangeMatrix V Q.2.1)) := by rfl

/-- Ambient UHF gradient extension `(Mα, Mβ) ↦ ([Mα, [Mα, Hα]], [Mβ, [Mβ, Hβ]])`. -/
def uhfGradExt {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ :=
  (commutator p.1 (commutator p.1 (uhfFockAlpha h V η p.1 p.2)),
   commutator p.2 (commutator p.2 (uhfFockBeta h V η p.1 p.2)))

theorem uhfGradExt_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfGradExt h V η p =
      (commutator p.1 (commutator p.1 (uhfFockAlpha h V η p.1 p.2)),
       commutator p.2 (commutator p.2 (uhfFockBeta h V η p.1 p.2))) := by rfl

private theorem hasFDerivAt_commutator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {a b : E → Matrix (Fin n) (Fin n) ℂ} {a' b' : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    {x : E} (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun y ↦ commutator (a y) (b y))
      ((commutatorCLMLeft (a x)).comp b' - (commutatorCLMLeft (b x)).comp a') x := by
  refine ((ha.mul' hb).sub (hb.mul' ha)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change (a x • b' + MulOpposite.op (b x) • a' - (b x • a' + MulOpposite.op (a x) • b')) v =
    commutator (a x) (b' v) - commutator (b x) (a' v)
  simp only [sub_apply, add_apply, smul_apply, op_smul_eq_mul, smul_eq_mul, commutator_def]
  abel

private def uhfFockAlphaLinCLM {Nb : ℕ} (V : TwoElectronIntegrals Nb) (η : ℝ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
         η • (coulombMatrix V (p.1 + p.2) - exchangeMatrix V p.1)
       map_add' := fun p q ↦ by
         simp only [Prod.fst_add, Prod.snd_add, coulombMatrix_add, exchangeMatrix_add]
         ext i j; simp; ring
       map_smul' := fun c p ↦ by
         simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, ← smul_add,
           coulombMatrix_real_smul, exchangeMatrix_real_smul, ← smul_sub]
         rw [smul_comm] } :
      (Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ) →ₗ[ℝ]
        Matrix (Fin Nb) (Fin Nb) ℂ)

private def uhfFockBetaLinCLM {Nb : ℕ} (V : TwoElectronIntegrals Nb) (η : ℝ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
         η • (coulombMatrix V (p.1 + p.2) - exchangeMatrix V p.2)
       map_add' := fun p q ↦ by
         simp only [Prod.fst_add, Prod.snd_add, coulombMatrix_add, exchangeMatrix_add]
         ext i j; simp; ring
       map_smul' := fun c p ↦ by
         simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, ← smul_add,
           coulombMatrix_real_smul, exchangeMatrix_real_smul, ← smul_sub]
         rw [smul_comm] } :
      (Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ) →ₗ[ℝ]
        Matrix (Fin Nb) (Fin Nb) ℂ)

private theorem differentiableAt_uhfGradExt {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ)
    (p₀ : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ) :
    DifferentiableAt ℝ (uhfGradExt h V η) p₀ := by
  have hHα : HasFDerivAt (fun p ↦ uhfFockAlpha h V η p.1 p.2)
      (uhfFockAlphaLinCLM V η) p₀ := by
    have heq : (fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
        uhfFockAlpha h V η p.1 p.2) = fun p ↦ h + uhfFockAlphaLinCLM V η p := rfl
    rw [heq]; exact (uhfFockAlphaLinCLM V η).hasFDerivAt.const_add h
  have hHβ : HasFDerivAt (fun p ↦ uhfFockBeta h V η p.1 p.2)
      (uhfFockBetaLinCLM V η) p₀ := by
    have heq : (fun p : Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ ↦
        uhfFockBeta h V η p.1 p.2) = fun p ↦ h + uhfFockBetaLinCLM V η p := rfl
    rw [heq]; exact (uhfFockBetaLinCLM V η).hasFDerivAt.const_add h
  have hc₁ := hasFDerivAt_commutator ((frobFst Nb).hasFDerivAt (x := p₀)) hHα
  have hc₂ := hasFDerivAt_commutator ((frobFst Nb).hasFDerivAt (x := p₀)) hc₁
  have hd₁ := hasFDerivAt_commutator ((frobSnd Nb).hasFDerivAt (x := p₀)) hHβ
  have hd₂ := hasFDerivAt_commutator ((frobSnd Nb).hasFDerivAt (x := p₀)) hd₁
  exact (hc₂.prodMk hd₂).differentiableAt

private def uhfHessianAmbientCLM {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα γβ : GrassmannProjector Np Nb) :=
  let commRight (A : Matrix (Fin Nb) (Fin Nb) ℂ) :
      Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
    { toFun := fun M ↦ commutator M A
      map_add' := fun M N ↦ commutator_add_left M N A
      map_smul' := fun c M ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), commutator_smul_left,
          ← RCLike.real_smul_eq_coe_smul (K := ℂ)] }
  let Lα := (commutatorCLMLeft γα.1).toLinearMap.comp
      ((commRight (uhfFockAlpha h V η γα.1 γβ.1)).comp (frobFst Nb).toLinearMap) +
    (commutatorCLMLeft γα.1).toLinearMap.comp
      ((commutatorCLMLeft γα.1).toLinearMap.comp (uhfFockAlphaLinCLM V η).toLinearMap)
  let Lβ := (commutatorCLMLeft γβ.1).toLinearMap.comp
      ((commRight (uhfFockBeta h V η γα.1 γβ.1)).comp (frobSnd Nb).toLinearMap) +
    (commutatorCLMLeft γβ.1).toLinearMap.comp
      ((commutatorCLMLeft γβ.1).toLinearMap.comp (uhfFockBetaLinCLM V η).toLinearMap)
  LinearMap.toContinuousLinearMap (Lα.prod Lβ)

@[simp]
private theorem uhfHessianAmbientCLM_apply {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα γβ : GrassmannProjector Np Nb)
    (Mα Mβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfHessianAmbientCLM h V η γα γβ (Mα, Mβ) =
      (commutator γα.1 (commutator Mα (uhfFockAlpha h V η γα.1 γβ.1)) +
        grassmannProj γα (η • (coulombMatrix V (Mα + Mβ) - exchangeMatrix V Mα)),
       commutator γβ.1 (commutator Mβ (uhfFockBeta h V η γα.1 γβ.1)) +
        grassmannProj γβ (η • (coulombMatrix V (Mα + Mβ) - exchangeMatrix V Mβ))) := by
  simp only [uhfHessianAmbientCLM, grassmannProj_eq_commutator]
  rfl

private theorem hasFDerivAt_uhfGradExt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Np Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα γβ : GrassmannProjector Np Nb)
    (hcritα : commutator (uhfFockAlpha h V η γα.1 γβ.1) γα.1 = 0)
    (hcritβ : commutator (uhfFockBeta h V η γα.1 γβ.1) γβ.1 = 0)
    {p : E → Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ} {Dp}
    {x₀ : E} (hp0 : p x₀ = (γα.1, γβ.1)) (hp : HasFDerivAt p Dp x₀) :
    HasFDerivAt (fun x ↦ uhfGradExt h V η (p x))
      ((uhfHessianAmbientCLM h V η γα γβ).comp Dp) x₀ := by
  let Dp₁ := (frobFst Nb).comp Dp
  let Dp₂ := (frobSnd Nb).comp Dp
  have hp₁ : HasFDerivAt (fun x ↦ (p x).1) Dp₁ x₀ :=
    (frobFst Nb).hasFDerivAt.comp x₀ hp
  have hp₂ : HasFDerivAt (fun x ↦ (p x).2) Dp₂ x₀ :=
    (frobSnd Nb).hasFDerivAt.comp x₀ hp
  have hHα_deriv : HasFDerivAt (fun x ↦ uhfFockAlpha h V η (p x).1 (p x).2)
      ((uhfFockAlphaLinCLM V η).comp Dp) x₀ := by
    have heq : (fun x ↦ uhfFockAlpha h V η (p x).1 (p x).2) =
        fun x ↦ h + uhfFockAlphaLinCLM V η (p x) := rfl
    rw [heq]; exact ((uhfFockAlphaLinCLM V η).hasFDerivAt.comp x₀ hp).const_add h
  have hHβ_deriv : HasFDerivAt (fun x ↦ uhfFockBeta h V η (p x).1 (p x).2)
      ((uhfFockBetaLinCLM V η).comp Dp) x₀ := by
    have heq : (fun x ↦ uhfFockBeta h V η (p x).1 (p x).2) =
        fun x ↦ h + uhfFockBetaLinCLM V η (p x) := rfl
    rw [heq]; exact ((uhfFockBetaLinCLM V η).hasFDerivAt.comp x₀ hp).const_add h
  have hc₁ := hasFDerivAt_commutator hp₁ hHα_deriv
  have hc₂ := hasFDerivAt_commutator hp₁ hc₁
  have hd₁ := hasFDerivAt_commutator hp₂ hHβ_deriv
  have hd₂ := hasFDerivAt_commutator hp₂ hd₁
  have hcα' : commutator γα.1 (uhfFockAlpha h V η γα.1 γβ.1) = 0 := by
    rw [commutator_skew, hcritα, neg_zero]
  have hcβ' : commutator γβ.1 (uhfFockBeta h V η γα.1 γβ.1) = 0 := by
    rw [commutator_skew, hcritβ, neg_zero]
  have hp₁0 : (p x₀).1 = γα.1 := congrArg Prod.fst hp0
  have hp₂0 : (p x₀).2 = γβ.1 := congrArg Prod.snd hp0
  refine (hc₂.prodMk hd₂).congr_fderiv (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_)
  · change (commutator (p x₀).1
        (commutator (p x₀).1 (uhfFockAlphaLinCLM V η (Dp v)) -
          commutator (uhfFockAlpha h V η (p x₀).1 (p x₀).2) (Dp₁ v)) -
      commutator (commutator (p x₀).1 (uhfFockAlpha h V η (p x₀).1 (p x₀).2)) (Dp₁ v)) =
      (uhfHessianAmbientCLM h V η γα γβ (Dp v)).1
    rw [hp₁0, hp₂0, hcα', zero_commutator, sub_zero, uhfHessianAmbientCLM_apply]
    dsimp only
    rw [grassmannProj_eq_commutator, sub_eq_add_neg, commutator_add_right,
      ← commutator_skew (Dp₁ v) (uhfFockAlpha h V η γα.1 γβ.1), add_comm]
    rfl
  · change (commutator (p x₀).2
        (commutator (p x₀).2 (uhfFockBetaLinCLM V η (Dp v)) -
          commutator (uhfFockBeta h V η (p x₀).1 (p x₀).2) (Dp₂ v)) -
      commutator (commutator (p x₀).2 (uhfFockBeta h V η (p x₀).1 (p x₀).2)) (Dp₂ v)) =
      (uhfHessianAmbientCLM h V η γα γβ (Dp v)).2
    rw [hp₁0, hp₂0, hcβ', zero_commutator, sub_zero, uhfHessianAmbientCLM_apply]
    dsimp only
    rw [grassmannProj_eq_commutator, sub_eq_add_neg, commutator_add_right,
      ← commutator_skew (Dp₂ v) (uhfFockBeta h V η γα.1 γβ.1), add_comm]
    rfl

private theorem grassmannProj_add {r n : ℕ} (γ : GrassmannProjector r n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    grassmannProj γ (A + B) = grassmannProj γ A + grassmannProj γ B := by
  simp only [grassmannProj_def, Matrix.mul_add, Matrix.add_mul]; abel

/-- At any UHF critical point, the Riemannian Hessian agrees with the projected ambient
Fréchet derivative of `uhfGradExt h V η`. -/
theorem uhfHessian_eq_grassmannProj_fderiv {Np Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (γα γβ : GrassmannProjector Np Nb)
    (hcritα : commutator (uhfFockAlpha h V η γα.1 γβ.1) γα.1 = 0)
    (hcritβ : commutator (uhfFockBeta h V η γα.1 γβ.1) γβ.1 = 0)
    (Q : grassmannTangentSpace γα × grassmannTangentSpace γβ) :
    (grassmannProj γα (fderiv ℝ (uhfGradExt h V η) (γα.1, γβ.1) (Q.1.1, Q.2.1)).1,
     grassmannProj γβ (fderiv ℝ (uhfGradExt h V η) (γα.1, γβ.1) (Q.1.1, Q.2.1)).2) =
      ((uhfHessian h hh V η γα γβ Q).1.1, (uhfHessian h hh V η γα γβ Q).2.1) := by
  let inc :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun v : grassmannTangentSpace γα × grassmannTangentSpace γβ ↦ (v.1.1, v.2.1)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        (grassmannTangentSpace γα × grassmannTangentSpace γβ) →ₗ[ℝ]
          (Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ))
  let p : (grassmannTangentSpace γα × grassmannTangentSpace γβ) →
      Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ :=
    fun v ↦ (γα.1, γβ.1) + inc v
  have hp : HasFDerivAt p inc (0, 0) :=
    (inc.hasFDerivAt (x := (0, 0))).const_add (γα.1, γβ.1)
  have hp0 : p (0, 0) = (γα.1, γβ.1) := by
    change (γα.1, γβ.1) + ((0 : grassmannTangentSpace γα).1, (0 : grassmannTangentSpace γβ).1) =
      (γα.1, γβ.1)
    simp
  have hcomp := hasFDerivAt_uhfGradExt_comp V η γα γβ hcritα hcritβ hp0 hp
  have hdiff : DifferentiableAt ℝ (uhfGradExt h V η) (p (0, 0)) := by
    rw [hp0]; exact differentiableAt_uhfGradExt h V η (γα.1, γβ.1)
  have hchain := hdiff.hasFDerivAt.comp (0, 0) hp
  rw [hp0] at hchain
  have heq := congrArg (fun L ↦ L Q) (hchain.unique hcomp)
  change (fderiv ℝ (uhfGradExt h V η) (γα.1, γβ.1)) (Q.1.1, Q.2.1) =
    uhfHessianAmbientCLM h V η γα γβ (Q.1.1, Q.2.1) at heq
  rw [heq, uhfHessianAmbientCLM_apply, coe_uhfHessian_fst, coe_uhfHessian_snd]
  have hr1 : commutator γα.1 (commutator Q.1.1 (uhfFockAlpha h V η γα.1 γβ.1)) ∈
      grassmannTangentSpace γα :=
    commutator_commutator_mem γα (uhfFockAlpha_isHermitian hh V η γα.isHermitian γβ.isHermitian)
      Q.1
  have hr2 : commutator γβ.1 (commutator Q.2.1 (uhfFockBeta h V η γα.1 γβ.1)) ∈
      grassmannTangentSpace γβ :=
    commutator_commutator_mem γβ (uhfFockBeta_isHermitian hh V η γα.isHermitian γβ.isHermitian)
      Q.2
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [grassmannProj_add, grassmannProj_eq_self_of_mem _ hr1, grassmannProj_idempotent]
  · rw [grassmannProj_add, grassmannProj_eq_self_of_mem _ hr2, grassmannProj_idempotent]

end UHFFockAndHessian

end Papers.arxiv_2506_16420
