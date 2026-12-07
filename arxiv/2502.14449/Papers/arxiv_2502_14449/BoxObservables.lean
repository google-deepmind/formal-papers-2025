module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Helling, "Bohmian Mechanics fails
   to compute multi-time correlations", arXiv:2502.14449 (v2), https://arxiv.org/abs/2502.14449v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2502_14449.BoxSystem
public import Papers.arxiv_2502_14449.StageAndQubitGHZ
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Particle-in-a-Box Observables and Heisenberg Evolution (`arXiv:2502.14449v2`)

Section 3 (`GHZbohm.tex`, L326–381, L744–749) unitary Schrödinger time evolution
`dirichletEvolution` / `boxEvolution`, 1D Dirichlet PDE compatibility with
`IsClassicalSchrodingerSolution`, position-sign observable `sigmaOp`, Heisenberg observables
`sigmaAtWith` / `sigmaAt`,
the two-level subspace matrix `heisenbergSubspaceMatrix`, subspace leakage
and non-unitarity (`L744–749`), and full-space non-commutativity of `σ_0` and `σ_{π m / 3}`,
proved under standard Lean axioms.

## Main declarations

* `dirichletEvolution`, `boxEvolution`, `dirichletTwoLevelWavefun`,
  `isClassicalSchrodingerSolution_dirichletTwoLevelWavefun`, `toLp_dirichletTwoLevelWavefun`:
  unitary Schrödinger evolution and 1D Dirichlet PDE bridge.
* `sigmaFun`, `sigmaOp`, `isSelfAdjoint_sigmaOp`, `sigmaOp_comp_sigmaOp`,
  `inner_groundState_sigmaOp_groundState`, `inner_excitedState_sigmaOp_excitedState`,
  `inner_groundState_sigmaOp_excitedState`: position-sign operator and matrix elements.
* `sigmaAtWith`, `sigmaAt`, `heisenbergSubspaceMatrix`, `heisenbergSubspaceMatrix_eq`,
  `heisenbergSubspaceMatrix_not_commute`, `heisenbergSubspaceMatrix_not_unitary`,
  `sigmaOp_groundState_not_mem_span`, `sigmaAtWith_zero_not_commute`: Heisenberg evolution, 2D
  sector restriction, subspace non-unitarity, and full-space non-commutativity.

## Source correspondence

* `GHZbohm.tex` (`arXiv:2502.14449v2`, Section 3, L326–381, Appendix L744–749):
  `\label{sigmaex}`, and `L744–749`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_14449

open MeasureTheory PaperLib.Analysis.PDE TauCeti.PDE
open scoped InnerProductSpace ENNReal lp

/-! ### Unitary Schrödinger time evolution -/

private lemma memℓp_phase_mul (θ : ℕ+ → ℝ) (f : ℓ²(ℕ+, ℂ)) :
    Memℓp (fun n ↦ Complex.exp (Complex.I * (θ n : ℂ)) * f n) 2 := by
  refine (lp.memℓp f).mono' (fun n ↦ ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_phase_mul (θ : ℕ+ → ℝ) (f : ℓ²(ℕ+, ℂ)) :
    ‖(⟨fun n ↦ Complex.exp (Complex.I * (θ n : ℂ)) * f n, memℓp_phase_mul θ f⟩ :
        ℓ²(ℕ+, ℂ))‖ = ‖f‖ := by
  have h12 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h12, lp.norm_eq_tsum_rpow h12]
  congr 1
  refine tsum_congr fun n ↦ ?_
  change ‖Complex.exp (Complex.I * (θ n : ℂ)) * f n‖ ^ (2 : ℝ≥0∞).toReal =
    ‖f n‖ ^ (2 : ℝ≥0∞).toReal
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Unitary Schrödinger time evolution `U_m(t) = exp(i H_m t)` on `BoxHilbert` for mass `m`. -/
def dirichletEvolution (m t : ℝ) : BoxHilbert ≃ₗᵢ[ℂ] BoxHilbert :=
  let phase : ℓ²(ℕ+, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℕ+, ℂ) :=
    { toFun := fun f ↦
        ⟨fun n ↦ Complex.exp (Complex.I * ((dirichletEnergy m n * t : ℝ) : ℂ)) * f n,
          memℓp_phase_mul _ f⟩
      invFun := fun f ↦
        ⟨fun n ↦ Complex.exp (Complex.I * ((-(dirichletEnergy m n * t) : ℝ) : ℂ)) * f n,
          memℓp_phase_mul _ f⟩
      left_inv := fun f ↦ by
        ext n
        change Complex.exp (Complex.I * ((-(dirichletEnergy m n * t) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((dirichletEnergy m n * t : ℝ) : ℂ)) * f n) = f n
        rw [← mul_assoc, ← Complex.exp_add, ← mul_add]
        push_cast; simp
      right_inv := fun f ↦ by
        ext n
        change Complex.exp (Complex.I * ((dirichletEnergy m n * t : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((-(dirichletEnergy m n * t) : ℝ) : ℂ)) * f n) = f n
        rw [← mul_assoc, ← Complex.exp_add, ← mul_add]
        push_cast; simp
      map_add' := fun f g ↦ by
        ext n
        change Complex.exp _ * (f n + g n) = Complex.exp _ * f n + Complex.exp _ * g n; ring
      map_smul' := fun c f ↦ by
        ext n; change Complex.exp _ * (c * f n) = c * (Complex.exp _ * f n); ring
      norm_map' := fun f ↦ norm_phase_mul _ f }
  dirichletBoxBasis.repr.trans (phase.trans dirichletBoxBasis.repr.symm)

/-- Spectral representation of `dirichletEvolution m t` in `dirichletBoxBasis`. -/
theorem dirichletEvolution_repr_apply (m t : ℝ) (ψ : BoxHilbert) (n : ℕ+) :
    dirichletBoxBasis.repr (dirichletEvolution m t ψ) n =
      Complex.exp (Complex.I * ((dirichletEnergy m n * t : ℝ) : ℂ)) *
        dirichletBoxBasis.repr ψ n := by
  rw [dirichletEvolution]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Unitary Schrödinger time evolution `U(t) = exp(i H t)` on `BoxHilbert` at mass `m = 1/2`. -/
def boxEvolution (t : ℝ) : BoxHilbert ≃ₗᵢ[ℂ] BoxHilbert := dirichletEvolution (1 / 2) t

/-- Definitional expansion of `boxEvolution`. -/
theorem boxEvolution_def (t : ℝ) : boxEvolution t = dirichletEvolution (1 / 2) t := by rfl

/-- `dirichletEvolution m 0` is the identity isometry on `BoxHilbert`. -/
@[simp]
theorem dirichletEvolution_zero (m : ℝ) :
    dirichletEvolution m 0 = LinearIsometryEquiv.refl ℂ BoxHilbert := by
  refine LinearIsometryEquiv.ext fun ψ ↦ dirichletBoxBasis.repr.injective ?_
  ext n; simp [dirichletEvolution_repr_apply]

/-- Group composition law for `dirichletEvolution`. -/
theorem dirichletEvolution_add (m t₁ t₂ : ℝ) :
    dirichletEvolution m (t₁ + t₂) =
      (dirichletEvolution m t₁).trans (dirichletEvolution m t₂) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ dirichletBoxBasis.repr.injective ?_
  ext n
  simp only [LinearIsometryEquiv.trans_apply, dirichletEvolution_repr_apply]
  push_cast [mul_add]; rw [Complex.exp_add]; ring

/-- Applied group composition law for `dirichletEvolution`. -/
theorem dirichletEvolution_add_apply (m t₁ t₂ : ℝ) (ψ : BoxHilbert) :
    dirichletEvolution m (t₁ + t₂) ψ = dirichletEvolution m t₂ (dirichletEvolution m t₁ ψ) := by
  rw [dirichletEvolution_add, LinearIsometryEquiv.trans_apply]

/-- Inverse of `dirichletEvolution m t` equals time reversal `dirichletEvolution m (-t)`. -/
@[simp]
theorem dirichletEvolution_symm (m t : ℝ) :
    (dirichletEvolution m t).symm = dirichletEvolution m (-t) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine dirichletBoxBasis.repr.injective ?_
  ext n
  simp only [dirichletEvolution_repr_apply]
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : Complex.I * ((dirichletEnergy m n * t : ℝ) : ℂ) +
      Complex.I * ((dirichletEnergy m n * -t : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]

/-- `boxEvolution 0` is the identity isometry on `BoxHilbert`. -/
@[simp]
theorem boxEvolution_zero : boxEvolution 0 = LinearIsometryEquiv.refl ℂ BoxHilbert :=
  dirichletEvolution_zero (1 / 2)

/-- Group composition law for `boxEvolution`. -/
theorem boxEvolution_add (t₁ t₂ : ℝ) :
    boxEvolution (t₁ + t₂) = (boxEvolution t₁).trans (boxEvolution t₂) :=
  dirichletEvolution_add (1 / 2) t₁ t₂

/-- Applied group composition law for `boxEvolution`. -/
theorem boxEvolution_add_apply (t₁ t₂ : ℝ) (ψ : BoxHilbert) :
    boxEvolution (t₁ + t₂) ψ = boxEvolution t₂ (boxEvolution t₁ ψ) :=
  dirichletEvolution_add_apply (1 / 2) t₁ t₂ ψ

/-- Inverse of `boxEvolution t` equals `boxEvolution (-t)`. -/
@[simp]
theorem boxEvolution_symm (t : ℝ) : (boxEvolution t).symm = boxEvolution (-t) :=
  dirichletEvolution_symm (1 / 2) t

/-- Action of `dirichletEvolution m t` on an eigenmode `dirichletMode n`. -/
theorem dirichletEvolution_dirichletMode (m t : ℝ) (n : ℕ+) :
    dirichletEvolution m t (dirichletMode n) =
      Complex.exp (Complex.I * ((dirichletEnergy m n * t : ℝ) : ℂ)) • dirichletMode n := by
  classical
  apply dirichletBoxBasis.repr.injective; ext k
  simp only [dirichletEvolution_repr_apply, map_smul, ← coe_dirichletBoxBasis,
    dirichletBoxBasis.repr_self, lp.single_apply]
  by_cases hkn : n = k
  · subst hkn; simp
  · simp [hkn]

/-- Action of `boxEvolution t` on the ground state `|g⟩`. -/
theorem boxEvolution_groundState (t : ℝ) :
    boxEvolution t groundState = Complex.exp (Complex.I * (t : ℂ)) • groundState := by
  rw [boxEvolution_def, groundState_def, dirichletEvolution_dirichletMode,
    dirichletEnergy_half_one, one_mul]

/-- Action of `boxEvolution t` on the excited state `|e⟩`. -/
theorem boxEvolution_excitedState (t : ℝ) :
    boxEvolution t excitedState =
      Complex.exp (Complex.I * ((4 : ℝ) * t : ℂ)) • excitedState := by
  rw [boxEvolution_def, excitedState_def, dirichletEvolution_dirichletMode,
    dirichletEnergy_half_two]
  push_cast; rfl

/-! ### 1D Dirichlet two-level PDE bridge -/

/-- Time-dependent two-level Dirichlet wavefunction `c₁ e^{-i E₁ t} g(x) + c₂ e^{-i E₂ t} e(x)` on
`EuclideanSpace ℝ (Fin 1)`. -/
def dirichletTwoLevelWavefun (m : ℝ) (c₁ c₂ : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  c₁ * Complex.exp (-Complex.I * ((dirichletEnergy m 1 * t : ℝ) : ℂ)) * groundWavefun (x 0) +
    c₂ * Complex.exp (-Complex.I * ((dirichletEnergy m 2 * t : ℝ) : ℂ)) * excitedWavefun (x 0)

/-- Definitional expansion of `dirichletTwoLevelWavefun`. -/
theorem dirichletTwoLevelWavefun_def (m : ℝ) (c₁ c₂ : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : dirichletTwoLevelWavefun m c₁ c₂ t x =
      c₁ * Complex.exp (-Complex.I * ((dirichletEnergy m 1 * t : ℝ) : ℂ)) * groundWavefun (x 0) +
        c₂ * Complex.exp (-Complex.I * ((dirichletEnergy m 2 * t : ℝ) : ℂ)) *
          excitedWavefun (x 0) := by
  rfl

/-- Pointwise evaluation of `dirichletTwoLevelWavefun`. -/
@[simp]
theorem dirichletTwoLevelWavefun_apply (m : ℝ) (c₁ c₂ : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : dirichletTwoLevelWavefun m c₁ c₂ t x =
      c₁ * Complex.exp (-Complex.I * ((dirichletEnergy m 1 * t : ℝ) : ℂ)) * groundWavefun (x 0) +
        c₂ * Complex.exp (-Complex.I * ((dirichletEnergy m 2 * t : ℝ) : ℂ)) *
          excitedWavefun (x 0) := by
  rfl

/-- At `t = 0`, `dirichletTwoLevelWavefun` reduces to `c₁ g(x₀) + c₂ e(x₀)`. -/
theorem dirichletTwoLevelWavefun_zero (m : ℝ) (c₁ c₂ : ℂ) (x : EuclideanSpace ℝ (Fin 1)) :
    dirichletTwoLevelWavefun m c₁ c₂ 0 x =
      c₁ * groundWavefun (x 0) + c₂ * excitedWavefun (x 0) := by
  simp

/-- Dirichlet boundary condition at `x₀ = ±π/2` for `dirichletTwoLevelWavefun`. -/
theorem dirichletTwoLevelWavefun_boundary (m : ℝ) (c₁ c₂ : ℂ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = Real.pi / 2 ∨ x 0 = -Real.pi / 2) :
    dirichletTwoLevelWavefun m c₁ c₂ t x = 0 := by
  rcases hx with hx | hx
  · rw [dirichletTwoLevelWavefun_apply, hx, groundWavefun_pi_div_two, excitedWavefun_pi_div_two]
    simp
  · rw [dirichletTwoLevelWavefun_apply, hx, groundWavefun_neg_pi_div_two,
      excitedWavefun_neg_pi_div_two]
    simp

private lemma partialDeriv_fin1_eq_deriv {f : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x = deriv f (x 0) := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0))
      ((fderiv ℝ f (x 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap)
      x :=
    hf.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  rw [partialDeriv_apply, hfd.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (x 0) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0) = deriv f (x 0)
  simp

private lemma partialDeriv_fin1_const_mul {c : ℂ} {f : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : ContDiff ℝ 2 f) :
    partialDeriv 0 (partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ c * f (y 0))) x =
      c * deriv^[2] f (x 0) := by
  have h1 : ∀ y : EuclideanSpace ℝ (Fin 1),
      partialDeriv 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ c * f (z 0)) y =
        c * deriv f (y 0) := fun y ↦ by
    have hdf : DifferentiableAt ℝ (fun r ↦ c * f r) (y 0) :=
      (hf.differentiable (by norm_num) (y 0)).const_mul c
    rw [partialDeriv_fin1_eq_deriv hdf]
    exact deriv_const_mul c (hf.differentiable (by norm_num) (y 0))
  have hfn : partialDeriv 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ c * f (z 0)) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ c * deriv f (y 0) := funext h1
  rw [hfn]
  have hd1 : DifferentiableAt ℝ (deriv f) (x 0) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num) (x 0)
  rw [partialDeriv_fin1_eq_deriv (hd1.const_mul c), deriv_const_mul c hd1]
  rfl

/-- `dirichletTwoLevelWavefun` is a classical 1D Schrödinger solution for mass `m` and `V = 0`. -/
theorem isClassicalSchrodingerSolution_dirichletTwoLevelWavefun {m : ℝ} (hm : m ≠ 0)
    (c₁ c₂ : ℂ) :
    IsClassicalSchrodingerSolution (fun _ ↦ m) (fun _ ↦ 0) Set.univ Set.univ
      (dirichletTwoLevelWavefun m c₁ c₂) := by
  rw [isClassicalSchrodingerSolution_iff]
  intro t _ x _
  let α₁ : ℝ → ℂ := fun s ↦ c₁ * Complex.exp (-Complex.I * ((dirichletEnergy m 1 * s : ℝ) : ℂ))
  let α₂ : ℝ → ℂ := fun s ↦ c₂ * Complex.exp (-Complex.I * ((dirichletEnergy m 2 * s : ℝ) : ℂ))
  have hα₁ : HasDerivAt α₁ ((-Complex.I * (dirichletEnergy m 1 : ℂ)) * α₁ t) t := by
    have hr : HasDerivAt (fun s : ℝ ↦ ((dirichletEnergy m 1 * s : ℝ) : ℂ))
        ((dirichletEnergy m 1 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul (dirichletEnergy m 1)).ofReal_comp
    have hc := (hr.const_mul (-Complex.I)).cexp.const_mul c₁
    simpa only [α₁, Function.comp_def, mul_comm (α₁ t)] using
      (hc.congr_deriv (by ring))
  have hα₂ : HasDerivAt α₂ ((-Complex.I * (dirichletEnergy m 2 : ℂ)) * α₂ t) t := by
    have hr : HasDerivAt (fun s : ℝ ↦ ((dirichletEnergy m 2 * s : ℝ) : ℂ))
        ((dirichletEnergy m 2 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul (dirichletEnergy m 2)).ofReal_comp
    have hc := (hr.const_mul (-Complex.I)).cexp.const_mul c₂
    simpa only [α₂, Function.comp_def, mul_comm (α₂ t)] using
      (hc.congr_deriv (by ring))
  have hcd_g : ContDiff ℝ 2 groundWavefun := by
    rw [← dirichletWavefun_one]; exact contDiff_dirichletWavefun 1
  have hcd_e : ContDiff ℝ 2 excitedWavefun := by
    rw [← dirichletWavefun_two]; exact contDiff_dirichletWavefun 2
  have hproj : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hcd : ContDiffAt ℝ 2 (dirichletTwoLevelWavefun m c₁ c₂ t) x :=
    ((contDiff_const.mul (hcd_g.comp hproj)).add
      (contDiff_const.mul (hcd_e.comp hproj))).contDiffAt
  refine ⟨?_, hcd⟩
  have hdt : HasDerivWithinAt (fun s ↦ dirichletTwoLevelWavefun m c₁ c₂ s x)
      (((-Complex.I * (dirichletEnergy m 1 : ℂ)) * α₁ t) * groundWavefun (x 0) +
        ((-Complex.I * (dirichletEnergy m 2 : ℂ)) * α₂ t) * excitedWavefun (x 0))
      Set.univ t :=
    ((hα₁.mul_const (groundWavefun (x 0))).add
      (hα₂.mul_const (excitedWavefun (x 0)))).hasDerivWithinAt
  have hpd_add : partialDeriv 0 (partialDeriv 0 (dirichletTwoLevelWavefun m c₁ c₂ t)) x =
      α₁ t * deriv^[2] groundWavefun (x 0) + α₂ t * deriv^[2] excitedWavefun (x 0) := by
    have hg_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦
        α₁ t * groundWavefun (z 0)) := contDiff_const.mul (hcd_g.comp hproj)
    have he_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦
        α₂ t * excitedWavefun (z 0)) := contDiff_const.mul (hcd_e.comp hproj)
    have hdiff1 : ∀ y : EuclideanSpace ℝ (Fin 1),
        partialDeriv 0 (dirichletTwoLevelWavefun m c₁ c₂ t) y =
          partialDeriv 0 (fun z ↦ α₁ t * groundWavefun (z 0)) y +
          partialDeriv 0 (fun z ↦ α₂ t * excitedWavefun (z 0)) y := fun y ↦
      partialDeriv_add 0 (hg_cd.differentiable (by norm_num) y)
        (he_cd.differentiable (by norm_num) y)
    have hfn : partialDeriv 0 (dirichletTwoLevelWavefun m c₁ c₂ t) =
        fun y ↦ partialDeriv 0 (fun z ↦ α₁ t * groundWavefun (z 0)) y +
          partialDeriv 0 (fun z ↦ α₂ t * excitedWavefun (z 0)) y := funext hdiff1
    have hpd_g_diff : DifferentiableAt ℝ
        (partialDeriv 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ α₁ t * groundWavefun (z 0))) x :=
      ((hg_cd.partialDeriv (m := 1) (by norm_num) 0).differentiable (by norm_num)) x
    have hpd_e_diff : DifferentiableAt ℝ
        (partialDeriv 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ α₂ t * excitedWavefun (z 0))) x :=
      ((he_cd.partialDeriv (m := 1) (by norm_num) 0).differentiable (by norm_num)) x
    rw [hfn, partialDeriv_add 0 hpd_g_diff hpd_e_diff,
      partialDeriv_fin1_const_mul hcd_g, partialDeriv_fin1_const_mul hcd_e]
  have hrhs : (-Complex.I) * (-∑ i : Fin 1, ((1 / (2 * m) : ℝ) : ℂ) *
        partialDeriv i (partialDeriv i (dirichletTwoLevelWavefun m c₁ c₂ t)) x +
      ((0 : ℝ) : ℂ) * dirichletTwoLevelWavefun m c₁ c₂ t x) =
      ((-Complex.I * (dirichletEnergy m 1 : ℂ)) * α₁ t) * groundWavefun (x 0) +
        ((-Complex.I * (dirichletEnergy m 2 : ℂ)) * α₂ t) * excitedWavefun (x 0) := by
    rw [Fin.sum_univ_one, hpd_add, Complex.ofReal_zero, zero_mul, add_zero]
    have hg2 := second_deriv_groundWavefun (x 0)
    have he2 := second_deriv_excitedWavefun (x 0)
    have hg_eq : deriv^[2] groundWavefun (x 0) = -groundWavefun (x 0) := by
      rw [← neg_neg (deriv^[2] groundWavefun (x 0)), hg2]
    have he_eq : deriv^[2] excitedWavefun (x 0) = -((4 : ℂ) * excitedWavefun (x 0)) := by
      rw [← neg_neg (deriv^[2] excitedWavefun (x 0)), he2]
    rw [hg_eq, he_eq]
    simp only [dirichletEnergy_apply, PNat.val_ofNat, Nat.cast_ofNat]
    push_cast; field_simp [hm]; ring
  rwa [hrhs]

/-- Embedding of `dirichletTwoLevelWavefun` into `BoxHilbert` matches
`dirichletEvolution m (-t) (c₁ • groundState + c₂ • excitedState)`. -/
theorem toLp_dirichletTwoLevelWavefun (m : ℝ) (c₁ c₂ : ℂ) (t : ℝ)
    (hmem : MemLp (fun x : ℝ ↦
      dirichletTwoLevelWavefun m c₁ c₂ t ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ x)))
      2 boxMeasure) :
    hmem.toLp (fun x : ℝ ↦
      dirichletTwoLevelWavefun m c₁ c₂ t ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ x))) =
      dirichletEvolution m (-t) (c₁ • groundState + c₂ • excitedState) := by
  let a₁ : ℂ := c₁ * Complex.exp (Complex.I * ((dirichletEnergy m 1 * -t : ℝ) : ℂ))
  let a₂ : ℂ := c₂ * Complex.exp (Complex.I * ((dirichletEnergy m 2 * -t : ℝ) : ℂ))
  have hrhs : dirichletEvolution m (-t) (c₁ • groundState + c₂ • excitedState) =
      a₁ • groundState + a₂ • excitedState := by
    rw [map_add, map_smul, map_smul, groundState_def, excitedState_def,
      dirichletEvolution_dirichletMode, dirichletEvolution_dirichletMode,
      ← groundState_def, ← excitedState_def, smul_smul, smul_smul]
  rw [hrhs, groundState_eq_toLp, excitedState_eq_toLp]
  refine Lp.ext ?_
  have h1 := memLp_groundWavefun.coeFn_toLp
  have h2 := memLp_excitedWavefun.coeFn_toLp
  have h1s := ((memLp_groundWavefun.const_smul a₁)).coeFn_toLp
  have h2s := ((memLp_excitedWavefun.const_smul a₂)).coeFn_toLp
  filter_upwards [hmem.coeFn_toLp,
    Lp.coeFn_add (a₁ • memLp_groundWavefun.toLp groundWavefun)
      (a₂ • memLp_excitedWavefun.toLp excitedWavefun),
    Lp.coeFn_smul a₁ (memLp_groundWavefun.toLp groundWavefun),
    Lp.coeFn_smul a₂ (memLp_excitedWavefun.toLp excitedWavefun), h1, h2]
    with x hx hadd hs1 hs2 hg he
  rw [hx, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hg, he, smul_eq_mul,
    smul_eq_mul, dirichletTwoLevelWavefun_apply]
  change c₁ * Complex.exp (-Complex.I * ((dirichletEnergy m 1 * t : ℝ) : ℂ)) * groundWavefun x +
      c₂ * Complex.exp (-Complex.I * ((dirichletEnergy m 2 * t : ℝ) : ℂ)) * excitedWavefun x =
    a₁ * groundWavefun x + a₂ * excitedWavefun x
  simp only [a₁, a₂, Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf

/-! ### Position sign observable `σ` and matrix elements -/

/-- The position-sign function `σ(x) = sgn(x)` valued in `ℂ`. -/
def sigmaFun (x : ℝ) : ℂ := ((Real.sign x : ℝ) : ℂ)

/-- Definitional expansion of `sigmaFun`. -/
theorem sigmaFun_def : sigmaFun = fun x : ℝ ↦ ((Real.sign x : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `sigmaFun`. -/
@[simp]
theorem sigmaFun_apply (x : ℝ) : sigmaFun x = ((Real.sign x : ℝ) : ℂ) := by rfl

private lemma measurable_sigmaFun : Measurable sigmaFun := by
  have hfun : sigmaFun =
      fun x : ℝ ↦ if x < 0 then (-1 : ℂ) else if 0 < x then (1 : ℂ) else 0 := by
    ext x; simp [sigmaFun, Real.sign]; split_ifs <;> simp
  rw [hfun]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma norm_sigmaFun_le (x : ℝ) : ‖sigmaFun x‖ ≤ 1 := by
  rw [sigmaFun_apply, Complex.norm_real]
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma sigmaFun_mul_self_ae :
    (fun x : ℝ ↦ sigmaFun x * sigmaFun x) =ᵐ[boxMeasure] fun _ ↦ (1 : ℂ) := by
  rw [boxMeasure_def]
  refine ae_restrict_of_ae ?_
  filter_upwards [mem_ae_iff.mpr (by simp : volume (({(0 : ℝ)} : Set ℝ)ᶜ)ᶜ = 0)] with x hx
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [sigmaFun_apply, h]

private lemma memLp_sigmaFun_mul (ψ : BoxHilbert) :
    MemLp (fun x ↦ sigmaFun x * ψ x) 2 boxMeasure := by
  refine (Lp.memLp ψ).norm.mono'
    (measurable_sigmaFun.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_sigmaFun_le x)

/-- The position-sign multiplication operator `σ` on `BoxHilbert`. -/
def sigmaOp : BoxHilbert →L[ℂ] BoxHilbert :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (memLp_sigmaFun_mul ψ).toLp (fun x ↦ sigmaFun x * ψ x)
      map_add' := fun φ ψ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_sigmaFun_mul (φ + ψ)).coeFn_toLp,
          (memLp_sigmaFun_mul φ).coeFn_toLp, (memLp_sigmaFun_mul ψ).coeFn_toLp,
          Lp.coeFn_add φ ψ, Lp.coeFn_add ((memLp_sigmaFun_mul φ).toLp _)
            ((memLp_sigmaFun_mul ψ).toLp _)] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢; rw [h1, h4, h5, h2, h3, mul_add]
      map_smul' := fun c ψ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_sigmaFun_mul (c • ψ)).coeFn_toLp,
          (memLp_sigmaFun_mul ψ).coeFn_toLp, Lp.coeFn_smul c ψ,
          Lp.coeFn_smul c ((memLp_sigmaFun_mul ψ).toLp _)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h3 h4 ⊢
        rw [h1, h3, h4, h2]; ring }
    1
    fun ψ ↦ by
      dsimp
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ) ?_
      refine eLpNorm_mono_ae (memLp_sigmaFun_mul ψ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_sigmaFun_le x)

/-- Almost-everywhere action of `sigmaOp` as pointwise multiplication by `sigmaFun`. -/
theorem sigmaOp_apply_ae (ψ : BoxHilbert) :
    ⇑(sigmaOp ψ) =ᵐ[boxMeasure] fun x ↦ sigmaFun x * ψ x := by
  change ⇑((memLp_sigmaFun_mul ψ).toLp _) =ᵐ[boxMeasure] _
  exact (memLp_sigmaFun_mul ψ).coeFn_toLp

/-- Operator norm bound `‖sigmaOp‖ ≤ 1`. -/
theorem norm_sigmaOp_le : ‖sigmaOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `sigmaOp` is self-adjoint on `BoxHilbert`. -/
theorem isSelfAdjoint_sigmaOp : IsSelfAdjoint sigmaOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  change ⟪sigmaOp φ, ψ⟫_ℂ = ⟪φ, sigmaOp ψ⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sigmaOp_apply_ae φ, sigmaOp_apply_ae ψ] with x hφ hψ
  rw [hφ, hψ, RCLike.inner_apply', RCLike.inner_apply', sigmaFun_apply, map_mul,
    Complex.conj_ofReal]
  ring

/-- Involution identity `σ² = I` on `BoxHilbert`. -/
@[simp]
theorem sigmaOp_comp_sigmaOp :
    sigmaOp ∘L sigmaOp = ContinuousLinearMap.id ℂ BoxHilbert := by
  refine ContinuousLinearMap.ext fun ψ ↦ Lp.ext ?_
  filter_upwards [sigmaOp_apply_ae (sigmaOp ψ), sigmaOp_apply_ae ψ, sigmaFun_mul_self_ae]
    with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h1, h2, ← mul_assoc, h3,
    one_mul]

/-- Applied involution identity `σ (σ ψ) = ψ` on `BoxHilbert`. -/
@[simp]
theorem sigmaOp_apply_sigmaOp (ψ : BoxHilbert) : sigmaOp (sigmaOp ψ) = ψ :=
  DFunLike.congr_fun sigmaOp_comp_sigmaOp ψ

/-- Integral formula for `⟪φ, σ ψ⟫` on `BoxHilbert`. -/
theorem inner_sigmaOp_eq_integral (φ ψ : ℝ → ℂ) (hφ : MemLp φ 2 boxMeasure)
    (hψ : MemLp ψ 2 boxMeasure) :
    ⟪hφ.toLp φ, sigmaOp (hψ.toLp ψ)⟫_ℂ =
      ∫ x in Set.Icc (-Real.pi / 2) (Real.pi / 2),
        starRingEnd ℂ (φ x) * (Real.sign x : ℂ) * ψ x := by
  rw [L2.inner_def, ← boxSet_def, ← boxMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, sigmaOp_apply_ae (hψ.toLp ψ), hψ.coeFn_toLp]
    with x hxφ hσ hxψ
  rw [hxφ, hσ, hxψ, sigmaFun_apply, RCLike.inner_apply']; ring

private lemma inner_sigmaOp_ofReal {φc ψc : ℝ → ℂ} (hφ : MemLp φc 2 boxMeasure)
    (hψ : MemLp ψc 2 boxMeasure) (φr ψr : ℝ → ℝ)
    (hφ_eq : ∀ x, φc x = (φr x : ℂ)) (hψ_eq : ∀ x, ψc x = (ψr x : ℂ)) :
    ⟪hφ.toLp φc, sigmaOp (hψ.toLp ψc)⟫_ℂ =
      ((∫ x in (-Real.pi / 2)..(Real.pi / 2), φr x * Real.sign x * ψr x : ℝ) : ℂ) := by
  rw [inner_sigmaOp_eq_integral _ _ hφ hψ, ← boxSet_def, ← boxMeasure_def,
    integral_boxMeasure_eq_intervalIntegral]
  have heq : (fun x : ℝ ↦ starRingEnd ℂ (φc x) * (Real.sign x : ℂ) * ψc x) =
      fun x : ℝ ↦ ((φr x * Real.sign x * ψr x : ℝ) : ℂ) := by
    ext x; rw [hφ_eq, hψ_eq, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [heq, intervalIntegral.integral_ofReal]

private lemma intervalIntegral_mul_sign_integrable {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    IntervalIntegrable (fun x : ℝ ↦ φ x * Real.sign x * ψ x)
      volume (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have hint_pos : IntervalIntegrable (fun x : ℝ ↦ φ x * Real.sign x * ψ x)
      volume 0 (Real.pi / 2) := by
    have hcont : IntervalIntegrable (fun x : ℝ ↦ φ x * 1 * ψ x) volume 0 (Real.pi / 2) :=
      ((hφ.mul continuous_const).mul hψ).intervalIntegrable _ _
    refine hcont.congr_ae ?_
    rw [Set.uIoc_of_le hpi]
    change ∀ᵐ x ∂volume.restrict (Set.Ioc 0 (Real.pi / 2)), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    dsimp only
    rw [Real.sign_of_pos hx.1]
  have hint_neg : IntervalIntegrable (fun x : ℝ ↦ φ x * Real.sign x * ψ x)
      volume (-(Real.pi / 2)) 0 := by
    have hcont : IntervalIntegrable (fun x : ℝ ↦ φ x * (-1 : ℝ) * ψ x)
        volume (-(Real.pi / 2)) 0 :=
      ((hφ.mul continuous_const).mul hψ).intervalIntegrable _ _
    refine hcont.congr_ae ?_
    rw [Set.uIoc_of_le (by linarith)]
    change ∀ᵐ x ∂volume.restrict (Set.Ioc (-(Real.pi / 2)) 0), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ (x : ℝ) ∂volume, x ≠ 0 :=
      mem_ae_iff.mpr (by simp : volume (({(0 : ℝ)} : Set ℝ)ᶜ)ᶜ = 0)
    filter_upwards [hne] with x hx hmem
    rw [Real.sign_of_neg (lt_of_le_of_ne hmem.2 hx)]
  exact hint_neg.trans hint_pos

/-- Diagonal ground-state expectation `⟨g | σ | g⟩ = 0`. -/
@[simp]
theorem inner_groundState_sigmaOp_groundState :
    ⟪groundState, sigmaOp groundState⟫_ℂ = 0 := by
  rw [groundState_eq_toLp, inner_sigmaOp_ofReal memLp_groundWavefun memLp_groundWavefun
    (fun x ↦ Real.sqrt (2 / Real.pi) * Real.cos x)
    (fun x ↦ Real.sqrt (2 / Real.pi) * Real.cos x)
    (fun x ↦ groundWavefun_apply x) (fun x ↦ groundWavefun_apply x)]
  rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
    intervalIntegral_odd_eq_zero
      (intervalIntegral_mul_sign_integrable (by fun_prop) (by fun_prop))
      (fun x ↦ by simp [Real.cos_neg, Real.sign_neg]),
    Complex.ofReal_zero]

/-- Diagonal excited-state expectation `⟨e | σ | e⟩ = 0`. -/
@[simp]
theorem inner_excitedState_sigmaOp_excitedState :
    ⟪excitedState, sigmaOp excitedState⟫_ℂ = 0 := by
  rw [excitedState_eq_toLp, inner_sigmaOp_ofReal memLp_excitedWavefun memLp_excitedWavefun
    (fun x ↦ Real.sqrt (2 / Real.pi) * Real.sin (2 * x))
    (fun x ↦ Real.sqrt (2 / Real.pi) * Real.sin (2 * x))
    (fun x ↦ excitedWavefun_apply x) (fun x ↦ excitedWavefun_apply x)]
  rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
    intervalIntegral_odd_eq_zero
      (intervalIntegral_mul_sign_integrable (by fun_prop) (by fun_prop))
      (fun x ↦ by simp [mul_neg, Real.sin_neg, Real.sign_neg]),
    Complex.ofReal_zero]

/-- Off-diagonal overlap `⟨g | σ | e⟩ = 8 / (3π)`. -/
theorem inner_groundState_sigmaOp_excitedState :
    ⟪groundState, sigmaOp excitedState⟫_ℂ = ((8 : ℝ) / (3 * Real.pi) : ℂ) := by
  rw [groundState_eq_toLp, excitedState_eq_toLp,
    inner_sigmaOp_ofReal memLp_groundWavefun memLp_excitedWavefun
      (fun x ↦ Real.sqrt (2 / Real.pi) * Real.cos x)
      (fun x ↦ Real.sqrt (2 / Real.pi) * Real.sin (2 * x))
      (fun x ↦ groundWavefun_apply x) (fun x ↦ excitedWavefun_apply x),
    show ((8 : ℝ) / (3 * Real.pi) : ℂ) = ((8 / (3 * Real.pi) : ℝ) : ℂ) by push_cast; rfl]
  congr 1
  let f : ℝ → ℝ := fun x ↦
    (Real.sqrt (2 / Real.pi) * Real.cos x) * Real.sign x *
      (Real.sqrt (2 / Real.pi) * Real.sin (2 * x))
  have hf_even : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
    simp [f, Real.cos_neg, Real.sin_neg, Real.sign_neg]
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have hint_pos : IntervalIntegrable f volume 0 (Real.pi / 2) := by
    have hcont : IntervalIntegrable
        (fun x : ℝ ↦ (Real.sqrt (2 / Real.pi) * Real.cos x) * 1 *
          (Real.sqrt (2 / Real.pi) * Real.sin (2 * x))) volume 0 (Real.pi / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine hcont.congr_ae ?_
    rw [Set.uIoc_of_le hpi]
    change ∀ᵐ x ∂volume.restrict (Set.Ioc 0 (Real.pi / 2)), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    dsimp [f]; rw [Real.sign_of_pos hx.1]
  have hint_neg : IntervalIntegrable f volume (-Real.pi / 2) 0 := by
    have hcont : IntervalIntegrable
        (fun x : ℝ ↦ (Real.sqrt (2 / Real.pi) * Real.cos x) * (-1 : ℝ) *
          (Real.sqrt (2 / Real.pi) * Real.sin (2 * x))) volume (-Real.pi / 2) 0 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine hcont.congr_ae ?_
    rw [Set.uIoc_of_le (by linarith)]
    change ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi / 2) 0), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ (x : ℝ) ∂volume, x ≠ 0 :=
      mem_ae_iff.mpr (by simp : volume (({(0 : ℝ)} : Set ℝ)ᶜ)ᶜ = 0)
    filter_upwards [hne] with x hx hmem
    have hneg : x < 0 := lt_of_le_of_ne hmem.2 hx
    dsimp [f]; rw [Real.sign_of_neg hneg]
  have hsplit : ∫ x in (-Real.pi / 2)..(Real.pi / 2), f x =
      (∫ x in (-Real.pi / 2)..0, f x) + ∫ x in (0 : ℝ)..(Real.pi / 2), f x :=
    (intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos).symm
  have hneg_eq : ∫ x in (-Real.pi / 2)..0, f x = ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
    have hsub := intervalIntegral.integral_comp_neg f (a := -(Real.pi / 2)) (b := 0)
    simp only [neg_zero, neg_neg] at hsub
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, ← hsub]
    exact intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun x _ ↦ (hf_even x).symm)
  have hpos_val : ∫ x in (0 : ℝ)..(Real.pi / 2), f x = 4 / (3 * Real.pi) := by
    have hsqrt : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hcongr : ∫ x in (0 : ℝ)..(Real.pi / 2), f x =
        ∫ x in (0 : ℝ)..(Real.pi / 2), (4 / Real.pi) * (Real.sin x * Real.cos x ^ 2) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [Set.uIoc_of_le hpi] at hx
      dsimp [f]; rw [Real.sign_of_pos hx.1, mul_one, Real.sin_two_mul]
      calc (Real.sqrt (2 / Real.pi) * Real.cos x) *
            (Real.sqrt (2 / Real.pi) * (2 * Real.sin x * Real.cos x))
          = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
              (2 * (Real.sin x * Real.cos x ^ 2)) := by ring
        _ = (4 / Real.pi) * (Real.sin x * Real.cos x ^ 2) := by rw [hsqrt]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_mul_cos_sq,
      Real.cos_zero, Real.cos_pi_div_two]
    ring
  change ∫ x in (-Real.pi / 2)..(Real.pi / 2), f x = 8 / (3 * Real.pi)
  rw [hsplit, hneg_eq, hpos_val]; ring

/-- Conjugate off-diagonal overlap `⟨e | σ | g⟩ = 8 / (3π)`. -/
theorem inner_excitedState_sigmaOp_groundState :
    ⟪excitedState, sigmaOp groundState⟫_ℂ = ((8 : ℝ) / (3 * Real.pi) : ℂ) := by
  have hadj : ⟪excitedState, sigmaOp groundState⟫_ℂ =
      starRingEnd ℂ ⟪groundState, sigmaOp excitedState⟫_ℂ := by
    have hsym := isSelfAdjoint_sigmaOp.isSymmetric excitedState groundState
    simp only [ContinuousLinearMap.coe_coe] at hsym
    rw [← hsym]
    exact (inner_conj_symm _ _).symm
  rw [hadj, inner_groundState_sigmaOp_excitedState,
    show ((8 : ℝ) / (3 * Real.pi) : ℂ) = ((8 / (3 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
    Complex.conj_ofReal]

/-! ### Heisenberg-picture observable `σ_t`, 2x2 sector, and non-commutativity -/

/-- Heisenberg-evolved position-sign observable `σ_t = U_m(-t) σ U_m(t)` at mass `m`. -/
def sigmaAtWith (m t : ℝ) : BoxHilbert →L[ℂ] BoxHilbert :=
  (dirichletEvolution m (-t)).toLinearIsometry.toContinuousLinearMap ∘L sigmaOp ∘L
    (dirichletEvolution m t).toLinearIsometry.toContinuousLinearMap

/-- Definitional expansion of `sigmaAtWith`. -/
theorem sigmaAtWith_def (m t : ℝ) :
    sigmaAtWith m t =
      (dirichletEvolution m (-t)).toLinearIsometry.toContinuousLinearMap ∘L sigmaOp ∘L
        (dirichletEvolution m t).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `sigmaAtWith`. -/
@[simp]
theorem sigmaAtWith_apply (m t : ℝ) (ψ : BoxHilbert) :
    sigmaAtWith m t ψ = dirichletEvolution m (-t) (sigmaOp (dirichletEvolution m t ψ)) := by
  rfl

/-- Heisenberg-evolved position-sign observable `σ_t = U(-t) σ U(t)` at mass `m = 1/2`. -/
def sigmaAt (t : ℝ) : BoxHilbert →L[ℂ] BoxHilbert := sigmaAtWith (1 / 2) t

/-- Definitional expansion of `sigmaAt`. -/
theorem sigmaAt_def (t : ℝ) : sigmaAt t = sigmaAtWith (1 / 2) t := by rfl

/-- Pointwise evaluation of `sigmaAt`. -/
@[simp]
theorem sigmaAt_apply (t : ℝ) (ψ : BoxHilbert) :
    sigmaAt t ψ = boxEvolution (-t) (sigmaOp (boxEvolution t ψ)) := by rfl

/-- At `t = 0`, `sigmaAtWith m 0` equals `sigmaOp`. -/
@[simp]
theorem sigmaAtWith_zero (m : ℝ) : sigmaAtWith m 0 = sigmaOp := by
  ext ψ; simp [dirichletEvolution_zero]

/-- At `t = 0`, `sigmaAt 0` equals `sigmaOp`. -/
@[simp]
theorem sigmaAt_zero : sigmaAt 0 = sigmaOp := sigmaAtWith_zero (1 / 2)

/-- Operator norm bound `‖sigmaAtWith m t‖ ≤ 1`. -/
theorem norm_sigmaAtWith_le (m t : ℝ) : ‖sigmaAtWith m t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [sigmaAtWith_apply, LinearIsometryEquiv.norm_map, one_mul]
  calc ‖sigmaOp (dirichletEvolution m t ψ)‖
      ≤ ‖sigmaOp‖ * ‖dirichletEvolution m t ψ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖ψ‖ := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right norm_sigmaOp_le (norm_nonneg _)
    _ = ‖ψ‖ := one_mul _

/-- Operator norm bound `‖sigmaAt t‖ ≤ 1`. -/
theorem norm_sigmaAt_le (t : ℝ) : ‖sigmaAt t‖ ≤ 1 := norm_sigmaAtWith_le (1 / 2) t

private lemma dirichletEvolution_neg_inner_left (m t : ℝ) (u v : BoxHilbert) :
    ⟪dirichletEvolution m (-t) u, v⟫_ℂ = ⟪u, dirichletEvolution m t v⟫_ℂ := by
  rw [← (dirichletEvolution m t).inner_map_map (dirichletEvolution m (-t) u) v,
    ← dirichletEvolution_symm, LinearIsometryEquiv.apply_symm_apply]

private lemma dirichletEvolution_neg_inner_right (m t : ℝ) (u v : BoxHilbert) :
    ⟪u, dirichletEvolution m (-t) v⟫_ℂ = ⟪dirichletEvolution m t u, v⟫_ℂ := by
  rw [← (dirichletEvolution m t).inner_map_map u (dirichletEvolution m (-t) v),
    ← dirichletEvolution_symm, LinearIsometryEquiv.apply_symm_apply]

/-- `sigmaAtWith m t` is self-adjoint on `BoxHilbert`. -/
theorem isSelfAdjoint_sigmaAtWith (m t : ℝ) : IsSelfAdjoint (sigmaAtWith m t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  change ⟪sigmaAtWith m t φ, ψ⟫_ℂ = ⟪φ, sigmaAtWith m t ψ⟫_ℂ
  simp only [sigmaAtWith_apply]
  have hsym : ∀ u v : BoxHilbert, ⟪sigmaOp u, v⟫_ℂ = ⟪u, sigmaOp v⟫_ℂ := fun u v ↦ by
    simpa [ContinuousLinearMap.coe_coe] using isSelfAdjoint_sigmaOp.isSymmetric u v
  calc ⟪dirichletEvolution m (-t) (sigmaOp (dirichletEvolution m t φ)), ψ⟫_ℂ
      = ⟪sigmaOp (dirichletEvolution m t φ), dirichletEvolution m t ψ⟫_ℂ :=
        dirichletEvolution_neg_inner_left m t _ ψ
    _ = ⟪dirichletEvolution m t φ, sigmaOp (dirichletEvolution m t ψ)⟫_ℂ := hsym _ _
    _ = ⟪φ, dirichletEvolution m (-t) (sigmaOp (dirichletEvolution m t ψ))⟫_ℂ :=
        (dirichletEvolution_neg_inner_right m t φ _).symm

/-- `sigmaAt t` is self-adjoint on `BoxHilbert`. -/
theorem isSelfAdjoint_sigmaAt (t : ℝ) : IsSelfAdjoint (sigmaAt t) :=
  isSelfAdjoint_sigmaAtWith (1 / 2) t

/-- Involution identity `(sigmaAtWith m t)² = I` on `BoxHilbert`. -/
@[simp]
theorem sigmaAtWith_comp_sigmaAtWith (m t : ℝ) :
    sigmaAtWith m t ∘L sigmaAtWith m t = ContinuousLinearMap.id ℂ BoxHilbert := by
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sigmaAtWith_apply]
  have hid : dirichletEvolution m t (dirichletEvolution m (-t)
      (sigmaOp (dirichletEvolution m t ψ))) = sigmaOp (dirichletEvolution m t ψ) := by
    rw [← dirichletEvolution_symm, LinearIsometryEquiv.apply_symm_apply]
  rw [hid, sigmaOp_apply_sigmaOp, ← dirichletEvolution_symm, LinearIsometryEquiv.symm_apply_apply]

/-- Involution identity `(sigmaAt t)² = I` on `BoxHilbert`. -/
@[simp]
theorem sigmaAt_comp_sigmaAt (t : ℝ) :
    sigmaAt t ∘L sigmaAt t = ContinuousLinearMap.id ℂ BoxHilbert :=
  sigmaAtWith_comp_sigmaAtWith (1 / 2) t

private lemma inner_dirichletMode_sigmaAtWith_dirichletMode (m t : ℝ) (j k : ℕ+) :
    ⟪dirichletMode j, sigmaAtWith m t (dirichletMode k)⟫_ℂ =
      Complex.exp (Complex.I * (((dirichletEnergy m k - dirichletEnergy m j) * t : ℝ) : ℂ)) *
        ⟪dirichletMode j, sigmaOp (dirichletMode k)⟫_ℂ := by
  rw [sigmaAtWith_apply]
  have hmove : ⟪dirichletMode j,
        dirichletEvolution m (-t) (sigmaOp (dirichletEvolution m t (dirichletMode k)))⟫_ℂ =
      ⟪dirichletEvolution m t (dirichletMode j),
        sigmaOp (dirichletEvolution m t (dirichletMode k))⟫_ℂ := by
    rw [← (dirichletEvolution m t).inner_map_map (dirichletMode j) _,
      ← dirichletEvolution_symm, LinearIsometryEquiv.apply_symm_apply]
  rw [hmove, dirichletEvolution_dirichletMode, dirichletEvolution_dirichletMode,
    inner_smul_left, map_smul, inner_smul_right]
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((dirichletEnergy m j * t : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((dirichletEnergy m j * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hconj, ← mul_assoc, ← Complex.exp_add]
  congr 1; congr 1; push_cast; ring

/-- Diagonal ground-state expectation `⟨g | σ_t | g⟩ = 0`. -/
theorem inner_groundState_sigmaAtWith_groundState (m t : ℝ) :
    ⟪groundState, sigmaAtWith m t groundState⟫_ℂ = 0 := by
  rw [groundState_def, inner_dirichletMode_sigmaAtWith_dirichletMode,
    ← groundState_def, inner_groundState_sigmaOp_groundState, mul_zero]

/-- Diagonal excited-state expectation `⟨e | σ_t | e⟩ = 0`. -/
theorem inner_excitedState_sigmaAtWith_excitedState (m t : ℝ) :
    ⟪excitedState, sigmaAtWith m t excitedState⟫_ℂ = 0 := by
  rw [excitedState_def, inner_dirichletMode_sigmaAtWith_dirichletMode,
    ← excitedState_def, inner_excitedState_sigmaOp_excitedState, mul_zero]

/-- Time-dependent overlap `⟨g | σ_t | e⟩ = (8/(3π)) exp(i ΔE_m t)`. -/
theorem inner_groundState_sigmaAtWith_excitedState {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    ⟪groundState, sigmaAtWith m t excitedState⟫_ℂ =
      ((8 : ℝ) / (3 * Real.pi) : ℂ) * Complex.exp (Complex.I * ((3 / (2 * m)) * t : ℂ)) := by
  rw [groundState_def, excitedState_def, inner_dirichletMode_sigmaAtWith_dirichletMode,
    ← groundState_def, ← excitedState_def, inner_groundState_sigmaOp_excitedState,
    dirichletEnergy_apply, dirichletEnergy_apply]
  have hdiff : (((2 : ℕ+) : ℝ) ^ 2 / (2 * m) - ((1 : ℕ+) : ℝ) ^ 2 / (2 * m)) * t =
      (3 / (2 * m)) * t := by
    simp only [PNat.val_ofNat, Nat.cast_ofNat]; field_simp [hm]; ring
  rw [hdiff, mul_comm]; push_cast; rfl

/-- Time-dependent conjugate overlap `⟨e | σ_t | g⟩ = (8/(3π)) exp(-i ΔE_m t)`. -/
theorem inner_excitedState_sigmaAtWith_groundState {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    ⟪excitedState, sigmaAtWith m t groundState⟫_ℂ =
      ((8 : ℝ) / (3 * Real.pi) : ℂ) * Complex.exp (-Complex.I * ((3 / (2 * m)) * t : ℂ)) := by
  rw [excitedState_def, groundState_def, inner_dirichletMode_sigmaAtWith_dirichletMode,
    ← excitedState_def, ← groundState_def, inner_excitedState_sigmaOp_groundState,
    dirichletEnergy_apply, dirichletEnergy_apply]
  have hdiff : Complex.I * (((((1 : ℕ+) : ℝ) ^ 2 / (2 * m) -
      ((2 : ℕ+) : ℝ) ^ 2 / (2 * m)) * t : ℝ) : ℂ) = -Complex.I * ((3 / (2 * m)) * t : ℂ) := by
    simp only [PNat.val_ofNat, Nat.cast_ofNat]
    have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    push_cast; field_simp [hm']; ring
  rw [hdiff, mul_comm]

/-- Mass `1/2` ground-state expectation `⟨g | σ_t | g⟩ = 0`. -/
theorem inner_groundState_sigmaAt_groundState (t : ℝ) :
    ⟪groundState, sigmaAt t groundState⟫_ℂ = 0 :=
  inner_groundState_sigmaAtWith_groundState (1 / 2) t

/-- Mass `1/2` excited-state expectation `⟨e | σ_t | e⟩ = 0`. -/
theorem inner_excitedState_sigmaAt_excitedState (t : ℝ) :
    ⟪excitedState, sigmaAt t excitedState⟫_ℂ = 0 :=
  inner_excitedState_sigmaAtWith_excitedState (1 / 2) t

/-- Mass `1/2` time-dependent overlap `⟨g | σ_t | e⟩ = (8/(3π)) exp(3 i t)`. -/
theorem inner_groundState_sigmaAt_excitedState (t : ℝ) :
    ⟪groundState, sigmaAt t excitedState⟫_ℂ =
      ((8 : ℝ) / (3 * Real.pi) : ℂ) * Complex.exp (Complex.I * ((3 : ℝ) * t : ℂ)) := by
  rw [sigmaAt_def, inner_groundState_sigmaAtWith_excitedState (by norm_num)]; norm_num

/-- Mass `1/2` conjugate overlap `⟨e | σ_t | g⟩ = (8/(3π)) exp(-3 i t)`. -/
theorem inner_excitedState_sigmaAt_groundState (t : ℝ) :
    ⟪excitedState, sigmaAt t groundState⟫_ℂ =
      ((8 : ℝ) / (3 * Real.pi) : ℂ) * Complex.exp (-Complex.I * ((3 : ℝ) * t : ℂ)) := by
  rw [sigmaAt_def, inner_excitedState_sigmaAtWith_groundState (by norm_num)]; norm_num

/-- Restriction of `sigmaAtWith m t` to the 2D subspace spanned by `{|g⟩, |e⟩}`. -/
def heisenbergSubspaceMatrix (m t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    ⟪if i = 0 then groundState else excitedState,
      sigmaAtWith m t (if j = 0 then groundState else excitedState)⟫_ℂ

/-- Definitional expansion of `heisenbergSubspaceMatrix`. -/
theorem heisenbergSubspaceMatrix_def (m t : ℝ) :
    heisenbergSubspaceMatrix m t = Matrix.of fun i j ↦
      ⟪if i = 0 then groundState else excitedState,
        sigmaAtWith m t (if j = 0 then groundState else excitedState)⟫_ℂ := by rfl

/-- Entry evaluation of `heisenbergSubspaceMatrix`. -/
@[simp]
theorem heisenbergSubspaceMatrix_apply (m t : ℝ) (i j : Fin 2) :
    heisenbergSubspaceMatrix m t i j =
      ⟪if i = 0 then groundState else excitedState,
        sigmaAtWith m t (if j = 0 then groundState else excitedState)⟫_ℂ := by rfl

/-- Explicit `2 × 2` Heisenberg sector matrix:
`σ_t|_{span(g,e)} = (8/(3π)) [[0, exp(i ΔE t)], [exp(-i ΔE t), 0]]`. -/
theorem heisenbergSubspaceMatrix_eq {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    heisenbergSubspaceMatrix m t = ((8 / (3 * Real.pi) : ℝ) : ℂ) •
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then Complex.exp (Complex.I * ((3 / (2 * m)) * t : ℂ))
        else if i = 1 ∧ j = 0 then Complex.exp (-Complex.I * ((3 / (2 * m)) * t : ℂ))
        else 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · change ⟪groundState, sigmaAtWith m t groundState⟫_ℂ = _
    rw [inner_groundState_sigmaAtWith_groundState]; simp
  · change ⟪groundState, sigmaAtWith m t excitedState⟫_ℂ = _
    rw [inner_groundState_sigmaAtWith_excitedState hm]; simp
  · change ⟪excitedState, sigmaAtWith m t groundState⟫_ℂ = _
    rw [inner_excitedState_sigmaAtWith_groundState hm]; simp
  · change ⟪excitedState, sigmaAtWith m t excitedState⟫_ℂ = _
    rw [inner_excitedState_sigmaAtWith_excitedState]; simp

/-- At `t = 0`, `heisenbergSubspaceMatrix m 0` is `(8/(3π)) • pauliXMat.map Complex.ofReal`
(`L377`). -/
theorem heisenbergSubspaceMatrix_zero (m : ℝ) :
    heisenbergSubspaceMatrix m 0 =
      ((8 / (3 * Real.pi) : ℝ) : ℂ) • QuantumInformation.pauliXMat.map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [heisenbergSubspaceMatrix_apply, sigmaAtWith_zero,
      inner_groundState_sigmaOp_excitedState, inner_excitedState_sigmaOp_groundState]

/-- At `t = π / (2 ΔE) = π m / 3`, `heisenbergSubspaceMatrix` is `(8/(3π)) • hellingPauliYMat`
(`L378–380`). -/
theorem heisenbergSubspaceMatrix_pi_mul_div_three {m : ℝ} (hm : m ≠ 0) :
    heisenbergSubspaceMatrix m (Real.pi * m / 3) =
      ((8 / (3 * Real.pi) : ℝ) : ℂ) • hellingPauliYMat := by
  let t : ℝ := Real.pi * m / 3
  have hphase : (3 / (2 * m)) * t = Real.pi / 2 := by dsimp [t]; field_simp [hm]
  have hexp1 : Complex.exp (Complex.I * ((3 / (2 * m)) * t : ℂ)) = Complex.I := by
    rw [show (3 / (2 * m)) * (t : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by exact_mod_cast hphase,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp2 : Complex.exp (-Complex.I * ((3 / (2 * m)) * t : ℂ)) = -Complex.I := by
    rw [show (3 / (2 * m)) * (t : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by exact_mod_cast hphase,
      show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two]
    simp
  change heisenbergSubspaceMatrix m t = _
  rw [heisenbergSubspaceMatrix_eq hm]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hellingPauliYMat_apply]
    change ((8 / (3 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((3 / (2 * m)) * t : ℂ)) =
      ((8 / (3 * Real.pi) : ℝ) : ℂ) * (-QuantumInformation.pauliYMat 0 1)
    rw [hexp1]; simp
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hellingPauliYMat_apply]
    change ((8 / (3 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((3 / (2 * m)) * t : ℂ)) =
      ((8 / (3 * Real.pi) : ℝ) : ℂ) * (-QuantumInformation.pauliYMat 1 0)
    rw [hexp2]; simp
  · simp

/-- The Heisenberg sector matrices at `t = 0` and `t = π m / 3` do not commute (`L377–380`). -/
theorem heisenbergSubspaceMatrix_not_commute {m : ℝ} (hm : m ≠ 0) :
    heisenbergSubspaceMatrix m 0 * heisenbergSubspaceMatrix m (Real.pi * m / 3) ≠
      heisenbergSubspaceMatrix m (Real.pi * m / 3) * heisenbergSubspaceMatrix m 0 := by
  rw [heisenbergSubspaceMatrix_zero, heisenbergSubspaceMatrix_pi_mul_div_three hm]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  have hc : ((8 / (3 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : ((8 / (3 * Real.pi) : ℝ) : ℂ) * ((8 / (3 * Real.pi) : ℝ) : ℂ) ≠ 0 := mul_ne_zero hc hc
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
    QuantumInformation.pauliXMat_apply_one_zero, hellingPauliYMat_apply,
    QuantumInformation.pauliYMat_apply_zero_zero, QuantumInformation.pauliYMat_apply_zero_one,
    QuantumInformation.pauliYMat_apply_one_zero] at h00
  have h2 : (-Complex.I) = Complex.I := by
    have hmul : ((8 / (3 * Real.pi) : ℝ) : ℂ) * ((8 / (3 * Real.pi) : ℝ) : ℂ) * (-Complex.I) =
        ((8 / (3 * Real.pi) : ℝ) : ℂ) * ((8 / (3 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simpa [mul_comm, mul_left_comm, mul_assoc, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_ofNat] using h00
    exact mul_left_cancel₀ hsq hmul
  have him := congrArg Complex.im h2
  norm_num at him

/-- Full-space non-commutativity (`L377–380`): for any mass `m ≠ 0`, `σ_0` and `σ_{π m / 3}` do
not commute on `BoxHilbert`. -/
theorem sigmaAtWith_zero_not_commute {m : ℝ} (hm : m ≠ 0) :
    sigmaAtWith m 0 ∘L sigmaAtWith m (Real.pi * m / 3) ≠
      sigmaAtWith m (Real.pi * m / 3) ∘L sigmaAtWith m 0 := by
  intro hcomm
  let t : ℝ := Real.pi * m / 3
  have hself : IsSelfAdjoint (sigmaAtWith m 0 ∘L sigmaAtWith m t) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      (isSelfAdjoint_sigmaAtWith m 0).adjoint_eq, (isSelfAdjoint_sigmaAtWith m t).adjoint_eq]
    exact hcomm.symm
  have him_zero : (⟪groundState, (sigmaAtWith m 0 ∘L sigmaAtWith m t) groundState⟫_ℂ).im = 0 := by
    have hsym := hself.isSymmetric groundState groundState
    simp only [ContinuousLinearMap.coe_coe] at hsym
    have hconj : starRingEnd ℂ ⟪groundState, (sigmaAtWith m 0 ∘L sigmaAtWith m t) groundState⟫_ℂ =
        ⟪groundState, (sigmaAtWith m 0 ∘L sigmaAtWith m t) groundState⟫_ℂ :=
      (inner_conj_symm ((sigmaAtWith m 0 ∘L sigmaAtWith m t) groundState) groundState).trans hsym
    exact Complex.conj_eq_iff_im.mp hconj
  have hE1 : Complex.exp (Complex.I * ((dirichletEnergy m 1 * t : ℝ) : ℂ)) *
      ⟪dirichletEvolution m t (sigmaOp groundState), sigmaOp groundState⟫_ℂ =
      ⟪groundState, (sigmaAtWith m 0 ∘L sigmaAtWith m t) groundState⟫_ℂ := by
    change _ = ⟪groundState, sigmaAtWith m 0 (sigmaAtWith m t groundState)⟫_ℂ
    have hsym := isSelfAdjoint_sigmaOp.isSymmetric groundState (sigmaAtWith m t groundState)
    simp only [ContinuousLinearMap.coe_coe] at hsym
    rw [sigmaAtWith_zero, ← hsym, sigmaAtWith_apply]
    have hmove : ⟪sigmaOp groundState,
          dirichletEvolution m (-t) (sigmaOp (dirichletEvolution m t groundState))⟫_ℂ =
        ⟪dirichletEvolution m t (sigmaOp groundState),
          sigmaOp (dirichletEvolution m t groundState)⟫_ℂ := by
      rw [← (dirichletEvolution m t).inner_map_map (sigmaOp groundState) _,
        ← dirichletEvolution_symm, LinearIsometryEquiv.apply_symm_apply]
    rw [hmove, groundState_def, dirichletEvolution_dirichletMode, ← groundState_def, map_smul,
      inner_smul_right]
  have hsum := HasSum.mul_left
    (Complex.exp (Complex.I * ((dirichletEnergy m 1 * t : ℝ) : ℂ)))
    (dirichletBoxBasis.hasSum_inner_mul_inner
      (dirichletEvolution m t (sigmaOp groundState)) (sigmaOp groundState))
  rw [hE1] at hsum
  have hterm : (fun n : ℕ+ ↦
      Complex.exp (Complex.I * ((dirichletEnergy m 1 * t : ℝ) : ℂ)) *
        (⟪dirichletEvolution m t (sigmaOp groundState), dirichletBoxBasis n⟫_ℂ *
          ⟪dirichletBoxBasis n, sigmaOp groundState⟫_ℂ)) =
      fun n : ℕ+ ↦ (‖⟪dirichletMode n, sigmaOp groundState⟫_ℂ‖ ^ 2 : ℂ) *
        Complex.exp (Complex.I * (((dirichletEnergy m 1 - dirichletEnergy m n) * t : ℝ) : ℂ)) := by
    ext n; rw [coe_dirichletBoxBasis]
    have hmove : ⟪dirichletEvolution m t (sigmaOp groundState), dirichletMode n⟫_ℂ =
        ⟪sigmaOp groundState, dirichletEvolution m (-t) (dirichletMode n)⟫_ℂ := by
      rw [← (dirichletEvolution m t).inner_map_map (sigmaOp groundState) _,
        ← dirichletEvolution_symm, LinearIsometryEquiv.apply_symm_apply]
    rw [hmove, dirichletEvolution_dirichletMode, inner_smul_right,
      ← inner_conj_symm (sigmaOp groundState) (dirichletMode n)]
    have hnorm : starRingEnd ℂ ⟪dirichletMode n, sigmaOp groundState⟫_ℂ *
        ⟪dirichletMode n, sigmaOp groundState⟫_ℂ =
        (‖⟪dirichletMode n, sigmaOp groundState⟫_ℂ‖ ^ 2 : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc Complex.exp (Complex.I * ((dirichletEnergy m 1 * t : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((dirichletEnergy m n * -t : ℝ) : ℂ)) *
            starRingEnd ℂ ⟪dirichletMode n, sigmaOp groundState⟫_ℂ *
            ⟪dirichletMode n, sigmaOp groundState⟫_ℂ)
        = (starRingEnd ℂ ⟪dirichletMode n, sigmaOp groundState⟫_ℂ *
            ⟪dirichletMode n, sigmaOp groundState⟫_ℂ) *
          (Complex.exp (Complex.I * ((dirichletEnergy m 1 * t : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((dirichletEnergy m n * -t : ℝ) : ℂ))) := by ring
      _ = (‖⟪dirichletMode n, sigmaOp groundState⟫_ℂ‖ ^ 2 : ℂ) *
          Complex.exp (Complex.I *
            (((dirichletEnergy m 1 - dirichletEnergy m n) * t : ℝ) : ℂ)) := by
          rw [hnorm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hterm] at hsum
  have him_sum : HasSum
      (fun n : ℕ+ ↦ ‖⟪dirichletMode n, sigmaOp groundState⟫_ℂ‖ ^ 2 *
        Real.sin ((dirichletEnergy m 1 - dirichletEnergy m n) * t))
      (⟪groundState, (sigmaAtWith m 0 ∘L sigmaAtWith m t) groundState⟫_ℂ).im := by
    convert hsum.mapL Complex.imCLM using 1
    · ext n
      rw [Complex.imCLM_apply, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · rfl
  have hparseval : HasSum (fun n : ℕ+ ↦ ‖⟪dirichletMode n, sigmaOp groundState⟫_ℂ‖ ^ 2) 1 := by
    have hp :=
      dirichletBoxBasis.hasSum_inner_mul_inner (sigmaOp groundState) (sigmaOp groundState)
    have h1 : ⟪sigmaOp groundState, sigmaOp groundState⟫_ℂ = 1 := by
      have hsym := isSelfAdjoint_sigmaOp.isSymmetric groundState (sigmaOp groundState)
      simp only [ContinuousLinearMap.coe_coe] at hsym
      rw [hsym, sigmaOp_apply_sigmaOp, inner_self_eq_norm_sq_to_K, norm_groundState]
      simp
    rw [h1] at hp
    convert hp.mapL Complex.reCLM using 1
    · ext n
      rw [coe_dirichletBoxBasis, ← inner_conj_symm (sigmaOp groundState) (dirichletMode n),
        Complex.reCLM_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    · simp
  let w : ℕ+ → ℝ := fun n ↦ ‖⟪dirichletMode n, sigmaOp groundState⟫_ℂ‖ ^ 2
  have hw2 : w 2 = 64 / (9 * Real.pi ^ 2) := by
    have hval : ⟪dirichletMode 2, sigmaOp groundState⟫_ℂ = ((8 / (3 * Real.pi) : ℝ) : ℂ) := by
      rw [← excitedState_def, inner_excitedState_sigmaOp_groundState]; push_cast; rfl
    simp only [w, hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hterm2 : w 2 * Real.sin ((dirichletEnergy m 1 - dirichletEnergy m 2) * t) = -w 2 := by
    have harg : (dirichletEnergy m 1 - dirichletEnergy m 2) * t = -(Real.pi / 2) := by
      simp only [t, dirichletEnergy_apply, PNat.val_ofNat, Nat.cast_ofNat]
      field_simp [hm]; ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]; ring
  have hdelta : Summable (fun n : ℕ+ ↦ if n = 2 then -2 * w 2 else 0) :=
    summable_of_ne_finset_zero (s := {2}) fun n hn ↦ by simp at hn; simp [hn]
  have hupper : Summable (fun n : ℕ+ ↦ if n = 2 then -w 2 else w n) := by
    have hfun : (fun n : ℕ+ ↦ if n = 2 then -w 2 else w n) =
        fun n : ℕ+ ↦ w n + (if n = 2 then -2 * w 2 else 0) := by
      ext n; by_cases hn : n = 2 <;> simp [hn]; ring
    rw [hfun]
    exact hparseval.summable.add hdelta
  have him_le :
      (⟪groundState, (sigmaAtWith m 0 ∘L sigmaAtWith m t) groundState⟫_ℂ).im ≤ 1 - 2 * w 2 := by
    have h1 : (⟪groundState, (sigmaAtWith m 0 ∘L sigmaAtWith m t) groundState⟫_ℂ).im ≤
        ∑' n : ℕ+, if n = 2 then -w 2 else w n := by
      rw [← him_sum.tsum_eq]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) him_sum.summable hupper
      change w n * Real.sin ((dirichletEnergy m 1 - dirichletEnergy m n) * t) ≤
        if n = 2 then -w 2 else w n
      by_cases hn : n = 2
      · subst hn; simp only [↓reduceIte]; exact hterm2.le
      · simp only [hn, ↓reduceIte]; dsimp only [w]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_le_one _)
    have h2 : (∑' n : ℕ+, if n = 2 then -w 2 else w n) = 1 - 2 * w 2 := by
      have hsplit : (∑' n : ℕ+, if n = 2 then -w 2 else w n) =
          (∑' n : ℕ+, w n) + ∑' n : ℕ+, (if n = 2 then -2 * w 2 else 0) := by
        rw [← Summable.tsum_add hparseval.summable hdelta]
        congr 1; ext n; dsimp only [w]; by_cases hn : n = 2 <;> simp [hn]; ring
      rw [hsplit, hparseval.tsum_eq, tsum_ite_eq]; ring
    linarith
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hneg_im : 1 - 2 * w 2 < 0 := by
    rw [hw2, sub_lt_zero, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Full-space non-commutativity at `m = 1/2`: `σ_0` and `σ_{π/6}` do not commute on
`BoxHilbert`. -/
theorem sigmaAt_zero_not_commute_pi_div_six :
    sigmaAt 0 ∘L sigmaAt (Real.pi / 6) ≠ sigmaAt (Real.pi / 6) ∘L sigmaAt 0 := by
  have h := sigmaAtWith_zero_not_commute (m := (1 / 2 : ℝ)) (by norm_num)
  rw [show Real.pi * (1 / 2 : ℝ) / 3 = Real.pi / 6 by ring] at h
  exact h

/-- Product of `heisenbergSubspaceMatrix m t` with its conjugate transpose equals
`(64 / (9 * π²)) • 1` (`L744–749`). -/
theorem heisenbergSubspaceMatrix_mul_conjTranspose {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    heisenbergSubspaceMatrix m t * (heisenbergSubspaceMatrix m t).conjTranspose =
      ((64 / (9 * Real.pi ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [heisenbergSubspaceMatrix_eq hm, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hc : ((8 / (3 * Real.pi) : ℝ) : ℂ) * ((8 / (3 * Real.pi) : ℝ) : ℂ) =
      ((64 / (9 * Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; ring
  rw [hc]
  congr 1
  ext i j
  have hexp_pos : Complex.exp (Complex.I * ((3 / (2 * m)) * t : ℂ)) *
      starRingEnd ℂ (Complex.exp (Complex.I * ((3 / (2 * m)) * t : ℂ))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show Complex.I * ((3 / (2 * m)) * t : ℂ) =
        (((3 / (2 * m) * t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hexp_neg : Complex.exp (-(Complex.I * ((3 / (2 * m)) * t : ℂ))) *
      starRingEnd ℂ (Complex.exp (-(Complex.I * ((3 / (2 * m)) * t : ℂ)))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show -(Complex.I * ((3 / (2 * m)) * t : ℂ)) =
        ((-(3 / (2 * m) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hexp_pos, hexp_neg]

/-- The 2D subspace restriction `heisenbergSubspaceMatrix m t` is not unitary (`L744–749`). -/
theorem heisenbergSubspaceMatrix_not_unitary {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    heisenbergSubspaceMatrix m t ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    heisenbergSubspaceMatrix_mul_conjTranspose hm]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hr := Complex.ofReal_inj.mp h00
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hlt : 64 / (9 * Real.pi ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  linarith

/-- Leakage out of the 2D subspace `span {g, e}` (`L744–749`): `sigmaOp groundState` does not lie
in `Submodule.span ℂ {groundState, excitedState}` and has a nonzero overlap with a higher mode
`dirichletMode n` (`2 < n`). -/
theorem sigmaOp_groundState_not_mem_span :
    sigmaOp groundState ∉ Submodule.span ℂ ({groundState, excitedState} : Set BoxHilbert) ∧
      ∃ n : ℕ+, 2 < n ∧ ⟪dirichletMode n, sigmaOp groundState⟫_ℂ ≠ 0 := by
  have hg1 : ⟪groundState, groundState⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_groundState]; simp
  have he1 : ⟪excitedState, excitedState⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_excitedState]; simp
  have hge : ⟪groundState, excitedState⟫_ℂ = 0 := inner_groundState_excitedState
  have heg : ⟪excitedState, groundState⟫_ℂ = 0 := by rw [← inner_conj_symm, hge, map_zero]
  have hnorm1 : ⟪sigmaOp groundState, sigmaOp groundState⟫_ℂ = 1 := by
    have hsym := isSelfAdjoint_sigmaOp.isSymmetric groundState (sigmaOp groundState)
    simp only [ContinuousLinearMap.coe_coe] at hsym
    rw [hsym, sigmaOp_apply_sigmaOp, hg1]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hlt : 64 / (9 * Real.pi ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hnot : sigmaOp groundState ∉
      Submodule.span ℂ ({groundState, excitedState} : Set BoxHilbert) := by
    intro hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    have ha : a = 0 := by
      have h0 := congrArg (fun v : BoxHilbert ↦ ⟪groundState, v⟫_ℂ) hab
      rw [inner_add_right, inner_smul_right, inner_smul_right, hg1, hge, mul_one, mul_zero,
        add_zero, inner_groundState_sigmaOp_groundState] at h0
      exact h0
    have hb : b = ((8 : ℝ) / (3 * Real.pi) : ℂ) := by
      have h0 := congrArg (fun v : BoxHilbert ↦ ⟪excitedState, v⟫_ℂ) hab
      rw [inner_add_right, inner_smul_right, inner_smul_right, heg, he1, mul_zero, zero_add,
        mul_one, inner_excitedState_sigmaOp_groundState] at h0
      exact h0
    have hvec : sigmaOp groundState = ((8 / (3 * Real.pi) : ℝ) : ℂ) • excitedState := by
      rw [← hab, ha, zero_smul, zero_add, hb]; push_cast; rfl
    have hval : ((64 / (9 * Real.pi ^ 2) : ℝ) : ℂ) = 1 := by
      rw [← hnorm1, hvec, inner_smul_left, inner_smul_right, Complex.conj_ofReal, he1, mul_one,
        ← Complex.ofReal_mul]
      congr 1; ring
    have hr := Complex.ofReal_inj.mp hval
    linarith
  have hex : ∃ n : ℕ+, 2 < n ∧ ⟪dirichletMode n, sigmaOp groundState⟫_ℂ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hp := dirichletBoxBasis.hasSum_inner_mul_inner (sigmaOp groundState) (sigmaOp groundState)
    rw [hnorm1] at hp
    have hsum : HasSum (fun n : ℕ+ ↦ ‖⟪dirichletMode n, sigmaOp groundState⟫_ℂ‖ ^ 2) 1 := by
      convert hp.mapL Complex.reCLM using 1
      · ext n
        rw [coe_dirichletBoxBasis, ← inner_conj_symm (sigmaOp groundState) (dirichletMode n),
          Complex.reCLM_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      · simp
    have hsupp : ∀ n : ℕ+, n ∉ ({1, 2} : Finset ℕ+) →
        ‖⟪dirichletMode n, sigmaOp groundState⟫_ℂ‖ ^ 2 = 0 := fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have h2 : 2 < n := by
        rcases lt_trichotomy n 2 with hlt2 | heq2 | hgt2
        · exfalso; apply hn.1
          have hpos : 0 < (n : ℕ) := n.pos
          have hlt' : (n : ℕ) < 2 := hlt2
          exact PNat.coe_inj.mp (by rw [PNat.one_coe]; omega)
        · exact absurd heq2 hn.2
        · exact hgt2
      rw [hnone n h2, norm_zero, sq, mul_zero]
    have htot : (1 : ℝ) =
        ∑ n ∈ ({1, 2} : Finset ℕ+), ‖⟪dirichletMode n, sigmaOp groundState⟫_ℂ‖ ^ 2 := by
      rw [← hsum.tsum_eq, tsum_eq_sum hsupp]
    rw [Finset.sum_pair (by decide : (1 : ℕ+) ≠ 2), ← groundState_def, ← excitedState_def,
      inner_groundState_sigmaOp_groundState, inner_excitedState_sigmaOp_groundState, norm_zero,
      sq, mul_zero, zero_add] at htot
    have hnorm_e : ‖((8 : ℝ) / (3 * Real.pi) : ℂ)‖ ^ 2 = 64 / (9 * Real.pi ^ 2) := by
      rw [show ((8 : ℝ) / (3 * Real.pi) : ℂ) = ((8 / (3 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    rw [hnorm_e] at htot
    linarith
  exact ⟨hnot, hex⟩

end Papers.arxiv_2502_14449

end

end
