module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheraz Ahmed Khan, Ramon Codina, Hauke
   Gravenkamp, "A variational multiscale approach to goal-oriented error estimation in finite
   element analysis of convection-diffusion-reaction equation problems", arXiv:2505.02946v1,
   https://arxiv.org/abs/2505.02946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.DirichletProblem

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Primal Convection-Diffusion-Reaction Problem and Galerkin Approximation

Formalization of Section 2.1 and Section 2.2 of Khan, Codina, and Gravenkamp
(`arXiv:2505.02946`):

1. **Strong CDR differential operators**: primal operator
   `\mathcal{L} u = -k \Delta u + a \cdot \nabla u + s u` and formal adjoint
   `\mathcal{L}^* v = -k \Delta v - a \cdot \nabla v + s v` on `EuclideanSpace ℝ ι`, together with
   the homogeneous Dirichlet boundary value problem.
2. **Weak CDR formulation on `H^1_0(\Omega)`**: primal bilinear form
   `B(u, v) = \int_\Omega (k \nabla u \cdot \nabla v + (a \cdot \nabla u) v + s u v) d\mu` and
   forcing functional `L(v) = \int_\Omega f v d\mu` realized on `TauCeti.W1p0 mu Omega 2`.
3. **Divergence-free convection skew-symmetry and unconditional coercivity**: when
   `\mathrm{div} a = 0` weakly on `\Omega`,
   `\int_\Omega (a \cdot \nabla u) v d\mu = -\int_\Omega u (a \cdot \nabla v) d\mu` for all
   `u, v \in H^1_0(\Omega)`, so `\int_\Omega (a \cdot \nabla v) v d\mu = 0` and `B` is coercive on
   `H^1_0(\Omega)` for every `k > 0`, `s \ge 0`, and bounded divergence-free field `a` (including
   convection-dominated regimes).
4. **Strong-to-weak Green's identity and Galerkin approximation**: Green's identity linking
   `\mathcal{L}` and `B`, Lax–Milgram well-posedness of the primal problem, conforming Galerkin
   approximations on closed subspaces `V_h \le H^1_0(\Omega)`, Galerkin orthogonality, and Céa's
   quasi-optimality estimate.

## Main declarations

* `Papers.arxiv_2505_02946.cdrStrongOp`, `Papers.arxiv_2505_02946.cdrAdjointOp`,
  `Papers.arxiv_2505_02946.IsStrongPrimalCDR`.
* `Papers.arxiv_2505_02946.cdrDiffMatrix`, `Papers.arxiv_2505_02946.cdrPrimalForm`,
  `Papers.arxiv_2505_02946.cdrPrimalFormL`, `Papers.arxiv_2505_02946.cdrForcing`,
  `Papers.arxiv_2505_02946.IsWeakPrimalCDR`.
* `Papers.arxiv_2505_02946.IsWeakDivFreeOn`,
  `Papers.arxiv_2505_02946.setIntegral_inner_grad_mul_eq_neg_of_isWeakDivFreeOn`,
  `Papers.arxiv_2505_02946.setIntegral_inner_grad_self_eq_zero_of_isWeakDivFreeOn`,
  `Papers.arxiv_2505_02946.isCoercive_cdrPrimalFormL_of_poincare`,
  `Papers.arxiv_2505_02946.existsUnique_isWeakPrimalCDR`.
* `Papers.arxiv_2505_02946.cdrPrimalForm_eq_setIntegral_cdrStrongOp`,
  `Papers.arxiv_2505_02946.isWeakPrimalCDR_of_isStrongPrimalCDR`.
* `Papers.arxiv_2505_02946.IsGalerkinPrimalCDR`,
  `Papers.arxiv_2505_02946.galerkinPrimalCDR`,
  `Papers.arxiv_2505_02946.existsUnique_isGalerkinPrimalCDR`,
  `Papers.arxiv_2505_02946.cdrPrimalForm_sub_galerkin_eq_zero`,
  `Papers.arxiv_2505_02946.norm_sub_galerkinPrimalCDR_le`.

## Source correspondence

* `main.tex`:
  * Section 2.1 (Eqs. (1), (3), (11)): `cdrStrongOp`, `cdrAdjointOp`, `IsStrongPrimalCDR`.
  * Section 2.2 (Eq. (4)): `cdrPrimalForm`, `cdrPrimalFormL`, `cdrForcing`,
    `IsWeakPrimalCDR`, `IsGalerkinPrimalCDR`, `existsUnique_isWeakPrimalCDR`,
    `existsUnique_isGalerkinPrimalCDR`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02946

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix Topology

/-! ### 1. Strong Convection-Diffusion-Reaction Operators -/

section StrongOperators

variable {ι : Type*} [Fintype ι]

/-- Strong stationary convection-diffusion-reaction differential operator
`\mathcal{L} u = -k \Delta u + a \cdot \nabla u + s u` on `EuclideanSpace ℝ ι`. -/
@[nolint defsWithUnderscore]
def cdrStrongOp (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  -k * Δ u x + ⟪a x, ∇ u x⟫_ℝ + s * u x

/-- Definitional unfolding of `cdrStrongOp`. -/
theorem cdrStrongOp_def (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cdrStrongOp k a s u x = -k * Δ u x + ⟪a x, ∇ u x⟫_ℝ + s * u x := by rfl

/-- Formal adjoint convection-diffusion-reaction differential operator
`\mathcal{L}^* v = -k \Delta v - a \cdot \nabla v + s v` on `EuclideanSpace ℝ ι`. -/
@[nolint defsWithUnderscore]
def cdrAdjointOp (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (v : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  -k * Δ v x - ⟪a x, ∇ v x⟫_ℝ + s * v x

/-- Definitional unfolding of `cdrAdjointOp`. -/
theorem cdrAdjointOp_def (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (v : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cdrAdjointOp k a s v x = -k * Δ v x - ⟪a x, ∇ v x⟫_ℝ + s * v x := by rfl

/-- The formal adjoint operator `\mathcal{L}^*` with velocity `a` coincides with the primal
operator `\mathcal{L}` with reversed velocity `-a`. -/
@[simp, grind =]
theorem cdrAdjointOp_eq_cdrStrongOp_neg (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (s : ℝ) (v : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cdrAdjointOp k a s v x = cdrStrongOp k (-a) s v x := by
  simp only [cdrAdjointOp_def, cdrStrongOp_def, Pi.neg_apply, inner_neg_left, sub_eq_add_neg]

@[simp, grind =]
theorem cdrStrongOp_zero (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (x : EuclideanSpace ℝ ι) : cdrStrongOp k a s 0 x = 0 := by
  have h0 : (0 : EuclideanSpace ℝ ι → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  simp [cdrStrongOp_def, h0, gradient]

@[grind =]
theorem cdrAdjointOp_zero (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (x : EuclideanSpace ℝ ι) : cdrAdjointOp k a s 0 x = 0 := by
  simp [cdrAdjointOp_eq_cdrStrongOp_neg]

private lemma gradient_add_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u v : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ∇ (u + v) x = ∇ u x + ∇ v x := by
  simp only [gradient, fderiv_add hu hv, map_add]

private lemma gradient_smul_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) :
    ∇ (c • u) x = c • ∇ u x := by
  simp only [gradient, fderiv_const_smul hu, map_smul]

/-- Linearity of `cdrStrongOp` under addition for `C^2` functions at `x`. -/
theorem cdrStrongOp_add (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {u v : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    cdrStrongOp k a s (u + v) x = cdrStrongOp k a s u x + cdrStrongOp k a s v x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hv1 : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  rw [cdrStrongOp_def, cdrStrongOp_def, cdrStrongOp_def, hu.laplacian_add hv,
    gradient_add_at hu1 hv1, inner_add_right, Pi.add_apply]
  ring

/-- Linearity of `cdrStrongOp` under scalar multiplication for `C^2` functions at `x`. -/
theorem cdrStrongOp_smul (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s c : ℝ)
    {u : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hu : ContDiffAt ℝ 2 u x) :
    cdrStrongOp k a s (c • u) x = c * cdrStrongOp k a s u x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  rw [cdrStrongOp_def, cdrStrongOp_def, InnerProductSpace.laplacian_smul c hu,
    gradient_smul_at c hu1, real_inner_smul_right, Pi.smul_apply, smul_eq_mul]
  ring

/-- Linearity of `cdrAdjointOp` under addition for `C^2` functions at `x`. -/
theorem cdrAdjointOp_add (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {u v : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    cdrAdjointOp k a s (u + v) x = cdrAdjointOp k a s u x + cdrAdjointOp k a s v x := by
  simp_rw [cdrAdjointOp_eq_cdrStrongOp_neg]
  exact cdrStrongOp_add k (-a) s hu hv

/-- Linearity of `cdrAdjointOp` under scalar multiplication for `C^2` functions at `x`. -/
theorem cdrAdjointOp_smul (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s c : ℝ)
    {u : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hu : ContDiffAt ℝ 2 u x) :
    cdrAdjointOp k a s (c • u) x = c * cdrAdjointOp k a s u x := by
  simp_rw [cdrAdjointOp_eq_cdrStrongOp_neg]
  exact cdrStrongOp_smul k (-a) s c hu

/-- Strong solution predicate for the stationary homogeneous Dirichlet convection-diffusion-reaction
boundary value problem `-k \Delta u + a \cdot \nabla u + s u = f` in `\Omega`, `u = 0` on
`\partial\Omega`. -/
@[nolint defsWithUnderscore] def IsStrongPrimalCDR (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f u : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Omega ∧ ContinuousOn u (closure (Omega : Set (EuclideanSpace ℝ ι))) ∧
    (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), u x = 0) ∧
    (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), cdrStrongOp k a s u x = f x)

/-- Definitional unfolding of `IsStrongPrimalCDR`. -/
theorem isStrongPrimalCDR_def (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ) (f u : EuclideanSpace ℝ ι → ℝ) :
    IsStrongPrimalCDR Omega k a s f u ↔
      ContDiffOn ℝ 2 u Omega ∧ ContinuousOn u (closure (Omega : Set (EuclideanSpace ℝ ι))) ∧
        (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), u x = 0) ∧
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), cdrStrongOp k a s u x = f x) := by rfl

end StrongOperators

/-! ### 2. Weak Formulation on `H^1_0(\Omega)` and Divergence-Free Integration by Parts -/

section WeakFormAndDivFree

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Isotropic scalar diffusion matrix field `x \mapsto k I` on `EuclideanSpace ℝ ι`. -/
@[nolint defsWithUnderscore]
def cdrDiffMatrix [DecidableEq ι] (k : ℝ) : EuclideanSpace ℝ ι → Matrix ι ι ℝ :=
  fun _ ↦ k • (1 : Matrix ι ι ℝ)

omit [Fintype ι] in
/-- Definitional unfolding of `cdrDiffMatrix`. -/
theorem cdrDiffMatrix_def [DecidableEq ι] (k : ℝ) (x : EuclideanSpace ℝ ι) :
    cdrDiffMatrix k x = k • (1 : Matrix ι ι ℝ) := by rfl

/-- Weak primal convection-diffusion-reaction bilinear form on `H^1_0(\Omega)`:
`B(u, v) = \int_\Omega (k \nabla u \cdot \nabla v + (a \cdot \nabla u) v + s u v) d\mu`. -/
@[nolint defsWithUnderscore]
def cdrPrimalForm [DecidableEq ι] (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u v : TauCeti.W1p0 mu Omega 2) : ℝ :=
  TauCeti.PDE.energyFormH1 (cdrDiffMatrix k) a (fun _ ↦ s)
    (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2)

/-- Definitional unfolding of `cdrPrimalForm`. -/
theorem cdrPrimalForm_def [DecidableEq ι] (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (s : ℝ) (u v : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k a s u v = TauCeti.PDE.energyFormH1 (cdrDiffMatrix k) a (fun _ ↦ s)
      (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) := by rfl

private lemma matrixBilinearForm_cdrDiffMatrix [DecidableEq ι] (k : ℝ) (x : EuclideanSpace ℝ ι)
    (η ξ : EuclideanSpace ℝ ι) :
    TauCeti.PDE.matrixBilinearForm (cdrDiffMatrix k x) η ξ = k * ⟪ξ, η⟫_ℝ := by
  rw [cdrDiffMatrix_def, TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Integral expansion of `cdrPrimalForm k a s u v` over `\Omega`. -/
theorem cdrPrimalForm_eq_setIntegral [DecidableEq ι] (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u v : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k a s u v =
      ∫ x in Omega,
        (k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
              TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ +
          ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
          s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu := by
  rw [cdrPrimalForm_def, TauCeti.PDE.energyFormH1_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    matrixBilinearForm_cdrDiffMatrix, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply]

omit [mu.IsAddHaarMeasure] in
/-- Essential boundedness of the CDR energy integrand from measurability and boundedness of `a`. -/
theorem memLp_cdrEnergyIntegrand [DecidableEq ι] (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (cdrDiffMatrix k x) (a x) s) ⊤
      (mu.restrict Omega) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := |k|) (beta := beta) (gamma := |s|)
    (abs_nonneg k) aestronglyMeasurable_const ha_meas aestronglyMeasurable_const
    (fun x _ η ξ ↦ ?_) ha_bound (fun _ _ ↦ le_rfl)
  rw [← TauCeti.PDE.matrixBilinearForm_apply, matrixBilinearForm_cdrDiffMatrix, abs_mul,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm ξ η).trans_eq (mul_comm ‖ξ‖ ‖η‖)) (abs_nonneg k)

/-- Bundled continuous bilinear form on `H^1_0(\Omega)` associated with `cdrPrimalForm`. -/
@[nolint defsWithUnderscore]
def cdrPrimalFormL [DecidableEq ι] (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] TauCeti.W1p0 mu Omega 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 (memLp_cdrEnergyIntegrand k s ha_meas ha_bound)

@[simp, grind =]
theorem cdrPrimalFormL_apply [DecidableEq ι] (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u v : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalFormL k s ha_meas ha_bound u v = cdrPrimalForm k a s u v := by
  simp only [cdrPrimalFormL, TauCeti.PDE.energyFormH1L0_apply, cdrPrimalForm_def]

/-- Primal forcing linear functional `L(v) = \int_\Omega f v d\mu` on `H^1_0(\Omega)`. -/
@[nolint defsWithUnderscore]
def cdrForcing (f : Lp ℝ 2 (mu.restrict Omega)) : StrongDual ℝ (TauCeti.W1p0 mu Omega 2) :=
  TauCeti.PDE.dirichletForcing f

/-- Definitional unfolding of `cdrForcing`. -/
theorem cdrForcing_def (f : Lp ℝ 2 (mu.restrict Omega)) :
    cdrForcing f = TauCeti.PDE.dirichletForcing f := by rfl

/-- Integral evaluation of `cdrForcing f v = \int_\Omega f v d\mu`. -/
theorem cdrForcing_eq_setIntegral (f : Lp ℝ 2 (mu.restrict Omega)) (v : TauCeti.W1p0 mu Omega 2) :
    cdrForcing f v = ∫ x in Omega, f x * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu :=
  TauCeti.PDE.dirichletForcing_apply_eq_setIntegral f v

/-- Weak formulation of the stationary primal CDR problem: find `u \in H^1_0(\Omega)` such that
`B(u, v) = L(v)` for all `v \in H^1_0(\Omega)`. -/
@[nolint defsWithUnderscore]
def IsWeakPrimalCDR [DecidableEq ι] (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : TauCeti.W1p0 mu Omega 2) : Prop :=
  ∀ v : TauCeti.W1p0 mu Omega 2, cdrPrimalForm k a s u v = cdrForcing f v

/-- Definitional unfolding of `IsWeakPrimalCDR`. -/
theorem isWeakPrimalCDR_def [DecidableEq ι] (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : TauCeti.W1p0 mu Omega 2) :
    IsWeakPrimalCDR k a s f u ↔
      ∀ v : TauCeti.W1p0 mu Omega 2, cdrPrimalForm k a s u v = cdrForcing f v := by rfl

/-- Weakly divergence-free vector field predicate on `\Omega`: `a` admits a weak Fréchet
derivative `G` on `\Omega` whose trace vanishes pointwise on `\Omega`. -/
@[nolint defsWithUnderscore]
def IsWeakDivFreeOn (mu : Measure (EuclideanSpace ℝ ι)) (Omega : Opens (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  ∃ G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
    TauCeti.HasWeakFDerivOn mu Omega a G ∧
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        LinearMap.trace ℝ (EuclideanSpace ℝ ι) (G x) = 0

/-- Definitional unfolding of `IsWeakDivFreeOn`. -/
theorem isWeakDivFreeOn_def (mu : Measure (EuclideanSpace ℝ ι))
    (Omega : Opens (EuclideanSpace ℝ ι)) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsWeakDivFreeOn mu Omega a ↔
      ∃ G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
        TauCeti.HasWeakFDerivOn mu Omega a G ∧
          ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
            LinearMap.trace ℝ (EuclideanSpace ℝ ι) (G x) = 0 := by rfl

/-- A `C^1` vector field on `\Omega` whose classical divergence vanishes pointwise on `\Omega` is
weakly divergence-free on `\Omega`. -/
theorem isWeakDivFreeOn_of_contDiffOn {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha : ContDiffOn ℝ 1 a Omega)
    (hdiv : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      LinearMap.trace ℝ (EuclideanSpace ℝ ι) (fderiv ℝ a x) = 0) :
    IsWeakDivFreeOn mu Omega a := by
  refine ⟨fderiv ℝ a, TauCeti.hasWeakFDerivOn_of_differentiableOn
    ((ha.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).locallyIntegrableOn
      Omega.isOpen.measurableSet)
    (fun x hx ↦ (ha.differentiableOn (by simp)).differentiableAt (Omega.isOpen.mem_nhds hx)),
    hdiv⟩

omit [mu.IsAddHaarMeasure] in
/-- The negative `-a` of a weakly divergence-free vector field is weakly divergence-free. -/
theorem IsWeakDivFreeOn.neg {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha : IsWeakDivFreeOn mu Omega a) : IsWeakDivFreeOn mu Omega (-a) := by
  obtain ⟨G, hG, htr⟩ := ha
  refine ⟨-G, hG.neg, fun x hx ↦ ?_⟩
  rw [Pi.neg_apply]
  change LinearMap.trace ℝ (EuclideanSpace ℝ ι)
    (-(G x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)) = 0
  rw [map_neg, htr x hx, neg_zero]

private lemma integrableOn_inner_grad_mul (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u v : TauCeti.W1p mu Omega 2) :
    IntegrableOn (fun x ↦ ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x) Omega mu := by
  have hint : Integrable (fun x ↦ beta * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.value v x‖))
      (mu.restrict Omega) :=
    ((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.value v)).norm).const_mul beta
  refine hint.mono' ((ha_meas.inner (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (ha_bound x hx) (norm_nonneg _)))
    (abs_nonneg _)

private lemma gradient_ofTestFunctionₗ_ae (φ : 𝓓(Omega, ℝ)) :
    TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ) =ᵐ[mu.restrict Omega]
      ∇ (φ : EuclideanSpace ℝ ι → ℝ) := by
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
  exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ

omit [mu.IsAddHaarMeasure] in
private lemma locallyIntegrableOn_inner_grad_testFunction
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hG : TauCeti.HasWeakFDerivOn mu Omega a G) (φ : 𝓓(Omega, ℝ)) :
    LocallyIntegrableOn (fun x ↦ ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) Omega mu := by
  have hcont : ContinuousOn (fun x ↦ innerSL ℝ (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)) Omega :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).continuous.comp
      (φ.contDiff.continuous_gradient (by simp))).continuousOn
  have hloc := hG.locallyIntegrableOn.continuousOn_clm_apply Omega.isOpen.isLocallyClosed hcont
  intro x hx
  refine (hloc x hx).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [innerSL_apply_apply, real_inner_comm]

omit [mu.IsAddHaarMeasure] in
private lemma setIntegral_inner_grad_mul_testFunctions
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hdiv : IsWeakDivFreeOn mu Omega a)
    (φ ψ : 𝓓(Omega, ℝ)) :
    ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ * (ψ : EuclideanSpace ℝ ι → ℝ) x ∂mu =
      -∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
        ⟪a x, ∇ (ψ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  obtain ⟨G, hG, htr⟩ := hdiv
  let χ : 𝓓(Omega, ℝ) := TestFunction.smulLeftCLM φ.contDiff ψ
  have hχ_coe : (χ : EuclideanSpace ℝ ι → ℝ) =
      fun x ↦ (φ : EuclideanSpace ℝ ι → ℝ) x * (ψ : EuclideanSpace ℝ ι → ℝ) x := by
    ext x; simp [χ, smul_eq_mul]
  have hχ_grad : ∀ x, ∇ (χ : EuclideanSpace ℝ ι → ℝ) x =
      (φ : EuclideanSpace ℝ ι → ℝ) x • ∇ (ψ : EuclideanSpace ℝ ι → ℝ) x +
        (ψ : EuclideanSpace ℝ ι → ℝ) x • ∇ (φ : EuclideanSpace ℝ ι → ℝ) x := by
    intro x
    have hφd : DifferentiableAt ℝ (φ : EuclideanSpace ℝ ι → ℝ) x :=
      φ.contDiff.differentiable (by simp) x
    have hψd : DifferentiableAt ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x :=
      ψ.contDiff.differentiable (by simp) x
    rw [hχ_coe]
    apply ext_inner_right ℝ; intro w
    rw [inner_gradient_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_gradient_left, inner_gradient_left]
    have hmul : HasFDerivAt
        (fun y ↦ (φ : EuclideanSpace ℝ ι → ℝ) y * (ψ : EuclideanSpace ℝ ι → ℝ) y)
        ((φ : EuclideanSpace ℝ ι → ℝ) x • fderiv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x +
          (ψ : EuclideanSpace ℝ ι → ℝ) x • fderiv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x) x :=
      hφd.hasFDerivAt.mul hψd.hasFDerivAt
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hibp := hG.integral_inner_gradient_eq_neg_integral_smul_trace χ
  have hzero : ∫ x, (χ : EuclideanSpace ℝ ι → ℝ) x •
      LinearMap.trace ℝ (EuclideanSpace ℝ ι) (G x) ∂mu = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
    · simp [htr x hx]
    · simp [χ.zero_on_compl hx]
  rw [hzero, neg_zero] at hibp
  have hint1 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ ι → ℝ) x *
      ⟪a x, ∇ (ψ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) mu := by
    simpa only [smul_eq_mul] using
      φ.integrable_smul (locallyIntegrableOn_inner_grad_testFunction hG ψ)
  have hint2 : Integrable (fun x ↦ ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
      (ψ : EuclideanSpace ℝ ι → ℝ) x) mu := by
    simpa only [smul_eq_mul, mul_comm] using
      ψ.integrable_smul (locallyIntegrableOn_inner_grad_testFunction hG φ)
  have hsplit : ∫ x, ⟪∇ (χ : EuclideanSpace ℝ ι → ℝ) x, a x⟫_ℝ ∂mu =
      (∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x * ⟪a x, ∇ (ψ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) +
      (∫ x, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ * (ψ : EuclideanSpace ℝ ι → ℝ) x ∂mu) := by
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [hχ_grad x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (∇ (ψ : EuclideanSpace ℝ ι → ℝ) x) (a x),
      real_inner_comm (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (a x)]
    ring
  rw [hsplit] at hibp
  have hO1 : ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
      (ψ : EuclideanSpace ℝ ι → ℝ) x ∂mu =
      ∫ x, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ * (ψ : EuclideanSpace ℝ ι → ℝ) x ∂mu :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [ψ.zero_on_compl hx]
  have hO2 : ∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
      ⟪a x, ∇ (ψ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu =
      ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x * ⟪a x, ∇ (ψ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [φ.zero_on_compl hx]
  rw [hO1, hO2]
  linarith

private lemma continuous_setIntegral_inner_grad_left
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (v : TauCeti.W1p mu Omega 2) :
    Continuous fun u : TauCeti.W1p mu Omega 2 ↦
      ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x ∂mu := by
  let L : TauCeti.W1p mu Omega 2 →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x ∂mu
      map_add' := fun u₁ u₂ ↦ by
        rw [← integral_add (integrableOn_inner_grad_mul a ha_meas ha_bound u₁ v)
          (integrableOn_inner_grad_mul a ha_meas ha_bound u₂ v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u₁) (TauCeti.W1p.gradient u₂)] with x hx
        rw [TauCeti.W1p.gradient_add, hx, Pi.add_apply, inner_add_right, add_mul]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hg : TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
          simp only [← TauCeti.W1p.gradientL_apply, map_smul]
        filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient u)] with x hx
        rw [hg, hx, Pi.smul_apply, real_inner_smul_right]
        ring }
  by_cases hne : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hbeta : 0 ≤ beta := (norm_nonneg _).trans (ha_bound x₀ hx₀)
    refine (L.mkContinuous (beta * ‖TauCeti.W1p.value v‖) fun u ↦ ?_).continuous
    change |∫ x in Omega, ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x ∂mu| ≤
      beta * ‖TauCeti.W1p.value v‖ * ‖u‖
    have hint := integrableOn_inner_grad_mul a ha_meas ha_bound u v
    have hcs : ∫ x in Omega, ‖TauCeti.W1p.gradient u x‖ * |TauCeti.W1p.value v x| ∂mu ≤
        ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value v‖ := by
      let gLp := (Lp.memLp (TauCeti.W1p.gradient u)).norm.toLp
        (fun x ↦ ‖TauCeti.W1p.gradient u x‖)
      let vLp := (Lp.memLp (TauCeti.W1p.value v)).norm.toLp
        (fun x ↦ ‖TauCeti.W1p.value v x‖)
      have hinner : ⟪gLp, vLp⟫_ℝ =
          ∫ x in Omega, ‖TauCeti.W1p.gradient u x‖ * |TauCeti.W1p.value v x| ∂mu := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp (TauCeti.W1p.gradient u)).norm.coeFn_toLp,
          (Lp.memLp (TauCeti.W1p.value v)).norm.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, mul_comm]
      have hbound := le_trans (le_abs_self ⟪gLp, vLp⟫_ℝ) (abs_real_inner_le_norm gLp vLp)
      have hn1 : ‖gLp‖ = ‖TauCeti.W1p.gradient u‖ := by
        rw [Lp.norm_toLp _ (Lp.memLp _).norm, eLpNorm_norm]
        · rfl
        · exact Lp.aestronglyMeasurable _
      have hn2 : ‖vLp‖ = ‖TauCeti.W1p.value v‖ := by
        rw [Lp.norm_toLp _ (Lp.memLp _).norm, eLpNorm_norm]
        · rfl
        · exact Lp.aestronglyMeasurable _
      rw [hinner, hn1, hn2] at hbound
      exact hbound
    calc
      |∫ x in Omega, ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x ∂mu|
          ≤ ∫ x in Omega, |⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x| ∂mu :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x in Omega, beta * (‖TauCeti.W1p.gradient u x‖ * |TauCeti.W1p.value v x|) ∂mu := by
        refine integral_mono_ae hint.abs
          ((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_mul
            (Lp.memLp (TauCeti.W1p.value v)).abs |>.const_mul beta) ?_
        filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
        rw [abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ha_bound x hx)
            (norm_nonneg _))) (abs_nonneg _)
      _ = beta * ∫ x in Omega, ‖TauCeti.W1p.gradient u x‖ * |TauCeti.W1p.value v x| ∂mu :=
        integral_const_mul beta _
      _ ≤ beta * (‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value v‖) :=
        mul_le_mul_of_nonneg_left hcs hbeta
      _ ≤ beta * (‖u‖ * ‖TauCeti.W1p.value v‖) := by
        gcongr; exact TauCeti.W1p.norm_gradient_le u
      _ = beta * ‖TauCeti.W1p.value v‖ * ‖u‖ := by ring
  · rw [not_nonempty_iff_eq_empty] at hne
    have hL : (L : TauCeti.W1p mu Omega 2 → ℝ) = 0 := by
      ext u; simp [L, hne]
    exact continuous_zero.congr fun u ↦ (congrFun hL u).symm

private lemma continuous_setIntegral_inner_grad_right
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : TauCeti.W1p mu Omega 2) :
    Continuous fun v : TauCeti.W1p mu Omega 2 ↦
      -∫ x in Omega, TauCeti.W1p.value u x * ⟪a x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu := by
  have h := (continuous_setIntegral_inner_grad_left a ha_meas ha_bound u).neg
  refine h.congr fun v ↦ congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _))

private lemma continuous_setIntegral_inner_grad_value_right
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u : TauCeti.W1p mu Omega 2) :
    Continuous fun v : TauCeti.W1p mu Omega 2 ↦
      ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x ∂mu := by
  have hmem : MemLp (fun x ↦ ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ) 2 (mu.restrict Omega) := by
    by_cases hne : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hbeta : 0 ≤ beta := (norm_nonneg _).trans (ha_bound x₀ hx₀)
      refine ((Lp.memLp (TauCeti.W1p.gradient u)).norm.const_mul beta).mono'
        (ha_meas.inner (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (ha_bound x hx) (norm_nonneg _))
    · rw [not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have h : (fun v : TauCeti.W1p mu Omega 2 ↦
      ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x ∂mu) =
      fun v ↦ ⟪hmem.toLp _, TauCeti.W1p.valueL v⟫_ℝ := by
    ext v
    rw [TauCeti.W1p.valueL_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h]
  exact (innerSL ℝ (hmem.toLp _)).continuous.comp TauCeti.W1p.valueL.continuous

/-- **Skew-symmetry of divergence-free convection on `H^1_0(\Omega)`**: when `a` is essentially
bounded and weakly divergence-free on `\Omega`,
`\int_\Omega (a \cdot \nabla u) v d\mu = -\int_\Omega u (a \cdot \nabla v) d\mu` for all
`u, v \in H^1_0(\Omega)`. -/
theorem setIntegral_inner_grad_mul_eq_neg_of_isWeakDivFreeOn
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a) (u v : TauCeti.W1p0 mu Omega 2) :
    ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu =
      -∫ x in Omega, TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
        ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu := by
  have step1 : ∀ φ : 𝓓(Omega, ℝ), ∀ w : TauCeti.W1p0 mu Omega 2,
      ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
          TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu =
        -∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
          ⟪a x, TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu := by
    intro φ w
    obtain ⟨φw, hφv, hφg⟩ : ∃ φw : TauCeti.W1p mu Omega 2,
        TauCeti.W1p.value φw =ᵐ[mu.restrict Omega] (φ : EuclideanSpace ℝ ι → ℝ) ∧
        TauCeti.W1p.gradient φw =ᵐ[mu.restrict Omega] ∇ (φ : EuclideanSpace ℝ ι → ℝ) :=
      ⟨TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ,
        TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) φ,
        gradient_ofTestFunctionₗ_ae φ⟩
    have hclosed : IsClosed {z : TauCeti.W1p mu Omega 2 |
        (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient φw x⟫_ℝ * TauCeti.W1p.value z x ∂mu) =
        (-∫ x in Omega, TauCeti.W1p.value φw x * ⟪a x, TauCeti.W1p.gradient z x⟫_ℝ ∂mu)} :=
      isClosed_eq
        (continuous_setIntegral_inner_grad_value_right a ha_meas ha_bound φw)
        (continuous_setIntegral_inner_grad_right a ha_meas ha_bound φw)
    have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ by
      simp only [Set.mem_ofPred_eq]
      have hl : ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient φw x⟫_ℝ *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 ψ) x ∂mu =
          ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
            (ψ : EuclideanSpace ℝ ι → ℝ) x ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hφg,
          TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) (mu := mu) (Omega := Omega) ψ]
          with x hx1 hx2
        rw [hx1, hx2]
      have hr : -∫ x in Omega, TauCeti.W1p.value φw x *
          ⟪a x, TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 ψ) x⟫_ℝ ∂mu =
          -∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
            ⟪a x, ∇ (ψ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
        refine congrArg Neg.neg (integral_congr_ae ?_)
        filter_upwards [hφv, gradient_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) ψ]
          with x hx1 hx2
        rw [hx1, hx2]
      rw [hl, hr]
      exact setIntegral_inner_grad_mul_testFunctions hdiv φ ψ) w.2
    simp only [Set.mem_ofPred_eq] at hmem
    have hl' : ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient φw x⟫_ℝ *
        TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu =
        ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
          TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [hφg] with x hx; rw [hx]
    have hr' : -∫ x in Omega, TauCeti.W1p.value φw x *
        ⟪a x, TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
        -∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
          ⟪a x, TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu := by
      refine congrArg Neg.neg (integral_congr_ae ?_)
      filter_upwards [hφv] with x hx; rw [hx]
    exact hl'.symm.trans (hmem.trans hr')
  have hclosed2 : IsClosed {z : TauCeti.W1p mu Omega 2 |
      (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient z x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) =
      (-∫ x in Omega, TauCeti.W1p.value z x *
          ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu)} :=
    isClosed_eq
      (continuous_setIntegral_inner_grad_left a ha_meas ha_bound v)
      ((continuous_setIntegral_inner_grad_value_right a ha_meas ha_bound v).neg.congr
        fun z ↦ congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)))
  have hmem2 := TauCeti.w1p0Submodule_subset_of_isClosed hclosed2 (fun φ ↦ by
    simp only [Set.mem_ofPred_eq]
    have hl : ∫ x in Omega,
        ⟪a x, TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ) x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu =
        ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [gradient_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) φ] with x hx
      rw [hx]
    have hr : -∫ x in Omega,
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ) x *
        ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
        -∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
          ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu := by
      refine congrArg Neg.neg (integral_congr_ae ?_)
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) (mu := mu) (Omega := Omega) φ]
        with x hx
      rw [hx]
    rw [hl, hr]
    exact step1 φ v) u.2
  simpa only [Set.mem_ofPred_eq] using hmem2

/-- **Skew-symmetry cancellation on the diagonal**: when `a` is essentially bounded and weakly
divergence-free on `\Omega`, `\int_\Omega (a \cdot \nabla v) v d\mu = 0` for all
`v \in H^1_0(\Omega)`. -/
theorem setIntegral_inner_grad_self_eq_zero_of_isWeakDivFreeOn
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a) (v : TauCeti.W1p0 mu Omega 2) :
    ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu = 0 := by
  have h := setIntegral_inner_grad_mul_eq_neg_of_isWeakDivFreeOn ha_meas ha_bound hdiv v v
  have hcomm : ∫ x in Omega, TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
      ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  linarith

end WeakFormAndDivFree

/-! ### 3. Unconditional Coercivity, Lax–Milgram Solvability, and Green's Identity -/

section CoercivityAndGalerkin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Diagonal energy identity for `cdrPrimalForm` with divergence-free convection:
`B(v, v) = k \|\nabla v\|_{L^2(\Omega)}^2 + s \|v\|_{L^2(\Omega)}^2`. -/
theorem cdrPrimalForm_self_eq_of_isWeakDivFreeOn (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a) (v : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k a s v v =
      k * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
  have hint1 : IntegrableOn (fun x ↦ k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
      TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ) Omega mu :=
    (L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2))
      (TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2))).const_mul k
  have hint2 : IntegrableOn (fun x ↦ ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
      TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu :=
    integrableOn_inner_grad_mul a ha_meas ha_bound v v
  have hint3 : IntegrableOn (fun x ↦ s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
      TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu := by
    refine IntegrableOn.congr_fun_ae
      ((Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2))).integrable_sq.const_mul s) ?_
    filter_upwards with x
    simp only [sq]
    ring
  have hfun_eq : (∫ x in Omega,
      (k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ +
        ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
        s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu) =
      (∫ x in Omega, k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) +
      (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) +
      (∫ x in Omega, s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) := by
    have h1 : (∫ x in Omega,
        (k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
              TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ +
          ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
          s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu) =
        (∫ x in Omega,
          (k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
                TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ +
            ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
              TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu) +
        (∫ x in Omega, s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) :=
      integral_add (hint1.add hint2) hint3
    have h2 : (∫ x in Omega,
        (k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
              TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ +
          ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu) =
        (∫ x in Omega, k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) +
        (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) :=
      integral_add hint1 hint2
    rw [h1, h2]
  rw [cdrPrimalForm_eq_setIntegral, hfun_eq,
    setIntegral_inner_grad_self_eq_zero_of_isWeakDivFreeOn ha_meas ha_bound hdiv v, add_zero]
  have hg : ∫ x in Omega, k * ⟪TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x,
      TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
      k * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
    rw [integral_const_mul, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact congrArg (k * ·) (integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq _))
  have hv : ∫ x in Omega, s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
      TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu =
      s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
    have hpt : (fun x ↦ s * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) =
        fun x ↦ s * (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ^ 2 := by
      ext x; ring
    rw [hpt, integral_const_mul, TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  rw [hg, hv]

/-- **Unconditional coercivity of `cdrPrimalFormL` under Poincaré inequality**: for any `k > 0`,
`s \ge 0`, and bounded weakly divergence-free velocity field `a` (with no smallness restriction
on `a`), `cdrPrimalFormL` is coercive on `H^1_0(\Omega)` with constant `k / (P^2 + 1)`. -/
theorem isCoercive_cdrPrimalFormL_of_poincare {k s P : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    (hpoincare : ∀ v : TauCeti.W1p0 mu Omega 2,
      ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ≤
        P * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖) :
    IsCoercive (cdrPrimalFormL k s ha_meas ha_bound) := by
  refine ⟨k / (P ^ 2 + 1), by positivity, fun v ↦ ?_⟩
  rw [cdrPrimalFormL_apply, cdrPrimalForm_self_eq_of_isWeakDivFreeOn k s ha_meas ha_bound hdiv v]
  have hp : ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 ≤
      P ^ 2 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
    have h1 := hpoincare v
    have h0 : 0 ≤ ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ := norm_nonneg _
    nlinarith
  have hnorm : ‖v‖ * ‖v‖ =
      ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
    rw [← sq]
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (v : TauCeti.W1p mu Omega 2)
  have hle : ‖v‖ * ‖v‖ ≤
      (P ^ 2 + 1) * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
    rw [hnorm]; linarith
  have hdiv_le : ‖v‖ * ‖v‖ / (P ^ 2 + 1) ≤
      ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs_nonneg : 0 ≤ s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by positivity
  calc
    k / (P ^ 2 + 1) * ‖v‖ * ‖v‖ = k * (‖v‖ * ‖v‖ / (P ^ 2 + 1)) := by ring
    _ ≤ k * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hdiv_le hk.le
    _ ≤ k * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 :=
      le_add_of_nonneg_right hs_nonneg

/-- Coercivity of `cdrPrimalFormL` on any ball-contained Euclidean domain (with Lebesgue measure)
for any `k > 0`, `s \ge 0`, and bounded weakly divergence-free velocity `a`. -/
theorem isCoercive_cdrPrimalFormL_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R k s : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    (hk : 0 < k) (hs : 0 ≤ s)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (ha_meas : AEStronglyMeasurable a (volume.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn volume Omega a) :
    IsCoercive (cdrPrimalFormL (mu := volume) (Omega := Omega) k s ha_meas ha_bound) :=
  isCoercive_cdrPrimalFormL_of_poincare hk hs ha_meas ha_bound hdiv
    (fun v ↦ TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hOmega v.2)

/-- Weak primal CDR solution produced by Lax–Milgram from coercivity of `cdrPrimalFormL`. -/
@[nolint defsWithUnderscore]
def weakPrimalCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrPrimalFormL k s ha_meas ha_bound))
    (f : Lp ℝ 2 (mu.restrict Omega)) : TauCeti.W1p0 mu Omega 2 :=
  hcoer.solutionOfFunctional (cdrForcing f)

/-- Existence and uniqueness of the weak primal CDR solution in `H^1_0(\Omega)` whenever
`cdrPrimalFormL` is coercive. -/
theorem existsUnique_isWeakPrimalCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrPrimalFormL k s ha_meas ha_bound))
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : TauCeti.W1p0 mu Omega 2, IsWeakPrimalCDR k a s f u := by
  simpa only [IsWeakPrimalCDR, cdrPrimalFormL_apply] using
    hcoer.existsUnique_forall_eq (cdrForcing f)

/-- `weakPrimalCDR` satisfies `IsWeakPrimalCDR`. -/
theorem isWeakPrimalCDR_weakPrimalCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrPrimalFormL k s ha_meas ha_bound))
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    IsWeakPrimalCDR k a s f (weakPrimalCDR hcoer f) := by
  intro v
  rw [← cdrPrimalFormL_apply k s ha_meas ha_bound]
  exact hcoer.apply_solutionOfFunctional_eq (cdrForcing f) v

/-- CDR bilinear form on the full Sobolev space `H^1(\Omega)` (`TauCeti.W1p mu Omega 2`),
without requiring boundary vanishing on either argument. -/
@[nolint defsWithUnderscore] def cdrBilinearFormW1p (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u v : TauCeti.W1p mu Omega 2) : ℝ :=
  TauCeti.PDE.energyFormH1 (cdrDiffMatrix k) a (fun _ ↦ s) u v

/-- Definitional unfolding of `cdrBilinearFormW1p`. -/
theorem cdrBilinearFormW1p_def (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u v : TauCeti.W1p mu Omega 2) :
    cdrBilinearFormW1p k a s u v =
      TauCeti.PDE.energyFormH1 (cdrDiffMatrix k) a (fun _ ↦ s) u v := by rfl

/-- Compatibility of `cdrBilinearFormW1p` with `cdrPrimalForm` on `H^1_0(\Omega)`. -/
@[simp, grind =]
theorem cdrBilinearFormW1p_coe_w1p0 (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u v : TauCeti.W1p0 mu Omega 2) :
    cdrBilinearFormW1p k a s (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
      cdrPrimalForm k a s u v := by rfl

/-- Set-integral expansion of `cdrBilinearFormW1p` over `\Omega`. -/
theorem cdrBilinearFormW1p_eq_setIntegral (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (u v : TauCeti.W1p mu Omega 2) :
    cdrBilinearFormW1p k a s u v =
      ∫ x in Omega,
        (k * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
          ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x +
          s * TauCeti.W1p.value u x * TauCeti.W1p.value v x) ∂mu := by
  rw [cdrBilinearFormW1p_def, TauCeti.PDE.energyFormH1_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    matrixBilinearForm_cdrDiffMatrix, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply]

omit [DecidableEq ι] in
private lemma w1p_gradient_ae_eq_gradient_of_contDiffOn
    {u : TauCeti.W1p mu Omega 2} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiffOn ℝ 2 w Omega)
    (hu : TauCeti.W1p.value u =ᵐ[mu.restrict Omega] w) :
    TauCeti.W1p.gradient u =ᵐ[mu.restrict Omega] ∇ w := by
  have hweak_u := (TauCeti.W1p.hasWeakFDerivOn u).congr_ae hu
  have hweak_w : TauCeti.HasWeakFDerivOn mu Omega w (fun x ↦ innerSL ℝ (∇ w x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hw.of_le one_le_two)
  filter_upwards [hweak_u.ae_eq hweak_w] with x hx
  exact ext_inner_left ℝ fun y ↦ by
    rw [real_inner_comm]
    simpa [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.mp hx y

/-- **One-sided strong Green's identity**: for ANY `u \in H^1(\Omega)` (not required to vanish on
`\partial\Omega`) agreeing a.e. with a `C^2(\Omega)` function `w` with `\Delta w \in L^2(\Omega)`,
and any test function `v \in H^1_0(\Omega)`,
`B(u, v) = \int_\Omega (\mathcal{L} w) v \, d\mu`. -/
theorem cdrBilinearFormW1p_eq_setIntegral_cdrStrongOp (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {u : TauCeti.W1p mu Omega 2} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiffOn ℝ 2 w Omega)
    (hu : TauCeti.W1p.value u =ᵐ[mu.restrict Omega] w)
    (hΔ : MemLp (Δ w) 2 (mu.restrict Omega))
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (v : TauCeti.W1p0 mu Omega 2) :
    cdrBilinearFormW1p k a s u (v : TauCeti.W1p mu Omega 2) =
      ∫ x in Omega, cdrStrongOp k a s w x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
  have hgreen := TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
    (mu := mu) (Omega := Omega) hw hu hΔ v
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] at hgreen
  have hg_ae := w1p_gradient_ae_eq_gradient_of_contDiffOn hw hu
  have hgrad_inner : ∫ x in Omega, k * ⟪TauCeti.W1p.gradient u x,
      TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
      ∫ x in Omega, (-k * Δ w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
    have hl : ∫ x in Omega, k * ⟪TauCeti.W1p.gradient u x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
        k * ∫ x in Omega, TauCeti.PDE.matrixBilinearForm (1 : Matrix ι ι ℝ)
          (TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x)
          (TauCeti.W1p.gradient u x) ∂mu := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [TauCeti.PDE.matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
    rw [hl, hgreen, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hint_diff : IntegrableOn (fun x ↦ (-k * Δ w x) *
      TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu :=
    (hΔ.const_mul (-k)).integrable_mul (Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)))
  have hint_conv : IntegrableOn (fun x ↦
      ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu :=
    integrableOn_inner_grad_mul a ha_meas ha_bound u (v : TauCeti.W1p mu Omega 2)
  have hint_react : IntegrableOn (fun x ↦
      (s * TauCeti.W1p.value u x) *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu :=
    ((Lp.memLp (TauCeti.W1p.value u)).const_mul s).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)))
  have hconv_eq : ∫ x in Omega,
      ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, ⟪a x, ∇ w x⟫_ℝ * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
    refine integral_congr_ae ?_; filter_upwards [hg_ae] with x hx; rw [hx]
  have hreact_eq : ∫ x in Omega,
      (s * TauCeti.W1p.value u x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, (s * w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
    refine integral_congr_ae ?_; filter_upwards [hu] with x hx; rw [hx]
  have hint1' : IntegrableOn (fun x ↦ k *
      ⟪TauCeti.W1p.gradient u x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ) Omega mu := by
    have hu2 := Lp.memLp (TauCeti.W1p.gradient u)
    have hv2 := Lp.memLp (TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2))
    refine (hu2.norm.integrable_mul hv2.norm).const_mul |k| |>.mono'
      (((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)).const_mul k) ?_
    filter_upwards with x
    change |k * ⟪TauCeti.W1p.gradient u x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ| ≤
      |k| * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x‖)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg k)
  have hint_conv' : IntegrableOn (fun x ↦ ⟪a x, ∇ w x⟫_ℝ *
      TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu :=
    hint_conv.congr_fun_ae (by filter_upwards [hg_ae] with x hx; rw [hx])
  have hint_react' : IntegrableOn (fun x ↦ (s * w x) *
      TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu :=
    hint_react.congr_fun_ae (by filter_upwards [hu] with x hx; rw [hx])
  have hL : (∫ x in Omega,
      (k * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ +
        ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
        s * TauCeti.W1p.value u x * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu) =
      (∫ x in Omega, k * ⟪TauCeti.W1p.gradient u x,
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) +
      (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient u x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) +
      (∫ x in Omega, (s * TauCeti.W1p.value u x) *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) :=
    (integral_add (hint1'.add hint_conv) hint_react).trans
      (congrArg (· + _) (integral_add hint1' hint_conv))
  have hR' : (∫ x in Omega,
      ((-k * Δ w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
        ⟪a x, ∇ w x⟫_ℝ * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
        (s * w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu) =
      (∫ x in Omega, (-k * Δ w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) +
      (∫ x in Omega, ⟪a x, ∇ w x⟫_ℝ * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) +
      (∫ x in Omega, (s * w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) :=
    (integral_add (hint_diff.add hint_conv') hint_react').trans
      (congrArg (· + _) (integral_add hint_diff hint_conv'))
  have hR : (∫ x in Omega, (-k * Δ w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) +
      (∫ x in Omega, ⟪a x, ∇ w x⟫_ℝ * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) +
      (∫ x in Omega, (s * w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) =
      ∫ x in Omega, cdrStrongOp k a s w x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
    rw [← hR']
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change (-k * Δ w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
        ⟪a x, ∇ w x⟫_ℝ * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
        (s * w x) * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x =
      cdrStrongOp k a s w x * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x
    rw [cdrStrongOp_def]; ring
  rw [cdrBilinearFormW1p_eq_setIntegral, hL, hgrad_inner, hconv_eq, hreact_eq, hR]

/-- **Green's identity for the strong CDR operator**: if `u \in H^1_0(\Omega)` agrees a.e. on
`\Omega` with a `C^2(\Omega)` function `w` whose Laplacian lies in `L^2(\Omega)`, then for every
`v \in H^1_0(\Omega)`, `B(u, v) = \int_\Omega (\mathcal{L} w) v d\mu`. -/
theorem cdrPrimalForm_eq_setIntegral_cdrStrongOp (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {u : TauCeti.W1p0 mu Omega 2} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiffOn ℝ 2 w Omega)
    (hu : TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict Omega] w)
    (hΔ : MemLp (Δ w) 2 (mu.restrict Omega))
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (v : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k a s u v =
      ∫ x in Omega, cdrStrongOp k a s w x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
  rw [← cdrBilinearFormW1p_coe_w1p0]
  exact cdrBilinearFormW1p_eq_setIntegral_cdrStrongOp k a s hw hu hΔ ha_meas ha_bound v

/-- Every classical/strong CDR solution on a bounded domain `Omega` (with `Δ w ∈ L^2(\Omega)`)
is a weak CDR solution in `H^1_0(\Omega)`. -/
theorem isWeakPrimalCDR_of_isStrongPrimalCDR
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {f : Lp ℝ 2 (mu.restrict Omega)} {w_f w : EuclideanSpace ℝ ι → ℝ}
    (hw_f : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), w_f x = f x)
    (hstrong : IsStrongPrimalCDR Omega k a s w_f w)
    (hΔ : MemLp (Δ w) 2 (mu.restrict Omega))
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    ∃ u : TauCeti.W1p0 mu Omega 2,
      TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict Omega] w ∧
        IsWeakPrimalCDR k a s f u := by
  obtain ⟨hw_c2, hw_cont, hw_bc, hw_eq⟩ := hstrong
  obtain ⟨u, hu_ae, -⟩ :=
    TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn hb hw_c2 hw_cont hw_bc hΔ
  refine ⟨u, hu_ae, fun v ↦ ?_⟩
  rw [cdrPrimalForm_eq_setIntegral_cdrStrongOp k a s hw_c2 hu_ae hΔ ha_meas ha_bound v,
    cdrForcing_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [hw_eq x hx, hw_f x hx]

/-- Conforming Galerkin finite element approximation predicate on a closed subspace
`V_h \le H^1_0(\Omega)`: find `u_h \in V_h` such that `B(u_h, v_h) = L(v_h)` for all
`v_h \in V_h`. -/
@[nolint defsWithUnderscore]
def IsGalerkinPrimalCDR (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u_h : TauCeti.W1p0 mu Omega 2) : Prop :=
  u_h ∈ V_h ∧ ∀ v_h ∈ V_h, cdrPrimalForm k a s u_h v_h = cdrForcing f v_h

/-- Definitional unfolding of `IsGalerkinPrimalCDR`. -/
theorem isGalerkinPrimalCDR_def (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u_h : TauCeti.W1p0 mu Omega 2) :
    IsGalerkinPrimalCDR V_h k a s f u_h ↔
      u_h ∈ V_h ∧ ∀ v_h ∈ V_h, cdrPrimalForm k a s u_h v_h = cdrForcing f v_h := by rfl

/-- Discrete Galerkin CDR solution on a complete subspace `V_h \le H^1_0(\Omega)`. -/
@[nolint defsWithUnderscore]
def galerkinPrimalCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrPrimalFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (f : Lp ℝ 2 (mu.restrict Omega)) : TauCeti.W1p0 mu Omega 2 :=
  (hcoer.galerkinSolution V_h (cdrForcing f)).1

/-- Existence and uniqueness of the discrete Galerkin CDR solution in `V_h`. -/
theorem existsUnique_isGalerkinPrimalCDR {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrPrimalFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u_h : TauCeti.W1p0 mu Omega 2, IsGalerkinPrimalCDR V_h k a s f u_h := by
  simpa only [IsGalerkinPrimalCDR, cdrPrimalFormL_apply] using
    hcoer.existsUnique_mem_forall_eq V_h (cdrForcing f)

/-- `galerkinPrimalCDR` satisfies `IsGalerkinPrimalCDR`. -/
theorem isGalerkinPrimalCDR_galerkinPrimalCDR {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrPrimalFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    IsGalerkinPrimalCDR V_h k a s f (galerkinPrimalCDR hcoer V_h f) :=
  ⟨(hcoer.galerkinSolution V_h (cdrForcing f)).2, fun v_h hv_h ↦ by
    rw [← cdrPrimalFormL_apply k s ha_meas ha_bound]
    exact hcoer.apply_galerkinSolution_eq V_h (cdrForcing f) hv_h⟩

/-- **Galerkin orthogonality**: `B(u - u_h, v_h) = 0` for all `v_h \in V_h`. -/
theorem cdrPrimalForm_sub_galerkin_eq_zero {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrPrimalFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (f : Lp ℝ 2 (mu.restrict Omega)) {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    cdrPrimalForm k a s (weakPrimalCDR hcoer f - galerkinPrimalCDR hcoer V_h f) v_h = 0 := by
  rw [← cdrPrimalFormL_apply k s ha_meas ha_bound]
  exact hcoer.apply_solutionOfFunctional_sub_galerkinSolution_eq_zero V_h (cdrForcing f) hv_h

/-- Continuity bound for `cdrPrimalForm` on `H^1_0(\Omega)` when `k \ge 0`, `s \ge 0`, and
`\|a(x)\| \le \beta` on `\Omega`. -/
theorem abs_cdrPrimalForm_le {k : ℝ} (hk : 0 ≤ k)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ} (hs : 0 ≤ s)
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u v : TauCeti.W1p0 mu Omega 2) :
    |cdrPrimalForm k a s u v| ≤ (k + beta + s) * ‖u‖ * ‖v‖ := by
  have ha_mat : ∀ᵐ x ∂mu.restrict Omega, ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (cdrDiffMatrix k x *ᵥ xi)| ≤ k * ‖eta‖ * ‖xi‖ := by
    refine Filter.Eventually.of_forall fun x eta xi ↦ ?_
    rw [← TauCeti.PDE.matrixBilinearForm_apply, matrixBilinearForm_cdrDiffMatrix, abs_mul,
      abs_of_nonneg hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm xi eta).trans_eq (mul_comm ‖xi‖ ‖eta‖)) hk
  have hb_ae : ∀ᵐ x ∂mu.restrict Omega, ‖a x‖ ≤ beta := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    exact ha_bound x hx
  have hc_ae : ∀ᵐ x ∂mu.restrict Omega, ‖s‖ ≤ s :=
    Filter.Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg hs).le
  have hbound := TauCeti.PDE.norm_energyFormH1_le_of_bounds hk ha_mat hb_ae hc_ae
    (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2)
  rw [← cdrPrimalForm_def, Real.norm_eq_abs, ← mul_assoc] at hbound
  exact hbound

/-- **Céa's quasi-optimality bound** for the Galerkin approximation of the CDR problem. -/
theorem norm_sub_galerkinPrimalCDR_le {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrPrimalFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (f : Lp ℝ 2 (mu.restrict Omega)) {α M : ℝ} (hα : 0 < α)
    (hlow : ∀ v : TauCeti.W1p0 mu Omega 2, α * ‖v‖ ^ 2 ≤ cdrPrimalForm k a s v v)
    (hM : 0 ≤ M)
    (hbdd : ∀ u v : TauCeti.W1p0 mu Omega 2, |cdrPrimalForm k a s u v| ≤ M * ‖u‖ * ‖v‖)
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    ‖weakPrimalCDR hcoer f - galerkinPrimalCDR hcoer V_h f‖ ≤
      (M / α) * ‖weakPrimalCDR hcoer f - v_h‖ := by
  let u : TauCeti.W1p0 mu Omega 2 := weakPrimalCDR hcoer f
  let u_h : TauCeti.W1p0 mu Omega 2 := galerkinPrimalCDR hcoer V_h f
  let e : TauCeti.W1p0 mu Omega 2 := u - u_h
  change ‖e‖ ≤ (M / α) * ‖u - v_h‖
  rcases eq_or_lt_of_le (norm_nonneg e) with he | he
  · rw [← he]
    exact mul_nonneg (div_nonneg hM hα.le) (norm_nonneg _)
  · have hu_h : u_h ∈ V_h := (isGalerkinPrimalCDR_galerkinPrimalCDR hcoer V_h f).1
    have horth : cdrPrimalForm k a s e (u_h - v_h) = 0 :=
      cdrPrimalForm_sub_galerkin_eq_zero hcoer V_h f (V_h.sub_mem hu_h hv_h)
    have heq : cdrPrimalForm k a s e e = cdrPrimalForm k a s e (u - v_h) := by
      have hsub : e = (u - v_h) - (u_h - v_h) := by dsimp [e]; abel
      rw [← cdrPrimalFormL_apply k s ha_meas ha_bound]
      conv_lhs => rhs; rw [hsub]
      rw [map_sub, cdrPrimalFormL_apply, cdrPrimalFormL_apply, horth, sub_zero]
    have h1 : α * ‖e‖ * ‖e‖ ≤ M * ‖u - v_h‖ * ‖e‖ := by
      calc
        α * ‖e‖ * ‖e‖ = α * ‖e‖ ^ 2 := by ring
        _ ≤ cdrPrimalForm k a s e e := hlow e
        _ = cdrPrimalForm k a s e (u - v_h) := heq
        _ ≤ |cdrPrimalForm k a s e (u - v_h)| := le_abs_self _
        _ ≤ M * ‖e‖ * ‖u - v_h‖ := hbdd e (u - v_h)
        _ = M * ‖u - v_h‖ * ‖e‖ := by ring
    have h2 : α * ‖e‖ ≤ M * ‖u - v_h‖ := le_of_mul_le_mul_right h1 he
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith

end CoercivityAndGalerkin

/-! ### 4. One-Sided Skew-Symmetry and Adjoint Green's Identity on `H^1(\Omega)` -/

section OneSidedGreensIdentity

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

private lemma setIntegral_inner_grad_mul_testFun_w1p
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    (φ : 𝓓(Omega, ℝ)) (v : TauCeti.W1p mu Omega 2) :
    ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ * TauCeti.W1p.value v x ∂mu =
      -∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
        ⟪a x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu := by
  have hK_comp : IsCompact (tsupport (φ : EuclideanSpace ℝ ι → ℝ)) := φ.hasCompactSupport
  have hK_sub : tsupport (φ : EuclideanSpace ℝ ι → ℝ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    φ.tsupport_subset
  obtain ⟨χ, hχ_eq, hχ_range⟩ :=
    TestFunction.exists_eventually_eq_one (Ω := Omega) (n := ⊤) hK_comp hK_sub
  have hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (χ : EuclideanSpace ℝ ι → ℝ) := χ.contDiff
  have hχ_grad_bdd : ∃ C : ℝ, ∀ x, ‖∇ (χ : EuclideanSpace ℝ ι → ℝ) x‖ ≤ C := by
    have hcont : Continuous (fun x ↦ ‖∇ (χ : EuclideanSpace ℝ ι → ℝ) x‖) := by
      have hf : Continuous (fun x ↦ fderiv ℝ (χ : EuclideanSpace ℝ ι → ℝ) x) :=
        hχ_cd.continuous_fderiv (by simp)
      have hg : Continuous (fun x ↦ ∇ (χ : EuclideanSpace ℝ ι → ℝ) x) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp hf
      exact hg.norm
    have hsupp : HasCompactSupport (fun x ↦ ‖∇ (χ : EuclideanSpace ℝ ι → ℝ) x‖) := by
      refine HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx ↦ ?_
      by_contra hnot
      have hev : (χ : EuclideanSpace ℝ ι → ℝ) =ᶠ[nhds x] 0 :=
        (isOpen_compl_iff.mpr (isClosed_tsupport (χ : EuclideanSpace ℝ ι → ℝ))).eventually_mem
          hnot |>.mono fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      have h0 : ∇ (χ : EuclideanSpace ℝ ι → ℝ) x = 0 := by simp [gradient, hev.fderiv_eq]
      exact hx (by simp [h0])
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
      hcont.bounded_above_of_compact_support hsupp
  obtain ⟨C, hC⟩ := hχ_grad_bdd
  let M : ℝ := max 1 C
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left 1 C)
  have hχM : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      |(χ : EuclideanSpace ℝ ι → ℝ) x| ≤ M := fun x _ ↦ by
    have hr := hχ_range x
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans (le_max_left 1 C)
  have hgradM : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ‖∇ (χ : EuclideanSpace ℝ ι → ℝ) x‖ ≤ M := fun x _ ↦ (hC x).trans (le_max_right 1 C)
  let v_cut : TauCeti.W1p0 mu Omega 2 :=
    ⟨TauCeti.W1p.contDiffSMul (χ : EuclideanSpace ℝ ι → ℝ) hχ_cd hM hχM hgradM v,
      TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by norm_num) hχ_cd hM hχM
        hgradM χ.hasCompactSupport χ.tsupport_subset v⟩
  have hval_ae := TauCeti.W1p.value_contDiffSMul_ae hχ_cd hM hχM hgradM v
  have hgrad_ae := TauCeti.W1p.gradient_contDiffSMul_ae hχ_cd hM hχM hgradM v
  obtain ⟨U, hU_open, hKU, hU_eq⟩ := eventually_nhdsSet_iff_exists.mp hχ_eq
  have hχ_grad_on_U : ∀ x ∈ U, ∇ (χ : EuclideanSpace ℝ ι → ℝ) x = 0 := fun x hx ↦ by
    have hev : (χ : EuclideanSpace ℝ ι → ℝ) =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
      (hU_open.eventually_mem hx).mono hU_eq
    simp [gradient, hev.fderiv_eq]
  have hgradφ_compl : ∀ x ∉ U, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x = 0 := fun x hx ↦ by
    have hx_compl : x ∈ (tsupport (φ : EuclideanSpace ℝ ι → ℝ))ᶜ := fun hmem ↦ hx (hKU hmem)
    have hev : (φ : EuclideanSpace ℝ ι → ℝ) =ᶠ[nhds x] 0 :=
      (isOpen_compl_iff.mpr (isClosed_tsupport (φ : EuclideanSpace ℝ ι → ℝ))).eventually_mem
        hx_compl |>.mono fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    simp [gradient, hev.fderiv_eq]
  have hφ_compl : ∀ x ∉ U, (φ : EuclideanSpace ℝ ι → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hKU hmem))
  have hL_eq : ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ * TauCeti.W1p.value v x ∂mu =
      ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
        TauCeti.W1p.value (v_cut : TauCeti.W1p mu Omega 2) x ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ae] with x hx
    by_cases hxU : x ∈ U
    · have hx1 : (χ : EuclideanSpace ℝ ι → ℝ) x = 1 := hU_eq x hxU
      change _ = ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
        TauCeti.W1p.value (TauCeti.W1p.contDiffSMul (χ : EuclideanSpace ℝ ι → ℝ) hχ_cd hM hχM
          hgradM v) x
      rw [hx, hx1, smul_eq_mul, one_mul]
    · simp [hgradφ_compl x hxU]
  have hR_eq : ∫ x in Omega,
      (φ : EuclideanSpace ℝ ι → ℝ) x * ⟪a x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu =
      ∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
        ⟪a x, TauCeti.W1p.gradient (v_cut : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae] with x hx
    by_cases hxU : x ∈ U
    · have hx1 : (χ : EuclideanSpace ℝ ι → ℝ) x = 1 := hU_eq x hxU
      have hxg : ∇ (χ : EuclideanSpace ℝ ι → ℝ) x = 0 := hχ_grad_on_U x hxU
      change _ = (φ : EuclideanSpace ℝ ι → ℝ) x *
        ⟪a x, TauCeti.W1p.gradient (TauCeti.W1p.contDiffSMul (χ : EuclideanSpace ℝ ι → ℝ) hχ_cd hM
          hχM hgradM v) x⟫_ℝ
      rw [hx, hx1, hxg, one_smul, smul_zero, add_zero]
    · simp [hφ_compl x hxU]
  let φ0 : TauCeti.W1p0 mu Omega 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hmain := setIntegral_inner_grad_mul_eq_neg_of_isWeakDivFreeOn ha_meas ha_bound hdiv φ0 v_cut
  have hL' : ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (φ0 : TauCeti.W1p mu Omega 2) x⟫_ℝ *
      TauCeti.W1p.value (v_cut : TauCeti.W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
        TauCeti.W1p.value (v_cut : TauCeti.W1p mu Omega 2) x ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) φ] with x hx
    rw [hx]
  have hR' : ∫ x in Omega, TauCeti.W1p.value (φ0 : TauCeti.W1p mu Omega 2) x *
      ⟪a x, TauCeti.W1p.gradient (v_cut : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
      ∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
        ⟪a x, TauCeti.W1p.gradient (v_cut : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) (mu := mu) (Omega := Omega) φ]
      with x hx; rw [hx]
  rw [hL_eq, hR_eq, ← hL', ← hR', hmain]

/-- **One-sided skew-symmetry of divergence-free convection**: when `a` is essentially bounded and
weakly divergence-free on `\Omega`,
`\int_\Omega (a \cdot \nabla u') v \, d\mu = -\int_\Omega u' (a \cdot \nabla v) \, d\mu`
for `u' \in H^1_0(\Omega)` and ANY `v \in H^1(\Omega)` (not required to vanish on `\partial\Omega`).
-/
theorem setIntegral_inner_grad_mul_eq_neg_of_isWeakDivFreeOn_left
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    (u' : TauCeti.W1p0 mu Omega 2) (v : TauCeti.W1p mu Omega 2) :
    ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value v x ∂mu =
      -∫ x in Omega, TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x *
        ⟪a x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu := by
  have hclosed : IsClosed {z : TauCeti.W1p mu Omega 2 |
      (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient z x⟫_ℝ * TauCeti.W1p.value v x ∂mu) =
      (-∫ x in Omega, TauCeti.W1p.value z x * ⟪a x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu)} :=
    isClosed_eq
      (continuous_setIntegral_inner_grad_left a ha_meas ha_bound v)
      ((continuous_setIntegral_inner_grad_value_right a ha_meas ha_bound v).neg.congr
        fun z ↦ congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)))
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ by
    simp only [Set.mem_ofPred_eq]
    have hl : ∫ x in Omega,
        ⟪a x, TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ) x⟫_ℝ *
          TauCeti.W1p.value v x ∂mu =
        ∫ x in Omega, ⟪a x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ *
          TauCeti.W1p.value v x ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [gradient_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) φ] with x hx
      rw [hx]
    have hr : -∫ x in Omega,
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ mu Omega 2 φ) x *
          ⟪a x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu =
        -∫ x in Omega, (φ : EuclideanSpace ℝ ι → ℝ) x *
          ⟪a x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu := by
      refine congrArg Neg.neg (integral_congr_ae ?_)
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) (mu := mu) (Omega := Omega) φ]
        with x hx
      rw [hx]
    rw [hl, hr]
    exact setIntegral_inner_grad_mul_testFun_w1p ha_meas ha_bound hdiv φ v) u'.2
  simpa only [Set.mem_ofPred_eq] using hmem

/-- **One-sided adjoint Green's identity** (integration by parts with coarse function `v_h` not
vanishing on `\partial\Omega`): for `u' \in H^1_0(\Omega)` and ANY `v_h \in H^1(\Omega)` agreeing
a.e. with a `C^2(\Omega)` function `w_v` with `\Delta w_v \in L^2(\Omega)`, under weakly
divergence-free bounded convection `a`,
`B(u', v_h) = \int_\Omega u' (\mathcal{L}^* w_v) \, d\mu`. -/
theorem cdrBilinearFormW1p_w1p0_eq_setIntegral_cdrAdjointOp [DecidableEq ι] (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    (u' : TauCeti.W1p0 mu Omega 2) {v_h : TauCeti.W1p mu Omega 2} {w_v : EuclideanSpace ℝ ι → ℝ}
    (hw_v : ContDiffOn ℝ 2 w_v Omega)
    (hv_h : TauCeti.W1p.value v_h =ᵐ[mu.restrict Omega] w_v)
    (hΔv : MemLp (Δ w_v) 2 (mu.restrict Omega)) :
    cdrBilinearFormW1p k a s (u' : TauCeti.W1p mu Omega 2) v_h =
      ∫ x in Omega, TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x *
        cdrAdjointOp k a s w_v x ∂mu := by
  have hneg := cdrBilinearFormW1p_eq_setIntegral_cdrStrongOp k (-a) s hw_v hv_h hΔv
    ha_meas.neg (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) u'
  have hskew :=
    setIntegral_inner_grad_mul_eq_neg_of_isWeakDivFreeOn_left ha_meas ha_bound hdiv u' v_h
  have hu'g := Lp.memLp (TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2))
  have hvg := Lp.memLp (TauCeti.W1p.gradient v_h)
  have hu'v := Lp.memLp (TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2))
  have hvv := Lp.memLp (TauCeti.W1p.value v_h)
  have hint_diff1 : IntegrableOn (fun x ↦ k *
      ⟪TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient v_h x⟫_ℝ) Omega mu := by
    refine (hu'g.norm.integrable_mul hvg.norm).const_mul |k| |>.mono'
      (((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)).const_mul k) ?_
    filter_upwards with x
    change |k * ⟪TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient v_h x⟫_ℝ| ≤
      |k| * (‖TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x‖ * ‖TauCeti.W1p.gradient v_h x‖)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg k)
  have hint_conv1 : IntegrableOn (fun x ↦
      ⟪a x, TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value v_h x) Omega mu :=
    integrableOn_inner_grad_mul a ha_meas ha_bound (u' : TauCeti.W1p mu Omega 2) v_h
  have hint_react1 : IntegrableOn (fun x ↦
      s * TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x * TauCeti.W1p.value v_h x) Omega mu :=
    ((hu'v.integrable_mul hvv).const_mul s).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply, mul_assoc])
  have hint_diff2 : IntegrableOn (fun x ↦ k *
      ⟪TauCeti.W1p.gradient v_h x,
        TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x⟫_ℝ) Omega mu :=
    hint_diff1.congr_fun_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_comm])
  have hint_conv2 : IntegrableOn (fun x ↦
      ⟪(-a) x, TauCeti.W1p.gradient v_h x⟫_ℝ *
        TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x) Omega mu :=
    integrableOn_inner_grad_mul (-a) ha_meas.neg
      (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) v_h
      (u' : TauCeti.W1p mu Omega 2)
  have hint_react2 : IntegrableOn (fun x ↦
      s * TauCeti.W1p.value v_h x * TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x) Omega mu :=
    hint_react1.congr_fun_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  have hdiff_eq : ∫ x in Omega, k * ⟪TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient v_h x⟫_ℝ ∂mu =
      ∫ x in Omega, k * ⟪TauCeti.W1p.gradient v_h x,
        TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp only; rw [real_inner_comm])
  have hconv_eq : ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value v_h x ∂mu =
      ∫ x in Omega, ⟪(-a) x, TauCeti.W1p.gradient v_h x⟫_ℝ *
        TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x ∂mu := by
    rw [hskew, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.neg_apply, inner_neg_left]; ring
  have hreact_eq : ∫ x in Omega,
      s * TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x * TauCeti.W1p.value v_h x ∂mu =
      ∫ x in Omega,
        s * TauCeti.W1p.value v_h x * TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x ∂mu :=
    integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hadd1 : (∫ x in Omega,
      (k * ⟪TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x,
            TauCeti.W1p.gradient v_h x⟫_ℝ +
        ⟪a x, TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value v_h x +
        s * TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x * TauCeti.W1p.value v_h x) ∂mu) =
      (∫ x in Omega, k * ⟪TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x,
          TauCeti.W1p.gradient v_h x⟫_ℝ ∂mu) +
      (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value v_h x ∂mu) +
      (∫ x in Omega, s * TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value v_h x ∂mu) :=
    (integral_add (hint_diff1.add hint_conv1) hint_react1).trans
      (congrArg (· + _) (integral_add hint_diff1 hint_conv1))
  have hadd2 : (∫ x in Omega,
      (k * ⟪TauCeti.W1p.gradient v_h x,
            TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x⟫_ℝ +
        ⟪(-a) x, TauCeti.W1p.gradient v_h x⟫_ℝ *
          TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x +
        s * TauCeti.W1p.value v_h x * TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x) ∂mu) =
      (∫ x in Omega, k * ⟪TauCeti.W1p.gradient v_h x,
          TauCeti.W1p.gradient (u' : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) +
      (∫ x in Omega, ⟪(-a) x, TauCeti.W1p.gradient v_h x⟫_ℝ *
          TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x ∂mu) +
      (∫ x in Omega, s * TauCeti.W1p.value v_h x *
          TauCeti.W1p.value (u' : TauCeti.W1p mu Omega 2) x ∂mu) :=
    (integral_add (hint_diff2.add hint_conv2) hint_react2).trans
      (congrArg (· + _) (integral_add hint_diff2 hint_conv2))
  have hB_swap : cdrBilinearFormW1p k a s (u' : TauCeti.W1p mu Omega 2) v_h =
      cdrBilinearFormW1p k (-a) s v_h (u' : TauCeti.W1p mu Omega 2) := by
    rw [cdrBilinearFormW1p_eq_setIntegral, cdrBilinearFormW1p_eq_setIntegral, hadd1, hadd2,
      hdiff_eq, hconv_eq, hreact_eq]
  rw [hB_swap, hneg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [cdrAdjointOp_eq_cdrStrongOp_neg, mul_comm]

end OneSidedGreensIdentity

end Papers.arxiv_2505_02946

end
