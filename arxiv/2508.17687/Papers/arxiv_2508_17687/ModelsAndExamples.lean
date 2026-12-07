module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Magueresse, Santiago Badia, "A
   convergence framework for energy minimisation of linear self-adjoint elliptic PDEs in
   nonlinear approximation spaces", arXiv:2508.17687 (v2), https://arxiv.org/abs/2508.17687v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17687.Defs
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Model PDE Problems and Key Analytical Examples

Concrete PDE variational formulations and analytical examples for `arXiv:2508.17687v2` (*A
convergence framework for energy minimisation of linear self-adjoint elliptic PDEs in nonlinear
approximation spaces*, Alexandre Magueresse and Santiago Badia), formalized under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source correspondence

- `2.setting.tex`: lines 20–28 (`l2ApproxBilin`, `l2ApproxLoad`,
  `exactSolution_l2Approx`, `dirichletEnergy_l2Approx_sub_eq`), lines 29–36
  (`diffusionReactionLoad`, `coercive_diffusionReaction_of_subset_ball`,
  `diffusionReactionHomogeneousSolution`, `diffusionReactionSolution`), and lines 60–68
  (`piecewiseIndicatorRealisation`, `inner_piecewiseIndicatorRealisation_self`,
  `contDiffAt_setIntegral_piecewiseIndicatorRealisation_mul`,
  `hasFDerivAt_pairing_piecewiseIndicatorRealisation`,
  `not_differentiableAt_piecewiseIndicatorRealisation`).
- `4.convergence.tex`: lines 255–260 (`annularPotential`,
  `minimisers_annularPotential`, `bregmanProjSet_euclidPsi_unitCircle`,
  `isBregmanDirectionallyConvexOn_annularPotential`, `not_convexOn_annularPotential_of_third`,
  `convexOn_annularPotential_of_subset_exterior`, `forall_convexOn_annularPotential_iff_one_le`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_17687

open Filter Matrix MeasureTheory Optimization Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Function approximation problem in `L^2(Ω)` -/
section FunctionApproximation
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- Continuous bilinear form `a(u, v) = ⟪u, v⟫_{L^2(Ω)}` for `L^2(Ω)` function approximation. -/
def l2ApproxBilin : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) →L[ℝ] ℝ := innerSL ℝ
/-- Definitional unfolding of `l2ApproxBilin`. -/
theorem l2ApproxBilin_def : l2ApproxBilin Ω = innerSL ℝ := by rfl
/-- Pointwise evaluation of `l2ApproxBilin` as the `L^2(Ω)` inner product. -/
@[simp, grind =] theorem l2ApproxBilin_apply (u v : Lp ℝ 2 (volume.restrict Ω)) :
    l2ApproxBilin Ω u v = ⟪u, v⟫_ℝ := by rfl

/-- Continuous linear load functional `ℓ(v) = ⟪f, v⟫_{L^2(Ω)}` for target `f ∈ L^2(Ω)`. -/
def l2ApproxLoad (f : Lp ℝ 2 (volume.restrict Ω)) : StrongDual ℝ (Lp ℝ 2 (volume.restrict Ω)) :=
  innerSL ℝ f
/-- Definitional unfolding of `l2ApproxLoad`. -/
theorem l2ApproxLoad_def (f : Lp ℝ 2 (volume.restrict Ω)) : l2ApproxLoad Ω f = innerSL ℝ f := by rfl
/-- Pointwise evaluation of `l2ApproxLoad` as the `L^2(Ω)` inner product against `f`. -/
@[simp, grind =] theorem l2ApproxLoad_apply (f v : Lp ℝ 2 (volume.restrict Ω)) :
    l2ApproxLoad Ω f v = ⟪f, v⟫_ℝ := by rfl

/-- Integral representation `a(u, v) = ∫ x in Ω, u x * v x` of `l2ApproxBilin`. -/
theorem l2ApproxBilin_eq_setIntegral (u v : Lp ℝ 2 (volume.restrict Ω)) :
    l2ApproxBilin Ω u v = ∫ x in Ω, u x * v x := by
  rw [l2ApproxBilin_apply, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
/-- Integral representation `ℓ(v) = ∫ x in Ω, f x * v x` of `l2ApproxLoad`. -/
theorem l2ApproxLoad_eq_setIntegral (f v : Lp ℝ 2 (volume.restrict Ω)) :
    l2ApproxLoad Ω f v = ∫ x in Ω, f x * v x := l2ApproxBilin_eq_setIntegral Ω f v
/-- Symmetry of the `L^2(Ω)` function approximation bilinear form. -/
theorem isSymm_l2ApproxBilin (u v : Lp ℝ 2 (volume.restrict Ω)) :
    l2ApproxBilin Ω u v = l2ApproxBilin Ω v u := real_inner_comm v u
/-- Coercivity with constant `α = 1` of the `L^2(Ω)` function approximation bilinear form. -/
theorem coercive_l2ApproxBilin (u : Lp ℝ 2 (volume.restrict Ω)) :
    1 * ‖u‖ ^ 2 ≤ l2ApproxBilin Ω u u := by
  rw [l2ApproxBilin_apply, real_inner_self_eq_norm_sq, one_mul]
/-- Bundled `IsCoercive` witness for `l2ApproxBilin Ω`. -/
theorem isCoercive_l2ApproxBilin : IsCoercive (l2ApproxBilin Ω) :=
  isCoercive_of_coercive zero_lt_one (coercive_l2ApproxBilin Ω)
/-- The energy norm induced by `l2ApproxBilin Ω` coincides with the `L^2(Ω)` norm. -/
@[simp, grind =] theorem energyNorm_l2ApproxBilin (u : Lp ℝ 2 (volume.restrict Ω)) :
    energyNorm (l2ApproxBilin Ω) u = ‖u‖ := by
  rw [energyNorm_def, l2ApproxBilin_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]
/-- The unique Lax–Milgram weak solution of `L^2(Ω)` function approximation for `f` is `f`. -/
@[simp, grind =] theorem exactSolution_l2Approx (f : Lp ℝ 2 (volume.restrict Ω)) :
    exactSolution zero_lt_one (coercive_l2ApproxBilin Ω) (l2ApproxLoad Ω f) = f :=
  (eq_exactSolution zero_lt_one (coercive_l2ApproxBilin Ω) fun _ ↦ rfl).symm
/-- Energy-gap identity `J(u) - J(f) = (1 / 2) * ‖u - f‖_{L^2(Ω)} ^ 2` for `L^2(Ω)` targets. -/
theorem dirichletEnergy_l2Approx_sub_eq (f u : Lp ℝ 2 (volume.restrict Ω)) :
    (l2ApproxBilin Ω).dirichletEnergy (l2ApproxLoad Ω f) u -
        (l2ApproxBilin Ω).dirichletEnergy (l2ApproxLoad Ω f) f = (1 / 2 : ℝ) * ‖u - f‖ ^ 2 := by
  have hgap := dirichletEnergy_sub_exactSolution_eq (isSymm_l2ApproxBilin Ω) zero_lt_one
    (coercive_l2ApproxBilin Ω) (l2ApproxLoad Ω f) u
  rwa [exactSolution_l2Approx, energyNorm_l2ApproxBilin] at hgap

end FunctionApproximation

/-! ### Diffusion-reaction Dirichlet problem on `H^1_0(Ω)` and `H^1(Ω)` -/
section DiffusionReaction

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Essential boundedness of the diffusion-reaction integrand from ellipticity of `K` and bounded
`σ` on `Ω`. -/
theorem memLp_diffusionReaction {lam Lam γ : ℝ}
    (hK_ell : TauCeti.PDE.UniformlyEllipticOn (↑Ω) K lam Lam)
    (hK_meas : AEStronglyMeasurable K (volume.restrict (↑Ω)))
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (↑Ω))) (hσ_bdd : ∀ x ∈ Ω, ‖σ x‖ ≤ γ) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (K x) 0 (σ x)) ⊤ (volume.restrict (↑Ω)) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Ω) (b := 0) (beta := 0)
    hK_ell.upper_nonneg hK_meas aestronglyMeasurable_const hσ_meas
    (fun _ hx η ξ ↦ hK_ell.upper_bound hx η ξ) (fun _ _ ↦ by simp) hσ_bdd

section BoundedBallCoercivity
variable (hd : 0 < d) {lam Lam γ R : ℝ} {z : EuclideanSpace ℝ (Fin d)}
  (hK_ell : TauCeti.PDE.UniformlyEllipticOn (↑Ω) K lam Lam)
  (hK_meas : AEStronglyMeasurable K (volume.restrict (↑Ω)))
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (↑Ω)))
  (hσ_bdd : ∀ x ∈ Ω, ‖σ x‖ ≤ γ) (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
  (hball : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball z R)
  (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (K x) 0 (σ x)) ⊤ (volume.restrict (↑Ω)))

include hd hK_ell hK_meas hσ_meas hσ_bdd hσ_nonneg hball in
/-- Explicit Poincaré coercivity bound `(lam / ((2 * R) ^ 2 + 1)) * ‖v‖ ^ 2 ≤ a(v, v)` on
`H^1_0(Ω)` for uniformly elliptic `K` and nonnegative `σ` on `Ω ⊆ B(z, R)` (`d > 0`). -/
theorem coercive_diffusionReaction_of_subset_ball (v : TauCeti.W1p0 volume Ω 2) :
    (lam / ((2 * R) ^ 2 + 1)) * ‖v‖ ^ 2 ≤ TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff v v := by
  rcases d with _ | n
  · omega
  · rw [TauCeti.PDE.energyFormH1L0_apply, ← Submodule.norm_coe v]
    exact hK_ell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) hK_meas hσ_meas
      (fun _ _ ↦ rfl) hσ_bdd hσ_nonneg
      (TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball v.2)

include hd hK_ell hK_meas hσ_meas hσ_bdd hσ_nonneg hball in
/-- Bundled `IsCoercive` witness for the diffusion-reaction weak bilinear form on `Ω ⊆ B(z, R)`. -/
theorem isCoercive_diffusionReaction_of_subset_ball :
    IsCoercive (TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff) :=
  isCoercive_of_coercive (by have := hK_ell.pos; positivity)
    (coercive_diffusionReaction_of_subset_ball hd hK_ell hK_meas hσ_meas hσ_bdd hσ_nonneg hball
      hcoeff)
end BoundedBallCoercivity

section WithBoundedCoeffs
variable (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (K x) 0 (σ x)) ⊤
    (volume.restrict (↑Ω)))

/-- Lifted weak load functional `ℓ(v) = f(v) - a(ū, v)` on `H^1_0(Ω)` for Dirichlet lifting `uBar`
and source `f ∈ H^{-1}(Ω)`. -/
def diffusionReactionLoad (uBar : TauCeti.W1p volume Ω 2)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) : StrongDual ℝ (TauCeti.W1p0 volume Ω 2) :=
  f - (TauCeti.PDE.energyFormH1L (b := 0) hcoeff uBar).comp
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL
/-- Definitional unfolding of `diffusionReactionLoad`. -/
theorem diffusionReactionLoad_def (uBar : TauCeti.W1p volume Ω 2)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) :
    diffusionReactionLoad hcoeff uBar f = f - (TauCeti.PDE.energyFormH1L (b := 0) hcoeff uBar).comp
      (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL := by rfl
/-- Evaluation of `diffusionReactionLoad` as `f v - a(uBar, v)`. -/
@[simp, grind =] theorem diffusionReactionLoad_apply (uBar : TauCeti.W1p volume Ω 2)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) (v : TauCeti.W1p0 volume Ω 2) :
    diffusionReactionLoad hcoeff uBar f v =
      f v - TauCeti.PDE.energyFormH1 K 0 σ uBar (v : TauCeti.W1p volume Ω 2) := by
  simp [diffusionReactionLoad_def]

/-- Integral representation `a(u, v) = ∫ x in Ω, ((K x *ᵥ ∇u(x)) ⬝ᵥ ∇v(x) + σ x * u(x) * v(x))`
for the drift-free diffusion-reaction bilinear form on `H^1_0(Ω)`. -/
theorem energyFormH1L0_zero_drift_eq_setIntegral (u v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff u v =
      ∫ x in (↑Ω), ((K x *ᵥ (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x).ofLp) ⬝ᵥ
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x).ofLp +
        σ x * TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) := by
  rw [TauCeti.PDE.energyFormH1L0_apply, TauCeti.PDE.energyFormH1_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.matrixBilinearForm_apply,
      TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, dotProduct_comm, mul_assoc])
/-- Symmetry of the diffusion-reaction weak bilinear form when `K x` is symmetric on `Ω`. -/
theorem isSymm_diffusionReaction (hK_symm : ∀ x ∈ Ω, (K x).IsSymm)
    (u v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff u v =
      TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff v u :=
  TauCeti.PDE.energyFormH1L0_comm hcoeff (fun w₁ w₂ ↦
    TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono hK_symm)
      (w₁ : TauCeti.W1p volume Ω 2) (w₂ : TauCeti.W1p volume Ω 2)) u v

variable {α : ℝ} (hα : 0 < α)
  (ha_coer : ∀ v : TauCeti.W1p0 volume Ω 2,
    α * ‖v‖ ^ 2 ≤ TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff v v)

/-- Homogeneous zero-trace component `u₀ ∈ H^1_0(Ω)` solving `a(u₀, v) = f(v) - a(uBar, v)`. -/
def diffusionReactionHomogeneousSolution (uBar : TauCeti.W1p volume Ω 2)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) : TauCeti.W1p0 volume Ω 2 :=
  exactSolution (U := TauCeti.W1p0 volume Ω 2)
    (a := TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff) hα ha_coer
    (diffusionReactionLoad hcoeff uBar f)
/-- Weak equation `a(u₀, v) = f(v) - a(uBar, v)` for `diffusionReactionHomogeneousSolution`. -/
theorem apply_diffusionReactionHomogeneousSolution
    (uBar : TauCeti.W1p volume Ω 2) (f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
    (v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff
        (diffusionReactionHomogeneousSolution hcoeff hα ha_coer uBar f) v =
      diffusionReactionLoad hcoeff uBar f v :=
  apply_exactSolution (U := TauCeti.W1p0 volume Ω 2)
    (a := TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff) hα ha_coer
    (diffusionReactionLoad hcoeff uBar f) v
/-- Inhomogeneous Dirichlet weak solution `u = uBar + u₀ ∈ H^1(Ω)` lifted from `exactSolution`. -/
def diffusionReactionSolution (uBar : TauCeti.W1p volume Ω 2)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) : TauCeti.W1p volume Ω 2 :=
  uBar + (diffusionReactionHomogeneousSolution hcoeff hα ha_coer uBar f).1
/-- Definitional unfolding of `diffusionReactionSolution`. -/
theorem diffusionReactionSolution_def (uBar : TauCeti.W1p volume Ω 2)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) :
    diffusionReactionSolution hcoeff hα ha_coer uBar f =
      uBar + (diffusionReactionHomogeneousSolution hcoeff hα ha_coer uBar f).1 := by rfl
/-- The lifted solution satisfies `u - uBar ∈ w1p0Submodule volume Ω 2`. -/
theorem diffusionReactionSolution_sub_mem (uBar : TauCeti.W1p volume Ω 2)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) :
    diffusionReactionSolution hcoeff hα ha_coer uBar f - uBar ∈
      TauCeti.w1p0Submodule volume Ω 2 := by
  rw [diffusionReactionSolution_def, add_sub_cancel_left, ← ClosedSubmodule.mem_toSubmodule_iff]
  exact (diffusionReactionHomogeneousSolution hcoeff hα ha_coer uBar f).2
/-- The lifted solution satisfies `a(u, v) = f(v)` for all `v ∈ H^1_0(Ω)`. -/
theorem energyFormH1_diffusionReactionSolution (uBar : TauCeti.W1p volume Ω 2)
    (f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)) (v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1 K 0 σ (diffusionReactionSolution hcoeff hα ha_coer uBar f)
        (v : TauCeti.W1p volume Ω 2) = f v := by
  let u₀ := diffusionReactionHomogeneousSolution hcoeff hα ha_coer uBar f
  have h1 := (TauCeti.PDE.energyFormH1L0_apply (b := 0) hcoeff u₀ v).symm.trans
    ((apply_diffusionReactionHomogeneousSolution hcoeff hα ha_coer uBar f v).trans
      (diffusionReactionLoad_apply hcoeff uBar f v))
  rw [diffusionReactionSolution_def]
  linarith [h1, TauCeti.PDE.energyFormH1_add_left (b := 0) hcoeff uBar (v : TauCeti.W1p volume Ω 2)
    u₀.1]
/-- Uniqueness of the inhomogeneous Dirichlet weak solution `u ∈ uBar + H^1_0(Ω)`. -/
theorem eq_diffusionReactionSolution {uBar u : TauCeti.W1p volume Ω 2}
    {f : StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    (hu_mem : u - uBar ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hu_eq : ∀ v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 K 0 σ u (v : TauCeti.W1p volume Ω 2) = f v) :
    u = diffusionReactionSolution hcoeff hα ha_coer uBar f := by
  let w : TauCeti.W1p0 volume Ω 2 := ⟨u - uBar, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hu_mem⟩
  have hw : w = diffusionReactionHomogeneousSolution hcoeff hα ha_coer uBar f := by
    refine eq_exactSolution (U := TauCeti.W1p0 volume Ω 2)
      (a := TauCeti.PDE.energyFormH1L0 (b := 0) hcoeff) hα ha_coer fun v ↦ ?_
    have happ := TauCeti.PDE.energyFormH1L0_apply (b := 0) hcoeff w v
    have hw_coe : (w : TauCeti.W1p volume Ω 2) = u - uBar := rfl
    rw [hw_coe] at happ
    linarith [happ, TauCeti.PDE.energyFormH1_sub_left (b := 0) hcoeff u
      (v : TauCeti.W1p volume Ω 2) uBar, diffusionReactionLoad_apply hcoeff uBar f v, hu_eq v]
  rw [diffusionReactionSolution_def, ← congrArg Subtype.val hw]; exact (add_sub_cancel uBar u).symm
end WithBoundedCoeffs
end DiffusionReaction

/-! ### Piecewise indicator non-`L^2`-differentiable example -/
section PiecewiseIndicatorExample

/-- Indicator function `χ_{(r, s)}` as an element of `L^2(ℝ)` for arbitrary `r, s : ℝ`. -/
def intervalIndicatorLp (r s : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Ioo r s) measurableSet_Ioo
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (1 : ℝ)
/-- Definitional unfolding of `intervalIndicatorLp`. -/
theorem intervalIndicatorLp_def (r s : ℝ) :
    intervalIndicatorLp r s = indicatorConstLp 2 (s := Ioo r s) measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (1 : ℝ) := by rfl
private lemma inner_intervalIndicatorLp (r₁ s₁ r₂ s₂ : ℝ) :
    ⟪intervalIndicatorLp r₁ s₁, intervalIndicatorLp r₂ s₂⟫_ℝ =
      (volume : Measure ℝ).real (Ioo r₁ s₁ ∩ Ioo r₂ s₂) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioo measurableSet_Ioo _ _
private lemma inner_intervalIndicatorLp_self {r s : ℝ} (h : r ≤ s) :
    ⟪intervalIndicatorLp r s, intervalIndicatorLp r s⟫_ℝ = s - r := by
  rw [inner_intervalIndicatorLp, inter_self, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

/-- Constrained 5-parameter domain `Θ = {(w₁, w₂, a, b, c) ∈ ℝ^5 : a_Ω ≤ a ≤ b ≤ c ≤ b_Ω}`. -/
def piecewiseIndicatorParamSet (aΩ bΩ : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {θ | aΩ ≤ θ 2 ∧ θ 2 ≤ θ 3 ∧ θ 3 ≤ θ 4 ∧ θ 4 ≤ bΩ}
/-- Definitional unfolding of `piecewiseIndicatorParamSet`. -/
theorem piecewiseIndicatorParamSet_def (aΩ bΩ : ℝ) :
    piecewiseIndicatorParamSet aΩ bΩ = {θ | aΩ ≤ θ 2 ∧ θ 2 ≤ θ 3 ∧ θ 3 ≤ θ 4 ∧ θ 4 ≤ bΩ} := by rfl
/-- Membership characterization for `piecewiseIndicatorParamSet`. -/
@[simp, grind =] theorem mem_piecewiseIndicatorParamSet_iff {aΩ bΩ : ℝ}
    {θ : EuclideanSpace ℝ (Fin 5)} :
    θ ∈ piecewiseIndicatorParamSet aΩ bΩ ↔ aΩ ≤ θ 2 ∧ θ 2 ≤ θ 3 ∧ θ 3 ≤ θ 4 ∧ θ 4 ≤ bΩ := by rfl
/-- Five-parameter piecewise indicator realisation `w₁ χ_{(a,b)} + w₂ χ_{(b,c)}` in `L^2(ℝ)`. -/
def piecewiseIndicatorRealisation (θ : EuclideanSpace ℝ (Fin 5)) : Lp ℝ 2 (volume : Measure ℝ) :=
  θ 0 • intervalIndicatorLp (θ 2) (θ 3) + θ 1 • intervalIndicatorLp (θ 3) (θ 4)
/-- Definitional unfolding of `piecewiseIndicatorRealisation`. -/
theorem piecewiseIndicatorRealisation_def (θ : EuclideanSpace ℝ (Fin 5)) :
    piecewiseIndicatorRealisation θ =
      θ 0 • intervalIndicatorLp (θ 2) (θ 3) + θ 1 • intervalIndicatorLp (θ 3) (θ 4) := by rfl
/-- Smooth cubic polynomial `w₁^2 (b - a) + w₂^2 (c - b)` representing `a(R(θ), R(θ))` on `Θ`. -/
def piecewiseIndicatorQuadForm (θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (θ 0) ^ 2 * (θ 3 - θ 2) + (θ 1) ^ 2 * (θ 4 - θ 3)
/-- Definitional unfolding of `piecewiseIndicatorQuadForm`. -/
theorem piecewiseIndicatorQuadForm_def (θ : EuclideanSpace ℝ (Fin 5)) :
    piecewiseIndicatorQuadForm θ = (θ 0) ^ 2 * (θ 3 - θ 2) + (θ 1) ^ 2 * (θ 4 - θ 3) := by rfl

/-- Exact quadratic energy `⟪R(θ), R(θ)⟫_{L^2(ℝ)} = w₁^2 (b - a) + w₂^2 (c - b)` for `a ≤ b ≤ c`. -/
theorem inner_piecewiseIndicatorRealisation_self {θ : EuclideanSpace ℝ (Fin 5)}
    (h23 : θ 2 ≤ θ 3) (h34 : θ 3 ≤ θ 4) :
    ⟪piecewiseIndicatorRealisation θ, piecewiseIndicatorRealisation θ⟫_ℝ =
      piecewiseIndicatorQuadForm θ := by
  have hdisj : Ioo (θ 2 : ℝ) (θ 3) ∩ Ioo (θ 3) (θ 4) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hx3⟩, ⟨h3x, _⟩⟩; linarith
  have h12 : ⟪intervalIndicatorLp (θ 2) (θ 3), intervalIndicatorLp (θ 3) (θ 4)⟫_ℝ = 0 := by
    rw [inner_intervalIndicatorLp, hdisj, measureReal_empty]
  rw [piecewiseIndicatorRealisation_def, piecewiseIndicatorQuadForm_def]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_intervalIndicatorLp_self h23, inner_intervalIndicatorLp_self h34,
    h12, real_inner_comm (intervalIndicatorLp (θ 2) (θ 3))]; ring
/-- The polynomial quadratic form `piecewiseIndicatorQuadForm` is `C^∞` on `ℝ^5`. -/
theorem contDiff_piecewiseIndicatorQuadForm : ContDiff ℝ (⊤ : ℕ∞) piecewiseIndicatorQuadForm := by
  have hc : ∀ i : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun θ : EuclideanSpace ℝ (Fin 5) ↦ θ i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (((hc 0).pow 2).mul ((hc 3).sub (hc 2))).add (((hc 1).pow 2).mul ((hc 4).sub (hc 3)))
/-- Infinite differentiability of `θ ↦ ⟪R(θ), R(θ)⟫_{L^2(ℝ)}` on `piecewiseIndicatorParamSet`. -/
theorem contDiffOn_inner_piecewiseIndicatorRealisation_self (aΩ bΩ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun θ ↦ ⟪piecewiseIndicatorRealisation θ, piecewiseIndicatorRealisation θ⟫_ℝ)
      (piecewiseIndicatorParamSet aΩ bΩ) :=
  contDiff_piecewiseIndicatorQuadForm.contDiffOn.congr fun _ hθ ↦
    inner_piecewiseIndicatorRealisation_self hθ.2.1 hθ.2.2.1
private lemma intervalIndicatorLp_mul_ae_eq {Ω : Set ℝ} (r s : ℝ) (f : ℝ → ℝ) :
    (fun x ↦ intervalIndicatorLp r s x * f x) =ᵐ[volume.restrict Ω] (Ioo r s).indicator f := by
  filter_upwards [ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
    (s := Ioo r s) (hs := measurableSet_Ioo)
    (hμs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (c := (1 : ℝ)))] with x hx
  rw [intervalIndicatorLp_def, hx]; by_cases hmem : x ∈ Ioo r s <;> simp [hmem]

/-- Load functional identity `∫_Ω R(θ) f = w₁ ∫_{(a,b) ∩ Ω} f + w₂ ∫_{(b,c) ∩ Ω} f` for measurable
`Ω ⊆ ℝ` and `f` integrable on `Ω`. -/
theorem setIntegral_piecewiseIndicatorRealisation_mul {Ω : Set ℝ} (_hΩ : MeasurableSet Ω)
    {f : ℝ → ℝ} (hf : IntegrableOn f Ω volume) (θ : EuclideanSpace ℝ (Fin 5)) :
    ∫ (x : ℝ) in Ω, piecewiseIndicatorRealisation θ x * f x =
      θ 0 * (∫ (x : ℝ) in Ioo (θ 2) (θ 3) ∩ Ω, f x) +
        θ 1 * (∫ (x : ℝ) in Ioo (θ 3) (θ 4) ∩ Ω, f x) := by
  let u₁ := intervalIndicatorLp (θ 2) (θ 3); let u₂ := intervalIndicatorLp (θ 3) (θ 4)
  have hae : ∀ᵐ x ∂volume.restrict Ω,
      piecewiseIndicatorRealisation θ x * f x = θ 0 * (u₁ x * f x) + θ 1 * (u₂ x * f x) := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (θ 0 • u₁) (θ 1 • u₂)),
      ae_restrict_of_ae (Lp.coeFn_smul (θ 0) u₁),
      ae_restrict_of_ae (Lp.coeFn_smul (θ 1) u₂)] with x hx hx₁ hx₂
    rw [piecewiseIndicatorRealisation_def]
    change ((θ 0 • u₁ + θ 1 • u₂ : Lp ℝ 2 (volume : Measure ℝ)) x) * f x = _
    rw [hx]; simp only [Pi.add_apply, hx₁, hx₂, Pi.smul_apply, smul_eq_mul]; ring
  have hint (r s : ℝ) : Integrable (fun x ↦ intervalIndicatorLp r s x * f x) (volume.restrict Ω) :=
    (Integrable.indicator hf (measurableSet_Ioo (a := r) (b := s))).congr
      (intervalIndicatorLp_mul_ae_eq r s f).symm
  have hval (r s : ℝ) : ∫ (x : ℝ) in Ω, intervalIndicatorLp r s x * f x =
      ∫ (x : ℝ) in Ioo r s ∩ Ω, f x := by
    rw [integral_congr_ae (intervalIndicatorLp_mul_ae_eq r s f),
      setIntegral_indicator measurableSet_Ioo, inter_comm]
  rw [integral_congr_ae hae,
    integral_add ((hint (θ 2) (θ 3)).const_mul (θ 0)) ((hint (θ 3) (θ 4)).const_mul (θ 1)),
    integral_const_mul, integral_const_mul, hval (θ 2) (θ 3), hval (θ 3) (θ 4)]

/-- Load integral `∫_{(aΩ, bΩ)} R(θ) f = w₁ ∫_{(a,b)} f + w₂ ∫_{(b,c)} f` for `θ ∈ Θ`. -/
theorem setIntegral_piecewiseIndicatorRealisation_mul_of_mem {aΩ bΩ : ℝ}
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo aΩ bΩ) volume)
    {θ : EuclideanSpace ℝ (Fin 5)} (hθ : θ ∈ piecewiseIndicatorParamSet aΩ bΩ) :
    ∫ (x : ℝ) in Ioo aΩ bΩ, piecewiseIndicatorRealisation θ x * f x =
      θ 0 * (∫ (x : ℝ) in Ioo (θ 2) (θ 3), f x) + θ 1 * (∫ (x : ℝ) in Ioo (θ 3) (θ 4), f x) := by
  rcases hθ with ⟨ha, h23, h34, hb⟩
  rw [setIntegral_piecewiseIndicatorRealisation_mul measurableSet_Ioo hf θ,
    inter_eq_left.mpr (Ioo_subset_Ioo ha (h34.trans hb)),
    inter_eq_left.mpr (Ioo_subset_Ioo (ha.trans h23) hb)]

private lemma setIntegral_Ioo_eq_interval_sub {f : ℝ → ℝ} {x₀ r s : ℝ} (hrs : r ≤ s)
    (hxr : IntervalIntegrable f volume x₀ r) (hrs_i : IntervalIntegrable f volume r s) :
    ∫ (x : ℝ) in Ioo r s, f x = (∫ x in x₀..s, f x) - ∫ x in x₀..r, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrs]
  linarith [intervalIntegral.integral_add_adjacent_intervals hxr hrs_i]

/-- Smoothness transfer for the load term: if `f` is `C^n` and integrable on `(a_Ω, b_Ω)`, then
`θ ↦ ∫_{(a_Ω, b_Ω)} R(θ) f` is `C^{n+1}` at every interior `θ` with `a_Ω < a < b < c < b_Ω`. -/
theorem contDiffAt_setIntegral_piecewiseIndicatorRealisation_mul {aΩ bΩ : ℝ} {n : ℕ∞}
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioo aΩ bΩ) volume)
    (hf_smooth : ContDiffOn ℝ n f (Ioo aΩ bΩ)) {θ : EuclideanSpace ℝ (Fin 5)}
    (ha : aΩ < θ 2) (h23 : θ 2 < θ 3) (h34 : θ 3 < θ 4) (hb : θ 4 < bΩ) :
    ContDiffAt ℝ (n + 1 : ℕ∞)
      (fun η ↦ ∫ (x : ℝ) in Ioo aΩ bΩ, piecewiseIndicatorRealisation η x * f x) θ := by
  have hf_cont : ContinuousOn f (Ioo aΩ bΩ) := hf_smooth.continuousOn
  let x₀ : ℝ := θ 2; have hx₀ : x₀ ∈ Ioo aΩ bΩ := ⟨ha, by linarith⟩
  let F : ℝ → ℝ := fun t ↦ ∫ x in x₀..t, f x
  have hint_sub (r s : ℝ) (hr : r ∈ Ioo aΩ bΩ) (hs : s ∈ Ioo aΩ bΩ) :
      IntervalIntegrable f volume r s :=
    (hf_cont.mono (by
      rw [uIcc]; exact Icc_subset_Ioo (lt_min hr.1 hs.1) (max_lt hr.2 hs.2))).intervalIntegrable
  have hF_deriv (t : ℝ) (ht : t ∈ Ioo aΩ bΩ) : HasStrictDerivAt F (f t) t :=
    intervalIntegral.integral_hasStrictDerivAt_right (hint_sub x₀ t hx₀ ht)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hf_int.aestronglyMeasurable
        (isOpen_Ioo.mem_nhds ht)) (hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hF_smooth : ContDiffOn ℝ (n + 1 : ℕ∞) F (Ioo aΩ bΩ) := by
    rw [WithTop.coe_add, WithTop.coe_one]
    exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨fun t ht ↦ (hF_deriv t ht).hasDerivAt.differentiableAt.differentiableWithinAt,
        fun hω ↦ absurd hω WithTop.coe_ne_top,
        hf_smooth.congr fun t ht ↦ (hF_deriv t ht).hasDerivAt.deriv⟩
  let p := fun i : Fin 5 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hc (i : Fin 5) : ContDiffAt ℝ (n + 1 : ℕ∞) (fun η : EuclideanSpace ℝ (Fin 5) ↦ η i) θ :=
    (p i).contDiff.contDiffAt
  have hFc (i : Fin 5) (hi : θ i ∈ Ioo aΩ bΩ) :
      ContDiffAt ℝ (n + 1 : ℕ∞) (fun η : EuclideanSpace ℝ (Fin 5) ↦ F (η i)) θ :=
    ContDiffAt.comp θ (hF_smooth.contDiffAt (isOpen_Ioo.mem_nhds hi)) (hc i)
  have hg := (((hc 0).mul ((hFc 3 ⟨by linarith, by linarith⟩).sub (hFc 2 hx₀))).add
    ((hc 1).mul ((hFc 4 ⟨by linarith, hb⟩).sub (hFc 3 ⟨by linarith, by linarith⟩))))
  have hU : IsOpen {η : EuclideanSpace ℝ (Fin 5) |
      aΩ < p 2 η ∧ p 2 η < p 3 η ∧ p 3 η < p 4 η ∧ p 4 η < bΩ} :=
    (isOpen_lt continuous_const (p 2).continuous).inter <|
      (isOpen_lt (p 2).continuous (p 3).continuous).inter <|
        (isOpen_lt (p 3).continuous (p 4).continuous).inter
          (isOpen_lt (p 4).continuous continuous_const)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds ⟨ha, h23, h34, hb⟩] with η ⟨hηa, hη23, hη34, hηb⟩
  change aΩ < η 2 at hηa; change η 2 < η 3 at hη23; change η 3 < η 4 at hη34
  change η 4 < bΩ at hηb
  change ∫ (x : ℝ) in Ioo aΩ bΩ, piecewiseIndicatorRealisation η x * f x =
    η 0 * (F (η 3) - F (η 2)) + η 1 * (F (η 4) - F (η 3))
  rw [setIntegral_piecewiseIndicatorRealisation_mul_of_mem hf_int
      ⟨hηa.le, hη23.le, hη34.le, hηb.le⟩,
    setIntegral_Ioo_eq_interval_sub hη23.le (hint_sub x₀ _ hx₀ ⟨hηa, by linarith⟩)
      (hint_sub _ _ ⟨hηa, by linarith⟩ ⟨by linarith, by linarith⟩),
    setIntegral_Ioo_eq_interval_sub hη34.le (hint_sub x₀ _ hx₀ ⟨by linarith, by linarith⟩)
      (hint_sub _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, hηb⟩)]

/-- Distributional Fréchet derivative of `R(θ)` paired against any continuous integrable test
function `φ : ℝ → ℝ` at `θ` with `a < b < c`, matching
`DR(θ) = χ_{(a,b)} dw₁ + χ_{(b,c)} dw₂ - w₁ δ_a da + (w₁ - w₂) δ_b db + w₂ δ_c dc`. -/
theorem hasFDerivAt_pairing_piecewiseIndicatorRealisation {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_int : Integrable φ volume)
    {θ : EuclideanSpace ℝ (Fin 5)} (h23 : θ 2 < θ 3) (h34 : θ 3 < θ 4) :
    HasFDerivAt (fun η ↦ ∫ (x : ℝ), piecewiseIndicatorRealisation η x * φ x)
      ((∫ (x : ℝ) in Ioo (θ 2) (θ 3), φ x) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (∫ (x : ℝ) in Ioo (θ 3) (θ 4), φ x) • EuclideanSpace.proj (𝕜 := ℝ) 1 -
        (θ 0 * φ (θ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
        ((θ 0 - θ 1) * φ (θ 3)) • EuclideanSpace.proj (𝕜 := ℝ) 3 +
        (θ 1 * φ (θ 4)) • EuclideanSpace.proj (𝕜 := ℝ) 4) θ := by
  let F : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, φ x
  let p := fun i : Fin 5 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hp (i : Fin 5) : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 5) ↦ η i) (p i) θ :=
    (p i).hasFDerivAt
  have hFc (i : Fin 5) : HasFDerivAt (F ∘ fun η : EuclideanSpace ℝ (Fin 5) ↦ η i)
      (φ (θ i) • p i) θ :=
    (((hφ_cont.integral_hasStrictDerivAt 0 (θ i)).hasDerivAt).comp_hasFDerivAt θ
      (hp i)).congr_fderiv (by ext dθ; simp)
  have hg := (((hp 0).mul ((hFc 3).sub (hFc 2))).add ((hp 1).mul ((hFc 4).sub (hFc 3))))
  have hU : IsOpen {η : EuclideanSpace ℝ (Fin 5) | p 2 η < p 3 η ∧ p 3 η < p 4 η} :=
    (isOpen_lt (p 2).continuous (p 3).continuous).inter
      (isOpen_lt (p 3).continuous (p 4).continuous)
  have hsub (r s : ℝ) (hrs : r ≤ s) : ∫ (x : ℝ) in Ioo r s, φ x = F s - F r :=
    setIntegral_Ioo_eq_interval_sub hrs (hφ_cont.intervalIntegrable (μ := volume) 0 r)
      (hφ_cont.intervalIntegrable (μ := volume) r s)
  have heq : ((fun η : EuclideanSpace ℝ (Fin 5) ↦ η 0) *
      ((F ∘ fun η ↦ η 3) - (F ∘ fun η ↦ η 2)) +
      (fun η ↦ η 1) * ((F ∘ fun η ↦ η 4) - (F ∘ fun η ↦ η 3))) =ᶠ[𝓝 θ]
      (fun η ↦ ∫ (x : ℝ), piecewiseIndicatorRealisation η x * φ x) := by
    filter_upwards [hU.mem_nhds ⟨h23, h34⟩] with η ⟨hη23, hη34⟩
    change η 2 < η 3 at hη23; change η 3 < η 4 at hη34
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
    have hset := setIntegral_piecewiseIndicatorRealisation_mul MeasurableSet.univ
      hφ_int.integrableOn η
    rw [Measure.restrict_univ] at hset
    rw [hset, inter_univ, inter_univ, hsub (η 2) (η 3) hη23.le, hsub (η 3) (η 4) hη34.le]
  refine (hg.congr_of_eventuallyEq heq.symm).congr_fderiv ?_
  ext dθ
  simp only [add_apply, sub_apply, smul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul,
    hsub (θ 2) (θ 3) h23.le, hsub (θ 3) (θ 4) h34.le]; ring

/-- Non-differentiability of `piecewiseIndicatorRealisation` into `L^2(ℝ)` when `w₁ ≠ 0` and
`a < b`. -/
theorem not_differentiableAt_piecewiseIndicatorRealisation {θ : EuclideanSpace ℝ (Fin 5)}
    (hθ0 : θ 0 ≠ 0) (h23 : θ 2 < θ 3) :
    ¬ DifferentiableAt ℝ piecewiseIndicatorRealisation θ := by
  intro hd
  let e₂ : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single 2 1
  let g : ℝ → Lp ℝ 2 (volume : Measure ℝ) := piecewiseIndicatorRealisation ∘ fun t ↦ θ + t • e₂
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • e₂) e₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add θ
  have hd0 : HasFDerivAt piecewiseIndicatorRealisation
      (fderiv ℝ piecewiseIndicatorRealisation θ) (θ + (0 : ℝ) • e₂) := by simpa using hd.hasFDerivAt
  have hg : HasDerivAt g (fderiv ℝ piecewiseIndicatorRealisation θ e₂) 0 :=
    ((hd0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt).congr_deriv (by simp)
  let v := fderiv ℝ piecewiseIndicatorRealisation θ e₂
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hg).bound zero_lt_one)
  let M : ℝ := 1 + ‖v‖; have hM_pos : 0 < M := by positivity
  let t : ℝ := min (δ / 2) (min ((θ 3 - θ 2) / 2) ((θ 0) ^ 2 / (2 * M ^ 2)))
  have ht_pos : 0 < t := lt_min (by positivity) (lt_min (div_pos (sub_pos.mpr h23) two_pos)
    (div_pos (sq_pos_of_ne_zero hθ0) (by positivity)))
  have ht_δ : |t| < δ :=
    (abs_of_pos ht_pos).trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have ht_sub : t < θ 3 - θ 2 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have ht_M : t ≤ (θ 0) ^ 2 / (2 * M ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hlip : ‖g t - g 0‖ ≤ M * t := by
    have hbound := hδ (y := t) (by simpa [Real.dist_eq] using ht_δ)
    rw [sub_zero, one_mul, Real.norm_eq_abs, abs_of_pos ht_pos] at hbound
    have htri := norm_add_le (g t - g 0 - t • v) (t • v)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at htri
    linarith [hbound, htri, show M * t = t + t * ‖v‖ by simp only [M]; ring]
  let u_t := intervalIndicatorLp (θ 2 + t) (θ 3); let u_0 := intervalIndicatorLp (θ 2) (θ 3)
  have hg_diff : g t - g 0 = θ 0 • (u_t - u_0) := by
    have hc : (θ + t • e₂) 0 = θ 0 ∧ (θ + t • e₂) 1 = θ 1 ∧ (θ + t • e₂) 2 = θ 2 + t ∧
        (θ + t • e₂) 3 = θ 3 ∧ (θ + t • e₂) 4 = θ 4 := by simp [e₂]
    have hg0 : g 0 = piecewiseIndicatorRealisation θ := by simp [g]
    rw [hg0]; dsimp only [g, Function.comp_apply]
    rw [piecewiseIndicatorRealisation_def, piecewiseIndicatorRealisation_def,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
    change θ 0 • u_t + θ 1 • intervalIndicatorLp (θ 3) (θ 4) -
      (θ 0 • u_0 + θ 1 • intervalIndicatorLp (θ 3) (θ 4)) = θ 0 • (u_t - u_0)
    rw [smul_sub]; abel
  have hut_u0 : ‖u_t - u_0‖ ^ 2 = t := by
    have h_t0 : ⟪u_t, u_0⟫_ℝ = θ 3 - (θ 2 + t) := by
      rw [inner_intervalIndicatorLp, inter_eq_left.mpr (Ioo_subset_Ioo (by linarith) le_rfl),
        Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq u_t, ← real_inner_self_eq_norm_sq u_0,
      inner_intervalIndicatorLp_self (by linarith), inner_intervalIndicatorLp_self h23.le, h_t0]
    ring
  have hnorm_sq : ‖g t - g 0‖ ^ 2 = (θ 0) ^ 2 * t := by
    rw [hg_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hut_u0]
  have hsq_le : ‖g t - g 0‖ ^ 2 ≤ M ^ 2 * t ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hlip]
  have hMt : 2 * M ^ 2 * t ≤ (θ 0) ^ 2 := by
    rwa [le_div_iff₀ (show 0 < 2 * M ^ 2 by positivity), mul_comm] at ht_M
  nlinarith [sq_pos_of_ne_zero hθ0]

end PiecewiseIndicatorExample

/-! ### Non-convex directional convexity example on `ℝ^2` -/
section DirectionalConvexityExample

section GeneralBregmanDirectional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Set-valued Bregman projection `Π_ψ(z; M) = {u ∈ M : u ∈ argmin_{w ∈ M} D_ψ(w; z)}` onto `M`. -/
def bregmanProjSet (ψ : E → ℝ) (M : Set E) (z : E) : Set E :=
  {u ∈ M | IsMinOn (fun w ↦ bregmanDivergence ψ w z) M u}
/-- Definitional unfolding of `bregmanProjSet`. -/
theorem bregmanProjSet_def (ψ : E → ℝ) (M : Set E) (z : E) :
    bregmanProjSet ψ M z = {u ∈ M | IsMinOn (fun w ↦ bregmanDivergence ψ w z) M u} := by rfl
/-- Membership characterization for `bregmanProjSet`. -/
@[simp, grind =] theorem mem_bregmanProjSet_iff {ψ : E → ℝ} {M : Set E} {z u : E} :
    u ∈ bregmanProjSet ψ M z ↔ u ∈ M ∧ IsMinOn (fun w ↦ bregmanDivergence ψ w z) M u := by rfl

/-- Scalar directional convexity of `f : E → ℝ` on `S` toward Bregman projections onto its
minimisers `{u ∈ X : IsMinOn f X u}`. -/
def IsBregmanDirectionallyConvexOn (ψ : E → ℝ) (X : Set E) (f : E → ℝ) (S : Set E) : Prop :=
  ∀ z ∈ S, ∃ zStar ∈ bregmanProjSet ψ {u ∈ X | IsMinOn f X u} z, ConvexOn ℝ (segment ℝ z zStar) f
/-- Definitional unfolding of `IsBregmanDirectionallyConvexOn`. -/
theorem isBregmanDirectionallyConvexOn_def (ψ : E → ℝ) (X : Set E) (f : E → ℝ) (S : Set E) :
    IsBregmanDirectionallyConvexOn ψ X f S =
      (∀ z ∈ S, ∃ zStar ∈ bregmanProjSet ψ {u ∈ X | IsMinOn f X u} z,
        ConvexOn ℝ (segment ℝ z zStar) f) := by rfl
/-- Logical equivalence for `IsBregmanDirectionallyConvexOn`. -/
@[simp, grind =] theorem isBregmanDirectionallyConvexOn_iff {ψ : E → ℝ} {X : Set E} {f : E → ℝ}
    {S : Set E} : IsBregmanDirectionallyConvexOn ψ X f S ↔
      ∀ z ∈ S, ∃ zStar ∈ bregmanProjSet ψ {u ∈ X | IsMinOn f X u} z,
        ConvexOn ℝ (segment ℝ z zStar) f := by rfl
end GeneralBregmanDirectional

private lemma norm_sq_fin_two (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Annular quartic potential `f(z) = (‖z‖_2 ^ 2 - 1) ^ 2` on `ℝ^2`. -/
def annularPotential (z : EuclideanSpace ℝ (Fin 2)) : ℝ := (‖z‖ ^ 2 - 1) ^ 2
/-- Definitional unfolding of `annularPotential`. -/
theorem annularPotential_def (z : EuclideanSpace ℝ (Fin 2)) :
    annularPotential z = (‖z‖ ^ 2 - 1) ^ 2 := by rfl
/-- Coordinate representation `annularPotential (x, y) = (x ^ 2 + y ^ 2 - 1) ^ 2` on `ℝ^2`. -/
theorem annularPotential_eq_coords (z : EuclideanSpace ℝ (Fin 2)) :
    annularPotential z = (z 0 ^ 2 + z 1 ^ 2 - 1) ^ 2 := by
  rw [annularPotential_def, norm_sq_fin_two]
/-- Standard Euclidean distance-generating potential `ψ(z) = (1 / 2) * ‖z‖_2 ^ 2` on `ℝ^2`. -/
def euclidPsi (z : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖z‖ ^ 2
/-- Definitional unfolding of `euclidPsi`. -/
theorem euclidPsi_def (z : EuclideanSpace ℝ (Fin 2)) : euclidPsi z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by rfl
/-- Nonnegativity of `annularPotential`. -/
theorem annularPotential_nonneg (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ annularPotential z :=
  sq_nonneg _
/-- `annularPotential z = 0` if and only if `z` lies on the unit circle `‖z‖ = 1`. -/
@[simp, grind =] theorem annularPotential_eq_zero_iff {z : EuclideanSpace ℝ (Fin 2)} :
    annularPotential z = 0 ↔ ‖z‖ = 1 := by
  rw [annularPotential_def, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by rw [h, one_pow]⟩

/-- The global minimiser set of `annularPotential` on `ℝ^2` is the unit circle `{z | ‖z‖ = 1}`. -/
theorem minimisers_annularPotential :
    {z : EuclideanSpace ℝ (Fin 2) | IsMinOn annularPotential univ z} =
      {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ = 1} := by
  ext z; simp only [Set.mem_ofPred]; refine ⟨fun hmin ↦ ?_, fun hz _ _ ↦ ?_⟩
  · have he₀ : annularPotential (EuclideanSpace.single 0 1) = 0 := by
      rw [annularPotential_eq_coords]; simp
    have hle : annularPotential z ≤ annularPotential (EuclideanSpace.single 0 1) :=
      hmin (mem_univ _)
    rw [he₀] at hle
    exact annularPotential_eq_zero_iff.mp (le_antisymm hle (annularPotential_nonneg z))
  · change annularPotential z ≤ annularPotential _
    rw [annularPotential_eq_zero_iff.mpr hz]; exact annularPotential_nonneg _

/-- For `z ≠ 0`, the Euclidean Bregman projection onto `{u | ‖u‖ = 1}` is uniquely `‖z‖⁻¹ • z`. -/
theorem bregmanProjSet_euclidPsi_unitCircle {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    bregmanProjSet euclidPsi {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ = 1} z = {‖z‖⁻¹ • z} := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set u₀ : EuclideanSpace ℝ (Fin 2) := ‖z‖⁻¹ • z
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hbreg (w : EuclideanSpace ℝ (Fin 2)) :
      bregmanDivergence euclidPsi w z = (1 / 2 : ℝ) * ‖w - z‖ ^ 2 :=
    bregmanDivergence_half_norm_sq w z
  have hu₀_sub : ‖u₀ - z‖ ^ 2 = (1 - ‖z‖) ^ 2 := by
    rw [norm_sub_sq_real, hu₀_norm, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]; field_simp; ring
  ext u; simp only [mem_bregmanProjSet_iff, Set.mem_ofPred, mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hu_norm, hmin⟩
    have hle : bregmanDivergence euclidPsi u z ≤ bregmanDivergence euclidPsi u₀ z := hmin hu₀_norm
    rw [hbreg u, hbreg u₀, hu₀_sub, norm_sub_sq_real, hu_norm] at hle
    have hmul : 1 ≤ ‖z‖⁻¹ * ⟪u, z⟫_ℝ := by rw [← div_eq_inv_mul, one_le_div hnorm_pos]; linarith
    have hdiff : ‖u - u₀‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hu_norm, hu₀_norm, inner_smul_right]; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff (sq_nonneg _))))
  · rintro rfl; refine ⟨hu₀_norm, fun w hw ↦ ?_⟩
    change bregmanDivergence euclidPsi u₀ z ≤ bregmanDivergence euclidPsi w z
    rw [hbreg u₀, hbreg w, hu₀_sub, norm_sub_sq_real, hw]
    linarith [(real_inner_le_norm w z).trans_eq (by rw [hw, one_mul])]

private lemma convexOn_annular_radial :
    ConvexOn ℝ {r : ℝ | 0 ≤ r ∧ 1 ≤ 3 * r ^ 2} (fun r ↦ (r ^ 2 - 1) ^ 2) := by
  have hconv : Convex ℝ {r : ℝ | 0 ≤ r ∧ 1 ≤ 3 * r ^ 2} := by
    rintro r₁ ⟨hr₁, hsq₁⟩ r₂ ⟨hr₂, hsq₂⟩ a b ha hb hab
    have hr₁₂ : 1 ≤ 3 * (r₁ * r₂) := by
      nlinarith [mul_nonneg hr₁ hr₂, show 1 ≤ (3 * (r₁ * r₂)) ^ 2 by nlinarith [hsq₁, hsq₂]]
    have hb_eq : b = 1 - a := by linarith
    exact ⟨by positivity, by
      simp only [smul_eq_mul]
      linarith [le_mul_of_one_le_right (sq_nonneg a) hsq₁,
        le_mul_of_one_le_right (show 0 ≤ 2 * a * b by positivity) hr₁₂,
        le_mul_of_one_le_right (sq_nonneg b) hsq₂,
        show a ^ 2 + 2 * a * b + b ^ 2 = 1 by rw [hb_eq]; ring,
        show 3 * (a * r₁ + b * r₂) ^ 2 =
          a ^ 2 * (3 * r₁ ^ 2) + 2 * a * b * (3 * (r₁ * r₂)) + b ^ 2 * (3 * r₂ ^ 2) by ring]⟩
  refine ⟨hconv, fun r₁ ⟨hr₁, hsq₁⟩ r₂ ⟨hr₂, hsq₂⟩ a b ha hb hab ↦ ?_⟩
  have hm_sq : 1 ≤ 3 * (a * r₁ + b * r₂) ^ 2 := (hconv ⟨hr₁, hsq₁⟩ ⟨hr₂, hsq₂⟩ ha hb hab).2
  have hr₁₂ : 1 ≤ 3 * (r₁ * r₂) := by
    nlinarith [mul_nonneg hr₁ hr₂, show 1 ≤ (3 * (r₁ * r₂)) ^ 2 by nlinarith [hsq₁, hsq₂]]
  have hb_eq : b = 1 - a := by linarith
  simp only [smul_eq_mul] at hm_sq ⊢
  have hbr : 0 ≤ (r₁ + r₂) ^ 2 + (a * r₁ + b * r₂) ^ 2 + a * r₁ ^ 2 + b * r₂ ^ 2 - 2 := by
    linarith [le_mul_of_one_le_right ha hsq₁, le_mul_of_one_le_right hb hsq₂, hab,
      show 3 * (r₁ + r₂) ^ 2 = 3 * r₁ ^ 2 + 2 * (3 * (r₁ * r₂)) + 3 * r₂ ^ 2 by ring,
      show 3 * (a * r₁ ^ 2 + b * r₂ ^ 2) = a * (3 * r₁ ^ 2) + b * (3 * r₂ ^ 2) by ring]
  linarith [mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r₁ - r₂))) hbr,
    show a * (r₁ ^ 2 - 1) ^ 2 + b * (r₂ ^ 2 - 1) ^ 2 - ((a * r₁ + b * r₂) ^ 2 - 1) ^ 2 =
      a * b * (r₁ - r₂) ^ 2 *
        ((r₁ + r₂) ^ 2 + (a * r₁ + b * r₂) ^ 2 + a * r₁ ^ 2 + b * r₂ ^ 2 - 2) by rw [hb_eq]; ring]

/-- Directional convexity of `annularPotential` on `{z : 1 / 3 ≤ ‖z‖ ^ 2}` under `euclidPsi`. -/
theorem isBregmanDirectionallyConvexOn_annularPotential :
    IsBregmanDirectionallyConvexOn euclidPsi univ annularPotential
      {z : EuclideanSpace ℝ (Fin 2) | 1 / 3 ≤ ‖z‖ ^ 2} := by
  rw [isBregmanDirectionallyConvexOn_iff]
  have hmin_set : {u : EuclideanSpace ℝ (Fin 2) | u ∈ univ ∧ IsMinOn annularPotential univ u} =
      {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ = 1} := by simpa using minimisers_annularPotential
  rw [hmin_set]; intro z hz; change 1 / 3 ≤ ‖z‖ ^ 2 at hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz; norm_num at hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let u₀ : EuclideanSpace ℝ (Fin 2) := ‖z‖⁻¹ • z
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hz_eq : z = ‖z‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
  have hval (r : ℝ) (hr : 0 ≤ r) : annularPotential (r • u₀) = (r ^ 2 - 1) ^ 2 := by
    rw [annularPotential_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu₀_norm, mul_one]
  have hz_mem : ‖z‖ ∈ {r : ℝ | 0 ≤ r ∧ 1 ≤ 3 * r ^ 2} := ⟨hnorm_pos.le, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ 1 ≤ 3 * r ^ 2} := ⟨zero_le_one, by norm_num⟩
  refine ⟨u₀, by rw [bregmanProjSet_euclidPsi_unitCircle hz_ne]; rfl, convex_segment z u₀,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases hx with ⟨c₁, d₁, hc₁, hd₁, hcd₁, rfl⟩; rcases hy with ⟨c₂, d₂, hc₂, hd₂, hcd₂, rfl⟩
  let r₁ : ℝ := c₁ * ‖z‖ + d₁ * 1; let r₂ : ℝ := c₂ * ‖z‖ + d₂ * 1
  have hr₁ := convexOn_annular_radial.1 hz_mem h1_mem hc₁ hd₁ hcd₁
  have hr₂ := convexOn_annular_radial.1 hz_mem h1_mem hc₂ hd₂ hcd₂
  have hx_eq : c₁ • z + d₁ • u₀ = r₁ • u₀ := by rw [hz_eq, smul_smul, ← add_smul]; simp [r₁]
  have hy_eq : c₂ • z + d₂ • u₀ = r₂ • u₀ := by rw [hz_eq, smul_smul, ← add_smul]; simp [r₂]
  have hcomb (v : EuclideanSpace ℝ (Fin 2)) : a • (r₁ • v) + b • (r₂ • v) = (a * r₁ + b * r₂) • v :=
    by rw [smul_smul, smul_smul, ← add_smul]
  rw [hx_eq, hy_eq, hcomb u₀, smul_eq_mul, smul_eq_mul, hval r₁ hr₁.1, hval r₂ hr₂.1,
    hval (a * r₁ + b * r₂) (convexOn_annular_radial.1 hr₁ hr₂ ha hb hab).1]
  exact convexOn_annular_radial.2 hr₁ hr₂ ha hb hab

/-- Explicit segment inside `{z : 1 / 3 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 1}` along which `annularPotential`
strictly violates midpoint convexity (`pPos = (3/5, 1/5)`, `pNeg = (3/5, -1/5)`). -/
theorem exists_segment_subset_annulus_midpoint_strict :
    ∃ pPos pNeg : EuclideanSpace ℝ (Fin 2),
      segment ℝ pPos pNeg ⊆ {z : EuclideanSpace ℝ (Fin 2) | 1 / 3 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 1} ∧
        (1 / 2 : ℝ) * annularPotential pPos + (1 / 2 : ℝ) * annularPotential pNeg <
          annularPotential ((1 / 2 : ℝ) • pPos + (1 / 2 : ℝ) • pNeg) ∧
        ¬ ConvexOn ℝ (segment ℝ pPos pNeg) annularPotential := by
  let pPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 1 / 5]
  let pNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, -1 / 5]
  have hpPos : annularPotential pPos = 225 / 625 := by
    rw [annularPotential_eq_coords]; simp [pPos]; norm_num
  have hpNeg : annularPotential pNeg = 225 / 625 := by
    rw [annularPotential_eq_coords]; simp [pNeg]; norm_num
  have hpMid : annularPotential ((1 / 2 : ℝ) • pPos + (1 / 2 : ℝ) • pNeg) = 256 / 625 := by
    rw [annularPotential_eq_coords]; simp [pPos, pNeg]; norm_num
  refine ⟨pPos, pNeg, ?_, by linarith, fun hconv ↦ ?_⟩
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hz0 : (a • pPos + b • pNeg) 0 = 3 / 5 := by simp [pPos, pNeg]; linarith
    have hz1 : ((a • pPos + b • pNeg) 1) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      have heq : (a • pPos + b • pNeg) 1 = (a - b) * (1 / 5) := by simp [pPos, pNeg]; ring
      rw [heq, mul_pow]; nlinarith [show (a - b) ^ 2 ≤ 1 by nlinarith]
    rw [Set.mem_ofPred, norm_sq_fin_two, hz0]
    exact ⟨by linarith [sq_nonneg ((a • pPos + b • pNeg) 1)], by linarith⟩
  · have hmid := hconv.2 (left_mem_segment ℝ pPos pNeg) (right_mem_segment ℝ pPos pNeg)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid; linarith
/-- `annularPotential` is not convex on `{z ∈ ℝ^2 : 1 / 3 ≤ ‖z‖ ^ 2}`. -/
theorem not_convexOn_annularPotential_of_third :
    ¬ ConvexOn ℝ {z : EuclideanSpace ℝ (Fin 2) | 1 / 3 ≤ ‖z‖ ^ 2} annularPotential := by
  intro hconv
  obtain ⟨pPos, pNeg, hsub, _, hnot⟩ := exists_segment_subset_annulus_midpoint_strict
  exact hnot ⟨convex_segment pPos pNeg, fun _ hx _ hy _ _ ha hb hab ↦
    hconv.2 (hsub hx).1 (hsub hy).1 ha hb hab⟩

/-- `annularPotential` is convex on every convex subset `C ⊆ {z ∈ ℝ^2 : 1 ≤ ‖z‖ ^ 2}`. -/
theorem convexOn_annularPotential_of_subset_exterior {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC_conv : Convex ℝ C) (hC_ext : C ⊆ {z : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖z‖ ^ 2}) :
    ConvexOn ℝ C annularPotential := by
  refine ⟨hC_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [annularPotential_def, smul_eq_mul]
  have hge_one : 1 ≤ ‖a • x + b • y‖ ^ 2 := hC_ext (hC_conv hx hy ha hb hab)
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb])
  have hb_eq : b = 1 - a := by linarith
  have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖)),
      show a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 by
        rw [hb_eq]; ring]
  have hstep1 : (‖a • x + b • y‖ ^ 2 - 1) ^ 2 ≤ (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - 1) ^ 2 := by
    nlinarith [hge_one, mul_self_le_mul_self (norm_nonneg _) htri, hsq2]
  linarith [hstep1, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2)),
    show a * (‖x‖ ^ 2 - 1) ^ 2 + b * (‖y‖ ^ 2 - 1) ^ 2 - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - 1) ^ 2 =
      a * b * (‖x‖ ^ 2 - ‖y‖ ^ 2) ^ 2 by rw [hb_eq]; ring]
/-- `annularPotential` is convex on every convex subset of `{z : r ≤ ‖z‖ ^ 2}` iff `1 ≤ r`. -/
theorem forall_convexOn_annularPotential_iff_one_le {r : ℝ} :
    (∀ C ⊆ {z : EuclideanSpace ℝ (Fin 2) | r ≤ ‖z‖ ^ 2},
      Convex ℝ C → ConvexOn ℝ C annularPotential) ↔ 1 ≤ r := by
  refine ⟨?_, fun hr C hC hC_conv ↦
    convexOn_annularPotential_of_subset_exterior hC_conv (hC.trans fun _ hz ↦ le_trans hr hz)⟩
  intro hall; by_contra hr_lt; push Not at hr_lt
  let a : ℝ := max 0 r; have ha_lt : a < 1 := max_lt zero_lt_one hr_lt
  let x₀ : ℝ := Real.sqrt a; let t : ℝ := Real.sqrt ((1 - a) / 2)
  have hx₀_sq : x₀ ^ 2 = a := Real.sq_sqrt (le_max_left 0 r)
  have ht_sq : t ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith)
  let qPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, t]
  let qNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, -t]
  have hsub : segment ℝ qPos qNeg ⊆ {z : EuclideanSpace ℝ (Fin 2) | r ≤ ‖z‖ ^ 2} := by
    rintro z ⟨c₁, c₂, _, _, hsum, rfl⟩
    have hz0 : (c₁ • qPos + c₂ • qNeg) 0 = x₀ := by simp [qPos, qNeg, ← add_mul, hsum]
    rw [Set.mem_ofPred, norm_sq_fin_two, hz0, hx₀_sq]
    exact (le_max_right 0 r).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hmid := (hall (segment ℝ qPos qNeg) hsub (convex_segment qPos qNeg)).2
    (left_mem_segment ℝ qPos qNeg) (right_mem_segment ℝ qPos qNeg)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hqPos : annularPotential qPos = (1 - a) ^ 2 / 4 := by
    rw [annularPotential_eq_coords]; simp [qPos, hx₀_sq, ht_sq]; ring
  have hqNeg : annularPotential qNeg = (1 - a) ^ 2 / 4 := by
    rw [annularPotential_eq_coords]; simp [qNeg, hx₀_sq, ht_sq]; ring
  have hqMid : annularPotential ((1 / 2 : ℝ) • qPos + (1 / 2 : ℝ) • qNeg) = (1 - a) ^ 2 := by
    have h0 : ((1 / 2 : ℝ) • qPos + (1 / 2 : ℝ) • qNeg) 0 = x₀ := by simp [qPos, qNeg]; ring
    have h1 : ((1 / 2 : ℝ) • qPos + (1 / 2 : ℝ) • qNeg) 1 = 0 := by simp [qPos, qNeg]
    rw [annularPotential_eq_coords, h0, h1, hx₀_sq]; ring
  linarith [sq_pos_of_ne_zero (show 1 - a ≠ 0 by linarith)]
end DirectionalConvexityExample
end Papers.arxiv_2508_17687
