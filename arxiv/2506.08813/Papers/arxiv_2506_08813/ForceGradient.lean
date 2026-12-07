module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Schäfers, Jacob Finkenrath, Michael
   Günther, Francesco Knechtli, "Numerical stability of force-gradient integrators and their
   Hessian-free variants in lattice QCD simulations", arXiv:2506.08813 (v2),
   https://arxiv.org/abs/2506.08813v2, DOI: https://doi.org/10.1016/j.cpc.2026.110034. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08813.Integrators

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Force-Gradient Integrators and Hessian-Free Variants

Under standard Lean axioms, this module formalizes Sections 2.3 and 2.4 together with Remark 1
(`integrators.tex`, lines 109–191, Eqs. (10)–(14)) of Schäfers,
Finkenrath, Günther, and Knechtli (`arXiv:2506.08813v2`), building on
`Papers.arxiv_2506_08813.Integrators` and
`PaperLib.NumericalAnalysis.TimeIntegration.ForceGradient`:

1. **Force-gradient integrators and modified potential (Section 2.3, Eqs. (10)–(12))**:
   Coordinate Hessian matrix `hessMatrix`, iterated Lie bracket formula
   $[\hat{\mathcal{V}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]]$, coordinate force-gradient step
   `coordForceGradientStep` and multi-stage integrator `coordForceGradientIntegrator`, effective
   potential $\mathcal{C}(\mathbf{q}) = \sum_{j,k} \partial_j\mathcal{V}(\mathbf{q}) M_{jk}
   \partial_k\mathcal{V}(\mathbf{q})$ and modified potential
   $\tilde{\mathcal{V}}(\mathbf{q}) = \mathcal{V}(\mathbf{q}) - \frac{c h^2}{b}
   \mathcal{C}(\mathbf{q})$, exact momentum-kick representation, coordinate symplecticity, volume
   preservation, time-reversibility, and $\mathcal{O}(h^2)$ / self-adjoint $\mathcal{O}(h^3)$
   local accuracy.
2. **Hessian-free force-gradient integrators (Section 2.4, Eqs. (13)–(14))**:
   `coordHessianFreeStep` and `coordHessianFreeIntegrator`, single-step and multi-stage
   $\mathcal{O}(h^5)$ agreement with the exact force-gradient integrator, volume preservation,
   self-adjoint time-reversibility, and $\mathcal{O}(h^3)$ local accuracy.
3. **Symplecticity characterization, quadratic exactness, and letter notation (Remark 1)**:
   Exact necessary and sufficient condition $H(\tilde{\mathbf{q}}) M H(\mathbf{q}_0) =
   H(\mathbf{q}_0) M H(\tilde{\mathbf{q}})$ for coordinate Fréchet symplecticity of a Hessian-free
   step, scalar mass matrix sufficiency, non-symplecticity counterexamples (including non-scalar
   positive definite mass matrices with everywhere self-commuting potential Hessians), exact
   coincidence of Hessian-free and force-gradient integrators on quadratic potentials, and
   `StageLetter` (`A`, `B`, `C`, `D`) scheme-word classification.

## Main declarations

- `Papers.arxiv_2506_08813.hessMatrix`,
  `Papers.arxiv_2506_08813.forceGradientVectorField_snd_apply_coords_eq`,
  `Papers.arxiv_2506_08813.coordForceGradientStep`,
  `Papers.arxiv_2506_08813.coordForceGradientIntegrator`,
  `Papers.arxiv_2506_08813.effectivePotential`,
  `Papers.arxiv_2506_08813.modifiedPotential`,
  `Papers.arxiv_2506_08813.coordForceGradientStep_eq_coordMomentumUpdate_modifiedPotential`.
- `Papers.arxiv_2506_08813.coordHessianFreeStep`,
  `Papers.arxiv_2506_08813.coordHessianFreeIntegrator`,
  `Papers.arxiv_2506_08813.coordHessianFreeStep_sub_coordForceGradientStep_isBigO`,
  `Papers.arxiv_2506_08813.coordHessianFreeIntegrator_sub_coordForceGradientIntegrator_isBigO`.
- `Papers.arxiv_2506_08813.isCoordSymplecticAt_coordHessianFreeStep_iff`,
  `Papers.arxiv_2506_08813.not_isCoordSymplecticAt_hessianFreeStep_of_commutingHessian_posDef`,
  `Papers.arxiv_2506_08813.quadraticPotential`,
  `Papers.arxiv_2506_08813.coordHessianFreeStep_eq_coordForceGradientStep_of_quadratic`,
  `Papers.arxiv_2506_08813.StageLetter`.

## Source correspondence

- `integrators.tex` (`arXiv:2506.08813v2`, Sections 2.3–2.4):
  - Eq. (10): `forceGradientVectorField_fst_eq_zero`,
    `forceGradientVectorField_snd_apply_coords_eq`, `forceGradientVectorField_snd_eq_hessMatrix`.
  - Eqs. (11)–(12):
    `coordForceGradientStep`, `coordForceGradientIntegrator`,
    `coordForceGradientStep_eq_forceGradientStep`,
    `coordForceGradientIntegrator_eq_forceGradientIntegrator`.
  - Lines 141–151 (effective and modified potential, symplecticity, volume preservation,
    self-adjointness, local accuracy): `effectivePotential`, `coordGrad_effectivePotential_eq`,
    `modifiedPotential`, `coordForceGradientStep_eq_coordMomentumUpdate_modifiedPotential`,
    `isCoordSymplecticAt_coordForceGradientIntegrator`,
    `isVolumePreservingMap_coordForceGradientIntegrator`,
    `IsSelfAdjointStages.coordForceGradientIntegrator_neg_cancel`,
    `IsSelfAdjointStages.coordForceGradientIntegrator_sub_trajectory_isBigO_cube`.
  - Eqs. (13)–(14) and
    lines 163–185: `coordHessianFreeStep`, `coordHessianFreeIntegrator`,
    `coordHessianFreeStep_sub_coordForceGradientStep_isBigO`,
    `coordHessianFreeIntegrator_sub_coordForceGradientIntegrator_isBigO`,
    `isVolumePreservingMap_coordHessianFreeIntegrator`,
    `isCoordSymplecticAt_coordHessianFreeStep_iff`,
    `coordHessianFreeIntegrator_eq_coordForceGradientIntegrator_of_quadratic`.
  - Remark 1 (lines 187–189): `StageLetter`, `StageLetter.toHessianFree`,
    `IsSplittingSequence`, `IsForceGradientSequence`, `IsHessianFreeSequence`,
    `forceGradientLetters`, `hessianFreeLetters`.

## Formalization Notes

- `integrators.tex`, Section 2.4, line 179 (`arXiv:2506.08813v2`):
  Under the standing assumption of a general symmetric positive definite mass matrix $\mathbf{M}$
  (Section 2, line 7), line 179 states that the Hessian-free update (Eq. (13)) is
  non-symplectic whenever the Hessian of $\mathcal{V}$ does not commute with itself across points
  (implying symplecticity when the Hessian of $\mathcal{V}$ commutes with itself everywhere). For a
  general symmetric $\mathbf{M}$ and nonzero $b, c, h$, the exact symplecticity condition at
  $(\mathbf{q}_0, \mathbf{p}_0)$ is $H(\tilde{\mathbf{q}}) \mathbf{M} H(\mathbf{q}_0) =
  H(\mathbf{q}_0) \mathbf{M} H(\tilde{\mathbf{q}})$
  (`isCoordSymplecticAt_coordHessianFreeStep_iff`), which reduces to Hessian self-commutativity
  when $\mathbf{M} = \mu I$ (`isCoordSymplecticAt_coordHessianFreeStep_of_scalar_mass`) but fails
  for general positive definite $\mathbf{M}$ even when $H(\mathbf{x}) H(\mathbf{y}) =
  H(\mathbf{y}) H(\mathbf{x})$ holds for all $\mathbf{x}, \mathbf{y} \in \mathbb{R}^d$, as proved
  in `not_isCoordSymplecticAt_hessianFreeStep_of_commutingHessian_posDef` on $d = 2$ with
  $\mathbf{M} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and $\mathcal{V}(q) = \frac{1}{6}
  q_0^3 + \frac{1}{2} q_1^2$.
-/

public section

open scoped Topology Matrix

namespace Papers.arxiv_2506_08813

open NumericalAnalysis

/-! ### 1. Force-Gradient Integrators and Modified Potential -/

section ForceGradientSection
variable {d : ℕ}

/-- Coordinate Hessian matrix $H(\mathbf{q})_{ij} = \partial_{q_j} \partial_{q_i}
\mathcal{V}(\mathbf{q})$ of a potential `V` on `Fin d → ℝ`. -/
noncomputable def hessMatrix (V : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (coordHess V q)
theorem hessMatrix_def (V : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    hessMatrix V q = Matrix.of (coordHess V q) := by rfl
@[simp, grind =] theorem hessMatrix_apply (V : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) (i j : Fin d) :
    hessMatrix V q i j = coordHess V q i j := by rfl

/-- The coordinate Hessian matrix `hessMatrix V q` is symmetric for any $C^2$ potential `V`. -/
theorem hessMatrix_isSymm {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (q : Fin d → ℝ) :
    (hessMatrix V q).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, coordHess_comm hV q j i]

/-- First component of the iterated Lie bracket $[\hat{\mathcal{V}}, [\hat{\mathcal{T}},
\hat{\mathcal{V}}]]$ vanishes for any $C^3$ potential `V`. -/
theorem forceGradientVectorField_fst_eq_zero {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    (M : Matrix (Fin d) (Fin d) ℝ) (q p : Fin d → ℝ) :
    (forceGradientVectorField (massLinearMap M) (coordGrad V) (q, p)).1 = 0 := by
  rw [forceGradientVectorField_eq (massLinearMap M) (contDiff_coordGrad (n := 2) hV) (q, p)]

/-- Coordinate formula for the second component of the iterated Lie bracket
$[\hat{\mathcal{V}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]]$ for a $C^3$ potential `V`. -/
theorem forceGradientVectorField_snd_apply_coords_eq {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    (M : Matrix (Fin d) (Fin d) ℝ) (q p : Fin d → ℝ) (i : Fin d) :
    (forceGradientVectorField (massLinearMap M) (coordGrad V) (q, p)).2 i =
      2 * ∑ j : Fin d, ∑ k : Fin d, coordGrad V q k * M j k * coordHess V q i j := by
  rw [massLinearMap_def]
  exact forceGradientVectorField_snd_apply_coords hV M q p i

/-- Matrix-vector form of the second component of `forceGradientVectorField` for $C^3$ `V`. -/
theorem forceGradientVectorField_snd_eq_hessMatrix {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    (M : Matrix (Fin d) (Fin d) ℝ) (q p : Fin d → ℝ) :
    (forceGradientVectorField (massLinearMap M) (coordGrad V) (q, p)).2 =
      (2 : ℝ) • ((hessMatrix V q * M) *ᵥ coordGrad V q) := by
  rw [forceGradientVectorField_eq (massLinearMap M) (contDiff_coordGrad (n := 2) hV) (q, p),
    (hasFDerivAt_coordGrad_of_contDiff2 (hV.of_le (by decide)) q).fderiv]
  ext i; simp [hessMatrix_def, Matrix.mulVec_mulVec]

/-- Coordinate force-gradient momentum update $\mathrm{e}^{b h \hat{\mathcal{V}} + c h^3
[\hat{\mathcal{V}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]]}$. -/
noncomputable def coordForceGradientStep (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (z.1, z.2 - (b * h) • coordGrad V z.1 +
    (2 * c * h ^ 3) • ((hessMatrix V z.1 * M) *ᵥ coordGrad V z.1))
theorem coordForceGradientStep_def (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientStep M V b c h z = (z.1, z.2 - (b * h) • coordGrad V z.1 +
      (2 * c * h ^ 3) • ((hessMatrix V z.1 * M) *ᵥ coordGrad V z.1)) := by rfl
@[simp, grind =] theorem coordForceGradientStep_fst (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (coordForceGradientStep M V b c h z).1 = z.1 := by rfl
@[simp, grind =] theorem coordForceGradientStep_snd (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (coordForceGradientStep M V b c h z).2 = z.2 - (b * h) • coordGrad V z.1 +
      (2 * c * h ^ 3) • ((hessMatrix V z.1 * M) *ᵥ coordGrad V z.1) := by rfl

/-- Bridge from `coordForceGradientStep` to `NumericalAnalysis.forceGradientStep` for $C^2$ `V`. -/
theorem coordForceGradientStep_eq_forceGradientStep (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (b c h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientStep M V b c h z =
      forceGradientStep (massLinearMap M) (coordGrad V) b c h z := by
  rw [coordForceGradientStep_def, forceGradientStep_def,
    (hasFDerivAt_coordGrad_of_contDiff2 hV z.1).fderiv]
  simp [hessMatrix_def, Matrix.mulVec_mulVec]

/-- When $c = 0$, `coordForceGradientStep` reduces to `coordMomentumUpdate V (b * h)`. -/
@[simp, grind =] theorem coordForceGradientStep_c_zero (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientStep M V b 0 h z = coordMomentumUpdate V (b * h) z := by
  ext <;> simp [coordForceGradientStep_def, coordMomentumUpdate_def]

/-- Exact time-reversibility of a single `coordForceGradientStep`. -/
@[simp, grind =] theorem coordForceGradientStep_neg_cancel (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientStep M V b c (-h) (coordForceGradientStep M V b c h z) = z := by
  ext i
  · simp
  · simp only [coordForceGradientStep_snd, coordForceGradientStep_fst, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring

/-- Multi-stage coordinate force-gradient integrator iterating position drift followed by
`coordForceGradientStep`. -/
noncomputable def coordForceGradientIntegrator (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (stages : List ForceGradientStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  stages.foldl (fun w st ↦
    coordForceGradientStep M V st.b st.c h (coordPositionUpdate M (st.a * h) w)) z
theorem coordForceGradientIntegrator_def (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (stages : List ForceGradientStage) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientIntegrator M V stages h z = stages.foldl (fun w st ↦
      coordForceGradientStep M V st.b st.c h (coordPositionUpdate M (st.a * h) w)) z := by rfl
@[simp, grind =] theorem coordForceGradientIntegrator_nil (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientIntegrator M V [] h z = z := by rfl
@[simp, grind =] theorem coordForceGradientIntegrator_cons (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (st : ForceGradientStage) (stages : List ForceGradientStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientIntegrator M V (st :: stages) h z = coordForceGradientIntegrator M V stages h
      (coordForceGradientStep M V st.b st.c h (coordPositionUpdate M (st.a * h) z)) := by rfl

/-- Sequential composition of `coordForceGradientIntegrator` across stage-list concatenation. -/
theorem coordForceGradientIntegrator_append (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (s₁ s₂ : List ForceGradientStage) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientIntegrator M V (s₁ ++ s₂) h z =
      coordForceGradientIntegrator M V s₂ h (coordForceGradientIntegrator M V s₁ h z) := by
  simp [coordForceGradientIntegrator_def, List.foldl_append]

/-- Bridge from `coordForceGradientIntegrator` to `NumericalAnalysis.forceGradientIntegrator` for
any $C^2$ potential `V`. -/
theorem coordForceGradientIntegrator_eq_forceGradientIntegrator (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (stages : List ForceGradientStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientIntegrator M V stages h z =
      forceGradientIntegrator (massLinearMap M) (coordGrad V) stages h z := by
  induction stages generalizing z with
  | nil => simp
  | cons st rest ih =>
    simp only [coordForceGradientIntegrator_cons, forceGradientIntegrator_cons,
      coordForceGradientStep_eq_forceGradientStep M hV, coordPositionUpdate_eq_positionUpdate]
    exact ih _

/-- Effective potential $\mathcal{C}(\mathbf{q}) = \sum_{j,k} \partial_j \mathcal{V}(\mathbf{q})
M_{jk} \partial_k \mathcal{V}(\mathbf{q})$ generating the force-gradient kick. -/
noncomputable def effectivePotential (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (q : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, ∑ k : Fin d, coordGrad V q j * M j k * coordGrad V q k
theorem effectivePotential_def (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ) :
    effectivePotential M V =
      fun q ↦ ∑ j : Fin d, ∑ k : Fin d, coordGrad V q j * M j k * coordGrad V q k := by rfl
@[simp, grind =] theorem effectivePotential_apply (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    effectivePotential M V q =
      ∑ j : Fin d, ∑ k : Fin d, coordGrad V q j * M j k * coordGrad V q k := by rfl

/-- For a $C^3$ potential `V`, `effectivePotential M V` is $C^2$. -/
theorem contDiff_effectivePotential (M : Matrix (Fin d) (Fin d) ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : ContDiff ℝ 3 V) : ContDiff ℝ 2 (effectivePotential M V) := by
  have hgrad : ContDiff ℝ 2 (coordGrad V) := contDiff_coordGrad (n := 2) hV
  have hcomp (r : Fin d) : ContDiff ℝ 2 (fun q : Fin d → ℝ ↦ coordGrad V q r) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r).contDiff.comp hgrad
  rw [effectivePotential_def]
  exact ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ ((hcomp j).mul contDiff_const).mul (hcomp k)

/-- Coordinate gradient of `effectivePotential M V` for a $C^3$ potential `V` and symmetric `M`:
$\partial_{q_i}\mathcal{C}(\mathbf{q}) = 2 \sum_{j,k} \mathcal{V}_{q_k}(\mathbf{q}) M_{jk}
\mathcal{V}_{q_i q_j}(\mathbf{q})$. -/
theorem coordGrad_effectivePotential_eq {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (q : Fin d → ℝ) (i : Fin d) :
    coordGrad (effectivePotential M V) q i =
      2 * ∑ j : Fin d, ∑ k : Fin d, coordGrad V q k * M j k * coordHess V q i j := by
  let halfC : (Fin d → ℝ) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, coordGrad V x j * M j k * coordGrad V x k
  have hhalf_diff : DifferentiableAt ℝ halfC q := by
    have heq : halfC = fun x ↦ (1 / 2 : ℝ) * effectivePotential M V x := by
      funext x; simp [halfC, effectivePotential_apply]
    rw [heq]
    exact (((contDiff_effectivePotential M hV).of_le one_le_two).differentiable
      one_ne_zero q).const_mul (1 / 2 : ℝ)
  have heqC : effectivePotential M V = fun x ↦ (2 : ℝ) * halfC x := by
    funext x; simp [halfC, effectivePotential_apply]
  rw [← coordGrad_effectivePotential hV hM q i, heqC, coordGrad_def, coordGrad_def,
    (hhalf_diff.hasFDerivAt.const_mul (2 : ℝ)).fderiv, smul_apply, smul_eq_mul]

/-- Vector form of `coordGrad (effectivePotential M V) q` as `2 • ((hessMatrix V q * M) *ᵥ
coordGrad V q)` for $C^3$ `V` and symmetric `M`. -/
theorem coordGrad_effectivePotential_eq_hessMatrix {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (q : Fin d → ℝ) :
    coordGrad (effectivePotential M V) q = (2 : ℝ) • ((hessMatrix V q * M) *ᵥ coordGrad V q) := by
  ext i
  rw [coordGrad_effectivePotential_eq hV hM q i]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    hessMatrix_apply, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Modified potential $\tilde{\mathcal{V}}(\mathbf{q}) = \mathcal{V}(\mathbf{q}) -
\frac{c h^2}{b} \mathcal{C}(\mathbf{q})$ when $b \ne 0$. -/
noncomputable def modifiedPotential (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (b c h : ℝ) (q : Fin d → ℝ) : ℝ :=
  V q - (c * h ^ 2 / b) * effectivePotential M V q
theorem modifiedPotential_def (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ) (b c h : ℝ) :
    modifiedPotential M V b c h = fun q ↦ V q - (c * h ^ 2 / b) * effectivePotential M V q := by rfl
@[simp, grind =] theorem modifiedPotential_apply (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b c h : ℝ) (q : Fin d → ℝ) :
    modifiedPotential M V b c h q = V q - (c * h ^ 2 / b) * effectivePotential M V q := by rfl

/-- For any $C^3$ potential `V`, `modifiedPotential M V b c h` is $C^2$. -/
theorem contDiff_modifiedPotential (M : Matrix (Fin d) (Fin d) ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : ContDiff ℝ 3 V) (b c h : ℝ) : ContDiff ℝ 2 (modifiedPotential M V b c h) := by
  rw [modifiedPotential_def]
  exact (hV.of_le (by decide)).sub (contDiff_const.mul (contDiff_effectivePotential M hV))

/-- Representation of `coordForceGradientStep` with $b \ne 0$ as an exact momentum kick
`coordMomentumUpdate` for `modifiedPotential M V b c h`. -/
theorem coordForceGradientStep_eq_coordMomentumUpdate_modifiedPotential
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    {b : ℝ} (hb : b ≠ 0) (c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientStep M V b c h z =
      coordMomentumUpdate (modifiedPotential M V b c h) (b * h) z := by
  have hdiffV : DifferentiableAt ℝ V z.1 :=
    ((hV.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero) z.1
  have hdiffC : DifferentiableAt ℝ (effectivePotential M V) z.1 :=
    (((contDiff_effectivePotential M hV).of_le one_le_two).differentiable one_ne_zero) z.1
  have hd_mod : HasFDerivAt (modifiedPotential M V b c h)
      (fderiv ℝ V z.1 - (c * h ^ 2 / b) • fderiv ℝ (effectivePotential M V) z.1) z.1 :=
    hdiffV.hasFDerivAt.sub (hdiffC.hasFDerivAt.const_mul (c * h ^ 2 / b))
  have hgrad_mod : coordGrad (modifiedPotential M V b c h) z.1 =
      coordGrad V z.1 - (c * h ^ 2 / b) • coordGrad (effectivePotential M V) z.1 := by
    ext i
    rw [coordGrad_def, hd_mod.fderiv]
    simp [coordGrad_def, sub_apply, smul_apply, smul_eq_mul]
  ext i
  · simp
  · rw [coordForceGradientStep_snd, coordMomentumUpdate_snd, hgrad_mod,
      coordGrad_effectivePotential_eq_hessMatrix hV hM z.1]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hcoeff : b * h * (c * h ^ 2 / b) * 2 = 2 * c * h ^ 3 := by field_simp
    calc z.2 i - b * h * coordGrad V z.1 i +
          2 * c * h ^ 3 * ((hessMatrix V z.1 * M) *ᵥ coordGrad V z.1) i
        = z.2 i - b * h * coordGrad V z.1 i +
          (b * h * (c * h ^ 2 / b) * 2) * ((hessMatrix V z.1 * M) *ᵥ coordGrad V z.1) i := by
          rw [hcoeff]
      _ = z.2 i - b * h * (coordGrad V z.1 i -
          c * h ^ 2 / b * (2 * ((hessMatrix V z.1 * M) *ᵥ coordGrad V z.1) i)) := by ring

/-- Every `coordForceGradientStep` is coordinate Fréchet symplectic everywhere for symmetric `M`
and $C^3$ potential `V`. -/
theorem isCoordSymplecticAt_coordForceGradientStep {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsCoordSymplecticAt (coordForceGradientStep M V b c h) z := by
  by_cases hb : b = 0
  · subst hb
    have heq : coordForceGradientStep M V 0 c h =
        coordMomentumUpdate (effectivePotential M V) (-(c * h ^ 3)) := by
      funext w; ext i
      · simp
      · rw [coordForceGradientStep_snd, coordMomentumUpdate_snd,
          coordGrad_effectivePotential_eq_hessMatrix hV hM w.1]
        simp only [zero_mul, zero_smul, sub_zero, neg_smul, sub_neg_eq_add, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact isCoordSymplecticAt_coordMomentumUpdate (contDiff_effectivePotential M hV) _ z
  · rw [show coordForceGradientStep M V b c h =
        coordMomentumUpdate (modifiedPotential M V b c h) (b * h) from
      funext (coordForceGradientStep_eq_coordMomentumUpdate_modifiedPotential hM hV hb c h)]
    exact isCoordSymplecticAt_coordMomentumUpdate (contDiff_modifiedPotential M hV b c h) _ z

/-- Multi-stage `coordForceGradientIntegrator` is coordinate Fréchet symplectic everywhere for
symmetric `M` and $C^3$ potential `V`. -/
theorem isCoordSymplecticAt_coordForceGradientIntegrator {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    (stages : List ForceGradientStage) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsCoordSymplecticAt (coordForceGradientIntegrator M V stages h) z := by
  induction stages generalizing z with
  | nil =>
    rw [show coordForceGradientIntegrator M V [] h = id by funext w; simp]
    exact isCoordSymplecticAt_id z
  | cons st rest ih =>
    rw [show coordForceGradientIntegrator M V (st :: rest) h =
      coordForceGradientIntegrator M V rest h ∘
        (coordForceGradientStep M V st.b st.c h ∘ coordPositionUpdate M (st.a * h)) by
      funext w; simp]
    exact (ih _).comp ((isCoordSymplecticAt_coordForceGradientStep hM hV st.b st.c h _).comp
      (isCoordSymplecticAt_coordPositionUpdate hM (st.a * h) z))

/-- Single-step `coordForceGradientStep` is volume-preserving for any $C^3$ potential `V`. -/
theorem isVolumePreservingMap_coordForceGradientStep (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) (b c h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (coordForceGradientStep M V b c h)) := by
  rw [show coordForceGradientStep M V b c h =
    forceGradientStep (massLinearMap M) (coordGrad V) b c h from
    funext (coordForceGradientStep_eq_forceGradientStep M (hV.of_le (by decide)) b c h)]
  exact isVolumePreservingMap_forceGradientStep (massLinearMap M)
    (contDiff_coordGrad (n := 2) hV) b c h

/-- Multi-stage `coordForceGradientIntegrator` is volume-preserving for any $C^3$ potential `V`. -/
theorem isVolumePreservingMap_coordForceGradientIntegrator (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) (stages : List ForceGradientStage) (h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (coordForceGradientIntegrator M V stages h)) := by
  rw [show coordForceGradientIntegrator M V stages h =
    forceGradientIntegrator (massLinearMap M) (coordGrad V) stages h from
    funext (coordForceGradientIntegrator_eq_forceGradientIntegrator M (hV.of_le (by decide))
      stages h)]
  exact isVolumePreservingMap_forceGradientIntegrator (massLinearMap M)
    (contDiff_coordGrad (n := 2) hV) stages h

/-- Every self-adjoint `coordForceGradientIntegrator` is time-reversible for any $C^2$ potential
`V`. -/
theorem IsSelfAdjointStages.coordForceGradientIntegrator_neg_cancel
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (M : Matrix (Fin d) (Fin d) ℝ) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordForceGradientIntegrator M V stages (-h)
      (coordForceGradientIntegrator M V stages h z) = z := by
  rw [coordForceGradientIntegrator_eq_forceGradientIntegrator M hV,
    coordForceGradientIntegrator_eq_forceGradientIntegrator M hV]
  exact hsym.forceGradientIntegrator_neg_cancel (massLinearMap M) (coordGrad V) h z

/-- First-order local accuracy $\mathcal{O}(h^2)$ of any consistent `coordForceGradientIntegrator`
under a $C^2$ potential `V`. -/
theorem coordForceGradientIntegrator_sub_trajectory_isBigO_sq (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ coordForceGradientIntegrator M V stages h (z 0) - z h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  simp_rw [coordForceGradientIntegrator_eq_forceGradientIntegrator M hV]
  exact forceGradientIntegrator_sub_trajectory_isBigO_sq M hV hcons hz

/-- Second-order local accuracy $\mathcal{O}(h^3)$ of any consistent self-adjoint
`coordForceGradientIntegrator` under a $C^3$ potential `V`. -/
theorem IsSelfAdjointStages.coordForceGradientIntegrator_sub_trajectory_isBigO_cube
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (hcons : IsConsistentStages stages) (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ coordForceGradientIntegrator M V stages h (z 0) - z h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  simp_rw [coordForceGradientIntegrator_eq_forceGradientIntegrator M (hV.of_le (by decide))]
  exact forceGradientIntegrator_sub_trajectory_isBigO_cube M hV hcons hsym hz

end ForceGradientSection

/-! ### 2. Hessian-Free Force-Gradient Integrators and Fifth-Order Equivalence -/

section HessianFreeSection
variable {d : ℕ}

/-- Coordinate Hessian-free force-gradient momentum update evaluating $\nabla \mathcal{V}$ at the
shifted position $\mathbf{q} - \frac{2 c h^2}{b} \mathbf{M} \nabla\mathcal{V}(\mathbf{q})$ when
$b \ne 0$, and fixing $(\mathbf{q}, \mathbf{p})$ when $b = 0$. -/
noncomputable def coordHessianFreeStep (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  if b = 0 then z
  else (z.1, z.2 - (b * h) • coordGrad V (z.1 - ((2 * c * h ^ 2) / b) • (M *ᵥ coordGrad V z.1)))
theorem coordHessianFreeStep_def (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeStep M V b c h z = if b = 0 then z else
      (z.1, z.2 - (b * h) •
        coordGrad V (z.1 - ((2 * c * h ^ 2) / b) • (M *ᵥ coordGrad V z.1))) := by rfl

/-- Exact bridge from `coordHessianFreeStep` to `NumericalAnalysis.hessianFreeStep`. -/
theorem coordHessianFreeStep_eq_hessianFreeStep (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeStep M V b c h z =
      hessianFreeStep (massLinearMap M) (coordGrad V) b c h z := by
  rw [coordHessianFreeStep_def, hessianFreeStep_def, massLinearMap_apply]

@[simp, grind =] theorem coordHessianFreeStep_fst (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (coordHessianFreeStep M V b c h z).1 = z.1 := by
  rw [coordHessianFreeStep_eq_hessianFreeStep]
  exact hessianFreeStep_fst (massLinearMap M) (coordGrad V) b c h z

/-- Formula for `coordHessianFreeStep` when $b \ne 0$. -/
theorem coordHessianFreeStep_of_ne_zero (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    {b : ℝ} (hb : b ≠ 0) (c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeStep M V b c h z =
      (z.1, z.2 - (b * h) •
        coordGrad V (z.1 - ((2 * c * h ^ 2) / b) • (M *ᵥ coordGrad V z.1))) := by
  rw [coordHessianFreeStep_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hb]

@[simp, grind =] theorem coordHessianFreeStep_zero_weight (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeStep M V 0 c h z = z := by
  rw [coordHessianFreeStep_eq_hessianFreeStep]
  exact hessianFreeStep_zero_weight (massLinearMap M) (coordGrad V) c h z

@[simp, grind =] theorem coordHessianFreeStep_zero_step (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b c : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeStep M V b c 0 z = z := by
  rw [coordHessianFreeStep_eq_hessianFreeStep]
  exact hessianFreeStep_zero_step (massLinearMap M) (coordGrad V) b c z

@[simp, grind =] theorem coordHessianFreeStep_c_zero (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeStep M V b 0 h z = coordMomentumUpdate V (b * h) z := by
  rw [coordHessianFreeStep_eq_hessianFreeStep, coordMomentumUpdate_eq_momentumUpdate]
  exact hessianFreeStep_c_zero (massLinearMap M) (coordGrad V) b h z

@[simp, grind =] theorem coordHessianFreeStep_neg_cancel (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (b c h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeStep M V b c (-h) (coordHessianFreeStep M V b c h z) = z := by
  rw [coordHessianFreeStep_eq_hessianFreeStep, coordHessianFreeStep_eq_hessianFreeStep]
  exact hessianFreeStep_neg_cancel (massLinearMap M) (coordGrad V) b c h z

/-- Multi-stage coordinate Hessian-free force-gradient integrator. -/
noncomputable def coordHessianFreeIntegrator (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (stages : List ForceGradientStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  stages.foldl (fun w st ↦
    coordHessianFreeStep M V st.b st.c h (coordPositionUpdate M (st.a * h) w)) z
theorem coordHessianFreeIntegrator_def (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (stages : List ForceGradientStage) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeIntegrator M V stages h z = stages.foldl (fun w st ↦
      coordHessianFreeStep M V st.b st.c h (coordPositionUpdate M (st.a * h) w)) z := by rfl

@[simp, grind =] theorem coordHessianFreeIntegrator_nil (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeIntegrator M V [] h z = z := by rfl
@[simp, grind =] theorem coordHessianFreeIntegrator_cons (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (st : ForceGradientStage) (stages : List ForceGradientStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeIntegrator M V (st :: stages) h z = coordHessianFreeIntegrator M V stages h
      (coordHessianFreeStep M V st.b st.c h (coordPositionUpdate M (st.a * h) z)) := by rfl

/-- Exact bridge from `coordHessianFreeIntegrator` to `NumericalAnalysis.hessianFreeIntegrator`. -/
theorem coordHessianFreeIntegrator_eq_hessianFreeIntegrator (M : Matrix (Fin d) (Fin d) ℝ)
    (V : (Fin d → ℝ) → ℝ) (stages : List ForceGradientStage) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeIntegrator M V stages h z =
      hessianFreeIntegrator (massLinearMap M) (coordGrad V) stages h z := by
  induction stages generalizing z with
  | nil => simp
  | cons st rest ih =>
    simp only [coordHessianFreeIntegrator_cons, hessianFreeIntegrator_cons,
      coordHessianFreeStep_eq_hessianFreeStep, coordPositionUpdate_eq_positionUpdate]
    exact ih _

/-- Sequential composition of `coordHessianFreeIntegrator` across stage-list concatenation. -/
theorem coordHessianFreeIntegrator_append (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ)
    (s₁ s₂ : List ForceGradientStage) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeIntegrator M V (s₁ ++ s₂) h z =
      coordHessianFreeIntegrator M V s₂ h (coordHessianFreeIntegrator M V s₁ h z) := by
  simp [coordHessianFreeIntegrator_def, List.foldl_append]

/-- Single-step fifth-order agreement $\mathcal{O}(h^5)$ between `coordHessianFreeStep` and
`coordForceGradientStep` for $b \ne 0$ and $C^3$ potential `V`. -/
theorem coordHessianFreeStep_sub_coordForceGradientStep_isBigO (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V) {b : ℝ} (hb : b ≠ 0) (c : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (fun h : ℝ ↦ coordHessianFreeStep M V b c h z - coordForceGradientStep M V b c h z)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  simp_rw [coordHessianFreeStep_eq_hessianFreeStep,
    coordForceGradientStep_eq_forceGradientStep M (hV.of_le (by decide))]
  exact hessianFreeStep_sub_forceGradientStep_isBigO (massLinearMap M)
    (contDiff_coordGrad (n := 2) hV) hb c z

private lemma hfStep_stage_propagation (M : Matrix (Fin d) (Fin d) ℝ)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : ContDiff ℝ 2 F) (z₀ : (Fin d → ℝ) × (Fin d → ℝ))
    (st : ForceGradientStage) (hst : st.b ≠ 0 ∨ st.c = 0)
    {u v : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hv : Filter.Tendsto v (𝓝 0) (𝓝 z₀))
    (huv : (fun h : ℝ ↦ u h - v h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5)) :
    Filter.Tendsto (fun h : ℝ ↦
      forceGradientStep (massLinearMap M) F st.b st.c h
        (positionUpdate (massLinearMap M) (st.a * h) (v h))) (𝓝 0) (𝓝 z₀) ∧
      (fun h : ℝ ↦
        hessianFreeStep (massLinearMap M) F st.b st.c h
          (positionUpdate (massLinearMap M) (st.a * h) (u h)) -
          forceGradientStep (massLinearMap M) F st.b st.c h
            (positionUpdate (massLinearMap M) (st.a * h) (v h)))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  let u₁ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun h ↦ positionUpdate (massLinearMap M) (st.a * h) (u h)
  let v₁ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun h ↦ positionUpdate (massLinearMap M) (st.a * h) (v h)
  have hv_fst : Filter.Tendsto (fun h ↦ (v h).1) (𝓝 0) (𝓝 z₀.1) :=
    continuous_fst.continuousAt.tendsto.comp hv
  have hv_snd : Filter.Tendsto (fun h ↦ (v h).2) (𝓝 0) (𝓝 z₀.2) :=
    continuous_snd.continuousAt.tendsto.comp hv
  have hv₁ : Filter.Tendsto v₁ (𝓝 0) (𝓝 z₀) := by
    have hmul : Filter.Tendsto (fun h : ℝ ↦ st.a * h) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun h : ℝ ↦ st.a * h).tendsto (0 : ℝ)
    have hsmul : Filter.Tendsto (fun h : ℝ ↦ (st.a * h) • (massLinearMap M) (v h).2)
        (𝓝 0) (𝓝 0) := by
      simpa using hmul.smul (((massLinearMap M).continuous.tendsto z₀.2).comp hv_snd)
    simpa [v₁, positionUpdate_def] using (hv_fst.add hsmul).prodMk_nhds hv_snd
  have huv₁ : (fun h : ℝ ↦ u₁ h - v₁ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp huv
    refine Asymptotics.isBigO_iff.mpr ⟨(1 + |st.a| * ‖massLinearMap M‖) * max C 0, ?_⟩
    filter_upwards [hC, Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh hball
    have h1 : |h| ≤ 1 := (by simpa [Real.dist_0_eq_abs] using hball : |h| < 1).le
    have hnorm : ‖u h - v h‖ ≤ max C 0 * |h| ^ 5 := by
      calc ‖u h - v h‖ ≤ C * ‖h ^ 5‖ := hh
        _ = C * |h| ^ 5 := by rw [Real.norm_eq_abs, abs_pow]
        _ ≤ max C 0 * |h| ^ 5 := mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    have hdiff : u₁ h - v₁ h = ((u h - v h).1 + (st.a * h) • massLinearMap M (u h - v h).2,
        (u h - v h).2) := by
      ext <;> simp [u₁, v₁, positionUpdate_def, map_sub, smul_sub]; abel
    rw [hdiff, Prod.norm_mk, Real.norm_eq_abs, abs_pow]
    have haM : 0 ≤ |st.a| * ‖massLinearMap M‖ := by positivity
    refine max_le ?_ ((norm_snd_le (u h - v h)).trans (hnorm.trans ?_))
    · calc ‖(u h - v h).1 + (st.a * h) • (massLinearMap M) (u h - v h).2‖
          ≤ ‖(u h - v h).1‖ + ‖(st.a * h) • (massLinearMap M) (u h - v h).2‖ := norm_add_le _ _
        _ ≤ ‖u h - v h‖ + |st.a| * 1 * (‖massLinearMap M‖ * ‖u h - v h‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          gcongr
          · exact norm_fst_le _
          · exact ((massLinearMap M).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _))
        _ = (1 + |st.a| * ‖massLinearMap M‖) * ‖u h - v h‖ := by ring
        _ ≤ (1 + |st.a| * ‖massLinearMap M‖) * (max C 0 * |h| ^ 5) := by gcongr
        _ = (1 + |st.a| * ‖massLinearMap M‖) * max C 0 * |h| ^ 5 := by ring
    · calc max C 0 * |h| ^ 5 = 1 * (max C 0 * |h| ^ 5) := (one_mul _).symm
        _ ≤ (1 + |st.a| * ‖massLinearMap M‖) * (max C 0 * |h| ^ 5) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 + |st.a| * ‖massLinearMap M‖) * max C 0 * |h| ^ 5 := by ring
  have hv₁_fst : Filter.Tendsto (fun h ↦ (v₁ h).1) (𝓝 0) (𝓝 z₀.1) :=
    continuous_fst.continuousAt.tendsto.comp hv₁
  have hv₁_snd : Filter.Tendsto (fun h ↦ (v₁ h).2) (𝓝 0) (𝓝 z₀.2) :=
    continuous_snd.continuousAt.tendsto.comp hv₁
  have hu₁_lim : Filter.Tendsto u₁ (𝓝 0) (𝓝 z₀) := by
    have hpow5 : Filter.Tendsto (fun h : ℝ ↦ h ^ 5) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 5).tendsto (0 : ℝ)
    simpa using (huv₁.trans_tendsto hpow5).add hv₁
  have hu₁_fst : Filter.Tendsto (fun h ↦ (u₁ h).1) (𝓝 0) (𝓝 z₀.1) :=
    continuous_fst.continuousAt.tendsto.comp hu₁_lim
  have hv_fg : Filter.Tendsto (fun h : ℝ ↦
      forceGradientStep (massLinearMap M) F st.b st.c h (v₁ h)) (𝓝 0) (𝓝 z₀) := by
    have hcont1 : Continuous F := hF.continuous
    have hcont2 : Continuous (fun x : Fin d → ℝ ↦ fderiv ℝ F x ((massLinearMap M) (F x))) :=
      ((hF.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply
        ((massLinearMap M).continuous.comp hcont1)
    have ht1 : Filter.Tendsto (fun h : ℝ ↦ (st.b * h) • F (v₁ h).1) (𝓝 0) (𝓝 0) := by
      have hm : Filter.Tendsto (fun h : ℝ ↦ st.b * h) (𝓝 0) (𝓝 0) := by
        simpa using (by fun_prop : Continuous fun h : ℝ ↦ st.b * h).tendsto (0 : ℝ)
      simpa using hm.smul ((hcont1.tendsto z₀.1).comp hv₁_fst)
    have ht2 : Filter.Tendsto (fun h : ℝ ↦
        (2 * st.c * h ^ 3) • fderiv ℝ F (v₁ h).1 ((massLinearMap M) (F (v₁ h).1)))
        (𝓝 0) (𝓝 0) := by
      have hm : Filter.Tendsto (fun h : ℝ ↦ 2 * st.c * h ^ 3) (𝓝 0) (𝓝 0) := by
        simpa using (by fun_prop : Continuous fun h : ℝ ↦ 2 * st.c * h ^ 3).tendsto (0 : ℝ)
      simpa using hm.smul ((hcont2.tendsto z₀.1).comp hv₁_fst)
    simpa [forceGradientStep_def] using hv₁_fst.prodMk_nhds ((hv₁_snd.sub ht1).add ht2)
  refine ⟨hv_fg, ?_⟩
  rcases hst with hb | hc
  · let L : ℝ := ‖fderiv ℝ F z₀.1‖ + 1
    let K : ℝ := ‖fderiv ℝ (fderiv ℝ F) z₀.1‖ + 1
    let B : ℝ := ‖(massLinearMap M) (F z₀.1)‖ + 1
    have hK_pos : 0 ≤ K := by positivity
    have hev_nhds : ∀ᶠ y : Fin d → ℝ in 𝓝 z₀.1,
        ‖fderiv ℝ F y‖ < L ∧ ‖fderiv ℝ (fderiv ℝ F) y‖ < K ∧ ‖(massLinearMap M) (F y)‖ < B :=
      ((((hF.of_le one_le_two).continuous_fderiv one_ne_zero).norm.continuousAt
          (x := z₀.1)).eventually_lt tendsto_const_nhds (lt_add_one _)).and
        (((((hF.fderiv_right (le_refl (1 + 1))).continuous_fderiv one_ne_zero).norm.continuousAt
            (x := z₀.1)).eventually_lt tendsto_const_nhds (lt_add_one _)).and
          ((((massLinearMap M).continuous.comp hF.continuous).norm.continuousAt
            (x := z₀.1)).eventually_lt tendsto_const_nhds (lt_add_one _)))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev_nhds
    have hlipF : ∀ x ∈ Metric.closedBall z₀.1 (r / 2), ∀ y ∈ Metric.closedBall z₀.1 (r / 2),
        ‖F x - F y‖ ≤ L * ‖x - y‖ := fun x hx y hy ↦
      (convex_closedBall z₀.1 (r / 2)).norm_image_sub_le_of_norm_fderiv_le (x := y) (y := x)
        (fun w _ ↦ (hF.of_le one_le_two).differentiable one_ne_zero w)
        (fun w hw ↦ (hr (by rw [Metric.mem_closedBall] at hw; linarith)).1.le) hy hx
    have hlipDF : ∀ x ∈ Metric.closedBall z₀.1 (r / 2), ∀ y ∈ Metric.closedBall z₀.1 (r / 2),
        ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ K * ‖x - y‖ := fun x hx y hy ↦
      (convex_closedBall z₀.1 (r / 2)).norm_image_sub_le_of_norm_fderiv_le (x := y) (y := x)
        (fun w _ ↦ (hF.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero w)
        (fun w hw ↦ (hr (by rw [Metric.mem_closedBall] at hw; linarith)).2.1.le) hy hx
    have hterm1 : (fun h : ℝ ↦ hessianFreeStep (massLinearMap M) F st.b st.c h (u₁ h) -
        hessianFreeStep (massLinearMap M) F st.b st.c h (v₁ h))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
      have hev_u : ∀ᶠ h : ℝ in 𝓝 0, dist (u₁ h).1 z₀.1 < r / 4 :=
        Metric.tendsto_nhds.mp hu₁_fst (r / 4) (by positivity)
      have hev_v : ∀ᶠ h : ℝ in 𝓝 0, dist (v₁ h).1 z₀.1 < r / 4 :=
        Metric.tendsto_nhds.mp hv₁_fst (r / 4) (by positivity)
      have hev_h : ∀ᶠ h : ℝ in 𝓝 0,
          (2 * |st.c| * h ^ 2 / |st.b|) * B < r / 4 ∧ |h| < 1 := by
        have hc1 : Continuous (fun h : ℝ ↦ (2 * |st.c| * h ^ 2 / |st.b|) * B) := by fun_prop
        exact ((hc1.continuousAt (x := (0 : ℝ))).eventually_lt tendsto_const_nhds
          (by simpa using (by positivity : 0 < r / 4))).and
          ((continuous_abs.continuousAt (x := (0 : ℝ))).eventually_lt tendsto_const_nhds
            (by simp))
      have hO_uv : (fun h : ℝ ↦ hessianFreeStep (massLinearMap M) F st.b st.c h (u₁ h) -
          hessianFreeStep (massLinearMap M) F st.b st.c h (v₁ h))
          =O[𝓝 0] (fun h : ℝ ↦ u₁ h - v₁ h) := by
        refine Asymptotics.isBigO_iff.mpr
          ⟨1 + |st.b| * L * (1 + (2 * |st.c| / |st.b|) * ‖massLinearMap M‖ * L), ?_⟩
        filter_upwards [hev_u, hev_v, hev_h] with h hu_in hv_in ⟨hh_sh, hh_one⟩
        let α := (2 * st.c * h ^ 2) / st.b
        have hα_abs : |α| ≤ 2 * |st.c| / |st.b| := by
          have hh_sq : h ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hh_one]
          simp only [α, abs_div, abs_mul, Nat.abs_ofNat, abs_sq]
          exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg st.c]) (abs_nonneg st.b)
        have hq_ball : ∀ w : Fin d → ℝ, dist w z₀.1 < r / 4 →
            w - α • (massLinearMap M) (F w) ∈ Metric.closedBall z₀.1 (r / 2) := fun w hw ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hMF : ‖(massLinearMap M) (F w)‖ ≤ B := (hr (by linarith)).2.2.le
          have hsh : ‖α • (massLinearMap M) (F w)‖ < r / 4 := by
            rw [norm_smul, Real.norm_eq_abs,
              show |α| = 2 * |st.c| * h ^ 2 / |st.b| by simp [α, abs_div, abs_mul]]
            exact (mul_le_mul_of_nonneg_left hMF (by positivity)).trans_lt hh_sh
          calc ‖w - α • (massLinearMap M) (F w) - z₀.1‖
              = ‖(w - z₀.1) - α • (massLinearMap M) (F w)‖ := by congr 1; abel
            _ ≤ ‖w - z₀.1‖ + ‖α • (massLinearMap M) (F w)‖ := norm_sub_le _ _
            _ ≤ r / 2 := by rw [← dist_eq_norm]; linarith
        let q_u := (u₁ h).1 - α • (massLinearMap M) (F (u₁ h).1)
        let q_v := (v₁ h).1 - α • (massLinearMap M) (F (v₁ h).1)
        have hu_half : (u₁ h).1 ∈ Metric.closedBall z₀.1 (r / 2) := by
          rw [Metric.mem_closedBall]; linarith
        have hv_half : (v₁ h).1 ∈ Metric.closedBall z₀.1 (r / 2) := by
          rw [Metric.mem_closedBall]; linarith
        have hq_diff : ‖q_u - q_v‖ ≤
            (1 + (2 * |st.c| / |st.b|) * ‖massLinearMap M‖ * L) * ‖(u₁ h).1 - (v₁ h).1‖ := by
          have heq : q_u - q_v = ((u₁ h).1 - (v₁ h).1) -
              α • (massLinearMap M) (F (u₁ h).1 - F (v₁ h).1) := by
            dsimp [q_u, q_v]; rw [map_sub, smul_sub]; abel
          rw [heq]
          calc ‖((u₁ h).1 - (v₁ h).1) - α • (massLinearMap M) (F (u₁ h).1 - F (v₁ h).1)‖
              ≤ ‖(u₁ h).1 - (v₁ h).1‖ + ‖α • (massLinearMap M) (F (u₁ h).1 - F (v₁ h).1)‖ :=
                norm_sub_le _ _
            _ ≤ ‖(u₁ h).1 - (v₁ h).1‖ +
                (2 * |st.c| / |st.b|) * (‖massLinearMap M‖ * (L * ‖(u₁ h).1 - (v₁ h).1‖)) := by
              rw [norm_smul, Real.norm_eq_abs]
              gcongr
              exact ((massLinearMap M).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hlipF _ hu_half _ hv_half) (norm_nonneg _))
            _ = (1 + (2 * |st.c| / |st.b|) * ‖massLinearMap M‖ * L) *
                ‖(u₁ h).1 - (v₁ h).1‖ := by ring
        rw [hessianFreeStep_of_ne_zero _ _ hb, hessianFreeStep_of_ne_zero _ _ hb]
        have hsub_eq : ((u₁ h).1, (u₁ h).2 - (st.b * h) • F q_u) -
            ((v₁ h).1, (v₁ h).2 - (st.b * h) • F q_v) =
            ((u₁ h).1 - (v₁ h).1, ((u₁ h).2 - (v₁ h).2) - (st.b * h) • (F q_u - F q_v)) := by
          ext <;> simp [smul_sub]; abel
        rw [hsub_eq, Prod.norm_mk]
        have hnonneg : 0 ≤ |st.b| * L * (1 + (2 * |st.c| / |st.b|) * ‖massLinearMap M‖ * L) := by
          positivity
        refine max_le ?_ ?_
        · calc ‖(u₁ h).1 - (v₁ h).1‖ ≤ ‖u₁ h - v₁ h‖ := norm_fst_le (u₁ h - v₁ h)
            _ = 1 * ‖u₁ h - v₁ h‖ := (one_mul _).symm
            _ ≤ (1 + |st.b| * L * (1 + (2 * |st.c| / |st.b|) * ‖massLinearMap M‖ * L)) *
                ‖u₁ h - v₁ h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        · calc ‖((u₁ h).2 - (v₁ h).2) - (st.b * h) • (F q_u - F q_v)‖
              ≤ ‖(u₁ h).2 - (v₁ h).2‖ + ‖(st.b * h) • (F q_u - F q_v)‖ := norm_sub_le _ _
            _ ≤ ‖u₁ h - v₁ h‖ + |st.b| * 1 * (L * ‖q_u - q_v‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul]
              gcongr
              · exact norm_snd_le (u₁ h - v₁ h)
              · exact hlipF _ (hq_ball _ hu_in) _ (hq_ball _ hv_in)
            _ ≤ ‖u₁ h - v₁ h‖ + |st.b| * 1 *
                (L * ((1 + (2 * |st.c| / |st.b|) * ‖massLinearMap M‖ * L) *
                  ‖u₁ h - v₁ h‖)) := by
              gcongr
              exact hq_diff.trans (mul_le_mul_of_nonneg_left (norm_fst_le (u₁ h - v₁ h))
                (by positivity))
            _ = (1 + |st.b| * L * (1 + (2 * |st.c| / |st.b|) * ‖massLinearMap M‖ * L)) *
                ‖u₁ h - v₁ h‖ := by ring
      exact hO_uv.trans huv₁
    have hterm2 : (fun h : ℝ ↦ hessianFreeStep (massLinearMap M) F st.b st.c h (v₁ h) -
        forceGradientStep (massLinearMap M) F st.b st.c h (v₁ h))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
      have hev_v : ∀ᶠ h : ℝ in 𝓝 0, dist (v₁ h).1 z₀.1 < r / 4 :=
        Metric.tendsto_nhds.mp hv₁_fst (r / 4) (by positivity)
      have hev_sh : ∀ᶠ h : ℝ in 𝓝 0, (2 * |st.c| * h ^ 2 / |st.b|) * B ≤ r / 4 := by
        have hc1 : Continuous (fun h : ℝ ↦ (2 * |st.c| * h ^ 2 / |st.b|) * B) := by fun_prop
        exact ((hc1.continuousAt (x := (0 : ℝ))).eventually_lt tendsto_const_nhds
          (by simpa using (by positivity : 0 < r / 4))).mono fun _ hh ↦ hh.le
      refine Asymptotics.isBigO_iff.mpr ⟨2 * K * st.c ^ 2 * B ^ 2 / |st.b|, ?_⟩
      filter_upwards [hev_v, hev_sh] with h hv_in hh_sh
      have hsub_ball : Metric.closedBall (v₁ h).1 (r / 4) ⊆ Metric.closedBall z₀.1 (r / 2) :=
        fun x hx ↦ by
          rw [Metric.mem_closedBall] at hx ⊢
          calc dist x z₀.1 ≤ dist x (v₁ h).1 + dist (v₁ h).1 z₀.1 := dist_triangle _ _ _
            _ ≤ r / 2 := by linarith
      have hv_half : (v₁ h).1 ∈ Metric.closedBall z₀.1 (r / 2) :=
        hsub_ball (by rw [Metric.mem_closedBall, dist_self]; positivity)
      have hMF_le : ‖(massLinearMap M) (F (v₁ h).1)‖ ≤ B := (hr (by linarith)).2.2.le
      have hstep : (2 * |st.c| * h ^ 2 / |st.b|) * ‖(massLinearMap M) (F (v₁ h).1)‖ ≤ r / 4 :=
        (mul_le_mul_of_nonneg_left hMF_le (by positivity)).trans hh_sh
      have hle := norm_hessianFreeStep_sub_forceGradientStep_le (massLinearMap M) (r := r / 4)
        hb hK_pos (v₁ h)
        (fun x _ ↦ (hF.of_le one_le_two).differentiable one_ne_zero x)
        (fun x hx ↦ hlipDF x (hsub_ball hx) (v₁ h).1 hv_half) hstep
      rw [Real.norm_eq_abs, abs_pow]; exact hle.trans (by gcongr)
    convert hterm1.add hterm2 using 1
    funext h; abel
  · simp_rw [hc, hessianFreeStep_c_zero, forceGradientStep_c_zero]
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp huv₁
    refine Asymptotics.isBigO_iff.mpr ⟨(1 + |st.b| * (‖fderiv ℝ F z₀.1‖ + 1)) * max C 0, ?_⟩
    let L := ‖fderiv ℝ F z₀.1‖ + 1
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      ((((hF.of_le one_le_two).continuous_fderiv one_ne_zero).norm.continuousAt
        (x := z₀.1)).eventually_lt tendsto_const_nhds (lt_add_one _))
    filter_upwards [hC, Metric.tendsto_nhds.mp hu₁_fst (r / 2) (half_pos hr_pos),
      Metric.tendsto_nhds.mp hv₁_fst (r / 2) (half_pos hr_pos),
      Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh hu_in hv_in hball
    have h1 : |h| ≤ 1 := (by simpa [Real.dist_0_eq_abs] using hball : |h| < 1).le
    have hnorm : ‖u₁ h - v₁ h‖ ≤ max C 0 * |h| ^ 5 := by
      calc ‖u₁ h - v₁ h‖ ≤ C * ‖h ^ 5‖ := hh
        _ = C * |h| ^ 5 := by rw [Real.norm_eq_abs, abs_pow]
        _ ≤ max C 0 * |h| ^ 5 := mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    have hlip : ‖F (u₁ h).1 - F (v₁ h).1‖ ≤ L * ‖(u₁ h).1 - (v₁ h).1‖ :=
      (convex_closedBall z₀.1 (r / 2)).norm_image_sub_le_of_norm_fderiv_le
        (x := (v₁ h).1) (y := (u₁ h).1)
        (fun w _ ↦ (hF.of_le one_le_two).differentiable one_ne_zero w)
        (fun w hw ↦ (hr (by rw [Metric.mem_closedBall] at hw; linarith)).le)
        hv_in.le hu_in.le
    rw [momentumUpdate_def, momentumUpdate_def]
    have hsub_eq : ((u₁ h).1, (u₁ h).2 - (st.b * h) • F (u₁ h).1) -
        ((v₁ h).1, (v₁ h).2 - (st.b * h) • F (v₁ h).1) =
        ((u₁ h).1 - (v₁ h).1,
          ((u₁ h).2 - (v₁ h).2) - (st.b * h) • (F (u₁ h).1 - F (v₁ h).1)) := by
      ext <;> simp [smul_sub]; abel
    rw [hsub_eq, Prod.norm_mk, Real.norm_eq_abs, abs_pow]
    have hL_nonneg : 0 ≤ L := by positivity
    refine max_le ?_ ?_
    · calc ‖(u₁ h).1 - (v₁ h).1‖ ≤ ‖u₁ h - v₁ h‖ := norm_fst_le (u₁ h - v₁ h)
        _ ≤ max C 0 * |h| ^ 5 := hnorm
        _ = 1 * (max C 0 * |h| ^ 5) := (one_mul _).symm
        _ ≤ (1 + |st.b| * L) * (max C 0 * |h| ^ 5) :=
          mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (abs_nonneg st.b) hL_nonneg])
            (by positivity)
        _ = (1 + |st.b| * L) * max C 0 * |h| ^ 5 := by ring
    · calc ‖((u₁ h).2 - (v₁ h).2) - (st.b * h) • (F (u₁ h).1 - F (v₁ h).1)‖
          ≤ ‖(u₁ h).2 - (v₁ h).2‖ + ‖(st.b * h) • (F (u₁ h).1 - F (v₁ h).1)‖ := norm_sub_le _ _
        _ ≤ ‖u₁ h - v₁ h‖ + |st.b| * 1 * (L * ‖u₁ h - v₁ h‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          gcongr
          · exact norm_snd_le (u₁ h - v₁ h)
          · exact hlip.trans (mul_le_mul_of_nonneg_left (norm_fst_le (u₁ h - v₁ h)) hL_nonneg)
        _ = (1 + |st.b| * L) * ‖u₁ h - v₁ h‖ := by ring
        _ ≤ (1 + |st.b| * L) * (max C 0 * |h| ^ 5) := by gcongr
        _ = (1 + |st.b| * L) * max C 0 * |h| ^ 5 := by ring

/-- Multi-stage fifth-order agreement $\mathcal{O}(h^5)$ between `coordHessianFreeIntegrator` and
`coordForceGradientIntegrator` for any $C^3$ potential `V` when every stage satisfies
$b_\ell \ne 0$ or $c_\ell = 0$. -/
theorem coordHessianFreeIntegrator_sub_coordForceGradientIntegrator_isBigO
    (M : Matrix (Fin d) (Fin d) ℝ) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    {stages : List ForceGradientStage} (hstages : ∀ st ∈ stages, st.b ≠ 0 ∨ st.c = 0)
    (z₀ : (Fin d → ℝ) × (Fin d → ℝ)) :
    (fun h : ℝ ↦
      coordHessianFreeIntegrator M V stages h z₀ - coordForceGradientIntegrator M V stages h z₀)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  simp_rw [coordHessianFreeIntegrator_eq_hessianFreeIntegrator,
    coordForceGradientIntegrator_eq_forceGradientIntegrator M (hV.of_le (by decide)),
    hessianFreeIntegrator_def, forceGradientIntegrator_def]
  have hF : ContDiff ℝ 2 (coordGrad V) := contDiff_coordGrad (n := 2) hV
  have hgen : ∀ (s : List ForceGradientStage), (∀ st ∈ s, st.b ≠ 0 ∨ st.c = 0) →
      ∀ (u v : ℝ → (Fin d → ℝ) × (Fin d → ℝ)),
      Filter.Tendsto v (𝓝 0) (𝓝 z₀) →
      (fun h : ℝ ↦ u h - v h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) →
      Filter.Tendsto (fun h : ℝ ↦ s.foldl (fun w st ↦
        forceGradientStep (massLinearMap M) (coordGrad V) st.b st.c h
          (positionUpdate (massLinearMap M) (st.a * h) w)) (v h)) (𝓝 0) (𝓝 z₀) ∧
      (fun h : ℝ ↦ s.foldl (fun w st ↦
          hessianFreeStep (massLinearMap M) (coordGrad V) st.b st.c h
            (positionUpdate (massLinearMap M) (st.a * h) w)) (u h) -
        s.foldl (fun w st ↦
          forceGradientStep (massLinearMap M) (coordGrad V) st.b st.c h
            (positionUpdate (massLinearMap M) (st.a * h) w)) (v h))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := fun s ↦ by
    induction s with
    | nil => intro _ _ _ hv huv; exact ⟨hv, huv⟩
    | cons st rest ih =>
      intro hs u v hv huv
      obtain ⟨hv', huv'⟩ := hfStep_stage_propagation M hF z₀ st (hs st List.mem_cons_self) hv huv
      exact ih (fun x hx ↦ hs x (List.mem_cons_of_mem st hx)) _ _ hv' huv'
  refine (hgen stages hstages (fun _ ↦ z₀) (fun _ ↦ z₀) tendsto_const_nhds ?_).2
  rw [show (fun _ : ℝ ↦ z₀ - z₀) = fun _ ↦ 0 by funext; simp]
  exact Asymptotics.isBigO_zero _ _

/-- Every self-adjoint `coordHessianFreeIntegrator` is time-reversible. -/
theorem IsSelfAdjointStages.coordHessianFreeIntegrator_neg_cancel
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (M : Matrix (Fin d) (Fin d) ℝ) (V : (Fin d → ℝ) → ℝ) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeIntegrator M V stages (-h)
      (coordHessianFreeIntegrator M V stages h z) = z := by
  rw [coordHessianFreeIntegrator_eq_hessianFreeIntegrator,
    coordHessianFreeIntegrator_eq_hessianFreeIntegrator]
  exact hsym.hessianFreeIntegrator_neg_cancel (massLinearMap M) (coordGrad V) h z

/-- Single-step `coordHessianFreeStep` is volume-preserving for any $C^2$ potential `V`. -/
theorem isVolumePreservingMap_coordHessianFreeStep (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (b c h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (coordHessianFreeStep M V b c h)) := by
  rw [show coordHessianFreeStep M V b c h =
    hessianFreeStep (massLinearMap M) (coordGrad V) b c h from
    funext (coordHessianFreeStep_eq_hessianFreeStep M V b c h)]
  exact isVolumePreservingMap_hessianFreeStep (massLinearMap M)
    ((contDiff_coordGrad (n := 1) hV).differentiable one_ne_zero) b c h

/-- Multi-stage `coordHessianFreeIntegrator` is volume-preserving for any $C^2$ potential `V`. -/
theorem isVolumePreservingMap_coordHessianFreeIntegrator (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (stages : List ForceGradientStage) (h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (coordHessianFreeIntegrator M V stages h)) := by
  rw [show coordHessianFreeIntegrator M V stages h =
    hessianFreeIntegrator (massLinearMap M) (coordGrad V) stages h from
    funext (coordHessianFreeIntegrator_eq_hessianFreeIntegrator M V stages h)]
  exact isVolumePreservingMap_hessianFreeIntegrator (massLinearMap M)
    ((contDiff_coordGrad (n := 1) hV).differentiable one_ne_zero) stages h

/-- Second-order local accuracy $\mathcal{O}(h^3)$ of any consistent self-adjoint
`coordHessianFreeIntegrator` under a $C^3$ potential `V` when every stage has $b_\ell \ne 0$ or
$c_\ell = 0$. -/
theorem IsSelfAdjointStages.coordHessianFreeIntegrator_sub_trajectory_isBigO_cube
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (hcons : IsConsistentStages stages) (hstages : ∀ st ∈ stages, st.b ≠ 0 ∨ st.c = 0)
    (M : Matrix (Fin d) (Fin d) ℝ) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ coordHessianFreeIntegrator M V stages h (z 0) - z h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  have h5 := coordHessianFreeIntegrator_sub_coordForceGradientIntegrator_isBigO M hV hstages (z 0)
  have h5_to_3 : (fun h : ℝ ↦
      coordHessianFreeIntegrator M V stages h (z 0) -
        coordForceGradientIntegrator M V stages h (z 0))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
    refine h5.trans (Asymptotics.isBigO_iff.mpr ⟨1, Metric.eventually_nhds_iff.mpr
      ⟨1, one_pos, fun h hh ↦ ?_⟩⟩)
    have hle : |h| ≤ 1 := (by simpa [Real.dist_0_eq_abs] using hh : |h| < 1).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul,
      show (5 : ℕ) = 3 + 2 from rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg h) hle)
  have hfg := IsSelfAdjointStages.coordForceGradientIntegrator_sub_trajectory_isBigO_cube
    hsym hcons M hV hz
  convert h5_to_3.add hfg using 1
  funext h; abel

end HessianFreeSection

/-! ### 3. Symplecticity Characterization and Quadratic Exactness -/

section SymplecticityAndQuadratic
variable {d : ℕ}

/-- When $c = 0$, `coordHessianFreeStep` is coordinate Fréchet symplectic everywhere for any $C^2$
potential `V`. -/
theorem isCoordSymplecticAt_coordHessianFreeStep_c_zero (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (b h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsCoordSymplecticAt (coordHessianFreeStep M V b 0 h) z := by
  rw [show coordHessianFreeStep M V b 0 h = coordMomentumUpdate V (b * h) from
    funext (coordHessianFreeStep_c_zero M V b h)]
  exact isCoordSymplecticAt_coordMomentumUpdate hV (b * h) z

/-- Exact algebraic characterization of coordinate Fréchet symplecticity for `coordHessianFreeStep`
when $b, c, h \ne 0$, `M` is symmetric, and `V` is $C^2$: with shifted position
$\tilde{\mathbf{q}} = \mathbf{q}_0 - \frac{2 c h^2}{b} \mathbf{M} \nabla\mathcal{V}(\mathbf{q}_0)$,
the step is coordinate symplectic at $(\mathbf{q}_0, \mathbf{p}_0)$ if and only if
$H(\tilde{\mathbf{q}}) \mathbf{M} H(\mathbf{q}_0) = H(\mathbf{q}_0) \mathbf{M}
H(\tilde{\mathbf{q}})$. -/
theorem isCoordSymplecticAt_coordHessianFreeStep_iff {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) {b c h : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) (q₀ p₀ : Fin d → ℝ) :
    IsCoordSymplecticAt (coordHessianFreeStep M V b c h) (q₀, p₀) ↔
      hessMatrix V (q₀ - ((2 * c * h ^ 2) / b) • (M *ᵥ coordGrad V q₀)) * M * hessMatrix V q₀ =
        hessMatrix V q₀ * M *
          hessMatrix V (q₀ - ((2 * c * h ^ 2) / b) • (M *ᵥ coordGrad V q₀)) := by
  let α : ℝ := (2 * c * h ^ 2) / b
  have hα : α ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) (pow_ne_zero 2 hh)) hb
  have hbh : -(b * h) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hb hh)
  let q_tilde : (Fin d → ℝ) → (Fin d → ℝ) := fun q ↦ q - α • (M *ᵥ coordGrad V q)
  let H₀ := hessMatrix V q₀
  let H_t := hessMatrix V (q_tilde q₀)
  have hqt_deriv : HasFDerivAt q_tilde (massLinearMap (1 - α • (M * H₀))) q₀ := by
    have hMgrad := (massLinearMap M).hasFDerivAt.comp q₀ (hasFDerivAt_coordGrad_of_contDiff2 hV q₀)
    have hqt_eq : q_tilde = id - α • (⇑(massLinearMap M) ∘ coordGrad V) := by
      funext q; simp [q_tilde]
    rw [hqt_eq]
    refine ((hasFDerivAt_id q₀).sub (hMgrad.const_smul α)).congr_fderiv ?_
    ext v i
    simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, H₀,
      hessMatrix_def]
  have hF_deriv : HasFDerivAt (fun q ↦ -((b * h) • coordGrad V (q_tilde q)))
      (massLinearMap (-(b * h) • (H_t - α • (H_t * M * H₀)))) q₀ := by
    have hcomp := (hasFDerivAt_coordGrad_of_contDiff2 hV (q_tilde q₀)).comp q₀ hqt_deriv
    refine ((hcomp.const_smul (b * h)).neg).congr_fderiv ?_
    ext v i
    have hmat : H_t * (1 - α • (M * H₀)) = H_t - α • (H_t * M * H₀) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]
    have hmv := congrArg (fun A ↦ (A *ᵥ v) i) hmat
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, massLinearMap_apply, H_t,
      hessMatrix_def, ← Matrix.mulVec_mulVec, Pi.neg_apply, Pi.smul_apply] at hmv ⊢
    rw [hmv, neg_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, Pi.neg_apply, Pi.smul_apply]
  rw [show coordHessianFreeStep M V b c h =
      fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ (w.1, w.2 + -((b * h) • coordGrad V (q_tilde w.1))) by
    funext w; rw [coordHessianFreeStep_of_ne_zero M V hb]; simp [q_tilde, α, sub_eq_add_neg]]
  rw [isCoordSymplecticAt_momentumShear_iff (z := (q₀, p₀)) hF_deriv]
  have hH₀_sym : H₀.transpose = H₀ := hessMatrix_isSymm hV q₀
  have hHt_sym : H_t.transpose = H_t := hessMatrix_isSymm hV (q_tilde q₀)
  have hKt : (-(b * h) • (H_t - α • (H_t * M * H₀))).transpose =
      -(b * h) • (H_t - α • (H₀ * M * H_t)) := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, hH₀_sym, hHt_sym, hM.eq, Matrix.mul_assoc]
  rw [Matrix.IsSymm, hKt, smul_right_inj hbh]
  exact ⟨fun heq ↦ (smul_right_inj hα).mp (by
      have := congrArg (fun X ↦ H_t - X) heq; simpa using this.symm),
    fun heq ↦ by rw [heq]⟩

/-- For a scalar mass matrix $\mu I$ ($\mu \in \mathbb{R}$) and $b \ne 0$, `coordHessianFreeStep`
is coordinate symplectic at $(q_0, p_0)$ whenever $H(\tilde{\mathbf{q}})$ and $H(\mathbf{q}_0)$
commute. -/
theorem isCoordSymplecticAt_coordHessianFreeStep_of_scalar_mass (μ : ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) {b : ℝ} (hb : b ≠ 0) (c h : ℝ)
    (q₀ p₀ : Fin d → ℝ)
    (hcomm : hessMatrix V (q₀ - ((2 * c * h ^ 2) / b) • ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        coordGrad V q₀)) * hessMatrix V q₀ =
      hessMatrix V q₀ * hessMatrix V (q₀ - ((2 * c * h ^ 2) / b) •
        ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ coordGrad V q₀))) :
    IsCoordSymplecticAt (coordHessianFreeStep (μ • 1) V b c h) (q₀, p₀) := by
  by_cases hc : c = 0
  · subst hc; exact isCoordSymplecticAt_coordHessianFreeStep_c_zero _ hV b h (q₀, p₀)
  · by_cases hh : h = 0
    · subst hh
      rw [show coordHessianFreeStep (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) V b c 0 = id from
        funext (coordHessianFreeStep_zero_step _ V b c)]
      exact isCoordSymplecticAt_id _
    · have hM : (μ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
      rw [isCoordSymplecticAt_coordHessianFreeStep_iff hM hV hb hc hh,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hcomm]

/-- Non-symplecticity of `coordHessianFreeStep` for identity mass matrix on `Fin 2` and smooth
cubic potential `fin2CubicPotential` ($V(q) = \frac{1}{2} q_0^2 q_1$) whenever $b, c, h \ne 0$. -/
theorem not_isCoordSymplecticAt_coordHessianFreeStep_fin2Cubic {b c h : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) :
    ¬ IsCoordSymplecticAt (coordHessianFreeStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        fin2CubicPotential b c h) (![1, 0], ![0, 0]) := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hcont : ContDiff ℝ 2 fin2CubicPotential := by
    rw [show fin2CubicPotential = fun q : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (p0 q) ^ 2 * p1 q from
      funext fin2CubicPotential_def]
    exact (contDiff_const.mul (p0.contDiff.pow 2)).mul p1.contDiff
  have hgrad : ∀ q : Fin 2 → ℝ,
      coordGrad fin2CubicPotential q = ![q 0 * q 1, (1 / 2 : ℝ) * (q 0) ^ 2] := fun q ↦ by
    have hd : HasFDerivAt fin2CubicPotential
        ((q 0 * q 1) • p0 + ((1 / 2 : ℝ) * (q 0) ^ 2) • p1) q := by
      rw [show fin2CubicPotential = fun x : Fin 2 → ℝ ↦ ((1 / 2 : ℝ) * (p0 x) ^ 2) * p1 x from
        funext fin2CubicPotential_def]
      refine (((p0.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).mul p1.hasFDerivAt).congr_fderiv ?_
      ext v; simp [p0, p1, pow_one]; ring
    ext i; fin_cases i <;> simp [coordGrad_def, hd.fderiv, p0, p1]
  have hhess : ∀ q : Fin 2 → ℝ,
      hessMatrix fin2CubicPotential q = Matrix.of ![![q 1, q 0], ![q 0, 0]] := fun q ↦ by
    ext i j; fin_cases i
    · have h0 : (fun x : Fin 2 → ℝ ↦ coordGrad fin2CubicPotential x 0) = ⇑p0 * ⇑p1 := by
        funext x; simp [hgrad, p0, p1]
      have hd0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ coordGrad fin2CubicPotential x 0)
          (q 1 • p0 + q 0 • p1) q := by
        rw [h0]; refine (p0.hasFDerivAt.mul p1.hasFDerivAt).congr_fderiv ?_
        ext v; simp [p0, p1]; ring
      fin_cases j <;> simp [hessMatrix_apply, coordHess_def, hd0.fderiv, p0, p1]
    · have h1 : (fun x : Fin 2 → ℝ ↦ coordGrad fin2CubicPotential x 1) =
          fun x ↦ (1 / 2 : ℝ) * p0 x ^ 2 := by funext x; simp [hgrad, p0]
      have hd1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ coordGrad fin2CubicPotential x 1)
          (q 0 • p0) q := by
        rw [h1]; refine ((p0.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
        ext v; simp [p0, pow_one]; ring
      fin_cases j <;> simp [hessMatrix_apply, coordHess_def, hd1.fderiv, p0]
  rw [isCoordSymplecticAt_coordHessianFreeStep_iff Matrix.isSymm_one hcont hb hc hh]
  intro heq
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) heq
  have hqt : (![1, 0] : Fin 2 → ℝ) - ((2 * c * h ^ 2) / b) •
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ coordGrad fin2CubicPotential ![1, 0]) =
      ![1, -((c * h ^ 2) / b)] := by
    rw [Matrix.one_mulVec, hgrad]
    ext i; fin_cases i <;> simp; field_simp
  rw [hqt, Matrix.mul_one, Matrix.mul_one, hhess, hhess] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  exact div_ne_zero (mul_ne_zero hc (pow_ne_zero 2 hh)) hb (by linarith)

/-- Non-diagonal symmetric positive definite $2 \times 2$ mass matrix
$\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def errataMassMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 2]]
theorem errataMassMatrix_def : errataMassMatrix = Matrix.of ![![2, 1], ![1, 2]] := by rfl

/-- `errataMassMatrix` is positive definite on `Fin 2 → ℝ`. -/
theorem errataMassMatrix_posDef : errataMassMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [errataMassMatrix_def], fun x hx ↦ ?_⟩
  have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    errataMassMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hnz with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- Smooth separable potential $\mathcal{V}(q) = \frac{1}{6} q_0^3 + \frac{1}{2} q_1^2$ on
`Fin 2 → ℝ` whose Hessian is diagonal everywhere and hence commutes with itself across all point
pairs. -/
noncomputable def errataSeparablePotential (q : Fin 2 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * (q 0) ^ 3 + (1 / 2 : ℝ) * (q 1) ^ 2
theorem errataSeparablePotential_def (q : Fin 2 → ℝ) :
    errataSeparablePotential q = (1 / 6 : ℝ) * (q 0) ^ 3 + (1 / 2 : ℝ) * (q 1) ^ 2 := by rfl

/-- `errataSeparablePotential` is smooth ($C^\infty$) on `Fin 2 → ℝ`. -/
theorem contDiff_errataSeparablePotential {n : ℕ∞} : ContDiff ℝ n errataSeparablePotential := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  rw [show errataSeparablePotential = fun q : Fin 2 → ℝ ↦
    (1 / 6 : ℝ) * (p0 q) ^ 3 + (1 / 2 : ℝ) * (p1 q) ^ 2 from funext errataSeparablePotential_def]
  exact (contDiff_const.mul (p0.contDiff.pow 3)).add (contDiff_const.mul (p1.contDiff.pow 2))

private lemma coordGrad_errataSeparablePotential (q : Fin 2 → ℝ) :
    coordGrad errataSeparablePotential q = ![(1 / 2 : ℝ) * (q 0) ^ 2, q 1] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hd : HasFDerivAt errataSeparablePotential
      (((1 / 2 : ℝ) * (q 0) ^ 2) • p0 + (q 1) • p1) q := by
    rw [show errataSeparablePotential = fun x : Fin 2 → ℝ ↦
      (1 / 6 : ℝ) * (p0 x) ^ 3 + (1 / 2 : ℝ) * (p1 x) ^ 2 from
      funext errataSeparablePotential_def]
    refine (((p0.hasFDerivAt.pow 3).const_mul (1 / 6 : ℝ)).add
      ((p1.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
    ext v; simp [p0, p1, pow_one]; ring
  ext i; fin_cases i <;> simp [coordGrad_def, hd.fderiv, p0, p1]

private lemma hessMatrix_errataSeparablePotential (q : Fin 2 → ℝ) :
    hessMatrix errataSeparablePotential q = Matrix.of ![![q 0, 0], ![0, 1]] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  ext i j; fin_cases i
  · have h0 : (fun x : Fin 2 → ℝ ↦ coordGrad errataSeparablePotential x 0) =
        fun x ↦ (1 / 2 : ℝ) * p0 x ^ 2 := by
      funext x; simp [coordGrad_errataSeparablePotential, p0]
    have hd0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ coordGrad errataSeparablePotential x 0)
        (q 0 • p0) q := by
      rw [h0]; refine ((p0.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp [p0, pow_one]; ring
    fin_cases j <;> simp [hessMatrix_apply, coordHess_def, hd0.fderiv, p0]
  · have h1 : (fun x : Fin 2 → ℝ ↦ coordGrad errataSeparablePotential x 1) = ⇑p1 := by
      funext x; simp [coordGrad_errataSeparablePotential, p1]
    fin_cases j <;> simp [hessMatrix_apply, coordHess_def, h1, p1.hasFDerivAt.fderiv, p1]

/-- The Hessian matrix of `errataSeparablePotential` commutes with itself at every pair of points
`x, y : Fin 2 → ℝ`. -/
theorem hessMatrix_errataSeparablePotential_comm (x y : Fin 2 → ℝ) :
    hessMatrix errataSeparablePotential x * hessMatrix errataSeparablePotential y =
      hessMatrix errataSeparablePotential y * hessMatrix errataSeparablePotential x := by
  rw [hessMatrix_errataSeparablePotential, hessMatrix_errataSeparablePotential]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Counterexample showing that for a non-scalar positive definite mass matrix, everywhere
self-commutativity of the potential Hessian does not suffice for coordinate symplecticity of
`coordHessianFreeStep`: `errataMassMatrix` is positive definite and `errataSeparablePotential` is
smooth with everywhere commuting Hessian, yet `coordHessianFreeStep errataMassMatrix
errataSeparablePotential 1 1 1` fails to be coordinate symplectic at `(![1, 1], ![0, 0])`. -/
theorem not_isCoordSymplecticAt_hessianFreeStep_of_commutingHessian_posDef :
    errataMassMatrix.PosDef ∧
      ContDiff ℝ (⊤ : ℕ∞) errataSeparablePotential ∧
      (∀ x y : Fin 2 → ℝ,
        hessMatrix errataSeparablePotential x * hessMatrix errataSeparablePotential y =
          hessMatrix errataSeparablePotential y * hessMatrix errataSeparablePotential x) ∧
      ¬ IsCoordSymplecticAt
        (coordHessianFreeStep errataMassMatrix errataSeparablePotential 1 1 1)
        (![1, 1], ![0, 0]) := by
  refine ⟨errataMassMatrix_posDef, contDiff_errataSeparablePotential,
    hessMatrix_errataSeparablePotential_comm, ?_⟩
  rw [isCoordSymplecticAt_coordHessianFreeStep_iff (isSymm_of_posDef errataMassMatrix_posDef)
    contDiff_errataSeparablePotential one_ne_zero one_ne_zero one_ne_zero]
  intro heq
  have hqt : (![1, 1] : Fin 2 → ℝ) - ((2 * (1 : ℝ) * (1 : ℝ) ^ 2) / (1 : ℝ)) •
      (errataMassMatrix *ᵥ coordGrad errataSeparablePotential ![1, 1]) = ![-3, -4] := by
    rw [coordGrad_errataSeparablePotential]
    ext i; fin_cases i <;> simp [errataMassMatrix_def] <;> norm_num
  rw [hqt, hessMatrix_errataSeparablePotential, hessMatrix_errataSeparablePotential] at heq
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) heq
  simp [errataMassMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Quadratic potential $\mathcal{V}(\mathbf{q}) = \frac{1}{2} \mathbf{q}^\top \mathbf{N}
\mathbf{q}$ on `Fin d → ℝ`. -/
noncomputable def quadraticPotential (N : Matrix (Fin d) (Fin d) ℝ) (q : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct q (N *ᵥ q)
theorem quadraticPotential_def (N : Matrix (Fin d) (Fin d) ℝ) :
    quadraticPotential N = fun q ↦ (1 / 2 : ℝ) * dotProduct q (N *ᵥ q) := by rfl
@[simp, grind =] theorem quadraticPotential_apply (N : Matrix (Fin d) (Fin d) ℝ)
    (q : Fin d → ℝ) : quadraticPotential N q = (1 / 2 : ℝ) * dotProduct q (N *ᵥ q) := by rfl

/-- `quadraticPotential N` is $C^n$ on `Fin d → ℝ` for all $n \in \mathbb{N}_\infty$. -/
theorem contDiff_quadraticPotential (N : Matrix (Fin d) (Fin d) ℝ) {n : ℕ∞} :
    ContDiff ℝ n (quadraticPotential N) := by
  rw [show quadraticPotential N = kineticEnergy N by funext q; simp]
  exact contDiff_kineticEnergy N

/-- Coordinate gradient of `quadraticPotential N` equals `N *ᵥ q` when `N` is symmetric. -/
theorem coordGrad_quadraticPotential_of_isSymm {N : Matrix (Fin d) (Fin d) ℝ} (hN : N.IsSymm) :
    coordGrad (quadraticPotential N) = massLinearMap N := by
  funext q
  rw [massLinearMap_apply, show quadraticPotential N = kineticEnergy N by funext x; simp]
  exact coordGrad_kineticEnergy_of_isSymm hN q

/-- Exact coincidence of `coordHessianFreeStep` and `coordForceGradientStep` for all $h \in
\mathbb{R}$ on a symmetric quadratic potential whenever $b \ne 0$ or $c = 0$. -/
theorem coordHessianFreeStep_eq_coordForceGradientStep_of_quadratic
    (M : Matrix (Fin d) (Fin d) ℝ) {N : Matrix (Fin d) (Fin d) ℝ} (hN : N.IsSymm) {b c : ℝ}
    (hbc : b ≠ 0 ∨ c = 0) (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeStep M (quadraticPotential N) b c h z =
      coordForceGradientStep M (quadraticPotential N) b c h z := by
  rw [coordHessianFreeStep_eq_hessianFreeStep,
    coordForceGradientStep_eq_forceGradientStep M (contDiff_quadraticPotential N),
    coordGrad_quadraticPotential_of_isSymm hN]
  exact hessianFreeStep_eq_forceGradientStep_of_linear (massLinearMap M) (massLinearMap N) hbc h z

/-- Exact coincidence of multi-stage `coordHessianFreeIntegrator` and
`coordForceGradientIntegrator` for all $h \in \mathbb{R}$ on a symmetric quadratic potential
whenever every stage satisfies $b_\ell \ne 0$ or $c_\ell = 0$. -/
theorem coordHessianFreeIntegrator_eq_coordForceGradientIntegrator_of_quadratic
    (M : Matrix (Fin d) (Fin d) ℝ) {N : Matrix (Fin d) (Fin d) ℝ} (hN : N.IsSymm)
    {stages : List ForceGradientStage} (hstages : ∀ st ∈ stages, st.b ≠ 0 ∨ st.c = 0)
    (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    coordHessianFreeIntegrator M (quadraticPotential N) stages h z =
      coordForceGradientIntegrator M (quadraticPotential N) stages h z := by
  rw [coordHessianFreeIntegrator_eq_hessianFreeIntegrator,
    coordForceGradientIntegrator_eq_forceGradientIntegrator M (contDiff_quadraticPotential N),
    coordGrad_quadraticPotential_of_isSymm hN]
  exact hessianFreeIntegrator_eq_forceGradientIntegrator_of_linear (massLinearMap M)
    (massLinearMap N) hstages h z

/-- On a symmetric quadratic potential, `coordHessianFreeIntegrator` is coordinate Fréchet
symplectic everywhere whenever `M` is symmetric and every stage satisfies $b_\ell \ne 0$ or
$c_\ell = 0$. -/
theorem isCoordSymplecticAt_coordHessianFreeIntegrator_of_quadratic
    {M N : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    {stages : List ForceGradientStage} (hstages : ∀ st ∈ stages, st.b ≠ 0 ∨ st.c = 0)
    (h : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsCoordSymplecticAt (coordHessianFreeIntegrator M (quadraticPotential N) stages h) z := by
  rw [show coordHessianFreeIntegrator M (quadraticPotential N) stages h =
    coordForceGradientIntegrator M (quadraticPotential N) stages h from
    funext (coordHessianFreeIntegrator_eq_coordForceGradientIntegrator_of_quadratic
      M hN hstages h)]
  exact isCoordSymplecticAt_coordForceGradientIntegrator hM (contDiff_quadraticPotential N)
    stages h z

end SymplecticityAndQuadratic

/-! ### 4. Stage-Letter Naming Convention for Splitting and Force-Gradient Schemes -/

section StageLetterSection

/-- Elementary stage-letter alphabet distinguishing position drifts (`A`), pure momentum kicks
(`B`), exact force-gradient updates (`C`), and Hessian-free updates (`D`). -/
inductive StageLetter : Type
  /-- Position update $\mathrm{e}^{a h \hat{\mathcal{T}}}$. -/
  | A : StageLetter
  /-- Pure momentum update $\mathrm{e}^{b h \hat{\mathcal{V}}}$. -/
  | B : StageLetter
  /-- Exact force-gradient update $\mathrm{e}^{b h \hat{\mathcal{V}} + c h^3 \hat{\mathcal{C}}}$. -/
  | C : StageLetter
  /-- Hessian-free force-gradient update $\Psi_h$. -/
  | D : StageLetter
  deriving DecidableEq, Repr

/-- Replaces every exact force-gradient letter `C` by its Hessian-free counterpart `D`, leaving
`A`, `B`, and `D` unchanged. -/
def StageLetter.toHessianFree : StageLetter → StageLetter
  | .A => .A | .B => .B | .C => .D | .D => .D
@[simp, grind =] theorem StageLetter.toHessianFree_A : StageLetter.A.toHessianFree = .A := by rfl
@[simp, grind =] theorem StageLetter.toHessianFree_B : StageLetter.B.toHessianFree = .B := by rfl
@[simp, grind =] theorem StageLetter.toHessianFree_C : StageLetter.C.toHessianFree = .D := by rfl
@[simp, grind =] theorem StageLetter.toHessianFree_D : StageLetter.D.toHessianFree = .D := by rfl

/-- Conventional splitting word: uses only letters `A` and `B`. -/
def IsSplittingSequence (w : List StageLetter) : Prop := ∀ x ∈ w, x = .A ∨ x = .B
theorem isSplittingSequence_def (w : List StageLetter) :
    IsSplittingSequence w = ∀ x ∈ w, x = .A ∨ x = .B := by rfl
@[simp, grind =] theorem isSplittingSequence_iff {w : List StageLetter} :
    IsSplittingSequence w ↔ ∀ x ∈ w, x = .A ∨ x = .B := by rfl

/-- Exact force-gradient word: uses only letters `A`, `B`, and `C` (no `D`). -/
def IsForceGradientSequence (w : List StageLetter) : Prop := ∀ x ∈ w, x = .A ∨ x = .B ∨ x = .C
theorem isForceGradientSequence_def (w : List StageLetter) :
    IsForceGradientSequence w = ∀ x ∈ w, x = .A ∨ x = .B ∨ x = .C := by rfl
@[simp, grind =] theorem isForceGradientSequence_iff {w : List StageLetter} :
    IsForceGradientSequence w ↔ ∀ x ∈ w, x = .A ∨ x = .B ∨ x = .C := by rfl

/-- Hessian-free force-gradient word: uses only letters `A`, `B`, and `D` (no `C`). -/
def IsHessianFreeSequence (w : List StageLetter) : Prop := ∀ x ∈ w, x = .A ∨ x = .B ∨ x = .D
theorem isHessianFreeSequence_def (w : List StageLetter) :
    IsHessianFreeSequence w = ∀ x ∈ w, x = .A ∨ x = .B ∨ x = .D := by rfl
@[simp, grind =] theorem isHessianFreeSequence_iff {w : List StageLetter} :
    IsHessianFreeSequence w ↔ ∀ x ∈ w, x = .A ∨ x = .B ∨ x = .D := by rfl

/-- Active stage letters emitted by a single `ForceGradientStage` in an exact force-gradient
scheme. -/
noncomputable def stageForceGradientLetters (st : ForceGradientStage) : List StageLetter :=
  (if st.a = 0 then [] else [.A]) ++ (if st.c = 0 then (if st.b = 0 then [] else [.B]) else [.C])

/-- Active stage letters emitted by a single `ForceGradientStage` in a Hessian-free scheme. -/
noncomputable def stageHessianFreeLetters (st : ForceGradientStage) : List StageLetter :=
  (stageForceGradientLetters st).map StageLetter.toHessianFree

/-- Active letter sequence of a multi-stage force-gradient scheme. -/
noncomputable def forceGradientLetters (stages : List ForceGradientStage) : List StageLetter :=
  stages.flatMap stageForceGradientLetters
theorem forceGradientLetters_def (stages : List ForceGradientStage) :
    forceGradientLetters stages = stages.flatMap stageForceGradientLetters := by rfl

/-- Active letter sequence of a multi-stage Hessian-free scheme. -/
noncomputable def hessianFreeLetters (stages : List ForceGradientStage) : List StageLetter :=
  stages.flatMap stageHessianFreeLetters
theorem hessianFreeLetters_def (stages : List ForceGradientStage) :
    hessianFreeLetters stages = stages.flatMap stageHessianFreeLetters := by rfl

/-- `hessianFreeLetters stages` is obtained from `forceGradientLetters stages` by replacing every
`C` with `D`. -/
theorem hessianFreeLetters_eq_map_toHessianFree (stages : List ForceGradientStage) :
    hessianFreeLetters stages = (forceGradientLetters stages).map StageLetter.toHessianFree := by
  rw [hessianFreeLetters_def, forceGradientLetters_def, List.map_flatMap]; rfl

/-- Every `forceGradientLetters stages` word is an `IsForceGradientSequence`. -/
theorem isForceGradientSequence_forceGradientLetters (stages : List ForceGradientStage) :
    IsForceGradientSequence (forceGradientLetters stages) := by
  rw [isForceGradientSequence_iff, forceGradientLetters_def]
  intro x hx; rcases List.mem_flatMap.mp hx with ⟨st, _, hst⟩
  dsimp [stageForceGradientLetters] at hst
  rcases List.mem_append.mp hst with ha | hbc
  · split_ifs at ha <;> simp_all
  · split_ifs at hbc <;> simp_all

/-- Every `hessianFreeLetters stages` word is an `IsHessianFreeSequence`. -/
theorem isHessianFreeSequence_hessianFreeLetters (stages : List ForceGradientStage) :
    IsHessianFreeSequence (hessianFreeLetters stages) := by
  rw [hessianFreeLetters_eq_map_toHessianFree, isHessianFreeSequence_iff]
  intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases (isForceGradientSequence_iff.mp
    (isForceGradientSequence_forceGradientLetters stages)) y hy with rfl | rfl | rfl <;> simp

/-- When every stage has $c_\ell = 0$, `forceGradientLetters stages` is a conventional splitting
word (`IsSplittingSequence`) and coincides with `hessianFreeLetters stages`. -/
theorem isSplittingSequence_forceGradientLetters_of_c_zero {stages : List ForceGradientStage}
    (hc : ∀ st ∈ stages, st.c = 0) :
    IsSplittingSequence (forceGradientLetters stages) ∧
      hessianFreeLetters stages = forceGradientLetters stages := by
  have hsplit : IsSplittingSequence (forceGradientLetters stages) := by
    rw [isSplittingSequence_iff, forceGradientLetters_def]
    intro x hx; rcases List.mem_flatMap.mp hx with ⟨st, hmem, hst⟩
    dsimp [stageForceGradientLetters] at hst
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd (hc st hmem) h0] at hst
    rcases List.mem_append.mp hst with ha | hb
    · split_ifs at ha <;> simp_all
    · split_ifs at hb <;> simp_all
  refine ⟨hsplit, ?_⟩
  rw [hessianFreeLetters_eq_map_toHessianFree]
  conv_rhs => rw [← List.map_id (forceGradientLetters stages)]
  refine List.map_congr_left fun x hx ↦ ?_
  rcases isSplittingSequence_iff.mp hsplit x hx with rfl | rfl <;> simp

end StageLetterSection

end Papers.arxiv_2506_08813
