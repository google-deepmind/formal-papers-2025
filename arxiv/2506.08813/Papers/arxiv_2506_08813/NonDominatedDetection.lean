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

public import Papers.arxiv_2506_08813.StabilityEfficiency

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Pareto Efficiency Classification for Second-Order Integrators

Under standard Lean axioms, this module formalizes Section 4.3.1 (Eqs. (27a)–(31)) and the
associated Section 5.3 stability ratio from Schäfers, Finkenrath, Günther, and Knechtli,
*Numerical stability of force-gradient integrators and their Hessian-free variants in lattice QCD
simulations* (`arXiv:2506.08813v2`), building on
`Papers.arxiv_2506_08813.StabilityEfficiency`. Fourth- and sixth-order non-dominated
stage-family templates and minimum-error variants are formalized in
`Papers.arxiv_2506_08813.MinimumErrorVariants`.

## Main declarations

- `ParetoDominates`, `IsParetoNonDominated`, `babStages`, `abaStages`,
  `oscStabilityThreshold_babStages`, `oscStabilityThreshold_abaStages`, `strang_efficiencies`.
- `bababStages`, `ababaStages`, `forceGradientIntegrator_bababStages_zero_eq_abaStages`,
  `forceGradientIntegrator_bababStages_one_half_eq_babStages`,
  `forceGradientIntegrator_ababaStages_zero_eq_babStages`,
  `forceGradientIntegrator_ababaStages_one_half_eq_abaStages`,
  `forceGradientIntegrator_bababStages_one_fourth_eq_comp`,
  `forceGradientIntegrator_ababaStages_one_fourth_eq_comp`.
- `oscStabilityPoly_bababStages`, `oscStabilityPoly_ababaStages`, `omf2Alpha`, `omf2Beta`,
  `stageAlpha_stageBeta_bababStages`, `stageAlpha_stageBeta_ababaStages`,
  `omf2_one_sixth_alpha_zero`,
  `omf2ErrorQuartic`, `effErrOMF2`, `oscStabilityThreshold_bababStages_of_lt`,
  `oscStabilityThreshold_bababStages_one_fourth`, `oscStabilityThreshold_bababStages_of_gt`,
  `oscStabilityThreshold_ababaStages_eq`, `effStabOMF2Paper`, `effStabOMF2`,
  `effStabOMF2Paper_zero_eq_one_ne_two`, `omf2LambdaErr`, `omf2LambdaErr_mem_Ioo`,
  `omf2ErrorQuartic_gt_at_omf2LambdaErr`, `paretoNonDominated_omf2_twoForce_eq_Icc`,
  `paretoNonDominated_omf2_univ_eq_Icc`, `omf2_stab_ratio_bounds`.

## Source correspondence

- `detection.tex` (`arXiv:2506.08813v2`, Section 4.3.1):
  - Lines 194–275, Eqs. (27a)–(31): `ParetoDominates`, `IsParetoNonDominated`, `babStages`,
    `abaStages`, `bababStages`, `ababaStages`, `omf2Alpha`, `omf2Beta`, `effErrOMF2`,
    `oscStabilityThreshold_bababStages_of_lt`, `oscStabilityThreshold_bababStages_one_fourth`,
    `oscStabilityThreshold_bababStages_of_gt`, `oscStabilityThreshold_ababaStages_eq`,
    `effStabOMF2Paper`, `effStabOMF2`, `omf2LambdaErr`, `paretoNonDominated_omf2_twoForce_eq_Icc`,
    `paretoNonDominated_omf2_univ_eq_Icc`.
- `numerical_tests.tex` (`arXiv:2506.08813v2`, Section 5.3,
  lines 127–133): `omf2_stab_ratio_bounds`.

## Formalization Notes

- In `detection.tex`, Section 4.1, line 22, Eq. (21) states
  $\alpha \cdot \beta \ne 0$ for self-adjoint second-order decomposition algorithms, whereas for
  `BABAB` at $\lambda = 1/6$ (`omf2_one_sixth_alpha_zero`) one has $\alpha(1/6) = 0$ and
  $\beta(1/6) = -1/72 \ne 0$, so the method has strict order $2$ ($\sqrt{\alpha^2 + \beta^2} =
  1/72 > 0$) with $\alpha \cdot \beta = 0$.
- In `detection.tex`, Section 4.3.1, Eq. (30)
  (`\label{eq:Eff_stab_OMF2}`, line 240), the third piecewise branch at $\lambda = 0$ is printed
  as $1 / (1 - 2\lambda)^{1/2}$ (evaluating to $1$), whereas at $\lambda = 0$ `BABAB` and `ABABA`
  collapse identically to single-force Strang splittings `ABA` and `BAB` ($n_f = 1$, $z_* = 2$),
  giving $\mathrm{Eff}_{\mathtt{stab}}(0) = 2$ as stated on line 259 and plotted in Figure 3. Both
  `effStabOMF2Paper` (`effStabOMF2Paper_zero_eq_one_ne_two`) and `effStabOMF2`
  (`effStabOMF2_boundary_values`, `effStabOMF2_eq_effStab`) are formalized below.
-/

public section

open scoped Topology Matrix

namespace Papers.arxiv_2506_08813

open NumericalAnalysis

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩)

private lemma oscStabilityMatrixPoly_three_splitting (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    oscStabilityMatrixPoly [⟨a₁, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨a₃, b₃, 0⟩] = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then
          1 - ((a₂ + a₃) * b₁ + a₃ * b₂) • Polynomial.X ^ 2 +
            (a₂ * a₃ * b₁ * b₂) • Polynomial.X ^ 4
         else
          (a₁ + a₂ + a₃) • Polynomial.X -
            (a₁ * (a₂ + a₃) * b₁ + a₃ * (a₁ + a₂) * b₂) • Polynomial.X ^ 3 +
            (a₁ * a₂ * a₃ * b₁ * b₂) • Polynomial.X ^ 5)
      else
        (if j = 0 then
          -(b₁ + b₂ + b₃) • Polynomial.X +
            (b₁ * (b₂ + b₃) * a₂ + b₃ * (b₁ + b₂) * a₃) • Polynomial.X ^ 3 -
            (a₂ * a₃ * b₁ * b₂ * b₃) • Polynomial.X ^ 5
         else
          1 - (a₁ * (b₁ + b₂ + b₃) + a₂ * (b₂ + b₃) + a₃ * b₃) • Polynomial.X ^ 2 +
            (a₁ * a₂ * b₁ * (b₂ + b₃) + a₁ * a₃ * b₃ * (b₁ + b₂) +
              a₂ * a₃ * b₂ * b₃) • Polynomial.X ^ 4 -
            (a₁ * a₂ * a₃ * b₁ * b₂ * b₃) • Polynomial.X ^ 6) := by
  have hprod : oscStabilityMatrixPoly [⟨a₁, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨a₃, b₃, 0⟩] =
      stabilityStageMatPoly (a₃, b₃, 0) *
        (stabilityStageMatPoly (a₂, b₂, 0) * stabilityStageMatPoly (a₁, b₁, 0)) := by
    simp [ForceGradientStage.toTriple_def, mul_assoc]
  rw [hprod]
  have hcell : ∀ i j : Fin 2, ∀ x : ℝ,
      Polynomial.eval x ((stabilityStageMatPoly (a₃, b₃, 0) *
        (stabilityStageMatPoly (a₂, b₂, 0) * stabilityStageMatPoly (a₁, b₁, 0))) i j) =
      Polynomial.eval x (Matrix.of (α := Polynomial ℝ) (fun r c : Fin 2 ↦
        if r = 0 then
          (if c = 0 then
            1 - ((a₂ + a₃) * b₁ + a₃ * b₂) • Polynomial.X ^ 2 +
              (a₂ * a₃ * b₁ * b₂) • Polynomial.X ^ 4
           else
            (a₁ + a₂ + a₃) • Polynomial.X -
              (a₁ * (a₂ + a₃) * b₁ + a₃ * (a₁ + a₂) * b₂) • Polynomial.X ^ 3 +
              (a₁ * a₂ * a₃ * b₁ * b₂) • Polynomial.X ^ 5)
        else
          (if c = 0 then
            -(b₁ + b₂ + b₃) • Polynomial.X +
              (b₁ * (b₂ + b₃) * a₂ + b₃ * (b₁ + b₂) * a₃) • Polynomial.X ^ 3 -
              (a₂ * a₃ * b₁ * b₂ * b₃) • Polynomial.X ^ 5
           else
            1 - (a₁ * (b₁ + b₂ + b₃) + a₂ * (b₂ + b₃) + a₃ * b₃) • Polynomial.X ^ 2 +
              (a₁ * a₂ * b₁ * (b₂ + b₃) + a₁ * a₃ * b₃ * (b₁ + b₂) +
                a₂ * a₃ * b₂ * b₃) • Polynomial.X ^ 4 -
              (a₁ * a₂ * a₃ * b₁ * b₂ * b₃) • Polynomial.X ^ 6)) i j) :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · exact mat2_ext (Polynomial.funext (hcell 0 0)) (Polynomial.funext (hcell 0 1))
      (Polynomial.funext (hcell 1 0)) (Polynomial.funext (hcell 1 1))
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      stabilityStageMatPoly_apply_zero_zero, stabilityStageMatPoly_apply_zero_one,
      stabilityStageMatPoly_apply_one_zero, stabilityStageMatPoly_apply_one_one]
    simp; ring

/-! ### 1. Pareto Dominance and Complete Second-Order Analysis (`BAB`/`ABA`, `BABAB`/`ABABA`) -/

section SecondOrderClassification

/-- Strict Pareto dominance of objective pair $(e_1, s_1)$ over $(e_2, s_2)$. -/
def ParetoDominates (e₁ s₁ e₂ s₂ : ℝ) : Prop :=
  (e₂ ≤ e₁ ∧ s₂ ≤ s₁) ∧ (e₂ < e₁ ∨ s₂ < s₁)
theorem ParetoDominates_def : ParetoDominates = fun e₁ s₁ e₂ s₂ : ℝ ↦
    (e₂ ≤ e₁ ∧ s₂ ≤ s₁) ∧ (e₂ < e₁ ∨ s₂ < s₁) := by rfl
@[simp, grind =] theorem paretoDominates_iff {e₁ s₁ e₂ s₂ : ℝ} :
    ParetoDominates e₁ s₁ e₂ s₂ ↔ (e₂ ≤ e₁ ∧ s₂ ≤ s₁) ∧ (e₂ < e₁ ∨ s₂ < s₁) := by rfl

/-- Pareto non-dominance of parameter $x \in S$ with respect to efficiency objectives $(e, s)$. -/
def IsParetoNonDominated {α : Type*} (S : Set α) (e s : α → ℝ) (x : α) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ¬ ParetoDominates (e y) (s y) (e x) (s x)
theorem IsParetoNonDominated_def {α : Type*} :
    IsParetoNonDominated (α := α) = fun S e s x ↦
      x ∈ S ∧ ∀ y ∈ S, ¬ ParetoDominates (e y) (s y) (e x) (s x) := by rfl
@[simp, grind =] theorem isParetoNonDominated_iff {α : Type*} {S : Set α} {e s : α → ℝ} {x : α} :
    IsParetoNonDominated S e s x ↔
      x ∈ S ∧ ∀ y ∈ S, ¬ ParetoDominates (e y) (s y) (e x) (s x) := by rfl

/-- Two-stage velocity Strang splitting `BAB` (Eq. (27a)). -/
noncomputable def babStages : List ForceGradientStage := [⟨0, 1 / 2, 0⟩, ⟨1, 1 / 2, 0⟩]
theorem babStages_def : babStages = [⟨0, 1 / 2, 0⟩, ⟨1, 1 / 2, 0⟩] := by rfl
@[simp, grind =] theorem babStages_eq : babStages = [⟨0, 1 / 2, 0⟩, ⟨1, 1 / 2, 0⟩] := by rfl

/-- Two-stage position Strang splitting `ABA` (Eq. (27b)). -/
noncomputable def abaStages : List ForceGradientStage := [⟨1 / 2, 1, 0⟩, ⟨1 / 2, 0, 0⟩]
theorem abaStages_def : abaStages = [⟨1 / 2, 1, 0⟩, ⟨1 / 2, 0, 0⟩] := by rfl
@[simp, grind =] theorem abaStages_eq : abaStages = [⟨1 / 2, 1, 0⟩, ⟨1 / 2, 0, 0⟩] := by rfl

/-- First-order consistency of `babStages`. -/
theorem babStages_consistent : IsConsistentStages babStages := by
  rw [babStages_def, isConsistentStages_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  constructor <;> norm_num

/-- Velocity-symmetry of `babStages`. -/
theorem babStages_velocitySymmetric : IsVelocitySymmetric babStages := by
  rw [isVelocitySymmetric_iff_triples (by simp)]
  simp [ForceGradientStage.toTriple_def, isVelocitySymmetricTriples_cons]

/-- Self-adjointness of `babStages`. -/
theorem babStages_selfAdjoint : IsSelfAdjointStages babStages :=
  babStages_velocitySymmetric.isSelfAdjointStages

/-- First-order consistency of `abaStages`. -/
theorem abaStages_consistent : IsConsistentStages abaStages := by
  rw [abaStages_def, isConsistentStages_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  constructor <;> norm_num

/-- Position-symmetry of `abaStages`. -/
theorem abaStages_positionSymmetric : IsPositionSymmetric abaStages := by
  rw [isPositionSymmetric_iff_triples (by simp)]
  simp only [abaStages_eq, List.map_cons, List.map_nil, ForceGradientStage.toTriple_def]
  rw [show ∀ x₁ x₂ : ℝ × ℝ × ℝ, [x₁, x₂] = [x₁] ++ [x₂] from fun _ _ ↦ rfl,
    isPositionSymmetricTriples_append_singleton]; simp

/-- Self-adjointness of `abaStages`. -/
theorem abaStages_selfAdjoint : IsSelfAdjointStages abaStages :=
  abaStages_positionSymmetric.isSelfAdjointStages

/-- Stability polynomial $\mathfrak{p}(X) = 1 - \frac{1}{2} X^2$ of `BAB`. -/
theorem oscStabilityPoly_babStages :
    oscStabilityPoly babStages = 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 := by
  rw [oscStabilityPoly_def, babStages_def]
  simpa [strangBABTriples_def, ForceGradientStage.toTriple_def] using stabilityPoly_strangBABTriples

/-- Stability polynomial $\mathfrak{p}(X) = 1 - \frac{1}{2} X^2$ of `ABA`. -/
theorem oscStabilityPoly_abaStages :
    oscStabilityPoly abaStages = 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 := by
  rw [← (oscStabilityMatrixPoly_diag_eq abaStages_selfAdjoint).1]
  have hid : oscStabilityMatrixPoly abaStages =
      oscStabilityMatrixPoly [⟨0, 0, 0⟩, ⟨1 / 2, 1, 0⟩, ⟨1 / 2, 0, 0⟩] := by
    have hst : stabilityStageMatPoly (0, 0, 0) = 1 :=
      mat2_ext (by simp) (by simp) (by simp) (by simp [stabilityStageMatPoly_apply_one_one])
    simp [ForceGradientStage.toTriple_def, hst]
  rw [hid, oscStabilityMatrixPoly_three_splitting]; simp

/-- Linear stability threshold $z_* = 2$ of `BAB`. -/
theorem oscStabilityThreshold_babStages : oscStabilityThreshold babStages = 2 := by
  rw [oscStabilityThreshold_def,
    show oscStabilityMatrix babStages =
      fun z ↦ stabilityMatrix (babStages.map ForceGradientStage.toTriple) z from
      funext (oscStabilityMatrix_def _),
    babStages_def]
  simpa [strangBABTriples_def, ForceGradientStage.toTriple_def] using
    stabilityThreshold_strangBABTriples

/-- Linear stability threshold $z_* = 2$ of `ABA`. -/
theorem oscStabilityThreshold_abaStages : oscStabilityThreshold abaStages = 2 := by
  have hbound : oscPolyStabilityBound abaStages = 2 := by
    rw [oscPolyStabilityBound_def, oscStabilityPoly_abaStages, ← stabilityPoly_strangBABTriples]
    exact polyStabilityBound_strangBABTriples
  rw [oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero
      abaStages_consistent abaStages_selfAdjoint, hbound]
  intro z hz hroot _
  rw [hbound] at hz
  rw [Polynomial.IsRoot.def, oscStabilityPoly_abaStages] at hroot
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul] at hroot
  have hfac : (1 - (1 / 2 : ℝ) * z ^ 2) ^ 2 - 1 = z ^ 2 * (z ^ 2 - 4) / 4 := by ring
  rw [hfac] at hroot
  linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hz.1) (by nlinarith [hz.1, hz.2] : z ^ 2 - 4 < 0)]

/-- Exact third-order commutator error coefficients, Euclidean principal error norm
$\sqrt{5}/24$, relative stability threshold $\mathrm{Eff}_{\mathtt{stab}} = 2$, and error
efficiency $\mathrm{Eff}_{\mathtt{err}}^{(2)} = 24 / \sqrt{5}$ of `BAB` and `ABA`. -/
theorem strang_efficiencies (ξ : ℝ) :
    stageAlpha babStages = 1 / 12 ∧ stageBeta babStages = 1 / 24 ∧
      stageAlpha abaStages = -1 / 24 ∧ stageBeta abaStages = -1 / 12 ∧
      order2PrincipalError (stageAlpha babStages) (stageBeta babStages) = Real.sqrt 5 / 24 ∧
      order2PrincipalError (stageAlpha abaStages) (stageBeta abaStages) = Real.sqrt 5 / 24 ∧
      effStab (oscStabilityThreshold babStages) 1 0 ξ = 2 ∧
      effStab (oscStabilityThreshold abaStages) 1 0 ξ = 2 ∧
      effErr 2 1 0 ξ (order2PrincipalError (stageAlpha babStages) (stageBeta babStages)) =
        24 / Real.sqrt 5 := by
  have hb_a : stageAlpha babStages = 1 / 12 := by
    simp only [babStages_eq, stageAlpha_apply, bchCubicFold_def, List.foldl_cons, List.foldl_nil,
      bchCubicStep_apply]; norm_num
  have hb_b : stageBeta babStages = 1 / 24 := by
    simp only [babStages_eq, stageBeta_apply, bchCubicFold_def, List.foldl_cons, List.foldl_nil,
      bchCubicStep_apply]; norm_num
  have ha_a : stageAlpha abaStages = -1 / 24 := by
    simp only [abaStages_eq, stageAlpha_apply, bchCubicFold_def, List.foldl_cons, List.foldl_nil,
      bchCubicStep_apply]; norm_num
  have ha_b : stageBeta abaStages = -1 / 12 := by
    simp only [abaStages_eq, stageBeta_apply, bchCubicFold_def, List.foldl_cons, List.foldl_nil,
      bchCubicStep_apply]; norm_num
  have herr_b : order2PrincipalError (stageAlpha babStages) (stageBeta babStages) =
      Real.sqrt 5 / 24 := by
    rw [hb_a, hb_b, order2PrincipalError_apply,
      show (1 / 12 : ℝ) ^ 2 + (1 / 24) ^ 2 = 5 / 24 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have herr_a : order2PrincipalError (stageAlpha abaStages) (stageBeta abaStages) =
      Real.sqrt 5 / 24 := by
    rw [ha_a, ha_b, order2PrincipalError_apply,
      show (-1 / 24 : ℝ) ^ 2 + (-1 / 12) ^ 2 = 5 / 24 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨hb_a, hb_b, ha_a, ha_b, herr_b, herr_a, ?_, ?_, ?_⟩
  · rw [oscStabilityThreshold_babStages, effStab_apply]; norm_num
  · rw [oscStabilityThreshold_abaStages, effStab_apply]; norm_num
  · rw [herr_b, effErr_apply]; norm_num

/-- Three-stage velocity-symmetric second-order splitting `BABAB` with free parameter $\lambda$
(Eq. (28a)). -/
noncomputable def bababStages (lam : ℝ) : List ForceGradientStage :=
  [⟨0, lam, 0⟩, ⟨1 / 2, 1 - 2 * lam, 0⟩, ⟨1 / 2, lam, 0⟩]
theorem bababStages_def (lam : ℝ) :
    bababStages lam = [⟨0, lam, 0⟩, ⟨1 / 2, 1 - 2 * lam, 0⟩, ⟨1 / 2, lam, 0⟩] := by rfl
@[simp, grind =] theorem bababStages_apply (lam : ℝ) :
    bababStages lam = [⟨0, lam, 0⟩, ⟨1 / 2, 1 - 2 * lam, 0⟩, ⟨1 / 2, lam, 0⟩] := by rfl

/-- Three-stage position-symmetric second-order splitting `ABABA` with free parameter $\lambda$
(Eq. (28b)). -/
noncomputable def ababaStages (lam : ℝ) : List ForceGradientStage :=
  [⟨lam, 1 / 2, 0⟩, ⟨1 - 2 * lam, 1 / 2, 0⟩, ⟨lam, 0, 0⟩]
theorem ababaStages_def (lam : ℝ) :
    ababaStages lam = [⟨lam, 1 / 2, 0⟩, ⟨1 - 2 * lam, 1 / 2, 0⟩, ⟨lam, 0, 0⟩] := by rfl
@[simp, grind =] theorem ababaStages_apply (lam : ℝ) :
    ababaStages lam = [⟨lam, 1 / 2, 0⟩, ⟨1 - 2 * lam, 1 / 2, 0⟩, ⟨lam, 0, 0⟩] := by rfl

/-- At $\lambda = 0$, `BABAB` collapses identically to the single-force Strang splitting `ABA`. -/
theorem forceGradientIntegrator_bababStages_zero_eq_abaStages
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV (bababStages 0) h z =
      forceGradientIntegrator M gradV abaStages h z := by
  simp [forceGradientIntegrator_cons, forceGradientIntegrator_nil, zero_mul, positionUpdate_zero,
    forceGradientStep_c_zero, momentumUpdate_zero]

/-- At $\lambda = 1/2$, `BABAB` collapses identically to the single-force Strang splitting `BAB`. -/
theorem forceGradientIntegrator_bababStages_one_half_eq_babStages
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV (bababStages (1 / 2)) h z =
      forceGradientIntegrator M gradV babStages h z := by
  simp only [bababStages_apply, babStages_eq, forceGradientIntegrator_cons,
    forceGradientIntegrator_nil, zero_mul, positionUpdate_zero, forceGradientStep_c_zero,
    show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, momentumUpdate_zero, positionUpdate_add,
    show 1 / 2 * h + 1 / 2 * h = 1 * h by ring]

/-- At $\lambda = 0$, `ABABA` collapses identically to the single-force Strang splitting `BAB`. -/
theorem forceGradientIntegrator_ababaStages_zero_eq_babStages
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV (ababaStages 0) h z =
      forceGradientIntegrator M gradV babStages h z := by
  simp [forceGradientIntegrator_cons, forceGradientIntegrator_nil, zero_mul, positionUpdate_zero,
    forceGradientStep_c_zero, momentumUpdate_zero]

/-- At $\lambda = 1/2$, `ABABA` collapses identically to the single-force Strang splitting `ABA`. -/
theorem forceGradientIntegrator_ababaStages_one_half_eq_abaStages
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV (ababaStages (1 / 2)) h z =
      forceGradientIntegrator M gradV abaStages h z := by
  simp only [ababaStages_apply, abaStages_eq, forceGradientIntegrator_cons,
    forceGradientIntegrator_nil, show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, zero_mul,
    positionUpdate_zero, forceGradientStep_c_zero, momentumUpdate_zero, momentumUpdate_add,
    show 1 / 2 * h + 1 / 2 * h = 1 * h by ring]

/-- At $\lambda = 1/4$, `BABAB` equals two half-steps of `BAB` (`detection.tex`, line 257). -/
theorem forceGradientIntegrator_bababStages_one_fourth_eq_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV (bababStages (1 / 4)) h z =
      forceGradientIntegrator M gradV babStages (h / 2)
        (forceGradientIntegrator M gradV babStages (h / 2) z) := by
  simp only [bababStages_apply, babStages_eq, forceGradientIntegrator_cons,
    forceGradientIntegrator_nil, zero_mul, positionUpdate_zero, forceGradientStep_c_zero,
    momentumUpdate_add, show (1 - 2 * (1 / 4 : ℝ)) * h = 1 / 2 * (h / 2) + 1 / 2 * (h / 2) by ring,
    show (1 / 4 : ℝ) * h = 1 / 2 * (h / 2) by ring, show (1 / 2 : ℝ) * h = 1 * (h / 2) by ring]

/-- At $\lambda = 1/4$, `ABABA` equals two half-steps of `ABA` (`detection.tex`, line 257). -/
theorem forceGradientIntegrator_ababaStages_one_fourth_eq_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV (ababaStages (1 / 4)) h z =
      forceGradientIntegrator M gradV abaStages (h / 2)
        (forceGradientIntegrator M gradV abaStages (h / 2) z) := by
  simp only [ababaStages_apply, abaStages_eq, forceGradientIntegrator_cons,
    forceGradientIntegrator_nil, zero_mul, forceGradientStep_c_zero, momentumUpdate_zero,
    positionUpdate_add, show (1 - 2 * (1 / 4 : ℝ)) * h = 1 / 2 * (h / 2) + 1 / 2 * (h / 2) by ring,
    show (1 / 4 : ℝ) * h = 1 / 2 * (h / 2) by ring, show (1 / 2 : ℝ) * h = 1 * (h / 2) by ring]

/-- Velocity-symmetry of `bababStages`. -/
theorem bababStages_velocitySymmetric (lam : ℝ) : IsVelocitySymmetric (bababStages lam) := by
  rw [isVelocitySymmetric_iff_triples (by simp)]
  simp [ForceGradientStage.toTriple_def, isVelocitySymmetricTriples_cons]

/-- Self-adjointness of `bababStages`. -/
theorem bababStages_selfAdjoint (lam : ℝ) : IsSelfAdjointStages (bababStages lam) :=
  (bababStages_velocitySymmetric lam).isSelfAdjointStages

/-- First-order consistency of `bababStages`. -/
theorem bababStages_consistent (lam : ℝ) : IsConsistentStages (bababStages lam) := by
  rw [bababStages_def, isConsistentStages_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  constructor <;> ring

/-- Position-symmetry of `ababaStages`. -/
theorem ababaStages_positionSymmetric (lam : ℝ) : IsPositionSymmetric (ababaStages lam) := by
  rw [isPositionSymmetric_iff_triples (by simp)]
  simp only [ababaStages_apply, List.map_cons, List.map_nil, ForceGradientStage.toTriple_def]
  rw [show ∀ x₁ x₂ x₃ : ℝ × ℝ × ℝ, [x₁, x₂, x₃] = [x₁, x₂] ++ [x₃] from fun _ _ _ ↦ rfl,
    isPositionSymmetricTriples_append_singleton]; simp

/-- Self-adjointness of `ababaStages`. -/
theorem ababaStages_selfAdjoint (lam : ℝ) : IsSelfAdjointStages (ababaStages lam) :=
  (ababaStages_positionSymmetric lam).isSelfAdjointStages

/-- First-order consistency of `ababaStages`. -/
theorem ababaStages_consistent (lam : ℝ) : IsConsistentStages (ababaStages lam) := by
  rw [ababaStages_def, isConsistentStages_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  constructor <;> ring

/-- Exact stability-matrix entries of `BABAB`. -/
theorem oscStabilityMatrixPoly_bababStages (lam : ℝ) :
    oscStabilityMatrixPoly (bababStages lam) = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 +
            (lam * (1 - 2 * lam) / 4) • Polynomial.X ^ 4
         else Polynomial.X - ((1 - 2 * lam) / 4) • Polynomial.X ^ 3)
      else
        (if j = 0 then -Polynomial.X + (lam * (1 - lam)) • Polynomial.X ^ 3 -
            (lam ^ 2 * (1 - 2 * lam) / 4) • Polynomial.X ^ 5
         else 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 +
            (lam * (1 - 2 * lam) / 4) • Polynomial.X ^ 4) := by
  rw [bababStages_def, oscStabilityMatrixPoly_three_splitting]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> refine Polynomial.funext fun x ↦ ?_ <;>
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_neg, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X, smul_eq_mul] <;> ring

/-- Exact stability-matrix entries of `ABABA`. -/
theorem oscStabilityMatrixPoly_ababaStages (lam : ℝ) :
    oscStabilityMatrixPoly (ababaStages lam) = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 +
            (lam * (1 - 2 * lam) / 4) • Polynomial.X ^ 4
         else Polynomial.X - (lam * (1 - lam)) • Polynomial.X ^ 3 +
            (lam ^ 2 * (1 - 2 * lam) / 4) • Polynomial.X ^ 5)
      else
        (if j = 0 then -Polynomial.X + ((1 - 2 * lam) / 4) • Polynomial.X ^ 3
         else 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 +
            (lam * (1 - 2 * lam) / 4) • Polynomial.X ^ 4) := by
  rw [ababaStages_def, oscStabilityMatrixPoly_three_splitting]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> refine Polynomial.funext fun x ↦ ?_ <;>
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_neg, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X, smul_eq_mul] <;> ring

/-- Closed-form stability polynomial $\mathfrak{p}(X) = 1 - \frac{1}{2} X^2 +
\frac{\lambda(1 - 2\lambda)}{4} X^4$ of `BABAB`. -/
theorem oscStabilityPoly_bababStages (lam : ℝ) :
    oscStabilityPoly (bababStages lam) =
      1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (lam * (1 - 2 * lam) / 4) • Polynomial.X ^ 4 := by
  rw [← (oscStabilityMatrixPoly_diag_eq (bababStages_selfAdjoint lam)).1,
    oscStabilityMatrixPoly_bababStages]; simp

/-- Closed-form stability polynomial of `ABABA`, identical to that of `BABAB`. -/
theorem oscStabilityPoly_ababaStages (lam : ℝ) :
    oscStabilityPoly (ababaStages lam) =
      1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (lam * (1 - 2 * lam) / 4) • Polynomial.X ^ 4 := by
  rw [← (oscStabilityMatrixPoly_diag_eq (ababaStages_selfAdjoint lam)).1,
    oscStabilityMatrixPoly_ababaStages]; simp

/-- Leading third-order commutator error coefficient $\alpha(\lambda) = \frac{6\lambda - 1}{24}$
of the one-parameter second-order splitting `BABAB`. -/
noncomputable def omf2Alpha (lam : ℝ) : ℝ := (6 * lam - 1) / 24
theorem omf2Alpha_def : omf2Alpha = fun lam : ℝ ↦ (6 * lam - 1) / 24 := by rfl
@[simp, grind =] theorem omf2Alpha_apply (lam : ℝ) : omf2Alpha lam = (6 * lam - 1) / 24 := by rfl

/-- Leading third-order commutator error coefficient
$\beta(\lambda) = \frac{6\lambda^2 - 6\lambda + 1}{12}$ of `BABAB` (up to sign). -/
noncomputable def omf2Beta (lam : ℝ) : ℝ := (6 * lam ^ 2 - 6 * lam + 1) / 12
theorem omf2Beta_def : omf2Beta = fun lam : ℝ ↦ (6 * lam ^ 2 - 6 * lam + 1) / 12 := by rfl
@[simp, grind =] theorem omf2Beta_apply (lam : ℝ) :
    omf2Beta lam = (6 * lam ^ 2 - 6 * lam + 1) / 12 := by rfl

/-- Exact identification of the general BCH coefficients `stageAlpha` and `stageBeta` on
`bababStages lam` with `omf2Alpha lam` and `-omf2Beta lam`. -/
theorem stageAlpha_stageBeta_bababStages (lam : ℝ) :
    stageAlpha (bababStages lam) = omf2Alpha lam ∧
      stageBeta (bababStages lam) = -omf2Beta lam := by
  simp only [bababStages_apply, stageAlpha_apply, stageBeta_apply, bchCubicFold_def,
    List.foldl_cons, List.foldl_nil, bchCubicStep_apply, omf2Alpha_apply, omf2Beta_apply]
  constructor <;> ring

/-- Exact identification of `stageAlpha` and `stageBeta` on `ababaStages lam` with `omf2Beta lam`
and `-omf2Alpha lam`. -/
theorem stageAlpha_stageBeta_ababaStages (lam : ℝ) :
    stageAlpha (ababaStages lam) = omf2Beta lam ∧
      stageBeta (ababaStages lam) = -omf2Alpha lam := by
  simp only [ababaStages_apply, stageAlpha_apply, stageBeta_apply, bchCubicFold_def,
    List.foldl_cons, List.foldl_nil, bchCubicStep_apply, omf2Alpha_apply, omf2Beta_apply]
  constructor <;> ring

/-- At $\lambda = 1/6$, `BABAB` has $\alpha(1/6) = 0$ and $\beta(1/6) = -1/72 \ne 0$, so its
principal error norm is $1/72 > 0$ while $\alpha \cdot \beta = 0$. -/
theorem omf2_one_sixth_alpha_zero :
    omf2Alpha (1 / 6) = 0 ∧ omf2Beta (1 / 6) = 1 / 72 ∧
      stageAlpha (bababStages (1 / 6)) * stageBeta (bababStages (1 / 6)) = 0 ∧
      order2PrincipalError (stageAlpha (bababStages (1 / 6)))
        (stageBeta (bababStages (1 / 6))) = 1 / 72 := by
  obtain ⟨hα, hβ⟩ := stageAlpha_stageBeta_bababStages (1 / 6)
  have h1 : omf2Alpha (1 / 6) = 0 := by rw [omf2Alpha_apply]; norm_num
  have h2 : omf2Beta (1 / 6) = 1 / 72 := by rw [omf2Beta_apply]; norm_num
  refine ⟨h1, h2, by rw [hα, h1, zero_mul], ?_⟩
  rw [hα, hβ, h1, h2, order2PrincipalError_apply, zero_pow two_ne_zero, zero_add, neg_sq,
    Real.sqrt_sq (by norm_num)]

/-- Verification of $\alpha(\lambda)$ and $\beta(\lambda)$ directly from the cubic Taylor
deviations of `oscStabilityMatrixPoly (bababStages lam)`. -/
theorem omf2_cubic_error_coeffs_from_oscStabilityMatrixPoly (lam : ℝ) :
    ((oscStabilityMatrixPoly (bababStages lam) 0 1).coeff 3 - (-(1 / 6 : ℝ))) / 2 =
        omf2Alpha lam ∧
      ((oscStabilityMatrixPoly (bababStages lam) 1 0).coeff 3 - (1 / 6 : ℝ)) / 2 =
        -(omf2Beta lam) := by
  rw [oscStabilityMatrixPoly_bababStages]
  simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_neg, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, smul_eq_mul, omf2Alpha_apply, omf2Beta_apply]
  norm_num; constructor <;> ring

/-- Quartic error polynomial $P(\lambda) = 144\lambda^4 - 288\lambda^3 + 228\lambda^2 - 60\lambda
+ 5$ governing the second-order Euclidean principal error norm of `BABAB` and `ABABA`. -/
noncomputable def omf2ErrorQuartic (lam : ℝ) : ℝ :=
  144 * lam ^ 4 - 288 * lam ^ 3 + 228 * lam ^ 2 - 60 * lam + 5
theorem omf2ErrorQuartic_def : omf2ErrorQuartic = fun lam : ℝ ↦
    144 * lam ^ 4 - 288 * lam ^ 3 + 228 * lam ^ 2 - 60 * lam + 5 := by rfl
@[simp, grind =] theorem omf2ErrorQuartic_apply (lam : ℝ) :
    omf2ErrorQuartic lam = 144 * lam ^ 4 - 288 * lam ^ 3 + 228 * lam ^ 2 - 60 * lam + 5 := by rfl

/-- Strict positivity of `omf2ErrorQuartic` on all of $\mathbb{R}$. -/
theorem omf2ErrorQuartic_pos (lam : ℝ) : 0 < omf2ErrorQuartic lam := by
  rw [omf2ErrorQuartic_apply, show 144 * lam ^ 4 - 288 * lam ^ 3 + 228 * lam ^ 2 - 60 * lam + 5 =
      (12 * lam ^ 2 - 12 * lam + 2) ^ 2 + (6 * lam - 1) ^ 2 by ring]
  by_cases h : 6 * lam - 1 = 0
  · rw [show lam = 1 / 6 by linarith]; norm_num
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

/-- Exact Euclidean principal error norm $\sqrt{\alpha(\lambda)^2 + \beta(\lambda)^2} =
\sqrt{P(\lambda)} / 24$ for `BABAB` and `ABABA`. -/
theorem order2PrincipalError_omf2 (lam : ℝ) :
    order2PrincipalError (omf2Alpha lam) (omf2Beta lam) =
      Real.sqrt (omf2ErrorQuartic lam) / 24 := by
  have hpos := omf2ErrorQuartic_pos lam; rw [omf2ErrorQuartic_apply] at hpos
  rw [order2PrincipalError_apply, omf2Alpha_apply, omf2Beta_apply, omf2ErrorQuartic_apply,
    show ((6 * lam - 1) / 24) ^ 2 + ((6 * lam ^ 2 - 6 * lam + 1) / 12) ^ 2 =
      (144 * lam ^ 4 - 288 * lam ^ 3 + 228 * lam ^ 2 - 60 * lam + 5) / 24 ^ 2 by ring,
    Real.sqrt_div hpos.le, Real.sqrt_sq (by norm_num)]

/-- Error efficiency $\mathrm{Eff}_{\mathtt{err}}^{(2)}(\lambda) = 6 / \sqrt{P(\lambda)}$ of the
two-force-evaluation second-order family `BABAB` / `ABABA` (Eq. (29)). -/
noncomputable def effErrOMF2 (lam : ℝ) : ℝ := 6 / Real.sqrt (omf2ErrorQuartic lam)
theorem effErrOMF2_def : effErrOMF2 = fun lam : ℝ ↦ 6 / Real.sqrt (omf2ErrorQuartic lam) := by rfl
@[simp, grind =] theorem effErrOMF2_apply (lam : ℝ) :
    effErrOMF2 lam = 6 / Real.sqrt (omf2ErrorQuartic lam) := by rfl

/-- Derivation of `effErrOMF2` from `effErr 2 2 0 ξ` and the `BABAB` / `ABABA` BCH error
coefficients. -/
theorem effErr_omf2_eq (lam ξ : ℝ) :
    effErr 2 2 0 ξ (order2PrincipalError (stageAlpha (bababStages lam))
        (stageBeta (bababStages lam))) = effErrOMF2 lam ∧
      effErr 2 2 0 ξ (order2PrincipalError (stageAlpha (ababaStages lam))
        (stageBeta (ababaStages lam))) = effErrOMF2 lam := by
  obtain ⟨hb1, hb2⟩ := stageAlpha_stageBeta_bababStages lam
  obtain ⟨ha1, ha2⟩ := stageAlpha_stageBeta_ababaStages lam
  have hsym_norm : order2PrincipalError (omf2Beta lam) (omf2Alpha lam) =
      order2PrincipalError (omf2Alpha lam) (omf2Beta lam) := by
    simp [order2PrincipalError_apply, add_comm]
  rw [hb1, hb2, ha1, ha2, order2PrincipalError_neg_right, order2PrincipalError_neg_right,
    hsym_norm, order2PrincipalError_omf2, effErr_apply, effErrOMF2_apply]
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero]
  have hpos : Real.sqrt (omf2ErrorQuartic lam) ≠ 0 :=
    (Real.sqrt_pos.mpr (omf2ErrorQuartic_pos lam)).ne'
  refine ⟨?_, ?_⟩ <;> { field_simp [hpos]; norm_num }

private lemma omf2_poly_sq_sub_one_factor (lam z : ℝ) :
    ((oscStabilityPoly (bababStages lam)).eval z) ^ 2 - 1 =
      -(z ^ 2 / 16) * (2 - lam * (1 - 2 * lam) * z ^ 2) *
        (2 - lam * z ^ 2) * (4 - (1 - 2 * lam) * z ^ 2) := by
  rw [oscStabilityPoly_bababStages]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]; ring

private lemma abs_le_one_iff_sq_sub_one_nonpos (y : ℝ) : |y| ≤ 1 ↔ y ^ 2 - 1 ≤ 0 := by
  rw [← sq_le_one_iff_abs_le_one]; constructor <;> intro h <;> linarith

private lemma omf2_bound_from_factors {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) (R : ℝ) (hR : 0 < R)
    (hneg : ∀ z ∈ Set.Ioo 0 R, ((oscStabilityPoly stages).eval z) ^ 2 - 1 < 0)
    (hpos_right : ∃ δ > 0, ∀ z ∈ Set.Ioo R (R + δ),
      0 < ((oscStabilityPoly stages).eval z) ^ 2 - 1) :
    oscPolyStabilityBound stages = R := by
  have hIcc : ∀ z ∈ Set.Icc 0 R, |(oscStabilityPoly stages).eval z| ≤ 1 := fun z hz ↦ by
    rw [abs_le_one_iff_sq_sub_one_nonpos]
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · rw [← Polynomial.coeff_zero_eq_eval_zero, oscStabilityPoly_coeff_zero]; norm_num
    · rcases eq_or_lt_of_le hz.2 with hzR | hzR
      · rw [hzR]
        have hlim : Filter.Tendsto (fun w ↦ ((oscStabilityPoly stages).eval w) ^ 2 - 1)
            (𝓝[<] R) (𝓝 (((oscStabilityPoly stages).eval R) ^ 2 - 1)) :=
          (((oscStabilityPoly stages).continuous.pow 2).sub
            continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hR] with w hw; exact (hneg w hw).le
      · exact (hneg z ⟨hz0, hzR⟩).le
  have hle : R ≤ oscPolyStabilityBound stages :=
    le_oscPolyStabilityBound_of_forall_Icc hcons hR.le hIcc
  refine le_antisymm ?_ hle
  by_contra hgt; push Not at hgt
  obtain ⟨δ, hδ, hpos⟩ := hpos_right
  let w := R + min δ (oscPolyStabilityBound stages - R) / 2
  have hm : 0 < min δ (oscPolyStabilityBound stages - R) := lt_min hδ (by linarith)
  have hw_Icc : w ∈ Set.Icc 0 (oscPolyStabilityBound stages) :=
    ⟨by dsimp [w]; linarith,
      by dsimp [w]; linarith [min_le_right δ (oscPolyStabilityBound stages - R)]⟩
  have hw_Ioo : w ∈ Set.Ioo R (R + δ) :=
    ⟨by dsimp [w]; linarith,
      by dsimp [w]; linarith [min_le_left δ (oscPolyStabilityBound stages - R)]⟩
  linarith [(abs_le_one_iff_sq_sub_one_nonpos _).mp
    (abs_oscStabilityPoly_le_one_of_mem_Icc hcons hw_Icc), hpos w hw_Ioo]

private lemma omf2_poly_sq_sub_one_neg_of_lt {lam z : ℝ} (hlam : lam < 1 / 4)
    (hz : z ∈ Set.Ioo 0 (2 / Real.sqrt (1 - 2 * lam))) :
    ((oscStabilityPoly (bababStages lam)).eval z) ^ 2 - 1 < 0 := by
  have ha_pos : 0 < 1 - 2 * lam := by linarith
  have hR_sq : (2 / Real.sqrt (1 - 2 * lam)) ^ 2 = 4 / (1 - 2 * lam) := by
    rw [div_pow, Real.sq_sqrt ha_pos.le]; norm_num
  have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos hz.1
  have hz2_lt : z ^ 2 < 4 / (1 - 2 * lam) := by rw [← hR_sq]; nlinarith [hz.1, hz.2]
  have h1 : (1 - 2 * lam) * z ^ 2 < 4 := by rw [mul_comm]; exact (lt_div_iff₀ ha_pos).mp hz2_lt
  have hf1 : 0 < 4 - (1 - 2 * lam) * z ^ 2 := by linarith
  have hf2 : 0 < 2 - lam * z ^ 2 := by
    rcases le_or_gt lam 0 with hlam0 | hlam0
    · nlinarith
    · linarith [show lam * z ^ 2 < (1 - 2 * lam) * z ^ 2 / 2 by nlinarith]
  have hf3 : 0 < 2 - lam * (1 - 2 * lam) * z ^ 2 := by
    rcases le_or_gt lam 0 with hlam0 | hlam0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hlam0 ha_pos.le]
    · linarith [show lam * ((1 - 2 * lam) * z ^ 2) < (1 / 4) * 4 by nlinarith]
  rw [omf2_poly_sq_sub_one_factor]
  exact mul_neg_of_neg_of_pos (by nlinarith [mul_pos hf3 hf2]) hf1

private lemma omf2_poly_sq_sub_one_neg_of_gt {lam z : ℝ} (hlam : 1 / 4 < lam)
    (hz : z ∈ Set.Ioo 0 (2 / Real.sqrt (2 * lam))) :
    ((oscStabilityPoly (bababStages lam)).eval z) ^ 2 - 1 < 0 := by
  have h2l_pos : 0 < 2 * lam := by linarith
  have hl_pos : 0 < lam := by linarith
  have hR_sq : (2 / Real.sqrt (2 * lam)) ^ 2 = 2 / lam := by
    rw [div_pow, Real.sq_sqrt h2l_pos.le]; field_simp [hl_pos.ne']
  have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos hz.1
  have hz2_lt : z ^ 2 < 2 / lam := by rw [← hR_sq]; nlinarith [hz.1, hz.2]
  have h1 : lam * z ^ 2 < 2 := by rw [mul_comm]; exact (lt_div_iff₀ hl_pos).mp hz2_lt
  have hf1 : 0 < 2 - lam * z ^ 2 := by linarith
  have hf2 : 0 < 4 - (1 - 2 * lam) * z ^ 2 := by
    rcases le_or_gt (1 - 2 * lam) 0 with ha | ha
    · nlinarith
    · linarith [show (1 - 2 * lam) * z ^ 2 < 2 * (lam * z ^ 2) by nlinarith]
  have hf3 : 0 < 2 - lam * (1 - 2 * lam) * z ^ 2 := by
    rcases le_or_gt (1 - 2 * lam) 0 with ha | ha
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hl_pos.le ha]
    · linarith [show (1 - 2 * lam) * (lam * z ^ 2) < (1 / 2) * 2 by nlinarith]
  rw [omf2_poly_sq_sub_one_factor]
  exact mul_neg_of_neg_of_pos (by nlinarith [mul_pos hf3 hf1]) hf2

/-- Polynomial stability bound $z^*(\lambda) = 2 / \sqrt{1 - 2\lambda}$ of `BABAB` for
$\lambda < 1/4$. -/
theorem oscPolyStabilityBound_bababStages_of_lt {lam : ℝ} (hlam : lam < 1 / 4) :
    oscPolyStabilityBound (bababStages lam) = 2 / Real.sqrt (1 - 2 * lam) := by
  have ha_pos : 0 < 1 - 2 * lam := by linarith
  set R : ℝ := 2 / Real.sqrt (1 - 2 * lam)
  have hR_pos : 0 < R := div_pos (by norm_num) (Real.sqrt_pos.mpr ha_pos)
  have hR_sq : R ^ 2 = 4 / (1 - 2 * lam) := by
    dsimp [R]; rw [div_pow, Real.sq_sqrt ha_pos.le]; norm_num
  refine omf2_bound_from_factors (bababStages_consistent lam) R hR_pos
    (fun _ hz ↦ omf2_poly_sq_sub_one_neg_of_lt hlam hz) ?_
  have hg1 : 0 < 2 - lam * R ^ 2 := by
    rw [hR_sq, show 2 - lam * (4 / (1 - 2 * lam)) = (2 - 8 * lam) / (1 - 2 * lam) by
      field_simp [ha_pos.ne']; ring]
    exact div_pos (by linarith) ha_pos
  have hg2 : 0 < 2 - lam * (1 - 2 * lam) * R ^ 2 := by
    rw [hR_sq, show 2 - lam * (1 - 2 * lam) * (4 / (1 - 2 * lam)) = 2 - 4 * lam by
      field_simp [ha_pos.ne']]
    linarith
  have hcont : Continuous (fun z : ℝ ↦ (2 - lam * (1 - 2 * lam) * z ^ 2) *
      (2 - lam * z ^ 2)) := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((hcont.tendsto R).eventually (Ioi_mem_nhds (mul_pos hg2 hg1)))
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  rw [omf2_poly_sq_sub_one_factor,
    show -(z ^ 2 / 16) * (2 - lam * (1 - 2 * lam) * z ^ 2) * (2 - lam * z ^ 2) *
      (4 - (1 - 2 * lam) * z ^ 2) =
      (-(z ^ 2 / 16) * (4 - (1 - 2 * lam) * z ^ 2)) *
        ((2 - lam * (1 - 2 * lam) * z ^ 2) * (2 - lam * z ^ 2)) by ring]
  have hz_ball : z ∈ Metric.ball R δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz2_gt : 4 / (1 - 2 * lam) < z ^ 2 := by rw [← hR_sq]; nlinarith [hR_pos, hz.1]
  exact mul_pos (mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_pos (lt_trans hR_pos hz.1)])
    (by linarith [(div_lt_iff₀ ha_pos).mp hz2_gt])) (hδ hz_ball)

/-- Exact linear stability threshold $z_*(\lambda) = 2 / \sqrt{1 - 2\lambda}$ of `BABAB` for
every $\lambda < 1/4$. -/
theorem oscStabilityThreshold_bababStages_of_lt {lam : ℝ} (hlam : lam < 1 / 4) :
    oscStabilityThreshold (bababStages lam) = 2 / Real.sqrt (1 - 2 * lam) := by
  have hbound := oscPolyStabilityBound_bababStages_of_lt hlam
  rw [oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero
      (bababStages_consistent lam) (bababStages_selfAdjoint lam), hbound]
  intro z hz hroot _; rw [hbound] at hz
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one] at hroot
  linarith [omf2_poly_sq_sub_one_neg_of_lt hlam hz]

/-- Polynomial stability bound $z^*(\lambda) = 2 / \sqrt{2\lambda}$ of `BABAB` for
$\lambda > 1/4$. -/
theorem oscPolyStabilityBound_bababStages_of_gt {lam : ℝ} (hlam : 1 / 4 < lam) :
    oscPolyStabilityBound (bababStages lam) = 2 / Real.sqrt (2 * lam) := by
  have h2l_pos : 0 < 2 * lam := by linarith
  set R : ℝ := 2 / Real.sqrt (2 * lam)
  have hR_pos : 0 < R := div_pos (by norm_num) (Real.sqrt_pos.mpr h2l_pos)
  have hR_sq : R ^ 2 = 2 / lam := by
    dsimp [R]; rw [div_pow, Real.sq_sqrt h2l_pos.le]; field_simp [show lam ≠ 0 by linarith]
  refine omf2_bound_from_factors (bababStages_consistent lam) R hR_pos
    (fun _ hz ↦ omf2_poly_sq_sub_one_neg_of_gt hlam hz) ?_
  have hg1 : 0 < 4 - (1 - 2 * lam) * R ^ 2 := by
    rw [hR_sq, show 4 - (1 - 2 * lam) * (2 / lam) = (8 * lam - 2) / lam by
      field_simp [show lam ≠ 0 by linarith]; ring]
    exact div_pos (by linarith) (by linarith)
  have hg2 : 0 < 2 - lam * (1 - 2 * lam) * R ^ 2 := by
    rw [hR_sq, show 2 - lam * (1 - 2 * lam) * (2 / lam) = 4 * lam by
      field_simp [show lam ≠ 0 by linarith]; ring]; linarith
  have hcont : Continuous (fun z : ℝ ↦ (2 - lam * (1 - 2 * lam) * z ^ 2) *
      (4 - (1 - 2 * lam) * z ^ 2)) := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((hcont.tendsto R).eventually (Ioi_mem_nhds (mul_pos hg2 hg1)))
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  rw [omf2_poly_sq_sub_one_factor,
    show -(z ^ 2 / 16) * (2 - lam * (1 - 2 * lam) * z ^ 2) * (2 - lam * z ^ 2) *
      (4 - (1 - 2 * lam) * z ^ 2) =
      (-(z ^ 2 / 16) * (2 - lam * z ^ 2)) *
        ((2 - lam * (1 - 2 * lam) * z ^ 2) * (4 - (1 - 2 * lam) * z ^ 2)) by ring]
  have hz_ball : z ∈ Metric.ball R δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz2_gt : 2 / lam < z ^ 2 := by rw [← hR_sq]; nlinarith [hR_pos, hz.1]
  exact mul_pos (mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_pos (lt_trans hR_pos hz.1)])
    (by linarith [(div_lt_iff₀ (by linarith : 0 < lam)).mp hz2_gt])) (hδ hz_ball)

/-- Exact linear stability threshold $z_*(\lambda) = 2 / \sqrt{2\lambda}$ of `BABAB` for
every $\lambda > 1/4$. -/
theorem oscStabilityThreshold_bababStages_of_gt {lam : ℝ} (hlam : 1 / 4 < lam) :
    oscStabilityThreshold (bababStages lam) = 2 / Real.sqrt (2 * lam) := by
  have hbound := oscPolyStabilityBound_bababStages_of_gt hlam
  rw [oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero
      (bababStages_consistent lam) (bababStages_selfAdjoint lam), hbound]
  intro z hz hroot _; rw [hbound] at hz
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one] at hroot
  linarith [omf2_poly_sq_sub_one_neg_of_gt hlam hz]

/-- Exact linear stability threshold $z_*(1/4) = 4$ of `BABAB` at $\lambda = 1/4$ (double Strang
splitting), via `doubleStrangTriples`. -/
theorem oscStabilityThreshold_bababStages_one_fourth :
    oscStabilityThreshold (bababStages (1 / 4)) = 4 := by
  have hmap : (bababStages (1 / 4)).map ForceGradientStage.toTriple = doubleStrangTriples := by
    rw [bababStages_def, doubleStrangTriples_def]
    simp only [List.map_cons, List.map_nil, ForceGradientStage.toTriple_def]; norm_num
  rw [oscStabilityThreshold_def,
    show oscStabilityMatrix (bababStages (1 / 4)) =
      fun z ↦ stabilityMatrix ((bababStages (1 / 4)).map ForceGradientStage.toTriple) z from
      funext (oscStabilityMatrix_def _), hmap]
  exact stabilityThreshold_doubleStrangTriples

/-- Exact linear stability threshold of `ABABA` equals that of `BABAB` for every
$\lambda \in \mathbb{R}$. -/
theorem oscStabilityThreshold_ababaStages_eq (lam : ℝ) :
    oscStabilityThreshold (ababaStages lam) = oscStabilityThreshold (bababStages lam) := by
  have hpoly : oscStabilityPoly (ababaStages lam) = oscStabilityPoly (bababStages lam) := by
    rw [oscStabilityPoly_ababaStages, oscStabilityPoly_bababStages]
  have hbound : oscPolyStabilityBound (ababaStages lam) =
      oscPolyStabilityBound (bababStages lam) := by
    rw [oscPolyStabilityBound_def, oscPolyStabilityBound_def, hpoly]
  rcases lt_trichotomy lam (1 / 4) with hlt | rfl | hgt
  · rw [oscStabilityThreshold_bababStages_of_lt hlt,
      oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero
        (ababaStages_consistent lam) (ababaStages_selfAdjoint lam),
      hbound, oscPolyStabilityBound_bababStages_of_lt hlt]
    intro z hz hroot _; rw [hbound, oscPolyStabilityBound_bababStages_of_lt hlt] at hz
    rw [hpoly, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_one] at hroot
    linarith [omf2_poly_sq_sub_one_neg_of_lt hlt hz]
  · have hbd4 : oscPolyStabilityBound (bababStages (1 / 4)) = 4 := by
      rw [oscPolyStabilityBound_def, oscStabilityPoly_bababStages,
        show (1 : Polynomial ℝ) - (1 / 2 : ℝ) • Polynomial.X ^ 2 +
          ((1 / 4 : ℝ) * (1 - 2 * (1 / 4)) / 4) • Polynomial.X ^ 4 =
          stabilityPoly doubleStrangTriples by rw [stabilityPoly_doubleStrangTriples]; norm_num]
      exact polyStabilityBound_doubleStrangTriples
    rw [oscStabilityThreshold_bababStages_one_fourth,
      oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero
        (ababaStages_consistent (1 / 4)) (ababaStages_selfAdjoint (1 / 4)), hbound, hbd4]
    intro z hz hroot _; rw [hbound, hbd4] at hz
    rw [hpoly, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_one, omf2_poly_sq_sub_one_factor,
      show -(z ^ 2 / 16) * (2 - (1 / 4 : ℝ) * (1 - 2 * (1 / 4)) * z ^ 2) *
        (2 - (1 / 4 : ℝ) * z ^ 2) * (4 - (1 - 2 * (1 / 4)) * z ^ 2) =
        -(z ^ 2 / 1024) * (16 - z ^ 2) * (8 - z ^ 2) ^ 2 by ring] at hroot
    have hz2_lt16 : 0 < 16 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos hz.1
    have hz8 : z ^ 2 = 8 := by
      by_contra hne
      have hprod_pos : 0 < (z ^ 2 / 1024) * (16 - z ^ 2) * (8 - z ^ 2) ^ 2 :=
        mul_pos (mul_pos (by positivity) hz2_lt16)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
      linarith
    constructor
    · rw [oscStabilityMatrix_apply, oscStabilityMatrixPoly_ababaStages]
      simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, Polynomial.eval_add,
        Polynomial.eval_neg, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X,
        smul_eq_mul]
      calc -z + (1 - 2 * (1 / 4)) / 4 * z ^ 3 = z * (-1 + z ^ 2 / 8) := by ring
        _ = 0 := by rw [hz8]; ring
    · rw [oscStabilityMatrix_apply, oscStabilityMatrixPoly_ababaStages]
      simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X,
        smul_eq_mul]
      calc z - 1 / 4 * (1 - 1 / 4) * z ^ 3 + (1 / 4) ^ 2 * (1 - 2 * (1 / 4)) / 4 * z ^ 5
          = z * (1 - 3 / 16 * z ^ 2 + 1 / 128 * (z ^ 2) ^ 2) := by ring
        _ = 0 := by rw [hz8]; ring
  · rw [oscStabilityThreshold_bababStages_of_gt hgt,
      oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero
        (ababaStages_consistent lam) (ababaStages_selfAdjoint lam),
      hbound, oscPolyStabilityBound_bababStages_of_gt hgt]
    intro z hz hroot _; rw [hbound, oscPolyStabilityBound_bababStages_of_gt hgt] at hz
    rw [hpoly, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_one] at hroot
    linarith [omf2_poly_sq_sub_one_neg_of_gt hgt hz]

/-- Literal printed piecewise formula for the relative stability threshold of `BABAB` / `ABABA`
in Eq. (30) (with numerator $1$ instead of $2$ in the $\lambda = 0$ branch). -/
noncomputable def effStabOMF2Paper (lam : ℝ) : ℝ :=
  if lam = 0 then 1 / Real.sqrt (1 - 2 * lam)
  else if lam = 1 / 4 then 2
  else if lam = 1 / 2 then 2 / Real.sqrt (2 * lam)
  else if lam < 1 / 4 then 1 / Real.sqrt (1 - 2 * lam)
  else 1 / Real.sqrt (2 * lam)

theorem effStabOMF2Paper_def : effStabOMF2Paper = fun lam : ℝ ↦
    if lam = 0 then 1 / Real.sqrt (1 - 2 * lam)
    else if lam = 1 / 4 then 2
    else if lam = 1 / 2 then 2 / Real.sqrt (2 * lam)
    else if lam < 1 / 4 then 1 / Real.sqrt (1 - 2 * lam)
    else 1 / Real.sqrt (2 * lam) := by rfl

@[simp, grind =] theorem effStabOMF2Paper_apply (lam : ℝ) : effStabOMF2Paper lam =
    if lam = 0 then 1 / Real.sqrt (1 - 2 * lam)
    else if lam = 1 / 4 then 2
    else if lam = 1 / 2 then 2 / Real.sqrt (2 * lam)
    else if lam < 1 / 4 then 1 / Real.sqrt (1 - 2 * lam)
    else 1 / Real.sqrt (2 * lam) := by rfl

/-- Corrected relative stability threshold $\mathrm{Eff}_{\mathtt{stab}}(\lambda)$ of `BABAB` /
`ABABA`, accounting for the single-force-evaluation reduction ($n_f = 1$) at
$\lambda \in \{0, 1/2\}$ and double-Strang threshold $z_* = 4$ ($n_f = 2$) at $\lambda = 1/4$. -/
noncomputable def effStabOMF2 (lam : ℝ) : ℝ :=
  if lam = 0 then 2 / Real.sqrt (1 - 2 * lam)
  else if lam = 1 / 4 then 2
  else if lam = 1 / 2 then 2 / Real.sqrt (2 * lam)
  else if lam < 1 / 4 then 1 / Real.sqrt (1 - 2 * lam)
  else 1 / Real.sqrt (2 * lam)

theorem effStabOMF2_def : effStabOMF2 = fun lam : ℝ ↦
    if lam = 0 then 2 / Real.sqrt (1 - 2 * lam)
    else if lam = 1 / 4 then 2
    else if lam = 1 / 2 then 2 / Real.sqrt (2 * lam)
    else if lam < 1 / 4 then 1 / Real.sqrt (1 - 2 * lam)
    else 1 / Real.sqrt (2 * lam) := by rfl

@[simp, grind =] theorem effStabOMF2_apply (lam : ℝ) : effStabOMF2 lam =
    if lam = 0 then 2 / Real.sqrt (1 - 2 * lam)
    else if lam = 1 / 4 then 2
    else if lam = 1 / 2 then 2 / Real.sqrt (2 * lam)
    else if lam < 1 / 4 then 1 / Real.sqrt (1 - 2 * lam)
    else 1 / Real.sqrt (2 * lam) := by rfl

/-- Discrepancy at $\lambda = 0$: the literal printed piecewise formula yields
$\mathrm{Eff}_{\mathtt{stab}}^{\mathrm{paper}}(0) = 1 \ne 2$, whereas the true single-force
reduction `BABAB(0) = ABA` / `ABABA(0) = BAB` has `effStab z_* 1 0 ξ = 2`. -/
theorem effStabOMF2Paper_zero_eq_one_ne_two :
    effStabOMF2Paper 0 = 1 ∧ effStabOMF2Paper 0 ≠ 2 := by
  rw [effStabOMF2Paper_apply]; norm_num

/-- Exact special-point values $\mathrm{Eff}_{\mathtt{stab}}(\lambda) = 2$ at
$\lambda \in \{0, 1/4, 1/2\}$. -/
theorem effStabOMF2_boundary_values :
    effStabOMF2 0 = 2 ∧ effStabOMF2 (1 / 4) = 2 ∧ effStabOMF2 (1 / 2) = 2 := by
  simp [effStabOMF2_apply]

/-- Agreement of `effStabOMF2 lam` with `effStab (oscStabilityThreshold (bababStages lam)) nf 0 ξ`
using $n_f = 1$ at $\lambda \in \{0, 1/2\}$ and $n_f = 2$ otherwise. -/
theorem effStabOMF2_eq_effStab (lam ξ : ℝ) :
    effStabOMF2 lam =
      effStab (oscStabilityThreshold (bababStages lam))
        (if lam = 0 ∨ lam = 1 / 2 then 1 else 2) 0 ξ := by
  rw [effStabOMF2_apply, effStab_apply]
  rcases eq_or_ne lam 0 with rfl | h0
  · rw [oscStabilityThreshold_bababStages_of_lt (by norm_num)]; norm_num
  · rcases eq_or_ne lam (1 / 4) with rfl | h14
    · rw [oscStabilityThreshold_bababStages_one_fourth]; norm_num
    · rcases eq_or_ne lam (1 / 2) with rfl | h12
      · rw [oscStabilityThreshold_bababStages_of_gt (by norm_num)]; norm_num
      · simp only [h0, h14, h12, or_self, ↓reduceIte, Nat.cast_ofNat, Nat.cast_zero, mul_zero,
          add_zero]
        rcases lt_or_gt_of_ne h14 with hlt | hgt
        · simp only [hlt, ↓reduceIte, oscStabilityThreshold_bababStages_of_lt hlt]; ring
        · simp only [not_lt.mpr hgt.le, ↓reduceIte, oscStabilityThreshold_bababStages_of_gt hgt]
          ring

/-- Closed-form Cardano minimum-error coefficient
$\lambda_{\mathtt{err}} = \frac{1}{2} - \frac{(2\sqrt{326} + 36)^{1/3}}{12} +
\frac{1}{6(2\sqrt{326} + 36)^{1/3}}$ for `BABAB` and `ABABA` (Eq. (31)). -/
noncomputable def omf2LambdaErr : ℝ :=
  1 / 2 - (2 * Real.sqrt 326 + 36) ^ (1 / 3 : ℝ) / 12 +
    1 / (6 * (2 * Real.sqrt 326 + 36) ^ (1 / 3 : ℝ))
theorem omf2LambdaErr_def : omf2LambdaErr =
    1 / 2 - (2 * Real.sqrt 326 + 36) ^ (1 / 3 : ℝ) / 12 +
      1 / (6 * (2 * Real.sqrt 326 + 36) ^ (1 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem omf2LambdaErr_eq : omf2LambdaErr =
    1 / 2 - (2 * Real.sqrt 326 + 36) ^ (1 / 3 : ℝ) / 12 +
      1 / (6 * (2 * Real.sqrt 326 + 36) ^ (1 / 3 : ℝ)) := by rfl

private lemma omf2LambdaErr_depressed_cubic :
    24 * (1 / 2 - omf2LambdaErr) ^ 3 + (1 / 2 - omf2LambdaErr) - 1 = 0 := by
  set B : ℝ := 2 * Real.sqrt 326 + 36
  have hB_pos : 0 < B := by dsimp [B]; positivity
  set s : ℝ := B ^ (1 / 3 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hB_pos _
  have hs_cube : s ^ 3 = B := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; norm_num
  have hB_sq : (B - 36) ^ 2 = 1304 := by
    dsimp [B]
    rw [show 2 * Real.sqrt 326 + 36 - 36 = 2 * Real.sqrt 326 by ring, mul_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hB_rel : B ^ 2 - 72 * B - 8 = 0 := by linarith
  have hu : 1 / 2 - omf2LambdaErr = s / 12 - 1 / (6 * s) := by
    rw [omf2LambdaErr_def]; dsimp [s, B]; ring
  have hcalc : 24 * (s / 12 - 1 / (6 * s)) ^ 3 + (s / 12 - 1 / (6 * s)) - 1 =
      ((s ^ 3) ^ 2 - 72 * s ^ 3 - 8) / (72 * s ^ 3) := by field_simp [hs_pos.ne']; ring
  rw [hu, hcalc, hs_cube, hB_rel, zero_div]

private lemma strictMono_omf2_depressed_cubic : StrictMono (fun t : ℝ ↦ 24 * t ^ 3 + t - 1) :=
  fun a b hab ↦ by
    have hdiff : (24 * b ^ 3 + b - 1) - (24 * a ^ 3 + a - 1) =
        (b - a) * (24 * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) + 1) := by ring
    have hq : 0 < 24 * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) + 1 := by positivity
    linarith [mul_pos (sub_pos.mpr hab) hq]

/-- Strict interior location $\lambda_{\mathtt{err}} \in (0, 1/4)$. -/
theorem omf2LambdaErr_mem_Ioo : omf2LambdaErr ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
  set u := 1 / 2 - omf2LambdaErr
  have hcub : 24 * u ^ 3 + u - 1 = 0 := omf2LambdaErr_depressed_cubic
  have hu_gt : 1 / 4 < u := by
    by_contra hle; push Not at hle
    have := strictMono_omf2_depressed_cubic.monotone hle; norm_num [hcub] at this
  have hu_lt : u < 1 / 2 := by
    by_contra hge; push Not at hge
    have := strictMono_omf2_depressed_cubic.monotone hge; norm_num [hcub] at this
  exact ⟨by dsimp [u] at hu_lt; linarith, by dsimp [u] at hu_gt; linarith⟩

/-- Strict global minimality of `omf2ErrorQuartic` at $\lambda_{\mathtt{err}}$ on $\mathbb{R}$,
via exact Taylor factorization around $\lambda_{\mathtt{err}}$. -/
theorem omf2ErrorQuartic_gt_at_omf2LambdaErr {lam : ℝ} (hne : lam ≠ omf2LambdaErr) :
    omf2ErrorQuartic omf2LambdaErr < omf2ErrorQuartic lam := by
  set l₀ := omf2LambdaErr; set u := 1 / 2 - l₀; set d := lam - l₀
  have hcub : 24 * u ^ 3 + u - 1 = 0 := omf2LambdaErr_depressed_cubic
  have hdiff : omf2ErrorQuartic lam - omf2ErrorQuartic l₀ =
      d ^ 2 * (144 * (d - 2 * u) ^ 2 + 288 * u ^ 2 + 12) -
        24 * d * (24 * u ^ 3 + u - 1) := by
    rw [omf2ErrorQuartic_apply, omf2ErrorQuartic_apply,
      show lam = 1 / 2 - u + d by dsimp [d, u]; ring,
      show l₀ = 1 / 2 - u by dsimp [u]; ring]; ring
  rw [hcub, mul_zero, sub_zero] at hdiff
  have hq : 0 < 144 * (d - 2 * u) ^ 2 + 288 * u ^ 2 + 12 := by positivity
  linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hq]

/-- Strict global maximality of `effErrOMF2` at $\lambda_{\mathtt{err}}$ on $\mathbb{R}$. -/
theorem effErrOMF2_lt_at_omf2LambdaErr {lam : ℝ} (hne : lam ≠ omf2LambdaErr) :
    effErrOMF2 lam < effErrOMF2 omf2LambdaErr := by
  rw [effErrOMF2_apply, effErrOMF2_apply]
  exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (omf2ErrorQuartic_pos _))
    (Real.sqrt_lt_sqrt (omf2ErrorQuartic_pos _).le (omf2ErrorQuartic_gt_at_omf2LambdaErr hne))

private lemma hasDerivAt_omf2ErrorQuartic (x : ℝ) :
    HasDerivAt omf2ErrorQuartic (-24 * (24 * (1 / 2 - x) ^ 3 + (1 / 2 - x) - 1)) x := by
  have hfn : omf2ErrorQuartic = fun y : ℝ ↦
      ((144 * y ^ 4 - 288 * y ^ 3) + 228 * y ^ 2 - 60 * y) + 5 := by
    funext y; rw [omf2ErrorQuartic_def]
  rw [hfn]
  refine (((((hasDerivAt_pow 4 x).const_mul 144).sub ((hasDerivAt_pow 3 x).const_mul 288)).add
    ((hasDerivAt_pow 2 x).const_mul 228) |>.sub ((hasDerivAt_id x).const_mul 60)).add
    (hasDerivAt_const x 5)).congr_deriv ?_
  ring

/-- Strict monotonicity of `effErrOMF2` on $(-\infty, \lambda_{\mathtt{err}}]$ and strict
antimonotonicity on $[\lambda_{\mathtt{err}}, \infty)$. -/
theorem effErrOMF2_monotone_pieces :
    StrictMonoOn effErrOMF2 (Set.Iic omf2LambdaErr) ∧
      StrictAntiOn effErrOMF2 (Set.Ici omf2LambdaErr) := by
  have hQ_anti : StrictAntiOn omf2ErrorQuartic (Set.Iic omf2LambdaErr) :=
    strictAntiOn_of_deriv_neg (convex_Iic omf2LambdaErr)
      (fun x _ ↦ (hasDerivAt_omf2ErrorQuartic x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Iic] at hx; rw [(hasDerivAt_omf2ErrorQuartic x).deriv]
        have := strictMono_omf2_depressed_cubic (by linarith [Set.mem_Iio.mp hx] :
          1 / 2 - omf2LambdaErr < 1 / 2 - x)
        linarith [omf2LambdaErr_depressed_cubic]
  have hQ_mono : StrictMonoOn omf2ErrorQuartic (Set.Ici omf2LambdaErr) :=
    strictMonoOn_of_deriv_pos (convex_Ici omf2LambdaErr)
      (fun x _ ↦ (hasDerivAt_omf2ErrorQuartic x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hasDerivAt_omf2ErrorQuartic x).deriv]
        have := strictMono_omf2_depressed_cubic (by linarith [Set.mem_Ioi.mp hx] :
          1 / 2 - x < 1 / 2 - omf2LambdaErr)
        linarith [omf2LambdaErr_depressed_cubic]
  exact ⟨fun x hx y hy hxy ↦ by
      rw [effErrOMF2_apply, effErrOMF2_apply]
      exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (omf2ErrorQuartic_pos y))
        (Real.sqrt_lt_sqrt (omf2ErrorQuartic_pos y).le (hQ_anti hx hy hxy)),
    fun x hx y hy hxy ↦ by
      rw [effErrOMF2_apply, effErrOMF2_apply]
      exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (omf2ErrorQuartic_pos x))
        (Real.sqrt_lt_sqrt (omf2ErrorQuartic_pos x).le (hQ_mono hx hy hxy))⟩

private lemma effStabOMF2_lt_two_of_ne {lam : ℝ} (h0 : lam ≠ 0) (h14 : lam ≠ 1 / 4)
    (h12 : lam ≠ 1 / 2) : effStabOMF2 lam < 2 := by
  simp only [effStabOMF2_apply, h0, h14, h12, ↓reduceIte]
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rcases lt_or_gt_of_ne h14 with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hsq : (1 / 2 : ℝ) < Real.sqrt (1 - 2 * lam) := by
      rw [hhalf]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr (by linarith)
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hsq : (1 / 2 : ℝ) < Real.sqrt (2 * lam) := by
      rw [hhalf]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr (by linarith)

private lemma effStabOMF2_strictMono_Ioo_left {x y : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hy : y < 1 / 4) (hxy : x < y) : effStabOMF2 x < effStabOMF2 y := by
  have hx14 : x < 1 / 4 := lt_trans hxy hy
  simp only [effStabOMF2_apply, hx0, hx14.ne, show x ≠ 1 / 2 by linarith, hx14, hy0, hy.ne,
    show y ≠ 1 / 2 by linarith, hy, ↓reduceIte]
  exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_lt_sqrt (by linarith) (by linarith))

private lemma effStabOMF2_symm_le_quarter {lam : ℝ} (hlam : 1 / 4 < lam) (h12 : lam ≠ 1 / 2) :
    effStabOMF2 lam < effStabOMF2 (1 / 4) := by
  rw [effStabOMF2_boundary_values.2.1]
  exact effStabOMF2_lt_two_of_ne (by linarith) hlam.ne' h12

/-- Exact Pareto frontier characterization of `BABAB` and `ABABA` on the two-force-evaluation
locus $\mathbb{R} \setminus \{0, 1/2\}$: the set of Pareto non-dominated parameters for
$(\mathrm{Eff}_{\mathtt{err}}^{(2)}, \mathrm{Eff}_{\mathtt{stab}})$ is precisely the closed
interval $[\lambda_{\mathtt{err}}, 1/4]$. -/
theorem paretoNonDominated_omf2_twoForce_eq_Icc :
    { lam : ℝ | IsParetoNonDominated ({ x : ℝ | x ≠ 0 ∧ x ≠ 1 / 2 })
        effErrOMF2 effStabOMF2 lam } = Set.Icc omf2LambdaErr (1 / 4) := by
  obtain ⟨hl_pos, hl_lt⟩ := omf2LambdaErr_mem_Ioo
  obtain ⟨_, hErr_anti⟩ := effErrOMF2_monotone_pieces
  ext lam
  change IsParetoNonDominated ({ x : ℝ | x ≠ 0 ∧ x ≠ 1 / 2 }) effErrOMF2 effStabOMF2 lam ↔
    omf2LambdaErr ≤ lam ∧ lam ≤ 1 / 4
  constructor
  · rintro ⟨hmem, hnd⟩
    have hmem' : lam ≠ 0 ∧ lam ≠ 1 / 2 := hmem
    constructor
    · by_contra hlt; push Not at hlt
      exact hnd omf2LambdaErr ⟨hl_pos.ne', by linarith⟩
        ⟨⟨(effErrOMF2_lt_at_omf2LambdaErr hlt.ne).le,
          (effStabOMF2_strictMono_Ioo_left hmem'.1 hl_pos.ne' hl_lt hlt).le⟩,
          Or.inl (effErrOMF2_lt_at_omf2LambdaErr hlt.ne)⟩
    · by_contra hgt; push Not at hgt
      exact hnd (1 / 4) ⟨by norm_num, by norm_num⟩
        ⟨⟨(hErr_anti hl_lt.le (hl_lt.le.trans hgt.le) hgt).le,
          (effStabOMF2_symm_le_quarter hgt hmem'.2).le⟩,
          Or.inr (effStabOMF2_symm_le_quarter hgt hmem'.2)⟩
  · rintro ⟨hl_le, h_le14⟩
    refine ⟨⟨by linarith, by linarith⟩, fun y hy hdom ↦ ?_⟩
    have hy' : y ≠ 0 ∧ y ≠ 1 / 2 := hy
    rw [paretoDominates_iff] at hdom
    rcases eq_or_ne y lam with rfl | hne
    · rcases hdom.2 with h | h <;> exact lt_irrefl _ h
    · rcases eq_or_lt_of_le h_le14 with rfl | hlam_lt
      · have hstab_lt : effStabOMF2 y < effStabOMF2 (1 / 4) := by
          rw [effStabOMF2_boundary_values.2.1]; exact effStabOMF2_lt_two_of_ne hy'.1 hne hy'.2
        linarith [hdom.1.2]
      · rcases lt_or_gt_of_ne hne with hy_lt | hy_gt
        · linarith [effStabOMF2_strictMono_Ioo_left hy'.1 (by linarith) hlam_lt hy_lt, hdom.1.2]
        · linarith [hErr_anti hl_le (le_trans hl_le hy_gt.le) hy_gt, hdom.1.1]

/-- Global Pareto frontier on all of $\mathbb{R}$ (including $\lambda \in \{0, 1/2\}$): since
$P(0) = P(1/2) = 5 > 5/4 = P(1/4)$ and $\mathrm{Eff}_{\mathtt{stab}}(0) =
\mathrm{Eff}_{\mathtt{stab}}(1/4) = \mathrm{Eff}_{\mathtt{stab}}(1/2) = 2$, the parameter
$\lambda = 1/4$ strictly Pareto-dominates both $\lambda = 0$ and $\lambda = 1/2$ under the
two-force error efficiency `effErrOMF2`, so the non-dominated set on $\mathbb{R}$ is still
$[\lambda_{\mathtt{err}}, 1/4]$. -/
theorem paretoNonDominated_omf2_univ_eq_Icc :
    { lam : ℝ | IsParetoNonDominated Set.univ effErrOMF2 effStabOMF2 lam } =
      Set.Icc omf2LambdaErr (1 / 4) := by
  have hend : ∀ y : ℝ, (y = 0 ∨ y = 1 / 2) →
      effErrOMF2 y < effErrOMF2 (1 / 4) ∧ effStabOMF2 y = effStabOMF2 (1 / 4) := by
    rintro y (rfl | rfl)
    · refine ⟨?_, by rw [effStabOMF2_boundary_values.1, effStabOMF2_boundary_values.2.1]⟩
      rw [effErrOMF2_apply, effErrOMF2_apply]
      exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (omf2ErrorQuartic_pos _))
        (Real.sqrt_lt_sqrt (omf2ErrorQuartic_pos _).le
          (by rw [omf2ErrorQuartic_apply, omf2ErrorQuartic_apply]; norm_num))
    · refine ⟨?_, by rw [effStabOMF2_boundary_values.2.2, effStabOMF2_boundary_values.2.1]⟩
      rw [effErrOMF2_apply, effErrOMF2_apply]
      exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (omf2ErrorQuartic_pos _))
        (Real.sqrt_lt_sqrt (omf2ErrorQuartic_pos _).le
          (by rw [omf2ErrorQuartic_apply, omf2ErrorQuartic_apply]; norm_num))
  ext lam
  change IsParetoNonDominated Set.univ effErrOMF2 effStabOMF2 lam ↔
    lam ∈ Set.Icc omf2LambdaErr (1 / 4)
  constructor
  · rintro ⟨_, hnd⟩
    have hne : lam ≠ 0 ∧ lam ≠ 1 / 2 :=
      ⟨fun h ↦ by
        obtain ⟨he, hs⟩ := hend lam (Or.inl h)
        exact hnd (1 / 4) trivial ⟨⟨he.le, hs.le⟩, Or.inl he⟩,
       fun h ↦ by
        obtain ⟨he, hs⟩ := hend lam (Or.inr h)
        exact hnd (1 / 4) trivial ⟨⟨he.le, hs.le⟩, Or.inl he⟩⟩
    have hmem : lam ∈ { x : ℝ | IsParetoNonDominated ({ z : ℝ | z ≠ 0 ∧ z ≠ 1 / 2 })
        effErrOMF2 effStabOMF2 x } := ⟨hne, fun y _ ↦ hnd y trivial⟩
    rwa [paretoNonDominated_omf2_twoForce_eq_Icc] at hmem
  · intro hIcc
    have htwo : IsParetoNonDominated ({ z : ℝ | z ≠ 0 ∧ z ≠ 1 / 2 })
        effErrOMF2 effStabOMF2 lam := by
      have : lam ∈ Set.Icc omf2LambdaErr (1 / 4) := hIcc
      rwa [← paretoNonDominated_omf2_twoForce_eq_Icc] at this
    refine ⟨trivial, fun y _ hdom ↦ ?_⟩
    by_cases hy : y = 0 ∨ y = 1 / 2
    · obtain ⟨he, hs⟩ := hend y hy
      rw [paretoDominates_iff] at hdom
      exact htwo.2 (1 / 4) ⟨by norm_num, by norm_num⟩
        ⟨⟨hdom.1.1.trans he.le, hdom.1.2.trans hs.le⟩, Or.inl (hdom.1.1.trans_lt he)⟩
    · push Not at hy; exact htwo.2 y hy hdom

/-- Numerical stability-threshold ratio
$z_*(\lambda_{\mathrm{stab}}) / z_*(\lambda_{\mathrm{err}}) = 4 / z_*(\lambda_{\mathrm{err}})
\in (1.56, 1.57)$ for `BABAB` / `ABABA` (Section 5.3, `numerical_tests.tex:132`). -/
theorem omf2_stab_ratio_bounds :
    (156 / 100 : ℝ) < 4 / oscStabilityThreshold (bababStages omf2LambdaErr) ∧
      4 / oscStabilityThreshold (bababStages omf2LambdaErr) < (157 / 100 : ℝ) := by
  have hlt : omf2LambdaErr < 1 / 4 := omf2LambdaErr_mem_Ioo.2
  rw [oscStabilityThreshold_bababStages_of_lt hlt]
  set u : ℝ := 1 / 2 - omf2LambdaErr
  have hcub : 24 * u ^ 3 + u - 1 = 0 := omf2LambdaErr_depressed_cubic
  have hu_gt : (305 / 1000 : ℝ) < u := by
    by_contra hle; push Not at hle
    have := strictMono_omf2_depressed_cubic.monotone hle
    norm_num [hcub] at this
  have hu_lt : u < (308 / 1000 : ℝ) := by
    by_contra hge; push Not at hge
    have := strictMono_omf2_depressed_cubic.monotone hge
    norm_num [hcub] at this
  have h1m2 : 1 - 2 * omf2LambdaErr = 2 * u := by dsimp [u]; ring
  have h1m2_pos : 0 < 1 - 2 * omf2LambdaErr := by linarith
  have hsqrt_lo : (78 / 100 : ℝ) < Real.sqrt (1 - 2 * omf2LambdaErr) := by
    rw [show (78 / 100 : ℝ) = Real.sqrt ((78 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by rw [h1m2]; linarith)
  have hsqrt_hi : Real.sqrt (1 - 2 * omf2LambdaErr) < (785 / 1000 : ℝ) := by
    rw [show (785 / 1000 : ℝ) = Real.sqrt ((785 / 1000 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt h1m2_pos.le (by rw [h1m2]; linarith)
  have hratio : 4 / (2 / Real.sqrt (1 - 2 * omf2LambdaErr)) =
      2 * Real.sqrt (1 - 2 * omf2LambdaErr) := by
    rw [div_div_eq_mul_div, mul_comm 4, mul_div_assoc]; norm_num; ring
  rw [hratio]
  exact ⟨by linarith, by linarith⟩

end SecondOrderClassification

end Papers.arxiv_2506_08813
