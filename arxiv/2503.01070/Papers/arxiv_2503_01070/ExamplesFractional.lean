module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01070.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Section 3 Pseudo-Convex Minimization and Fractional Programming Examples

Formalization of Section 3 of
Chorobura, Necoara, and Pesquet (`arXiv:2503.01070v1`) on real inner product and Hilbert spaces,
proved under standard Lean axioms:

1. **General constrained pseudo-convex minimization**: first-order variational inequality and
   zero-set equivalence to global minimization (`mem_zeroSet_threeOpSum_convexNormalCone_iff_vi`,
   `isMinOn_iff_variational_ineq_of_isPseudoConvexWithGradOn`,
   `mem_zeroSet_threeOpSum_convexNormalCone_iff_isMinOn`), Karamardian–Schaible set-valued
   pseudo-monotonicity of $\nabla f + N_D$, normal-cone resolvent growth with $\zeta = 1$, and
   `IsAFBFStandingSplitting` whenever $\nabla f$ satisfies `IsGeneralizedLipschitzOn`.
2. **Fractional programming objectives, gradients, reduction, and pseudo-convexity**:
   halfspace domain `fracHalfspace`, quadratic-over-linear objective `quadFracObj` and gradient
   `quadFracGrad`, linear-plus-linear-fractional objective `linFracObj` and gradient
   `linFracGrad`, the rank-two symmetric operator `rankTwoSymOp` reduction, pseudo-convexity of
   `quadFracObj` for symmetric positive semidefinite operators, and pseudo-convexity of
   `linFracObj` under both parallel-linear and proportional-numerator conditions.
3. **Discrepancy 1 counterexample and repaired linear-fractional generalized Lipschitz bound**:
   explicit refutation of the source linear-fractional modulus `linFracPaperModA` on
   `EuclideanSpace ℝ (Fin 2)` (`linFracPaperModA_counterexample`), together with the repaired
   modulus `linFracModA` replacing $|\langle d, h \rangle|$ by $\|d\| \|h\|$, Hessian mean-value
   proof of `IsGeneralizedLipschitzOn`, and `IsAFBFStandingSplitting`.
4. **Quadratic-over-linear generalized Lipschitz bound and non-vacuity**:
   the Hessian operator `quadFracHess`, operator-norm bound, mean-value estimate,
   `IsGeneralizedLipschitzOn` with $(\mu, \theta, \beta) = (2, 4, 6)$ and moduli `quadFracModA`,
   `quadFracModB`, `quadFracModC`, `IsAFBFStandingSplitting`, and a nontrivial concrete minimizer
   witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Constrained pseudo-convex splitting**: `mem_zeroSet_threeOpSum_convexNormalCone_iff_vi`,
  `isMinOn_iff_variational_ineq_of_isPseudoConvexWithGradOn`,
  `mem_zeroSet_threeOpSum_convexNormalCone_iff_isMinOn`,
  `isSetPseudoMonotone_threeOpSum_grad_convexNormalCone`,
  `isAFBFStandingSplitting_pseudoConvex`.
- **Fractional objectives & pseudo-convexity**: `fracHalfspace`, `fracHalfspace_nonempty`,
  `isClosed_fracHalfspace`, `convex_fracHalfspace`, `quadFracObj`, `quadFracGrad`,
  `continuousOn_quadFracGrad`, `hasFDerivAt_quadFracObj`, `linFracObj`, `linFracGrad`,
  `continuousOn_linFracGrad`, `hasFDerivAt_linFracObj`, `rankTwoSymOp`,
  `isSymmetric_rankTwoSymOp`, `quadFracObj_rankTwoSymOp_eq_linFracObj`,
  `quadFracGrad_rankTwoSymOp_eq_linFracGrad`, `isPseudoConvexWithGradOn_quadFracObj_posSet`,
  `isPseudoConvexWithGradOn_quadFracObj`, `isPseudoConvexWithGradOn_linFracObj_smul_left`,
  `isPseudoConvexWithGradOn_linFracObj_smul_left_halfspace`,
  `isPseudoConvexWithGradOn_linFracObj_smul_right`,
  `isPseudoConvexWithGradOn_linFracObj_smul_right_halfspace`.
- **Linear-fractional discrepancy & repaired bound**: `linFracPaperModA`, `linFracModA`,
  `linFracModB`, `linFracPaperModA_counterexample`, `linFracHess`, `hasFDerivAt_linFracGrad`,
  `norm_linFracHess_le`, `isGeneralizedLipschitzOn_linFracGrad`,
  `isAFBFStandingSplitting_linFrac_smul_left`, `isAFBFStandingSplitting_linFrac_smul_right`.
- **Quadratic-fractional bound & non-vacuity**: `quadFracModA`, `quadFracModB`, `quadFracModC`,
  `quadFracHess`, `hasFDerivAt_quadFracGrad`, `norm_quadFracHess_le`, `norm_quadFracGrad_sub_le`,
  `isGeneralizedLipschitzOn_quadFracGrad`, `isAFBFStandingSplitting_quadFrac`,
  `exists_nontrivial_quadFrac_afbfStandingSplitting`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
- Example 3, Eq. (26)–(33) (lines 675–782): constrained pseudo-convex optimality
  equivalences and standing splitting assumptions.
- Eq. (29)–(30) (lines 706–724): `fracHalfspace`, `quadFracObj`,
  `quadFracGrad`, `linFracObj`, `linFracGrad`, `rankTwoSymOp` reduction, and pseudo-convexity
  criteria.
- Linear-fractional Hessian and modulus estimate (lines 789–811): `linFracPaperModA`,
  `linFracPaperModA_counterexample`, `linFracModA`, `linFracModB`, `linFracHess`,
  `isGeneralizedLipschitzOn_linFracGrad`.
- Eq. (34)–(36) (lines 812–871): `quadFracModA`,
  `quadFracModB`, `quadFracModC`, `quadFracHess`, `norm_quadFracHess_le`,
  `norm_quadFracGrad_sub_le`, `isGeneralizedLipschitzOn_quadFracGrad`,
  `isAFBFStandingSplitting_quadFrac`.

## Formalization Notes

- **Linear-fractional generalized Lipschitz modulus (`MOR_feb25_vers1.tex`, lines 803–810,
  `arXiv:2503.01070v1`)**: In the operator norm estimate for the linear-fractional Hessian
  `linFracHess`, the rank-two term $\|d h^\top + h d^\top\|$ is bounded by $2 |\langle d, h
  \rangle|$ instead of $2 \|d\| \|h\|$, leading to `linFracPaperModA` with $|\langle d, h
  \rangle|$ in place of $\|d\| \|h\|$. Whenever $d \perp h$ with $d \neq 0$ and $h \neq 0$ (for
  example $d = !₂[1, 0]$, $h = !₂[0, 1]$, $r = 0$, $d_0 = 1$, $h_0 = 0$ at $z_1 = 0$ and $z_2 =
  !₂[1/4, 0]$), the stated inequality fails (`linFracPaperModA_counterexample`). Replacing
  $|\langle d, h \rangle|$ by $\|d\| \|h\|$ (`linFracModA`) restores the generalized Lipschitz
  bound (`isGeneralizedLipschitzOn_linFracGrad`).
-/

public section

namespace Papers.arxiv_2503_01070

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Private Calculus and Norm Helpers -/

section PrivateFractionalHelpers

private lemma norm_sub_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z₁ z₂ w : E} (hw : w ∈ segment ℝ z₁ z₂) : ‖w - z₁‖ ≤ ‖z₁ - z₂‖ := by
  rw [segment_eq_image'] at hw
  obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hw
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀, norm_sub_rev z₂ z₁]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₁

private lemma sq_add_two_le (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma sq_add_three_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma hasFDerivAt_div_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g l : H → ℝ} {g' l' x : H} (hg : HasFDerivAt g (innerSL ℝ g') x)
    (hl : HasFDerivAt l (innerSL ℝ l') x) (hlx : l x ≠ 0) :
    HasFDerivAt (fun y ↦ g y / l y) (innerSL ℝ ((l x ^ 2)⁻¹ • (l x • g' - g x • l'))) x := by
  simp_rw [div_eq_mul_inv]
  refine (hg.fun_mul ((hasDerivAt_inv hlx).comp_hasFDerivAt x hl)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, Function.comp_apply, innerSL_apply_apply,
    real_inner_smul_left, inner_sub_left, smul_eq_mul]
  field_simp [hlx]
  ring

private lemma hasFDerivAt_inv_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : H → ℝ} {c' : H →L[ℝ] ℝ} {x : H} (hc : HasFDerivAt c c' x) (hcx : c x ≠ 0) :
    HasFDerivAt (fun y ↦ (c y ^ 2)⁻¹) ((-2 * (c x ^ 3)⁻¹) • c') x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * c x) (c x) := by
    simpa using hasDerivAt_pow 2 (c x)
  have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * c x) / (c x ^ 2) ^ 2) (c x) :=
    hsq.inv (pow_ne_zero 2 hcx)
  have hEq : -(2 * c x) / (c x ^ 2) ^ 2 = -2 * (c x ^ 3)⁻¹ := by
    field_simp [hcx]
  rw [hEq] at hinv
  exact (hinv.comp_hasFDerivAt x hc).congr_fderiv (by ext v; simp [smul_eq_mul])

private lemma hasFDerivAt_quadForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : H →L[ℝ] H} (hQ : Q.IsSymmetric) (x : H) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ) (innerSL ℝ (Q x)) x := by
  have hinner := (hasFDerivAt_id x).inner ℝ Q.hasFDerivAt
  refine (hinner.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul, innerSL_apply_apply]
  have h1 : ⟪x, Q v⟫_ℝ = ⟪Q x, v⟫_ℝ := (hQ x v).symm
  rw [h1, real_inner_comm (Q x) v]
  ring

private lemma norm_smulRight_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖(innerSL ℝ u).smulRight v‖ = ‖u‖ * ‖v‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]

private lemma inv_convex_comb_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) : (a * u + b * v)⁻¹ ≤ a * u⁻¹ + b * v⁻¹ := by
  have huv_pos : 0 < a * u + b * v := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hv
    · linarith [mul_pos ha_pos hu, mul_nonneg hb hv.le]
  rw [← sub_nonneg]
  have hid : a * u⁻¹ + b * v⁻¹ - (a * u + b * v)⁻¹ =
      (a * b * (u - v) ^ 2) / (u * v * (a * u + b * v)) := by
    field_simp [hu.ne', hv.ne', huv_pos.ne']
    rw [← one_mul (u * v), ← one_pow 2, ← hab]
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hu.le hv.le) huv_pos.le)

private lemma convex_posAffine {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d : H) (d₀ : ℝ) : Convex ℝ {x : H | 0 < ⟪d, x⟫_ℝ + d₀} := by
  intro x hx y hy a b ha hb hab
  change 0 < ⟪d, a • x + b • y⟫_ℝ + d₀
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hsplit : a * ⟪d, x⟫_ℝ + b * ⟪d, y⟫_ℝ + d₀ =
      a * (⟪d, x⟫_ℝ + d₀) + b * (⟪d, y⟫_ℝ + d₀) := by
    have ha_sub : a = 1 - b := by linarith
    rw [ha_sub]; ring
  rw [hsplit]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy
  · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]

end PrivateFractionalHelpers

/-! ### General Constrained Pseudo-Convex Minimization -/

section GeneralPseudoConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of zeros of $A + 0 + N_D$: $\bar{x} \in \mathrm{zer}(A + N_D)$ if and only if
$\bar{x} \in D$ and the Stampacchia variational inequality
$\langle A(\bar{x}), w - \bar{x} \rangle \ge 0$ holds for all $w \in D$. -/
theorem mem_zeroSet_threeOpSum_convexNormalCone_iff_vi {D : Set H} {A : H → H} {barX : H} :
    barX ∈ zeroSet (threeOpSum A 0 (VariationalAnalysis.convexNormalCone D)) ↔
      barX ∈ D ∧ ∀ w ∈ D, 0 ≤ ⟪A barX, w - barX⟫_ℝ := by
  rw [mem_zeroSet_threeOpSum_iff, Pi.zero_apply, add_zero,
    VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [inner_neg_left, neg_nonpos]

/-- On a convex set $D$, a feasible point $\bar{x} \in D$ globally minimizes a pseudo-convex
function $f$ with gradient `gradF` on $D$ if and only if the first-order variational inequality
$\forall w \in D,\, \langle \mathrm{gradF}(\bar{x}), w - \bar{x} \rangle \ge 0$ holds. -/
theorem isMinOn_iff_variational_ineq_of_isPseudoConvexWithGradOn {D : Set H}
    (hD_conv : Convex ℝ D) {f : H → ℝ} {gradF : H → H}
    (hf : IsPseudoConvexWithGradOn f gradF D) {barX : H} (hbarX : barX ∈ D) :
    IsMinOn f D barX ↔ ∀ w ∈ D, 0 ≤ ⟪gradF barX, w - barX⟫_ℝ := by
  refine ⟨fun hmin w hw ↦ ?_, hf.isMinOn_of_variational_ineq hbarX⟩
  have hderiv := hf.1 barX hbarX
  have hseg : HasDerivAt (fun t : ℝ ↦ barX + t • (w - barX)) (w - barX) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - barX)).const_add barX
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (barX + t • (w - barX))) ⟪gradF barX, w - barX⟫_ℝ 0 := by
    simpa [Function.comp_def, innerSL_apply_apply] using
      hderiv.comp_hasDerivAt_of_eq (0 : ℝ) hseg (by simp)
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (barX + t • (w - barX)) - f barX)) (𝓝[>] 0)
      (𝓝 ⟪gradF barX, w - barX⟫_ℝ) := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left (nhdsGT_le_nhdsNE 0)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ * (f (barX + t • (w - barX)) - f barX) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : barX + t • (w - barX) ∈ D := by
      rw [show barX + t • (w - barX) = (1 - t) • barX + t • w by module]
      exact hD_conv hbarX hw (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin hmem))
  exact ge_of_tendsto hlim hev

/-- Equivalence between inclusion solutions $\bar{x} \in \mathrm{zer}(\nabla f + 0 + N_D)$ and
constrained global minimization of a pseudo-convex function $f$ over a convex set $D$. -/
theorem mem_zeroSet_threeOpSum_convexNormalCone_iff_isMinOn {D : Set H}
    (hD_conv : Convex ℝ D) {f : H → ℝ} {gradF : H → H}
    (hf : IsPseudoConvexWithGradOn f gradF D) {barX : H} :
    barX ∈ zeroSet (threeOpSum gradF 0 (VariationalAnalysis.convexNormalCone D)) ↔
      barX ∈ D ∧ IsMinOn f D barX := by
  rw [mem_zeroSet_threeOpSum_convexNormalCone_iff_vi]
  exact and_congr_right fun hbarX ↦
    (isMinOn_iff_variational_ineq_of_isPseudoConvexWithGradOn hD_conv hf hbarX).symm

/-- Karamardian–Schaible set-valued pseudo-monotonicity of the three-operator sum
$\nabla f + 0 + N_D$ when $D$ is convex and $f$ is pseudo-convex with gradient `gradF` on $D$. -/
theorem isSetPseudoMonotone_threeOpSum_grad_convexNormalCone {D : Set H}
    (hD_conv : Convex ℝ D) {f : H → ℝ} {gradF : H → H}
    (hf : IsPseudoConvexWithGradOn f gradF D) :
    IsSetPseudoMonotone (threeOpSum gradF 0 (VariationalAnalysis.convexNormalCone D)) :=
  isSetPseudoMonotone_threeOpSum_convexNormalCone
    (by simpa only [Pi.zero_apply, add_zero] using hf.isPseudoMonotoneOperatorOn hD_conv)

/-- Standing AFBF splitting assumptions for minimizing a pseudo-convex function $f$ with
continuous generalized Lipschitz gradient `gradF` over a nonempty closed convex set $D$ in a
real Hilbert space, taking $B = 0$, $C = N_D$, $\zeta = 1$, and any $L_B > 0$, $\tau > 0$. -/
theorem isAFBFStandingSplitting_pseudoConvex [CompleteSpace H] {D : Set H}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {f : H → ℝ} {gradF : H → H} (hf : IsPseudoConvexWithGradOn f gradF D)
    (hgrad_cont : ContinuousOn gradF D) {LB τ μ θ β : ℝ} {a b c : H → ℝ}
    (hLB : 0 < LB) (hτ : 0 < τ) (hμ_pos : 0 < μ) (hμ_le : μ ≤ 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hgen : IsGeneralizedLipschitzOn D gradF a b c μ θ β) :
    IsAFBFStandingSplitting gradF 0
      (VariationalAnalysis.convexNormalCone D) LB 1 τ μ θ β a b c := by
  have hbase : IsAFBFBaseSplitting gradF 0 (VariationalAnalysis.convexNormalCone D)
      LB 1 τ μ θ β a b c := by
    refine IsAFBFBaseSplitting.of_zero_B ?_ ?_ ?_
      (isMaximalMonotone_convexNormalCone hD_ne hD_closed hD_conv) ?_ hLB zero_lt_one hτ
      (hasResolventProjGrowth_convexNormalCone hD_ne hD_closed hD_conv le_rfl hτ.le)
      hμ_pos hμ_le hθ hβ ?_ <;>
    rw [effectiveDomain_convexNormalCone]
    · exact hD_ne
    · exact hD_closed
    · exact hD_conv
    · exact hgrad_cont
    · exact hgen
  exact ⟨hbase, isSetPseudoMonotone_threeOpSum_grad_convexNormalCone hD_conv hf⟩

end GeneralPseudoConvex

/-! ### Fractional Programming Objectives, Gradients, Reduction, and Pseudo-Convexity -/

section FractionalDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Homogeneous halfspace constraint set $D = \{x \in H \mid \langle d, x \rangle \ge 0\}$. -/
def fracHalfspace (d : H) : Set H := {x : H | 0 ≤ ⟪d, x⟫_ℝ}

/-- Definitional unfolding of `fracHalfspace`. -/
theorem fracHalfspace_def (d : H) : fracHalfspace d = {x : H | 0 ≤ ⟪d, x⟫_ℝ} := by rfl

@[simp, grind =] theorem mem_fracHalfspace_iff {d x : H} :
    x ∈ fracHalfspace d ↔ 0 ≤ ⟪d, x⟫_ℝ := Iff.rfl

/-- The origin belongs to `fracHalfspace d`. -/
theorem zero_mem_fracHalfspace (d : H) : (0 : H) ∈ fracHalfspace d := by simp

/-- Every halfspace `fracHalfspace d` is nonempty. -/
theorem fracHalfspace_nonempty (d : H) : (fracHalfspace d).Nonempty :=
  ⟨0, zero_mem_fracHalfspace d⟩

/-- Every halfspace `fracHalfspace d` is closed. -/
theorem isClosed_fracHalfspace (d : H) : IsClosed (fracHalfspace d) :=
  isClosed_Ici.preimage ((continuous_const.inner continuous_id) : Continuous fun x : H ↦ ⟪d, x⟫_ℝ)

/-- Every halfspace `fracHalfspace d` is convex. -/
theorem convex_fracHalfspace (d : H) : Convex ℝ (fracHalfspace d) :=
  fun _ hx _ hy a b ha hb _ ↦ by
    rw [mem_fracHalfspace_iff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- On `fracHalfspace d`, $\langle d, x \rangle + d_0 \ge d_0$. -/
theorem le_inner_add_of_mem_fracHalfspace {d : H} (d₀ : ℝ) {x : H} (hx : x ∈ fracHalfspace d) :
    d₀ ≤ ⟪d, x⟫_ℝ + d₀ := by
  rw [mem_fracHalfspace_iff] at hx; linarith

/-- When $d_0 > 0$, $\langle d, x \rangle + d_0 > 0$ for every
$x \in \mathrm{fracHalfspace}(d)$. -/
theorem inner_add_pos_of_mem_fracHalfspace {d : H} {d₀ : ℝ} (hd₀ : 0 < d₀) {x : H}
    (hx : x ∈ fracHalfspace d) : 0 < ⟪d, x⟫_ℝ + d₀ :=
  hd₀.trans_le (le_inner_add_of_mem_fracHalfspace d₀ hx)

/-- Quadratic-over-linear fractional objective
$f(x) = \frac{\frac{1}{2} \langle x, Q x \rangle - \langle h, x \rangle + h_0}
{\langle d, x \rangle + d_0}$. -/
noncomputable def quadFracObj (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) (x : H) : ℝ :=
  ((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀)

/-- Definitional unfolding of `quadFracObj`. -/
theorem quadFracObj_def (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) :
    quadFracObj Q h d h₀ d₀ =
      fun x ↦ ((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀) := by rfl

@[simp, grind =] theorem quadFracObj_apply (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) (x : H) :
    quadFracObj Q h d h₀ d₀ x =
      ((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀) := by rfl

/-- Gradient of `quadFracObj Q h d h₀ d₀` for symmetric $Q$. -/
noncomputable def quadFracGrad (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) (x : H) : H :=
  ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ •
    ((⟪d, x⟫_ℝ + d₀) • (Q x - h) - ((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀) • d)

/-- Definitional unfolding of `quadFracGrad`. -/
theorem quadFracGrad_def (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) :
    quadFracGrad Q h d h₀ d₀ = fun x ↦ ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ •
      ((⟪d, x⟫_ℝ + d₀) • (Q x - h) - ((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀) • d) := by rfl

@[simp, grind =] theorem quadFracGrad_apply (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) (x : H) :
    quadFracGrad Q h d h₀ d₀ x = ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ •
      ((⟪d, x⟫_ℝ + d₀) • (Q x - h) - ((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀) • d) := by rfl

/-- Continuity of `quadFracGrad Q h d h₀ d₀` on $\{x \mid \langle d, x \rangle + d_0 \neq 0\}$. -/
theorem continuousOn_quadFracGrad (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) :
    ContinuousOn (quadFracGrad Q h d h₀ d₀) {x : H | ⟪d, x⟫_ℝ + d₀ ≠ 0} := by
  have hd : Continuous fun x : H ↦ ⟪d, x⟫_ℝ + d₀ :=
    (continuous_const.inner continuous_id).add continuous_const
  have hnum : Continuous fun x : H ↦
      (⟪d, x⟫_ℝ + d₀) • (Q x - h) - ((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀) • d := by
    refine (hd.smul (Q.continuous.sub continuous_const)).sub ?_
    exact (((continuous_const.mul (continuous_id.inner Q.continuous)).sub
      (continuous_const.inner continuous_id)).add continuous_const).smul continuous_const
  refine ContinuousOn.smul ?_ hnum.continuousOn
  exact (hd.continuousOn.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 hx

/-- Fréchet derivative of `quadFracObj Q h d h₀ d₀` at any point where
$\langle d, x \rangle + d_0 \neq 0$ and $Q$ is symmetric. -/
theorem hasFDerivAt_quadFracObj {Q : H →L[ℝ] H} (hQ : Q.IsSymmetric) (h d : H) (h₀ d₀ : ℝ)
    {x : H} (hx : ⟪d, x⟫_ℝ + d₀ ≠ 0) :
    HasFDerivAt (quadFracObj Q h d h₀ d₀) (innerSL ℝ (quadFracGrad Q h d h₀ d₀ x)) x := by
  have hg : HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ - ⟪h, y⟫_ℝ + h₀)
      (innerSL ℝ (Q x - h)) x := by
    simpa only [map_sub, innerSL_apply_apply] using
      ((hasFDerivAt_quadForm hQ x).fun_sub (innerSL ℝ h).hasFDerivAt).add_const h₀
  have hl : HasFDerivAt (fun y : H ↦ ⟪d, y⟫_ℝ + d₀) (innerSL ℝ d) x := by
    simpa using (innerSL ℝ d).hasFDerivAt.add_const d₀
  simpa only [quadFracObj_def, quadFracGrad_def] using hasFDerivAt_div_innerSL hg hl hx

/-- Linear-plus-linear-fractional objective
$f(x) = \langle r, x \rangle + \frac{\langle h, x \rangle + h_0}{\langle d, x \rangle + d_0}$. -/
noncomputable def linFracObj (r h d : H) (h₀ d₀ : ℝ) (x : H) : ℝ :=
  ⟪r, x⟫_ℝ + (⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀)

/-- Definitional unfolding of `linFracObj`. -/
theorem linFracObj_def (r h d : H) (h₀ d₀ : ℝ) :
    linFracObj r h d h₀ d₀ = fun x ↦ ⟪r, x⟫_ℝ + (⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀) := by rfl

@[simp, grind =] theorem linFracObj_apply (r h d : H) (h₀ d₀ : ℝ) (x : H) :
    linFracObj r h d h₀ d₀ x = ⟪r, x⟫_ℝ + (⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀) := by rfl

/-- Gradient of `linFracObj r h d h₀ d₀`. -/
noncomputable def linFracGrad (r h d : H) (h₀ d₀ : ℝ) (x : H) : H :=
  r + ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ • ((⟪d, x⟫_ℝ + d₀) • h - (⟪h, x⟫_ℝ + h₀) • d)

/-- Definitional unfolding of `linFracGrad`. -/
theorem linFracGrad_def (r h d : H) (h₀ d₀ : ℝ) :
    linFracGrad r h d h₀ d₀ = fun x ↦
      r + ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ • ((⟪d, x⟫_ℝ + d₀) • h - (⟪h, x⟫_ℝ + h₀) • d) := by rfl

@[simp, grind =] theorem linFracGrad_apply (r h d : H) (h₀ d₀ : ℝ) (x : H) :
    linFracGrad r h d h₀ d₀ x =
      r + ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ • ((⟪d, x⟫_ℝ + d₀) • h - (⟪h, x⟫_ℝ + h₀) • d) := by rfl

/-- Continuity of `linFracGrad r h d h₀ d₀` on $\{x \mid \langle d, x \rangle + d_0 \neq 0\}$. -/
theorem continuousOn_linFracGrad (r h d : H) (h₀ d₀ : ℝ) :
    ContinuousOn (linFracGrad r h d h₀ d₀) {x : H | ⟪d, x⟫_ℝ + d₀ ≠ 0} := by
  have hd : Continuous fun x : H ↦ ⟪d, x⟫_ℝ + d₀ :=
    (continuous_const.inner continuous_id).add continuous_const
  have hh : Continuous fun x : H ↦ ⟪h, x⟫_ℝ + h₀ :=
    (continuous_const.inner continuous_id).add continuous_const
  refine continuousOn_const.add (ContinuousOn.smul ?_ ?_)
  · exact (hd.continuousOn.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 hx
  · exact ((hd.smul continuous_const).sub (hh.smul continuous_const)).continuousOn

/-- Fréchet derivative of `linFracObj r h d h₀ d₀` at any point where
$\langle d, x \rangle + d_0 \neq 0$. -/
theorem hasFDerivAt_linFracObj (r h d : H) (h₀ d₀ : ℝ) {x : H} (hx : ⟪d, x⟫_ℝ + d₀ ≠ 0) :
    HasFDerivAt (linFracObj r h d h₀ d₀) (innerSL ℝ (linFracGrad r h d h₀ d₀ x)) x := by
  have hh : HasFDerivAt (fun y : H ↦ ⟪h, y⟫_ℝ + h₀) (innerSL ℝ h) x := by
    simpa using (innerSL ℝ h).hasFDerivAt.add_const h₀
  have hl : HasFDerivAt (fun y : H ↦ ⟪d, y⟫_ℝ + d₀) (innerSL ℝ d) x := by
    simpa using (innerSL ℝ d).hasFDerivAt.add_const d₀
  simpa only [linFracObj_def, linFracGrad_def, map_add, innerSL_apply_apply] using
    (innerSL ℝ r).hasFDerivAt.fun_add (hasFDerivAt_div_innerSL hh hl hx)

/-- Rank-two symmetric linear operator
$Q(x) = \frac{1}{2} (\langle d, x \rangle r + \langle r, x \rangle d)$. -/
noncomputable def rankTwoSymOp (d r : H) : H →L[ℝ] H :=
  (1 / 2 : ℝ) • ((innerSL ℝ d).smulRight r + (innerSL ℝ r).smulRight d)

/-- Definitional unfolding of `rankTwoSymOp`. -/
theorem rankTwoSymOp_def (d r : H) :
    rankTwoSymOp d r =
      (1 / 2 : ℝ) • ((innerSL ℝ d).smulRight r + (innerSL ℝ r).smulRight d) := by rfl

@[simp, grind =] theorem rankTwoSymOp_apply (d r x : H) :
    rankTwoSymOp d r x = (1 / 2 : ℝ) • (⟪d, x⟫_ℝ • r + ⟪r, x⟫_ℝ • d) := by rfl

/-- The rank-two operator `rankTwoSymOp d r` is symmetric on $H$. -/
theorem isSymmetric_rankTwoSymOp (d r : H) : (rankTwoSymOp d r).IsSymmetric := fun x y ↦ by
  simp only [ContinuousLinearMap.coe_coe, rankTwoSymOp_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right]
  rw [real_inner_comm d x, real_inner_comm r x]
  ring

/-- Algebraic reduction of `quadFracObj` with `Q = rankTwoSymOp d r` to `linFracObj` with
$\bar{r} = \frac{1}{2} r$ and $\bar{h} = -h - \frac{d_0}{2} r$. -/
theorem quadFracObj_rankTwoSymOp_eq_linFracObj (r h d : H) (h₀ d₀ : ℝ) {x : H}
    (hx : ⟪d, x⟫_ℝ + d₀ ≠ 0) :
    quadFracObj (rankTwoSymOp d r) h d h₀ d₀ x =
      linFracObj ((1 / 2 : ℝ) • r) (-h - (d₀ / 2 : ℝ) • r) d h₀ d₀ x := by
  simp only [quadFracObj_apply, linFracObj_apply, rankTwoSymOp_apply, inner_add_right,
    inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm r x, real_inner_comm d x]
  field_simp [hx]
  ring

/-- Corresponding gradient identity for the rank-two algebraic reduction whenever
$\langle d, x \rangle + d_0 \neq 0$. -/
theorem quadFracGrad_rankTwoSymOp_eq_linFracGrad (r h d : H) (h₀ d₀ : ℝ) {x : H}
    (hx : ⟪d, x⟫_ℝ + d₀ ≠ 0) :
    quadFracGrad (rankTwoSymOp d r) h d h₀ d₀ x =
      linFracGrad ((1 / 2 : ℝ) • r) (-h - (d₀ / 2 : ℝ) • r) d h₀ d₀ x := by
  have hd_x : ⟪d, x⟫_ℝ + d₀ ≠ 0 := hx
  simp only [quadFracGrad_apply, linFracGrad_apply, rankTwoSymOp_apply, inner_add_right,
    inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm r x, real_inner_comm d x]
  set ℓ : ℝ := ⟪d, x⟫_ℝ + d₀
  have hℓ : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hd_x
  apply smul_right_injective H hℓ
  dsimp only
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hℓ, one_smul]
  dsimp only [ℓ]
  module

/-- Pseudo-convexity of `quadFracObj Q h d h₀ d₀` on $\{x \mid \langle d, x \rangle + d_0 > 0\}$
when $Q$ is symmetric and positive semidefinite. -/
theorem isPseudoConvexWithGradOn_quadFracObj_posSet {Q : H →L[ℝ] H} (hQ_sym : Q.IsSymmetric)
    (hQ_psd : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) (h d : H) (h₀ d₀ : ℝ) :
    IsPseudoConvexWithGradOn (quadFracObj Q h d h₀ d₀) (quadFracGrad Q h d h₀ d₀)
      {x : H | 0 < ⟪d, x⟫_ℝ + d₀} := by
  let g : H → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀
  have hg_conv : ConvexOn ℝ {x : H | 0 < ⟪d, x⟫_ℝ + d₀} g := by
    refine ⟨convex_posAffine d d₀, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    have hq_id : a * ⟪x, Q x⟫_ℝ + b * ⟪y, Q y⟫_ℝ - ⟪a • x + b • y, Q (a • x + b • y)⟫_ℝ =
        a * b * ⟪x - y, Q (x - y)⟫_ℝ := by
      have hsym : ⟪y, Q x⟫_ℝ = ⟪x, Q y⟫_ℝ := by
        rw [real_inner_comm]; exact hQ_sym x y
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsym]
      have ha_sub : a = 1 - b := by linarith
      rw [ha_sub]
      ring
    have hq_nn : 0 ≤ a * b * ⟪x - y, Q (x - y)⟫_ℝ :=
      mul_nonneg (mul_nonneg ha hb) (hQ_psd (x - y))
    have hlin : ⟪h, a • x + b • y⟫_ℝ = a * ⟪h, x⟫_ℝ + b * ⟪h, y⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hh₀ : a * h₀ + b * h₀ = h₀ := by rw [← add_mul, hab, one_mul]
    linarith [hq_id, hq_nn, hlin, hh₀]
  have hg_deriv : ∀ x ∈ {x : H | 0 < ⟪d, x⟫_ℝ + d₀}, HasFDerivAt g (innerSL ℝ (Q x - h)) x :=
    fun x _ ↦ by
      simpa only [g, map_sub, innerSL_apply_apply] using
        ((hasFDerivAt_quadForm hQ_sym x).fun_sub (innerSL ℝ h).hasFDerivAt).add_const h₀
  simpa only [quadFracObj_def, quadFracGrad_def] using
    isPseudoConvexWithGradOn_div_affine_of_convexOn (Set.Subset.refl _) hg_conv (fun _ hx ↦ hx)
      hg_deriv

/-- Pseudo-convexity of `quadFracObj Q h d h₀ d₀` on `fracHalfspace d` when $d_0 > 0$ and $Q$ is
symmetric and positive semidefinite. -/
theorem isPseudoConvexWithGradOn_quadFracObj {Q : H →L[ℝ] H} (hQ_sym : Q.IsSymmetric)
    (hQ_psd : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) (h d : H) (h₀ : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    IsPseudoConvexWithGradOn (quadFracObj Q h d h₀ d₀) (quadFracGrad Q h d h₀ d₀)
      (fracHalfspace d) :=
  (isPseudoConvexWithGradOn_quadFracObj_posSet hQ_sym hQ_psd h d h₀ d₀).subset
    fun _ hx ↦ inner_add_pos_of_mem_fracHalfspace hd₀ hx

/-- Pseudo-convexity of `linFracObj (η • d) h d h₀ d₀` on
$\{x \mid \langle d, x \rangle + d_0 > 0\}$ whenever $\eta \ge 0$. -/
theorem isPseudoConvexWithGradOn_linFracObj_smul_left {η : ℝ} (hη : 0 ≤ η) (h d : H)
    (h₀ d₀ : ℝ) :
    IsPseudoConvexWithGradOn (linFracObj (η • d) h d h₀ d₀) (linFracGrad (η • d) h d h₀ d₀)
      {x : H | 0 < ⟪d, x⟫_ℝ + d₀} := by
  let g : H → ℝ :=
    fun x ↦ η * (⟪d, x⟫_ℝ + d₀) ^ 2 + ⟪h - (η * d₀) • d, x⟫_ℝ + (h₀ - η * d₀ ^ 2)
  let gradG : H → H := fun x ↦ (2 * η * (⟪d, x⟫_ℝ + d₀)) • d + (h - (η * d₀) • d)
  have hg_conv : ConvexOn ℝ {x : H | 0 < ⟪d, x⟫_ℝ + d₀} g := by
    refine ⟨convex_posAffine d d₀, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    set u : ℝ := ⟪d, x⟫_ℝ + d₀
    set v : ℝ := ⟪d, y⟫_ℝ + d₀
    have ha_sub : a = 1 - b := by linarith
    have huv : ⟪d, a • x + b • y⟫_ℝ + d₀ = a * u + b * v := by
      dsimp only [u, v]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha_sub]
      ring
    have hsq_id : a * (η * u ^ 2) + b * (η * v ^ 2) - η * (a * u + b * v) ^ 2 =
        η * (a * b * (u - v) ^ 2) := by
      rw [ha_sub]; ring
    have hlin : ⟪h - (η * d₀) • d, a • x + b • y⟫_ℝ =
        a * ⟪h - (η * d₀) • d, x⟫_ℝ + b * ⟪h - (η * d₀) • d, y⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hc0 : a * (h₀ - η * d₀ ^ 2) + b * (h₀ - η * d₀ ^ 2) = h₀ - η * d₀ ^ 2 := by
      rw [← add_mul, hab, one_mul]
    rw [huv, hlin]
    have hsq_nn : 0 ≤ η * (a * b * (u - v) ^ 2) :=
      mul_nonneg hη (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    linarith [hsq_id, hsq_nn, hc0]
  have hg_deriv : ∀ x ∈ {x : H | 0 < ⟪d, x⟫_ℝ + d₀}, HasFDerivAt g (innerSL ℝ (gradG x)) x := by
    intro x _
    have haff : HasFDerivAt (fun y : H ↦ ⟪d, y⟫_ℝ + d₀) (innerSL ℝ d) x := by
      simpa using (innerSL ℝ d).hasFDerivAt.add_const d₀
    have hpow : HasFDerivAt (fun y : H ↦ η * (⟪d, y⟫_ℝ + d₀) ^ 2)
        (innerSL ℝ ((2 * η * (⟪d, x⟫_ℝ + d₀)) • d)) x := by
      have hsq := ((hasDerivAt_pow 2 (⟪d, x⟫_ℝ + d₀)).comp_hasFDerivAt x haff).const_smul η
      refine hsq.congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
      ring
    simpa only [g, gradG, map_add, innerSL_apply_apply] using
      (hpow.fun_add (innerSL ℝ (h - (η * d₀) • d)).hasFDerivAt).add_const (h₀ - η * d₀ ^ 2)
  have hpc := isPseudoConvexWithGradOn_div_affine_of_convexOn (Set.Subset.refl _) hg_conv
    (fun _ hx ↦ hx) hg_deriv
  refine ⟨fun x hx ↦ hasFDerivAt_linFracObj (η • d) h d h₀ d₀ hx.ne', fun x hx w hw hdir ↦ ?_⟩
  have heq_f : ∀ y ∈ {x : H | 0 < ⟪d, x⟫_ℝ + d₀},
      g y / (⟪d, y⟫_ℝ + d₀) = linFracObj (η • d) h d h₀ d₀ y := fun y hy ↦ by
    have hy0 : ⟪d, y⟫_ℝ + d₀ ≠ 0 := hy.ne'
    simp only [g, linFracObj_apply, real_inner_smul_left, inner_sub_left]
    field_simp [hy0]
    ring
  have heq_g : ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ • ((⟪d, x⟫_ℝ + d₀) • gradG x - g x • d) =
      linFracGrad (η • d) h d h₀ d₀ x := by
    have hx0 : (⟪d, x⟫_ℝ + d₀) ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
    apply smul_right_injective H hx0
    dsimp only
    rw [linFracGrad_apply]
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hx0, one_smul, g, gradG, inner_sub_left,
      real_inner_smul_left]
    module
  rw [← heq_f x hx, ← heq_f w hw]
  exact hpc.2 hx hw (by dsimp only; rwa [heq_g])

/-- Pseudo-convexity of `linFracObj (η • d) h d h₀ d₀` on `fracHalfspace d` when $\eta \ge 0$ and
$d_0 > 0$. -/
theorem isPseudoConvexWithGradOn_linFracObj_smul_left_halfspace {η : ℝ} (hη : 0 ≤ η) (h d : H)
    (h₀ : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    IsPseudoConvexWithGradOn (linFracObj (η • d) h d h₀ d₀) (linFracGrad (η • d) h d h₀ d₀)
      (fracHalfspace d) :=
  (isPseudoConvexWithGradOn_linFracObj_smul_left hη h d h₀ d₀).subset
    fun _ hx ↦ inner_add_pos_of_mem_fracHalfspace hd₀ hx

/-- Pseudo-convexity of `linFracObj r (ζ • d) d h₀ d₀` on
$\{x \mid \langle d, x \rangle + d_0 > 0\}$ whenever $h_0 - \zeta d_0 \ge 0$. -/
theorem isPseudoConvexWithGradOn_linFracObj_smul_right (r : H) {ζ h₀ d₀ : ℝ}
    (hc : 0 ≤ h₀ - ζ * d₀) (d : H) :
    IsPseudoConvexWithGradOn (linFracObj r (ζ • d) d h₀ d₀) (linFracGrad r (ζ • d) d h₀ d₀)
      {x : H | 0 < ⟪d, x⟫_ℝ + d₀} := by
  have hconv_set := convex_posAffine d d₀
  have hconv : ConvexOn ℝ {x : H | 0 < ⟪d, x⟫_ℝ + d₀} (linFracObj r (ζ • d) d h₀ d₀) := by
    refine ⟨hconv_set, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have ha_sub : a = 1 - b := by linarith
    have hsplit : ⟪d, a • x + b • y⟫_ℝ + d₀ = a * (⟪d, x⟫_ℝ + d₀) + b * (⟪d, y⟫_ℝ + d₀) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha_sub]
      ring
    have hfrac_id : ∀ z : H, 0 < ⟪d, z⟫_ℝ + d₀ →
        (⟪ζ • d, z⟫_ℝ + h₀) / (⟪d, z⟫_ℝ + d₀) = ζ + (h₀ - ζ * d₀) * (⟪d, z⟫_ℝ + d₀)⁻¹ := by
      intro z hz
      rw [real_inner_smul_left]
      field_simp [hz.ne']
      ring
    rw [linFracObj_apply, linFracObj_apply, linFracObj_apply,
      hfrac_id _ (hconv_set hx hy ha hb hab), hfrac_id x hx, hfrac_id y hy, hsplit,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    dsimp only [smul_eq_mul]
    have hinv := mul_le_mul_of_nonneg_left (inv_convex_comb_le ha hb hab hx hy) hc
    have hrhs : a * (⟪r, x⟫_ℝ + (ζ + (h₀ - ζ * d₀) * (⟪d, x⟫_ℝ + d₀)⁻¹)) +
        b * (⟪r, y⟫_ℝ + (ζ + (h₀ - ζ * d₀) * (⟪d, y⟫_ℝ + d₀)⁻¹)) =
        a * ⟪r, x⟫_ℝ + b * ⟪r, y⟫_ℝ + (a + b) * ζ +
          (h₀ - ζ * d₀) * (a * (⟪d, x⟫_ℝ + d₀)⁻¹ + b * (⟪d, y⟫_ℝ + d₀)⁻¹) := by ring
    rw [hrhs, hab, one_mul]
    linarith [hinv]
  exact IsPseudoConvexWithGradOn.of_convexOn hconv fun x hx ↦
    hasFDerivAt_linFracObj r (ζ • d) d h₀ d₀ hx.ne'

/-- Pseudo-convexity of `linFracObj r (ζ • d) d h₀ d₀` on `fracHalfspace d` when
$h_0 - \zeta d_0 \ge 0$ and $d_0 > 0$. -/
theorem isPseudoConvexWithGradOn_linFracObj_smul_right_halfspace (r : H) {ζ h₀ d₀ : ℝ}
    (hc : 0 ≤ h₀ - ζ * d₀) (hd₀ : 0 < d₀) (d : H) :
    IsPseudoConvexWithGradOn (linFracObj r (ζ • d) d h₀ d₀) (linFracGrad r (ζ • d) d h₀ d₀)
      (fracHalfspace d) :=
  (isPseudoConvexWithGradOn_linFracObj_smul_right r hc d).subset
    fun _ hx ↦ inner_add_pos_of_mem_fracHalfspace hd₀ hx

end FractionalDefinitions

/-! ### Discrepancy 1 Counterexample and Repaired Linear-Fractional Bound -/

section LinearFractionalDiscrepancyAndBound

section NormedGroupModB

variable {H : Type*} [NormedAddCommGroup H]

/-- Quartic generalized Lipschitz modulus $b(z_1) = \frac{8}{d_0^6} \|d\|^4 \|h\|^2$ for
linear-fractional programs. -/
noncomputable def linFracModB (h d : H) (d₀ : ℝ) (_z₁ : H) : ℝ :=
  (8 / d₀ ^ 6) * ‖d‖ ^ 4 * ‖h‖ ^ 2

/-- Definitional unfolding of `linFracModB`. -/
theorem linFracModB_def (h d : H) (d₀ : ℝ) :
    linFracModB h d d₀ = fun _z₁ ↦ (8 / d₀ ^ 6) * ‖d‖ ^ 4 * ‖h‖ ^ 2 := by rfl

@[simp, grind =] theorem linFracModB_apply (h d : H) (d₀ : ℝ) (z₁ : H) :
    linFracModB h d d₀ z₁ = (8 / d₀ ^ 6) * ‖d‖ ^ 4 * ‖h‖ ^ 2 := by rfl

end NormedGroupModB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Source paper generalized Lipschitz modulus $a_{\mathrm{paper}}(z_1)$ for linear-fractional
programs, containing $|\langle d, h \rangle|$ instead of $\|d\| \|h\|$. -/
noncomputable def linFracPaperModA (h d : H) (h₀ d₀ : ℝ) (z₁ : H) : ℝ :=
  (8 / d₀ ^ 4) * ((‖d‖ ^ 2 / d₀) * |⟪h, z₁⟫_ℝ + h₀| + |⟪d, h⟫_ℝ|) ^ 2

/-- Definitional unfolding of `linFracPaperModA`. -/
theorem linFracPaperModA_def (h d : H) (h₀ d₀ : ℝ) :
    linFracPaperModA h d h₀ d₀ = fun z₁ ↦
      (8 / d₀ ^ 4) * ((‖d‖ ^ 2 / d₀) * |⟪h, z₁⟫_ℝ + h₀| + |⟪d, h⟫_ℝ|) ^ 2 := by rfl

@[simp, grind =] theorem linFracPaperModA_apply (h d : H) (h₀ d₀ : ℝ) (z₁ : H) :
    linFracPaperModA h d h₀ d₀ z₁ =
      (8 / d₀ ^ 4) * ((‖d‖ ^ 2 / d₀) * |⟪h, z₁⟫_ℝ + h₀| + |⟪d, h⟫_ℝ|) ^ 2 := by rfl

/-- Repaired leading generalized Lipschitz modulus $a(z_1)$ for linear-fractional programs,
replacing $|\langle d, h \rangle|$ with $\|d\| \|h\|$. -/
noncomputable def linFracModA (h d : H) (h₀ d₀ : ℝ) (z₁ : H) : ℝ :=
  (8 / d₀ ^ 4) * ((‖d‖ ^ 2 / d₀) * |⟪h, z₁⟫_ℝ + h₀| + ‖d‖ * ‖h‖) ^ 2

/-- Definitional unfolding of `linFracModA`. -/
theorem linFracModA_def (h d : H) (h₀ d₀ : ℝ) :
    linFracModA h d h₀ d₀ = fun z₁ ↦
      (8 / d₀ ^ 4) * ((‖d‖ ^ 2 / d₀) * |⟪h, z₁⟫_ℝ + h₀| + ‖d‖ * ‖h‖) ^ 2 := by rfl

@[simp, grind =] theorem linFracModA_apply (h d : H) (h₀ d₀ : ℝ) (z₁ : H) :
    linFracModA h d h₀ d₀ z₁ =
      (8 / d₀ ^ 4) * ((‖d‖ ^ 2 / d₀) * |⟪h, z₁⟫_ℝ + h₀| + ‖d‖ * ‖h‖) ^ 2 := by rfl

/-- Discrepancy 1 counterexample on `EuclideanSpace ℝ (Fin 2)`: with $d = !₂[1, 0]$,
$h = !₂[0, 1]$, $r = 0$, $d_0 = 1 > 0$, $h_0 = 0$, the problem is genuinely pseudo-convex on
`fracHalfspace d`, $z_1 = 0$ and $z_2 = !₂[1/4, 0]$ belong to `fracHalfspace d`, yet
`linFracPaperModA` underestimates $\|\nabla f(z_1) - \nabla f(z_2)\|^2 = 1/25$ by $1/32$,
refuting `IsGeneralizedLipschitzOn` with modulus `linFracPaperModA` for every exponent $\beta$. -/
theorem linFracPaperModA_counterexample :
    let d : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let h : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let r : EuclideanSpace ℝ (Fin 2) := 0
    let d₀ : ℝ := 1
    let h₀ : ℝ := 0
    let z₁ : EuclideanSpace ℝ (Fin 2) := 0
    let z₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 4 : ℝ), 0]
    0 < d₀ ∧
    IsPseudoConvexWithGradOn (linFracObj r h d h₀ d₀) (linFracGrad r h d h₀ d₀)
      (fracHalfspace d) ∧
    z₁ ∈ fracHalfspace d ∧
    z₂ ∈ fracHalfspace d ∧
    linFracPaperModA h d h₀ d₀ z₁ * ‖z₁ - z₂‖ ^ (2 : ℝ) +
        linFracModB h d d₀ z₁ * ‖z₁ - z₂‖ ^ (4 : ℝ) <
      ‖linFracGrad r h d h₀ d₀ z₁ - linFracGrad r h d h₀ d₀ z₂‖ ^ 2 ∧
    ∀ β : ℝ, ¬ IsGeneralizedLipschitzOn (fracHalfspace d) (linFracGrad r h d h₀ d₀)
      (linFracPaperModA h d h₀ d₀) (linFracModB h d d₀) (fun _ ↦ 0) 2 4 β := by
  dsimp only
  set d : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set h : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  set z₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 4 : ℝ), 0]
  have hd_norm : ‖d‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [d]
  have hh_norm : ‖h‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [h]
  have hdh : ⟪d, h⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [d, h]
  have hdz₂ : ⟪d, z₂⟫_ℝ = 1 / 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [d, z₂]
  have hhz₂ : ⟪h, z₂⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [h, z₂]
  have hz_norm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - z₂‖ = 1 / 4 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖z₂ 0‖ ^ 2 + ‖z₂ 1‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by norm_num [z₂]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hpc : IsPseudoConvexWithGradOn (linFracObj 0 h d 0 1) (linFracGrad 0 h d 0 1)
      (fracHalfspace d) := by
    simpa only [zero_smul] using
      isPseudoConvexWithGradOn_linFracObj_smul_left_halfspace (H := EuclideanSpace ℝ (Fin 2))
        (η := 0) le_rfl h d 0 zero_lt_one
  have hz₁_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ fracHalfspace d := zero_mem_fracHalfspace d
  have hz₂_mem : z₂ ∈ fracHalfspace d := by rw [mem_fracHalfspace_iff, hdz₂]; norm_num
  have hg₁ : linFracGrad 0 h d 0 1 0 = h := by
    rw [linFracGrad_apply]
    simp
  have hg₂ : linFracGrad 0 h d 0 1 z₂ = (4 / 5 : ℝ) • h := by
    rw [linFracGrad_apply, hdz₂, hhz₂]
    norm_num
    rw [smul_smul]
    norm_num
  have hdiff : ‖linFracGrad 0 h d 0 1 0 - linFracGrad 0 h d 0 1 z₂‖ ^ 2 = 1 / 25 := by
    rw [hg₁, hg₂, show h - (4 / 5 : ℝ) • h = (1 / 5 : ℝ) • h by module, norm_smul,
      Real.norm_of_nonneg (by norm_num), hh_norm]
    norm_num
  have hmodA : linFracPaperModA h d 0 1 0 = 0 := by
    rw [linFracPaperModA_apply, inner_zero_right, hdh]
    norm_num
  have hmodB : linFracModB h d 1 0 = 8 := by
    rw [linFracModB_apply, hd_norm, hh_norm]
    norm_num
  have hlt : linFracPaperModA h d 0 1 0 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - z₂‖ ^ (2 : ℝ) +
      linFracModB h d 1 0 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - z₂‖ ^ (4 : ℝ) <
      ‖linFracGrad 0 h d 0 1 0 - linFracGrad 0 h d 0 1 z₂‖ ^ 2 := by
    rw [hmodA, hmodB, hz_norm, hdiff]
    norm_num
  refine ⟨zero_lt_one, hpc, hz₁_mem, hz₂_mem, hlt, fun β hgen ↦ ?_⟩
  have hle := hgen.norm_sub_sq_le hz₁_mem hz₂_mem
  rw [zero_mul, add_zero] at hle
  linarith

/-- Hessian linear operator $\nabla^2 f(x)$ of `linFracObj r h d h₀ d₀`. -/
noncomputable def linFracHess (h d : H) (h₀ d₀ : ℝ) (x : H) : H →L[ℝ] H :=
  (2 * (⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀) ^ 3) • (innerSL ℝ d).smulRight d -
    ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ • ((innerSL ℝ d).smulRight h + (innerSL ℝ h).smulRight d)

/-- Definitional unfolding of `linFracHess`. -/
theorem linFracHess_def (h d : H) (h₀ d₀ : ℝ) :
    linFracHess h d h₀ d₀ = fun x ↦
      (2 * (⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀) ^ 3) • (innerSL ℝ d).smulRight d -
        ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ • ((innerSL ℝ d).smulRight h + (innerSL ℝ h).smulRight d) := by rfl

@[simp, grind =] theorem linFracHess_apply (h d : H) (h₀ d₀ : ℝ) (x v : H) :
    linFracHess h d h₀ d₀ x v =
      (2 * (⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀) ^ 3 * ⟪d, v⟫_ℝ) • d -
        ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ • (⟪d, v⟫_ℝ • h + ⟪h, v⟫_ℝ • d) := by
  simp [linFracHess_def, smul_smul]

/-- Fréchet derivative of `linFracGrad r h d h₀ d₀` at any point where
$\langle d, x \rangle + d_0 \neq 0$. -/
theorem hasFDerivAt_linFracGrad (r h d : H) (h₀ d₀ : ℝ) {x : H} (hx : ⟪d, x⟫_ℝ + d₀ ≠ 0) :
    HasFDerivAt (linFracGrad r h d h₀ d₀) (linFracHess h d h₀ d₀ x) x := by
  have haff_d : HasFDerivAt (fun y : H ↦ ⟪d, y⟫_ℝ + d₀) (innerSL ℝ d) x := by
    simpa using (innerSL ℝ d).hasFDerivAt.add_const d₀
  have haff_h : HasFDerivAt (fun y : H ↦ ⟪h, y⟫_ℝ + h₀) (innerSL ℝ h) x := by
    simpa using (innerSL ℝ h).hasFDerivAt.add_const h₀
  have hinv := hasFDerivAt_inv_sq haff_d hx
  have hvec : HasFDerivAt (fun y ↦ (⟪d, y⟫_ℝ + d₀) • h - (⟪h, y⟫_ℝ + h₀) • d)
      ((innerSL ℝ d).smulRight h - (innerSL ℝ h).smulRight d) x :=
    (haff_d.smul_const h).fun_sub (haff_h.smul_const d)
  have hprod := (hasFDerivAt_const r x).fun_add (hinv.fun_smul hvec)
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, zero_add, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, linFracHess_apply, smul_eq_mul]
  set ℓ : ℝ := ⟪d, x⟫_ℝ + d₀
  set m : ℝ := ⟪h, x⟫_ℝ + h₀
  have hc1 : (ℓ ^ 2)⁻¹ * ⟪d, v⟫_ℝ + -2 * (ℓ ^ 3)⁻¹ * ℓ * ⟪d, v⟫_ℝ = -((ℓ ^ 2)⁻¹ * ⟪d, v⟫_ℝ) := by
    field_simp [hx]; ring
  have hc2 : 2 * (ℓ ^ 3)⁻¹ * m * ⟪d, v⟫_ℝ = 2 * m / ℓ ^ 3 * ⟪d, v⟫_ℝ := by
    field_simp [hx]
  calc _ = (2 * (ℓ ^ 3)⁻¹ * m * ⟪d, v⟫_ℝ) • d +
        ((ℓ ^ 2)⁻¹ * ⟪d, v⟫_ℝ + -2 * (ℓ ^ 3)⁻¹ * ℓ * ⟪d, v⟫_ℝ) • h -
        ((ℓ ^ 2)⁻¹ * ⟪h, v⟫_ℝ) • d := by module
    _ = (2 * m / ℓ ^ 3 * ⟪d, v⟫_ℝ) • d - (ℓ ^ 2)⁻¹ • (⟪d, v⟫_ℝ • h + ⟪h, v⟫_ℝ • d) := by
        rw [hc1, hc2]; module

/-- Uniform segment operator-norm bound on `linFracHess h d h₀ d₀ w` for $w \in [z_1, z_2]$
with $z_1, z_2 \in \mathrm{fracHalfspace}(d)$ and $d_0 > 0$. -/
theorem norm_linFracHess_le (h d : H) (h₀ : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {z₁ z₂ w : H} (hz₁ : z₁ ∈ fracHalfspace d) (hz₂ : z₂ ∈ fracHalfspace d)
    (hw : w ∈ segment ℝ z₁ z₂) :
    ‖linFracHess h d h₀ d₀ w‖ ≤
      (2 / d₀ ^ 3 * ‖d‖ ^ 2 * ‖h‖) * ‖z₁ - z₂‖ +
        (2 / d₀ ^ 3 * ‖d‖ ^ 2 * |⟪h, z₁⟫_ℝ + h₀| + 2 / d₀ ^ 2 * ‖d‖ * ‖h‖) := by
  have hw_mem : w ∈ fracHalfspace d := (convex_fracHalfspace d).segment_subset hz₁ hz₂ hw
  have hℓ_ge : d₀ ≤ ⟪d, w⟫_ℝ + d₀ := le_inner_add_of_mem_fracHalfspace d₀ hw_mem
  have hℓ_pos : 0 < ⟪d, w⟫_ℝ + d₀ := hd₀.trans_le hℓ_ge
  have htri : ‖linFracHess h d h₀ d₀ w‖ ≤
      ‖(2 * (⟪h, w⟫_ℝ + h₀) / (⟪d, w⟫_ℝ + d₀) ^ 3) • (innerSL ℝ d).smulRight d‖ +
        ‖((⟪d, w⟫_ℝ + d₀) ^ 2)⁻¹ •
          ((innerSL ℝ d).smulRight h + (innerSL ℝ h).smulRight d)‖ := by
    rw [linFracHess_def]
    exact norm_sub_le _ _
  have ht1 : ‖(2 * (⟪h, w⟫_ℝ + h₀) / (⟪d, w⟫_ℝ + d₀) ^ 3) • (innerSL ℝ d).smulRight d‖ ≤
      2 / d₀ ^ 3 * ‖d‖ ^ 2 * |⟪h, w⟫_ℝ + h₀| := by
    rw [norm_smul, norm_smulRight_innerSL, ← sq, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hℓ_pos 3)]
    have hpow : d₀ ^ 3 ≤ (⟪d, w⟫_ℝ + d₀) ^ 3 := by gcongr
    have hdiv : 2 * |⟪h, w⟫_ℝ + h₀| / (⟪d, w⟫_ℝ + d₀) ^ 3 ≤ 2 * |⟪h, w⟫_ℝ + h₀| / d₀ ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hd₀ 3) hpow
    calc (2 * |⟪h, w⟫_ℝ + h₀| / (⟪d, w⟫_ℝ + d₀) ^ 3) * ‖d‖ ^ 2
        ≤ (2 * |⟪h, w⟫_ℝ + h₀| / d₀ ^ 3) * ‖d‖ ^ 2 := by gcongr
      _ = 2 / d₀ ^ 3 * ‖d‖ ^ 2 * |⟪h, w⟫_ℝ + h₀| := by ring
  have ht2 : ‖((⟪d, w⟫_ℝ + d₀) ^ 2)⁻¹ •
        ((innerSL ℝ d).smulRight h + (innerSL ℝ h).smulRight d)‖ ≤
      2 / d₀ ^ 2 * ‖d‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hsum : ‖(innerSL ℝ d).smulRight h + (innerSL ℝ h).smulRight d‖ ≤ 2 * (‖d‖ * ‖h‖) := by
      calc ‖(innerSL ℝ d).smulRight h + (innerSL ℝ h).smulRight d‖
          ≤ ‖(innerSL ℝ d).smulRight h‖ + ‖(innerSL ℝ h).smulRight d‖ := norm_add_le _ _
        _ = 2 * (‖d‖ * ‖h‖) := by
            rw [norm_smulRight_innerSL, norm_smulRight_innerSL]; ring
    have hinv : ((⟪d, w⟫_ℝ + d₀) ^ 2)⁻¹ ≤ (d₀ ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hd₀) (by gcongr)
    calc ((⟪d, w⟫_ℝ + d₀) ^ 2)⁻¹ * ‖(innerSL ℝ d).smulRight h + (innerSL ℝ h).smulRight d‖
        ≤ (d₀ ^ 2)⁻¹ * (2 * (‖d‖ * ‖h‖)) :=
          mul_le_mul hinv hsum (norm_nonneg _) (inv_nonneg.mpr (sq_nonneg _))
      _ = 2 / d₀ ^ 2 * ‖d‖ * ‖h‖ := by rw [div_eq_mul_inv]; ring
  have hnum : |⟪h, w⟫_ℝ + h₀| ≤ |⟪h, z₁⟫_ℝ + h₀| + ‖h‖ * ‖z₁ - z₂‖ := by
    rw [show ⟪h, w⟫_ℝ + h₀ = (⟪h, z₁⟫_ℝ + h₀) + ⟪h, w - z₁⟫_ℝ by rw [inner_sub_right]; ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (abs_real_inner_le_norm h (w - z₁)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) (norm_nonneg h))
  have hm1 : 2 / d₀ ^ 3 * ‖d‖ ^ 2 * |⟪h, w⟫_ℝ + h₀| ≤
      2 / d₀ ^ 3 * ‖d‖ ^ 2 * |⟪h, z₁⟫_ℝ + h₀| + 2 / d₀ ^ 3 * ‖d‖ ^ 2 * ‖h‖ * ‖z₁ - z₂‖ := by
    have hfac : 0 ≤ 2 / d₀ ^ 3 * ‖d‖ ^ 2 := by positivity
    nlinarith
  linarith

/-- Repaired generalized Lipschitz regularity (`IsGeneralizedLipschitzOn`) of `linFracGrad` on
`fracHalfspace d` with $(\mu, \theta) = (2, 4)$, any exponent $\beta : \mathbb{R}$,
$a(z_1) = \mathrm{linFracModA}(z_1)$, $b(z_1) = \mathrm{linFracModB}(z_1)$, and $c = 0$. -/
theorem isGeneralizedLipschitzOn_linFracGrad (r h d : H) (h₀ : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (β : ℝ) :
    IsGeneralizedLipschitzOn (fracHalfspace d) (linFracGrad r h d h₀ d₀)
      (linFracModA h d h₀ d₀) (linFracModB h d d₀) (fun _ ↦ 0) 2 4 β := by
  have hcontA : Continuous (linFracModA h d h₀ d₀) := by
    simp only [linFracModA_def]
    exact continuous_const.mul (((continuous_const.mul
      ((continuous_const.inner continuous_id).add continuous_const).abs).add
        continuous_const).pow 2)
  rw [isGeneralizedLipschitzOn_iff]
  refine ⟨hcontA, continuous_const, continuous_const,
    fun z₁ ↦ mul_nonneg (by positivity) (sq_nonneg _),
    fun _ ↦ by rw [linFracModB_apply]; positivity,
    fun _ ↦ le_rfl,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  set C₀ : ℝ := 2 / d₀ ^ 3 * ‖d‖ ^ 2 * ‖h‖
  set A₀ : ℝ := 2 / d₀ ^ 3 * ‖d‖ ^ 2 * |⟪h, z₁⟫_ℝ + h₀| + 2 / d₀ ^ 2 * ‖d‖ * ‖h‖
  have hmvt : ‖linFracGrad r h d h₀ d₀ z₂ - linFracGrad r h d h₀ d₀ z₁‖ ≤
      (C₀ * ‖z₁ - z₂‖ + A₀) * ‖z₂ - z₁‖ := by
    refine (convex_segment z₁ z₂).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hasFDerivAt_linFracGrad r h d h₀ d₀
        (inner_add_pos_of_mem_fracHalfspace hd₀
          ((convex_fracHalfspace d).segment_subset hz₁ hz₂ hw)).ne').hasFDerivWithinAt)
      (fun w hw ↦ norm_linFracHess_le h d h₀ hd₀ hz₁ hz₂ hw)
      (left_mem_segment ℝ z₁ z₂) (right_mem_segment ℝ z₁ z₂)
  rw [norm_sub_rev z₂ z₁, norm_sub_rev (linFracGrad r h d h₀ d₀ z₂) _] at hmvt
  have hsq : ‖linFracGrad r h d h₀ d₀ z₁ - linFracGrad r h d h₀ d₀ z₂‖ ^ 2 ≤
      ((C₀ * ‖z₁ - z₂‖ + A₀) * ‖z₁ - z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmvt 2
  have hsplit : (C₀ * ‖z₁ - z₂‖ + A₀) ^ 2 ≤ 2 * (C₀ * ‖z₁ - z₂‖) ^ 2 + 2 * A₀ ^ 2 :=
    sq_add_two_le _ _
  have hC_eq : 2 * C₀ ^ 2 = linFracModB h d d₀ z₁ := by
    dsimp only [C₀]; rw [linFracModB_apply]; ring
  have hA_eq : 2 * A₀ ^ 2 = linFracModA h d h₀ d₀ z₁ := by
    dsimp only [A₀]; rw [linFracModA_apply]; field_simp [hd₀.ne']; ring
  have h4 : (‖z₁ - z₂‖ : ℝ) ^ (4 : ℝ) = ‖z₁ - z₂‖ ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.rpow_two, h4, zero_mul, add_zero]
  calc ‖linFracGrad r h d h₀ d₀ z₁ - linFracGrad r h d h₀ d₀ z₂‖ ^ 2
      ≤ (C₀ * ‖z₁ - z₂‖ + A₀) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
        simpa only [mul_pow] using hsq
    _ ≤ (2 * (C₀ * ‖z₁ - z₂‖) ^ 2 + 2 * A₀ ^ 2) * ‖z₁ - z₂‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsplit (sq_nonneg _)
    _ = 2 * A₀ ^ 2 * ‖z₁ - z₂‖ ^ 2 + 2 * C₀ ^ 2 * ‖z₁ - z₂‖ ^ 4 := by ring
    _ = linFracModA h d h₀ d₀ z₁ * ‖z₁ - z₂‖ ^ 2 + linFracModB h d d₀ z₁ * ‖z₁ - z₂‖ ^ 4 := by
        rw [hA_eq, hC_eq]

/-- Standing AFBF splitting assumptions for the linear-fractional problem `LinFracPro` in the
parallel-linear case $r = \eta d$ ($\eta \ge 0$). -/
theorem isAFBFStandingSplitting_linFrac_smul_left [CompleteSpace H] {η : ℝ} (hη : 0 ≤ η)
    (h d : H) (h₀ : ℝ) {d₀ LB τ β : ℝ} (hd₀ : 0 < d₀) (hLB : 0 < LB) (hτ : 0 < τ)
    (hβ : 2 ≤ β) :
    IsAFBFStandingSplitting (linFracGrad (η • d) h d h₀ d₀) 0
      (VariationalAnalysis.convexNormalCone (fracHalfspace d)) LB 1 τ 2 4 β
      (linFracModA h d h₀ d₀) (linFracModB h d d₀) (fun _ ↦ 0) :=
  isAFBFStandingSplitting_pseudoConvex (fracHalfspace_nonempty d) (isClosed_fracHalfspace d)
    (convex_fracHalfspace d)
    (isPseudoConvexWithGradOn_linFracObj_smul_left_halfspace hη h d h₀ hd₀)
    ((continuousOn_linFracGrad (η • d) h d h₀ d₀).mono
      fun _ hx ↦ (inner_add_pos_of_mem_fracHalfspace hd₀ hx).ne')
    hLB hτ zero_lt_two le_rfl (by norm_num) hβ
    (isGeneralizedLipschitzOn_linFracGrad (η • d) h d h₀ hd₀ β)

/-- Standing AFBF splitting assumptions for the linear-fractional problem `LinFracPro` in the
proportional-numerator case $h = \zeta d$ ($h_0 - \zeta d_0 \ge 0$). -/
theorem isAFBFStandingSplitting_linFrac_smul_right [CompleteSpace H] (r : H) {ζ h₀ d₀ LB τ β : ℝ}
    (hc : 0 ≤ h₀ - ζ * d₀) (hd₀ : 0 < d₀) (d : H) (hLB : 0 < LB) (hτ : 0 < τ)
    (hβ : 2 ≤ β) :
    IsAFBFStandingSplitting (linFracGrad r (ζ • d) d h₀ d₀) 0
      (VariationalAnalysis.convexNormalCone (fracHalfspace d)) LB 1 τ 2 4 β
      (linFracModA (ζ • d) d h₀ d₀) (linFracModB (ζ • d) d d₀) (fun _ ↦ 0) :=
  isAFBFStandingSplitting_pseudoConvex (fracHalfspace_nonempty d) (isClosed_fracHalfspace d)
    (convex_fracHalfspace d)
    (isPseudoConvexWithGradOn_linFracObj_smul_right_halfspace r hc hd₀ d)
    ((continuousOn_linFracGrad r (ζ • d) d h₀ d₀).mono
      fun _ hx ↦ (inner_add_pos_of_mem_fracHalfspace hd₀ hx).ne')
    hLB hτ zero_lt_two le_rfl (by norm_num) hβ
    (isGeneralizedLipschitzOn_linFracGrad r (ζ • d) d h₀ hd₀ β)

end LinearFractionalDiscrepancyAndBound

/-! ### Quadratic-Over-Linear Generalized Lipschitz Bound and Concrete Non-Vacuity -/

section QuadraticFractionalBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Leading generalized Lipschitz modulus $a(z_1)$ for quadratic-over-linear fractional
programs. -/
noncomputable def quadFracModA (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) (z₁ : H) : ℝ :=
  3 * (‖Q‖ / d₀ +
    (2 * ‖d‖ ^ 2 / d₀ ^ 3) * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) +
    (2 * ‖d‖ / d₀ ^ 2) * ‖Q z₁ - h‖) ^ 2

/-- Definitional unfolding of `quadFracModA`. -/
theorem quadFracModA_def (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) :
    quadFracModA Q h d h₀ d₀ = fun z₁ ↦
      3 * (‖Q‖ / d₀ +
        (2 * ‖d‖ ^ 2 / d₀ ^ 3) * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) +
        (2 * ‖d‖ / d₀ ^ 2) * ‖Q z₁ - h‖) ^ 2 := by rfl

@[simp, grind =] theorem quadFracModA_apply (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) (z₁ : H) :
    quadFracModA Q h d h₀ d₀ z₁ =
      3 * (‖Q‖ / d₀ +
        (2 * ‖d‖ ^ 2 / d₀ ^ 3) * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) +
        (2 * ‖d‖ / d₀ ^ 2) * ‖Q z₁ - h‖) ^ 2 := by rfl

/-- Quartic generalized Lipschitz modulus $b(z_1)$ for quadratic-over-linear fractional
programs. -/
noncomputable def quadFracModB (Q : H →L[ℝ] H) (h d : H) (d₀ : ℝ) (_z₁ : H) : ℝ :=
  12 * ((‖d‖ ^ 2 / d₀ ^ 3) * ‖h‖ + (‖d‖ / d₀ ^ 2) * ‖Q‖) ^ 2

/-- Definitional unfolding of `quadFracModB`. -/
theorem quadFracModB_def (Q : H →L[ℝ] H) (h d : H) (d₀ : ℝ) :
    quadFracModB Q h d d₀ =
      fun _z₁ ↦ 12 * ((‖d‖ ^ 2 / d₀ ^ 3) * ‖h‖ + (‖d‖ / d₀ ^ 2) * ‖Q‖) ^ 2 := by rfl

@[simp, grind =] theorem quadFracModB_apply (Q : H →L[ℝ] H) (h d : H) (d₀ : ℝ) (z₁ : H) :
    quadFracModB Q h d d₀ z₁ =
      12 * ((‖d‖ ^ 2 / d₀ ^ 3) * ‖h‖ + (‖d‖ / d₀ ^ 2) * ‖Q‖) ^ 2 := by rfl

/-- Sextic generalized Lipschitz modulus $c(z_1) = \frac{12 \|d\|^4}{d_0^6} \|Q\|^2$ for
quadratic-over-linear fractional programs. -/
noncomputable def quadFracModC (Q : H →L[ℝ] H) (d : H) (d₀ : ℝ) (_z₁ : H) : ℝ :=
  (12 * ‖d‖ ^ 4 / d₀ ^ 6) * ‖Q‖ ^ 2

/-- Definitional unfolding of `quadFracModC`. -/
theorem quadFracModC_def (Q : H →L[ℝ] H) (d : H) (d₀ : ℝ) :
    quadFracModC Q d d₀ = fun _z₁ ↦ (12 * ‖d‖ ^ 4 / d₀ ^ 6) * ‖Q‖ ^ 2 := by rfl

@[simp, grind =] theorem quadFracModC_apply (Q : H →L[ℝ] H) (d : H) (d₀ : ℝ) (z₁ : H) :
    quadFracModC Q d d₀ z₁ = (12 * ‖d‖ ^ 4 / d₀ ^ 6) * ‖Q‖ ^ 2 := by rfl

/-- Hessian operator $\nabla^2 f(x)$ of `quadFracObj Q h d h₀ d₀`. -/
noncomputable def quadFracHess (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) (x : H) : H →L[ℝ] H :=
  (⟪d, x⟫_ℝ + d₀)⁻¹ • Q +
    ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ •
      ((2 * quadFracObj Q h d h₀ d₀ x) • (innerSL ℝ d).smulRight d -
        (innerSL ℝ d).smulRight (Q x - h) - (innerSL ℝ (Q x - h)).smulRight d)

/-- Definitional unfolding of `quadFracHess`. -/
theorem quadFracHess_def (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) :
    quadFracHess Q h d h₀ d₀ = fun x ↦
      (⟪d, x⟫_ℝ + d₀)⁻¹ • Q +
        ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ •
          ((2 * quadFracObj Q h d h₀ d₀ x) • (innerSL ℝ d).smulRight d -
            (innerSL ℝ d).smulRight (Q x - h) - (innerSL ℝ (Q x - h)).smulRight d) := by rfl

@[simp, grind =] theorem quadFracHess_apply (Q : H →L[ℝ] H) (h d : H) (h₀ d₀ : ℝ) (x v : H) :
    quadFracHess Q h d h₀ d₀ x v =
      (⟪d, x⟫_ℝ + d₀)⁻¹ • Q v +
        ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ •
          ((2 * (((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀) / (⟪d, x⟫_ℝ + d₀)) * ⟪d, v⟫_ℝ) • d -
            ⟪d, v⟫_ℝ • (Q x - h) - ⟪Q x - h, v⟫_ℝ • d) := by
  simp [quadFracHess_def, smul_smul, inner_sub_left]

/-- Fréchet derivative of `quadFracGrad Q h d h₀ d₀` at any point where
$\langle d, x \rangle + d_0 \neq 0$ and $Q$ is symmetric. -/
theorem hasFDerivAt_quadFracGrad {Q : H →L[ℝ] H} (hQ : Q.IsSymmetric) (h d : H) (h₀ d₀ : ℝ)
    {x : H} (hx : ⟪d, x⟫_ℝ + d₀ ≠ 0) :
    HasFDerivAt (quadFracGrad Q h d h₀ d₀) (quadFracHess Q h d h₀ d₀ x) x := by
  have haff : HasFDerivAt (fun y : H ↦ ⟪d, y⟫_ℝ + d₀) (innerSL ℝ d) x := by
    simpa using (innerSL ℝ d).hasFDerivAt.add_const d₀
  have hinv := hasFDerivAt_inv_sq haff hx
  have hg : HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ - ⟪h, y⟫_ℝ + h₀)
      (innerSL ℝ (Q x - h)) x := by
    simpa only [map_sub, innerSL_apply_apply] using
      ((hasFDerivAt_quadForm hQ x).fun_sub (innerSL ℝ h).hasFDerivAt).add_const h₀
  have hnum1 : HasFDerivAt (fun y : H ↦ (⟪d, y⟫_ℝ + d₀) • (Q y - h))
      ((⟪d, x⟫_ℝ + d₀) • Q + (innerSL ℝ d).smulRight (Q x - h)) x :=
    haff.fun_smul (Q.hasFDerivAt.sub_const h)
  have hnum2 : HasFDerivAt (fun y : H ↦ ((1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ - ⟪h, y⟫_ℝ + h₀) • d)
      ((innerSL ℝ (Q x - h)).smulRight d) x := hg.smul_const d
  have hprod := hinv.fun_smul (hnum1.fun_sub hnum2)
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, quadFracHess_apply, smul_eq_mul]
  set ℓ : ℝ := ⟪d, x⟫_ℝ + d₀
  set g : ℝ := (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ - ⟪h, x⟫_ℝ + h₀
  have hq : (ℓ ^ 2)⁻¹ * ℓ = ℓ⁻¹ := by field_simp [hx]
  have hr : (ℓ ^ 2)⁻¹ * ⟪d, v⟫_ℝ + -2 * (ℓ ^ 3)⁻¹ * ℓ * ⟪d, v⟫_ℝ =
      -((ℓ ^ 2)⁻¹ * ⟪d, v⟫_ℝ) := by field_simp [hx]; ring
  have hd : 2 * (ℓ ^ 3)⁻¹ * g * ⟪d, v⟫_ℝ = (ℓ ^ 2)⁻¹ * (2 * (g / ℓ) * ⟪d, v⟫_ℝ) := by
    field_simp [hx]
  calc _ = ((ℓ ^ 2)⁻¹ * ℓ) • Q v +
        (((ℓ ^ 2)⁻¹ * ⟪d, v⟫_ℝ + -2 * (ℓ ^ 3)⁻¹ * ℓ * ⟪d, v⟫_ℝ) • (Q x - h) +
          (2 * (ℓ ^ 3)⁻¹ * g * ⟪d, v⟫_ℝ) • d - ((ℓ ^ 2)⁻¹ * ⟪Q x - h, v⟫_ℝ) • d) := by
        module
    _ = ℓ⁻¹ • Q v + (ℓ ^ 2)⁻¹ •
        ((2 * (g / ℓ) * ⟪d, v⟫_ℝ) • d - ⟪d, v⟫_ℝ • (Q x - h) - ⟪Q x - h, v⟫_ℝ • d) := by
        rw [hq, hr, hd]; module

/-- Uniform segment operator-norm bound on `quadFracHess Q h d h₀ d₀ w` for $w \in [z_1, z_2]$
with $z_1, z_2 \in \mathrm{fracHalfspace}(d)$ and $d_0 > 0$. -/
theorem norm_quadFracHess_le (Q : H →L[ℝ] H) (h d : H) (h₀ : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {z₁ z₂ w : H} (hz₁ : z₁ ∈ fracHalfspace d) (hz₂ : z₂ ∈ fracHalfspace d)
    (hw : w ∈ segment ℝ z₁ z₂) :
    ‖quadFracHess Q h d h₀ d₀ w‖ ≤
      (‖Q‖ / d₀ + (2 * ‖d‖ ^ 2 / d₀ ^ 3) * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) +
        (2 * ‖d‖ / d₀ ^ 2) * ‖Q z₁ - h‖) +
      ((2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖h‖ + (2 * ‖d‖ / d₀ ^ 2) * ‖Q‖) * ‖z₁ - z₂‖ +
      ((2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖Q‖) * ‖z₁ - z₂‖ ^ 2 := by
  have hw_mem : w ∈ fracHalfspace d := (convex_fracHalfspace d).segment_subset hz₁ hz₂ hw
  have hℓ_ge : d₀ ≤ ⟪d, w⟫_ℝ + d₀ := le_inner_add_of_mem_fracHalfspace d₀ hw_mem
  have hℓ_pos : 0 < ⟪d, w⟫_ℝ + d₀ := hd₀.trans_le hℓ_ge
  have hw_seg : ‖w - z₁‖ ≤ ‖z₁ - z₂‖ := norm_sub_le_of_mem_segment hw
  set ℓ : ℝ := ⟪d, w⟫_ℝ + d₀
  have hsplit : ‖quadFracHess Q h d h₀ d₀ w‖ ≤ ‖ℓ⁻¹ • Q‖ +
      ‖(ℓ ^ 2)⁻¹ • ((2 * quadFracObj Q h d h₀ d₀ w) • (innerSL ℝ d).smulRight d)‖ +
      ‖(ℓ ^ 2)⁻¹ • ((innerSL ℝ d).smulRight (Q w - h) + (innerSL ℝ (Q w - h)).smulRight d)‖ := by
    rw [quadFracHess_def, add_assoc]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have heq : (2 * quadFracObj Q h d h₀ d₀ w) • (innerSL ℝ d).smulRight d -
        (innerSL ℝ d).smulRight (Q w - h) - (innerSL ℝ (Q w - h)).smulRight d =
        (2 * quadFracObj Q h d h₀ d₀ w) • (innerSL ℝ d).smulRight d -
          ((innerSL ℝ d).smulRight (Q w - h) + (innerSL ℝ (Q w - h)).smulRight d) := by abel
    rw [heq, smul_sub]
    exact norm_sub_le _ _
  have ht1 : ‖ℓ⁻¹ • Q‖ ≤ ‖Q‖ / d₀ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ_pos.le), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg Q) hd₀ hℓ_ge
  have ht2_num : |⟪w, Q w⟫_ℝ - 2 * ⟪h, w⟫_ℝ + 2 * h₀| ≤
      2 * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) + 2 * ‖h‖ * ‖z₁ - z₂‖ +
        2 * ‖Q‖ * ‖z₁ - z₂‖ ^ 2 := by
    have hqw : |⟪w, Q w⟫_ℝ| ≤ ‖Q‖ * ‖w‖ ^ 2 :=
      (abs_real_inner_le_norm w (Q w)).trans
        (by nlinarith [Q.le_opNorm w, norm_nonneg w])
    have hw_sq : ‖w‖ ^ 2 ≤ 2 * ‖z₁‖ ^ 2 + 2 * ‖z₁ - z₂‖ ^ 2 := by
      have htri : ‖w‖ ≤ ‖z₁‖ + ‖w - z₁‖ := by
        simpa only [add_sub_cancel] using norm_add_le z₁ (w - z₁)
      have hle : ‖w‖ ^ 2 ≤ (‖z₁‖ + ‖z₁ - z₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) (htri.trans (add_le_add le_rfl hw_seg)) 2
      exact hle.trans (sq_add_two_le _ _)
    have hhw : |⟪h, w⟫_ℝ - h₀| ≤ |⟪h, z₁⟫_ℝ - h₀| + ‖h‖ * ‖z₁ - z₂‖ := by
      rw [show ⟪h, w⟫_ℝ - h₀ = (⟪h, z₁⟫_ℝ - h₀) + ⟪h, w - z₁⟫_ℝ by rw [inner_sub_right]; ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl
        ((abs_real_inner_le_norm h (w - z₁)).trans
          (mul_le_mul_of_nonneg_left hw_seg (norm_nonneg h))))
    have habs : |⟪w, Q w⟫_ℝ - 2 * ⟪h, w⟫_ℝ + 2 * h₀| ≤ |⟪w, Q w⟫_ℝ| + 2 * |⟪h, w⟫_ℝ - h₀| := by
      rw [show ⟪w, Q w⟫_ℝ - 2 * ⟪h, w⟫_ℝ + 2 * h₀ = ⟪w, Q w⟫_ℝ + (-(2 * (⟪h, w⟫_ℝ - h₀))) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hq_norm : ‖Q‖ * ‖w‖ ^ 2 ≤ ‖Q‖ * (2 * ‖z₁‖ ^ 2 + 2 * ‖z₁ - z₂‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hw_sq (norm_nonneg Q)
    linarith
  have ht2 : ‖(ℓ ^ 2)⁻¹ • ((2 * quadFracObj Q h d h₀ d₀ w) • (innerSL ℝ d).smulRight d)‖ ≤
      (2 * ‖d‖ ^ 2 / d₀ ^ 3) * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) +
        (2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖h‖ * ‖z₁ - z₂‖ +
        (2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖Q‖ * ‖z₁ - z₂‖ ^ 2 := by
    have hcoef : (ℓ ^ 2)⁻¹ * (2 * quadFracObj Q h d h₀ d₀ w) =
        (⟪w, Q w⟫_ℝ - 2 * ⟪h, w⟫_ℝ + 2 * h₀) / ℓ ^ 3 := by
      rw [quadFracObj_apply]
      dsimp only [ℓ]
      field_simp [hℓ_pos.ne']
    rw [smul_smul, hcoef, norm_smul, norm_smulRight_innerSL, ← sq, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos hℓ_pos 3)]
    have hpow : d₀ ^ 3 ≤ ℓ ^ 3 := by gcongr
    have hdiv : |⟪w, Q w⟫_ℝ - 2 * ⟪h, w⟫_ℝ + 2 * h₀| / ℓ ^ 3 ≤
        |⟪w, Q w⟫_ℝ - 2 * ⟪h, w⟫_ℝ + 2 * h₀| / d₀ ^ 3 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hd₀ 3) hpow
    calc (|⟪w, Q w⟫_ℝ - 2 * ⟪h, w⟫_ℝ + 2 * h₀| / ℓ ^ 3) * ‖d‖ ^ 2
        ≤ (|⟪w, Q w⟫_ℝ - 2 * ⟪h, w⟫_ℝ + 2 * h₀| / d₀ ^ 3) * ‖d‖ ^ 2 := by gcongr
      _ ≤ ((2 * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) + 2 * ‖h‖ * ‖z₁ - z₂‖ +
            2 * ‖Q‖ * ‖z₁ - z₂‖ ^ 2) / d₀ ^ 3) * ‖d‖ ^ 2 := by gcongr
      _ = (2 * ‖d‖ ^ 2 / d₀ ^ 3) * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) +
            (2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖h‖ * ‖z₁ - z₂‖ +
            (2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖Q‖ * ‖z₁ - z₂‖ ^ 2 := by ring
  have ht3 : ‖(ℓ ^ 2)⁻¹ •
        ((innerSL ℝ d).smulRight (Q w - h) + (innerSL ℝ (Q w - h)).smulRight d)‖ ≤
      (2 * ‖d‖ / d₀ ^ 2) * ‖Q z₁ - h‖ + (2 * ‖d‖ / d₀ ^ 2) * ‖Q‖ * ‖z₁ - z₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hsum : ‖(innerSL ℝ d).smulRight (Q w - h) + (innerSL ℝ (Q w - h)).smulRight d‖ ≤
        2 * ‖d‖ * ‖Q w - h‖ := by
      calc ‖(innerSL ℝ d).smulRight (Q w - h) + (innerSL ℝ (Q w - h)).smulRight d‖
          ≤ ‖(innerSL ℝ d).smulRight (Q w - h)‖ + ‖(innerSL ℝ (Q w - h)).smulRight d‖ :=
            norm_add_le _ _
        _ = 2 * ‖d‖ * ‖Q w - h‖ := by
            rw [norm_smulRight_innerSL, norm_smulRight_innerSL]; ring
    have hQw : ‖Q w - h‖ ≤ ‖Q z₁ - h‖ + ‖Q‖ * ‖z₁ - z₂‖ := by
      rw [show Q w - h = (Q z₁ - h) + Q (w - z₁) by rw [map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw_seg (norm_nonneg Q))))
    have hinv : (ℓ ^ 2)⁻¹ ≤ (d₀ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hd₀) (by gcongr)
    calc (ℓ ^ 2)⁻¹ * ‖(innerSL ℝ d).smulRight (Q w - h) + (innerSL ℝ (Q w - h)).smulRight d‖
        ≤ (d₀ ^ 2)⁻¹ * (2 * ‖d‖ * ‖Q w - h‖) :=
          mul_le_mul hinv hsum (norm_nonneg _) (inv_nonneg.mpr (sq_nonneg _))
      _ ≤ (d₀ ^ 2)⁻¹ * (2 * ‖d‖ * (‖Q z₁ - h‖ + ‖Q‖ * ‖z₁ - z₂‖)) := by gcongr
      _ = (2 * ‖d‖ / d₀ ^ 2) * ‖Q z₁ - h‖ + (2 * ‖d‖ / d₀ ^ 2) * ‖Q‖ * ‖z₁ - z₂‖ := by
          rw [div_eq_mul_inv]; ring
  linarith

/-- Mean-value norm difference bound for `quadFracGrad` on `fracHalfspace d`. -/
theorem norm_quadFracGrad_sub_le {Q : H →L[ℝ] H} (hQ_sym : Q.IsSymmetric) (h d : H) (h₀ : ℝ)
    {d₀ : ℝ} (hd₀ : 0 < d₀) {z₁ z₂ : H} (hz₁ : z₁ ∈ fracHalfspace d)
    (hz₂ : z₂ ∈ fracHalfspace d) :
    ‖quadFracGrad Q h d h₀ d₀ z₁ - quadFracGrad Q h d h₀ d₀ z₂‖ ≤
      ((‖Q‖ / d₀ + (2 * ‖d‖ ^ 2 / d₀ ^ 3) * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) +
          (2 * ‖d‖ / d₀ ^ 2) * ‖Q z₁ - h‖) +
        ((2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖h‖ + (2 * ‖d‖ / d₀ ^ 2) * ‖Q‖) * ‖z₁ - z₂‖ +
        ((2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖Q‖) * ‖z₁ - z₂‖ ^ 2) * ‖z₁ - z₂‖ := by
  have hmvt := (convex_segment z₁ z₂).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw ↦ (hasFDerivAt_quadFracGrad hQ_sym h d h₀ d₀
      (inner_add_pos_of_mem_fracHalfspace hd₀
        ((convex_fracHalfspace d).segment_subset hz₁ hz₂ hw)).ne').hasFDerivWithinAt)
    (fun w hw ↦ norm_quadFracHess_le Q h d h₀ hd₀ hz₁ hz₂ hw)
    (left_mem_segment ℝ z₁ z₂) (right_mem_segment ℝ z₁ z₂)
  rwa [norm_sub_rev z₂ z₁, norm_sub_rev (quadFracGrad Q h d h₀ d₀ z₂) _] at hmvt

/-- Generalized Lipschitz regularity (`IsGeneralizedLipschitzOn`) of `quadFracGrad Q h d h₀ d₀`
on `fracHalfspace d` with $(\mu, \theta, \beta) = (2, 4, 6)$ and moduli `quadFracModA`,
`quadFracModB`, `quadFracModC`. -/
theorem isGeneralizedLipschitzOn_quadFracGrad {Q : H →L[ℝ] H} (hQ_sym : Q.IsSymmetric)
    (h d : H) (h₀ : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    IsGeneralizedLipschitzOn (fracHalfspace d) (quadFracGrad Q h d h₀ d₀)
      (quadFracModA Q h d h₀ d₀) (quadFracModB Q h d d₀) (quadFracModC Q d d₀) 2 4 6 := by
  have hcontA : Continuous (quadFracModA Q h d h₀ d₀) := by
    simp only [quadFracModA_def]
    have hnorm_sq : Continuous fun x : H ↦ ‖x‖ ^ 2 := continuous_norm.pow 2
    have hterm1 : Continuous fun x : H ↦
        (2 * ‖d‖ ^ 2 / d₀ ^ 3) * (‖Q‖ * ‖x‖ ^ 2 + |⟪h, x⟫_ℝ - h₀|) :=
      continuous_const.mul ((continuous_const.mul hnorm_sq).add
        ((continuous_const.inner continuous_id).sub continuous_const).abs)
    have hterm2 : Continuous fun x : H ↦ (2 * ‖d‖ / d₀ ^ 2) * ‖Q x - h‖ :=
      continuous_const.mul (Q.continuous.sub continuous_const).norm
    exact continuous_const.mul (((continuous_const.add hterm1).add hterm2).pow 2)
  rw [isGeneralizedLipschitzOn_iff]
  refine ⟨hcontA, continuous_const, continuous_const,
    fun z₁ ↦ mul_nonneg (by norm_num) (sq_nonneg _),
    fun _ ↦ by rw [quadFracModB_apply]; positivity,
    fun _ ↦ by rw [quadFracModC_apply]; positivity,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  set A₀ : ℝ := ‖Q‖ / d₀ + (2 * ‖d‖ ^ 2 / d₀ ^ 3) * (‖Q‖ * ‖z₁‖ ^ 2 + |⟪h, z₁⟫_ℝ - h₀|) +
    (2 * ‖d‖ / d₀ ^ 2) * ‖Q z₁ - h‖
  set B₀ : ℝ := (2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖h‖ + (2 * ‖d‖ / d₀ ^ 2) * ‖Q‖
  set C₀ : ℝ := (2 * ‖d‖ ^ 2 / d₀ ^ 3) * ‖Q‖
  have hsq : ‖quadFracGrad Q h d h₀ d₀ z₁ - quadFracGrad Q h d h₀ d₀ z₂‖ ^ 2 ≤
      ((A₀ + B₀ * ‖z₁ - z₂‖ + C₀ * ‖z₁ - z₂‖ ^ 2) * ‖z₁ - z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_quadFracGrad_sub_le hQ_sym h d h₀ hd₀ hz₁ hz₂) 2
  have hsplit : (A₀ + B₀ * ‖z₁ - z₂‖ + C₀ * ‖z₁ - z₂‖ ^ 2) ^ 2 ≤
      3 * A₀ ^ 2 + 3 * (B₀ * ‖z₁ - z₂‖) ^ 2 + 3 * (C₀ * ‖z₁ - z₂‖ ^ 2) ^ 2 :=
    sq_add_three_le _ _ _
  have hA_eq : 3 * A₀ ^ 2 = quadFracModA Q h d h₀ d₀ z₁ := rfl
  have hB_eq : 3 * B₀ ^ 2 = quadFracModB Q h d d₀ z₁ := by
    dsimp only [B₀]; rw [quadFracModB_apply]; ring
  have hC_eq : 3 * C₀ ^ 2 = quadFracModC Q d d₀ z₁ := by
    dsimp only [C₀]; rw [quadFracModC_apply]; ring
  have h4 : (‖z₁ - z₂‖ : ℝ) ^ (4 : ℝ) = ‖z₁ - z₂‖ ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h6 : (‖z₁ - z₂‖ : ℝ) ^ (6 : ℝ) = ‖z₁ - z₂‖ ^ 6 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.rpow_two, h4, h6]
  calc ‖quadFracGrad Q h d h₀ d₀ z₁ - quadFracGrad Q h d h₀ d₀ z₂‖ ^ 2
      ≤ (A₀ + B₀ * ‖z₁ - z₂‖ + C₀ * ‖z₁ - z₂‖ ^ 2) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
        simpa only [mul_pow] using hsq
    _ ≤ (3 * A₀ ^ 2 + 3 * (B₀ * ‖z₁ - z₂‖) ^ 2 + 3 * (C₀ * ‖z₁ - z₂‖ ^ 2) ^ 2) *
          ‖z₁ - z₂‖ ^ 2 := mul_le_mul_of_nonneg_right hsplit (sq_nonneg _)
    _ = 3 * A₀ ^ 2 * ‖z₁ - z₂‖ ^ 2 + 3 * B₀ ^ 2 * ‖z₁ - z₂‖ ^ 4 +
          3 * C₀ ^ 2 * ‖z₁ - z₂‖ ^ 6 := by ring
    _ = quadFracModA Q h d h₀ d₀ z₁ * ‖z₁ - z₂‖ ^ 2 + quadFracModB Q h d d₀ z₁ * ‖z₁ - z₂‖ ^ 4 +
          quadFracModC Q d d₀ z₁ * ‖z₁ - z₂‖ ^ 6 := by rw [hA_eq, hB_eq, hC_eq]

/-- Standing AFBF splitting assumptions for the quadratic-over-linear fractional program
`QuadFracPro` when $Q$ is symmetric positive semidefinite and $d_0 > 0$. -/
theorem isAFBFStandingSplitting_quadFrac [CompleteSpace H] {Q : H →L[ℝ] H}
    (hQ_sym : Q.IsSymmetric) (hQ_psd : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) (h d : H) (h₀ : ℝ)
    {d₀ LB τ : ℝ} (hd₀ : 0 < d₀) (hLB : 0 < LB) (hτ : 0 < τ) :
    IsAFBFStandingSplitting (quadFracGrad Q h d h₀ d₀) 0
      (VariationalAnalysis.convexNormalCone (fracHalfspace d)) LB 1 τ 2 4 6
      (quadFracModA Q h d h₀ d₀) (quadFracModB Q h d d₀) (quadFracModC Q d d₀) :=
  isAFBFStandingSplitting_pseudoConvex (fracHalfspace_nonempty d) (isClosed_fracHalfspace d)
    (convex_fracHalfspace d) (isPseudoConvexWithGradOn_quadFracObj hQ_sym hQ_psd h d h₀ hd₀)
    ((continuousOn_quadFracGrad Q h d h₀ d₀).mono
      fun _ hx ↦ (inner_add_pos_of_mem_fracHalfspace hd₀ hx).ne')
    hLB hτ zero_lt_two le_rfl (by norm_num) (by norm_num)
    (isGeneralizedLipschitzOn_quadFracGrad hQ_sym h d h₀ hd₀)

/-- Concrete non-vacuity witness for quadratic-over-linear fractional programming on
`EuclideanSpace ℝ (Fin 2)`: with $Q = \mathrm{id}$, $h = !₂[0, 1]$, $d = !₂[1, 0]$, $h_0 = 2$, and
$d_0 = 1$, all AFBF standing splitting hypotheses hold on `fracHalfspace d`,
$\bar{z} = !₂[1, 1]$ is a zero of `threeOpSum (quadFracGrad ...) 0 (convexNormalCone ...)` and
globally minimizes `quadFracObj` on `fracHalfspace d`, while
$x_0 = 0 \in \mathrm{fracHalfspace}(d)$ is distinct from $\bar{z}$ with
$\nabla f(x_0) \neq 0$. -/
theorem exists_nontrivial_quadFrac_afbfStandingSplitting :
    let Q := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let h : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let d : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let h₀ : ℝ := 2
    let d₀ : ℝ := 1
    let zBar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    IsAFBFStandingSplitting (quadFracGrad Q h d h₀ d₀) 0
      (VariationalAnalysis.convexNormalCone (fracHalfspace d)) 1 1 1 2 4 6
      (quadFracModA Q h d h₀ d₀) (quadFracModB Q h d d₀) (quadFracModC Q d d₀) ∧
    zBar ∈ zeroSet
      (threeOpSum (quadFracGrad Q h d h₀ d₀) 0
        (VariationalAnalysis.convexNormalCone (fracHalfspace d))) ∧
    IsMinOn (quadFracObj Q h d h₀ d₀) (fracHalfspace d) zBar ∧
    x₀ ∈ fracHalfspace d ∧
    x₀ ≠ zBar ∧
    quadFracGrad Q h d h₀ d₀ x₀ ≠ 0 := by
  dsimp only
  set Q := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  set h : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  set d : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set zBar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hQ_sym : Q.IsSymmetric := fun _ _ ↦ by simp [Q]
  have hQ_psd : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪x, Q x⟫_ℝ := fun _ ↦ real_inner_self_nonneg
  have hstand := isAFBFStandingSplitting_quadFrac hQ_sym hQ_psd h d 2 zero_lt_one zero_lt_one
    zero_lt_one
  have hdz : ⟪d, zBar⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [d, zBar]
  have hhz : ⟪h, zBar⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [h, zBar]
  have hzz : ⟪zBar, zBar⟫_ℝ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [zBar]
  have hzBar_mem : zBar ∈ fracHalfspace d := by rw [mem_fracHalfspace_iff, hdz]; norm_num
  have hQz_sub : Q zBar - h = d := by
    ext i
    fin_cases i <;> simp [Q, zBar, h, d]
  have hgrad_z : quadFracGrad Q h d 2 1 zBar = 0 := by
    rw [quadFracGrad_apply, hQz_sub, hdz, hhz, show Q zBar = zBar by rfl, hzz]
    norm_num
  have hzer : zBar ∈ zeroSet (threeOpSum (quadFracGrad Q h d 2 1) 0
      (VariationalAnalysis.convexNormalCone (fracHalfspace d))) := by
    rw [mem_zeroSet_threeOpSum_convexNormalCone_iff_vi]
    exact ⟨hzBar_mem, fun _ _ ↦ by rw [hgrad_z, inner_zero_left]⟩
  have hmin : IsMinOn (quadFracObj Q h d 2 1) (fracHalfspace d) zBar :=
    (mem_zeroSet_threeOpSum_convexNormalCone_iff_isMinOn (convex_fracHalfspace d)
      (isPseudoConvexWithGradOn_quadFracObj hQ_sym hQ_psd h d 2 zero_lt_one)).mp hzer |>.2
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ zBar := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [zBar] at h0
  have hgrad_x₀ : quadFracGrad Q h d 2 1 0 ≠ 0 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [quadFracGrad_apply] at h0
    simp [Q, h, d] at h0
  exact ⟨hstand, hzer, hmin, zero_mem_fracHalfspace d, hne, hgrad_x₀⟩

end QuadraticFractionalBound

end Papers.arxiv_2503_01070
