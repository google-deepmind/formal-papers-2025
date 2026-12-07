module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Extension of a problem of Euler in Lorentz-Minkowski plane", arXiv:2508.17314
   (arXiv:2508.17314v1), https://arxiv.org/abs/2508.17314,
   DOI: https://doi.org/10.1016/j.exmath.2026.125811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2508_17314.ConstantCurvature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact

/-!
# Maximum Principle, Non-Closed Spacelike Curves, and $\alpha > 1$ Bound

Elliptic comparison principle for the shifted $\alpha$-curvature $\overline{\kappa}$, non-existence
of closed $C^1$ spacelike curves, and the sharp $\alpha > 1$ lower bound for properly immersed
$\alpha$-stationary spacelike curves in $\mathcal{C}^-$ far from the lightlike cone for
`arXiv:2508.17314v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_17314.shiftedAlphaCurvature`,
  `Papers.arxiv_2508_17314.shiftedAlphaCurvature_eq_zero_iff`,
  `Papers.arxiv_2508_17314.shiftedAlphaCurvature_graph_le_of_tangent`
- `Papers.arxiv_2508_17314.ne_endpoints_of_isSpacelikeC1On`
- `Papers.arxiv_2508_17314.mem_hyperbolicCircleSet_zero_of_isAlphaStationaryOn_one`,
  `Papers.arxiv_2508_17314.one_lt_of_isAlphaStationaryOn_upperShiftedCone`,
  `Papers.arxiv_2508_17314.one_lt_of_isAlphaStationaryOn_farFromLightlikeCone`,
  `Papers.arxiv_2508_17314.counterexample_literalShiftedCone_alpha_one`,
  `Papers.arxiv_2508_17314.remark_two_stationary_hyperbolicCircle_upperShiftedCone`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`):
  Section 2 (lines 244--267), Theorem 2.4 (`\label{t24}`, lines 252--264), and Remark 2.5
  (lines 266--267).

## Formalization Notes

In Section 2 (lines 248--256 of `arXiv:2508.17314v1`), the literal shifted cone
$\mathcal{C}_\delta = \{(x, y) : x^2 - (y - \delta)^2 < 0\}$ (`literalShiftedCone`) contains the
entire lower origin-centered hyperbolic circle $s \mapsto (\sinh s, -\cosh s)$, which is a
properly immersed $1$-stationary spacelike curve in $\mathcal{C}^-$ with $\alpha = 1 \not> 1$
(`counterexample_literalShiftedCone_alpha_one`). Theorem 2.4 holds on `upperShiftedCone δ`
($\mathcal{C}_\delta^+$, used in line 256 of the paper's proof) and on the reflection-symmetric
locus `farFromLightlikeCone δ` (`one_lt_of_isAlphaStationaryOn_upperShiftedCone` and
`one_lt_of_isAlphaStationaryOn_farFromLightlikeCone`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Shifted $\alpha$-Curvature and Tangential Comparison Principle -/

section ShiftedCurvatureComparison

/-- Shifted $\alpha$-curvature operator
$\overline{\kappa}_\alpha(\gamma)(s) = \kappa(s) + \alpha \langle N(s), \gamma(s)\rangle /
|Q(\gamma(s))|$. -/
def shiftedAlphaCurvature (α : ℝ) (γ : ℝ → ℝ × ℝ) (s : ℝ) : ℝ :=
  lorentzCurvature γ s + α * lorentzPlaneBilin (lorentzUnitNormal γ s) (γ s) /
    |lorentzPlaneQuad (γ s)|

theorem shiftedAlphaCurvature_def (α : ℝ) (γ : ℝ → ℝ × ℝ) :
    shiftedAlphaCurvature α γ = fun s ↦ lorentzCurvature γ s +
      α * lorentzPlaneBilin (lorentzUnitNormal γ s) (γ s) / |lorentzPlaneQuad (γ s)| := by rfl

@[simp, grind =] theorem shiftedAlphaCurvature_apply (α : ℝ) (γ : ℝ → ℝ × ℝ) (s : ℝ) :
    shiftedAlphaCurvature α γ s = lorentzCurvature γ s +
      α * lorentzPlaneBilin (lorentzUnitNormal γ s) (γ s) / |lorentzPlaneQuad (γ s)| := by rfl

/-- Vanishing of `shiftedAlphaCurvature α γ s` is equivalent to `IsAlphaStationaryEqAt α γ s`. -/
theorem shiftedAlphaCurvature_eq_zero_iff {α : ℝ} {γ : ℝ → ℝ × ℝ} {s : ℝ} :
    shiftedAlphaCurvature α γ s = 0 ↔ IsAlphaStationaryEqAt α γ s := by
  rw [shiftedAlphaCurvature_apply, isAlphaStationaryEqAt_iff]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Along an origin-centered hyperbolic circle branch `hyperbolicCircleParam 0 r σ`
($r > 0$, $\sigma^2 = 1$), $\overline{\kappa}_\alpha = \sigma (1 - \alpha) / r$. -/
theorem shiftedAlphaCurvature_hyperbolicCircleParam_zero (α : ℝ) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    shiftedAlphaCurvature α (hyperbolicCircleParam 0 r σ) s = σ * (1 - α) / r := by
  have hq : lorentzPlaneQuad (hyperbolicCircleParam 0 r σ s) = -r ^ 2 := by
    simpa [mem_hyperbolicCircleSet_iff] using hyperbolicCircleParam_mem_hyperbolicCircleSet 0 r hσ s
  have hbilin : lorentzPlaneBilin (lorentzUnitNormal (hyperbolicCircleParam 0 r σ) s)
      (hyperbolicCircleParam 0 r σ s) = -σ * r := by
    rw [lorentzUnitNormal_hyperbolicCircleParam 0 hr hσ s, hyperbolicCircleParam_apply,
      lorentzPlaneBilin_apply]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_add]
    linear_combination -σ * r * Real.cosh_sq_sub_sinh_sq s
  rw [shiftedAlphaCurvature_apply, lorentzCurvature_hyperbolicCircleParam 0 hr hσ s, hbilin, hq,
    abs_neg, abs_of_pos (sq_pos_of_pos hr)]
  field_simp [hr.ne']
  ring

private theorem deriv_deriv_nonneg_of_isLocalMin {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) (hx₀ : x₀ ∈ I) (hmin : IsLocalMin f x₀) :
    0 ≤ deriv (deriv f) x₀ := by
  by_contra hlt; push Not at hlt
  have hd0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hdf' : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀ :=
    (differentiableAt_deriv_of_contDiffOn_two hI hf hx₀).hasDerivAt
  have hslope_neg : ∀ᶠ c in 𝓝[≠] x₀, slope (deriv f) x₀ c < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hdf').eventually (isOpen_Iio.mem_nhds hlt)
  have hnhds : {u | (u ≠ x₀ → slope (deriv f) x₀ u < 0) ∧ u ∈ I ∧ f x₀ ≤ f u} ∈ 𝓝 x₀ := by
    filter_upwards [eventually_nhdsWithin_iff.mp hslope_neg, hI.mem_nhds hx₀, hmin] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  set x := x₀ + ε / 2
  have hx_gt : x₀ < x := by dsimp [x]; linarith
  have hsub_ball : ∀ u ∈ Icc x₀ x, dist u x₀ < ε := fun u hu ↦ by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; dsimp [x] at hu; linarith [hu.2]
  have hf_Icc : ContDiffOn ℝ 2 f (Icc x₀ x) := hf.mono fun u hu ↦ (hball (hsub_ball u hu)).2.1
  obtain ⟨c, hc_Ioo, hc_eq⟩ := exists_deriv_eq_slope f hx_gt hf_Icc.continuousOn
    ((hf_Icc.differentiableOn (by simp)).mono Ioo_subset_Icc_self)
  have hfx : f x₀ ≤ f x := (hball (hsub_ball x (right_mem_Icc.mpr hx_gt.le))).2.2
  have hdc_nonneg : 0 ≤ deriv f c := by
    rw [hc_eq]; exact div_nonneg (sub_nonneg.mpr hfx) (sub_pos.mpr hx_gt).le
  have hsl_neg : slope (deriv f) x₀ c < 0 :=
    (hball (hsub_ball c (Ioo_subset_Icc_self hc_Ioo))).1 hc_Ioo.1.ne'
  rw [slope_def_field, hd0, sub_zero] at hsl_neg
  linarith [div_nonneg hdc_nonneg (sub_pos.mpr hc_Ioo.1).le]

/-- Along a $C^2$ spacelike graph $x \mapsto (x, y(x))$ on open `I`, the canonical unit normal has
strictly positive second coordinate $(1 - y'(x)^2)^{-1/2} > 0$. -/
theorem lorentzUnitNormal_graph_snd_pos {I : Set ℝ} {y : ℝ → ℝ} (hI : IsOpen I)
    (hy : ContDiffOn ℝ 2 y I) (hslope : ∀ x ∈ I, deriv y x ^ 2 < 1) {x : ℝ} (hx : x ∈ I) :
    0 < (lorentzUnitNormal (fun u ↦ (u, y u)) x).2 := by
  rw [lorentzUnitNormal_graph hI hy hslope hx]
  simp only [Prod.smul_snd, smul_eq_mul, mul_one, inv_pos]
  exact Real.sqrt_pos.mpr (sub_pos.mpr (hslope x hx))

/-- Elliptic comparison principle for `shiftedAlphaCurvature` at tangential contact: if two $C^2$
spacelike graphs $y_1, y_2$ on an open set `I` are tangent at $x_0 \in I$ ($y_1(x_0) = y_2(x_0)$,
$y_1'(x_0) = y_2'(x_0)$) and $y_2 \le y_1$ near $x_0$ (so $\gamma_1$ lies above $\gamma_2$ in the
direction of their common upward unit normal $N(x_0)$), then
$\overline{\kappa}_\alpha(\gamma_2)(x_0) \le \overline{\kappa}_\alpha(\gamma_1)(x_0)$. -/
theorem shiftedAlphaCurvature_graph_le_of_tangent (α : ℝ) {I : Set ℝ} {y₁ y₂ : ℝ → ℝ} {x₀ : ℝ}
    (hI : IsOpen I) (hy₁ : ContDiffOn ℝ 2 y₁ I) (hy₂ : ContDiffOn ℝ 2 y₂ I)
    (hslope₁ : ∀ x ∈ I, deriv y₁ x ^ 2 < 1) (hslope₂ : ∀ x ∈ I, deriv y₂ x ^ 2 < 1)
    (hx₀ : x₀ ∈ I) (hy₀ : y₁ x₀ = y₂ x₀) (hdy₀ : deriv y₁ x₀ = deriv y₂ x₀)
    (hle : y₂ ≤ᶠ[𝓝 x₀] y₁) :
    shiftedAlphaCurvature α (fun u ↦ (u, y₂ u)) x₀ ≤
      shiftedAlphaCurvature α (fun u ↦ (u, y₁ u)) x₀ := by
  have hmin : IsLocalMin (fun u ↦ y₁ u - y₂ u) x₀ := by
    change ∀ᶠ u in 𝓝 x₀, y₁ x₀ - y₂ x₀ ≤ y₁ u - y₂ u
    filter_upwards [hle] with u hu; linarith
  have hdd_nonneg := deriv_deriv_nonneg_of_isLocalMin hI (hy₁.sub hy₂) hx₀ hmin
  have hd_ev : deriv (fun u ↦ y₁ u - y₂ u) =ᶠ[𝓝 x₀] fun u ↦ deriv y₁ u - deriv y₂ u := by
    filter_upwards [hI.mem_nhds hx₀] with u hu
    exact ((differentiableAt_of_contDiffOn_two hI hy₁ hu).hasDerivAt.sub
      (differentiableAt_of_contDiffOn_two hI hy₂ hu).hasDerivAt).deriv
  have hdd_sub : deriv (deriv (fun u ↦ y₁ u - y₂ u)) x₀ =
      deriv (deriv y₁) x₀ - deriv (deriv y₂) x₀ :=
    (hd_ev.hasDerivAt_iff.mpr
      ((differentiableAt_deriv_of_contDiffOn_two hI hy₁ hx₀).hasDerivAt.sub
        (differentiableAt_deriv_of_contDiffOn_two hI hy₂ hx₀).hasDerivAt)).deriv
  have hdd_le : deriv (deriv y₂) x₀ ≤ deriv (deriv y₁) x₀ := by linarith
  have hN_eq : lorentzUnitNormal (fun u ↦ (u, y₂ u)) x₀ =
      lorentzUnitNormal (fun u ↦ (u, y₁ u)) x₀ := by
    rw [lorentzUnitNormal_graph hI hy₂ hslope₂ hx₀, lorentzUnitNormal_graph hI hy₁ hslope₁ hx₀,
      hdy₀]
  have hdenom_pos : 0 < (1 - deriv y₁ x₀ ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (sub_pos.mpr (hslope₁ x₀ hx₀)) _
  have hcurv_le : lorentzCurvature (fun u ↦ (u, y₂ u)) x₀ ≤
      lorentzCurvature (fun u ↦ (u, y₁ u)) x₀ := by
    rw [lorentzCurvature_graph hI hy₂ hslope₂ hx₀, lorentzCurvature_graph hI hy₁ hslope₁ hx₀,
      ← hdy₀]
    exact div_le_div_of_nonneg_right hdd_le hdenom_pos.le
  rw [shiftedAlphaCurvature_apply, shiftedAlphaCurvature_apply, hN_eq, ← hy₀]
  linarith

end ShiftedCurvatureComparison

/-! ### 2. Non-Existence of Closed Spacelike Curves -/

section NoClosedSpacelikeCurves

/-- Non-existence of closed $C^1$ spacelike curves in $\mathbb{L}^2$: for $a < b$, any curve
satisfying `IsSpacelikeC1On a b γ` has distinct endpoints $\gamma(a) \ne \gamma(b)$. -/
theorem ne_endpoints_of_isSpacelikeC1On {a b : ℝ} {γ : ℝ → ℝ × ℝ}
    (hab : a < b) (hγ : IsSpacelikeC1On a b γ) : γ a ≠ γ b := by
  rcases isSpacelikeC1On_iff.mp hγ with ⟨hc1, hpos⟩
  intro heq
  have hf_cont : ContinuousOn (fun t ↦ (γ t).1) (Icc a b) :=
    continuous_fst.comp_continuousOn hc1.continuousOn
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hab hf_cont (congr_arg Prod.fst heq)
  have hnhds : Icc a b ∈ 𝓝 c := Icc_mem_nhds hc.1 hc.2
  have hdγ : DifferentiableAt ℝ γ c := (hc1.differentiableOn one_ne_zero).differentiableAt hnhds
  have hdf : deriv (fun t ↦ (γ t).1) c = (deriv γ c).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt c hdγ.hasDerivAt).deriv
  have hdw : derivWithin γ (Icc a b) c = deriv γ c := derivWithin_of_mem_nhds hnhds
  have hq := hpos c (Ioo_subset_Icc_self hc)
  rw [hdw, lorentzPlaneQuad_apply, ← hdf, hdc] at hq
  nlinarith [sq_nonneg (deriv γ c).2]

end NoClosedSpacelikeCurves

/-! ### 3. Properly Immersed Spacelike $\alpha$-Stationary Curves Far from $\mathcal{C}$ -/

section FarFromLightlikeConeBound

private theorem lorentzPlaneQuad_eq_unitTangent_sq_sub_unitNormal_sq {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hsp : 0 < lorentzPlaneQuad (deriv γ s)) :
    lorentzPlaneQuad (γ s) =
      lorentzPlaneBilin (lorentzUnitTangent γ s) (γ s) ^ 2 -
        lorentzPlaneBilin (lorentzUnitNormal γ s) (γ s) ^ 2 := by
  have hexp := eq_smul_lorentzUnitTangent_sub_lorentzUnitNormal hsp.ne' (γ s)
  have hε1 : lorentzPlaneQuad (lorentzUnitTangent γ s) = 1 := by
    rw [lorentzPlaneQuad_lorentzUnitTangent, abs_of_pos hsp, div_self hsp.ne']
  dsimp only at hexp
  rw [hε1, one_mul, one_mul] at hexp
  have hN_sq : lorentzPlaneQuad (lorentzUnitNormal γ s) = -1 := by
    rw [lorentzPlaneQuad_lorentzUnitNormal, abs_of_pos hsp, neg_div, div_self hsp.ne']
  conv_lhs => rw [hexp]
  rw [lorentzPlaneQuad_sub, lorentzPlaneQuad_smul, lorentzPlaneQuad_smul, hε1, hN_sq,
    LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul,
    lorentzPlaneBilin_comm (lorentzUnitTangent γ s) (lorentzUnitNormal γ s),
    lorentzPlaneBilin_lorentzUnitNormal_lorentzUnitTangent]
  ring

/-- Moving-frame uniqueness along $\alpha = 1$: if a $1$-stationary spacelike curve on a
preconnected open set `I` in $\mathcal{C}^-$ is orthogonal to $T(s_0)$ at $s_0 \in I$ with
$Q(\gamma(s_0)) = -r_0^2$, then $\gamma(I) \subseteq \mathbb{H}^1(0; r_0)$. -/
theorem mem_hyperbolicCircleSet_zero_of_isAlphaStationaryOn_one {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    {s₀ r₀ : ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hstat : IsAlphaStationaryOn 1 I γ) (hsp : IsSpacelikeCurveOn I γ)
    (hcone : MapsTo γ I negLorentzCone) (hs₀ : s₀ ∈ I)
    (horth : lorentzPlaneBilin (lorentzUnitTangent γ s₀) (γ s₀) = 0)
    (hr₀ : lorentzPlaneQuad (γ s₀) = -r₀ ^ 2) :
    MapsTo γ I (hyperbolicCircleSet 0 r₀) := by
  rcases isAlphaStationaryOn_iff.mp hstat with ⟨hnd, _, heq⟩
  rcases isSpacelikeCurveOn_iff.mp hsp with ⟨hc2, hsp_pos⟩
  set A : ℝ → ℝ := fun s ↦ lorentzPlaneBilin (lorentzUnitTangent γ s) (γ s)
  set B : ℝ → ℝ := fun s ↦ lorentzPlaneBilin (lorentzUnitNormal γ s) (γ s)
  have hB_ne : ∀ s ∈ I, B s ≠ 0 := fun s hs hB0 ↦ by
    have hq_neg := mem_negLorentzCone_iff.mp (hcone hs)
    rw [lorentzPlaneQuad_eq_unitTangent_sq_sub_unitNormal_sq (hsp_pos s hs)] at hq_neg
    dsimp [A, B] at hB0 hq_neg; nlinarith [sq_nonneg (lorentzPlaneBilin (lorentzUnitTangent γ s)
      (γ s))]
  have hg_deriv : ∀ s ∈ I, HasDerivAt (fun u ↦ A u / B u) 0 s := fun s hs ↦ by
    have hpos_s := hsp_pos s hs
    have hε1 : lorentzPlaneQuad (lorentzUnitTangent γ s) = 1 := by
      rw [lorentzPlaneQuad_lorentzUnitTangent, abs_of_pos hpos_s, div_self hpos_s.ne']
    have hdγ := (differentiableAt_of_contDiffOn_two hI_open hc2 hs).hasDerivAt
    have hdT := hasDerivAt_lorentzUnitTangent hI_open hnd hs
    have hdN := hasDerivAt_lorentzUnitNormal hI_open hnd hs
    rw [hε1, one_mul] at hdT hdN
    have hdA : HasDerivAt A
        (lorentzSpeed γ s * (lorentzCurvature γ s * B s + 1)) s := by
      refine (hasDerivAt_lorentzPlaneBilin hdT hdγ).congr_deriv ?_
      have hTγ' : lorentzPlaneBilin (lorentzUnitTangent γ s) (deriv γ s) = lorentzSpeed γ s := by
        have hv_ne := (lorentzSpeed_pos_of_ne_zero hpos_s.ne').ne'
        have hγ'_eq : deriv γ s = lorentzSpeed γ s • lorentzUnitTangent γ s := by
          rw [lorentzUnitTangent_apply, smul_smul, mul_inv_cancel₀ hv_ne, one_smul]
        conv_lhs => rw [hγ'_eq]
        rw [map_smul, smul_eq_mul, ← lorentzPlaneQuad_eq_bilin_self, hε1, mul_one]
      rw [LinearMap.map_smul₂, smul_eq_mul, hTγ']; dsimp [B]; ring
    have hdB : HasDerivAt B (lorentzSpeed γ s * lorentzCurvature γ s * A s) s := by
      refine (hasDerivAt_lorentzPlaneBilin hdN hdγ).congr_deriv ?_
      rw [LinearMap.map_smul₂, smul_eq_mul, lorentzPlaneBilin_lorentzUnitNormal_deriv, add_zero]
    refine (hdA.div hdB (hB_ne s hs)).congr_deriv ?_
    have habs_q : |lorentzPlaneQuad (γ s)| = B s ^ 2 - A s ^ 2 := by
      rw [abs_lorentzPlaneQuad_of_mem_negLorentzCone (hcone hs),
        lorentzPlaneQuad_eq_unitTangent_sq_sub_unitNormal_sq hpos_s]
      dsimp [A, B]; ring
    have hstat_s := isAlphaStationaryEqAt_iff.mp (heq s hs)
    rw [habs_q] at hstat_s
    have hq_abs_ne : B s ^ 2 - A s ^ 2 ≠ 0 := by
      rw [← habs_q]; exact abs_ne_zero.mpr (mem_negLorentzCone_iff.mp (hcone hs)).ne
    have hcurv_rel : lorentzCurvature γ s * (B s ^ 2 - A s ^ 2) + B s = 0 := by
      rw [hstat_s]; field_simp [hq_abs_ne]; ring
    field_simp [hB_ne s hs]
    linear_combination lorentzSpeed γ s * hcurv_rel
  have hA_zero : ∀ s ∈ I, A s = 0 := fun s hs ↦ by
    have hg_eq : A s / B s = A s₀ / B s₀ := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg_deriv u hu).deriv) hs hs₀
    rw [show A s₀ = 0 from horth, zero_div] at hg_eq
    exact (div_eq_zero_iff.mp hg_eq).resolve_right (hB_ne s hs)
  have hquad_deriv : ∀ s ∈ I, HasDerivAt (fun u ↦ lorentzPlaneQuad (γ u)) 0 s := fun s hs ↦ by
    have hdγ := (differentiableAt_of_contDiffOn_two hI_open hc2 hs).hasDerivAt
    refine (hasDerivAt_lorentzPlaneQuad hdγ).congr_deriv ?_
    have hv_ne := (lorentzSpeed_pos_of_ne_zero (hsp_pos s hs).ne').ne'
    have hγ'_eq : deriv γ s = lorentzSpeed γ s • lorentzUnitTangent γ s := by
      rw [lorentzUnitTangent_apply, smul_smul, mul_inv_cancel₀ hv_ne, one_smul]
    rw [hγ'_eq, map_smul, smul_eq_mul, lorentzPlaneBilin_comm]
    change 2 * (lorentzSpeed γ s * A s) = 0
    rw [hA_zero s hs, mul_zero, mul_zero]
  intro s hs
  rw [mem_hyperbolicCircleSet_iff, sub_zero]
  have hq_const := hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun u hu ↦ (hquad_deriv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hquad_deriv u hu).deriv) hs hs₀
  exact hq_const.trans hr₀

private theorem not_isCompact_of_isOpen_nonempty {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty) : ¬ IsCompact I := fun hK ↦ by
  have hM_mem : sSup I ∈ I := hK.sSup_mem hI_ne
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hI_open (sSup I) hM_mem
  have hmem : sSup I + ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : sSup I + ε / 2 - sSup I = ε / 2 := by ring
    rw [h1, abs_of_pos (half_pos hε_pos)]; linarith)
  linarith [le_csSup hK.bddAbove hmem]

/-- Sharp $\alpha > 1$ bound in $\mathcal{C}_\delta^+$: every properly immersed $\alpha$-stationary
spacelike curve on a nonempty open preconnected set $I \subseteq \mathbb{R}$ mapping into
`upperShiftedCone δ` ($\delta > 0$) satisfies $1 < \alpha$. -/
theorem one_lt_of_isAlphaStationaryOn_upperShiftedCone {α δ : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty) (hI_conn : IsPreconnected I) (hδ : 0 < δ)
    (hstat : IsAlphaStationaryOn α I γ) (hsp : IsSpacelikeCurveOn I γ)
    (hprop : IsProperMap (I.domRestrict γ)) (hcone : MapsTo γ I (upperShiftedCone δ)) :
    1 < α := by
  rcases isAlphaStationaryOn_iff.mp hstat with ⟨_, _, heq⟩
  rcases isSpacelikeCurveOn_iff.mp hsp with ⟨hc2, hsp_pos⟩
  have hneg : MapsTo γ I negLorentzCone := fun s hs ↦ by
    have hup := upperShiftedCone_subset_upperNegCone hδ (hcone hs)
    rw [negLorentzCone_eq_union]; exact Or.inl hup
  obtain ⟨s₁, hs₁⟩ := hI_ne
  set f : ℝ → ℝ := fun s ↦ -lorentzPlaneQuad (γ s)
  set R : ℝ := f s₁
  let K : Set (ℝ × ℝ) := {p | δ ≤ p.2 - |p.1| ∧ -lorentzPlaneQuad p ≤ R}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const (continuous_snd.sub (continuous_abs.comp continuous_fst))).inter
      (isClosed_le continuous_lorentzPlaneQuad.neg continuous_const)
  have hK_sub : K ⊆ Icc (-(R / δ)) (R / δ) ×ˢ Icc 0 (R / δ) := fun p ⟨hp_δ, hp_R⟩ ↦ by
    rw [lorentzPlaneQuad_apply] at hp_R
    have hp2_nonneg : 0 ≤ p.2 := by linarith [abs_nonneg p.1]
    have hprod : δ * (p.2 + |p.1|) ≤ R := by
      have hsq : p.2 ^ 2 - p.1 ^ 2 = (p.2 - |p.1|) * (p.2 + |p.1|) := by
        nlinarith [sq_abs p.1]
      nlinarith [abs_nonneg p.1]
    have hsum_le : p.2 + |p.1| ≤ R / δ := (le_div_iff₀ hδ).mpr (by linarith)
    have habs_le : |p.1| ≤ R / δ := by linarith
    exact ⟨abs_le.mp habs_le, hp2_nonneg, by linarith [abs_nonneg p.1]⟩
  have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    hK_closed hK_sub
  rcases isProperMap_iff_isCompact_preimage.mp hprop with ⟨hγ_cont, hprop_pre⟩
  let S : Set ↥I := (I.domRestrict γ) ⁻¹' K
  have hS_compact : IsCompact S := hprop_pre hK_compact
  have hx₁_mem : (⟨s₁, hs₁⟩ : ↥I) ∈ S := by
    change δ ≤ (γ s₁).2 - |(γ s₁).1| ∧ f s₁ ≤ R
    exact ⟨(mem_upperShiftedCone_iff_lt.mp (hcone hs₁)).le, le_rfl⟩
  obtain ⟨⟨s₀, hs₀⟩, _, hmin_S⟩ := hS_compact.exists_isMinOn ⟨⟨s₁, hs₁⟩, hx₁_mem⟩
    ((continuous_lorentzPlaneQuad.neg.comp hγ_cont).continuousOn)
  have hfs₀_le_R : f s₀ ≤ R := hmin_S hx₁_mem
  have hmin_I : ∀ s ∈ I, f s₀ ≤ f s := fun s hs ↦ by
    by_cases hle : f s ≤ R
    · have hmem_s : (⟨s, hs⟩ : ↥I) ∈ S := by
        change δ ≤ (γ s).2 - |(γ s).1| ∧ f s ≤ R
        exact ⟨(mem_upperShiftedCone_iff_lt.mp (hcone hs)).le, hle⟩
      exact hmin_S hmem_s
    · linarith
  have hloc_min : IsLocalMin f s₀ := by
    filter_upwards [hI_open.mem_nhds hs₀] with s hs using hmin_I s hs
  have hf_c2 : ContDiffOn ℝ 2 f I := by
    have heq_f : f = fun s ↦ (γ s).2 ^ 2 - (γ s).1 ^ 2 :=
      funext fun s ↦ by dsimp [f]; rw [lorentzPlaneQuad_apply]; ring
    rw [heq_f]
    exact ((contDiff_snd.comp_contDiffOn hc2).pow 2).sub ((contDiff_fst.comp_contDiffOn hc2).pow 2)
  have hdf_on : ∀ s ∈ I, HasDerivAt f (-2 * lorentzPlaneBilin (γ s) (deriv γ s)) s := fun s hs ↦
    ((hasDerivAt_lorentzPlaneQuad
      (differentiableAt_of_contDiffOn_two hI_open hc2 hs).hasDerivAt).neg).congr_deriv (by ring)
  have horth_γ' : lorentzPlaneBilin (γ s₀) (deriv γ s₀) = 0 := by
    have h0 := (hdf_on s₀ hs₀).deriv.symm.trans hloc_min.deriv_eq_zero
    linarith
  have horth_T : lorentzPlaneBilin (lorentzUnitTangent γ s₀) (γ s₀) = 0 := by
    rw [lorentzUnitTangent_apply, LinearMap.map_smul₂, smul_eq_mul, lorentzPlaneBilin_comm,
      horth_γ', mul_zero]
  have hdf_ev : deriv f =ᶠ[𝓝 s₀] fun s ↦ -2 * lorentzPlaneBilin (γ s) (deriv γ s) := by
    filter_upwards [hI_open.mem_nhds hs₀] with s hs using (hdf_on s hs).deriv
  have hdd_f : deriv (deriv f) s₀ =
      -2 * (lorentzPlaneQuad (deriv γ s₀) + lorentzPlaneBilin (γ s₀) (deriv (deriv γ) s₀)) := by
    have hd2 := ((hasDerivAt_lorentzPlaneBilin
      (differentiableAt_of_contDiffOn_two hI_open hc2 hs₀).hasDerivAt
      (differentiableAt_deriv_of_contDiffOn_two hI_open hc2 hs₀).hasDerivAt).const_mul (-2))
    rw [(hdf_ev.hasDerivAt_iff.mpr hd2).deriv, lorentzPlaneQuad_eq_bilin_self]
  have hsp₀ := hsp_pos s₀ hs₀
  have hγs₀_eq : γ s₀ =
      -lorentzPlaneBilin (lorentzUnitNormal γ s₀) (γ s₀) • lorentzUnitNormal γ s₀ := by
    have hexp := eq_smul_lorentzUnitTangent_sub_lorentzUnitNormal hsp₀.ne' (γ s₀)
    dsimp only at hexp
    rw [horth_T, mul_zero, zero_smul, zero_sub, lorentzPlaneQuad_lorentzUnitTangent,
      abs_of_pos hsp₀, div_self hsp₀.ne', one_mul, ← neg_smul] at hexp
    exact hexp
  set b₀ := lorentzPlaneBilin (lorentzUnitNormal γ s₀) (γ s₀)
  have hq_s₀ : lorentzPlaneQuad (γ s₀) = -b₀ ^ 2 := by
    rw [lorentzPlaneQuad_eq_unitTangent_sq_sub_unitNormal_sq hsp₀, horth_T]; dsimp [b₀]; ring
  have hb₀_ne : b₀ ≠ 0 := fun hb0 ↦ by
    have hlt := mem_negLorentzCone_iff.mp (hneg hs₀)
    rw [hq_s₀, hb0] at hlt; norm_num at hlt
  have hbilin_dd : lorentzPlaneBilin (γ s₀) (deriv (deriv γ) s₀) =
      -α * lorentzPlaneQuad (deriv γ s₀) := by
    have hcurv_def : lorentzPlaneBilin (lorentzUnitNormal γ s₀) (deriv (deriv γ) s₀) =
        -lorentzCurvature γ s₀ * lorentzPlaneQuad (deriv γ s₀) := by
      have hc := lorentzCurvature_apply γ s₀
      rw [abs_of_pos hsp₀] at hc; field_simp [hsp₀.ne'] at hc; linarith
    have hst₀ := isAlphaStationaryEqAt_iff.mp (heq s₀ hs₀)
    rw [hq_s₀, abs_neg, abs_of_pos (sq_pos_of_ne_zero hb₀_ne)] at hst₀
    rw [hγs₀_eq, LinearMap.map_smul₂, smul_eq_mul, hcurv_def, hst₀]
    field_simp [hb₀_ne]; ring
  have h1_le_α : 1 ≤ α := by
    have hnonneg := deriv_deriv_nonneg_of_isLocalMin hI_open hf_c2 hs₀ hloc_min
    rw [hdd_f, hbilin_dd] at hnonneg
    nlinarith [hsp₀]
  refine lt_of_le_of_ne h1_le_α fun hα1 ↦ ?_
  subst hα1
  have hmem_circle := mem_hyperbolicCircleSet_zero_of_isAlphaStationaryOn_one hI_open hI_conn
    hstat hsp hneg hs₀ horth_T (by
      rw [Real.sq_sqrt (neg_nonneg.mpr (mem_negLorentzCone_iff.mp (hneg hs₀)).le)]; ring)
  have hf_const : ∀ s ∈ I, f s = f s₀ := fun s hs ↦ by
    have hm := mem_hyperbolicCircleSet_iff.mp (hmem_circle hs)
    rw [sub_zero, Real.sq_sqrt (neg_nonneg.mpr (mem_negLorentzCone_iff.mp (hneg hs₀)).le)] at hm
    dsimp [f] at hm ⊢; linarith
  have hS_univ : S = univ := eq_univ_of_forall fun ⟨s, hs⟩ ↦ by
    change δ ≤ (γ s).2 - |(γ s).1| ∧ f s ≤ R
    exact ⟨(mem_upperShiftedCone_iff_lt.mp (hcone hs)).le, by rw [hf_const s hs]; exact hfs₀_le_R⟩
  have hI_eq : Subtype.val '' (univ : Set ↥I) = I := by ext x; simp
  have hI_compact : IsCompact I := hI_eq ▸ (hS_univ ▸ hS_compact).image continuous_subtype_val
  exact not_isCompact_of_isOpen_nonempty hI_open ⟨s₁, hs₁⟩ hI_compact

/-- Sharp $\alpha > 1$ bound on `farFromLightlikeCone δ`: every properly immersed
$\alpha$-stationary spacelike curve on a nonempty open preconnected set $I \subseteq \mathbb{R}$
mapping into `farFromLightlikeCone δ` ($\delta > 0$) satisfies $1 < \alpha$. -/
theorem one_lt_of_isAlphaStationaryOn_farFromLightlikeCone {α δ : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty) (hI_conn : IsPreconnected I) (hδ : 0 < δ)
    (hstat : IsAlphaStationaryOn α I γ) (hsp : IsSpacelikeCurveOn I γ)
    (hprop : IsProperMap (I.domRestrict γ)) (hcone : MapsTo γ I (farFromLightlikeCone δ)) :
    1 < α := by
  rcases isSpacelikeCurveOn_iff.mp hsp with ⟨hc2, hsp_pos⟩
  have hneg : MapsTo γ I negLorentzCone :=
    fun s hs ↦ farFromLightlikeCone_subset_negLorentzCone hδ (hcone hs)
  rcases mapsTo_upperNegCone_or_lowerNegCone_of_isPreconnected hI_conn hc2.continuousOn hneg with
    hup | hlow
  · refine one_lt_of_isAlphaStationaryOn_upperShiftedCone hI_open hI_ne hI_conn hδ hstat hsp
      hprop fun s hs ↦ mem_upperShiftedCone_iff_lt.mpr ?_
    have hy_pos : 0 < (γ s).2 := lt_of_le_of_lt (abs_nonneg _) (mem_upperNegCone_iff.mp (hup hs))
    have hfar := mem_farFromLightlikeCone_iff.mp (hcone hs)
    rwa [abs_of_pos hy_pos] at hfar
  · let γ' : ℝ → ℝ × ℝ := reflectY.toLinearMap ∘ γ
    have hstat' : IsAlphaStationaryOn α I γ' :=
      hstat.map_isIsometry hI_open isIsometry_reflectY
    have hsp' : IsSpacelikeCurveOn I γ' := by
      refine isSpacelikeCurveOn_iff.mpr
        ⟨reflectY.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn hc2, fun s hs ↦ ?_⟩
      have hd : deriv γ' s = reflectY (deriv γ s) :=
        (reflectY.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
          (differentiableAt_of_contDiffOn_two hI_open hc2 hs).hasDerivAt).deriv
      rw [hd]; simpa [lorentzPlaneQuad_apply] using hsp_pos s hs
    have hprop' : IsProperMap (I.domRestrict γ') := by
      rcases isProperMap_iff_isCompact_preimage.mp hprop with ⟨hγ_cont, hprop_pre⟩
      have hcont_rY : Continuous (reflectY : ℝ × ℝ → ℝ × ℝ) :=
        reflectY.toLinearMap.toContinuousLinearMap.continuous
      refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont_rY.comp hγ_cont, fun K hK ↦ ?_⟩
      have hpre_eq : (I.domRestrict γ') ⁻¹' K = (I.domRestrict γ) ⁻¹' (reflectY '' K) := by
        ext x; constructor
        · intro hx
          exact ⟨reflectY (γ x.1), hx, reflectY_reflectY (γ x.1)⟩
        · rintro ⟨q, hq, hEq⟩
          change reflectY q = γ x.1 at hEq
          have hq' : reflectY (γ x.1) = q := by rw [← hEq, reflectY_reflectY]
          change reflectY (γ x.1) ∈ K
          rwa [hq']
      rw [hpre_eq]; exact hprop_pre (hK.image hcont_rY)
    have hcone' : MapsTo γ' I (upperShiftedCone δ) := fun s hs ↦ by
      rw [mem_upperShiftedCone_iff_lt]
      have hy_neg : (γ s).2 < 0 :=
        lt_of_lt_of_le (mem_lowerNegCone_iff.mp (hlow hs)) (neg_nonpos.mpr (abs_nonneg _))
      have hfar := mem_farFromLightlikeCone_iff.mp (hcone hs)
      rw [abs_of_neg hy_neg] at hfar
      simpa [γ'] using hfar
    exact one_lt_of_isAlphaStationaryOn_upperShiftedCone hI_open hI_ne hI_conn hδ hstat' hsp'
      hprop' hcone'

/-- Genuine-carrier counterexample for the literal shifted cone $\mathcal{C}_\delta$: the lower
origin-centered hyperbolic circle $\gamma(s) = (\sinh s, -\cosh s)$ is a properly immersed,
spacelike, $1$-stationary curve in $\mathcal{C}^-$ mapping into `literalShiftedCone 1`, yet
$\alpha = 1 \not> 1$. -/
theorem counterexample_literalShiftedCone_alpha_one :
    let γ := hyperbolicCircleParam 0 1 (-1)
    IsProperMap γ ∧ IsProperMap ((univ : Set ℝ).domRestrict γ) ∧ IsSpacelikeCurveOn univ γ ∧
      MapsTo γ univ negLorentzCone ∧ MapsTo γ univ (literalShiftedCone 1) ∧
      IsAlphaStationaryOn 1 univ γ ∧ ¬ ((1 : ℝ) < 1) := by
  intro γ
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hsp := isSpacelikeCurveOn_hyperbolicCircleParam 0 zero_lt_one hσ
  have hneg := mapsTo_hyperbolicCircleParam_zero_negLorentzCone zero_lt_one hσ
  have hstat := isAlphaStationaryOn_one_hyperbolicCircleParam_zero zero_lt_one hσ
  have hlit : MapsTo γ univ (literalShiftedCone 1) := fun s _ ↦ by
    rw [mem_literalShiftedCone_iff]; dsimp only [γ]
    rw [hyperbolicCircleParam_apply]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_add]
    have hcs := Real.cosh_sq_sub_sinh_sq s
    nlinarith [Real.cosh_pos s]
  have habs_le_sinh : ∀ s : ℝ, |s| ≤ 2 * |Real.sinh s| := fun s ↦ by
    rcases le_or_gt 0 s with hs | hs
    · have h1 := Real.add_one_le_exp s
      have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsinh_nonneg : 0 ≤ Real.sinh s := by rw [Real.sinh_eq]; linarith
      rw [abs_of_nonneg hs, abs_of_nonneg hsinh_nonneg, Real.sinh_eq]; linarith
    · have h1 := Real.add_one_le_exp (-s)
      have h2 : Real.exp (- -s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsinh_pos : 0 ≤ Real.sinh (-s) := by rw [Real.sinh_eq]; linarith
      rw [← abs_neg s, ← abs_neg (Real.sinh s), ← Real.sinh_neg,
        abs_of_nonneg (by linarith : 0 ≤ -s), abs_of_nonneg hsinh_pos, Real.sinh_eq]
      linarith
  have hγ_cont : Continuous γ :=
    continuousOn_univ.mp (isSpacelikeCurveOn_iff.mp hsp).1.continuousOn
  have hprop_γ : IsProperMap γ := isProperMap_iff_isCompact_preimage.mpr ⟨hγ_cont, fun K hK ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨p_max, _, hp_max⟩ :=
        hK.exists_isMaxOn hKne (continuous_abs.comp continuous_fst).continuousOn
      refine (isCompact_Icc (a := -(2 * |p_max.1|)) (b := 2 * |p_max.1|)).of_isClosed_subset
        (hK.isClosed.preimage hγ_cont) fun s hs ↦ ?_
      have hsinh_le : |Real.sinh s| ≤ |p_max.1| := by
        have hle : |(γ s).1| ≤ |p_max.1| := hp_max hs
        simpa [γ, hyperbolicCircleParam_apply] using hle
      exact abs_le.mp (by linarith [habs_le_sinh s] : |s| ≤ 2 * |p_max.1|)⟩
  have hprop_res : IsProperMap ((univ : Set ℝ).domRestrict γ) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hγ_cont.comp continuous_subtype_val,
      fun K hK ↦ ?_⟩
    let toUniv : ℝ → ↥(univ : Set ℝ) := fun s ↦ ⟨s, mem_univ s⟩
    have hcont_toUniv : Continuous toUniv := continuous_id.subtype_mk fun s ↦ mem_univ s
    have himg : toUniv '' (γ ⁻¹' K) = ((univ : Set ℝ).domRestrict γ) ⁻¹' K := by
      ext ⟨s, hs⟩
      exact ⟨by rintro ⟨t, ht, hEq⟩; cases hEq; exact ht, fun hx ↦ ⟨s, hx, rfl⟩⟩
    rw [← himg]
    exact ((isProperMap_iff_isCompact_preimage.mp hprop_γ).2 hK).image hcont_toUniv
  exact ⟨hprop_γ, hprop_res, hsp, hneg, hlit, hstat, lt_irrefl 1⟩

/-- Concrete $2$-stationary hyperbolic circle branch in `upperShiftedCone`: for $r > 0$ and
$t > 0$ with $p_0 = (r \sinh t, r \cosh t)$, `hyperbolicCircleParam p₀ r 1` is $2$-stationary on
$\mathbb{R}$ and maps $\mathbb{R}$ into both `upperShiftedCone (r * Real.exp (-t))` and
`farFromLightlikeCone (r * Real.exp (-t))`. -/
theorem remark_two_stationary_hyperbolicCircle_upperShiftedCone {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) :
    let p₀ : ℝ × ℝ := (r * Real.sinh t, r * Real.cosh t)
    let δ : ℝ := r * Real.exp (-t)
    0 < δ ∧ lorentzPlaneQuad p₀ = -r ^ 2 ∧
      IsAlphaStationaryOn 2 univ (hyperbolicCircleParam p₀ r 1) ∧
      MapsTo (hyperbolicCircleParam p₀ r 1) univ (upperShiftedCone δ) ∧
      MapsTo (hyperbolicCircleParam p₀ r 1) univ (farFromLightlikeCone δ) := by
  intro p₀ δ
  have hδ_pos : 0 < δ := mul_pos hr (Real.exp_pos (-t))
  have hqp₀ : lorentzPlaneQuad p₀ = -r ^ 2 := by
    rw [lorentzPlaneQuad_apply]
    linear_combination -r ^ 2 * Real.cosh_sq_sub_sinh_sq t
  have hstat := (mapsTo_negLorentzCone_and_isAlphaStationaryOn_two_hyperbolicCircleParam (σ := 1) hr
    (by norm_num) hqp₀ (by dsimp [p₀]; positivity)).2
  have hup : MapsTo (hyperbolicCircleParam p₀ r 1) univ (upperShiftedCone δ) := fun s _ ↦ by
    rw [mem_upperShiftedCone_iff_lt, hyperbolicCircleParam_apply]
    dsimp only [p₀, δ]
    rw [one_mul]
    suffices |r * Real.sinh t + r * Real.sinh s| <
        r * Real.cosh t + r * Real.cosh s - r * Real.exp (-t) by linarith
    rw [abs_lt]
    have hexp_neg_t : Real.cosh t - Real.sinh t = Real.exp (-t) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp_pos_t : Real.cosh t + Real.sinh t = Real.exp t := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp_neg_s : Real.cosh s - Real.sinh s = Real.exp (-s) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp_pos_s : Real.cosh s + Real.sinh s = Real.exp s := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hlt_exp : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
    constructor
    · have hdiff : (r * Real.cosh t + r * Real.cosh s - r * Real.exp (-t)) -
          -(r * Real.sinh t + r * Real.sinh s) =
          r * (Real.exp t - Real.exp (-t)) + r * Real.exp s := by
        linear_combination r * hexp_pos_t + r * hexp_pos_s
      nlinarith [mul_pos hr (sub_pos.mpr hlt_exp), mul_pos hr (Real.exp_pos s)]
    · have hdiff : (r * Real.cosh t + r * Real.cosh s - r * Real.exp (-t)) -
          (r * Real.sinh t + r * Real.sinh s) = r * Real.exp (-s) := by
        linear_combination r * hexp_neg_t + r * hexp_neg_s
      nlinarith [mul_pos hr (Real.exp_pos (-s))]
  have hfar : MapsTo (hyperbolicCircleParam p₀ r 1) univ (farFromLightlikeCone δ) :=
    fun s hs ↦ mem_farFromLightlikeCone_iff_upperShiftedCone.mpr (Or.inl (hup hs))
  exact ⟨hδ_pos, hqp₀, hstat, hup, hfar⟩

end FarFromLightlikeConeBound

end Papers.arxiv_2508_17314
end
