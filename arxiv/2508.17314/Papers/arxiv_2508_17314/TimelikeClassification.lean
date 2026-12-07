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

public import Papers.arxiv_2508_17314.SpacelikePosClassification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Classification of $\alpha$-Stationary Timelike Curves in $\mathcal{C}^+$ and $\mathcal{C}^-$

Complete classification, forward verification, asymptotic geometry, and errata counterexamples for
$\alpha$-stationary timelike curves in $\mathcal{C}^+$ and $\mathcal{C}^-$ for
`arXiv:2508.17314v1` under standard Lean axioms, obtained via lightlike-cone reflection duality
`coneSymmetry` ($\Phi(x, y) = (y, x)$) from the spacelike classifications in $\mathcal{C}^-$ and
$\mathcal{C}^+$:
- Symmetries of `IsTimelikeCurveOn` and conjugation of linear Lorentzian isometries $L \in O(1, 1)$
  by `coneSymmetry`;
- Explicit hyperbolic polar model `timelikePosModel` in $\mathcal{C}^+$, forward verification for
  $\alpha \ne 1 \lor c^2 < 1$, converse classification on nonempty open preconnected intervals,
  all four asymptotic regimes, horizontal shifted-cone asymptotics for $\alpha > 1$, and
  genuine-carrier counterexamples to the printed `c > 1` condition and vertical-shift claim;
- Explicit hyperbolic polar model `timelikeNegModel` in $\mathcal{C}^-$, forward verification for
  $\alpha \ne -1 \lor 1 < c^2$, converse dichotomy (timelike radial straight line through $(0, 0)$
  or congruent to `timelikeNegModel`), all four asymptotic regimes, and genuine-carrier
  counterexamples for the printed $\alpha = 1$ branch and omitted radial timelike rays.

## Main declarations

- `Papers.arxiv_2508_17314.timelikePosModel`, `Papers.arxiv_2508_17314.timelikeNegModel`,
  `Papers.arxiv_2508_17314.isTimelikeCurveOn_timelikePosModel`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_timelikePosModel`,
  `Papers.arxiv_2508_17314.exists_isometry_smul_timelikePosModel`,
  `Papers.arxiv_2508_17314.tendsto_timelikePosModel_horizontal_cone_dist`,
  `Papers.arxiv_2508_17314.counterexample_timelikePos_c_gt_one`,
  `Papers.arxiv_2508_17314.counterexample_timelikePos_vertical_asymptote`
- `Papers.arxiv_2508_17314.isTimelikeCurveOn_timelikeNegModel`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_timelikeNegModel`,
  `Papers.arxiv_2508_17314.exists_radial_or_isometry_smul_timelikeNegModel`,
  `Papers.arxiv_2508_17314.counterexample_timelikeNeg_alpha_one`,
  `Papers.arxiv_2508_17314.counterexample_radial_timelike_neg`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`),
  Section 4 (`\label{prt-}`, `\eqref{sot2}`, `\eqref{so121}`, lines 490--555).

## Formalization Notes

In `arXiv:2508.17314v1`:
1. Theorem 4.4 (`\eqref{sot2}`, line 500, and proof line 513): for $\alpha = 1$, the timelike
   condition on $\gamma(s) = e^{c s}(\cosh s, \sinh s)$ is $c^2 < 1$ (matching Theorem 4.1 via
   $\Phi$), not $c > 1$ (`counterexample_timelikePos_c_gt_one`).
2. Theorem 4.4(1) (line 505): for $\alpha > 1$, the two branches of `timelikePosModel α 0` are
   asymptotic to the horizontal translation $(2^{1/(1-\alpha)}, 0) + \mathcal{C}$ of
   `lightlikeCone`, not a vertical translation (`tendsto_timelikePosModel_horizontal_cone_dist`,
   `counterexample_timelikePos_vertical_asymptote`).
3. Theorem 4.5 (`\eqref{so121}`, line 534): the exponential case $e^{c s}$ ($c^2 > 1$) occurs at
   $\alpha = -1$ (matching Theorem 4.3 via $\Phi$), not $\alpha = 1$
   (`counterexample_timelikeNeg_alpha_one`).
4. Theorem 4.5(2) (line 541): for $-1 < \alpha < 0$, the finite-limit branch approaches the
   lightlike cone $\mathcal{C}$ tangentially (`tendsto_timelikeNegModel_atTop_of_gt_neg_one`),
   rather than $\mathcal{C}^-$.
5. Theorem 4.5 (lines 529--537): timelike radial rays through $(0, 0)$ in $\mathcal{C}^-$ (such
   as $t \mapsto (0, t)$ on $(0, \infty)$) are $\alpha$-stationary for every
   $\alpha \in \mathbb{R}$ and form the radial branch of
   `exists_radial_or_isometry_smul_timelikeNegModel` (`counterexample_radial_timelike_neg`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Timelike Symmetries and `coneSymmetry` Conjugation -/

section TimelikeSymmetries

/-- Invariance of `IsTimelikeCurveOn` under $C^2$ reparametrizations with nonzero derivative. -/
theorem IsTimelikeCurveOn.comp {I J : Set ℝ} {γ : ℝ → ℝ × ℝ} {φ : ℝ → ℝ}
    (hγ : IsTimelikeCurveOn I γ) (hI : IsOpen I) (hJ : IsOpen J)
    (hφ : ContDiffOn ℝ 2 φ J) (hmaps : MapsTo φ J I) (hdφ : ∀ u ∈ J, deriv φ u ≠ 0) :
    IsTimelikeCurveOn J (γ ∘ φ) :=
  (isSpacelikeCurveOn_coneSymmetry_comp_iff hJ).mp
    (((isSpacelikeCurveOn_coneSymmetry_comp_iff hI).mpr hγ).comp hI hJ hφ hmaps hdφ)

/-- Conjugating a linear Lorentzian isometry $L \in O(1, 1)$ by `coneSymmetry` yields a linear
Lorentzian isometry. -/
theorem isIsometry_coneSymmetry_conj {L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)}
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap) :
    TauCeti.BilinForm.IsIsometry lorentzPlaneBilin
      (coneSymmetry.trans (L.trans coneSymmetry)).toLinearMap :=
  TauCeti.BilinForm.isIsometry_iff.mpr fun p q ↦ by
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
    rw [lorentzPlaneBilin_coneSymmetry, show L (coneSymmetry p) = L.toLinearMap (coneSymmetry p)
      from rfl, show L (coneSymmetry q) = L.toLinearMap (coneSymmetry q) from rfl, hL.apply,
      lorentzPlaneBilin_coneSymmetry, neg_neg]

/-- Invariance of `IsTimelikeCurveOn` under linear Lorentzian isometries $L \in O(1, 1)$. -/
theorem IsTimelikeCurveOn.map_isIsometry {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} (hγ : IsTimelikeCurveOn I γ) (hI : IsOpen I)
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L) : IsTimelikeCurveOn I (L ∘ γ) := by
  rcases isTimelikeCurveOn_iff.mp hγ with ⟨hc2, hneg⟩
  let Lc := L.toContinuousLinearMap
  refine isTimelikeCurveOn_iff.mpr ⟨Lc.contDiff.comp_contDiffOn hc2, fun t ht ↦ ?_⟩
  have hd : deriv (L ∘ γ) t = L (deriv γ t) :=
    (Lc.hasFDerivAt.comp_hasDerivAt t
      (differentiableAt_of_contDiffOn_two hI hc2 ht).hasDerivAt).deriv
  rw [hd, lorentzPlaneQuad_eq_bilin_self, hL.apply, ← lorentzPlaneQuad_eq_bilin_self]
  exact hneg t ht

/-- Invariance of `IsTimelikeCurveOn` under nonzero dilations. -/
theorem IsTimelikeCurveOn.const_smul {I : Set ℝ} {γ : ℝ → ℝ × ℝ} {c : ℝ}
    (hγ : IsTimelikeCurveOn I γ) (hI : IsOpen I) (hc : c ≠ 0) :
    IsTimelikeCurveOn I (fun t ↦ c • γ t) := by
  rcases isTimelikeCurveOn_iff.mp hγ with ⟨hc2, hneg⟩
  refine isTimelikeCurveOn_iff.mpr ⟨hc2.const_smul c, fun t ht ↦ ?_⟩
  have hd : deriv (fun u ↦ c • γ u) t = c • deriv γ t :=
    ((differentiableAt_of_contDiffOn_two hI hc2 ht).hasDerivAt.const_smul c).deriv
  rw [hd, lorentzPlaneQuad_smul]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) (hneg t ht)

private theorem tendsto_slope_coneSymmetry_comp {I : Set ℝ} {η : ℝ → ℝ × ℝ} {l : Filter ℝ}
    {m : ℝ} (hI : IsOpen I) (hη : ContDiffOn ℝ 2 η I) (hl : I ∈ l) (hm : m ≠ 0)
    (h : Tendsto (fun s ↦ (deriv η s).2 / (deriv η s).1) l (𝓝 m)) :
    Tendsto (fun s ↦ (deriv (coneSymmetry ∘ η) s).2 / (deriv (coneSymmetry ∘ η) s).1)
      l (𝓝 m⁻¹) := by
  refine (h.inv₀ hm).congr' ?_
  filter_upwards [hl] with s hs
  rw [inv_div, deriv_coneSymmetry_comp hI hη hs, coneSymmetry_apply]

end TimelikeSymmetries

/-! ### 2. Classification & Asymptotics of $\alpha$-Stationary Timelike Curves in $\mathcal{C}^+$ -/

section TimelikePosClassification

/-- Model $\alpha$-stationary timelike curve $s \mapsto \rho_{\alpha, c}(s)(\cosh s, \sinh s)$
in $\mathcal{C}^+$. -/
def timelikePosModel (α c : ℝ) : ℝ → ℝ × ℝ := polarPosCurve (spacelikeNegRho α c)

theorem timelikePosModel_def (α c : ℝ) :
    timelikePosModel α c = polarPosCurve (spacelikeNegRho α c) := by rfl

@[simp, grind =] theorem timelikePosModel_apply (α c s : ℝ) :
    timelikePosModel α c s =
      (spacelikeNegRho α c s * Real.cosh s, spacelikeNegRho α c s * Real.sinh s) := by
  rw [timelikePosModel_def, polarPosCurve_apply]

@[simp] theorem coneSymmetry_comp_spacelikeNegModel (α c : ℝ) :
    coneSymmetry ∘ spacelikeNegModel α c = timelikePosModel α c := by
  rw [spacelikeNegModel_def, timelikePosModel_def, coneSymmetry_comp_polarNegCurve]

@[simp] theorem coneSymmetry_comp_timelikePosModel (α c : ℝ) :
    coneSymmetry ∘ timelikePosModel α c = spacelikeNegModel α c := by
  rw [timelikePosModel_def, spacelikeNegModel_def, coneSymmetry_comp_polarPosCurve]

/-- Every model curve `timelikePosModel α c` maps $\mathbb{R}$ into `rightPosCone`. -/
theorem mapsTo_timelikePosModel_rightPosCone (α c : ℝ) :
    MapsTo (timelikePosModel α c) univ rightPosCone := fun s _ ↦
  polarPosCurve_mem_rightPosCone (spacelikeNegRho_pos α c s)

/-- Every model curve `timelikePosModel α c` maps $\mathbb{R}$ into `posLorentzCone`. -/
theorem mapsTo_timelikePosModel_posLorentzCone (α c : ℝ) :
    MapsTo (timelikePosModel α c) univ posLorentzCone := fun s _ ↦
  polarPosCurve_mem_posLorentzCone (spacelikeNegRho_pos α c s).ne'

/-- `timelikePosModel α c` is timelike on $\mathbb{R}$ whenever $\alpha \ne 1$ or $c^2 < 1$. -/
theorem isTimelikeCurveOn_timelikePosModel {α c : ℝ} (hparam : α ≠ 1 ∨ c ^ 2 < 1) :
    IsTimelikeCurveOn univ (timelikePosModel α c) := by
  rw [← coneSymmetry_comp_spacelikeNegModel, isTimelikeCurveOn_coneSymmetry_comp_iff isOpen_univ]
  exact isSpacelikeCurveOn_spacelikeNegModel hparam

/-- `timelikePosModel α c` is $\alpha$-stationary on $\mathbb{R}$ whenever $\alpha \ne 1$ or
$c^2 < 1$. -/
theorem isAlphaStationaryOn_timelikePosModel {α c : ℝ} (hparam : α ≠ 1 ∨ c ^ 2 < 1) :
    IsAlphaStationaryOn α univ (timelikePosModel α c) := by
  rw [← coneSymmetry_comp_spacelikeNegModel, isAlphaStationaryOn_coneSymmetry_comp_iff isOpen_univ]
  exact isAlphaStationaryOn_spacelikeNegModel hparam

/-- Exact velocity formula for `timelikePosModel α c` when $\alpha \ne 1$. -/
theorem deriv_timelikePosModel_of_ne_one {α c : ℝ} (hα : α ≠ 1) (s : ℝ) :
    deriv (timelikePosModel α c) s =
      Real.cosh ((α - 1) * s) ^ ((2 - α) / (α - 1)) • (Real.sinh (α * s), Real.cosh (α * s)) := by
  have hc2 : ContDiffOn ℝ 2 (spacelikeNegModel α c) univ :=
    (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikeNegModel (Or.inl hα))).1
  rw [← coneSymmetry_comp_spacelikeNegModel, deriv_coneSymmetry_comp isOpen_univ hc2 (mem_univ s),
    deriv_spacelikeNegModel_of_ne_one hα s, map_smul, coneSymmetry_apply]

/-- Inverse-slope formula $\gamma_1'(s)/\gamma_2'(s) = \tanh(\alpha s)$ for `timelikePosModel α c`
when $\alpha \ne 1$. -/
theorem invSlope_timelikePosModel_of_ne_one {α c : ℝ} (hα : α ≠ 1) (s : ℝ) :
    (deriv (timelikePosModel α c) s).1 / (deriv (timelikePosModel α c) s).2 =
      Real.tanh (α * s) := by
  have hc2 : ContDiffOn ℝ 2 (spacelikeNegModel α c) univ :=
    (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikeNegModel (Or.inl hα))).1
  rw [← coneSymmetry_comp_spacelikeNegModel, deriv_coneSymmetry_comp isOpen_univ hc2 (mem_univ s),
    coneSymmetry_apply, slope_spacelikeNegModel_of_ne_one hα s]

/-- Complete classification of $\alpha$-stationary timelike curves in $\mathcal{C}^+$: on any
nonempty open preconnected set $I \subseteq \mathbb{R}$, every $\alpha$-stationary timelike curve
mapping $I$ into $\mathcal{C}^+$ is congruent up to $O(1, 1)$, dilation $r > 0$, and $C^2$
reparametrization $\varphi$ ($\varphi' \ne 0$) to `timelikePosModel α c`. -/
theorem exists_isometry_smul_timelikePosModel {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I γ) (htl : IsTimelikeCurveOn I γ)
    (hcone : MapsTo γ I posLorentzCone) :
    ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r c : ℝ) (φ : ℝ → ℝ),
      TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧
      0 < r ∧ ((α ≠ 1 ∧ c = 0) ∨ (α = 1 ∧ c ^ 2 < 1)) ∧
      ContDiffOn ℝ 2 φ I ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
      ∀ t ∈ I, γ t = r • L (timelikePosModel α c (φ t)) := by
  have hcone' : MapsTo (coneSymmetry ∘ γ) I negLorentzCone := fun t ht ↦
    coneSymmetry_mem_negLorentzCone_iff.mpr (hcone ht)
  rcases exists_isometry_smul_spacelikeNegModel hI hconn hne
      ((isAlphaStationaryOn_coneSymmetry_comp_iff hI).mpr hstat)
      ((isSpacelikeCurveOn_coneSymmetry_comp_iff hI).mpr htl) hcone' with
    ⟨L₀, r, c, φ, hL₀, hr, hc, hφ, hdφ, heq⟩
  refine ⟨coneSymmetry.trans (L₀.trans coneSymmetry), r, c, φ,
    isIsometry_coneSymmetry_conj hL₀, hr, hc, hφ, hdφ, fun t ht ↦ ?_⟩
  have h := congrArg coneSymmetry (heq t ht)
  rw [Function.comp_apply, coneSymmetry_coneSymmetry, map_smul,
    ← coneSymmetry_comp_timelikePosModel] at h
  simpa only [LinearEquiv.trans_apply, Function.comp_apply] using h

/-- Symmetry of `timelikePosModel α 0` across the $x$-axis for $\alpha \ne 1$. -/
theorem timelikePosModel_neg_of_ne_one {α : ℝ} (hα : α ≠ 1) (s : ℝ) :
    timelikePosModel α 0 (-s) = reflectY (timelikePosModel α 0 s) := by
  have h := congrArg coneSymmetry (spacelikeNegModel_neg_of_ne_one hα s)
  simpa only [← coneSymmetry_comp_spacelikeNegModel, Function.comp_apply, coneSymmetry_apply,
    reflectX_apply, reflectY_apply] using h

/-- For $\alpha > 1$, $\gamma_1(s) - \gamma_2(s) \to 2^{1 / (1 - \alpha)}$ as $s \to +\infty$. -/
theorem tendsto_timelikePosModel_sub_atTop {α : ℝ} (hα : 1 < α) :
    Tendsto (fun s ↦ (timelikePosModel α 0 s).1 - (timelikePosModel α 0 s).2)
      atTop (𝓝 (2 ^ (1 / (1 - α)))) :=
  (tendsto_spacelikeNegModel_sub_atTop hα).congr fun s ↦ by
    rw [← coneSymmetry_comp_spacelikeNegModel, Function.comp_apply, coneSymmetry_apply]

/-- For $\alpha > 1$, $\gamma_1(s) + \gamma_2(s) \to 2^{1 / (1 - \alpha)}$ as $s \to -\infty$. -/
theorem tendsto_timelikePosModel_add_atBot {α : ℝ} (hα : 1 < α) :
    Tendsto (fun s ↦ (timelikePosModel α 0 s).1 + (timelikePosModel α 0 s).2)
      atBot (𝓝 (2 ^ (1 / (1 - α)))) :=
  (tendsto_spacelikeNegModel_add_atBot hα).congr fun s ↦ by
    rw [← coneSymmetry_comp_spacelikeNegModel, Function.comp_apply, coneSymmetry_apply]

/-- For $\alpha > 1$, every point of `timelikePosModel α 0` satisfies the horizontal shifted-cone
separation $2^{1/(1 - \alpha)} < \gamma_1(s) - |\gamma_2(s)|$. -/
theorem timelikePosModel_horizontal_cone_bound {α : ℝ} (hα : 1 < α) (s : ℝ) :
    2 ^ (1 / (1 - α)) < (timelikePosModel α 0 s).1 - |(timelikePosModel α 0 s).2| := by
  have h := mapsTo_spacelikeNegModel_upperShiftedCone hα le_rfl (mem_univ s)
  rw [mem_upperShiftedCone_iff_lt] at h
  simpa only [← coneSymmetry_comp_spacelikeNegModel, Function.comp_apply, coneSymmetry_apply]
    using h

/-- For $\alpha > 1$, both branches of `timelikePosModel α 0` are asymptotic to the horizontal
translation $(2^{1/(1 - \alpha)}, 0) + \mathcal{C}$ of `lightlikeCone`. -/
theorem tendsto_timelikePosModel_horizontal_cone_dist {α : ℝ} (hα : 1 < α) :
    Tendsto (fun s ↦ |(timelikePosModel α 0 s).1 - 2 ^ (1 / (1 - α))| -
        |(timelikePosModel α 0 s).2|) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ |(timelikePosModel α 0 s).1 - 2 ^ (1 / (1 - α))| -
        |(timelikePosModel α 0 s).2|) atBot (𝓝 0) := by
  have hpos_x : ∀ s : ℝ, 0 ≤ (timelikePosModel α 0 s).1 - 2 ^ (1 / (1 - α)) := fun s ↦ by
    linarith [timelikePosModel_horizontal_cone_bound hα s, abs_nonneg (timelikePosModel α 0 s).2]
  refine ⟨?_, ?_⟩
  · have hlim := (tendsto_timelikePosModel_sub_atTop hα).sub_const (2 ^ (1 / (1 - α)))
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hy : 0 ≤ (timelikePosModel α 0 s).2 := by
      rw [timelikePosModel_apply]
      exact mul_nonneg (spacelikeNegRho_pos α 0 s).le (Real.sinh_nonneg_iff.mpr hs)
    rw [abs_of_nonneg (hpos_x s), abs_of_nonneg hy]; ring
  · have hlim := (tendsto_timelikePosModel_add_atBot hα).sub_const (2 ^ (1 / (1 - α)))
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    have hy : (timelikePosModel α 0 s).2 ≤ 0 := by
      rw [timelikePosModel_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (spacelikeNegRho_pos α 0 s).le
        (Real.sinh_nonpos_iff.mpr hs)
    rw [abs_of_nonneg (hpos_x s), abs_of_nonpos hy]; ring

/-- Asymptotic slopes $\gamma_2'(s)/\gamma_1'(s) \to \pm 1$ for `timelikePosModel α c` when
$\alpha > 0$ and $\alpha \ne 1$. -/
theorem tendsto_slope_timelikePosModel_of_pos {α c : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Tendsto (fun s ↦ (deriv (timelikePosModel α c) s).2 / (deriv (timelikePosModel α c) s).1)
        atTop (𝓝 1) ∧
      Tendsto (fun s ↦ (deriv (timelikePosModel α c) s).2 / (deriv (timelikePosModel α c) s).1)
        atBot (𝓝 (-1)) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikeNegModel (c := c)
    (Or.inl hα1))).1
  rcases tendsto_slope_spacelikeNegModel_of_pos (c := c) hα0 hα1 with ⟨htop, hbot⟩
  rw [← coneSymmetry_comp_spacelikeNegModel]
  exact ⟨by simpa using tendsto_slope_coneSymmetry_comp isOpen_univ hc2 univ_mem one_ne_zero htop,
    by simpa using tendsto_slope_coneSymmetry_comp isOpen_univ hc2 univ_mem (by norm_num) hbot⟩

/-- Pseudocircle identity $Q(\gamma(s)) = 1$ for `timelikePosModel 1 0`. -/
theorem lorentzPlaneQuad_timelikePosModel_one_zero (s : ℝ) :
    lorentzPlaneQuad (timelikePosModel 1 0 s) = 1 := by
  rw [← coneSymmetry_comp_spacelikeNegModel, Function.comp_apply, lorentzPlaneQuad_coneSymmetry,
    lorentzPlaneQuad_spacelikeNegModel_one_zero, neg_neg]

/-- For $\alpha = 1$ and $c^2 < 1$, $\gamma_1(s) - \gamma_2(s) \to 0$ as $s \to +\infty$. -/
theorem tendsto_timelikePosModel_one_sub_atTop {c : ℝ} (hc : c ^ 2 < 1) :
    Tendsto (fun s ↦ (timelikePosModel 1 c s).1 - (timelikePosModel 1 c s).2) atTop (𝓝 0) :=
  (tendsto_spacelikeNegModel_one_sub_atTop hc).congr fun s ↦ by
    rw [← coneSymmetry_comp_spacelikeNegModel, Function.comp_apply, coneSymmetry_apply]

/-- For $\alpha = 1$ and $c^2 < 1$, $\gamma_1(s) + \gamma_2(s) \to 0$ as $s \to -\infty$. -/
theorem tendsto_timelikePosModel_one_add_atBot {c : ℝ} (hc : c ^ 2 < 1) :
    Tendsto (fun s ↦ (timelikePosModel 1 c s).1 + (timelikePosModel 1 c s).2) atBot (𝓝 0) :=
  (tendsto_spacelikeNegModel_one_add_atBot hc).congr fun s ↦ by
    rw [← coneSymmetry_comp_spacelikeNegModel, Function.comp_apply, coneSymmetry_apply]

/-- For $\alpha = 1$ and $c^2 < 1$, the slopes $\gamma_2'(s)/\gamma_1'(s)$ tend to $\pm 1$. -/
theorem tendsto_slope_timelikePosModel_one {c : ℝ} (hc : c ^ 2 < 1) :
    Tendsto (fun s ↦ (deriv (timelikePosModel 1 c) s).2 / (deriv (timelikePosModel 1 c) s).1)
        atTop (𝓝 1) ∧
      Tendsto (fun s ↦ (deriv (timelikePosModel 1 c) s).2 / (deriv (timelikePosModel 1 c) s).1)
        atBot (𝓝 (-1)) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikeNegModel (α := 1)
    (Or.inr hc))).1
  rcases tendsto_slope_spacelikeNegModel_one hc with ⟨htop, hbot⟩
  rw [← coneSymmetry_comp_spacelikeNegModel]
  exact ⟨by simpa using tendsto_slope_coneSymmetry_comp isOpen_univ hc2 univ_mem one_ne_zero htop,
    by simpa using tendsto_slope_coneSymmetry_comp isOpen_univ hc2 univ_mem (by norm_num) hbot⟩

/-- For $\alpha < 1$, `timelikePosModel α 0 s` converges as $s \to +\infty$ to
$(2^{\alpha / (1 - \alpha)}, 2^{\alpha / (1 - \alpha)}) \in \mathcal{C}$. -/
theorem tendsto_timelikePosModel_atTop_of_lt_one {α : ℝ} (hα : α < 1) :
    (2 ^ (α / (1 - α)), 2 ^ (α / (1 - α))) ∈ lightlikeCone ∧
      Tendsto (timelikePosModel α 0) atTop (𝓝 (2 ^ (α / (1 - α)), 2 ^ (α / (1 - α)))) := by
  rcases tendsto_spacelikeNegModel_atTop_of_lt_one hα with ⟨hmem, hlim⟩
  have hcont : Continuous coneSymmetry := coneSymmetry.toLinearMap.toContinuousLinearMap.continuous
  refine ⟨hmem, ?_⟩
  rw [← coneSymmetry_comp_spacelikeNegModel]
  simpa only [coneSymmetry_apply] using hcont.continuousAt.tendsto.comp hlim

/-- For $\alpha < 1$, `timelikePosModel α 0 s` converges as $s \to -\infty$ to
$(2^{\alpha / (1 - \alpha)}, -2^{\alpha / (1 - \alpha)}) \in \mathcal{C}$. -/
theorem tendsto_timelikePosModel_atBot_of_lt_one {α : ℝ} (hα : α < 1) :
    (2 ^ (α / (1 - α)), -2 ^ (α / (1 - α))) ∈ lightlikeCone ∧
      Tendsto (timelikePosModel α 0) atBot (𝓝 (2 ^ (α / (1 - α)), -2 ^ (α / (1 - α)))) := by
  rcases tendsto_spacelikeNegModel_atBot_of_lt_one hα with ⟨hmem, hlim⟩
  have hcont : Continuous coneSymmetry := coneSymmetry.toLinearMap.toContinuousLinearMap.continuous
  refine ⟨coneSymmetry_mem_lightlikeCone_iff.mp (by simp), ?_⟩
  rw [← coneSymmetry_comp_spacelikeNegModel]
  simpa only [coneSymmetry_apply] using hcont.continuousAt.tendsto.comp hlim

/-- For $\alpha < 0$, the limiting slopes $\gamma_2'(s)/\gamma_1'(s)$ of `timelikePosModel α c`
are $\mp 1$ (Euclidean-orthogonal to the two branches $y = \pm x$ of $\mathcal{C}$). -/
theorem tendsto_slope_timelikePosModel_of_neg {α c : ℝ} (hα : α < 0) :
    Tendsto (fun s ↦ (deriv (timelikePosModel α c) s).2 / (deriv (timelikePosModel α c) s).1)
        atTop (𝓝 (-1)) ∧
      Tendsto (fun s ↦ (deriv (timelikePosModel α c) s).2 / (deriv (timelikePosModel α c) s).1)
        atBot (𝓝 1) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikeNegModel (c := c)
    (Or.inl (by linarith)))).1
  rcases tendsto_slope_spacelikeNegModel_of_neg (c := c) hα with ⟨htop, hbot⟩
  rw [← coneSymmetry_comp_spacelikeNegModel]
  exact ⟨by simpa using tendsto_slope_coneSymmetry_comp isOpen_univ hc2 univ_mem (by norm_num) htop,
    by simpa using tendsto_slope_coneSymmetry_comp isOpen_univ hc2 univ_mem one_ne_zero hbot⟩

/-- Genuine-carrier counterexample to $c > 1$ for $1$-stationary timelike curves in $\mathcal{C}^+$:
for $c = 2 > 1$, $s \mapsto e^{2 s}(\cosh s, \sinh s)$ maps $\mathbb{R}$ into $\mathcal{C}^+$ but is
spacelike (not timelike) and $(-1)$-stationary (not $1$-stationary), whereas for $c = 0$
($c^2 < 1$, $\neg(c > 1)$), `timelikePosModel 1 0` is a $1$-stationary timelike curve in
$\mathcal{C}^+$. -/
theorem counterexample_timelikePos_c_gt_one :
    let γ : ℝ → ℝ × ℝ := polarPosCurve (fun s ↦ Real.exp (2 * s))
    MapsTo γ univ posLorentzCone ∧ IsSpacelikeCurveOn univ γ ∧ ¬ IsTimelikeCurveOn univ γ ∧
      IsAlphaStationaryOn (-1) univ γ ∧ ¬ IsAlphaStationaryOn 1 univ γ ∧
      (IsAlphaStationaryOn 1 univ (timelikePosModel 1 0) ∧
        IsTimelikeCurveOn univ (timelikePosModel 1 0) ∧
        MapsTo (timelikePosModel 1 0) univ posLorentzCone) := by
  intro γ
  have hγ_eq : γ = spacelikePosModel (-1) 2 :=
    funext fun s ↦ by simp [γ, spacelikePosModel_apply, spacelikePosRho_apply]
  have hdom : spacelikePosDomain (-1) = univ := by simp [spacelikePosDomain_def]
  have hsp : IsSpacelikeCurveOn univ γ := by
    rw [hγ_eq, ← hdom]; exact isSpacelikeCurveOn_spacelikePosModel (Or.inr (by norm_num))
  have hstat_neg : IsAlphaStationaryOn (-1) univ γ := by
    rw [hγ_eq, ← hdom]; exact isAlphaStationaryOn_spacelikePosModel (Or.inr (by norm_num))
  have hcone : MapsTo γ univ posLorentzCone := by
    rw [hγ_eq, ← hdom]; exact mapsTo_spacelikePosModel_posLorentzCone (-1) 2
  have hnot_tl : ¬ IsTimelikeCurveOn univ γ := fun htl ↦
    lt_asymm ((isSpacelikeCurveOn_iff.mp hsp).2 0 (mem_univ 0))
      ((isTimelikeCurveOn_iff.mp htl).2 0 (mem_univ 0))
  have hnot_stat1 : ¬ IsAlphaStationaryOn 1 univ γ := fun hstat1 ↦ by
    have hρ : ContDiffOn ℝ 2 (fun s : ℝ ↦ Real.exp (2 * s)) univ :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
    have hd_exp : deriv (fun s : ℝ ↦ Real.exp (2 * s)) 0 = 2 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).exp).congr_deriv (by norm_num)).deriv
    have hd0 : deriv γ 0 = (2, 1) := by
      rw [deriv_polarPosCurve isOpen_univ hρ (mem_univ 0), hd_exp]; norm_num
    have hq0 : lorentzPlaneQuad (deriv γ 0) ≠ 0 := by rw [hd0, lorentzPlaneQuad_apply]; norm_num
    have heq_neg := (isAlphaStationaryEqAt_iff_coneSymmetry_deriv hq0).mp
      ((isAlphaStationaryOn_iff.mp hstat_neg).2.2 0 (mem_univ 0))
    have heq_pos := (isAlphaStationaryEqAt_iff_coneSymmetry_deriv hq0).mp
      ((isAlphaStationaryOn_iff.mp hstat1).2.2 0 (mem_univ 0))
    rw [heq_neg] at heq_pos; have hγ0 : γ 0 = (1, 0) := by simp [γ]
    rw [hd0, hγ0, coneSymmetry_apply, lorentzPlaneBilin_apply, lorentzPlaneQuad_apply] at heq_pos
    norm_num at heq_pos
  exact ⟨hcone, hsp, hnot_tl, hstat_neg, hnot_stat1,
    isAlphaStationaryOn_timelikePosModel (Or.inr (by norm_num)),
    isTimelikeCurveOn_timelikePosModel (Or.inr (by norm_num)),
    mapsTo_timelikePosModel_posLorentzCone 1 0⟩

/-- Genuine-carrier counterexample to a vertical-translation asymptote in $\mathcal{C}^+$: for every
$\alpha > 1$, `timelikePosModel α 0` is an $\alpha$-stationary timelike curve in $\mathcal{C}^+$,
and there is no vertical shift $(0, b) + \mathcal{C}$ to which both branches are asymptotic. -/
theorem counterexample_timelikePos_vertical_asymptote {α : ℝ} (hα : 1 < α) :
    IsAlphaStationaryOn α univ (timelikePosModel α 0) ∧
      IsTimelikeCurveOn univ (timelikePosModel α 0) ∧
      MapsTo (timelikePosModel α 0) univ posLorentzCone ∧
      ¬ ∃ b : ℝ,
        Tendsto (fun s ↦ |(timelikePosModel α 0 s).2 - b| - |(timelikePosModel α 0 s).1|)
          atTop (𝓝 0) ∧
        Tendsto (fun s ↦ |(timelikePosModel α 0 s).2 - b| - |(timelikePosModel α 0 s).1|)
          atBot (𝓝 0) := by
  refine ⟨isAlphaStationaryOn_timelikePosModel (Or.inl hα.ne'),
    isTimelikeCurveOn_timelikePosModel (Or.inl hα.ne'),
    mapsTo_timelikePosModel_posLorentzCone α 0, ?_⟩
  rintro ⟨b, htop, hbot⟩
  have hρ_ge : ∀ s : ℝ, 1 ≤ spacelikeNegRho α 0 s := fun s ↦ by
    rw [spacelikeNegRho_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hα.ne')]
    exact Real.one_le_rpow (Real.one_le_cosh _) (one_div_nonneg.mpr (by linarith))
  have hsh_top : Tendsto Real.sinh atTop atTop :=
    ((Real.tendsto_exp_atTop.atTop_add
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg)).atTop_div_const two_pos).congr
      fun s ↦ by dsimp; rw [Real.sinh_eq]; ring
  have hy_top : Tendsto (fun s ↦ (timelikePosModel α 0 s).2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hsh_top
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [timelikePosModel_apply]
    exact le_mul_of_one_le_left (Real.sinh_nonneg_iff.mpr hs) (hρ_ge s)
  have hy_bot : Tendsto (fun s ↦ (timelikePosModel α 0 s).2) atBot atBot := by
    have hsh_bot : Tendsto Real.sinh atBot atBot :=
      (tendsto_neg_atTop_atBot.comp (hsh_top.comp tendsto_neg_atBot_atTop)).congr fun s ↦ by
        simp [Real.sinh_neg]
    refine tendsto_atBot_mono' atBot ?_ hsh_bot
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    rw [timelikePosModel_apply]; nlinarith [hρ_ge s, Real.sinh_nonpos_iff.mpr hs]
  have hx_pos : ∀ s : ℝ, 0 < (timelikePosModel α 0 s).1 := fun s ↦ by
    rw [timelikePosModel_apply]; exact mul_pos (spacelikeNegRho_pos α 0 s) (Real.cosh_pos s)
  have htop' : Tendsto (fun s ↦ |(timelikePosModel α 0 s).2 - b| - |(timelikePosModel α 0 s).1|)
      atTop (𝓝 (-(2 ^ (1 / (1 - α))) - b)) := by
    refine (((tendsto_timelikePosModel_sub_atTop hα).neg).sub_const b).congr' ?_
    filter_upwards [hy_top.eventually (eventually_ge_atTop b)] with s hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_pos (hx_pos s)]; ring
  have hbot' : Tendsto (fun s ↦ |(timelikePosModel α 0 s).2 - b| - |(timelikePosModel α 0 s).1|)
      atBot (𝓝 (b - 2 ^ (1 / (1 - α)))) := by
    refine ((tendsto_const_nhds (x := b)).sub (tendsto_timelikePosModel_add_atBot hα)).congr' ?_
    filter_upwards [hy_bot.eventually (eventually_le_atBot b)] with s hs
    rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_pos (hx_pos s)]; ring
  have hb1 : -(2 ^ (1 / (1 - α))) - b = 0 := tendsto_nhds_unique htop' htop
  have hb2 : b - 2 ^ (1 / (1 - α)) = 0 := tendsto_nhds_unique hbot' hbot
  linarith [Real.rpow_pos_of_pos two_pos (1 / (1 - α))]
end TimelikePosClassification

/-! ### 3. Classification & Asymptotics of $\alpha$-Stationary Timelike Curves in $\mathcal{C}^-$ -/

section TimelikeNegClassification
/-- Model $\alpha$-stationary timelike curve $s \mapsto \rho_{\alpha, c}(s)(\sinh s, \cosh s)$
in $\mathcal{C}^-$ on `spacelikePosDomain α`. -/
def timelikeNegModel (α c : ℝ) : ℝ → ℝ × ℝ := polarNegCurve (spacelikePosRho α c)

theorem timelikeNegModel_def (α c : ℝ) :
    timelikeNegModel α c = polarNegCurve (spacelikePosRho α c) := by rfl

@[simp, grind =] theorem timelikeNegModel_apply (α c s : ℝ) :
    timelikeNegModel α c s =
      (spacelikePosRho α c s * Real.sinh s, spacelikePosRho α c s * Real.cosh s) := by
  rw [timelikeNegModel_def, polarNegCurve_apply]

@[simp] theorem coneSymmetry_comp_spacelikePosModel (α c : ℝ) :
    coneSymmetry ∘ spacelikePosModel α c = timelikeNegModel α c := by
  rw [spacelikePosModel_def, timelikeNegModel_def, coneSymmetry_comp_polarPosCurve]

@[simp] theorem coneSymmetry_comp_timelikeNegModel (α c : ℝ) :
    coneSymmetry ∘ timelikeNegModel α c = spacelikePosModel α c := by
  rw [timelikeNegModel_def, spacelikePosModel_def, coneSymmetry_comp_polarNegCurve]

/-- `timelikeNegModel α c` maps `spacelikePosDomain α` into `upperNegCone`. -/
theorem mapsTo_timelikeNegModel_upperNegCone (α c : ℝ) :
    MapsTo (timelikeNegModel α c) (spacelikePosDomain α) upperNegCone := fun _ hs ↦
  polarNegCurve_mem_upperNegCone (spacelikePosRho_pos hs)

/-- `timelikeNegModel α c` maps `spacelikePosDomain α` into `negLorentzCone`. -/
theorem mapsTo_timelikeNegModel_negLorentzCone (α c : ℝ) :
    MapsTo (timelikeNegModel α c) (spacelikePosDomain α) negLorentzCone := fun _ hs ↦
  polarNegCurve_mem_negLorentzCone (spacelikePosRho_pos hs).ne'

/-- `timelikeNegModel α c` is timelike on `spacelikePosDomain α` when $\alpha \ne -1$ or
$1 < c^2$. -/
theorem isTimelikeCurveOn_timelikeNegModel {α c : ℝ} (hparam : α ≠ -1 ∨ 1 < c ^ 2) :
    IsTimelikeCurveOn (spacelikePosDomain α) (timelikeNegModel α c) := by
  rw [← coneSymmetry_comp_spacelikePosModel,
    isTimelikeCurveOn_coneSymmetry_comp_iff (isOpen_spacelikePosDomain α)]
  exact isSpacelikeCurveOn_spacelikePosModel hparam

/-- `timelikeNegModel α c` is $\alpha$-stationary on `spacelikePosDomain α` when $\alpha \ne -1$ or
$1 < c^2$. -/
theorem isAlphaStationaryOn_timelikeNegModel {α c : ℝ} (hparam : α ≠ -1 ∨ 1 < c ^ 2) :
    IsAlphaStationaryOn α (spacelikePosDomain α) (timelikeNegModel α c) := by
  rw [← coneSymmetry_comp_spacelikePosModel,
    isAlphaStationaryOn_coneSymmetry_comp_iff (isOpen_spacelikePosDomain α)]
  exact isAlphaStationaryOn_spacelikePosModel hparam

/-- Exact velocity formula for `timelikeNegModel α c` on `spacelikePosDomain α` when
$\alpha \ne -1$. -/
theorem deriv_timelikeNegModel_of_ne_neg_one {α c s : ℝ} (hα : α ≠ -1)
    (hs : s ∈ spacelikePosDomain α) :
    deriv (timelikeNegModel α c) s =
      Real.sinh ((α + 1) * s) ^ (-(α + 2) / (α + 1)) •
        (Real.sinh (α * s), -Real.cosh (α * s)) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikePosModel (c := c)
    (Or.inl hα))).1
  rw [← coneSymmetry_comp_spacelikePosModel,
    deriv_coneSymmetry_comp (isOpen_spacelikePosDomain α) hc2 hs,
    deriv_spacelikePosModel_of_ne_neg_one hα hs, map_smul, coneSymmetry_apply]

/-- Inverse-slope formula $\gamma_1'(s)/\gamma_2'(s) = -\tanh(\alpha s)$ for `timelikeNegModel α c`
when $\alpha \ne -1$. -/
theorem invSlope_timelikeNegModel_of_ne_neg_one {α c s : ℝ} (hα : α ≠ -1)
    (hs : s ∈ spacelikePosDomain α) :
    (deriv (timelikeNegModel α c) s).1 / (deriv (timelikeNegModel α c) s).2 =
      -Real.tanh (α * s) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikePosModel (c := c)
    (Or.inl hα))).1
  rw [← coneSymmetry_comp_spacelikePosModel,
    deriv_coneSymmetry_comp (isOpen_spacelikePosDomain α) hc2 hs, coneSymmetry_apply,
    slope_spacelikePosModel_of_ne_neg_one hα hs]

/-- Converse classification for non-radial $\alpha$-stationary timelike curves in
$\mathcal{C}^-$. -/
theorem exists_isometry_smul_timelikeNegModel_of_nonradial {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I γ) (htl : IsTimelikeCurveOn I γ)
    (hcone : MapsTo γ I negLorentzCone)
    (hnonrad : ∀ t ∈ I, lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) ≠ 0) :
    ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r c : ℝ) (φ : ℝ → ℝ),
      TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧ 0 < r ∧
      ((α ≠ -1 ∧ c = 0) ∨ (α = -1 ∧ 1 < c ^ 2)) ∧ ContDiffOn ℝ 2 φ I ∧
      MapsTo φ I (spacelikePosDomain α) ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
      ∀ t ∈ I, γ t = r • L (timelikeNegModel α c (φ t)) := by
  have hc2 := (isTimelikeCurveOn_iff.mp htl).1
  have hcone' : MapsTo (coneSymmetry ∘ γ) I posLorentzCone := fun t ht ↦
    coneSymmetry_mem_posLorentzCone_iff.mpr (hcone ht)
  have hnr' : ∀ t ∈ I,
      lorentzPlaneBilin (lorentzUnitNormal (coneSymmetry ∘ γ) t) ((coneSymmetry ∘ γ) t) ≠ 0 :=
    fun t ht ↦ by
      rw [lorentzUnitNormal_coneSymmetry_comp hI hc2 ht, Function.comp_apply,
        lorentzPlaneBilin_coneSymmetry]
      exact neg_ne_zero.mpr (hnonrad t ht)
  rcases exists_isometry_smul_spacelikePosModel_of_nonradial hI hconn hne
      ((isAlphaStationaryOn_coneSymmetry_comp_iff hI).mpr hstat)
      ((isSpacelikeCurveOn_coneSymmetry_comp_iff hI).mpr htl) hcone' hnr' with
    ⟨L₀, r, c, φ, hL₀, hr, hc, hφ, hmaps, hdφ, heq⟩
  refine ⟨coneSymmetry.trans (L₀.trans coneSymmetry), r, c, φ,
    isIsometry_coneSymmetry_conj hL₀, hr, hc, hφ, hmaps, hdφ, fun t ht ↦ ?_⟩
  have h := congrArg coneSymmetry (heq t ht)
  rw [Function.comp_apply, coneSymmetry_coneSymmetry, map_smul,
    ← coneSymmetry_comp_timelikeNegModel] at h
  simpa only [LinearEquiv.trans_apply, Function.comp_apply] using h

/-- Complete classification dichotomy for $\alpha$-stationary timelike curves in $\mathcal{C}^-$:
every such curve on a nonempty open preconnected $I \subseteq \mathbb{R}$ either lies in a
timelike radial line through $(0, 0)$ or is congruent to `timelikeNegModel α c`. -/
theorem exists_radial_or_isometry_smul_timelikeNegModel {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I γ) (htl : IsTimelikeCurveOn I γ)
    (hcone : MapsTo γ I negLorentzCone) :
    (∃ u₀ : ℝ × ℝ, lorentzPlaneQuad u₀ = -1 ∧ u₀ ∈ negLorentzCone ∧
        ∀ t ∈ I, ∃ c : ℝ, c ≠ 0 ∧ γ t = c • u₀) ∨
      ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r c : ℝ) (φ : ℝ → ℝ),
        TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧ 0 < r ∧
        ((α ≠ -1 ∧ c = 0) ∨ (α = -1 ∧ 1 < c ^ 2)) ∧ ContDiffOn ℝ 2 φ I ∧
        MapsTo φ I (spacelikePosDomain α) ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
        ∀ t ∈ I, γ t = r • L (timelikeNegModel α c (φ t)) := by
  have hcone' : MapsTo (coneSymmetry ∘ γ) I posLorentzCone := fun t ht ↦
    coneSymmetry_mem_posLorentzCone_iff.mpr (hcone ht)
  rcases exists_radial_or_isometry_smul_spacelikePosModel hI hconn hne
      ((isAlphaStationaryOn_coneSymmetry_comp_iff hI).mpr hstat)
      ((isSpacelikeCurveOn_coneSymmetry_comp_iff hI).mpr htl) hcone' with
    ⟨u₀, hu₀_q, hu₀_cone, hrad⟩ | ⟨L₀, r, c, φ, hL₀, hr, hc, hφ, hmaps, hdφ, heq⟩
  · left; refine ⟨coneSymmetry u₀, by rw [lorentzPlaneQuad_coneSymmetry, hu₀_q],
      coneSymmetry_mem_negLorentzCone_iff.mpr hu₀_cone, fun t ht ↦ ?_⟩
    rcases hrad t ht with ⟨c, hc_ne, heq⟩; refine ⟨c, hc_ne, ?_⟩
    have h := congrArg coneSymmetry heq
    rwa [Function.comp_apply, coneSymmetry_coneSymmetry, map_smul] at h
  · right; refine ⟨coneSymmetry.trans (L₀.trans coneSymmetry), r, c, φ,
      isIsometry_coneSymmetry_conj hL₀, hr, hc, hφ, hmaps, hdφ, fun t ht ↦ ?_⟩
    have h := congrArg coneSymmetry (heq t ht)
    rw [Function.comp_apply, coneSymmetry_coneSymmetry, map_smul,
      ← coneSymmetry_comp_timelikeNegModel] at h
    simpa only [LinearEquiv.trans_apply, Function.comp_apply] using h

/-- For $\alpha > -1$, `timelikeNegModel α 0 s` converges as $s \to +\infty$ to
$(2^{-\alpha / (\alpha + 1)}, 2^{-\alpha / (\alpha + 1)}) \in \mathcal{C}$ (outside
$\mathcal{C}^-$). -/
theorem tendsto_timelikeNegModel_atTop_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    (2 ^ (-α / (α + 1)), 2 ^ (-α / (α + 1))) ∈ lightlikeCone ∧
      (2 ^ (-α / (α + 1)), 2 ^ (-α / (α + 1))) ∉ negLorentzCone ∧
      Tendsto (timelikeNegModel α 0) atTop (𝓝 (2 ^ (-α / (α + 1)), 2 ^ (-α / (α + 1)))) := by
  rcases tendsto_spacelikePosModel_atTop_of_gt_neg_one hα with ⟨hmem, hlim⟩
  have hcont : Continuous coneSymmetry := coneSymmetry.toLinearMap.toContinuousLinearMap.continuous
  refine ⟨hmem, fun hn ↦ notMem_lightlikeCone_of_mem_negLorentzCone hn hmem, ?_⟩
  rw [← coneSymmetry_comp_spacelikePosModel]
  simpa only [coneSymmetry_apply] using hcont.continuousAt.tendsto.comp hlim

/-- For $\alpha > 0$, the slope $\gamma_2'(s)/\gamma_1'(s)$ of `timelikeNegModel α c` tends to
$-1$ as $s \to +\infty$ (Euclidean-orthogonal to $y = x$). -/
theorem tendsto_slope_timelikeNegModel_atTop_of_pos {α c : ℝ} (hα : 0 < α) :
    Tendsto (fun s ↦ (deriv (timelikeNegModel α c) s).2 / (deriv (timelikeNegModel α c) s).1)
      atTop (𝓝 (-1)) := by
  have hα1 : -1 < α := by linarith
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikePosModel (c := c)
    (Or.inl hα1.ne'))).1
  have hdom : spacelikePosDomain α ∈ atTop := by
    rw [spacelikePosDomain_of_gt_neg_one hα1]; exact eventually_gt_atTop 0
  rw [← coneSymmetry_comp_spacelikePosModel]
  simpa using tendsto_slope_coneSymmetry_comp (isOpen_spacelikePosDomain α) hc2 hdom (by norm_num)
    (tendsto_slope_spacelikePosModel_atTop_of_pos (c := c) hα)

/-- For $-1 < \alpha < 0$, the slope $\gamma_2'(s)/\gamma_1'(s)$ of `timelikeNegModel α c` tends to
$1$ as $s \to +\infty$ (tangential to $y = x$). -/
theorem tendsto_slope_timelikeNegModel_atTop_of_neg_of_gt_neg_one {α c : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) :
    Tendsto (fun s ↦ (deriv (timelikeNegModel α c) s).2 / (deriv (timelikeNegModel α c) s).1)
      atTop (𝓝 1) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikePosModel (c := c)
    (Or.inl hα1.ne'))).1
  have hdom : spacelikePosDomain α ∈ atTop := by
    rw [spacelikePosDomain_of_gt_neg_one hα1]; exact eventually_gt_atTop 0
  rw [← coneSymmetry_comp_spacelikePosModel]
  simpa using tendsto_slope_coneSymmetry_comp (isOpen_spacelikePosDomain α) hc2 hdom one_ne_zero
    (tendsto_slope_spacelikePosModel_atTop_of_neg_of_gt_neg_one (c := c) hα1 hα0)

/-- For $\alpha > -1$, the second coordinate $\gamma_2(s)$ of `timelikeNegModel α 0` tends to
$+\infty$ as $s \to 0^+$. -/
theorem tendsto_snd_timelikeNegModel_nhdsGT_zero {α : ℝ} (hα : -1 < α) :
    Tendsto (fun s ↦ (timelikeNegModel α 0 s).2) (𝓝[>] 0) atTop :=
  (tendsto_fst_spacelikePosModel_nhdsGT_zero hα).congr fun s ↦ by
    rw [← coneSymmetry_comp_spacelikePosModel, Function.comp_apply, coneSymmetry_apply]

/-- For $\alpha > 0$, the first coordinate $\gamma_1(s)$ of `timelikeNegModel α 0` tends to $0$ as
$s \to 0^+$ (asymptotic to the positive $y$-axis). -/
theorem tendsto_fst_timelikeNegModel_nhdsGT_zero_of_pos {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s ↦ (timelikeNegModel α 0 s).1) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_snd_spacelikePosModel_nhdsGT_zero_of_pos hα).congr fun s ↦ by
    rw [← coneSymmetry_comp_spacelikePosModel, Function.comp_apply, coneSymmetry_apply]

/-- For $-1 < \alpha < 0$, the first coordinate $\gamma_1(s)$ of `timelikeNegModel α 0` tends to
$+\infty$ as $s \to 0^+$. -/
theorem tendsto_fst_timelikeNegModel_nhdsGT_zero_of_neg_of_gt_neg_one {α : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) :
    Tendsto (fun s ↦ (timelikeNegModel α 0 s).1) (𝓝[>] 0) atTop :=
  (tendsto_snd_spacelikePosModel_nhdsGT_zero_of_neg_of_gt_neg_one hα1 hα0).congr fun s ↦ by
    rw [← coneSymmetry_comp_spacelikePosModel, Function.comp_apply, coneSymmetry_apply]

/-- For $\alpha = -1$ and $c > 1$, `timelikeNegModel (-1) c` tends to $(0, 0)$ with slope $-1$
as $s \to -\infty$. -/
theorem tendsto_timelikeNegModel_neg_one_atBot {c : ℝ} (hc : 1 < c) :
    Tendsto (timelikeNegModel (-1) c) atBot (𝓝 (0, 0)) ∧
      Tendsto (fun s ↦ (deriv (timelikeNegModel (-1) c) s).2 /
        (deriv (timelikeNegModel (-1) c) s).1) atBot (𝓝 (-1)) := by
  rcases tendsto_spacelikePosModel_neg_one_atBot hc with ⟨hpt, hsl⟩
  have hcont : Continuous coneSymmetry := coneSymmetry.toLinearMap.toContinuousLinearMap.continuous
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikePosModel (α := -1)
    (Or.inr (by nlinarith)))).1
  have hdom : spacelikePosDomain (-1) ∈ atBot := by simp [spacelikePosDomain_def]
  rw [← coneSymmetry_comp_spacelikePosModel]
  have hsl' := tendsto_slope_coneSymmetry_comp (isOpen_spacelikePosDomain (-1)) hc2 hdom
    (by norm_num) hsl
  exact ⟨by simpa only [coneSymmetry_apply] using hcont.continuousAt.tendsto.comp hpt,
    by simpa using hsl'⟩

/-- For $\alpha = -1$ and $c < -1$, `timelikeNegModel (-1) c` tends to $(0, 0)$ with slope $1$
as $s \to +\infty$. -/
theorem tendsto_timelikeNegModel_neg_one_atTop {c : ℝ} (hc : c < -1) :
    Tendsto (timelikeNegModel (-1) c) atTop (𝓝 (0, 0)) ∧
      Tendsto (fun s ↦ (deriv (timelikeNegModel (-1) c) s).2 /
        (deriv (timelikeNegModel (-1) c) s).1) atTop (𝓝 1) := by
  rcases tendsto_spacelikePosModel_neg_one_atTop hc with ⟨hpt, hsl⟩
  have hcont : Continuous coneSymmetry := coneSymmetry.toLinearMap.toContinuousLinearMap.continuous
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikePosModel (α := -1)
    (Or.inr (by nlinarith)))).1
  have hdom : spacelikePosDomain (-1) ∈ atTop := by simp [spacelikePosDomain_def]
  rw [← coneSymmetry_comp_spacelikePosModel]
  have hsl' := tendsto_slope_coneSymmetry_comp (isOpen_spacelikePosDomain (-1)) hc2 hdom
    one_ne_zero hsl
  exact ⟨by simpa only [coneSymmetry_apply] using hcont.continuousAt.tendsto.comp hpt,
    by simpa using hsl'⟩

/-- For $\alpha < -1$, as $s \to 0^-$, `timelikeNegModel α 0` tends to $(0, 0)$ tangentially to the
$y$-axis ($\gamma_1'(s)/\gamma_2'(s) \to 0$). -/
theorem tendsto_timelikeNegModel_nhdsLT_zero_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Tendsto (timelikeNegModel α 0) (𝓝[<] 0) (𝓝 (0, 0)) ∧
      Tendsto (fun s ↦ (deriv (timelikeNegModel α 0) s).1 /
        (deriv (timelikeNegModel α 0) s).2) (𝓝[<] 0) (𝓝 0) := by
  rcases tendsto_spacelikePosModel_nhdsLT_zero_of_lt_neg_one hα with ⟨hpt, hsl⟩
  have hcont : Continuous coneSymmetry := coneSymmetry.toLinearMap.toContinuousLinearMap.continuous
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikePosModel (c := 0)
    (Or.inl hα.ne))).1
  refine ⟨by rw [← coneSymmetry_comp_spacelikePosModel]; simpa only [coneSymmetry_apply] using
    hcont.continuousAt.tendsto.comp hpt, hsl.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
  have hdom : s ∈ spacelikePosDomain α := by rw [spacelikePosDomain_of_lt_neg_one hα]; exact hs
  rw [← coneSymmetry_comp_spacelikePosModel,
    deriv_coneSymmetry_comp (isOpen_spacelikePosDomain α) hc2 hdom, coneSymmetry_apply]

/-- For $\alpha < -1$, as $s \to -\infty$, $\gamma_1(s) + \gamma_2(s) \to 2^{1 / (\alpha + 1)}$ and
$\gamma_2'(s)/\gamma_1'(s) \to -1$. -/
theorem tendsto_timelikeNegModel_add_atBot_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Tendsto (fun s ↦ (timelikeNegModel α 0 s).1 + (timelikeNegModel α 0 s).2)
        atBot (𝓝 (2 ^ (1 / (α + 1)))) ∧
      Tendsto (fun s ↦ (deriv (timelikeNegModel α 0) s).2 /
        (deriv (timelikeNegModel α 0) s).1) atBot (𝓝 (-1)) := by
  rcases tendsto_spacelikePosModel_add_atBot_of_lt_neg_one hα with ⟨hsum, hsl⟩
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikePosModel (c := 0)
    (Or.inl hα.ne))).1
  have hdom : spacelikePosDomain α ∈ atBot := by
    rw [spacelikePosDomain_of_lt_neg_one hα]; exact eventually_lt_atBot 0
  refine ⟨hsum.congr fun s ↦ by
    rw [← coneSymmetry_comp_spacelikePosModel, Function.comp_apply, coneSymmetry_apply, add_comm],
    ?_⟩
  rw [← coneSymmetry_comp_spacelikePosModel]
  simpa using tendsto_slope_coneSymmetry_comp (isOpen_spacelikePosDomain α) hc2 hdom (by norm_num)
    hsl

/-- Genuine-carrier counterexample to $\alpha = 1, c^2 > 1$ for timelike curves in $\mathcal{C}^-$:
for $c = 2$ ($c^2 > 1$), $s \mapsto e^{2 s}(\sinh s, \cosh s)$ is a timelike curve in
$\mathcal{C}^-$ that is $(-1)$-stationary, not $1$-stationary. -/
theorem counterexample_timelikeNeg_alpha_one :
    let γ : ℝ → ℝ × ℝ := polarNegCurve (fun s ↦ Real.exp (2 * s))
    MapsTo γ univ negLorentzCone ∧ IsTimelikeCurveOn univ γ ∧
      IsAlphaStationaryOn (-1) univ γ ∧ ¬ IsAlphaStationaryOn 1 univ γ := by
  intro γ
  have hγ_eq : γ = timelikeNegModel (-1) 2 :=
    funext fun s ↦ by simp [γ, timelikeNegModel_apply, spacelikePosRho_apply]
  have hdom : spacelikePosDomain (-1) = univ := by simp [spacelikePosDomain_def]
  have hcone : MapsTo γ univ negLorentzCone := by
    rw [hγ_eq, ← hdom]; exact mapsTo_timelikeNegModel_negLorentzCone (-1) 2
  have htl : IsTimelikeCurveOn univ γ := by
    rw [hγ_eq, ← hdom]; exact isTimelikeCurveOn_timelikeNegModel (Or.inr (by norm_num))
  have hstat_neg : IsAlphaStationaryOn (-1) univ γ := by
    rw [hγ_eq, ← hdom]; exact isAlphaStationaryOn_timelikeNegModel (Or.inr (by norm_num))
  refine ⟨hcone, htl, hstat_neg, fun hstat1 ↦ ?_⟩
  have hρ : ContDiffOn ℝ 2 (fun s : ℝ ↦ Real.exp (2 * s)) univ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hd_exp : deriv (fun s : ℝ ↦ Real.exp (2 * s)) 0 = 2 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).exp).congr_deriv (by norm_num)).deriv
  have hd0 : deriv γ 0 = (1, 2) := by
    rw [deriv_polarNegCurve isOpen_univ hρ (mem_univ 0), hd_exp]; norm_num
  have hq0 : lorentzPlaneQuad (deriv γ 0) ≠ 0 := by rw [hd0, lorentzPlaneQuad_apply]; norm_num
  have heq_neg := (isAlphaStationaryEqAt_iff_coneSymmetry_deriv hq0).mp
    ((isAlphaStationaryOn_iff.mp hstat_neg).2.2 0 (mem_univ 0))
  have heq_pos := (isAlphaStationaryEqAt_iff_coneSymmetry_deriv hq0).mp
    ((isAlphaStationaryOn_iff.mp hstat1).2.2 0 (mem_univ 0))
  rw [heq_neg] at heq_pos; have hγ0 : γ 0 = (0, 1) := by simp [γ]
  rw [hd0, hγ0, coneSymmetry_apply, lorentzPlaneBilin_apply, lorentzPlaneQuad_apply] at heq_pos
  norm_num at heq_pos

/-- Genuine-carrier counterexample: the timelike radial ray $t \mapsto (0, t)$ on $(0, \infty)$ is
$\alpha$-stationary in $\mathcal{C}^-$ for all $\alpha$, yet never congruent to
`timelikeNegModel α c`. -/
theorem counterexample_radial_timelike_neg (α : ℝ) :
    let γ : ℝ → ℝ × ℝ := fun t ↦ (0, t)
    IsAlphaStationaryOn α (Ioi 0) γ ∧ IsTimelikeCurveOn (Ioi 0) γ ∧
      MapsTo γ (Ioi 0) negLorentzCone ∧ ¬ ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r c : ℝ) (φ : ℝ → ℝ),
        TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧ 0 < r ∧
        ContDiffOn ℝ 2 φ (Ioi 0) ∧ MapsTo φ (Ioi 0) (spacelikePosDomain α) ∧
        (∀ t ∈ Ioi (0 : ℝ), deriv φ t ≠ 0) ∧
        ∀ t ∈ Ioi (0 : ℝ), γ t = r • L (timelikeNegModel α c (φ t)) := by
  intro γ; rcases counterexample_radial_spacelike_pos α with ⟨hstat_sp, hsp, hcone_sp, hnot_sp⟩
  have hγ_sym : coneSymmetry ∘ (fun t : ℝ ↦ (t, (0 : ℝ))) = γ := funext fun t ↦ by simp [γ]
  refine ⟨by rw [← hγ_sym, isAlphaStationaryOn_coneSymmetry_comp_iff isOpen_Ioi]; exact hstat_sp,
    by rw [← hγ_sym, isTimelikeCurveOn_coneSymmetry_comp_iff isOpen_Ioi]; exact hsp,
    fun t ht ↦ by rw [← hγ_sym, Function.comp_apply, coneSymmetry_mem_negLorentzCone_iff]
                  exact hcone_sp ht, ?_⟩
  rintro ⟨L, r, c, φ, hL, hr, hφ, hmaps, hdφ, heq⟩
  refine hnot_sp ⟨coneSymmetry.trans (L.trans coneSymmetry), r, c, φ,
    isIsometry_coneSymmetry_conj hL, hr, hφ, hmaps, hdφ, fun t ht ↦ ?_⟩
  have h := congrArg coneSymmetry (heq t ht)
  rw [show coneSymmetry (γ t) = (t, 0) by simp [γ], map_smul,
    ← coneSymmetry_comp_spacelikePosModel] at h
  simpa only [LinearEquiv.trans_apply, Function.comp_apply, coneSymmetry_coneSymmetry] using h
end TimelikeNegClassification
end Papers.arxiv_2508_17314
end
