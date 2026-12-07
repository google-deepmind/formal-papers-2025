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

public import Papers.arxiv_2508_17314.ConeInversion

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Classification of $\alpha$-Stationary Spacelike Curves in $\mathcal{C}^-$

Radial support-function dichotomy for general $\alpha$-stationary curves and complete
classification, forward verification, asymptotic geometry, and lightlike-cone separation of
$\alpha$-stationary spacelike curves in $\mathcal{C}^-$ for `arXiv:2508.17314v1` under standard
Lean axioms:
- General local Grönwall zero-set dichotomy on preconnected open sets for $b' = g b$, and
  non-vanishing of $\langle N(t), \gamma(t)\rangle$ along spacelike curves in $\mathcal{C}^-$;
- Explicit hyperbolic polar models `spacelikeNegRho` and `spacelikeNegModel` in $\mathcal{C}^-$,
  forward verification, velocity/slope formulas, and converse classification up to $O(1, 1)$,
  positive dilations, and $C^2$ reparametrizations on nonempty open preconnected intervals;
- Asymptotic limits across all four regimes ($\alpha > 1$, $\alpha = 1$ with $c^2 < 1$,
  $0 < \alpha < 1$, $\alpha < 0$) and separation from `lightlikeCone` via `upperShiftedCone` and
  `farFromLightlikeCone` when $\alpha > 1$.

## Main declarations

- `Papers.arxiv_2508_17314.eq_zero_or_ne_zero_of_hasDerivAt_mul`,
  `Papers.arxiv_2508_17314.lorentzPlaneBilin_unitNormal_ne_zero_of_spacelike_negLorentzCone`
- `Papers.arxiv_2508_17314.spacelikeNegRho`, `Papers.arxiv_2508_17314.spacelikeNegModel`,
  `Papers.arxiv_2508_17314.isSpacelikeCurveOn_spacelikeNegModel`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_spacelikeNegModel`,
  `Papers.arxiv_2508_17314.exists_isometry_smul_spacelikeNegModel`
- `Papers.arxiv_2508_17314.tendsto_spacelikeNegModel_sub_atTop`,
  `Papers.arxiv_2508_17314.tendsto_spacelikeNegModel_add_atBot`,
  `Papers.arxiv_2508_17314.mapsTo_spacelikeNegModel_upperShiftedCone`,
  `Papers.arxiv_2508_17314.mapsTo_spacelikeNegModel_farFromLightlikeCone`,
  `Papers.arxiv_2508_17314.tendsto_spacelikeNegModel_atTop_of_lt_one`,
  `Papers.arxiv_2508_17314.tendsto_spacelikeNegModel_atBot_of_lt_one`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`),
  Section 4 (`\label{pr41}`, `\eqref{so}`, Remark 4.2, lines 363--428).

## Formalization Notes

- In the proof of Theorem 4.1(4) ($\alpha < 0$, line 411 of `arXiv:2508.17314v1`), the slope limit
  is printed as $\pm 1$; since $\gamma_2'(s)/\gamma_1'(s) = \tanh(\alpha s)$ and $\alpha < 0$, the
  limits are $\mp 1$ (`-1` at $+\infty$, `+1` at $-\infty$), matching Theorem 4.1(4)
  (`tendsto_slope_spacelikeNegModel_of_neg`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Spacelike Symmetries and Zero-Set Dichotomy -/

section RadialDichotomy

/-- Invariance of `IsSpacelikeCurveOn` under $C^2$ reparametrizations with nonzero derivative. -/
theorem IsSpacelikeCurveOn.comp {I J : Set ℝ} {γ : ℝ → ℝ × ℝ} {φ : ℝ → ℝ}
    (hγ : IsSpacelikeCurveOn I γ) (hI : IsOpen I) (hJ : IsOpen J)
    (hφ : ContDiffOn ℝ 2 φ J) (hmaps : MapsTo φ J I) (hdφ : ∀ u ∈ J, deriv φ u ≠ 0) :
    IsSpacelikeCurveOn J (γ ∘ φ) := by
  rcases isSpacelikeCurveOn_iff.mp hγ with ⟨hc2, hpos⟩
  refine isSpacelikeCurveOn_iff.mpr ⟨hc2.comp hφ hmaps, fun u hu ↦ ?_⟩
  rw [((differentiableAt_of_contDiffOn_two hI hc2 (hmaps hu)).hasDerivAt.scomp u
    (differentiableAt_of_contDiffOn_two hJ hφ hu).hasDerivAt).deriv, lorentzPlaneQuad_smul]
  exact mul_pos (sq_pos_of_ne_zero (hdφ u hu)) (hpos (φ u) (hmaps hu))

/-- Invariance of `IsSpacelikeCurveOn` under linear Lorentzian isometries $L \in O(1, 1)$. -/
theorem IsSpacelikeCurveOn.map_isIsometry {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} (hγ : IsSpacelikeCurveOn I γ) (hI : IsOpen I)
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L) : IsSpacelikeCurveOn I (L ∘ γ) := by
  rcases isSpacelikeCurveOn_iff.mp hγ with ⟨hc2, hpos⟩
  let Lc := L.toContinuousLinearMap
  refine isSpacelikeCurveOn_iff.mpr ⟨Lc.contDiff.comp_contDiffOn hc2, fun t ht ↦ ?_⟩
  have hd : deriv (L ∘ γ) t = L (deriv γ t) :=
    (Lc.hasFDerivAt.comp_hasDerivAt t
      (differentiableAt_of_contDiffOn_two hI hc2 ht).hasDerivAt).deriv
  rw [hd, lorentzPlaneQuad_eq_bilin_self, hL.apply, ← lorentzPlaneQuad_eq_bilin_self]
  exact hpos t ht

/-- Invariance of `IsSpacelikeCurveOn` under nonzero dilations. -/
theorem IsSpacelikeCurveOn.const_smul {I : Set ℝ} {γ : ℝ → ℝ × ℝ} {c : ℝ}
    (hγ : IsSpacelikeCurveOn I γ) (hI : IsOpen I) (hc : c ≠ 0) :
    IsSpacelikeCurveOn I (fun t ↦ c • γ t) := by
  rcases isSpacelikeCurveOn_iff.mp hγ with ⟨hc2, hpos⟩
  refine isSpacelikeCurveOn_iff.mpr ⟨hc2.const_smul c, fun t ht ↦ ?_⟩
  have hd : deriv (fun u ↦ c • γ u) t = c • deriv γ t :=
    ((differentiableAt_of_contDiffOn_two hI hc2 ht).hasDerivAt.const_smul c).deriv
  rw [hd, lorentzPlaneQuad_smul]; exact mul_pos (sq_pos_of_ne_zero hc) (hpos t ht)

/-- Speed-free form of `IsAlphaStationaryEqAt` using $\Phi(\gamma'(t))$. -/
theorem isAlphaStationaryEqAt_iff_coneSymmetry_deriv {α : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hq : lorentzPlaneQuad (deriv γ t) ≠ 0) :
    IsAlphaStationaryEqAt α γ t ↔
      lorentzPlaneBilin (coneSymmetry (deriv γ t)) (deriv (deriv γ) t) /
          |lorentzPlaneQuad (deriv γ t)| =
        α * lorentzPlaneBilin (coneSymmetry (deriv γ t)) (γ t) / |lorentzPlaneQuad (γ t)| := by
  have hv : lorentzSpeed γ t ≠ 0 := (lorentzSpeed_pos_of_ne_zero hq).ne'
  rw [isAlphaStationaryEqAt_iff, lorentzCurvature_apply, lorentzUnitNormal_apply,
    lorentzUnitTangent_apply, map_smul, LinearMap.map_smul₂, LinearMap.map_smul₂,
    smul_eq_mul, smul_eq_mul]
  constructor <;> intro h
  · have h' := congrArg (fun x ↦ -lorentzSpeed γ t * x) h
    field_simp [hv] at h' ⊢; linear_combination h'
  · have h' := congrArg (fun x ↦ -(lorentzSpeed γ t)⁻¹ * x) h
    field_simp [hv] at h' ⊢; linear_combination h'

private theorem eq_zero_on_Icc_of_hasDerivAt_mul {b g : ℝ → ℝ} {t₀ δ M : ℝ}
    (hb₀ : b t₀ = 0) (hδ : 0 < δ) (hM : ∀ u ∈ Icc t₀ (t₀ + δ), g u ≤ M)
    (hb : ∀ u ∈ Icc t₀ (t₀ + δ), HasDerivAt b (g u * b u) u) :
    ∀ t ∈ Icc t₀ (t₀ + δ), b t = 0 := by
  let F : ℝ → ℝ := fun u ↦ (b u * b u) * Real.exp (-2 * M * (u - t₀))
  have hdF : ∀ u ∈ Icc t₀ (t₀ + δ), HasDerivAt F
      (2 * (b u * b u) * (g u - M) * Real.exp (-2 * M * (u - t₀))) u := fun u hu ↦
    (((hb u hu).mul (hb u hu)).mul
      (((hasDerivAt_id' u).sub_const t₀).const_mul (-2 * M)).exp).congr_deriv
      (by dsimp only [Pi.mul_apply]; ring)
  have hanti : AntitoneOn F (Icc t₀ (t₀ + δ)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu ↦ (hdF u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hdF u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hm := interior_subset hu; rw [(hdF u hm).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (sub_nonpos.mpr (hM u hm)))
          (Real.exp_pos _).le
  intro t ht
  have hF_eq : F t = 0 := le_antisymm
    ((hanti ⟨le_refl t₀, by linarith⟩ ht ht.1).trans_eq (by simp [F, hb₀]))
    (mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hF_eq).resolve_right (Real.exp_ne_zero _))

/-- Zero-set dichotomy on an open preconnected set $I \subseteq \mathbb{R}$ for $b' = g b$. -/
theorem eq_zero_or_ne_zero_of_hasDerivAt_mul {I : Set ℝ} {b g : ℝ → ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hg : ContinuousOn g I)
    (hb : ∀ t ∈ I, HasDerivAt b (g t * b t) t) :
    (∀ t ∈ I, b t = 0) ∨ (∀ t ∈ I, b t ≠ 0) := by
  let U : Set ℝ := {t ∈ I | b t = 0}; let V : Set ℝ := {t ∈ I | b t ≠ 0}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]; rintro t₀ ⟨ht₀, hbt₀⟩
    rcases Metric.isOpen_iff.mp hI t₀ ht₀ with ⟨r, hr, hball⟩
    have hK : Icc (t₀ - r / 2) (t₀ + r / 2) ⊆ I := fun t ht ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rcases isCompact_Icc.exists_bound_of_continuousOn (hg.mono hK) with ⟨M, hM⟩
    have hright := eq_zero_on_Icc_of_hasDerivAt_mul hbt₀ (half_pos hr)
      (fun u hu ↦ le_trans (le_abs_self _)
        (by simpa [Real.norm_eq_abs] using hM u ⟨by linarith [hu.1], hu.2⟩))
      (fun u hu ↦ hb u (hK ⟨by linarith [hu.1], hu.2⟩))
    have href := eq_zero_on_Icc_of_hasDerivAt_mul (b := fun u ↦ b (-u)) (g := fun u ↦ -g (-u))
      (t₀ := -t₀) (δ := r / 2) (M := M) (by simpa using hbt₀) (half_pos hr)
      (fun u hu ↦ le_trans (neg_le_abs _)
        (by simpa [Real.norm_eq_abs] using hM (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩))
      (fun u hu ↦ ((hb (-u) (hK ⟨by linarith [hu.2], by linarith [hu.1]⟩)).scomp u
        (hasDerivAt_id' u).neg).congr_deriv (by ring))
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - r / 2 < t₀) (by linarith : t₀ < t₀ + r / 2)]
      with t ht
    refine ⟨hK ⟨ht.1.le, ht.2.le⟩,
      (le_total t t₀).elim (fun h ↦ ?_) (fun h ↦ hright t ⟨h, ht.2.le⟩)⟩
    simpa using href (-t) ⟨by linarith, by linarith [ht.1]⟩
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr fun t₀ ⟨ht₀, hbt₀⟩ ↦
    Filter.inter_mem (hI.mem_nhds ht₀) ((hb t₀ ht₀).continuousAt.eventually_ne hbt₀)
  by_contra hnot; push Not at hnot; rcases hnot with ⟨⟨t₁, ht₁, hbt₁⟩, ⟨t₂, ht₂, hbt₂⟩⟩
  have hsub : I ⊆ U ∪ V := fun t ht ↦
    (em (b t = 0)).elim (fun h ↦ Or.inl ⟨ht, h⟩) (fun h ↦ Or.inr ⟨ht, h⟩)
  rcases hconn U V hU hV hsub ⟨t₂, ht₂, ht₂, hbt₂⟩ ⟨t₁, ht₁, ht₁, hbt₁⟩ with
    ⟨_, _, ⟨_, h0⟩, ⟨_, hne⟩⟩
  exact hne h0

/-- Along any spacelike curve in $\mathcal{C}^-$ on $I$, $\langle N(t), \gamma(t)\rangle \ne 0$. -/
theorem lorentzPlaneBilin_unitNormal_ne_zero_of_spacelike_negLorentzCone {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hsp : IsSpacelikeCurveOn I γ) (hcone : MapsTo γ I negLorentzCone)
    {t : ℝ} (ht : t ∈ I) : lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) ≠ 0 := by
  intro h0; have hd_pos := (isSpacelikeCurveOn_iff.mp hsp).2 t ht
  have hexp := eq_smul_lorentzUnitTangent_sub_lorentzUnitNormal hd_pos.ne' (γ t)
  dsimp only at hexp; rw [h0, mul_zero, zero_smul, sub_zero] at hexp
  have hq_nonneg : 0 ≤ lorentzPlaneQuad (γ t) := by
    rw [hexp, lorentzPlaneQuad_smul, lorentzPlaneQuad_lorentzUnitTangent,
      abs_of_pos hd_pos, div_self hd_pos.ne', mul_one]; exact sq_nonneg _
  exact not_lt_of_ge hq_nonneg (mem_negLorentzCone_iff.mp (hcone ht))

end RadialDichotomy

/-! ### 2. Explicit Polar Model Curves in $\mathcal{C}^-$ and Forward Verification -/

section SpacelikeNegModel

/-- Radial profile $\rho_{\alpha, c}(s)$ of $\alpha$-stationary spacelike curves in
$\mathcal{C}^-$. -/
def spacelikeNegRho (α c s : ℝ) : ℝ :=
  if α = 1 then Real.exp (c * s) else Real.cosh ((α - 1) * s) ^ (1 / (α - 1))

theorem spacelikeNegRho_def (α c : ℝ) :
    spacelikeNegRho α c = fun s ↦
      if α = 1 then Real.exp (c * s) else Real.cosh ((α - 1) * s) ^ (1 / (α - 1)) := by rfl

@[simp, grind =] theorem spacelikeNegRho_apply (α c s : ℝ) :
    spacelikeNegRho α c s =
      if α = 1 then Real.exp (c * s) else Real.cosh ((α - 1) * s) ^ (1 / (α - 1)) := by rfl

/-- Model $\alpha$-stationary spacelike curve $s \mapsto \rho_{\alpha, c}(s)(\sinh s, \cosh s)$
in $\mathcal{C}^-$. -/
def spacelikeNegModel (α c : ℝ) : ℝ → ℝ × ℝ := polarNegCurve (spacelikeNegRho α c)

theorem spacelikeNegModel_def (α c : ℝ) :
    spacelikeNegModel α c = polarNegCurve (spacelikeNegRho α c) := by rfl

@[simp, grind =] theorem spacelikeNegModel_apply (α c s : ℝ) :
    spacelikeNegModel α c s =
      (spacelikeNegRho α c s * Real.sinh s, spacelikeNegRho α c s * Real.cosh s) := by
  rw [spacelikeNegModel_def, polarNegCurve_apply]

theorem spacelikeNegRho_pos (α c s : ℝ) : 0 < spacelikeNegRho α c s := by
  rw [spacelikeNegRho_apply]; split_ifs
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos (Real.cosh_pos _) _

theorem contDiff_spacelikeNegRho (α c : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (spacelikeNegRho α c) := by
  rw [spacelikeNegRho_def]; by_cases hα : α = 1
  · simp only [hα, ↓reduceIte]; exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  · simp only [hα, ↓reduceIte]
    have hcosh : ContDiff ℝ n (fun s ↦ Real.cosh ((α - 1) * s)) :=
      Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
    have hlog : ContDiff ℝ n (fun s ↦ Real.log (Real.cosh ((α - 1) * s))) :=
      contDiffOn_univ.mp
        (Real.contDiffOn_log.comp hcosh.contDiffOn fun _ _ ↦ (Real.cosh_pos _).ne')
    rw [show (fun s ↦ Real.cosh ((α - 1) * s) ^ (1 / (α - 1))) =
        fun s ↦ Real.exp (Real.log (Real.cosh ((α - 1) * s)) * (1 / (α - 1))) from
      funext fun _ ↦ Real.rpow_def_of_pos (Real.cosh_pos _) _]
    exact Real.contDiff_exp.comp (hlog.mul contDiff_const)

private theorem hasDerivAt_spacelikeNegRho_of_ne_one {α c : ℝ} (hα : α ≠ 1) (s : ℝ) :
    HasDerivAt (spacelikeNegRho α c) (spacelikeNegRho α c s * Real.tanh ((α - 1) * s)) s := by
  have hm : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hfn : spacelikeNegRho α c = fun u ↦ Real.cosh ((α - 1) * u) ^ (1 / (α - 1)) :=
    funext fun u ↦ by simp [spacelikeNegRho_apply, hα]
  have hd_cosh : HasDerivAt (fun u ↦ Real.cosh ((α - 1) * u))
      ((α - 1) * Real.sinh ((α - 1) * s)) s :=
    (((hasDerivAt_id' s).const_mul (α - 1)).cosh).congr_deriv (by ring)
  rw [hfn]
  refine (hd_cosh.rpow_const (p := 1 / (α - 1)) (Or.inl (Real.cosh_pos _).ne')).congr_deriv ?_
  have hc_pos : 0 < Real.cosh ((α - 1) * s) := Real.cosh_pos _
  rw [Real.rpow_sub hc_pos, Real.rpow_one, Real.tanh_eq_sinh_div_cosh]; field_simp [hm, hc_pos.ne']

/-- Every model curve `spacelikeNegModel α c` maps $\mathbb{R}$ into `upperNegCone`. -/
theorem mapsTo_spacelikeNegModel_upperNegCone (α c : ℝ) :
    MapsTo (spacelikeNegModel α c) univ upperNegCone := fun s _ ↦
  polarNegCurve_mem_upperNegCone (spacelikeNegRho_pos α c s)

/-- Every model curve `spacelikeNegModel α c` maps $\mathbb{R}$ into `negLorentzCone`. -/
theorem mapsTo_spacelikeNegModel_negLorentzCone (α c : ℝ) :
    MapsTo (spacelikeNegModel α c) univ negLorentzCone := fun s _ ↦
  polarNegCurve_mem_negLorentzCone (spacelikeNegRho_pos α c s).ne'

/-- `spacelikeNegModel α c` is spacelike on $\mathbb{R}$ whenever $\alpha \ne 1$ or $c^2 < 1$. -/
theorem isSpacelikeCurveOn_spacelikeNegModel {α c : ℝ} (hparam : α ≠ 1 ∨ c ^ 2 < 1) :
    IsSpacelikeCurveOn univ (spacelikeNegModel α c) := by
  rw [spacelikeNegModel_def]
  refine (isSpacelikeCurveOn_polarNegCurve_iff isOpen_univ
    (contDiff_spacelikeNegRho α c).contDiffOn).mpr fun s _ ↦ ?_
  by_cases hα : α = 1
  · have hc : c ^ 2 < 1 := hparam.resolve_left (not_not.mpr hα)
    have hfn : spacelikeNegRho α c = fun u ↦ Real.exp (c * u) :=
      funext fun u ↦ by simp [spacelikeNegRho_apply, hα]
    have hd : deriv (spacelikeNegRho α c) s = c * Real.exp (c * s) := by
      rw [hfn]; exact (((hasDerivAt_id' s).const_mul c).exp.congr_deriv (by ring)).deriv
    rw [hd, hfn]; nlinarith [sq_pos_of_pos (Real.exp_pos (c * s))]
  · rw [(hasDerivAt_spacelikeNegRho_of_ne_one hα s).deriv]
    nlinarith [Real.tanh_sq_lt_one ((α - 1) * s), sq_pos_of_pos (spacelikeNegRho_pos α c s)]

/-- `spacelikeNegModel α c` is $\alpha$-stationary on $\mathbb{R}$ whenever $\alpha \ne 1$ or
$c^2 < 1$. -/
theorem isAlphaStationaryOn_spacelikeNegModel {α c : ℝ} (hparam : α ≠ 1 ∨ c ^ 2 < 1) :
    IsAlphaStationaryOn α univ (spacelikeNegModel α c) := by
  have hρ_c2 : ContDiffOn ℝ 2 (spacelikeNegRho α c) univ :=
    (contDiff_spacelikeNegRho α c).contDiffOn
  have hsp_cond := (isSpacelikeCurveOn_polarNegCurve_iff isOpen_univ hρ_c2).mp
    (isSpacelikeCurveOn_spacelikeNegModel hparam)
  rw [spacelikeNegModel_def]
  refine (isAlphaStationaryOn_polarNegCurve_spacelike_iff isOpen_univ hρ_c2
    (fun s _ ↦ spacelikeNegRho_pos α c s) hsp_cond).mpr fun s _ ↦ ?_
  by_cases hα : α = 1
  · subst hα
    have hfn : spacelikeNegRho 1 c = fun u ↦ Real.exp (c * u) :=
      funext fun u ↦ by simp [spacelikeNegRho_apply]
    have hd1 : ∀ u, deriv (spacelikeNegRho 1 c) u = c * Real.exp (c * u) := fun u ↦ by
      rw [hfn]; exact (((hasDerivAt_id' u).const_mul c).exp.congr_deriv (by ring)).deriv
    have hd2 : deriv (deriv (spacelikeNegRho 1 c)) s = c ^ 2 * Real.exp (c * s) := by
      rw [funext hd1]
      exact ((((hasDerivAt_id' s).const_mul c).exp.const_mul c).congr_deriv (by ring)).deriv
    rw [hd1 s, hd2, hfn]; ring
  · have hd1 := fun u ↦ (hasDerivAt_spacelikeNegRho_of_ne_one (c := c) hα u).deriv
    have hd_tanh : HasDerivAt (fun u ↦ Real.tanh ((α - 1) * u))
        ((α - 1) * (1 - Real.tanh ((α - 1) * s) ^ 2)) s := by
      have h := (Real.hasDerivAt_tanh ((α - 1) * s)).comp s ((hasDerivAt_id' s).const_mul (α - 1))
      rw [← Real.one_sub_tanh_sq] at h; exact h.congr_deriv (by ring)
    have hd2 : deriv (deriv (spacelikeNegRho α c)) s =
        spacelikeNegRho α c s *
          (Real.tanh ((α - 1) * s) ^ 2 + (α - 1) * (1 - Real.tanh ((α - 1) * s) ^ 2)) := by
      rw [funext hd1]
      exact (((hasDerivAt_spacelikeNegRho_of_ne_one hα s).mul hd_tanh).congr_deriv (by ring)).deriv
    rw [hd1 s, hd2]; ring

/-- Exact velocity formula for `spacelikeNegModel α c` when $\alpha \ne 1$. -/
theorem deriv_spacelikeNegModel_of_ne_one {α c : ℝ} (hα : α ≠ 1) (s : ℝ) :
    deriv (spacelikeNegModel α c) s =
      Real.cosh ((α - 1) * s) ^ ((2 - α) / (α - 1)) • (Real.cosh (α * s), Real.sinh (α * s)) := by
  have hm : α - 1 ≠ 0 := sub_ne_zero.mpr hα; have hc_pos := Real.cosh_pos ((α - 1) * s)
  rw [spacelikeNegModel_def,
    deriv_polarNegCurve isOpen_univ (contDiff_spacelikeNegRho α c).contDiffOn (mem_univ s),
    (hasDerivAt_spacelikeNegRho_of_ne_one hα s).deriv, spacelikeNegRho_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hα), Real.tanh_eq_sinh_div_cosh]
  have hrpow : Real.cosh ((α - 1) * s) ^ (1 / (α - 1)) =
      Real.cosh ((α - 1) * s) ^ ((2 - α) / (α - 1)) * Real.cosh ((α - 1) * s) := by
    rw [← Real.rpow_add_one hc_pos.ne']; congr 1; field_simp [hm]; ring
  rw [hrpow, show α * s = (α - 1) * s + s by ring, Real.cosh_add, Real.sinh_add]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hc_pos.ne']; ring

/-- Slope formula $\gamma_2'(s)/\gamma_1'(s) = \tanh(\alpha s)$ for `spacelikeNegModel α c` when
$\alpha \ne 1$. -/
theorem slope_spacelikeNegModel_of_ne_one {α c : ℝ} (hα : α ≠ 1) (s : ℝ) :
    (deriv (spacelikeNegModel α c) s).2 / (deriv (spacelikeNegModel α c) s).1 =
      Real.tanh (α * s) := by
  rw [deriv_spacelikeNegModel_of_ne_one hα s, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    smul_eq_mul, mul_div_mul_left _ _ (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne',
    Real.tanh_eq_sinh_div_cosh]

end SpacelikeNegModel

/-! ### 3. Complete Classification Converse in $\mathcal{C}^-$ -/

section SpacelikeNegConverse

private theorem mem_Ioo_of_sq_lt_one {x : ℝ} (hx : x ^ 2 < 1) : x ∈ Ioo (-1 : ℝ) 1 :=
  mem_Ioo.mpr (abs_lt.mp (by simpa using sq_lt_sq.mp (show x ^ 2 < (1 : ℝ) ^ 2 by linarith)))

private theorem exists_boost_smul_spacelikeNegModel_upper {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I γ) (hsp : IsSpacelikeCurveOn I γ)
    (hup : MapsTo γ I upperNegCone) :
    ∃ (θ₀ r c : ℝ) (φ : ℝ → ℝ),
      0 < r ∧ ((α ≠ 1 ∧ c = 0) ∨ (α = 1 ∧ c ^ 2 < 1)) ∧
      ContDiffOn ℝ 2 φ I ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
      ∀ t ∈ I, γ t = r • lorentzBoost θ₀ (spacelikeNegModel α c (φ t)) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp hsp).1
  have hu_pos : ∀ t ∈ I, 0 < (γ t).2 + (γ t).1 ∧ 0 < (γ t).2 - (γ t).1 := fun t ht ↦ by
    have habs := abs_lt.mp (mem_upperNegCone_iff.mp (hup ht)); exact ⟨by linarith, by linarith⟩
  let ξ₁ : ℝ → ℝ := fun t ↦ Real.log ((γ t).2 + (γ t).1)
  let ξ₂ : ℝ → ℝ := fun t ↦ Real.log ((γ t).2 - (γ t).1)
  have hξ₁ : ContDiffOn ℝ 2 ξ₁ I := Real.contDiffOn_log.comp
    ((contDiff_snd.comp_contDiffOn hc2).add (contDiff_fst.comp_contDiffOn hc2))
    fun t ht ↦ (hu_pos t ht).1.ne'
  have hξ₂ : ContDiffOn ℝ 2 ξ₂ I := Real.contDiffOn_log.comp
    ((contDiff_snd.comp_contDiffOn hc2).sub (contDiff_fst.comp_contDiffOn hc2))
    fun t ht ↦ (hu_pos t ht).2.ne'
  let σ : ℝ → ℝ := fun t ↦ (ξ₁ t + ξ₂ t) / 2; let φ₀ : ℝ → ℝ := fun t ↦ (ξ₁ t - ξ₂ t) / 2
  have hσ : ContDiffOn ℝ 2 σ I := (hξ₁.add hξ₂).div_const 2
  have hφ₀ : ContDiffOn ℝ 2 φ₀ I := (hξ₁.sub hξ₂).div_const 2
  have hγ_polar : ∀ t ∈ I,
      γ t = (Real.exp (σ t) * Real.sinh (φ₀ t), Real.exp (σ t) * Real.cosh (φ₀ t)) := fun t ht ↦ by
    have hexp_add : Real.exp (σ t + φ₀ t) = (γ t).2 + (γ t).1 := by
      rw [show σ t + φ₀ t = ξ₁ t by dsimp [σ, φ₀]; ring]; exact Real.exp_log (hu_pos t ht).1
    have hexp_sub : Real.exp (σ t - φ₀ t) = (γ t).2 - (γ t).1 := by
      rw [show σ t - φ₀ t = ξ₂ t by dsimp [σ, φ₀]; ring]; exact Real.exp_log (hu_pos t ht).2
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [Real.sinh_eq, mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add,
        ← sub_eq_add_neg, hexp_add, hexp_sub]; ring
    · rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add,
        ← sub_eq_add_neg, hexp_add, hexp_sub]; ring
  have hdγ : ∀ t ∈ I, deriv γ t =
      (Real.exp (σ t) * (deriv σ t * Real.sinh (φ₀ t) + deriv φ₀ t * Real.cosh (φ₀ t)),
       Real.exp (σ t) * (deriv σ t * Real.cosh (φ₀ t) + deriv φ₀ t * Real.sinh (φ₀ t))) := by
    intro t ht
    have hev : γ =ᶠ[𝓝 t] fun u ↦
        (Real.exp (σ u) * Real.sinh (φ₀ u), Real.exp (σ u) * Real.cosh (φ₀ u)) := by
      filter_upwards [hI.mem_nhds ht] with u hu using hγ_polar u hu
    have hdσ := (differentiableAt_of_contDiffOn_two hI hσ ht).hasDerivAt
    have hdφ := (differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt
    exact (hev.hasDerivAt_iff.mpr (((hdσ.exp.mul hdφ.sinh).congr_deriv (by ring)).prodMk
      ((hdσ.exp.mul hdφ.cosh).congr_deriv (by ring)))).deriv
  have hsp_ineq : ∀ t ∈ I, deriv σ t ^ 2 < deriv φ₀ t ^ 2 := fun t ht ↦ by
    have hpos := (isSpacelikeCurveOn_iff.mp hsp).2 t ht
    rw [hdγ t ht, lorentzPlaneQuad_apply] at hpos
    have hquad :
        (Real.exp (σ t) * (deriv σ t * Real.sinh (φ₀ t) + deriv φ₀ t * Real.cosh (φ₀ t))) ^ 2 -
          (Real.exp (σ t) * (deriv σ t * Real.cosh (φ₀ t) + deriv φ₀ t * Real.sinh (φ₀ t))) ^ 2 =
        Real.exp (σ t) ^ 2 * (deriv φ₀ t ^ 2 - deriv σ t ^ 2) := by
      linear_combination Real.exp (σ t) ^ 2 * (deriv φ₀ t ^ 2 - deriv σ t ^ 2) *
        Real.cosh_sq_sub_sinh_sq (φ₀ t)
    rw [hquad] at hpos
    linarith [(mul_pos_iff_of_pos_left (sq_pos_of_pos (Real.exp_pos _))).mp hpos]
  have hdφ_ne : ∀ t ∈ I, deriv φ₀ t ≠ 0 := fun t ht h0 ↦ by
    have hlt := hsp_ineq t ht; rw [h0] at hlt; nlinarith [sq_nonneg (deriv σ t)]
  let q : ℝ → ℝ := fun t ↦ deriv σ t / deriv φ₀ t
  have hq_c1 : ContDiffOn ℝ 1 q I :=
    (hσ.deriv_of_isOpen hI (by norm_num)).div (hφ₀.deriv_of_isOpen hI (by norm_num)) hdφ_ne
  have hq_sq : ∀ t ∈ I, q t ^ 2 < 1 := fun t ht ↦ by
    dsimp [q]; rw [div_pow, div_lt_one (sq_pos_of_ne_zero (hdφ_ne t ht))]; exact hsp_ineq t ht
  have hq_ode : ∀ t ∈ I, HasDerivAt q ((α - 1) * (1 - q t ^ 2) * deriv φ₀ t) t := fun t ht ↦ by
    have hdq_diff := (hq_c1.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht)
    refine hdq_diff.hasDerivAt.congr_deriv ?_
    let f : ℝ → ℝ := fun u ↦ Real.exp (σ u) * deriv φ₀ u
    let v : ℝ → ℝ × ℝ := fun u ↦
      (q u * Real.sinh (φ₀ u) + Real.cosh (φ₀ u), q u * Real.cosh (φ₀ u) + Real.sinh (φ₀ u))
    have hdf := (((differentiableAt_of_contDiffOn_two hI hσ ht).exp).mul
      (differentiableAt_deriv_of_contDiffOn_two hI hφ₀ ht)).hasDerivAt
    have hdφ := (differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt
    have hdv1 : HasDerivAt (fun u ↦ (v u).1)
        (deriv q t * Real.sinh (φ₀ t) + (v t).2 * deriv φ₀ t) t :=
      ((hdq_diff.hasDerivAt.mul hdφ.sinh).add hdφ.cosh).congr_deriv (by dsimp [v]; ring)
    have hdv2 : HasDerivAt (fun u ↦ (v u).2)
        (deriv q t * Real.cosh (φ₀ t) + (v t).1 * deriv φ₀ t) t :=
      ((hdq_diff.hasDerivAt.mul hdφ.cosh).add hdφ.sinh).congr_deriv (by dsimp [v]; ring)
    have hdγ_fv : ∀ u ∈ I, deriv γ u = f u • v u := fun u hu ↦ by
      rw [hdγ u hu]; dsimp [f, v, q]; have hd_ne := hdφ_ne u hu
      ext <;> dsimp <;> field_simp [hd_ne]
    have hd_ev : deriv γ =ᶠ[𝓝 t] fun u ↦ f u • v u := by
      filter_upwards [hI.mem_nhds ht] with u hu using hdγ_fv u hu
    have hddγ := (hd_ev.hasDerivAt_iff.mpr (hdf.smul (hdv1.prodMk hdv2))).deriv
    have h1mq : 0 < 1 - q t ^ 2 := sub_pos.mpr (hq_sq t ht)
    have hv_quad : lorentzPlaneQuad (v t) = 1 - q t ^ 2 := by
      rw [lorentzPlaneQuad_apply]; dsimp [v]
      linear_combination (1 - q t ^ 2) * Real.cosh_sq_sub_sinh_sq (φ₀ t)
    have hstat_t := (isAlphaStationaryEqAt_iff_coneSymmetry_deriv
      ((isAlphaStationaryOn_iff.mp hstat).1.lorentzPlaneQuad_deriv_ne_zero ht)).mp
      ((isAlphaStationaryOn_iff.mp hstat).2.2 t ht)
    rw [hdγ_fv t ht, hddγ, lorentzPlaneQuad_smul, hv_quad,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) h1mq.le), map_smul, LinearMap.map_smul₂,
      LinearMap.map_smul₂, map_add, map_smul, map_smul, lorentzPlaneBilin_coneSymmetry_self,
      smul_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hstat_t
    have hbil_dd : lorentzPlaneBilin (coneSymmetry (v t))
        (deriv q t * Real.sinh (φ₀ t) + (v t).2 * deriv φ₀ t,
         deriv q t * Real.cosh (φ₀ t) + (v t).1 * deriv φ₀ t) =
        -(deriv q t + (1 - q t ^ 2) * deriv φ₀ t) := by
      dsimp [v]; rw [coneSymmetry_apply, lorentzPlaneBilin_apply]
      linear_combination -(deriv q t + (1 - q t ^ 2) * deriv φ₀ t) *
        Real.cosh_sq_sub_sinh_sq (φ₀ t)
    have hbil_γ : lorentzPlaneBilin (coneSymmetry (v t)) (γ t) = -(Real.exp (σ t)) := by
      rw [hγ_polar t ht]; dsimp [v]; simp only [coneSymmetry_apply, lorentzPlaneBilin_apply]
      linear_combination -(Real.exp (σ t)) * Real.cosh_sq_sub_sinh_sq (φ₀ t)
    have hqγ_val : |lorentzPlaneQuad (γ t)| = Real.exp (σ t) ^ 2 := by
      rw [hγ_polar t ht, lorentzPlaneQuad_apply,
        show (Real.exp (σ t) * Real.sinh (φ₀ t)) ^ 2 -
            (Real.exp (σ t) * Real.cosh (φ₀ t)) ^ 2 = -(Real.exp (σ t) ^ 2) by
          linear_combination -(Real.exp (σ t) ^ 2) * Real.cosh_sq_sub_sinh_sq (φ₀ t),
        abs_neg, abs_of_pos (sq_pos_of_pos (Real.exp_pos _))]
    rw [hbil_dd, hbil_γ, hqγ_val] at hstat_t; dsimp [f, Pi.mul_apply] at hstat_t
    field_simp [h1mq.ne', Real.exp_ne_zero (σ t), hdφ_ne t ht] at hstat_t; linarith
  rcases hne with ⟨t₀, ht₀⟩
  by_cases hα : α = 1
  · subst hα; let c := q t₀
    have hq_const : ∀ t ∈ I, q t = c := fun t ht ↦ hI.is_const_of_deriv_eq_zero hconn
      (fun s hs ↦ (hq_ode s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by simp [(hq_ode s hs).deriv]) ht ht₀
    let K : ℝ → ℝ := fun t ↦ σ t - c * φ₀ t
    have hdK : ∀ t ∈ I, HasDerivAt K 0 t := fun t ht ↦
      ((differentiableAt_of_contDiffOn_two hI hσ ht).hasDerivAt.sub
        ((differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt.const_mul c)).congr_deriv
        (by rw [(div_eq_iff (hdφ_ne t ht)).mp (hq_const t ht), sub_self])
    let K₀ := K t₀
    have hK_const : ∀ t ∈ I, K t = K₀ := fun t ht ↦ hI.is_const_of_deriv_eq_zero hconn
      (fun s hs ↦ (hdK s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hdK s hs).deriv) ht ht₀
    refine ⟨0, Real.exp K₀, c, φ₀, Real.exp_pos K₀, Or.inr ⟨rfl, hq_sq t₀ ht₀⟩, hφ₀, hdφ_ne,
      fun t ht ↦ ?_⟩
    have hσ_eq : σ t = K₀ + c * φ₀ t := by have h := hK_const t ht; dsimp [K] at h; linarith
    rw [hγ_polar t ht, hσ_eq, Real.exp_add, lorentzBoost_zero, LinearEquiv.refl_apply,
      spacelikeNegModel_apply, spacelikeNegRho_apply]
    simp only [↓reduceIte]; ext <;> simp [mul_assoc]
  · have hm : α - 1 ≠ 0 := sub_ne_zero.mpr hα
    let B : ℝ → ℝ := fun t ↦ Real.artanh (q t) - (α - 1) * φ₀ t
    have hdB : ∀ t ∈ I, HasDerivAt B 0 t := fun t ht ↦ by
      have h1mq : 1 - q t ^ 2 ≠ 0 := (sub_pos.mpr (hq_sq t ht)).ne'
      exact (((hq_ode t ht).artanh (mem_Ioo_of_sq_lt_one (hq_sq t ht))).sub
        (((differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt).const_mul
          (α - 1))).congr_deriv (by field_simp [h1mq]; ring)
    let θ₀ := -B t₀ / (α - 1); let φ : ℝ → ℝ := fun t ↦ φ₀ t - θ₀
    have hφ_c2 : ContDiffOn ℝ 2 φ I := hφ₀.sub contDiffOn_const
    have hdφ_sub : ∀ t ∈ I, deriv φ t = deriv φ₀ t := fun t ht ↦
      (((differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt.sub_const θ₀).congr_deriv
        (by ring)).deriv
    have hB_const : ∀ t ∈ I, B t = B t₀ := fun t ht ↦ hI.is_const_of_deriv_eq_zero hconn
      (fun s hs ↦ (hdB s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hdB s hs).deriv) ht ht₀
    have hq_tanh : ∀ t ∈ I, q t = Real.tanh ((α - 1) * φ t) := fun t ht ↦ by
      have h_art : Real.artanh (q t) = (α - 1) * φ t := by
        have h := hB_const t ht; dsimp [B, φ, θ₀] at h ⊢; field_simp [hm]; linarith
      rw [← h_art, Real.tanh_artanh (mem_Ioo_of_sq_lt_one (hq_sq t ht))]
    let K : ℝ → ℝ := fun t ↦ σ t - (1 / (α - 1)) * Real.log (Real.cosh ((α - 1) * φ t))
    have hdK : ∀ t ∈ I, HasDerivAt K 0 t := fun t ht ↦ by
      have hdσ := (differentiableAt_of_contDiffOn_two hI hσ ht).hasDerivAt
      have hdφ := (differentiableAt_of_contDiffOn_two hI hφ_c2 ht).hasDerivAt
      have hdl := (Real.hasDerivAt_log_cosh ((α - 1) * φ t)).comp t (hdφ.const_mul (α - 1))
      refine (hdσ.sub (hdl.const_mul (1 / (α - 1)))).congr_deriv ?_
      rw [show deriv σ t = Real.tanh ((α - 1) * φ t) * deriv φ t by
        rw [hdφ_sub t ht, ← hq_tanh t ht]; exact (div_mul_cancel₀ _ (hdφ_ne t ht)).symm]
      field_simp [hm]; ring
    let K₀ := K t₀
    have hK_const : ∀ t ∈ I, K t = K₀ := fun t ht ↦ hI.is_const_of_deriv_eq_zero hconn
      (fun s hs ↦ (hdK s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hdK s hs).deriv) ht ht₀
    refine ⟨θ₀, Real.exp K₀, 0, φ, Real.exp_pos K₀, Or.inl ⟨hα, rfl⟩, hφ_c2,
      fun t ht ↦ by rw [hdφ_sub t ht]; exact hdφ_ne t ht, fun t ht ↦ ?_⟩
    have hσ_eq : σ t = K₀ + Real.log (Real.cosh ((α - 1) * φ t)) * (1 / (α - 1)) := by
      have h := hK_const t ht; dsimp [K] at h; linarith
    have hR_eq : Real.exp (σ t) = Real.exp K₀ * spacelikeNegRho α 0 (φ t) := by
      rw [hσ_eq, Real.exp_add, spacelikeNegRho_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hα), Real.rpow_def_of_pos (Real.cosh_pos _)]
    rw [hγ_polar t ht, hR_eq, show φ₀ t = φ t + θ₀ by dsimp [φ]; ring,
      Real.sinh_add, Real.cosh_add, lorentzBoost_apply, spacelikeNegModel_apply]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Complete classification of $\alpha$-stationary spacelike curves in $\mathcal{C}^-$: on any
nonempty open preconnected set $I \subseteq \mathbb{R}$, every $\alpha$-stationary spacelike curve
mapping $I$ into $\mathcal{C}^-$ is congruent up to $O(1, 1)$, dilation $r > 0$, and $C^2$
reparametrization $\varphi$ ($\varphi' \ne 0$) to `spacelikeNegModel α c`. -/
theorem exists_isometry_smul_spacelikeNegModel {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I γ) (hsp : IsSpacelikeCurveOn I γ)
    (hcone : MapsTo γ I negLorentzCone) :
    ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r c : ℝ) (φ : ℝ → ℝ),
      TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧
      0 < r ∧ ((α ≠ 1 ∧ c = 0) ∨ (α = 1 ∧ c ^ 2 < 1)) ∧
      ContDiffOn ℝ 2 φ I ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
      ∀ t ∈ I, γ t = r • L (spacelikeNegModel α c (φ t)) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp hsp).1
  rcases mapsTo_upperNegCone_or_lowerNegCone_of_isPreconnected hconn hc2.continuousOn hcone with
    hup | hlow
  · rcases exists_boost_smul_spacelikeNegModel_upper hI hconn hne hstat hsp hup with
      ⟨θ₀, r, c, φ, hr, hc, hφ, hdφ, heq⟩
    exact ⟨lorentzBoost θ₀, r, c, φ, isIsometry_lorentzBoost θ₀, hr, hc, hφ, hdφ, heq⟩
  · have hup' : MapsTo (reflectY.toLinearMap ∘ γ) I upperNegCone := fun t ht ↦ by
      have hl := mem_lowerNegCone_iff.mp (hlow ht)
      rw [Function.comp_apply, LinearEquiv.coe_coe, mem_upperNegCone_iff, reflectY_apply]; linarith
    rcases exists_boost_smul_spacelikeNegModel_upper hI hconn hne
      (hstat.map_isIsometry hI isIsometry_reflectY)
      (hsp.map_isIsometry hI isIsometry_reflectY) hup' with ⟨θ₀, r, c, φ, hr, hc, hφ, hdφ, heq⟩
    refine ⟨(lorentzBoost θ₀).trans reflectY, r, c, φ,
      isIsometry_reflectY.comp (isIsometry_lorentzBoost θ₀), hr, hc, hφ, hdφ, fun t ht ↦ ?_⟩
    simpa only [Function.comp_apply, LinearEquiv.coe_coe, reflectY_reflectY, map_smul,
      LinearEquiv.trans_apply] using congrArg reflectY (heq t ht)

end SpacelikeNegConverse

/-! ### 4. Asymptotic Regimes and Separation from the Lightlike Cone -/

section SpacelikeNegAsymptotics

/-- Symmetry of `spacelikeNegModel α 0` across the $y$-axis for $\alpha \ne 1$. -/
theorem spacelikeNegModel_neg_of_ne_one {α : ℝ} (hα : α ≠ 1) (s : ℝ) :
    spacelikeNegModel α 0 (-s) = reflectX (spacelikeNegModel α 0 s) := by
  ext <;> simp [spacelikeNegModel_apply, spacelikeNegRho_apply, hα, mul_neg]

private theorem cosh_rpow_mul_exp_neg {m : ℝ} (hm : 0 < m) (s : ℝ) :
    Real.cosh (m * s) ^ (1 / m) * Real.exp (-s) =
      ((1 + Real.exp (-(2 * m * s))) / 2) ^ (1 / m) := by
  rw [show Real.exp (-s) = (Real.exp (-(m * s))) ^ (1 / m) by
    rw [← Real.exp_mul]; congr 1; field_simp [hm.ne'],
    ← Real.mul_rpow (Real.cosh_pos _).le (Real.exp_pos _).le]
  congr 1; rw [Real.cosh_eq]
  have h : (Real.exp (m * s) + Real.exp (-(m * s))) / 2 * Real.exp (-(m * s)) =
      (Real.exp (m * s + -(m * s)) + Real.exp (-(m * s) + -(m * s))) / 2 := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [h, add_neg_cancel, show -(m * s) + -(m * s) = -(2 * m * s) by ring, Real.exp_zero]

private theorem half_rpow_eq_two_rpow_neg (p : ℝ) : ((1 : ℝ) / 2) ^ p = 2 ^ (-p) := by
  rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]

private theorem spacelikeNegModel_sub_eq {α : ℝ} (hα : 1 < α) (s : ℝ) :
    (spacelikeNegModel α 0 s).2 - (spacelikeNegModel α 0 s).1 =
      ((1 + Real.exp (-(2 * (α - 1) * s))) / 2) ^ (1 / (α - 1)) := by
  rw [spacelikeNegModel_apply, spacelikeNegRho_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hα.ne'), ← mul_sub, Real.cosh_sub_sinh,
    cosh_rpow_mul_exp_neg (sub_pos.mpr hα) s]

/-- For $\alpha > 1$, $\gamma_2(s) - \gamma_1(s) \to 2^{1 / (1 - \alpha)}$ as $s \to +\infty$. -/
theorem tendsto_spacelikeNegModel_sub_atTop {α : ℝ} (hα : 1 < α) :
    Tendsto (fun s ↦ (spacelikeNegModel α 0 s).2 - (spacelikeNegModel α 0 s).1)
      atTop (𝓝 (2 ^ (1 / (1 - α)))) := by
  have hm : 0 < α - 1 := sub_pos.mpr hα; rw [funext (spacelikeNegModel_sub_eq hα)]
  have hexp0 : Tendsto (fun s ↦ Real.exp (-(2 * (α - 1) * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity)))
  have hbase : Tendsto (fun s ↦ (1 + Real.exp (-(2 * (α - 1) * s))) / 2) atTop (𝓝 (1 / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp0).div_const 2
  have hrpow := hbase.rpow_const (p := 1 / (α - 1)) (Or.inl (by norm_num))
  rwa [half_rpow_eq_two_rpow_neg, show -(1 / (α - 1)) = 1 / (1 - α) by
    field_simp [hm.ne', sub_ne_zero.mpr hα.ne]; ring] at hrpow

/-- For $\alpha > 1$, $\gamma_2(s) + \gamma_1(s) \to 2^{1 / (1 - \alpha)}$ as $s \to -\infty$. -/
theorem tendsto_spacelikeNegModel_add_atBot {α : ℝ} (hα : 1 < α) :
    Tendsto (fun s ↦ (spacelikeNegModel α 0 s).2 + (spacelikeNegModel α 0 s).1)
      atBot (𝓝 (2 ^ (1 / (1 - α)))) := by
  have heq : (fun s ↦ (spacelikeNegModel α 0 s).2 + (spacelikeNegModel α 0 s).1) =
      fun s ↦ (spacelikeNegModel α 0 (-s)).2 - (spacelikeNegModel α 0 (-s)).1 := by
    ext s; rw [spacelikeNegModel_neg_of_ne_one hα.ne', reflectX_apply]; ring
  rw [heq]; exact (tendsto_spacelikeNegModel_sub_atTop hα).comp tendsto_neg_atBot_atTop

/-- Asymptotic slopes $\gamma_2'(s)/\gamma_1'(s) \to \pm 1$ when $\alpha > 0$ and $\alpha \ne 1$. -/
theorem tendsto_slope_spacelikeNegModel_of_pos {α c : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Tendsto (fun s ↦ (deriv (spacelikeNegModel α c) s).2 / (deriv (spacelikeNegModel α c) s).1)
        atTop (𝓝 1) ∧
      Tendsto (fun s ↦ (deriv (spacelikeNegModel α c) s).2 / (deriv (spacelikeNegModel α c) s).1)
        atBot (𝓝 (-1)) := by
  rw [funext (slope_spacelikeNegModel_of_ne_one (c := c) hα1)]
  exact ⟨Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hα0),
    Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hα0)⟩

/-- Uniform separation from `lightlikeCone` for $\alpha > 1$ via `upperShiftedCone`. -/
theorem mapsTo_spacelikeNegModel_upperShiftedCone {α δ : ℝ} (hα : 1 < α)
    (hδ : δ ≤ 2 ^ (1 / (1 - α))) : MapsTo (spacelikeNegModel α 0) univ (upperShiftedCone δ) := by
  intro s _; rw [mem_upperShiftedCone_iff_lt]; have hm : 0 < α - 1 := sub_pos.mpr hα
  have nonneg_bound : ∀ u : ℝ, 0 ≤ u →
      2 ^ (1 / (1 - α)) < (spacelikeNegModel α 0 u).2 - |(spacelikeNegModel α 0 u).1| := by
    intro u hu
    have hnonneg := mul_nonneg (spacelikeNegRho_pos α 0 u).le (Real.sinh_nonneg_iff.mpr hu)
    rw [show |(spacelikeNegModel α 0 u).1| = (spacelikeNegModel α 0 u).1 from
        abs_of_nonneg (by rw [spacelikeNegModel_apply]; exact hnonneg),
      spacelikeNegModel_sub_eq hα u,
      show (2 : ℝ) ^ (1 / (1 - α)) = ((1 : ℝ) / 2) ^ (1 / (α - 1)) by
        rw [half_rpow_eq_two_rpow_neg]; congr 1; field_simp [hm.ne', sub_ne_zero.mpr hα.ne]; ring]
    exact Real.rpow_lt_rpow (by norm_num)
      (by linarith [Real.exp_pos (-(2 * (α - 1) * u))]) (one_div_pos.mpr hm)
  rcases le_total 0 s with hs | hs
  · exact lt_of_le_of_lt hδ (nonneg_bound s hs)
  · have h := nonneg_bound (-s) (neg_nonneg.mpr hs)
    rw [spacelikeNegModel_neg_of_ne_one hα.ne' s, reflectX_apply, abs_neg] at h
    exact lt_of_le_of_lt hδ h

/-- Uniform separation from `lightlikeCone` for $\alpha > 1$ via `farFromLightlikeCone`. -/
theorem mapsTo_spacelikeNegModel_farFromLightlikeCone {α δ : ℝ} (hα : 1 < α)
    (hδ : δ ≤ 2 ^ (1 / (1 - α))) :
    MapsTo (spacelikeNegModel α 0) univ (farFromLightlikeCone δ) := fun _ hs ↦
  mem_farFromLightlikeCone_iff_upperShiftedCone.mpr
    (Or.inl (mapsTo_spacelikeNegModel_upperShiftedCone hα hδ hs))

/-- Hyperbolic-circle identity $Q(\gamma(s)) = -1$ for `spacelikeNegModel 1 0`. -/
theorem lorentzPlaneQuad_spacelikeNegModel_one_zero (s : ℝ) :
    lorentzPlaneQuad (spacelikeNegModel 1 0 s) = -1 := by
  rw [spacelikeNegModel_def, lorentzPlaneQuad_polarNegCurve, spacelikeNegRho_apply]; simp

/-- For $\alpha = 1$ and $c^2 < 1$, $\gamma_2(s) - \gamma_1(s) \to 0$ as $s \to +\infty$. -/
theorem tendsto_spacelikeNegModel_one_sub_atTop {c : ℝ} (hc : c ^ 2 < 1) :
    Tendsto (fun s ↦ (spacelikeNegModel 1 c s).2 - (spacelikeNegModel 1 c s).1) atTop (𝓝 0) := by
  have hc1 : c - 1 < 0 := by linarith [(mem_Ioo_of_sq_lt_one hc).2]
  rw [show (fun s ↦ (spacelikeNegModel 1 c s).2 - (spacelikeNegModel 1 c s).1) =
      fun s ↦ Real.exp ((c - 1) * s) from funext fun s ↦ by
    rw [spacelikeNegModel_apply, spacelikeNegRho_apply]; simp only [↓reduceIte]
    rw [← mul_sub, Real.cosh_sub_sinh, ← Real.exp_add]; congr 1; ring]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc1)

/-- For $\alpha = 1$ and $c^2 < 1$, $\gamma_2(s) + \gamma_1(s) \to 0$ as $s \to -\infty$. -/
theorem tendsto_spacelikeNegModel_one_add_atBot {c : ℝ} (hc : c ^ 2 < 1) :
    Tendsto (fun s ↦ (spacelikeNegModel 1 c s).2 + (spacelikeNegModel 1 c s).1) atBot (𝓝 0) := by
  have hc1 : 0 < c + 1 := by linarith [(mem_Ioo_of_sq_lt_one hc).1]
  rw [show (fun s ↦ (spacelikeNegModel 1 c s).2 + (spacelikeNegModel 1 c s).1) =
      fun s ↦ Real.exp ((c + 1) * s) from funext fun s ↦ by
    rw [spacelikeNegModel_apply, spacelikeNegRho_apply]; simp only [↓reduceIte]
    rw [← mul_add, Real.cosh_add_sinh, ← Real.exp_add]; congr 1; ring]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc1)

/-- For $\alpha = 1$ and $c^2 < 1$, the slopes $\gamma_2'(s)/\gamma_1'(s)$ tend to $\pm 1$. -/
theorem tendsto_slope_spacelikeNegModel_one {c : ℝ} (hc : c ^ 2 < 1) :
    Tendsto (fun s ↦ (deriv (spacelikeNegModel 1 c) s).2 / (deriv (spacelikeNegModel 1 c) s).1)
        atTop (𝓝 1) ∧
      Tendsto (fun s ↦ (deriv (spacelikeNegModel 1 c) s).2 / (deriv (spacelikeNegModel 1 c) s).1)
        atBot (𝓝 (-1)) := by
  have habs := mem_Ioo_of_sq_lt_one hc
  have hfn : spacelikeNegRho 1 c = fun u ↦ Real.exp (c * u) :=
    funext fun u ↦ by simp [spacelikeNegRho_apply]
  rw [show (fun s ↦ (deriv (spacelikeNegModel 1 c) s).2 / (deriv (spacelikeNegModel 1 c) s).1) =
      fun s ↦ (c + Real.tanh s) / (c * Real.tanh s + 1) from funext fun s ↦ by
    rw [spacelikeNegModel_def,
      deriv_polarNegCurve isOpen_univ (contDiff_spacelikeNegRho 1 c).contDiffOn (mem_univ s)]
    have hdρ : deriv (spacelikeNegRho 1 c) s = c * Real.exp (c * s) := by
      rw [hfn]; exact (((hasDerivAt_id' s).const_mul c).exp.congr_deriv (by ring)).deriv
    rw [hdρ, hfn, Real.tanh_eq_sinh_div_cosh]
    dsimp only; field_simp [Real.exp_ne_zero (c * s), (Real.cosh_pos s).ne']]
  refine ⟨?_, ?_⟩
  · have h := ((tendsto_const_nhds (x := c)).add Real.tendsto_tanh_atTop).div
      ((Real.tendsto_tanh_atTop.const_mul c).add (tendsto_const_nhds (x := (1 : ℝ))))
      (by linarith [habs.1] : c * 1 + 1 ≠ 0)
    rwa [mul_one, add_comm c 1, div_self (by linarith [habs.1])] at h
  · have h := ((tendsto_const_nhds (x := c)).add Real.tendsto_tanh_atBot).div
      ((Real.tendsto_tanh_atBot.const_mul c).add (tendsto_const_nhds (x := (1 : ℝ))))
      (by linarith [habs.2] : c * (-1) + 1 ≠ 0)
    rwa [show c + -1 = -(1 - c) by ring, show c * -1 + 1 = 1 - c by ring,
      neg_div, div_self (by linarith [habs.2])] at h

/-- For $\alpha < 1$, `spacelikeNegModel α 0 s` converges as $s \to +\infty$ to
$(2^{\alpha / (1 - \alpha)}, 2^{\alpha / (1 - \alpha)}) \in \mathcal{C}$. -/
theorem tendsto_spacelikeNegModel_atTop_of_lt_one {α : ℝ} (hα : α < 1) :
    (2 ^ (α / (1 - α)), 2 ^ (α / (1 - α))) ∈ lightlikeCone ∧
      Tendsto (spacelikeNegModel α 0) atTop (𝓝 (2 ^ (α / (1 - α)), 2 ^ (α / (1 - α)))) := by
  refine ⟨by simp, ?_⟩; have hk : 0 < 1 - α := sub_pos.mpr hα
  have hρ_exp : ∀ s : ℝ, spacelikeNegRho α 0 s * Real.exp s =
      ((1 + Real.exp (-(2 * (1 - α) * s))) / 2) ^ (-1 / (1 - α)) := fun s ↦ by
    rw [spacelikeNegRho_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hα.ne),
      show Real.cosh ((α - 1) * s) = Real.cosh ((1 - α) * s) by
        rw [← Real.cosh_neg]; congr 1; ring,
      show 1 / (α - 1) = -(1 / (1 - α)) by field_simp [hk.ne', sub_ne_zero.mpr hα.ne]; ring,
      Real.rpow_neg (Real.cosh_pos _).le,
      show Real.exp s = (Real.exp (-s))⁻¹ by rw [Real.exp_neg, inv_inv],
      ← mul_inv, cosh_rpow_mul_exp_neg hk s, ← Real.rpow_neg (by positivity), neg_div]
  have hexp0 : Tendsto (fun s ↦ Real.exp (-(2 * (1 - α) * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity)))
  have hρ_lim : Tendsto (fun s ↦ spacelikeNegRho α 0 s * Real.exp s)
      atTop (𝓝 (2 ^ (1 / (1 - α)))) := by
    rw [funext hρ_exp]
    have hbase : Tendsto (fun s ↦ (1 + Real.exp (-(2 * (1 - α) * s))) / 2) atTop (𝓝 (1 / 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp0).div_const 2
    have hrpow := hbase.rpow_const (p := -1 / (1 - α)) (Or.inl (by norm_num))
    rwa [half_rpow_eq_two_rpow_neg, show -(-1 / (1 - α)) = 1 / (1 - α) by ring] at hrpow
  have hexp2s : Tendsto (fun s ↦ Real.exp (-(2 * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  have hpow_eq : 2 ^ (1 / (1 - α)) * (1 / 2 : ℝ) = 2 ^ (α / (1 - α)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    congr 1; field_simp [hk.ne']; ring
  have hs_lim : Tendsto (fun s ↦ Real.exp (-s) * Real.sinh s) atTop (𝓝 (1 / 2)) := by
    rw [show (fun s ↦ Real.exp (-s) * Real.sinh s) = fun s ↦ (1 - Real.exp (-(2 * s))) / 2 from
      funext fun s ↦ by rw [Real.sinh_eq, mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, show -s + -s = -(2 * s) by ring]]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2s).div_const 2
  have hc_lim : Tendsto (fun s ↦ Real.exp (-s) * Real.cosh s) atTop (𝓝 (1 / 2)) := by
    rw [show (fun s ↦ Real.exp (-s) * Real.cosh s) = fun s ↦ (1 + Real.exp (-(2 * s))) / 2 from
      funext fun s ↦ by rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, show -s + -s = -(2 * s) by ring]]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp2s).div_const 2
  have h1 : Tendsto (fun s ↦ (spacelikeNegModel α 0 s).1) atTop (𝓝 (2 ^ (α / (1 - α)))) := by
    rw [← hpow_eq]; refine (hρ_lim.mul hs_lim).congr fun s ↦ ?_
    rw [spacelikeNegModel_apply, mul_assoc, ← mul_assoc (Real.exp s), ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  have h2 : Tendsto (fun s ↦ (spacelikeNegModel α 0 s).2) atTop (𝓝 (2 ^ (α / (1 - α)))) := by
    rw [← hpow_eq]; refine (hρ_lim.mul hc_lim).congr fun s ↦ ?_
    rw [spacelikeNegModel_apply, mul_assoc, ← mul_assoc (Real.exp s), ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  exact h1.prodMk_nhds h2

/-- For $\alpha < 1$, `spacelikeNegModel α 0 s` converges as $s \to -\infty$ to
$(-2^{\alpha / (1 - \alpha)}, 2^{\alpha / (1 - \alpha)}) \in \mathcal{C}$. -/
theorem tendsto_spacelikeNegModel_atBot_of_lt_one {α : ℝ} (hα : α < 1) :
    (-2 ^ (α / (1 - α)), 2 ^ (α / (1 - α))) ∈ lightlikeCone ∧
      Tendsto (spacelikeNegModel α 0) atBot (𝓝 (-2 ^ (α / (1 - α)), 2 ^ (α / (1 - α)))) := by
  refine ⟨by simp, ?_⟩
  have hcont : Continuous reflectX := reflectX.toLinearMap.toContinuousLinearMap.continuous
  have hlim := hcont.continuousAt.tendsto.comp
    ((tendsto_spacelikeNegModel_atTop_of_lt_one hα).2.comp tendsto_neg_atBot_atTop)
  rw [reflectX_apply] at hlim
  exact hlim.congr fun s ↦ by
    have h := spacelikeNegModel_neg_of_ne_one hα.ne (-s); rw [neg_neg] at h; exact h.symm

/-- For $\alpha < 0$, the limiting slopes $\gamma_2'(s)/\gamma_1'(s)$ are $\mp 1$. -/
theorem tendsto_slope_spacelikeNegModel_of_neg {α c : ℝ} (hα : α < 0) :
    Tendsto (fun s ↦ (deriv (spacelikeNegModel α c) s).2 / (deriv (spacelikeNegModel α c) s).1)
        atTop (𝓝 (-1)) ∧
      Tendsto (fun s ↦ (deriv (spacelikeNegModel α c) s).2 / (deriv (spacelikeNegModel α c) s).1)
        atBot (𝓝 1) := by
  rw [funext (slope_spacelikeNegModel_of_ne_one (c := c) (by linarith))]
  exact ⟨Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atTop_of_neg hα),
    Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atBot_of_neg hα)⟩

end SpacelikeNegAsymptotics

end Papers.arxiv_2508_17314
end
