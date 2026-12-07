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

public import Papers.arxiv_2508_17314.SpacelikeClassification
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Classification of $\alpha$-Stationary Spacelike Curves in $\mathcal{C}^+$
Radial normal-support dichotomy, hyperbolic polar models `spacelikePosRho` and `spacelikePosModel`
on `spacelikePosDomain`, classification up to $O(1, 1)$, positive dilations, and $C^2$
reparametrizations, radial counterexample, and asymptotics of $\alpha$-stationary spacelike curves
in $\mathcal{C}^+$ for `arXiv:2508.17314v1` under standard Lean axioms (Section 4, lines 432--488).
## Main declarations

- `Papers.arxiv_2508_17314.lorentzPlaneBilin_unitNormal_eq_zero_or_ne_zero`,
  `Papers.arxiv_2508_17314.exists_radial_of_lorentzPlaneBilin_unitNormal_eq_zero`
- `Papers.arxiv_2508_17314.spacelikePosDomain`, `Papers.arxiv_2508_17314.spacelikePosRho`,
  `Papers.arxiv_2508_17314.spacelikePosModel`,
  `Papers.arxiv_2508_17314.isSpacelikeCurveOn_spacelikePosModel`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_spacelikePosModel`,
  `Papers.arxiv_2508_17314.exists_radial_or_isometry_smul_spacelikePosModel`,
  `Papers.arxiv_2508_17314.counterexample_radial_spacelike_pos`
- `Papers.arxiv_2508_17314.tendsto_spacelikePosModel_atTop_of_gt_neg_one`,
  `Papers.arxiv_2508_17314.tendsto_spacelikePosModel_neg_one_atBot`,
  `Papers.arxiv_2508_17314.tendsto_spacelikePosModel_nhdsLT_zero_of_lt_neg_one`,
  `Papers.arxiv_2508_17314.tendsto_spacelikePosModel_add_atBot_of_lt_neg_one`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`),
  Section 4 (`\label{pr42}`, `\eqref{so122}`, lines 432--488).

## Formalization Notes
- Radial rays in $\mathcal{C}^+$ ($t \mapsto (t, 0)$ on $(0, \infty)$) satisfy $\kappa = 0$ and
  $\langle N, \gamma\rangle = 0$, hence are $\alpha$-stationary for all $\alpha$, whereas polar
  graphs are nowhere radial (`counterexample_radial_spacelike_pos`).
- In Theorem 4.3 (`arXiv:2508.17314v1`, lines 465, 470, 473--475): line 465 prints
  $2^{\alpha/(\alpha+1)}$ for $2^{-\alpha/(\alpha+1)}$; for $-1 < \alpha < 0$, $\gamma_2 \to \infty$
  as $s \to 0^+$ (line 470); for $\alpha < -1$, the origin limit is as $s \to 0^-$ (line 473) and
  $\gamma_1 + \gamma_2 \to 2^{1/(\alpha+1)}$ as $s \to -\infty$ (lines 474--475).
-/
public section
noncomputable section
namespace Papers.arxiv_2508_17314
open Filter Set
open scoped ContDiff Topology
private theorem eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {f : ℝ → E} {t t₀ : ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hdf : ∀ s ∈ I, HasDerivAt f 0 s) (ht : t ∈ I) (ht₀ : t₀ ∈ I) : f t = f t₀ :=
  hI.is_const_of_deriv_eq_zero hconn (fun s hs ↦ (hdf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hdf s hs).deriv) ht ht₀
/-! ### 1. Radial Normal-Support Dichotomy for General $\alpha$-Stationary Curves -/
section RadialNormalDichotomy
/-- Along any $\alpha$-stationary curve on an open preconnected $I \subseteq \mathbb{R}$, either
$\langle N, \gamma\rangle \equiv 0$ on $I$ or $\langle N, \gamma\rangle$ is nowhere zero on $I$. -/
theorem lorentzPlaneBilin_unitNormal_eq_zero_or_ne_zero {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hstat : IsAlphaStationaryOn α I γ) :
    (∀ t ∈ I, lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) = 0) ∨
      (∀ t ∈ I, lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) ≠ 0) := by
  rcases isAlphaStationaryOn_iff.mp hstat with ⟨hnd, hcone, heq⟩; have hc2 := hnd.contDiffOn
  let g : ℝ → ℝ := fun t ↦ -α * ((deriv γ t).1 * (γ t).1 - (deriv γ t).2 * (γ t).2) *
    lorentzPlaneQuad (deriv γ t) / (|lorentzPlaneQuad (deriv γ t)| * |lorentzPlaneQuad (γ t)|)
  have hd_c := (hc2.deriv_of_isOpen hI (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn
  have hγ_c := hc2.continuousOn
  have hbil_c := ((continuous_fst.comp_continuousOn hd_c).mul (continuous_fst.comp_continuousOn
    hγ_c)).sub ((continuous_snd.comp_continuousOn hd_c).mul (continuous_snd.comp_continuousOn hγ_c))
  have hqd_c := continuous_lorentzPlaneQuad.comp_continuousOn hd_c
  have hqγ_c := continuous_lorentzPlaneQuad.comp_continuousOn hγ_c
  have hg_cont : ContinuousOn g I := (((continuousOn_const.mul hbil_c).mul hqd_c).div
    ((continuous_abs.comp_continuousOn hqd_c).mul (continuous_abs.comp_continuousOn hqγ_c))
    fun t ht ↦ mul_ne_zero (abs_ne_zero.mpr (hnd.lorentzPlaneQuad_deriv_ne_zero ht))
      (abs_ne_zero.mpr (mt mem_lightlikeCone_iff.mpr (hcone t ht))))
  refine eq_zero_or_ne_zero_of_hasDerivAt_mul hI hconn hg_cont fun t ht ↦
    (hasDerivAt_lorentzPlaneBilin (hasDerivAt_lorentzUnitNormal hI hnd ht)
      (differentiableAt_of_contDiffOn_two hI hc2 ht).hasDerivAt).congr_deriv ?_
  rw [lorentzPlaneBilin_lorentzUnitNormal_deriv, add_zero, LinearMap.map_smul₂, smul_eq_mul,
    isAlphaStationaryEqAt_iff.mp (heq t ht), lorentzPlaneQuad_lorentzUnitTangent,
    lorentzUnitTangent_apply, LinearMap.map_smul₂, smul_eq_mul,
    lorentzPlaneBilin_apply (deriv γ t) (γ t)]
  have hv_ne := (lorentzSpeed_pos_of_ne_zero (hnd.lorentzPlaneQuad_deriv_ne_zero ht)).ne'
  have hqd_ne := abs_ne_zero.mpr (hnd.lorentzPlaneQuad_deriv_ne_zero ht)
  have hqγ_ne := abs_ne_zero.mpr (mt mem_lightlikeCone_iff.mpr (hcone t ht))
  dsimp [g]; field_simp [hv_ne, hqd_ne, hqγ_ne]
/-- If $\langle N(t), \gamma(t)\rangle = 0$ identically along an $\alpha$-stationary curve on a
nonempty open preconnected set $I$, then $\gamma$ lies in a radial line through $(0, 0)$. -/
theorem exists_radial_of_lorentzPlaneBilin_unitNormal_eq_zero {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I γ)
    (hzero : ∀ t ∈ I, lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) = 0) :
    ∃ u₀ : ℝ × ℝ, |lorentzPlaneQuad u₀| = 1 ∧ (∀ t ∈ I, lorentzUnitTangent γ t = u₀) ∧
      ∀ t ∈ I, ∃ c : ℝ, c ≠ 0 ∧ γ t = c • u₀ := by
  rcases isAlphaStationaryOn_iff.mp hstat with ⟨hnd, hcone, heq⟩
  have hdT : ∀ t ∈ I, HasDerivAt (lorentzUnitTangent γ) 0 t := fun t ht ↦ by
    have hκ : lorentzCurvature γ t = 0 := by
      rw [isAlphaStationaryEqAt_iff.mp (heq t ht), hzero t ht, mul_zero, zero_div]
    exact (hasDerivAt_lorentzUnitTangent hI hnd ht).congr_deriv (by rw [hκ, mul_zero, zero_smul])
  rcases hne with ⟨t₀, ht₀⟩; let u₀ := lorentzUnitTangent γ t₀
  have hconst : ∀ t ∈ I, lorentzUnitTangent γ t = u₀ :=
    fun t ht ↦ eq_of_hasDerivAt_zero hI hconn hdT ht ht₀
  refine ⟨u₀, abs_lorentzPlaneQuad_lorentzUnitTangent (hnd.lorentzPlaneQuad_deriv_ne_zero ht₀),
    hconst, fun t ht ↦ ?_⟩
  have hexp := eq_smul_lorentzUnitTangent_sub_lorentzUnitNormal
    (hnd.lorentzPlaneQuad_deriv_ne_zero ht) (γ t)
  dsimp only at hexp; rw [hzero t ht, mul_zero, zero_smul, sub_zero, hconst t ht] at hexp
  set c := lorentzPlaneQuad u₀ * lorentzPlaneBilin u₀ (γ t)
  exact ⟨c, fun hc0 ↦ hcone t ht (by rw [hexp, hc0, zero_smul]; exact zero_mem_lightlikeCone), hexp⟩
end RadialNormalDichotomy
/-! ### 2. Explicit Polar Model Curves in $\mathcal{C}^+$ and Forward Verification -/
section SpacelikePosModel
/-- Parameter domain of `spacelikePosModel α c`. -/
def spacelikePosDomain (α : ℝ) : Set ℝ := if α = -1 then univ else {s | 0 < (α + 1) * s}
theorem spacelikePosDomain_def (α : ℝ) :
    spacelikePosDomain α = if α = -1 then univ else {s | 0 < (α + 1) * s} := by rfl
@[simp, grind =] theorem mem_spacelikePosDomain_iff {α s : ℝ} :
    s ∈ spacelikePosDomain α ↔ α = -1 ∨ 0 < (α + 1) * s := by
  rw [spacelikePosDomain_def]; split_ifs with h <;> simp [h]
theorem isOpen_spacelikePosDomain (α : ℝ) : IsOpen (spacelikePosDomain α) := by
  rw [spacelikePosDomain_def]; split_ifs
  · exact isOpen_univ
  · exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
theorem spacelikePosDomain_of_gt_neg_one {α : ℝ} (hα : -1 < α) : spacelikePosDomain α = Ioi 0 := by
  ext s; simp [spacelikePosDomain_def, hα.ne', mul_pos_iff_of_pos_left (by linarith : 0 < α + 1)]
theorem spacelikePosDomain_of_lt_neg_one {α : ℝ} (hα : α < -1) : spacelikePosDomain α = Iio 0 := by
  have hn : α + 1 < 0 := by linarith
  ext s; simp only [spacelikePosDomain_def, hα.ne, ↓reduceIte, mem_Iio]
  exact ⟨fun (h : 0 < (α + 1) * s) ↦ by nlinarith, fun hs ↦ mul_pos_of_neg_of_neg hn hs⟩
/-- Radial profile $\rho_{\alpha, c}(s)$ of $\alpha$-stationary spacelike curves in
$\mathcal{C}^+$. -/
def spacelikePosRho (α c s : ℝ) : ℝ :=
  if α = -1 then Real.exp (c * s) else Real.sinh ((α + 1) * s) ^ (-1 / (α + 1))
theorem spacelikePosRho_def (α c : ℝ) : spacelikePosRho α c = fun s ↦
    if α = -1 then Real.exp (c * s) else Real.sinh ((α + 1) * s) ^ (-1 / (α + 1)) := by rfl
@[simp, grind =] theorem spacelikePosRho_apply (α c s : ℝ) : spacelikePosRho α c s =
    if α = -1 then Real.exp (c * s) else Real.sinh ((α + 1) * s) ^ (-1 / (α + 1)) := by rfl
/-- Model $\alpha$-stationary spacelike curve $s \mapsto \rho_{\alpha, c}(s)(\cosh s, \sinh s)$
in $\mathcal{C}^+$. -/
def spacelikePosModel (α c : ℝ) : ℝ → ℝ × ℝ := polarPosCurve (spacelikePosRho α c)
theorem spacelikePosModel_def (α c : ℝ) :
    spacelikePosModel α c = polarPosCurve (spacelikePosRho α c) := by rfl
@[simp, grind =] theorem spacelikePosModel_apply (α c s : ℝ) : spacelikePosModel α c s =
    (spacelikePosRho α c s * Real.cosh s, spacelikePosRho α c s * Real.sinh s) := by
  rw [spacelikePosModel_def, polarPosCurve_apply]
theorem spacelikePosRho_pos {α c s : ℝ} (hs : s ∈ spacelikePosDomain α) :
    0 < spacelikePosRho α c s := by
  rw [spacelikePosRho_apply]; split_ifs with hα
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos
      (Real.sinh_pos_iff.mpr ((mem_spacelikePosDomain_iff.mp hs).resolve_left hα)) _
theorem contDiffOn_spacelikePosRho (α c : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (spacelikePosRho α c) (spacelikePosDomain α) := by
  rw [spacelikePosRho_def]; by_cases hα : α = -1
  · simp only [hα, ↓reduceIte]
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  · simp only [hα, ↓reduceIte]; have hsinh : ContDiff ℝ n (fun s ↦ Real.sinh ((α + 1) * s)) :=
      Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)
    have hpos : ∀ s ∈ spacelikePosDomain α, Real.sinh ((α + 1) * s) ≠ 0 := fun s hs ↦
      (Real.sinh_pos_iff.mpr ((mem_spacelikePosDomain_iff.mp hs).resolve_left hα)).ne'
    exact (Real.contDiff_exp.comp_contDiffOn ((Real.contDiffOn_log.comp hsinh.contDiffOn hpos).mul
      contDiffOn_const)).congr fun s hs ↦ Real.rpow_def_of_pos
      (Real.sinh_pos_iff.mpr ((mem_spacelikePosDomain_iff.mp hs).resolve_left hα)) _
private theorem deriv_spacelikePosRho_neg_one (c s : ℝ) :
    deriv (spacelikePosRho (-1) c) s = c * Real.exp (c * s) := by
  rw [show spacelikePosRho (-1) c = fun u ↦ Real.exp (c * u) from
    funext fun u ↦ by simp [spacelikePosRho_apply]]
  exact (((hasDerivAt_id' s).const_mul c).exp.congr_deriv (by ring)).deriv
private theorem hasDerivAt_spacelikePosRho_of_ne_neg_one {α c s : ℝ} (hα : α ≠ -1)
    (hs : s ∈ spacelikePosDomain α) : HasDerivAt (spacelikePosRho α c)
      (-(spacelikePosRho α c s * (Real.cosh ((α + 1) * s) / Real.sinh ((α + 1) * s)))) s := by
  have hm : α + 1 ≠ 0 := fun h ↦ hα (by linarith)
  have hpos := Real.sinh_pos_iff.mpr ((mem_spacelikePosDomain_iff.mp hs).resolve_left hα)
  have hd_s : HasDerivAt (fun u ↦ Real.sinh ((α + 1) * u)) ((α + 1) * Real.cosh ((α + 1) * s)) s :=
    (((hasDerivAt_id' s).const_mul (α + 1)).sinh).congr_deriv (by ring)
  rw [show spacelikePosRho α c = fun u ↦ Real.sinh ((α + 1) * u) ^ (-1 / (α + 1)) from
    funext fun u ↦ by simp [spacelikePosRho_apply, hα]]
  refine (hd_s.rpow_const (p := -1 / (α + 1)) (Or.inl hpos.ne')).congr_deriv ?_
  rw [Real.rpow_sub hpos, Real.rpow_one]; field_simp [hm, hpos.ne']
/-- `spacelikePosModel α c` maps `spacelikePosDomain α` into `rightPosCone`. -/
theorem mapsTo_spacelikePosModel_rightPosCone (α c : ℝ) :
    MapsTo (spacelikePosModel α c) (spacelikePosDomain α) rightPosCone := fun _ hs ↦
  polarPosCurve_mem_rightPosCone (spacelikePosRho_pos hs)
/-- `spacelikePosModel α c` maps `spacelikePosDomain α` into `posLorentzCone`. -/
theorem mapsTo_spacelikePosModel_posLorentzCone (α c : ℝ) :
    MapsTo (spacelikePosModel α c) (spacelikePosDomain α) posLorentzCone := fun _ hs ↦
  polarPosCurve_mem_posLorentzCone (spacelikePosRho_pos hs).ne'
/-- `spacelikePosModel α c` is spacelike on `spacelikePosDomain α` ($\alpha \ne -1$, $c^2 > 1$). -/
theorem isSpacelikeCurveOn_spacelikePosModel {α c : ℝ} (hparam : α ≠ -1 ∨ 1 < c ^ 2) :
    IsSpacelikeCurveOn (spacelikePosDomain α) (spacelikePosModel α c) := by
  rw [spacelikePosModel_def]; refine (isSpacelikeCurveOn_polarPosCurve_iff
    (isOpen_spacelikePosDomain α) (contDiffOn_spacelikePosRho α c)).mpr fun s hs ↦ ?_
  by_cases hα : α = -1
  · subst hα; rw [deriv_spacelikePosRho_neg_one, spacelikePosRho_apply]; simp only [↓reduceIte]
    nlinarith [hparam.resolve_left (not_not.mpr rfl), sq_pos_of_pos (Real.exp_pos (c * s))]
  · have hpos := Real.sinh_pos_iff.mpr ((mem_spacelikePosDomain_iff.mp hs).resolve_left hα)
    rw [(hasDerivAt_spacelikePosRho_of_ne_neg_one hα hs).deriv]
    have hcoth : 1 < (Real.cosh ((α + 1) * s) / Real.sinh ((α + 1) * s)) ^ 2 := by
      rw [div_pow, one_lt_div (sq_pos_of_pos hpos)]
      linarith [Real.cosh_sq_sub_sinh_sq ((α + 1) * s)]
    nlinarith [sq_pos_of_pos (spacelikePosRho_pos (c := c) hs)]
/-- `spacelikePosModel α c` is $\alpha$-stationary on `spacelikePosDomain α` ($\alpha \ne -1$ or
$c^2 > 1$). -/
theorem isAlphaStationaryOn_spacelikePosModel {α c : ℝ} (hparam : α ≠ -1 ∨ 1 < c ^ 2) :
    IsAlphaStationaryOn α (spacelikePosDomain α) (spacelikePosModel α c) := by
  have hI := isOpen_spacelikePosDomain α
  have hρ_c2 : ContDiffOn ℝ 2 (spacelikePosRho α c) (spacelikePosDomain α) :=
    contDiffOn_spacelikePosRho α c
  have hsp := (isSpacelikeCurveOn_polarPosCurve_iff hI hρ_c2).mp
    (isSpacelikeCurveOn_spacelikePosModel hparam)
  rw [spacelikePosModel_def]; refine (isAlphaStationaryOn_polarPosCurve_spacelike_iff hI hρ_c2
    (fun _ hs ↦ spacelikePosRho_pos hs) hsp).mpr fun s hs ↦ ?_
  by_cases hα : α = -1
  · subst hα
    have hd2 : deriv (deriv (spacelikePosRho (-1) c)) s = c ^ 2 * Real.exp (c * s) := by
      rw [funext (deriv_spacelikePosRho_neg_one c)]
      exact ((((hasDerivAt_id' s).const_mul c).exp.const_mul c).congr_deriv (by ring)).deriv
    rw [deriv_spacelikePosRho_neg_one, hd2, spacelikePosRho_apply]; simp only [↓reduceIte]; ring
  · have hpos := Real.sinh_pos_iff.mpr ((mem_spacelikePosDomain_iff.mp hs).resolve_left hα)
    have hd1_ev : deriv (spacelikePosRho α c) =ᶠ[𝓝 s] fun u ↦
        -(spacelikePosRho α c u * (Real.cosh ((α + 1) * u) / Real.sinh ((α + 1) * u))) := by
      filter_upwards [hI.mem_nhds hs] with u hu using
        (hasDerivAt_spacelikePosRho_of_ne_neg_one hα hu).deriv
    have hdc : HasDerivAt (fun u ↦ Real.cosh ((α + 1) * u)) ((α + 1) * Real.sinh ((α + 1) * s)) s :=
      (((hasDerivAt_id' s).const_mul (α + 1)).cosh).congr_deriv (by ring)
    have hds : HasDerivAt (fun u ↦ Real.sinh ((α + 1) * u)) ((α + 1) * Real.cosh ((α + 1) * s)) s :=
      (((hasDerivAt_id' s).const_mul (α + 1)).sinh).congr_deriv (by ring)
    have hd_coth : HasDerivAt (fun u ↦ Real.cosh ((α + 1) * u) / Real.sinh ((α + 1) * u))
        ((-(α + 1)) / Real.sinh ((α + 1) * s) ^ 2) s := (hdc.div hds hpos.ne').congr_deriv
      (by congr 1; linear_combination -(α + 1) * Real.cosh_sq_sub_sinh_sq ((α + 1) * s))
    have hd2 := (hd1_ev.hasDerivAt_iff.mpr
      (((hasDerivAt_spacelikePosRho_of_ne_neg_one (c := c) hα hs).mul hd_coth).neg)).deriv
    rw [(hasDerivAt_spacelikePosRho_of_ne_neg_one hα hs).deriv, hd2]; field_simp [hpos.ne']
    linear_combination -spacelikePosRho α c s ^ 2 * (α + 1) * Real.cosh_sq_sub_sinh_sq ((α + 1) * s)
/-- Velocity formula for `spacelikePosModel α c` on `spacelikePosDomain α` ($\alpha \ne -1$). -/
theorem deriv_spacelikePosModel_of_ne_neg_one {α c s : ℝ} (hα : α ≠ -1)
    (hs : s ∈ spacelikePosDomain α) : deriv (spacelikePosModel α c) s =
      Real.sinh ((α + 1) * s) ^ (-(α + 2) / (α + 1)) • (-Real.cosh (α * s), Real.sinh (α * s)) := by
  have hm : α + 1 ≠ 0 := fun h ↦ hα (by linarith)
  have hs_pos := Real.sinh_pos_iff.mpr ((mem_spacelikePosDomain_iff.mp hs).resolve_left hα)
  rw [spacelikePosModel_def,
    deriv_polarPosCurve (isOpen_spacelikePosDomain α) (contDiffOn_spacelikePosRho α c) hs,
    (hasDerivAt_spacelikePosRho_of_ne_neg_one hα hs).deriv, spacelikePosRho_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hα), show Real.sinh ((α + 1) * s) ^ (-1 / (α + 1)) =
      Real.sinh ((α + 1) * s) ^ (-(α + 2) / (α + 1)) * Real.sinh ((α + 1) * s) by
      rw [← Real.rpow_add_one hs_pos.ne']; congr 1; field_simp [hm]; ring,
    show α * s = (α + 1) * s - s by ring, Real.cosh_sub, Real.sinh_sub]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hs_pos.ne'] <;> ring
/-- Slope $\gamma_2'/\gamma_1' = -\tanh(\alpha s)$ on `spacelikePosDomain α` ($\alpha \ne -1$). -/
theorem slope_spacelikePosModel_of_ne_neg_one {α c s : ℝ} (hα : α ≠ -1)
    (hs : s ∈ spacelikePosDomain α) :
    (deriv (spacelikePosModel α c) s).2 / (deriv (spacelikePosModel α c) s).1 =
      -Real.tanh (α * s) := by
  have hs_pos := Real.sinh_pos_iff.mpr ((mem_spacelikePosDomain_iff.mp hs).resolve_left hα)
  rw [deriv_spacelikePosModel_of_ne_neg_one hα hs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    smul_eq_mul, mul_neg, div_neg, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hs_pos _).ne',
    Real.tanh_eq_sinh_div_cosh]
end SpacelikePosModel
/-! ### 3. Complete Classification Dichotomy and Radial Counterexample in $\mathcal{C}^+$ -/
section SpacelikePosConverse
private theorem mem_Ioo_of_sq_lt_one' {x : ℝ} (hx : x ^ 2 < 1) : x ∈ Ioo (-1 : ℝ) 1 :=
  mem_Ioo.mpr (abs_lt.mp (by simpa using sq_lt_sq.mp (show x ^ 2 < (1 : ℝ) ^ 2 by linarith)))
private theorem pos_or_neg_of_ne_zero {I : Set ℝ} {f : ℝ → ℝ} (_ : IsOpen I)
    (hconn : IsPreconnected I) (hf : ContinuousOn f I) (hne : ∀ t ∈ I, f t ≠ 0) :
    (∀ t ∈ I, 0 < f t) ∨ (∀ t ∈ I, f t < 0) := by
  by_contra! h; rcases h with ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩
  rcases (isPreconnected_iff_ordConnected.mp (hconn.image f hf)).out ⟨t₁, ht₁, rfl⟩
    ⟨t₂, ht₂, rfl⟩ ⟨h₁, h₂⟩ with ⟨t, ht, h0⟩
  exact hne t ht h0
private abbrev CongruentSpacelikePos (α : ℝ) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r c : ℝ) (φ : ℝ → ℝ),
    TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧ 0 < r ∧
    ((α ≠ -1 ∧ c = 0) ∨ (α = -1 ∧ 1 < c ^ 2)) ∧ ContDiffOn ℝ 2 φ I ∧
    MapsTo φ I (spacelikePosDomain α) ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
    ∀ t ∈ I, γ t = r • L (spacelikePosModel α c (φ t))
private theorem exists_isometry_smul_spacelikePosModel_right {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I γ) (hsp : IsSpacelikeCurveOn I γ)
    (hright : MapsTo γ I rightPosCone)
    (hnonrad : ∀ t ∈ I, lorentzPlaneBilin (coneSymmetry (deriv γ t)) (γ t) ≠ 0) :
    CongruentSpacelikePos α I γ := by
  have hc2 := (isSpacelikeCurveOn_iff.mp hsp).1
  have hr_pos : ∀ t ∈ I, 0 < (γ t).1 + (γ t).2 ∧ 0 < (γ t).1 - (γ t).2 := fun t ht ↦ by
    have habs := abs_lt.mp (mem_rightPosCone_iff.mp (hright ht)); exact ⟨by linarith, by linarith⟩
  let ξ₁ : ℝ → ℝ := fun t ↦ Real.log ((γ t).1 + (γ t).2)
  let ξ₂ : ℝ → ℝ := fun t ↦ Real.log ((γ t).1 - (γ t).2)
  have hξ₁ : ContDiffOn ℝ 2 ξ₁ I := Real.contDiffOn_log.comp ((contDiff_fst.comp_contDiffOn hc2).add
    (contDiff_snd.comp_contDiffOn hc2)) fun t ht ↦ (hr_pos t ht).1.ne'
  have hξ₂ : ContDiffOn ℝ 2 ξ₂ I := Real.contDiffOn_log.comp ((contDiff_fst.comp_contDiffOn hc2).sub
    (contDiff_snd.comp_contDiffOn hc2)) fun t ht ↦ (hr_pos t ht).2.ne'
  let σ : ℝ → ℝ := fun t ↦ (ξ₁ t + ξ₂ t) / 2; let φ₀ : ℝ → ℝ := fun t ↦ (ξ₁ t - ξ₂ t) / 2
  have hσ : ContDiffOn ℝ 2 σ I := (hξ₁.add hξ₂).div_const 2
  have hφ₀ : ContDiffOn ℝ 2 φ₀ I := (hξ₁.sub hξ₂).div_const 2; have hγ_polar : ∀ t ∈ I,
      γ t = (Real.exp (σ t) * Real.cosh (φ₀ t), Real.exp (σ t) * Real.sinh (φ₀ t)) := fun t ht ↦ by
    have ha : Real.exp (σ t + φ₀ t) = (γ t).1 + (γ t).2 := by
      rw [show σ t + φ₀ t = ξ₁ t by dsimp [σ, φ₀]; ring]; exact Real.exp_log (hr_pos t ht).1
    have hs : Real.exp (σ t - φ₀ t) = (γ t).1 - (γ t).2 := by
      rw [show σ t - φ₀ t = ξ₂ t by dsimp [σ, φ₀]; ring]; exact Real.exp_log (hr_pos t ht).2
    ext <;> simp only [Real.cosh_eq, Real.sinh_eq, mul_div_assoc', mul_add, mul_sub,
      ← Real.exp_add, ← sub_eq_add_neg, ha, hs] <;> ring
  have hdγ : ∀ t ∈ I, deriv γ t =
      (Real.exp (σ t) * (deriv σ t * Real.cosh (φ₀ t) + deriv φ₀ t * Real.sinh (φ₀ t)),
       Real.exp (σ t) * (deriv σ t * Real.sinh (φ₀ t) + deriv φ₀ t * Real.cosh (φ₀ t))) := by
    intro t ht; have hev : γ =ᶠ[𝓝 t] fun u ↦
        (Real.exp (σ u) * Real.cosh (φ₀ u), Real.exp (σ u) * Real.sinh (φ₀ u)) := by
      filter_upwards [hI.mem_nhds ht] with u hu using hγ_polar u hu
    have hdσ := (differentiableAt_of_contDiffOn_two hI hσ ht).hasDerivAt
    have hdφ := (differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt
    exact (hev.hasDerivAt_iff.mpr (((hdσ.exp.mul hdφ.cosh).congr_deriv (by ring)).prodMk
      ((hdσ.exp.mul hdφ.sinh).congr_deriv (by ring)))).deriv
  have hdφ_ne : ∀ t ∈ I, deriv φ₀ t ≠ 0 := fun t ht h0 ↦ hnonrad t ht
    (by rw [hdγ t ht, hγ_polar t ht, h0, coneSymmetry_apply, lorentzPlaneBilin_apply]; ring)
  have hsp_ineq : ∀ t ∈ I, deriv φ₀ t ^ 2 < deriv σ t ^ 2 := fun t ht ↦ by
    have hpos := (isSpacelikeCurveOn_iff.mp hsp).2 t ht; rw [hdγ t ht, lorentzPlaneQuad_apply,
      show (Real.exp (σ t) * (deriv σ t * Real.cosh (φ₀ t) + deriv φ₀ t * Real.sinh (φ₀ t))) ^ 2 -
        (Real.exp (σ t) * (deriv σ t * Real.sinh (φ₀ t) + deriv φ₀ t * Real.cosh (φ₀ t))) ^ 2 =
        Real.exp (σ t) ^ 2 * (deriv σ t ^ 2 - deriv φ₀ t ^ 2) by
        linear_combination Real.exp (σ t) ^ 2 * (deriv σ t ^ 2 - deriv φ₀ t ^ 2) *
          Real.cosh_sq_sub_sinh_sq (φ₀ t)] at hpos
    linarith [(mul_pos_iff_of_pos_left (sq_pos_of_pos (Real.exp_pos _))).mp hpos]
  let q : ℝ → ℝ := fun t ↦ deriv σ t / deriv φ₀ t; have hq_c1 : ContDiffOn ℝ 1 q I :=
    (hσ.deriv_of_isOpen hI (by norm_num)).div (hφ₀.deriv_of_isOpen hI (by norm_num)) hdφ_ne
  have hq_sq : ∀ t ∈ I, 1 < q t ^ 2 := fun t ht ↦ by
    dsimp [q]; rw [div_pow, one_lt_div (sq_pos_of_ne_zero (hdφ_ne t ht))]; exact hsp_ineq t ht
  have hq_ode : ∀ t ∈ I, HasDerivAt q ((α + 1) * (q t ^ 2 - 1) * deriv φ₀ t) t := fun t ht ↦ by
    have hdq_diff := (hq_c1.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht)
    refine hdq_diff.hasDerivAt.congr_deriv ?_; let f : ℝ → ℝ := fun u ↦ Real.exp (σ u) * deriv φ₀ u
    let v : ℝ → ℝ × ℝ := fun u ↦
      (q u * Real.cosh (φ₀ u) + Real.sinh (φ₀ u), q u * Real.sinh (φ₀ u) + Real.cosh (φ₀ u))
    have hdf := (((differentiableAt_of_contDiffOn_two hI hσ ht).exp).mul
      (differentiableAt_deriv_of_contDiffOn_two hI hφ₀ ht)).hasDerivAt
    have hdφ := (differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt
    have hdv1 : HasDerivAt (fun u ↦ (v u).1)
        (deriv q t * Real.cosh (φ₀ t) + (v t).2 * deriv φ₀ t) t :=
      ((hdq_diff.hasDerivAt.mul hdφ.cosh).add hdφ.sinh).congr_deriv (by dsimp [v]; ring)
    have hdv2 : HasDerivAt (fun u ↦ (v u).2)
        (deriv q t * Real.sinh (φ₀ t) + (v t).1 * deriv φ₀ t) t :=
      ((hdq_diff.hasDerivAt.mul hdφ.sinh).add hdφ.cosh).congr_deriv (by dsimp [v]; ring)
    have hdγ_fv : ∀ u ∈ I, deriv γ u = f u • v u := fun u hu ↦ by
      rw [hdγ u hu]; dsimp [f, v, q]; have hd_ne := hdφ_ne u hu
      ext <;> dsimp <;> field_simp [hd_ne]
    have hd_ev : deriv γ =ᶠ[𝓝 t] fun u ↦ f u • v u := by
      filter_upwards [hI.mem_nhds ht] with u hu using hdγ_fv u hu
    have hddγ := (hd_ev.hasDerivAt_iff.mpr (hdf.smul (hdv1.prodMk hdv2))).deriv
    have hqm1 : 0 < q t ^ 2 - 1 := sub_pos.mpr (hq_sq t ht)
    have hv_quad : lorentzPlaneQuad (v t) = q t ^ 2 - 1 := by
      rw [lorentzPlaneQuad_apply]; dsimp [v]
      linear_combination (q t ^ 2 - 1) * Real.cosh_sq_sub_sinh_sq (φ₀ t)
    have hstat_t := (isAlphaStationaryEqAt_iff_coneSymmetry_deriv
      ((isAlphaStationaryOn_iff.mp hstat).1.lorentzPlaneQuad_deriv_ne_zero ht)).mp
      ((isAlphaStationaryOn_iff.mp hstat).2.2 t ht)
    rw [hdγ_fv t ht, hddγ, lorentzPlaneQuad_smul, hv_quad,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) hqm1.le), map_smul, LinearMap.map_smul₂,
      LinearMap.map_smul₂, map_add, map_smul, map_smul, lorentzPlaneBilin_coneSymmetry_self,
      smul_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show lorentzPlaneBilin (coneSymmetry (v t))
          (deriv q t * Real.cosh (φ₀ t) + (v t).2 * deriv φ₀ t,
           deriv q t * Real.sinh (φ₀ t) + (v t).1 * deriv φ₀ t) =
          deriv q t - (q t ^ 2 - 1) * deriv φ₀ t by
        dsimp [v]; rw [coneSymmetry_apply, lorentzPlaneBilin_apply]
        linear_combination (deriv q t - (q t ^ 2 - 1) * deriv φ₀ t) *
          Real.cosh_sq_sub_sinh_sq (φ₀ t),
      show lorentzPlaneBilin (coneSymmetry (v t)) (γ t) = Real.exp (σ t) by
        rw [hγ_polar t ht]; dsimp [v]; simp only [coneSymmetry_apply, lorentzPlaneBilin_apply]
        linear_combination Real.exp (σ t) * Real.cosh_sq_sub_sinh_sq (φ₀ t),
      show |lorentzPlaneQuad (γ t)| = Real.exp (σ t) ^ 2 by
        rw [hγ_polar t ht, lorentzPlaneQuad_apply, show (Real.exp (σ t) * Real.cosh (φ₀ t)) ^ 2 -
            (Real.exp (σ t) * Real.sinh (φ₀ t)) ^ 2 = Real.exp (σ t) ^ 2 by
            linear_combination Real.exp (σ t) ^ 2 * Real.cosh_sq_sub_sinh_sq (φ₀ t),
          abs_of_pos (sq_pos_of_pos (Real.exp_pos _))]] at hstat_t
    dsimp [f, Pi.mul_apply] at hstat_t
    field_simp [hqm1.ne', Real.exp_ne_zero (σ t), hdφ_ne t ht] at hstat_t; linarith
  rcases hne with ⟨t₀, ht₀⟩
  by_cases hα : α = -1
  · subst hα; let c := q t₀
    have hq_const : ∀ t ∈ I, q t = c := fun t ht ↦ eq_of_hasDerivAt_zero hI hconn
      (fun s hs ↦ (hq_ode s hs).congr_deriv (by ring)) ht ht₀
    let K : ℝ → ℝ := fun t ↦ σ t - c * φ₀ t; have hdK : ∀ t ∈ I, HasDerivAt K 0 t := fun t ht ↦
      ((differentiableAt_of_contDiffOn_two hI hσ ht).hasDerivAt.sub
        ((differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt.const_mul c)).congr_deriv
        (by rw [(div_eq_iff (hdφ_ne t ht)).mp (hq_const t ht), sub_self])
    let K₀ := K t₀
    refine ⟨lorentzBoost 0, Real.exp K₀, c, φ₀, isIsometry_lorentzBoost 0, Real.exp_pos K₀,
      Or.inr ⟨rfl, hq_sq t₀ ht₀⟩, hφ₀, fun _ _ ↦ by simp, hdφ_ne, fun t ht ↦ ?_⟩
    have h := eq_of_hasDerivAt_zero hI hconn hdK ht ht₀
    rw [hγ_polar t ht, show σ t = K₀ + c * φ₀ t by dsimp [K, K₀] at h ⊢; linarith, Real.exp_add,
      lorentzBoost_zero, LinearEquiv.refl_apply, spacelikePosModel_apply, spacelikePosRho_apply]
    simp only [↓reduceIte]; ext <;> simp [mul_assoc]
  · have hm : α + 1 ≠ 0 := fun h ↦ hα (by linarith)
    have hq_ne : ∀ t ∈ I, q t ≠ 0 := fun t ht h0 ↦ by
      have h := hq_sq t ht; rw [h0] at h; norm_num at h
    let p : ℝ → ℝ := fun t ↦ (q t)⁻¹; have hp_sq : ∀ t ∈ I, p t ^ 2 < 1 := fun t ht ↦
      inv_pow (q t) 2 ▸ inv_lt_one_of_one_lt₀ (hq_sq t ht)
    have hp_ode : ∀ t ∈ I, HasDerivAt p (-(α + 1) * (1 - p t ^ 2) * deriv φ₀ t) t := fun t ht ↦
      ((hq_ode t ht).inv (hq_ne t ht)).congr_deriv (by dsimp [p]; field_simp [hq_ne t ht])
    let B : ℝ → ℝ := fun t ↦ Real.artanh (p t) + (α + 1) * φ₀ t
    have hdB : ∀ t ∈ I, HasDerivAt B 0 t := fun t ht ↦ by
      have h1mp : 1 - p t ^ 2 ≠ 0 := (sub_pos.mpr (hp_sq t ht)).ne'
      exact (((hp_ode t ht).artanh (mem_Ioo_of_sq_lt_one' (hp_sq t ht))).add
        (((differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt).const_mul
          (α + 1))).congr_deriv (by field_simp [h1mp]; ring)
    obtain ⟨θ₀, hθ⟩ : ∃ θ₀ : ℝ, (α + 1) * θ₀ = B t₀ := ⟨B t₀ / (α + 1), mul_div_cancel₀ _ hm⟩
    let φ₁ : ℝ → ℝ := fun t ↦ φ₀ t - θ₀
    have hφ₁_c2 : ContDiffOn ℝ 2 φ₁ I := hφ₀.sub contDiffOn_const
    have hdφ₁ : ∀ t ∈ I, deriv φ₁ t = deriv φ₀ t := fun t ht ↦
      (((differentiableAt_of_contDiffOn_two hI hφ₀ ht).hasDerivAt.sub_const θ₀).congr_deriv
        (by ring)).deriv
    have hp_tanh : ∀ t ∈ I, p t = -Real.tanh ((α + 1) * φ₁ t) := fun t ht ↦ by
      have h := eq_of_hasDerivAt_zero hI hconn hdB ht ht₀
      have h_art : Real.artanh (p t) = -((α + 1) * φ₁ t) := by
        dsimp only [B, φ₁] at h ⊢; linear_combination h - hθ
      rw [← Real.tanh_neg, ← h_art, Real.tanh_artanh (mem_Ioo_of_sq_lt_one' (hp_sq t ht))]
    have hmφ₁_ne : ∀ t ∈ I, (α + 1) * φ₁ t ≠ 0 := fun t ht h0 ↦ by
      have hp0 := hp_tanh t ht; dsimp [p] at hp0; rw [h0, Real.tanh_zero, neg_zero] at hp0
      exact inv_ne_zero (hq_ne t ht) hp0
    have hsign : ∃ (ε : ℝ) (L₀ : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)),
        TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L₀.toLinearMap ∧ (ε = 1 ∨ ε = -1) ∧
        (∀ t ∈ I, 0 < (α + 1) * (ε * φ₁ t)) ∧
        ∀ s : ℝ, (Real.cosh s, Real.sinh s) = L₀ (Real.cosh (ε * s), Real.sinh (ε * s)) := by
      rcases pos_or_neg_of_ne_zero (f := fun t ↦ (α + 1) * φ₁ t) hI hconn
        (continuousOn_const.mul hφ₁_c2.continuousOn) hmφ₁_ne with hpos_dom | hneg_dom
      · exact ⟨1, lorentzBoost 0, isIsometry_lorentzBoost 0, Or.inl rfl,
          fun t ht ↦ by simpa using hpos_dom t ht, fun s ↦ by simp⟩
      · exact ⟨-1, reflectY, isIsometry_reflectY, Or.inr rfl,
          fun t ht ↦ by linarith [hneg_dom t ht], fun s ↦ by simp⟩
    rcases hsign with ⟨ε, L₀, hL₀, hε, hpos_ε, hL₀_cs⟩; let φ : ℝ → ℝ := fun t ↦ ε * φ₁ t
    have hφ_c2 : ContDiffOn ℝ 2 φ I := contDiffOn_const.mul hφ₁_c2
    have hdφ : ∀ t ∈ I, deriv φ t = ε * deriv φ₀ t := fun t ht ↦ by
      rw [← hdφ₁ t ht]
      exact (((differentiableAt_of_contDiffOn_two hI hφ₁_c2 ht).hasDerivAt).const_mul ε).deriv
    have hrel : ∀ t ∈ I, deriv σ t =
        -(Real.cosh ((α + 1) * φ t) / Real.sinh ((α + 1) * φ t)) * deriv φ t := fun t ht ↦ by
      rw [show deriv σ t = q t * deriv φ₀ t from (div_mul_cancel₀ _ (hdφ_ne t ht)).symm,
        show q t = (p t)⁻¹ from (inv_inv (q t)).symm, hp_tanh t ht, hdφ t ht]
      rcases hε with rfl | rfl
      · dsimp [φ]; rw [one_mul, Real.tanh_eq_sinh_div_cosh, inv_neg, inv_div]; ring
      · dsimp [φ]; rw [show (α + 1) * φ₁ t = -((α + 1) * (-1 * φ₁ t)) by ring, Real.tanh_neg,
          neg_neg, Real.tanh_eq_sinh_div_cosh, inv_div]; ring
    let K : ℝ → ℝ := fun t ↦ σ t + (1 / (α + 1)) * Real.log (Real.sinh ((α + 1) * φ t))
    have hdK : ∀ t ∈ I, HasDerivAt K 0 t := fun t ht ↦ by
      have hs_pos := Real.sinh_pos_iff.mpr (hpos_ε t ht)
      have hdσ := (differentiableAt_of_contDiffOn_two hI hσ ht).hasDerivAt
      have hdφ_at := (differentiableAt_of_contDiffOn_two hI hφ_c2 ht).hasDerivAt
      have hds := (((hdφ_at.const_mul (α + 1)).sinh).log hs_pos.ne').const_mul (1 / (α + 1))
      exact (hdσ.add hds).congr_deriv (by rw [hrel t ht]; field_simp [hm, hs_pos.ne']; ring)
    let r := Real.exp (K t₀); have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    refine ⟨L₀.trans (lorentzBoost θ₀), r, 0, φ, (isIsometry_lorentzBoost θ₀).comp hL₀,
      Real.exp_pos _, Or.inl ⟨hα, rfl⟩, hφ_c2,
      fun t ht ↦ mem_spacelikePosDomain_iff.mpr (Or.inr (hpos_ε t ht)),
      fun t ht ↦ by rw [hdφ t ht]; exact mul_ne_zero hε_ne (hdφ_ne t ht), fun t ht ↦ ?_⟩
    have hK := eq_of_hasDerivAt_zero hI hconn hdK ht ht₀
    have hR_eq : Real.exp (σ t) = r * spacelikePosRho α 0 (φ t) := by
      rw [show σ t = K t₀ + Real.log (Real.sinh ((α + 1) * φ t)) * (-1 / (α + 1)) by
          dsimp [K] at hK; linear_combination hK,
        Real.exp_add, spacelikePosRho_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hα),
        Real.rpow_def_of_pos (Real.sinh_pos_iff.mpr (hpos_ε t ht))]
    have hc_eq := congrArg Prod.fst (hL₀_cs (φ₁ t))
    have hs_eq := congrArg Prod.snd (hL₀_cs (φ₁ t)); dsimp only at hc_eq hs_eq
    rw [hγ_polar t ht, hR_eq, show φ₀ t = φ₁ t + θ₀ by dsimp [φ₁]; ring,
      Real.cosh_add, Real.sinh_add, hc_eq, hs_eq, LinearEquiv.trans_apply, lorentzBoost_apply,
      spacelikePosModel_apply]
    have hmap := L₀.map_smul (spacelikePosRho α 0 (φ t)) (Real.cosh (φ t), Real.sinh (φ t))
    have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
    dsimp [φ] at h1 h2 ⊢; rw [h1, h2]; ext <;> dsimp <;> ring
/-- Non-radial classification of $\alpha$-stationary spacelike curves in $\mathcal{C}^+$. -/
theorem exists_isometry_smul_spacelikePosModel_of_nonradial {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I γ) (hsp : IsSpacelikeCurveOn I γ)
    (hcone : MapsTo γ I posLorentzCone)
    (hnonrad : ∀ t ∈ I, lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) ≠ 0) :
    ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r c : ℝ) (φ : ℝ → ℝ),
      TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧ 0 < r ∧
      ((α ≠ -1 ∧ c = 0) ∨ (α = -1 ∧ 1 < c ^ 2)) ∧ ContDiffOn ℝ 2 φ I ∧
      MapsTo φ I (spacelikePosDomain α) ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
      ∀ t ∈ I, γ t = r • L (spacelikePosModel α c (φ t)) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp hsp).1
  have hnr' : ∀ t ∈ I, lorentzPlaneBilin (coneSymmetry (deriv γ t)) (γ t) ≠ 0 := fun t ht h0 ↦
    hnonrad t ht (by rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, map_smul,
      LinearMap.map_smul₂, h0, smul_zero])
  rcases mapsTo_rightPosCone_or_leftPosCone_of_isPreconnected hconn hc2.continuousOn hcone with
    hright | hleft
  · exact exists_isometry_smul_spacelikePosModel_right hI hconn hne hstat hsp hright hnr'
  · have hright' : MapsTo (reflectX.toLinearMap ∘ γ) I rightPosCone := fun t ht ↦ by
      have hl := mem_leftPosCone_iff.mp (hleft ht)
      rw [Function.comp_apply, LinearEquiv.coe_coe, mem_rightPosCone_iff, reflectX_apply]; linarith
    have hnr_ref : ∀ t ∈ I, lorentzPlaneBilin (coneSymmetry (deriv (reflectX.toLinearMap ∘ γ) t))
        ((reflectX.toLinearMap ∘ γ) t) ≠ 0 := fun t ht ↦ by
      have hd : deriv (reflectX.toLinearMap ∘ γ) t = reflectX (deriv γ t) :=
        (reflectX.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (differentiableAt_of_contDiffOn_two hI hc2 ht).hasDerivAt).deriv
      rw [hd, Function.comp_apply, LinearEquiv.coe_coe,
        show lorentzPlaneBilin (coneSymmetry (reflectX (deriv γ t))) (reflectX (γ t)) =
          -lorentzPlaneBilin (coneSymmetry (deriv γ t)) (γ t) by
          simp only [reflectX_apply, coneSymmetry_apply, lorentzPlaneBilin_apply]; ring]
      exact neg_ne_zero.mpr (hnr' t ht)
    rcases exists_isometry_smul_spacelikePosModel_right hI hconn hne
      (hstat.map_isIsometry hI isIsometry_reflectX)
      (hsp.map_isIsometry hI isIsometry_reflectX) hright' hnr_ref with
      ⟨L, r, c, φ, hL, hr, hc, hφ, hmaps, hdφ, heq⟩
    refine ⟨L.trans reflectX, r, c, φ, isIsometry_reflectX.comp hL, hr, hc, hφ, hmaps, hdφ,
      fun t ht ↦ ?_⟩
    simpa only [Function.comp_apply, LinearEquiv.coe_coe, reflectX_reflectX, map_smul,
      LinearEquiv.trans_apply] using congrArg reflectX (heq t ht)
/-- Complete classification dichotomy for $\alpha$-stationary spacelike curves in $\mathcal{C}^+$:
every such curve on a nonempty open preconnected $I \subseteq \mathbb{R}$ either lies in a
spacelike radial line through $(0, 0)$ or is congruent to `spacelikePosModel α c`. -/
theorem exists_radial_or_isometry_smul_spacelikePosModel {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hstat : IsAlphaStationaryOn α I γ) (hsp : IsSpacelikeCurveOn I γ)
    (hcone : MapsTo γ I posLorentzCone) :
    (∃ u₀ : ℝ × ℝ, lorentzPlaneQuad u₀ = 1 ∧ u₀ ∈ posLorentzCone ∧
        ∀ t ∈ I, ∃ c : ℝ, c ≠ 0 ∧ γ t = c • u₀) ∨
      ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r c : ℝ) (φ : ℝ → ℝ),
        TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧ 0 < r ∧
        ((α ≠ -1 ∧ c = 0) ∨ (α = -1 ∧ 1 < c ^ 2)) ∧ ContDiffOn ℝ 2 φ I ∧
        MapsTo φ I (spacelikePosDomain α) ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
        ∀ t ∈ I, γ t = r • L (spacelikePosModel α c (φ t)) := by
  rcases lorentzPlaneBilin_unitNormal_eq_zero_or_ne_zero hI hconn hstat with hzero | hnonrad
  · left; rcases exists_radial_of_lorentzPlaneBilin_unitNormal_eq_zero hI hconn hne hstat hzero with
      ⟨u₀, _, hT, hrad⟩
    rcases hne with ⟨t₀, ht₀⟩; have hq_pos := (isSpacelikeCurveOn_iff.mp hsp).2 t₀ ht₀
    have hu₀_q : lorentzPlaneQuad u₀ = 1 := by
      rw [← hT t₀ ht₀, lorentzPlaneQuad_lorentzUnitTangent, abs_of_pos hq_pos, div_self hq_pos.ne']
    exact ⟨u₀, hu₀_q, mem_posLorentzCone_iff.mpr (by linarith), hrad⟩
  · exact Or.inr
      (exists_isometry_smul_spacelikePosModel_of_nonradial hI hconn hne hstat hsp hcone hnonrad)
/-- Genuine-carrier counterexample: the spacelike radial ray $t \mapsto (t, 0)$ on $(0, \infty)$ is
$\alpha$-stationary in $\mathcal{C}^+$ for all $\alpha$, yet never congruent to
`spacelikePosModel α c`. -/
theorem counterexample_radial_spacelike_pos (α : ℝ) :
    let γ : ℝ → ℝ × ℝ := fun t ↦ (t, 0)
    IsAlphaStationaryOn α (Ioi 0) γ ∧ IsSpacelikeCurveOn (Ioi 0) γ ∧
      MapsTo γ (Ioi 0) posLorentzCone ∧ ¬ ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r c : ℝ) (φ : ℝ → ℝ),
        TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧ 0 < r ∧
        ContDiffOn ℝ 2 φ (Ioi 0) ∧ MapsTo φ (Ioi 0) (spacelikePosDomain α) ∧
        (∀ t ∈ Ioi (0 : ℝ), deriv φ t ≠ 0) ∧
        ∀ t ∈ Ioi (0 : ℝ), γ t = r • L (spacelikePosModel α c (φ t)) := by
  intro γ; have hd : ∀ t : ℝ, deriv γ t = (1, 0) := fun t ↦
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ))).deriv
  have hdd : ∀ t : ℝ, deriv (deriv γ) t = (0, 0) := fun t ↦ by
    rw [funext hd]; exact (hasDerivAt_const t ((1 : ℝ), (0 : ℝ))).deriv
  have hsp : IsSpacelikeCurveOn (Ioi 0) γ := isSpacelikeCurveOn_iff.mpr
    ⟨(contDiff_id.prodMk contDiff_const).contDiffOn, fun t _ ↦ by
      rw [hd t, lorentzPlaneQuad_apply]; norm_num⟩
  have hcone : MapsTo γ (Ioi 0) posLorentzCone := fun t ht ↦ by
    rw [mem_posLorentzCone_iff, lorentzPlaneQuad_apply]; dsimp [γ]; nlinarith [mem_Ioi.mp ht]
  have hstat : IsAlphaStationaryOn α (Ioi 0) γ := isAlphaStationaryOn_iff.mpr
    ⟨isNonDegenerateCurveOn_iff.mpr (Or.inl hsp),
     fun _ ht ↦ notMem_lightlikeCone_of_mem_posLorentzCone (hcone ht), fun t _ ↦ by
      have hq1 : lorentzPlaneQuad (deriv γ t) ≠ 0 := by rw [hd t, lorentzPlaneQuad_apply]; norm_num
      rw [isAlphaStationaryEqAt_iff_coneSymmetry_deriv hq1, hd t, hdd t]
      simp [γ, coneSymmetry_apply, lorentzPlaneBilin_apply]⟩
  refine ⟨hstat, hsp, hcone, ?_⟩; rintro ⟨L, r, c, φ, _, hr, hφ, hmaps, hdφ, heq⟩
  have hγ12 : r • L (spacelikePosModel α c (φ 2)) =
      r • L ((2 : ℝ) • spacelikePosModel α c (φ 1)) := by
    rw [L.map_smul, smul_comm r (2 : ℝ), ← heq 2 two_pos, ← heq 1 one_pos]; ext <;> simp [γ]
  have hM2 := L.injective (smul_right_injective _ hr.ne' hγ12)
  have hdet : spacelikePosRho α c (φ 2) * spacelikePosRho α c (φ 1) *
      Real.sinh (φ 2 - φ 1) = 0 := by
    have h1 := congrArg Prod.fst hM2; have h2 := congrArg Prod.snd hM2
    simp only [spacelikePosModel_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    rw [Real.sinh_sub]; linear_combination spacelikePosRho α c (φ 1) * Real.cosh (φ 1) * h2 -
      spacelikePosRho α c (φ 1) * Real.sinh (φ 1) * h1
  have hρ_ne := mul_ne_zero (spacelikePosRho_pos (c := c) (hmaps (x := 2) two_pos)).ne'
    (spacelikePosRho_pos (c := c) (hmaps (x := 1) one_pos)).ne'
  have hsh0 := (mul_eq_zero.mp hdet).resolve_left hρ_ne; have hφ_eq : φ 1 = φ 2 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [Real.sinh_pos_iff.mpr (sub_pos.mpr hlt)]
    · linarith [Real.sinh_pos_iff.mpr (sub_pos.mpr hgt),
        show Real.sinh (φ 1 - φ 2) = -Real.sinh (φ 2 - φ 1) by rw [← Real.sinh_neg]; congr 1; ring]
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1])
  rcases exists_deriv_eq_zero one_lt_two (hφ.continuousOn.mono hsub) hφ_eq with ⟨x₀, hx₀, hx₀0⟩
  exact hdφ x₀ (mem_Ioi.mpr (by linarith [hx₀.1])) hx₀0
end SpacelikePosConverse
/-! ### 4. Asymptotic Regimes in $\mathcal{C}^+$ -/
section SpacelikePosAsymptotics
private theorem sinh_rpow_mul_exp {m s : ℝ} (hm : m ≠ 0) (hms : 0 < m * s) :
    Real.sinh (m * s) ^ (-1 / m) * Real.exp s =
      ((1 - Real.exp (-(2 * (m * s)))) / 2) ^ (-1 / m) := by
  have h1m : 0 < 1 - Real.exp (-(2 * (m * s))) := by
    linarith [Real.exp_lt_one_iff.mpr (show -(2 * (m * s)) < 0 by linarith)]
  rw [show Real.sinh (m * s) = Real.exp (m * s) * ((1 - Real.exp (-(2 * (m * s)))) / 2) by
      rw [Real.sinh_eq, mul_div_assoc', mul_sub, mul_one, ← Real.exp_add,
        show m * s + -(2 * (m * s)) = -(m * s) by ring],
    Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
    show m * s * (-1 / m) = -s by field_simp [hm], mul_comm (Real.exp (-s)), mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
private theorem tendsto_spacelikePosRho_mul_exp {α : ℝ} {l : Filter ℝ} (hα : α ≠ -1)
    (hl : Tendsto (fun s ↦ (α + 1) * s) l atTop) :
    Tendsto (fun s ↦ spacelikePosRho α 0 s * Real.exp s) l (𝓝 ((2 : ℝ) ^ (1 / (α + 1)))) := by
  have hm : α + 1 ≠ 0 := fun h ↦ hα (by linarith)
  have hexp0 : Tendsto (fun s ↦ Real.exp (-(2 * ((α + 1) * s)))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hl.const_mul_atTop two_pos))
  have hbase : Tendsto (fun s ↦ (1 - Real.exp (-(2 * ((α + 1) * s)))) / 2) l (𝓝 (1 / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).div_const 2
  have hrpow := hbase.rpow_const (p := -1 / (α + 1)) (Or.inl (by norm_num))
  rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
    show -(-1 / (α + 1)) = 1 / (α + 1) by ring] at hrpow
  refine hrpow.congr' ?_; filter_upwards [hl.eventually (eventually_gt_atTop 0)] with s hs
  rw [spacelikePosRho_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hα), sinh_rpow_mul_exp hm hs]
/-- For $\alpha > -1$, `spacelikePosModel α 0 s` converges as $s \to +\infty$ to
$(2^{-\alpha / (\alpha + 1)}, 2^{-\alpha / (\alpha + 1)}) \in \mathcal{C}$. -/
theorem tendsto_spacelikePosModel_atTop_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    (2 ^ (-α / (α + 1)), 2 ^ (-α / (α + 1))) ∈ lightlikeCone ∧
      Tendsto (spacelikePosModel α 0) atTop (𝓝 (2 ^ (-α / (α + 1)), 2 ^ (-α / (α + 1)))) := by
  refine ⟨by simp, ?_⟩; have hm : 0 < α + 1 := by linarith
  have hsum := tendsto_spacelikePosRho_mul_exp hα.ne' (tendsto_id.const_mul_atTop hm)
  have hexp2s : Tendsto (fun s ↦ Real.exp (-(2 * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  have hdiff : Tendsto (fun s ↦ spacelikePosRho α 0 s * Real.exp (-s)) atTop (𝓝 0) := by
    have hmul := hsum.mul hexp2s; rw [mul_zero] at hmul
    exact hmul.congr fun s ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hpow_eq : ((2 : ℝ) ^ (1 / (α + 1))) / 2 = (2 : ℝ) ^ (-α / (α + 1)) := by
    rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    congr 1; field_simp [hm.ne']; ring
  have h12 := (((hsum.add hdiff).div_const 2).prodMk_nhds ((hsum.sub hdiff).div_const 2))
  rw [add_zero, sub_zero, hpow_eq] at h12; refine h12.congr fun s ↦ by
    ext <;> simp only [spacelikePosModel_apply, Real.cosh_eq, Real.sinh_eq] <;> ring
/-- For $\alpha > 0$, the slope $\gamma_2'(s)/\gamma_1'(s)$ tends to $-1$ as $s \to +\infty$. -/
theorem tendsto_slope_spacelikePosModel_atTop_of_pos {α c : ℝ} (hα : 0 < α) :
    Tendsto (fun s ↦ (deriv (spacelikePosModel α c) s).2 / (deriv (spacelikePosModel α c) s).1)
      atTop (𝓝 (-1)) := by
  refine ((Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hα)).neg).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (slope_spacelikePosModel_of_ne_neg_one (by linarith)
    (by rw [spacelikePosDomain_of_gt_neg_one (by linarith)]; exact hs)).symm
/-- For $-1 < \alpha < 0$, the slope $\gamma_2'(s)/\gamma_1'(s)$ tends to $1$ as $s \to +\infty$. -/
theorem tendsto_slope_spacelikePosModel_atTop_of_neg_of_gt_neg_one {α c : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) :
    Tendsto (fun s ↦ (deriv (spacelikePosModel α c) s).2 / (deriv (spacelikePosModel α c) s).1)
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun s ↦ -Real.tanh (α * s)) atTop (𝓝 1) := by
    simpa using (Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atTop_of_neg hα0)).neg
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop 0] with s hs
  exact (slope_spacelikePosModel_of_ne_neg_one hα1.ne'
    (by rw [spacelikePosDomain_of_gt_neg_one hα1]; exact hs)).symm
/-- For $\alpha > -1$, the first coordinate $\gamma_1(s)$ tends to $+\infty$ as $s \to 0^+$. -/
theorem tendsto_fst_spacelikePosModel_nhdsGT_zero {α : ℝ} (hα : -1 < α) :
    Tendsto (fun s ↦ (spacelikePosModel α 0 s).1) (𝓝[>] 0) atTop := by
  have hm : 0 < α + 1 := by linarith
  have hsh_cont : Continuous (fun s : ℝ ↦ Real.sinh ((α + 1) * s)) := by fun_prop
  have hsinh_gt : Tendsto (fun s ↦ Real.sinh ((α + 1) * s)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hsh_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ Real.sinh_pos_iff.mpr (by positivity)⟩
  have hρ_top : Tendsto (fun s ↦ Real.sinh ((α + 1) * s) ^ (-1 / (α + 1))) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos neg_one_lt_zero hm)).comp hsinh_gt
  have hc_one : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cosh.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine (hρ_top.atTop_mul_pos zero_lt_one hc_one).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s)
  rw [spacelikePosModel_apply, spacelikePosRho_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hα.ne')]
private theorem snd_spacelikePosModel_decomp {α s : ℝ} (hα : -1 < α) (hs : 0 < s) :
    (spacelikePosModel α 0 s).2 = ((s⁻¹ * Real.sinh ((α + 1) * s)) ^ (-1 / (α + 1)) *
      (s⁻¹ * Real.sinh s)) * s ^ (α / (α + 1)) := by
  have hm : 0 < α + 1 := by linarith
  rw [spacelikePosModel_apply, spacelikePosRho_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hα.ne'),
    Real.mul_rpow (inv_nonneg.mpr hs.le) (Real.sinh_pos_iff.mpr (mul_pos hm hs)).le,
    Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, show -(-1 / (α + 1)) = 1 / (α + 1) by ring]
  have hrpow : s ^ (1 / (α + 1)) * s⁻¹ * s ^ (α / (α + 1)) = 1 := by
    rw [mul_comm (s ^ (1 / (α + 1))) s⁻¹, mul_assoc, ← Real.rpow_add hs,
      show 1 / (α + 1) + α / (α + 1) = 1 by field_simp [hm.ne']; ring, Real.rpow_one,
      inv_mul_cancel₀ hs.ne']
  linear_combination -Real.sinh ((α + 1) * s) ^ (-1 / (α + 1)) * Real.sinh s * hrpow
private theorem tendsto_snd_factor_nhdsGT_zero {α : ℝ} (hα : -1 < α) :
    Tendsto (fun s : ℝ ↦ (s⁻¹ * Real.sinh ((α + 1) * s)) ^ (-1 / (α + 1)) * (s⁻¹ * Real.sinh s))
      (𝓝[>] 0) (𝓝 ((α + 1) ^ (-1 / (α + 1)))) := by
  have hm : 0 < α + 1 := by linarith
  have hd_m : HasDerivAt (fun s : ℝ ↦ Real.sinh ((α + 1) * s)) (α + 1) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul (α + 1)).sinh).congr_deriv (by simp)
  have hsl_m : Tendsto (fun s : ℝ ↦ s⁻¹ * Real.sinh ((α + 1) * s)) (𝓝[>] 0) (𝓝 (α + 1)) := by
    simpa using hd_m.tendsto_slope_zero_right
  have hsl_1 : Tendsto (fun s : ℝ ↦ s⁻¹ * Real.sinh s) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  simpa using (hsl_m.rpow_const (p := -1 / (α + 1)) (Or.inl hm.ne')).mul hsl_1
/-- For $\alpha > 0$, the second coordinate $\gamma_2(s)$ tends to $0$ as $s \to 0^+$. -/
theorem tendsto_snd_spacelikePosModel_nhdsGT_zero_of_pos {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s ↦ (spacelikePosModel α 0 s).2) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < α / (α + 1) := div_pos hα (by linarith)
  have hpow0 : Tendsto (fun s : ℝ ↦ s ^ (α / (α + 1))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hprod := (tendsto_snd_factor_nhdsGT_zero (by linarith : -1 < α)).mul hpow0
  rw [mul_zero] at hprod; refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact (snd_spacelikePosModel_decomp (by linarith) hs).symm
/-- For $-1 < \alpha < 0$, the second coordinate $\gamma_2(s)$ tends to $+\infty$ as $s \to 0^+$. -/
theorem tendsto_snd_spacelikePosModel_nhdsGT_zero_of_neg_of_gt_neg_one {α : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) :
    Tendsto (fun s ↦ (spacelikePosModel α 0 s).2) (𝓝[>] 0) atTop := by
  have hm : 0 < α + 1 := by linarith
  refine ((tendsto_snd_factor_nhdsGT_zero hα1).pos_mul_atTop (Real.rpow_pos_of_pos hm _)
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos hα0 hm))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact (snd_spacelikePosModel_decomp hα1 hs).symm
private theorem tendsto_spacelikePosModel_neg_one_aux {c m : ℝ} {l : Filter ℝ}
    (he1 : Tendsto (fun s ↦ Real.exp ((c + 1) * s)) l (𝓝 0))
    (he2 : Tendsto (fun s ↦ Real.exp ((c - 1) * s)) l (𝓝 0))
    (ht : Tendsto Real.tanh l (𝓝 m)) (hm : c + m ≠ 0) :
    Tendsto (spacelikePosModel (-1) c) l (𝓝 (0, 0)) ∧
      Tendsto (fun s ↦ (deriv (spacelikePosModel (-1) c) s).2 /
        (deriv (spacelikePosModel (-1) c) s).1) l (𝓝 ((c * m + 1) / (c + m))) := by
  have hpt := ((he1.add he2).div_const 2).prodMk_nhds ((he1.sub he2).div_const 2)
  simp only [add_zero, sub_zero, zero_div] at hpt
  have hsl := ((ht.const_mul c).add (tendsto_const_nhds (x := (1 : ℝ)))).div
    ((tendsto_const_nhds (x := c)).add ht) hm
  refine ⟨hpt.congr fun s ↦ ?_, hsl.congr fun s ↦ ?_⟩
  · ext <;> simp only [spacelikePosModel_apply, spacelikePosRho_apply, ↓reduceIte, Real.cosh_eq,
      Real.sinh_eq, mul_div_assoc', mul_add, mul_sub, ← Real.exp_add] <;> ring_nf
  · dsimp only [Pi.div_apply]
    rw [spacelikePosModel_def, deriv_polarPosCurve (isOpen_spacelikePosDomain (-1))
      (contDiffOn_spacelikePosRho (-1) c) (by simp), deriv_spacelikePosRho_neg_one,
      spacelikePosRho_apply]; simp only [↓reduceIte]; rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [Real.exp_ne_zero (c * s), (Real.cosh_pos s).ne']
/-- For $\alpha = -1$ and $c > 1$, `spacelikePosModel (-1) c` tends to $(0, 0)$ with slope $-1$
as $s \to -\infty$. -/
theorem tendsto_spacelikePosModel_neg_one_atBot {c : ℝ} (hc : 1 < c) :
    Tendsto (spacelikePosModel (-1) c) atBot (𝓝 (0, 0)) ∧
      Tendsto (fun s ↦ (deriv (spacelikePosModel (-1) c) s).2 /
        (deriv (spacelikePosModel (-1) c) s).1) atBot (𝓝 (-1)) := by
  have h := tendsto_spacelikePosModel_neg_one_aux
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith)))
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith)))
    Real.tendsto_tanh_atBot (by linarith)
  rwa [show (c * -1 + 1) / (c + -1) = -1 by field_simp [show c + -1 ≠ 0 by linarith]; ring] at h
/-- For $\alpha = -1$ and $c < -1$, `spacelikePosModel (-1) c` tends to $(0, 0)$ with slope $1$
as $s \to +\infty$. -/
theorem tendsto_spacelikePosModel_neg_one_atTop {c : ℝ} (hc : c < -1) :
    Tendsto (spacelikePosModel (-1) c) atTop (𝓝 (0, 0)) ∧
      Tendsto (fun s ↦ (deriv (spacelikePosModel (-1) c) s).2 /
        (deriv (spacelikePosModel (-1) c) s).1) atTop (𝓝 1) := by
  have h := tendsto_spacelikePosModel_neg_one_aux
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))
    Real.tendsto_tanh_atTop (by linarith)
  rwa [mul_one, div_self (by linarith)] at h
/-- For $\alpha < -1$, as $s \to 0^-$, `spacelikePosModel α 0` tends to $(0, 0)$ with slope $0$. -/
theorem tendsto_spacelikePosModel_nhdsLT_zero_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Tendsto (spacelikePosModel α 0) (𝓝[<] 0) (𝓝 (0, 0)) ∧
      Tendsto (fun s ↦ (deriv (spacelikePosModel α 0) s).2 /
        (deriv (spacelikePosModel α 0) s).1) (𝓝[<] 0) (𝓝 0) := by
  have hp : 0 < -1 / (α + 1) := div_pos_of_neg_of_neg neg_one_lt_zero (by linarith)
  have hρ_cont : Continuous (fun s : ℝ ↦ Real.sinh ((α + 1) * s) ^ (-1 / (α + 1))) :=
    (Real.continuous_rpow_const hp.le).comp (by fun_prop)
  have hpt_cont : Continuous (fun s : ℝ ↦ (Real.sinh ((α + 1) * s) ^ (-1 / (α + 1)) * Real.cosh s,
      Real.sinh ((α + 1) * s) ^ (-1 / (α + 1)) * Real.sinh s)) :=
    (hρ_cont.mul Real.continuous_cosh).prodMk (hρ_cont.mul Real.continuous_sinh)
  have hpt : Tendsto (spacelikePosModel α 0) (𝓝[<] 0) (𝓝 (0, 0)) := by
    have h := (hpt_cont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
    simp only [mul_zero, Real.sinh_zero, Real.zero_rpow hp.ne', zero_mul, Real.cosh_zero] at h
    exact h.congr fun s ↦ by simp [spacelikePosModel_apply, spacelikePosRho_apply, hα.ne]
  have hcont_sl : Continuous (fun s : ℝ ↦ -Real.tanh (α * s)) := by fun_prop
  have hsl : Tendsto (fun s ↦ -Real.tanh (α * s)) (𝓝[<] 0) (𝓝 0) := by
    simpa using (hcont_sl.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨hpt, hsl.congr' ?_⟩; filter_upwards [self_mem_nhdsWithin] with s (hs_lt : s < 0)
  exact (slope_spacelikePosModel_of_ne_neg_one hα.ne
    (by rw [spacelikePosDomain_of_lt_neg_one hα]; exact hs_lt)).symm
/-- For $\alpha < -1$, as $s \to -\infty$, $\gamma_1(s) + \gamma_2(s) \to 2^{1 / (\alpha + 1)}$ and
$\gamma_2'(s)/\gamma_1'(s) \to -1$. -/
theorem tendsto_spacelikePosModel_add_atBot_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Tendsto (fun s ↦ (spacelikePosModel α 0 s).1 + (spacelikePosModel α 0 s).2)
        atBot (𝓝 (2 ^ (1 / (α + 1)))) ∧
      Tendsto (fun s ↦ (deriv (spacelikePosModel α 0) s).2 /
        (deriv (spacelikePosModel α 0) s).1) atBot (𝓝 (-1)) := by
  have hm : α + 1 < 0 := by linarith
  refine ⟨(tendsto_spacelikePosRho_mul_exp hα.ne
    (tendsto_id.const_mul_atBot_of_neg hm)).congr fun s ↦ ?_, ?_⟩
  · rw [spacelikePosModel_apply, ← mul_add, Real.cosh_add_sinh]
  · have hsl : Tendsto (fun s ↦ -Real.tanh (α * s)) atBot (𝓝 (-1)) :=
      (Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atBot_of_neg (by linarith))).neg
    refine hsl.congr' ?_; filter_upwards [eventually_lt_atBot 0] with s hs
    exact (slope_spacelikePosModel_of_ne_neg_one hα.ne
      (by rw [spacelikePosDomain_of_lt_neg_one hα]; exact hs)).symm
end SpacelikePosAsymptotics
end Papers.arxiv_2508_17314
end
