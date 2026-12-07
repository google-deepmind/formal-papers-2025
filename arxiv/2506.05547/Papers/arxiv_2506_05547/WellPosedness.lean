module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Analysis.Semigroups.Semilinear.MildWellPosedness
public import Papers.arxiv_2506_05547.Defs
public import Papers.arxiv_2506_05547.NonlinearQ
public import Papers.arxiv_2506_05547.SemigroupC0

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Local Strong Well-Posedness for `\eqref{CPKG2}` in `arXiv:2506.05547`

This module builds on the periodic Sobolev algebra and cubic nonlinearity
$Q(\phi, \psi) = (0, \partial_x(\phi - \phi^3))$ in `Papers.«arxiv-2506.05547».NonlinearQ` to
formalize local existence and uniqueness of strong solutions to the modified Cauchy problem
`\eqref{CPKG2}` in $C([0, t_{\max}), D(A)) \cap C^1([0, t_{\max}), X)$ (Lemma 2.2,
`\label{lwpthm1}`, lines 346–436) of `klein-gordon-cubic4.tex`.
Theorem 1.2 (`\label{lwpthm}`), Remarks 2.3–2.4 (`\label{cqEF}`, `\label{gwp}`), Theorem 1.3
(`\label{lwpthm2}`), and Remark 2.5 (`\label{remweaksol}`) are formalized in
`Papers.«arxiv-2506.05547».GlobalWeakSolutions`.

## Main declarations

* `Papers.«arxiv-2506.05547».domainToPhase`, `Papers.«arxiv-2506.05547».domainToPhase_def`:
  canonical embedding $D(A) = H^3_{\mathrm{per}, m} \times H^1_{\mathrm{per}, m} \hookrightarrow X$.
* `Papers.«arxiv-2506.05547».IsStrongSolutionCPKG2`,
  `Papers.«arxiv-2506.05547».exists_strongSolutionCPKG2_truncated`,
  `Papers.«arxiv-2506.05547».lwpthm1`:
  strong solution predicate and local well-posedness for `\eqref{CPKG2}` (Lemma 2.2).

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Lemma 2.2 (`\label{lwpthm1}`, lines 346–436): `IsStrongSolutionCPKG2`,
    `exists_strongSolutionCPKG2_truncated`, `lwpthm1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Radial Truncation, Gronwall Bound, and Local Strong Solutions for `\eqref{CPKG2}` -/

section LemmaLwp1

/-- Canonical continuous embedding $D(A) = H^3_{\mathrm{per}, m} \times H^1_{\mathrm{per}, m}
\hookrightarrow X = H^2_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$. -/
def domainToPhase (L : ℝ) [Fact (0 < L)] (U₀ : DomainSpace L) : PhaseSpace L :=
  (toLowerHPerM (by omega : 2 ≤ 3) U₀.1, toLowerHPerM (by omega : 0 ≤ 1) U₀.2)

/-- Definitional unfolding of `domainToPhase`. -/
theorem domainToPhase_def (L : ℝ) [Fact (0 < L)] (U₀ : DomainSpace L) :
    domainToPhase L U₀ =
      (toLowerHPerM (by omega : 2 ≤ 3) U₀.1, toLowerHPerM (by omega : 0 ≤ 1) U₀.2) := by
  simp only [domainToPhase]

private def radialTrunc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private theorem norm_radialTrunc_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialTrunc R x‖ ≤ R := by
  dsimp only [radialTrunc]; split_ifs with hx
  · exact hx
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR (not_le.mp hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hxpos.le), div_mul_cancel₀ R hxpos.ne']

private theorem radialTrunc_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialTrunc R x = x := by
  dsimp only [radialTrunc]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private theorem lipschitz_radialTrunc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x y : E) : ‖radialTrunc R x - radialTrunc R y‖ ≤ 2 * ‖x - y‖ := by
  have hhalf (a b : E) (ha : ‖a‖ ≤ R) (hb : ¬ ‖b‖ ≤ R) :
      ‖radialTrunc R a - radialTrunc R b‖ ≤ 2 * ‖a - b‖ := by
    have hb_gt : R < ‖b‖ := not_le.mp hb; have hb_pos : 0 < ‖b‖ := hR.trans hb_gt
    rw [radialTrunc_eq_self ha]; dsimp only [radialTrunc]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
    have hcoeff_nn : 0 ≤ 1 - R / ‖b‖ := sub_nonneg.mpr ((div_le_one hb_pos).mpr hb_gt.le)
    have hcoeff_le : (1 - R / ‖b‖) * ‖b‖ ≤ ‖a - b‖ := by
      rw [sub_mul, one_mul, div_mul_cancel₀ R hb_pos.ne']
      linarith [norm_sub_norm_le b a, norm_sub_rev b a]
    have h1 := norm_add_le (a - b) ((1 - R / ‖b‖) • b)
    rw [show (a - b) + (1 - R / ‖b‖) • b = a - (R / ‖b‖) • b by rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg hcoeff_nn] at h1
    linarith
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · rw [radialTrunc_eq_self hx, radialTrunc_eq_self hy]; linarith [norm_nonneg (x - y)]
  · exact hhalf x y hx hy
  · rw [norm_sub_rev (radialTrunc R x), norm_sub_rev x]; exact hhalf y x hy hx
  · have hx_gt : R < ‖x‖ := not_le.mp hx; have hy_gt : R < ‖y‖ := not_le.mp hy
    have hx_pos : 0 < ‖x‖ := hR.trans hx_gt; have hy_pos : 0 < ‖y‖ := hR.trans hy_gt
    dsimp only [radialTrunc]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    have hratio_le : R / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr hx_gt.le
    have hdiff_le : |R / ‖x‖ - R / ‖y‖| * ‖y‖ ≤ ‖x - y‖ := by
      have hid : R / ‖x‖ - R / ‖y‖ = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
        field_simp [hx_pos.ne', hy_pos.ne']
      rw [hid, abs_div, abs_mul, abs_of_pos hR, abs_of_pos (mul_pos hx_pos hy_pos),
        show R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| by
          field_simp [hx_pos.ne', hy_pos.ne']]
      have h1 := mul_le_mul hratio_le (abs_norm_sub_norm_le y x) (abs_nonneg _) zero_le_one
      rwa [one_mul, norm_sub_rev] at h1
    have h1 := norm_add_le ((R / ‖x‖) • (x - y)) ((R / ‖x‖ - R / ‖y‖) • y)
    rw [show (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y = (R / ‖x‖) • x - (R / ‖y‖) • y by
      rw [smul_sub, sub_smul]; abel, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hx_pos.le),
      norm_smul, Real.norm_eq_abs] at h1
    linarith [mul_le_mul_of_nonneg_right hratio_le (norm_nonneg (x - y))]


private theorem linOp_apply_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    {G₁ G₂ : E →ₗ.[ℝ] E} (hG : G₁ = G₂) (x : E) (h1 : x ∈ G₁.domain) (h2 : x ∈ G₂.domain) :
    G₁ ⟨x, h1⟩ = G₂ ⟨x, h2⟩ := by
  subst hG; exact congrArg G₁ (Subtype.ext rfl)

private theorem gronwall_of_derivWithin_Ico {φ φ' : ℝ → ℝ} {K T : ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ico 0 T)) (hφ0 : φ 0 ≤ 0)
    (hφ_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt φ (φ' t) (Set.Ico 0 T) t)
    (hφ'_bound : ∀ t ∈ Set.Ico 0 T, φ' t ≤ K * φ t) :
    ∀ t ∈ Set.Ico 0 T, φ t ≤ 0 := by
  intro t ht
  have hb_lt : t < T := ht.2
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := φ) (f' := fun s ↦ K * φ s)
    (δ := 0) (K := K) (ε := 0) (a := 0) (b := t)
    (hφ_cont.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hb_lt⟩)
    (fun s hs r hr ↦ by
      have hsIco : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans hb_lt⟩
      have hderiv_right : HasDerivWithinAt φ (φ' s) (Set.Ioi s) s :=
        ((hφ_deriv s hsIco).mono
          (fun (z : ℝ) (hz : z ∈ Set.Ioo s T) ↦ ⟨hs.1.trans hz.1.le, hz.2⟩)).mono_of_mem_nhdsWithin
          (Ioo_mem_nhdsGT hsIco.2)
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hderiv_right
      exact Filter.Eventually.frequently
        (Filter.Eventually.mono (hderiv_right.eventually
          (Iio_mem_nhds (lt_of_le_of_lt (hφ'_bound s hsIco) hr)))
          fun (z : ℝ) hz ↦ by simpa [slope_def_field, div_eq_inv_mul] using hz))
    hφ0 (fun s _ ↦ le_of_eq (add_zero (K * φ s)).symm)
  simpa [gronwallBound_ε0_δ0] using hgr t (right_mem_Icc.mpr ht.1)

/-- Strong solution of the modified Cauchy problem `\eqref{CPKG2}` on $[0, t_{\max})$ in
$C([0, t_{\max}), D(A)) \cap C^1([0, t_{\max}), X)$ (Lemma 2.2, `\label{lwpthm1}`,
lines 346–350). -/
@[expose] def IsStrongSolutionCPKG2 (L : ℝ) [Fact (0 < L)] (U₀ : DomainSpace L) (t_max : ℝ)
    (U : ℝ → PhaseSpace L) : Prop :=
  0 < t_max ∧ ContinuousOn U (Set.Ico 0 t_max) ∧ DifferentiableOn ℝ U (Set.Ico 0 t_max) ∧
  ContinuousOn (derivWithin U (Set.Ico 0 t_max)) (Set.Ico 0 t_max) ∧ U 0 = domainToPhase L U₀ ∧
  ∀ t ∈ Set.Ico 0 t_max, ∃ hU : U t ∈ (semigroupGeneratorA L).domain,
    HasDerivWithinAt U (semigroupGeneratorA L ⟨U t, hU⟩ + nonlinearQ L (U t)) (Set.Ico 0 t_max) t

/-- Global classical solution of the radially truncated modified Cauchy problem on $[0, T]$. -/
theorem exists_strongSolutionCPKG2_truncated (L : ℝ) [Fact (0 < L)] (U₀ : DomainSpace L)
    {R T : ℝ} (hR_init : ‖domainToPhase L U₀‖ < R) (hT : 0 < T) :
    ∃ (U u' : ℝ → PhaseSpace L),
      ContinuousOn U (Set.Icc 0 T) ∧ ContinuousOn u' (Set.Ici 0) ∧ U 0 = domainToPhase L U₀ ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt U (u' t) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Icc 0 T, (∀ s ∈ Set.Icc 0 t, ‖U s‖ ≤ R) →
        ∃ hU : U t ∈ (semigroupGeneratorA L).domain,
          u' t = semigroupGeneratorA L ⟨U t, hU⟩ + nonlinearQ L (U t)) := by
  let x₀ : PhaseSpace L := domainToPhase L U₀
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg x₀) hR_init
  let S := semigroup_of_lemmaC0 L
  have hgen : S.generator = semigroupGeneratorA L := generator_semigroup_of_lemmaC0 L
  have hx₀_dom : x₀ ∈ S.domain := by
    rw [← S.generator_domain, hgen, mem_semigroupGeneratorA_domain_iff]
    refine ⟨?_, ?_⟩
    · change MemPeriodicSobolev L 3 (toLowerHPerM (by omega : 2 ≤ 3) U₀.1).1.val
      rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]; exact U₀.1.1.mem
    · change MemPeriodicSobolev L 1 (toLowerHPerM (by omega : 0 ≤ 1) U₀.2).1.val
      rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]; exact U₀.2.1.mem
  obtain ⟨M_R, hMR0, hMR⟩ := nonlinearQ_lipschitzOn_ball L R
  let gR : PhaseSpace L → PhaseSpace L := fun V ↦ nonlinearQ L (radialTrunc R V)
  have hgR_lip : ∀ V₁ V₂ : PhaseSpace L, ‖gR V₁ - gR V₂‖ ≤ (2 * M_R) * ‖V₁ - V₂‖ := fun V₁ V₂ ↦ by
    have hv₁ : radialTrunc R V₁ ∈ Metric.closedBall (0 : PhaseSpace L) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialTrunc_le hR_pos.le V₁
    have hv₂ : radialTrunc R V₂ ∈ Metric.closedBall (0 : PhaseSpace L) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialTrunc_le hR_pos.le V₂
    calc ‖gR V₁ - gR V₂‖ ≤ M_R * ‖radialTrunc R V₁ - radialTrunc R V₂‖ := hMR _ hv₁ _ hv₂
      _ ≤ M_R * (2 * ‖V₁ - V₂‖) :=
          mul_le_mul_of_nonneg_left (lipschitz_radialTrunc hR_pos V₁ V₂) hMR0
      _ = (2 * M_R) * ‖V₁ - V₂‖ := by ring
  obtain ⟨U_mild, hU_mild, _⟩ :=
    SemilinearEvolution.existsUnique_semilinearMildSolution_of_lipschitz S hgR_lip hT.le x₀
  have hrad_cont : Continuous (radialTrunc R : PhaseSpace L → PhaseSpace L) :=
    (LipschitzWith.of_dist_le_mul (K := 2) (fun a b ↦ by
      simpa [dist_eq_norm] using lipschitz_radialTrunc hR_pos a b)).continuous
  have hrad_proj : ContinuousOn (fun s ↦ radialTrunc R (U_mild (Set.projIcc 0 T hT.le s)))
      (Set.Ici 0) :=
    (hrad_cont.comp (hU_mild.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 T hT.le s).property)).continuousOn
  let f_ext : ℝ → PhaseSpace L := fun s ↦ gR (U_mild (Set.projIcc 0 T hT.le s))
  have hf_ext_cont : ContinuousOn f_ext (Set.Ici 0) :=
    (continuous_nonlinearQ L).comp_continuousOn hrad_proj
  obtain ⟨hQ_dom, gA, hgA_cont, hgA_eq⟩ := nonlinearQ_mem_domain_and_continuous_generator L
  have hAf : ∃ g : ℝ → PhaseSpace L, ContinuousOn g (Set.Ici 0) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ hs : f_ext s ∈ S.domain,
        S.generator ⟨f_ext s, by rw [S.generator_domain]; exact hs⟩ = g s :=
    ⟨fun s ↦ gA (radialTrunc R (U_mild (Set.projIcc 0 T hT.le s))),
      hgA_cont.comp_continuousOn hrad_proj, fun s _ ↦ ⟨by
        rw [← S.generator_domain, hgen]; exact hQ_dom _,
        (linOp_apply_congr hgen (f_ext s) _ (hQ_dom _)).trans (hgA_eq _)⟩⟩
  let U : ℝ → PhaseSpace L := S.duhamel f_ext x₀
  have hU_class := S.isInhomogeneousClassicalSolution_duhamel hx₀_dom hf_ext_cont hAf
  have hU_eq_mild : Set.EqOn U U_mild (Set.Icc 0 T) :=
    (hU_mild.isInhomogeneousMildSolution_projIcc hT.le
      ((continuous_nonlinearQ L).comp hrad_cont |>.comp_continuousOn hU_mild.continuousOn)).2
  have hU_cont_cc : ContinuousOn U (Set.Icc 0 T) := hU_class.continuousOn.mono Icc_subset_Ici_self
  rw [isInhomogeneousClassicalSolution_iff] at hU_class
  obtain ⟨hU0, u', hu'_cont, hu'_deriv⟩ := hU_class
  refine ⟨U, u', hU_cont_cc, hu'_cont, hU0, fun t ht ↦ (hu'_deriv t ht).choose_spec.1,
    fun t ht hball ↦ ?_⟩
  obtain ⟨hUt_S, _, heq_u'⟩ := hu'_deriv t ht.1
  have hUt_domA : U t ∈ (semigroupGeneratorA L).domain := by
    rw [S.generator_domain] at hUt_S; rwa [← S.generator_domain, hgen] at hUt_S
  have hf_eq : f_ext t = nonlinearQ L (U t) := by
    dsimp only [f_ext, gR]
    rw [congrArg Subtype.val (Set.projIcc_of_mem hT.le ht), ← hU_eq_mild ht,
      radialTrunc_eq_self (hball t (right_mem_Icc.mpr ht.1))]
  exact ⟨hUt_domA, heq_u'.trans (by rw [linOp_apply_congr hgen (U t) hUt_S hUt_domA, hf_eq])⟩

private theorem eqOn_of_isStrongSolutionCPKG2 {L : ℝ} [Fact (0 < L)] {U₀ : DomainSpace L}
    {t_max : ℝ} {U V : ℝ → PhaseSpace L}
    (hU : IsStrongSolutionCPKG2 L U₀ t_max U) (hV : IsStrongSolutionCPKG2 L U₀ t_max V) :
    Set.EqOn U V (Set.Ico 0 t_max) := by
  classical
  intro T hT
  let T₁ : ℝ := (T + t_max) / 2
  have hT_lt : T < T₁ := by dsimp only [T₁]; linarith [hT.2]
  have hT₁_lt : T₁ < t_max := by dsimp only [T₁]; linarith [hT.2]
  have hsub_ico : Set.Ico 0 T₁ ⊆ Set.Ico 0 t_max := fun s hs ↦ ⟨hs.1, hs.2.trans hT₁_lt⟩
  have hsub_cc : Set.Icc 0 T₁ ⊆ Set.Ico 0 t_max := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  obtain ⟨R_U, hRU⟩ := isCompact_Icc.exists_bound_of_continuousOn (hU.2.1.mono hsub_cc)
  obtain ⟨R_V, hRV⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV.2.1.mono hsub_cc)
  let R : ℝ := max (max R_U R_V) 0
  obtain ⟨M, hM0, hM⟩ := nonlinearQ_lipschitzOn_ball L R
  obtain ⟨e, S_hilb, S_sim, hS_sim, hS_gen⟩ := lemmaC0 L
  let S_H := S_hilb.toStronglyContinuousSemigroup
  let ne : ℝ := ‖(e : PhaseSpace L →L[ℝ] WithLp 2 (L2PerM L × L2PerM L))‖
  let nes : ℝ := ‖(e.symm : WithLp 2 (L2PerM L × L2PerM L) →L[ℝ] PhaseSpace L)‖
  let K : ℝ := 2 * ne * nes * M
  let Z : ℝ → WithLp 2 (L2PerM L × L2PerM L) := fun s ↦ e (U s - V s)
  let φ : ℝ → ℝ := fun s ↦ ‖Z s‖ ^ 2
  let φ' : ℝ → ℝ := fun s ↦
    if hW : U s - V s ∈ (semigroupGeneratorA L).domain then
      2 * ⟪e (semigroupGeneratorA L ⟨U s - V s, hW⟩ + (nonlinearQ L (U s) - nonlinearQ L (V s))),
        Z s⟫_ℝ
    else 0
  have hZ_cont : ContinuousOn Z (Set.Ico 0 T₁) :=
    e.continuous.comp_continuousOn ((hU.2.1.mono hsub_ico).sub (hV.2.1.mono hsub_ico))
  have hφ_cont : ContinuousOn φ (Set.Ico 0 T₁) := (continuous_norm.pow 2).comp_continuousOn hZ_cont
  have hφ0 : φ 0 ≤ 0 := by
    change ‖e.toLinearEquiv (U 0 - V 0)‖ ^ 2 ≤ 0
    rw [hU.2.2.2.2.1, hV.2.2.2.2.1, sub_self, e.toLinearEquiv.map_zero, norm_zero]; norm_num
  have hφ_deriv : ∀ s ∈ Set.Ico 0 T₁, HasDerivWithinAt φ (φ' s) (Set.Ico 0 T₁) s := by
    intro s hs
    have hs_max : s ∈ Set.Ico 0 t_max := hsub_ico hs
    obtain ⟨hUs, hdUs⟩ := hU.2.2.2.2.2 s hs_max
    obtain ⟨hVs, hdVs⟩ := hV.2.2.2.2.2 s hs_max
    have hWs : U s - V s ∈ (semigroupGeneratorA L).domain :=
      (semigroupGeneratorA L).domain.sub_mem hUs hVs
    have hd_sub : HasDerivWithinAt (fun r ↦ U r - V r)
        (semigroupGeneratorA L ⟨U s - V s, hWs⟩ + (nonlinearQ L (U s) - nonlinearQ L (V s)))
        (Set.Ico 0 T₁) s := by
      have h1 := (hdUs.sub hdVs).mono hsub_ico
      convert h1 using 1
      rw [show (⟨U s - V s, hWs⟩ : (semigroupGeneratorA L).domain) = ⟨U s, hUs⟩ - ⟨V s, hVs⟩ from
        Subtype.ext rfl, (semigroupGeneratorA L).map_sub]; abel
    have hdZ : HasDerivWithinAt Z
        (e (semigroupGeneratorA L ⟨U s - V s, hWs⟩ + (nonlinearQ L (U s) - nonlinearQ L (V s))))
        (Set.Ico 0 T₁) s :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s hd_sub
    have hsq : HasDerivWithinAt φ
        (⟪Z s, e (semigroupGeneratorA L ⟨U s - V s, hWs⟩ +
          (nonlinearQ L (U s) - nonlinearQ L (V s)))⟫_ℝ +
         ⟪e (semigroupGeneratorA L ⟨U s - V s, hWs⟩ +
          (nonlinearQ L (U s) - nonlinearQ L (V s))), Z s⟫_ℝ) (Set.Ico 0 T₁) s := by
      have h1 := HasDerivWithinAt.inner ℝ hdZ hdZ
      simp only [real_inner_self_eq_norm_sq] at h1
      exact h1
    dsimp only [φ']; split_ifs
    convert hsq using 1; rw [real_inner_comm, two_mul]
  have hφ'_bound : ∀ s ∈ Set.Ico 0 T₁, φ' s ≤ K * φ s := by
    intro s hs
    have hs_max : s ∈ Set.Ico 0 t_max := hsub_ico hs
    obtain ⟨hUs, _⟩ := hU.2.2.2.2.2 s hs_max
    obtain ⟨hVs, _⟩ := hV.2.2.2.2.2 s hs_max
    have hWs : U s - V s ∈ (semigroupGeneratorA L).domain :=
      (semigroupGeneratorA L).domain.sub_mem hUs hVs
    dsimp only [φ']; split_ifs
    have hWs_sim : U s - V s ∈ (S_H.similar e.symm).domain := by
      rw [← hS_sim, ← S_sim.generator_domain, hS_gen]; exact hWs
    have hZs_dom : Z s ∈ S_H.domain := by
      have h := (S_H.mem_similar_domain_iff e.symm (U s - V s)).mp hWs_sim
      rwa [ContinuousLinearEquiv.symm_symm] at h
    have hsim := S_H.similar_generator_apply e.symm hWs_sim
    have hsim_gen : semigroupGeneratorA L ⟨U s - V s, hWs⟩ =
        e.symm (S_H.generator ⟨Z s, by rw [S_H.generator_domain]; exact hZs_dom⟩) := by
      have h1 := linOp_apply_congr hS_gen (U s - V s) (by rw [hS_gen]; exact hWs) hWs
      have h2 := linOp_apply_congr (congrArg StronglyContinuousSemigroup.generator hS_sim)
        (U s - V s) (by rw [hS_gen]; exact hWs)
        (by rw [(S_H.similar e.symm).generator_domain]; exact hWs_sim)
      rw [← h1, h2, hsim]; congr 2
    have hdiss : ⟪e.toLinearEquiv (semigroupGeneratorA L ⟨U s - V s, hWs⟩), Z s⟫_ℝ ≤ 0 := by
      change ⟪e (semigroupGeneratorA L ⟨U s - V s, hWs⟩), Z s⟫_ℝ ≤ 0
      rw [hsim_gen, e.apply_symm_apply]
      exact TauCeti.Semigroups.ContractionSemigroup.real_inner_generator_nonpos
        S_hilb ⟨Z s, by rw [S_H.generator_domain]; exact hZs_dom⟩
    have hUs_ball : U s ∈ Metric.closedBall (0 : PhaseSpace L) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRU s (Ico_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hVs_ball : V s ∈ Metric.closedBall (0 : PhaseSpace L) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRV s (Ico_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hW_norm : ‖U s - V s‖ ≤ nes * ‖Z s‖ := by
      have heq : U s - V s = e.symm (Z s) := (e.symm_apply_apply (U s - V s)).symm
      rw [heq]; exact e.symm.toContinuousLinearMap.le_opNorm (Z s)
    have hQ_norm : ‖e (nonlinearQ L (U s) - nonlinearQ L (V s))‖ ≤ ne * (M * (nes * ‖Z s‖)) :=
      (e.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left
          ((hM _ hUs_ball _ hVs_ball).trans (mul_le_mul_of_nonneg_left hW_norm hM0))
          (norm_nonneg _))
    change 2 * ⟪e.toLinearEquiv (semigroupGeneratorA L ⟨U s - V s, hWs⟩ +
      (nonlinearQ L (U s) - nonlinearQ L (V s))), Z s⟫_ℝ ≤ K * φ s
    rw [e.toLinearEquiv.map_add, inner_add_left]
    have hq_le := (real_inner_le_norm (e.toLinearEquiv (nonlinearQ L (U s) - nonlinearQ L (V s)))
      (Z s)).trans (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _))
    have halg : 2 * (ne * (M * (nes * ‖Z s‖)) * ‖Z s‖) = K * φ s := by dsimp only [K, φ]; ring
    linarith [show 2 * (⟪e.toLinearEquiv (semigroupGeneratorA L ⟨U s - V s, hWs⟩), Z s⟫_ℝ +
        ⟪e.toLinearEquiv (nonlinearQ L (U s) - nonlinearQ L (V s)), Z s⟫_ℝ) =
      2 * ⟪e.toLinearEquiv (semigroupGeneratorA L ⟨U s - V s, hWs⟩), Z s⟫_ℝ +
      2 * ⟪e.toLinearEquiv (nonlinearQ L (U s) - nonlinearQ L (V s)), Z s⟫_ℝ by ring]
  have hφT : φ T ≤ 0 := gronwall_of_derivWithin_Ico hφ_cont hφ0 hφ_deriv hφ'_bound T ⟨hT.1, hT_lt⟩
  have hZT : Z T = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (Z T), sq_nonneg ‖Z T‖])
  exact sub_eq_zero.mp (e.injective (hZT.trans e.toLinearEquiv.map_zero.symm))

/-- **Lemma 2.2 (`\label{lwpthm1}`, lines 346–436)**:
for every initial datum $U_0 = (\phi_0, \psi_0) \in D(A) = H^3_{\mathrm{per}, m} \times
H^1_{\mathrm{per}, m}$, there exist $t_{\max} > 0$ and a unique strong solution $U = (\phi, \psi)$
of `\eqref{CPKG2}` on $[0, t_{\max})$. -/
theorem lwpthm1 (L : ℝ) [Fact (0 < L)] (U₀ : DomainSpace L) :
    ∃ t_max > 0, ∃ U : ℝ → PhaseSpace L,
      IsStrongSolutionCPKG2 L U₀ t_max U ∧
      ∀ V : ℝ → PhaseSpace L, IsStrongSolutionCPKG2 L U₀ t_max V →
        Set.EqOn U V (Set.Ico 0 t_max) := by
  let x₀ : PhaseSpace L := domainToPhase L U₀
  let R : ℝ := 1 + ‖x₀‖
  have hR_init : ‖x₀‖ < R := by dsimp only [R]; linarith
  obtain ⟨U, u', hU_cont, hu'_cont, hU0, hu'_deriv, hU_eq⟩ :=
    exists_strongSolutionCPKG2_truncated L U₀ hR_init zero_lt_one
  have hball_nhds : ∀ᶠ t in 𝓝[Set.Icc 0 1] 0, ‖U t‖ < R := by
    have h1 := (continuous_norm.tendsto _).comp (hU_cont 0 (left_mem_Icc.mpr zero_le_one))
    rw [hU0] at h1; exact h1.eventually (Iio_mem_nhds hR_init)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hball_nhds
  let t_max : ℝ := min 1 (δ / 2)
  have ht_max_pos : 0 < t_max := lt_min zero_lt_one (half_pos hδ_pos)
  have hsub_ico : Set.Ico 0 t_max ⊆ Set.Ico 0 1 :=
    fun s hs ↦ ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hsub_cc : Set.Ico 0 t_max ⊆ Set.Icc 0 1 := fun s hs ↦ Ico_subset_Icc_self (hsub_ico hs)
  have hball_all : ∀ s ∈ Set.Ico 0 t_max, ‖U s‖ < R := fun s hs ↦ by
    refine hδ ⟨?_, hsub_cc hs⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (hs.2.le.trans (min_le_right _ _)) (half_lt_self hδ_pos)
  have hd_ico : ∀ t ∈ Set.Ico 0 t_max, HasDerivWithinAt U (u' t) (Set.Ico 0 t_max) t :=
    fun t ht ↦ (hu'_deriv t ht.1).mono Ico_subset_Ici_self
  have hsol : IsStrongSolutionCPKG2 L U₀ t_max U := by
    refine ⟨ht_max_pos, hU_cont.mono hsub_cc, fun t ht ↦ (hd_ico t ht).differentiableWithinAt,
      (hu'_cont.mono Ico_subset_Ici_self).congr fun t ht ↦
        (hd_ico t ht).derivWithin (uniqueDiffOn_Ico 0 t_max t ht),
      hU0, fun t ht ↦ ?_⟩
    obtain ⟨hUt, heq_t⟩ := hU_eq t (hsub_cc ht) fun s hs ↦
      (hball_all s ⟨hs.1, hs.2.trans_lt ht.2⟩).le
    exact ⟨hUt, by rw [← heq_t]; exact hd_ico t ht⟩
  exact ⟨t_max, ht_max_pos, U, hsol, fun V hV ↦ eqOn_of_isStrongSolutionCPKG2 hsol hV⟩
end LemmaLwp1
end Papers.arxiv_2506_05547
