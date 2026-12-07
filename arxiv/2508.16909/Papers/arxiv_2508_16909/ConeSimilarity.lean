module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifan Kang, Bingsong Long, Hairong Yuan,
   "Hypersonic similarity law for steady compressible Euler flows past slender bodies within the
   framework of Radon measure solutions", arXiv:2508.16909, https://arxiv.org/abs/2508.16909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2508_16909.ConeSolutions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Cylindrical Hypersonic Similarity Law for Axisymmetric Slender Cones

Formalizes §4.5 (`\label{sec 4.5}`) and the cylindrical component of Theorem 4.1
(`\label{main theorem 3D}`) under standard Lean axioms (`arXiv:2508.16909v2`): rescaled Euler
fields and mass Radon measure (`\label{3.70}` with the exact $\tau^2$ scaling factor from
$r\,\mathrm{d}x\,\mathrm{d}r$), pointwise and $\mu$-a.e. convergence to the cylindrical HSD
solution (`\label{3.65}`–`\label{3.69}`), Radon–Nikodym $\tau^2$-asymptotics, and a quantitative
$O(\tau^4)$ compact approximation bound. See `ConeSimilarity3D` for the full 3D Cartesian lift,
`\label{eq418}`/`\label{3.70}` erratum witnesses, and curved-cone non-vacuity.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_16909

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology

local notation:max "vR(" S ")" => volume.restrict S
local notation:max "cDom(" τ "," f ")" => coneDomainCyl τ f
local notation:max "cBdy(" τ "," f ")" => coneBoundaryCyl τ f
local notation:max "sDom(" f ")" => coneScaledDomainCyl f
local notation:max "sBdy(" f ")" => coneScaledBoundaryCyl f
local notation:max "CD1(" f ")" => ContDiffOn ℝ 1 f (Ici 0)
local notation:max "CD2(" f ")" => ContDiffOn ℝ 2 f (Ici 0)
local notation:max "C0(" f ")" => ContinuousOn f (Ici 0)
local notation "bSl" => bSlope
local notation:max "qW(" τ "," f "," x ")" => 1 + τ ^ 2 * bSlope f x ^ 2
local notation:max "sW(" τ "," f "," x ")" => Real.sqrt (1 + τ ^ 2 * bSlope f x ^ 2)
local notation:max "sH(" f "," x ")" => Real.sqrt (1 + bSlope f x ^ 2)
local notation:max "ofR(" c ")" => ENNReal.ofReal c
local notation:max "ind(" S "," g "," p ")" => Set.indicator S g p
local notation:max "of21(" h ")" => ContDiffOn.of_le h (by norm_num : (1 : WithTop ℕ∞) ≤ 2)

/-! ### 1. Rescaled cylindrical fields, pushforward mass measure, and `\label{3.70}` -/

section ConeCylScalingDefs
variable (γ K τ ρ_inf u_inf : ℝ) (f : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ)

/-- Forward cylindrical similarity scaling $(x, r) \mapsto (x, r / \tau)$. -/
def coneScaleMapCyl : ℝ × ℝ := (p.1, p.2 / τ)
/-- Inverse cylindrical similarity scaling $(\bar{x}, \bar{r}) \mapsto (\bar{x}, \tau \bar{r})$. -/
def coneScaleInvCyl : ℝ × ℝ := (p.1, τ * p.2)
/-- Rescaled cylindrical axial velocity perturbation $\bar{u}^{(\tau)}$. -/
def coneScaledU : ℝ := (coneEulerU τ u_inf f (p.1, τ * p.2) - u_inf) / (u_inf * τ ^ 2)
/-- Rescaled cylindrical radial velocity $\bar{v}^{(\tau)}$. -/
def coneScaledV : ℝ := coneEulerV τ u_inf f (p.1, τ * p.2) / (u_inf * τ)
/-- Rescaled cylindrical total enthalpy perturbation $\bar{E}^{(\tau)}$. -/
def coneScaledE : ℝ :=
  (2 * coneEulerE γ K τ u_inf f (p.1, τ * p.2) - u_inf ^ 2) / (u_inf ^ 2 * τ ^ 2)
/-- Rescaled cone wall pressure $w_p^{(\tau)}(\bar{x}) = w_p(\bar{x}) / (\gamma p_\infty K^2)$. -/
def coneScaledWallPressure : ℝ :=
  coneWallPressure γ K τ ρ_inf u_inf f x / (γ * oncomingPressure γ K τ ρ_inf u_inf * K ^ 2)
/-- Rescaled cylindrical mass measure $\bar{\varrho}^{(\tau)} = S_\#(\rho_\infty^{-1}\varrho)$. -/
def coneScaledVarrho : Measure (ℝ × ℝ) :=
  Measure.map (coneScaleMapCyl τ) (ofR(ρ_inf⁻¹) • coneEulerVarrho τ ρ_inf f)
/-- Cylindrical reference measure $\mu_{cyl} = \bar{\mathcal{L}}_{as}^2 \mres \Omega'_{as} +
\bar{\delta}_{\Gamma'_{as}}$. -/
def coneSimilarityRefMeasureCyl : Measure (ℝ × ℝ) :=
  circularLebesgue.restrict (sDom(f)) + circularGraphArcMeasure f
/-- Canonical real-valued $\mu_{cyl}$-density of `coneScaledVarrho τ ρ_inf f`. -/
def coneScaledDensityCyl : ℝ :=
  ind(sBdy(f), fun q ↦ (coneWrho τ ρ_inf f q.1 / ρ_inf) * τ * sW(τ,f,q.1) / sH(f,q.1), p) +
    ind(sDom(f), fun _ ↦ τ ^ 2, p)
/-- Canonical real-valued $\mu_{cyl}$-density of `coneHSDVarrho f`. -/
def coneHSDDensityCyl : ℝ :=
  ind(sBdy(f), fun q ↦ coneHSDWa0 f q.1, p) + ind(sDom(f), fun _ ↦ 1, p)

theorem coneScaleMapCyl_def : coneScaleMapCyl τ p = (p.1, p.2 / τ) := rfl
theorem coneScaleInvCyl_def : coneScaleInvCyl τ p = (p.1, τ * p.2) := rfl
theorem coneScaledU_def : coneScaledU τ u_inf f p =
    (coneEulerU τ u_inf f (p.1, τ * p.2) - u_inf) / (u_inf * τ ^ 2) := rfl
theorem coneScaledV_def :
    coneScaledV τ u_inf f p = coneEulerV τ u_inf f (p.1, τ * p.2) / (u_inf * τ) := rfl
theorem coneScaledE_def : coneScaledE γ K τ u_inf f p =
    (2 * coneEulerE γ K τ u_inf f (p.1, τ * p.2) - u_inf ^ 2) / (u_inf ^ 2 * τ ^ 2) := rfl
theorem coneScaledWallPressure_def : coneScaledWallPressure γ K τ ρ_inf u_inf f x =
    coneWallPressure γ K τ ρ_inf u_inf f x /
      (γ * oncomingPressure γ K τ ρ_inf u_inf * K ^ 2) := rfl
theorem coneScaledVarrho_def : coneScaledVarrho τ ρ_inf f =
    Measure.map (coneScaleMapCyl τ) (ofR(ρ_inf⁻¹) • coneEulerVarrho τ ρ_inf f) := rfl
theorem coneSimilarityRefMeasureCyl_def :
    coneSimilarityRefMeasureCyl f = circularLebesgue.restrict (sDom(f)) +
      circularGraphArcMeasure f := rfl
theorem coneScaledDensityCyl_def : coneScaledDensityCyl τ ρ_inf f p =
    ind(sBdy(f), fun q ↦ (coneWrho τ ρ_inf f q.1 / ρ_inf) * τ * sW(τ,f,q.1) / sH(f,q.1), p) +
      ind(sDom(f), fun _ ↦ τ ^ 2, p) := rfl
theorem coneHSDDensityCyl_def : coneHSDDensityCyl f p =
    ind(sBdy(f), fun q ↦ coneHSDWa0 f q.1, p) + ind(sDom(f), fun _ ↦ 1, p) := rfl

end ConeCylScalingDefs

private lemma m_cScale (τ : ℝ) : Measurable (coneScaleMapCyl τ) :=
  (continuous_fst.prodMk (continuous_snd.div_const τ)).measurable

private lemma map_cScale_vol_dom {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} (hf : C0(f)) :
    Measure.map (coneScaleMapCyl τ) (vR(cDom(τ,f))) = ofR(τ) • vR(sDom(f)) := by
  have h1 : coneScaleMapCyl τ = Prod.map id (fun y : ℝ ↦ τ⁻¹ * y) := by
    ext p <;> simp [coneScaleMapCyl_def, div_eq_inv_mul]
  have hvol : Measure.map (coneScaleMapCyl τ) (volume : Measure (ℝ × ℝ)) = ofR(τ) • volume := by
    rw [h1, Measure.volume_eq_prod, ← Measure.map_prod_map volume volume measurable_id
      (measurable_const_mul τ⁻¹), Measure.map_id, Real.map_volume_mul_left (inv_ne_zero hτ.ne'),
      inv_inv, abs_of_pos hτ, Measure.prod_smul_right]
  have hm : MeasurableSet (sDom(f)) := measurableSet_epigraphDomain hf
  have hpre : coneScaleMapCyl τ ⁻¹' sDom(f) = cDom(τ,f) := by
    ext p; simp [coneScaleMapCyl_def, coneScaledDomainCyl_def, coneDomainCyl_def, lt_div_iff₀' hτ]
  ext s hs
  rw [Measure.map_apply (m_cScale τ) hs, Measure.restrict_apply (hs.preimage (m_cScale τ)),
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply (m_cScale τ) (hs.inter hm) (μ := volume),
    hvol]
  simp [smul_apply, smul_eq_mul, hs]

/-- Pushforward of `circularLebesgue.restrict (coneDomainCyl τ f)` under `coneScaleMapCyl τ`
carries the exact Jacobian-plus-radius factor $\tau^2$. -/
theorem map_coneScaleMapCyl_dom {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} (hf : C0(f))
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) :
    Measure.map (coneScaleMapCyl τ) (circularLebesgue.restrict (cDom(τ,f))) =
      ofR(τ ^ 2) • circularLebesgue.restrict (sDom(f)) := by
  have hSm := m_cScale τ
  have hm_dom : MeasurableSet (cDom(τ,f)) :=
    measurableSet_epigraphDomain (continuousOn_const.mul hf)
  have hm_sdom : MeasurableSet (sDom(f)) := measurableSet_epigraphDomain hf
  have hsub_dom : cDom(τ,f) ⊆ halfPlane := fun p hp ↦
    mem_halfPlane.mpr ((mul_nonneg hτ.le (hf_nn p.1 hp.1)).trans hp.2.le)
  have hsub_sdom : sDom(f) ⊆ halfPlane := fun p hp ↦
    mem_halfPlane.mpr ((hf_nn p.1 hp.1).trans hp.2.le)
  ext s hs
  have hs_dom : (coneScaleMapCyl τ ⁻¹' s ∩ cDom(τ,f)) ∩ halfPlane =
      coneScaleMapCyl τ ⁻¹' s ∩ cDom(τ,f) :=
    inter_eq_left.mpr (inter_subset_right.trans hsub_dom)
  have hs_sdom : (s ∩ sDom(f)) ∩ halfPlane = s ∩ sDom(f) :=
    inter_eq_left.mpr (inter_subset_right.trans hsub_sdom)
  rw [Measure.map_apply hSm hs, Measure.restrict_apply (hs.preimage hSm), circularLebesgue_def,
    withDensity_apply _ ((hs.preimage hSm).inter hm_dom),
    Measure.restrict_restrict ((hs.preimage hSm).inter hm_dom), hs_dom,
    ← Measure.restrict_restrict (hs.preimage hSm), ← lintegral_indicator (hs.preimage hSm)]
  have hind : (coneScaleMapCyl τ ⁻¹' s).indicator (fun p : ℝ × ℝ ↦ ofR(p.2)) =
      fun p ↦ s.indicator (fun q : ℝ × ℝ ↦ ofR(τ * q.2)) (coneScaleMapCyl τ p) := by
    ext p; by_cases h : coneScaleMapCyl τ p ∈ s
    · have hp : p ∈ coneScaleMapCyl τ ⁻¹' s := h
      rw [indicator_of_mem hp, indicator_of_mem h, coneScaleMapCyl_def, mul_div_cancel₀ _ hτ.ne']
    · have hp : p ∉ coneScaleMapCyl τ ⁻¹' s := h
      rw [indicator_of_notMem hp, indicator_of_notMem h]
  have hm_ind : Measurable (s.indicator fun q : ℝ × ℝ ↦ ofR(τ * q.2)) :=
    ((measurable_const.mul continuous_snd.measurable).ennreal_ofReal).indicator hs
  rw [hind, ← lintegral_map hm_ind hSm, map_cScale_vol_dom hτ hf, lintegral_smul_measure,
    lintegral_indicator hs, Measure.restrict_restrict hs]
  have hcongr : ∫⁻ q in s ∩ sDom(f), ofR(τ * q.2) ∂volume =
      ∫⁻ q in s ∩ sDom(f), ofR(τ) * ofR(q.2) ∂volume :=
    setLIntegral_congr_fun (hs.inter hm_sdom) fun q hq ↦ by
      rw [ENNReal.ofReal_mul hτ.le]
  rw [hcongr, lintegral_const_mul _ continuous_snd.measurable.ennreal_ofReal, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul hτ.le, ← sq, smul_apply, smul_eq_mul,
    Measure.restrict_apply hs, withDensity_apply _ (hs.inter hm_sdom),
    Measure.restrict_restrict (hs.inter hm_sdom), hs_sdom]

private lemma aem_circ_arc {g : ℝ → ℝ} (hg : CD1(g)) :
    AEMeasurable (fun x : ℝ ↦ ofR(Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))) (vR(Ici 0)) :=
  (((continuousOn_const.add ((hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0)
    le_rfl).pow 2)).sqrt).aemeasurable measurableSet_Ici).ennreal_ofReal

private lemma aem_circ_graphMk {g : ℝ → ℝ} (hg : CD1(g)) : AEMeasurable (fun x : ℝ ↦ (x, g x))
    ((vR(Ici 0)).withDensity fun x ↦ ofR(Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))) :=
  ((continuousOn_id.prodMk hg.continuousOn).aemeasurable measurableSet_Ici).mono_ac
    (withDensity_absolutelyContinuous _ _)

private lemma aem_fst_graphArc {g w : ℝ → ℝ} (hg : CD1(g)) (hw : AEMeasurable w (vR(Ici 0))) :
    AEMeasurable (fun p : ℝ × ℝ ↦ w p.1) (graphArcMeasure g) := by
  set ν := (vR(Ici 0)).withDensity fun x ↦ ofR(Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))
  have hfst : Measure.map Prod.fst (graphArcMeasure g) = ν := by
    rw [graphArcMeasure_def, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (aem_circ_graphMk hg)]; change Measure.map id ν = ν; exact Measure.map_id
  have hw_ν := hw.mono_ac (withDensity_absolutelyContinuous _ _ : ν ≪ vR(Ici 0))
  have hmk : w =ᵐ[Measure.map Prod.fst (graphArcMeasure g)] hw_ν.mk w := by
    rw [hfst]; exact hw_ν.ae_eq_mk
  exact (hw_ν.measurable_mk.comp measurable_fst).aemeasurable.congr
    ((ae_of_ae_map measurable_fst.aemeasurable hmk).mono fun _ h ↦ h.symm)

private lemma aem_fst_circ {g w : ℝ → ℝ} (hg : CD1(g)) (hw : AEMeasurable w (vR(Ici 0))) :
    AEMeasurable (fun p : ℝ × ℝ ↦ w p.1) (circularGraphArcMeasure g) :=
  (aem_fst_graphArc hg hw).mono_ac (withDensity_absolutelyContinuous _ _)

private lemma coneWrho_nonneg {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x) {τ ρ_inf : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ_inf)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ coneWrho τ ρ_inf f x := by
  rcases eq_or_lt_of_le hx with rfl | hxp; · simp [coneWrho_def]
  rw [coneWrho_def, ite_eq_right (not_le.mpr hxp)]
  exact div_nonneg (mul_nonneg (mul_nonneg hτ hρ)
    (pow_nonneg (b_nonneg hf hf0 (fun _ ht ↦ (hp _ ht).le) hx) 3))
    (mul_pos (by norm_num) (coneM_pos hf hf0 hp τ hxp)).le

private lemma aem_cWrho (τ ρ_inf : ℝ) {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x) :
    AEMeasurable (coneWrho τ ρ_inf f) (vR(Ici 0)) :=
  (continuousOn_coneWrho hf hf0 hp τ ρ_inf).aemeasurable measurableSet_Ici

private lemma aem_cScaledWt (τ ρ_inf : ℝ) {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x) :
    AEMeasurable (fun x : ℝ ↦ (coneWrho τ ρ_inf f x / ρ_inf) * τ * sW(τ,f,x) / sH(f,x))
      (vR(Ici 0)) := by
  have hS : AEMeasurable (bSl f) (vR(Ici 0)) := (cSl hf).aemeasurable measurableSet_Ici
  exact ((((aem_cWrho τ ρ_inf hf hf0 hp).div_const ρ_inf).mul_const τ).mul
    (((hS.pow_const 2).const_mul (τ ^ 2)).const_add 1).sqrt).div
    ((hS.pow_const 2).const_add 1).sqrt

private lemma aem_cInd {g : ℝ → ℝ} (hg : C0(g)) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    {w : ℝ → ℝ≥0∞} (hw : AEMeasurable w (vR(Ici 0))) :
    AEMeasurable (fun x : ℝ ↦ ind(s, fun p : ℝ × ℝ ↦ w p.1, (x, g x))) (vR(Ici 0)) := by
  refine (hw.indicator (hs.preimage (continuous_id.prodMk (hg.comp_continuous
    (continuous_id.max continuous_const) fun t ↦ le_max_right t 0)).measurable)).congr
    ((ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ ?_)
  by_cases h : (x, g x) ∈ s <;> simp [max_eq_left (mem_Ici.mp hx), h]

/-- `coneSimilarityRefMeasureCyl f` is finite on compact subsets of $\mathbb{R}^2$. -/
theorem isFiniteMeasureOnCompacts_coneSimilarityRefMeasureCyl {f : ℝ → ℝ} (hf : CD1(f)) :
    IsFiniteMeasureOnCompacts (coneSimilarityRefMeasureCyl f) := by
  have _ := isFiniteMeasureOnCompacts_circularGraphArcMeasure hf
  refine ⟨fun _ hK ↦ ?_⟩
  rw [coneSimilarityRefMeasureCyl_def, add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩

/-- Exact pushforward decomposition of the rescaled cylindrical mass measure
`coneScaledVarrho τ ρ_inf f`. -/
theorem coneScaledVarrho_eq {τ ρ_inf : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ_inf) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) :
    coneScaledVarrho τ ρ_inf f = ofR(τ ^ 2) • circularLebesgue.restrict (sDom(f)) +
      (circularGraphArcMeasure f).withDensity fun p ↦
        ofR((coneWrho τ ρ_inf f p.1 / ρ_inf) * τ * sW(τ,f,p.1) / sH(f,p.1)) := by
  have hρi : 0 ≤ ρ_inf⁻¹ := inv_nonneg.mpr hρ.le
  have hg := contDiffOn_const_mul_Ici hf τ
  have hf_nn : ∀ x ≥ 0, 0 ≤ f x := fun _ hx ↦ b_nonneg hf hf0 (fun _ ht ↦ (hp _ ht).le) hx
  have hsp : ofR(ρ_inf⁻¹) • coneEulerVarrho τ ρ_inf f = circularLebesgue.restrict (cDom(τ,f)) +
      ofR(ρ_inf⁻¹) • nonnegCircularGraphDirac (fun x ↦ τ * f x) (coneWrho τ ρ_inf f) := by
    rw [coneEulerVarrho_def, smul_add, smul_smul, ← ENNReal.ofReal_mul hρi, inv_mul_cancel₀ hρ.ne',
      ENNReal.ofReal_one, one_smul]
  rw [coneScaledVarrho_def, hsp, Measure.map_add _ _ (m_cScale τ),
    map_coneScaleMapCyl_dom hτ hf.continuousOn hf_nn]
  congr 1; ext s hs; have hS := m_cScale τ
  have hw1 := (aem_fst_graphArc hg (aem_cWrho τ ρ_inf hf hf0 hp)).ennreal_ofReal
  have hw2 := (aem_fst_graphArc hf (aem_cScaledWt τ ρ_inf hf hf0 hp)).ennreal_ofReal
  have hsnd : AEMeasurable (fun p : ℝ × ℝ ↦ ofR(p.2)) (graphArcMeasure (fun x ↦ τ * f x)) :=
    continuous_snd.measurable.ennreal_ofReal.aemeasurable
  have hsnd0 : AEMeasurable (fun p : ℝ × ℝ ↦ ofR(p.2)) (graphArcMeasure f) :=
    continuous_snd.measurable.ennreal_ofReal.aemeasurable
  rw [Measure.map_apply hS hs, smul_apply, nonnegCircularGraphDirac_def,
    withDensity_apply _ (hs.preimage hS), ← lintegral_indicator (hs.preimage hS),
    circularGraphArcMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hsnd
      (hw1.indicator (hs.preimage hS)),
    graphArcMeasure_def, lintegral_map'
      (hsnd.mul (hw1.indicator (hs.preimage hS))) (aem_circ_graphMk hg),
    withDensity_apply _ hs, ← lintegral_indicator hs, circularGraphArcMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hsnd0 (hw2.indicator hs), graphArcMeasure_def,
    lintegral_map' (hsnd0.mul (hw2.indicator hs)) (aem_circ_graphMk hf)]
  have hpre (x : ℝ) : ind(coneScaleMapCyl τ ⁻¹' s, fun p : ℝ × ℝ ↦ ofR(coneWrho τ ρ_inf f p.1),
      (x, τ * f x)) = ind(s, fun p : ℝ × ℝ ↦ ofR(coneWrho τ ρ_inf f p.1), (x, f x)) := by
    have hm : (x, τ * f x) ∈ coneScaleMapCyl τ ⁻¹' s ↔ (x, f x) ∈ s := by
      simp [coneScaleMapCyl_def, mul_div_cancel_left₀ _ hτ.ne']
    by_cases h : (x, f x) ∈ s <;> simp [hm, h]
  simp only [Pi.mul_apply, hpre]
  have hi1 : AEMeasurable (fun x : ℝ ↦ ofR(τ * f x)) (vR(Ici 0)) :=
    ((continuousOn_const.mul hf.continuousOn :
      ContinuousOn (fun x ↦ τ * f x) (Ici 0)).aemeasurable measurableSet_Ici).ennreal_ofReal
  have hi2 := (hf.continuousOn.aemeasurable measurableSet_Ici (μ := volume)).ennreal_ofReal
  have hwi1 := aem_cInd hf.continuousOn hs (aem_cWrho τ ρ_inf hf hf0 hp).ennreal_ofReal
  have hwi2 := aem_cInd hf.continuousOn hs (aem_cScaledWt τ ρ_inf hf hf0 hp).ennreal_ofReal
  have hm1 : AEMeasurable (fun x : ℝ ↦ ofR(τ * f x) *
      ind(s, fun p : ℝ × ℝ ↦ ofR(coneWrho τ ρ_inf f p.1), (x, f x))) (vR(Ici 0)) :=
    hi1.mul hwi1
  have hm2 : AEMeasurable (fun x : ℝ ↦ ofR(f x) *
      ind(s, fun p : ℝ × ℝ ↦ ofR((coneWrho τ ρ_inf f p.1 / ρ_inf) * τ * sW(τ,f,p.1) /
        sH(f,p.1)), (x, f x))) (vR(Ici 0)) := hi2.mul hwi2
  rw [lintegral_withDensity_eq_lintegral_mul₀ (aem_circ_arc hg) hm1,
    lintegral_withDensity_eq_lintegral_mul₀ (aem_circ_arc hf) hm2, smul_eq_mul,
    ← lintegral_const_mul'' _ ((aem_circ_arc hg).mul hm1)]
  refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
  by_cases hmem : (x, f x) ∈ s
  · simp only [Pi.mul_apply, indicator_of_mem hmem]
    rw [derivWithin_const_mul_Ici hf τ hx, ← bSlope_def]
    have hs1 := Real.sqrt_nonneg (1 + bSl f x ^ 2)
    have hst := Real.sqrt_nonneg (1 + (τ * bSl f x) ^ 2)
    rw [← ENNReal.ofReal_mul (mul_nonneg hτ.le (hf_nn x hx)), ← ENNReal.ofReal_mul hst,
      ← ENNReal.ofReal_mul hρi, ← ENNReal.ofReal_mul (hf_nn x hx), ← ENNReal.ofReal_mul hs1]
    congr 1; rw [mul_pow]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl f x ^ 2)).ne']
  · simp [indicator_of_notMem hmem]

/-- Corrected integral identity (`\label{3.70}`) for `coneScaledVarrho` against compactly
supported continuous test functions: both bulk and surface parts carry the $\tau^2$ factor. -/
theorem integral_coneScaledVarrho {τ ρ_inf : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ_inf) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) {φ : ℝ × ℝ → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ p, φ p ∂coneScaledVarrho τ ρ_inf f = τ ^ 2 * ((∫ p in sDom(f), p.2 * φ p) +
      ∫ x in Ici (0 : ℝ), f x * (coneWrho τ ρ_inf f x / (τ * ρ_inf)) * φ (x, f x) *
        sW(τ,f,x)) := by
  let w : ℝ → ℝ := fun x ↦ (coneWrho τ ρ_inf f x / ρ_inf) * τ * sW(τ,f,x) / sH(f,x)
  have hw_li : LocallyIntegrableOn w (Ici 0) volume := by
    have hc : C0(fun x ↦ (coneWrho τ ρ_inf f x / ρ_inf) * τ * sW(τ,f,x)) :=
      (((continuousOn_coneWrho hf hf0 hp τ ρ_inf).div_const ρ_inf).mul_const τ).mul
        (cSq hf τ).sqrt
    exact (hc.div ((continuousOn_const.add ((cSl hf).fun_pow 2)).sqrt) fun _ _ ↦
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos
        (sq_nonneg _))).ne').locallyIntegrableOn measurableSet_Ici
  have hw_nn : ∀ x ≥ 0, 0 ≤ w x := fun x hx ↦ div_nonneg (mul_nonneg (mul_nonneg (div_nonneg
    (coneWrho_nonneg hf hf0 hp hτ.le hρ.le hx) hρ.le) hτ.le) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  have hf_nn : ∀ x ≥ 0, 0 ≤ f x := fun _ hx ↦ b_nonneg hf hf0 (fun _ ht ↦ (hp _ ht).le) hx
  have _ : IsFiniteMeasureOnCompacts (ofR(τ ^ 2) • circularLebesgue.restrict (sDom(f))) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have _ := isFiniteMeasureOnCompacts_nonnegCircularGraphDirac hf hw_li
  have hint_dom : ∫ p in sDom(f), φ p ∂circularLebesgue = ∫ p in sDom(f), p.2 * φ p :=
    integral_circularLebesgue_epigraph hf.continuousOn hf_nn φ
  rw [coneScaledVarrho_eq hτ hρ hf hf0 hp, ← nonnegCircularGraphDirac_def f w,
    integral_add_measure (hφ.integrable_of_hasCompactSupport hφc)
      (hφ.integrable_of_hasCompactSupport hφc),
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg τ), smul_eq_mul, hint_dom,
    integral_nonnegCircularGraphDirac hf hf_nn hw_li hw_nn hφ hφc, mul_add]
  congr 1; rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
  dsimp only [w]; rw [← bSlope_def]
  field_simp [hτ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl f x ^ 2)).ne']

/-! ### 2. Cylindrical pointwise convergence and Radon–Nikodym $\tau^2$-asymptotics -/

private lemma ii_Ici {g : ℝ → ℝ} (hg : C0(g)) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable g volume 0 x := (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx

private lemma sW_pos (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : 0 < sW(τ,f,x) :=
  Real.sqrt_pos.mpr (by positivity)
private lemma sH_pos (f : ℝ → ℝ) (x : ℝ) : 0 < sH(f,x) := Real.sqrt_pos.mpr (by positivity)
private lemma sW_ge1 (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : 1 ≤ sW(τ,f,x) :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

private lemma tendsto_q_sq (s : ℝ) : Tendsto (fun τ : ℝ ↦ 1 + τ ^ 2 * s ^ 2) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((continuous_const.fun_add ((continuous_pow 2).mul_const (s ^ 2))).tendsto
    0).mono_left nhdsWithin_le_nhds

private lemma tendsto_sqrt_sq (s : ℝ) :
    Tendsto (fun τ ↦ Real.sqrt (1 + τ ^ 2 * s ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  simpa only [Function.comp_def, Real.sqrt_one] using
    (Real.continuous_sqrt.tendsto 1).comp (tendsto_q_sq s)

private lemma f_sq_half_eq_int {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    f x ^ 2 / 2 = ∫ t in (0 : ℝ)..x, f t * bSl f t := by
  have hc : C0(fun t ↦ f t * bSl f t) := hf.continuousOn.mul (cSl hf)
  have hd : ∀ t ∈ Ioo 0 x, HasDerivWithinAt (fun s : ℝ ↦ f s ^ 2 / 2) (f t * bSl f t) (Ioi t) t :=
    fun t ht ↦ (((((hf.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt.fun_pow 2).div_const
      2).congr_deriv (by rw [← bSlope_def]; ring)).mono (Ioi_subset_Ici_iff.mpr ht.1.le))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
    (((hf.continuousOn.fun_pow 2).div_const 2).mono Icc_subset_Ici_self) hd (ii_Ici hc hx)
  rw [hf0, zero_pow two_ne_zero, zero_div, sub_zero] at hftc; exact hftc.symm

private lemma tendsto_coneM {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun τ ↦ coneM τ f x) (𝓝[>] 0) (𝓝 (f x ^ 2 / 2)) := by
  rw [f_sq_half_eq_int hf hf0 hx]
  have hc : C0(fun t ↦ f t * bSl f t) := hf.continuousOn.mul (cSl hf)
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun τ t ↦ f t * bSl f t / sW(τ,f,t)) (fun t ↦ |f t * bSl f t|)
    (Eventually.of_forall fun τ ↦ ((hc.div (cSq hf τ).sqrt fun _ _ ↦
      (sW_pos τ f _).ne').mono (uIoc_subset_uIcc.trans (uIcc_of_le hx ▸
        Icc_subset_Ici_self))).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun τ ↦ Eventually.of_forall fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sW_pos τ f t)]
      exact div_le_self (abs_nonneg _) (sW_ge1 τ f t))
    (ii_Ici hc.abs hx) (Eventually.of_forall fun t _ ↦ by
      simpa only [Pi.div_def, div_one] using
        (tendsto_const_nhds (x := f t * bSl f t)).div (tendsto_sqrt_sq (bSl f t)) one_ne_zero)

private lemma tendsto_sub_coneM_div_sq {f : ℝ → ℝ} (hf : CD2(f)) (hf0 : f 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun τ ↦ (f x ^ 2 / 2 - coneM τ f x) / τ ^ 2) (𝓝[>] 0)
      (𝓝 (f x ^ 2 * bSl f x ^ 2 / 4 - coneHSDIntegral f x / 2)) := by
  have hf1 := of21(hf); have hcf := hf1.continuousOn; have hcb := cSl hf1
  have hibp : ∫ t in (0 : ℝ)..x, f t * bSl f t ^ 3 / 2 =
      f x ^ 2 * bSl f x ^ 2 / 4 - coneHSDIntegral f x / 2 := by
    have hc1 : C0(fun t ↦ f t * bSl f t ^ 3 / 2) := (hcf.mul (hcb.fun_pow 3)).div_const 2
    have hc2 : C0(fun t ↦ f t ^ 2 * bSl f t * bCurv f t / 2) :=
      (((hcf.fun_pow 2).mul hcb).mul (continuousOn_bCurv hf)).div_const 2
    have hGc : C0(fun t ↦ f t ^ 2 * bSl f t ^ 2 / 4) :=
      ((hcf.fun_pow 2).mul (hcb.fun_pow 2)).div_const 4
    have hd : ∀ t ∈ Ioo 0 x, HasDerivWithinAt (fun s ↦ f s ^ 2 * bSl f s ^ 2 / 4)
        ((fun t ↦ f t * bSl f t ^ 3 / 2 + f t ^ 2 * bSl f t * bCurv f t / 2) t) (Ioi t) t :=
      fun t ht ↦ ((((((hf1.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt.fun_pow
        2).mul ((hasDerivWithinAt_bSlope hf ht.1.le).pow 2)).div_const 4).mono
        (Ioi_subset_Ici_iff.mpr ht.1.le)).congr_deriv (by
          simp only [Pi.pow_apply]; rw [bSlope_def]; ring))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
      (hGc.mono Icc_subset_Ici_self) hd ((ii_Ici hc1 hx).add (ii_Ici hc2 hx))
    have hdiv2 : ∫ t in (0 : ℝ)..x, f t ^ 2 * bSl f t * bCurv f t / 2 =
        coneHSDIntegral f x / 2 := by
      rw [coneHSDIntegral_def, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_add (ii_Ici hc1 hx) (ii_Ici hc2 hx), hf0, zero_pow two_ne_zero,
      zero_mul, zero_div, sub_zero, hdiv2] at hftc
    exact eq_sub_of_add_eq hftc
  let F : ℝ → ℝ → ℝ := fun τ t ↦ f t * bSl f t ^ 3 / (sW(τ,f,t) * (1 + sW(τ,f,t)))
  have heq : (fun τ ↦ (f x ^ 2 / 2 - coneM τ f x) / τ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun τ ↦ ∫ t in (0 : ℝ)..x, F τ t :=
    eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
      have hc0 : IntervalIntegrable (fun t ↦ f t * bSl f t) volume 0 x :=
        ii_Ici (hcf.mul hcb) hx
      have hcw : IntervalIntegrable (fun t ↦ f t * bSl f t / sW(τ,f,t)) volume 0 x :=
        ii_Ici ((hcf.mul hcb).div (cSq hf1 τ).sqrt fun _ _ ↦ (sW_pos τ f _).ne') hx
      dsimp only; rw [f_sq_half_eq_int hf1 hf0 hx, coneM_def,
        ← intervalIntegral.integral_sub hc0 hcw, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hs := sW_pos τ f t; have h1s : 1 + sW(τ,f,t) ≠ 0 := by linarith
      dsimp only [F]
      calc (f t * bSl f t - f t * bSl f t / sW(τ,f,t)) / τ ^ 2
          = f t * bSl f t * (sW(τ,f,t) ^ 2 - 1) / (τ ^ 2 * sW(τ,f,t) * (1 + sW(τ,f,t))) := by
            field_simp [hτ.ne', hs.ne', h1s]; ring
        _ = f t * bSl f t ^ 3 / (sW(τ,f,t) * (1 + sW(τ,f,t))) := by
            rw [Real.sq_sqrt (by positivity)]; field_simp [hτ.ne', hs.ne', h1s]; ring
  rw [← hibp]; refine Tendsto.congr' heq.symm <|
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := F) (fun t ↦ |f t * bSl f t ^ 3| / 2) (Eventually.of_forall fun τ ↦ by
        have hsq := (cSq hf1 τ).sqrt
        exact ((((hcf.mul (hcb.fun_pow 3)).div (hsq.mul (continuousOn_const.fun_add hsq)) fun t _ ↦
          mul_ne_zero (sW_pos τ f t).ne' (by linarith [Real.sqrt_nonneg (qW(τ,f,t))])).mono
          (uIoc_subset_uIcc.trans (uIcc_of_le hx ▸ Icc_subset_Ici_self))).aestronglyMeasurable
          measurableSet_uIoc))
      (Eventually.of_forall fun τ ↦ Eventually.of_forall fun t _ ↦ by
        have hs1 := sW_ge1 τ f t; have hden : 0 < sW(τ,f,t) * (1 + sW(τ,f,t)) := by positivity
        rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_div, abs_of_pos hden]
        exact div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_two (by nlinarith))
      (ii_Ici (((hcf.mul (hcb.fun_pow 3)).abs).div_const 2) hx) (Eventually.of_forall fun t _ ↦ by
        simpa [F, Pi.div_def, show (1 : ℝ) + 1 = 2 by norm_num] using
          (tendsto_const_nhds (x := f t * bSl f t ^ 3)).div ((tendsto_sqrt_sq (bSl f t)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_sqrt_sq (bSl f t)))) (by norm_num))

private lemma mem_cDom_inv {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sDom(f)) :
    (p.1, τ * p.2) ∈ cDom(τ,f) :=
  ⟨(mem_coneScaledDomainCyl.mp hp).1, mul_lt_mul_of_pos_left (mem_coneScaledDomainCyl.mp hp).2 hτ⟩

private lemma mem_cBdy_inv {τ : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sBdy(f)) :
    (p.1, τ * p.2) ∈ cBdy(τ,f) :=
  ⟨(mem_coneScaledBoundaryCyl.mp hp).1, by rw [(mem_coneScaledBoundaryCyl.mp hp).2]⟩

private lemma notMem_cBdy_inv {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sDom(f)) :
    (p.1, τ * p.2) ∉ cBdy(τ,f) :=
  disjoint_left.mp (disjoint_epigraphDomain_epigraphBoundary _) (mem_cDom_inv hτ hp)

private lemma not_sDomCyl_of_sBdy {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sBdy(f)) : p ∉ sDom(f) :=
  disjoint_right.mp (disjoint_epigraphDomain_epigraphBoundary f) hp

private lemma not_sBdyCyl_of_sDom {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sDom(f)) : p ∉ sBdy(f) :=
  disjoint_left.mp (disjoint_epigraphDomain_epigraphBoundary f) hp

private lemma tendsto_scaled_domain {g : ℝ → ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ∀ τ > 0, g τ p = 0) (hh : h p = 0) :
    Tendsto (fun τ ↦ g τ p) (𝓝[>] 0) (𝓝 (h p)) := by
  rw [hh]; exact tendsto_const_nhds.congr' <|
    eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ (hg τ hτ).symm

/-- On $\Omega'_{as}$, `coneScaledU` vanishes identically for all $\tau > 0$. -/
theorem coneScaledU_eq_zero_of_mem_domain {τ u_inf : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ sDom(f)) : coneScaledU τ u_inf f p = 0 := by
  rw [coneScaledU_def, coneEulerU_def, indicator_of_mem (mem_cDom_inv hτ hp),
    indicator_of_notMem (notMem_cBdy_inv hτ hp), add_zero, sub_self, zero_div]

/-- On $\Omega'_{as}$, `coneScaledV` vanishes identically for all $\tau > 0$. -/
theorem coneScaledV_eq_zero_of_mem_domain {τ u_inf : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ sDom(f)) : coneScaledV τ u_inf f p = 0 := by
  rw [coneScaledV_def, coneEulerV_def, indicator_of_notMem (notMem_cBdy_inv hτ hp), zero_div]

/-- Pointwise convergence $\bar{u}^{(\tau)}(p) \to \bar{u}(p)$ on $\Omega'_{as} \cup \Gamma'_{as}$
(`\label{3.65}`–`\label{3.66}`). -/
theorem tendsto_coneScaledU_of_mem {f : ℝ → ℝ} (hf : CD2(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x) {u_inf : ℝ} (hu : u_inf ≠ 0) {p : ℝ × ℝ}
    (hdom : p ∈ sDom(f) ∪ sBdy(f)) :
    Tendsto (fun τ ↦ coneScaledU τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDU f p)) := by
  rcases hdom with hΩ | hΓ
  · exact tendsto_scaled_domain (fun _ hτ ↦ coneScaledU_eq_zero_of_mem_domain hτ hΩ)
      (by rw [coneHSDU_def, indicator_of_notMem (not_sBdyCyl_of_sDom hΩ)])
  rcases eq_or_lt_of_le (mem_coneScaledBoundaryCyl.mp hΓ).1 with hx0 | hxp
  · have heq : (fun τ ↦ coneScaledU τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
        -(bSl f 0 ^ 2) / qW(τ,f,0) :=
      eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
        have hpb := mem_cBdy_inv (τ := τ) hΓ
        have hnd : (p.1, τ * p.2) ∉ cDom(τ,f) :=
          disjoint_right.mp (disjoint_epigraphDomain_epigraphBoundary _) hpb
        dsimp only; rw [coneScaledU_def, coneEulerU_def, indicator_of_notMem hnd,
          indicator_of_mem hpb, zero_add, ← hx0, coneBoundaryU_def, ite_eq_left le_rfl]
        field_simp [hu, hτ.ne', (by positivity : qW(τ,f,0) ≠ 0)]; ring
    have hlim : Tendsto (fun τ ↦ -(bSl f 0 ^ 2) / qW(τ,f,0)) (𝓝[>] 0) (𝓝 (coneHSDU f p)) := by
      simpa [Pi.div_def, coneHSDU_def, indicator_of_mem hΓ, ← hx0, coneHSDBoundaryU_def] using
        (tendsto_const_nhds (x := -(bSl f 0 ^ 2))).div (tendsto_q_sq (bSl f 0)) one_ne_zero
    exact hlim.congr' heq.symm
  · have hfx := b_pos of21(hf) hf0 hp hxp
    have heq : (fun τ ↦ coneScaledU τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
        (1 / (f p.1 ^ 2 * sW(τ,f,p.1))) *
          (-2 * ((f p.1 ^ 2 / 2 - coneM τ f p.1) / τ ^ 2) -
            f p.1 ^ 2 * (bSl f p.1 ^ 2 / (1 + sW(τ,f,p.1)))) :=
      eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
        have hpb := mem_cBdy_inv (τ := τ) hΓ
        have hnd : (p.1, τ * p.2) ∉ cDom(τ,f) :=
          disjoint_right.mp (disjoint_epigraphDomain_epigraphBoundary _) hpb
        dsimp only; rw [coneScaledU_def, coneEulerU_def, indicator_of_notMem hnd,
          indicator_of_mem hpb, zero_add, coneBoundaryU_def, ite_eq_right (not_le.mpr hxp)]
        field_simp [hu, hτ.ne', hfx.ne', (sW_pos τ f p.1).ne',
          (by linarith [sW_pos τ f p.1] : 1 + sW(τ,f,p.1) ≠ 0)]
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ qW(τ,f,p.1))]
    have hfac : Tendsto (fun τ ↦ 1 / (f p.1 ^ 2 * sW(τ,f,p.1))) (𝓝[>] 0) (𝓝 (1 / f p.1 ^ 2)) := by
      simpa only [Pi.div_def, mul_one] using (tendsto_const_nhds (x := (1 : ℝ))).div
        (tendsto_const_nhds.mul (tendsto_sqrt_sq (bSl f p.1)))
        (mul_ne_zero (pow_ne_zero 2 hfx.ne') one_ne_zero)
    have hsq : Tendsto (fun τ ↦ f p.1 ^ 2 * (bSl f p.1 ^ 2 / (1 + sW(τ,f,p.1))))
        (𝓝[>] 0) (𝓝 (f p.1 ^ 2 * (bSl f p.1 ^ 2 / 2))) := tendsto_const_nhds.mul <| by
      simpa only [Pi.div_def, show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds
        (x := bSl f p.1 ^ 2)).div ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_sqrt_sq (bSl f p.1))) (by norm_num)
    have hlim := hfac.mul (((tendsto_const_nhds (x := (-2 : ℝ))).mul
      (tendsto_sub_coneM_div_sq hf hf0 hxp.le)).sub hsq)
    have hval : (1 / f p.1 ^ 2) *
        (-2 * (f p.1 ^ 2 * bSl f p.1 ^ 2 / 4 - coneHSDIntegral f p.1 / 2) -
          f p.1 ^ 2 * (bSl f p.1 ^ 2 / 2)) = coneHSDU f p := by
      rw [coneHSDU_def, indicator_of_mem hΓ, coneHSDBoundaryU_def, ite_eq_right (not_le.mpr hxp)]
      field_simp [hfx.ne']; ring
    exact (hval ▸ hlim).congr' heq.symm

/-- Pointwise convergence $\bar{v}^{(\tau)}(p) \to \bar{v}(p)$ on $\Omega'_{as} \cup \Gamma'_{as}$
(`\label{3.67}`). -/
theorem tendsto_coneScaledV_of_mem {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x) {u_inf : ℝ} (hu : u_inf ≠ 0) {p : ℝ × ℝ}
    (hdom : p ∈ sDom(f) ∪ sBdy(f)) :
    Tendsto (fun τ ↦ coneScaledV τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDV f p)) := by
  rcases hdom with hΩ | hΓ
  · exact tendsto_scaled_domain (fun _ hτ ↦ coneScaledV_eq_zero_of_mem_domain hτ hΩ)
      (by rw [coneHSDV_def, indicator_of_notMem (not_sBdyCyl_of_sDom hΩ)])
  rcases eq_or_lt_of_le (mem_coneScaledBoundaryCyl.mp hΓ).1 with hx0 | hxp
  · have heq : (fun τ ↦ coneScaledV τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
        bSl f 0 / qW(τ,f,0) := eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
      dsimp only; rw [coneScaledV_def, coneEulerV_def,
        indicator_of_mem (mem_cBdy_inv (τ := τ) hΓ), ← hx0, coneBoundaryV_def, coneBoundaryU_def,
        ite_eq_left le_rfl]
      field_simp [hu, hτ.ne', (by positivity : qW(τ,f,0) ≠ 0)]
    have hlim : Tendsto (fun τ ↦ bSl f 0 / qW(τ,f,0)) (𝓝[>] 0) (𝓝 (coneHSDV f p)) := by
      simpa [Pi.div_def, coneHSDV_def, indicator_of_mem hΓ, ← hx0] using
        (tendsto_const_nhds (x := bSl f 0)).div (tendsto_q_sq (bSl f 0)) one_ne_zero
    exact hlim.congr' heq.symm
  · have hfx := b_pos hf hf0 hp hxp
    have heq : (fun τ ↦ coneScaledV τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
        2 * bSl f p.1 * coneM τ f p.1 / (f p.1 ^ 2 * sW(τ,f,p.1)) :=
      eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
        dsimp only; rw [coneScaledV_def, coneEulerV_def,
          indicator_of_mem (mem_cBdy_inv (τ := τ) hΓ), coneBoundaryV_def, coneBoundaryU_def,
          ite_eq_right (not_le.mpr hxp)]
        field_simp [hu, hτ.ne', hfx.ne', (sW_pos τ f p.1).ne']
    have hlim : Tendsto (fun τ ↦ 2 * bSl f p.1 * coneM τ f p.1 / (f p.1 ^ 2 * sW(τ,f,p.1)))
        (𝓝[>] 0) (𝓝 (2 * bSl f p.1 * (f p.1 ^ 2 / 2) / (f p.1 ^ 2 * 1))) := by
      simpa only [Pi.div_def] using ((tendsto_const_nhds (x := 2 * bSl f p.1)).mul
        (tendsto_coneM hf hf0 hxp.le)).div ((tendsto_const_nhds (x := f p.1 ^ 2)).mul
          (tendsto_sqrt_sq (bSl f p.1))) (mul_ne_zero (pow_ne_zero 2 hfx.ne') one_ne_zero)
    have hval : 2 * bSl f p.1 * (f p.1 ^ 2 / 2) / (f p.1 ^ 2 * 1) = coneHSDV f p := by
      rw [coneHSDV_def, indicator_of_mem hΓ]; field_simp [hfx.ne']
    exact (hval ▸ hlim).congr' heq.symm

/-- On $\Omega'_{as} \cup \Gamma'_{as}$, `coneScaledE` equals `coneHSDE` identically
(`\label{3.69}`). -/
theorem coneScaledE_eq {γ K τ u_inf : ℝ} (hγ1 : γ ≠ 1) (hK : K ≠ 0) (hτ : 0 < τ) (hu : u_inf ≠ 0)
    {f : ℝ → ℝ} {p : ℝ × ℝ} (hdom : p ∈ sDom(f) ∪ sBdy(f)) :
    coneScaledE γ K τ u_inf f p = coneHSDE γ K f p := by
  have hdw : (p.1, τ * p.2) ∈ cDom(τ,f) ∪ cBdy(τ,f) :=
    hdom.imp (mem_cDom_inv hτ) (mem_cBdy_inv (τ := τ))
  rw [coneScaledE_def, coneEulerE_def, indicator_of_mem hdw, coneHSDE_def,
    indicator_of_mem hdom, scaledOncomingEnthalpy_eq hγ1 hK hτ.ne' hu]

/-- Convergence $\bar{E}^{(\tau)}(p) \to \bar{E}(p)$ on $\Omega'_{as} \cup \Gamma'_{as}$. -/
theorem tendsto_coneScaledE {γ K u_inf : ℝ} (hγ1 : γ ≠ 1) (hK : K ≠ 0) (hu : u_inf ≠ 0)
    {f : ℝ → ℝ} {p : ℝ × ℝ} (hdom : p ∈ sDom(f) ∪ sBdy(f)) :
    Tendsto (fun τ ↦ coneScaledE γ K τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDE γ K f p)) :=
  tendsto_const_nhds.congr' <| eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦
    (coneScaledE_eq hγ1 hK hτ hu hdom).symm

/-- Pointwise convergence $w_p^{(\tau)}(\bar{x}) \to \bar{w}_p(\bar{x})$ for all $\bar{x} \ge 0$
(`\label{eq418}_6`). -/
theorem tendsto_coneScaledWallPressure {γ K ρ_inf u_inf : ℝ} (hγ : γ ≠ 0) (hK : K ≠ 0)
    (hρ : ρ_inf ≠ 0) (hu : u_inf ≠ 0) {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun τ ↦ coneScaledWallPressure γ K τ ρ_inf u_inf f x) (𝓝[>] 0)
      (𝓝 (coneHSDWallPressure γ K f x)) := by
  rcases eq_or_lt_of_le hx with rfl | hxp
  · have heq : (fun τ ↦ coneScaledWallPressure γ K τ ρ_inf u_inf f 0) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
        scaledOncomingPressure γ K + bSl f 0 ^ 2 / qW(τ,f,0) :=
      eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
        dsimp only; rw [coneScaledWallPressure_def, coneWallPressure_def, ite_eq_left le_rfl,
          gamma_mul_oncomingPressure_mul_sq hγ hK, oncomingPressure_def, scaledOncomingPressure_def]
        field_simp [hγ, hK, hτ.ne', hρ, hu, (by positivity : qW(τ,f,0) ≠ 0)]
    have hlim : Tendsto (fun τ ↦ scaledOncomingPressure γ K + bSl f 0 ^ 2 / qW(τ,f,0)) (𝓝[>] 0)
        (𝓝 (coneHSDWallPressure γ K f 0)) := by
      simpa [Pi.div_def, coneHSDWallPressure_def, hf0] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := bSl f 0 ^ 2)).div (tendsto_q_sq (bSl f 0)) one_ne_zero)
    exact hlim.congr' heq.symm
  · have hfx := b_pos hf hf0 hp hxp
    have heq : (fun τ ↦ coneScaledWallPressure γ K τ ρ_inf u_inf f x) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
        scaledOncomingPressure γ K +
          (bCurv f x * coneM τ f x + sW(τ,f,x) * f x * bSl f x ^ 2) /
            (f x * (qW(τ,f,x) * sW(τ,f,x))) :=
      eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
        have hq : 0 < qW(τ,f,x) := by positivity
        dsimp only; rw [coneScaledWallPressure_def, coneWallPressure_def,
          ite_eq_right (not_le.mpr hxp), gamma_mul_oncomingPressure_mul_sq hγ hK,
          rpow_three_halves hq, oncomingPressure_def, scaledOncomingPressure_def]
        field_simp [hγ, hK, hτ.ne', hρ, hu, hq.ne', hfx.ne', (Real.sqrt_pos.mpr hq).ne']
    have hlim := (tendsto_const_nhds (x := scaledOncomingPressure γ K)).add <|
      (((tendsto_const_nhds (x := bCurv f x)).mul (tendsto_coneM hf hf0 hx)).add
        (((tendsto_sqrt_sq (bSl f x)).mul_const (f x)).mul_const (bSl f x ^ 2))).div
        ((tendsto_const_nhds (x := f x)).mul
          ((tendsto_q_sq (bSl f x)).mul (tendsto_sqrt_sq (bSl f x))))
        (mul_ne_zero hfx.ne' (mul_ne_zero one_ne_zero one_ne_zero))
    have hval : scaledOncomingPressure γ K +
        (bCurv f x * (f x ^ 2 / 2) + 1 * f x * bSl f x ^ 2) / (f x * (1 * 1)) =
        coneHSDWallPressure γ K f x := by
      rw [coneHSDWallPressure_def]; field_simp [hfx.ne']; ring
    exact (hval ▸ hlim).congr' heq.symm

private lemma aem_cyl_bdy_ind {f w : ℝ → ℝ} (hf : CD1(f)) (hw : AEMeasurable w (vR(Ici 0))) :
    AEMeasurable (sBdy(f).indicator (fun q : ℝ × ℝ ↦ w q.1))
      (coneSimilarityRefMeasureCyl f) := by
  have hnull : (circularLebesgue.restrict (sDom(f))) sBdy(f) = 0 := by
    rw [coneScaledDomainCyl_def, coneScaledBoundaryCyl_def,
      Measure.restrict_apply (measurableSet_epigraphBoundary hf.continuousOn),
      (disjoint_epigraphDomain_epigraphBoundary f).symm.inter_eq]; exact measure_empty
  exact ((aemeasurable_const (b := (0 : ℝ))).congr <| ae_iff.mpr <|
    measure_mono_null (fun p hp ↦ by by_contra h; exact hp (by simp [h])) hnull).add_measure
    ((aem_fst_circ hf hw).congr ((ae_mem_epigraphBoundary_circularGraphArcMeasure
      hf.continuousOn).mono fun p hp ↦
        (indicator_of_mem (show p ∈ sBdy(f) from hp) (fun q : ℝ × ℝ ↦ w q.1)).symm))

private lemma rnDeriv_cyl_ref {f w : ℝ → ℝ} (hf : CD1(f)) {c : ℝ} (hc : 0 ≤ c)
    (hw_m : AEMeasurable w (vR(Ici 0))) (hw_nn : ∀ x ≥ 0, 0 ≤ w x) :
    (fun p ↦ ((ofR(c) • circularLebesgue.restrict (sDom(f)) +
        (circularGraphArcMeasure f).withDensity fun p ↦ ofR(w p.1)).rnDeriv
      (coneSimilarityRefMeasureCyl f) p).toReal) =ᵐ[coneSimilarityRefMeasureCyl f]
      fun p ↦ ind(sBdy(f), fun q ↦ w q.1, p) + ind(sDom(f), fun _ ↦ c, p) := by
  let μ := coneSimilarityRefMeasureCyl f
  have hfi := isFiniteMeasureOnCompacts_coneSimilarityRefMeasureCyl hf
  let F : ℝ × ℝ → ℝ := fun p ↦ ind(sBdy(f), fun q ↦ w q.1, p) + ind(sDom(f), fun _ ↦ c, p)
  have hmΩ := measurableSet_epigraphDomain hf.continuousOn
  have hwd : ofR(c) • circularLebesgue.restrict (sDom(f)) +
      (circularGraphArcMeasure f).withDensity (fun p ↦ ofR(w p.1)) =
      μ.withDensity fun p ↦ ofR(F p) := by
    dsimp only [μ]; rw [coneSimilarityRefMeasureCyl_def, withDensity_add_measure]; congr 1
    · rw [← withDensity_const (ofR(c))]
      exact (withDensity_congr_ae ((ae_restrict_mem hmΩ).mono fun p hpΩ ↦ by
        dsimp only [F]
        rw [indicator_of_notMem (not_sBdyCyl_of_sDom hpΩ),
          indicator_of_mem (show p ∈ sDom(f) from hpΩ), zero_add])).symm
    · exact (withDensity_congr_ae ((ae_mem_epigraphBoundary_circularGraphArcMeasure
        hf.continuousOn).mono fun p hpΓ ↦ by
          simp [F, show p ∈ sBdy(f) from hpΓ, not_sDomCyl_of_sBdy hpΓ])).symm
  have hae : AEMeasurable (fun p ↦ ofR(F p)) μ :=
    ((aem_cyl_bdy_ind hf hw_m).add (measurable_const.aemeasurable.indicator hmΩ)).ennreal_ofReal
  filter_upwards [hwd ▸ Measure.rnDeriv_withDensity₀ μ hae] with p hrn
  rw [hrn]; refine ENNReal.toReal_ofReal (add_nonneg ?_ ?_)
  · by_cases hΓ : p ∈ sBdy(f)
    · rw [indicator_of_mem hΓ]; exact hw_nn p.1 (mem_coneScaledBoundaryCyl.mp hΓ).1
    · simp [hΓ]
  · by_cases hΩ : p ∈ sDom(f) <;> simp [hΩ, hc]

/-- Identification of $\mathrm{d}\bar{\varrho}^{(\tau)} / \mathrm{d}\mu_{cyl}$ with
`coneScaledDensityCyl τ ρ_inf f` $\mu_{cyl}$-a.e. -/
theorem rnDeriv_coneScaledVarrho {τ ρ_inf : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ_inf) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) :
    (fun p ↦ ((coneScaledVarrho τ ρ_inf f).rnDeriv (coneSimilarityRefMeasureCyl f) p).toReal) =ᵐ[
      coneSimilarityRefMeasureCyl f] coneScaledDensityCyl τ ρ_inf f := by
  have h := rnDeriv_cyl_ref (w := fun x ↦ (coneWrho τ ρ_inf f x / ρ_inf) * τ * sW(τ,f,x) /
      sH(f,x)) hf (sq_nonneg τ) (aem_cScaledWt τ ρ_inf hf hf0 hp) fun x hx ↦
    div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (coneWrho_nonneg hf hf0 hp hτ.le hρ.le hx)
      hρ.le) hτ.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← coneScaledVarrho_eq hτ hρ hf hf0 hp] at h
  exact h.trans (EventuallyEq.of_eq (funext fun _ ↦ (coneScaledDensityCyl_def _ _ _ _).symm))

/-- Identification of $\mathrm{d}\bar{\varrho} / \mathrm{d}\mu_{cyl}$ with
`coneHSDDensityCyl f` $\mu_{cyl}$-a.e. -/
theorem rnDeriv_coneHSDVarrho {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x) :
    (fun p ↦ ((coneHSDVarrho f).rnDeriv (coneSimilarityRefMeasureCyl f) p).toReal) =ᵐ[
      coneSimilarityRefMeasureCyl f] coneHSDDensityCyl f := by
  have h := rnDeriv_cyl_ref (w := coneHSDWa0 f) hf zero_le_one
    ((continuousOn_coneHSDWa0 hf).aemeasurable measurableSet_Ici)
    fun x hx ↦ div_nonneg (b_nonneg hf hf0 (fun t ht ↦ (hp t ht).le) hx)
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  rw [show ofR(1) • circularLebesgue.restrict (sDom(f)) +
      (circularGraphArcMeasure f).withDensity (fun p ↦ ofR(coneHSDWa0 f p.1)) =
      coneHSDVarrho f by simp [coneHSDVarrho_def, nonnegCircularGraphDirac_def]] at h
  exact h.trans (EventuallyEq.of_eq (funext fun _ ↦ (coneHSDDensityCyl_def _ _).symm))

/-- Corrected cylindrical-density asymptotic $\bar{\rho}^{(\tau)}(p) - \tau^2 \bar{\rho}(p) =
o(\tau^2)$ as $\tau \to 0^+$ everywhere. -/
theorem coneScaledDensityCyl_isLittleO_sq {ρ_inf : ℝ} (hρ : ρ_inf ≠ 0) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) {p : ℝ × ℝ} :
    (fun τ ↦ coneScaledDensityCyl τ ρ_inf f p - τ ^ 2 * coneHSDDensityCyl f p) =o[𝓝[>] 0]
      (fun τ ↦ τ ^ 2) := by
  refine Asymptotics.isLittleO_of_tendsto'
    (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) h ↦ absurd h (pow_pos hτ 2).ne') ?_
  by_cases hΓ : p ∈ sBdy(f)
  · have hpΩ := not_sDomCyl_of_sBdy hΓ
    rcases eq_or_lt_of_le (mem_coneScaledBoundaryCyl.mp hΓ).1 with hx0 | hxp
    · exact tendsto_const_nhds.congr' <| eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦
        by simp [coneScaledDensityCyl_def, coneHSDDensityCyl_def, hΓ, hpΩ, ← hx0, coneWrho_def,
          coneHSDWa0_def, hf0]
    · have hfx := b_pos hf hf0 hp hxp; have hs0 := sH_pos f p.1
      have heq : (fun τ ↦ (coneScaledDensityCyl τ ρ_inf f p -
          τ ^ 2 * coneHSDDensityCyl f p) / τ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
          (f p.1 ^ 3 * sW(τ,f,p.1)) / (4 * coneM τ f p.1 * sH(f,p.1)) -
            f p.1 / (2 * sH(f,p.1)) :=
        eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
          dsimp only; rw [coneScaledDensityCyl_def, coneHSDDensityCyl_def, indicator_of_mem hΓ,
            indicator_of_notMem hpΩ, add_zero, indicator_of_mem hΓ, indicator_of_notMem hpΩ,
            add_zero, coneWrho_def, ite_eq_right (not_le.mpr hxp), coneHSDWa0_def]
          field_simp [hτ.ne', hρ, (coneM_pos hf hf0 hp τ hxp).ne', hs0.ne']
      have hlim := (((tendsto_const_nhds (x := f p.1 ^ 3)).mul (tendsto_sqrt_sq (bSl f p.1))).div
        (((tendsto_const_nhds (x := (4 : ℝ))).mul (tendsto_coneM hf hf0 hxp.le)).mul
          tendsto_const_nhds) (mul_ne_zero (mul_ne_zero (by norm_num)
            (div_pos (sq_pos_of_pos hfx) two_pos).ne') hs0.ne')).sub
        (tendsto_const_nhds (x := f p.1 / (2 * sH(f,p.1))))
      have hval : f p.1 ^ 3 * 1 / (4 * (f p.1 ^ 2 / 2) * sH(f,p.1)) -
          f p.1 / (2 * sH(f,p.1)) = 0 := by field_simp [hfx.ne', hs0.ne']; ring
      simpa only [Pi.div_def] using (hval ▸ hlim).congr' heq.symm
  · exact tendsto_const_nhds.congr' <| eventually_of_mem self_mem_nhdsWithin fun τ _ ↦ by
      by_cases hΩ : p ∈ sDom(f) <;> simp [coneScaledDensityCyl_def, coneHSDDensityCyl_def, hΓ, hΩ]

/-- Quantitative $O(\tau^4)$ Radon–Nikodym approximation on every compact $K \subset \mathbb{R}^2$
for `Measure.rnDeriv` wrt `coneSimilarityRefMeasureCyl f`. -/
theorem rnDeriv_coneScaledVarrho_compact_bound {ρ_inf : ℝ} (hρ : 0 < ρ_inf) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    ∃ C ≥ 0, ∀ τ > 0, ∀ᵐ p ∂((coneSimilarityRefMeasureCyl f).restrict K),
      |((coneScaledVarrho τ ρ_inf f).rnDeriv (coneSimilarityRefMeasureCyl f) p).toReal -
        τ ^ 2 * ((coneHSDVarrho f).rnDeriv (coneSimilarityRefMeasureCyl f) p).toReal| ≤
          C * τ ^ 4 := by
  obtain ⟨R₀, hR₀⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 0; have hR : 0 ≤ R := le_max_right R₀ 0; have hcb := cSl hf
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hcb.mono Icc_subset_Ici_self)
  have hfR := b_nonneg hf hf0 (fun t ht ↦ (hp t ht).le) hR
  refine ⟨f R / 2 * M ^ 2, mul_nonneg (div_nonneg hfR zero_le_two) (sq_nonneg M), fun τ hτ ↦ ?_⟩
  filter_upwards [ae_restrict_mem hK.measurableSet,
    ae_restrict_of_ae (rnDeriv_coneScaledVarrho hτ hρ hf hf0 hp),
    ae_restrict_of_ae (rnDeriv_coneHSDVarrho hf hf0 hp)] with p hpK hp1 hp2
  rw [hp1, hp2]; by_cases hΓ : p ∈ sBdy(f)
  · have hpΩ := not_sDomCyl_of_sBdy hΓ
    rcases eq_or_lt_of_le (mem_coneScaledBoundaryCyl.mp hΓ).1 with hx0 | hxp
    · simp only [coneScaledDensityCyl_def, coneHSDDensityCyl_def, indicator_of_mem hΓ,
        indicator_of_notMem hpΩ, add_zero, ← hx0, coneWrho_def, ite_eq_left le_rfl, zero_div,
        zero_mul, coneHSDWa0_def, hf0, mul_zero, sub_self, abs_zero]; positivity
    · have hp1_le : p.1 ≤ R := by
        have hm := hR₀ ⟨p, hpK, rfl⟩; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
        exact (le_abs_self p.1).trans (hm.trans (le_max_left R₀ 0))
      have hMp := coneM_pos hf hf0 hp τ hxp; have hfx := b_pos hf hf0 hp hxp
      have hSp := sH_pos f p.1
      have hIw : IntervalIntegrable (fun t ↦ f t * bSl f t / sW(τ,f,t)) volume 0 p.1 :=
        ii_Ici ((hf.continuousOn.mul hcb).div (cSq hf τ).sqrt fun _ _ ↦ (sW_pos τ f _).ne')
          hxp.le
      have hIf := ii_Ici (hf.continuousOn.mul hcb) hxp.le
      have hS1 : 1 ≤ sH(f,p.1) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
      have h_bM (t : ℝ) (ht : t ∈ Icc 0 R) : bSl f t ^ 2 ≤ M ^ 2 := by
        have := hM t ht; rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (bSl f t), sq_abs (bSl f t)]
      have hM_ge : (f p.1 ^ 2 / 2) / Real.sqrt (1 + τ ^ 2 * M ^ 2) ≤ coneM τ f p.1 := by
        rw [f_sq_half_eq_int hf hf0 hxp.le, coneM_def, div_eq_mul_one_div,
          ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on hxp.le (hIf.mul_const _) hIw fun t ht ↦ ?_
        have h1 := h_bM t ⟨ht.1, ht.2.trans hp1_le⟩
        have hft : 0 ≤ f t * bSl f t := mul_nonneg (b_nonneg hf hf0 (fun s hs ↦ (hp s hs).le)
          ht.1) (hp t ht.1).le
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hft (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg τ]))
      have hM_le : coneM τ f p.1 ≤ f p.1 ^ 2 / 2 := by
        rw [coneM_def, f_sq_half_eq_int hf hf0 hxp.le]
        refine intervalIntegral.integral_mono_on hxp.le hIw hIf fun t ht ↦ ?_
        have hft : 0 ≤ f t * bSl f t := mul_nonneg (b_nonneg hf hf0 (fun s hs ↦ (hp s hs).le)
          ht.1) (hp t ht.1).le
        exact div_le_self hft (sW_ge1 τ f t)
      have hrat1 : 1 ≤ (f p.1 ^ 2 / 2) * sW(τ,f,p.1) / coneM τ f p.1 := by
        rw [le_div_iff₀ hMp, one_mul]
        exact hM_le.trans (le_mul_of_one_le_right (by positivity) (sW_ge1 τ f p.1))
      have hratM : (f p.1 ^ 2 / 2) * sW(τ,f,p.1) / coneM τ f p.1 ≤ 1 + τ ^ 2 * M ^ 2 := by
        have hsq : qW(τ,f,p.1) ≤ 1 + τ ^ 2 * M ^ 2 := by
          have := h_bM p.1 ⟨hxp.le, hp1_le⟩; nlinarith [sq_nonneg τ]
        calc (f p.1 ^ 2 / 2) * sW(τ,f,p.1) / coneM τ f p.1
            ≤ (f p.1 ^ 2 / 2) * Real.sqrt (1 + τ ^ 2 * M ^ 2) /
                ((f p.1 ^ 2 / 2) / Real.sqrt (1 + τ ^ 2 * M ^ 2)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq)
                (by positivity)) (div_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))
                hM_ge
          _ = 1 + τ ^ 2 * M ^ 2 := by
              rw [div_div_eq_mul_div, mul_assoc, ← sq, Real.sq_sqrt (by positivity),
                mul_div_cancel_left₀ _ (by positivity)]
      have hfx_le : f p.1 ≤ f R := by
        have hid : f R - f p.1 = ∫ t in p.1..R, bSl f t := by
          have hd : ∀ t ∈ Ioo p.1 R, HasDerivWithinAt f (bSl f t) (Ioi t) t := fun t ht ↦
            ((hf.differentiableOn one_ne_zero t (hxp.le.trans ht.1.le)).hasDerivWithinAt).mono
              (Ioi_subset_Ici_iff.mpr (hxp.le.trans ht.1.le))
          exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hp1_le
            (hf.continuousOn.mono (Icc_subset_Ici_self.trans' (Icc_subset_Icc_left hxp.le))) hd
            ((hcb.mono (Icc_subset_Ici_self.trans'
              (Icc_subset_Icc_left hxp.le))).intervalIntegrable_of_Icc hp1_le)).symm
        have hnn : 0 ≤ ∫ t in p.1..R, bSl f t :=
          intervalIntegral.integral_nonneg (μ := volume) hp1_le fun t ht ↦
            (hp t (hxp.le.trans ht.1)).le
        linarith
      have hdiff : coneScaledDensityCyl τ ρ_inf f p - τ ^ 2 * coneHSDDensityCyl f p =
          τ ^ 2 * (f p.1 / (2 * sH(f,p.1))) *
            ((f p.1 ^ 2 / 2) * sW(τ,f,p.1) / coneM τ f p.1 - 1) := by
        rw [coneScaledDensityCyl_def, coneHSDDensityCyl_def, indicator_of_mem hΓ,
          indicator_of_notMem hpΩ, add_zero, indicator_of_mem hΓ, indicator_of_notMem hpΩ,
          add_zero, coneWrho_def, ite_eq_right (not_le.mpr hxp), coneHSDWa0_def]
        field_simp [hρ.ne', hMp.ne', hSp.ne']; ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg τ)
        (div_nonneg hfx.le (mul_nonneg zero_le_two hSp.le))) (sub_nonneg.mpr hrat1))]
      have hdiv : f p.1 / (2 * sH(f,p.1)) ≤ f R / 2 :=
        (div_le_div_of_nonneg_left hfx.le zero_lt_two (by nlinarith)).trans
          (div_le_div_of_nonneg_right hfx_le zero_le_two)
      calc τ ^ 2 * (f p.1 / (2 * sH(f,p.1))) *
              ((f p.1 ^ 2 / 2) * sW(τ,f,p.1) / coneM τ f p.1 - 1)
          ≤ τ ^ 2 * (f R / 2) * (τ ^ 2 * M ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left hdiv
            (sq_nonneg τ)) (sub_le_iff_le_add.mpr (by linarith)) (sub_nonneg.mpr hrat1)
            (mul_nonneg (sq_nonneg τ) (div_nonneg hfR zero_le_two))
        _ = (f R / 2 * M ^ 2) * τ ^ 4 := by ring
  · by_cases hΩ : p ∈ sDom(f)
    · rw [coneScaledDensityCyl_def, coneHSDDensityCyl_def, indicator_of_notMem hΓ,
        indicator_of_mem hΩ, zero_add, indicator_of_notMem hΓ, indicator_of_mem hΩ, zero_add,
        mul_one, sub_self, abs_zero]
      positivity
    · rw [coneScaledDensityCyl_def, coneHSDDensityCyl_def, indicator_of_notMem hΓ,
        indicator_of_notMem hΩ, add_zero, indicator_of_notMem hΓ, indicator_of_notMem hΩ,
        add_zero, mul_zero, sub_self, abs_zero]
      positivity

private lemma ae_mem_coneSimilarityRefMeasureCyl {f : ℝ → ℝ} (hf : CD1(f)) :
    ∀ᵐ p ∂coneSimilarityRefMeasureCyl f, p ∈ sDom(f) ∪ sBdy(f) := by
  rw [ae_iff, coneSimilarityRefMeasureCyl_def, add_apply]
  have h1 : (circularLebesgue.restrict (sDom(f))) (sDom(f) ∪ sBdy(f))ᶜ = 0 := by
    rw [coneScaledDomainCyl_def,
      Measure.restrict_apply' (measurableSet_epigraphDomain hf.continuousOn)]
    exact measure_mono_null (fun _ ⟨h1, h2⟩ ↦ h1 (Or.inl h2)) measure_empty
  have h2 : (circularGraphArcMeasure f) (sDom(f) ∪ sBdy(f))ᶜ = 0 := measure_mono_null
    (show (sDom(f) ∪ sBdy(f))ᶜ ⊆ sBdy(f)ᶜ from fun _ h hΓ ↦ h (Or.inr hΓ))
    (circularGraphArcMeasure_compl_epigraphBoundary hf.continuousOn)
  change (circularLebesgue.restrict (sDom(f))) (sDom(f) ∪ sBdy(f))ᶜ +
    (circularGraphArcMeasure f) (sDom(f) ∪ sBdy(f))ᶜ = 0
  rw [h1, h2, add_zero]

/-- Cylindrical component of **Theorem 4.1 (`\label{main theorem 3D}`)**: axisymmetric Euler and
HSD Radon-measure solution existence, $\mu_{cyl}$-a.e. field convergence, exact $\tau^2$
Radon–Nikodym density convergence, quantitative $O(\tau^4)$ compact bound,
and wall-pressure limit. -/
theorem thm_cone_hypersonic_similarity_cyl {γ K ρ_inf u_inf : ℝ} (hγ : 1 < γ) (hK : 0 < K)
    (hρ : 0 < ρ_inf) (hu : 0 < u_inf) {f : ℝ → ℝ} (hf : CD2(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x)
    (hexist_euler : ∀ᶠ τ in 𝓝[>] 0, ∀ x ≥ 0,
      0 ≤ f x * qW(τ,f,x) ^ ((3 : ℝ) / 2) +
        γ * K ^ 2 * (bCurv f x * coneM τ f x + sW(τ,f,x) * f x * bSl f x ^ 2))
    (hexist_hsd : ∀ x > 0,
      0 < 2 * f x + γ * K ^ 2 * (2 * f x * bSl f x ^ 2 + f x ^ 2 * bCurv f x)) :
    let hf1 := of21(hf); let μ := coneSimilarityRefMeasureCyl f
    (∀ᶠ τ in 𝓝[>] 0, IsConeEulerAxisymRadonSolution γ K τ ρ_inf u_inf f hf1
      (coneEulerVarrho τ ρ_inf f) (coneEulerU τ u_inf f)
      (coneEulerV τ u_inf f) (coneEulerE γ K τ u_inf f)) ∧
    IsConeHSDAxisymRadonSolution γ K f hf1 (coneHSDVarrho f)
      (coneHSDU f) (coneHSDV f) (coneHSDE γ K f) ∧
    (∀ τ > 0, (fun p ↦ ((coneScaledVarrho τ ρ_inf f).rnDeriv μ p).toReal) =ᵐ[μ]
      coneScaledDensityCyl τ ρ_inf f) ∧
    ((fun p ↦ ((coneHSDVarrho f).rnDeriv μ p).toReal) =ᵐ[μ] coneHSDDensityCyl f) ∧
    (∀ᵐ p ∂μ,
      Tendsto (fun τ ↦ coneScaledU τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDU f p)) ∧
      Tendsto (fun τ ↦ coneScaledV τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDV f p)) ∧
      Tendsto (fun τ ↦ coneScaledE γ K τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDE γ K f p)) ∧
      (fun τ ↦ coneScaledDensityCyl τ ρ_inf f p - τ ^ 2 * coneHSDDensityCyl f p) =o[𝓝[>] 0]
        (fun τ ↦ τ ^ 2)) ∧
    (∀ K_set : Set (ℝ × ℝ), IsCompact K_set → ∃ C ≥ 0, ∀ τ > 0,
      ∀ᵐ p ∂(μ.restrict K_set),
        |((coneScaledVarrho τ ρ_inf f).rnDeriv μ p).toReal -
          τ ^ 2 * ((coneHSDVarrho f).rnDeriv μ p).toReal| ≤ C * τ ^ 4) ∧
    (∀ x ≥ 0, Tendsto (fun τ ↦ coneScaledWallPressure γ K τ ρ_inf u_inf f x)
      (𝓝[>] 0) (𝓝 (coneHSDWallPressure γ K f x))) := by
  intro hf1 μ; have hγ0 : γ ≠ 0 := by linarith
  refine ⟨?_, thm_cone_hsd_solution hγ hK hf hf0 hp hexist_hsd,
    fun τ hτ ↦ rnDeriv_coneScaledVarrho hτ hρ hf1 hf0 hp, rnDeriv_coneHSDVarrho hf1 hf0 hp, ?_,
    fun _ hKs ↦ rnDeriv_coneScaledVarrho_compact_bound hρ hf1 hf0 hp hKs,
    fun _ hx ↦ tendsto_coneScaledWallPressure hγ0 hK.ne' hρ.ne' hu.ne' hf1 hf0 hp hx⟩
  · filter_upwards [self_mem_nhdsWithin, hexist_euler] with τ hτ hex
    exact thm_cone_euler_solution hγ hK hτ hρ hf hf0 hp hex
  · filter_upwards [ae_mem_coneSimilarityRefMeasureCyl hf1] with p hdom
    exact ⟨tendsto_coneScaledU_of_mem hf hf0 hp hu.ne' hdom,
      tendsto_coneScaledV_of_mem hf1 hf0 hp hu.ne' hdom,
      tendsto_coneScaledE hγ.ne' hK.ne' hu.ne' hdom,
      coneScaledDensityCyl_isLittleO_sq hρ.ne' hf1 hf0 hp⟩

end Papers.arxiv_2508_16909
end
