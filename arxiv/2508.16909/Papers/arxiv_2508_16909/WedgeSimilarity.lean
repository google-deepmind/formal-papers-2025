module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifan Kang, Bingsong Long, Hairong Yuan,
   "Hypersonic similarity law for steady compressible Euler flows past slender bodies within the
   framework of Radon measure solutions", arXiv:2508.16909, https://arxiv.org/abs/2508.16909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2508_16909.WedgeSolutions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
/-! # Hypersonic Similarity Law for Two-Dimensional Slender Curved Wedges
Formalizes Theorem 2.3 (`\label{main th for 2D}`), rescaled 2D wedge fields and measures
(`\label{2D scaling}`–`\label{2D scaling E}`, `\label{2.61}`), pointwise & $\mu$-a.e. limits
(`\label{2.57}`–`\label{2.62}`), Appendix B (`\label{appendixfactor}`, `\label{A.4}`, `\label{B.4}`,
`\label{A.7}`, `\label{A.8}`), and a curved-wedge non-vacuity witness under standard Lean axioms
(`arXiv:2508.16909v2`, `Main-v6.tex`; errata: none). -/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2508_16909
open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology
local notation:max "vR(" S ")" => volume.restrict S
local notation:max "wDom(" τ "," b ")" => wedgeDomain τ b
local notation:max "wBdy(" τ "," b ")" => wedgeBoundary τ b
local notation:max "sDom(" b ")" => wedgeScaledDomain b
local notation:max "sBdy(" b ")" => wedgeScaledBoundary b
local notation:max "CD1(" b ")" => ContDiffOn ℝ 1 b (Ici 0)
local notation:max "CD2(" b ")" => ContDiffOn ℝ 2 b (Ici 0)
local notation:max "C0(" f ")" => ContinuousOn f (Ici 0)
local notation "bSl" => bSlope
local notation:max "qW(" τ "," b "," x ")" => 1 + τ ^ 2 * bSlope b x ^ 2
local notation:max "sW(" τ "," b "," x ")" => Real.sqrt (1 + τ ^ 2 * bSlope b x ^ 2)
local notation:max "sH(" b "," x ")" => Real.sqrt (1 + bSlope b x ^ 2)
local notation:max "ofR(" c ")" => ENNReal.ofReal c
local notation:max "ind(" S "," f "," p ")" => Set.indicator S f p
local notation:max "of21(" h ")" => ContDiffOn.of_le h (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
/-! ### 1. Rescaled 2D wedge fields, pushforward mass measure, and slip condition -/
section WedgeScalingDefs
variable (γ K τ ρ_inf u_inf : ℝ) (b : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ)
/-- Forward spatial similarity scaling $(x, y) \mapsto (x, y / \tau)$ from $\Omega$ to $\Omega'$. -/
def wedgeScaleMap : ℝ × ℝ := (p.1, p.2 / τ)
/-- Inverse spatial similarity scaling $(\bar{x}, \bar{y}) \mapsto (\bar{x}, \tau \bar{y})$. -/
def wedgeScaleInv : ℝ × ℝ := (p.1, τ * p.2)
/-- Rescaled axial velocity perturbation $\bar{u}^{(\tau)}$ on $(\bar{x}, \bar{y})$. -/
def wedgeScaledU : ℝ := (wedgeEulerU τ u_inf b (p.1, τ * p.2) - u_inf) / (u_inf * τ ^ 2)
/-- Rescaled transverse velocity $\bar{v}^{(\tau)}$ on $(\bar{x}, \bar{y})$. -/
def wedgeScaledV : ℝ := wedgeEulerV τ u_inf b (p.1, τ * p.2) / (u_inf * τ)
/-- Rescaled specific total enthalpy perturbation $\bar{E}^{(\tau)}$ on $(\bar{x}, \bar{y})$. -/
def wedgeScaledE : ℝ :=
  (2 * wedgeEulerE γ K τ u_inf b (p.1, τ * p.2) - u_inf ^ 2) / (u_inf ^ 2 * τ ^ 2)
/-- Rescaled wall pressure $w_p^{(\tau)}(\bar{x}) = w_p(\bar{x}) / (\gamma p_\infty K^2)$. -/
def wedgeScaledWallPressure : ℝ :=
  wedgeWallPressure γ K τ ρ_inf u_inf b x / (γ * oncomingPressure γ K τ ρ_inf u_inf * K ^ 2)
/-- Rescaled mass Radon measure $\bar{\varrho}^{(\tau)} = S_\#(\rho_\infty^{-1} \varrho)$. -/
def wedgeScaledVarrho : Measure (ℝ × ℝ) :=
  Measure.map (wedgeScaleMap τ) (ofR(ρ_inf⁻¹) • wedgeEulerVarrho τ ρ_inf b)
/-- Reference Radon measure $\mu = \mathcal{L}^2 \mres \Omega' + \delta_{\Gamma'}$. -/
def wedgeSimilarityRefMeasure : Measure (ℝ × ℝ) := vR(sDom(b)) + graphArcMeasure b
/-- Canonical real-valued $\mu$-density of `wedgeScaledVarrho τ ρ_inf b`. -/
def wedgeScaledDensity : ℝ :=
  ind(sBdy(b),fun q ↦ (wedgeWrho τ ρ_inf b q.1 / ρ_inf) * sW(τ,b,q.1) / sH(b,q.1),p) +
    ind(sDom(b),fun _ ↦ τ,p)
/-- Canonical real-valued $\mu$-density of `wedgeHSDVarrho b`. -/
def wedgeHSDDensity : ℝ := ind(sBdy(b),fun q ↦ wedgeHSDWm0 b q.1,p) + ind(sDom(b),fun _ ↦ 1,p)
theorem wedgeScaleMap_def : wedgeScaleMap τ p = (p.1, p.2 / τ) := rfl
theorem wedgeScaleInv_def : wedgeScaleInv τ p = (p.1, τ * p.2) := rfl
theorem wedgeScaledU_def : wedgeScaledU τ u_inf b p =
    (wedgeEulerU τ u_inf b (p.1, τ * p.2) - u_inf) / (u_inf * τ ^ 2) := rfl
theorem wedgeScaledV_def :
    wedgeScaledV τ u_inf b p = wedgeEulerV τ u_inf b (p.1, τ * p.2) / (u_inf * τ) := rfl
theorem wedgeScaledE_def : wedgeScaledE γ K τ u_inf b p =
    (2 * wedgeEulerE γ K τ u_inf b (p.1, τ * p.2) - u_inf ^ 2) / (u_inf ^ 2 * τ ^ 2) := rfl
theorem wedgeScaledWallPressure_def : wedgeScaledWallPressure γ K τ ρ_inf u_inf b x =
    wedgeWallPressure γ K τ ρ_inf u_inf b x /
      (γ * oncomingPressure γ K τ ρ_inf u_inf * K ^ 2) := rfl
theorem wedgeScaledVarrho_def : wedgeScaledVarrho τ ρ_inf b =
    Measure.map (wedgeScaleMap τ) (ofR(ρ_inf⁻¹) • wedgeEulerVarrho τ ρ_inf b) := rfl
theorem wedgeSimilarityRefMeasure_def :
    wedgeSimilarityRefMeasure b = vR(sDom(b)) + graphArcMeasure b := rfl
theorem wedgeScaledDensity_def : wedgeScaledDensity τ ρ_inf b p =
    ind(sBdy(b),fun q ↦ (wedgeWrho τ ρ_inf b q.1 / ρ_inf) * sW(τ,b,q.1) / sH(b,q.1),p) +
      ind(sDom(b),fun _ ↦ τ,p) := rfl
theorem wedgeHSDDensity_def : wedgeHSDDensity b p =
    ind(sBdy(b),fun q ↦ wedgeHSDWm0 b q.1,p) + ind(sDom(b),fun _ ↦ 1,p) := rfl
end WedgeScalingDefs
private lemma m_scale (τ : ℝ) : Measurable (wedgeScaleMap τ) :=
  (continuous_fst.prodMk (continuous_snd.div_const τ)).measurable
private lemma map_scale_dom {τ : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ} (hb : C0(b)) :
    Measure.map (wedgeScaleMap τ) (vR(wDom(τ,b))) = ofR(τ) • vR(sDom(b)) := by
  have h1 : wedgeScaleMap τ = Prod.map id (fun y : ℝ ↦ τ⁻¹ * y) := by
    ext p <;> simp [wedgeScaleMap_def, div_eq_inv_mul]
  have hvol : Measure.map (wedgeScaleMap τ) (volume : Measure (ℝ × ℝ)) = ofR(τ) • volume := by
    rw [h1, Measure.volume_eq_prod, ← Measure.map_prod_map volume volume measurable_id
      (measurable_const_mul τ⁻¹), Measure.map_id, Real.map_volume_mul_left (inv_ne_zero hτ.ne'),
      inv_inv, abs_of_pos hτ, Measure.prod_smul_right]
  have hm : MeasurableSet (sDom(b)) := measurableSet_epigraphDomain hb
  have hpre : wedgeScaleMap τ ⁻¹' sDom(b) = wDom(τ,b) := by
    ext p; simp [wedgeScaleMap_def, wedgeScaledDomain_def, wedgeDomain_def, lt_div_iff₀' hτ]
  ext s hs; rw [Measure.map_apply (m_scale τ) hs, Measure.restrict_apply (hs.preimage (m_scale τ)),
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply (m_scale τ) (hs.inter hm) (μ := volume),
    hvol]; simp [smul_apply, smul_eq_mul, hs]
private lemma aem_arc {g : ℝ → ℝ} (hg : CD1(g)) :
    AEMeasurable (fun x : ℝ ↦ ofR(Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))) (vR(Ici 0)) :=
  (((continuousOn_const.add ((hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0)
    le_rfl).pow 2)).sqrt).aemeasurable measurableSet_Ici).ennreal_ofReal
private lemma aem_graphMk {g : ℝ → ℝ} (hg : CD1(g)) : AEMeasurable (fun x : ℝ ↦ (x, g x))
    ((vR(Ici 0)).withDensity fun x ↦ ofR(Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))) :=
  ((continuousOn_id.prodMk hg.continuousOn).aemeasurable measurableSet_Ici).mono_ac
    (withDensity_absolutelyContinuous _ _)
private lemma aem_fst_arc {g w : ℝ → ℝ} (hg : CD1(g)) (hw : AEMeasurable w (vR(Ici 0))) :
    AEMeasurable (fun p : ℝ × ℝ ↦ w p.1) (graphArcMeasure g) := by
  set ν := (vR(Ici 0)).withDensity fun x ↦ ofR(Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))
  have hfst : Measure.map Prod.fst (graphArcMeasure g) = ν := by
    rw [graphArcMeasure_def, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (aem_graphMk hg)]; change Measure.map id ν = ν; exact Measure.map_id
  have hw_ν := hw.mono_ac (withDensity_absolutelyContinuous _ _ : ν ≪ vR(Ici 0))
  have hmk : w =ᵐ[Measure.map Prod.fst (graphArcMeasure g)] hw_ν.mk w := by
    rw [hfst]; exact hw_ν.ae_eq_mk
  exact (hw_ν.measurable_mk.comp measurable_fst).aemeasurable.congr
    ((ae_of_ae_map measurable_fst.aemeasurable hmk).mono fun _ h ↦ h.symm)
private lemma aem_wrho (τ ρ_inf : ℝ) {b : ℝ → ℝ} (hb : CD1(b)) :
    AEMeasurable (wedgeWrho τ ρ_inf b) (vR(Ici 0)) := by
  have hi : wedgeWrho τ ρ_inf b = (Ioi 0).indicator (fun x ↦ ρ_inf * τ * b x ^ 2 / wedgeH τ b x) :=
    by ext x; rcases le_or_gt x 0 with h | h <;> simp [wedgeWrho_def, h, h.not_gt]
  exact hi ▸ ((((hb.continuousOn.aemeasurable measurableSet_Ici).pow_const 2).const_mul
    (ρ_inf * τ)).div ((continuousOn_wedgeH hb τ).aemeasurable measurableSet_Ici)).indicator
    measurableSet_Ioi
private lemma aem_scaledWt (τ ρ_inf : ℝ) {b : ℝ → ℝ} (hb : CD1(b)) :
    AEMeasurable (fun x : ℝ ↦ (wedgeWrho τ ρ_inf b x / ρ_inf) * sW(τ,b,x) / sH(b,x)) (vR(Ici 0)) :=
  let S := (continuousOn_bSlope hb).aemeasurable measurableSet_Ici
  (((aem_wrho τ ρ_inf hb).div_const ρ_inf).mul (((S.pow_const 2).const_mul (τ ^ 2)).const_add
    1).sqrt).div ((S.pow_const 2).const_add 1).sqrt
private lemma aem_ind_g {b : ℝ → ℝ} (hb : C0(b)) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (vR(Ici 0))) :
    AEMeasurable (fun x : ℝ ↦ ind(s,fun p : ℝ × ℝ ↦ f p.1,(x, b x))) (vR(Ici 0)) := by
  refine (hf.indicator (hs.preimage (continuous_id.prodMk (hb.comp_continuous
    (continuous_id.max continuous_const) fun t ↦ le_max_right t 0)).measurable)).congr
    ((ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ ?_)
  by_cases h : (x, b x) ∈ s <;> simp [max_eq_left (mem_Ici.mp hx), h]
/-- `wedgeSimilarityRefMeasure b` is finite on compact subsets of $\mathbb{R}^2$. -/
theorem isFiniteMeasureOnCompacts_wedgeSimilarityRefMeasure {b : ℝ → ℝ} (hb : CD1(b)) :
    IsFiniteMeasureOnCompacts (wedgeSimilarityRefMeasure b) := by
  have hfi := isFiniteMeasureOnCompacts_graphArcMeasure hb; refine ⟨fun _ hK ↦ ?_⟩
  rw [wedgeSimilarityRefMeasure_def, add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩
/-- Exact pushforward decomposition of the rescaled mass measure $\bar{\varrho}^{(\tau)}$. -/
theorem wedgeScaledVarrho_eq {τ ρ_inf : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ_inf) {b : ℝ → ℝ} (hb : CD1(b)) :
    wedgeScaledVarrho τ ρ_inf b = ofR(τ) • vR(sDom(b)) + (graphArcMeasure b).withDensity fun p ↦
      ofR((wedgeWrho τ ρ_inf b p.1 / ρ_inf) * sW(τ,b,p.1) / sH(b,p.1)) := by
  have hρi : 0 ≤ ρ_inf⁻¹ := inv_nonneg.mpr hρ.le; have hg := contDiffOn_const_mul_Ici hb τ
  have hsp : ofR(ρ_inf⁻¹) • wedgeEulerVarrho τ ρ_inf b = vR(wDom(τ,b)) +
      ofR(ρ_inf⁻¹) • nonnegGraphDirac (fun x ↦ τ * b x) (wedgeWrho τ ρ_inf b) := by
    rw [wedgeEulerVarrho_def, smul_add, smul_smul, ← ENNReal.ofReal_mul hρi, inv_mul_cancel₀ hρ.ne',
      ENNReal.ofReal_one, one_smul]
  rw [wedgeScaledVarrho_def, hsp, Measure.map_add _ _ (m_scale τ), map_scale_dom hτ hb.continuousOn]
  congr 1; ext s hs; have hS := m_scale τ
  have hw1 := (aem_fst_arc hg (aem_wrho τ ρ_inf hb)).ennreal_ofReal
  have hw2 := (aem_fst_arc hb (aem_scaledWt τ ρ_inf hb)).ennreal_ofReal
  rw [Measure.map_apply hS hs, smul_apply, nonnegGraphDirac_def, withDensity_apply _
    (hs.preimage hS), ← lintegral_indicator (hs.preimage hS), graphArcMeasure_def, lintegral_map'
    (hw1.indicator (hs.preimage hS)) (aem_graphMk hg), withDensity_apply _ hs,
    ← lintegral_indicator hs, graphArcMeasure_def,
    lintegral_map' (hw2.indicator hs) (aem_graphMk hb)]
  have hpre (x : ℝ) : ind(wedgeScaleMap τ ⁻¹' s,fun p : ℝ × ℝ ↦ ofR(wedgeWrho τ ρ_inf b p.1),
      (x, τ * b x)) = ind(s,fun p : ℝ × ℝ ↦ ofR(wedgeWrho τ ρ_inf b p.1),(x, b x)) := by
    have hm : (x, τ * b x) ∈ wedgeScaleMap τ ⁻¹' s ↔ (x, b x) ∈ s := by
      simp [wedgeScaleMap_def, mul_div_cancel_left₀ _ hτ.ne']
    by_cases h : (x, b x) ∈ s <;> simp [hm, h]
  simp_rw [hpre]
  have hi1 := aem_ind_g hb.continuousOn hs (aem_wrho τ ρ_inf hb).ennreal_ofReal
  have hi2 := aem_ind_g hb.continuousOn hs (aem_scaledWt τ ρ_inf hb).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ (aem_arc hg) hi1,
    lintegral_withDensity_eq_lintegral_mul₀ (aem_arc hb) hi2, smul_eq_mul,
    ← lintegral_const_mul'' _ ((aem_arc hg).mul hi1)]
  refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
  by_cases hmem : (x, b x) ∈ s
  · simp only [Pi.mul_apply, indicator_of_mem hmem, derivWithin_const_mul_Ici hb τ hx]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hρi,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; congr 1; rw [← bSlope_def, mul_pow]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl b x ^ 2)).ne']
  · simp [indicator_of_notMem hmem]
private lemma wedgeWrho_nonneg {τ ρ_inf : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ_inf) {b : ℝ → ℝ}
    (hb : CD1(b)) (hp : ∀ x ≥ 0, 0 < bSl b x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wedgeWrho τ ρ_inf b x := by
  rcases eq_or_lt_of_le hx with rfl | hxp; · simp
  rw [wedgeWrho_def, ite_eq_right (not_le.mpr hxp)]
  exact div_nonneg (by positivity) (wedgeH_pos hb hp τ hxp).le
/-- Integral identity (`\label{2.61}`) for `wedgeScaledVarrho` against compactly supported
continuous test functions. -/
theorem integral_wedgeScaledVarrho {τ ρ_inf : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ_inf) {b : ℝ → ℝ}
    (hb : CD1(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x) {φ : ℝ × ℝ → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ p, φ p ∂wedgeScaledVarrho τ ρ_inf b = τ * ((∫ p in sDom(b), φ p) +
      ∫ x in Ici (0 : ℝ), wedgeWrho τ ρ_inf b x / (τ * ρ_inf) * φ (x, b x) * sW(τ,b,x)) := by
  let w : ℝ → ℝ := fun x ↦ (wedgeWrho τ ρ_inf b x / ρ_inf) * sW(τ,b,x) / sH(b,x)
  have hw_li : LocallyIntegrableOn w (Ici 0) volume := (c_hSqrt hb
    (((continuousOn_wedgeWrho hb hb0 hp τ ρ_inf).div_const ρ_inf).mul (continuousOn_const.add
      (continuousOn_const.mul ((continuousOn_bSlope hb).fun_pow 2))).sqrt)).locallyIntegrableOn
    measurableSet_Ici
  have hw_nn : ∀ x ≥ 0, 0 ≤ w x := fun x hx ↦ div_nonneg (mul_nonneg (div_nonneg
    (wedgeWrho_nonneg hτ.le hρ.le hb hp hx) hρ.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hfi_dom : IsFiniteMeasureOnCompacts (ofR(τ) • vR(sDom(b))) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have hfi_dir := isFiniteMeasureOnCompacts_nonnegGraphDirac hb hw_li
  rw [wedgeScaledVarrho_eq hτ hρ hb, ← nonnegGraphDirac_def b w, integral_add_measure
    (hφ.integrable_of_hasCompactSupport hφc) (hφ.integrable_of_hasCompactSupport hφc),
    integral_smul_measure, ENNReal.toReal_ofReal hτ.le, smul_eq_mul,
    integral_nonnegGraphDirac hb hw_li hw_nn hφ hφc, mul_add]
  congr 1; rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_; dsimp only [w]; rw [← bSlope_def]
  field_simp [hτ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl b x ^ 2)).ne']
/-- Scaled slip boundary condition $(1 + \tau^2 \bar{u}^{(\tau)}, \bar{v}^{(\tau)}) \cdot
\bar{\mathbf{n}} = 0$ on $\Gamma'$. -/
theorem isWedgeScaledSlip_wedgeScaled {τ u_inf : ℝ} (hτ : τ ≠ 0) (hu : u_inf ≠ 0) (b : ℝ → ℝ) :
    IsWedgeScaledSlip τ b (wedgeScaledU τ u_inf b) (wedgeScaledV τ u_inf b) := by
  rw [isWedgeScaledSlip_iff]; intro p hp
  rw [wedgeScaledV_def, wedgeScaledU_def, isWedgeSlip_iff.mp (isWedgeSlip_wedgeEuler τ u_inf b)
    (p.1, τ * p.2) ⟨(mem_wedgeScaledBoundary.mp hp).1, by rw [(mem_wedgeScaledBoundary.mp hp).2]⟩]
  field_simp [hτ, hu]; ring
/-! ### 2. Pointwise and $\mu$-a.e. convergence and Theorem 2.3 (`\label{main th for 2D}`) -/
private lemma ii_Ici {f : ℝ → ℝ} (hf : C0(f)) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable f volume 0 x := (hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
private lemma sW_pos (τ : ℝ) (b : ℝ → ℝ) (x : ℝ) : 0 < sW(τ,b,x) :=
  Real.sqrt_pos.mpr (by positivity)
private lemma sH_pos (b : ℝ → ℝ) (x : ℝ) : 0 < sH(b,x) := Real.sqrt_pos.mpr (by positivity)
private lemma sW_ge1 (τ : ℝ) (b : ℝ → ℝ) (x : ℝ) : 1 ≤ sW(τ,b,x) :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
private lemma tendsto_q_sq (s : ℝ) : Tendsto (fun τ : ℝ ↦ 1 + τ ^ 2 * s ^ 2) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((continuous_const.fun_add ((continuous_pow 2).mul_const (s ^ 2))).tendsto
    0).mono_left nhdsWithin_le_nhds
private lemma tendsto_sqrt_sq (s : ℝ) :
    Tendsto (fun τ ↦ Real.sqrt (1 + τ ^ 2 * s ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  simpa only [Function.comp_def, Real.sqrt_one] using
    (Real.continuous_sqrt.tendsto 1).comp (tendsto_q_sq s)
private lemma b_eq_int {b : ℝ → ℝ} (hb : CD1(b)) (hb0 : b 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    b x = ∫ t in (0 : ℝ)..x, bSl b t := by
  have hd : ∀ t ∈ Ioo 0 x, HasDerivWithinAt b (bSl b t) (Ioi t) t := fun t ht ↦
    ((hb.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt).mono
      (Ioi_subset_Ici_iff.mpr ht.1.le)
  linarith [hb0, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
    (hb.continuousOn.mono Icc_subset_Ici_self) hd (ii_Ici (continuousOn_bSlope hb) hx)]
private lemma tendsto_wedgeH {b : ℝ → ℝ} (hb : CD1(b)) (hb0 : b 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun τ ↦ wedgeH τ b x) (𝓝[>] 0) (𝓝 (b x)) := by
  rw [b_eq_int hb hb0 hx]
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun τ t ↦ bSl b t / sW(τ,b,t)) (fun t ↦ |bSl b t|)
    (Eventually.of_forall fun τ ↦ ((c_wSqrt hb (continuousOn_bSlope hb) τ).mono
      (uIoc_subset_uIcc.trans (uIcc_of_le hx ▸ Icc_subset_Ici_self))).aestronglyMeasurable
      measurableSet_uIoc)
    (Eventually.of_forall fun τ ↦ Eventually.of_forall fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sW_pos τ b t)]
      exact div_le_self (abs_nonneg _) (sW_ge1 τ b t))
    (ii_Ici (continuousOn_bSlope hb).abs hx) (Eventually.of_forall fun t _ ↦ by
      simpa only [Pi.div_def, div_one] using
        (tendsto_const_nhds (x := bSl b t)).div (tendsto_sqrt_sq (bSl b t)) one_ne_zero)
private lemma tendsto_sub_wedgeH_div_sq {b : ℝ → ℝ} (hb : CD2(b)) (hb0 : b 0 = 0) {x : ℝ}
    (hx : 0 ≤ x) : Tendsto (fun τ ↦ (b x - wedgeH τ b x) / τ ^ 2) (𝓝[>] 0)
      (𝓝 (b x * bSl b x ^ 2 / 2 - wedgeHSDIntegral b x)) := by
  have hb1 := of21(hb); have hcb := continuousOn_bSlope hb1
  have hibp : ∫ t in (0 : ℝ)..x, bSl b t ^ 3 / 2 =
      b x * bSl b x ^ 2 / 2 - wedgeHSDIntegral b x := by
    have hc1 : C0(fun t ↦ bSl b t ^ 3 / 2) := (hcb.fun_pow 3).div_const 2
    have hc2 : C0(fun t ↦ b t * bSl b t * bCurv b t) :=
      (hb1.continuousOn.mul hcb).mul (continuousOn_bCurv hb)
    have hGc : C0(fun t ↦ b t * bSl b t ^ 2 / 2) :=
      (hb1.continuousOn.mul (hcb.fun_pow 2)).div_const 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
      (hGc.mono Icc_subset_Ici_self) (fun t ht ↦ ((((hb1.differentiableOn one_ne_zero t
        ht.1.le).hasDerivWithinAt.mul ((hasDerivWithinAt_bSlope hb ht.1.le).pow 2)).div_const
        2).mono (Ioi_subset_Ici_iff.mpr ht.1.le)).congr_deriv (by
          simp only [Pi.pow_apply]; rw [bSlope_def]; ring)) ((ii_Ici hc1 hx).add (ii_Ici hc2 hx))
    rw [intervalIntegral.integral_add (ii_Ici hc1 hx) (ii_Ici hc2 hx), hb0, zero_mul, zero_div,
      sub_zero] at hftc; exact eq_sub_of_add_eq hftc
  let F : ℝ → ℝ → ℝ := fun τ t ↦ bSl b t ^ 3 / (sW(τ,b,t) * (1 + sW(τ,b,t)))
  have heq : (fun τ ↦ (b x - wedgeH τ b x) / τ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun τ ↦ ∫ t in (0 : ℝ)..x, F τ t :=
    eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
      dsimp only; rw [b_eq_int hb1 hb0 hx, wedgeH_def, ← intervalIntegral.integral_sub
        (ii_Ici hcb hx) (ii_Ici (c_wSqrt hb1 hcb τ) hx), ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hs := sW_pos τ b t; have h1s : 1 + sW(τ,b,t) ≠ 0 := by linarith
      dsimp only [F]
      calc (bSl b t - bSl b t / sW(τ,b,t)) / τ ^ 2
          = bSl b t * (sW(τ,b,t) ^ 2 - 1) / (τ ^ 2 * sW(τ,b,t) * (1 + sW(τ,b,t))) := by
            field_simp [hτ.ne', hs.ne', h1s]; ring
        _ = bSl b t ^ 3 / (sW(τ,b,t) * (1 + sW(τ,b,t))) := by
            rw [Real.sq_sqrt (by positivity)]; field_simp [hτ.ne', hs.ne', h1s]; ring
  rw [← hibp]; refine Tendsto.congr' heq.symm <|
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := F) (fun t ↦ |bSl b t| ^ 3 / 2) (Eventually.of_forall fun τ ↦ by
        have hsq : C0(fun t ↦ sW(τ,b,t)) :=
          (continuousOn_const.add (continuousOn_const.mul (hcb.fun_pow 2))).sqrt
        exact (((hcb.fun_pow 3).div (hsq.mul (continuousOn_const.fun_add hsq)) fun t _ ↦
          mul_ne_zero (sW_pos τ b t).ne' (by linarith [Real.sqrt_nonneg (qW(τ,b,t))])).mono
          (uIoc_subset_uIcc.trans (uIcc_of_le hx ▸ Icc_subset_Ici_self))).aestronglyMeasurable
          measurableSet_uIoc)
      (Eventually.of_forall fun τ ↦ Eventually.of_forall fun t _ ↦ by
        have hs1 := sW_ge1 τ b t; have hden : 0 < sW(τ,b,t) * (1 + sW(τ,b,t)) := by positivity
        rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_div, abs_pow, abs_of_pos hden]
        exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) 3) zero_lt_two (by nlinarith))
      (ii_Ici ((hcb.abs.pow 3).div_const 2) hx) (Eventually.of_forall fun t _ ↦ by
        simpa [F, Pi.div_def, show (1 : ℝ) + 1 = 2 by norm_num] using
          (tendsto_const_nhds (x := bSl b t ^ 3)).div ((tendsto_sqrt_sq (bSl b t)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_sqrt_sq (bSl b t)))) (by norm_num))
private lemma mem_wDom_inv {τ : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sDom(b)) :
    (p.1, τ * p.2) ∈ wDom(τ,b) :=
  ⟨(mem_wedgeScaledDomain.mp hp).1, mul_lt_mul_of_pos_left (mem_wedgeScaledDomain.mp hp).2 hτ⟩
private lemma mem_wBdy_inv {τ : ℝ} {b : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sBdy(b)) :
    (p.1, τ * p.2) ∈ wBdy(τ,b) :=
  ⟨(mem_wedgeScaledBoundary.mp hp).1, by rw [(mem_wedgeScaledBoundary.mp hp).2]⟩
private lemma notMem_wBdy_inv {τ : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sDom(b)) :
    (p.1, τ * p.2) ∉ wBdy(τ,b) :=
  disjoint_left.mp (disjoint_epigraphDomain_epigraphBoundary _) (mem_wDom_inv hτ hp)
private lemma not_sDom_of_sBdy {b : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sBdy(b)) : p ∉ sDom(b) :=
  disjoint_right.mp (disjoint_epigraphDomain_epigraphBoundary b) hp
private lemma not_sBdy_of_sDom {b : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sDom(b)) : p ∉ sBdy(b) :=
  disjoint_left.mp (disjoint_epigraphDomain_epigraphBoundary b) hp
/-- On the scaled fluid interior $\Omega'$, $\bar{u}^{(\tau)}$ vanishes identically. -/
theorem wedgeScaledU_eq_zero_of_mem_domain {τ u_inf : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ sDom(b)) : wedgeScaledU τ u_inf b p = 0 := by
  rw [wedgeScaledU_def, wedgeEulerU_def, indicator_of_mem (mem_wDom_inv hτ hp),
    indicator_of_notMem (notMem_wBdy_inv hτ hp), add_zero, sub_self, zero_div]
/-- On the scaled fluid interior $\Omega'$, $\bar{v}^{(\tau)}$ vanishes identically. -/
theorem wedgeScaledV_eq_zero_of_mem_domain {τ u_inf : ℝ} (hτ : 0 < τ) {b : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ sDom(b)) : wedgeScaledV τ u_inf b p = 0 := by
  rw [wedgeScaledV_def, wedgeEulerV_def, indicator_of_notMem (notMem_wBdy_inv hτ hp), zero_div]
private lemma tendsto_scaled_domain {f : ℝ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ∀ τ > 0, f τ p = 0) (hg : g p = 0) :
    Tendsto (fun τ ↦ f τ p) (𝓝[>] 0) (𝓝 (g p)) := by
  rw [hg]; exact tendsto_const_nhds.congr' <|
    eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ (hf τ hτ).symm
private lemma tendsto_U_bdy {b : ℝ → ℝ} (hb : CD2(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x)
    {u_inf : ℝ} (hu : u_inf ≠ 0) {p : ℝ × ℝ} (hΓ : p ∈ sBdy(b)) (hx : 0 < p.1) :
    Tendsto (fun τ ↦ wedgeScaledU τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDU b p)) := by
  have hbx := b_pos of21(hb) hb0 hp hx
  have heq : (fun τ ↦ wedgeScaledU τ u_inf b p) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
      (1 / (b p.1 * sW(τ,b,p.1))) * (-(b p.1 - wedgeH τ b p.1) / τ ^ 2 -
        b p.1 * (bSl b p.1 ^ 2 / (1 + sW(τ,b,p.1)))) :=
    eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
      have hpb := mem_wBdy_inv (τ := τ) hΓ
      have hnd : (p.1, τ * p.2) ∉ wDom(τ,b) :=
        disjoint_right.mp (disjoint_epigraphDomain_epigraphBoundary _) hpb
      dsimp only; rw [wedgeScaledU_def, wedgeEulerU_def, indicator_of_notMem hnd,
        indicator_of_mem hpb, zero_add, wedgeBoundaryU_def, ite_eq_right (not_le.mpr hx)]
      field_simp [hu, hτ.ne', hbx.ne', (sW_pos τ b p.1).ne',
        (by linarith [sW_pos τ b p.1] : 1 + sW(τ,b,p.1) ≠ 0)]
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ qW(τ,b,p.1))]
  have hfac : Tendsto (fun τ ↦ 1 / (b p.1 * sW(τ,b,p.1))) (𝓝[>] 0) (𝓝 (1 / b p.1)) := by
    simpa only [Pi.div_def, mul_one] using (tendsto_const_nhds (x := (1 : ℝ))).div
      (tendsto_const_nhds.mul (tendsto_sqrt_sq (bSl b p.1))) (mul_ne_zero hbx.ne' one_ne_zero)
  have hsq : Tendsto (fun τ ↦ b p.1 * (bSl b p.1 ^ 2 / (1 + sW(τ,b,p.1))))
      (𝓝[>] 0) (𝓝 (b p.1 * (bSl b p.1 ^ 2 / 2))) := tendsto_const_nhds.mul <| by
    simpa only [Pi.div_def, show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds
      (x := bSl b p.1 ^ 2)).div ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_sqrt_sq (bSl b p.1))) (by norm_num)
  have hlim : Tendsto (fun τ ↦ 1 / (b p.1 * sW(τ,b,p.1)) * (-(b p.1 - wedgeH τ b p.1) / τ ^ 2 -
      b p.1 * (bSl b p.1 ^ 2 / (1 + sW(τ,b,p.1))))) (𝓝[>] 0) (𝓝 (1 / b p.1 *
      (-(b p.1 * bSl b p.1 ^ 2 / 2 - wedgeHSDIntegral b p.1) - b p.1 * (bSl b p.1 ^ 2 / 2)))) := by
    simpa only [neg_div] using hfac.mul ((tendsto_sub_wedgeH_div_sq hb hb0 hx.le).neg.sub hsq)
  have hval : 1 / b p.1 * (-(b p.1 * bSl b p.1 ^ 2 / 2 - wedgeHSDIntegral b p.1) -
      b p.1 * (bSl b p.1 ^ 2 / 2)) = wedgeHSDU b p := by
    rw [wedgeHSDU_def, indicator_of_mem hΓ, wedgeHSDBoundaryU_def, ite_eq_right (not_le.mpr hx)]
    field_simp [hbx.ne']; ring
  exact (hval ▸ hlim).congr' heq.symm
/-- Pointwise convergence $\bar{u}^{(\tau)}(p) \to \bar{u}(p)$ for $p \in \Omega' \cup \Gamma'$
with $p.1 > 0$ (`\label{2.57}`–`\label{2.58}`). -/
theorem tendsto_wedgeScaledU_of_pos {b : ℝ → ℝ} (hb : CD2(b)) (hb0 : b 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl b x) {u_inf : ℝ} (hu : u_inf ≠ 0) {p : ℝ × ℝ}
    (hdom : p ∈ sDom(b) ∪ sBdy(b)) (hx : 0 < p.1) :
    Tendsto (fun τ ↦ wedgeScaledU τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDU b p)) :=
  hdom.elim (fun hΩ ↦ tendsto_scaled_domain (fun _ hτ ↦ wedgeScaledU_eq_zero_of_mem_domain hτ hΩ)
    (by rw [wedgeHSDU_def, indicator_of_notMem (not_sBdy_of_sDom hΩ)]))
    fun hΓ ↦ tendsto_U_bdy hb hb0 hp hu hΓ hx
/-- Pointwise convergence $\bar{u}^{(\tau)}(p) \to \bar{u}(p)$ on $\Omega' \cup \Gamma'$. -/
theorem tendsto_wedgeScaledU_of_mem {b : ℝ → ℝ} (hb : CD2(b)) (hb0 : b 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl b x) {u_inf : ℝ} (hu : u_inf ≠ 0) {p : ℝ × ℝ}
    (hdom : p ∈ sDom(b) ∪ sBdy(b)) :
    Tendsto (fun τ ↦ wedgeScaledU τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDU b p)) := by
  rcases hdom with hΩ | hΓ
  · exact tendsto_scaled_domain (fun _ hτ ↦ wedgeScaledU_eq_zero_of_mem_domain hτ hΩ)
      (by rw [wedgeHSDU_def, indicator_of_notMem (not_sBdy_of_sDom hΩ)])
  rcases eq_or_lt_of_le (mem_wedgeScaledBoundary.mp hΓ).1 with hx0 | hxp
  · have heq : (fun τ ↦ wedgeScaledU τ u_inf b p) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
        -(bSl b 0 ^ 2) / qW(τ,b,0) := eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
      have hpb := mem_wBdy_inv (τ := τ) hΓ
      have hnd : (p.1, τ * p.2) ∉ wDom(τ,b) :=
        disjoint_right.mp (disjoint_epigraphDomain_epigraphBoundary _) hpb
      dsimp only; rw [wedgeScaledU_def, wedgeEulerU_def, indicator_of_notMem hnd,
        indicator_of_mem hpb, zero_add, ← hx0, wedgeBoundaryU_def, ite_eq_left le_rfl]
      field_simp [hu, hτ.ne', (by positivity : qW(τ,b,0) ≠ 0)]; ring
    have hlim : Tendsto (fun τ ↦ -(bSl b 0 ^ 2) / qW(τ,b,0)) (𝓝[>] 0) (𝓝 (wedgeHSDU b p)) := by
      simpa [Pi.div_def, wedgeHSDU_def, indicator_of_mem hΓ, ← hx0, wedgeHSDBoundaryU_def] using
        (tendsto_const_nhds (x := -(bSl b 0 ^ 2))).div (tendsto_q_sq (bSl b 0)) one_ne_zero
    exact hlim.congr' heq.symm
  · exact tendsto_U_bdy hb hb0 hp hu hΓ hxp
private lemma tendsto_V_bdy {b : ℝ → ℝ} (hb : CD1(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x)
    {u_inf : ℝ} (hu : u_inf ≠ 0) {p : ℝ × ℝ} (hΓ : p ∈ sBdy(b)) (hx : 0 < p.1) :
    Tendsto (fun τ ↦ wedgeScaledV τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDV b p)) := by
  have hbx := b_pos hb hb0 hp hx
  have heq : (fun τ ↦ wedgeScaledV τ u_inf b p) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
      bSl b p.1 * wedgeH τ b p.1 / (b p.1 * sW(τ,b,p.1)) :=
    eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
      dsimp only; rw [wedgeScaledV_def, wedgeEulerV_def,
        indicator_of_mem (mem_wBdy_inv (τ := τ) hΓ), wedgeBoundaryV_def, wedgeBoundaryU_def,
        ite_eq_right (not_le.mpr hx)]
      field_simp [hu, hτ.ne', hbx.ne', (sW_pos τ b p.1).ne']
  have hlim : Tendsto (fun τ ↦ bSl b p.1 * wedgeH τ b p.1 / (b p.1 * sW(τ,b,p.1)))
      (𝓝[>] 0) (𝓝 (bSl b p.1 * b p.1 / (b p.1 * 1))) := by
    simpa only [Pi.div_def] using ((tendsto_const_nhds (x := bSl b p.1)).mul
      (tendsto_wedgeH hb hb0 hx.le)).div ((tendsto_const_nhds (x := b p.1)).mul
        (tendsto_sqrt_sq (bSl b p.1))) (mul_ne_zero hbx.ne' one_ne_zero)
  have hval : bSl b p.1 * b p.1 / (b p.1 * 1) = wedgeHSDV b p := by
    rw [wedgeHSDV_def, indicator_of_mem hΓ]; field_simp [hbx.ne']
  exact (hval ▸ hlim).congr' heq.symm
/-- Pointwise convergence $\bar{v}^{(\tau)}(p) \to \bar{v}(p)$ for $p \in \Omega' \cup \Gamma'$
with $p.1 > 0$ (`\label{2.59}`). -/
theorem tendsto_wedgeScaledV_of_pos {b : ℝ → ℝ} (hb : CD1(b)) (hb0 : b 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl b x) {u_inf : ℝ} (hu : u_inf ≠ 0) {p : ℝ × ℝ}
    (hdom : p ∈ sDom(b) ∪ sBdy(b)) (hx : 0 < p.1) :
    Tendsto (fun τ ↦ wedgeScaledV τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDV b p)) :=
  hdom.elim (fun hΩ ↦ tendsto_scaled_domain (fun _ hτ ↦ wedgeScaledV_eq_zero_of_mem_domain hτ hΩ)
    (by rw [wedgeHSDV_def, indicator_of_notMem (not_sBdy_of_sDom hΩ)]))
    fun hΓ ↦ tendsto_V_bdy hb hb0 hp hu hΓ hx
/-- Pointwise convergence $\bar{v}^{(\tau)}(p) \to \bar{v}(p)$ on $\Omega' \cup \Gamma'$. -/
theorem tendsto_wedgeScaledV_of_mem {b : ℝ → ℝ} (hb : CD1(b)) (hb0 : b 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl b x) {u_inf : ℝ} (hu : u_inf ≠ 0) {p : ℝ × ℝ}
    (hdom : p ∈ sDom(b) ∪ sBdy(b)) :
    Tendsto (fun τ ↦ wedgeScaledV τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDV b p)) := by
  rcases hdom with hΩ | hΓ
  · exact tendsto_scaled_domain (fun _ hτ ↦ wedgeScaledV_eq_zero_of_mem_domain hτ hΩ)
      (by rw [wedgeHSDV_def, indicator_of_notMem (not_sBdy_of_sDom hΩ)])
  rcases eq_or_lt_of_le (mem_wedgeScaledBoundary.mp hΓ).1 with hx0 | hxp
  · have heq : (fun τ ↦ wedgeScaledV τ u_inf b p) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
        bSl b 0 / qW(τ,b,0) := eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
      dsimp only; rw [wedgeScaledV_def, wedgeEulerV_def,
        indicator_of_mem (mem_wBdy_inv (τ := τ) hΓ), ← hx0, wedgeBoundaryV_def, wedgeBoundaryU_def,
        ite_eq_left le_rfl]
      field_simp [hu, hτ.ne', (by positivity : qW(τ,b,0) ≠ 0)]
    have hlim : Tendsto (fun τ ↦ bSl b 0 / qW(τ,b,0)) (𝓝[>] 0) (𝓝 (wedgeHSDV b p)) := by
      simpa [Pi.div_def, wedgeHSDV_def, indicator_of_mem hΓ, ← hx0] using
        (tendsto_const_nhds (x := bSl b 0)).div (tendsto_q_sq (bSl b 0)) one_ne_zero
    exact hlim.congr' heq.symm
  · exact tendsto_V_bdy hb hb0 hp hu hΓ hxp
/-- On $\Omega' \cup \Gamma'$, $\bar{E}^{(\tau)}$ equals $\bar{E}_\infty = \bar{E}$ identically
for all $\tau > 0$ (`\label{2.60}`). -/
theorem wedgeScaledE_eq {γ K τ u_inf : ℝ} (hγ1 : γ ≠ 1) (hK : K ≠ 0) (hτ : 0 < τ) (hu : u_inf ≠ 0)
    {b : ℝ → ℝ} {p : ℝ × ℝ} (hdom : p ∈ sDom(b) ∪ sBdy(b)) :
    wedgeScaledE γ K τ u_inf b p = wedgeHSDE γ K b p := by
  have hdw : (p.1, τ * p.2) ∈ wDom(τ,b) ∪ wBdy(τ,b) :=
    hdom.imp (mem_wDom_inv hτ) (mem_wBdy_inv (τ := τ))
  rw [wedgeScaledE_def, wedgeEulerE_def, indicator_of_mem hdw, wedgeHSDE_def,
    indicator_of_mem hdom, scaledOncomingEnthalpy_eq hγ1 hK hτ.ne' hu]
/-- Convergence $\bar{E}^{(\tau)}(p) \to \bar{E}(p)$ on $\Omega' \cup \Gamma'$ (`\label{2.60}`). -/
theorem tendsto_wedgeScaledE {γ K u_inf : ℝ} (hγ1 : γ ≠ 1) (hK : K ≠ 0) (hu : u_inf ≠ 0)
    {b : ℝ → ℝ} {p : ℝ × ℝ} (hdom : p ∈ sDom(b) ∪ sBdy(b)) :
    Tendsto (fun τ ↦ wedgeScaledE γ K τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDE γ K b p)) :=
  tendsto_const_nhds.congr' <| eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦
    (wedgeScaledE_eq hγ1 hK hτ hu hdom).symm
/-- Pointwise convergence $w_p^{(\tau)}(\bar{x}) \to \bar{w}_p(\bar{x})$ for every
$\bar{x} \ge 0$ (`\label{eq225newa}`). -/
theorem tendsto_wedgeScaledWallPressure {γ K ρ_inf u_inf : ℝ} (hγ : γ ≠ 0) (hK : K ≠ 0)
    (hρ : ρ_inf ≠ 0) (hu : u_inf ≠ 0) {b : ℝ → ℝ} (hb : CD1(b)) (hb0 : b 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun τ ↦ wedgeScaledWallPressure γ K τ ρ_inf u_inf b x) (𝓝[>] 0)
      (𝓝 (wedgeHSDWallPressure γ K b x)) := by
  have heq : (fun τ ↦ wedgeScaledWallPressure γ K τ ρ_inf u_inf b x) =ᶠ[𝓝[>] (0 : ℝ)] fun τ ↦
      scaledOncomingPressure γ K +
        (bCurv b x * wedgeH τ b x + bSl b x ^ 2 * sW(τ,b,x)) / (qW(τ,b,x) * sW(τ,b,x)) :=
    eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
      have hq : 0 < qW(τ,b,x) := by positivity
      dsimp only; rw [wedgeScaledWallPressure_def, wedgeWallPressure_def,
        gamma_mul_oncomingPressure_mul_sq hγ hK, rpow_three_halves hq, oncomingPressure_def,
        scaledOncomingPressure_def]
      field_simp [hγ, hK, hτ.ne', hρ, hu, hq.ne', (Real.sqrt_pos.mpr hq).ne']
  have hlim : Tendsto (fun τ ↦ scaledOncomingPressure γ K +
      (bCurv b x * wedgeH τ b x + bSl b x ^ 2 * sW(τ,b,x)) / (qW(τ,b,x) * sW(τ,b,x))) (𝓝[>] 0)
      (𝓝 (scaledOncomingPressure γ K + (bCurv b x * b x + bSl b x ^ 2 * 1) / (1 * 1))) :=
    tendsto_const_nhds.add <| by
      simpa only [Pi.div_def] using
        (((tendsto_const_nhds (x := bCurv b x)).mul (tendsto_wedgeH hb hb0 hx)).add
          ((tendsto_const_nhds (x := bSl b x ^ 2)).mul (tendsto_sqrt_sq (bSl b x)))).div
          ((tendsto_q_sq (bSl b x)).mul (tendsto_sqrt_sq (bSl b x)))
          (mul_ne_zero one_ne_zero one_ne_zero)
  have hval : scaledOncomingPressure γ K + (bCurv b x * b x + bSl b x ^ 2 * 1) / (1 * 1) =
      wedgeHSDWallPressure γ K b x := by rw [wedgeHSDWallPressure_def]; ring
  exact (hval ▸ hlim).congr' heq.symm
private lemma aem_bdy_ind {b w : ℝ → ℝ} (hb : CD1(b)) (hw : AEMeasurable w (vR(Ici 0))) :
    AEMeasurable (sBdy(b).indicator (fun q : ℝ × ℝ ↦ w q.1)) (wedgeSimilarityRefMeasure b) := by
  have hnull : (vR(sDom(b))) sBdy(b) = 0 := by
    rw [wedgeScaledDomain_def, wedgeScaledBoundary_def,
      Measure.restrict_apply (measurableSet_epigraphBoundary hb.continuousOn),
      (disjoint_epigraphDomain_epigraphBoundary b).symm.inter_eq]; exact measure_empty
  exact ((aemeasurable_const (b := (0 : ℝ))).congr <| ae_iff.mpr <|
    measure_mono_null (fun p hp ↦ by by_contra h; exact hp (by simp [h])) hnull).add_measure
    ((aem_fst_arc hb hw).congr ((ae_mem_epigraphBoundary_graphArcMeasure hb.continuousOn).mono
      fun p hp ↦ (indicator_of_mem (show p ∈ sBdy(b) from hp) (fun q : ℝ × ℝ ↦ w q.1)).symm))
private lemma rnDeriv_ref {b w : ℝ → ℝ} (hb : CD1(b)) {c : ℝ} (hc : 0 ≤ c)
    (hw_m : AEMeasurable w (vR(Ici 0))) (hw_nn : ∀ x ≥ 0, 0 ≤ w x) :
    (fun p ↦ ((ofR(c) • vR(sDom(b)) + (graphArcMeasure b).withDensity fun p ↦ ofR(w p.1)).rnDeriv
      (wedgeSimilarityRefMeasure b) p).toReal) =ᵐ[wedgeSimilarityRefMeasure b]
      fun p ↦ ind(sBdy(b),fun q ↦ w q.1,p) + ind(sDom(b),fun _ ↦ c,p) := by
  let μ := wedgeSimilarityRefMeasure b
  have hfi := isFiniteMeasureOnCompacts_wedgeSimilarityRefMeasure hb
  let F : ℝ × ℝ → ℝ := fun p ↦ ind(sBdy(b),fun q ↦ w q.1,p) + ind(sDom(b),fun _ ↦ c,p)
  have hmΩ := measurableSet_epigraphDomain hb.continuousOn
  have hwd : ofR(c) • vR(sDom(b)) + (graphArcMeasure b).withDensity (fun p ↦ ofR(w p.1)) =
      μ.withDensity fun p ↦ ofR(F p) := by
    dsimp only [μ]; rw [wedgeSimilarityRefMeasure_def, withDensity_add_measure]; congr 1
    · rw [← withDensity_const (ofR(c))]
      exact (withDensity_congr_ae ((ae_restrict_mem hmΩ).mono fun p hpΩ ↦ by
        dsimp only [F]
        rw [indicator_of_notMem (not_sBdy_of_sDom hpΩ),
          indicator_of_mem (show p ∈ sDom(b) from hpΩ), zero_add])).symm
    · exact (withDensity_congr_ae ((ae_mem_epigraphBoundary_graphArcMeasure hb.continuousOn).mono
        fun p hpΓ ↦ by simp [F, show p ∈ sBdy(b) from hpΓ, not_sDom_of_sBdy hpΓ])).symm
  have hae : AEMeasurable (fun p ↦ ofR(F p)) μ :=
    ((aem_bdy_ind hb hw_m).add (measurable_const.aemeasurable.indicator hmΩ)).ennreal_ofReal
  filter_upwards [hwd ▸ Measure.rnDeriv_withDensity₀ μ hae] with p hrn
  rw [hrn]; refine ENNReal.toReal_ofReal (add_nonneg ?_ ?_)
  · by_cases hΓ : p ∈ sBdy(b)
    · rw [indicator_of_mem hΓ]; exact hw_nn p.1 (mem_wedgeScaledBoundary.mp hΓ).1
    · simp [hΓ]
  · by_cases hΩ : p ∈ sDom(b) <;> simp [hΩ, hc]
/-- Identification of $\mathrm{d}\bar{\varrho}^{(\tau)} / \mathrm{d}\mu$ with
`wedgeScaledDensity τ ρ_inf b` $\mu$-almost everywhere. -/
theorem rnDeriv_wedgeScaledVarrho {τ ρ_inf : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ_inf) {b : ℝ → ℝ}
    (hb : CD1(b)) (hp : ∀ x ≥ 0, 0 < bSl b x) :
    (fun p ↦ ((wedgeScaledVarrho τ ρ_inf b).rnDeriv (wedgeSimilarityRefMeasure b) p).toReal) =ᵐ[
      wedgeSimilarityRefMeasure b] wedgeScaledDensity τ ρ_inf b := by
  have h := rnDeriv_ref (w := fun x ↦ (wedgeWrho τ ρ_inf b x / ρ_inf) * sW(τ,b,x) / sH(b,x)) hb
    hτ.le (aem_scaledWt τ ρ_inf hb) fun x hx ↦ div_nonneg (mul_nonneg (div_nonneg
      (wedgeWrho_nonneg hτ.le hρ.le hb hp hx) hρ.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← wedgeScaledVarrho_eq hτ hρ hb] at h
  exact h.trans (EventuallyEq.of_eq (funext fun _ ↦ (wedgeScaledDensity_def _ _ _ _).symm))
/-- Identification of the Radon–Nikodym derivative $\mathrm{d}\bar{\varrho} / \mathrm{d}\mu$
with `wedgeHSDDensity b` $\mu$-almost everywhere. -/
theorem rnDeriv_wedgeHSDVarrho {b : ℝ → ℝ} (hb : CD1(b)) (hb0 : b 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl b x) :
    (fun p ↦ ((wedgeHSDVarrho b).rnDeriv (wedgeSimilarityRefMeasure b) p).toReal) =ᵐ[
      wedgeSimilarityRefMeasure b] wedgeHSDDensity b := by
  have h := rnDeriv_ref (w := wedgeHSDWm0 b) hb zero_le_one
    ((c_hSqrt hb hb.continuousOn).aemeasurable measurableSet_Ici)
    fun x hx ↦ div_nonneg (b_nonneg hb hb0 (fun t ht ↦ (hp t ht).le) hx) (Real.sqrt_nonneg _)
  rw [show ofR(1) • vR(sDom(b)) + (graphArcMeasure b).withDensity (fun p ↦ ofR(wedgeHSDWm0 b p.1)) =
      wedgeHSDVarrho b by simp [wedgeHSDVarrho_def, nonnegGraphDirac_def]] at h
  exact h.trans (EventuallyEq.of_eq (funext fun _ ↦ (wedgeHSDDensity_def _ _).symm))
/-- Canonical-density asymptotic $\bar{\rho}^{(\tau)}(p) - \tau \bar{\rho}(p) = o(\tau)$ as
$\tau \to 0^+$ for every $p \in \Omega' \cup \Gamma'$ (`\label{eq224new}`, `\label{2.62}`). -/
theorem wedgeScaledDensity_isLittleO {ρ_inf : ℝ} (hρ : ρ_inf ≠ 0) {b : ℝ → ℝ} (hb : CD1(b))
    (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x) {p : ℝ × ℝ} :
    (fun τ ↦ wedgeScaledDensity τ ρ_inf b p - τ * wedgeHSDDensity b p) =o[𝓝[>] 0] (fun τ ↦ τ) := by
  refine Asymptotics.isLittleO_of_tendsto'
    (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) h ↦ absurd h hτ.ne') ?_
  by_cases hΓ : p ∈ sBdy(b)
  · have hpΩ := not_sDom_of_sBdy hΓ
    rcases eq_or_lt_of_le (mem_wedgeScaledBoundary.mp hΓ).1 with hx0 | hxp
    · exact tendsto_const_nhds.congr' <| eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by
        simp [wedgeScaledDensity_def, wedgeHSDDensity_def, hΓ, hpΩ, ← hx0, wedgeHSDWm0_def, hb0]
    · have hbx := b_pos hb hb0 hp hxp; have hs0 := sH_pos b p.1
      have heq : (fun τ ↦ (wedgeScaledDensity τ ρ_inf b p - τ * wedgeHSDDensity b p) / τ) =ᶠ[
          𝓝[>] (0 : ℝ)] fun τ ↦
          (b p.1 ^ 2 * sW(τ,b,p.1)) / (wedgeH τ b p.1 * sH(b,p.1)) - b p.1 / sH(b,p.1) :=
        eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ by
          dsimp only; rw [wedgeScaledDensity_def, wedgeHSDDensity_def, indicator_of_mem hΓ,
            indicator_of_notMem hpΩ, add_zero, indicator_of_mem hΓ, indicator_of_notMem hpΩ,
            add_zero, wedgeWrho_def, ite_eq_right (not_le.mpr hxp), wedgeHSDWm0_def]
          field_simp [hτ.ne', hρ, (wedgeH_pos hb hp τ hxp).ne', hs0.ne']
      have hlim := (((tendsto_const_nhds (x := b p.1 ^ 2)).mul (tendsto_sqrt_sq (bSl b p.1))).div
        ((tendsto_wedgeH hb hb0 hxp.le).mul tendsto_const_nhds)
        (mul_ne_zero hbx.ne' hs0.ne')).sub (tendsto_const_nhds (x := b p.1 / sH(b,p.1)))
      have hval : b p.1 ^ 2 * 1 / (b p.1 * sH(b,p.1)) - b p.1 / sH(b,p.1) = 0 := by
        field_simp [hbx.ne', hs0.ne']; ring
      simpa only [Pi.div_def] using (hval ▸ hlim).congr' heq.symm
  · exact tendsto_const_nhds.congr' <| eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by
      by_cases hΩ : p ∈ sDom(b) <;> simp [wedgeScaledDensity_def, wedgeHSDDensity_def, hΓ, hΩ]
/-- Quantitative $O(\tau^3)$ Radon–Nikodym approximation on every compact $K \subset \mathbb{R}^2$
for `Measure.rnDeriv`. -/
theorem rnDeriv_wedgeScaledVarrho_compact_bound {ρ_inf : ℝ} (hρ : 0 < ρ_inf) {b : ℝ → ℝ}
    (hb : CD1(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    ∃ C ≥ 0, ∀ τ > 0, ∀ᵐ p ∂((wedgeSimilarityRefMeasure b).restrict K),
      |((wedgeScaledVarrho τ ρ_inf b).rnDeriv (wedgeSimilarityRefMeasure b) p).toReal -
        τ * ((wedgeHSDVarrho b).rnDeriv (wedgeSimilarityRefMeasure b) p).toReal| ≤ C * τ ^ 3 := by
  obtain ⟨R₀, hR₀⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 0; have hR : 0 ≤ R := le_max_right R₀ 0; have hcb := continuousOn_bSlope hb
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hcb.mono Icc_subset_Ici_self)
  have hbR := b_nonneg hb hb0 (fun t ht ↦ (hp t ht).le) hR
  refine ⟨b R * M ^ 2, mul_nonneg hbR (sq_nonneg M), fun τ hτ ↦ ?_⟩
  filter_upwards [ae_restrict_mem hK.measurableSet,
    ae_restrict_of_ae (rnDeriv_wedgeScaledVarrho hτ hρ hb hp),
    ae_restrict_of_ae (rnDeriv_wedgeHSDVarrho hb hb0 hp)] with p hpK hp1 hp2
  rw [hp1, hp2]; by_cases hΓ : p ∈ sBdy(b)
  · have hpΩ := not_sDom_of_sBdy hΓ
    rcases eq_or_lt_of_le (mem_wedgeScaledBoundary.mp hΓ).1 with hx0 | hxp
    · simp only [wedgeScaledDensity_def, wedgeHSDDensity_def, indicator_of_mem hΓ,
        indicator_of_notMem hpΩ, add_zero, ← hx0, wedgeWrho_zero, zero_div, zero_mul,
        wedgeHSDWm0_def, hb0, mul_zero, sub_self, abs_zero]; positivity
    · have hp1_le : p.1 ≤ R := by
        have hm := hR₀ ⟨p, hpK, rfl⟩; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
        exact (le_abs_self p.1).trans (hm.trans (le_max_left R₀ 0))
      have hHp := wedgeH_pos hb hp τ hxp; have hbx := b_pos hb hb0 hp hxp
      have hSp := sH_pos b p.1; have hIw := ii_Ici (c_wSqrt hb hcb τ) hxp.le
      have hS1 : 1 ≤ sH(b,p.1) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
      have h_bM (t : ℝ) (ht : t ∈ Icc 0 R) : bSl b t ^ 2 ≤ M ^ 2 := by
        have := hM t ht; rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (bSl b t), sq_abs (bSl b t)]
      have hH_ge : b p.1 / Real.sqrt (1 + τ ^ 2 * M ^ 2) ≤ wedgeH τ b p.1 := by
        rw [b_eq_int hb hb0 hxp.le, wedgeH_def, div_eq_mul_one_div,
          ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on hxp.le ((ii_Ici hcb hxp.le).mul_const _) hIw
          fun t ht ↦ ?_
        have := h_bM t ⟨ht.1, ht.2.trans hp1_le⟩; rw [mul_one_div]
        exact div_le_div_of_nonneg_left (hp t ht.1).le (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg τ]))
      have hH_le : wedgeH τ b p.1 ≤ b p.1 := by
        rw [wedgeH_def, b_eq_int hb hb0 hxp.le]
        exact intervalIntegral.integral_mono_on hxp.le hIw (ii_Ici hcb hxp.le)
          fun t ht ↦ div_le_self (hp t ht.1).le (sW_ge1 τ b t)
      have hrat1 : 1 ≤ b p.1 * sW(τ,b,p.1) / wedgeH τ b p.1 := by
        rw [le_div_iff₀ hHp, one_mul]
        exact hH_le.trans (le_mul_of_one_le_right hbx.le (sW_ge1 τ b p.1))
      have hratM : b p.1 * sW(τ,b,p.1) / wedgeH τ b p.1 ≤ 1 + τ ^ 2 * M ^ 2 := by
        have hsq : qW(τ,b,p.1) ≤ 1 + τ ^ 2 * M ^ 2 := by
          have := h_bM p.1 ⟨hxp.le, hp1_le⟩; nlinarith [sq_nonneg τ]
        calc b p.1 * sW(τ,b,p.1) / wedgeH τ b p.1
            ≤ b p.1 * Real.sqrt (1 + τ ^ 2 * M ^ 2) / (b p.1 / Real.sqrt (1 + τ ^ 2 * M ^ 2)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) hbx.le)
                (div_pos hbx (Real.sqrt_pos.mpr (by positivity))) hH_ge
          _ = 1 + τ ^ 2 * M ^ 2 := by
              rw [div_div_eq_mul_div, mul_assoc, ← sq, Real.sq_sqrt (by positivity),
                mul_div_cancel_left₀ _ hbx.ne']
      have hbx_le : b p.1 ≤ b R := by
        rw [b_eq_int hb hb0 hxp.le, b_eq_int hb hb0 hR,
          ← intervalIntegral.integral_add_adjacent_intervals (ii_Ici hcb hxp.le)
            ((hcb.mono (Icc_subset_Ici_self.trans'
              (Icc_subset_Icc_left hxp.le))).intervalIntegrable_of_Icc hp1_le)]
        linarith [intervalIntegral.integral_nonneg (μ := volume) hp1_le fun t ht ↦
          (hp t (hxp.le.trans ht.1)).le]
      have hdiff : wedgeScaledDensity τ ρ_inf b p - τ * wedgeHSDDensity b p =
          τ * (b p.1 / sH(b,p.1)) * (b p.1 * sW(τ,b,p.1) / wedgeH τ b p.1 - 1) := by
        rw [wedgeScaledDensity_def, wedgeHSDDensity_def, indicator_of_mem hΓ,
          indicator_of_notMem hpΩ, add_zero, indicator_of_mem hΓ, indicator_of_notMem hpΩ,
          add_zero, wedgeWrho_def, ite_eq_right (not_le.mpr hxp), wedgeHSDWm0_def]
        field_simp [hρ.ne', hHp.ne', hSp.ne']
      rw [hdiff, abs_of_nonneg (mul_nonneg (mul_nonneg hτ.le (div_nonneg hbx.le hSp.le))
        (sub_nonneg.mpr hrat1))]
      calc τ * (b p.1 / sH(b,p.1)) * (b p.1 * sW(τ,b,p.1) / wedgeH τ b p.1 - 1)
          ≤ τ * b R * (τ ^ 2 * M ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left
            ((div_le_self hbx.le hS1).trans hbx_le) hτ.le) (sub_le_iff_le_add.mpr (by linarith))
            (sub_nonneg.mpr hrat1) (mul_nonneg hτ.le hbR)
        _ = b R * M ^ 2 * τ ^ 3 := by ring
  · by_cases hΩ : p ∈ sDom(b)
    · rw [wedgeScaledDensity_def, wedgeHSDDensity_def, indicator_of_notMem hΓ,
        indicator_of_mem hΩ, zero_add, indicator_of_notMem hΓ, indicator_of_mem hΩ, zero_add,
        mul_one, sub_self, abs_zero]
      positivity
    · rw [wedgeScaledDensity_def, wedgeHSDDensity_def, indicator_of_notMem hΓ,
        indicator_of_notMem hΩ, add_zero, indicator_of_notMem hΓ, indicator_of_notMem hΩ,
        add_zero, mul_zero, sub_self, abs_zero]
      positivity
private lemma ae_mem_wedgeSimilarityRefMeasure {b : ℝ → ℝ} (hb : CD1(b)) :
    ∀ᵐ p ∂wedgeSimilarityRefMeasure b, p ∈ sDom(b) ∪ sBdy(b) := by
  rw [ae_iff, wedgeSimilarityRefMeasure_def, add_apply]
  have h1 : (vR(sDom(b))) (sDom(b) ∪ sBdy(b))ᶜ = 0 := by
    rw [wedgeScaledDomain_def,
      Measure.restrict_apply' (measurableSet_epigraphDomain hb.continuousOn)]
    exact measure_mono_null (fun _ ⟨h1, h2⟩ ↦ h1 (Or.inl h2)) measure_empty
  have h2 : (graphArcMeasure b) (sDom(b) ∪ sBdy(b))ᶜ = 0 := measure_mono_null
    (show (sDom(b) ∪ sBdy(b))ᶜ ⊆ sBdy(b)ᶜ from fun _ h hΓ ↦ h (Or.inr hΓ))
    (graphArcMeasure_compl_epigraphBoundary hb.continuousOn)
  change (vR(sDom(b))) (sDom(b) ∪ sBdy(b))ᶜ + (graphArcMeasure b) (sDom(b) ∪ sBdy(b))ᶜ = 0
  rw [h1, h2, add_zero]
/-- **Main Theorem 2.3 (`\label{main th for 2D}`)**: Hypersonic similarity law for steady
compressible Euler Radon measure solutions past a two-dimensional slender curved wedge. -/
theorem thm_wedge_hypersonic_similarity {γ K ρ_inf u_inf : ℝ} (hγ : 1 < γ) (hK : 0 < K)
    (hρ : 0 < ρ_inf) (hu : 0 < u_inf) {b : ℝ → ℝ} (hb : CD2(b)) (hb0 : b 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl b x)
    (hexist_euler : ∀ᶠ τ in 𝓝[>] 0, ∀ x ≥ 0,
      0 < qW(τ,b,x) ^ ((3 : ℝ) / 2) / (γ * K ^ 2) + bCurv b x * wedgeH τ b x +
        bSl b x ^ 2 * sW(τ,b,x))
    (hexist_hsd : ∀ x ≥ 0, 0 < scaledOncomingPressure γ K + bSl b x ^ 2 + b x * bCurv b x) :
    let hb1 := of21(hb); let μ := wedgeSimilarityRefMeasure b
    (∀ᶠ τ in 𝓝[>] 0, IsWedgeEulerRadonSolution γ K τ ρ_inf u_inf b hb1
      (wedgeEulerVarrho τ ρ_inf b) (wedgeEulerU τ u_inf b)
      (wedgeEulerV τ u_inf b) (wedgeEulerE γ K τ u_inf b)) ∧
    IsWedgeHSDRadonSolution γ K b hb1 (wedgeHSDVarrho b)
      (wedgeHSDU b) (wedgeHSDV b) (wedgeHSDE γ K b) ∧
    (∀ τ > 0, (fun p ↦ ((wedgeScaledVarrho τ ρ_inf b).rnDeriv μ p).toReal) =ᵐ[μ]
      wedgeScaledDensity τ ρ_inf b) ∧
    ((fun p ↦ ((wedgeHSDVarrho b).rnDeriv μ p).toReal) =ᵐ[μ] wedgeHSDDensity b) ∧
    (∀ᵐ p ∂μ,
      Tendsto (fun τ ↦ wedgeScaledU τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDU b p)) ∧
      Tendsto (fun τ ↦ wedgeScaledV τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDV b p)) ∧
      Tendsto (fun τ ↦ wedgeScaledE γ K τ u_inf b p) (𝓝[>] 0) (𝓝 (wedgeHSDE γ K b p)) ∧
      (fun τ ↦ wedgeScaledDensity τ ρ_inf b p - τ * wedgeHSDDensity b p) =o[𝓝[>] 0] (fun τ ↦ τ)) ∧
    (∀ K_set : Set (ℝ × ℝ), IsCompact K_set → ∃ C ≥ 0, ∀ τ > 0,
      ∀ᵐ p ∂(μ.restrict K_set),
        |((wedgeScaledVarrho τ ρ_inf b).rnDeriv μ p).toReal -
          τ * ((wedgeHSDVarrho b).rnDeriv μ p).toReal| ≤ C * τ ^ 3) ∧
    (∀ x ≥ 0, Tendsto (fun τ ↦ wedgeScaledWallPressure γ K τ ρ_inf u_inf b x)
      (𝓝[>] 0) (𝓝 (wedgeHSDWallPressure γ K b x))) := by
  intro hb1 μ; have hγ0 : γ ≠ 0 := by linarith
  refine ⟨?_, thm_wedge_hsd_solution hγ hK hb hb0 hp hexist_hsd,
    fun τ hτ ↦ rnDeriv_wedgeScaledVarrho hτ hρ hb1 hp, rnDeriv_wedgeHSDVarrho hb1 hb0 hp, ?_,
    fun _ hKs ↦ rnDeriv_wedgeScaledVarrho_compact_bound hρ hb1 hb0 hp hKs,
    fun _ hx ↦ tendsto_wedgeScaledWallPressure hγ0 hK.ne' hρ.ne' hu.ne' hb1 hb0 hx⟩
  · filter_upwards [self_mem_nhdsWithin, hexist_euler] with τ hτ hex
    exact thm_wedge_euler_solution hγ hK hτ hρ hu hb hb0 hp hex
  · filter_upwards [ae_mem_wedgeSimilarityRefMeasure hb1] with p hdom
    exact ⟨tendsto_wedgeScaledU_of_mem hb hb0 hp hu.ne' hdom,
      tendsto_wedgeScaledV_of_mem hb1 hb0 hp hu.ne' hdom,
      tendsto_wedgeScaledE hγ.ne' hK.ne' hu.ne' hdom,
      wedgeScaledDensity_isLittleO hρ.ne' hb1 hb0 hp⟩
/-! ### 3. Appendix B: Classical vs. distributional $\tau$-factor (`\label{appendixfactor}`) -/
private lemma hasDerivAt_fst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    HasDerivAt (fun x ↦ f (x, p.2)) (partialX f p) p.1 := by
  rw [partialX_eq_fderiv hf]
  exact (hf.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
private lemma hasDerivAt_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    HasDerivAt (fun y ↦ f (p.1, y)) (partialY f p) p.2 := by
  rw [partialY_eq_fderiv hf]
  exact (hf.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
private lemma partialY_comp_scale {φ_bar : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ_bar) (τ : ℝ)
    (p : ℝ × ℝ) :
    partialY (φ_bar ∘ wedgeScaleMap τ) p = τ⁻¹ * partialY φ_bar (wedgeScaleMap τ p) := by
  have hc := (hasDerivAt_snd hφ (wedgeScaleMap τ p)).comp p.2 ((hasDerivAt_id p.2).div_const τ)
  rw [mul_comm] at hc; rw [partialY_def]
  simpa [wedgeScaleMap_def, Function.comp_def] using hc.deriv
private lemma integral_Ici_div {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ y in Ici (0 : ℝ), g (y / τ) = τ * ∫ y_bar in Ici (0 : ℝ), g y_bar := by
  have hmap : Measure.map (fun y : ℝ ↦ y / τ) (vR(Ici (0 : ℝ))) = ofR(τ) • vR(Ici (0 : ℝ)) := by
    have hm : Measurable (fun y : ℝ ↦ y / τ) := measurable_id.div_const τ
    ext s hs; rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm),
      show (fun y : ℝ ↦ y / τ) ⁻¹' s ∩ Ici 0 = (fun y : ℝ ↦ τ⁻¹ * y) ⁻¹' (s ∩ Ici 0) by
        ext y; simp [div_eq_inv_mul, mul_nonneg_iff_of_pos_left (inv_pos.mpr hτ)],
      Real.volume_preimage_mul_left (inv_ne_zero hτ.ne'), inv_inv, abs_of_pos hτ, smul_apply,
      smul_eq_mul, Measure.restrict_apply hs]
  have h1 := integral_map (μ := vR(Ici (0 : ℝ))) (measurable_id.div_const τ).aemeasurable
    hg.aestronglyMeasurable
  simp only [id_eq] at h1
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hτ.le, smul_eq_mul] at h1; exact h1.symm
/-- **Appendix B (`\label{appendixfactor}`, `\label{A.4}`, `\label{A.5}`)**: Exact $\tau$-factor
relation between the classical divergence operator on $(\bar{x}, \bar{y})$ and the distributional
weak form on $\Omega$ vs $\Omega'$ under $\varphi(x, y) = \bar{\varphi}(x, y/\tau)$. -/
theorem appendix_classical_vs_distributional_scaling {b : ℝ → ℝ} (hb : CD1(b)) {τ : ℝ} (hτ : 0 < τ)
    (α : ℝ) {f_x f_y f_x_bar f_y_bar : ℝ × ℝ → ℝ}
    (hf_x_d : ContDiff ℝ 1 f_x_bar) (hf_y_d : ContDiff ℝ 1 f_y_bar)
    (hf_x_eq : ∀ p, f_x p = α * f_x_bar (wedgeScaleMap τ p))
    (hf_y_eq : ∀ p, f_y p = α * τ * f_y_bar (wedgeScaleMap τ p))
    (c_in c_in_bar : ℝ) (hc_in : c_in = α * c_in_bar)
    {φ_bar : ℝ × ℝ → ℝ} (hφ_bar : ContDiff ℝ 1 φ_bar) (hφc : HasCompactSupport φ_bar) :
    let φ : ℝ × ℝ → ℝ := φ_bar ∘ wedgeScaleMap τ
    (∀ q : ℝ × ℝ, partialX f_x (q.1, τ * q.2) + partialY f_y (q.1, τ * q.2) =
      α * (partialX f_x_bar q + partialY f_y_bar q)) ∧
    ((∫ p in wDom(τ,b), f_x p * partialX φ p + f_y p * partialY φ p) +
        (∫ y in Ici (0 : ℝ), c_in * φ (0, y)) =
      α * τ * ((∫ q in sDom(b), f_x_bar q * partialX φ_bar q + f_y_bar q * partialY φ_bar q) +
        (∫ y_bar in Ici (0 : ℝ), c_in_bar * φ_bar (0, y_bar)))) ∧
    IntegrableOn (fun q ↦ f_x_bar q * partialX φ_bar q + f_y_bar q * partialY φ_bar q)
      (sDom(b)) := by
  intro φ; let G : ℝ × ℝ → ℝ := fun q ↦ f_x_bar q * partialX φ_bar q + f_y_bar q * partialY φ_bar q
  have hGc : Continuous G := (hf_x_d.continuous.mul (continuous_partialX hφ_bar)).add
    (hf_y_d.continuous.mul (continuous_partialY hφ_bar))
  have hGs : HasCompactSupport G := (hasCompactSupport_partialX hφ_bar hφc).mul_left.add
    (hasCompactSupport_partialY hφ_bar hφc).mul_left
  refine ⟨fun q ↦ ?_, ?_, (hGc.integrable_of_hasCompactSupport hGs).integrableOn⟩
  · have hdX : HasDerivAt (fun x ↦ f_x (x, τ * q.2)) (α * partialX f_x_bar q) q.1 :=
      ((hasDerivAt_fst hf_x_d q).const_mul α).congr_of_eventuallyEq <| Eventually.of_forall fun x ↦
        by simp [hf_x_eq, wedgeScaleMap_def, mul_div_cancel_left₀ _ hτ.ne']
    have hdY : HasDerivAt (fun y ↦ f_y (q.1, y)) (α * partialY f_y_bar q) (τ * q.2) := by
      have hd1 : HasDerivAt (fun y ↦ f_y_bar (q.1, y)) (partialY f_y_bar q) (τ * q.2 / τ) := by
        simpa [mul_div_cancel_left₀ _ hτ.ne'] using hasDerivAt_snd hf_y_d q
      exact ((show α * τ * (partialY f_y_bar q * (1 / τ)) = α * partialY f_y_bar q by
        field_simp [hτ.ne']) ▸ (hd1.comp (τ * q.2)
          ((hasDerivAt_id (τ * q.2)).div_const τ)).const_mul (α * τ)).congr_of_eventuallyEq <|
        Eventually.of_forall fun y ↦ by simp [hf_y_eq, wedgeScaleMap_def]
    rw [partialX_def, hdX.deriv, partialY_def, hdY.deriv]; ring
  · have hbulk : ∫ p in wDom(τ,b), f_x p * partialX φ p + f_y p * partialY φ p =
        α * τ * ∫ q in sDom(b), G q := by
      have hpt (p : ℝ × ℝ) : f_x p * partialX φ p + f_y p * partialY φ p =
          α * G (wedgeScaleMap τ p) := by
        have hpx : partialX φ p = partialX φ_bar (wedgeScaleMap τ p) := by
          dsimp only [φ]; rw [partialX_def, partialX_def]; simp [wedgeScaleMap_def]
        rw [hf_x_eq, hf_y_eq, hpx, partialY_comp_scale hφ_bar τ]; dsimp only [G]
        field_simp [hτ.ne']
      simp_rw [hpt, MeasureTheory.integral_const_mul]
      rw [← integral_map (m_scale τ).aemeasurable hGc.aestronglyMeasurable,
        map_scale_dom hτ hb.continuousOn, integral_smul_measure,
        ENNReal.toReal_ofReal hτ.le, smul_eq_mul]; ring
    have hinlet : ∫ y in Ici (0 : ℝ), c_in * φ (0, y) =
        α * τ * ∫ y_bar in Ici (0 : ℝ), c_in_bar * φ_bar (0, y_bar) := by
      have hg : Continuous (fun y : ℝ ↦ φ_bar (0, y)) :=
        hφ_bar.continuous.comp (continuous_const.prodMk continuous_id)
      rw [hc_in]; simp_rw [show ∀ y, φ (0, y) = φ_bar (0, y / τ) from fun _ ↦ rfl,
        MeasureTheory.integral_const_mul]; rw [integral_Ici_div hτ hg]; ring
    rw [hbulk, hinlet]; ring
/-- Gauss–Green classical-to-weak integration-by-parts identity (`\label{B.4}`) on `wedgeDomain τ b`
for a $C^1$ flux pair `(f_x, f_y)`. -/
theorem appendix_gauss_green_flux {b : ℝ → ℝ} (hb : CD1(b)) (hb0 : b 0 = 0)
    (hnn : ∀ x ≥ 0, 0 ≤ bSl b x) {τ : ℝ} (hτ : 0 ≤ τ) {f_x f_y : ℝ × ℝ → ℝ}
    (hf_x : ContDiff ℝ 1 f_x) (hf_y : ContDiff ℝ 1 f_y) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ p in wDom(τ,b), φ p * (partialX f_x p + partialY f_y p) =
      (∫ x in Ici (0 : ℝ),
        (τ * bSl b x * f_x (x, τ * b x) - f_y (x, τ * b x)) * φ (x, τ * b x)) -
      (∫ y in Ici (0 : ℝ), f_x (0, y) * φ (0, y)) -
      ∫ p in wDom(τ,b), f_x p * partialX φ p + f_y p * partialY φ p := by
  have hg := contDiffOn_const_mul_Ici hb τ
  have hgnn : ∀ x ≥ 0, 0 ≤ τ * b x := fun x hx ↦ mul_nonneg hτ (b_nonneg hb hb0 hnn hx)
  have hX := integral_epigraph_partialX hg (by simp [hb0]) hgnn
    (hf_x.mul hφ).contDiffOn hφc.mul_left
  have hY := integral_epigraph_partialY hg hgnn (hf_y.mul hφ) hφc.mul_left
  rw [← wedgeDomain_def] at hX hY
  have hpX (p) : partialX (fun q ↦ f_x q * φ q) p = partialX f_x p * φ p + f_x p * partialX φ p :=
    ((hasDerivAt_fst hf_x p).mul (hasDerivAt_fst hφ p)).deriv
  have hpY (p) : partialY (fun q ↦ f_y q * φ q) p = partialY f_y p * φ p + f_y p * partialY φ p :=
    ((hasDerivAt_snd hf_y p).mul (hasDerivAt_snd hφ p)).deriv
  have hIO (g₁ g₂ : ℝ × ℝ → ℝ) (h1 : Continuous g₁) (h2 : Continuous g₂)
      (hs : HasCompactSupport (fun p ↦ g₁ p * g₂ p)) :
      IntegrableOn (fun p ↦ g₁ p * g₂ p) (wDom(τ,b)) volume :=
    ((h1.mul h2).integrable_of_hasCompactSupport hs).integrableOn
  have hi1 := hIO _ _ (continuous_partialX hf_x) hφ.continuous hφc.mul_left
  have hi2 :=
    hIO _ _ hf_x.continuous (continuous_partialX hφ) (hasCompactSupport_partialX hφ hφc).mul_left
  have hi3 := hIO _ _ (continuous_partialY hf_y) hφ.continuous hφc.mul_left
  have hi4 :=
    hIO _ _ hf_y.continuous (continuous_partialY hφ) (hasCompactSupport_partialY hφ hφc).mul_left
  simp_rw [hpX] at hX; simp_rw [hpY] at hY
  rw [integral_add hi1 hi2] at hX; rw [integral_add hi3 hi4] at hY
  have hvol : ∫ p in wDom(τ,b), φ p * (partialX f_x p + partialY f_y p) =
      (∫ p in wDom(τ,b), partialX f_x p * φ p) + (∫ p in wDom(τ,b), partialY f_y p * φ p) :=
    (setIntegral_congr_fun (measurableSet_epigraphDomain hg.continuousOn) fun _ _ ↦ by ring).trans
      (integral_add hi1 hi3)
  obtain ⟨R, hR, hRsupp⟩ := exists_support_radius hφc
  have h0 (x : ℝ) (hx : x ≥ R) : φ (x, τ * b x) = 0 :=
    image_eq_zero_of_notMem_tsupport (hRsupp _ (Or.inl (hx.trans (le_abs_self x))))
  have hb_eq : ∫ x in Ici (0 : ℝ),
      derivWithin (fun t ↦ τ * b t) (Ici 0) x * (f_x (x, τ * b x) * φ (x, τ * b x)) =
      ∫ x in (0 : ℝ)..R, τ * bSl b x * f_x (x, τ * b x) * φ (x, τ * b x) :=
    (setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by simp [h0 x hx]).trans <|
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hR.le] at hx; rw [derivWithin_const_mul_Ici hb τ hx.1]; ring
  have hby : ∫ x in Ici (0 : ℝ), f_y (x, τ * b x) * φ (x, τ * b x) =
      ∫ x in (0 : ℝ)..R, f_y (x, τ * b x) * φ (x, τ * b x) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by simp [h0 x hx]
  have hbd : ∫ x in Ici (0 : ℝ),
      (τ * bSl b x * f_x (x, τ * b x) - f_y (x, τ * b x)) * φ (x, τ * b x) =
      ∫ x in (0 : ℝ)..R, (τ * bSl b x * f_x (x, τ * b x) - f_y (x, τ * b x)) * φ (x, τ * b x) :=
    setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by simp [h0 x hx]
  have hbc : ContinuousOn (fun x ↦ (x, τ * b x)) (Icc 0 R) :=
    continuousOn_id.prodMk (continuousOn_const.mul (hb.continuousOn.mono Icc_subset_Ici_self))
  have hic1 : IntervalIntegrable (fun x ↦ τ * bSl b x * f_x (x, τ * b x) * φ (x, τ * b x))
      volume 0 R := (((continuousOn_const.mul ((continuousOn_bSlope hb).mono
        Icc_subset_Ici_self)).mul (hf_x.continuous.comp_continuousOn hbc)).mul
        (hφ.continuous.comp_continuousOn hbc)).intervalIntegrable_of_Icc hR.le
  have hic2 : IntervalIntegrable (fun x ↦ f_y (x, τ * b x) * φ (x, τ * b x)) volume 0 R :=
    ((hf_y.continuous.comp_continuousOn hbc).mul
      (hφ.continuous.comp_continuousOn hbc)).intervalIntegrable_of_Icc hR.le
  have hsub : ∫ x in (0 : ℝ)..R,
      (τ * bSl b x * f_x (x, τ * b x) - f_y (x, τ * b x)) * φ (x, τ * b x) =
      (∫ x in (0 : ℝ)..R, τ * bSl b x * f_x (x, τ * b x) * φ (x, τ * b x)) -
        ∫ x in (0 : ℝ)..R, f_y (x, τ * b x) * φ (x, τ * b x) :=
    (intervalIntegral.integral_congr fun _ _ ↦ by ring).trans
      (intervalIntegral.integral_sub hic1 hic2)
  rw [hb_eq] at hX; rw [hby] at hY; linarith [hX, hY, hvol, integral_add hi2 hi4, hbd, hsub]
/-- **Appendix B (`\label{A.7}` vs `\label{A.8}`)**: Simultaneous classical vs. distributional
$\tau$-factor scaling across the steady compressible Euler mass (`(1, \tau)`), $x$-momentum
(`(\tau^2, \tau^3)`), $y$-momentum (`(\tau, \tau^2)`), and energy (`(\tau^2, \tau^3)`)
conservation laws. -/
theorem appendix_euler_classical_vs_distributional_factors {b : ℝ → ℝ} (hb : CD1(b))
    {γ K τ ρ_inf u_inf : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hK : K ≠ 0) (hτ : 0 < τ)
    (hρ : ρ_inf ≠ 0) (hu : u_inf ≠ 0) {ρ_b u_b v_b E_b φ_b : ℝ × ℝ → ℝ}
    (hρb : ContDiff ℝ 1 ρ_b) (hub : ContDiff ℝ 1 u_b) (hvb : ContDiff ℝ 1 v_b)
    (hEb : ContDiff ℝ 1 E_b) (hφb : ContDiff ℝ 1 φ_b) (hφbc : HasCompactSupport φ_b) :
    let S := wedgeScaleMap τ; let φ := φ_b ∘ S; let ρ p := ρ_inf * ρ_b (S p)
    let u p := u_inf * (1 + τ ^ 2 * u_b (S p)); let v p := u_inf * τ * v_b (S p)
    let E p := (1 / 2) * u_inf ^ 2 * (1 + τ ^ 2 * E_b (S p))
    let p_sc p := eulerPressure2D γ (ρ p) (u p) (v p) (E p)
    let p_b q := scaledEulerPressure2D γ τ (ρ_b q) (u_b q) (v_b q) (E_b q)
    let fx0 p := ρ p * u p; let fy0 p := ρ p * v p
    let fx0_b q := ρ_b q * (1 + τ ^ 2 * u_b q); let fy0_b q := ρ_b q * v_b q
    let fx1 p := ρ p * u p * (u p - u_inf) + p_sc p; let fy1 p := ρ p * (u p - u_inf) * v p
    let fx1_b q := ρ_b q * u_b q * (1 + τ ^ 2 * u_b q) + p_b q; let fy1_b q := ρ_b q * u_b q * v_b q
    let fx2 p := ρ p * u p * v p; let fy2 p := ρ p * v p ^ 2 + p_sc p
    let fx2_b q := ρ_b q * v_b q * (1 + τ ^ 2 * u_b q); let fy2_b q := ρ_b q * v_b q ^ 2 + p_b q
    let fx3 p := ρ p * u p * (E p - u_inf ^ 2 / 2); let fy3 p := ρ p * v p * (E p - u_inf ^ 2 / 2)
    let fx3_b q := ρ_b q * (1 + τ ^ 2 * u_b q) * E_b q; let fy3_b q := ρ_b q * v_b q * E_b q
    let c0 := ρ_inf * u_inf; let c1 := oncomingPressure γ K τ ρ_inf u_inf
    let c3 := ρ_inf * u_inf * (oncomingEnthalpy γ K τ u_inf - u_inf ^ 2 / 2)
    (∀ q, partialX fx0 (q.1, τ * q.2) + partialY fy0 (q.1, τ * q.2) =
        c0 * (partialX fx0_b q + partialY fy0_b q)) ∧
    ((∫ p in wDom(τ,b), fx0 p * partialX φ p + fy0 p * partialY φ p) +
        (∫ y in Ici (0 : ℝ), c0 * φ (0, y)) = c0 * τ *
        ((∫ q in sDom(b), fx0_b q * partialX φ_b q + fy0_b q * partialY φ_b q) +
          ∫ y in Ici (0 : ℝ), 1 * φ_b (0, y))) ∧
    (∀ q, partialX fx1 (q.1, τ * q.2) + partialY fy1 (q.1, τ * q.2) =
        (ρ_inf * u_inf ^ 2 * τ ^ 2) * (partialX fx1_b q + partialY fy1_b q)) ∧
    ((∫ p in wDom(τ,b), fx1 p * partialX φ p + fy1 p * partialY φ p) +
        (∫ y in Ici (0 : ℝ), c1 * φ (0, y)) = (ρ_inf * u_inf ^ 2 * τ ^ 3) *
        ((∫ q in sDom(b), fx1_b q * partialX φ_b q + fy1_b q * partialY φ_b q) +
          ∫ y in Ici (0 : ℝ), scaledOncomingPressure γ K * φ_b (0, y))) ∧
    (∀ q, partialX fx2 (q.1, τ * q.2) + partialY fy2 (q.1, τ * q.2) =
        (ρ_inf * u_inf ^ 2 * τ) * (partialX fx2_b q + partialY fy2_b q)) ∧
    ((∫ p in wDom(τ,b), fx2 p * partialX φ p + fy2 p * partialY φ p) +
        (∫ y in Ici (0 : ℝ), (0 : ℝ) * φ (0, y)) = (ρ_inf * u_inf ^ 2 * τ ^ 2) *
        ((∫ q in sDom(b), fx2_b q * partialX φ_b q + fy2_b q * partialY φ_b q) +
          ∫ y in Ici (0 : ℝ), (0 : ℝ) * φ_b (0, y))) ∧
    (∀ q, partialX fx3 (q.1, τ * q.2) + partialY fy3 (q.1, τ * q.2) =
        ((1 / 2) * ρ_inf * u_inf ^ 3 * τ ^ 2) * (partialX fx3_b q + partialY fy3_b q)) ∧
    ((∫ p in wDom(τ,b), fx3 p * partialX φ p + fy3 p * partialY φ p) +
        (∫ y in Ici (0 : ℝ), c3 * φ (0, y)) = ((1 / 2) * ρ_inf * u_inf ^ 3 * τ ^ 3) *
        ((∫ q in sDom(b), fx3_b q * partialX φ_b q + fy3_b q * partialY φ_b q) +
          ∫ y in Ici (0 : ℝ), scaledOncomingEnthalpy γ K * φ_b (0, y))) := by
  intro S φ ρ u v E p_sc p_b fx0 fy0 fx0_b fy0_b fx1 fy1 fx1_b fy1_b fx2 fy2 fx2_b fy2_b
    fx3 fy3 fx3_b fy3_b c0 c1 c3
  have hp_cd : ContDiff ℝ 1 p_b := (contDiff_const.mul hρb).mul <|
    ((hEb.sub (contDiff_const.mul hub)).sub (hvb.pow 2)).sub (contDiff_const.mul (hub.pow 2))
  have hp_eq (p : ℝ × ℝ) : p_sc p = ρ_inf * u_inf ^ 2 * τ ^ 2 * p_b (S p) := by
    have h := scaledEulerPressure2D_eq_of_scaling hγ0 hK hτ.ne' hρ hu (ρ := ρ p) (u := u p)
      (v := v p) (E := E p)
    rw [gamma_mul_oncomingPressure_mul_sq hγ0 hK, div_eq_iff (mul_ne_zero
      (mul_ne_zero hρ (pow_ne_zero 2 hu)) (pow_ne_zero 2 hτ.ne'))] at h
    dsimp only [p_sc, p_b]; rw [h, mul_comm]; congr 1
    dsimp only [scaledEulerPressure2D_def, ρ, u, v, E]
    field_simp [hγ0, sub_ne_zero.mpr hγ1, hρ, hu, hτ.ne']; ring
  have h1u : ContDiff ℝ 1 (fun q ↦ 1 + τ ^ 2 * u_b q) := contDiff_const.add (contDiff_const.mul hub)
  have h0 := appendix_classical_vs_distributional_scaling hb hτ c0 (f_x := fx0) (f_y := fy0)
    (hρb.mul h1u) (hρb.mul hvb) (fun p ↦ by dsimp only [fx0, fx0_b, ρ, u, c0]; ring)
    (fun p ↦ by dsimp only [fy0, fy0_b, ρ, v, c0]; ring) c0 1 (by ring) hφb hφbc
  have hc1 : c1 = (ρ_inf * u_inf ^ 2 * τ ^ 2) * scaledOncomingPressure γ K := by
    dsimp only [c1]; rw [oncomingPressure_def, scaledOncomingPressure_def]; field_simp [hγ0, hK]
  have h1 := appendix_classical_vs_distributional_scaling hb hτ (ρ_inf * u_inf ^ 2 * τ ^ 2)
    (f_x := fx1) (f_y := fy1) ((hρb.mul hub).mul h1u |>.add hp_cd) ((hρb.mul hub).mul hvb)
    (fun p ↦ by dsimp only [fx1, fx1_b]; rw [hp_eq p]; dsimp only [ρ, u]; ring)
    (fun p ↦ by dsimp only [fy1, fy1_b, ρ, u, v]; ring)
    c1 (scaledOncomingPressure γ K) hc1 hφb hφbc
  have h2 := appendix_classical_vs_distributional_scaling hb hτ (ρ_inf * u_inf ^ 2 * τ)
    (f_x := fx2) (f_y := fy2) ((hρb.mul hvb).mul h1u) ((hρb.mul (hvb.pow 2)).add hp_cd)
    (fun p ↦ by dsimp only [fx2, fx2_b, ρ, u, v]; ring)
    (fun p ↦ by dsimp only [fy2, fy2_b]; rw [hp_eq p]; dsimp only [ρ, v]; ring)
    0 0 (by ring) hφb hφbc
  have hc3 : c3 = ((1 / 2) * ρ_inf * u_inf ^ 3 * τ ^ 2) * scaledOncomingEnthalpy γ K := by
    dsimp only [c3]; rw [oncomingEnthalpy_def, scaledOncomingEnthalpy_def]
    field_simp [sub_ne_zero.mpr hγ1, hK]; ring
  have h3 := appendix_classical_vs_distributional_scaling hb hτ
    ((1 / 2) * ρ_inf * u_inf ^ 3 * τ ^ 2) (f_x := fx3) (f_y := fy3)
    ((hρb.mul h1u).mul hEb) ((hρb.mul hvb).mul hEb)
    (fun p ↦ by dsimp only [fx3, fx3_b, ρ, u, E]; ring)
    (fun p ↦ by dsimp only [fy3, fy3_b, ρ, v, E]; ring)
    c3 (scaledOncomingEnthalpy γ K) hc3 hφb hφbc
  rw [show ρ_inf * u_inf ^ 2 * τ ^ 2 * τ = ρ_inf * u_inf ^ 2 * τ ^ 3 by ring] at h1
  rw [show ρ_inf * u_inf ^ 2 * τ * τ = ρ_inf * u_inf ^ 2 * τ ^ 2 by ring] at h2
  rw [show (1 / 2) * ρ_inf * u_inf ^ 3 * τ ^ 2 * τ =
    (1 / 2) * ρ_inf * u_inf ^ 3 * τ ^ 3 by ring] at h3
  exact ⟨h0.1, h0.2.1, h1.1, h1.2.1, h2.1, h2.2.1, h3.1, h3.2.1⟩
/-! ### 4. Joint intended-domain non-vacuity on a genuinely curved wedge -/
/-- Joint intended-domain non-vacuity witness on the genuinely curved wedge $b(x) = x + x^2$
($\gamma = 2$, $K = 1$, $\rho_\infty = 1$, $u_\infty = 1$): establishes strict curvature,
non-linearity, joint Euler/HSD existence for all $\tau > 0$, and all Theorem 2.3 conclusions. -/
theorem nonvacuous_curved_wedge_similarity :
    let b : ℝ → ℝ := fun x ↦ x + x ^ 2
    ∃ (hb : CD2(b)), b 0 = 0 ∧ (∀ x ≥ 0, bSl b x = 1 + 2 * x) ∧ (∀ x ≥ 0, bCurv b x = 2) ∧
      b 1 ≠ 1 * bSl b 0 ∧
      (let μ := wedgeSimilarityRefMeasure b
      (∀ᶠ τ in 𝓝[>] 0, IsWedgeEulerRadonSolution 2 1 τ 1 1 b of21(hb)
        (wedgeEulerVarrho τ 1 b) (wedgeEulerU τ 1 b) (wedgeEulerV τ 1 b) (wedgeEulerE 2 1 τ 1 b)) ∧
      IsWedgeHSDRadonSolution 2 1 b of21(hb) (wedgeHSDVarrho b)
        (wedgeHSDU b) (wedgeHSDV b) (wedgeHSDE 2 1 b) ∧
      (∀ τ > 0, (fun p ↦ ((wedgeScaledVarrho τ 1 b).rnDeriv μ p).toReal) =ᵐ[μ]
        wedgeScaledDensity τ 1 b) ∧
      ((fun p ↦ ((wedgeHSDVarrho b).rnDeriv μ p).toReal) =ᵐ[μ] wedgeHSDDensity b) ∧
      (∀ᵐ p ∂μ,
        Tendsto (fun τ ↦ wedgeScaledU τ 1 b p) (𝓝[>] 0) (𝓝 (wedgeHSDU b p)) ∧
        Tendsto (fun τ ↦ wedgeScaledV τ 1 b p) (𝓝[>] 0) (𝓝 (wedgeHSDV b p)) ∧
        Tendsto (fun τ ↦ wedgeScaledE 2 1 τ 1 b p) (𝓝[>] 0) (𝓝 (wedgeHSDE 2 1 b p)) ∧
        (fun τ ↦ wedgeScaledDensity τ 1 b p - τ * wedgeHSDDensity b p) =o[𝓝[>] 0] (fun τ ↦ τ)) ∧
      (∀ K_set : Set (ℝ × ℝ), IsCompact K_set → ∃ C ≥ 0, ∀ τ > 0,
        ∀ᵐ p ∂(μ.restrict K_set),
          |((wedgeScaledVarrho τ 1 b).rnDeriv μ p).toReal -
            τ * ((wedgeHSDVarrho b).rnDeriv μ p).toReal| ≤ C * τ ^ 3) ∧
      (∀ x ≥ 0, Tendsto (fun τ ↦ wedgeScaledWallPressure 2 1 τ 1 1 b x)
        (𝓝[>] 0) (𝓝 (wedgeHSDWallPressure 2 1 b x)))) := by
  intro b
  have hb_glob : ContDiff ℝ 2 b := contDiff_id.add (contDiff_id.pow 2)
  have hb : CD2(b) := hb_glob.contDiffOn; have hb0 : b 0 = 0 := by norm_num [b]
  have hd_val (x : ℝ) : deriv b x = 1 + 2 * x :=
    (((hasDerivAt_id x).fun_add (hasDerivAt_pow 2 x)).congr_deriv (by ring) :
      HasDerivAt b (1 + 2 * x) x).deriv
  have hsl : ∀ x ≥ 0, bSl b x = 1 + 2 * x := fun x hx ↦
    (bSlope_eq_deriv_of_contDiff (hb_glob.of_le (by norm_num)) hx).trans (hd_val x)
  have hcv : ∀ x ≥ 0, bCurv b x = 2 := fun x hx ↦ by
    rw [bCurv_eq_iteratedDeriv_of_contDiff hb_glob hx, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv b = fun t : ℝ ↦ 1 + 2 * t from funext hd_val]
    exact (((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul 2)).congr_deriv
      (by ring) : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x).deriv
  have hp : ∀ x ≥ 0, 0 < bSl b x := fun x hx ↦ by rw [hsl x hx]; linarith
  have hex_eu : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ≥ 0,
      0 < qW(τ,b,x) ^ ((3 : ℝ) / 2) / ((2 : ℝ) * 1 ^ 2) + bCurv b x * wedgeH τ b x +
        bSl b x ^ 2 * sW(τ,b,x) := Eventually.of_forall fun τ x hx ↦ by
    have h1 : 0 < qW(τ,b,x) ^ ((3 : ℝ) / 2) / ((2 : ℝ) * 1 ^ 2) := by positivity
    have h2 : 0 ≤ bCurv b x * wedgeH τ b x :=
      mul_nonneg (by rw [hcv x hx]; norm_num) (wedgeH_nonneg (fun t ht ↦ (hp t ht).le) τ hx)
    linarith [show 0 ≤ bSl b x ^ 2 * sW(τ,b,x) from by positivity]
  have hex_hsd : ∀ x ≥ 0, 0 < scaledOncomingPressure 2 1 + bSl b x ^ 2 + b x * bCurv b x :=
    fun x hx ↦ by
      have h1 : 0 < scaledOncomingPressure 2 1 := by rw [scaledOncomingPressure_def]; norm_num
      have h3 : 0 ≤ b x * bCurv b x :=
        mul_nonneg (b_nonneg of21(hb) hb0 (fun t ht ↦ (hp t ht).le) hx) (by rw [hcv x hx]; norm_num)
      linarith [sq_nonneg (bSl b x)]
  exact ⟨hb, hb0, hsl, hcv, by rw [hsl 0 le_rfl]; norm_num [b], thm_wedge_hypersonic_similarity
    one_lt_two zero_lt_one zero_lt_one zero_lt_one hb hb0 hp hex_eu hex_hsd⟩
end Papers.arxiv_2508_16909
end
