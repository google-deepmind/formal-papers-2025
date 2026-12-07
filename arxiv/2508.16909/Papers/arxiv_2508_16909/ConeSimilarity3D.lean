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
public import Papers.arxiv_2508_16909.ConeSimilarity
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Three-Dimensional Cartesian Cone Hypersonic Similarity, Errata Witness, and Non-Vacuity

Lifts the cylindrical hypersonic similarity law (`ConeSimilarity`) to 3D Cartesian coordinates
via `cartVelOfAxisym` and `coneSurfaceMeasure3D` to prove full **Theorem 4.1**
(`\label{main theorem 3D}`), establishes the counterexample to the printed $\tau$ Radon–Nikodym
and integral scaling factors (`\label{eq418}` and `\label{3.70}` vs. the true $\tau^2$ factor),
and proves joint intended-domain non-vacuity on the curved cone $f(x) = x + x^2$ under standard
Lean axioms (`arXiv:2508.16909v2`, `Main-v6.tex`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_16909

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology

local notation "R3" => ℝ × ℝ × ℝ
local notation:max "vR(" S ")" => volume.restrict S
local notation:max "d3D(" τ "," f ")" => coneDomain3D τ f
local notation:max "b3D(" τ "," f ")" => coneBoundary3D τ f
local notation:max "sd3D(" f ")" => coneScaledDomain3D f
local notation:max "sb3D(" f ")" => coneScaledBoundary3D f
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

/-! ### 1. 3D Cartesian axisymmetric cone fields and scaling definitions -/

section Cone3DScalingDefs
variable (γ K τ ρ_inf u_inf : ℝ) (f : ℝ → ℝ) (p : R3)

/-- 3D Cartesian Euler axial velocity $u$. -/
def coneEulerU3D : ℝ := (cartVelOfAxisym (coneEulerU τ u_inf f) (coneEulerV τ u_inf f) p).1
/-- 3D Cartesian Euler $y$-velocity $v$. -/
def coneEulerV3D : ℝ := (cartVelOfAxisym (coneEulerU τ u_inf f) (coneEulerV τ u_inf f) p).2.1
/-- 3D Cartesian Euler $z$-velocity $w$. -/
def coneEulerW3D : ℝ := (cartVelOfAxisym (coneEulerU τ u_inf f) (coneEulerV τ u_inf f) p).2.2
/-- 3D Cartesian Euler total enthalpy $E$. -/
def coneEulerE3D : ℝ := coneEulerE γ K τ u_inf f (p.1, cylRadius p)
/-- 3D Cartesian Euler mass Radon measure $\varrho$. -/
def coneEulerVarrho3D : Measure R3 :=
  ofR(ρ_inf) • vR(d3D(τ,f)) +
    (coneSurfaceMeasure3D (fun x ↦ τ * f x)).withDensity fun q ↦ ofR(coneWrho τ ρ_inf f q.1)

/-- 3D Cartesian HSD axial velocity $\bar{u}$. -/
def coneHSDU3D : ℝ := (cartVelOfAxisym (coneHSDU f) (coneHSDV f) p).1
/-- 3D Cartesian HSD $y$-velocity perturbation $\bar{v}$. -/
def coneHSDV3D : ℝ := (cartVelOfAxisym (coneHSDU f) (coneHSDV f) p).2.1
/-- 3D Cartesian HSD $z$-velocity perturbation $\bar{w}$. -/
def coneHSDW3D : ℝ := (cartVelOfAxisym (coneHSDU f) (coneHSDV f) p).2.2
/-- 3D Cartesian HSD total enthalpy $\bar{E}$. -/
def coneHSDE3D : ℝ := coneHSDE γ K f (p.1, cylRadius p)
/-- 3D Cartesian HSD mass Radon measure $\bar{\varrho}$. -/
def coneHSDVarrho3D : Measure R3 :=
  vR(sd3D(f)) + (coneSurfaceMeasure3D f).withDensity fun q ↦ ofR(coneHSDWa0 f q.1)

/-- Forward 3D spatial scaling $(x, y, z) \mapsto (x, y / \tau, z / \tau)$. -/
def coneScaleMap3D : R3 := (p.1, p.2.1 / τ, p.2.2 / τ)
/-- Inverse 3D spatial scaling $(\bar{x}, \bar{y}, \bar{z}) \mapsto (\bar{x}, \tau \bar{y}, \tau
\bar{z})$. -/
def coneScaleInv3D : R3 := (p.1, τ * p.2.1, τ * p.2.2)
/-- Rescaled 3D Euler axial perturbation $\bar{u}^{(\tau)}$. -/
def coneScaledU3D : ℝ :=
  (coneEulerU3D τ u_inf f (p.1, τ * p.2.1, τ * p.2.2) - u_inf) / (u_inf * τ ^ 2)
/-- Rescaled 3D Euler $y$-velocity $\bar{v}^{(\tau)}$. -/
def coneScaledV3D : ℝ := coneEulerV3D τ u_inf f (p.1, τ * p.2.1, τ * p.2.2) / (u_inf * τ)
/-- Rescaled 3D Euler $z$-velocity $\bar{w}^{(\tau)}$. -/
def coneScaledW3D : ℝ := coneEulerW3D τ u_inf f (p.1, τ * p.2.1, τ * p.2.2) / (u_inf * τ)
/-- Rescaled 3D Euler total enthalpy perturbation $\bar{E}^{(\tau)}$. -/
def coneScaledE3D : ℝ :=
  (2 * coneEulerE3D γ K τ u_inf f (p.1, τ * p.2.1, τ * p.2.2) - u_inf ^ 2) / (u_inf ^ 2 * τ ^ 2)
/-- Rescaled 3D mass measure $\bar{\varrho}^{(\tau)} = S_\#(\rho_\infty^{-1} \varrho)$. -/
def coneScaledVarrho3D : Measure R3 :=
  Measure.map (coneScaleMap3D τ) (ofR(ρ_inf⁻¹) • coneEulerVarrho3D τ ρ_inf f)
/-- 3D Cartesian reference measure $\bar{\mu} = \mathcal{L}^3 \mres \Omega' + \delta_{\Gamma'}$. -/
def coneSimilarityRefMeasure3D : Measure R3 := vR(sd3D(f)) + coneSurfaceMeasure3D f
/-- Canonical real-valued $\bar{\mu}$-density of `coneScaledVarrho3D τ ρ_inf f`. -/
def coneScaledDensity3D : ℝ :=
  ind(sb3D(f), fun q ↦ (coneWrho τ ρ_inf f q.1 / ρ_inf) * τ * sW(τ,f,q.1) / sH(f,q.1), p) +
    ind(sd3D(f), fun _ ↦ τ ^ 2, p)
/-- Canonical real-valued $\bar{\mu}$-density of `coneHSDVarrho3D f`. -/
def coneHSDDensity3D : ℝ := ind(sb3D(f), fun q ↦ coneHSDWa0 f q.1, p) + ind(sd3D(f), fun _ ↦ 1, p)

theorem coneScaleMap3D_def : coneScaleMap3D τ p = (p.1, p.2.1 / τ, p.2.2 / τ) := rfl
theorem coneScaleInv3D_def : coneScaleInv3D τ p = (p.1, τ * p.2.1, τ * p.2.2) := rfl
theorem coneScaledU3D_def : coneScaledU3D τ u_inf f p =
    (coneEulerU3D τ u_inf f (p.1, τ * p.2.1, τ * p.2.2) - u_inf) / (u_inf * τ ^ 2) := rfl
theorem coneScaledV3D_def : coneScaledV3D τ u_inf f p =
    coneEulerV3D τ u_inf f (p.1, τ * p.2.1, τ * p.2.2) / (u_inf * τ) := rfl
theorem coneScaledW3D_def : coneScaledW3D τ u_inf f p =
    coneEulerW3D τ u_inf f (p.1, τ * p.2.1, τ * p.2.2) / (u_inf * τ) := rfl
theorem coneScaledE3D_def : coneScaledE3D γ K τ u_inf f p =
    (2 * coneEulerE3D γ K τ u_inf f (p.1, τ * p.2.1, τ * p.2.2) - u_inf ^ 2) /
      (u_inf ^ 2 * τ ^ 2) := rfl
theorem coneScaledVarrho3D_def : coneScaledVarrho3D τ ρ_inf f =
    Measure.map (coneScaleMap3D τ) (ofR(ρ_inf⁻¹) • coneEulerVarrho3D τ ρ_inf f) := rfl
theorem coneSimilarityRefMeasure3D_def :
    coneSimilarityRefMeasure3D f = vR(sd3D(f)) + coneSurfaceMeasure3D f := rfl
theorem coneScaledDensity3D_def : coneScaledDensity3D τ ρ_inf f p =
    ind(sb3D(f), fun q ↦ (coneWrho τ ρ_inf f q.1 / ρ_inf) * τ * sW(τ,f,q.1) / sH(f,q.1), p) +
      ind(sd3D(f), fun _ ↦ τ ^ 2, p) := rfl
theorem coneHSDDensity3D_def : coneHSDDensity3D f p =
    ind(sb3D(f), fun q ↦ coneHSDWa0 f q.1, p) + ind(sd3D(f), fun _ ↦ 1, p) := rfl

end Cone3DScalingDefs

/-! ### 2. 3D Cartesian pushforward decomposition and Radon–Nikodym $\tau^2$-asymptotics -/

private lemma measurableSet_coneDomain3D {τ : ℝ} {f : ℝ → ℝ} (hf : C0(f)) :
    MeasurableSet (d3D(τ,f)) := by
  have h1 : IsClosed {p : R3 | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have hfc : Continuous (fun p : R3 ↦ τ ^ 2 * f (max p.1 0) ^ 2) :=
    continuous_const.mul ((hf.comp_continuous (continuous_fst.max continuous_const)
      fun _ ↦ le_max_right _ _).pow 2)
  have h2 : IsOpen {p : R3 | τ ^ 2 * f (max p.1 0) ^ 2 < p.2.1 ^ 2 + p.2.2 ^ 2} :=
    isOpen_lt hfc (((continuous_fst.comp continuous_snd).pow 2).add
      ((continuous_snd.comp continuous_snd).pow 2))
  have heq : d3D(τ,f) = {p : R3 | 0 ≤ p.1} ∩
      {p : R3 | τ ^ 2 * f (max p.1 0) ^ 2 < p.2.1 ^ 2 + p.2.2 ^ 2} := by
    ext p; simp only [mem_inter_iff, mem_ofPred_eq, mem_coneDomain3D]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by rwa [max_eq_left hx]⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, by rwa [max_eq_left hx] at h⟩⟩
  exact heq ▸ h1.measurableSet.inter h2.measurableSet

private lemma measurableSet_coneScaledDomain3D {f : ℝ → ℝ} (hf : C0(f)) :
    MeasurableSet (sd3D(f)) :=
  measurableSet_coneDomain3D (τ := 1) hf

private lemma measurableSet_coneScaledBoundary3D {f : ℝ → ℝ} (hf : C0(f)) :
    MeasurableSet (sb3D(f)) := by
  have h1 : IsClosed {p : R3 | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have hfc : Continuous (fun p : R3 ↦ f (max p.1 0) ^ 2) :=
    (hf.comp_continuous (continuous_fst.max continuous_const) fun _ ↦ le_max_right _ _).pow 2
  have h2 : IsClosed {p : R3 | p.2.1 ^ 2 + p.2.2 ^ 2 = f (max p.1 0) ^ 2} :=
    isClosed_eq (((continuous_fst.comp continuous_snd).pow 2).add
      ((continuous_snd.comp continuous_snd).pow 2)) hfc
  have heq : sb3D(f) = {p : R3 | 0 ≤ p.1} ∩
      {p : R3 | p.2.1 ^ 2 + p.2.2 ^ 2 = f (max p.1 0) ^ 2} := by
    ext p; simp only [mem_inter_iff, mem_ofPred_eq, mem_coneScaledBoundary3D]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by rwa [max_eq_left hx]⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, by rwa [max_eq_left hx] at h⟩⟩
  exact heq ▸ h1.measurableSet.inter h2.measurableSet

private lemma disjoint_coneScaledDomain3D_boundary (f : ℝ → ℝ) : Disjoint (sd3D(f)) (sb3D(f)) :=
  disjoint_left.mpr fun _ h1 h2 ↦ ne_of_gt (mem_coneScaledDomain3D.mp h1).2
    (mem_coneScaledBoundary3D.mp h2).2

private lemma m_scale3D (τ : ℝ) : Measurable (coneScaleMap3D τ) :=
  (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).div_const τ |>.prodMk
    ((continuous_snd.comp continuous_snd).div_const τ))).measurable

private lemma map_coneScaleMap3D_dom {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} (hf : C0(f)) :
    Measure.map (coneScaleMap3D τ) (vR(d3D(τ,f))) = ofR(τ ^ 2) • vR(sd3D(f)) := by
  have hm2 : Measurable (Prod.map (fun y : ℝ ↦ τ⁻¹ * y) (fun z : ℝ ↦ τ⁻¹ * z)) :=
    (measurable_const_mul τ⁻¹).prodMap (measurable_const_mul τ⁻¹)
  have h1 : coneScaleMap3D τ =
      Prod.map id (Prod.map (fun y : ℝ ↦ τ⁻¹ * y) (fun z : ℝ ↦ τ⁻¹ * z)) := by
    ext p <;> simp [coneScaleMap3D_def, div_eq_inv_mul]
  have hvol2 : Measure.map (Prod.map (fun y : ℝ ↦ τ⁻¹ * y) (fun z : ℝ ↦ τ⁻¹ * z))
      (volume : Measure (ℝ × ℝ)) = ofR(τ ^ 2) • volume := by
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map volume volume (measurable_const_mul τ⁻¹)
      (measurable_const_mul τ⁻¹), Real.map_volume_mul_left (inv_ne_zero hτ.ne'), inv_inv,
      abs_of_pos hτ, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul hτ.le, ← sq]
  have hvol3 : Measure.map (coneScaleMap3D τ) (volume : Measure R3) = ofR(τ ^ 2) • volume := by
    rw [h1, Measure.volume_eq_prod, ← Measure.map_prod_map volume volume measurable_id hm2,
      Measure.map_id, hvol2, Measure.prod_smul_right]
  have hpre : coneScaleMap3D τ ⁻¹' sd3D(f) = d3D(τ,f) := by
    ext p; simp only [mem_preimage, coneScaleMap3D_def, mem_coneScaledDomain3D, mem_coneDomain3D,
      div_pow]
    constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩
    · rwa [← add_div, lt_div_iff₀ (sq_pos_of_pos hτ), mul_comm] at h
    · rwa [← add_div, lt_div_iff₀ (sq_pos_of_pos hτ), mul_comm]
  have hm := measurableSet_coneScaledDomain3D hf
  ext s hs
  rw [Measure.map_apply (m_scale3D τ) hs, Measure.restrict_apply (hs.preimage (m_scale3D τ)),
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply (m_scale3D τ) (hs.inter hm) (μ := volume),
    hvol3]
  simp [smul_apply, smul_eq_mul, hs]

private def cBaseX (g : ℝ → ℝ) : Measure ℝ :=
  (vR(Ici 0)).withDensity fun x ↦ ofR(g x * Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))

private def cTheta : Measure ℝ := vR(Ioc (-Real.pi) Real.pi)

private instance instIsFiniteMeasureCTheta : IsFiniteMeasure cTheta :=
  ⟨by simp [cTheta, Real.volume_Ioc]⟩

private def cMap3D (g : ℝ → ℝ) (q : ℝ × ℝ) : R3 := (q.1, g q.1 * Real.cos q.2, g q.1 * Real.sin q.2)

private lemma coneSurfaceMeasure3D_eq_cMap3D (g : ℝ → ℝ) :
    coneSurfaceMeasure3D g = Measure.map (cMap3D g) ((cBaseX g).prod cTheta) := rfl

private lemma continuousOn_arc_factor3D {g : ℝ → ℝ} (hg : CD1(g)) :
    C0(fun x ↦ Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)) :=
  (continuousOn_const.add ((hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).pow 2)).sqrt

private lemma cBaseX_Iio (g : ℝ → ℝ) : cBaseX g (Iio 0) = 0 := by
  rw [cBaseX, withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ici, Ico_self, setLIntegral_empty]

private lemma setLIntegral_ofReal_lt_top_of_Icc3D {u : ℝ → ℝ} {R : ℝ}
    (hu : ContinuousOn u (Icc 0 R)) :
    ∫⁻ x in Icc 0 R, ofR(u x) < ⊤ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun x hx ↦
    ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _)
      (by simpa [Real.norm_eq_abs] using hC x hx)))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top

private lemma isFiniteMeasureOnCompacts_cBaseX_w {u : ℝ → ℝ} (hu : C0(u)) :
    IsFiniteMeasureOnCompacts ((vR(Ici 0)).withDensity fun x ↦ ofR(u x)) := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set R' := max R 0
  have hsub : K ∩ Ici 0 ⊆ Icc 0 R' := fun x hx ↦ ⟨hx.2, by
    have hm := hR hx.1; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact (le_abs_self x).trans (hm.trans (le_max_left R 0))⟩
  rw [withDensity_apply _ hK.measurableSet, Measure.restrict_restrict hK.measurableSet]
  exact (lintegral_mono_set hsub).trans_lt
    (setLIntegral_ofReal_lt_top_of_Icc3D (hu.mono Icc_subset_Ici_self))

private lemma isFiniteMeasureOnCompacts_cBaseX {g : ℝ → ℝ} (hg : CD1(g)) :
    IsFiniteMeasureOnCompacts (cBaseX g) :=
  isFiniteMeasureOnCompacts_cBaseX_w (hg.continuousOn.mul (continuousOn_arc_factor3D hg))

private lemma aem_cMap3D {g : ℝ → ℝ} (hg : CD1(g)) :
    AEMeasurable (cMap3D g) ((cBaseX g).prod cTheta) := by
  have hg_c : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1) (Ici 0 ×ˢ univ) :=
    hg.continuousOn.comp continuous_fst.continuousOn
      fun (q : ℝ × ℝ) (hq : q ∈ Ici 0 ×ˢ univ) ↦ hq.1
  have hcont : ContinuousOn (cMap3D g) (Ici 0 ×ˢ univ) :=
    continuous_fst.continuousOn.prodMk
      ((hg_c.mul (Real.continuous_cos.comp continuous_snd).continuousOn).prodMk
        (hg_c.mul (Real.continuous_sin.comp continuous_snd).continuousOn))
  have hnull : ((cBaseX g).prod cTheta) (Ici 0 ×ˢ univ)ᶜ = 0 := by
    rw [show (Ici 0 ×ˢ univ : Set (ℝ × ℝ))ᶜ = Iio 0 ×ˢ univ by ext ⟨x, θ⟩; simp [not_le],
      Measure.prod_prod, cBaseX_Iio, zero_mul]
  have h1 := hcont.aemeasurable (measurableSet_Ici.prod MeasurableSet.univ)
    (μ := (cBaseX g).prod cTheta)
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)] at h1

private lemma prod_withDensity_left (μ : Measure ℝ) (ν : Measure ℝ) [SigmaFinite ν]
    {r : ℝ → ℝ≥0∞} (hr : AEMeasurable r μ) [SigmaFinite (μ.withDensity r)] :
    (μ.withDensity r).prod ν = (μ.prod ν).withDensity fun q ↦ r q.1 := by
  refine Measure.prod_eq (μ := μ.withDensity r) (ν := ν) fun s t hs ht ↦ ?_
  rw [withDensity_apply _ (hs.prod ht), ← lintegral_indicator (hs.prod ht)]
  have hind : (s ×ˢ t).indicator (fun q : ℝ × ℝ ↦ r q.1) =
      fun q ↦ s.indicator r q.1 * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2 := by
    ext ⟨x, y⟩; by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy]
  rw [hind, lintegral_prod_mul (hr.indicator hs)
    (measurable_const.indicator ht).aemeasurable, lintegral_indicator hs,
    ← withDensity_apply _ hs, lintegral_indicator ht, setLIntegral_one]

private lemma aem_fst_cSurf3D {g w : ℝ → ℝ} (hg : CD1(g)) (hw : AEMeasurable w (vR(Ici 0))) :
    AEMeasurable (fun p : R3 ↦ w p.1) (coneSurfaceMeasure3D g) := by
  have _ := isFiniteMeasureOnCompacts_cBaseX hg
  have hfst : Measure.map Prod.fst (coneSurfaceMeasure3D g) = (cTheta univ) • cBaseX g := by
    rw [coneSurfaceMeasure3D_eq_cMap3D g]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (aem_cMap3D hg)]
    change Measure.map Prod.fst ((cBaseX g).prod cTheta) = _
    exact Measure.map_fst_prod
  have hac : cBaseX g ≪ vR(Ici 0) := withDensity_absolutelyContinuous _ _
  have hw_ν := hw.mono_ac hac
  have hmk : w =ᵐ[Measure.map Prod.fst (coneSurfaceMeasure3D g)] hw_ν.mk w := by
    rw [hfst]; exact ae_iff.mpr (by rw [smul_apply, smul_eq_mul, ae_iff.mp hw_ν.ae_eq_mk, mul_zero])
  exact (hw_ν.measurable_mk.comp measurable_fst).aemeasurable.congr
    ((ae_of_ae_map measurable_fst.aemeasurable hmk).mono fun _ h ↦ h.symm)

private lemma aem_cBase_prod_fst (g : ℝ → ℝ) {w : ℝ → ℝ} (hw : C0(w)) :
    AEMeasurable (fun q : ℝ × ℝ ↦ ofR(w q.1)) ((cBaseX g).prod cTheta) := by
  have hc : ContinuousOn (fun q : ℝ × ℝ ↦ ofR(w q.1)) (Ici 0 ×ˢ univ) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (hw.comp continuous_fst.continuousOn fun (q : ℝ × ℝ) (hq : q ∈ Ici 0 ×ˢ univ) ↦ hq.1)
  have hnull : ((cBaseX g).prod cTheta) (Ici 0 ×ˢ univ)ᶜ = 0 := by
    rw [show (Ici 0 ×ˢ univ : Set (ℝ × ℝ))ᶜ = Iio 0 ×ˢ univ by ext ⟨x, θ⟩; simp [not_le],
      Measure.prod_prod, cBaseX_Iio, zero_mul]
  have h1 := hc.aemeasurable (measurableSet_Ici.prod MeasurableSet.univ)
    (μ := (cBaseX g).prod cTheta)
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)] at h1

private lemma coneWrho_nn {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x) {τ ρ_inf : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ_inf)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ coneWrho τ ρ_inf f x := by
  rcases eq_or_lt_of_le hx with rfl | hxp; · simp [coneWrho_def]
  rw [coneWrho_def, ite_eq_right (not_le.mpr hxp)]
  exact div_nonneg (mul_nonneg (mul_nonneg hτ hρ)
    (pow_nonneg (b_nonneg hf hf0 (fun _ ht ↦ (hp _ ht).le) hx) 3))
    (mul_pos (by norm_num) (coneM_pos hf hf0 hp τ hxp)).le

/-- Exact pushforward decomposition of the rescaled 3D Cartesian mass measure
`coneScaledVarrho3D τ ρ_inf f`. -/
theorem coneScaledVarrho3D_eq {τ ρ_inf : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ_inf) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) :
    coneScaledVarrho3D τ ρ_inf f = ofR(τ ^ 2) • vR(sd3D(f)) +
      (coneSurfaceMeasure3D f).withDensity fun p ↦
        ofR((coneWrho τ ρ_inf f p.1 / ρ_inf) * τ * sW(τ,f,p.1) / sH(f,p.1)) := by
  have hρi : 0 ≤ ρ_inf⁻¹ := inv_nonneg.mpr hρ.le
  have hg := contDiffOn_const_mul_Ici hf τ
  have hf_nn : ∀ x ≥ 0, 0 ≤ f x := fun _ hx ↦ b_nonneg hf hf0 (fun _ ht ↦ (hp _ ht).le) hx
  have hsp : ofR(ρ_inf⁻¹) • coneEulerVarrho3D τ ρ_inf f = vR(d3D(τ,f)) +
      ofR(ρ_inf⁻¹) • (coneSurfaceMeasure3D (fun x ↦ τ * f x)).withDensity
        fun p ↦ ofR(coneWrho τ ρ_inf f p.1) := by
    rw [coneEulerVarrho3D, smul_add, smul_smul, ← ENNReal.ofReal_mul hρi, inv_mul_cancel₀ hρ.ne',
      ENNReal.ofReal_one, one_smul]
  rw [coneScaledVarrho3D_def, hsp, Measure.map_add _ _ (m_scale3D τ),
    map_coneScaleMap3D_dom hτ hf.continuousOn]
  congr 1; ext s hs; have hS := m_scale3D τ
  let w := coneWrho τ ρ_inf f
  let r : ℝ → ℝ := fun x ↦ ρ_inf⁻¹ * τ * sW(τ,f,x) / sH(f,x)
  let wb : ℝ → ℝ := fun x ↦ (w x / ρ_inf) * τ * sW(τ,f,x) / sH(f,x)
  have hw_c : C0(w) := continuousOn_coneWrho hf hf0 hp τ ρ_inf
  have hr_c : C0(r) := (continuousOn_const.mul (cSq hf τ).sqrt).div
    (continuousOn_arc_factor3D hf) fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hwb_c : C0(wb) := (((hw_c.div_const ρ_inf).mul_const τ).mul (cSq hf τ).sqrt).div
    (continuousOn_arc_factor3D hf) fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hr_nn (x : ℝ) : 0 ≤ r x := div_nonneg (mul_nonneg (mul_nonneg hρi hτ.le)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have _ := isFiniteMeasureOnCompacts_cBaseX hf
  have _ := isFiniteMeasureOnCompacts_cBaseX hg
  have hcr : (cBaseX f).withDensity (fun x ↦ ofR(r x)) =
      ofR(ρ_inf⁻¹) • cBaseX (fun x ↦ τ * f x) := by
    have hf_aem : AEMeasurable (fun x ↦ ofR(f x * √(1 + derivWithin f (Ici 0) x ^ 2)))
        (vR(Ici 0)) :=
      ((hf.continuousOn.mul (continuousOn_arc_factor3D hf) :
        ContinuousOn (fun x ↦ f x * √(1 + derivWithin f (Ici 0) x ^ 2)) (Ici 0)).aemeasurable
          measurableSet_Ici (μ := volume)).ennreal_ofReal
    have hg_aem : AEMeasurable (fun x ↦ ofR((τ * f x) * √(1 + derivWithin (fun t ↦ τ * f t)
        (Ici 0) x ^ 2))) (vR(Ici 0)) :=
      (((continuousOn_const.mul hf.continuousOn :
        ContinuousOn (fun x ↦ τ * f x) (Ici 0)).mul (continuousOn_arc_factor3D hg)).aemeasurable
          measurableSet_Ici (μ := volume)).ennreal_ofReal
    ext u hu
    have hmul_ind (a b : ℝ → ℝ≥0∞) :
        a * u.indicator b = u.indicator (fun x ↦ a x * b x) := by
      ext x; by_cases hx : x ∈ u <;> simp [hx]
    have hmul_ind2 (c : ℝ≥0∞) (b : ℝ → ℝ≥0∞) :
        (fun x ↦ c * u.indicator b x) = u.indicator (fun x ↦ c * b x) := by
      ext x; by_cases hx : x ∈ u <;> simp [hx]
    rw [withDensity_apply _ hu, ← lintegral_indicator hu, cBaseX,
      lintegral_withDensity_eq_lintegral_mul₀ hf_aem
        ((hr_c.aemeasurable measurableSet_Ici (μ := volume) |>.ennreal_ofReal).indicator hu),
      hmul_ind, lintegral_indicator hu, Measure.restrict_restrict hu,
      smul_apply, smul_eq_mul, cBaseX, withDensity_apply _ hu, ← lintegral_indicator hu,
      ← lintegral_const_mul'' _ (hg_aem.indicator hu), hmul_ind2, lintegral_indicator hu,
      Measure.restrict_restrict hu]
    refine setLIntegral_congr_fun (hu.inter measurableSet_Ici) fun x hx ↦ ?_
    rw [derivWithin_const_mul_Ici hf τ hx.2]
    have hs1 := Real.sqrt_nonneg (1 + derivWithin f (Ici 0) x ^ 2)
    rw [← ENNReal.ofReal_mul (mul_nonneg (hf_nn x hx.2) hs1),
      ← ENNReal.ofReal_mul hρi]
    congr 1; dsimp only [r]; rw [← bSlope_def, mul_pow]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl f x ^ 2)).ne']
  have _ : IsFiniteMeasureOnCompacts ((cBaseX f).withDensity (fun x ↦ ofR(r x))) := by
    rw [hcr]; exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have hr_aem : AEMeasurable (fun x ↦ ofR(r x)) (cBaseX f) :=
    (hr_c.aemeasurable measurableSet_Ici |>.ennreal_ofReal).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hprod : ofR(ρ_inf⁻¹) • ((cBaseX (fun x ↦ τ * f x)).prod cTheta) =
      ((cBaseX f).prod cTheta).withDensity fun q ↦ ofR(r q.1) := by
    rw [← Measure.prod_smul_left, ← hcr, prod_withDensity_left (cBaseX f) cTheta hr_aem]
  have hw1 := (aem_fst_cSurf3D hg (hw_c.aemeasurable measurableSet_Ici)).ennreal_ofReal
  have hw2 := (aem_fst_cSurf3D hf (hwb_c.aemeasurable measurableSet_Ici)).ennreal_ofReal
  rw [coneSurfaceMeasure3D_eq_cMap3D (fun x ↦ τ * f x)] at hw1
  rw [coneSurfaceMeasure3D_eq_cMap3D f] at hw2
  have hpre_eq : cMap3D (fun x ↦ τ * f x) ⁻¹' (coneScaleMap3D τ ⁻¹' s) = cMap3D f ⁻¹' s := by
    ext ⟨x, θ⟩; simp [cMap3D, coneScaleMap3D_def, mul_assoc, mul_div_cancel_left₀ _ hτ.ne']
  have hc1 (q : ℝ × ℝ) : (cMap3D (fun x ↦ τ * f x) q).1 = q.1 := rfl
  have hc2 (q : ℝ × ℝ) : (cMap3D f q).1 = q.1 := rfl
  rw [Measure.map_apply hS hs, smul_apply, withDensity_apply _ (hs.preimage hS),
    ← lintegral_indicator (hs.preimage hS), coneSurfaceMeasure3D_eq_cMap3D (fun x ↦ τ * f x)]
  rw [lintegral_map' (hw1.indicator (hs.preimage hS)) (aem_cMap3D hg)]
  have hind1 : (fun q ↦ (coneScaleMap3D τ ⁻¹' s).indicator (fun p ↦ ofR(w p.1))
      (cMap3D (fun x ↦ τ * f x) q)) =
      (cMap3D f ⁻¹' s).indicator (fun q ↦ ofR(w q.1)) := by
    ext q; by_cases hq : q ∈ cMap3D f ⁻¹' s
    · have hq' : cMap3D (fun x ↦ τ * f x) q ∈ coneScaleMap3D τ ⁻¹' s := by
        rwa [← Set.mem_preimage, hpre_eq]
      simp [hq, hq', hc1]
    · have hq' : cMap3D (fun x ↦ τ * f x) q ∉ coneScaleMap3D τ ⁻¹' s := by
        rwa [← Set.mem_preimage, hpre_eq]
      simp [hq, hq']
  rw [hind1, ← lintegral_smul_measure, hprod]
  have hw_p := aem_cBase_prod_fst f hw_c
  have hr_p := aem_cBase_prod_fst f hr_c
  have hm_pre : AEMeasurable ((cMap3D f ⁻¹' s).indicator fun q ↦ ofR(w q.1))
      ((cBaseX f).prod cTheta) := by
    refine (hw_p.indicator (hs.preimage (aem_cMap3D hf).measurable_mk)).congr ?_
    filter_upwards [(aem_cMap3D hf).ae_eq_mk] with q hq
    by_cases hq' : (aem_cMap3D hf).mk (cMap3D f) q ∈ s
    · have hq1 : q ∈ cMap3D f ⁻¹' s := by simp [hq, hq']
      have hq2 : q ∈ (aem_cMap3D hf).mk (cMap3D f) ⁻¹' s := hq'
      simp [hq1, hq2]
    · have hq1 : q ∉ cMap3D f ⁻¹' s := by simp [hq, hq']
      have hq2 : q ∉ (aem_cMap3D hf).mk (cMap3D f) ⁻¹' s := hq'
      simp [hq1, hq2]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hr_p hm_pre]
  have heq_f : ((fun q : ℝ × ℝ ↦ ofR(r q.1)) *
      (cMap3D f ⁻¹' s).indicator (fun q ↦ ofR(w q.1))) =
      (cMap3D f ⁻¹' s).indicator (fun q ↦ ofR(wb q.1)) := by
    ext q; dsimp only [Pi.mul_apply]
    by_cases hmem : q ∈ cMap3D f ⁻¹' s
    · simp only [indicator_of_mem hmem, ← ENNReal.ofReal_mul (hr_nn q.1)]
      congr 1; dsimp only [r, wb]; ring
    · simp [hmem]
  rw [heq_f]
  have hind2 : (cMap3D f ⁻¹' s).indicator (fun q ↦ ofR(wb q.1)) =
      fun q ↦ s.indicator (fun p ↦ ofR(wb p.1)) (cMap3D f q) := by
    ext q; by_cases hq : cMap3D f q ∈ s
    · simp [hq, hc2]
    · simp [hq]
  rw [hind2, ← lintegral_map' (hw2.indicator hs) (aem_cMap3D hf)]
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, coneSurfaceMeasure3D_eq_cMap3D f]

/-- `coneSurfaceMeasure3D f` is concentrated on `coneScaledBoundary3D f`. -/
theorem coneSurfaceMeasure3D_compl_boundary {f : ℝ → ℝ} (hf : CD1(f)) :
    coneSurfaceMeasure3D f (sb3D(f))ᶜ = 0 := by
  have hm := (measurableSet_coneScaledBoundary3D hf.continuousOn).compl
  rw [coneSurfaceMeasure3D_eq_cMap3D f, Measure.map_apply_of_aemeasurable (aem_cMap3D hf) hm]
  have hsub : cMap3D f ⁻¹' (sb3D(f))ᶜ ⊆ Iio 0 ×ˢ univ := by
    rintro ⟨x, θ⟩ hmem
    by_contra hx; simp only [mem_prod, mem_Iio, mem_univ, and_true, not_lt] at hx
    apply hmem; refine mem_coneScaledBoundary3D.mpr ⟨hx, ?_⟩
    dsimp only [cMap3D]; linear_combination f x ^ 2 * Real.cos_sq_add_sin_sq θ
  have hnull : ((cBaseX f).prod cTheta) (Iio 0 ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, cBaseX_Iio, zero_mul]
  exact measure_mono_null hsub hnull

/-- `coneSimilarityRefMeasure3D f` is finite on compact subsets of $\mathbb{R}^3$. -/
theorem isFiniteMeasureOnCompacts_coneSimilarityRefMeasure3D {f : ℝ → ℝ} (hf : CD1(f)) :
    IsFiniteMeasureOnCompacts (coneSimilarityRefMeasure3D f) := by
  have _ := isFiniteMeasureOnCompacts_coneSurfaceMeasure3D hf
  refine ⟨fun _ hK ↦ ?_⟩
  rw [coneSimilarityRefMeasure3D_def, add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩

private lemma aem_3d_bdy_ind {f w : ℝ → ℝ} (hf : CD1(f)) (hw : AEMeasurable w (vR(Ici 0))) :
    AEMeasurable (sb3D(f).indicator (fun q : R3 ↦ w q.1))
      (coneSimilarityRefMeasure3D f) := by
  have hnull : (vR(sd3D(f))) (sb3D(f)) = 0 := by
    rw [Measure.restrict_apply (measurableSet_coneScaledBoundary3D hf.continuousOn),
      (disjoint_coneScaledDomain3D_boundary f).symm.inter_eq]; exact measure_empty
  exact ((aemeasurable_const (b := (0 : ℝ))).congr <| ae_iff.mpr <|
    measure_mono_null (fun p hp ↦ by by_contra h; exact hp (by simp [h])) hnull).add_measure
    ((aem_fst_cSurf3D hf hw).congr ((ae_iff.mpr (coneSurfaceMeasure3D_compl_boundary hf)).mono
      fun p hp ↦ (indicator_of_mem hp (fun q : R3 ↦ w q.1)).symm))

private lemma rnDeriv_3d_ref {f w : ℝ → ℝ} (hf : CD1(f)) {c : ℝ} (hc : 0 ≤ c)
    (hw_m : AEMeasurable w (vR(Ici 0))) (hw_nn : ∀ x ≥ 0, 0 ≤ w x) :
    (fun p ↦ ((ofR(c) • vR(sd3D(f)) +
        (coneSurfaceMeasure3D f).withDensity fun p ↦ ofR(w p.1)).rnDeriv
      (coneSimilarityRefMeasure3D f) p).toReal) =ᵐ[coneSimilarityRefMeasure3D f]
      fun p ↦ ind(sb3D(f), fun q ↦ w q.1, p) + ind(sd3D(f), fun _ ↦ c, p) := by
  let μ := coneSimilarityRefMeasure3D f
  have hfi := isFiniteMeasureOnCompacts_coneSimilarityRefMeasure3D hf
  let F : R3 → ℝ := fun p ↦ ind(sb3D(f), fun q ↦ w q.1, p) + ind(sd3D(f), fun _ ↦ c, p)
  have hmΩ := measurableSet_coneScaledDomain3D hf.continuousOn
  have hd := disjoint_coneScaledDomain3D_boundary f
  have hwd : ofR(c) • vR(sd3D(f)) + (coneSurfaceMeasure3D f).withDensity (fun p ↦ ofR(w p.1)) =
      μ.withDensity fun p ↦ ofR(F p) := by
    dsimp only [μ]; rw [coneSimilarityRefMeasure3D_def, withDensity_add_measure]; congr 1
    · rw [← withDensity_const (ofR(c))]
      exact (withDensity_congr_ae ((ae_restrict_mem hmΩ).mono fun p hpΩ ↦ by
        dsimp only [F]
        rw [indicator_of_notMem (disjoint_left.mp hd hpΩ),
          indicator_of_mem (show p ∈ sd3D(f) from hpΩ), zero_add])).symm
    · exact (withDensity_congr_ae ((ae_iff.mpr (coneSurfaceMeasure3D_compl_boundary hf)).mono
        fun p hpΓ ↦ by simp [F, hpΓ, disjoint_right.mp hd hpΓ])).symm
  have hae : AEMeasurable (fun p ↦ ofR(F p)) μ :=
    ((aem_3d_bdy_ind hf hw_m).add (measurable_const.aemeasurable.indicator hmΩ)).ennreal_ofReal
  filter_upwards [hwd ▸ Measure.rnDeriv_withDensity₀ μ hae] with p hrn
  rw [hrn]; refine ENNReal.toReal_ofReal (add_nonneg ?_ ?_)
  · by_cases hΓ : p ∈ sb3D(f)
    · rw [indicator_of_mem hΓ]; exact hw_nn p.1 (mem_coneScaledBoundary3D.mp hΓ).1
    · simp [hΓ]
  · by_cases hΩ : p ∈ sd3D(f) <;> simp [hΩ, hc]

/-- Identification of $\mathrm{d}\bar{\varrho}^{(\tau)} / \mathrm{d}\bar{\mu}$ in 3D Cartesian
coordinates with `coneScaledDensity3D τ ρ_inf f` $\bar{\mu}$-a.e. -/
theorem rnDeriv_coneScaledVarrho3D {τ ρ_inf : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ_inf) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) :
    (fun p ↦ ((coneScaledVarrho3D τ ρ_inf f).rnDeriv (coneSimilarityRefMeasure3D f) p).toReal) =ᵐ[
      coneSimilarityRefMeasure3D f] coneScaledDensity3D τ ρ_inf f := by
  have hw : AEMeasurable (fun x : ℝ ↦ (coneWrho τ ρ_inf f x / ρ_inf) * τ * sW(τ,f,x) /
      sH(f,x)) (vR(Ici 0)) := by
    have hS : AEMeasurable (bSl f) (vR(Ici 0)) := (cSl hf).aemeasurable measurableSet_Ici
    exact ((((continuousOn_coneWrho hf hf0 hp τ ρ_inf).aemeasurable measurableSet_Ici
      |>.div_const ρ_inf).mul_const τ).mul (((hS.pow_const 2).const_mul (τ ^ 2)).const_add
      1).sqrt).div ((hS.pow_const 2).const_add 1).sqrt
  have h := rnDeriv_3d_ref (w := fun x ↦ (coneWrho τ ρ_inf f x / ρ_inf) * τ * sW(τ,f,x) /
      sH(f,x)) hf (sq_nonneg τ) hw fun x hx ↦
    div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (coneWrho_nn hf hf0 hp hτ.le hρ.le hx) hρ.le)
      hτ.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← coneScaledVarrho3D_eq hτ hρ hf hf0 hp] at h
  exact h.trans (EventuallyEq.of_eq (funext fun _ ↦ (coneScaledDensity3D_def _ _ _ _).symm))

/-- Identification of $\mathrm{d}\bar{\varrho} / \mathrm{d}\bar{\mu}$ in 3D Cartesian
coordinates with `coneHSDDensity3D f` $\bar{\mu}$-a.e. -/
theorem rnDeriv_coneHSDVarrho3D {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x) :
    (fun p ↦ ((coneHSDVarrho3D f).rnDeriv (coneSimilarityRefMeasure3D f) p).toReal) =ᵐ[
      coneSimilarityRefMeasure3D f] coneHSDDensity3D f := by
  have h := rnDeriv_3d_ref (w := coneHSDWa0 f) hf zero_le_one
    ((continuousOn_coneHSDWa0 hf).aemeasurable measurableSet_Ici)
    fun x hx ↦ div_nonneg (b_nonneg hf hf0 (fun t ht ↦ (hp t ht).le) hx)
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  rw [show ofR(1) • vR(sd3D(f)) + (coneSurfaceMeasure3D f).withDensity (fun p ↦ ofR(coneHSDWa0 f
      p.1)) = coneHSDVarrho3D f by simp [coneHSDVarrho3D]] at h
  exact h.trans (EventuallyEq.of_eq (funext fun _ ↦ (coneHSDDensity3D_def _ _).symm))

private lemma ii_Ici3D {g : ℝ → ℝ} (hg : C0(g)) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable g volume 0 x := (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx

private lemma sW_pos3D (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : 0 < sW(τ,f,x) :=
  Real.sqrt_pos.mpr (by positivity)
private lemma sH_pos3D (f : ℝ → ℝ) (x : ℝ) : 0 < sH(f,x) := Real.sqrt_pos.mpr (by positivity)
private lemma sW_ge1_3D (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : 1 ≤ sW(τ,f,x) :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

private lemma f_sq_half_eq_int3D {f : ℝ → ℝ} (hf : CD1(f)) (hf0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    f x ^ 2 / 2 = ∫ t in (0 : ℝ)..x, f t * bSl f t := by
  have hc : C0(fun t ↦ f t * bSl f t) := hf.continuousOn.mul (cSl hf)
  have hd : ∀ t ∈ Ioo 0 x, HasDerivWithinAt (fun s : ℝ ↦ f s ^ 2 / 2) (f t * bSl f t) (Ioi t) t :=
    fun t ht ↦ (((((hf.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt.fun_pow 2).div_const
      2).congr_deriv (by rw [← bSlope_def]; ring)).mono (Ioi_subset_Ici_iff.mpr ht.1.le))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
    (((hf.continuousOn.fun_pow 2).div_const 2).mono Icc_subset_Ici_self) hd (ii_Ici3D hc hx)
  rw [hf0, zero_pow two_ne_zero, zero_div, sub_zero] at hftc; exact hftc.symm

/-- Quantitative $O(\tau^4)$ Radon–Nikodym approximation on every compact $K \subset \mathbb{R}^3$
for `Measure.rnDeriv` wrt `coneSimilarityRefMeasure3D f`. -/
theorem rnDeriv_coneScaledVarrho3D_compact_bound {ρ_inf : ℝ} (hρ : 0 < ρ_inf) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) {K : Set R3} (hK : IsCompact K) :
    ∃ C ≥ 0, ∀ τ > 0, ∀ᵐ p ∂((coneSimilarityRefMeasure3D f).restrict K),
      |((coneScaledVarrho3D τ ρ_inf f).rnDeriv (coneSimilarityRefMeasure3D f) p).toReal -
        τ ^ 2 * ((coneHSDVarrho3D f).rnDeriv (coneSimilarityRefMeasure3D f) p).toReal| ≤
          C * τ ^ 4 := by
  obtain ⟨R₀, hR₀⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 0; have hR : 0 ≤ R := le_max_right R₀ 0; have hcb := cSl hf
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hcb.mono Icc_subset_Ici_self)
  have hfR := b_nonneg hf hf0 (fun t ht ↦ (hp t ht).le) hR
  refine ⟨f R / 2 * M ^ 2, mul_nonneg (div_nonneg hfR zero_le_two) (sq_nonneg M), fun τ hτ ↦ ?_⟩
  filter_upwards [ae_restrict_mem hK.measurableSet,
    ae_restrict_of_ae (rnDeriv_coneScaledVarrho3D hτ hρ hf hf0 hp),
    ae_restrict_of_ae (rnDeriv_coneHSDVarrho3D hf hf0 hp)] with p hpK hp1 hp2
  rw [hp1, hp2]; by_cases hΓ : p ∈ sb3D(f)
  · have hpΩ := disjoint_right.mp (disjoint_coneScaledDomain3D_boundary f) hΓ
    rcases eq_or_lt_of_le (mem_coneScaledBoundary3D.mp hΓ).1 with hx0 | hxp
    · simp only [coneScaledDensity3D_def, coneHSDDensity3D_def, indicator_of_mem hΓ,
        indicator_of_notMem hpΩ, add_zero, ← hx0, coneWrho_def, ite_eq_left le_rfl, zero_div,
        zero_mul, coneHSDWa0_def, hf0, mul_zero, sub_self, abs_zero]; positivity
    · have hp1_le : p.1 ≤ R := by
        have hm := hR₀ ⟨p, hpK, rfl⟩; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
        exact (le_abs_self p.1).trans (hm.trans (le_max_left R₀ 0))
      have hMp := coneM_pos hf hf0 hp τ hxp; have hfx := b_pos hf hf0 hp hxp
      have hSp := sH_pos3D f p.1
      have hIw : IntervalIntegrable (fun t ↦ f t * bSl f t / sW(τ,f,t)) volume 0 p.1 :=
        ii_Ici3D ((hf.continuousOn.mul hcb).div (cSq hf τ).sqrt fun _ _ ↦ (sW_pos3D τ f _).ne')
          hxp.le
      have hIf := ii_Ici3D (hf.continuousOn.mul hcb) hxp.le
      have hS1 : 1 ≤ sH(f,p.1) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
      have h_bM (t : ℝ) (ht : t ∈ Icc 0 R) : bSl f t ^ 2 ≤ M ^ 2 := by
        have := hM t ht; rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (bSl f t), sq_abs (bSl f t)]
      have hM_ge : (f p.1 ^ 2 / 2) / Real.sqrt (1 + τ ^ 2 * M ^ 2) ≤ coneM τ f p.1 := by
        rw [f_sq_half_eq_int3D hf hf0 hxp.le, coneM_def, div_eq_mul_one_div,
          ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on hxp.le (hIf.mul_const _) hIw fun t ht ↦ ?_
        have h1 := h_bM t ⟨ht.1, ht.2.trans hp1_le⟩
        have hft : 0 ≤ f t * bSl f t := mul_nonneg (b_nonneg hf hf0 (fun s hs ↦ (hp s hs).le)
          ht.1) (hp t ht.1).le
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hft (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg τ]))
      have hM_le : coneM τ f p.1 ≤ f p.1 ^ 2 / 2 := by
        rw [coneM_def, f_sq_half_eq_int3D hf hf0 hxp.le]
        refine intervalIntegral.integral_mono_on hxp.le hIw hIf fun t ht ↦ ?_
        have hft : 0 ≤ f t * bSl f t := mul_nonneg (b_nonneg hf hf0 (fun s hs ↦ (hp s hs).le)
          ht.1) (hp t ht.1).le
        exact div_le_self hft (sW_ge1_3D τ f t)
      have hrat1 : 1 ≤ (f p.1 ^ 2 / 2) * sW(τ,f,p.1) / coneM τ f p.1 := by
        rw [le_div_iff₀ hMp, one_mul]
        exact hM_le.trans (le_mul_of_one_le_right (by positivity) (sW_ge1_3D τ f p.1))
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
      have hdiff : coneScaledDensity3D τ ρ_inf f p - τ ^ 2 * coneHSDDensity3D f p =
          τ ^ 2 * (f p.1 / (2 * sH(f,p.1))) *
            ((f p.1 ^ 2 / 2) * sW(τ,f,p.1) / coneM τ f p.1 - 1) := by
        rw [coneScaledDensity3D_def, coneHSDDensity3D_def, indicator_of_mem hΓ,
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
  · by_cases hΩ : p ∈ sd3D(f)
    · rw [coneScaledDensity3D_def, coneHSDDensity3D_def, indicator_of_notMem hΓ,
        indicator_of_mem hΩ, zero_add, indicator_of_notMem hΓ, indicator_of_mem hΩ, zero_add,
        mul_one, sub_self, abs_zero]
      positivity
    · rw [coneScaledDensity3D_def, coneHSDDensity3D_def, indicator_of_notMem hΓ,
        indicator_of_notMem hΩ, add_zero, indicator_of_notMem hΓ, indicator_of_notMem hΩ,
        add_zero, mul_zero, sub_self, abs_zero]
      positivity

/-- Corrected 3D Cartesian density asymptotic $\bar{\rho}^{(\tau)}(p) - \tau^2 \bar{\rho}(p) =
o(\tau^2)$ as $\tau \to 0^+$ everywhere. -/
theorem coneScaledDensity3D_isLittleO_sq {ρ_inf : ℝ} (hρ : ρ_inf ≠ 0) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) {p : R3} :
    (fun τ ↦ coneScaledDensity3D τ ρ_inf f p - τ ^ 2 * coneHSDDensity3D f p) =o[𝓝[>] 0]
      (fun τ ↦ τ ^ 2) := by
  by_cases hΓ : p ∈ sb3D(f)
  · have hΓc : (p.1, f p.1) ∈ coneScaledBoundaryCyl f := ⟨(mem_coneScaledBoundary3D.mp hΓ).1, rfl⟩
    have hd := disjoint_right.mp (disjoint_coneScaledDomain3D_boundary f) hΓ
    have heq : (fun τ ↦ coneScaledDensity3D τ ρ_inf f p - τ ^ 2 * coneHSDDensity3D f p) =
        fun τ ↦ coneScaledDensityCyl τ ρ_inf f (p.1, f p.1) -
          τ ^ 2 * coneHSDDensityCyl f (p.1, f p.1) := by
      ext τ
      simp [coneScaledDensity3D_def, coneHSDDensity3D_def, coneScaledDensityCyl_def,
        coneHSDDensityCyl_def, hΓ, hd, hΓc]
    rw [heq]; exact coneScaledDensityCyl_isLittleO_sq hρ hf hf0 hp
  · refine (Asymptotics.isLittleO_zero (fun τ : ℝ ↦ τ ^ 2) (𝓝[>] 0)).congr_left fun τ ↦ ?_
    by_cases hΩ : p ∈ sd3D(f) <;>
      simp [coneScaledDensity3D_def, coneHSDDensity3D_def, hΓ, hΩ]

/-! ### 3. 3D Cartesian velocity/enthalpy convergence and Full Theorem 4.1 -/

private lemma cylRadius_scale_pos {τ : ℝ} (hτ : 0 < τ) (p : R3) :
    cylRadius (p.1, τ * p.2.1, τ * p.2.2) = τ * cylRadius p := by
  rw [cylRadius_def, cylRadius_def]; dsimp only
  rw [show (τ * p.2.1) ^ 2 + (τ * p.2.2) ^ 2 = τ ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]

private lemma mem_cyl_of_mem_3D {f : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x) {p : R3}
    (hdom : p ∈ sd3D(f) ∪ sb3D(f)) :
    (p.1, cylRadius p) ∈ coneScaledDomainCyl f ∪ coneScaledBoundaryCyl f := by
  rcases hdom with hΩ | hΓ
  · refine Or.inl ⟨(mem_coneScaledDomain3D.mp hΩ).1, ?_⟩
    rw [cylRadius_def, Real.lt_sqrt (hf_nn p.1 (mem_coneScaledDomain3D.mp hΩ).1)]
    exact (mem_coneScaledDomain3D.mp hΩ).2
  · refine Or.inr ⟨(mem_coneScaledBoundary3D.mp hΓ).1, ?_⟩
    rw [cylRadius_def, (mem_coneScaledBoundary3D.mp hΓ).2,
      Real.sqrt_sq (hf_nn p.1 (mem_coneScaledBoundary3D.mp hΓ).1)]

private lemma ae_mem_coneSimilarityRefMeasure3D {f : ℝ → ℝ} (hf : CD1(f)) :
    ∀ᵐ p ∂coneSimilarityRefMeasure3D f, p ∈ sd3D(f) ∪ sb3D(f) := by
  rw [ae_iff, coneSimilarityRefMeasure3D_def, add_apply]
  have h1 : (vR(sd3D(f))) (sd3D(f) ∪ sb3D(f))ᶜ = 0 := by
    rw [Measure.restrict_apply' (measurableSet_coneScaledDomain3D hf.continuousOn)]
    exact measure_mono_null (fun _ ⟨h1, h2⟩ ↦ h1 (Or.inl h2)) measure_empty
  have h2 : (coneSurfaceMeasure3D f) (sd3D(f) ∪ sb3D(f))ᶜ = 0 := measure_mono_null
    (show (sd3D(f) ∪ sb3D(f))ᶜ ⊆ (sb3D(f))ᶜ from fun _ h hΓ ↦ h (Or.inr hΓ))
    (coneSurfaceMeasure3D_compl_boundary hf)
  change (vR(sd3D(f))) (sd3D(f) ∪ sb3D(f))ᶜ + (coneSurfaceMeasure3D f) (sd3D(f) ∪ sb3D(f))ᶜ = 0
  rw [h1, h2, add_zero]

/-- Pointwise convergence of all 3D Cartesian scaled fields on $\Omega' \cup \Gamma'$
(`\label{eq418}_{1..4}`). -/
theorem tendsto_coneScaled3D_of_mem {γ K u_inf : ℝ} (hγ1 : γ ≠ 1) (hK : K ≠ 0) (hu : u_inf ≠ 0)
    {f : ℝ → ℝ} (hf : CD2(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl f x) {p : R3}
    (hdom : p ∈ sd3D(f) ∪ sb3D(f)) :
    Tendsto (fun τ ↦ coneScaledU3D τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDU3D f p)) ∧
    Tendsto (fun τ ↦ coneScaledV3D τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDV3D f p)) ∧
    Tendsto (fun τ ↦ coneScaledW3D τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDW3D f p)) ∧
    Tendsto (fun τ ↦ coneScaledE3D γ K τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDE3D γ K f p)) := by
  have hf1 := of21(hf)
  have hf_nn : ∀ x ≥ 0, 0 ≤ f x := fun _ hx ↦ b_nonneg hf1 hf0 (fun _ ht ↦ (hp _ ht).le) hx
  have hcyl := mem_cyl_of_mem_3D hf_nn hdom
  have heqU : (fun τ ↦ coneScaledU3D τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)]
      fun τ ↦ coneScaledU τ u_inf f (p.1, cylRadius p) :=
    eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
      simp only [coneScaledU3D_def, coneEulerU3D, cartVelOfAxisym_fst, cylRadius_scale_pos hτ,
        coneScaledU_def]
  have heqE : (fun τ ↦ coneScaledE3D γ K τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)]
      fun τ ↦ coneScaledE γ K τ u_inf f (p.1, cylRadius p) :=
    eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
      simp only [coneScaledE3D_def, coneEulerE3D, cylRadius_scale_pos hτ, coneScaledE_def]
  have hU_hsd : coneHSDU3D f p = coneHSDU f (p.1, cylRadius p) := by
    simp only [coneHSDU3D, cartVelOfAxisym_fst]
  have hE_hsd : coneHSDE3D γ K f p = coneHSDE γ K f (p.1, cylRadius p) := rfl
  refine ⟨(hU_hsd ▸ tendsto_coneScaledU_of_mem hf hf0 hp hu hcyl).congr' heqU.symm, ?_, ?_,
    (hE_hsd ▸ tendsto_coneScaledE hγ1 hK hu hcyl).congr' heqE.symm⟩
  · by_cases hr : cylRadius p = 0
    · obtain ⟨hp1, hp2⟩ := cylRadius_eq_zero_iff.mp hr
      have heq : (fun τ ↦ coneScaledV3D τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 0 :=
        eventually_of_mem self_mem_nhdsWithin fun τ _ ↦ by
          simp only [coneScaledV3D_def, coneEulerV3D, cartVelOfAxisym_def, hp1, hp2, mul_zero,
            show cylRadius (p.1, (0 : ℝ), (0 : ℝ)) = 0 from by simp [cylRadius_def], ↓reduceIte,
            zero_div]
      have h0 : coneHSDV3D f p = 0 := by
        simp only [coneHSDV3D, cartVelOfAxisym_def, hr, ↓reduceIte]
      rw [h0]; exact tendsto_const_nhds.congr' heq.symm
    · have heq : (fun τ ↦ coneScaledV3D τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)]
          fun τ ↦ coneScaledV τ u_inf f (p.1, cylRadius p) * (p.2.1 / cylRadius p) :=
        eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
          have hrq : cylRadius (p.1, τ * p.2.1, τ * p.2.2) ≠ 0 := by
            rw [cylRadius_scale_pos hτ]; exact mul_ne_zero hτ.ne' hr
          dsimp only; rw [coneScaledV3D_def, coneEulerV3D, cartVelOfAxisym_def, ite_eq_right hrq,
            cylRadius_scale_pos hτ, coneScaledV_def]
          dsimp only; rw [mul_div_mul_left _ _ hτ.ne']; ring
      have h0 : coneHSDV3D f p = coneHSDV f (p.1, cylRadius p) * (p.2.1 / cylRadius p) := by
        rw [coneHSDV3D, cartVelOfAxisym_def, ite_eq_right hr]
      exact (h0 ▸ (tendsto_coneScaledV_of_mem hf1 hf0 hp hu hcyl).mul_const _).congr' heq.symm
  · by_cases hr : cylRadius p = 0
    · obtain ⟨hp1, hp2⟩ := cylRadius_eq_zero_iff.mp hr
      have heq : (fun τ ↦ coneScaledW3D τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 0 :=
        eventually_of_mem self_mem_nhdsWithin fun τ _ ↦ by
          simp only [coneScaledW3D_def, coneEulerW3D, cartVelOfAxisym_def, hp1, hp2, mul_zero,
            show cylRadius (p.1, (0 : ℝ), (0 : ℝ)) = 0 from by simp [cylRadius_def], ↓reduceIte,
            zero_div]
      have h0 : coneHSDW3D f p = 0 := by
        simp only [coneHSDW3D, cartVelOfAxisym_def, hr, ↓reduceIte]
      rw [h0]; exact tendsto_const_nhds.congr' heq.symm
    · have heq : (fun τ ↦ coneScaledW3D τ u_inf f p) =ᶠ[𝓝[>] (0 : ℝ)]
          fun τ ↦ coneScaledV τ u_inf f (p.1, cylRadius p) * (p.2.2 / cylRadius p) :=
        eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
          have hrq : cylRadius (p.1, τ * p.2.1, τ * p.2.2) ≠ 0 := by
            rw [cylRadius_scale_pos hτ]; exact mul_ne_zero hτ.ne' hr
          dsimp only; rw [coneScaledW3D_def, coneEulerW3D, cartVelOfAxisym_def, ite_eq_right hrq,
            cylRadius_scale_pos hτ, coneScaledV_def]
          dsimp only; rw [mul_div_mul_left _ _ hτ.ne']; ring
      have h0 : coneHSDW3D f p = coneHSDV f (p.1, cylRadius p) * (p.2.2 / cylRadius p) := by
        rw [coneHSDW3D, cartVelOfAxisym_def, ite_eq_right hr]
      exact (h0 ▸ (tendsto_coneScaledV_of_mem hf1 hf0 hp hu hcyl).mul_const _).congr' heq.symm

/-- **Theorem 4.1 (`\label{main theorem 3D}`, `\label{thm41}`)**: full 3D axisymmetric Euler and
HSD Radon-measure solution existence, 3D Cartesian slip compatibility, Radon–Nikodym $\tau^2$
density identification and $O(\tau^4)$ compact error bound wrt $\bar{\mu}$, $\bar{\mu}$-a.e.
Cartesian field convergence (`\label{eq418}`), and wall-pressure convergence. -/
theorem thm_cone_hypersonic_similarity {γ K ρ_inf u_inf : ℝ} (hγ : 1 < γ) (hK : 0 < K)
    (hρ : 0 < ρ_inf) (hu : 0 < u_inf) {f : ℝ → ℝ} (hf : CD2(f)) (hf0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl f x)
    (hexist_euler : ∀ᶠ τ in 𝓝[>] 0, ∀ x ≥ 0,
      0 ≤ f x * qW(τ,f,x) ^ ((3 : ℝ) / 2) +
        γ * K ^ 2 * (bCurv f x * coneM τ f x + sW(τ,f,x) * f x * bSl f x ^ 2))
    (hexist_hsd : ∀ x > 0,
      0 < 2 * f x + γ * K ^ 2 * (2 * f x * bSl f x ^ 2 + f x ^ 2 * bCurv f x)) :
    let hf1 := of21(hf); let μ := coneSimilarityRefMeasure3D f
    ((∀ᶠ τ in 𝓝[>] 0, IsConeEulerAxisymRadonSolution γ K τ ρ_inf u_inf f hf1
        (coneEulerVarrho τ ρ_inf f) (coneEulerU τ u_inf f)
        (coneEulerV τ u_inf f) (coneEulerE γ K τ u_inf f)) ∧
      IsConeHSDAxisymRadonSolution γ K f hf1 (coneHSDVarrho f)
        (coneHSDU f) (coneHSDV f) (coneHSDE γ K f)) ∧
    ((∀ τ ≥ 0, IsConeSlip3DRepaired τ f (coneEulerU3D τ u_inf f)
        (coneEulerV3D τ u_inf f) (coneEulerW3D τ u_inf f)) ∧
      IsConeHSDSlip3D f (coneHSDV3D f) (coneHSDW3D f)) ∧
    ((∀ τ > 0, (fun p ↦ ((coneScaledVarrho3D τ ρ_inf f).rnDeriv μ p).toReal) =ᵐ[μ]
        coneScaledDensity3D τ ρ_inf f) ∧
      ((fun p ↦ ((coneHSDVarrho3D f).rnDeriv μ p).toReal) =ᵐ[μ] coneHSDDensity3D f)) ∧
    (∀ᵐ p ∂μ,
      Tendsto (fun τ ↦ coneScaledU3D τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDU3D f p)) ∧
      Tendsto (fun τ ↦ coneScaledV3D τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDV3D f p)) ∧
      Tendsto (fun τ ↦ coneScaledW3D τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDW3D f p)) ∧
      Tendsto (fun τ ↦ coneScaledE3D γ K τ u_inf f p) (𝓝[>] 0) (𝓝 (coneHSDE3D γ K f p)) ∧
      (fun τ ↦ coneScaledDensity3D τ ρ_inf f p - τ ^ 2 * coneHSDDensity3D f p) =o[𝓝[>] 0]
        (fun τ ↦ τ ^ 2)) ∧
    (∀ K_set : Set R3, IsCompact K_set → ∃ C ≥ 0, ∀ τ > 0,
      ∀ᵐ p ∂(μ.restrict K_set),
        |((coneScaledVarrho3D τ ρ_inf f).rnDeriv μ p).toReal -
          τ ^ 2 * ((coneHSDVarrho3D f).rnDeriv μ p).toReal| ≤ C * τ ^ 4) ∧
    (∀ x ≥ 0, Tendsto (fun τ ↦ coneScaledWallPressure γ K τ ρ_inf u_inf f x)
      (𝓝[>] 0) (𝓝 (coneHSDWallPressure γ K f x))) := by
  intro hf1 μ
  have hcyl := thm_cone_hypersonic_similarity_cyl hγ hK hρ hu hf hf0 hp hexist_euler hexist_hsd
  have hf_nn : ∀ x ≥ 0, 0 ≤ f x := fun _ hx ↦ b_nonneg hf1 hf0 (fun _ ht ↦ (hp _ ht).le) hx
  refine ⟨⟨hcyl.1, hcyl.2.1⟩, ⟨fun τ hτ ↦ ?_, ?_⟩,
    ⟨fun τ hτ ↦ rnDeriv_coneScaledVarrho3D hτ hρ hf1 hf0 hp, rnDeriv_coneHSDVarrho3D hf1 hf0 hp⟩,
    ?_, fun _ hKs ↦ rnDeriv_coneScaledVarrho3D_compact_bound hρ hf1 hf0 hp hKs, hcyl.2.2.2.2.2.2⟩
  · exact isConeSlip3DRepaired_of_isConeSlipCyl hτ hf_nn (isConeSlipCyl_coneEuler τ u_inf f)
  · exact isConeHSDSlip3D_of_isConeHSDSlipCyl hf_nn (coneHSDU f) (isConeHSDSlipCyl_coneHSD f)
  · filter_upwards [ae_mem_coneSimilarityRefMeasure3D hf1] with p hdom
    have h4 := tendsto_coneScaled3D_of_mem hγ.ne' hK.ne' hu.ne' hf hf0 hp hdom
    exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, coneScaledDensity3D_isLittleO_sq hρ.ne' hf1 hf0 hp⟩

/-! ### 4. Printed single-$\tau$ Radon–Nikodym and integral scaling witness and non-vacuity -/

private lemma bSlope_id_Ici3D {x : ℝ} (hx : 0 ≤ x) : bSl id x = 1 := by
  rw [bSlope_def]; exact (hasDerivWithinAt_id x (Ici 0)).derivWithin (uniqueDiffOn_Ici 0 x hx)

/-- Counterexample to the printed single-$\tau$ scaling factor in `\label{eq418}`
(`Main-v6.tex:1076`) and `\label{3.70}` (`Main-v6.tex:1629`): on the straight cone $f(x) = x$ with
$\rho_\infty = 1$, the exact bulk Radon–Nikodym ratio is $\tau^2$ rather than $\tau$, so both the
pointwise $o(\tau)$ formula, the $\mu_{cyl}$-a.e. sequential `rnDeriv` asymptotic along
$\tau_n = 1/(n+2)$, and the printed $\tau$-weighted integral formula fail. -/
theorem counterexample_cone_rnDeriv_printed_tau :
    CD2((id : ℝ → ℝ)) ∧ (id : ℝ → ℝ) 0 = 0 ∧ (∀ x ≥ 0, 0 < bSl (id : ℝ → ℝ) x) ∧
    ((1 : ℝ), (2 : ℝ)) ∈ coneScaledDomainCyl id ∧ ((1 : ℝ), (2 : ℝ), (0 : ℝ)) ∈ sd3D(id) ∧
    ¬ ((fun τ ↦ coneScaledDensityCyl τ 1 id (1, 2) - τ * coneHSDDensityCyl id (1, 2))
        =o[𝓝[>] 0] (fun τ ↦ τ)) ∧
    ¬ ((fun τ ↦ coneScaledDensity3D τ 1 id (1, 2, 0) - τ * coneHSDDensity3D id (1, 2, 0))
        =o[𝓝[>] 0] (fun τ ↦ τ)) ∧
    (0 < coneSimilarityRefMeasureCyl id (Metric.closedBall (1, 2) (1 / 4)) ∧
      ¬ (∀ᵐ p ∂((coneSimilarityRefMeasureCyl id).restrict (Metric.closedBall (1, 2) (1 / 4))),
        (fun n : ℕ ↦
          let τ : ℝ := 1 / ((n : ℝ) + 2)
          ((coneScaledVarrho τ 1 id).rnDeriv (coneSimilarityRefMeasureCyl id) p).toReal -
            τ * ((coneHSDVarrho id).rnDeriv (coneSimilarityRefMeasureCyl id) p).toReal)
          =o[atTop] (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)))) ∧
    (∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ p, 0 ≤ φ p) ∧
      ((∫ p in coneScaledDomainCyl id, p.2 * φ p) +
        ∫ x in Ici (0 : ℝ), id x * (coneWrho (1 / 2) 1 id x / ((1 / 2) * 1)) *
          φ (x, id x) * sW(1 / 2, id, x)) ≠ 0 ∧
      ∫ p, φ p ∂coneScaledVarrho (1 / 2) 1 id ≠
        (1 / 2 : ℝ) * ((∫ p in coneScaledDomainCyl id, p.2 * φ p) +
          ∫ x in Ici (0 : ℝ), id x * (coneWrho (1 / 2) 1 id x / ((1 / 2) * 1)) *
            φ (x, id x) * sW(1 / 2, id, x))) := by
  have hf1 : CD1((id : ℝ → ℝ)) := contDiffOn_id.of_le one_le_two
  have hp : ∀ x ≥ 0, 0 < bSl (id : ℝ → ℝ) x := fun _ hx ↦ by
    rw [bSlope_id_Ici3D hx]; exact one_pos
  have h12_dom : ((1 : ℝ), (2 : ℝ)) ∈ coneScaledDomainCyl id := ⟨zero_le_one, by norm_num⟩
  have h12_nbdy : ((1 : ℝ), (2 : ℝ)) ∉ coneScaledBoundaryCyl id :=
    disjoint_left.mp (disjoint_epigraphDomain_epigraphBoundary id) h12_dom
  have h120_dom : ((1 : ℝ), (2 : ℝ), (0 : ℝ)) ∈ sd3D(id) :=
    mem_coneScaledDomain3D.mpr ⟨zero_le_one, by simp⟩
  have h120_nbdy : ((1 : ℝ), (2 : ℝ), (0 : ℝ)) ∉ sb3D(id) :=
    disjoint_left.mp (disjoint_coneScaledDomain3D_boundary id) h120_dom
  let A : Set (ℝ × ℝ) := Metric.closedBall ((1 : ℝ), (2 : ℝ)) (1 / 4)
  have hA_dom : A ⊆ coneScaledDomainCyl id := fun p hpA ↦ by
    have h1 : |p.1 - 1| ≤ 1 / 4 := Real.dist_eq p.1 1 ▸
      (le_max_left _ _).trans (Metric.mem_closedBall.mp hpA)
    have h2 : |p.2 - 2| ≤ 1 / 4 := Real.dist_eq p.2 2 ▸
      (le_max_right _ _).trans (Metric.mem_closedBall.mp hpA)
    obtain ⟨h1l, h1u⟩ := abs_le.mp h1; obtain ⟨h2l, _⟩ := abs_le.mp h2
    exact ⟨by linarith, by dsimp [id]; linarith⟩
  have hA_pos : 0 < coneSimilarityRefMeasureCyl id A := by
    let S : Set (ℝ × ℝ) := Ioo (3 / 4 : ℝ) (5 / 4) ×ˢ Ioo (7 / 4 : ℝ) (9 / 4)
    have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
    have hSA : S ⊆ A := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hS_dom : S ⊆ coneScaledDomainCyl id := hSA.trans hA_dom
    have hS_hp : S ⊆ halfPlane := fun p hpS ↦ by
      have hpΩ := hS_dom hpS
      exact mem_halfPlane.mpr (hpΩ.1.trans hpΩ.2.le)
    have hvolS : (0 : ℝ≥0∞) < volume S := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hle : volume S ≤ circularLebesgue S := by
      rw [circularLebesgue_def, withDensity_apply _ hSm, Measure.restrict_restrict hSm,
        inter_eq_left.mpr hS_hp, ← setLIntegral_one]
      refine setLIntegral_mono_ae' hSm (ae_of_all _ fun p hpS ↦ ?_)
      have h1le : (1 : ℝ) ≤ p.2 := by linarith [hpS.2.1]
      simpa using ENNReal.ofReal_le_ofReal h1le
    have hle2 : circularLebesgue S ≤ coneSimilarityRefMeasureCyl id A := by
      calc circularLebesgue S = (circularLebesgue.restrict (coneScaledDomainCyl id)) S := by
            rw [Measure.restrict_apply hSm, inter_eq_left.mpr hS_dom]
        _ ≤ (circularLebesgue.restrict (coneScaledDomainCyl id)) A := measure_mono hSA
        _ ≤ coneSimilarityRefMeasureCyl id A := by
            rw [coneSimilarityRefMeasureCyl_def, add_apply]; exact le_self_add
    exact hvolS.trans_le (hle.trans hle2)
  refine ⟨contDiffOn_id, rfl, hp, h12_dom, h120_dom, ?_, ?_, ⟨hA_pos, ?_⟩, ?_⟩
  · intro ho
    obtain ⟨τ, hlo, h1, h2⟩ :=
      ((Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1 / 2)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
    simp only [coneScaledDensityCyl_def, coneHSDDensityCyl_def, indicator_of_mem h12_dom,
      indicator_of_notMem h12_nbdy, zero_add, mul_one, Real.norm_eq_abs, abs_of_pos h1] at hlo
    rw [abs_of_neg (by nlinarith)] at hlo; nlinarith
  · intro ho
    obtain ⟨τ, hlo, h1, h2⟩ :=
      ((Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1 / 2)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
    simp only [coneScaledDensity3D_def, coneHSDDensity3D_def, indicator_of_mem h120_dom,
      indicator_of_notMem h120_nbdy, zero_add, mul_one, Real.norm_eq_abs, abs_of_pos h1] at hlo
    rw [abs_of_neg (by nlinarith)] at hlo; nlinarith
  · intro hae
    let μ := coneSimilarityRefMeasureCyl id
    have hne : (μ.restrict A) univ ≠ 0 := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hA_pos.ne'
    have _ : NeBot (ae (μ.restrict A)) := ae_neBot.mpr fun h ↦ hne (by simp [h])
    have hae_rn : ∀ᵐ p ∂(μ.restrict A), ∀ n : ℕ,
        ((coneScaledVarrho (1 / ((n : ℝ) + 2)) 1 id).rnDeriv μ p).toReal =
          coneScaledDensityCyl (1 / ((n : ℝ) + 2)) 1 id p :=
      ae_all_iff.mpr fun n ↦ ae_restrict_of_ae
        (rnDeriv_coneScaledVarrho (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)) one_pos hf1 rfl hp)
    have hae_hsd : ∀ᵐ p ∂(μ.restrict A),
        ((coneHSDVarrho id).rnDeriv μ p).toReal = coneHSDDensityCyl id p :=
      ae_restrict_of_ae (rnDeriv_coneHSDVarrho hf1 rfl hp)
    obtain ⟨p, hpA, hprn, hphsd, hpo⟩ :=
      ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).and
        (hae_rn.and (hae_hsd.and hae))).exists
    have hp_dom := hA_dom hpA
    have hp_nbdy : p ∉ coneScaledBoundaryCyl id :=
      disjoint_left.mp (disjoint_epigraphDomain_epigraphBoundary id) hp_dom
    have hsub : (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) ^ 2 - (1 / ((n : ℝ) + 2))) =o[atTop]
        (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) :=
      hpo.congr_left fun n ↦ by
        dsimp only
        rw [hprn n, hphsd, coneScaledDensityCyl_def, coneHSDDensityCyl_def,
          indicator_of_mem hp_dom, indicator_of_notMem hp_nbdy, indicator_of_mem hp_dom,
          indicator_of_notMem hp_nbdy, zero_add, zero_add, mul_one]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hsub
      (by norm_num : (0 : ℝ) < 1 / 2))
    let m : ℕ := max N 4
    have hm := hN m (le_max_left N 4)
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N 4
    set t : ℝ := 1 / ((m : ℝ) + 2)
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 6 := by
      dsimp only [t]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    simp only [Real.norm_eq_abs, abs_of_pos ht0] at hm
    change |t ^ 2 - t| ≤ 1 / 2 * t at hm
    rw [abs_of_neg (by nlinarith)] at hm; nlinarith
  · obtain ⟨φ, htsupp, hcomp, hcd, hrng, hφc⟩ :=
      exists_contDiff_tsupport_subset (s := Metric.ball ((1 : ℝ), (2 : ℝ)) (1 / 4))
        (x := (1, 2)) (n := 1) (Metric.ball_mem_nhds _ (by norm_num))
    have hsuppA : Function.support φ ⊆ A :=
      (subset_tsupport φ).trans (htsupp.trans Metric.ball_subset_closedBall)
    have hzeroA : ∀ p ∉ A, φ p = 0 := fun p hp ↦ Function.notMem_support.mp (hp ∘ fun h ↦ hsuppA h)
    have hnn : ∀ p, 0 ≤ φ p := fun p ↦ (hrng ⟨p, rfl⟩).1
    have hzero_bdy : ∀ x, φ (x, id x) = 0 := fun x ↦ hzeroA (x, id x) fun hmem ↦ by
      have h1 : |x - 1| ≤ 1 / 4 := Real.dist_eq x 1 ▸
        (le_max_left _ _).trans (Metric.mem_closedBall.mp hmem)
      have h2 : |x - 2| ≤ 1 / 4 := Real.dist_eq x 2 ▸
        (le_max_right _ _).trans (Metric.mem_closedBall.mp hmem)
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    have hzero_dom : ∀ p ∉ coneScaledDomainCyl id, p.2 * φ p = 0 := fun p hp ↦ by
      rw [hzeroA p (hp ∘ fun h ↦ hA_dom h), mul_zero]
    have hpos_int : 0 < ∫ p in coneScaledDomainCyl id, p.2 * φ p := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_dom]
      have hphi_pos : 0 < ∫ p, φ p :=
        hcd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcomp hnn
          (by rw [hφc]; exact one_ne_zero)
      have h_le : ∫ p, φ p ≤ ∫ p, p.2 * φ p := by
        refine integral_mono (hcd.continuous.integrable_of_hasCompactSupport hcomp)
          ((continuous_snd.mul hcd.continuous).integrable_of_hasCompactSupport hcomp.mul_left)
          fun p ↦ ?_
        by_cases hpA : p ∈ A
        · have h2 : |p.2 - 2| ≤ 1 / 4 := Real.dist_eq p.2 2 ▸
            (le_max_right _ _).trans (Metric.mem_closedBall.mp hpA)
          have h1p : (1 : ℝ) ≤ p.2 := by linarith [(abs_le.mp h2).1]
          exact le_mul_of_one_le_left (hnn p) h1p
        · simp [hzeroA p hpA]
      linarith
    have hbdy_zero : (∫ x in Ici (0 : ℝ), id x * (coneWrho (1 / 2) 1 id x / ((1 / 2) * 1)) *
        φ (x, id x) * sW(1 / 2, id, x)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by rw [hzero_bdy x, mul_zero, zero_mul]
    have hint_eq := integral_coneScaledVarrho (by norm_num : (0 : ℝ) < 1 / 2) one_pos hf1 rfl hp
      hcd.continuous hcomp
    refine ⟨φ, hcd, hcomp, hnn, ?_, ?_⟩
    · rw [hbdy_zero, add_zero]; exact hpos_int.ne'
    · rw [hint_eq, hbdy_zero, add_zero]; nlinarith

/-- Non-vacuity witness on the genuinely curved convex quadratic cone $f(x) = x + x^2$ with
$\gamma = 2$, $K = 1$, $\rho_\infty = 1$, $u_\infty = 1$, verifying all standing hypotheses of
`thm_cone_hypersonic_similarity`. -/
theorem nonvacuous_curved_cone_similarity :
    let f : ℝ → ℝ := fun x ↦ x + x ^ 2
    CD2(f) ∧ f 0 = 0 ∧ (∀ x ≥ 0, 0 < bSl f x) ∧ (∀ x ≥ 0, bCurv f x = 2) ∧
    f 1 ≠ 1 * bSl f 0 ∧
    (∀ᶠ τ in 𝓝[>] 0, ∀ x ≥ 0,
      0 ≤ f x * qW(τ,f,x) ^ ((3 : ℝ) / 2) +
        2 * 1 ^ 2 * (bCurv f x * coneM τ f x + sW(τ,f,x) * f x * bSl f x ^ 2)) ∧
    (∀ x > 0, 0 < 2 * f x + 2 * 1 ^ 2 * (2 * f x * bSl f x ^ 2 + f x ^ 2 * bCurv f x)) ∧
    (let hf1 := of21((by fun_prop : ContDiffOn ℝ 2 f (Ici 0)))
     let μ := coneSimilarityRefMeasure3D f
     ((∀ᶠ τ in 𝓝[>] 0, IsConeEulerAxisymRadonSolution 2 1 τ 1 1 f hf1
         (coneEulerVarrho τ 1 f) (coneEulerU τ 1 f)
         (coneEulerV τ 1 f) (coneEulerE 2 1 τ 1 f)) ∧
       IsConeHSDAxisymRadonSolution 2 1 f hf1 (coneHSDVarrho f)
         (coneHSDU f) (coneHSDV f) (coneHSDE 2 1 f)) ∧
     ((∀ τ ≥ 0, IsConeSlip3DRepaired τ f (coneEulerU3D τ 1 f)
         (coneEulerV3D τ 1 f) (coneEulerW3D τ 1 f)) ∧
       IsConeHSDSlip3D f (coneHSDV3D f) (coneHSDW3D f)) ∧
     ((∀ τ > 0, (fun p ↦ ((coneScaledVarrho3D τ 1 f).rnDeriv μ p).toReal) =ᵐ[μ]
         coneScaledDensity3D τ 1 f) ∧
       ((fun p ↦ ((coneHSDVarrho3D f).rnDeriv μ p).toReal) =ᵐ[μ] coneHSDDensity3D f)) ∧
     (∀ᵐ p ∂μ,
       Tendsto (fun τ ↦ coneScaledU3D τ 1 f p) (𝓝[>] 0) (𝓝 (coneHSDU3D f p)) ∧
       Tendsto (fun τ ↦ coneScaledV3D τ 1 f p) (𝓝[>] 0) (𝓝 (coneHSDV3D f p)) ∧
       Tendsto (fun τ ↦ coneScaledW3D τ 1 f p) (𝓝[>] 0) (𝓝 (coneHSDW3D f p)) ∧
       Tendsto (fun τ ↦ coneScaledE3D 2 1 τ 1 f p) (𝓝[>] 0) (𝓝 (coneHSDE3D 2 1 f p)) ∧
       (fun τ ↦ coneScaledDensity3D τ 1 f p - τ ^ 2 * coneHSDDensity3D f p) =o[𝓝[>] 0]
         (fun τ ↦ τ ^ 2)) ∧
     (∀ K_set : Set R3, IsCompact K_set → ∃ C ≥ 0, ∀ τ > 0,
       ∀ᵐ p ∂(μ.restrict K_set),
         |((coneScaledVarrho3D τ 1 f).rnDeriv μ p).toReal -
           τ ^ 2 * ((coneHSDVarrho3D f).rnDeriv μ p).toReal| ≤ C * τ ^ 4) ∧
     (∀ x ≥ 0, Tendsto (fun τ ↦ coneScaledWallPressure 2 1 τ 1 1 f x)
       (𝓝[>] 0) (𝓝 (coneHSDWallPressure 2 1 f x)))) := by
  intro f
  have hf : CD2(f) := by dsimp [f]; fun_prop
  have hf0 : f 0 = 0 := by norm_num [f]
  have hd1 (x : ℝ) : HasDerivAt f (1 + 2 * x) x := by
    simpa [f] using (hasDerivAt_id x).fun_add ((hasDerivAt_pow 2 x).congr_deriv (by norm_num))
  have hsl {x : ℝ} (hx : 0 ≤ x) : bSl f x = 1 + 2 * x := by
    rw [bSlope_def]; exact (hd1 x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hp : ∀ x ≥ 0, 0 < bSl f x := fun x hx ↦ by rw [hsl hx]; linarith
  have hcurv : ∀ x ≥ 0, bCurv f x = 2 := fun x hx ↦ by
    rw [bCurv_def, iteratedDerivWithin_succ]
    have hd2 : HasDerivWithinAt (fun t : ℝ ↦ 1 + 2 * t) 2 (Ici 0) x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).congr_deriv
        (by norm_num) |>.hasDerivWithinAt
    exact (hd2.congr (fun _ ht ↦ by rw [iteratedDerivWithin_one, ← bSlope_def, hsl ht])
      (by rw [iteratedDerivWithin_one, ← bSlope_def, hsl hx])).derivWithin
      (uniqueDiffOn_Ici 0 x hx)
  have hcurv_ne : f 1 ≠ 1 * bSl f 0 := by rw [hsl le_rfl]; norm_num [f]
  have hex_e : ∀ᶠ τ in 𝓝[>] 0, ∀ x ≥ 0,
      0 ≤ f x * qW(τ,f,x) ^ ((3 : ℝ) / 2) +
        2 * 1 ^ 2 * (bCurv f x * coneM τ f x + sW(τ,f,x) * f x * bSl f x ^ 2) :=
    eventually_of_mem self_mem_nhdsWithin fun τ _ x hx ↦ by
      have hfx : 0 ≤ f x := by dsimp [f]; nlinarith
      have hc : 0 ≤ bCurv f x := by rw [hcurv x hx]; norm_num
      have hM : 0 ≤ coneM τ f x := by
        rw [coneM_def]
        exact intervalIntegral.integral_nonneg (μ := volume) hx fun t ht ↦
          div_nonneg (mul_nonneg (by dsimp [f]; nlinarith [ht.1]) (hp t ht.1).le)
            (Real.sqrt_nonneg _)
      positivity
  have hex_h : ∀ x > 0,
      0 < 2 * f x + 2 * 1 ^ 2 * (2 * f x * bSl f x ^ 2 + f x ^ 2 * bCurv f x) := fun x hx ↦ by
    have hfx : 0 < f x := by dsimp [f]; nlinarith
    have hc : 0 ≤ bCurv f x := by rw [hcurv x hx.le]; norm_num
    have h2 : 0 ≤ 2 * 1 ^ 2 * (2 * f x * bSl f x ^ 2 + f x ^ 2 * bCurv f x) := by positivity
    linarith
  exact ⟨hf, hf0, hp, hcurv, hcurv_ne, hex_e, hex_h,
    thm_cone_hypersonic_similarity one_lt_two one_pos one_pos one_pos hf hf0 hp hex_e hex_h⟩

end Papers.arxiv_2508_16909
end

