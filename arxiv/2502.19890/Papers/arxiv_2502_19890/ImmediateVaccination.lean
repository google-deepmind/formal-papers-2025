module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minseok Kim, Yeongjong Kim, Yeoneung Kim,
   "Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models",
   arXiv:2502.19890 (v1), https://arxiv.org/abs/2502.19890, DOI:
   https://doi.org/10.3934/mbe.2025059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19890.ComparisonPrinciple

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Dynamics.Flow.Variational

/-!
# Immediate-Vaccination Smoothness, Classical Transport PDE, and Variational Sensitivity

This module formalizes the analytical and variational foundations of Section 2.2 of Kim, Kim, and
Kim (`arXiv:2502.19890v1`, `main.tex:199-275`):

1. **$C^\infty$ Regularity and Classical Linear Transport PDE `\eqref{eq:u0}`**:
   Using a compactly-supported smooth cutoff of the autonomous constant-vaccination SIR field,
   `TauCeti.flowOfLipschitz`, and the Banach-space smooth implicit function theorem
   (`ContDiffAt.implicitFunction`), we prove that $u^{r_0}$ is $C^\infty$ (`ContDiffOn ℝ ∞`)
   on the open state domain $\Omega = (0, \infty) \times (\mu, \infty)$
   and classically satisfies $\mathcal{D}^0[u^{r_0}] = 1$ (`\eqref{eq:u0}`, `main.tex:207, 250`).
2. **Variational Sensitivity and First-Integral Sign Analysis**:
   Via the flow variational equation (`TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply`) and the
   exact differential invariant
   $$\left(\beta - \frac{\gamma}{S(t)}\right)\xi(t) + \left(\beta + \frac{c}{I(t)}\right)\zeta(t)
     = \beta - \frac{\gamma}{x_0},$$
   we prove $\partial_x u^{r_0}(x, y) > 0$ strictly on $(0, \gamma / \beta] \times (\mu, \infty)$
   and strictly positive vertical sensitivity $\zeta_0(\tau^*) > 0$ along super-threshold
   uncontrolled segments.
3. **Smooth Local Extension and Derivatives of the Bang-Bang Objective**:
   We establish $\tau$-differentiability of `bangBangObjective` along interior uncontrolled segments
   and construct local $C^\infty$ extensions with exact directional derivative bounds for the
   viscosity comparison proof of Theorem 2 in `BangBangControl.lean`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ContDiff Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2502_19890

/-! ### 1. Switching Region and Bang-Bang Objective Definitions -/

/-- Immediate-vaccination optimality / switching region (`main.tex:204-205`)
$$\mathcal{S} = \{z \in [0, \infty) \times [\mu, \infty) : u(z) = u^{r_0}(z)\}.$$ -/
def switchingRegion (β γ μ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z ∈ sirClosedDomain μ |
    minEradicationTimeVec β γ μ z = eradicationTimeVec β γ μ immediateControl z}

/-- Definitional expansion of `switchingRegion`. -/
lemma switchingRegion_def (β γ μ : ℝ) :
    switchingRegion β γ μ =
      {z ∈ sirClosedDomain μ |
        minEradicationTimeVec β γ μ z = eradicationTimeVec β γ μ immediateControl z} := by rfl

/-- Membership characterization for `switchingRegion`. -/
lemma mem_switchingRegion_iff {β γ μ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ switchingRegion β γ μ ↔
      z ∈ sirClosedDomain μ ∧
        minEradicationTimeVec β γ μ z = eradicationTimeVec β γ μ immediateControl z := by rfl

/-- Bang-bang switching objective (`main.tex:203`)
$$G(z, \tau) = \tau + u^{r_0}(S^0(\tau), I^0(\tau)),$$
where $(S^0, I^0)$ is the uncontrolled ($r \equiv 0$) SIR trajectory from $z = (z_0, z_1)$. -/
noncomputable def bangBangObjective (β γ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : ℝ :=
  τ + eradicationTime β γ μ immediateControl
    (controlledSIRS β γ zeroControl (z 0) (z 1) τ)
    (controlledSIRI β γ zeroControl (z 0) (z 1) τ)

/-- Definitional expansion of `bangBangObjective`. -/
lemma bangBangObjective_def (β γ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    bangBangObjective β γ μ z τ =
      τ + eradicationTime β γ μ immediateControl
        (controlledSIRS β γ zeroControl (z 0) (z 1) τ)
        (controlledSIRI β γ zeroControl (z 0) (z 1) τ) := by rfl

/-- Infimum of the bang-bang switching objective over $\tau \ge 0$ (`main.tex:203`). -/
noncomputable def infBangBangTimeVec (β γ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (bangBangObjective β γ μ z '' Ici 0)

/-- Definitional expansion of `infBangBangTimeVec`. -/
lemma infBangBangTimeVec_def (β γ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    infBangBangTimeVec β γ μ z = sInf (bangBangObjective β γ μ z '' Ici 0) := by rfl

/-! ### 2. Smooth Compactly-Supported Cutoff Flow for Constant-Rate SIR Dynamics -/

private noncomputable def smoothClamp (R s : ℝ) : ℝ :=
  s * Real.smoothTransition (R + 2 - s) * Real.smoothTransition (s + R + 2)

private lemma smoothClamp_eq_self {R s : ℝ} (hs : |s| ≤ R + 1) :
    smoothClamp R s = s := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  have ht1 : Real.smoothTransition (R + 2 - s) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have ht2 : Real.smoothTransition (s + R + 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [smoothClamp, ht1, ht2]

private lemma smoothClamp_eq_zero_of_ge {R s : ℝ} (hge : R + 2 ≤ |s|) :
    smoothClamp R s = 0 := by
  rcases le_abs.mp hge with hs | hs
  · have ht1 : Real.smoothTransition (R + 2 - s) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [smoothClamp, ht1]
  · have ht2 : Real.smoothTransition (s + R + 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [smoothClamp, ht2]

private lemma abs_smoothClamp_le {R : ℝ} (hR : 0 ≤ R) (s : ℝ) :
    |smoothClamp R s| ≤ R + 2 := by
  rcases le_or_gt (R + 2) |s| with hge | hlt
  · rw [smoothClamp_eq_zero_of_ge hge, abs_zero]
    linarith
  · dsimp only [smoothClamp]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have h1 : Real.smoothTransition (R + 2 - s) ≤ 1 := Real.smoothTransition.le_one _
    have h2 : Real.smoothTransition (s + R + 2) ≤ 1 := Real.smoothTransition.le_one _
    have hmul1 : |s| * Real.smoothTransition (R + 2 - s) ≤ |s| * 1 :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
    have hmul2 : (|s| * Real.smoothTransition (R + 2 - s)) *
        Real.smoothTransition (s + R + 2) ≤ (|s| * 1) * 1 :=
      mul_le_mul hmul1 h2 (Real.smoothTransition.nonneg _) (by positivity)
    linarith

private lemma contDiff_smoothClamp (R : ℝ) : ContDiff ℝ ∞ (smoothClamp R) := by
  rw [contDiff_infty]
  intro n
  unfold smoothClamp
  have ht1 : ContDiff ℝ (n : ℕ∞) (fun s : ℝ ↦ Real.smoothTransition (R + 2 - s)) :=
    (@Real.smoothTransition.contDiff (n : ℕ∞)).comp (contDiff_const.sub contDiff_id)
  have ht2 : ContDiff ℝ (n : ℕ∞) (fun s : ℝ ↦ Real.smoothTransition (s + R + 2)) :=
    (@Real.smoothTransition.contDiff (n : ℕ∞)).comp
      ((contDiff_id.add contDiff_const).add contDiff_const)
  exact_mod_cast (contDiff_id.mul ht1).mul ht2

private lemma continuous_coord (i : Fin 2) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z i :=
  (funext fun z ↦ coordCLM_apply i z) ▸ (coordCLM i).continuous

private lemma hasFDerivAt_coord (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) (coordCLM i) w :=
  (coordCLM i).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (coordCLM_apply i z).symm)

private lemma zeroControl_eq_const : zeroControl = fun _ : ℝ ↦ 0 :=
  funext zeroControl_apply

private lemma exists_lipschitzWith_smoothClamp (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (smoothClamp R) := by
  have hc1 : ContDiff ℝ 1 (smoothClamp R) := contDiff_infty.mp (contDiff_smoothClamp R) 1
  have hdiff : Differentiable ℝ (smoothClamp R) := hc1.differentiable one_ne_zero
  have hd_cont : Continuous (deriv (smoothClamp R)) := hc1.continuous_deriv_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(R + 3)) (R + 3)) hd_cont.continuousOn
  set C : ℝ≥0 := (max M 0).toNNReal
  refine ⟨C, lipschitzWith_of_nnNorm_deriv_le hdiff fun s ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
  rcases le_or_gt |s| (R + 3) with hin | hout
  · exact (hM s (abs_le.mp hin)).trans (le_max_left M 0)
  · have hzero : HasDerivAt (smoothClamp R) 0 s := by
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ u in 𝓝 s, R + 2 < |u| :=
        continuous_abs.continuousAt.eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [hev] with u hu
      exact smoothClamp_eq_zero_of_ge hu.le
    rw [hzero.deriv, norm_zero]
    exact le_max_right M 0

private noncomputable def cutoffSIRVel (β γ c R : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stateVecCLM
    (-β * smoothClamp R (coordCLM 0 z) * smoothClamp R (coordCLM 1 z) -
        c * smoothClamp R (coordCLM 0 z),
      β * smoothClamp R (coordCLM 0 z) * smoothClamp R (coordCLM 1 z) -
        γ * smoothClamp R (coordCLM 1 z))

private lemma cutoffSIRVel_eq_sirConstVel {β γ c R : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : |z 0| ≤ R + 1) (hz1 : |z 1| ≤ R + 1) :
    cutoffSIRVel β γ c R z = sirConstVel β γ c z := by
  dsimp only [cutoffSIRVel]
  rw [coordCLM_apply, coordCLM_apply, smoothClamp_eq_self hz0, smoothClamp_eq_self hz1,
    stateVecCLM_apply, sirConstVel_def]

private lemma cutoffSIRVel_eq_on_openBox {β γ c R : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : |z 0| < R + 1) (hz1 : |z 1| < R + 1) :
    cutoffSIRVel β γ c R =ᶠ[𝓝 z] sirConstVel β γ c := by
  have h0 : ∀ᶠ w in 𝓝 z, |w 0| < R + 1 :=
    (continuous_abs.comp (continuous_coord 0)).continuousAt.eventually (Iio_mem_nhds hz0)
  have h1 : ∀ᶠ w in 𝓝 z, |w 1| < R + 1 :=
    (continuous_abs.comp (continuous_coord 1)).continuousAt.eventually (Iio_mem_nhds hz1)
  filter_upwards [h0, h1] with w hw0 hw1
  exact cutoffSIRVel_eq_sirConstVel hw0.le hw1.le

private lemma contDiff_cutoffSIRVel (β γ c R : ℝ) :
    ContDiff ℝ ∞ (cutoffSIRVel β γ c R) := by
  unfold cutoffSIRVel
  have hc0 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothClamp R (coordCLM 0 z)) :=
    (contDiff_smoothClamp R).comp (coordCLM 0).contDiff
  have hc1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothClamp R (coordCLM 1 z)) :=
    (contDiff_smoothClamp R).comp (coordCLM 1).contDiff
  have hf1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      -β * smoothClamp R (coordCLM 0 z) * smoothClamp R (coordCLM 1 z) -
        c * smoothClamp R (coordCLM 0 z)) :=
    ((contDiff_const.mul hc0).mul hc1).sub (contDiff_const.mul hc0)
  have hf2 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      β * smoothClamp R (coordCLM 0 z) * smoothClamp R (coordCLM 1 z) -
        γ * smoothClamp R (coordCLM 1 z)) :=
    ((contDiff_const.mul hc0).mul hc1).sub (contDiff_const.mul hc1)
  exact stateVecCLM.contDiff.comp (hf1.prodMk hf2)

private lemma exists_lipschitzWith_cutoffSIRVel (β γ c : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffSIRVel β γ c R) := by
  obtain ⟨K₀, hK₀⟩ := exists_lipschitzWith_smoothClamp R
  set B : ℝ := R + 2
  have hB : 0 ≤ B := by positivity
  set L : ℝ := (2 * |β| * B + |c| + 2 * |β| * B + |γ|) * (K₀ : ℝ)
  have hL : 0 ≤ L := by positivity
  refine ⟨L.toNNReal, LipschitzWith.of_dist_le_mul fun z w ↦ ?_⟩
  rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm]
  set s₀ := smoothClamp R (z 0)
  set s₁ := smoothClamp R (z 1)
  set t₀ := smoothClamp R (w 0)
  set t₁ := smoothClamp R (w 1)
  have hs₀ : |s₀| ≤ B := abs_smoothClamp_le hR (z 0)
  have ht₁ : |t₁| ≤ B := abs_smoothClamp_le hR (w 1)
  have hd0 : |s₀ - t₀| ≤ (K₀ : ℝ) * ‖z - w‖ := by
    have h := hK₀.dist_le_mul (z 0) (w 0)
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa using abs_coord_zero_le_norm (z - w)) K₀.2)
  have hd1 : |s₁ - t₁| ≤ (K₀ : ℝ) * ‖z - w‖ := by
    have h := hK₀.dist_le_mul (z 1) (w 1)
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa using abs_coord_one_le_norm (z - w)) K₀.2)
  have hprod : |s₀ * s₁ - t₀ * t₁| ≤ 2 * B * ((K₀ : ℝ) * ‖z - w‖) := by
    have hid : s₀ * s₁ - t₀ * t₁ = s₀ * (s₁ - t₁) + (s₀ - t₀) * t₁ := by ring
    rw [hid]
    calc |s₀ * (s₁ - t₁) + (s₀ - t₀) * t₁|
        ≤ |s₀| * |s₁ - t₁| + |s₀ - t₀| * |t₁| := by
          simpa only [abs_mul] using abs_add_le (s₀ * (s₁ - t₁)) ((s₀ - t₀) * t₁)
      _ ≤ B * ((K₀ : ℝ) * ‖z - w‖) + ((K₀ : ℝ) * ‖z - w‖) * B := by gcongr
      _ = 2 * B * ((K₀ : ℝ) * ‖z - w‖) := by ring
  have hsub : cutoffSIRVel β γ c R z - cutoffSIRVel β γ c R w =
      stateVec ((-β) * (s₀ * s₁ - t₀ * t₁) + (-c) * (s₀ - t₀))
        (β * (s₀ * s₁ - t₀ * t₁) + (-γ) * (s₁ - t₁)) := by
    dsimp only [cutoffSIRVel]
    simp only [coordCLM_apply, stateVecCLM_apply]
    rw [stateVec_sub]
    congr 1 <;> ring
  rw [hsub]
  have ha0 : |(-β) * (s₀ * s₁ - t₀ * t₁) + (-c) * (s₀ - t₀)| ≤
      (2 * |β| * B + |c|) * ((K₀ : ℝ) * ‖z - w‖) := by
    calc |(-β) * (s₀ * s₁ - t₀ * t₁) + (-c) * (s₀ - t₀)|
        ≤ |β| * |s₀ * s₁ - t₀ * t₁| + |c| * |s₀ - t₀| := by
          simpa only [abs_mul, abs_neg] using
            abs_add_le ((-β) * (s₀ * s₁ - t₀ * t₁)) ((-c) * (s₀ - t₀))
      _ ≤ |β| * (2 * B * ((K₀ : ℝ) * ‖z - w‖)) + |c| * ((K₀ : ℝ) * ‖z - w‖) := by gcongr
      _ = (2 * |β| * B + |c|) * ((K₀ : ℝ) * ‖z - w‖) := by ring
  have ha1 : |β * (s₀ * s₁ - t₀ * t₁) + (-γ) * (s₁ - t₁)| ≤
      (2 * |β| * B + |γ|) * ((K₀ : ℝ) * ‖z - w‖) := by
    calc |β * (s₀ * s₁ - t₀ * t₁) + (-γ) * (s₁ - t₁)|
        ≤ |β| * |s₀ * s₁ - t₀ * t₁| + |γ| * |s₁ - t₁| := by
          simpa only [abs_mul, abs_neg] using
            abs_add_le (β * (s₀ * s₁ - t₀ * t₁)) ((-γ) * (s₁ - t₁))
      _ ≤ |β| * (2 * B * ((K₀ : ℝ) * ‖z - w‖)) + |γ| * ((K₀ : ℝ) * ‖z - w‖) := by gcongr
      _ = (2 * |β| * B + |γ|) * ((K₀ : ℝ) * ‖z - w‖) := by ring
  exact (norm_stateVec_le_add_abs _ _).trans (by dsimp only [L]; linarith)

private lemma contDiff_uncurry_cutoffFlow {β γ c R : ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (cutoffSIRVel β γ c R)) :
    ContDiff ℝ ∞ (Function.uncurry (TauCeti.flowOfLipschitz (cutoffSIRVel β γ c R) hv)) := by
  rw [contDiff_infty]
  intro n
  have h1 : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω)
      (Function.uncurry (TauCeti.flowOfLipschitz (cutoffSIRVel β γ c R) hv)) :=
    TauCeti.contDiff_flowOfLipschitz n _ hv
      (contDiff_infty.mp (contDiff_cutoffSIRVel β γ c R) (n + 1))
  exact h1.of_le (by norm_cast; omega)

private lemma constControl_mem_admissibleControls {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (fun _ : ℝ ↦ c) ∈ admissibleControls :=
  mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hc⟩

private lemma controlledSIRTraj_immediate_eq_const (β γ x y t : ℝ) :
    controlledSIRTraj β γ immediateControl x y t =
      controlledSIRTraj β γ (fun _ ↦ 1) x y t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [controlledSIRTraj_of_nonpos β γ _ x y ht, controlledSIRTraj_of_nonpos β γ _ x y ht]
  · exact controlledSIRTraj_congr_control β γ immediateControl_mem_admissibleControls
      (constControl_mem_admissibleControls ⟨zero_le_one, le_rfl⟩) x y ht.le
      (fun s hs ↦ bangBangControl_of_le hs.1) ⟨ht.le, le_rfl⟩

private lemma controlledSIRTraj_const_eq_flowOfLipschitz {β γ c R : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hc : c ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R)
    {K : ℝ≥0} (hv : LipschitzWith K (cutoffSIRVel β γ c R))
    {z : EuclideanSpace ℝ (Fin 2)} (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1)
    (hsum : z 0 + z 1 ≤ R + 1) {t : ℝ} (ht : 0 ≤ t) :
    controlledSIRTraj β γ (fun _ ↦ c) (z 0) (z 1) t =
      TauCeti.flowOfLipschitz (cutoffSIRVel β γ c R) hv t z := by
  have hadm := constControl_mem_admissibleControls hc
  let γ_c := controlledSIRTraj β γ (fun _ ↦ c) (z 0) (z 1)
  have hsol := isControlledSIRSol_controlledSIRTraj hβ hγ hadm hz0 hz1
  rw [isControlledSIRSol_def] at hsol
  have hvel_eq : ∀ s ≥ 0, cutoffSIRVel β γ c R (γ_c s) = sirField β γ (fun _ ↦ c) s (γ_c s) := by
    intro s hs
    have hS0 : 0 ≤ γ_c s 0 := by
      dsimp only [γ_c]; rw [← controlledSIRS_def]
      exact controlledSIRS_nonneg (β := β) (γ := γ) hadm hz0 (y := z 1) hs
    have hS_le : γ_c s 0 ≤ R + 1 := by
      dsimp only [γ_c]; rw [← controlledSIRS_def]
      have h1 := controlledSIRS_le_init (γ := γ) hβ hadm (z 0) (z 1) hs
      linarith
    have hI0 : 0 ≤ γ_c s 1 := by
      dsimp only [γ_c]; rw [← controlledSIRI_def]
      exact controlledSIRI_nonneg (β := β) (γ := γ) hadm (x := z 0) hz1 hs
    have hI_le : γ_c s 1 ≤ R + 1 := by
      dsimp only [γ_c]; rw [← controlledSIRI_def]
      exact (controlledSIRI_le_init_sum (β := β) hγ hadm hz0 (y := z 1) hs).trans hsum
    rw [cutoffSIRVel_eq_sirConstVel (abs_le.mpr ⟨by linarith, hS_le⟩)
      (abs_le.mpr ⟨by linarith, hI_le⟩)]
    rw [sirConstVel_def, sirField_def]
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
    stateVec (z 0) (z 1) + ∫ u in (0 : ℝ)..τ, cutoffSIRVel β γ c R (γ_c u)
  have hg_cont : Continuous (fun u ↦ cutoffSIRVel β γ c R (γ_c u)) :=
    hv.continuous.comp (continuous_controlledSIRTraj β γ (fun _ ↦ c) (z 0) (z 1))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g (cutoffSIRVel β γ c R (γ_c τ)) τ := fun τ ↦ by
    simpa [g] using (hg_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_add
      (stateVec (z 0) (z 1))
  have hg_eq : ∀ τ ∈ Ici (0 : ℝ), γ_c τ = g τ := by
    intro τ hτ
    dsimp only [γ_c, g]
    rw [hsol.2 τ hτ]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hτ] at hu
    exact (hvel_eq u hu.1).symm
  have hcurve : IsIntegralCurveOn γ_c (fun _ w ↦ cutoffSIRVel β γ c R w) (Ici 0) :=
    fun τ hτ ↦ (hg_deriv τ).hasDerivWithinAt.congr (fun u hu ↦ hg_eq u hu) (hg_eq τ hτ)
  have hflow := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv hcurve
    (t := t) (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
  have h0 : γ_c 0 = z := by
    dsimp only [γ_c]
    rw [controlledSIRTraj_zero, stateVec_eta]
  rwa [h0] at hflow

/-! ### 3. $C^\infty$ Smoothness and Classical PDE `\eqref{eq:u0}` for $u^{r_0}$ -/

private lemma isInvertible_smul_id_real {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    ?_ ?_
  · ext; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one]; exact mul_inv_cancel₀ hc
  · ext; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one]; exact inv_mul_cancel₀ hc

/-- Pointwise $C^\infty$ regularity of the immediate-vaccination eradication time $u^{r_0}$ at
every interior point $z \in \Omega = (0, \infty) \times (\mu, \infty)$ via the smooth implicit
function theorem (`ContDiffAt.implicitFunction`). -/
theorem contDiffAt_eradicationTimeVec_immediate {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ) :
    ContDiffAt ℝ ∞ (eradicationTimeVec β γ μ immediateControl) z₀ := by
  obtain ⟨hx₀, hy₀⟩ := mem_sirOpenDomain_iff.mp hz₀
  have hr₀ := immediateControl_mem_admissibleControls
  set M : ℝ := z₀ 0 + z₀ 1 + 2
  have hM : 0 ≤ M := by linarith [hμ]
  set R : ℝ := 2 * M
  have hR : 0 ≤ R := by positivity
  obtain ⟨K, hv⟩ := exists_lipschitzWith_cutoffSIRVel β γ 1 hR
  let Φ := TauCeti.flowOfLipschitz (cutoffSIRVel β γ 1 R) hv
  let F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ coordCLM 1 (Φ p.2 p.1) - μ
  set T₀ : ℝ := eradicationTime β γ μ immediateControl (z₀ 0) (z₀ 1)
  have hT₀_pos : 0 < T₀ := eradicationTime_pos_of_gt hβ hγ hμ hr₀ hx₀.le hy₀
  have hF_smooth : ContDiff ℝ ∞ F := by
    have hΦ : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Φ p.2 p.1) :=
      (contDiff_uncurry_cutoffFlow hv).comp (contDiff_snd.prodMk contDiff_fst)
    exact ((coordCLM 1).contDiff.comp hΦ).sub contDiff_const
  have cdf : ContDiffAt ℝ ∞ F (z₀, T₀) := hF_smooth.contDiffAt
  have hz₀_sum : z₀ 0 + z₀ 1 ≤ R + 1 := by dsimp only [R, M]; linarith [hμ]
  have hΦ_T₀ : Φ T₀ z₀ = controlledSIRTraj β γ immediateControl (z₀ 0) (z₀ 1) T₀ := by
    rw [controlledSIRTraj_immediate_eq_const,
      controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨zero_le_one, le_rfl⟩ hR hv
        hx₀.le (hμ.trans hy₀).le hz₀_sum hT₀_pos.le]
  have hFT₀ : F (z₀, T₀) = 0 := by
    dsimp only [F]
    rw [hΦ_T₀, coordCLM_apply, ← controlledSIRI_def,
      (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr₀ hx₀.le hy₀.le hT₀_pos).2.1,
      sub_self]
  -- Nonzero partial derivative `∂_t F (z₀, T₀) = (β S^{r₀}(T₀) - γ) μ < 0`:
  set c₀ : ℝ := (β * controlledSIRS β γ immediateControl (z₀ 0) (z₀ 1) T₀ - γ) * μ
  have hc₀_neg : c₀ < 0 := by
    have hS_lt := (controlledSIRS_lt_and_I_lt_after_eradicationTime hβ hγ hμ hr₀
      hx₀.le hy₀.le hT₀_pos).1
    have hmul : β * controlledSIRS β γ immediateControl (z₀ 0) (z₀ 1) T₀ < γ := by
      have hm := mul_lt_mul_of_pos_left hS_lt hβ
      rwa [mul_div_cancel₀ γ hβ.ne'] at hm
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hmul) hμ
  have hdt_F : HasDerivAt (fun t ↦ F (z₀, t)) c₀ T₀ := by
    have h0_d : HasDerivAt (fun t ↦ Φ t z₀) (cutoffSIRVel β γ 1 R (Φ T₀ z₀)) T₀ :=
      TauCeti.hasDerivAt_flowOfLipschitz hv z₀ T₀
    have h1 : HasDerivAt (fun t ↦ F (z₀, t))
        (coordCLM 1 (cutoffSIRVel β γ 1 R (Φ T₀ z₀))) T₀ :=
      ((coordCLM 1).hasFDerivAt.comp_hasDerivAt T₀ h0_d).sub_const μ
    refine h1.congr_deriv ?_
    rw [hΦ_T₀]
    set q₀ := controlledSIRTraj β γ immediateControl (z₀ 0) (z₀ 1) T₀
    have hS0 : 0 ≤ q₀ 0 := by
      dsimp only [q₀]; rw [← controlledSIRS_def]
      exact controlledSIRS_nonneg (β := β) (γ := γ) hr₀ hx₀.le (y := z₀ 1) hT₀_pos.le
    have hS_le : q₀ 0 ≤ R + 1 := by
      dsimp only [q₀]; rw [← controlledSIRS_def]
      have hle0 := controlledSIRS_le_init (γ := γ) hβ hr₀ (z₀ 0) (z₀ 1) hT₀_pos.le
      linarith [hy₀, hμ]
    have hI_eq : q₀ 1 = μ := by
      dsimp only [q₀]; rw [← controlledSIRI_def]
      exact (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr₀ hx₀.le hy₀.le hT₀_pos).2.1
    have hI_le : q₀ 1 ≤ R + 1 := by
      rw [hI_eq]; dsimp only [R, M]; linarith [hx₀, hy₀]
    rw [cutoffSIRVel_eq_sirConstVel
      (abs_le.mpr ⟨by linarith [hS0], hS_le⟩)
      (abs_le.mpr ⟨by rw [hI_eq]; linarith [hμ], hI_le⟩)]
    rw [coordCLM_apply, sirConstVel_one_coord, hI_eq]
    dsimp only [q₀, c₀]
    rw [← controlledSIRS_def]
    ring
  have hL_eq : fderiv ℝ F (z₀, T₀) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ =
      c₀ • ContinuousLinearMap.id ℝ ℝ := by
    have hinr : HasFDerivAt (fun t : ℝ ↦ (z₀, t))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) T₀ :=
      (hasFDerivAt_const z₀ T₀).prodMk (hasFDerivAt_id T₀)
    have hcomp : HasFDerivAt (fun t : ℝ ↦ F (z₀, t))
        (fderiv ℝ F (z₀, T₀) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) T₀ :=
      (cdf.differentiableAt (by simp)).hasFDerivAt.comp T₀ hinr
    have h1_eq : (fderiv ℝ F (z₀, T₀) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) 1 = c₀ :=
      hcomp.hasDerivAt.unique hdt_F
    ext
    simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using h1_eq
  have hinv : (fderiv ℝ F (z₀, T₀) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).IsInvertible := by
    rw [hL_eq]
    exact isInvertible_smul_id_real hc₀_neg.ne
  have hpn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have himp_smooth : ContDiffAt ℝ ∞ (cdf.implicitFunction hpn hinv) z₀ :=
    cdf.contDiffAt_implicitFunction hpn hinv
  have hev_iff := cdf.eventually_apply_eq_iff_implicitFunction hpn hinv
  have hu_cont : ContinuousAt (eradicationTimeVec β γ μ immediateControl) z₀ :=
    (continuousOn_eradicationTimeVec_immediate hβ hγ hμ).continuousAt
      (mem_of_superset ((isOpen_sirOpenDomain μ).mem_nhds hz₀)
        (sirOpenDomain_subset_sirClosedDomain μ))
  have hev_pair : ∀ᶠ z in 𝓝 z₀,
      F (z, eradicationTimeVec β γ μ immediateControl z) = F (z₀, T₀) ↔
        cdf.implicitFunction hpn hinv z = eradicationTimeVec β γ μ immediateControl z := by
    have hT₀_eq : eradicationTimeVec β γ μ immediateControl z₀ = T₀ :=
      eradicationTimeVec_def β γ μ immediateControl z₀
    have htend : Tendsto (fun z ↦ (z, eradicationTimeVec β γ μ immediateControl z))
        (𝓝 z₀) (𝓝 (z₀, T₀)) := by
      have ht0 := (continuousAt_id.prodMk hu_cont).tendsto
      simp only [id_eq] at ht0
      rwa [show (z₀, eradicationTimeVec β γ μ immediateControl z₀) = (z₀, T₀) from
        Prod.ext rfl hT₀_eq] at ht0
    exact htend.eventually hev_iff
  have hev_dom : ∀ᶠ z in 𝓝 z₀, z ∈ sirOpenDomain μ ∧ z 0 + z 1 < R + 1 := by
    have hsum_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 1) :=
      (continuous_coord 0).add (continuous_coord 1)
    have hlt_R : z₀ 0 + z₀ 1 < R + 1 := by dsimp only [R, M]; linarith [hμ]
    exact Filter.inter_mem ((isOpen_sirOpenDomain μ).mem_nhds hz₀)
      (hsum_cont.continuousAt.eventually (Iio_mem_nhds hlt_R))
  refine himp_smooth.congr_of_eventuallyEq ?_
  filter_upwards [hev_pair, hev_dom] with z hz_iff ⟨hz_open, hz_sum⟩
  obtain ⟨hz0, hz1⟩ := mem_sirOpenDomain_iff.mp hz_open
  set Tz := eradicationTime β γ μ immediateControl (z 0) (z 1)
  have hTz_pos : 0 < Tz := eradicationTime_pos_of_gt hβ hγ hμ hr₀ hz0.le hz1
  have hFz : F (z, eradicationTimeVec β γ μ immediateControl z) = 0 := by
    rw [eradicationTimeVec_def]
    dsimp only [F]
    rw [← controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨zero_le_one, le_rfl⟩ hR hv
      hz0.le (hμ.trans hz1).le hz_sum.le hTz_pos.le,
      ← controlledSIRTraj_immediate_eq_const, coordCLM_apply, ← controlledSIRI_def,
      (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr₀ hz0.le hz1.le hTz_pos).2.1,
      sub_self]
  exact (hz_iff.mp (hFz.trans hFT₀.symm)).symm

/-- $C^\infty$ regularity of $u^{r_0}$ on the entire open state domain
$\Omega = (0, \infty) \times (\mu, \infty)$. -/
theorem contDiffOn_eradicationTimeVec_immediate {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    ContDiffOn ℝ ∞ (eradicationTimeVec β γ μ immediateControl) (sirOpenDomain μ) :=
  fun _ hz ↦ (contDiffAt_eradicationTimeVec_immediate hβ hγ hμ hz).contDiffWithinAt

/-- Differentiability of $u^{r_0}$ at every interior point $z \in \Omega$. -/
theorem differentiableAt_eradicationTimeVec_immediate {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sirOpenDomain μ) :
    DifferentiableAt ℝ (eradicationTimeVec β γ μ immediateControl) z :=
  (contDiffAt_eradicationTimeVec_immediate hβ hγ hμ hz).differentiableAt (by simp)

/-- **Classical Linear Transport PDE for Immediate Vaccination** (`\eqref{eq:u0}`,
`main.tex:207, 250`): at every interior point $z = (x, y) \in (0, \infty) \times (\mu, \infty)$,
$$\mathcal{D}^0[u^{r_0}](z)
  = (\beta y + 1) x \partial_x u^{r_0}(x, y) + (\gamma - \beta x) y \partial_y u^{r_0}(x, y)
  = 1.$$ -/
theorem linearTransportOperator_eradicationTimeVec_immediate {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ) :
    linearTransportOperator β γ (eradicationTimeVec β γ μ immediateControl) z₀ = 1 := by
  obtain ⟨hx₀, hy₀⟩ := mem_sirOpenDomain_iff.mp hz₀
  have hr₀ := immediateControl_mem_admissibleControls
  set u₀ := eradicationTimeVec β γ μ immediateControl
  set T₀ : ℝ := eradicationTime β γ μ immediateControl (z₀ 0) (z₀ 1)
  have hT₀_pos : 0 < T₀ := eradicationTime_pos_of_gt hβ hγ hμ hr₀ hx₀.le hy₀
  set R : ℝ := 2 * (z₀ 0 + z₀ 1 + 2)
  have hR : 0 ≤ R := by linarith [hμ]
  obtain ⟨K, hv⟩ := exists_lipschitzWith_cutoffSIRVel β γ 1 hR
  let Φ := TauCeti.flowOfLipschitz (cutoffSIRVel β γ 1 R) hv
  have hΦ0 : Φ 0 z₀ = z₀ := Flow.map_zero_apply Φ z₀
  have hu_diff : DifferentiableAt ℝ u₀ z₀ :=
    differentiableAt_eradicationTimeVec_immediate hβ hγ hμ hz₀
  have hvel0 : cutoffSIRVel β γ 1 R z₀ = sirConstVel β γ 1 z₀ :=
    cutoffSIRVel_eq_sirConstVel
      (abs_le.mpr ⟨by dsimp only [R]; linarith [hμ], by dsimp only [R]; linarith [hμ]⟩)
      (abs_le.mpr ⟨by dsimp only [R]; linarith [hμ], by dsimp only [R]; linarith [hμ]⟩)
  have hchain : HasDerivAt (fun t ↦ u₀ (Φ t z₀)) ⟪∇ u₀ z₀, sirConstVel β γ 1 z₀⟫_ℝ 0 := by
    have hΦ_d : HasDerivAt (fun t ↦ Φ t z₀) (sirConstVel β γ 1 z₀) 0 :=
      (TauCeti.hasDerivAt_flowOfLipschitz hv z₀ 0).congr_deriv
        (by rw [hΦ0, hvel0])
    exact (HasFDerivAt.comp_hasDerivAt_of_eq 0 hu_diff.hasFDerivAt hΦ_d hΦ0.symm).congr_deriv
      (by rw [gradient, InnerProductSpace.toDual_symm_apply])
  have hw1 : HasDerivWithinAt (fun t ↦ u₀ (Φ t z₀))
      ⟪∇ u₀ z₀, sirConstVel β γ 1 z₀⟫_ℝ (Ici 0) 0 := hchain.hasDerivWithinAt
  have hw2 : HasDerivWithinAt (fun t ↦ u₀ (Φ t z₀)) (-1) (Ici 0) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ T₀ - t) (-1) (Ici 0) 0 := by
      have hd := (hasDerivAt_const (0 : ℝ) T₀).sub (hasDerivAt_id 0)
      exact (hd.congr_deriv (by ring)).hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_
      (by rw [hΦ0, sub_zero]; exact eradicationTimeVec_def β γ μ immediateControl z₀)
    filter_upwards [Icc_mem_nhdsGE hT₀_pos] with t ht
    have hsum : z₀ 0 + z₀ 1 ≤ R + 1 := by dsimp only [R]; linarith [hμ]
    have hΦt : Φ t z₀ = controlledSIRTraj β γ immediateControl (z₀ 0) (z₀ 1) t := by
      rw [controlledSIRTraj_immediate_eq_const,
        controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨zero_le_one, le_rfl⟩ hR hv
          hx₀.le (hμ.trans hy₀).le hsum ht.1]
    have hdpp := eradicationTime_immediateControl_dpp hβ hγ hμ hx₀.le (hμ.trans hy₀).le ht.1 ht.2
    dsimp only [u₀, T₀]
    rw [hΦt, eradicationTimeVec_def, ← controlledSIRS_def, ← controlledSIRI_def]
    linarith
  have hinner : ⟪∇ u₀ z₀, sirConstVel β γ 1 z₀⟫_ℝ = -1 :=
    (hw1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hw2.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [linearTransportOperator_def, linearHamiltonian_def]
  rw [euclid2_eta (∇ u₀ z₀), sirConstVel_def, inner_stateVec] at hinner
  linarith

/-- Closed-form boundary behavior of $u^{r_0}$ matching `\eqref{eq:u0}` (`main.tex:207`):
$u^{r_0}(0, y) = \frac{1}{\gamma} \ln(y / \mu)$ for $y \ge \mu$ and $u^{r_0}(x, \mu) = 0$ for
$0 \le x \le \gamma / \beta$. -/
theorem eradicationTimeVec_immediate_boundary {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    (∀ y ≥ μ, eradicationTimeVec β γ μ immediateControl (stateVec 0 y) =
      Real.log (y / μ) / γ) ∧
    (∀ x ∈ Icc 0 (γ / β), eradicationTimeVec β γ μ immediateControl (stateVec x μ) = 0) :=
  ⟨fun _ hy ↦ by
      simpa using eradicationTime_zero_left hβ hγ hμ immediateControl_mem_admissibleControls hy,
    fun _ hx ↦ by
      simpa using eradicationTime_eq_zero_of_le hβ hγ hμ immediateControl_mem_admissibleControls
        hx.1 hx.2 hμ.le le_rfl⟩

/-! ### 4. Variational Sensitivity and First-Integral Sign Analysis -/

private lemma hasFDerivAt_sirConstVel (β γ c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sirConstVel β γ c)
      (stateVecCLM.comp
        (((((-β * w 1 - c) • coordCLM 0) + ((-β * w 0) • coordCLM 1)).prod
          (((β * w 1) • coordCLM 0) + ((β * w 0 - γ) • coordCLM 1))))) w := by
  have h0 : HasFDerivAt (coordCLM 0) (coordCLM 0) w := (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (coordCLM 1) (coordCLM 1) w := (coordCLM 1).hasFDerivAt
  have hprod := h0.mul h1
  have hf1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      -β * coordCLM 0 z * coordCLM 1 z - c * coordCLM 0 z)
      (((-β * w 1 - c) • coordCLM 0) + ((-β * w 0) • coordCLM 1)) w := by
    have ha := (hprod.const_mul (-β)).sub (h0.const_mul c)
    refine (ha.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [coordCLM_apply]; ring)).congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, add_apply, coordCLM_apply]
    ring
  have hf2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      β * coordCLM 0 z * coordCLM 1 z - γ * coordCLM 1 z)
      (((β * w 1) • coordCLM 0) + ((β * w 0 - γ) • coordCLM 1)) w := by
    have hb := (hprod.const_mul β).sub (h1.const_mul γ)
    refine (hb.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [coordCLM_apply]; ring)).congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, add_apply, coordCLM_apply]
    ring
  exact (stateVecCLM.hasFDerivAt.comp w (hf1.prodMk hf2)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp [sirConstVel_def, stateVecCLM_apply, coordCLM_apply])

private lemma first_zero_crossing_deriv_nonpos {ζ ζ' : ℝ → ℝ} {t₁ d₀ : ℝ}
    (ht₁ : 0 < t₁) (h0 : ζ 0 = 0) (hd₀_deriv : HasDerivAt ζ d₀ 0) (hd₀ : 0 < d₀)
    (hderiv : ∀ s ∈ Icc 0 t₁, HasDerivAt ζ (ζ' s) s) (hle : ζ t₁ ≤ 0) :
    ∃ t_star ∈ Ioc 0 t₁, ζ t_star = 0 ∧ ζ' t_star ≤ 0 := by
  have hslope_tend : Tendsto (slope ζ 0) (𝓝[>] (0 : ℝ)) (𝓝 d₀) := by
    have h1 := hd₀_deriv.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hs ↦ ne_of_gt hs)
    refine h1.congr fun s ↦ ?_
    rw [slope_def_field, smul_eq_mul, zero_add, sub_zero, div_eq_inv_mul]
  have hslope_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < slope ζ 0 s :=
    hslope_tend.eventually (Ioi_mem_nhds hd₀)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope_pos
  obtain ⟨δ₀, hδ₀, hball⟩ := hslope_pos
  set δ₁ : ℝ := min (δ₀ / 2) (t₁ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos ht₁)
  have hδ₁_lt_t₁ : δ₁ < t₁ := (min_le_right _ _).trans_lt (half_lt_self ht₁)
  have hζ_δ₁ : 0 < ζ δ₁ := by
    have hdist : dist δ₁ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₁_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₀)
    have hsl := hball hdist hδ₁_pos
    rw [slope_def_field, h0, sub_zero, sub_zero, div_pos_iff_of_pos_right hδ₁_pos] at hsl
    exact hsl
  have hcont : ContinuousOn ζ (Icc δ₁ t₁) :=
    fun s hs ↦ (hderiv s ⟨hδ₁_pos.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt
  set A : Set ℝ := Icc δ₁ t₁ ∩ ζ ⁻¹' Iic 0
  have hA_closed : IsClosed A := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_ne : A.Nonempty := ⟨t₁, ⟨hδ₁_lt_t₁.le, le_rfl⟩, hle⟩
  have hA_bdd : BddBelow A := ⟨δ₁, fun _ hs ↦ hs.1.1⟩
  set t_star : ℝ := sInf A
  have ht_mem : t_star ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have ht_gt_δ₁ : δ₁ < t_star := by
    rcases eq_or_lt_of_le ht_mem.1.1 with heq | hlt
    · exfalso
      have ht_le0 : ζ t_star ≤ 0 := ht_mem.2
      rw [← heq] at ht_le0
      linarith
    · exact hlt
  have hpos_before : ∀ s ∈ Ico δ₁ t_star, 0 < ζ s := by
    intro s hs
    by_contra hnp
    push Not at hnp
    have hsA : s ∈ A := ⟨⟨hs.1, hs.2.le.trans ht_mem.1.2⟩, hnp⟩
    exact absurd (csInf_le hA_bdd hsA) (not_le.mpr hs.2)
  -- Sequence `s_n = t_star - (t_star - δ₁) / (n + 2)` approaches `t_star` from `Ico δ₁ t_star`:
  let sseq : ℕ → ℝ := fun n ↦ t_star - (t_star - δ₁) / ((n : ℝ) + 2)
  have hsseq_mem : ∀ n, sseq n ∈ Ico δ₁ t_star := by
    intro n
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hdiv_pos : 0 < (t_star - δ₁) / ((n : ℝ) + 2) :=
      div_pos (sub_pos.mpr ht_gt_δ₁) (by linarith)
    have hdiv_lt : (t_star - δ₁) / ((n : ℝ) + 2) < t_star - δ₁ :=
      div_lt_self (sub_pos.mpr ht_gt_δ₁) hden
    exact ⟨by dsimp only [sseq]; linarith, by dsimp only [sseq]; linarith⟩
  have hsseq_lim : Tendsto sseq atTop (𝓝 t_star) := by
    have h0_lim : Tendsto (fun n : ℕ ↦ (t_star - δ₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [sseq] using tendsto_const_nhds.sub h0_lim
  have hζ_ge : 0 ≤ ζ t_star := by
    have hlim_val : Tendsto (fun n ↦ ζ (sseq n)) atTop (𝓝 (ζ t_star)) :=
      (hderiv t_star ⟨hδ₁_pos.le.trans ht_gt_δ₁.le, ht_mem.1.2⟩).continuousAt.tendsto.comp hsseq_lim
    exact ge_of_tendsto' hlim_val fun n ↦ (hpos_before (sseq n) (hsseq_mem n)).le
  have hζ_zero : ζ t_star = 0 := le_antisymm ht_mem.2 hζ_ge
  have hsseq_nhds : Tendsto (fun n ↦ sseq n - t_star) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hsseq_lim.sub_const t_star,
      Eventually.of_forall fun n ↦ sub_ne_zero.mpr (hsseq_mem n).2.ne⟩
  have hslope_lim : Tendsto (fun n ↦ slope ζ t_star (sseq n)) atTop (𝓝 (ζ' t_star)) := by
    have h1 := (hderiv t_star ⟨hδ₁_pos.le.trans ht_gt_δ₁.le, ht_mem.1.2⟩).tendsto_slope_zero.comp
      hsseq_nhds
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [slope_def_field, smul_eq_mul, add_sub_cancel, div_eq_inv_mul]
  have hslope_np : ∀ n, slope ζ t_star (sseq n) ≤ 0 := by
    intro n
    rw [slope_def_field, hζ_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos_before (sseq n) (hsseq_mem n)).le
      (sub_nonpos.mpr (hsseq_mem n).2.le)
  exact ⟨t_star, ⟨hδ₁_pos.trans ht_gt_δ₁, ht_mem.1.2⟩, hζ_zero, le_of_tendsto' hslope_lim hslope_np⟩

private lemma fderiv_cutoffFlow_coord_one_pos {β γ c R : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hc : c ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R)
    {K : ℝ≥0} (hv : LipschitzWith K (cutoffSIRVel β γ c R))
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < z₀ 0) (hy₀ : 0 < z₀ 1)
    (hsum : z₀ 0 + z₀ 1 < R + 1) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hregime : (c = 1 ∧ z₀ 0 ≤ γ / β) ∨
      (c = 0 ∧ γ / β < controlledSIRS β γ (fun _ ↦ c) (z₀ 0) (z₀ 1) t₁)) :
    0 < (fderiv ℝ (TauCeti.flowOfLipschitz (cutoffSIRVel β γ c R) hv t₁) z₀ (stateVec 1 0)) 1 := by
  have hadm := constControl_mem_admissibleControls hc
  let Φ := TauCeti.flowOfLipschitz (cutoffSIRVel β γ c R) hv
  have hvs1 : ContDiff ℝ 1 (cutoffSIRVel β γ c R) :=
    contDiff_infty.mp (contDiff_cutoffSIRVel β γ c R) 1
  let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ fderiv ℝ (Φ t) z₀ (stateVec 1 0)
  let ξ : ℝ → ℝ := fun t ↦ V t 0
  let ζ : ℝ → ℝ := fun t ↦ V t 1
  let S : ℝ → ℝ := fun t ↦ (Φ t z₀) 0
  let I : ℝ → ℝ := fun t ↦ (Φ t z₀) 1
  have hΦ_eq : ∀ t ≥ 0, Φ t z₀ = controlledSIRTraj β γ (fun _ ↦ c) (z₀ 0) (z₀ 1) t :=
    fun t ht ↦ (controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ hc hR hv
      hx₀.le hy₀.le hsum.le ht).symm
  have hS_pos : ∀ t ≥ 0, 0 < S t := fun t ht ↦ by
    dsimp only [S]; rw [hΦ_eq t ht, ← controlledSIRS_def]
    exact controlledSIRS_pos hβ hγ hadm hx₀ hy₀.le ht
  have hI_pos : ∀ t ≥ 0, 0 < I t := fun t ht ↦ by
    dsimp only [I]; rw [hΦ_eq t ht, ← controlledSIRI_def]
    exact controlledSIRI_pos hβ hγ hadm hx₀.le hy₀ ht
  have hbox : ∀ t ≥ 0, |S t| < R + 1 ∧ |I t| < R + 1 := by
    intro t ht
    have hS0 : 0 < S t := hS_pos t ht
    have hI0 : 0 < I t := hI_pos t ht
    have hSle : S t < R + 1 := by
      dsimp only [S]; rw [hΦ_eq t ht, ← controlledSIRS_def]
      exact (controlledSIRS_le_init (γ := γ) hβ hadm (z₀ 0) (z₀ 1) ht).trans_lt (by linarith)
    have hIle : I t < R + 1 := by
      dsimp only [I]; rw [hΦ_eq t ht, ← controlledSIRI_def]
      exact (controlledSIRI_le_init_sum (β := β) hγ hadm hx₀.le (y := z₀ 1) ht).trans_lt hsum
    exact ⟨abs_lt.mpr ⟨by linarith, hSle⟩, abs_lt.mpr ⟨by linarith, hIle⟩⟩
  have hS_deriv : ∀ t ≥ 0, HasDerivAt S (-β * S t * I t - c * S t) t := by
    intro t ht
    obtain ⟨hb0, hb1⟩ := hbox t ht
    have hd := (hasFDerivAt_coord 0 (Φ t z₀)).comp_hasDerivAt t
      (TauCeti.hasDerivAt_flowOfLipschitz hv z₀ t)
    exact hd.congr_deriv (by
      rw [coordCLM_apply, cutoffSIRVel_eq_sirConstVel hb0.le hb1.le, sirConstVel_zero_coord])
  have hI_deriv : ∀ t ≥ 0, HasDerivAt I (β * S t * I t - γ * I t) t := by
    intro t ht
    obtain ⟨hb0, hb1⟩ := hbox t ht
    have hd := (hasFDerivAt_coord 1 (Φ t z₀)).comp_hasDerivAt t
      (TauCeti.hasDerivAt_flowOfLipschitz hv z₀ t)
    exact hd.congr_deriv (by
      rw [coordCLM_apply, cutoffSIRVel_eq_sirConstVel hb0.le hb1.le, sirConstVel_one_coord])
  have hV_deriv : ∀ t ≥ 0,
      HasDerivAt ξ ((-β * I t - c) * ξ t - β * S t * ζ t) t ∧
      HasDerivAt ζ (β * I t * ξ t + (β * S t - γ) * ζ t) t := by
    intro t ht
    obtain ⟨hb0, hb1⟩ := hbox t ht
    have hdV := TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hv hvs1 z₀ (stateVec 1 0) t
    have hfeq : fderiv ℝ (cutoffSIRVel β γ c R) (Φ t z₀) =
        fderiv ℝ (sirConstVel β γ c) (Φ t z₀) :=
      (cutoffSIRVel_eq_on_openBox hb0 hb1).fderiv_eq
    have hvel_f := (hasFDerivAt_sirConstVel β γ c (Φ t z₀)).fderiv
    have hdV' : HasDerivAt V
        (stateVec ((-β * I t - c) * ξ t - β * S t * ζ t)
          (β * I t * ξ t + (β * S t - γ) * ζ t)) t := by
      refine hdV.congr_deriv ?_
      rw [hfeq, hvel_f]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
        smul_apply, coordCLM_apply, stateVecCLM_apply, smul_eq_mul]
      dsimp only [S, I, ξ, ζ, V]
      congr 1; ring
    exact ⟨((hasFDerivAt_coord 0 (V t)).comp_hasDerivAt t hdV').congr_deriv
        (by rw [coordCLM_apply, stateVec_zero]),
      ((hasFDerivAt_coord 1 (V t)).comp_hasDerivAt t hdV').congr_deriv
        (by rw [coordCLM_apply, stateVec_one])⟩
  have hV0 : V 0 = stateVec 1 0 := by
    dsimp only [V]
    rw [Flow.map_zero, fderiv_id, ContinuousLinearMap.id_apply]
  have hξ0 : ξ 0 = 1 := by dsimp only [ξ]; rw [hV0, stateVec_zero]
  have hζ0 : ζ 0 = 0 := by dsimp only [ζ]; rw [hV0, stateVec_one]
  have hV_ne_zero : ∀ t : ℝ, V t ≠ 0 := by
    intro t hzero
    have hcomp := Flow.fderiv_neg_comp (ϕ := Φ) (t := t) (x := z₀)
      (TauCeti.differentiable_flowOfLipschitz_apply hv hvs1 (-t) (Φ t z₀))
      (TauCeti.differentiable_flowOfLipschitz_apply hv hvs1 t z₀)
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      L (stateVec 1 0)) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
    dsimp only [V] at hzero
    rw [hzero, map_zero] at happ
    have h10 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) happ
    simp at h10
  -- Differential invariant `Q(t) = (β - γ / S(t)) ξ(t) + (β + c / I(t)) ζ(t)`:
  let Q : ℝ → ℝ := fun t ↦ (β - γ / S t) * ξ t + (β + c / I t) * ζ t
  have hQ_deriv : ∀ t ≥ 0, HasDerivAt Q 0 t := by
    intro t ht
    have hSt_ne : S t ≠ 0 := (hS_pos t ht).ne'
    have hIt_ne : I t ≠ 0 := (hI_pos t ht).ne'
    obtain ⟨hdξ, hdζ⟩ := hV_deriv t ht
    have hS_div := (hasDerivAt_const t γ).div (hS_deriv t ht) hSt_ne
    have hI_div := (hasDerivAt_const t c).div (hI_deriv t ht) hIt_ne
    have hdQ := (((hasDerivAt_const t β).sub hS_div).mul hdξ).add
      (((hasDerivAt_const t β).add hI_div).mul hdζ)
    refine hdQ.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.div_apply]
    field_simp [hSt_ne, hIt_ne]
    ring
  have hQ_const : ∀ t > 0, Q t = β - γ / z₀ 0 := by
    intro t ht
    have hcontQ : ContinuousOn Q (Icc 0 t) :=
      fun s hs ↦ (hQ_deriv s hs.1).continuousAt.continuousWithinAt
    obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope Q (fun _ ↦ 0) ht hcontQ
      fun s hs ↦ hQ_deriv s hs.1.le
    have hdiff : Q t - Q 0 = 0 :=
      (div_eq_zero_iff.mp hu.symm).resolve_right (sub_ne_zero.mpr ht.ne')
    have hQ0 : Q 0 = β - γ / z₀ 0 := by
      dsimp only [Q, S]
      rw [Flow.map_zero_apply, hξ0, hζ0]
      ring
    linarith
  -- Suppose `ζ t₁ ≤ 0` and extract first zero crossing `t_star ∈ (0, t₁]`:
  by_contra hnp
  push Not at hnp
  have hdζ0 : HasDerivAt ζ (β * z₀ 1) 0 := by
    refine (hV_deriv 0 le_rfl).2.congr_deriv ?_
    dsimp only [I]; rw [Flow.map_zero_apply, hξ0, hζ0]; ring
  obtain ⟨t_star, ht_mem, hζ_star, hζ'_star⟩ := first_zero_crossing_deriv_nonpos ht₁ hζ0 hdζ0
    (mul_pos hβ hy₀) (fun s hs ↦ (hV_deriv s hs.1).2) hnp
  rw [hζ_star] at hζ'_star
  have hξ_np : ξ t_star ≤ 0 := by
    have hBI_pos : 0 < β * I t_star := mul_pos hβ (hI_pos t_star ht_mem.1.le)
    nlinarith [hζ'_star]
  have hξ_neg : ξ t_star < 0 := by
    rcases eq_or_lt_of_le hξ_np with hξ_z | hlt
    · exfalso
      refine hV_ne_zero t_star (stateVec_ext ?_ ?_)
      · simpa [ξ] using hξ_z
      · simpa [ζ] using hζ_star
    · exact hlt
  have hQ_eq := hQ_const t_star ht_mem.1
  dsimp only [Q] at hQ_eq
  rw [hζ_star, mul_zero, add_zero] at hQ_eq
  rcases hregime with ⟨hc1, hx₀_le⟩ | ⟨hc0, hSt₁_gt⟩
  · -- Case A: `c = 1` and `z₀ 0 ≤ γ / β`: `S(t_star) < z₀ 0 ≤ γ / β`!
    have hS_lt_init : S t_star < z₀ 0 := by
      have hcontS : ContinuousOn S (Icc 0 t_star) :=
        fun s hs ↦ (hS_deriv s hs.1).continuousAt.continuousWithinAt
      obtain ⟨u, hu_mem, hu_eq⟩ := exists_hasDerivAt_eq_slope S
        (fun s ↦ -β * S s * I s - c * S s) ht_mem.1 hcontS
        fun s hs ↦ hS_deriv s hs.1.le
      have hSu_neg : -β * S u * I u - c * S u < 0 := by
        rw [hc1]
        have hBSI : 0 < β * S u * I u :=
          mul_pos (mul_pos hβ (hS_pos u hu_mem.1.le)) (hI_pos u hu_mem.1.le)
        linarith [hS_pos u hu_mem.1.le]
      have hS0_eq : S 0 = z₀ 0 := by dsimp only [S]; rw [Flow.map_zero_apply]
      rw [hS0_eq, eq_div_iff (sub_pos.mpr ht_mem.1).ne'] at hu_eq
      nlinarith [ht_mem.1, hSu_neg]
    have hS_lt_thr : S t_star < γ / β := hS_lt_init.trans_le hx₀_le
    have hfac_neg : β - γ / S t_star < 0 := by
      have hSt_pos := hS_pos t_star ht_mem.1.le
      have hm := mul_lt_mul_of_pos_left hS_lt_thr hβ
      rw [mul_div_cancel₀ γ hβ.ne'] at hm
      have hd : β < γ / S t_star := (lt_div_iff₀ hSt_pos).mpr (by linarith)
      linarith
    have hrhs_np : β - γ / z₀ 0 ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_left hx₀_le hβ.le
      rw [mul_div_cancel₀ γ hβ.ne'] at hm
      have hd : β ≤ γ / z₀ 0 := (le_div_iff₀ hx₀).mpr (by linarith)
      linarith
    linarith [mul_pos_of_neg_of_neg hfac_neg hξ_neg]
  · -- Case B: `c = 0` and `S(t₁) > γ / β`: `z₀ 0 ≥ S(t_star) ≥ S(t₁) > γ / β`!
    have hSt_gt : γ / β < S t_star := by
      dsimp only [S]
      rw [hΦ_eq t_star ht_mem.1.le, ← controlledSIRS_def]
      exact hSt₁_gt.trans_le (antitoneOn_controlledSIRS hβ hadm (z₀ 0) (z₀ 1)
        ht_mem.1.le ht₁.le ht_mem.2)
    have hx₀_gt : γ / β < z₀ 0 := by
      have hle0 : S t_star ≤ z₀ 0 := by
        dsimp only [S]; rw [hΦ_eq t_star ht_mem.1.le, ← controlledSIRS_def]
        exact controlledSIRS_le_init hβ hadm (z₀ 0) (z₀ 1) ht_mem.1.le
      exact hSt_gt.trans_le hle0
    have hfac_pos : 0 < β - γ / S t_star := by
      have hSt_pos := hS_pos t_star ht_mem.1.le
      have hm := mul_lt_mul_of_pos_left hSt_gt hβ
      rw [mul_div_cancel₀ γ hβ.ne'] at hm
      have hd : γ / S t_star < β := (div_lt_iff₀ hSt_pos).mpr (by linarith)
      linarith
    have hrhs_pos : 0 < β - γ / z₀ 0 := by
      have hm := mul_lt_mul_of_pos_left hx₀_gt hβ
      rw [mul_div_cancel₀ γ hβ.ne'] at hm
      have hd : γ / z₀ 0 < β := (div_lt_iff₀ hx₀).mpr (by linarith)
      linarith
    linarith [mul_neg_of_pos_of_neg hfac_pos hξ_neg]

/-- **Strict Positivity of $\partial_x u^{r_0}$ Below the Epidemic Threshold** (`main.tex:253`):
for every $(x, y) \in (0, \gamma / \beta] \times (\mu, \infty)$,
$$\partial_x u^{r_0}(x, y) > 0.$$ -/
theorem grad_zero_eradicationTimeVec_immediate_pos_of_le {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ) (hx₀_le : z₀ 0 ≤ γ / β) :
    0 < (∇ (eradicationTimeVec β γ μ immediateControl) z₀) 0 := by
  obtain ⟨hx₀, hy₀⟩ := mem_sirOpenDomain_iff.mp hz₀
  have hr₀ := immediateControl_mem_admissibleControls
  set u₀ := eradicationTimeVec β γ μ immediateControl
  set T₀ : ℝ := eradicationTime β γ μ immediateControl (z₀ 0) (z₀ 1)
  have hT₀_pos : 0 < T₀ := eradicationTime_pos_of_gt hβ hγ hμ hr₀ hx₀.le hy₀
  have hT₀_eq : u₀ z₀ = T₀ := eradicationTimeVec_def β γ μ immediateControl z₀
  set R : ℝ := 2 * (z₀ 0 + z₀ 1 + 2)
  have hR : 0 ≤ R := by linarith [hμ]
  have hsum : z₀ 0 + z₀ 1 < R + 1 := by dsimp only [R]; linarith [hμ]
  obtain ⟨K, hv⟩ := exists_lipschitzWith_cutoffSIRVel β γ 1 hR
  let Φ := TauCeti.flowOfLipschitz (cutoffSIRVel β γ 1 R) hv
  have hΦ_smooth : ContDiff ℝ ∞ (Function.uncurry Φ) := contDiff_uncurry_cutoffFlow hv
  have hu_diff : DifferentiableAt ℝ u₀ z₀ :=
    differentiableAt_eradicationTimeVec_immediate hβ hγ hμ hz₀
  -- Differentiate `z ↦ coordCLM 1 (Φ (u₀ z) z)` at `z₀` in direction `stateVec 1 0`:
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ coordCLM 1 (Φ (u₀ z) z)
  have hH_eq_μ : H =ᶠ[𝓝 z₀] fun _ ↦ μ := by
    have hsum_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 1) :=
      (continuous_coord 0).add (continuous_coord 1)
    filter_upwards [(isOpen_sirOpenDomain μ).mem_nhds hz₀,
      hsum_cont.continuousAt.eventually (Iio_mem_nhds hsum)] with z hz_open hz_s
    obtain ⟨hz0, hz1⟩ := mem_sirOpenDomain_iff.mp hz_open
    set Tz := eradicationTime β γ μ immediateControl (z 0) (z 1)
    have hTz_pos : 0 < Tz := eradicationTime_pos_of_gt hβ hγ hμ hr₀ hz0.le hz1
    dsimp only [H, u₀]
    rw [eradicationTimeVec_def,
      ← controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨zero_le_one, le_rfl⟩ hR hv
        hz0.le (hμ.trans hz1).le hz_s.le hTz_pos.le,
      ← controlledSIRTraj_immediate_eq_const, coordCLM_apply, ← controlledSIRI_def,
      (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr₀ hz0.le hz1.le hTz_pos).2.1]
  have hΦ_T₀ : Φ T₀ z₀ = controlledSIRTraj β γ immediateControl (z₀ 0) (z₀ 1) T₀ := by
    rw [controlledSIRTraj_immediate_eq_const,
      controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨zero_le_one, le_rfl⟩ hR hv
        hx₀.le (hμ.trans hy₀).le hsum.le hT₀_pos.le]
  -- Evaluate directional derivative along `s ↦ z₀ + s • stateVec 1 0` at `s = 0`:
  let γ_x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ z₀ + s • stateVec 1 0
  have hγ_x_deriv : HasDerivAt γ_x (stateVec 1 0) 0 := by
    simpa [γ_x] using ((hasDerivAt_id (0 : ℝ)).smul_const (stateVec 1 0)).const_add z₀
  have hγ_x_0 : γ_x 0 = z₀ := by simp [γ_x]
  have hu_γ : HasDerivAt (fun s ↦ u₀ (γ_x s)) ((∇ u₀ z₀) 0) 0 := by
    have hd := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu_diff.hasFDerivAt hγ_x_deriv hγ_x_0.symm
    refine hd.congr_deriv ?_
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient]
    have hi := inner_stateVec ((∇ u₀ z₀) 0) ((∇ u₀ z₀) 1) 1 0
    rw [← euclid2_eta (∇ u₀ z₀)] at hi
    linarith
  -- Decompose `s ↦ coordCLM 1 (Φ (u₀ (γ_x s)) (γ_x s))` via `Function.uncurry Φ`:
  have hpair_deriv : HasDerivAt (fun s ↦ (u₀ (γ_x s), γ_x s)) ((∇ u₀ z₀) 0, stateVec 1 0) 0 :=
    hu_γ.prodMk hγ_x_deriv
  have hpair_0 : (u₀ (γ_x 0), γ_x 0) = (T₀, z₀) := by rw [hγ_x_0, hT₀_eq]
  have hunc_diff : DifferentiableAt ℝ (Function.uncurry Φ) (T₀, z₀) :=
    (hΦ_smooth.differentiable (by simp)) (T₀, z₀)
  -- Partial derivatives of `Function.uncurry Φ` at `(T₀, z₀)`:
  have hfderiv_inl : fderiv ℝ (Function.uncurry Φ) (T₀, z₀) ((∇ u₀ z₀) 0, 0) =
      ((∇ u₀ z₀) 0) • cutoffSIRVel β γ 1 R (Φ T₀ z₀) := by
    have hinl : HasDerivAt (fun t : ℝ ↦ (t, z₀)) (1, (0 : EuclideanSpace ℝ (Fin 2))) T₀ :=
      (hasDerivAt_id T₀).prodMk (hasDerivAt_const T₀ z₀)
    have h1 := hunc_diff.hasFDerivAt.comp_hasDerivAt T₀ hinl
    have h2 : HasDerivAt (fun t ↦ Function.uncurry Φ (t, z₀))
        (cutoffSIRVel β γ 1 R (Φ T₀ z₀)) T₀ := TauCeti.hasDerivAt_flowOfLipschitz hv z₀ T₀
    have heq1 := h1.unique h2
    have hsm := (fderiv ℝ (Function.uncurry Φ) (T₀, z₀)).map_smul ((∇ u₀ z₀) 0) (1, 0)
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, heq1] at hsm
    exact hsm
  have hfderiv_inr : fderiv ℝ (Function.uncurry Φ) (T₀, z₀) (0, stateVec 1 0) =
      fderiv ℝ (Φ T₀) z₀ (stateVec 1 0) := by
    have hinr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (T₀, z))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) z₀ :=
      (hasFDerivAt_const T₀ z₀).prodMk (hasFDerivAt_id z₀)
    have hvs1 : ContDiff ℝ 1 (cutoffSIRVel β γ 1 R) :=
      contDiff_infty.mp (contDiff_cutoffSIRVel β γ 1 R) 1
    have h1 := hunc_diff.hasFDerivAt.comp z₀ hinr
    have h2 := (TauCeti.differentiable_flowOfLipschitz_apply hv hvs1 T₀ z₀).hasFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      L (stateVec 1 0)) (h1.unique h2)
  have hH_γ_deriv : HasDerivAt (fun s ↦ H (γ_x s))
      (((∇ u₀ z₀) 0) * (cutoffSIRVel β γ 1 R (Φ T₀ z₀)) 1 +
        (fderiv ℝ (Φ T₀) z₀ (stateVec 1 0)) 1) 0 := by
    have hcomp0 := (coordCLM 1).hasFDerivAt.comp (T₀, z₀) hunc_diff.hasFDerivAt
    have hcomp1 := hcomp0.comp_hasDerivAt_of_eq 0 hpair_deriv hpair_0.symm
    refine hcomp1.congr_deriv ?_
    have hsplit : ((∇ u₀ z₀) 0, stateVec 1 0) =
        ((∇ u₀ z₀) 0, (0 : EuclideanSpace ℝ (Fin 2))) + (0, stateVec 1 0) := by simp
    rw [ContinuousLinearMap.comp_apply, hsplit, map_add, hfderiv_inl, hfderiv_inr,
      map_add, map_smul, coordCLM_apply, coordCLM_apply, smul_eq_mul]
  have hH_γ_zero : HasDerivAt (fun s ↦ H (γ_x s)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) μ).congr_of_eventuallyEq ?_
    exact hγ_x_deriv.continuousAt.eventually (hγ_x_0.symm ▸ hH_eq_μ)
  have hsum_zero := hH_γ_deriv.unique hH_γ_zero
  -- Now `(fderiv ℝ (Φ T₀) z₀ (stateVec 1 0)) 1 > 0` and `(cutoffSIRVel ... (Φ T₀ z₀)) 1 < 0`:
  have hζ_pos : 0 < (fderiv ℝ (Φ T₀) z₀ (stateVec 1 0)) 1 :=
    fderiv_cutoffFlow_coord_one_pos hβ hγ ⟨zero_le_one, le_rfl⟩ hR hv hx₀ (hμ.trans hy₀) hsum
      hT₀_pos (Or.inl ⟨rfl, hx₀_le⟩)
  have hvel_neg : (cutoffSIRVel β γ 1 R (Φ T₀ z₀)) 1 < 0 := by
    rw [hΦ_T₀]
    set q₀ := controlledSIRTraj β γ immediateControl (z₀ 0) (z₀ 1) T₀
    have hS0 : 0 ≤ q₀ 0 := by
      dsimp only [q₀]; rw [← controlledSIRS_def]
      exact controlledSIRS_nonneg (β := β) (γ := γ) hr₀ hx₀.le (y := z₀ 1) hT₀_pos.le
    have hS_le : q₀ 0 ≤ R + 1 := by
      dsimp only [q₀]; rw [← controlledSIRS_def]
      have hle0 := controlledSIRS_le_init (γ := γ) hβ hr₀ (z₀ 0) (z₀ 1) hT₀_pos.le
      linarith [hy₀, hμ]
    have hI_eq : q₀ 1 = μ := by
      dsimp only [q₀]; rw [← controlledSIRI_def]
      exact (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hr₀ hx₀.le hy₀.le hT₀_pos).2.1
    have hI_le : q₀ 1 ≤ R + 1 := by
      rw [hI_eq]; dsimp only [R]; linarith [hx₀, hy₀]
    rw [cutoffSIRVel_eq_sirConstVel (abs_le.mpr ⟨by linarith [hS0], hS_le⟩)
      (abs_le.mpr ⟨by rw [hI_eq]; linarith [hμ], hI_le⟩),
      sirConstVel_one_coord, hI_eq]
    dsimp only [q₀]
    rw [← controlledSIRS_def]
    have hS_lt := (controlledSIRS_lt_and_I_lt_after_eradicationTime hβ hγ hμ hr₀
      hx₀.le hy₀.le hT₀_pos).1
    have hm := mul_lt_mul_of_pos_left hS_lt hβ
    rw [mul_div_cancel₀ γ hβ.ne'] at hm
    nlinarith [hμ]
  nlinarith


/-! ### 5. Smooth Local Structure and Sensitivity of `bangBangObjective` -/

private lemma inner_sirConstVel_zero_grad_immediate {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ sirOpenDomain μ) :
    1 + ⟪∇ (eradicationTimeVec β γ μ immediateControl) q, sirConstVel β γ 0 q⟫_ℝ =
      q 0 * (∇ (eradicationTimeVec β γ μ immediateControl) q) 0 := by
  set u₀ := eradicationTimeVec β γ μ immediateControl
  have hpde := linearTransportOperator_eradicationTimeVec_immediate hβ hγ hμ hq
  rw [linearTransportOperator_def, linearHamiltonian_def] at hpde
  have hi := inner_stateVec ((∇ u₀ q) 0) ((∇ u₀ q) 1)
    (-β * q 0 * q 1 - 0 * q 0) (β * q 0 * q 1 - γ * q 1)
  rw [← euclid2_eta (∇ u₀ q), ← sirConstVel_def] at hi
  linarith

private lemma exists_uncontrolled_cutoff_radius {β γ μ : ℝ} (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ) :
    ∃ (R : ℝ) (K : ℝ≥0), 0 < z₀ 0 ∧ μ < z₀ 1 ∧ 0 ≤ R ∧ z₀ 0 + z₀ 1 < R + 1 ∧
      LipschitzWith K (cutoffSIRVel β γ 0 R) := by
  obtain ⟨hx₀, hy₀⟩ := mem_sirOpenDomain_iff.mp hz₀
  set R : ℝ := 2 * (z₀ 0 + z₀ 1 + 2)
  have hR : 0 ≤ R := by linarith [hμ]
  obtain ⟨K, hv⟩ := exists_lipschitzWith_cutoffSIRVel β γ 0 hR
  exact ⟨R, K, hx₀, hy₀, hR, by dsimp only [R]; linarith [hμ], hv⟩

/-- Right derivative of $\tau \mapsto G(z_0, \tau)$ at $\tau = 0$ for $z_0 \in \Omega$:
$$\left.\frac{d^+}{d\tau}\right|_{\tau = 0^+} G(z_0, \tau)
  = x_0 \, \partial_x u^{r_0}(x_0, y_0).$$ -/
theorem hasDerivWithinAt_bangBangObjective_zero {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ) :
    HasDerivWithinAt (bangBangObjective β γ μ z₀)
      (z₀ 0 * (∇ (eradicationTimeVec β γ μ immediateControl) z₀) 0) (Ici 0) 0 := by
  obtain ⟨R, K, hx₀, hy₀, hR, hsum, hv⟩ :=
    exists_uncontrolled_cutoff_radius (β := β) (γ := γ) hμ hz₀
  let Φ₀ := TauCeti.flowOfLipschitz (cutoffSIRVel β γ 0 R) hv
  set u₀ := eradicationTimeVec β γ μ immediateControl
  have hΦ0 : Φ₀ 0 z₀ = z₀ := Flow.map_zero_apply Φ₀ z₀
  have hvel0 : cutoffSIRVel β γ 0 R z₀ = sirConstVel β γ 0 z₀ :=
    cutoffSIRVel_eq_sirConstVel
      (abs_le.mpr ⟨by linarith, by linarith [hy₀, hμ]⟩)
      (abs_le.mpr ⟨by linarith [hμ], by linarith⟩)
  have hu_diff : DifferentiableAt ℝ u₀ z₀ :=
    differentiableAt_eradicationTimeVec_immediate hβ hγ hμ hz₀
  have hΦ_d : HasDerivAt (fun τ ↦ Φ₀ τ z₀) (sirConstVel β γ 0 z₀) 0 :=
    (TauCeti.hasDerivAt_flowOfLipschitz hv z₀ 0).congr_deriv (by rw [hΦ0, hvel0])
  have hu_chain : HasDerivAt (fun τ ↦ u₀ (Φ₀ τ z₀)) ⟪∇ u₀ z₀, sirConstVel β γ 0 z₀⟫_ℝ 0 :=
    (HasFDerivAt.comp_hasDerivAt_of_eq 0 hu_diff.hasFDerivAt hΦ_d hΦ0.symm).congr_deriv
      (by rw [gradient, InnerProductSpace.toDual_symm_apply])
  have htot : HasDerivAt (fun τ ↦ τ + u₀ (Φ₀ τ z₀))
      (z₀ 0 * (∇ u₀ z₀) 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add hu_chain).congr_deriv
      (inner_sirConstVel_zero_grad_immediate hβ hγ hμ hz₀)
  refine htot.hasDerivWithinAt.congr (fun τ hτ ↦ ?_) ?_
  · have hΦτ : Φ₀ τ z₀ = controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ := by
      rw [zeroControl_eq_const]
      exact (controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨le_rfl, zero_le_one⟩ hR hv
        hx₀.le (hμ.trans hy₀).le hsum.le hτ).symm
    simp only [bangBangObjective_def, hΦτ, u₀, eradicationTimeVec_def,
      controlledSIRS_def, controlledSIRI_def]
  · simp only [bangBangObjective_def, hΦ0, u₀, eradicationTimeVec_def,
      controlledSIRS_zero, controlledSIRI_zero]

/-- Classical two-sided $\tau$-derivative of $\tau \mapsto G(z_0, \tau)$ at any $\tau > 0$ whose
uncontrolled state $q = (S^0(\tau), I^0(\tau))$ lies in $\Omega$:
$$\partial_\tau G(z_0, \tau) = S^0(\tau) \, \partial_x u^{r_0}(S^0(\tau), I^0(\tau)).$$ -/
theorem hasDerivAt_bangBangObjective_pos {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ) {τ : ℝ} (hτ : 0 < τ)
    (hq : controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ ∈ sirOpenDomain μ) :
    HasDerivAt (bangBangObjective β γ μ z₀)
      (controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) τ *
        (∇ (eradicationTimeVec β γ μ immediateControl)
          (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ)) 0) τ := by
  obtain ⟨R, K, hx₀, hy₀, hR, hsum, hv⟩ :=
    exists_uncontrolled_cutoff_radius (β := β) (γ := γ) hμ hz₀
  set q := controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ
  let Φ₀ := TauCeti.flowOfLipschitz (cutoffSIRVel β γ 0 R) hv
  set u₀ := eradicationTimeVec β γ μ immediateControl
  have hΦτ : Φ₀ τ z₀ = q := by
    dsimp only [q]
    rw [zeroControl_eq_const]
    exact (controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨le_rfl, zero_le_one⟩ hR hv
      hx₀.le (hμ.trans hy₀).le hsum.le hτ.le).symm
  obtain ⟨hq0, hq1⟩ := mem_sirOpenDomain_iff.mp hq
  have hq0_le : q 0 ≤ R + 1 := by
    dsimp only [q]; rw [← controlledSIRS_def]
    have hle0 := controlledSIRS_le_init (γ := γ) hβ zeroControl_mem_admissibleControls
      (z₀ 0) (z₀ 1) hτ.le
    linarith [hy₀, hμ]
  have hq1_le : q 1 ≤ R + 1 := by
    dsimp only [q]; rw [← controlledSIRI_def]
    exact (controlledSIRI_le_init_sum (β := β) hγ zeroControl_mem_admissibleControls
      hx₀.le (y := z₀ 1) hτ.le).trans hsum.le
  have hvel_q : cutoffSIRVel β γ 0 R q = sirConstVel β γ 0 q :=
    cutoffSIRVel_eq_sirConstVel (abs_le.mpr ⟨by linarith, hq0_le⟩)
      (abs_le.mpr ⟨by linarith [hμ], hq1_le⟩)
  have hu_diff : DifferentiableAt ℝ u₀ q :=
    differentiableAt_eradicationTimeVec_immediate hβ hγ hμ hq
  have hΦ_d : HasDerivAt (fun s ↦ Φ₀ s z₀) (sirConstVel β γ 0 q) τ :=
    (TauCeti.hasDerivAt_flowOfLipschitz hv z₀ τ).congr_deriv (by rw [hΦτ, hvel_q])
  have hu_chain : HasDerivAt (fun s ↦ u₀ (Φ₀ s z₀)) ⟪∇ u₀ q, sirConstVel β γ 0 q⟫_ℝ τ :=
    (HasFDerivAt.comp_hasDerivAt_of_eq τ hu_diff.hasFDerivAt hΦ_d hΦτ.symm).congr_deriv
      (by rw [gradient, InnerProductSpace.toDual_symm_apply])
  have htot : HasDerivAt (fun s ↦ s + u₀ (Φ₀ s z₀)) (q 0 * (∇ u₀ q) 0) τ :=
    ((hasDerivAt_id τ).add hu_chain).congr_deriv
      (inner_sirConstVel_zero_grad_immediate hβ hγ hμ hq)
  have hq0_s : q 0 = controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) τ :=
    (controlledSIRS_def β γ zeroControl (z₀ 0) (z₀ 1) τ).symm
  rw [← hq0_s]
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hτ] with s hs
  have hΦs : Φ₀ s z₀ = controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) s := by
    rw [zeroControl_eq_const]
    exact (controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨le_rfl, zero_le_one⟩ hR hv
      hx₀.le (hμ.trans hy₀).le hsum.le hs.le).symm
  simp only [bangBangObjective_def, hΦs, u₀, eradicationTimeVec_def,
    controlledSIRS_def, controlledSIRI_def]

/-- Smooth local extension and exact directional derivative bounds for `bangBangObjective` near
$(z_0, \tau_0)$ whenever $(S^0(\tau_0), I^0(\tau_0)) \in \Omega$. -/
theorem exists_smooth_ext_bangBangObjective {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hq : controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ₀ ∈ sirOpenDomain μ) :
    ∃ (G_ext : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
      (W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)),
      IsOpen W ∧ (z₀, τ₀) ∈ W ∧ ContDiffOn ℝ ∞ G_ext W ∧
      (∀ p ∈ W, 0 ≤ p.2 → G_ext p = bangBangObjective β γ μ p.1 p.2) ∧
      (τ₀ = 0 → ⟪∇ (fun z ↦ G_ext (z, τ₀)) z₀, -sirConstVel β γ 1 z₀⟫_ℝ = 1) ∧
      (0 < τ₀ →
        (∇ (eradicationTimeVec β γ μ immediateControl)
          (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ₀)) 0 = 0 →
        γ / β < controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) τ₀ →
        (∇ (fun z ↦ G_ext (z, τ₀)) z₀) 0 < 0 ∧
          ⟪∇ (fun z ↦ G_ext (z, τ₀)) z₀, -sirConstVel β γ 1 z₀⟫_ℝ < 1) := by
  obtain ⟨R, K, hx₀, hy₀, hR, hsum, hv⟩ :=
    exists_uncontrolled_cutoff_radius (β := β) (γ := γ) hμ hz₀
  set q := controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ₀
  let Φ₀ := TauCeti.flowOfLipschitz (cutoffSIRVel β γ 0 R) hv
  set u₀ := eradicationTimeVec β γ μ immediateControl
  let G_ext : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ p.2 + u₀ (Φ₀ p.2 p.1)
  have hΦ_smooth : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Φ₀ p.2 p.1) :=
    (contDiff_uncurry_cutoffFlow hv).comp (contDiff_snd.prodMk contDiff_fst)
  set W : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {p | p.1 ∈ sirOpenDomain μ} ∩ {p | p.1 0 + p.1 1 < R + 1} ∩
      {p | Φ₀ p.2 p.1 ∈ sirOpenDomain μ}
  have hW_open : IsOpen W := by
    have ho1 : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ∈ sirOpenDomain μ} :=
      (isOpen_sirOpenDomain μ).preimage continuous_fst
    have ho2 : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 0 + p.1 1 < R + 1} :=
      isOpen_Iio.preimage (((continuous_coord 0).comp continuous_fst).add
        ((continuous_coord 1).comp continuous_fst))
    have ho3 : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | Φ₀ p.2 p.1 ∈ sirOpenDomain μ} :=
      (isOpen_sirOpenDomain μ).preimage hΦ_smooth.continuous
    exact (ho1.inter ho2).inter ho3
  have hΦ_τ₀ : Φ₀ τ₀ z₀ = q := by
    dsimp only [q]
    rw [zeroControl_eq_const]
    exact (controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨le_rfl, zero_le_one⟩ hR hv
      hx₀.le (hμ.trans hy₀).le hsum.le hτ₀).symm
  have hmem_W : (z₀, τ₀) ∈ W :=
    ⟨⟨hz₀, hsum⟩, show Φ₀ τ₀ z₀ ∈ sirOpenDomain μ by rw [hΦ_τ₀]; exact hq⟩
  have hG_smooth : ContDiffOn ℝ ∞ G_ext W := by
    intro p hp
    have hu_at : ContDiffAt ℝ ∞ u₀ (Φ₀ p.2 p.1) :=
      contDiffAt_eradicationTimeVec_immediate hβ hγ hμ hp.2
    exact (contDiffAt_snd.add (hu_at.comp p hΦ_smooth.contDiffAt)).contDiffWithinAt
  have hG_eq : ∀ p ∈ W, 0 ≤ p.2 → G_ext p = bangBangObjective β γ μ p.1 p.2 := by
    intro p hp hp2
    obtain ⟨hp0, hp1⟩ := mem_sirOpenDomain_iff.mp hp.1.1
    have hΦp : Φ₀ p.2 p.1 = controlledSIRTraj β γ zeroControl (p.1 0) (p.1 1) p.2 := by
      rw [zeroControl_eq_const]
      exact (controlledSIRTraj_const_eq_flowOfLipschitz hβ hγ ⟨le_rfl, zero_le_one⟩ hR hv
        hp0.le (hμ.trans hp1).le hp.1.2.le hp2).symm
    simp only [G_ext, bangBangObjective_def, hΦp, u₀, eradicationTimeVec_def,
      controlledSIRS_def, controlledSIRI_def]
  refine ⟨G_ext, W, hW_open, hmem_W, hG_smooth, hG_eq, ?_, ?_⟩
  · -- Case `τ₀ = 0`:
    intro hτ0_eq
    have hfun : (fun z ↦ G_ext (z, τ₀)) = u₀ := by
      ext z
      simp [G_ext, hτ0_eq, Flow.map_zero_apply]
    rw [hfun, inner_neg_right]
    have hpde := linearTransportOperator_eradicationTimeVec_immediate hβ hγ hμ hz₀
    rw [linearTransportOperator_def, linearHamiltonian_def] at hpde
    have hi := inner_stateVec ((∇ u₀ z₀) 0) ((∇ u₀ z₀) 1)
      (-β * z₀ 0 * z₀ 1 - 1 * z₀ 0) (β * z₀ 0 * z₀ 1 - γ * z₀ 1)
    rw [← euclid2_eta (∇ u₀ z₀), ← sirConstVel_def] at hi
    linarith
  · -- Case `0 < τ₀`, `(∇ u₀ q) 0 = 0`, `γ / β < q 0`:
    intro hτ0_pos hgx_zero hq0_gt
    let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ G_ext (z, τ₀)
    have hvs1 : ContDiff ℝ 1 (cutoffSIRVel β γ 0 R) :=
      contDiff_infty.mp (contDiff_cutoffSIRVel β γ 0 R) 1
    have hΦ_diff : DifferentiableAt ℝ (Φ₀ τ₀) z₀ :=
      TauCeti.differentiable_flowOfLipschitz_apply hv hvs1 τ₀ z₀
    have hu_diff : DifferentiableAt ℝ u₀ q :=
      differentiableAt_eradicationTimeVec_immediate hβ hγ hμ hq
    have hg₀_fderiv : HasFDerivAt g₀ ((fderiv ℝ u₀ q).comp (fderiv ℝ (Φ₀ τ₀) z₀)) z₀ := by
      have h1 : HasFDerivAt (fun z ↦ u₀ (Φ₀ τ₀ z))
          ((fderiv ℝ u₀ q).comp (fderiv ℝ (Φ₀ τ₀) z₀)) z₀ := by
        have hu_f := hu_diff.hasFDerivAt
        rw [← hΦ_τ₀] at hu_f
        exact (hu_f.comp z₀ hΦ_diff.hasFDerivAt).congr_fderiv (by rw [hΦ_τ₀])
      have h0_add := (hasFDerivAt_const τ₀ z₀).add h1
      exact h0_add.congr_fderiv (by simp)
    have hinner_g₀ : ∀ v : EuclideanSpace ℝ (Fin 2),
        ⟪∇ g₀ z₀, v⟫_ℝ = ⟪∇ u₀ q, fderiv ℝ (Φ₀ τ₀) z₀ v⟫_ℝ := by
      intro v
      rw [gradient, InnerProductSpace.toDual_symm_apply, hg₀_fderiv.fderiv,
        ContinuousLinearMap.comp_apply, gradient, InnerProductSpace.toDual_symm_apply]
    -- Step 1: `(∇ g₀ z₀) 0 < 0`:
    obtain ⟨hq0, hq1⟩ := mem_sirOpenDomain_iff.mp hq
    have hpde_q := linearTransportOperator_eradicationTimeVec_immediate hβ hγ hμ hq
    rw [linearTransportOperator_def, linearHamiltonian_def, hgx_zero] at hpde_q
    have hq0_gt' : γ / β < q 0 := by
      dsimp only [q]; rw [← controlledSIRS_def]; exact hq0_gt
    have hgy_neg : (∇ u₀ q) 1 < 0 := by
      have hm := mul_lt_mul_of_pos_left hq0_gt' hβ
      rw [mul_div_cancel₀ γ hβ.ne'] at hm
      have hfac_neg : (γ - β * q 0) * q 1 < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (hμ.trans hq1)
      nlinarith
    have hq0_gt_const : γ / β < controlledSIRS β γ (fun _ ↦ 0) (z₀ 0) (z₀ 1) τ₀ := by
      rw [← zeroControl_eq_const]; exact hq0_gt
    have hζ_pos : 0 < (fderiv ℝ (Φ₀ τ₀) z₀ (stateVec 1 0)) 1 :=
      fderiv_cutoffFlow_coord_one_pos hβ hγ ⟨le_rfl, zero_le_one⟩ hR hv
        hx₀ (hμ.trans hy₀) hsum hτ0_pos (Or.inr ⟨rfl, hq0_gt_const⟩)
    have hlhs_10 : ⟪∇ g₀ z₀, stateVec 1 0⟫_ℝ = (∇ g₀ z₀) 0 := by
      have hi := inner_stateVec ((∇ g₀ z₀) 0) ((∇ g₀ z₀) 1) 1 0
      rw [← euclid2_eta (∇ g₀ z₀)] at hi
      linarith
    have hgx_g₀ : (∇ g₀ z₀) 0 < 0 := by
      have hi := hinner_g₀ (stateVec 1 0)
      have hrhs : ⟪∇ u₀ q, fderiv ℝ (Φ₀ τ₀) z₀ (stateVec 1 0)⟫_ℝ =
          (∇ u₀ q) 1 * (fderiv ℝ (Φ₀ τ₀) z₀ (stateVec 1 0)) 1 := by
        set w_fd := fderiv ℝ (Φ₀ τ₀) z₀ (stateVec 1 0)
        have hj := inner_stateVec ((∇ u₀ q) 0) ((∇ u₀ q) 1) (w_fd 0) (w_fd 1)
        rw [← euclid2_eta (∇ u₀ q), ← euclid2_eta w_fd] at hj
        rw [hj, hgx_zero]
        ring
      rw [hlhs_10, hrhs] at hi
      rw [hi]
      exact mul_neg_of_neg_of_pos hgy_neg hζ_pos
    -- Step 2: `⟪∇ g₀ z₀, -sirConstVel β γ 1 z₀⟫_ℝ < 1` via `Flow.fderiv_apply_of_hasDerivAt`:
    have hvel_z₀ : cutoffSIRVel β γ 0 R z₀ = sirConstVel β γ 0 z₀ :=
      cutoffSIRVel_eq_sirConstVel
        (abs_le.mpr ⟨by linarith, by linarith [hy₀, hμ]⟩)
        (abs_le.mpr ⟨by linarith [hμ], by linarith⟩)
    have hq0_le : q 0 ≤ R + 1 := by
      dsimp only [q]; rw [← controlledSIRS_def]
      have hle0 := controlledSIRS_le_init (γ := γ) hβ zeroControl_mem_admissibleControls
        (z₀ 0) (z₀ 1) hτ₀
      linarith [hy₀, hμ]
    have hq1_le : q 1 ≤ R + 1 := by
      dsimp only [q]; rw [← controlledSIRI_def]
      exact (controlledSIRI_le_init_sum (β := β) hγ zeroControl_mem_admissibleControls
        hx₀.le (y := z₀ 1) hτ₀).trans hsum.le
    have hvel_q : cutoffSIRVel β γ 0 R q = sirConstVel β γ 0 q :=
      cutoffSIRVel_eq_sirConstVel (abs_le.mpr ⟨by linarith, hq0_le⟩)
        (abs_le.mpr ⟨by linarith [hμ], hq1_le⟩)
    have hcarry : fderiv ℝ (Φ₀ τ₀) z₀ (sirConstVel β γ 0 z₀) = sirConstVel β γ 0 q := by
      have hd1 : HasDerivAt (fun s ↦ Φ₀ s z₀) (sirConstVel β γ 0 z₀) 0 :=
        (TauCeti.hasDerivAt_flowOfLipschitz hv z₀ 0).congr_deriv
          (by rw [Flow.map_zero_apply, hvel_z₀])
      have hd2 : HasDerivAt (fun s ↦ Φ₀ s (Φ₀ τ₀ z₀)) (sirConstVel β γ 0 q) 0 :=
        (TauCeti.hasDerivAt_flowOfLipschitz hv (Φ₀ τ₀ z₀) 0).congr_deriv
          (by rw [Flow.map_zero_apply, hΦ_τ₀, hvel_q])
      exact Flow.fderiv_apply_of_hasDerivAt hd1 hd2 hΦ_diff
    have hinner_v0 : ⟪∇ g₀ z₀, sirConstVel β γ 0 z₀⟫_ℝ = -1 := by
      rw [hinner_g₀, hcarry]
      have hrel := inner_sirConstVel_zero_grad_immediate hβ hγ hμ hq
      rw [hgx_zero, mul_zero] at hrel
      linarith
    have hv_decomp : -sirConstVel β γ 1 z₀ =
        -sirConstVel β γ 0 z₀ + (z₀ 0) • stateVec 1 0 := by
      rw [sirConstVel_def, sirConstVel_def, stateVec_neg, stateVec_neg, stateVec_smul, stateVec_add]
      congr 1 <;> ring
    have hinner_v1 : ⟪∇ g₀ z₀, -sirConstVel β γ 1 z₀⟫_ℝ = 1 + z₀ 0 * (∇ g₀ z₀) 0 := by
      rw [hv_decomp, inner_add_right, inner_neg_right, real_inner_smul_right, hinner_v0, hlhs_10]
      ring
    exact ⟨hgx_g₀, by linarith [mul_neg_of_pos_of_neg hx₀ hgx_g₀]⟩

end Papers.arxiv_2502_19890
