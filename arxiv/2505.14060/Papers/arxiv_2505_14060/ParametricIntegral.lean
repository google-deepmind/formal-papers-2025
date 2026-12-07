module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Volpara, Alessandro Lupoli, Emma
   Perracchione, "Variably Scaled Kernels for the regularized solution of the parametric Fourier
   imaging problem", arXiv:2505.14060, https://arxiv.org/abs/2505.14060. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Parametric VSK Scaling Functions and Photon Visibility Continuity

This module formalizes the parametric integral transform defining the Variably Scaled Kernel
(VSK) scaling function $\tilde{g}(\boldsymbol{u}, \beta)$, its continuity with respect to the
instrumentation parameter $\beta$, the solar hard X-ray photon visibility specialization
$V(\boldsymbol{u}; \epsilon)$, and the sequential energy-channel reconstruction scheme from
Sections 2.2 and 3 of Volpara, Lupoli, and Perracchione (`arXiv:2505.14060`).

## Main declarations

* `parametricScaling`: the parametric VSK scaling function
  $\tilde{g}(u, \beta) = \int_\beta^\infty w(u, b)\,\eta(\beta, b)\,db$.
* `abs_parametricScaling_sub_le`: explicit quantitative bound on
  $|\tilde{g}(u, \beta_1) - \tilde{g}(u, \beta_2)|$ for $\beta_1, \beta_2 > \beta_0$.
* `tendsto_parametricScaling_of_lipschitz`: Proposition 2.2 (`th:g-tildeg`), showing that
  $|\tilde{g}(u, \beta_1) - \tilde{g}(u, \beta_2)| \to 0$ as $\beta_1 \to \beta_2$.
* `photonVisibility` and `tendsto_photonVisibility_of_lipschitz`: the RHESSI photon visibility
  transform $V(u; \epsilon) = (4\pi R^2)^{-1} \int_\epsilon^\infty w(u; e)\,\eta(\epsilon, e)\,de$
  and Corollary 3.1.
* `sequentialEnergyReconstruct`: the sequential channel-by-channel VSK reconstruction recursion
  along decreasing energy channels.

## Source correspondence

* Section 2.2 (`param_prob`), Equation `(5)` and Proposition 2.2 (`th:g-tildeg`,
  `ArXive.tex:308-345`).
* Section 3 (`application`), the unnumbered photon-visibility integral display and Corollary 3.1
  (`ArXive.tex:484-504`), and Section 3.1, the unnumbered sequential channel-update displays
  (`ArXive.tex:516-523`).

## Formalization notes

* In the intermediate inequality at `ArXive.tex:330` of the proof of Proposition 2.2, the integral
  $\int_{\beta_1}^{\beta_2} |w(\boldsymbol{u}, b)\eta(\beta_1, b)|\,db$ is bounded with a
  superfluous factor $|\beta_1 - \beta_2|$ in front of
  $\sup_{b \in [\beta_1, \beta_2]} |\eta(\beta_1, b)|
  \int_{\beta_1}^{\beta_2} |w(\boldsymbol{u}, b)|\,db$.
  The true bound $M \int_{(\beta_1, \beta_2]} |w(\boldsymbol{u}, b)|\,db$ still vanishes as
  $\beta_1 \to \beta_2$ by dominated convergence, so Proposition 2.2 holds as stated.
-/

public section

namespace Papers.arxiv_2505_14060

open MeasureTheory Filter Topology

section ParametricTransform

variable {E : Type*}

/-- Parametric VSK scaling function `\tilde{g}(u, β) = ∫ b in Set.Ioi β, w u b * η β b`
representing the generalized forward transform of Section 2.2, Equation `(5)`. -/
@[expose] noncomputable def parametricScaling (w : E → ℝ → ℝ) (eta : ℝ → ℝ → ℝ)
    (u : E) (beta : ℝ) : ℝ :=
  ∫ b in Set.Ioi beta, w u b * eta beta b

/-- Unfolding lemma for `parametricScaling`. -/
theorem parametricScaling_def (w : E → ℝ → ℝ) (eta : ℝ → ℝ → ℝ)
    (u : E) (beta : ℝ) :
    parametricScaling w eta u beta = ∫ b in Set.Ioi beta, w u b * eta beta b :=
  rfl

private theorem integrableOn_mul_of_bdd {f g : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hf : IntegrableOn f s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict s))
    {M : ℝ} (hg_bdd : ∀ b ∈ s, |g b| ≤ M) :
    IntegrableOn (fun b ↦ f b * g b) s := by
  refine (hf.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hg_meas) ?_
  filter_upwards [ae_restrict_mem hs] with b hb
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg_bdd b hb) (abs_nonneg _)

private theorem abs_parametricScaling_sub_le_of_le
    {w : E → ℝ → ℝ} {eta : ℝ → ℝ → ℝ} {u : E} {beta0 beta1 beta2 M L : ℝ}
    (hbeta1 : beta0 < beta1) (hle : beta1 ≤ beta2)
    (hw : IntegrableOn (w u) (Set.Ioi beta0))
    (heta_meas : ∀ beta' > beta0,
      AEStronglyMeasurable (eta beta') (volume.restrict (Set.Ioi beta0)))
    (heta_bdd : ∀ beta' > beta0, ∀ b > beta0, |eta beta' b| ≤ M)
    (hL0 : 0 ≤ L)
    (heta_lip : ∀ beta1' > beta0, ∀ beta2' > beta0, ∀ b > beta0,
      |eta beta1' b - eta beta2' b| ≤ L * |beta1' - beta2'|) :
    |parametricScaling w eta u beta1 - parametricScaling w eta u beta2| ≤
      M * (∫ b in Set.Ioi beta0,
        (Set.Ioc beta1 beta2).indicator (fun t ↦ |w u t|) b) +
      L * |beta1 - beta2| * ∫ b in Set.Ioi beta0, |w u b| := by
  have hbeta2 : beta0 < beta2 := lt_of_lt_of_le hbeta1 hle
  have hsub_Ioc : Set.Ioc beta1 beta2 ⊆ Set.Ioi beta0 :=
    fun _ hb ↦ lt_of_lt_of_le hbeta1 hb.1.le
  have hsub_Ioi1 : Set.Ioi beta1 ⊆ Set.Ioi beta0 := Set.Ioi_subset_Ioi hbeta1.le
  have hsub_Ioi2 : Set.Ioi beta2 ⊆ Set.Ioi beta0 := Set.Ioi_subset_Ioi hbeta2.le
  have hint1_Ioc : IntegrableOn (fun b ↦ w u b * eta beta1 b) (Set.Ioc beta1 beta2) :=
    integrableOn_mul_of_bdd measurableSet_Ioc (hw.mono_set hsub_Ioc)
      ((heta_meas beta1 hbeta1).mono_set hsub_Ioc)
      (fun b hb ↦ heta_bdd beta1 hbeta1 b (hsub_Ioc hb))
  have hint1_Ioi2 : IntegrableOn (fun b ↦ w u b * eta beta1 b) (Set.Ioi beta2) :=
    integrableOn_mul_of_bdd measurableSet_Ioi (hw.mono_set hsub_Ioi2)
      ((heta_meas beta1 hbeta1).mono_set hsub_Ioi2)
      (fun b hb ↦ heta_bdd beta1 hbeta1 b (hsub_Ioi2 hb))
  have hint2_Ioi2 : IntegrableOn (fun b ↦ w u b * eta beta2 b) (Set.Ioi beta2) :=
    integrableOn_mul_of_bdd measurableSet_Ioi (hw.mono_set hsub_Ioi2)
      ((heta_meas beta2 hbeta2).mono_set hsub_Ioi2)
      (fun b hb ↦ heta_bdd beta2 hbeta2 b (hsub_Ioi2 hb))
  have hsplit : parametricScaling w eta u beta1 - parametricScaling w eta u beta2 =
      (∫ b in Set.Ioc beta1 beta2, w u b * eta beta1 b) +
        (∫ b in Set.Ioi beta2, w u b * (eta beta1 b - eta beta2 b)) := by
    rw [parametricScaling_def, parametricScaling_def, ← Set.Ioc_union_Ioi_eq_Ioi hle,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1_Ioc hint1_Ioi2,
      add_sub_assoc, ← integral_sub hint1_Ioi2 hint2_Ioi2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun b _ ↦ by ring
  have hterm1 : |∫ b in Set.Ioc beta1 beta2, w u b * eta beta1 b| ≤
      M * (∫ b in Set.Ioi beta0, (Set.Ioc beta1 beta2).indicator (fun t ↦ |w u t|) b) := by
    have hind : (∫ b in Set.Ioc beta1 beta2, |w u b|) =
        ∫ b in Set.Ioi beta0, (Set.Ioc beta1 beta2).indicator (fun t ↦ |w u t|) b := by
      rw [integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub_Ioc]
    rw [← hind, ← integral_const_mul, ← Real.norm_eq_abs]
    calc
      ‖∫ b in Set.Ioc beta1 beta2, w u b * eta beta1 b‖
        ≤ ∫ b in Set.Ioc beta1 beta2, ‖w u b * eta beta1 b‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ b in Set.Ioc beta1 beta2, M * |w u b| := by
        refine setIntegral_mono_on (hint1_Ioc.norm) ((hw.mono_set hsub_Ioc).norm.const_mul M)
          measurableSet_Ioc fun b hb ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (heta_bdd beta1 hbeta1 b (hsub_Ioc hb)) (abs_nonneg _)
  have hterm2 : |∫ b in Set.Ioi beta2, w u b * (eta beta1 b - eta beta2 b)| ≤
      L * |beta1 - beta2| * ∫ b in Set.Ioi beta0, |w u b| := by
    have hconst_nonneg : 0 ≤ L * |beta1 - beta2| := mul_nonneg hL0 (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ b in Set.Ioi beta2, w u b * (eta beta1 b - eta beta2 b)‖
        ≤ ∫ b in Set.Ioi beta2, ‖w u b * (eta beta1 b - eta beta2 b)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ b in Set.Ioi beta2, (L * |beta1 - beta2|) * |w u b| := by
        refine setIntegral_mono_on
          ((hint1_Ioi2.sub hint2_Ioi2).congr_fun (fun b _ ↦ by dsimp; ring) measurableSet_Ioi).norm
          ((hw.mono_set hsub_Ioi2).norm.const_mul (L * |beta1 - beta2|))
          measurableSet_Ioi fun b hb ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (heta_lip beta1 hbeta1 beta2 hbeta2 b (hsub_Ioi2 hb)) (abs_nonneg _)
      _ = (L * |beta1 - beta2|) * ∫ b in Set.Ioi beta2, |w u b| := integral_const_mul _ _
      _ ≤ (L * |beta1 - beta2|) * ∫ b in Set.Ioi beta0, |w u b| := by
        refine mul_le_mul_of_nonneg_left ?_ hconst_nonneg
        simpa only [Real.norm_eq_abs] using
          setIntegral_mono_set hw.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hb ↦ hsub_Ioi2 hb)
  calc
    |parametricScaling w eta u beta1 - parametricScaling w eta u beta2|
      ≤ |∫ b in Set.Ioc beta1 beta2, w u b * eta beta1 b| +
          |∫ b in Set.Ioi beta2, w u b * (eta beta1 b - eta beta2 b)| := by
        rw [hsplit]
        exact abs_add_le _ _
    _ ≤ M * (∫ b in Set.Ioi beta0,
          (Set.Ioc beta1 beta2).indicator (fun t ↦ |w u t|) b) +
        L * |beta1 - beta2| * ∫ b in Set.Ioi beta0, |w u b| :=
      add_le_add hterm1 hterm2

/-- **Quantitative parametric continuity bound**: for any `β₁, β₂ > β₀`,
`|g̃(u, β₁) - g̃(u, β₂)| ≤ M ∫_{(min β₁ β₂, max β₁ β₂]} |w(u, b)| db +
L |β₁ - β₂| ‖w(u, ·)‖_{L¹}`. -/
theorem abs_parametricScaling_sub_le
    {w : E → ℝ → ℝ} {eta : ℝ → ℝ → ℝ} {u : E} {beta0 beta1 beta2 M L : ℝ}
    (hbeta1 : beta0 < beta1) (hbeta2 : beta0 < beta2)
    (hw : IntegrableOn (w u) (Set.Ioi beta0))
    (heta_meas : ∀ beta' > beta0,
      AEStronglyMeasurable (eta beta') (volume.restrict (Set.Ioi beta0)))
    (heta_bdd : ∀ beta' > beta0, ∀ b > beta0, |eta beta' b| ≤ M)
    (hL0 : 0 ≤ L)
    (heta_lip : ∀ beta1' > beta0, ∀ beta2' > beta0, ∀ b > beta0,
      |eta beta1' b - eta beta2' b| ≤ L * |beta1' - beta2'|) :
    |parametricScaling w eta u beta1 - parametricScaling w eta u beta2| ≤
      M * (∫ b in Set.Ioi beta0,
        (Set.Ioc (min beta1 beta2) (max beta1 beta2)).indicator (fun t ↦ |w u t|) b) +
      L * |beta1 - beta2| * ∫ b in Set.Ioi beta0, |w u b| := by
  rcases le_total beta1 beta2 with hle | hge
  · rw [min_eq_left hle, max_eq_right hle]
    exact abs_parametricScaling_sub_le_of_le hbeta1 hle hw heta_meas heta_bdd hL0 heta_lip
  · rw [abs_sub_comm, min_eq_right hge, max_eq_left hge, abs_sub_comm beta1 beta2]
    exact abs_parametricScaling_sub_le_of_le hbeta2 hge hw heta_meas heta_bdd hL0 heta_lip

/-- **Proposition 2.2 (`tendsto_parametricScaling_of_lipschitz`, `th:g-tildeg`)**:
If `w(u, ·) ∈ L¹(β₀, ∞)` and `η(β, b)` is measurable in `b`, uniformly bounded by `M`, and
`L`-Lipschitz in `β > β₀` uniformly in `b > β₀`, then for every `β₂ > β₀`,
`|g̃(u, β₁) - g̃(u, β₂)| → 0` as `β₁ → β₂` (`β₁ > β₀`). -/
theorem tendsto_parametricScaling_of_lipschitz
    {w : E → ℝ → ℝ} {eta : ℝ → ℝ → ℝ} {u : E} {beta0 beta2 M L : ℝ}
    (hbeta2 : beta0 < beta2)
    (hw : IntegrableOn (w u) (Set.Ioi beta0))
    (heta_meas : ∀ beta' > beta0,
      AEStronglyMeasurable (eta beta') (volume.restrict (Set.Ioi beta0)))
    (heta_bdd : ∀ beta' > beta0, ∀ b > beta0, |eta beta' b| ≤ M)
    (hL0 : 0 ≤ L)
    (heta_lip : ∀ beta1' > beta0, ∀ beta2' > beta0, ∀ b > beta0,
      |eta beta1' b - eta beta2' b| ≤ L * |beta1' - beta2'|) :
    Tendsto (fun beta1 ↦ |parametricScaling w eta u beta1 - parametricScaling w eta u beta2|)
      (nhdsWithin beta2 (Set.Ioi beta0)) (nhds 0) := by
  have hdom_tendsto :
      Tendsto (fun beta1 ↦ ∫ b in Set.Ioi beta0,
        (Set.Ioc (min beta1 beta2) (max beta1 beta2)).indicator (fun t ↦ |w u t|) b)
        (nhdsWithin beta2 (Set.Ioi beta0)) (nhds 0) := by
    have hzero : (∫ _ in Set.Ioi beta0, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun b ↦ |w u b|)
      (Eventually.of_forall fun beta1 ↦ hw.norm.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun beta1 ↦ Eventually.of_forall fun b ↦ ?_)
      hw.norm ?_
    · by_cases hb : b ∈ Set.Ioc (min beta1 beta2) (max beta1 beta2) <;> simp [hb]
    · have hae_ne : ∀ᵐ b ∂(volume.restrict (Set.Ioi beta0)), b ≠ beta2 := by
        rw [ae_iff]
        have hnull : (volume.restrict (Set.Ioi beta0)) {b | ¬ b ≠ beta2} ≤ volume {beta2} := by
          simp only [ne_eq, Decidable.not_not]
          exact Measure.restrict_apply_le _ _
        exact le_antisymm (hnull.trans (by simp)) bot_le
      have hcont_norm : Tendsto (fun x : ℝ ↦ |x - beta2|)
          (nhdsWithin beta2 (Set.Ioi beta0)) (nhds 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ |x - beta2|) (nhds beta2) (nhds 0) := by
          simpa [Real.norm_eq_abs] using
            ((continuous_id.sub (continuous_const (y := beta2))).norm.tendsto beta2)
        exact h0.mono_left nhdsWithin_le_nhds
      filter_upwards [hae_ne] with b hb
      have hpos : 0 < |b - beta2| := abs_pos.mpr (sub_ne_zero.mpr hb)
      have hev : ∀ᶠ beta1 in nhdsWithin beta2 (Set.Ioi beta0), |beta1 - beta2| < |b - beta2| :=
        hcont_norm.eventually (gt_mem_nhds hpos)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with beta1 hlt
      have hnotMem : b ∉ Set.Ioc (min beta1 beta2) (max beta1 beta2) := by
        rintro ⟨hlo, hhi⟩
        rcases le_total beta1 beta2 with h12 | h21
        · rw [min_eq_left h12] at hlo
          rw [max_eq_right h12] at hhi
          have : |b - beta2| ≤ |beta1 - beta2| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hhi), abs_of_nonpos (sub_nonpos.mpr h12)]
            linarith
          linarith
        · rw [min_eq_right h21] at hlo
          rw [max_eq_left h21] at hhi
          have : |b - beta2| ≤ |beta1 - beta2| := by
            rw [abs_of_pos (sub_pos.mpr hlo), abs_of_nonneg (sub_nonneg.mpr h21)]
            linarith
          linarith
      simp [hnotMem]
  have hrhs_tendsto :
      Tendsto (fun beta1 ↦
        M * (∫ b in Set.Ioi beta0,
          (Set.Ioc (min beta1 beta2) (max beta1 beta2)).indicator (fun t ↦ |w u t|) b) +
        L * |beta1 - beta2| * ∫ b in Set.Ioi beta0, |w u b|)
        (nhdsWithin beta2 (Set.Ioi beta0)) (nhds 0) := by
    have hlip_tendsto :
        Tendsto (fun beta1 ↦ L * |beta1 - beta2| * ∫ b in Set.Ioi beta0, |w u b|)
          (nhdsWithin beta2 (Set.Ioi beta0)) (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ |x - beta2|)
          (nhdsWithin beta2 (Set.Ioi beta0)) (nhds 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ |x - beta2|) (nhds beta2) (nhds 0) := by
          simpa [Real.norm_eq_abs] using
            ((continuous_id.sub (continuous_const (y := beta2))).norm.tendsto beta2)
        exact h0.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
    simpa using (tendsto_const_nhds.mul hdom_tendsto).add hlip_tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hrhs_tendsto
  filter_upwards [self_mem_nhdsWithin] with beta1 (hbeta1 : beta0 < beta1)
  exact abs_parametricScaling_sub_le hbeta1 hbeta2 hw heta_meas heta_bdd hL0 heta_lip

end ParametricTransform

section AstronomicalImaging

variable {E : Type*}

/-- Photon visibility `V(u; ε) = (4π R²)⁻¹ ∫_ε^∞ w(u; e) η(ε, e) de` for source-to-instrument
distance `R` and photon energy `ε` (Section 3, unnumbered photon-visibility integral display). -/
@[expose] noncomputable def photonVisibility (R : ℝ) (w : E → ℝ → ℝ) (eta : ℝ → ℝ → ℝ)
    (u : E) (eps : ℝ) : ℝ :=
  (1 / (4 * Real.pi * R ^ 2)) * parametricScaling w eta u eps

/-- Relation `V(u; ε) = (4π R²)⁻¹ g̃(u, ε)` between photon visibility and the parametric VSK
scaling transform. -/
theorem photonVisibility_eq_const_mul_parametricScaling (R : ℝ) (w : E → ℝ → ℝ)
    (eta : ℝ → ℝ → ℝ) (u : E) (eps : ℝ) :
    photonVisibility R w eta u eps =
      (1 / (4 * Real.pi * R ^ 2)) * parametricScaling w eta u eps :=
  rfl

/-- **Corollary 3.1 (`tendsto_photonVisibility_of_lipschitz`)**: Under the hypotheses of
Proposition 2.2 on the electron visibility `w(u; e)` and bremsstrahlung cross-section
`η(ε, e)`, for `R > 0` and `ε₂ > ε₀`, `|V(u; ε₁) - V(u; ε₂)| → 0` as `ε₁ → ε₂`. -/
theorem tendsto_photonVisibility_of_lipschitz
    {R : ℝ} (hR : 0 < R)
    {w : E → ℝ → ℝ} {eta : ℝ → ℝ → ℝ} {u : E} {eps0 eps2 M L : ℝ}
    (heps2 : eps0 < eps2)
    (hw : IntegrableOn (w u) (Set.Ioi eps0))
    (heta_meas : ∀ eps' > eps0,
      AEStronglyMeasurable (eta eps') (volume.restrict (Set.Ioi eps0)))
    (heta_bdd : ∀ eps' > eps0, ∀ e > eps0, |eta eps' e| ≤ M)
    (hL0 : 0 ≤ L)
    (heta_lip : ∀ eps1' > eps0, ∀ eps2' > eps0, ∀ e > eps0,
      |eta eps1' e - eta eps2' e| ≤ L * |eps1' - eps2'|) :
    Tendsto (fun eps1 ↦ |photonVisibility R w eta u eps1 - photonVisibility R w eta u eps2|)
      (nhdsWithin eps2 (Set.Ioi eps0)) (nhds 0) := by
  have hconst_pos : 0 < 1 / (4 * Real.pi * R ^ 2) := by
    positivity
  have hrew : (fun eps1 ↦ |photonVisibility R w eta u eps1 - photonVisibility R w eta u eps2|) =
      fun eps1 ↦ (1 / (4 * Real.pi * R ^ 2)) *
        |parametricScaling w eta u eps1 - parametricScaling w eta u eps2| := by
    ext eps1
    rw [photonVisibility_eq_const_mul_parametricScaling,
      photonVisibility_eq_const_mul_parametricScaling, ← mul_sub, abs_mul,
      abs_of_pos hconst_pos]
  rw [hrew]
  simpa using tendsto_const_nhds.mul
    (tendsto_parametricScaling_of_lipschitz heps2 hw heta_meas heta_bdd hL0 heta_lip)

/-- Sequential energy-channel VSK reconstruction recursion (Section 3.1, unnumbered sequential
channel-update displays): starting from an initial map `I₀` at channel `ε₀`, each subsequent map
`Ĩ_{ε_{l+1}}` is reconstructed using the Fourier transform `ℱ(Ĩ_{ε_l})` as the VSK scaling
function. -/
@[expose] def sequentialEnergyReconstruct {α : Type*} (I₀ : α) (fourierOp : α → α)
    (reconstructStep : ℝ → α → α) (eps : ℕ → ℝ) : ℕ → α
  | 0 => I₀
  | l + 1 =>
    reconstructStep (eps (l + 1))
      (fourierOp (sequentialEnergyReconstruct I₀ fourierOp reconstructStep eps l))

@[simp]
theorem sequentialEnergyReconstruct_zero {α : Type*} (I₀ : α) (fourierOp : α → α)
    (reconstructStep : ℝ → α → α) (eps : ℕ → ℝ) :
    sequentialEnergyReconstruct I₀ fourierOp reconstructStep eps 0 = I₀ :=
  rfl

@[simp]
theorem sequentialEnergyReconstruct_succ {α : Type*} (I₀ : α) (fourierOp : α → α)
    (reconstructStep : ℝ → α → α) (eps : ℕ → ℝ) (l : ℕ) :
    sequentialEnergyReconstruct I₀ fourierOp reconstructStep eps (l + 1) =
      reconstructStep (eps (l + 1))
        (fourierOp (sequentialEnergyReconstruct I₀ fourierOp reconstructStep eps l)) :=
  rfl

end AstronomicalImaging

end Papers.arxiv_2505_14060
