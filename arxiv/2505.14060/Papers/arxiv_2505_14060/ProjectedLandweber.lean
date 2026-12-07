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

public import Papers.arxiv_2505_14060.VSKInterpolation

/-!
# Modified Projected Landweber Iteration and Parameter Stability

This module formalizes the non-negativity projection $\mathcal{P}_+$, its complementary negative
projection $\mathcal{P}_-$, the modified projected Landweber iterative scheme in $L^2(E)$, the
stopping-criterion residual bound, and the multi-parameter Landweber stability estimate from
Section 2.3 of Volpara, Lupoli, and Perracchione (`arXiv:2505.14060`).

## Main declarations

* `posProjPointwise`, `negProjPointwise`, `posProjLp`, and `negProjLp`: the non-negativity
  projection $\mathcal{P}_+$ and negative projection $\mathcal{P}_-$ on $\mathbb{C}$ and
  $L^2(E; \mathbb{C})$.
* `landweberRawNext`, `landweberProjectedIter`, `landweberRawIter`, and `landweberNegIter`:
  the modified projected Landweber iteration initialized at $\tilde{f}^{(0)} = 0$.
* `landweber_stopping_residual_bound`: Theorem 2.3 (`th:convergence`), bounding the discrepancy
  between $\tau \|\mathcal{F}\bar{f}_{\mathrm{nb}} - \mathcal{F}\tilde{f}^{(k)}\|_{L^2(D)}$ and
  $\|\mathcal{F}\mathcal{P}_- f^{(k+1)}\|_{L^2(E)}$ by the stopping tolerance $\delta$.
* `landweber_parameter_stability_bound` and `landweber_parameter_stability_bound_abs`:
  Proposition 2.4 (`prop land`), bounding $\|\tilde{f}_{\beta_2}^{(k+1)} -
  \tilde{f}_{\beta_1}^{(k+1)}\|_{L^2(E)}$ across contiguous parameters $\beta_1, \beta_2$.

## Source correspondence

* Section 2.3 (`Landweber`), the unnumbered Landweber iteration and projection displays,
  Theorem 2.3 (`th:convergence`), and Proposition 2.4 (`prop land`, `ArXive.tex:351-458`).

## Formalization notes

* In Theorem 2.3 (`ArXive.tex:397`), the statement omits the relaxation factor $\tau$ in front
  of $\|\mathcal{F}\bar{f}_{\mathrm{nb}} - \mathcal{F}\tilde{f}^{(k)}\|_{L^2(D)}$, although
  the proof on `ArXive.tex:405` derives
  $\left|\tau \|\mathcal{F}\bar{f}_{\mathrm{nb}} - \mathcal{F}\tilde{f}^{(k)}\|_{L^2(D)} -
  \|\mathcal{F}\tilde{\tilde{f}}^{(k+1)}\|_{L^2(\mathbb{R}^d)}\right| \le \delta$.
  `landweber_stopping_residual_bound` formalizes the valid bound with the factor $\tau$.
* In Proposition 2.4 (`ArXive.tex:411-418`), the bound is stated for $\tau \in (0, 2)$ using
  $(1 - \tau)^{l+1}$ without absolute values around $1 - \tau$, which requires $\tau \in (0, 1]$
  (such as $\tau = 0.2$ in Section 3.1) so that $1 - \tau \ge 0$; for general $\tau \in (0, 2)$,
  the triangle inequality yields $|1 - \tau|^{l+1}$. Both versions are formalized below.
* In Proposition 2.4, `ArXive.tex:178, 358, 488` assumes real-valued target images, whereas
  `ArXive.tex:371-376` defines $\mathcal{P}_+$ on $\mathbb{C}$-valued iterates via $\Re(f(x)) < 0$.
  Without real-valuedness (`hReal₁`, `hReal₂`), $\mathcal{P}_+$ is not non-expansive across
  $\Re(z) = 0$ when $\Im(z) \ne 0$, so `landweber_parameter_stability_bound` and
  `landweber_parameter_stability_bound_abs` explicitly carry `hReal₁, hReal₂`.
-/

public section

namespace Papers.arxiv_2505_14060

open scoped BigOperators
open MeasureTheory FourierTransform

section Projections

/-- Pointwise non-negativity projection `𝒫_+ z` setting `z ↦ 0` when `Re(z) < 0`
and `z ↦ z` otherwise (Section 2.3, Step 2). -/
@[expose] noncomputable def posProjPointwise (z : ℂ) : ℂ :=
  if z.re < 0 then 0 else z

/-- Unfolding lemma for `posProjPointwise`. -/
theorem posProjPointwise_def (z : ℂ) :
    posProjPointwise z = if z.re < 0 then 0 else z :=
  rfl

/-- Pointwise complementary negative projection `𝒫_- z` setting `z ↦ z` when `Re(z) < 0`
and `z ↦ 0` otherwise (Section 2.3, Theorem 2.3). -/
@[expose] noncomputable def negProjPointwise (z : ℂ) : ℂ :=
  if z.re < 0 then z else 0

/-- Unfolding lemma for `negProjPointwise`. -/
theorem negProjPointwise_def (z : ℂ) :
    negProjPointwise z = if z.re < 0 then z else 0 :=
  rfl

theorem posProjPointwise_of_re_lt_zero {z : ℂ} (hz : z.re < 0) :
    posProjPointwise z = 0 := by
  simp [posProjPointwise, hz]

theorem posProjPointwise_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    posProjPointwise z = z := by
  simp [posProjPointwise, not_lt.mpr hz]

theorem negProjPointwise_of_re_lt_zero {z : ℂ} (hz : z.re < 0) :
    negProjPointwise z = z := by
  simp [negProjPointwise, hz]

theorem negProjPointwise_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    negProjPointwise z = 0 := by
  simp [negProjPointwise, not_lt.mpr hz]

theorem posProjPointwise_re_nonneg (z : ℂ) :
    0 ≤ (posProjPointwise z).re := by
  unfold posProjPointwise
  split_ifs with h
  · simp
  · exact not_lt.mp h

theorem posProjPointwise_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    (posProjPointwise z).im = 0 := by
  unfold posProjPointwise
  split_ifs
  · simp
  · exact hz

theorem negProjPointwise_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    (negProjPointwise z).im = 0 := by
  unfold negProjPointwise
  split_ifs
  · exact hz
  · simp

@[simp]
theorem posProjPointwise_add_negProjPointwise (z : ℂ) :
    posProjPointwise z + negProjPointwise z = z := by
  unfold posProjPointwise negProjPointwise
  split_ifs <;> simp

theorem norm_posProjPointwise_le (z : ℂ) : ‖posProjPointwise z‖ ≤ ‖z‖ := by
  unfold posProjPointwise
  split_ifs
  · simp
  · exact le_rfl

theorem norm_negProjPointwise_le (z : ℂ) : ‖negProjPointwise z‖ ≤ ‖z‖ := by
  unfold negProjPointwise
  split_ifs
  · exact le_rfl
  · simp

/-- For real-valued complex numbers (`im = 0`), `posProjPointwise` is 1-Lipschitz. -/
theorem norm_posProjPointwise_sub_le_of_im_eq_zero {z₁ z₂ : ℂ}
    (h₁ : z₁.im = 0) (h₂ : z₂.im = 0) :
    ‖posProjPointwise z₁ - posProjPointwise z₂‖ ≤ ‖z₁ - z₂‖ := by
  have hz₁ : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simp [h₁])
  have hz₂ : z₂ = (z₂.re : ℂ) := Complex.ext rfl (by simp [h₂])
  unfold posProjPointwise
  rw [hz₁, hz₂]
  simp only [Complex.ofReal_re]
  split_ifs with hlt₁ hlt₂ hlt₂
  · simp
  · push Not at hlt₂
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlt₂,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    linarith
  · push Not at hlt₁
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlt₁,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  · exact le_rfl

theorem measurable_posProjPointwise : Measurable posProjPointwise :=
  Measurable.ite (measurableSet_lt Complex.measurable_re measurable_const)
    measurable_const measurable_id

theorem measurable_negProjPointwise : Measurable negProjPointwise :=
  Measurable.ite (measurableSet_lt Complex.measurable_re measurable_const)
    measurable_id measurable_const

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

theorem posProjMemLp (f : Lp ℂ 2 μ) :
    MemLp (fun x ↦ posProjPointwise (f x)) 2 μ :=
  (Lp.memLp f).of_le
    (measurable_posProjPointwise.comp_aemeasurable
      (Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ norm_posProjPointwise_le (f x))

theorem negProjMemLp (f : Lp ℂ 2 μ) :
    MemLp (fun x ↦ negProjPointwise (f x)) 2 μ :=
  (Lp.memLp f).of_le
    (measurable_negProjPointwise.comp_aemeasurable
      (Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ norm_negProjPointwise_le (f x))

/-- Non-negativity projection `𝒫_+` on `L^2(E, μ; ℂ)` defined pointwise by
`posProjPointwise` (Section 2.3, Step 2). -/
@[expose] noncomputable def posProjLp (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (posProjMemLp f).toLp (fun x ↦ posProjPointwise (f x))

/-- Unfolding lemma for `posProjLp`. -/
theorem posProjLp_def (f : Lp ℂ 2 μ) :
    posProjLp f = (posProjMemLp f).toLp (fun x ↦ posProjPointwise (f x)) :=
  rfl

/-- Complementary negative projection `𝒫_-` on `L^2(E, μ; ℂ)` defined pointwise by
`negProjPointwise` (Section 2.3, Theorem 2.3). -/
@[expose] noncomputable def negProjLp (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (negProjMemLp f).toLp (fun x ↦ negProjPointwise (f x))

/-- Unfolding lemma for `negProjLp`. -/
theorem negProjLp_def (f : Lp ℂ 2 μ) :
    negProjLp f = (negProjMemLp f).toLp (fun x ↦ negProjPointwise (f x)) :=
  rfl

theorem posProjLp_coeFn (f : Lp ℂ 2 μ) :
    (posProjLp f : E → ℂ) =ᵐ[μ] fun x ↦ posProjPointwise (f x) :=
  MemLp.coeFn_toLp (posProjMemLp f)

theorem negProjLp_coeFn (f : Lp ℂ 2 μ) :
    (negProjLp f : E → ℂ) =ᵐ[μ] fun x ↦ negProjPointwise (f x) :=
  MemLp.coeFn_toLp (negProjMemLp f)

theorem posProjLp_re_nonneg (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, 0 ≤ (posProjLp f x).re := by
  filter_upwards [posProjLp_coeFn f] with x hx
  rw [hx]
  exact posProjPointwise_re_nonneg (f x)

theorem posProjLp_im_eq_zero {f : Lp ℂ 2 μ} (hf : ∀ᵐ x ∂μ, (f x).im = 0) :
    ∀ᵐ x ∂μ, (posProjLp f x).im = 0 := by
  filter_upwards [posProjLp_coeFn f, hf] with x hx him
  rw [hx]
  exact posProjPointwise_im_eq_zero him

theorem negProjLp_im_eq_zero {f : Lp ℂ 2 μ} (hf : ∀ᵐ x ∂μ, (f x).im = 0) :
    ∀ᵐ x ∂μ, (negProjLp f x).im = 0 := by
  filter_upwards [negProjLp_coeFn f, hf] with x hx him
  rw [hx]
  exact negProjPointwise_im_eq_zero him

theorem posProjLp_eq_self_of_re_nonneg {f : Lp ℂ 2 μ} (hf : ∀ᵐ x ∂μ, 0 ≤ (f x).re) :
    posProjLp f = f := by
  refine Lp.ext ?_
  filter_upwards [posProjLp_coeFn f, hf] with x hx hre
  rw [hx, posProjPointwise_of_re_nonneg hre]

theorem negProjLp_eq_zero_of_re_nonneg {f : Lp ℂ 2 μ} (hf : ∀ᵐ x ∂μ, 0 ≤ (f x).re) :
    negProjLp f = 0 := by
  refine Lp.ext ?_
  filter_upwards [negProjLp_coeFn f, Lp.coeFn_zero ℂ 2 μ, hf] with x hx hz hre
  rw [hx, hz, Pi.zero_apply, negProjPointwise_of_re_nonneg hre]

/-- Orthogonal decomposition `𝒫_+ f + 𝒫_- f = f` in `L^2(E, μ; ℂ)`. -/
@[simp]
theorem posProjLp_add_negProjLp (f : Lp ℂ 2 μ) :
    posProjLp f + negProjLp f = f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (posProjLp f) (negProjLp f),
    posProjLp_coeFn f, negProjLp_coeFn f] with x hx1 hx2 hx3
  rw [hx1, Pi.add_apply, hx2, hx3, posProjPointwise_add_negProjPointwise]

/-- Non-expansiveness `‖𝒫_+ f₁ - 𝒫_+ f₂‖_{L^2} ≤ ‖f₁ - f₂‖_{L^2}` on real-valued `L^2`
functions. -/
theorem norm_posProjLp_sub_le_of_real {f₁ f₂ : Lp ℂ 2 μ}
    (h₁ : ∀ᵐ x ∂μ, (f₁ x).im = 0) (h₂ : ∀ᵐ x ∂μ, (f₂ x).im = 0) :
    ‖posProjLp f₁ - posProjLp f₂‖ ≤ ‖f₁ - f₂‖ := by
  have hae : ∀ᵐ x ∂μ, ‖(posProjLp f₁ - posProjLp f₂) x‖ ≤ ‖(f₁ - f₂) x‖ := by
    filter_upwards [Lp.coeFn_sub (posProjLp f₁) (posProjLp f₂),
      Lp.coeFn_sub f₁ f₂, posProjLp_coeFn f₁, posProjLp_coeFn f₂, h₁, h₂]
      with x hsub1 hsub2 hp1 hp2 him1 him2
    rw [hsub1, Pi.sub_apply, hp1, hp2, hsub2, Pi.sub_apply]
    exact norm_posProjPointwise_sub_le_of_im_eq_zero him1 him2
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (f₁ - f₂))
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae)

end Projections

section IndicatorLpAlgebra

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

@[simp]
theorem indicatorLp_zero {D : Set E} (hD : MeasurableSet D) :
    indicatorLp hD (0 : Lp ℂ 2 μ) = 0 := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn hD (0 : Lp ℂ 2 μ),
    Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2
  rw [hx1]
  by_cases hx : x ∈ D
  · simp only [Set.indicator_of_mem hx, hx2, Pi.zero_apply]
  · simp only [Set.indicator_of_notMem hx, hx2, Pi.zero_apply]

theorem indicatorLp_add {D : Set E} (hD : MeasurableSet D)
    (f g : Lp ℂ 2 μ) :
    indicatorLp hD (f + g) = indicatorLp hD f + indicatorLp hD g := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn hD (f + g),
    Lp.coeFn_add (indicatorLp hD f) (indicatorLp hD g),
    Lp.coeFn_add f g, indicatorLp_coeFn hD f, indicatorLp_coeFn hD g]
    with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx2, Pi.add_apply, hx4, hx5]
  by_cases hx : x ∈ D
  · simp only [Set.indicator_of_mem hx, hx3, Pi.add_apply]
  · simp [hx]

theorem indicatorLp_sub {D : Set E} (hD : MeasurableSet D)
    (f g : Lp ℂ 2 μ) :
    indicatorLp hD (f - g) = indicatorLp hD f - indicatorLp hD g := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn hD (f - g),
    Lp.coeFn_sub (indicatorLp hD f) (indicatorLp hD g),
    Lp.coeFn_sub f g, indicatorLp_coeFn hD f, indicatorLp_coeFn hD g]
    with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx2, Pi.sub_apply, hx4, hx5]
  by_cases hx : x ∈ D
  · simp only [Set.indicator_of_mem hx, hx3, Pi.sub_apply]
  · simp [hx]

theorem indicatorLp_smul {D : Set E} (hD : MeasurableSet D)
    (c : ℂ) (f : Lp ℂ 2 μ) :
    indicatorLp hD (c • f) = c • indicatorLp hD f := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn hD (c • f),
    Lp.coeFn_smul c (indicatorLp hD f),
    Lp.coeFn_smul c f, indicatorLp_coeFn hD f]
    with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.smul_apply, hx4]
  by_cases hx : x ∈ D
  · simp only [Set.indicator_of_mem hx, hx3, Pi.smul_apply]
  · simp [hx]

@[simp]
theorem indicatorLp_idem {D : Set E} (hD : MeasurableSet D)
    (f : Lp ℂ 2 μ) :
    indicatorLp hD (indicatorLp hD f) = indicatorLp hD f := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn hD (indicatorLp hD f),
    indicatorLp_coeFn hD f] with x hx1 hx2
  rw [hx1]
  by_cases hx : x ∈ D
  · simp [hx, hx2]
  · rw [hx2]
    simp [hx]

end IndicatorLpAlgebra

section LandweberIteration

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lp_fourier_sub (x y : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (x - y) = 𝓕 x - 𝓕 y :=
  (Lp.fourierTransformₗᵢ E ℂ).map_sub x y

private theorem lp_fourier_zero :
    𝓕 (0 : Lp ℂ 2 (volume : Measure E)) = 0 :=
  (Lp.fourierTransformₗᵢ E ℂ).map_zero

/-- Single unprojected modified Landweber update `f^{(k+1)}` defined in the Fourier domain by
`ℱ(f^{(k+1)}) = τ ℱ(f̄_{nb}) + (1 - τ χ_D) ℱ(f̃^{(k)})` (Section 2.3, Step 2). -/
@[expose] noncomputable def landweberRawNext {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb f_tilde : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  𝓕⁻ ((tau : ℂ) • 𝓕 f_nb + 𝓕 f_tilde - (tau : ℂ) • indicatorLp hD (𝓕 f_tilde))

/-- Unfolding lemma for `landweberRawNext`. -/
theorem landweberRawNext_def {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb f_tilde : Lp ℂ 2 (volume : Measure E)) :
    landweberRawNext hD tau f_nb f_tilde =
      𝓕⁻ ((tau : ℂ) • 𝓕 f_nb + 𝓕 f_tilde - (tau : ℂ) • indicatorLp hD (𝓕 f_tilde)) :=
  rfl

@[simp]
theorem fourier_landweberRawNext {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb f_tilde : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (landweberRawNext hD tau f_nb f_tilde) =
      (tau : ℂ) • 𝓕 f_nb + 𝓕 f_tilde - (tau : ℂ) • indicatorLp hD (𝓕 f_tilde) :=
  (Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply _

/-- Projected Landweber iterate `f̃^{(k)}` initialized at `f̃^{(0)} = 0`
(Section 2.3, Steps 1–2). -/
@[expose] noncomputable def landweberProjectedIter {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb : Lp ℂ 2 (volume : Measure E)) : ℕ → Lp ℂ 2 (volume : Measure E)
  | 0 => 0
  | k + 1 => posProjLp (landweberRawNext hD tau f_nb (landweberProjectedIter hD tau f_nb k))

/-- Unprojected Landweber iterate `f^{(k+1)}` at step `k + 1` (Section 2.3, Step 2). -/
@[expose] noncomputable def landweberRawIter {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb : Lp ℂ 2 (volume : Measure E)) (k : ℕ) : Lp ℂ 2 (volume : Measure E) :=
  landweberRawNext hD tau f_nb (landweberProjectedIter hD tau f_nb k)

/-- Unfolding lemma for `landweberRawIter`. -/
theorem landweberRawIter_def {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb : Lp ℂ 2 (volume : Measure E)) (k : ℕ) :
    landweberRawIter hD tau f_nb k =
      landweberRawNext hD tau f_nb (landweberProjectedIter hD tau f_nb k) :=
  rfl

/-- Rejected negative component `f̃̃^{(k+1)} = 𝒫_- f^{(k+1)}` at step `k + 1`
(Section 2.3, Theorem 2.3). -/
@[expose] noncomputable def landweberNegIter {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb : Lp ℂ 2 (volume : Measure E)) (k : ℕ) : Lp ℂ 2 (volume : Measure E) :=
  negProjLp (landweberRawIter hD tau f_nb k)

/-- Unfolding lemma for `landweberNegIter`. -/
theorem landweberNegIter_def {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb : Lp ℂ 2 (volume : Measure E)) (k : ℕ) :
    landweberNegIter hD tau f_nb k = negProjLp (landweberRawIter hD tau f_nb k) :=
  rfl

@[simp]
theorem landweberProjectedIter_zero {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb : Lp ℂ 2 (volume : Measure E)) :
    landweberProjectedIter hD tau f_nb 0 = 0 :=
  rfl

@[simp]
theorem landweberProjectedIter_succ {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb : Lp ℂ 2 (volume : Measure E)) (k : ℕ) :
    landweberProjectedIter hD tau f_nb (k + 1) =
      posProjLp (landweberRawIter hD tau f_nb k) :=
  rfl

theorem landweberProjectedIter_succ_add_negIter {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb : Lp ℂ 2 (volume : Measure E)) (k : ℕ) :
    landweberProjectedIter hD tau f_nb (k + 1) + landweberNegIter hD tau f_nb k =
      landweberRawIter hD tau f_nb k :=
  posProjLp_add_negProjLp _

/-- Spectral increment identity when `f̄_{nb}` is bandlimited to `D`:
`ℱ(f^{(k+1)}) - ℱ(f̃^{(k)}) = τ · 1_D · (ℱ(f̄_{nb}) - ℱ(f̃^{(k)}))`. -/
theorem fourier_landweberRawIter_sub_projected {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    {f_nb : Lp ℂ 2 (volume : Measure E)} (hBand : indicatorLp hD (𝓕 f_nb) = 𝓕 f_nb)
    (k : ℕ) :
    𝓕 (landweberRawIter hD tau f_nb k) - 𝓕 (landweberProjectedIter hD tau f_nb k) =
      (tau : ℂ) • indicatorLp hD (𝓕 f_nb - 𝓕 (landweberProjectedIter hD tau f_nb k)) := by
  rw [landweberRawIter, fourier_landweberRawNext, indicatorLp_sub, hBand, smul_sub]
  abel

/-- **Theorem 2.3 (`landweber_stopping_residual_bound`, `th:convergence`)**:
For `τ ≥ 0`, bandlimited data `1_D · ℱ(f̄_{nb}) = ℱ(f̄_{nb})`, and any step `k` satisfying the
stopping criterion `‖f̃^{(k+1)} - f̃^{(k)}‖_{L^2(E)} ≤ δ`,
`|τ ‖ℱ(f̄_{nb}) - ℱ(f̃^{(k)})‖_{L^2(D)} - ‖ℱ(𝒫_- f^{(k+1)})‖_{L^2(E)}| ≤ δ`. -/
theorem landweber_stopping_residual_bound {D : Set E} (hD : MeasurableSet D)
    {tau delta : ℝ} (htau : 0 ≤ tau)
    {f_nb : Lp ℂ 2 (volume : Measure E)} (hBand : indicatorLp hD (𝓕 f_nb) = 𝓕 f_nb)
    {k : ℕ}
    (hStop : ‖landweberProjectedIter hD tau f_nb (k + 1) -
      landweberProjectedIter hD tau f_nb k‖ ≤ delta) :
    |tau * ‖indicatorLp hD (𝓕 f_nb - 𝓕 (landweberProjectedIter hD tau f_nb k))‖ -
      ‖𝓕 (landweberNegIter hD tau f_nb k)‖| ≤ delta := by
  have hdiff : landweberProjectedIter hD tau f_nb (k + 1) - landweberProjectedIter hD tau f_nb k =
      (landweberRawIter hD tau f_nb k - landweberProjectedIter hD tau f_nb k) -
        landweberNegIter hD tau f_nb k := by
    rw [← landweberProjectedIter_succ_add_negIter hD tau f_nb k]
    abel
  have hnorm_inc :
      ‖𝓕 (landweberRawIter hD tau f_nb k) - 𝓕 (landweberProjectedIter hD tau f_nb k)‖ =
        tau * ‖indicatorLp hD (𝓕 f_nb - 𝓕 (landweberProjectedIter hD tau f_nb k))‖ := by
    rw [fourier_landweberRawIter_sub_projected hD tau hBand k, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg htau]
  calc
    |tau * ‖indicatorLp hD (𝓕 f_nb - 𝓕 (landweberProjectedIter hD tau f_nb k))‖ -
        ‖𝓕 (landweberNegIter hD tau f_nb k)‖|
      = |‖𝓕 (landweberRawIter hD tau f_nb k) - 𝓕 (landweberProjectedIter hD tau f_nb k)‖ -
          ‖𝓕 (landweberNegIter hD tau f_nb k)‖| := by
        rw [hnorm_inc]
    _ ≤ ‖(𝓕 (landweberRawIter hD tau f_nb k) - 𝓕 (landweberProjectedIter hD tau f_nb k)) -
          𝓕 (landweberNegIter hD tau f_nb k)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖𝓕 ((landweberRawIter hD tau f_nb k - landweberProjectedIter hD tau f_nb k) -
          landweberNegIter hD tau f_nb k)‖ := by
        rw [lp_fourier_sub, lp_fourier_sub]
    _ = ‖landweberProjectedIter hD tau f_nb (k + 1) - landweberProjectedIter hD tau f_nb k‖ := by
        rw [← hdiff, Lp.norm_fourier_eq]
    _ ≤ delta := hStop

private theorem indicatorLp_fourier_rawIter_eq {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    (f_nb : Lp ℂ 2 (volume : Measure E)) (k : ℕ) :
    indicatorLp hD (𝓕 (landweberRawIter hD tau f_nb k)) =
      (tau : ℂ) • indicatorLp hD (𝓕 f_nb) +
        ((1 - tau : ℝ) : ℂ) • indicatorLp hD (𝓕 (landweberProjectedIter hD tau f_nb k)) := by
  rw [landweberRawIter, fourier_landweberRawNext, indicatorLp_sub, indicatorLp_add,
    indicatorLp_smul, indicatorLp_smul, indicatorLp_idem, Complex.ofReal_sub,
    Complex.ofReal_one, sub_smul, one_smul]
  abel

private theorem norm_indicatorLp_fourier_rawIter_sub_succ_le {D : Set E} (hD : MeasurableSet D)
    (tau : ℝ) (f_nb₁ f_nb₂ : Lp ℂ 2 (volume : Measure E)) (k : ℕ) :
    ‖indicatorLp hD
      (𝓕 (landweberRawIter hD tau f_nb₂ (k + 1)) - 𝓕 (landweberRawIter hD tau f_nb₁ (k + 1)))‖ ≤
      |tau| * ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
        |1 - tau| *
          ‖indicatorLp hD
            (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k))‖ +
        |1 - tau| *
          ‖indicatorLp hD
            (𝓕 (landweberNegIter hD tau f_nb₂ k) - 𝓕 (landweberNegIter hD tau f_nb₁ k))‖ := by
  have hsplit : indicatorLp hD
      (𝓕 (landweberRawIter hD tau f_nb₂ (k + 1)) - 𝓕 (landweberRawIter hD tau f_nb₁ (k + 1))) =
      (tau : ℂ) • indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁) +
        ((1 - tau : ℝ) : ℂ) •
          indicatorLp hD (𝓕 (landweberProjectedIter hD tau f_nb₂ (k + 1)) -
            𝓕 (landweberProjectedIter hD tau f_nb₁ (k + 1))) := by
    rw [indicatorLp_sub, indicatorLp_fourier_rawIter_eq, indicatorLp_fourier_rawIter_eq,
      indicatorLp_sub, indicatorLp_sub, smul_sub, smul_sub]
    abel
  have hproj_decomp :
      indicatorLp hD (𝓕 (landweberProjectedIter hD tau f_nb₂ (k + 1)) -
        𝓕 (landweberProjectedIter hD tau f_nb₁ (k + 1))) =
      indicatorLp hD (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k)) -
        indicatorLp hD
          (𝓕 (landweberNegIter hD tau f_nb₂ k) - 𝓕 (landweberNegIter hD tau f_nb₁ k)) := by
    have h2 : landweberProjectedIter hD tau f_nb₂ (k + 1) =
        landweberRawIter hD tau f_nb₂ k - landweberNegIter hD tau f_nb₂ k :=
      eq_sub_of_add_eq (landweberProjectedIter_succ_add_negIter hD tau f_nb₂ k)
    have h1 : landweberProjectedIter hD tau f_nb₁ (k + 1) =
        landweberRawIter hD tau f_nb₁ k - landweberNegIter hD tau f_nb₁ k :=
      eq_sub_of_add_eq (landweberProjectedIter_succ_add_negIter hD tau f_nb₁ k)
    have hinner :
        𝓕 (landweberRawIter hD tau f_nb₂ k - landweberNegIter hD tau f_nb₂ k) -
          𝓕 (landweberRawIter hD tau f_nb₁ k - landweberNegIter hD tau f_nb₁ k) =
        (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k)) -
          (𝓕 (landweberNegIter hD tau f_nb₂ k) - 𝓕 (landweberNegIter hD tau f_nb₁ k)) := by
      rw [lp_fourier_sub, lp_fourier_sub]
      abel
    rw [h2, h1, hinner, indicatorLp_sub]
  calc
    ‖indicatorLp hD
        (𝓕 (landweberRawIter hD tau f_nb₂ (k + 1)) -
          𝓕 (landweberRawIter hD tau f_nb₁ (k + 1)))‖
      ≤ ‖(tau : ℂ) • indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
          ‖((1 - tau : ℝ) : ℂ) •
            indicatorLp hD (𝓕 (landweberProjectedIter hD tau f_nb₂ (k + 1)) -
              𝓕 (landweberProjectedIter hD tau f_nb₁ (k + 1)))‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ = |tau| * ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
          |1 - tau| *
            ‖indicatorLp hD (𝓕 (landweberProjectedIter hD tau f_nb₂ (k + 1)) -
              𝓕 (landweberProjectedIter hD tau f_nb₁ (k + 1)))‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |tau| * ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
          |1 - tau| *
            (‖indicatorLp hD
              (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k))‖ +
             ‖indicatorLp hD
              (𝓕 (landweberNegIter hD tau f_nb₂ k) - 𝓕 (landweberNegIter hD tau f_nb₁ k))‖) := by
        rw [hproj_decomp]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)) _
    _ = |tau| * ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
          |1 - tau| *
            ‖indicatorLp hD
              (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k))‖ +
          |1 - tau| *
            ‖indicatorLp hD
              (𝓕 (landweberNegIter hD tau f_nb₂ k) - 𝓕 (landweberNegIter hD tau f_nb₁ k))‖ := by
        ring

private theorem norm_indicatorLp_fourier_rawIter_sub_bound {D : Set E} (hD : MeasurableSet D)
    (tau : ℝ) (f_nb₁ f_nb₂ : Lp ℂ 2 (volume : Measure E)) (k : ℕ) :
    ‖indicatorLp hD
      (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k))‖ ≤
      (|tau| * ∑ l ∈ Finset.range (k + 1), |1 - tau| ^ l) *
        ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
      ∑ l ∈ Finset.range k, |1 - tau| ^ (l + 1) *
        ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ (k - 1 - l)) -
          𝓕 (landweberNegIter hD tau f_nb₁ (k - 1 - l)))‖ := by
  induction k with
  | zero =>
    have h0 : indicatorLp hD
        (𝓕 (landweberRawIter hD tau f_nb₂ 0) - 𝓕 (landweberRawIter hD tau f_nb₁ 0)) =
        (tau : ℂ) • indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁) := by
      simp only [indicatorLp_sub, indicatorLp_fourier_rawIter_eq,
        landweberProjectedIter_zero, lp_fourier_zero,
        indicatorLp_zero, smul_zero, add_zero, smul_sub]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      Finset.range_zero, Finset.sum_empty, add_zero]
    rw [h0, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  | succ k ih =>
    have hstep := norm_indicatorLp_fourier_rawIter_sub_succ_le hD tau f_nb₁ f_nb₂ k
    have hgeom : (|tau| * ∑ l ∈ Finset.range (k + 2), |1 - tau| ^ l) =
        |tau| + |1 - tau| * (|tau| * ∑ l ∈ Finset.range (k + 1), |1 - tau| ^ l) := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, ← Finset.mul_sum]
      have hshift : ∑ x ∈ Finset.range (k + 1), |1 - tau| ^ (x + 1) =
          |1 - tau| * ∑ x ∈ Finset.range (k + 1), |1 - tau| ^ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hshift]
      ring
    have hneg_sum :
        ∑ l ∈ Finset.range (k + 1), |1 - tau| ^ (l + 1) *
          ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ (k + 1 - 1 - l)) -
            𝓕 (landweberNegIter hD tau f_nb₁ (k + 1 - 1 - l)))‖ =
        |1 - tau| * ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ k) -
            𝓕 (landweberNegIter hD tau f_nb₁ k))‖ +
          |1 - tau| * ∑ l ∈ Finset.range k, |1 - tau| ^ (l + 1) *
            ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ (k - 1 - l)) -
              𝓕 (landweberNegIter hD tau f_nb₁ (k - 1 - l)))‖ := by
      rw [Finset.sum_range_succ' (fun l ↦ |1 - tau| ^ (l + 1) *
        ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ (k + 1 - 1 - l)) -
          𝓕 (landweberNegIter hD tau f_nb₁ (k + 1 - 1 - l)))‖)]
      simp only [Nat.sub_zero, zero_add, pow_one, Nat.succ_sub_succ_eq_sub,
        ← Nat.sub_sub, Nat.sub_right_comm]
      rw [add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    calc
      ‖indicatorLp hD
          (𝓕 (landweberRawIter hD tau f_nb₂ (k + 1)) -
            𝓕 (landweberRawIter hD tau f_nb₁ (k + 1)))‖
        ≤ |tau| * ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
            |1 - tau| *
              ‖indicatorLp hD
                (𝓕 (landweberRawIter hD tau f_nb₂ k) -
                  𝓕 (landweberRawIter hD tau f_nb₁ k))‖ +
            |1 - tau| *
              ‖indicatorLp hD
                (𝓕 (landweberNegIter hD tau f_nb₂ k) -
                  𝓕 (landweberNegIter hD tau f_nb₁ k))‖ := hstep
      _ ≤ |tau| * ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
            |1 - tau| *
              ((|tau| * ∑ l ∈ Finset.range (k + 1), |1 - tau| ^ l) *
                ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
              ∑ l ∈ Finset.range k, |1 - tau| ^ (l + 1) *
                ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ (k - 1 - l)) -
                  𝓕 (landweberNegIter hD tau f_nb₁ (k - 1 - l)))‖) +
            |1 - tau| *
              ‖indicatorLp hD
                (𝓕 (landweberNegIter hD tau f_nb₂ k) -
                  𝓕 (landweberNegIter hD tau f_nb₁ k))‖ := by
          gcongr
      _ = (|tau| * ∑ l ∈ Finset.range (k + 2), |1 - tau| ^ l) *
            ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
          ∑ l ∈ Finset.range (k + 1), |1 - tau| ^ (l + 1) *
            ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ (k + 1 - 1 - l)) -
              𝓕 (landweberNegIter hD tau f_nb₁ (k + 1 - 1 - l)))‖ := by
          rw [hgeom, hneg_sum]
          ring

/-- **Proposition 2.4 (`landweber_parameter_stability_bound_abs`, general `τ ∈ ℝ`)**:
For any `τ ∈ ℝ` and real-valued unprojected iterates `f_{β₁}^{(k+1)}, f_{β₂}^{(k+1)}`,
`‖f̃_{β₂}^{(k+1)} - f̃_{β₁}^{(k+1)}‖_{L^2(E)}` is bounded in terms of the out-of-band spectral
difference on `E \ D`, the in-band interpolant difference on `D`, and the historical negative
projection differences on `D`. -/
theorem landweber_parameter_stability_bound_abs {D : Set E} (hD : MeasurableSet D) (tau : ℝ)
    {f_nb₁ f_nb₂ : Lp ℂ 2 (volume : Measure E)} {k : ℕ}
    (hReal₁ : ∀ᵐ x ∂volume, (landweberRawIter hD tau f_nb₁ k x).im = 0)
    (hReal₂ : ∀ᵐ x ∂volume, (landweberRawIter hD tau f_nb₂ k x).im = 0) :
    ‖landweberProjectedIter hD tau f_nb₂ (k + 1) - landweberProjectedIter hD tau f_nb₁ (k + 1)‖ ≤
      ‖indicatorLp hD.compl
        (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k))‖ +
      (|tau| * ∑ l ∈ Finset.range (k + 1), |1 - tau| ^ l) *
        ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
      ∑ l ∈ Finset.range k, |1 - tau| ^ (l + 1) *
        ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ (k - 1 - l)) -
          𝓕 (landweberNegIter hD tau f_nb₁ (k - 1 - l)))‖ := by
  have hraw_diff :
      ‖landweberRawIter hD tau f_nb₂ k - landweberRawIter hD tau f_nb₁ k‖ =
        ‖𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k)‖ := by
    rw [← Lp.norm_fourier_eq (landweberRawIter hD tau f_nb₂ k - landweberRawIter hD tau f_nb₁ k),
      lp_fourier_sub]
  calc
    ‖landweberProjectedIter hD tau f_nb₂ (k + 1) - landweberProjectedIter hD tau f_nb₁ (k + 1)‖
      ≤ ‖landweberRawIter hD tau f_nb₂ k - landweberRawIter hD tau f_nb₁ k‖ :=
        norm_posProjLp_sub_le_of_real hReal₂ hReal₁
    _ = ‖𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k)‖ := hraw_diff
    _ ≤ ‖indicatorLp hD
          (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k))‖ +
        ‖indicatorLp hD.compl
          (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k))‖ :=
        norm_le_norm_indicatorLp_add_compl hD _
    _ ≤ ‖indicatorLp hD.compl
          (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k))‖ +
        (|tau| * ∑ l ∈ Finset.range (k + 1), |1 - tau| ^ l) *
          ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
        ∑ l ∈ Finset.range k, |1 - tau| ^ (l + 1) *
          ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ (k - 1 - l)) -
            𝓕 (landweberNegIter hD tau f_nb₁ (k - 1 - l)))‖ := by
        have hb := norm_indicatorLp_fourier_rawIter_sub_bound hD tau f_nb₁ f_nb₂ k
        linarith

private theorem mul_sum_range_one_sub_pow (tau : ℝ) (m : ℕ) :
    tau * ∑ l ∈ Finset.range m, (1 - tau) ^ l = 1 - (1 - tau) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **Proposition 2.4 (`landweber_parameter_stability_bound`, `prop land`)**:
For `0 ≤ τ ≤ 1` and real-valued unprojected iterates `f_{β₁}^{(k+1)}, f_{β₂}^{(k+1)}`,
`‖f̃_{β₂}^{(k+1)} - f̃_{β₁}^{(k+1)}‖_{L^2(E)} ≤ ‖ℱ f_{β₂}^{(k+1)} - ℱ f_{β₁}^{(k+1)}‖_{L^2(E \ D)}
+ (1 - (1 - τ)^{k+1}) ‖ℱ f̄_{nb,β₂} - ℱ f̄_{nb,β₁}‖_{L^2(D)}
+ ∑_{l=0}^{k-1} (1 - τ)^{l+1} ‖ℱ f̃̃_{β₂}^{(k-l)} - ℱ f̃̃_{β₁}^{(k-l)}‖_{L^2(D)}`. -/
theorem landweber_parameter_stability_bound {D : Set E} (hD : MeasurableSet D)
    {tau : ℝ} (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1)
    {f_nb₁ f_nb₂ : Lp ℂ 2 (volume : Measure E)} {k : ℕ}
    (hReal₁ : ∀ᵐ x ∂volume, (landweberRawIter hD tau f_nb₁ k x).im = 0)
    (hReal₂ : ∀ᵐ x ∂volume, (landweberRawIter hD tau f_nb₂ k x).im = 0) :
    ‖landweberProjectedIter hD tau f_nb₂ (k + 1) - landweberProjectedIter hD tau f_nb₁ (k + 1)‖ ≤
      ‖indicatorLp hD.compl
        (𝓕 (landweberRawIter hD tau f_nb₂ k) - 𝓕 (landweberRawIter hD tau f_nb₁ k))‖ +
      (1 - (1 - tau) ^ (k + 1)) * ‖indicatorLp hD (𝓕 f_nb₂ - 𝓕 f_nb₁)‖ +
      ∑ l ∈ Finset.range k, (1 - tau) ^ (l + 1) *
        ‖indicatorLp hD (𝓕 (landweberNegIter hD tau f_nb₂ (k - 1 - l)) -
          𝓕 (landweberNegIter hD tau f_nb₁ (k - 1 - l)))‖ := by
  have habs_tau : |tau| = tau := abs_of_nonneg htau0
  have habs_one_sub : |1 - tau| = 1 - tau := abs_of_nonneg (sub_nonneg.mpr htau1)
  have hmain := landweber_parameter_stability_bound_abs hD tau hReal₁ hReal₂
  simpa only [habs_tau, habs_one_sub, mul_sum_range_one_sub_pow] using hmain

/-- The noisy bandlimited approximation `f̄_{nb} = ℱ⁻¹(1_D · P)` automatically satisfies the
spectral bandlimitedness hypothesis `1_D · ℱ(f̄_{nb}) = ℱ(f̄_{nb})` of Theorem 2.3. -/
theorem fourier_bandlimited_of_invFourier_indicator {D : Set E} (hD : MeasurableSet D)
    (P : Lp ℂ 2 (volume : Measure E)) :
    indicatorLp hD (𝓕 (𝓕⁻ (indicatorLp hD P))) = 𝓕 (𝓕⁻ (indicatorLp hD P)) := by
  have hinv : 𝓕 (𝓕⁻ (indicatorLp hD P)) = indicatorLp hD P :=
    (Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply (indicatorLp hD P)
  rw [hinv, indicatorLp_idem]

end LandweberIteration

section ErrataCounterexamples

open MeasureTheory FourierTransform

private theorem norm_posProjLp_le (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖posProjLp f‖ ≤ ‖f‖ := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), ‖(posProjLp f) x‖ ≤ ‖f x‖ := by
    filter_upwards [posProjLp_coeFn f] with x hx
    rw [hx]
    exact norm_posProjPointwise_le (f x)
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae)

private theorem norm_negProjLp_le (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖negProjLp f‖ ≤ ‖f‖ := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), ‖(negProjLp f) x‖ ≤ ‖f x‖ := by
    filter_upwards [negProjLp_coeFn f] with x hx
    rw [hx]
    exact norm_negProjPointwise_le (f x)
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae)

/-- **Counterexample for Theorem 2.3 (`ArXive.tex:397`)**:
Without the relaxation factor `τ` in front of `‖ℱ f̄_{nb} - ℱ f̃^{(k)}‖_{L^2(D)}`, Theorem 2.3
fails on `E = ℝ`, compact `D = [0, 1]`, `τ = 1/4 ∈ (0, 2)`, `k = 0`, `δ = 1 > 0`, and
bandlimited `f̄_{nb} = ℱ⁻¹(4 · 1_{[0, 1]})`: the stopping criterion
`‖f̃^{(1)} - f̃^{(0)}‖_{L^2} ≤ 1` holds, yet
`|‖ℱ f̄_{nb} - ℱ f̃^{(0)}‖_{L^2(D)} - ‖ℱ 𝒫_- f^{(1)}‖_{L^2(ℝ)}| ≥ 3 > 1`. -/
theorem erratum_th_convergence_unscaled_counterexample :
    let D : Set ℝ := Set.Icc (0 : ℝ) 1
    let hD : MeasurableSet D := measurableSet_Icc
    let P : Lp ℂ 2 (volume : Measure ℝ) :=
      (memLp_indicator_const (μ := (volume : Measure ℝ)) 2
        (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)).nullMeasurableSet
        (4 : ℂ) (Or.inr (by simp))).toLp _
    let f_nb : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ P
    let tau : ℝ := 1 / 4
    let delta : ℝ := 1
    (0 < tau ∧ tau < 2) ∧
    0 < delta ∧
    indicatorLp hD (𝓕 f_nb) = 𝓕 f_nb ∧
    ‖landweberProjectedIter hD tau f_nb 1 - landweberProjectedIter hD tau f_nb 0‖ ≤ delta ∧
    ¬ (|‖indicatorLp hD (𝓕 f_nb - 𝓕 (landweberProjectedIter hD tau f_nb 0))‖ -
        ‖𝓕 (landweberNegIter hD tau f_nb 0)‖| ≤ delta) := by
  intro D hD P f_nb tau delta
  have hP_eq : indicatorLp hD P = P := by
    refine Lp.ext ?_
    filter_upwards [indicatorLp_coeFn hD P,
      MemLp.coeFn_toLp (memLp_indicator_const (μ := (volume : Measure ℝ)) 2
        (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)).nullMeasurableSet
        (4 : ℂ) (Or.inr (by simp)))] with x hx1 hx2
    rw [hx1]
    by_cases hx : x ∈ D <;> simp [P, D, hx, hx2]
  have hF_fnb : 𝓕 f_nb = P := (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply P
  have hBand : indicatorLp hD (𝓕 f_nb) = 𝓕 f_nb := by
    rw [hF_fnb, hP_eq]
  have hP_norm : ‖P‖ = 4 := by
    rw [Lp.norm_toLp, eLpNorm_indicator_const
      (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)).nullMeasurableSet
      (by norm_num) (by norm_num)]
    simp [Real.volume_Icc]
  have hraw0_norm : ‖landweberRawIter hD tau f_nb 0‖ = 1 := by
    rw [← Lp.norm_fourier_eq, landweberRawIter, fourier_landweberRawNext,
      landweberProjectedIter_zero, lp_fourier_zero (E := ℝ),
      indicatorLp_zero, smul_zero, add_zero, sub_zero, hF_fnb, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, hP_norm]
    norm_num [tau]
  have hStop : ‖landweberProjectedIter hD tau f_nb 1 - landweberProjectedIter hD tau f_nb 0‖ ≤
      delta := by
    rw [landweberProjectedIter_zero, sub_zero, landweberProjectedIter_succ]
    exact (norm_posProjLp_le _).trans (by linarith)
  have hNeg_le : ‖𝓕 (landweberNegIter hD tau f_nb 0)‖ ≤ 1 := by
    rw [Lp.norm_fourier_eq]
    exact (norm_negProjLp_le _).trans (by linarith)
  have hTerm1 :
      ‖indicatorLp hD (𝓕 f_nb - 𝓕 (landweberProjectedIter hD tau f_nb 0))‖ = 4 := by
    rw [landweberProjectedIter_zero, lp_fourier_zero (E := ℝ), sub_zero,
      hBand, hF_fnb, hP_norm]
  refine ⟨⟨by norm_num [tau], by norm_num [tau]⟩, by norm_num [delta], hBand, hStop, ?_⟩
  rw [hTerm1]
  have hge : (3 : ℝ) ≤ |4 - ‖𝓕 (landweberNegIter hD tau f_nb 0)‖| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  linarith

/-- **Sign of `(1 - τ)^{l+1}` for `τ ∈ (1, 2)` in Proposition 2.4 (`ArXive.tex:411-418`)**:
Exhibits that for `τ ∈ (1, 2)` (within the Step 2 range `τ ∈ (0, 2)`), the un-absoluted
coefficient `(1 - τ)^{l+1}` at `l = 0` is strictly negative (`1 - τ < 0`), whereas applying the
triangle inequality to the iterative recurrence yields `|1 - τ|^{l+1} > 0`. -/
theorem erratum_prop_land_coeff_neg {tau : ℝ} (htau1 : 1 < tau) (htau2 : tau < 2) :
    (0 < tau ∧ tau < 2) ∧ (1 - tau) ^ (0 + 1) < 0 := by
  refine ⟨⟨by linarith, htau2⟩, ?_⟩
  simp only [zero_add, pow_one]
  linarith

end ErrataCounterexamples

end Papers.arxiv_2505_14060
