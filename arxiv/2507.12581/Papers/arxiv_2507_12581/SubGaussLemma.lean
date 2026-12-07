module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juraj Bodik, Yaxuan Huang, Bin Yu,
   "Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects",
   arXiv:2507.12581 (v2), https://arxiv.org/abs/2507.12581. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12581.GaussianOptimality

/-!
# Bivariate Gaussian Sum Quantile Bounds (`lemma_subGauss`)

Formalization of Lemma `lemma_subGauss` (`eq43576`, `sections/Theorem_general_rho.tex:85-160`) in
all valid regimes ($r = 0$, $r \ge 0$ with ordered quantiles, and swapped weight under reversed
quantile ordering), together with the bivariate correlated Gaussian pair construction
`corrGaussianPair` used both here and in `Papers.arxiv_2507_12581.GaussianCounterexamples`.

## Main declarations

* `Papers.arxiv_2507_12581.lemma_subGauss_zero_corr`,
  `Papers.arxiv_2507_12581.lemma_subGauss_nonneg_ordered`,
  `Papers.arxiv_2507_12581.lemma_subGauss_nonneg_swapped`: valid regimes of the bivariate
  Gaussian sum quantile inequality.
* `Papers.arxiv_2507_12581.corrGaussianPair`,
  `Papers.arxiv_2507_12581.isGaussian_corrGaussianPair`,
  `Papers.arxiv_2507_12581.corrGaussianPair_moments`: parameterized centered bivariate Gaussian
  distribution with prescribed marginal standard deviations and Pearson correlation.

## Source correspondence

* `lemma_subGauss`, `eq43576` (`sections/Theorem_general_rho.tex:85-160`):
  `lemma_subGauss_zero_corr`, `lemma_subGauss_nonneg_ordered`, `lemma_subGauss_nonneg_swapped`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2507_12581

/-! ### 1. Bivariate Gaussian Sum Quantile Inequalities -/

section SubGaussLemma

private lemma measureReal_le_eq_cdf_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ} (hZ : AEMeasurable Z P) (hv : 0 < v)
    (hmap : P.map Z = gaussianReal 0 v.toNNReal) (q : ℝ) :
    P.real {ω | Z ω ≤ q} = cdf (gaussianReal 0 1) (q / √v) := by
  have hpre : {ω | Z ω ≤ q} = Z ⁻¹' Set.Iic q := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hZ measurableSet_Iic, hmap,
    gaussianReal_measureReal_Iic 0 (pos_iff_ne_zero.mp (Real.toNNReal_pos.mpr hv)),
    Real.coe_toNNReal _ hv.le, sub_zero]

private lemma centered_gaussian_pair_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    [IsGaussian (P.map (fun ω ↦ (X ω, Y ω)))]
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0) :
    P.map X = gaussianReal 0 Var[X; P].toNNReal ∧
      P.map Y = gaussianReal 0 Var[Y; P].toNNReal ∧
      P.map (fun ω ↦ X ω + Y ω) = gaussianReal 0 Var[fun ω ↦ X ω + Y ω; P].toNNReal ∧
      MemLp X 2 P ∧ MemLp Y 2 P := by
  set μ := P.map (fun ω ↦ (X ω, Y ω))
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hX_lp := (memLp_map_measure_iff measurable_fst.aestronglyMeasurable hXY).mp hfst_lp
  have hY_lp := (memLp_map_measure_iff measurable_snd.aestronglyMeasurable hXY).mp hsnd_lp
  have hm_fst : ∫ p, p.1 ∂μ = 0 := by
    rw [integral_map hXY measurable_fst.aestronglyMeasurable]; exact hmX
  have hm_snd : ∫ p, p.2 ∂μ = 0 := by
    rw [integral_map hXY measurable_snd.aestronglyMeasurable]; exact hmY
  have hmapX : P.map X = gaussianReal 0 Var[X; P].toNNReal := by
    have h1 := IsGaussian.map_eq_gaussianReal (μ := μ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
    change μ.map Prod.fst = gaussianReal (∫ p, p.1 ∂μ) Var[Prod.fst; μ].toNNReal at h1
    rwa [measurable_fst.aemeasurable.map_map_of_aemeasurable hXY, hm_fst,
      variance_map measurable_fst.aemeasurable hXY] at h1
  have hmapY : P.map Y = gaussianReal 0 Var[Y; P].toNNReal := by
    have h1 := IsGaussian.map_eq_gaussianReal (μ := μ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
    change μ.map Prod.snd = gaussianReal (∫ p, p.2 ∂μ) Var[Prod.snd; μ].toNNReal at h1
    rwa [measurable_snd.aemeasurable.map_map_of_aemeasurable hXY, hm_snd,
      variance_map measurable_snd.aemeasurable hXY] at h1
  let L_sum : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hmapSum : P.map (fun ω ↦ X ω + Y ω) =
      gaussianReal 0 Var[fun ω ↦ X ω + Y ω; P].toNNReal := by
    have h1 := IsGaussian.map_eq_gaussianReal (μ := μ) L_sum
    have hm_sum : ∫ p, L_sum p ∂μ = 0 := by
      change ∫ p, (p.1 + p.2) ∂μ = 0
      rw [integral_add (hfst_lp.integrable one_le_two) (hsnd_lp.integrable one_le_two),
        hm_fst, hm_snd, add_zero]
    have hv_sum : Var[L_sum; μ] = Var[fun ω ↦ X ω + Y ω; P] := by
      rw [variance_map L_sum.measurable.aemeasurable hXY]; rfl
    rwa [hm_sum, hv_sum, L_sum.measurable.aemeasurable.map_map_of_aemeasurable hXY] at h1
  exact ⟨hmapX, hmapY, hmapSum, hX_lp, hY_lp⟩

private lemma lemma_subGauss_core {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    [IsGaussian (P.map (fun ω ↦ (X ω, Y ω)))]
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0)
    (hVX : 0 < Var[X; P]) (hVY : 0 < Var[Y; P]) (hr : 0 ≤ pearsonCorr X Y P)
    {qX qY : ℝ} (hor : pearsonCorr X Y P = 0 ∨ P.real {ω | X ω ≤ qX} ≤ P.real {ω | Y ω ≤ qY}) :
    let r := pearsonCorr X Y P
    let w := (1 - r ^ 2) * Var[Y; P] / Var[fun ω ↦ X ω + Y ω; P]
    (1 - w) * P.real {ω | X ω ≤ qX} + w * P.real {ω | Y ω ≤ qY} ≤
      P.real {ω | X ω + Y ω ≤ √(qX ^ 2 + qY ^ 2 + 2 * r * qX * qY)} := by
  have : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, Y ω))) := inferInstance
  have : IsProbabilityMeasure P := ⟨by
    have h := measure_univ (μ := P.map (fun ω ↦ (X ω, Y ω)))
    rwa [Measure.map_apply_of_aemeasurable (hX.prodMk hY) .univ, Set.preimage_univ] at h⟩
  obtain ⟨hmapX, hmapY, hmapSum, hX_lp, hY_lp⟩ := centered_gaussian_pair_laws hX hY hmX hmY
  set r := pearsonCorr X Y P
  have hr1 : r ≤ 1 := (pearsonCorr_mem_Icc hX_lp hY_lp).2
  have hv_sum : Var[fun ω ↦ X ω + Y ω; P] = √Var[X; P] ^ 2 + √Var[Y; P] ^ 2 +
      2 * r * √Var[X; P] * √Var[Y; P] := by
    rw [variance_add_eq_pearsonCorr hX_lp hY_lp, Real.sq_sqrt hVX.le, Real.sq_sqrt hVY.le]
  have hv_pos : 0 < Var[fun ω ↦ X ω + Y ω; P] := by
    rw [hv_sum]; positivity [Real.sqrt_pos.mpr hVX, Real.sqrt_pos.mpr hVY]
  have hpX := measureReal_le_eq_cdf_std hX hVX hmapX qX
  have hpY := measureReal_le_eq_cdf_std hY hVY hmapY qY
  have hpSum := measureReal_le_eq_cdf_std (Z := fun ω ↦ X ω + Y ω) (hX.add hY) hv_pos hmapSum
    √(qX ^ 2 + qY ^ 2 + 2 * r * qX * qY)
  dsimp only
  have hw_eq : (1 - r ^ 2) * Var[Y; P] / Var[fun ω ↦ X ω + Y ω; P] =
      (1 - r ^ 2) * √Var[Y; P] ^ 2 /
        (√Var[X; P] ^ 2 + √Var[Y; P] ^ 2 + 2 * r * √Var[X; P] * √Var[Y; P]) := by
    rw [← hv_sum, Real.sq_sqrt hVY.le]
  rw [hpX, hpY, hpSum, hw_eq, hv_sum]
  exact subGauss_cdf_bound (Real.sqrt_pos.mpr hVX) (Real.sqrt_pos.mpr hVY) ⟨hr, hr1⟩
    (hor.imp id fun h ↦ hpX ▸ hpY ▸ h)

/-- For centered jointly Gaussian $(X, Y)$ with $\mathrm{cor}(X, Y) = 0$ and positive variances,
the variance-weighted quantile bound holds unconditionally for all $q_X, q_Y \in \mathbb{R}$. -/
theorem lemma_subGauss_zero_corr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    [IsGaussian (P.map (fun ω ↦ (X ω, Y ω)))]
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0)
    (hVX : 0 < Var[X; P]) (hVY : 0 < Var[Y; P]) (hr : pearsonCorr X Y P = 0) (qX qY : ℝ) :
    let w := (1 - pearsonCorr X Y P ^ 2) * Var[Y; P] / Var[fun ω ↦ X ω + Y ω; P]
    (1 - w) * P.real {ω | X ω ≤ qX} + w * P.real {ω | Y ω ≤ qY} ≤
      P.real {ω | X ω + Y ω ≤ √(qX ^ 2 + qY ^ 2)} := by
  have h := lemma_subGauss_core P hX hY hmX hmY hVX hVY (hr ▸ le_rfl) (Or.inl hr)
    (qX := qX) (qY := qY)
  dsimp only at h ⊢
  simpa [hr] using h

/-- For centered jointly Gaussian $(X, Y)$ with $r = \mathrm{cor}(X, Y) \ge 0$ and ordered tail
probabilities $\mathbb{P}(X \le q_X) \le \mathbb{P}(Y \le q_Y)$, the variance-weighted sum
quantile bound holds. -/
theorem lemma_subGauss_nonneg_ordered {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    [IsGaussian (P.map (fun ω ↦ (X ω, Y ω)))]
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0)
    (hVX : 0 < Var[X; P]) (hVY : 0 < Var[Y; P]) (hr : 0 ≤ pearsonCorr X Y P)
    {qX qY : ℝ} (hord : P.real {ω | X ω ≤ qX} ≤ P.real {ω | Y ω ≤ qY}) :
    let r := pearsonCorr X Y P
    let w := (1 - r ^ 2) * Var[Y; P] / Var[fun ω ↦ X ω + Y ω; P]
    (1 - w) * P.real {ω | X ω ≤ qX} + w * P.real {ω | Y ω ≤ qY} ≤
      P.real {ω | X ω + Y ω ≤ √(qX ^ 2 + qY ^ 2 + 2 * r * qX * qY)} :=
  lemma_subGauss_core P hX hY hmX hmY hVX hVY hr (Or.inr hord)

/-- When $r = \mathrm{cor}(X, Y) \ge 0$ and $\mathbb{P}(Y \le q_Y) \le \mathbb{P}(X \le q_X)$,
exchanging $X$ and $Y$ yields validity with swapped weight
$w_{\mathrm{swap}} = (1 - r^2) \mathrm{Var}(X) / \mathrm{Var}(X + Y)$. -/
theorem lemma_subGauss_nonneg_swapped {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    [IsGaussian (P.map (fun ω ↦ (X ω, Y ω)))]
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0)
    (hVX : 0 < Var[X; P]) (hVY : 0 < Var[Y; P]) (hr : 0 ≤ pearsonCorr X Y P)
    {qX qY : ℝ} (hord : P.real {ω | Y ω ≤ qY} ≤ P.real {ω | X ω ≤ qX}) :
    let r := pearsonCorr X Y P
    let wSwap := (1 - r ^ 2) * Var[X; P] / Var[fun ω ↦ X ω + Y ω; P]
    wSwap * P.real {ω | X ω ≤ qX} + (1 - wSwap) * P.real {ω | Y ω ≤ qY} ≤
      P.real {ω | X ω + Y ω ≤ √(qX ^ 2 + qY ^ 2 + 2 * r * qX * qY)} := by
  let L_swap : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hswap_map : P.map (fun ω ↦ (Y ω, X ω)) = (P.map (fun ω ↦ (X ω, Y ω))).map L_swap :=
    (L_swap.measurable.aemeasurable.map_map_of_aemeasurable (hX.prodMk hY)).symm
  have : IsGaussian (P.map (fun ω ↦ (Y ω, X ω))) := by rw [hswap_map]; infer_instance
  have hr_comm : pearsonCorr Y X P = pearsonCorr X Y P := pearsonCorr_comm Y X P
  have h := lemma_subGauss_nonneg_ordered P hY hX hmY hmX hVY hVX (hr_comm ▸ hr) hord
  dsimp only at h ⊢
  have hv_comm : Var[fun ω ↦ Y ω + X ω; P] = Var[fun ω ↦ X ω + Y ω; P] := by
    congr 1; ext ω; ring
  have hset_comm : {ω | Y ω + X ω ≤ √(qY ^ 2 + qX ^ 2 + 2 * pearsonCorr Y X P * qY * qX)} =
      {ω | X ω + Y ω ≤ √(qX ^ 2 + qY ^ 2 + 2 * pearsonCorr X Y P * qX * qY)} := by
    ext ω; change Y ω + X ω ≤ _ ↔ X ω + Y ω ≤ _
    rw [show qY ^ 2 + qX ^ 2 + 2 * pearsonCorr Y X P * qY * qX =
      qX ^ 2 + qY ^ 2 + 2 * pearsonCorr X Y P * qX * qY by rw [hr_comm]; ring, add_comm (Y ω)]
  rw [hset_comm, hr_comm, hv_comm] at h; linarith

end SubGaussLemma

/-! ### 2. Correlated Bivariate Gaussian Pair Law -/

section CorrGaussianPair

private def corrGaussianMap (a b c : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Centered bivariate Gaussian distribution on `ℝ × ℝ` with marginal standard deviations `σ₀`,
`σ₁` and Pearson correlation `r` (when `|r| ≤ 1`). -/
def corrGaussianPair (σ₀ σ₁ r : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    (corrGaussianMap σ₀ (σ₁ * r) (σ₁ * √(1 - r ^ 2)))

/-- `corrGaussianPair σ₀ σ₁ r` is Gaussian for all parameters `σ₀, σ₁, r`. -/
theorem isGaussian_corrGaussianPair (σ₀ σ₁ r : ℝ) : IsGaussian (corrGaussianPair σ₀ σ₁ r) := by
  dsimp [corrGaussianPair]; infer_instance

/-- Means, variances, and Pearson correlation of `corrGaussianPair σ₀ σ₁ r` for `σ₀, σ₁ > 0`
and `|r| ≤ 1`. -/
theorem corrGaussianPair_moments {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hr : |r| ≤ 1) :
    (∫ p, p.1 ∂corrGaussianPair σ₀ σ₁ r = 0) ∧
      (∫ p, p.2 ∂corrGaussianPair σ₀ σ₁ r = 0) ∧
      Var[Prod.fst; corrGaussianPair σ₀ σ₁ r] = σ₀ ^ 2 ∧
      Var[Prod.snd; corrGaussianPair σ₀ σ₁ r] = σ₁ ^ 2 ∧
      pearsonCorr Prod.fst Prod.snd (corrGaussianPair σ₀ σ₁ r) = r := by
  set ν := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set s := √(1 - r ^ 2)
  let L := corrGaussianMap σ₀ (σ₁ * r) (σ₁ * s)
  have hL : (L : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (σ₀ * p.1, σ₁ * r * p.1 + σ₁ * s * p.2) := by
    ext p <;> simp [L, corrGaussianMap]
  have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ν :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_fst (gaussianReal 0 1)
  have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ν :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_snd (gaussianReal 0 1)
  have hm1 : ∫ p, p.1 ∂ν = 0 := by
    simpa [integral_id_gaussianReal] using integral_fun_fst (id : ℝ → ℝ) (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)
  have hm2 : ∫ p, p.2 ∂ν = 0 := by
    simpa [integral_id_gaussianReal] using integral_fun_snd (id : ℝ → ℝ) (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)
  have hv1 : Var[Prod.fst; ν] = 1 := by
    simpa [ν, variance_id_gaussianReal] using
      (variance_map aemeasurable_id measurable_fst.aemeasurable (μ := ν)).symm
  have hv2 : Var[Prod.snd; ν] = 1 := by
    simpa [ν, variance_id_gaussianReal] using
      (variance_map aemeasurable_id measurable_snd.aemeasurable (μ := ν)).symm
  have hcov12 : cov[Prod.fst, Prod.snd; ν] = 0 := by
    rw [covariance_eq_sub hfst_lp hsnd_lp]
    have hprod := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
    simp only [integral_id_gaussianReal, mul_zero] at hprod
    change (∫ p, p.1 * p.2 ∂ν) - (∫ p, p.1 ∂ν) * ∫ p, p.2 ∂ν = 0
    rw [hprod, hm1, hm2]; ring
  have h1r : 0 ≤ 1 - r ^ 2 := by
    rw [← sq_abs]; obtain ⟨_, h2⟩ := abs_le.mp hr; nlinarith [abs_nonneg r]
  have hint1 : ∫ z, z.1 ∂corrGaussianPair σ₀ σ₁ r = 0 := by
    dsimp [corrGaussianPair]
    rw [integral_map L.measurable.aemeasurable measurable_fst.aestronglyMeasurable, hL]
    change ∫ p, σ₀ * p.1 ∂ν = 0
    rw [integral_const_mul, hm1, mul_zero]
  have hint2 : ∫ z, z.2 ∂corrGaussianPair σ₀ σ₁ r = 0 := by
    dsimp [corrGaussianPair]
    rw [integral_map L.measurable.aemeasurable measurable_snd.aestronglyMeasurable, hL]
    change ∫ p, ((σ₁ * r) * p.1 + (σ₁ * s) * p.2) ∂ν = 0
    rw [integral_add ((hfst_lp.integrable one_le_two).const_mul _)
      ((hsnd_lp.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul,
      hm1, hm2]; ring
  have hvar1 : Var[Prod.fst; corrGaussianPair σ₀ σ₁ r] = σ₀ ^ 2 := by
    dsimp [corrGaussianPair]
    rw [variance_map measurable_fst.aemeasurable L.measurable.aemeasurable, hL]
    change Var[fun p : ℝ × ℝ ↦ σ₀ * p.1; ν] = σ₀ ^ 2
    rw [variance_const_mul, hv1, mul_one]
  have hvar2 : Var[Prod.snd; corrGaussianPair σ₀ σ₁ r] = σ₁ ^ 2 := by
    dsimp [corrGaussianPair]
    rw [variance_map measurable_snd.aemeasurable L.measurable.aemeasurable, hL]
    have hf : Prod.snd ∘ (fun p : ℝ × ℝ ↦ (σ₀ * p.1, σ₁ * r * p.1 + σ₁ * s * p.2)) =
        (fun p : ℝ × ℝ ↦ (σ₁ * r) * p.1) + (fun p : ℝ × ℝ ↦ (σ₁ * s) * p.2) := rfl
    rw [hf, variance_add (hfst_lp.const_mul _) (hsnd_lp.const_mul _), variance_const_mul,
      variance_const_mul, covariance_const_mul_left, covariance_const_mul_right, hv1, hv2, hcov12,
      mul_pow, mul_pow, show s ^ 2 = 1 - r ^ 2 from Real.sq_sqrt h1r]; ring
  have hcorr : pearsonCorr Prod.fst Prod.snd (corrGaussianPair σ₀ σ₁ r) = r := by
    rw [pearsonCorr_def, hvar1, hvar2, Real.sqrt_sq hσ₀.le, Real.sqrt_sq hσ₁.le]
    dsimp [corrGaussianPair]
    rw [covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      L.measurable.aemeasurable, hL]
    have hf1 : Prod.fst ∘ (fun p : ℝ × ℝ ↦ (σ₀ * p.1, σ₁ * r * p.1 + σ₁ * s * p.2)) =
        fun p : ℝ × ℝ ↦ σ₀ * p.1 := rfl
    have hg : Prod.snd ∘ (fun p : ℝ × ℝ ↦ (σ₀ * p.1, σ₁ * r * p.1 + σ₁ * s * p.2)) =
        (fun p : ℝ × ℝ ↦ (σ₁ * r) * p.1) + (fun p : ℝ × ℝ ↦ (σ₁ * s) * p.2) := rfl
    rw [hf1, hg, covariance_add_right (hfst_lp.const_mul σ₀) (hfst_lp.const_mul _)
      (hsnd_lp.const_mul _), covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_self measurable_fst.aemeasurable, hv1, hcov12]
    field_simp [hσ₀.ne', hσ₁.ne']; ring
  exact ⟨hint1, hint2, hvar1, hvar2, hcorr⟩

end CorrGaussianPair

end Papers.arxiv_2507_12581
