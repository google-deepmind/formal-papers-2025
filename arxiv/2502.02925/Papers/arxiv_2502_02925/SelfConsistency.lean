module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zoen-Git Hiew, Tongseok Lim, Brendan
   Pass, Marcelo Cruz de Souza, "Data denoising with self consistency, variance maximization,
   and the Kantorovich dominance", arXiv:2502.02925 (v2), https://arxiv.org/abs/2502.02925.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02925.Defs
import all Papers.arxiv_2502_02925.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Self-Consistent Denoising, Compactness, Existence, and Stability (`arxiv:2502.02925`)

Formalization of Section 2 of Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass, and Marcelo Cruz
de Souza, *"Data denoising with self consistency, variance maximization, and the Kantorovich
dominance"* (`arXiv:2502.02925v2`).

## Main declarations

* `Papers.arxiv_2502_02925.selfConsistOptSet_eq_maxVarOptSet`: equivalence between the
  self-consistent denoising problem and variance maximization under convex order.
* `Papers.arxiv_2502_02925.convexOrder_iff_forall_lipschitz`: Lipschitz convex test-function
  characterization of convex order on $\mathcal{P}_2(\mathbb{R}^d)$.
* `Papers.arxiv_2502_02925.equivalence_relaxed_and_selfConsist`: equality of the relaxed
  $W_2^2$ problem and the self-consistent problem under $\pi$-conditional barycentric stability.
* `Papers.arxiv_2502_02925.isCompact_convexOrderSublevel`,
  `Papers.arxiv_2502_02925.exists_strictMono_tendsto_of_convexOrder`: $W_2$-compactness of
  convex-order sublevels $\mathcal{M}_\nu$ and diagonal precompactness.
* `Papers.arxiv_2502_02925.exists_mem_maxVarOptSet`,
  `Papers.arxiv_2502_02925.dist_le_sqrt_variance_sub_add_dist`: existence of variance
  maximizers and quantitative noise-robustness bound.
* `Papers.arxiv_2502_02925.lipschitzCurveDomain`,
  `Papers.arxiv_2502_02925.monotoneDomain`, `Papers.arxiv_2502_02925.discreteDomain`,
  `Papers.arxiv_2502_02925.fixedWeightDiscreteDomain`: domain examples and their closedness or
  equivalence properties.
* `Papers.arxiv_2502_02925.counterexample_stability`,
  `Papers.arxiv_2502_02925.relaxedOptSet_stability`: instability counterexample for the full
  self-consistent problem on `monotoneDomain` versus stability of the relaxed $W_2^2$ problem.

## Source correspondence

Section 2 of `KantorovichOrder-SIMODS-ver3.tex`
(`arXiv:2502.02925v2`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discussion of the closedness
hypothesis in the stability proposition for the relaxed problem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open scoped Papers.arxiv_2502_02925

namespace Papers.arxiv_2502_02925

section MartingaleAndVarianceEquivalence

/-- Strassen's theorem on $\mathcal{P}_2(\mathbb{R}^d)$: a martingale coupling between $\mu$
and $\nu$ exists if and only if $\mu \preceq_{\mathrm{C}} \nu$. -/
theorem exists_isMartingaleCoupling_iff_convexOrder {d : ℕ} {μ ν : W2Space d} :
    (∃ π : Measure (Euc d × Euc d), isMartingaleCoupling π μ ν) ↔ convexOrder μ ν := by
  simp only [isMartingaleCoupling_iff, convexOrder_iff]
  exact ProbabilityTheory.exists_isMartingaleCouplingMeasure_iff_convexOrder

/-- Convex order $\mu \preceq_{\mathrm{C}} \nu$ preserves means on $\mathcal{P}_2(\mathbb{R}^d)$.
-/
theorem w2Mean_eq_of_convexOrder {d : ℕ} {μ ν : W2Space d} (h : convexOrder μ ν) :
    w2Mean μ = w2Mean ν := by
  rw [w2Mean_apply, w2Mean_apply]; exact (convexOrder_iff.mp h).integral_id_eq

/-- Convex order $\mu \preceq_{\mathrm{C}} \nu$ implies monotonicity of variance on
$\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem w2Variance_le_of_convexOrder {d : ℕ} {μ ν : W2Space d} (h : convexOrder μ ν) :
    w2Variance μ ≤ w2Variance ν := by
  rw [w2Variance_def, w2Variance_def]
  exact ProbabilityTheory.measureVariance_le_of_convexOrder (convexOrder_iff.mp h)
    (w2Measure_memLp_id μ) (w2Measure_memLp_id ν)

/-- Convex order is reflexive on $\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem convexOrder_refl {d : ℕ} (μ : W2Space d) : convexOrder μ μ :=
  convexOrder_iff.mpr (ProbabilityTheory.ConvexOrder.refl (w2Measure_hasFiniteFirstMoment μ))

/-- Convex order is transitive on $\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem convexOrder_trans {d : ℕ} {μ ν η : W2Space d}
    (h₁ : convexOrder μ ν) (h₂ : convexOrder ν η) : convexOrder μ η :=
  convexOrder_iff.mpr ((convexOrder_iff.mp h₁).trans (convexOrder_iff.mp h₂))

/-- For any martingale coupling $\pi \in \mathcal{M}(\mu,\nu)$, the cross inner-product integral
equals the second moment of $\mu$:
$\int \langle x, y \rangle \, d\pi(x,y) = \int \|x\|^2 \, d\mu(x)$. -/
theorem couplingInnerIntegral_eq_secondMoment_of_isMartingaleCoupling {d : ℕ}
    {π : Measure (Euc d × Euc d)} {μ ν : W2Space d} (hπ : isMartingaleCoupling π μ ν) :
    couplingInnerIntegral π = w2SecondMoment μ := by
  have hm := isMartingaleCoupling_iff.mp hπ
  have hcp : isCoupling π μ ν := isCoupling_iff.mpr hm.isCoupling
  have : IsProbabilityMeasure π := hcp.isProbabilityMeasure
  have hmean : ∀ᵐ x ∂π.fst, ∫ y : Euc d, y ∂(π.condKernel x) = x := by
    have h0 := hm.ae_integral_condKernel_eq; rwa [← hcp.fst_eq] at h0
  rw [couplingInnerIntegral_apply, ← Measure.integral_condKernel (integrable_inner_coupling hcp)]
  have hcongr : (fun x : Euc d ↦ ∫ y : Euc d, ⟪x, y⟫ ∂(π.condKernel x)) =ᵐ[π.fst]
      fun x : Euc d ↦ ‖x‖ ^ 2 := by
    filter_upwards [(hcp.integrable_comp_snd (w2Measure_integrable_id ν)).condKernel_ae,
      hmean] with x hx_int hx_mean
    rw [integral_inner (by simpa using hx_int) x, hx_mean, real_inner_self_eq_norm_sq]
  rw [integral_congr_ae hcongr, hcp.fst_eq, ← w2SecondMoment_apply]

/-- Orthogonality identity for martingale couplings in terms of second moments:
$\int \|x - y\|^2 \, d\pi = \int \|y\|^2 \, d\nu - \int \|x\|^2 \, d\mu$. -/
theorem integral_norm_sub_sq_eq_secondMoment_sub_of_isMartingaleCoupling {d : ℕ}
    {π : Measure (Euc d × Euc d)} {μ ν : W2Space d} (hπ : isMartingaleCoupling π μ ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = w2SecondMoment ν - w2SecondMoment μ := by
  rw [integral_norm_sub_sq_eq_secondMoment_sub_two_inner
      (isCoupling_iff.mpr (isMartingaleCoupling_iff.mp hπ).isCoupling),
    couplingInnerIntegral_eq_secondMoment_of_isMartingaleCoupling hπ]; ring

/-- Orthogonality identity for martingale couplings in terms of variances:
$\int \|x - y\|^2 \, d\pi = \mathrm{Var}(\nu) - \mathrm{Var}(\mu)$. -/
theorem integral_norm_sub_sq_eq_variance_sub_of_isMartingaleCoupling {d : ℕ}
    {π : Measure (Euc d × Euc d)} {μ ν : W2Space d} (hπ : isMartingaleCoupling π μ ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = w2Variance ν - w2Variance μ := by
  have hm := isMartingaleCoupling_iff.mp hπ
  have : IsProbabilityMeasure π := hm.isCoupling.isProbabilityMeasure
  rw [integral_norm_sub_sq_eq_secondMoment_sub_of_isMartingaleCoupling hπ,
    w2Variance_eq_secondMoment_sub_norm_mean_sq ν, w2Variance_eq_secondMoment_sub_norm_mean_sq μ,
    w2Mean_eq_of_convexOrder (convexOrder_iff.mpr hm.convexOrder_of_isProbabilityMeasure)]; ring

/-- Characterization of `selfConsistOptSet` in terms of `convexOrder` and `w2Variance`. -/
theorem selfConsistOptSet_eq_maxVarOptSet {d : ℕ} (D : Set (W2Space d)) (ν : W2Space d) :
    selfConsistOptSet D ν = maxVarOptSet D ν := by
  ext μ; rw [mem_selfConsistOptSet_iff, mem_maxVarOptSet_iff]
  constructor
  · rintro ⟨⟨hμD, hμc⟩, hmin⟩
    refine ⟨hμD, hμc, fun ξ hξD hξc ↦ ?_⟩
    obtain ⟨π, hπ⟩ := exists_isMartingaleCoupling_iff_convexOrder.mpr hξc
    obtain ⟨π₀, hπ₀, hle⟩ := hmin ξ hξD π hπ
    rw [integral_norm_sub_sq_eq_variance_sub_of_isMartingaleCoupling hπ₀,
      integral_norm_sub_sq_eq_variance_sub_of_isMartingaleCoupling hπ] at hle; linarith
  · rintro ⟨hμD, hμc, hmax⟩
    refine ⟨⟨hμD, hμc⟩, fun ξ hξD π hπ ↦ ?_⟩
    have hm := isMartingaleCoupling_iff.mp hπ
    have : IsProbabilityMeasure π := hm.isCoupling.isProbabilityMeasure
    obtain ⟨π₀, hπ₀⟩ := exists_isMartingaleCoupling_iff_convexOrder.mpr hμc
    refine ⟨π₀, hπ₀, ?_⟩
    rw [integral_norm_sub_sq_eq_variance_sub_of_isMartingaleCoupling hπ₀,
      integral_norm_sub_sq_eq_variance_sub_of_isMartingaleCoupling hπ]
    linarith [hmax ξ hξD (convexOrder_iff.mpr hm.convexOrder_of_isProbabilityMeasure)]

end MartingaleAndVarianceEquivalence

section LipschitzConvexOrderAndRelaxedEquivalence

/-- Characterization of convex order via Lipschitz convex test functions
(Remark `Lipconvexorder`). -/
theorem convexOrder_iff_forall_lipschitz {d : ℕ} {μ ν : W2Space d} :
    convexOrder μ ν ↔
      ∀ (K : ℝ≥0) (f : Euc d → ℝ), ConvexOn ℝ Set.univ f → LipschitzWith K f →
        ∫ x, f x ∂(w2Measure μ) ≤ ∫ y, f y ∂(w2Measure ν) := by
  rw [convexOrder_iff, ProbabilityTheory.convexOrder_iff_forall_lipschitz]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨w2Measure_hasFiniteFirstMoment μ, w2Measure_hasFiniteFirstMoment ν, h⟩⟩

/-- The $\pi$-conditional barycentrically recentered marginal satisfies
$\mathcal{W}_2^2({c_\pi}_\# \mu, \nu) \le \int \|x - y\|^2 \, d\pi(x,y)$ for any coupling $\pi$.
-/
theorem w2Sq_barycentricMarginal_le_integral {d : ℕ} {μ ν : W2Space d}
    {π : Measure (Euc d × Euc d)} (hπ : isCoupling π μ ν) :
    w2Sq (barycentricMarginal hπ) ν ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact (w2Sq_le_integral (isCoupling_barycentricCoupling hπ)).trans
    (integral_barycentricCoupling_norm_sub_sq_le hπ)

/-- If $\pi$ is an optimal $W_2$ coupling between $\mu$ and $\nu$, then
$\mathcal{W}_2^2({c_\pi}_\# \mu, \nu) \le \mathcal{W}_2^2(\mu, \nu)$. -/
theorem w2Sq_barycentricMarginal_le_of_optimal {d : ℕ} {μ ν : W2Space d}
    {π : Measure (Euc d × Euc d)} (hπ : isCoupling π μ ν)
    (hopt : w2Sq μ ν = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) :
    w2Sq (barycentricMarginal hπ) ν ≤ w2Sq μ ν :=
  (w2Sq_barycentricMarginal_le_integral hπ).trans_eq hopt.symm

/-- Equivalence between the relaxed problem and the full self-consistent problem when the domain
contains the $\pi$-conditional barycentric recentering of an optimal relaxed solution
(Proposition `prop: equivalence between relaxed and full problems`). -/
theorem equivalence_relaxed_and_selfConsist {d : ℕ} {D : Set (W2Space d)} {μ ν : W2Space d}
    {π : Measure (Euc d × Euc d)} (hμ : μ ∈ relaxedOptSet D ν) (hπ : isCoupling π μ ν)
    (hopt : w2Sq μ ν = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) (hb : barycentricMarginal hπ ∈ D) :
    barycentricMarginal hπ ∈ relaxedOptSet D ν ∧
      barycentricMarginal hπ ∈ selfConsistOptSet D ν ∧
      w2Sq (barycentricMarginal hπ) ν = w2Sq μ ν ∧
      w2Variance ν - w2Variance (barycentricMarginal hπ) = w2Sq μ ν := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hw2_eq : w2Sq (barycentricMarginal hπ) ν = w2Sq μ ν :=
    le_antisymm (w2Sq_barycentricMarginal_le_of_optimal hπ hopt)
      ((mem_relaxedOptSet_iff.mp hμ).2 (barycentricMarginal hπ) hb)
  have hmc := isMartingaleCoupling_barycentricCoupling hπ
  have hint_eq : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(barycentricCoupling π) = w2Sq μ ν :=
    le_antisymm ((integral_barycentricCoupling_norm_sub_sq_le hπ).trans_eq hopt.symm)
      (hw2_eq.symm.trans_le (w2Sq_le_integral (isCoupling_barycentricCoupling hπ)))
  refine ⟨mem_relaxedOptSet_iff.mpr ⟨hb, fun ξ hξ ↦ (w2Sq_barycentricMarginal_le_of_optimal hπ
      hopt).trans ((mem_relaxedOptSet_iff.mp hμ).2 ξ hξ)⟩,
    mem_selfConsistOptSet_iff.mpr ⟨⟨hb, barycentricMarginal_convexOrder hπ⟩,
      fun ξ hξ π' hπ' ↦ ⟨barycentricCoupling π, hmc, hint_eq.trans_le
        (((mem_relaxedOptSet_iff.mp hμ).2 ξ hξ).trans
          (w2Sq_le_integral (isCoupling_iff.mpr (isMartingaleCoupling_iff.mp hπ').isCoupling)))⟩⟩,
    hw2_eq, (integral_norm_sub_sq_eq_variance_sub_of_isMartingaleCoupling hmc).symm.trans hint_eq⟩

end LipschitzConvexOrderAndRelaxedEquivalence

section CompactnessAndExistence

private lemma convexOn_norm_rpow {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : Euc d ↦ ‖x‖ ^ p) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
    (Real.rpow_le_rpow (norm_nonneg _)
      ((norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl))
      (by linarith)).trans ((convexOn_rpow hp).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)⟩

private lemma convexOn_tailTest {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (a : ℝ) :
    ConvexOn ℝ Set.univ (fun x : Euc d ↦ max (2 * ‖x‖ ^ p - a ^ p) 0) :=
  ⟨convex_univ, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦ by
    have h := ((convexOn_norm_rpow hp).smul (by norm_num : (0 : ℝ) ≤ 2)).2 hx hy hc₁ hc₂ hsum
    have hc : c₁ * a ^ p + c₂ * a ^ p = a ^ p := by rw [← add_mul, hsum, one_mul]
    have hx1 := le_max_left (2 * ‖x‖ ^ p - a ^ p) 0
    have hy1 := le_max_left (2 * ‖y‖ ^ p - a ^ p) 0
    have hx2 := le_max_right (2 * ‖x‖ ^ p - a ^ p) 0
    have hy2 := le_max_right (2 * ‖y‖ ^ p - a ^ p) 0
    dsimp only [Pi.smul_apply, smul_eq_mul] at h ⊢; exact max_le (by nlinarith) (by nlinarith)⟩

private lemma continuous_tailTest {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (a : ℝ) :
    Continuous (fun x : Euc d ↦ max (2 * ‖x‖ ^ p - a ^ p) 0) :=
  (((continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).const_mul 2).sub
    continuous_const).max continuous_const

private lemma norm_le_of_lipschitzWith {d : ℕ} {K : ℝ≥0} {f : Euc d → ℝ}
    (hlip : LipschitzWith K f) (y : Euc d) :
    ‖f y‖ ≤ (|f 0| + (K : ℝ)) * (1 + dist y (0 : Euc d) ^ (1 : ℝ)) := by
  have hlip_y : |f y - f 0| ≤ (K : ℝ) * dist y 0 := by
    simpa [Real.dist_eq] using hlip.dist_le_mul y 0
  rw [Real.norm_eq_abs, Real.rpow_one]
  nlinarith [abs_sub_abs_le_abs_sub (f y) (f 0), abs_nonneg (f 0), K.coe_nonneg,
    dist_nonneg (x := y) (y := (0 : Euc d))]

private lemma integrable_tailTest {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (N : ℕ)
    (μ : TauCeti.WassersteinSpace p (Euc d)) :
    Integrable (fun x : Euc d ↦ max (2 * ‖x‖ ^ p.toReal - (N : ℝ) ^ p.toReal) 0)
      ((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d)) := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hμ_int : Integrable (fun x : Euc d ↦ ‖x‖ ^ p.toReal)
      ((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d)) := by
    simpa [dist_zero_right] using TauCeti.WassersteinSpace.integrable_dist_rpow μ (0 : Euc d)
  refine (hμ_int.const_mul 2).mono' (continuous_tailTest hp1 (N : ℝ)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) N) p.toReal])
    (by positivity)

private lemma tendsto_integral_tailTest {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (ν : TauCeti.WassersteinSpace p (Euc d)) :
    Tendsto (fun n : ℕ ↦ ∫ x : Euc d, max (2 * ‖x‖ ^ p.toReal - (n : ℝ) ^ p.toReal) 0
      ∂((ν : ProbabilityMeasure (Euc d)) : Measure (Euc d))) atTop (𝓝 0) := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hν_int : Integrable (fun x : Euc d ↦ ‖x‖ ^ p.toReal)
      ((ν : ProbabilityMeasure (Euc d)) : Measure (Euc d)) := by
    simpa [dist_zero_right] using TauCeti.WassersteinSpace.integrable_dist_rpow ν (0 : Euc d)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (x : Euc d) ↦ max (2 * ‖x‖ ^ p.toReal - (n : ℝ) ^ p.toReal) 0)
    (f := fun _ : Euc d ↦ (0 : ℝ)) (bound := fun x : Euc d ↦ 2 * ‖x‖ ^ p.toReal)
    (μ := ((ν : ProbabilityMeasure (Euc d)) : Measure (Euc d)))
    (fun n ↦ (continuous_tailTest hp1 (n : ℝ)).aestronglyMeasurable) (hν_int.const_mul 2)
    (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [Real.rpow_nonneg (norm_nonneg x) p.toReal,
        Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) p.toReal]) (by positivity))
    (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
      ((((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (2 * ‖x‖ ^ p.toReal)).mono fun n hn ↦ (max_eq_right (by dsimp at hn; linarith)).symm))

private lemma setLIntegral_edist_rpow_le_ofReal_tailTest {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ) (μ : TauCeti.WassersteinSpace p (Euc d)) :
    ∫⁻ y in {y : Euc d | (N : ℝ≥0) ≤ nndist (0 : Euc d) y}, edist (0 : Euc d) y ^ p.toReal
        ∂((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d)) ≤
      ENNReal.ofReal (∫ x : Euc d, max (2 * ‖x‖ ^ p.toReal - (N : ℝ) ^ p.toReal) 0
        ∂((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d))) := by
  have hp0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hμ_int : Integrable (fun x : Euc d ↦ ‖x‖ ^ p.toReal)
      ((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d)) := by
    simpa [dist_zero_right] using TauCeti.WassersteinSpace.integrable_dist_rpow μ (0 : Euc d)
  have hφ_int := integrable_tailTest hp N μ
  have hB_meas : MeasurableSet {y : Euc d | (N : ℝ≥0) ≤ nndist (0 : Euc d) y} :=
    measurableSet_le measurable_const
      (continuous_nndist.comp (continuous_const.prodMk continuous_id)).measurable
  have hed : (fun y : Euc d ↦ edist (0 : Euc d) y ^ p.toReal) =
      fun y : Euc d ↦ ENNReal.ofReal (‖y‖ ^ p.toReal) := by
    ext y; rw [edist_dist, dist_zero_left, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) hp0]
  rw [hed, ← ofReal_integral_eq_lintegral_ofReal hμ_int.integrableOn
    (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg y) p.toReal)]
  exact ENNReal.ofReal_le_ofReal
    ((setIntegral_mono_on hμ_int.integrableOn hφ_int.integrableOn hB_meas fun y hy ↦ by
      have hyN : (N : ℝ) ≤ ‖y‖ := by simpa [nndist_zero_right, ← NNReal.coe_le_coe] using hy
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hyN hp0
      exact le_trans (by linarith) (le_max_left _ _)).trans
      (setIntegral_le_integral hφ_int (ae_of_all _ fun _ ↦ le_max_right _ _)))

private lemma exists_pos_ofReal_le {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
  rcases eq_or_ne ε ∞ with rfl | hfin
  · exact ⟨1, one_pos, le_top⟩
  · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hfin, by rw [ENNReal.ofReal_toReal hfin]⟩

/-- Compactness of convex-order sublevels in $\mathcal{P}_p(\mathbb{R}^d)$ for $1 \le p < \infty$
(Remark following Lemma `compactness`). -/
theorem isCompact_convexOrderSublevel_wassersteinSpace {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (ν : TauCeti.WassersteinSpace p (Euc d)) :
    IsCompact {μ : TauCeti.WassersteinSpace p (Euc d) |
      ProbabilityTheory.ConvexOrder ((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d))
        ((ν : ProbabilityMeasure (Euc d)) : Measure (Euc d))} := by
  let S : Set (TauCeti.WassersteinSpace p (Euc d)) :=
    {μ | ProbabilityTheory.ConvexOrder ((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d))
      ((ν : ProbabilityMeasure (Euc d)) : Measure (Euc d))}
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hclosed : IsClosed S := IsSeqClosed.isClosed fun μs μ hμs hlim ↦ by
    rw [Set.mem_ofPred_eq, ProbabilityTheory.convexOrder_iff_forall_lipschitz]
    refine ⟨ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance,
        (TauCeti.WassersteinSpace.hasFiniteMoment μ).memLp_id.integrable Fact.out⟩,
      ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance,
        (TauCeti.WassersteinSpace.hasFiniteMoment ν).memLp_id.integrable Fact.out⟩,
      fun K f hf hlip ↦ le_of_tendsto
        (MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace hp hlim (0 : Euc d)
          zero_le_one hp1 hlip.continuous (norm_le_of_lipschitzWith hlip))
        (Eventually.of_forall fun n ↦
          (ProbabilityTheory.convexOrder_iff_forall_lipschitz.mp (hμs n)).2.2 K f hf hlip)⟩
  have hcomp_cl : IsCompact (closure S) := by
    rw [TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le hp
      (0 : Euc d)]
    intro ε hε
    obtain ⟨δ, hδ0, hδε⟩ := exists_pos_ofReal_le hε
    obtain ⟨N, hN⟩ := ((tendsto_integral_tailTest hp ν).eventually (Iic_mem_nhds hδ0)).exists
    refine ⟨(N : ℝ≥0), fun μ hμ ↦ (setLIntegral_edist_rpow_le_ofReal_tailTest hp N μ).trans
      ((ENNReal.ofReal_le_ofReal ((hμ.integral_le (convexOn_tailTest hp1 (N : ℝ))
        (continuous_tailTest hp1 (N : ℝ)) (integrable_tailTest hp N μ)
        (integrable_tailTest hp N ν)).trans hN)).trans hδε)⟩
  rwa [hclosed.closure_eq] at hcomp_cl

/-- The convex-order sublevel $\mathcal{M}_\nu$ is compact in $\mathcal{P}_2(\mathbb{R}^d)$
(Lemma `compactness` (i)). -/
theorem isCompact_convexOrderSublevel {d : ℕ} (ν : W2Space d) :
    IsCompact (convexOrderSublevel ν) := by
  convert isCompact_convexOrderSublevel_wassersteinSpace (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top ν
    using 1
  ext μ; rw [mem_convexOrderSublevel_iff, convexOrder_iff, w2Measure_def, w2Measure_def]; rfl

/-- The convex-order sublevel $\mathcal{M}_\nu$ is closed in $\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem isClosed_convexOrderSublevel {d : ℕ} (ν : W2Space d) :
    IsClosed (convexOrderSublevel ν) :=
  (isCompact_convexOrderSublevel ν).isClosed

/-- Diagonal precompactness in convex order: if $\nu_n \to \nu$ in $\mathcal{W}_2$ and
$\mu_n \preceq_{\mathrm{C}} \nu_n$, then $\{\mu_n\}$ admits a $\mathcal{W}_2$-convergent
subsequence with limit $\mu \preceq_{\mathrm{C}} \nu$ (Lemma `compactness` (ii)). -/
theorem exists_strictMono_tendsto_of_convexOrder {d : ℕ} {νs : ℕ → W2Space d} {ν : W2Space d}
    (hνs : Tendsto νs atTop (𝓝 ν)) {μs : ℕ → W2Space d}
    (hμs : ∀ n, convexOrder (μs n) (νs n)) :
    ∃ μ ∈ convexOrderSublevel ν, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  have hcomp : IsCompact (closure (Set.range μs)) := by
    rw [TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top (0 : Euc d)]
    intro ε hε
    obtain ⟨δ, hδ0, hδε⟩ := exists_pos_ofReal_le hε
    obtain ⟨N₀, hN₀⟩ :=
      ((tendsto_integral_tailTest (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top ν).eventually
        (Iio_mem_nhds hδ0)).exists
    have htend_νs := MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top hνs (0 : Euc d) (q := 2) (C := 2) zero_le_two
      (by norm_num) (continuous_tailTest (p := (2 : ℝ≥0∞).toReal) (by norm_num) (N₀ : ℝ))
      fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _), ENNReal.toReal_ofNat, dist_zero_right]
        simp only [Real.rpow_two]
        exact max_le (by linarith [sq_nonneg (N₀ : ℝ), sq_nonneg ‖x‖]) (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend_νs.eventually (Iic_mem_nhds hN₀))
    have hsingle : ∀ n : ℕ, ∃ R : ℝ≥0,
        ∫⁻ y in {y : Euc d | R ≤ nndist (0 : Euc d) y},
          edist (0 : Euc d) y ^ (2 : ℝ≥0∞).toReal ∂(w2Measure (μs n)) ≤ ε := fun n ↦ by
      obtain ⟨R, hR⟩ := TauCeti.WassersteinSpace.exists_setLIntegral_edist_rpow_le
        (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := μs n)) (0 : Euc d) hε
      exact ⟨R, hR.exists.choose_spec⟩
    choose R_fn hR_fn using hsingle
    refine ⟨max (N₀ : ℝ≥0) ((Finset.range M).sup R_fn), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hnM : n < M
    · exact (lintegral_mono_set fun _ hy ↦
        ((Finset.le_sup (f := R_fn) (Finset.mem_range.mpr hnM)).trans
          (le_max_right _ _)).trans hy).trans (hR_fn n)
    · have hle_φ : ∫ x : Euc d,
          max (2 * ‖x‖ ^ (2 : ℝ≥0∞).toReal - (N₀ : ℝ) ^ (2 : ℝ≥0∞).toReal) 0
          ∂(w2Measure (μs n)) ≤ δ :=
        ((convexOrder_iff.mp (hμs n)).integral_le
          (convexOn_tailTest (p := (2 : ℝ≥0∞).toReal) (by norm_num) (N₀ : ℝ))
          (continuous_tailTest (p := (2 : ℝ≥0∞).toReal) (by norm_num) (N₀ : ℝ))
          (integrable_tailTest (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top N₀ (μs n))
          (integrable_tailTest (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top N₀ (νs n))).trans
          (hM n (not_lt.mp hnM))
      exact ((lintegral_mono_set fun _ hy ↦ (le_max_left _ _).trans hy).trans
        ((setLIntegral_edist_rpow_le_ofReal_tailTest (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top N₀
          (μs n)).trans (ENNReal.ofReal_le_ofReal hle_φ))).trans hδε
  obtain ⟨μ, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  refine ⟨μ, ?_, φ, hφ, hlim⟩
  rw [mem_convexOrderSublevel_iff, convexOrder_iff_forall_lipschitz]
  intro K f hf hlip
  exact le_of_tendsto_of_tendsto
    (MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace ENNReal.ofNat_ne_top
      hlim (0 : Euc d) zero_le_one (by norm_num) hlip.continuous (norm_le_of_lipschitzWith hlip))
    (MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace ENNReal.ofNat_ne_top
      (hνs.comp hφ.tendsto_atTop) (0 : Euc d) zero_le_one (by norm_num) hlip.continuous
      (norm_le_of_lipschitzWith hlip))
    (Eventually.of_forall fun k ↦ convexOrder_iff_forall_lipschitz.mp (hμs (φ k)) K f hf hlip)

/-- Existence of solutions to the variance maximization problem under convex order
(Theorem `existence` (i)). -/
theorem exists_mem_maxVarOptSet {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d}
    (hD : IsClosed D) (hne : (D ∩ convexOrderSublevel ν).Nonempty) :
    (maxVarOptSet D ν).Nonempty := by
  obtain ⟨μ, hμ, hmax⟩ := ((isCompact_convexOrderSublevel ν).inter_left hD).exists_isMaxOn hne
    continuous_w2Variance.continuousOn
  exact ⟨μ, mem_maxVarOptSet_iff.mpr ⟨hμ.1, mem_convexOrderSublevel_iff.mp hμ.2,
    fun ξ hξD hξc ↦ hmax ⟨hξD, mem_convexOrderSublevel_iff.mpr hξc⟩⟩⟩

/-- Existence of solutions to the self-consistent denoising problem (Theorem `existence` (i)). -/
theorem exists_mem_selfConsistOptSet {d : ℕ} {D : Set (W2Space d)} {ν : W2Space d}
    (hD : IsClosed D) (hne : (D ∩ convexOrderSublevel ν).Nonempty) :
    (selfConsistOptSet D ν).Nonempty := by
  rw [selfConsistOptSet_eq_maxVarOptSet]; exact exists_mem_maxVarOptSet hD hne

/-- Quantitative robustness bound for variance maximizers:
$\mathcal{W}_2(\mu^*, \rho) \le \sqrt{\mathrm{Var}(\nu) - \mathrm{Var}(\rho)}
+ \mathcal{W}_2(\nu, \rho)$ (Theorem `existence` (ii)). -/
theorem dist_le_sqrt_variance_sub_add_dist {d : ℕ} {D : Set (W2Space d)} {ν μStar ρ : W2Space d}
    (hμ : μStar ∈ maxVarOptSet D ν) (hρD : ρ ∈ D) (hρc : convexOrder ρ ν) :
    dist μStar ρ ≤ Real.sqrt (w2Variance ν - w2Variance ρ) + dist ν ρ := by
  obtain ⟨_, hμc, hmax⟩ := mem_maxVarOptSet_iff.mp hμ
  obtain ⟨π, hπ⟩ := exists_isMartingaleCoupling_iff_convexOrder.mpr hμc
  have hw2_le : dist μStar ν ^ 2 ≤ w2Variance ν - w2Variance ρ :=
    ((w2Sq_apply μStar ν).symm.trans_le
      (w2Sq_le_integral (isCoupling_iff.mpr (isMartingaleCoupling_iff.mp hπ).isCoupling))).trans
      ((integral_norm_sub_sq_eq_variance_sub_of_isMartingaleCoupling hπ).trans_le
        (by linarith [hmax ρ hρD hρc]))
  have hdist_le : dist μStar ν ≤ Real.sqrt (w2Variance ν - w2Variance ρ) :=
    (Real.sqrt_sq dist_nonneg).symm.trans_le (Real.sqrt_le_sqrt hw2_le)
  exact (dist_triangle μStar ν ρ).trans (by gcongr)

/-- Asymptotic recovery as the noise vanishes: if $\nu_n \to \rho$ in $\mathcal{W}_2$ with
$\rho \in \mathcal{D}$ and $\rho \preceq_{\mathrm{C}} \nu_n$, then any sequence of optimizers
$\mu_n \in \mathrm{argmax}_{\mu \in \mathcal{D} \cap \mathcal{M}_{\nu_n}} \mathrm{Var}(\mu)$
converges to $\rho$ in $\mathcal{W}_2$ (Theorem `existence` (ii)). -/
theorem tendsto_maxVarOptSet_of_tendsto {d : ℕ} {D : Set (W2Space d)} {νs : ℕ → W2Space d}
    {μs : ℕ → W2Space d} {ρ : W2Space d} (hρD : ρ ∈ D)
    (hνs : Tendsto νs atTop (𝓝 ρ)) (hρc : ∀ n, convexOrder ρ (νs n))
    (hμs : ∀ n, μs n ∈ maxVarOptSet D (νs n)) :
    Tendsto μs atTop (𝓝 ρ) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_le_sqrt_variance_sub_add_dist (hμs n) hρD (hρc n)) ?_
  have hvar : Tendsto (fun n ↦ Real.sqrt (w2Variance (νs n) - w2Variance ρ)) atTop (𝓝 0) := by
    simpa [sub_self, Real.sqrt_zero] using
      (((continuous_w2Variance.tendsto ρ).comp hνs).sub_const (w2Variance ρ)).sqrt
  simpa using hvar.add (tendsto_iff_dist_tendsto_zero.mp hνs)

end CompactnessAndExistence

section DomainExamples

/-- Collection of $L$-Lipschitz curves $[0, T] \to \Omega$ (Example `ex: lipschitz`). -/
def lipschitzCurves {d : ℕ} (Ω : Set (Euc d)) (L T : ℝ) : Set (Set.Icc (0 : ℝ) T → Euc d) :=
  {α | (∀ t, α t ∈ Ω) ∧ ∀ s t, ‖α t - α s‖ ≤ L * dist t s}

theorem lipschitzCurves_def {d : ℕ} (Ω : Set (Euc d)) (L T : ℝ) :
    lipschitzCurves Ω L T = {α | (∀ t, α t ∈ Ω) ∧ ∀ s t, ‖α t - α s‖ ≤ L * dist t s} := by rfl

@[simp, grind =]
theorem mem_lipschitzCurves_iff {d : ℕ} {Ω : Set (Euc d)} {L T : ℝ}
    {α : Set.Icc (0 : ℝ) T → Euc d} :
    α ∈ lipschitzCurves Ω L T ↔ (∀ t, α t ∈ Ω) ∧ ∀ s t, ‖α t - α s‖ ≤ L * dist t s := by rfl

/-- Domain $\mathcal{D}_L$ of measures supported on the image of an $L$-Lipschitz curve in
$\Omega$ (Example `ex: lipschitz`). -/
def lipschitzCurveDomain {d : ℕ} (Ω : Set (Euc d)) (L T : ℝ) : Set (W2Space d) :=
  {μ | ∃ α ∈ lipschitzCurves Ω L T, (w2Measure μ).support ⊆ Set.range α}

theorem lipschitzCurveDomain_def {d : ℕ} (Ω : Set (Euc d)) (L T : ℝ) :
    lipschitzCurveDomain Ω L T =
      {μ | ∃ α ∈ lipschitzCurves Ω L T, (w2Measure μ).support ⊆ Set.range α} := by rfl

@[simp, grind =]
theorem mem_lipschitzCurveDomain_iff {d : ℕ} {Ω : Set (Euc d)} {L T : ℝ} {μ : W2Space d} :
    μ ∈ lipschitzCurveDomain Ω L T ↔
      ∃ α ∈ lipschitzCurves Ω L T, (w2Measure μ).support ⊆ Set.range α := by rfl

/-- Closedness of $\mathcal{D}_L$ in $\mathcal{P}_2(\mathbb{R}^d)$ when $\Omega$ is compact
(Example `ex: lipschitz`). -/
theorem isClosed_lipschitzCurveDomain {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsCompact Ω)
    {L T : ℝ} (hL : 0 ≤ L) :
    IsClosed (lipschitzCurveDomain Ω L T) := by
  refine IsSeqClosed.isClosed fun μs μ hμs hlim ↦ ?_
  let K : ℝ≥0 := ⟨L, hL⟩
  have hcurve : ∀ n, ∃ f : C(Set.Icc (0 : ℝ) T, Euc d),
      (∀ t, f t ∈ Ω) ∧ LipschitzWith K f ∧ (w2Measure (μs n)).support ⊆ Set.range f := fun n ↦ by
    obtain ⟨α, hα, hsup⟩ := mem_lipschitzCurveDomain_iff.mp (hμs n)
    have hLip : LipschitzWith K α := LipschitzWith.of_dist_le_mul fun t s ↦ by
      rw [dist_eq_norm]; exact (mem_lipschitzCurves_iff.mp hα).2 s t
    exact ⟨⟨α, hLip.continuous⟩, (mem_lipschitzCurves_iff.mp hα).1, hLip, hsup⟩
  choose f hfΩ hfLip hfsup using hcurve
  have hequi : Equicontinuous fun n ↦ ⇑(f n) := fun t ↦
    Metric.equicontinuousAt_iff.mpr fun ε hε ↦ by
      rcases eq_or_ne K 0 with hK0 | hKne
      · refine ⟨1, one_pos, fun s _ n ↦ ?_⟩
        have hd := (hfLip n).dist_le_mul t s
        simp only [hK0, NNReal.coe_zero, zero_mul] at hd; exact hd.trans_lt hε
      · refine ⟨ε / K, div_pos hε (NNReal.coe_pos.mpr hKne.bot_lt), fun s hs n ↦ ?_⟩
        calc dist (f n t) (f n s) ≤ (K : ℝ) * dist s t := by
              rw [dist_comm s t]; exact (hfLip n).dist_le_mul t s
          _ < (K : ℝ) * (ε / K) := by gcongr
          _ = ε := mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr hKne)
  obtain ⟨fLim, -, φ, hφ, hfLim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
      ⟨Ω, hΩ, fun n ↦ hfΩ n t⟩).tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  have hunif : TendstoUniformly (fun k ↦ ⇑(f (φ k))) fLim atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hfLim
  have hfLim_curve : ⇑fLim ∈ lipschitzCurves Ω L T := mem_lipschitzCurves_iff.mpr
    ⟨fun t ↦ hΩ.isClosed.mem_of_tendsto (hunif.tendsto_at t)
        (Eventually.of_forall fun k ↦ hfΩ (φ k) t),
      fun s t ↦ le_of_tendsto ((hunif.tendsto_at t).sub (hunif.tendsto_at s)).norm
        (Eventually.of_forall fun k ↦ by
          rw [← dist_eq_norm]; exact (hfLip (φ k)).dist_le_mul t s)⟩
  refine mem_lipschitzCurveDomain_iff.mpr ⟨⇑fLim, hfLim_curve, fun x hx ↦ ?_⟩
  suffices hcl : x ∈ closure (Set.range fLim) by
    rwa [(isCompact_range fLim.continuous).isClosed.closure_eq] at hcl
  rw [Metric.closure_eq_iInter_cthickening]
  refine Set.mem_iInter.mpr fun ε ↦ Set.mem_iInter.mpr fun hε ↦ ?_
  have hF_closed : IsClosed (Metric.cthickening ε (Set.range fLim)) := Metric.isClosed_cthickening
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif ε hε)
  have hw_lim : Tendsto (fun k ↦ w2Proba (μs (φ k))) atTop (𝓝 (w2Proba μ)) :=
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp
      (hlim.comp hφ.tendsto_atTop)
  have hfull_k : ∀ k ≥ N,
      (w2Proba (μs (φ k)) : Measure (Euc d)) (Metric.cthickening ε (Set.range fLim)) = 1 :=
    fun k hk ↦ by
      rw [w2Proba_toMeasure]
      exact isSupportedIn_iff.mp (isSupportedIn_of_support_subset hF_closed.measurableSet
        fun y hy ↦ by
          obtain ⟨t, rfl⟩ := hfsup (φ k) hy
          exact Metric.mem_cthickening_of_dist_le ((f (φ k)) t) (fLim t) ε (Set.range fLim)
            (Set.mem_range_self t) (by rw [dist_comm]; exact (hN k hk t).le))
  have hlimsup_one : (1 : ℝ≥0∞) ≤ Filter.limsup (fun k ↦ (w2Proba (μs (φ k)) : Measure (Euc d))
      (Metric.cthickening ε (Set.range fLim))) atTop :=
    (tendsto_const_nhds.congr'
      ((eventually_atTop.mpr ⟨N, hfull_k⟩).mono fun _ h ↦ h.symm)).limsup_eq.ge
  have hμF_one : w2Measure μ (Metric.cthickening ε (Set.range fLim)) = 1 := by
    rw [← w2Proba_toMeasure]
    exact le_antisymm prob_le_one (hlimsup_one.trans
      (MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw_lim hF_closed))
  exact (support_subset_of_isSupportedIn hF_closed (isSupportedIn_iff.mpr hμF_one)) hx

/-- A set $\Gamma \subset \mathbb{R}^2$ is monotone if $(y_1 - x_1)(y_2 - x_2) \ge 0$ for all
$(x_1, x_2), (y_1, y_2) \in \Gamma$ (Example `ex: monotone`). -/
def IsMonotoneSet (Γ : Set (Euc 2)) : Prop := ∀ x ∈ Γ, ∀ y ∈ Γ, 0 ≤ (y 0 - x 0) * (y 1 - x 1)

theorem isMonotoneSet_def (Γ : Set (Euc 2)) :
    IsMonotoneSet Γ = (∀ x ∈ Γ, ∀ y ∈ Γ, 0 ≤ (y 0 - x 0) * (y 1 - x 1)) := by rfl

@[simp, grind =]
theorem isMonotoneSet_iff {Γ : Set (Euc 2)} :
    IsMonotoneSet Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, 0 ≤ (y 0 - x 0) * (y 1 - x 1) := by rfl

/-- Domain $\mathcal{D}_{\mathrm{MON}}$ of measures in $\mathcal{P}_2(\mathbb{R}^2)$ supported
on a monotone set (Example `ex: monotone`). -/
def monotoneDomain : Set (W2Space 2) :=
  {μ | ∃ Γ : Set (Euc 2), IsMonotoneSet Γ ∧ (w2Measure μ).support ⊆ Γ}

theorem monotoneDomain_def : monotoneDomain =
    {μ | ∃ Γ : Set (Euc 2), IsMonotoneSet Γ ∧ (w2Measure μ).support ⊆ Γ} := by rfl

@[simp, grind =]
theorem mem_monotoneDomain_iff {μ : W2Space 2} :
    μ ∈ monotoneDomain ↔ IsMonotoneSet (w2Measure μ).support :=
  ⟨fun ⟨_, hΓ, hsub⟩ x hx y hy ↦ hΓ x (hsub hx) y (hsub hy),
    fun h ↦ ⟨(w2Measure μ).support, h, Subset.rfl⟩⟩

/-- Closedness of $\mathcal{D}_{\mathrm{MON}}$ in $\mathcal{P}_2(\mathbb{R}^2)$
(Example `ex: monotone`). -/
theorem isClosed_monotoneDomain : IsClosed monotoneDomain := by
  refine IsSeqClosed.isClosed fun μs μ hμs hlim ↦ ?_
  rw [mem_monotoneDomain_iff, isMonotoneSet_iff]; intro x hx y hy
  have hw_lim : Tendsto (fun n ↦ w2Proba (μs n)) atTop (𝓝 (w2Proba μ)) :=
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp hlim
  have hpos_ball : ∀ (z : Euc 2), z ∈ (w2Measure μ).support → ∀ (r : ℝ), 0 < r →
      ∀ᶠ n in atTop, (Metric.ball z r ∩ (w2Measure (μs n)).support).Nonempty := fun z hz r hr ↦ by
    have hUz : (0 : ℝ≥0∞) < (w2Proba μ : Measure (Euc 2)) (Metric.ball z r) := by
      rw [w2Proba_toMeasure]
      exact (Measure.mem_support_iff_forall z).mp hz _ (Metric.ball_mem_nhds z hr)
    refine (eventually_lt_of_lt_liminf (hUz.trans_le
      (MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw_lim
        Metric.isOpen_ball))).mono fun n hn ↦ ?_
    rw [w2Proba_toMeasure] at hn; by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : Metric.ball z r ⊆ ((w2Measure (μs n)).support)ᶜ := fun w hw hws ↦
      Set.eq_empty_iff_forall_notMem.mp hne w ⟨hw, hws⟩
    exact hn.ne' (measure_mono_null hsub Measure.measure_compl_support)
  have hpick : ∀ k : ℕ, ∃ (n : ℕ) (xk yk : Euc 2),
      xk ∈ Metric.ball x (1 / ((k : ℝ) + 1)) ∧ yk ∈ Metric.ball y (1 / ((k : ℝ) + 1)) ∧
        xk ∈ (w2Measure (μs n)).support ∧ yk ∈ (w2Measure (μs n)).support := fun k ↦ by
    have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨n, ⟨xk, hxk1, hxk2⟩, ⟨yk, hyk1, hyk2⟩⟩ :=
      ((hpos_ball x hx _ hr).and (hpos_ball y hy _ hr)).exists
    exact ⟨n, xk, yk, hxk1, hyk1, hxk2, hyk2⟩
  choose n xk yk hxk1 hyk1 hxk2 hyk2 using hpick
  have hx_tend : Tendsto xk atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (Metric.mem_ball.mp (hxk1 k)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hy_tend : Tendsto yk atTop (𝓝 y) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (Metric.mem_ball.mp (hyk1 k)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ge_of_tendsto ((((PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hy_tend).sub
      ((PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hx_tend)).mul
      (((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hy_tend).sub
        ((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hx_tend)))
    (Eventually.of_forall fun k ↦
      (mem_monotoneDomain_iff.mp (hμs (n k))) (xk k) (hxk2 k) (yk k) (hyk2 k))

/-- Domain $\mathcal{D}^m$ of discrete measures supported on at most $m$ points
(Example `ex: discrete`). -/
def discreteDomain (d m : ℕ) : Set (W2Space d) :=
  {μ | ∃ (x : Fin m → Euc d) (u : Fin m → ℝ),
    (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
      w2Measure μ = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (x i)}

theorem discreteDomain_def (d m : ℕ) :
    discreteDomain d m = {μ | ∃ (x : Fin m → Euc d) (u : Fin m → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
        w2Measure μ = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (x i)} := by rfl

@[simp, grind =]
theorem mem_discreteDomain_iff {d m : ℕ} {μ : W2Space d} :
    μ ∈ discreteDomain d m ↔ ∃ (x : Fin m → Euc d) (u : Fin m → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
        w2Measure μ = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (x i) := by rfl

/-- Domain $\mathcal{D}^m_u$ of discrete measures with fixed weights $u$
(Example `ex: discrete`). -/
def fixedWeightDiscreteDomain {d m : ℕ} (u : Fin m → ℝ) : Set (W2Space d) :=
  {μ | ∃ x : Fin m → Euc d, w2Measure μ = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (x i)}

theorem fixedWeightDiscreteDomain_def {d m : ℕ} (u : Fin m → ℝ) :
    fixedWeightDiscreteDomain u = {μ : W2Space d | ∃ x : Fin m → Euc d,
      w2Measure μ = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (x i)} := by rfl

@[simp, grind =]
theorem mem_fixedWeightDiscreteDomain_iff {d m : ℕ} {u : Fin m → ℝ} {μ : W2Space d} :
    μ ∈ fixedWeightDiscreteDomain u ↔
      ∃ x : Fin m → Euc d, w2Measure μ = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (x i) := by rfl

/-- Nonemptiness of $\mathcal{D}^m_u$ when $u_i \ge 0$ and $\sum_i u_i = 1$. -/
theorem nonempty_fixedWeightDiscreteDomain {d m : ℕ} {u : Fin m → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1) :
    (fixedWeightDiscreteDomain (d := d) u).Nonempty :=
  ⟨diracW2 (0 : Euc d), mem_fixedWeightDiscreteDomain_iff.mpr ⟨fun _ ↦ 0, by
    rw [w2Measure_diracW2, ← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hu0 i),
      hu1, ENNReal.ofReal_one, one_smul]⟩⟩

/-- Nonemptiness of $\mathcal{D}^m$ when $0 < m$. -/
theorem nonempty_discreteDomain {d m : ℕ} (hm : 0 < m) : (discreteDomain d m).Nonempty := by
  let u : Fin m → ℝ := fun i ↦ if i = ⟨0, hm⟩ then 1 else 0
  have hu0 : ∀ i, 0 ≤ u i := fun i ↦ by dsimp [u]; split_ifs <;> norm_num
  have hu1 : ∑ i, u i = 1 := by simp [u]
  obtain ⟨μ, x, hμ⟩ := nonempty_fixedWeightDiscreteDomain (d := d) hu0 hu1
  exact ⟨μ, mem_discreteDomain_iff.mpr ⟨x, u, hu0, hu1, hμ⟩⟩

/-- The $\pi$-conditional barycentric recentering preserves $\mathcal{D}^m_u$. -/
theorem barycentricMarginal_mem_fixedWeightDiscreteDomain {d m : ℕ} {u : Fin m → ℝ}
    {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    (hμ : μ ∈ fixedWeightDiscreteDomain u) (hπ : isCoupling π μ ν) :
    barycentricMarginal hπ ∈ fixedWeightDiscreteDomain u := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨x, hμeq⟩ := mem_fixedWeightDiscreteDomain_iff.mp hμ
  refine mem_fixedWeightDiscreteDomain_iff.mpr ⟨fun i ↦ barycentricMap π (x i), ?_⟩
  rw [w2Measure_barycentricMarginal hπ, hμeq,
    Measure.map_finset_sum' (measurable_barycentricMap π).aemeasurable]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Measure.map_smul _ (measurable_barycentricMap π).aemeasurable,
      Measure.map_dirac' (measurable_barycentricMap π)]

/-- The $\pi$-conditional barycentric recentering preserves $\mathcal{D}^m$. -/
theorem barycentricMarginal_mem_discreteDomain {d m : ℕ} {μ ν : W2Space d}
    {π : Measure (Euc d × Euc d)} (hμ : μ ∈ discreteDomain d m) (hπ : isCoupling π μ ν) :
    barycentricMarginal hπ ∈ discreteDomain d m := by
  obtain ⟨x, u, hu0, hu1, hμeq⟩ := mem_discreteDomain_iff.mp hμ
  obtain ⟨y, hy⟩ := mem_fixedWeightDiscreteDomain_iff.mp
    (barycentricMarginal_mem_fixedWeightDiscreteDomain
      (mem_fixedWeightDiscreteDomain_iff.mpr ⟨x, hμeq⟩) hπ)
  exact mem_discreteDomain_iff.mpr ⟨y, u, hu0, hu1, hy⟩

/-- Equivalence of the relaxed and full self-consistent problems on $\mathcal{D}^m$
(Example `ex: discrete`). -/
theorem equivalence_relaxed_and_selfConsist_discreteDomain {d m : ℕ} {μ ν : W2Space d}
    {π : Measure (Euc d × Euc d)} (hμ : μ ∈ relaxedOptSet (discreteDomain d m) ν)
    (hπ : isCoupling π μ ν) (hopt : w2Sq μ ν = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) :
    barycentricMarginal hπ ∈ relaxedOptSet (discreteDomain d m) ν ∧
      barycentricMarginal hπ ∈ selfConsistOptSet (discreteDomain d m) ν ∧
      w2Sq (barycentricMarginal hπ) ν = w2Sq μ ν ∧
      w2Variance ν - w2Variance (barycentricMarginal hπ) = w2Sq μ ν :=
  equivalence_relaxed_and_selfConsist hμ hπ hopt
    (barycentricMarginal_mem_discreteDomain (mem_relaxedOptSet_iff.mp hμ).1 hπ)

/-- Equivalence of the relaxed and full self-consistent problems on $\mathcal{D}^m_u$
(Example `ex: discrete`). -/
theorem equivalence_relaxed_and_selfConsist_fixedWeightDiscreteDomain {d m : ℕ} {u : Fin m → ℝ}
    {μ ν : W2Space d} {π : Measure (Euc d × Euc d)}
    (hμ : μ ∈ relaxedOptSet (fixedWeightDiscreteDomain u) ν)
    (hπ : isCoupling π μ ν) (hopt : w2Sq μ ν = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) :
    barycentricMarginal hπ ∈ relaxedOptSet (fixedWeightDiscreteDomain u) ν ∧
      barycentricMarginal hπ ∈ selfConsistOptSet (fixedWeightDiscreteDomain u) ν ∧
      w2Sq (barycentricMarginal hπ) ν = w2Sq μ ν ∧
      w2Variance ν - w2Variance (barycentricMarginal hπ) = w2Sq μ ν :=
  equivalence_relaxed_and_selfConsist hμ hπ hopt
    (barycentricMarginal_mem_fixedWeightDiscreteDomain (mem_relaxedOptSet_iff.mp hμ).1 hπ)

end DomainExamples

section Stability

/-! ### Instability of self-consistent denoising (Example `counterexample:stability`) -/

private def pt2 (a b : ℝ) : Euc 2 := WithLp.toLp 2 ![a, b]

private lemma inv_six_add_inv_six : (6 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ := by
  rw [← two_mul, (by norm_num : (6 : ℝ≥0∞) = 2 * 3),
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma restrict_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i).restrict A = ∑ i ∈ s, (μ i).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, Measure.restrict_add, ih]

private lemma integral_finset_sum_smul_dirac {α ι F : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Fintype ι] (w : ι → ℝ≥0∞) (p : ι → α) (hw : ∀ i, w i ≠ ∞) (f : α → F) :
    ∫ x, f x ∂(∑ i, w i • Measure.dirac (p i)) = ∑ i, (w i).toReal • f (p i) := by
  rw [integral_finsetSum_measure fun i _ ↦ (integrable_dirac (by simp)).smul_measure (hw i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_measure, integral_dirac]

private lemma hasFiniteMoment_finset_sum_dirac {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0∞) (p : ι → Euc 2) (hw : ∀ i, w i ≠ ∞) :
    TauCeti.HasFiniteMoment 2 (∑ i, w i • Measure.dirac (p i)) := by
  have : IsFiniteMeasure (∑ i, w i • Measure.dirac (p i)) :=
    ⟨by rw [FunLike.coe_sum, Finset.sum_apply]
        exact ENNReal.sum_lt_top.mpr fun i _ ↦ by simp [smul_apply, (hw i).lt_top]⟩
  have hlt : ∫⁻ y, edist (0 : Euc 2) y ^ (2 : ℝ≥0∞).toReal
      ∂(∑ i, w i • Measure.dirac (p i)) < ∞ := by
    rw [lintegral_finsetSum_measure]
    refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_edist_right.pow_const _),
      ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.mul_lt_top (hw i).lt_top (ENNReal.pow_lt_top (edist_lt_top _ _))
  exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (0 : Euc 2) _).mpr hlt.ne

/-- Angle sequence $\theta_n = \pi (1 - \frac{1}{2(n+1)})$ from
Example `counterexample:stability`. -/
def stabilityAngle (n : ℕ) : ℝ := Real.pi * (1 - 1 / (2 * ((n : ℝ) + 1)))

theorem stabilityAngle_def :
    stabilityAngle = fun n : ℕ ↦ Real.pi * (1 - 1 / (2 * ((n : ℝ) + 1))) := by rfl

theorem stabilityAngle_apply (n : ℕ) :
    stabilityAngle n = Real.pi * (1 - 1 / (2 * ((n : ℝ) + 1))) := by rfl

/-- One-step symmetric probability kernel
$\kappa_\theta(x) = \frac{1}{2}\delta_{x + (\cos\theta,\sin\theta)}
+ \frac{1}{2}\delta_{x - (\cos\theta,\sin\theta)}$
from Example `counterexample:stability`. -/
def stabilityKernel (θ : ℝ) (x : Euc 2) : Measure (Euc 2) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (x + WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (x - WithLp.toLp 2 ![Real.cos θ, Real.sin θ])

theorem stabilityKernel_def : stabilityKernel = fun θ x ↦
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (x + WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (x - WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) := by rfl

theorem stabilityKernel_apply (θ : ℝ) (x : Euc 2) : stabilityKernel θ x =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (x + WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (x - WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) := by rfl

private def fin3Pt : Fin 3 → Euc 2 | 0 => pt2 (-1) 0 | 1 => pt2 0 0 | 2 => pt2 1 0

private def stabilityMuMeas : Measure (Euc 2) :=
  ∑ i : Fin 3, (3 : ℝ≥0∞)⁻¹ • Measure.dirac (fin3Pt i)

private lemma isProbabilityMeasure_stabilityMuMeas : IsProbabilityMeasure stabilityMuMeas :=
  ⟨by rw [stabilityMuMeas, FunLike.coe_sum, Finset.sum_apply]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
        Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num [ENNReal.mul_inv_cancel]⟩

private lemma hasFiniteMoment_stabilityMuMeas : TauCeti.HasFiniteMoment 2 stabilityMuMeas :=
  hasFiniteMoment_finset_sum_dirac _ _ fun _ ↦ by simp

/-- Base measure $\mu = \frac{1}{3}(\delta_{(-1,0)} + \delta_{(0,0)} + \delta_{(1,0)})$
from Example `counterexample:stability`. -/
def stabilityMu : W2Space 2 :=
  @mkW2 2 stabilityMuMeas isProbabilityMeasure_stabilityMuMeas hasFiniteMoment_stabilityMuMeas

private lemma w2Measure_stabilityMu_sum :
    w2Measure stabilityMu = ∑ i : Fin 3, (3 : ℝ≥0∞)⁻¹ • Measure.dirac (fin3Pt i) :=
  let _ := isProbabilityMeasure_stabilityMuMeas
  w2Measure_mkW2 stabilityMuMeas hasFiniteMoment_stabilityMuMeas

theorem w2Measure_stabilityMu :
    w2Measure stabilityMu =
      (3 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 ![-1, 0]) +
        (3 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 ![0, 0]) +
        (3 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 ![1, 0]) := by
  rw [w2Measure_stabilityMu_sum, Fin.sum_univ_three]; rfl

private def stabilityNuPt (θ : ℝ) : Fin 3 × Bool → Euc 2
  | (i, true) => fin3Pt i + pt2 (Real.cos θ) (Real.sin θ)
  | (i, false) => fin3Pt i - pt2 (Real.cos θ) (Real.sin θ)

private def stabilityNuMeas (θ : ℝ) : Measure (Euc 2) :=
  ∑ q : Fin 3 × Bool, (6 : ℝ≥0∞)⁻¹ • Measure.dirac (stabilityNuPt θ q)

private lemma isProbabilityMeasure_stabilityNuMeas (θ : ℝ) :
    IsProbabilityMeasure (stabilityNuMeas θ) :=
  ⟨by rw [stabilityNuMeas, FunLike.coe_sum, Finset.sum_apply]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
        Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      norm_num [ENNReal.mul_inv_cancel]⟩

private lemma hasFiniteMoment_stabilityNuMeas (θ : ℝ) :
    TauCeti.HasFiniteMoment 2 (stabilityNuMeas θ) :=
  hasFiniteMoment_finset_sum_dirac _ _ fun _ ↦ by simp

/-- Perturbed data distribution $\nu_\theta = \kappa_\theta \circ \mu$ as a point of
$\mathcal{P}_2(\mathbb{R}^2)$ from Example `counterexample:stability`. -/
def stabilityNuOfAngle (θ : ℝ) : W2Space 2 :=
  @mkW2 2 (stabilityNuMeas θ) (isProbabilityMeasure_stabilityNuMeas θ)
    (hasFiniteMoment_stabilityNuMeas θ)

/-- Sequence $\nu_n = \kappa_{\theta_n} \circ \mu$ from Example `counterexample:stability`. -/
def stabilityNu (n : ℕ) : W2Space 2 := stabilityNuOfAngle (stabilityAngle n)

theorem stabilityNu_def : stabilityNu = fun n ↦ stabilityNuOfAngle (stabilityAngle n) := by rfl

theorem stabilityNu_apply (n : ℕ) :
    stabilityNu n = stabilityNuOfAngle (stabilityAngle n) := by rfl

/-- Limiting measure $\nu_\infty = \kappa_\pi \circ \mu$ from Example `counterexample:stability`.
-/
def stabilityNuLimit : W2Space 2 := stabilityNuOfAngle Real.pi

theorem stabilityNuLimit_def : stabilityNuLimit = stabilityNuOfAngle Real.pi := by rfl

private lemma w2Measure_stabilityNuOfAngle_sum (θ : ℝ) :
    w2Measure (stabilityNuOfAngle θ) =
      ∑ q : Fin 3 × Bool, (6 : ℝ≥0∞)⁻¹ • Measure.dirac (stabilityNuPt θ q) :=
  let _ := isProbabilityMeasure_stabilityNuMeas θ
  w2Measure_mkW2 (stabilityNuMeas θ) (hasFiniteMoment_stabilityNuMeas θ)

theorem w2Measure_stabilityNuOfAngle (θ : ℝ) :
    w2Measure (stabilityNuOfAngle θ) =
      (3 : ℝ≥0∞)⁻¹ • stabilityKernel θ (WithLp.toLp 2 ![-1, 0]) +
        (3 : ℝ≥0∞)⁻¹ • stabilityKernel θ (WithLp.toLp 2 ![0, 0]) +
        (3 : ℝ≥0∞)⁻¹ • stabilityKernel θ (WithLp.toLp 2 ![1, 0]) := by
  rw [w2Measure_stabilityNuOfAngle_sum, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h32 : (3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  simp only [Fintype.sum_bool, stabilityKernel_apply, stabilityNuPt, fin3Pt, pt2, smul_add,
    smul_smul, h32]

theorem w2Measure_stabilityNuLimit :
    w2Measure stabilityNuLimit =
      (6 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 ![-2, 0]) +
        (6 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 ![-1, 0]) +
        (3 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 ![0, 0]) +
        (6 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 ![1, 0]) +
        (6 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 ![2, 0]) := by
  rw [stabilityNuLimit_def, w2Measure_stabilityNuOfAngle_sum, Fintype.sum_prod_type,
    Fin.sum_univ_three]
  simp only [Fintype.sum_bool, stabilityNuPt, fin3Pt, pt2, Real.cos_pi, Real.sin_pi]
  have hadd : ∀ a : ℝ, WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ) + WithLp.toLp 2 ![-1, 0] =
      WithLp.toLp 2 ![a - 1, 0] := fun a ↦ by ext i; fin_cases i <;> simp [sub_eq_add_neg]
  have hsub : ∀ a : ℝ, WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ) - WithLp.toLp 2 ![-1, 0] =
      WithLp.toLp 2 ![a + 1, 0] := fun a ↦ by ext i; fin_cases i <;> simp
  rw [hadd (-1), hsub (-1), hadd 0, hsub 0, hadd 1, hsub 1]; norm_num only
  set d := fun a : ℝ ↦ (6 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ))
  have h0 : d 0 + d 0 = (3 : ℝ≥0∞)⁻¹ • Measure.dirac (WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ)) := by
    dsimp [d]; rw [← add_smul, inv_six_add_inv_six]
  rw [← h0]; change d (-2) + d 0 + (d (-1) + d 1) + (d 0 + d 2) =
    d (-2) + d (-1) + (d 0 + d 0) + d 1 + d 2
  abel

private lemma mem_monotoneDomain_of_ae_snd_eq_zero {ξ : W2Space 2}
    (h : ∀ᵐ x ∂(w2Measure ξ), x 1 = 0) : ξ ∈ monotoneDomain := by
  refine ⟨{x : Euc 2 | x 1 = 0}, fun x (hx : x 1 = 0) y (hy : y 1 = 0) ↦ by simp [hx, hy], ?_⟩
  have hcl : IsClosed {x : Euc 2 | x 1 = 0} :=
    isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const
  refine support_subset_of_isSupportedIn hcl (isSupportedIn_iff.mpr ?_)
  have htot := measure_add_measure_compl hcl.measurableSet (μ := w2Measure ξ)
  have hcompl : w2Measure ξ {x : Euc 2 | x 1 = 0}ᶜ = 0 := ae_iff.mp h
  rwa [hcompl, add_zero, measure_univ] at htot

private lemma ae_snd_eq_zero_stabilityMu : ∀ᵐ x ∂(w2Measure stabilityMu), x 1 = 0 := by
  rw [ae_iff, w2Measure_stabilityMu_sum, FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_three]
  simp [smul_apply, fin3Pt, pt2]

private lemma stabilityMu_mem_monotoneDomain : stabilityMu ∈ monotoneDomain :=
  mem_monotoneDomain_of_ae_snd_eq_zero ae_snd_eq_zero_stabilityMu

private lemma stabilityNuLimit_mem_monotoneDomain : stabilityNuLimit ∈ monotoneDomain := by
  refine mem_monotoneDomain_of_ae_snd_eq_zero ?_
  rw [ae_iff, stabilityNuLimit_def, w2Measure_stabilityNuOfAngle_sum, FunLike.coe_sum,
    Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [smul_apply, stabilityNuPt, fin3Pt, pt2, Real.cos_pi, Real.sin_pi]

private lemma stabilityMu_convexOrder_stabilityNuOfAngle (θ : ℝ) :
    convexOrder stabilityMu (stabilityNuOfAngle θ) := by
  let π : Measure (Euc 2 × Euc 2) :=
    ∑ q : Fin 3 × Bool, (6 : ℝ≥0∞)⁻¹ • Measure.dirac (fin3Pt q.1, stabilityNuPt θ q)
  have hmf : Measurable (Prod.fst : Euc 2 × Euc 2 → Euc 2) := measurable_fst
  have hms : Measurable (Prod.snd : Euc 2 × Euc 2 → Euc 2) := measurable_snd
  have hcp : isCoupling π stabilityMu (stabilityNuOfAngle θ) := isCoupling_iff.mpr
    ⟨by rw [Measure.fst, Measure.map_finset_sum' hmf.aemeasurable, Fintype.sum_prod_type,
          w2Measure_stabilityMu_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_bool, Measure.map_smul _ hmf.aemeasurable,
          Measure.map_smul _ hmf.aemeasurable, Measure.map_dirac' hmf, Measure.map_dirac' hmf,
          ← add_smul, inv_six_add_inv_six],
      by rw [Measure.snd, Measure.map_finset_sum' hms.aemeasurable,
          w2Measure_stabilityNuOfAngle_sum]
         exact Finset.sum_congr rfl fun q _ ↦ by
           rw [Measure.map_smul _ hms.aemeasurable, Measure.map_dirac' hms]⟩
  have hm : isMartingaleCoupling π stabilityMu (stabilityNuOfAngle θ) := by
    rw [isMartingaleCoupling_iff,
      ProbabilityTheory.isMartingaleCouplingMeasure_iff_forall_setIntegral_eq]
    refine ⟨hcp, inferInstance, w2Measure_integrable_id _, w2Measure_integrable_id _,
      fun s hs ↦ ?_⟩
    classical
    rw [restrict_finset_sum, integral_finsetSum_measure fun q _ ↦
        ((integrable_dirac (by simp)).smul_measure (by simp)).integrableOn,
      w2Measure_stabilityMu_sum, restrict_finset_sum, integral_finsetSum_measure fun i _ ↦
        ((integrable_dirac (by simp)).smul_measure (by simp)).integrableOn, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm1 : MeasurableSet (s ×ˢ (Set.univ : Set (Euc 2))) := hs.prod MeasurableSet.univ
    rw [Fintype.sum_bool, Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_smul,
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      setIntegral_dirac' (by fun_prop) _ hm1, setIntegral_dirac' (by fun_prop) _ hm1,
      setIntegral_dirac' (by fun_prop) _ hs]
    by_cases hi : fin3Pt i ∈ s
    · simp only [Set.mem_prod, Set.mem_univ, and_true, hi, ↓reduceIte, stabilityNuPt, ← smul_add,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    · simp [hi]
  exact exists_isMartingaleCoupling_iff_convexOrder.mp ⟨π, hm⟩

private lemma w2Mean_stabilityMu : w2Mean stabilityMu = 0 := by
  rw [w2Mean_apply, w2Measure_stabilityMu_sum,
    integral_finset_sum_smul_dirac _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  ext j; fin_cases j <;> simp [fin3Pt, pt2]

private lemma w2Variance_stabilityMu : w2Variance stabilityMu = 2 / 3 := by
  rw [w2Variance_eq_secondMoment_sub_norm_mean_sq, w2Mean_stabilityMu, norm_zero, sq, mul_zero,
    sub_zero, w2SecondMoment_apply, w2Measure_stabilityMu_sum,
    integral_finset_sum_smul_dirac _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  simp only [fin3Pt, pt2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num

private lemma w2Mean_stabilityNuOfAngle (θ : ℝ) : w2Mean (stabilityNuOfAngle θ) = 0 :=
  (w2Mean_eq_of_convexOrder (stabilityMu_convexOrder_stabilityNuOfAngle θ)).symm.trans
    w2Mean_stabilityMu

private lemma coord_memLp (ξ : W2Space 2) (i : Fin 2) :
    MemLp (fun x : Euc 2 ↦ x i) 2 (w2Measure ξ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (w2Measure_memLp_id ξ)

private lemma coord_integral_eq_zero {ξ : W2Space 2} (hmean : w2Mean ξ = 0) (i : Fin 2) :
    ∫ x : Euc 2, x i ∂(w2Measure ξ) = 0 := by
  have h0 : ∫ x : Euc 2, x ∂(w2Measure ξ) = 0 := by rwa [← w2Mean_apply]
  simpa [h0] using (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (w2Measure_integrable_id ξ)

private lemma w2Variance_eq_sum_coord_sq {ξ : W2Space 2} (hmean : w2Mean ξ = 0) :
    w2Variance ξ =
      ∫ x : Euc 2, x 0 ^ 2 ∂(w2Measure ξ) + ∫ x : Euc 2, x 1 ^ 2 ∂(w2Measure ξ) := by
  rw [w2Variance_eq_secondMoment_sub_norm_mean_sq, hmean, norm_zero, sq, mul_zero, sub_zero,
    w2SecondMoment_apply, ← integral_add (by simpa using (coord_memLp ξ 0).integrable_sq)
      (by simpa using (coord_memLp ξ 1).integrable_sq)]
  congr 1; ext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma integral_linComb_sq_le_and_expand {ξ η : W2Space 2} (hξc : convexOrder ξ η)
    (c : ℝ) :
    ∫ x : Euc 2, (x 0 + c * x 1) ^ 2 ∂(w2Measure ξ) ≤
        ∫ y : Euc 2, (y 0 + c * y 1) ^ 2 ∂(w2Measure η) ∧
      ∫ x : Euc 2, (x 0 + c * x 1) ^ 2 ∂(w2Measure ξ) =
        ∫ x : Euc 2, x 0 ^ 2 ∂(w2Measure ξ) +
          2 * c * ∫ x : Euc 2, x 0 * x 1 ∂(w2Measure ξ) +
          c ^ 2 * ∫ x : Euc 2, x 1 ^ 2 ∂(w2Measure ξ) := by
  have hL_conv : ConvexOn ℝ Set.univ (fun x : Euc 2 ↦ (x 0 + c * x 1) ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have h := (even_two.convexOn_pow (𝕜 := ℝ)).2 (mem_univ (x 0 + c * x 1))
        (mem_univ (y 0 + c * y 1)) ha hb hab
      have hlin : (a • x + b • y) 0 + c * (a • x + b • y) 1 =
          a * (x 0 + c * x 1) + b * (y 0 + c * y 1) := by simp; ring
      simpa only [smul_eq_mul, hlin] using h⟩
  have hL_int : ∀ ζ : W2Space 2,
      Integrable (fun x : Euc 2 ↦ (x 0 + c * x 1) ^ 2) (w2Measure ζ) := fun ζ ↦ by
    simpa using ((coord_memLp ζ 0).add ((coord_memLp ζ 1).const_mul c)).integrable_sq
  have h0sq : Integrable (fun x : Euc 2 ↦ x 0 ^ 2) (w2Measure ξ) := by
    simpa using (coord_memLp ξ 0).integrable_sq
  have h1sq : Integrable (fun x : Euc 2 ↦ x 1 ^ 2) (w2Measure ξ) := by
    simpa using (coord_memLp ξ 1).integrable_sq
  have h01 : Integrable (fun x : Euc 2 ↦ x 0 * x 1) (w2Measure ξ) :=
    (coord_memLp ξ 0).integrable_mul (coord_memLp ξ 1)
  have hL_cont : Continuous (fun x : Euc 2 ↦ (x 0 + c * x 1) ^ 2) :=
    ((PiLp.continuous_apply 2 _ 0).add (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).pow 2
  refine ⟨(convexOrder_iff.mp hξc).integral_le hL_conv hL_cont (hL_int ξ) (hL_int η), ?_⟩
  have hfun : (fun x : Euc 2 ↦ (x 0 + c * x 1) ^ 2) =
      fun x ↦ (x 0 ^ 2 + 2 * c * (x 0 * x 1)) + c ^ 2 * x 1 ^ 2 := by ext x; ring
  have h0a : Integrable (fun x : Euc 2 ↦ x 0 ^ 2 + 2 * c * (x 0 * x 1)) (w2Measure ξ) :=
    h0sq.add (h01.const_mul (2 * c))
  rw [hfun, integral_add h0a (h1sq.const_mul (c ^ 2)), integral_add h0sq (h01.const_mul (2 * c)),
    integral_const_mul, integral_const_mul]

private lemma integral_prod_sub_mul_eq {ξ : W2Space 2} (hmean : w2Mean ξ = 0) :
    Integrable (fun p : Euc 2 × Euc 2 ↦ (p.2 0 - p.1 0) * (p.2 1 - p.1 1))
        ((w2Measure ξ).prod (w2Measure ξ)) ∧
      ∫ p : Euc 2 × Euc 2, (p.2 0 - p.1 0) * (p.2 1 - p.1 1)
        ∂((w2Measure ξ).prod (w2Measure ξ)) = 2 * ∫ x : Euc 2, x 0 * x 1 ∂(w2Measure ξ) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).integrable_comp (w2Measure_integrable_id ξ)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).integrable_comp (w2Measure_integrable_id ξ)
  have h01 := (coord_memLp ξ 0).integrable_mul (coord_memLp ξ 1)
  have ha : Integrable (fun p : Euc 2 × Euc 2 ↦ p.2 0 * p.2 1)
      ((w2Measure ξ).prod (w2Measure ξ)) := h01.comp_snd _
  have hb : Integrable (fun p : Euc 2 × Euc 2 ↦ p.2 0 * p.1 1)
      ((w2Measure ξ).prod (w2Measure ξ)) := by simpa [mul_comm] using h1.mul_prod h0
  have hc : Integrable (fun p : Euc 2 × Euc 2 ↦ p.1 0 * p.2 1)
      ((w2Measure ξ).prod (w2Measure ξ)) := h0.mul_prod h1
  have hd : Integrable (fun p : Euc 2 × Euc 2 ↦ p.1 0 * p.1 1)
      ((w2Measure ξ).prod (w2Measure ξ)) := h01.comp_fst _
  have hab : Integrable (fun p : Euc 2 × Euc 2 ↦ p.2 0 * p.2 1 - p.2 0 * p.1 1)
      ((w2Measure ξ).prod (w2Measure ξ)) := ha.sub hb
  have habc : Integrable (fun p : Euc 2 × Euc 2 ↦ p.2 0 * p.2 1 - p.2 0 * p.1 1 - p.1 0 * p.2 1)
      ((w2Measure ξ).prod (w2Measure ξ)) := hab.sub hc
  have hfun : (fun p : Euc 2 × Euc 2 ↦ (p.2 0 - p.1 0) * (p.2 1 - p.1 1)) =
      fun p ↦ p.2 0 * p.2 1 - p.2 0 * p.1 1 - p.1 0 * p.2 1 + p.1 0 * p.1 1 := by ext p; ring
  have hmul_b : ∫ p : Euc 2 × Euc 2, p.2 0 * p.1 1 ∂((w2Measure ξ).prod (w2Measure ξ)) =
      (∫ x : Euc 2, x 1 ∂(w2Measure ξ)) * ∫ y : Euc 2, y 0 ∂(w2Measure ξ) := by
    simpa [mul_comm] using integral_prod_mul (f := fun x : Euc 2 ↦ x 1)
      (g := fun y : Euc 2 ↦ y 0) (μ := w2Measure ξ) (ν := w2Measure ξ)
  refine ⟨by rw [hfun]; exact habc.add hd, ?_⟩
  rw [hfun, integral_add habc hd, integral_sub hab hc, integral_sub ha hb,
    MeasureTheory.integral_prod _ ha, MeasureTheory.integral_prod _ hd, hmul_b,
    integral_prod_mul (f := fun x : Euc 2 ↦ x 0) (g := fun y : Euc 2 ↦ y 1)
      (μ := w2Measure ξ) (ν := w2Measure ξ)]
  simp [integral_const, coord_integral_eq_zero hmean 0, coord_integral_eq_zero hmean 1]; ring

private lemma ae_mem_support_w2Measure (ξ : W2Space 2) :
    ∀ᵐ x ∂(w2Measure ξ), x ∈ (w2Measure ξ).support :=
  ae_iff.mpr (Measure.measure_compl_support (μ := w2Measure ξ))

private lemma ae_prod_monotone_nonneg {ξ : W2Space 2} (hξ : ξ ∈ monotoneDomain) :
    ∀ᵐ p : Euc 2 × Euc 2 ∂((w2Measure ξ).prod (w2Measure ξ)),
      0 ≤ (p.2 0 - p.1 0) * (p.2 1 - p.1 1) :=
  ((Measure.quasiMeasurePreserving_fst.ae (ae_mem_support_w2Measure ξ)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_mem_support_w2Measure ξ))).mono fun p hp ↦
      (mem_monotoneDomain_iff.mp hξ) p.1 hp.1 p.2 hp.2

private lemma integral_coord_prod_nonneg_of_monotone {ξ : W2Space 2}
    (hξ : ξ ∈ monotoneDomain) (hmean : w2Mean ξ = 0) :
    0 ≤ ∫ x : Euc 2, x 0 * x 1 ∂(w2Measure ξ) := by
  linarith [integral_nonneg_of_ae (ae_prod_monotone_nonneg hξ),
    (integral_prod_sub_mul_eq hmean).2]

private lemma ae_coord_eq_zero_of_monotone_cov_zero {ξ : W2Space 2}
    (hξM : ξ ∈ monotoneDomain) (hmean : w2Mean ξ = 0)
    (hcov : ∫ x : Euc 2, x 0 * x 1 ∂(w2Measure ξ) = 0) :
    (∀ᵐ x ∂(w2Measure ξ), x 0 = 0) ∨ (∀ᵐ x ∂(w2Measure ξ), x 1 = 0) := by
  obtain ⟨hint, heq⟩ := integral_prod_sub_mul_eq hmean
  have hprod_ae_zero : ∀ᵐ p : Euc 2 × Euc 2 ∂((w2Measure ξ).prod (w2Measure ξ)),
      (p.2 0 - p.1 0) * (p.2 1 - p.1 1) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_prod_monotone_nonneg hξM) hint).mp (by linarith)
  have hsupp_zero : ∀ p ∈ (w2Measure ξ).support, ∀ q ∈ (w2Measure ξ).support,
      (q 0 - p 0) * (q 1 - p 1) = 0 := fun p hp q hq ↦ by
    by_contra hne
    have hcont : Continuous (fun z : Euc 2 × Euc 2 ↦ (z.2 0 - z.1 0) * (z.2 1 - z.1 1)) :=
      (((PiLp.continuous_apply 2 _ 0).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).mul
        (((PiLp.continuous_apply 2 _ 1).comp continuous_snd).sub
          ((PiLp.continuous_apply 2 _ 1).comp continuous_fst))
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := isOpen_prod_iff.mp (isOpen_ne.preimage hcont) p q hne
    have hmUV : 0 < ((w2Measure ξ).prod (w2Measure ξ)) (U ×ˢ V) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos ((Measure.mem_support_iff_forall p).mp hp U (hU.mem_nhds hpU)).ne'
        ((Measure.mem_support_iff_forall q).mp hq V (hV.mem_nhds hqV)).ne'
    exact hmUV.ne' (measure_mono_null hUV (ae_iff.mp hprod_ae_zero))
  have hconst_zero : ∀ (i : Fin 2) (a : ℝ), (∀ p ∈ (w2Measure ξ).support, p i = a) →
      ∀ᵐ x ∂(w2Measure ξ), x i = 0 := fun i a ha ↦ by
    have hXi : ∀ᵐ x ∂(w2Measure ξ), x i = a := (ae_mem_support_w2Measure ξ).mono ha
    have ha0 : a = 0 := by
      have h1 : ∫ x : Euc 2, x i ∂(w2Measure ξ) = a := by
        rw [integral_congr_ae hXi, integral_const, probReal_univ, one_smul]
      linarith [coord_integral_eq_zero hmean i]
    exact hXi.mono fun _ hx ↦ hx.trans ha0
  by_cases h1eq : ∀ p ∈ (w2Measure ξ).support, ∀ q ∈ (w2Measure ξ).support, p 0 = q 0
  · obtain ⟨p₀, hp₀⟩ : ((w2Measure ξ).support).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h1 := Measure.measure_compl_support (μ := w2Measure ξ)
      rw [hempty, Set.compl_empty, measure_univ] at h1; exact one_ne_zero h1
    exact Or.inl (hconst_zero 0 (p₀ 0) fun p hp ↦ h1eq p hp p₀ hp₀)
  · push Not at h1eq
    obtain ⟨p₀, hp₀, q₀, hq₀, hpq⟩ := h1eq
    refine Or.inr (hconst_zero 1 (p₀ 1) fun r hr ↦ ?_)
    have h01 : q₀ 1 = p₀ 1 := (mul_eq_zero.mp (hsupp_zero p₀ hp₀ q₀ hq₀)).elim
      (fun h ↦ (hpq (sub_eq_zero.mp h).symm).elim) sub_eq_zero.mp
    by_cases hr0 : r 0 = p₀ 0
    · exact (mul_eq_zero.mp (hsupp_zero q₀ hq₀ r hr)).elim
        (fun h ↦ (hpq (hr0.symm.trans (sub_eq_zero.mp h))).elim)
        (fun h ↦ (sub_eq_zero.mp h).trans h01)
    · exact (mul_eq_zero.mp (hsupp_zero p₀ hp₀ r hr)).elim
        (fun h ↦ (hr0 (sub_eq_zero.mp h)).elim) sub_eq_zero.mp

private lemma stabilityAngle_cos_sin_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < Real.sin (stabilityAngle n) ∧
      Real.sin (stabilityAngle n) ≤ -Real.cos (stabilityAngle n) ∧
      Real.sin (stabilityAngle n) ^ 2 ≤ 1 / 2 := by
  set α : ℝ := Real.pi / (2 * ((n : ℝ) + 1)) with hα_def
  have hθ : stabilityAngle n = Real.pi - α := by rw [stabilityAngle_apply, hα_def]; ring
  have hα_pos : 0 < α := by positivity
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hα_le : α ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  rw [hθ, Real.sin_pi_sub, Real.cos_pi_sub, neg_neg]
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hsin_le_cos : Real.sin α ≤ Real.cos α := by
    have hmono : Real.sin α ≤ Real.sin (Real.pi / 2 - α) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith)
    rwa [Real.sin_pi_div_two_sub] at hmono
  exact ⟨hsin_pos, hsin_le_cos, by nlinarith [Real.sin_sq_add_cos_sq α, hsin_pos, hsin_le_cos]⟩

/-- For every $n \ge 1$, the unique maximizer of variance on
$\mathcal{D}_{\mathrm{MON}} \cap \mathcal{M}_{\nu_n}$ is $\mu$
(Example `counterexample:stability`). -/
theorem maxVarOptSet_monotoneDomain_stabilityNu {n : ℕ} (hn : 1 ≤ n) :
    maxVarOptSet monotoneDomain (stabilityNu n) = {stabilityMu} := by
  set θ : ℝ := stabilityAngle n
  obtain ⟨hsin_pos, hsin_le_negcos, hsin_sq_le⟩ := stabilityAngle_cos_sin_bounds hn
  set c : ℝ := -Real.cos θ / Real.sin θ with hc_def
  have hc_ge_one : 1 ≤ c := (one_le_div hsin_pos).mpr hsin_le_negcos
  have hc_pos : 0 < c := by linarith
  have hc2_ge : 1 ≤ c ^ 2 := by nlinarith only [hc_ge_one]
  have hcancel : Real.cos θ + c * Real.sin θ = 0 := by
    rw [hc_def, div_mul_cancel₀ _ hsin_pos.ne', add_neg_cancel]
  have hL_pt : ∀ (i : Fin 3) (b : Bool),
      stabilityNuPt θ (i, b) 0 + c * stabilityNuPt θ (i, b) 1 = fin3Pt i 0 := fun i b ↦ by
    cases b <;> fin_cases i <;> simp [stabilityNuPt, fin3Pt, pt2] <;> linarith
  have hL_nu_sq : ∫ y : Euc 2, (y 0 + c * y 1) ^ 2 ∂(w2Measure (stabilityNu n)) = 2 / 3 := by
    rw [stabilityNu_apply, w2Measure_stabilityNuOfAngle_sum,
      integral_finset_sum_smul_dirac _ _ (fun _ ↦ by simp), Fintype.sum_prod_type,
      Fin.sum_univ_three]
    change ∑ x : Bool, _ + ∑ x : Bool, _ + ∑ x : Bool, _ = 2 / 3
    simp only [Fintype.sum_bool, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [hL_pt 0 true, hL_pt 0 false, hL_pt 1 true, hL_pt 1 false, hL_pt 2 true, hL_pt 2 false]
    simp only [fin3Pt, pt2, PiLp.toLp_apply, Matrix.cons_val_zero]; norm_num
  have hY2_nu_sq : ∫ y : Euc 2, y 1 ^ 2 ∂(w2Measure (stabilityNu n)) = Real.sin θ ^ 2 := by
    rw [stabilityNu_apply, w2Measure_stabilityNuOfAngle_sum,
      integral_finset_sum_smul_dirac _ _ (fun _ ↦ by simp), Fintype.sum_prod_type,
      Fin.sum_univ_three]
    simp only [Fintype.sum_bool, stabilityNuPt, fin3Pt, pt2, PiLp.add_apply, PiLp.sub_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]; ring
  have hL_map : (w2Measure (stabilityNu n)).map (fun y : Euc 2 ↦ y 0 + c * y 1) =
      (w2Measure stabilityMu).map (fun x : Euc 2 ↦ x 0) := by
    have hmL : Measurable (fun y : Euc 2 ↦ y 0 + c * y 1) :=
      (PiLp.continuous_apply 2 _ 0).measurable.add
        (measurable_const.mul (PiLp.continuous_apply 2 _ 1).measurable)
    have hm0 : Measurable (fun x : Euc 2 ↦ x 0) := (PiLp.continuous_apply 2 _ 0).measurable
    rw [stabilityNu_apply, w2Measure_stabilityNuOfAngle_sum, w2Measure_stabilityMu_sum,
      Measure.map_finset_sum' hmL.aemeasurable, Measure.map_finset_sum' hm0.aemeasurable,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Fintype.sum_bool, Measure.map_smul _ hmL.aemeasurable,
        Measure.map_smul _ hmL.aemeasurable, Measure.map_smul _ hm0.aemeasurable,
        Measure.map_dirac' hmL, Measure.map_dirac' hmL, Measure.map_dirac' hm0,
        hL_pt i true, hL_pt i false, ← add_smul, inv_six_add_inv_six]
  have hvar_bound : ∀ ξ ∈ monotoneDomain, convexOrder ξ (stabilityNu n) →
      w2Variance ξ ≤ 2 / 3 := fun ξ hξM hξc ↦ by
    have hmean_ξ := (w2Mean_eq_of_convexOrder hξc).trans (w2Mean_stabilityNuOfAngle θ)
    obtain ⟨hL_le0, hexpand⟩ := integral_linComb_sq_le_and_expand hξc c
    have h1sq_nn : 0 ≤ ∫ x : Euc 2, x 1 ^ 2 ∂(w2Measure ξ) := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith only [w2Variance_eq_sum_coord_sq hmean_ξ, hexpand, hL_le0.trans_eq hL_nu_sq,
      integral_coord_prod_nonneg_of_monotone hξM hmean_ξ, h1sq_nn, hc_pos, hc2_ge]
  ext ξ; simp only [mem_maxVarOptSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hξM, hξc, hmax⟩
    have hvar_eq23 : w2Variance ξ = 2 / 3 := le_antisymm (hvar_bound ξ hξM hξc)
      (by rw [← w2Variance_stabilityMu]
          exact hmax stabilityMu stabilityMu_mem_monotoneDomain
            (stabilityMu_convexOrder_stabilityNuOfAngle θ))
    have hmean_ξ := (w2Mean_eq_of_convexOrder hξc).trans (w2Mean_stabilityNuOfAngle θ)
    obtain ⟨hL_le0, hexpand⟩ := integral_linComb_sq_le_and_expand hξc c
    have hL_le := hL_le0.trans_eq hL_nu_sq
    have hvar_split := (w2Variance_eq_sum_coord_sq hmean_ξ).symm.trans hvar_eq23
    have hcov_nn := integral_coord_prod_nonneg_of_monotone hξM hmean_ξ
    have h1sq_nn : 0 ≤ ∫ x : Euc 2, x 1 ^ 2 ∂(w2Measure ξ) := integral_nonneg fun _ ↦ sq_nonneg _
    have hcov_zero : ∫ x : Euc 2, x 0 * x 1 ∂(w2Measure ξ) = 0 := by
      nlinarith only [hvar_split, hL_le, hexpand, hcov_nn, h1sq_nn, hc_pos, hc2_ge]
    have hL_eq : ∫ x : Euc 2, (x 0 + c * x 1) ^ 2 ∂(w2Measure ξ) = 2 / 3 := by
      have hmul : ∫ x : Euc 2, x 1 ^ 2 ∂(w2Measure ξ) ≤
          c ^ 2 * ∫ x : Euc 2, x 1 ^ 2 ∂(w2Measure ξ) := by nlinarith only [hc2_ge, h1sq_nn]
      rw [hcov_zero, mul_zero, add_zero] at hexpand
      linarith only [hL_le, hvar_split, hexpand, hmul]
    have hX2_ae : ∀ᵐ x ∂(w2Measure ξ), x 1 = 0 :=
      (ae_coord_eq_zero_of_monotone_cov_zero hξM hmean_ξ hcov_zero).elim (fun hX0_ae ↦ by
        have hX0_sq_zero : ∫ x : Euc 2, x 0 ^ 2 ∂(w2Measure ξ) = 0 := by
          have hae0 : (fun x : Euc 2 ↦ x 0 ^ 2) =ᵐ[w2Measure ξ] fun _ ↦ (0 : ℝ) :=
            hX0_ae.mono fun x hx ↦ by simp [hx]
          rw [integral_congr_ae hae0, integral_zero]
        have hY2_conv : ConvexOn ℝ Set.univ (fun x : Euc 2 ↦ x 1 ^ 2) :=
          ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
            simpa using (even_two.convexOn_pow (𝕜 := ℝ)).2 (mem_univ (x 1)) (mem_univ (y 1))
              ha hb hab⟩
        have hX2_le : ∫ x : Euc 2, x 1 ^ 2 ∂(w2Measure ξ) ≤ 1 / 2 :=
          (((convexOrder_iff.mp hξc).integral_le hY2_conv ((PiLp.continuous_apply 2 _ 1).pow 2)
            (by simpa using (coord_memLp ξ 1).integrable_sq)
            (by simpa using (coord_memLp (stabilityNu n) 1).integrable_sq)).trans_eq
            hY2_nu_sq).trans hsin_sq_le
        linarith only [hvar_split, hX0_sq_zero, hX2_le]) id
    obtain ⟨π, hπ⟩ := exists_isMartingaleCoupling_iff_convexOrder.mpr hξc
    have hm_π := isMartingaleCoupling_iff.mp hπ
    have hc_π := hm_π.isCoupling
    have : IsProbabilityMeasure π := hc_π.isProbabilityMeasure
    let L : Euc 2 →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have h1L : MemLp (fun z : Euc 2 × Euc 2 ↦ L z.1) 2 π :=
      (L.comp_memLp' (w2Measure_memLp_id ξ)).comp_measurePreserving hc_π.measurePreserving_fst
    have h2L : MemLp (fun z : Euc 2 × Euc 2 ↦ L z.2) 2 π :=
      (L.comp_memLp' (w2Measure_memLp_id (stabilityNu n))).comp_measurePreserving
        hc_π.measurePreserving_snd
    have hLsq_meas : ∀ ζ : W2Space 2,
        AEStronglyMeasurable (fun x : Euc 2 ↦ L x ^ 2) (w2Measure ζ) :=
      fun _ ↦ (L.continuous.pow 2).aestronglyMeasurable
    have hdiff_zero : ∫ z : Euc 2 × Euc 2, (L z.2 - L z.1) ^ 2 ∂π = 0 := by
      have h12 : Integrable (fun z : Euc 2 × Euc 2 ↦ L z.1 * L z.2) π := h1L.integrable_mul h2L
      have hcross : ∫ z : Euc 2 × Euc 2, L z.1 * L z.2 ∂π =
          ∫ z : Euc 2 × Euc 2, L z.1 ^ 2 ∂π := by
        have hmean_ck : ∀ᵐ x ∂π.fst, ∫ y : Euc 2, y ∂(π.condKernel x) = x := by
          have h0 := hm_π.ae_integral_condKernel_eq; rwa [← hc_π.fst_eq] at h0
        rw [← Measure.integral_condKernel h12]
        have hcongr : (fun x : Euc 2 ↦ ∫ y : Euc 2, L x * L y ∂(π.condKernel x)) =ᵐ[π.fst]
            fun x : Euc 2 ↦ L x ^ 2 := by
          filter_upwards [(hc_π.integrable_comp_snd (w2Measure_integrable_id _)).condKernel_ae,
            hmean_ck] with x hx_int hx_mean
          rw [integral_const_mul, L.integral_comp_comm (by simpa using hx_int), hx_mean, sq]
        rw [integral_congr_ae hcongr, hc_π.fst_eq, ← hc_π.integral_comp_fst (hLsq_meas ξ)]
      have hsq21 : Integrable (fun z : Euc 2 × Euc 2 ↦ L z.2 ^ 2 + L z.1 ^ 2) π :=
        h2L.integrable_sq.add h1L.integrable_sq
      have hexp : (fun z : Euc 2 × Euc 2 ↦ (L z.2 - L z.1) ^ 2) =
          fun z ↦ (L z.2 ^ 2 + L z.1 ^ 2) - 2 * (L z.1 * L z.2) := by ext z; ring
      rw [hexp, integral_sub hsq21 (h12.const_mul 2),
        integral_add h2L.integrable_sq h1L.integrable_sq, integral_const_mul, hcross,
        hc_π.integral_comp_snd (hLsq_meas (stabilityNu n)), hc_π.integral_comp_fst (hLsq_meas ξ)]
      linarith only [show ∫ x : Euc 2, L x ^ 2 ∂(w2Measure ξ) = 2 / 3 by simpa [L] using hL_eq,
        show ∫ y : Euc 2, L y ^ 2 ∂(w2Measure (stabilityNu n)) = 2 / 3 by
          simpa [L] using hL_nu_sq]
    have hL_ae_eq : ∀ᵐ z : Euc 2 × Euc 2 ∂π, L z.2 = L z.1 :=
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all π fun _ ↦ sq_nonneg _)
        (h2L.sub h1L).integrable_sq).mp hdiff_zero).mono fun _ hz ↦
          sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hξ0_eq : (w2Measure ξ).map (fun x : Euc 2 ↦ x 0) =
        (w2Measure stabilityMu).map (fun x : Euc 2 ↦ x 0) := by
      have hL_x0 : (fun x : Euc 2 ↦ x 0) =ᵐ[w2Measure ξ] fun x ↦ L x :=
        hX2_ae.mono fun x hx ↦ by simp [L, hx]
      have hcomp_ae : (⇑L ∘ Prod.fst : Euc 2 × Euc 2 → ℝ) =ᵐ[π] ⇑L ∘ Prod.snd :=
        hL_ae_eq.mono fun _ hz ↦ hz.symm
      rw [Measure.map_congr hL_x0, ← hc_π.fst_eq, Measure.fst,
        Measure.map_map L.continuous.measurable measurable_fst, Measure.map_congr hcomp_ae,
        ← Measure.map_map L.continuous.measurable measurable_snd, ← Measure.snd, hc_π.snd_eq]
      exact (show (⇑L : Euc 2 → ℝ) = fun y ↦ y 0 + c * y 1 by ext y; simp [L]) ▸ hL_map
    apply w2_ext
    have hlift : Measurable (fun t : ℝ ↦ pt2 t 0) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦ by
        fin_cases i <;> [exact measurable_id; exact measurable_const])
    have hmap_id : ∀ ζ : W2Space 2, (∀ᵐ x ∂(w2Measure ζ), x 1 = 0) →
        (w2Measure ζ).map (fun x : Euc 2 ↦ pt2 (x 0) 0) = w2Measure ζ := fun ζ hζ ↦ by
      have hae : (fun x : Euc 2 ↦ pt2 (x 0) 0) =ᵐ[w2Measure ζ] id :=
        hζ.mono fun x hx ↦ by ext i; fin_cases i <;> simp [pt2, hx]
      rw [Measure.map_congr hae, Measure.map_id]
    rw [← hmap_id ξ hX2_ae, ← hmap_id stabilityMu ae_snd_eq_zero_stabilityMu]
    change (w2Measure ξ).map ((fun t : ℝ ↦ pt2 t 0) ∘ fun x : Euc 2 ↦ x 0) =
      (w2Measure stabilityMu).map ((fun t : ℝ ↦ pt2 t 0) ∘ fun x : Euc 2 ↦ x 0)
    rw [← Measure.map_map hlift (PiLp.continuous_apply 2 _ 0).measurable,
      ← Measure.map_map hlift (PiLp.continuous_apply 2 _ 0).measurable, hξ0_eq]
  · rintro rfl
    exact ⟨stabilityMu_mem_monotoneDomain, stabilityMu_convexOrder_stabilityNuOfAngle θ,
      fun ξ hξM hξc ↦ by rw [w2Variance_stabilityMu]; exact hvar_bound ξ hξM hξc⟩

/-- In the limit $n \to \infty$, $\nu_\infty \in \mathcal{D}_{\mathrm{MON}}$, so
$\nu_\infty$ is the unique variance maximizer on
$\mathcal{D}_{\mathrm{MON}} \cap \mathcal{M}_{\nu_\infty}$
(Example `counterexample:stability`). -/
theorem maxVarOptSet_monotoneDomain_stabilityNuLimit :
    maxVarOptSet monotoneDomain stabilityNuLimit = {stabilityNuLimit} := by
  ext ξ; simp only [mem_maxVarOptSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hξc, hmax⟩
    have hvar_eq : w2Variance ξ = w2Variance stabilityNuLimit :=
      le_antisymm (w2Variance_le_of_convexOrder hξc)
        (hmax stabilityNuLimit stabilityNuLimit_mem_monotoneDomain (convexOrder_refl _))
    obtain ⟨π, hπ⟩ := exists_isMartingaleCoupling_iff_convexOrder.mpr hξc
    exact w2Sq_eq_zero_iff.mp (le_antisymm ((w2Sq_le_integral
      (isCoupling_iff.mpr (isMartingaleCoupling_iff.mp hπ).isCoupling)).trans_eq
      ((integral_norm_sub_sq_eq_variance_sub_of_isMartingaleCoupling hπ).trans (by linarith)))
      (w2Sq_nonneg _ _))
  · rintro rfl
    exact ⟨stabilityNuLimit_mem_monotoneDomain, convexOrder_refl _,
      fun _ _ hξc ↦ w2Variance_le_of_convexOrder hξc⟩

/-- Convergence $\nu_n \to \nu_\infty$ in $\mathcal{P}_2(\mathbb{R}^2)$
(Example `counterexample:stability`). -/
theorem tendsto_stabilityNu : Tendsto stabilityNu atTop (𝓝 stabilityNuLimit) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist_le : ∀ n : ℕ, dist (stabilityNu n) stabilityNuLimit ≤
      ‖pt2 (Real.cos (stabilityAngle n)) (Real.sin (stabilityAngle n)) - pt2 (-1) 0‖ := fun n ↦ by
    let π : Measure (Euc 2 × Euc 2) := ∑ q : Fin 3 × Bool,
      (6 : ℝ≥0∞)⁻¹ • Measure.dirac (stabilityNuPt (stabilityAngle n) q, stabilityNuPt Real.pi q)
    have hmf : Measurable (Prod.fst : Euc 2 × Euc 2 → Euc 2) := measurable_fst
    have hms : Measurable (Prod.snd : Euc 2 × Euc 2 → Euc 2) := measurable_snd
    have hcp : isCoupling π (stabilityNu n) stabilityNuLimit := isCoupling_iff.mpr
      ⟨by rw [Measure.fst, Measure.map_finset_sum' hmf.aemeasurable, stabilityNu_apply,
            w2Measure_stabilityNuOfAngle_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Measure.map_smul _ hmf.aemeasurable, Measure.map_dirac' hmf],
        by rw [Measure.snd, Measure.map_finset_sum' hms.aemeasurable, stabilityNuLimit_def,
            w2Measure_stabilityNuOfAngle_sum]
           exact Finset.sum_congr rfl fun _ _ ↦ by
             rw [Measure.map_smul _ hms.aemeasurable, Measure.map_dirac' hms]⟩
    have hpt : ∀ q : Fin 3 × Bool,
        ‖stabilityNuPt (stabilityAngle n) q - stabilityNuPt Real.pi q‖ ^ 2 =
          ‖pt2 (Real.cos (stabilityAngle n)) (Real.sin (stabilityAngle n)) - pt2 (-1) 0‖ ^ 2 := by
      rintro ⟨i, b⟩; cases b
      · rw [show stabilityNuPt (stabilityAngle n) (i, false) - stabilityNuPt Real.pi (i, false) =
          -(pt2 (Real.cos (stabilityAngle n)) (Real.sin (stabilityAngle n)) - pt2 (-1) 0) by
          simp only [stabilityNuPt, Real.cos_pi, Real.sin_pi]; abel, norm_neg]
      · rw [show stabilityNuPt (stabilityAngle n) (i, true) - stabilityNuPt Real.pi (i, true) =
          pt2 (Real.cos (stabilityAngle n)) (Real.sin (stabilityAngle n)) - pt2 (-1) 0 by
          simp only [stabilityNuPt, Real.cos_pi, Real.sin_pi]; abel]
    have hsq : dist (stabilityNu n) stabilityNuLimit ^ 2 ≤
        ‖pt2 (Real.cos (stabilityAngle n)) (Real.sin (stabilityAngle n)) - pt2 (-1) 0‖ ^ 2 :=
      ((w2Sq_apply _ _).symm.trans_le (w2Sq_le_integral hcp)).trans_eq (by
        rw [integral_finset_sum_smul_dirac _ _ (fun _ ↦ by simp)
          (fun z : Euc 2 × Euc 2 ↦ ‖z.1 - z.2‖ ^ 2)]
        simp only [hpt, smul_eq_mul, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
          ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  refine squeeze_zero (fun _ ↦ dist_nonneg) hdist_le ?_
  have hθ_lim : Tendsto stabilityAngle atTop (𝓝 Real.pi) := by
    have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
        two_pos
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)).const_mul Real.pi
    rwa [sub_zero, mul_one] at h1
  have hpi : Tendsto (fun n ↦ ![Real.cos (stabilityAngle n), Real.sin (stabilityAngle n)])
      atTop (𝓝 ![-1, 0]) := tendsto_pi_nhds.mpr fun i ↦ by
    fin_cases i
    · rw [← Real.cos_pi]; exact (Real.continuous_cos.tendsto Real.pi).comp hθ_lim
    · rw [← Real.sin_pi]; exact (Real.continuous_sin.tendsto Real.pi).comp hθ_lim
  have hnorm : Tendsto (fun n ↦ ‖pt2 (Real.cos (stabilityAngle n)) (Real.sin (stabilityAngle n)) -
      pt2 (-1) 0‖) atTop (𝓝 ‖pt2 (-1) 0 - pt2 (-1) 0‖) :=
    ((((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto ![-1, 0]).comp hpi).sub
      (tendsto_const_nhds (x := pt2 (-1) 0))).norm
  rwa [sub_self, norm_zero] at hnorm

/-- Instability of self-consistent denoising (Example `counterexample:stability`):
$\nu_n \to \nu_\infty$ in $\mathcal{P}_2(\mathbb{R}^2)$, the unique maximizer for every $n \ge 1$
is $\mu$, the unique maximizer for $\nu_\infty$ is $\nu_\infty$, and $\mu \ne \nu_\infty$, so the
optimizers do not converge to the limiting optimizer. -/
theorem counterexample_stability :
    Tendsto stabilityNu atTop (𝓝 stabilityNuLimit) ∧
      (∀ n : ℕ, 1 ≤ n → maxVarOptSet monotoneDomain (stabilityNu n) = {stabilityMu}) ∧
      maxVarOptSet monotoneDomain stabilityNuLimit = {stabilityNuLimit} ∧
      stabilityMu ≠ stabilityNuLimit ∧
      ¬ Tendsto (fun _ : ℕ ↦ stabilityMu) atTop (𝓝 stabilityNuLimit) := by
  have hne : stabilityMu ≠ stabilityNuLimit := fun h ↦ by
    have hvar_eq := congrArg w2Variance h
    have hvar_lim : w2Variance stabilityNuLimit = 5 / 3 := by
      rw [w2Variance_eq_secondMoment_sub_norm_mean_sq, stabilityNuLimit_def,
        w2Mean_stabilityNuOfAngle, norm_zero, sq, mul_zero, sub_zero, w2SecondMoment_apply,
        w2Measure_stabilityNuOfAngle_sum, integral_finset_sum_smul_dirac _ _ (fun _ ↦ by simp),
        Fintype.sum_prod_type, Fin.sum_univ_three]
      simp only [Fintype.sum_bool, stabilityNuPt, fin3Pt, pt2, Real.cos_pi, Real.sin_pi,
        smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    rw [w2Variance_stabilityMu, hvar_lim] at hvar_eq; norm_num at hvar_eq
  exact ⟨tendsto_stabilityNu, fun _ hn ↦ maxVarOptSet_monotoneDomain_stabilityNu hn,
    maxVarOptSet_monotoneDomain_stabilityNuLimit, hne, fun htend ↦
      hne (tendsto_nhds_unique tendsto_const_nhds htend)⟩

/-! ### Stability of the relaxed problem -/

/-- Limit inequality for sequences of minimizers of the relaxed $W_2^2$ problem without requiring
closedness of $\mathcal{D}$. -/
theorem relaxedOptSet_stability_le {d : ℕ} {D : Set (W2Space d)} {νs μs : ℕ → W2Space d}
    {ν μStar : W2Space d} (hνs : Tendsto νs atTop (𝓝 ν)) (hμs : Tendsto μs atTop (𝓝 μStar))
    (hopt : ∀ n, μs n ∈ relaxedOptSet D (νs n)) :
    ∀ ξ ∈ D, w2Sq μStar ν ≤ w2Sq ξ ν := fun ξ hξ ↦
  le_of_tendsto_of_tendsto (by simpa only [w2Sq_apply] using (hμs.dist hνs).pow 2)
    (by simpa only [w2Sq_apply] using (tendsto_const_nhds.dist hνs).pow 2)
    (Eventually.of_forall fun n ↦ (mem_relaxedOptSet_iff.mp (hopt n)).2 ξ hξ)

/-- Stability of the relaxed problem (Proposition at end of Section 2.2): if $\mathcal{D}$ is
closed, $\nu_n \to \nu$ in $\mathcal{W}_2$, and $\mu_n \in \mathrm{argmin}_{\mu \in \mathcal{D}}
\mathcal{W}_2^2(\mu, \nu_n)$ converges to $\mu^*$, then
$\mu^* \in \mathrm{argmin}_{\mu \in \mathcal{D}} \mathcal{W}_2^2(\mu, \nu)$. -/
theorem relaxedOptSet_stability {d : ℕ} {D : Set (W2Space d)} (hD : IsClosed D)
    {νs μs : ℕ → W2Space d} {ν μStar : W2Space d}
    (hνs : Tendsto νs atTop (𝓝 ν)) (hμs : Tendsto μs atTop (𝓝 μStar))
    (hopt : ∀ n, μs n ∈ relaxedOptSet D (νs n)) :
    μStar ∈ relaxedOptSet D ν :=
  mem_relaxedOptSet_iff.mpr
    ⟨hD.mem_of_tendsto hμs (Eventually.of_forall fun n ↦ (mem_relaxedOptSet_iff.mp (hopt n)).1),
      relaxedOptSet_stability_le hνs hμs hopt⟩

/-- Corollary of relaxed stability (remark following the stability proposition): if
$\mathcal{D}$ is compact and $\mu^*$ is the unique minimizer of $\mathcal{W}_2^2(\cdot, \nu)$
over $\mathcal{D}$, then any sequence
$\mu_n \in \mathrm{argmin}_{\mu \in \mathcal{D}} \mathcal{W}_2^2(\mu, \nu_n)$
with $\nu_n \to \nu$ converges to $\mu^*$ in $\mathcal{W}_2$. -/
theorem tendsto_relaxedOptSet_of_isCompact_of_unique {d : ℕ} {D : Set (W2Space d)}
    (hD : IsCompact D) {νs μs : ℕ → W2Space d} {ν μStar : W2Space d}
    (hνs : Tendsto νs atTop (𝓝 ν)) (hopt : ∀ n, μs n ∈ relaxedOptSet D (νs n))
    (huniq : ∀ μ ∈ relaxedOptSet D ν, μ = μStar) :
    Tendsto μs atTop (𝓝 μStar) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let φ : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ prev ↦ (hfreq (prev + 1)).choose
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hfreq (φ k + 1)).choose_spec.1
  have hφ_dist : ∀ k, ε ≤ dist (μs (φ k)) μStar := fun k ↦ by
    cases k with
    | zero => exact (hfreq 0).choose_spec.2
    | succ k => exact (hfreq (φ k + 1)).choose_spec.2
  obtain ⟨μ, _, ψ, hψ, hlim⟩ :=
    hD.tendsto_subseq fun k ↦ (mem_relaxedOptSet_iff.mp (hopt (φ k))).1
  have hμ_eq : μ = μStar :=
    huniq μ (relaxedOptSet_stability hD.isClosed
      (hνs.comp (hφ_mono.comp hψ).tendsto_atTop) hlim fun k ↦ hopt (φ (ψ k)))
  linarith [ge_of_tendsto (tendsto_iff_dist_tendsto_zero.mp (hμ_eq ▸ hlim))
    (Eventually.of_forall fun k ↦ hφ_dist (ψ k))]

end Stability

end Papers.arxiv_2502_02925
