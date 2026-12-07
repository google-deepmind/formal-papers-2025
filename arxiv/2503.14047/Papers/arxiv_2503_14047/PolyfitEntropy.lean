module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basheer Joudeh, Boris Škorić, "Numerical
   evaluation of Gaussian mixture entropy", arXiv:2503.14047 (v2),
   https://arxiv.org/abs/2503.14047. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14047.GaussianProduct
public import Papers.arxiv_2503_14047.Polyfit
public import Papers.arxiv_2503_14047.PolyfitLog

/-!
# Polyfit Gaussian Mixture Entropy Approximation, Density Bounds, and Component-Entropy Bound

This module formalizes Section 2.2, Section 2.3.2 (Eq. (26) and Theorem 2, Eq. (27)–(29)), and the
Section 1.2 / Section 3 component-entropy upper bound of Basheer Joudeh and Boris Škorić,
*"Numerical evaluation of Gaussian mixture entropy"* (`arXiv:2503.14047v2`):
* **Mixture density bounds $m$ and $f_{\mathrm{max}}$ & maximum attainment (Section 2.2 & 2.3.2)**:
  `multivariateGaussianPDFReal_self`, `multivariateGaussianPDFReal_le_self`, `mixturePeakSum`,
  `mixtureSupDensity`, `continuous_multivariateGaussianPDFReal`,
  `continuous_multivariateGaussianMixturePDFReal`, `exists_eq_mixtureSupDensity`, and
  `range_multivariateGaussianMixturePDFReal_subset_Ioc`.
* **Theorem 2 (`\label{polyfittheo}`, Eq. (27)–(29))**: `polyfitEntropyCoeff`,
  `polyfitEntropyApprox`, equivalences to `polyEntropyApprox`, integral representation against
  `polyfitApprox`, unconditional entropy residual identity, full global optimality and uniqueness
  synthesis `polyfitEntropyApprox_spec`, and the canonical `mixtureSupDensity` specialization
  `polyfitEntropyApprox_mixtureSupDensity_spec`.
* **Level-set pushforward representation (Section 2.3.2, Eq. (26), `\label{entropyins}`)**:
  `shannonDiffEntropy_eq_integral_map` and `shannonDiffEntropy_eq_setIntegral_map_Ioc`.
* **Component-entropy upper bound (Section 1.2 & Section 3)**:
  `shannonDiffEntropy_multivariateGaussianMixturePDFReal_le` and the closed-form determinant bound
  `shannonDiffEntropy_multivariateGaussianMixturePDFReal_le_closedForm`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_14047

open Convexity Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-! ### 1. Mixture Density Bounds $m$ and $f_{\mathrm{max}}$ & Exact Maximum Attainment -/
private lemma inner_toEuclideanLin_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  have h : ⟪v, A.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ A.mulVec v.ofLp := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [h]; exact hA.dotProduct_mulVec_nonneg v.ofLp
/-- Value of a multivariate Gaussian density `multivariateGaussianPDFReal μ S` at its mean `μ`. -/
theorem multivariateGaussianPDFReal_self (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussianPDFReal μ S μ =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  simp [multivariateGaussianPDFReal_def]
/-- Strict positivity of a multivariate Gaussian density at its mean when `S.PosDef`. -/
theorem multivariateGaussianPDFReal_self_pos (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : 0 < multivariateGaussianPDFReal μ S μ :=
  multivariateGaussianPDFReal_pos hS.det_pos μ μ
/-- Every nondegenerate multivariate Gaussian density is bounded above by its value at the mean:
`g(x) ≤ g(μ)` for all `x`. -/
theorem multivariateGaussianPDFReal_le_self (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal μ S x ≤ multivariateGaussianPDFReal μ S μ := by
  rw [multivariateGaussianPDFReal_self, congrFun (multivariateGaussianPDFReal_def μ S) x]
  have hq := inner_toEuclideanLin_nonneg hS.inv.posSemidef (x - μ)
  have hexp : Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hdet : 0 < S.det := hS.det_pos
  exact mul_le_of_le_one_right (by positivity) hexp
/-- Continuity of the multivariate Gaussian density `multivariateGaussianPDFReal μ S`. -/
theorem continuous_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Continuous (multivariateGaussianPDFReal μ S) := by
  rw [multivariateGaussianPDFReal_def]
  have hsub : Continuous (fun x : EuclideanSpace ℝ ι ↦ x - μ) := continuous_id.sub continuous_const
  have hlin : Continuous (fun x : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (x - μ)) :=
    S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp hsub
  exact continuous_const.mul (Real.continuous_exp.comp (((hsub.inner hlin).neg).div_const 2))
/-- Continuity of a nondegenerate multivariate Gaussian mixture density. -/
theorem continuous_multivariateGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    Continuous (multivariateGaussianMixturePDFReal p w K) := by
  have heq : multivariateGaussianMixturePDFReal p w K =
      fun x ↦ ∑ j : κ, (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x :=
    funext fun x ↦ multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hK k) x
  rw [heq]
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_multivariateGaussianPDFReal (w j) (K j))
/-- The analytic peak-sum upper bound $m = \sum_{j \in \kappa} p_j g_j(\mathbf{w}_j)$ on a
Gaussian mixture density (Section 2.2). -/
noncomputable def mixturePeakSum (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) : ℝ :=
  ∑ j : κ, (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) (w j)
/-- Definitional unfolding of `mixturePeakSum`. -/
theorem mixturePeakSum_def (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) :
    mixturePeakSum p w K =
      ∑ j : κ, (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) (w j) := by rfl
/-- Strict positivity of `mixturePeakSum p w K` whenever every component covariance is positive
definite. -/
theorem mixturePeakSum_pos (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) : 0 < mixturePeakSum p w K := by
  have hsum : ∑ j : κ, p.weights j = 1 := by simp
  obtain ⟨j₀, _, hj₀_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  rw [mixturePeakSum_def]
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (NNReal.coe_nonneg _) (multivariateGaussianPDFReal_nonneg _ _ _))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hj₀_ne))
      (multivariateGaussianPDFReal_self_pos (w j₀) (hK j₀))⟩
/-- Pointwise bound $f_{\mathbf{X}}(\mathbf{x}) \le m = \sum_j p_j g_j(\mathbf{w}_j)$ for all
$\mathbf{x} \in \mathbb{R}^n$ (Section 2.2). -/
theorem multivariateGaussianMixturePDFReal_le_mixturePeakSum (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (x : EuclideanSpace ℝ ι) :
    multivariateGaussianMixturePDFReal p w K x ≤ mixturePeakSum p w K := by
  rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hK k) x, mixturePeakSum_def]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (multivariateGaussianPDFReal_le_self (w j) (hK j) x)
      (NNReal.coe_nonneg _)
/-- The supremum mixture density $f_{\mathrm{max}} \equiv \sup_{\mathbf{x} \in \mathbb{R}^n}
f_{\mathbf{X}}(\mathbf{x})$ (Section 2.3.2). -/
noncomputable def mixtureSupDensity (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) : ℝ :=
  sSup (Set.range (multivariateGaussianMixturePDFReal p w K))
/-- Definitional unfolding of `mixtureSupDensity`. -/
theorem mixtureSupDensity_def (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) :
    mixtureSupDensity p w K =
      sSup (Set.range (multivariateGaussianMixturePDFReal p w K)) := by rfl
/-- The range of `multivariateGaussianMixturePDFReal p w K` is bounded above by
`mixturePeakSum p w K` whenever every component covariance is positive definite. -/
theorem bddAbove_range_multivariateGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    BddAbove (Set.range (multivariateGaussianMixturePDFReal p w K)) :=
  ⟨mixturePeakSum p w K, by
    rintro _ ⟨x, rfl⟩; exact multivariateGaussianMixturePDFReal_le_mixturePeakSum p w hK x⟩
/-- Pointwise bound $f_{\mathbf{X}}(\mathbf{x}) \le f_{\mathrm{max}}$ for all
$\mathbf{x} \in \mathbb{R}^n$ (Section 2.3.2). -/
theorem multivariateGaussianMixturePDFReal_le_mixtureSupDensity (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (x : EuclideanSpace ℝ ι) :
    multivariateGaussianMixturePDFReal p w K x ≤ mixtureSupDensity p w K :=
  le_csSup (bddAbove_range_multivariateGaussianMixturePDFReal p w hK) (Set.mem_range_self x)
/-- Upper bound $f_{\mathrm{max}} \le m = \sum_j p_j g_j(\mathbf{w}_j)$ relating
`mixtureSupDensity` and `mixturePeakSum`. -/
theorem mixtureSupDensity_le_mixturePeakSum (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    mixtureSupDensity p w K ≤ mixturePeakSum p w K :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨x, rfl⟩; exact multivariateGaussianMixturePDFReal_le_mixturePeakSum p w hK x)
private lemma multivariateGaussianMixturePDFReal_pos_of_posDef (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (x : EuclideanSpace ℝ ι) : 0 < multivariateGaussianMixturePDFReal p w K x := by
  have hsum : ∑ j : κ, p.weights j = 1 := by simp
  obtain ⟨j₀, _, hj₀_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  exact multivariateGaussianMixturePDFReal_pos ⟨j₀, pos_iff_ne_zero.mpr hj₀_ne, hK j₀⟩ x
/-- Strict positivity $0 < f_{\mathrm{max}}$ of `mixtureSupDensity p w K` whenever every component
covariance is positive definite. -/
theorem mixtureSupDensity_pos (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) : 0 < mixtureSupDensity p w K :=
  (multivariateGaussianMixturePDFReal_pos_of_posDef p w hK 0).trans_le
    (multivariateGaussianMixturePDFReal_le_mixtureSupDensity p w hK 0)
private lemma exists_pos_mul_norm_sq_le_inner_toEuclideanLin [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨⟨EuclideanSpace.single i₀ 1, 0, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i₀) h; simp at this⟩⟩
  have hq_cont : Continuous (fun v : EuclideanSpace ℝ ι ↦ ⟪v, A.toEuclideanLin v⟫) :=
    continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hq_cont.continuousOn
  have hu₀_ne : (u₀.ofLp : ι → ℝ) ≠ 0 := fun h0 ↦ by
    have hnorm : ‖u₀‖ = 1 := by simpa using hu₀_mem
    have : u₀ = 0 := by ext i; exact congrFun h0 i
    simp [this] at hnorm
  have hc_pos : 0 < ⟪u₀, A.toEuclideanLin u₀⟫ := by
    have h : ⟪u₀, A.toEuclideanLin u₀⟫ = star (u₀.ofLp : ι → ℝ) ⬝ᵥ A.mulVec (u₀.ofLp : ι → ℝ) := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [h]; exact hA.dotProduct_mulVec_pos hu₀_ne
  refine ⟨⟪u₀, A.toEuclideanLin u₀⟫, hc_pos, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hmin : ⟪u₀, A.toEuclideanLin u₀⟫ ≤ ⟪u, A.toEuclideanLin u⟫ := hu₀_min hu_mem
    have hscale : ⟪u, A.toEuclideanLin u⟫ = (‖v‖ ^ 2)⁻¹ * ⟪v, A.toEuclideanLin v⟫ := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    rw [hscale] at hmin
    calc ⟪u₀, A.toEuclideanLin u₀⟫ * ‖v‖ ^ 2
        ≤ ((‖v‖ ^ 2)⁻¹ * ⟪v, A.toEuclideanLin v⟫) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
      _ = ⟪v, A.toEuclideanLin v⟫ := by field_simp [hnv.ne']
private lemma exists_radius_multivariateGaussianPDFReal_le [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : EuclideanSpace ℝ ι, R ≤ ‖x‖ →
      multivariateGaussianPDFReal μ S x ≤ ε := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_sq_le_inner_toEuclideanLin hS.inv
  set C : ℝ := multivariateGaussianPDFReal μ S μ
  have hC_pos : 0 < C := multivariateGaussianPDFReal_self_pos μ hS
  set t : ℝ := Real.sqrt (max 0 (2 / c * Real.log (C / ε)))
  refine ⟨‖μ‖ + t, add_nonneg (norm_nonneg μ) (Real.sqrt_nonneg _), fun x hx ↦ ?_⟩
  have hdist : t ≤ ‖x - μ‖ := by have := norm_sub_norm_le x μ; linarith
  have ht_sq : 2 / c * Real.log (C / ε) ≤ ‖x - μ‖ ^ 2 := by
    have h1 : max 0 (2 / c * Real.log (C / ε)) = t ^ 2 := (Real.sq_sqrt (le_max_left 0 _)).symm
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    exact (le_max_right 0 _).trans (h1 ▸ by nlinarith)
  have hexp_arg : -⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2 ≤ Real.log (ε / C) := by
    have hq := hc (x - μ)
    have hmul := mul_le_mul_of_nonneg_left ht_sq (by positivity : 0 ≤ c / 2)
    have hsimp : c / 2 * (2 / c * Real.log (C / ε)) = Real.log (C / ε) := by
      field_simp [hc_pos.ne']
    have hinv : Real.log (ε / C) = -Real.log (C / ε) := by rw [← Real.log_inv, inv_div]
    linarith
  have hexp_le : Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) ≤ ε / C :=
    (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log (div_pos hε hC_pos))
  rw [congrFun (multivariateGaussianPDFReal_def μ S) x, ← multivariateGaussianPDFReal_self μ S]
  exact (mul_le_mul_of_nonneg_left hexp_le hC_pos.le).trans_eq (mul_div_cancel₀ ε hC_pos.ne')
/-- **Exact maximum attainment for Gaussian mixture densities (Section 2.3.2)**: every nondegenerate
multivariate Gaussian mixture density attains its global supremum `mixtureSupDensity p w K` at
some point `x₀ : EuclideanSpace ℝ ι`. -/
theorem exists_eq_mixtureSupDensity (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    ∃ x₀ : EuclideanSpace ℝ ι,
      multivariateGaussianMixturePDFReal p w K x₀ = mixtureSupDensity p w K := by
  set f := multivariateGaussianMixturePDFReal p w K
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, le_antisymm (multivariateGaussianMixturePDFReal_le_mixtureSupDensity p w hK 0) ?_⟩
    refine csSup_le (Set.range_nonempty f) ?_
    rintro _ ⟨x, rfl⟩
    have hx : x = 0 := by ext i; exact isEmptyElim i
    rw [hx]
  · have hf0_pos : 0 < f 0 := multivariateGaussianMixturePDFReal_pos_of_posDef p w hK 0
    choose R hR_nn hR_le using
      fun j ↦ exists_radius_multivariateGaussianPDFReal_le (w j) (hK j) hf0_pos
    set Rmax : ℝ := ∑ j : κ, R j
    have hRmax_nn : 0 ≤ Rmax := Finset.sum_nonneg fun j _ ↦ hR_nn j
    have h0_mem : (0 : EuclideanSpace ℝ ι) ∈ Metric.closedBall 0 Rmax := by simp [hRmax_nn]
    obtain ⟨x₀, _, hx₀_max⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ ι) Rmax).exists_isMaxOn
        ⟨0, h0_mem⟩ (continuous_multivariateGaussianMixturePDFReal p w hK).continuousOn
    have hf0_le : f 0 ≤ f x₀ := hx₀_max h0_mem
    refine ⟨x₀, le_antisymm (multivariateGaussianMixturePDFReal_le_mixtureSupDensity p w hK x₀) ?_⟩
    refine csSup_le (Set.range_nonempty f) ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : ‖x‖ ≤ Rmax
    · exact hx₀_max (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    · have hx_gt : Rmax ≤ ‖x‖ := le_of_not_ge hx
      have hfx_le : f x ≤ f 0 := by
        rw [show f x = ∑ j : κ, (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x from
          multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hK k) x]
        calc ∑ j : κ, (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x
            ≤ ∑ j : κ, (p.weights j : ℝ) * f 0 := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left
                (hR_le j x ((Finset.single_le_sum (fun k _ ↦ hR_nn k) (Finset.mem_univ j)).trans
                  hx_gt))
                (NNReal.coe_nonneg _)
          _ = (∑ j : κ, (p.weights j : ℝ)) * f 0 := (Finset.sum_mul _ _ _).symm
          _ = f 0 := by
              have hsum : ∑ j : κ, (p.weights j : ℝ) = 1 := by
                have h1 : ∑ j : κ, p.weights j = 1 := by simp
                exact_mod_cast h1
              rw [hsum, one_mul]
      exact hfx_le.trans hf0_le
/-- The range of a nondegenerate Gaussian mixture density lies in `(0, f_max]`. -/
theorem range_multivariateGaussianMixturePDFReal_subset_Ioc (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    Set.range (multivariateGaussianMixturePDFReal p w K) ⊆
      Set.Ioc 0 (mixtureSupDensity p w K) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨multivariateGaussianMixturePDFReal_pos_of_posDef p w hK x,
    multivariateGaussianMixturePDFReal_le_mixtureSupDensity p w hK x⟩

/-! ### 2. Section 2.3.2 Theorem 2: Polyfit Entropy Approximation (`\label{polyfittheo}`) -/
/-- The 1-indexed Polyfit entropy coefficient $c_a^{\mathrm{Polyfit}}$ (Theorem 2, Eq. (28)). -/
noncomputable def polyfitEntropyCoeff (fMax r : ℝ) (C : ℕ) (a : ℕ) : ℝ :=
  if h : 1 ≤ a ∧ a ≤ C then polyfitIntervalCoeff fMax r C ⟨a - 1, by omega⟩ else 0
/-- Definitional unfolding of `polyfitEntropyCoeff`. -/
theorem polyfitEntropyCoeff_def (fMax r : ℝ) (C : ℕ) (a : ℕ) :
    polyfitEntropyCoeff fMax r C a =
      if h : 1 ≤ a ∧ a ≤ C then
        polyfitIntervalCoeff fMax r C ⟨a - 1, by omega⟩
      else 0 := by rfl
/-- Evaluating `polyfitEntropyCoeff` at a 1-shifted `Fin C` index `(i : ℕ) + 1` recovers
`polyfitIntervalCoeff fMax r C i`. -/
@[simp, grind =]
theorem polyfitEntropyCoeff_succ (fMax r : ℝ) (C : ℕ) (i : Fin C) :
    polyfitEntropyCoeff fMax r C ((i : ℕ) + 1) = polyfitIntervalCoeff fMax r C i := by
  have h : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ C := ⟨Nat.le_add_left 1 i, i.isLt⟩
  simp [polyfitEntropyCoeff_def, h]
/-- **Theorem 2, Eq. (28) first case ($a = 1$)**:
$c_1^{\mathrm{Polyfit}} = \tilde{d}_1 - \ln f_{\mathrm{max}}$ for $C \ge 1$. -/
@[simp, grind =]
theorem polyfitEntropyCoeff_one {C : ℕ} (hC : 1 ≤ C) (fMax r : ℝ) :
    polyfitEntropyCoeff fMax r C 1 = tildeCoeff r C ⟨0, hC⟩ - Real.log fMax := by
  have h : 1 ≤ (1 : ℕ) ∧ 1 ≤ C := ⟨le_rfl, hC⟩
  simp [polyfitEntropyCoeff_def, h, polyfitIntervalCoeff_def, polyfitScaleTransform_def]
/-- **Theorem 2, Eq. (28) second case ($2 \le a \le C$)**:
$c_a^{\mathrm{Polyfit}} = f_{\mathrm{max}}^{1-a} \tilde{d}_a$. -/
theorem polyfitEntropyCoeff_of_two_le {C a : ℕ} (ha : 2 ≤ a) (haC : a ≤ C) (fMax r : ℝ) :
    polyfitEntropyCoeff fMax r C a =
      fMax ^ (1 - (a : ℝ)) * tildeCoeff r C ⟨a - 1, by omega⟩ := by
  have h1 : 1 ≤ a := by omega
  have hne : a - 1 ≠ 0 := by omega
  have hexp : -(((a - 1 : ℕ) : ℝ)) = 1 - (a : ℝ) := by rw [Nat.cast_sub h1, Nat.cast_one]; ring
  rw [polyfitEntropyCoeff_def]
  simp only [h1, haC, and_self, ↓reduceDIte, polyfitIntervalCoeff_def,
    polyfitScaleTransform_def, hne, ↓reduceIte, hexp]
/-- The order-$C$ Polyfit Gaussian mixture differential entropy approximation
$\bar{h}_C^{\mathrm{Polyfit}}(\mathbf{X})$ (Theorem 2, Eq. (27)). -/
noncomputable def polyfitEntropyApprox (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) (fMax r : ℝ) (C : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 C, polyfitEntropyCoeff fMax r C a * mixturePowerIntegralSum p w K a
/-- Definitional unfolding of `polyfitEntropyApprox`. -/
theorem polyfitEntropyApprox_def (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) (fMax r : ℝ) (C : ℕ) :
    polyfitEntropyApprox p w K fMax r C =
      ∑ a ∈ Finset.Icc 1 C,
        polyfitEntropyCoeff fMax r C a * mixturePowerIntegralSum p w K a := by rfl
/-- Re-indexing `polyfitEntropyApprox` over `i : Fin C` in terms of `polyfitIntervalCoeff`. -/
theorem polyfitEntropyApprox_eq_sum_fin (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    (K : κ → Matrix ι ι ℝ) (fMax r : ℝ) (C : ℕ) :
    polyfitEntropyApprox p w K fMax r C =
      ∑ i : Fin C,
        polyfitIntervalCoeff fMax r C i * mixturePowerIntegralSum p w K ((i : ℕ) + 1) := by
  rw [polyfitEntropyApprox_def]
  symm
  refine Finset.sum_bij (fun (i : Fin C) _ ↦ (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i, i.isLt⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
  · intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haC⟩
    exact ⟨⟨a - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel ha1⟩
  · intro i _; rw [polyfitEntropyCoeff_succ]
/-- Equivalence between `polyfitEntropyApprox` and `polyEntropyApprox` at scale parameter $m = 1$
(absorbing $-\ln f_{\mathrm{max}}$ into $c_1^{\mathrm{Polyfit}}$ as in Theorem 2, Eq. (27)–(28)). -/
theorem polyfitEntropyApprox_eq_polyEntropyApprox_one (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (fMax r : ℝ) (C : ℕ) :
    polyfitEntropyApprox p w K fMax r C =
      polyEntropyApprox p w K C (polyfitEntropyCoeff fMax r C) 1 := by
  rw [polyEntropyApprox_def, Real.log_one, neg_zero, zero_add, polyfitEntropyApprox_def]
/-- **Theorem 2 equivalence with Corollary 1 (`\label{polyfittheo}`, Eq. (9) vs. Eq. (27)–(28))**:
separating $-\ln f_{\mathrm{max}} \cdot \int f_{\mathbf{X}}(\mathbf{x})\,\mathrm{d}\mathbf{x} =
-\ln f_{\mathrm{max}}$ out of the $a = 1$ coefficient identifies `polyfitEntropyApprox` with
`polyEntropyApprox` at scale $m = f_{\mathrm{max}}$ and unshifted coefficients
$a \mapsto f_{\mathrm{max}}^{1-a} \tilde{d}_a$. -/
theorem polyfitEntropyApprox_eq_polyEntropyApprox_fMax (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (fMax r : ℝ) {C : ℕ} (hC : 1 ≤ C) :
    polyfitEntropyApprox p w K fMax r C =
      polyEntropyApprox p w K C
        (fun a ↦ if h : 1 ≤ a ∧ a ≤ C then
          fMax ^ (1 - (a : ℝ)) * tildeCoeff r C ⟨a - 1, by omega⟩
        else 0) fMax := by
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 C := Finset.mem_Icc.mpr ⟨le_rfl, hC⟩
  rw [polyfitEntropyApprox_def, polyEntropyApprox_def,
    ← Finset.add_sum_erase (Finset.Icc 1 C) _ h1_mem,
    ← Finset.add_sum_erase (Finset.Icc 1 C) _ h1_mem,
    polyfitEntropyCoeff_one hC fMax r, mixturePowerIntegralSum_one p w hK, mul_one]
  simp only [le_rfl, hC, and_self, ↓reduceDIte, Nat.cast_one, sub_self, Real.rpow_zero, one_mul,
    mul_one]
  have hrest :
      ∑ a ∈ (Finset.Icc 1 C).erase 1,
          polyfitEntropyCoeff fMax r C a * mixturePowerIntegralSum p w K a =
        ∑ a ∈ (Finset.Icc 1 C).erase 1,
          (if h : 1 ≤ a ∧ a ≤ C then
            fMax ^ (1 - (a : ℝ)) * tildeCoeff r C ⟨a - 1, by omega⟩
          else 0) * mixturePowerIntegralSum p w K a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_ne : a ≠ 1 := (Finset.mem_erase.mp ha).1
    rcases Finset.mem_Icc.mp (Finset.mem_erase.mp ha).2 with ⟨ha1, haC⟩
    rw [polyfitEntropyCoeff_of_two_le (by omega) haC fMax r]
    simp [ha1, haC]
  rw [hrest]; ring
/-- Bochner integrability of $\mathbf{x} \mapsto \hat{f}(f_{\mathbf{X}}(\mathbf{x}))$ for any
Polyfit coefficient vector `d : Fin C → ℝ` whenever every component covariance is positive
definite. -/
theorem integrable_polyfitApprox_multivariateGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {C : ℕ} (d : Fin C → ℝ) :
    Integrable
      (fun x : EuclideanSpace ℝ ι ↦ polyfitApprox d (multivariateGaussianMixturePDFReal p w K x))
      volume := by
  simp_rw [polyfitApprox_def]
  exact integrable_finsetSum _ fun (i : Fin C) _ ↦
    (integrable_multivariateGaussianMixturePDFReal_pow p w hK (Nat.succ_pos (i : ℕ))).const_mul
      (d i)
/-- **Theorem 2 integral representation (`\label{polyfittheo}`)**:
$\bar{h}_C^{\mathrm{Polyfit}}(\mathbf{X}) = \int_{\mathbb{R}^n}
\hat{f}_{(0, f_{\mathrm{max}}]}(f_{\mathbf{X}}(\mathbf{x})) \, \mathrm{d}\mathbf{x}$. -/
theorem polyfitEntropyApprox_eq_integral_polyfitApprox (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (fMax r : ℝ) (C : ℕ) :
    polyfitEntropyApprox p w K fMax r C =
      ∫ x : EuclideanSpace ℝ ι,
        polyfitApprox (polyfitIntervalCoeff fMax r C)
          (multivariateGaussianMixturePDFReal p w K x) := by
  rw [polyfitEntropyApprox_eq_sum_fin]
  simp_rw [polyfitApprox_def]
  rw [integral_finsetSum (Finset.univ : Finset (Fin C)) fun (i : Fin C) _ ↦
    (integrable_multivariateGaussianMixturePDFReal_pow p w hK (Nat.succ_pos (i : ℕ))).const_mul _]
  refine Finset.sum_congr rfl fun (i : Fin C) _ ↦ ?_
  rw [integral_const_mul,
    integral_multivariateGaussianMixturePDFReal_pow p w hK (Nat.succ_pos (i : ℕ))]
/-- **Exact Polyfit entropy approximation residual**:
$h(\mathbf{X}) - \bar{h}_C^{\mathrm{Polyfit}}(\mathbf{X}) = \int_{\mathbb{R}^n}
\left(f(f_{\mathbf{X}}(\mathbf{x})) -
\hat{f}_{(0, f_{\mathrm{max}}]}(f_{\mathbf{X}}(\mathbf{x}))\right) \mathrm{d}\mathbf{x}$
where $f(s) = -s \ln s$. -/
theorem shannonDiffEntropy_sub_polyfitEntropyApprox (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (fMax r : ℝ) (C : ℕ) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) -
        polyfitEntropyApprox p w K fMax r C =
      ∫ x : EuclideanSpace ℝ ι,
        (slogsFun (multivariateGaussianMixturePDFReal p w K x) -
          polyfitApprox (polyfitIntervalCoeff fMax r C)
            (multivariateGaussianMixturePDFReal p w K x)) := by
  set f := multivariateGaussianMixturePDFReal p w K
  have hslogs : Integrable (fun x : EuclideanSpace ℝ ι ↦ slogsFun (f x)) volume := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ slogsFun (f x)) =
        fun x ↦ -(f x * Real.log (f x)) := funext fun x ↦ by simp [neg_mul]
    exact heq ▸ (integrable_multivariateGaussianMixturePDFReal_mul_log p w hK).neg
  have hpoly : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ polyfitApprox (polyfitIntervalCoeff fMax r C) (f x)) volume :=
    integrable_polyfitApprox_multivariateGaussianMixturePDFReal p w hK _
  have hent : InformationTheory.shannonDiffEntropy f =
      ∫ x : EuclideanSpace ℝ ι, slogsFun (f x) := by
    rw [InformationTheory.shannonDiffEntropy_def, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [neg_mul])
  rw [hent, polyfitEntropyApprox_eq_integral_polyfitApprox p w hK fMax r C,
    ← integral_sub hslogs hpoly]
/-- **Theorem 2 combined optimality, uniqueness, and closed-form synthesis (`\label{polyfittheo}`,
Eq. (27)–(29))**: for $f_{\mathrm{max}} > 0$, $r > -3$, and positive-definite component
covariances $K_j$, `d := polyfitIntervalCoeff fMax r C` (1) is the unique global minimizer of
`polyfitError 0 fMax (fun s ↦ s ^ r) slogsFun` on $(0, f_{\mathrm{max}}]$, (2) solves the normal
equations (Lemma 3), (3) equals `(slogsGramMatrix 0 fMax r C)⁻¹ *ᵥ slogsMomentVec 0 fMax r C`
(Corollary 2), and (4) integrates against the mixture power integrals to give
`polyfitEntropyApprox p w K fMax r C`. -/
theorem polyfitEntropyApprox_spec (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι)
    {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) {fMax r : ℝ}
    (hfMax : 0 < fMax) (hr : -3 < r) (C : ℕ) :
    let d := polyfitIntervalCoeff fMax r C
    (∀ d' : Fin C → ℝ,
        (∀ d'' : Fin C → ℝ,
          polyfitError 0 fMax (fun s ↦ s ^ r) slogsFun d' ≤
            polyfitError 0 fMax (fun s ↦ s ^ r) slogsFun d'') ↔ d' = d) ∧
      polyfitGramMatrix 0 fMax (fun s ↦ s ^ r) C *ᵥ d =
        polyfitMomentVec 0 fMax (fun s ↦ s ^ r) slogsFun C ∧
      (slogsGramMatrix 0 fMax r C)⁻¹ *ᵥ slogsMomentVec 0 fMax r C = d ∧
      polyfitEntropyApprox p w K fMax r C =
        ∫ x : EuclideanSpace ℝ ι,
          polyfitApprox d (multivariateGaussianMixturePDFReal p w K x) := by
  refine ⟨isMin_polyfitError_zero_slogs_iff hfMax hr, ?_,
    slogsGramMatrix_zero_inv_mulVec_eq_polyfitIntervalCoeff hfMax hr,
    polyfitEntropyApprox_eq_integral_polyfitApprox p w hK fMax r C⟩
  rw [polyfitGramMatrix_zero_rpow_eq_slogsGramMatrix hfMax.le hr,
    polyfitMomentVec_zero_slogs_eq_slogsMomentVec hfMax.le hr]
  exact slogsGramMatrix_zero_mulVec_polyfitIntervalCoeff hfMax hr
/-- **Theorem 2 at the canonical maximum density $f_{\mathrm{max}} = \max_{\mathbf{x}}
f_{\mathbf{X}}(\mathbf{x})$ (`\label{polyfittheo}`, Eq. (27)–(29))**: instantiates Theorem 2 at
`fMax := mixtureSupDensity p w K`, combining exact maximum attainment, range containment in
`(0, fMax]`, global optimality and uniqueness, normal equations, Corollary 2 inverse formula, and
the integral identity. -/
theorem polyfitEntropyApprox_mixtureSupDensity_spec (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {r : ℝ} (hr : -3 < r) (C : ℕ) :
    let fMax := mixtureSupDensity p w K
    let d := polyfitIntervalCoeff fMax r C
    (∃ x₀ : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x₀ = fMax) ∧
      Set.range (multivariateGaussianMixturePDFReal p w K) ⊆ Set.Ioc 0 fMax ∧
      (∀ d' : Fin C → ℝ,
        (∀ d'' : Fin C → ℝ,
          polyfitError 0 fMax (fun s ↦ s ^ r) slogsFun d' ≤
            polyfitError 0 fMax (fun s ↦ s ^ r) slogsFun d'') ↔ d' = d) ∧
      polyfitGramMatrix 0 fMax (fun s ↦ s ^ r) C *ᵥ d =
        polyfitMomentVec 0 fMax (fun s ↦ s ^ r) slogsFun C ∧
      (slogsGramMatrix 0 fMax r C)⁻¹ *ᵥ slogsMomentVec 0 fMax r C = d ∧
      polyfitEntropyApprox p w K fMax r C =
        ∫ x : EuclideanSpace ℝ ι,
          polyfitApprox d (multivariateGaussianMixturePDFReal p w K x) :=
  ⟨exists_eq_mixtureSupDensity p w hK,
    range_multivariateGaussianMixturePDFReal_subset_Ioc p w hK,
    polyfitEntropyApprox_spec p w hK (mixtureSupDensity_pos p w hK) hr C⟩

/-! ### 3. Section 2.3.2, Eq. (26) (`\label{entropyins}`): Pushforward Level-Set Representation -/
/-- **Section 2.3.2, Eq. (26) pushforward representation**: the differential entropy of a
nondegenerate Gaussian mixture equals the integral of $s \mapsto -s \ln s$ against the pushforward
of Lebesgue measure by the mixture density $f_{\mathbf{X}}$. -/
theorem shannonDiffEntropy_eq_integral_map (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) =
      ∫ s, slogsFun s ∂(Measure.map (multivariateGaussianMixturePDFReal p w K) volume) := by
  set f := multivariateGaussianMixturePDFReal p w K
  have hf_meas : AEMeasurable f volume :=
    (continuous_multivariateGaussianMixturePDFReal p w hK).measurable.aemeasurable
  rw [MeasureTheory.integral_map hf_meas continuous_slogsFun.aestronglyMeasurable,
    InformationTheory.shannonDiffEntropy_def, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [neg_mul])
/-- **Section 2.3.2, Eq. (26) restricted pushforward representation (`\label{entropyins}`)**:
since the range of $f_{\mathbf{X}}$ is contained in $(0, f_{\mathrm{max}}]$, the pushforward
entropy integral restricts without loss to `Set.Ioc 0 (mixtureSupDensity p w K)`. -/
theorem shannonDiffEntropy_eq_setIntegral_map_Ioc (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) =
      ∫ s in Set.Ioc 0 (mixtureSupDensity p w K),
        slogsFun s ∂(Measure.map (multivariateGaussianMixturePDFReal p w K) volume) := by
  set f := multivariateGaussianMixturePDFReal p w K
  have hf_meas : AEMeasurable f volume :=
    (continuous_multivariateGaussianMixturePDFReal p w hK).measurable.aemeasurable
  have hae : ∀ᵐ s ∂(Measure.map f volume), s ∈ Set.Ioc 0 (mixtureSupDensity p w K) :=
    (ae_map_iff hf_meas measurableSet_Ioc).mpr <|
      Filter.Eventually.of_forall fun x ↦
        range_multivariateGaussianMixturePDFReal_subset_Ioc p w hK (Set.mem_range_self x)
  rw [Measure.restrict_eq_self_of_ae_mem hae, shannonDiffEntropy_eq_integral_map p w hK]

/-! ### 4. Component-Entropy Upper Bound (Section 1.2 & Section 3) -/
/-- Pointwise inequality $\sum_{j \in \kappa} (p_j \ln p_j \, g_j(\mathbf{x}) +
p_j g_j(\mathbf{x}) \ln g_j(\mathbf{x})) \le f_{\mathbf{X}}(\mathbf{x}) \ln
f_{\mathbf{X}}(\mathbf{x})$ (Section 1.2 & Section 3). -/
theorem sum_weights_mul_log_le_mixture_mul_log (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    (x : EuclideanSpace ℝ ι) :
    ∑ j : κ,
        ((p.weights j : ℝ) * Real.log (p.weights j : ℝ) *
            multivariateGaussianPDFReal (w j) (K j) x +
          (p.weights j : ℝ) *
            (multivariateGaussianPDFReal (w j) (K j) x *
              Real.log (multivariateGaussianPDFReal (w j) (K j) x))) ≤
      multivariateGaussianMixturePDFReal p w K x *
        Real.log (multivariateGaussianMixturePDFReal p w K x) := by
  set f := multivariateGaussianMixturePDFReal p w K x
  have hf_sum : f = ∑ j : κ, (p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x :=
    multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hK k) x
  have h_rhs :
      f * Real.log f =
        ∑ j : κ, ((p.weights j : ℝ) * multivariateGaussianPDFReal (w j) (K j) x) * Real.log f := by
    rw [← Finset.sum_mul, ← hf_sum]
  rw [h_rhs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set pj : ℝ := (p.weights j : ℝ)
  set gj : ℝ := multivariateGaussianPDFReal (w j) (K j) x
  rcases (NNReal.coe_nonneg (p.weights j)).eq_or_lt with hp0 | hp_pos
  · simp [pj, ← hp0]
  · have hgj_pos : 0 < gj := multivariateGaussianPDFReal_pos (hK j).det_pos (w j) x
    have hprod_pos : 0 < pj * gj := mul_pos hp_pos hgj_pos
    have hle_f : pj * gj ≤ f := by
      rw [hf_sum]
      exact Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (NNReal.coe_nonneg _) (multivariateGaussianPDFReal_nonneg _ _ _))
        (Finset.mem_univ j)
    have hsplit :
        pj * Real.log pj * gj + pj * (gj * Real.log gj) = (pj * gj) * Real.log (pj * gj) := by
      rw [Real.log_mul hp_pos.ne' hgj_pos.ne']; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hprod_pos hle_f) hprod_pos.le
/-- **Component-entropy upper bound (Section 1.2 & Section 3)**:
$h(\mathbf{X}) \le \sum_{j \in \kappa} p_j \ln \frac{1}{p_j} + \sum_{j \in \kappa} p_j h(g_j)$. -/
theorem shannonDiffEntropy_multivariateGaussianMixturePDFReal_le (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) ≤
      (∑ j : κ, -(p.weights j : ℝ) * Real.log (p.weights j : ℝ)) +
        ∑ j : κ,
          (p.weights j : ℝ) *
            InformationTheory.shannonDiffEntropy (multivariateGaussianPDFReal (w j) (K j)) := by
  have hcomp : ∀ j : κ, Integrable (fun x : EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal (w j) (K j) x *
        Real.log (multivariateGaussianPDFReal (w j) (K j) x)) volume :=
    fun j ↦ InformationTheory.integrable_multivariateGaussianPDFReal_mul_log (w j) (hK j)
  have hmix := integrable_multivariateGaussianMixturePDFReal_mul_log p w hK
  have hterm_int : ∀ j : κ,
      Integrable (fun x : EuclideanSpace ℝ ι ↦
        (p.weights j : ℝ) * Real.log (p.weights j : ℝ) *
            multivariateGaussianPDFReal (w j) (K j) x +
          (p.weights j : ℝ) *
            (multivariateGaussianPDFReal (w j) (K j) x *
              Real.log (multivariateGaussianPDFReal (w j) (K j) x))) volume := fun j ↦
    (InformationTheory.integrable_mul_multivariateGaussianPDFReal (w j) (hK j) _).add
      ((hcomp j).const_mul _)
  have hint_le := integral_mono (integrable_finsetSum _ fun j _ ↦ hterm_int j) hmix
    (sum_weights_mul_log_le_mixture_mul_log p w hK)
  rw [integral_finsetSum _ fun j _ ↦ hterm_int j] at hint_le
  have hsum_eval :
      (∑ j : κ,
          ∫ x : EuclideanSpace ℝ ι,
            ((p.weights j : ℝ) * Real.log (p.weights j : ℝ) *
                multivariateGaussianPDFReal (w j) (K j) x +
              (p.weights j : ℝ) *
                (multivariateGaussianPDFReal (w j) (K j) x *
                  Real.log (multivariateGaussianPDFReal (w j) (K j) x)))) =
        (∑ j : κ, (p.weights j : ℝ) * Real.log (p.weights j : ℝ)) -
          ∑ j : κ,
            (p.weights j : ℝ) *
              InformationTheory.shannonDiffEntropy (multivariateGaussianPDFReal (w j) (K j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_add (InformationTheory.integrable_mul_multivariateGaussianPDFReal (w j) (hK j) _)
        ((hcomp j).const_mul _),
      InformationTheory.integral_mul_multivariateGaussianPDFReal (w j) (hK j) _,
      integral_const_mul, InformationTheory.shannonDiffEntropy_def]
    ring
  rw [hsum_eval] at hint_le
  have hneg_sum :
      (∑ j : κ, -(p.weights j : ℝ) * Real.log (p.weights j : ℝ)) =
        -(∑ j : κ, (p.weights j : ℝ) * Real.log (p.weights j : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [InformationTheory.shannonDiffEntropy_def, hneg_sum]
  linarith
/-- **Closed-form component-entropy upper bound (Section 1.2 & Section 3)**:
$h(\mathbf{X}) \le \sum_{j \in \kappa} p_j \ln \frac{1}{p_j} +
\sum_{j \in \kappa} p_j \cdot \frac{1}{2} \ln \det(2\pi e K_j)$. -/
theorem shannonDiffEntropy_multivariateGaussianMixturePDFReal_le_closedForm
    (p : StdSimplex ℝ≥0 κ) (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ}
    (hK : ∀ j, (K j).PosDef) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) ≤
      (∑ j : κ, -(p.weights j : ℝ) * Real.log (p.weights j : ℝ)) +
        ∑ j : κ, (p.weights j : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((2 * Real.pi * Real.exp 1) • K j).det)) := by
  refine (shannonDiffEntropy_multivariateGaussianMixturePDFReal_le p w hK).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [shannonDiffEntropy_multivariateGaussianPDFReal (w j) (hK j)]

end Papers.arxiv_2503_14047
