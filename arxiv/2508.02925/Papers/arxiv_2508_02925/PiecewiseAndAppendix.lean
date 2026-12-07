module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo",
   arXiv:2508.02925, https://arxiv.org/abs/2508.02925. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02925.VarianceReduction
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Distributions.Tilted

/-!
# Piecewise Integration, Summation by Parts, and Optimal Mesh under Importance Sampling

This module formalizes Appendices A, B, and C of Beck, Liu, von Schwerin, and Tempone,
*Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo* (`arXiv:2508.02925`):

1. **Piecewise Borel partition and analytic $y_1$-integration** (Appendix A:
   `stoppingRegion`, `stoppingRegion_levelSet_eq`, `measurableSet_stoppingRegion_of_continuous`,
   `integral_piecewiseAdaptiveQoI_eq_tsum`, `stoppingThreshold1D`,
   `exp_neg_stoppingThreshold1D_eq`, `integral_Ioc_exp_neg_gaussianReal_eq_cdf`, `levelCdfWeight`):
   characterizes the sample-dependent mesh stopping sets $Y_{k, \mathrm{TOL}}$ as finite
   intersections of open and closed half-spaces of continuous residuals, proves Borel
   measurability and countable partition expectation decomposition, derives the exact 1-D $y_1$-cut
   thresholds $s_k$, and evaluates $\int_{s_k}^{s_{k-1}} e^{-y_1} \varphi(y_1)\,\mathrm{d}y_1 =
   e^{1/2}(\Phi(s_{k-1} + 1) - \Phi(s_k + 1))$.
2. **Abel summation by parts and tail weight asymptotics** (Appendix B:
   `tailCdfWeight`, `tsum_mul_levelCdfWeight_eq_tsum_diff_mul_tail`,
   `tailCdfWeight_antitone`, `tendsto_tailCdfWeight_atTop`, `tendsto_tailCdfWeight_tol_zero`):
   proves the summation-by-parts identity
   $\sum_{k=0}^\infty \tilde{Q}_k \mu_k = \sum_{k=0}^\infty \Delta\tilde{Q}_k \check{\mu}_k$
   with $\check{\mu}_k = \sum_{j=k}^\infty \mu_j = 1 - \Phi(s_{k-1} + 1)$, establishes that
   $\check{\mu}_k \downarrow 0$ monotonically as $k \to \infty$ for fixed $\mathrm{TOL}$, and
   proves $\check{\mu}_k \to 1$ as $\mathrm{TOL} \to 0^+$ for fixed $k \ge 1$.
3. **Constrained mesh optimization under importance sampling** (Appendix C:
   `isOptimalMeshFunction`, `integral_rho_mul_isOptimalMeshFunction_rpow_eq`,
   `isOptimalMeshFunction_minimizes_work`):
   defines the IS-optimal mesh-size function
   $h^*(\mathbf{x}; \mathbf{y}) = (\mathrm{TOL} / Z_{\mathrm{IS}})^{1/p}
   \ell(\mathbf{y})^{-1/(p+d)} \rho(\mathbf{x}; \mathbf{y})^{-1/(p+d)}$, verifies the modified
   spatial error identity of Eq. (85) and constraint saturation, and proves via Young's
   inequality that $h^*$ globally minimizes the expected work
   $\mathbb{E}_{\varphi_{\bm{\alpha}}}[\int_{\mathcal{D}}
   h(\mathbf{x}; \mathbf{y})^{-d}\,\mathrm{d}\mathbf{x}]$
   among all positive admissible mesh functions satisfying
   $\mathbb{E}_{\varphi_{\bm{\alpha}}}[\int_{\mathcal{D}} \rho(\mathbf{x}; \mathbf{y})
   h(\mathbf{x}; \mathbf{y})^p \ell(\mathbf{y})\,\mathrm{d}\mathbf{x}] \le \mathrm{TOL}$.

## Main declarations

- `Papers.arxiv_2508_02925.stoppingRegion`,
  `Papers.arxiv_2508_02925.stoppingRegion_levelSet_eq`,
  `Papers.arxiv_2508_02925.measurableSet_stoppingRegion_of_continuous`,
  `Papers.arxiv_2508_02925.integral_piecewiseAdaptiveQoI_eq_tsum`,
  `Papers.arxiv_2508_02925.stoppingThreshold1D`,
  `Papers.arxiv_2508_02925.exp_neg_stoppingThreshold1D_eq`,
  `Papers.arxiv_2508_02925.integral_Ioc_exp_neg_gaussianReal_eq_cdf`,
  `Papers.arxiv_2508_02925.levelCdfWeight`
- `Papers.arxiv_2508_02925.tailCdfWeight`,
  `Papers.arxiv_2508_02925.sum_mul_levelCdfWeight_eq_sum_diff_mul_tail`,
  `Papers.arxiv_2508_02925.tailCdfWeight_antitone`,
  `Papers.arxiv_2508_02925.tendsto_tailCdfWeight_atTop`,
  `Papers.arxiv_2508_02925.tendsto_tailCdfWeight_tol_zero`
- `Papers.arxiv_2508_02925.isOptimalMeshFunction`,
  `Papers.arxiv_2508_02925.integral_rho_mul_isOptimalMeshFunction_rpow_eq`,
  `Papers.arxiv_2508_02925.isOptimalMeshFunction_minimizes_work`

## Source correspondence

- `appendix_MLQMC.tex`: Appendix A (Eqs. (68)--(69), (74)--(75), (78)), Appendix B (Eq. (79)),
  Appendix C (Eqs. (81), (84)--(85)).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_02925

/-! ### Appendix A: Stopping Regions, Borel Measurability, and Analytic $y_1$-Integration -/

section PiecewiseIntegration

/-- Stopping-level parameter region
$Y_{k, \mathrm{TOL}} =
\{\mathbf{y} \in \mathbb{R}^s : \mathcal{K}(\mathbf{y}, \mathrm{TOL}) = k\}$. -/
def stoppingRegion {s : ℕ} (K : (Fin s → ℝ) → ℝ → ℕ) (tol : ℝ) (k : ℕ) : Set (Fin s → ℝ) :=
  {y : Fin s → ℝ | K y tol = k}

/-- Explicit half-space representation of $Y_{k, \mathrm{TOL}}$ when
$\mathcal{K}(\mathbf{y}, \mathrm{TOL})$ is the first-hitting index of the continuous residual
sequence $\{g_j(\cdot, \mathrm{TOL})\}_{j \ge 0}$:
$Y_{k, \mathrm{TOL}} = \{\mathbf{y} : g_0(\mathbf{y}, \mathrm{TOL}) > 0, \dots,
g_{k-1}(\mathbf{y}, \mathrm{TOL}) > 0, g_k(\mathbf{y}, \mathrm{TOL}) \le 0\}$. -/
theorem stoppingRegion_levelSet_eq {s : ℕ} {K : (Fin s → ℝ) → ℝ → ℕ}
    {g : ℕ → (Fin s → ℝ) → ℝ → ℝ} {tol : ℝ}
    (hK : ∀ (y : Fin s → ℝ) (k : ℕ),
      K y tol = k ↔ (∀ j < k, 0 < g j y tol) ∧ g k y tol ≤ 0)
    (k : ℕ) :
    stoppingRegion K tol k =
      (⋂ j ∈ Finset.range k, {y : Fin s → ℝ | 0 < g j y tol}) ∩
        {y : Fin s → ℝ | g k y tol ≤ 0} := by
  ext y
  simp only [stoppingRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    Finset.mem_range, hK y k]

/-- Borel measurability of every stopping region $Y_{k, \mathrm{TOL}}$ when each residual
$g_j(\cdot, \mathrm{TOL})$ is continuous on $\mathbb{R}^s$. -/
theorem measurableSet_stoppingRegion_of_continuous {s : ℕ} {K : (Fin s → ℝ) → ℝ → ℕ}
    {g : ℕ → (Fin s → ℝ) → ℝ → ℝ} {tol : ℝ}
    (hK : ∀ (y : Fin s → ℝ) (k : ℕ),
      K y tol = k ↔ (∀ j < k, 0 < g j y tol) ∧ g k y tol ≤ 0)
    (hg : ∀ j : ℕ, Continuous (fun y : Fin s → ℝ ↦ g j y tol)) (k : ℕ) :
    MeasurableSet (stoppingRegion K tol k) := by
  rw [stoppingRegion_levelSet_eq hK k]
  refine MeasurableSet.inter ?_ (isClosed_le (hg k) continuous_const).measurableSet
  refine Finset.measurableSet_biInter _ fun j _ ↦ ?_
  exact (isOpen_lt continuous_const (hg j)).measurableSet

/-- Pairwise disjointness of the stopping regions $\{Y_{k, \mathrm{TOL}}\}_{k \ge 0}$. -/
lemma pairwiseDisjoint_stoppingRegion {s : ℕ} (K : (Fin s → ℝ) → ℝ → ℕ) (tol : ℝ) :
    Pairwise (Function.onFun Disjoint (stoppingRegion K tol)) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro y hyi hyj
  exact hij (hyi.symm.trans hyj)

/-- Union identity $\bigcup_{k=0}^\infty Y_{k, \mathrm{TOL}} = \mathbb{R}^s$. -/
lemma iUnion_stoppingRegion_eq_univ {s : ℕ} (K : (Fin s → ℝ) → ℝ → ℕ) (tol : ℝ) :
    (⋃ k : ℕ, stoppingRegion K tol k) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, stoppingRegion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨K y tol, rfl⟩

/-- Countable Borel partition decomposition of the adaptive QoI expectation:
$\int_{\mathbb{R}^s} \bar{Q}_{\mathcal{K}(\mathbf{y}, \mathrm{TOL})}(\mathbf{y})\,
\mathrm{d}\gamma_s(\mathbf{y}) =
\sum_{k=0}^\infty \int_{Y_{k, \mathrm{TOL}}} \bar{Q}_k(\mathbf{y})\,
\mathrm{d}\gamma_s(\mathbf{y})$. -/
theorem integral_piecewiseAdaptiveQoI_eq_tsum {s : ℕ} (K : (Fin s → ℝ) → ℝ → ℕ)
    (Qbar : ℕ → (Fin s → ℝ) → ℝ) (tol : ℝ)
    (hmeas : ∀ k : ℕ, MeasurableSet (stoppingRegion K tol k))
    (hint : Integrable (fun y : Fin s → ℝ ↦ Qbar (K y tol) y) (QMC.stdGaussianPi s)) :
    (∫ y : Fin s → ℝ, Qbar (K y tol) y ∂QMC.stdGaussianPi s) =
      ∑' k : ℕ, ∫ y in stoppingRegion K tol k, Qbar k y ∂QMC.stdGaussianPi s := by
  have huniv :
      (∫ y : Fin s → ℝ, Qbar (K y tol) y ∂QMC.stdGaussianPi s) =
      ∫ y in (⋃ k : ℕ, stoppingRegion K tol k), Qbar (K y tol) y ∂QMC.stdGaussianPi s := by
    rw [iUnion_stoppingRegion_eq_univ, Measure.restrict_univ]
  rw [huniv, integral_iUnion hmeas (pairwiseDisjoint_stoppingRegion K tol) hint.integrableOn]
  congr 1
  funext k
  refine setIntegral_congr_fun (hmeas k) fun y hy ↦ ?_
  rw [hy]

/-- Closed-form 1-D $y_1$-discontinuity threshold $s_k$ solving
$e^{-s_k p / (p + d)} \tilde{E}_k = R_{\mathrm{TOL}}$ from Eq. (74). -/
def stoppingThreshold1D (p dReal Etilde Rtol : ℝ) : ℝ :=
  -((p + dReal) / p) * Real.log (Rtol / Etilde)

/-- Verification that `stoppingThreshold1D` satisfies Eq. (74):
$e^{-s_k p / (p + d)} \tilde{E}_k = R_{\mathrm{TOL}}$. -/
theorem exp_neg_stoppingThreshold1D_eq {p dReal Etilde Rtol : ℝ}
    (hp : 0 < p) (hd : 0 < dReal) (hE : 0 < Etilde) (hR : 0 < Rtol) :
    Real.exp (-stoppingThreshold1D p dReal Etilde Rtol * (p / (p + dReal))) * Etilde = Rtol := by
  have hpd : 0 < p + dReal := add_pos hp hd
  rw [stoppingThreshold1D]
  have hexp :
      -(-((p + dReal) / p) * Real.log (Rtol / Etilde)) * (p / (p + dReal)) =
        Real.log (Rtol / Etilde) := by
    field_simp [hp.ne', hpd.ne']
  rw [hexp, Real.exp_log (div_pos hR hE), div_mul_cancel₀ _ hE.ne']

/-- Analytic 1-D Gaussian $y_1$-integration over a discontinuity interval $(s_k, s_{k-1}]$:
$\int_{s_k}^{s_{k-1}} e^{-y_1} \varphi(y_1)\,\mathrm{d}y_1 =
e^{1/2}(\Phi(s_{k-1} + 1) - \Phi(s_k + 1))$ for $s_k \le s_{k-1}$. -/
theorem integral_Ioc_exp_neg_gaussianReal_eq_cdf {sk skPrev : ℝ} (hsk : sk ≤ skPrev) :
    ∫ y₁ in Set.Ioc sk skPrev, Real.exp (-y₁) ∂gaussianReal 0 1 =
      Real.exp (1 / 2) *
        (cdf (gaussianReal 0 1) (skPrev + 1) - cdf (gaussianReal 0 1) (sk + 1)) := by
  have h := TauCeti.Probability.setIntegral_exp_mul_gaussianReal 0 1 (-1) (Set.Ioc sk skPrev)
  simp only [neg_one_mul, zero_mul, NNReal.coe_one, one_mul, neg_sq, zero_add] at h
  have hcdf := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one
    (-1) (v := 1) one_ne_zero hsk Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, sub_neg_eq_add] at hcdf
  rw [h, hcdf]
  congr 1; norm_num

/-- Analytic 1-D Gaussian $y_1$-integration over the top interval $(s_0, +\infty)$
($s_{-1} = +\infty$):
$\int_{s_0}^{\infty} e^{-y_1} \varphi(y_1)\,\mathrm{d}y_1 = e^{1/2}(1 - \Phi(s_0 + 1))$. -/
theorem integral_Ioi_exp_neg_gaussianReal_eq_cdf (s₀ : ℝ) :
    ∫ y₁ in Set.Ioi s₀, Real.exp (-y₁) ∂gaussianReal 0 1 =
      Real.exp (1 / 2) * (1 - cdf (gaussianReal 0 1) (s₀ + 1)) := by
  have h := TauCeti.Probability.setIntegral_exp_mul_gaussianReal 0 1 (-1) (Set.Ioi s₀)
  simp only [neg_one_mul, zero_mul, NNReal.coe_one, one_mul, neg_sq, zero_add] at h
  have hcdf := TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (-1) (v := 1) one_ne_zero s₀
  simp only [NNReal.coe_one, Real.sqrt_one, div_one] at hcdf
  have hsym := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (s₀ + 1)
  rw [show -(s₀ + 1) = -1 - s₀ by ring] at hsym
  rw [h, hcdf, hsym]
  congr 1; norm_num

/-- Shifted Gaussian CDF interval weight $\mu_k$ of Eq. (78), with $s_{-1} = +\infty$
($\Phi(+\infty) = 1$). -/
def levelCdfWeight (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 - cdf (gaussianReal 0 1) (s 0 + 1)
  | k + 1 => cdf (gaussianReal 0 1) (s k + 1) - cdf (gaussianReal 0 1) (s (k + 1) + 1)

/-- Partial sum telescoping of `levelCdfWeight`:
$\sum_{k=0}^K \mu_k = 1 - \Phi(s_K + 1)$. -/
theorem sum_levelCdfWeight_eq (s : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), levelCdfWeight s k = 1 - cdf (gaussianReal 0 1) (s K + 1) := by
  induction K with
  | zero => simp [levelCdfWeight]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, levelCdfWeight]
    ring

end PiecewiseIntegration

/-! ### Appendix B: Summation by Parts and Tail Weight Asymptotics -/

section SummationByParts

/-- Tail CDF weight $\check{\mu}_k = \sum_{j=k}^\infty \mu_j$ equal to $1$ at $k = 0$ and
$\Phi(s_{k-1} + 1)$ for $k \ge 1$ when $s_n \to -\infty$. -/
def tailCdfWeight (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => cdf (gaussianReal 0 1) (s k + 1)

/-- Nonnegativity of `levelCdfWeight` when the threshold sequence $s_0 \ge s_1 \ge \dots$ is
monotone nonincreasing (`Antitone s`). -/
lemma levelCdfWeight_nonneg {s : ℕ → ℝ} (hs : Antitone s) (k : ℕ) :
    0 ≤ levelCdfWeight s k := by
  cases k with
  | zero =>
    simp only [levelCdfWeight, sub_nonneg]
    exact cdf_le_one (gaussianReal 0 1) (s 0 + 1)
  | succ m =>
    simp only [levelCdfWeight, sub_nonneg]
    exact monotone_cdf (gaussianReal 0 1) (add_le_add_left (hs (Nat.le_succ m)) 1)

/-- Exact tail series identity $\sum_{j=k}^\infty \mu_j = \check{\mu}_k$ when $s_n$ is
nonincreasing with $s_n \to -\infty$. -/
theorem hasSum_levelCdfWeight_tail {s : ℕ → ℝ} (hs : Antitone s)
    (hs_bot : Tendsto s atTop atBot) (k : ℕ) :
    HasSum (fun j : ℕ ↦ levelCdfWeight s (k + j)) (tailCdfWeight s k) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ levelCdfWeight_nonneg hs (k + j)) _ |>.mpr ?_
  have hshift : Tendsto (fun n : ℕ ↦ s (k + n - 1) + 1) atTop atBot := by
    refine tendsto_atBot_add_const_right atTop 1 (hs_bot.comp ?_)
    exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hcdf : Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1) (s (k + n - 1) + 1)) atTop (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp hshift
  have hpref : ∑ j ∈ Finset.range k, levelCdfWeight s j = 1 - tailCdfWeight s k := by
    cases k with
    | zero => simp [tailCdfWeight]
    | succ m =>
      rw [sum_levelCdfWeight_eq]
      rfl
  have h_eq : ∀ᶠ n in atTop,
      ∑ j ∈ Finset.range n, levelCdfWeight s (k + j) =
        tailCdfWeight s k - cdf (gaussianReal 0 1) (s (k + n - 1) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsplit : ∑ j ∈ Finset.range (k + n), levelCdfWeight s j =
        (∑ j ∈ Finset.range k, levelCdfWeight s j) +
          ∑ j ∈ Finset.range n, levelCdfWeight s (k + j) :=
      Finset.sum_range_add (levelCdfWeight s) k n
    have htot : ∑ j ∈ Finset.range (k + n), levelCdfWeight s j =
        1 - cdf (gaussianReal 0 1) (s (k + n - 1) + 1) := by
      have hk : k + n = (k + n - 1) + 1 := by omega
      rw [hk, sum_levelCdfWeight_eq]
      simp only [Nat.add_sub_cancel]
    rw [htot, hpref] at hsplit
    linarith
  have hlim : Tendsto
      (fun n : ℕ ↦ tailCdfWeight s k - cdf (gaussianReal 0 1) (s (k + n - 1) + 1))
      atTop (𝓝 (tailCdfWeight s k)) := by
    have h1 : Tendsto
        (fun n : ℕ ↦ tailCdfWeight s k - cdf (gaussianReal 0 1) (s (k + n - 1) + 1))
        atTop (𝓝 (tailCdfWeight s k - 0)) :=
      tendsto_const_nhds.sub hcdf
    rwa [sub_zero] at h1
  exact hlim.congr' (h_eq.mono fun _ h ↦ h.symm)

/-- **Abel Summation-by-Parts Identity** (Appendix B, Eq. (79)):
for any sequence $\tilde{Q}_k$ with differences $\Delta \tilde{Q}_0 = \tilde{Q}_0$ and
$\Delta \tilde{Q}_{k+1} = \tilde{Q}_{k+1} - \tilde{Q}_k$,
$\sum_{k=0}^K \tilde{Q}_k \mu_k =
\sum_{k=0}^K \Delta \tilde{Q}_k \check{\mu}_k - \tilde{Q}_K \Phi(s_K + 1)$. -/
theorem sum_mul_levelCdfWeight_eq_sum_diff_mul_tail (Qtilde : ℕ → ℝ) (s : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), Qtilde k * levelCdfWeight s k =
      ∑ k ∈ Finset.range (K + 1),
        mlmcLevelDiff (fun j (_ : Unit) ↦ Qtilde j) k () * tailCdfWeight s k -
        Qtilde K * cdf (gaussianReal 0 1) (s K + 1) := by
  induction K with
  | zero =>
    simp [levelCdfWeight, tailCdfWeight]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hlev : levelCdfWeight s (m + 1) =
        cdf (gaussianReal 0 1) (s m + 1) - cdf (gaussianReal 0 1) (s (m + 1) + 1) := rfl
    have htail : tailCdfWeight s (m + 1) = cdf (gaussianReal 0 1) (s m + 1) := rfl
    have hdiff : mlmcLevelDiff (fun j (_ : Unit) ↦ Qtilde j) (m + 1) () =
        Qtilde (m + 1) - Qtilde m := mlmcLevelDiff_succ _ m ()
    rw [hlev, htail, hdiff]
    ring

/-- **Infinite Abel Summation-by-Parts Identity** (Appendix B, Eq. (79)):
when $s_0 \ge s_1 \ge \dots$ is monotone nonincreasing with summable Gaussian tail weights
$\check{\mu}_k = \Phi(s_{k-1} + 1)$ and $\tilde{Q} : \mathbb{N} \to \mathbb{R}$ is bounded,
$\sum_{k=0}^\infty \tilde{Q}_k \mu_k = \sum_{k=0}^\infty \Delta \tilde{Q}_k \check{\mu}_k$. -/
theorem tsum_mul_levelCdfWeight_eq_tsum_diff_mul_tail {Qtilde s : ℕ → ℝ}
    (hs : Antitone s) (hsum_tail : Summable (tailCdfWeight s))
    {M : ℝ} (hQ : ∀ k : ℕ, |Qtilde k| ≤ M) :
    ∑' k : ℕ, Qtilde k * levelCdfWeight s k =
      ∑' k : ℕ, mlmcLevelDiff (fun j (_ : Unit) ↦ Qtilde j) k () * tailCdfWeight s k := by
  have hM : 0 ≤ M := (abs_nonneg (Qtilde 0)).trans (hQ 0)
  have hlev_le : ∀ k : ℕ, levelCdfWeight s k ≤ tailCdfWeight s k := by
    intro k
    cases k with
    | zero =>
      simp only [levelCdfWeight, tailCdfWeight]
      linarith [cdf_nonneg (gaussianReal 0 1) (s 0 + 1)]
    | succ m =>
      simp only [levelCdfWeight, tailCdfWeight]
      linarith [cdf_nonneg (gaussianReal 0 1) (s (m + 1) + 1)]
  have hsum_lev : Summable (levelCdfWeight s) :=
    hsum_tail.of_nonneg_of_le (levelCdfWeight_nonneg hs) hlev_le
  have hsum_lhs : Summable (fun k : ℕ ↦ Qtilde k * levelCdfWeight s k) := by
    refine Summable.of_norm_bounded (hsum_lev.mul_left M) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (levelCdfWeight_nonneg hs k)]
    exact mul_le_mul_of_nonneg_right (hQ k) (levelCdfWeight_nonneg hs k)
  have htail_nn : ∀ k : ℕ, 0 ≤ tailCdfWeight s k := by
    intro k
    cases k with
    | zero => exact zero_le_one
    | succ m => exact cdf_nonneg _ _
  have hsum_rhs :
      Summable (fun k : ℕ ↦
        mlmcLevelDiff (fun j (_ : Unit) ↦ Qtilde j) k () * tailCdfWeight s k) := by
    refine Summable.of_norm_bounded (hsum_tail.mul_left (2 * M)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (htail_nn k)]
    refine mul_le_mul_of_nonneg_right ?_ (htail_nn k)
    cases k with
    | zero =>
      rw [mlmcLevelDiff_zero]
      linarith [hQ 0]
    | succ m =>
      rw [mlmcLevelDiff_succ]
      calc |Qtilde (m + 1) - Qtilde m| ≤ |Qtilde (m + 1)| + |Qtilde m| := abs_sub _ _
        _ ≤ M + M := add_le_add (hQ (m + 1)) (hQ m)
        _ = 2 * M := by ring
  have hcdf : Tendsto (fun k : ℕ ↦ cdf (gaussianReal 0 1) (s k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum_tail.tendsto_atTop_zero
  have hrem_tendsto :
      Tendsto (fun K : ℕ ↦ Qtilde K * cdf (gaussianReal 0 1) (s K + 1)) atTop (𝓝 0) := by
    have hlo : Tendsto (fun k : ℕ ↦ -M * cdf (gaussianReal 0 1) (s k + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -M)).mul hcdf
    have hhi : Tendsto (fun k : ℕ ↦ M * cdf (gaussianReal 0 1) (s k + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul hcdf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun k ↦ ?_) (fun k ↦ ?_)
    · have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1) (s k + 1) := cdf_nonneg _ _
      nlinarith [neg_abs_le (Qtilde k), hQ k]
    · have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1) (s k + 1) := cdf_nonneg _ _
      nlinarith [le_abs_self (Qtilde k), hQ k]
  have h_lhs_tendsto :
      Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1), Qtilde k * levelCdfWeight s k)
        atTop (𝓝 (∑' k : ℕ, Qtilde k * levelCdfWeight s k)) :=
    (hsum_lhs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h_rhs_tendsto :
      Tendsto
        (fun K : ℕ ↦
          ∑ k ∈ Finset.range (K + 1),
            mlmcLevelDiff (fun j (_ : Unit) ↦ Qtilde j) k () * tailCdfWeight s k)
        atTop (𝓝 (∑' k : ℕ, Qtilde k * levelCdfWeight s k)) := by
    have h_eq :
        (fun K : ℕ ↦
          ∑ k ∈ Finset.range (K + 1),
            mlmcLevelDiff (fun j (_ : Unit) ↦ Qtilde j) k () * tailCdfWeight s k) =
        fun K : ℕ ↦
          (∑ k ∈ Finset.range (K + 1), Qtilde k * levelCdfWeight s k) +
            Qtilde K * cdf (gaussianReal 0 1) (s K + 1) := by
      ext K
      linarith [sum_mul_levelCdfWeight_eq_sum_diff_mul_tail Qtilde s K]
    rw [h_eq]
    simpa using h_lhs_tendsto.add hrem_tendsto
  have h_rhs_tendsto' :
      Tendsto
        (fun K : ℕ ↦
          ∑ k ∈ Finset.range (K + 1),
            mlmcLevelDiff (fun j (_ : Unit) ↦ Qtilde j) k () * tailCdfWeight s k)
        atTop
        (𝓝 (∑' k : ℕ, mlmcLevelDiff (fun j (_ : Unit) ↦ Qtilde j) k () * tailCdfWeight s k)) :=
    (hsum_rhs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h_rhs_tendsto h_rhs_tendsto'

/-- Monotone decrease of $\check{\mu}_k$ in $k$ when $s_0 \ge s_1 \ge \dots$ is nonincreasing. -/
theorem tailCdfWeight_antitone {s : ℕ → ℝ} (hs : Antitone s) :
    Antitone (tailCdfWeight s) := by
  intro m n hmn
  rcases m with _ | m <;> rcases n with _ | n
  · exact le_rfl
  · exact cdf_le_one _ _
  · omega
  · exact monotone_cdf (gaussianReal 0 1) (add_le_add_left (hs (Nat.succ_le_succ_iff.mp hmn)) 1)

/-- For a fixed tolerance with $s_k \to -\infty$, $\check{\mu}_k \to 0$ as $k \to \infty$. -/
theorem tendsto_tailCdfWeight_atTop {s : ℕ → ℝ} (hs_bot : Tendsto s atTop atBot) :
    Tendsto (tailCdfWeight s) atTop (𝓝 0) := by
  have hshift : Tendsto (fun k : ℕ ↦ s k + 1) atTop atBot :=
    tendsto_atBot_add_const_right atTop 1 hs_bot
  have hcdf : Tendsto (fun k : ℕ ↦ cdf (gaussianReal 0 1) (s k + 1)) atTop (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp hshift
  exact (tendsto_add_atTop_iff_nat 1).mp hcdf

/-- For a fixed level index $k \ge 1$, if the threshold $s_{k-1}(\mathrm{TOL}) \to +\infty$ as
$\mathrm{TOL} \to 0^+$, then $\check{\mu}_k(\mathrm{TOL}) \to 1$. -/
theorem tendsto_tailCdfWeight_tol_zero {s : ℝ → ℕ → ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hs_top : Tendsto (fun tol : ℝ ↦ s tol (k - 1)) (𝓝[>] 0) atTop) :
    Tendsto (fun tol : ℝ ↦ tailCdfWeight (s tol) k) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one] at hs_top
  have hshift : Tendsto (fun tol : ℝ ↦ s tol m + 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right (𝓝[>] 0) 1 hs_top
  exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp hshift

end SummationByParts

/-! ### Appendix C: Optimal Mesh-Size Function under Importance Sampling -/

section ImportanceSamplingOptimalMesh

variable {d s : ℕ} {D : Set (Fin d → ℝ)}

/-- Optimal sample-dependent mesh-size function under importance sampling proposal
$\varphi_{\bm{\alpha}}$ with likelihood ratio $\ell(\mathbf{y}) = \varphi(\mathbf{y}) /
\varphi_{\bm{\alpha}}(\mathbf{y})$ (Appendix C, Eq. (84)):
$h^*(\mathbf{x}; \mathbf{y}) = \frac{\mathrm{TOL}^{1/p}}{Z_{\mathrm{IS}}^{1/p}}
\ell(\mathbf{y})^{-1/(p+d)} \rho(\mathbf{x}; \mathbf{y})^{-1/(p+d)}$. -/
@[expose]
def isOptimalMeshFunction (tol p dReal ZIS : ℝ) (ell : (Fin s → ℝ) → ℝ)
    (ρ : (Fin d → ℝ) → (Fin s → ℝ) → ℝ) (x : Fin d → ℝ) (y : Fin s → ℝ) : ℝ :=
  (tol ^ (1 / p) / ZIS ^ (1 / p)) *
    (ell y) ^ (-(1 / (p + dReal))) * (ρ x y) ^ (-(1 / (p + dReal)))

/-- Defining formula for `isOptimalMeshFunction`. -/
lemma isOptimalMeshFunction_def (tol p dReal ZIS : ℝ) (ell : (Fin s → ℝ) → ℝ)
    (ρ : (Fin d → ℝ) → (Fin s → ℝ) → ℝ) (x : Fin d → ℝ) (y : Fin s → ℝ) :
    isOptimalMeshFunction tol p dReal ZIS ell ρ x y =
      (tol ^ (1 / p) / ZIS ^ (1 / p)) *
        (ell y) ^ (-(1 / (p + dReal))) * (ρ x y) ^ (-(1 / (p + dReal))) := rfl

/-- Positivity of `isOptimalMeshFunction` when $\mathrm{TOL}, Z_{\mathrm{IS}}, \ell, \rho > 0$. -/
lemma isOptimalMeshFunction_pos {tol p dReal ZIS : ℝ} (htol : 0 < tol) (hZ : 0 < ZIS)
    {ell : (Fin s → ℝ) → ℝ} {ρ : (Fin d → ℝ) → (Fin s → ℝ) → ℝ}
    {x : Fin d → ℝ} {y : Fin s → ℝ} (hell : 0 < ell y) (hρ : 0 < ρ x y) :
    0 < isOptimalMeshFunction tol p dReal ZIS ell ρ x y := by
  rw [isOptimalMeshFunction_def]
  exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos htol _) (Real.rpow_pos_of_pos hZ _))
    (Real.rpow_pos_of_pos hell _)) (Real.rpow_pos_of_pos hρ _)

/-- Modified pathwise spatial error identity under importance sampling (Appendix C, Eq. (85)):
$\int_{\mathcal{D}} \rho(\mathbf{x}; \mathbf{y}) h^*(\mathbf{x}; \mathbf{y})^p\,\mathrm{d}\mathbf{x}
= \frac{\mathrm{TOL}}{Z_{\mathrm{IS}}} \int_{\mathcal{D}}
\rho(\mathbf{x}; \mathbf{y})^{d/(p+d)} \ell(\mathbf{y})^{-p/(p+d)}\,\mathrm{d}\mathbf{x}$. -/
theorem integral_rho_mul_isOptimalMeshFunction_rpow_eq
    (hD : MeasurableSet D) {tol p dReal ZIS : ℝ} (htol : 0 ≤ tol) (hp : 0 < p) (hd : 0 < dReal)
    (hZ : 0 < ZIS) {ell : (Fin s → ℝ) → ℝ} {ρ : (Fin d → ℝ) → (Fin s → ℝ) → ℝ}
    {y : Fin s → ℝ} (hell : 0 < ell y) (hρ : ∀ x ∈ D, 0 < ρ x y) :
    ∫ x in D, ρ x y * (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ p =
      (tol / ZIS) * ∫ x in D, ρ x y ^ (dReal / (p + dReal)) * ell y ^ (-(p / (p + dReal))) := by
  have hpd : 0 < p + dReal := add_pos hp hd
  have hpointwise : ∀ x ∈ D,
      ρ x y * (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ p =
        (tol / ZIS) * (ρ x y ^ (dReal / (p + dReal)) * ell y ^ (-(p / (p + dReal)))) :=
    fun x hx ↦ by
      have hρx := hρ x hx
      rw [isOptimalMeshFunction_def,
        Real.mul_rpow
          (mul_nonneg (div_nonneg (Real.rpow_nonneg htol _) (Real.rpow_nonneg hZ.le _))
            (Real.rpow_nonneg hell.le _))
          (Real.rpow_nonneg hρx.le _),
        Real.mul_rpow (div_nonneg (Real.rpow_nonneg htol _) (Real.rpow_nonneg hZ.le _))
          (Real.rpow_nonneg hell.le _),
        Real.div_rpow (Real.rpow_nonneg htol _) (Real.rpow_nonneg hZ.le _),
        ← Real.rpow_mul htol, ← Real.rpow_mul hZ.le, ← Real.rpow_mul hell.le,
        ← Real.rpow_mul hρx.le, one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one]
      have he1 : -(1 / (p + dReal)) * p = -(p / (p + dReal)) := by ring
      have he2 : 1 + -(p / (p + dReal)) = dReal / (p + dReal) := by
        field_simp [hpd.ne']; ring
      calc ρ x y * (tol / ZIS * ell y ^ (-(1 / (p + dReal)) * p) *
              ρ x y ^ (-(1 / (p + dReal)) * p))
          = (tol / ZIS) * ((ρ x y ^ (1 : ℝ) * ρ x y ^ (-(1 / (p + dReal)) * p)) *
              ell y ^ (-(1 / (p + dReal)) * p)) := by
            rw [Real.rpow_one]; ring
        _ = (tol / ZIS) * (ρ x y ^ (1 + -(1 / (p + dReal)) * p) *
              ell y ^ (-(1 / (p + dReal)) * p)) := by
            rw [← Real.rpow_add hρx]
        _ = (tol / ZIS) * (ρ x y ^ (dReal / (p + dReal)) * ell y ^ (-(p / (p + dReal)))) := by
            rw [he1, he2]
  have hcongr :
      (∫ x in D, ρ x y * (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ p) =
      ∫ x in D, (tol / ZIS) * (ρ x y ^ (dReal / (p + dReal)) * ell y ^ (-(p / (p + dReal)))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hD] with x hx
    exact hpointwise x hx
  rw [hcongr, integral_const_mul]

/-- Pointwise Young inequality bound establishing global optimality of $h^*$ for the constrained
mesh optimization problem (Eqs. (81), (84)):
$(h^*)^{-d} \le \frac{p}{p + d} h^{-d} +
\frac{d}{p + d} \left(\frac{Z_{\mathrm{IS}}}{\mathrm{TOL}}\right)^{(p+d)/p}
\rho h^p \ell$. -/
theorem isOptimalMeshFunction_rpow_neg_le_young {tol p dReal ZIS : ℝ}
    (htol : 0 < tol) (hp : 0 < p) (hd : 0 < dReal) (hZ : 0 < ZIS)
    {ell : (Fin s → ℝ) → ℝ} {ρ : (Fin d → ℝ) → (Fin s → ℝ) → ℝ}
    {x : Fin d → ℝ} {y : Fin s → ℝ} (hell : 0 < ell y) (hρ : 0 < ρ x y)
    {h : ℝ} (hh : 0 < h) :
    (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal) ≤
      (p / (p + dReal)) * h ^ (-dReal) +
        (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) * (ρ x y * h ^ p * ell y)) := by
  have hpd : 0 < p + dReal := add_pos hp hd
  set hs : ℝ := isOptimalMeshFunction tol p dReal ZIS ell ρ x y
  have hhs : 0 < hs := isOptimalMeshFunction_pos htol hZ hell hρ
  have hconj_eq : ((p + dReal) / p)⁻¹ + ((p + dReal) / dReal)⁻¹ = 1 := by
    field_simp [hp.ne', hd.ne', hpd.ne']
  have hyoung := Real.geom_mean_le_arith_mean2_weighted
    (show (0 : ℝ) ≤ ((p + dReal) / p)⁻¹ by positivity)
    (show (0 : ℝ) ≤ ((p + dReal) / dReal)⁻¹ by positivity)
    (Real.rpow_nonneg hh.le (-dReal))
    (mul_nonneg (Real.rpow_nonneg hhs.le (-(p + dReal))) (Real.rpow_nonneg hh.le p))
    hconj_eq
  have h_lhs_id :
      (h ^ (-dReal)) ^ (((p + dReal) / p)⁻¹) *
        (hs ^ (-(p + dReal)) * h ^ p) ^ (((p + dReal) / dReal)⁻¹) = hs ^ (-dReal) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hhs.le _) (Real.rpow_nonneg hh.le _),
      ← Real.rpow_mul hh.le, ← Real.rpow_mul hhs.le, ← Real.rpow_mul hh.le]
    have he1 : -dReal * ((p + dReal) / p)⁻¹ + p * ((p + dReal) / dReal)⁻¹ = 0 := by
      rw [inv_div, inv_div]
      field_simp [hpd.ne']
      ring
    have he2 : -(p + dReal) * ((p + dReal) / dReal)⁻¹ = -dReal := by
      rw [inv_div]
      field_simp [hpd.ne']
    calc h ^ (-dReal * ((p + dReal) / p)⁻¹) *
          (hs ^ (-(p + dReal) * ((p + dReal) / dReal)⁻¹) * h ^ (p * ((p + dReal) / dReal)⁻¹))
        = (h ^ (-dReal * ((p + dReal) / p)⁻¹) * h ^ (p * ((p + dReal) / dReal)⁻¹)) *
            hs ^ (-(p + dReal) * ((p + dReal) / dReal)⁻¹) := by ring
      _ = h ^ (-dReal * ((p + dReal) / p)⁻¹ + p * ((p + dReal) / dReal)⁻¹) *
            hs ^ (-(p + dReal) * ((p + dReal) / dReal)⁻¹) := by
          rw [← Real.rpow_add hh]
      _ = hs ^ (-dReal) := by
          rw [he1, Real.rpow_zero, one_mul, he2]
  have h_term1 :
      ((p + dReal) / p)⁻¹ * h ^ (-dReal) = (p / (p + dReal)) * h ^ (-dReal) := by
    rw [inv_div]
  have hhs_neg_pd : hs ^ (-(p + dReal)) = (ZIS / tol) ^ ((p + dReal) / p) * (ρ x y * ell y) := by
    dsimp only [hs]
    rw [isOptimalMeshFunction_def,
      Real.mul_rpow
        (mul_nonneg (div_nonneg (Real.rpow_nonneg htol.le _) (Real.rpow_nonneg hZ.le _))
          (Real.rpow_nonneg hell.le _))
        (Real.rpow_nonneg hρ.le _),
      Real.mul_rpow (div_nonneg (Real.rpow_nonneg htol.le _) (Real.rpow_nonneg hZ.le _))
        (Real.rpow_nonneg hell.le _),
      Real.div_rpow (Real.rpow_nonneg htol.le _) (Real.rpow_nonneg hZ.le _),
      ← Real.rpow_mul htol.le, ← Real.rpow_mul hZ.le, ← Real.rpow_mul hell.le,
      ← Real.rpow_mul hρ.le]
    have ha1 : 1 / p * (-(p + dReal)) = -((p + dReal) / p) := by ring
    have ha2 : -(1 / (p + dReal)) * (-(p + dReal)) = 1 := by field_simp [hpd.ne']
    rw [ha1, ha2, Real.rpow_one, Real.rpow_one, Real.rpow_neg htol.le, Real.rpow_neg hZ.le,
      inv_div_inv, ← Real.div_rpow hZ.le htol.le]
    ring
  have h_term2 :
      ((p + dReal) / dReal)⁻¹ * (hs ^ (-(p + dReal)) * h ^ p) =
        (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) * (ρ x y * h ^ p * ell y)) := by
    rw [inv_div, hhs_neg_pd]
    ring
  rw [h_lhs_id, h_term1, h_term2] at hyoung
  exact hyoung

/-- **Global Optimality of $h^*$ under Importance Sampling** (Appendix C, Eq. (81)):
when $Z_{\mathrm{IS}} = \mathbb{E}_{\varphi_{\bm{\alpha}}}[\int_{\mathcal{D}}
(\ell(\mathbf{y}) \rho(\mathbf{x}; \mathbf{y}))^{d/(p+d)}\,\mathrm{d}\mathbf{x}]$,
the optimal mesh $h^*$ saturates the IS error constraint at $\mathrm{TOL}$, achieves expected work
$\mathbb{E}_{\varphi_{\bm{\alpha}}}[\int_{\mathcal{D}} (h^*)^{-d}] =
\mathrm{TOL}^{-d/p} Z_{\mathrm{IS}}^{(p+d)/p}$, and minimizes expected work among all positive
admissible mesh functions satisfying $\mathbb{E}_{\varphi_{\bm{\alpha}}}[\int_{\mathcal{D}}
\rho h^p \ell] \le \mathrm{TOL}$. -/
theorem isOptimalMeshFunction_minimizes_work
    {α : Fin s → ℝ} (hD : MeasurableSet D)
    {tol p dReal ZIS : ℝ} (htol : 0 < tol) (hp : 0 < p) (hd : 0 < dReal) (hZ : 0 < ZIS)
    {ell : (Fin s → ℝ) → ℝ} {ρ : (Fin d → ℝ) → (Fin s → ℝ) → ℝ}
    (hell : ∀ y, 0 < ell y) (hρ : ∀ x ∈ D, ∀ y, 0 < ρ x y)
    (hZ_eq :
      ∫ y, (∫ x in D, (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal))
        ∂QMC.gaussianProposalPi α = tol ^ (-(dReal / p)) * ZIS ^ ((p + dReal) / p))
    {h : (Fin d → ℝ) → (Fin s → ℝ) → ℝ} (hh_pos : ∀ x ∈ D, ∀ y, 0 < h x y)
    (hint_h : Integrable (fun y ↦ ∫ x in D, (h x y) ^ (-dReal)) (QMC.gaussianProposalPi α))
    (hint_err : Integrable (fun y ↦ ∫ x in D, ρ x y * (h x y) ^ p * ell y)
      (QMC.gaussianProposalPi α))
    (hint_h_in : ∀ y, IntegrableOn (fun x ↦ (h x y) ^ (-dReal)) D volume)
    (hint_err_in : ∀ y, IntegrableOn (fun x ↦ ρ x y * (h x y) ^ p * ell y) D volume)
    (hint_hs_in : ∀ y, IntegrableOn
      (fun x ↦ (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal)) D volume)
    (h_feasible :
      ∫ y, (∫ x in D, ρ x y * (h x y) ^ p * ell y) ∂QMC.gaussianProposalPi α ≤ tol) :
    ∫ y, (∫ x in D, (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal))
        ∂QMC.gaussianProposalPi α ≤
      ∫ y, (∫ x in D, (h x y) ^ (-dReal)) ∂QMC.gaussianProposalPi α := by
  have hpd : 0 < p + dReal := add_pos hp hd
  have h_inner : ∀ y : Fin s → ℝ,
      (∫ x in D, (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal)) ≤
        (p / (p + dReal)) * (∫ x in D, (h x y) ^ (-dReal)) +
          (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) *
            (∫ x in D, ρ x y * (h x y) ^ p * ell y)) := fun y ↦ by
    have h_ae : ∀ᵐ x ∂(volume.restrict D),
        (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal) ≤
          (p / (p + dReal)) * (h x y) ^ (-dReal) +
            (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) *
              (ρ x y * (h x y) ^ p * ell y)) := by
      filter_upwards [ae_restrict_mem hD] with x hx
      exact isOptimalMeshFunction_rpow_neg_le_young htol hp hd hZ (hell y) (hρ x hx y)
        (hh_pos x hx y)
    calc (∫ x in D, (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal))
        ≤ ∫ x in D, ((p / (p + dReal)) * (h x y) ^ (-dReal) +
            (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) *
              (ρ x y * (h x y) ^ p * ell y))) :=
          integral_mono_ae (hint_hs_in y)
            (((hint_h_in y).const_mul _).add (((hint_err_in y).const_mul _).const_mul _)) h_ae
      _ = (p / (p + dReal)) * (∫ x in D, (h x y) ^ (-dReal)) +
            (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) *
              (∫ x in D, ρ x y * (h x y) ^ p * ell y)) := by
          rw [integral_add ((hint_h_in y).const_mul _)
            (((hint_err_in y).const_mul _).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have h_outer :
      tol ^ (-(dReal / p)) * ZIS ^ ((p + dReal) / p) ≤
        (p / (p + dReal)) *
            (∫ y, (∫ x in D, (h x y) ^ (-dReal)) ∂QMC.gaussianProposalPi α) +
          (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) * tol) := by
    rw [← hZ_eq]
    calc ∫ y, (∫ x in D, (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal))
            ∂QMC.gaussianProposalPi α
        ≤ ∫ y, ((p / (p + dReal)) * (∫ x in D, (h x y) ^ (-dReal)) +
            (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) *
              (∫ x in D, ρ x y * (h x y) ^ p * ell y))) ∂QMC.gaussianProposalPi α := by
          have hint_hs_out : Integrable
              (fun y ↦ ∫ x in D, (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal))
              (QMC.gaussianProposalPi α) := by
            by_contra hnot
            rw [integral_undef hnot] at hZ_eq
            have hpos : 0 < tol ^ (-(dReal / p)) * ZIS ^ ((p + dReal) / p) := by positivity
            linarith
          exact integral_mono hint_hs_out
            ((hint_h.const_mul _).add ((hint_err.const_mul _).const_mul _)) h_inner
      _ = (p / (p + dReal)) *
            (∫ y, (∫ x in D, (h x y) ^ (-dReal)) ∂QMC.gaussianProposalPi α) +
          (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) *
            (∫ y, (∫ x in D, ρ x y * (h x y) ^ p * ell y) ∂QMC.gaussianProposalPi α)) := by
          rw [integral_add (hint_h.const_mul _) ((hint_err.const_mul _).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ (p / (p + dReal)) *
            (∫ y, (∫ x in D, (h x y) ^ (-dReal)) ∂QMC.gaussianProposalPi α) +
          (dReal / (p + dReal)) * ((ZIS / tol) ^ ((p + dReal) / p) * tol) := by
          gcongr
  have hZ_alg : (ZIS / tol) ^ ((p + dReal) / p) * tol =
      tol ^ (-(dReal / p)) * ZIS ^ ((p + dReal) / p) := by
    rw [Real.div_rpow hZ.le htol.le, div_eq_mul_inv, ← Real.rpow_neg htol.le]
    have htol_pow : tol ^ (-((p + dReal) / p)) * tol = tol ^ (-(dReal / p)) := by
      conv_lhs =>
        arg 2
        rw [← Real.rpow_one tol]
      rw [← Real.rpow_add htol]
      congr 1; field_simp [hp.ne']; ring
    calc ZIS ^ ((p + dReal) / p) * tol ^ (-((p + dReal) / p)) * tol
        = (tol ^ (-((p + dReal) / p)) * tol) * ZIS ^ ((p + dReal) / p) := by ring
      _ = tol ^ (-(dReal / p)) * ZIS ^ ((p + dReal) / p) := by rw [htol_pow]
  rw [hZ_alg, ← hZ_eq] at h_outer
  have h_coeff : 1 - dReal / (p + dReal) = p / (p + dReal) := by
    field_simp [hpd.ne']; ring
  have h_diff_pos : 0 < p / (p + dReal) := div_pos hp hpd
  have h_step : (p / (p + dReal)) *
      (∫ y, (∫ x in D, (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal))
        ∂QMC.gaussianProposalPi α) ≤
      (p / (p + dReal)) *
        (∫ y, (∫ x in D, (h x y) ^ (-dReal)) ∂QMC.gaussianProposalPi α) := by
    have h1 : (1 - dReal / (p + dReal)) *
        (∫ y, (∫ x in D, (isOptimalMeshFunction tol p dReal ZIS ell ρ x y) ^ (-dReal))
          ∂QMC.gaussianProposalPi α) ≤
        (p / (p + dReal)) *
          (∫ y, (∫ x in D, (h x y) ^ (-dReal)) ∂QMC.gaussianProposalPi α) := by
      linarith
    rwa [h_coeff] at h1
  exact (mul_le_mul_iff_right₀ h_diff_pos).mp h_step

end ImportanceSamplingOptimalMesh

end Papers.arxiv_2508_02925
