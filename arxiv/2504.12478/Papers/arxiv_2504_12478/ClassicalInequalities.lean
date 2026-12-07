module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Diaconu, "Moment Inequalities for
   Suprema of Gaussian Random Processes", arXiv:2504.12478, https://arxiv.org/abs/2504.12478.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.SudakovMinoration
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2504_12478.GaussianInterpolation

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Classical Gaussian Comparison Inequalities (Gordon, Slepian, Sudakov–Fernique, Sudakov)

This module formalizes the classical Gaussian comparison inequalities of Section 1 of Simona
Diaconu, *Moment Inequalities for Suprema of Gaussian Random Processes* (`arXiv:2504.12478v2`), in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_12478.gordon_minimax_prob_le` and
  `Papers.arxiv_2504_12478.gordon_minimax_prob_lt`: Gordon's minimax tail comparison inequalities
  for centered Gaussian arrays `(X i j)` and `(Y i j)` indexed by `Fin k₁ × Fin k₂`.
* `Papers.arxiv_2504_12478.slepian_prob_forall_le`,
  `Papers.arxiv_2504_12478.slepian_prob_max_lt`, and
  `Papers.arxiv_2504_12478.slepian_prob_max_gt`: Slepian's tail comparison inequalities for
  centered Gaussian vectors `(X i)` and `(Y i)` indexed by `Fin k`.
* `Papers.arxiv_2504_12478.sudakov_fernique_expectation_max_le`: the Sudakov–Fernique expectation
  comparison `𝔼[max_i X_i] ≤ 𝔼[max_i Y_i]` under `𝔼[(X_i - X_j)^2] ≤ 𝔼[(Y_i - Y_j)^2]` without
  assuming equal variances.
* `Papers.arxiv_2504_12478.sudakov_minoration_inequality`: Sudakov's minoration lower bound
  `sudakovConst * a * √(log N) ≤ 𝔼[sup_{i ∈ S} X_i]` for pairwise `a`-separated centered Gaussian
  families.

## Source correspondence

* Section 1: `gordon_minimax_prob_le`, `gordon_minimax_prob_lt`.
* Section 1: `slepian_prob_forall_le`, `slepian_prob_max_lt`,
  `slepian_prob_max_gt`.
* Section 1: `sudakov_fernique_expectation_max_le`.
* Section 1 (Sudakov's minoration remark after `\label{sudakovferniq}`):
  `sudakov_minoration_inequality`.

## Formalization Notes

1. **Gordon's inequality (`\label{gordon}`, line 68)**: The compiled source prints the cross-row
   (`u ≠ v`) increment hypothesis with `≤` (`𝔼[(X_{ut} - X_{vs})^2] ≤ 𝔼[(Y_{ut} - Y_{vs})^2]`)
   instead of `≥`; the standard hypothesis formalized in `gordon_minimax_prob_le` and
   `gordon_minimax_prob_lt` is `𝔼[(X_{ut} - X_{vs})^2] ≥ 𝔼[(Y_{ut} - Y_{vs})^2]` for `u ≠ v`
   (alongside `𝔼[X_{ut}^2] = 𝔼[Y_{ut}^2]` and `𝔼[(X_{ut} - X_{us})^2] ≤ 𝔼[(Y_{ut} - Y_{us})^2]`).
   A 2×1 counterexample refuting the printed `≤` cross-row condition is formalized in
   `Papers.arxiv_2504_12478.Counterexamples`.
2. **Sudakov's minoration remark (line 74)**: The compiled display omits `\log` inside the square
   root (`c \epsilon \sqrt{\mathcal{N}(T,d,\epsilon)}` instead of
   `c \epsilon \sqrt{\log \mathcal{N}(T,d,\epsilon)}`); the sharp scaling
   `sudakovConst * a * √(log N)` is formalized in `sudakov_minoration_inequality`, and a
   counterexample to the unlogged bound is formalized in
   `Papers.arxiv_2504_12478.Counterexamples`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2504_12478

/-! ### 1. Centered Gaussian Law Extraction Helpers -/

private lemma hasGaussianLaw_toEuclidean_of_isGaussianProcess
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite ι]
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ X i ω)) P := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsub := hX.hasGaussianLaw (Finset.univ : Finset ι)
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  let L : (Finset.univ → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i : ι ↦ ContinuousLinearMap.proj (e.symm i)
  have hcomp : HasGaussianLaw (fun ω ↦ L (Finset.univ.restrict (X · ω))) P := hsub.map_fun L
  have hfn : (fun ω ↦ L (Finset.univ.restrict (X · ω))) = fun ω (i : ι) ↦ X i ω := by
    ext ω i
    simp [L, e]
  rw [hfn] at hcomp
  exact hcomp.map_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap

private lemma hasLaw_multivariateGaussian_zero_of_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : HasGaussianLaw Z P)
    (hmean : ∀ i : Fin d, ∫ ω, Z ω i ∂P = 0) :
    HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map Z))) P ∧
      (TauCeti.covMatrix (P.map Z)).PosSemidef := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have : IsGaussian (P.map Z) := hZ.isGaussian_map
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (P.map Z) :=
    IsGaussian.memLp_two_id
  have hpsd : (TauCeti.covMatrix (P.map Z)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map Z) hmem
  have hmean_map : (P.map Z)[id] = 0 := by
    have hint_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (P.map Z) := IsGaussian.integrable_id
    have hintZ : Integrable Z P :=
      (integrable_map_measure hint_id.aestronglyMeasurable hZ.aemeasurable).mp hint_id
    ext i
    have hprojZ := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hintZ
    have hmap_int : ∫ x : EuclideanSpace ℝ (Fin d), x ∂(P.map Z) = ∫ ω, Z ω ∂P :=
      integral_map hZ.aemeasurable aestronglyMeasurable_id
    change (∫ x : EuclideanSpace ℝ (Fin d), x ∂(P.map Z)) i = 0
    rw [hmap_int]
    simpa only [EuclideanSpace.coe_proj] using hprojZ.symm.trans (hmean i)
  have heq : P.map Z = multivariateGaussian 0 (TauCeti.covMatrix (P.map Z)) := by
    apply IsGaussian.ext
    · rw [hmean_map, integral_id_multivariateGaussian']
    · ext x y
      rw [TauCeti.covarianceBilin_eq_covMatrix (P.map Z) hmem x y,
        covarianceBilin_multivariateGaussian hpsd x y]
      change ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (P.map Z)) y⟫ = _
      exact Matrix.inner_toEuclideanCLM _ x y
  exact ⟨⟨hZ.aemeasurable, heq⟩, hpsd⟩

private lemma covMatrix_map_apply_eq_integral_mul_of_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : HasGaussianLaw Z P)
    (hmean : ∀ i : Fin d, ∫ ω, Z ω i ∂P = 0) (i j : Fin d) :
    TauCeti.covMatrix (P.map Z) i j = ∫ ω, Z ω i * Z ω j ∂P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have : IsGaussian (P.map Z) := hZ.isGaussian_map
  rw [TauCeti.covMatrix_apply]
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (P.map Z) :=
    IsGaussian.memLp_two_id
  have hi : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 (P.map Z) :=
    hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hj : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) 2 (P.map Z) :=
    hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  have hmi : ∫ x : EuclideanSpace ℝ (Fin d), x i ∂(P.map Z) = 0 := by
    have h := integral_map hZ.aemeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    simpa only [EuclideanSpace.coe_proj] using h.trans (hmean i)
  have hmj : ∫ x : EuclideanSpace ℝ (Fin d), x j ∂(P.map Z) = 0 := by
    have h := integral_map hZ.aemeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
    simpa only [EuclideanSpace.coe_proj] using h.trans (hmean j)
  rw [covariance_eq_sub hi hj, hmi, hmj, mul_zero, sub_zero]
  have hprod := integral_map hZ.aemeasurable
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable)
  exact hprod

private lemma integral_sub_sq_eq_of_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : HasGaussianLaw Z P)
    (hmean : ∀ i : Fin d, ∫ ω, Z ω i ∂P = 0) (i j : Fin d) :
    ∫ ω, (Z ω i - Z ω j) ^ 2 ∂P =
      TauCeti.covMatrix (P.map Z) i i + TauCeti.covMatrix (P.map Z) j j -
        2 * TauCeti.covMatrix (P.map Z) i j := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have : IsGaussian (P.map Z) := hZ.isGaussian_map
  have hmem_id : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (P.map Z) :=
    IsGaussian.memLp_two_id
  have hmemZ : MemLp Z 2 P :=
    (memLp_map_measure_iff hmem_id.aestronglyMeasurable hZ.aemeasurable).mp hmem_id
  have hi : MemLp (fun ω ↦ Z ω i) 2 P :=
    hmemZ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hj : MemLp (fun ω ↦ Z ω j) 2 P :=
    hmemZ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  have hii : Integrable (fun ω ↦ Z ω i * Z ω i) P := hi.integrable_mul hi
  have hjj : Integrable (fun ω ↦ Z ω j * Z ω j) P := hj.integrable_mul hj
  have hij : Integrable (fun ω ↦ Z ω i * Z ω j) P := hi.integrable_mul hj
  have h1 : ∫ ω, (Z ω i - Z ω j) ^ 2 ∂P =
      (∫ ω, Z ω i * Z ω i ∂P) + (∫ ω, Z ω j * Z ω j ∂P) - 2 * ∫ ω, Z ω i * Z ω j ∂P := by
    have hcongr : ∫ ω, (Z ω i - Z ω j) ^ 2 ∂P =
        ∫ ω, (Z ω i * Z ω i + Z ω j * Z ω j) - 2 * (Z ω i * Z ω j) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have hadd : Integrable (fun ω ↦ Z ω i * Z ω i + Z ω j * Z ω j) P := hii.add hjj
    rw [hcongr, integral_sub hadd (hij.const_mul 2), integral_add hii hjj, integral_const_mul]
  rw [h1, ← covMatrix_map_apply_eq_integral_mul_of_centered hZ hmean i i,
    ← covMatrix_map_apply_eq_integral_mul_of_centered hZ hmean j j,
    ← covMatrix_map_apply_eq_integral_mul_of_centered hZ hmean i j]

/-! ### 2. Gordon's Minimax Comparison Inequality -/

private lemma gordon_smooth_bump_step
    {k₁ k₂ : ℕ} {SX SY : Matrix (Fin (k₁ * k₂)) (Fin (k₁ * k₂)) ℝ}
    (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂))
    (hdiag : ∀ p : Fin k₁ × Fin k₂, SX (e p) (e p) = SY (e p) (e p))
    (hle : ∀ i : Fin k₁, ∀ j j' : Fin k₂,
      SY (e (i, j)) (e (i, j')) ≤ SX (e (i, j)) (e (i, j')))
    (hge : ∀ i i' : Fin k₁, i ≠ i' → ∀ j j' : Fin k₂,
      SX (e (i, j)) (e (i', j')) ≤ SY (e (i, j)) (e (i', j')))
    (u : Fin k₁ → Fin k₂ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let μX := multivariateGaussian 0 SX
    let μY := multivariateGaussian 0 SY
    μX.real {x | ∀ i : Fin k₁, ∃ j : Fin k₂, x (e (i, j)) ≤ u i j} ≤
      μY.real {y | ∀ i : Fin k₁, ∃ j : Fin k₂, y (e (i, j)) ≤ u i j + ε} := by
  intro μX μY
  let ψ : ℝ → ℝ := fun r ↦ Real.smoothTransition ((ε - r) / ε)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const ε)
  have hψ_nonneg (r : ℝ) : 0 ≤ ψ r := Real.smoothTransition.nonneg _
  have hψ_le_one (r : ℝ) : ψ r ≤ 1 := Real.smoothTransition.le_one _
  have hψ_one {r : ℝ} (hr : r ≤ 0) : ψ r = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by linarith))
  have hψ_zero {r : ℝ} (hr : ε ≤ r) : ψ r = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hψ_anti : Antitone ψ := fun r₁ r₂ hr ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)
  let g : Fin k₁ → Fin k₂ → ℝ → ℝ := fun i j t ↦ 1 - ψ (t - u i j)
  have hg_nonneg (i : Fin k₁) (j : Fin k₂) (t : ℝ) : 0 ≤ g i j t := sub_nonneg.mpr (hψ_le_one _)
  have hg_le_one (i : Fin k₁) (j : Fin k₂) (t : ℝ) : g i j t ≤ 1 := sub_le_self 1 (hψ_nonneg _)
  have hg_mono (i : Fin k₁) (j : Fin k₂) : Monotone (g i j) := fun t₁ t₂ ht ↦
    sub_le_sub_left (hψ_anti (sub_le_sub_right ht _)) 1
  have hderiv_g_nonneg (i : Fin k₁) (j : Fin k₂) (t : ℝ) : 0 ≤ deriv (g i j) t :=
    (hg_mono i j).deriv_nonneg
  let rowFactor : Fin k₁ → EuclideanSpace ℝ (Fin (k₁ * k₂)) → ℝ :=
    fun i x ↦ 1 - ∏ j : Fin k₂, g i j (x (e (i, j)))
  have hrow_nonneg (i : Fin k₁) (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) : 0 ≤ rowFactor i x :=
    sub_nonneg.mpr (Finset.prod_le_one₀ (fun j _ ↦ hg_nonneg i j _) (fun j _ ↦ hg_le_one i j _))
  have hrow_le_one (i : Fin k₁) (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) : rowFactor i x ≤ 1 :=
    sub_le_self 1 (Finset.prod_nonneg fun j _ ↦ hg_nonneg i j _)
  let F : EuclideanSpace ℝ (Fin (k₁ * k₂)) → ℝ := fun x ↦ ∏ i : Fin k₁, rowFactor i x
  have hg_smooth (i : Fin k₁) (j : Fin k₂) : ContDiff ℝ 2 (g i j) :=
    contDiff_const.sub ((hψ_smooth.of_le (by simp)).comp (contDiff_id.sub contDiff_const))
  have hrow_smooth (i : Fin k₁) : ContDiff ℝ 2 (rowFactor i) :=
    contDiff_const.sub (contDiff_prod fun j _ ↦
      (hg_smooth i j).comp (EuclideanSpace.proj (𝕜 := ℝ) (e (i, j))).contDiff)
  have hF_smooth : ContDiff ℝ 2 F := contDiff_prod fun i _ ↦ hrow_smooth i
  have hg_deriv_bdd (i : Fin k₁) (j : Fin k₂) :
      ∃ M ≥ 0, ∀ t, |deriv (g i j) t| ≤ M ∧ |deriv (deriv (g i j)) t| ≤ M := by
    let K : Set ℝ := Set.Icc (u i j - 1) (u i j + ε + 1)
    have hK_cpt : IsCompact K := isCompact_Icc
    have hd1_cont : Continuous (deriv (g i j)) :=
      (hg_smooth i j).continuous_deriv (by norm_num)
    have hd2_cont : Continuous (deriv (deriv (g i j))) := by
      have hc1 : ContDiff ℝ 1 (deriv (g i j)) := by
        have h2 := hg_smooth i j
        rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at h2
        exact (contDiff_succ_iff_deriv.mp h2).2.2
      exact hc1.continuous_deriv le_rfl
    obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn hd1_cont.continuousOn
    obtain ⟨M₂, hM₂⟩ := hK_cpt.exists_bound_of_continuousOn hd2_cont.continuousOn
    refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun t ↦ ?_⟩
    by_cases htK : t ∈ K
    · exact ⟨(Real.norm_eq_abs _ ▸ hM₁ t htK).trans ((le_max_left M₁ M₂).trans (le_max_right _ _)),
        (Real.norm_eq_abs _ ▸ hM₂ t htK).trans ((le_max_right M₁ M₂).trans (le_max_right _ _))⟩
    · simp only [K, Set.mem_Icc, not_and_or, not_le] at htK
      rcases htK with hlt | hgt
      · have hev : g i j =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (by linarith : t < u i j)] with s hs
          have hs' : s < u i j := hs
          change 1 - ψ (s - u i j) = 0
          rw [hψ_one (by linarith), sub_self]
        have hd1_ev : deriv (g i j) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by simpa using hev.deriv
        have hd2 : deriv (deriv (g i j)) t = 0 := by simpa using hd1_ev.deriv_eq
        have hd1 : deriv (g i j) t = 0 := by simpa using hev.deriv_eq
        simp [hd1, hd2]
      · have hev : g i j =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (by linarith : u i j + ε < t)] with s hs
          have hs' : u i j + ε < s := hs
          change 1 - ψ (s - u i j) = 1
          rw [hψ_zero (by linarith), sub_zero]
        have hd1_ev : deriv (g i j) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by simpa using hev.deriv
        have hd2 : deriv (deriv (g i j)) t = 0 := by simpa using hd1_ev.deriv_eq
        have hd1 : deriv (g i j) t = 0 := by simpa using hev.deriv_eq
        simp [hd1, hd2]
  have hasDerivAt_shift_zero {h : ℝ → ℝ} {c : ℝ} (hh : DifferentiableAt ℝ h c) :
      HasDerivAt (fun s : ℝ ↦ h (c + s)) (deriv h c) 0 := by
    have h0 : DifferentiableAt ℝ h (c + (0 : ℝ)) := by simpa only [add_zero] using hh
    have hc := HasDerivAt.comp (0 : ℝ) h0.hasDerivAt ((hasDerivAt_id (0 : ℝ)).const_add c)
    change HasDerivAt (fun s : ℝ ↦ h (c + s)) (deriv h (c + 0) * 1) 0 at hc
    simpa only [add_zero, mul_one] using hc
  have hp1_formula (i : Fin k₁) (j : Fin k₂) (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) :
      partialDeriv1 F (e (i, j)) x =
        -(∏ i' ∈ Finset.univ.erase i, rowFactor i' x) *
          (∏ j' ∈ Finset.univ.erase j, g i j' (x (e (i, j')))) *
          deriv (g i j) (x (e (i, j))) := by
    let c_row : ℝ := ∏ i' ∈ Finset.univ.erase i, rowFactor i' x
    let c_col : ℝ := ∏ j' ∈ Finset.univ.erase j, g i j' (x (e (i, j')))
    have hline_eq (s : ℝ) : F (x + s • EuclideanSpace.single (e (i, j)) 1) =
        c_row * (1 - c_col * g i j (x (e (i, j)) + s)) := by
      dsimp only [F]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i' hi' ↦ ?_
        have hne_i : i' ≠ i := Finset.ne_of_mem_erase hi'
        dsimp only [rowFactor]; congr 1
        refine Finset.prod_congr rfl fun j' _ ↦ ?_
        have hne_e : e (i', j') ≠ e (i, j) := fun h ↦ hne_i (Prod.ext_iff.mp (e.injective h)).1
        simp [hne_e]
      · dsimp only [rowFactor]; congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun j' hj' ↦ ?_
          have hne_j : j' ≠ j := Finset.ne_of_mem_erase hj'
          have hne_e : e (i, j') ≠ e (i, j) := fun h ↦ hne_j (Prod.ext_iff.mp (e.injective h)).2
          simp [hne_e]
        · simp
    have h1 : HasDerivAt (fun s : ℝ ↦ g i j (x (e (i, j)) + s))
        (deriv (g i j) (x (e (i, j)))) 0 :=
      hasDerivAt_shift_zero ((hg_smooth i j).differentiable (by norm_num) _)
    have h2 : HasDerivAt (fun s : ℝ ↦ c_row * (1 - c_col * g i j (x (e (i, j)) + s)))
        (-c_row * c_col * deriv (g i j) (x (e (i, j)))) 0 :=
      (((h1.const_mul c_col).const_sub 1).const_mul c_row).congr_deriv (by ring)
    simp_rw [← hline_eq] at h2
    have hcoord := hasDerivAt_coord_line (hF_smooth.differentiable (by norm_num)) x (e (i, j)) 0
    have hpt : x + (0 : ℝ) • EuclideanSpace.single (e (i, j)) (1 : ℝ) = x := by simp
    rw [hpt] at hcoord
    exact hcoord.unique h2
  have hp2_same (i : Fin k₁) (j : Fin k₂) (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) :
      partialDeriv2 F (e (i, j)) (e (i, j)) x =
        -(∏ i' ∈ Finset.univ.erase i, rowFactor i' x) *
          (∏ j' ∈ Finset.univ.erase j, g i j' (x (e (i, j')))) *
          deriv (deriv (g i j)) (x (e (i, j))) := by
    let c_row : ℝ := ∏ i' ∈ Finset.univ.erase i, rowFactor i' x
    let c_col : ℝ := ∏ j' ∈ Finset.univ.erase j, g i j' (x (e (i, j')))
    have hline_eq (s : ℝ) :
        partialDeriv1 F (e (i, j)) (x + s • EuclideanSpace.single (e (i, j)) 1) =
          -c_row * c_col * deriv (g i j) (x (e (i, j)) + s) := by
      rw [hp1_formula]
      have hcr : (∏ i' ∈ Finset.univ.erase i,
          rowFactor i' (x + s • EuclideanSpace.single (e (i, j)) 1)) = c_row := by
        refine Finset.prod_congr rfl fun i' hi' ↦ ?_
        have hne_i : i' ≠ i := Finset.ne_of_mem_erase hi'
        dsimp only [rowFactor]; congr 1
        refine Finset.prod_congr rfl fun j' _ ↦ ?_
        have hne_e : e (i', j') ≠ e (i, j) := fun h ↦ hne_i (Prod.ext_iff.mp (e.injective h)).1
        simp [hne_e]
      have hcc : (∏ j' ∈ Finset.univ.erase j,
          g i j' (((x + s • EuclideanSpace.single (e (i, j)) (1 : ℝ)) :
            EuclideanSpace ℝ (Fin (k₁ * k₂))) (e (i, j')))) = c_col := by
        refine Finset.prod_congr rfl fun j' hj' ↦ ?_
        have hne_j : j' ≠ j := Finset.ne_of_mem_erase hj'
        have hne_e : e (i, j') ≠ e (i, j) := fun h ↦ hne_j (Prod.ext_iff.mp (e.injective h)).2
        simp [hne_e]
      rw [hcr, hcc]; simp
    have hd1_diff : DifferentiableAt ℝ (deriv (g i j)) (x (e (i, j))) := by
      have hc1 : ContDiff ℝ 1 (deriv (g i j)) := by
        have h2 := hg_smooth i j
        rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at h2
        exact (contDiff_succ_iff_deriv.mp h2).2.2
      exact hc1.differentiable one_ne_zero _
    have h1 : HasDerivAt (fun s : ℝ ↦ -c_row * c_col * deriv (g i j) (x (e (i, j)) + s))
        (-c_row * c_col * deriv (deriv (g i j)) (x (e (i, j)))) 0 :=
      ((hasDerivAt_shift_zero hd1_diff).const_mul (-c_row * c_col)).congr_deriv (by ring)
    simp_rw [← hline_eq] at h1
    have hcoord := hasDerivAt_partialDeriv1_coord_line hF_smooth x (e (i, j)) (e (i, j)) 0
    have hpt : x + (0 : ℝ) • EuclideanSpace.single (e (i, j)) (1 : ℝ) = x := by simp
    rw [hpt] at hcoord
    exact hcoord.unique h1
  have hp2_same_row (i : Fin k₁) {j j' : Fin k₂} (hjj' : j ≠ j')
      (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) :
      partialDeriv2 F (e (i, j')) (e (i, j)) x =
        -(∏ i'' ∈ Finset.univ.erase i, rowFactor i'' x) *
          (∏ j'' ∈ (Finset.univ.erase j).erase j', g i j'' (x (e (i, j'')))) *
          deriv (g i j') (x (e (i, j'))) * deriv (g i j) (x (e (i, j))) := by
    let c_row : ℝ := ∏ i'' ∈ Finset.univ.erase i, rowFactor i'' x
    let c_col2 : ℝ := ∏ j'' ∈ (Finset.univ.erase j).erase j', g i j'' (x (e (i, j'')))
    have hj'_mem : j' ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjj'.symm, Finset.mem_univ _⟩
    have hline_eq (s : ℝ) :
        partialDeriv1 F (e (i, j)) (x + s • EuclideanSpace.single (e (i, j')) 1) =
          (-c_row * c_col2 * deriv (g i j) (x (e (i, j)))) * g i j' (x (e (i, j')) + s) := by
      rw [hp1_formula]
      have hcr : (∏ i'' ∈ Finset.univ.erase i,
          rowFactor i'' (x + s • EuclideanSpace.single (e (i, j')) 1)) = c_row := by
        refine Finset.prod_congr rfl fun i'' hi'' ↦ ?_
        have hne_i : i'' ≠ i := Finset.ne_of_mem_erase hi''
        dsimp only [rowFactor]; congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hne_e : e (i'', k) ≠ e (i, j') := fun h ↦ hne_i (Prod.ext_iff.mp (e.injective h)).1
        simp [hne_e]
      have hcc : (∏ k ∈ Finset.univ.erase j,
          g i k (((x + s • EuclideanSpace.single (e (i, j')) (1 : ℝ)) :
            EuclideanSpace ℝ (Fin (k₁ * k₂))) (e (i, k)))) =
            g i j' (x (e (i, j')) + s) * c_col2 := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hj'_mem]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hne_j' : k ≠ j' := (Finset.mem_erase.mp hk).1
          have hne_e : e (i, k) ≠ e (i, j') := fun h ↦ hne_j' (Prod.ext_iff.mp (e.injective h)).2
          simp [hne_e]
      have hne_jj' : e (i, j) ≠ e (i, j') := fun h ↦ hjj' (Prod.ext_iff.mp (e.injective h)).2
      rw [hcr, hcc]; simp [hne_jj']; ring
    have h1 : HasDerivAt (fun s : ℝ ↦
        (-c_row * c_col2 * deriv (g i j) (x (e (i, j)))) * g i j' (x (e (i, j')) + s))
        (-c_row * c_col2 * deriv (g i j') (x (e (i, j'))) * deriv (g i j) (x (e (i, j)))) 0 :=
      ((hasDerivAt_shift_zero ((hg_smooth i j').differentiable (by norm_num) _)).const_mul
        (-c_row * c_col2 * deriv (g i j) (x (e (i, j))))).congr_deriv (by ring)
    simp_rw [← hline_eq] at h1
    have hcoord := hasDerivAt_partialDeriv1_coord_line hF_smooth x (e (i, j')) (e (i, j)) 0
    have hpt : x + (0 : ℝ) • EuclideanSpace.single (e (i, j')) (1 : ℝ) = x := by simp
    rw [hpt] at hcoord
    exact hcoord.unique h1
  have hp2_diff_row {i i' : Fin k₁} (hii' : i ≠ i') (j j' : Fin k₂)
      (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) :
      partialDeriv2 F (e (i', j')) (e (i, j)) x =
        (∏ i'' ∈ (Finset.univ.erase i).erase i', rowFactor i'' x) *
          (∏ k ∈ Finset.univ.erase j', g i' k (x (e (i', k)))) *
          (∏ k ∈ Finset.univ.erase j, g i k (x (e (i, k)))) *
          deriv (g i' j') (x (e (i', j'))) * deriv (g i j) (x (e (i, j))) := by
    let c_row2 : ℝ := ∏ i'' ∈ (Finset.univ.erase i).erase i', rowFactor i'' x
    let c_col_i : ℝ := ∏ k ∈ Finset.univ.erase j, g i k (x (e (i, k)))
    let c_col_i' : ℝ := ∏ k ∈ Finset.univ.erase j', g i' k (x (e (i', k)))
    have hi'_mem : i' ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hii'.symm, Finset.mem_univ _⟩
    have hline_eq (s : ℝ) :
        partialDeriv1 F (e (i, j)) (x + s • EuclideanSpace.single (e (i', j')) 1) =
          (-c_row2 * c_col_i * deriv (g i j) (x (e (i, j)))) *
            (1 - c_col_i' * g i' j' (x (e (i', j')) + s)) := by
      rw [hp1_formula]
      have hcr : (∏ i'' ∈ Finset.univ.erase i,
          rowFactor i'' (x + s • EuclideanSpace.single (e (i', j')) 1)) =
            (1 - c_col_i' * g i' j' (x (e (i', j')) + s)) * c_row2 := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hi'_mem]
        congr 1
        · dsimp only [rowFactor]; congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j'), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hne_k : k ≠ j' := Finset.ne_of_mem_erase hk
            have hne_e : e (i', k) ≠ e (i', j') := fun h ↦ hne_k (Prod.ext_iff.mp (e.injective h)).2
            simp [hne_e]
          · simp
        · refine Finset.prod_congr rfl fun i'' hi'' ↦ ?_
          have hne_i' : i'' ≠ i' := (Finset.mem_erase.mp hi'').1
          dsimp only [rowFactor]; congr 1
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          have hne_e : e (i'', k) ≠ e (i', j') := fun h ↦ hne_i' (Prod.ext_iff.mp (e.injective h)).1
          simp [hne_e]
      have hcc : (∏ k ∈ Finset.univ.erase j,
          g i k (((x + s • EuclideanSpace.single (e (i', j')) (1 : ℝ)) :
            EuclideanSpace ℝ (Fin (k₁ * k₂))) (e (i, k)))) = c_col_i := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hne_e : e (i, k) ≠ e (i', j') := fun h ↦ hii' (Prod.ext_iff.mp (e.injective h)).1
        simp [hne_e]
      have hne_ij : e (i, j) ≠ e (i', j') := fun h ↦ hii' (Prod.ext_iff.mp (e.injective h)).1
      rw [hcr, hcc]; simp [hne_ij]; ring
    have h1 : HasDerivAt (fun s : ℝ ↦
        (-c_row2 * c_col_i * deriv (g i j) (x (e (i, j)))) *
          (1 - c_col_i' * g i' j' (x (e (i', j')) + s)))
        (c_row2 * c_col_i' * c_col_i *
          deriv (g i' j') (x (e (i', j'))) * deriv (g i j) (x (e (i, j)))) 0 :=
      ((((hasDerivAt_shift_zero ((hg_smooth i' j').differentiable (by norm_num) _)).const_mul
        c_col_i').const_sub 1).const_mul
        (-c_row2 * c_col_i * deriv (g i j) (x (e (i, j))))).congr_deriv (by ring)
    simp_rw [← hline_eq] at h1
    have hcoord := hasDerivAt_partialDeriv1_coord_line hF_smooth x (e (i', j')) (e (i, j)) 0
    have hpt : x + (0 : ℝ) • EuclideanSpace.single (e (i', j')) (1 : ℝ) = x := by simp
    rw [hpt] at hcoord
    exact hcoord.unique h1
  have hF_growth : ∃ C ≥ 0, ∃ q : ℕ, ∀ a b x, |partialDeriv2 F a b x| ≤ C * (1 + ‖x‖ ^ q) := by
    choose Mg hMg_nn hMg using fun p : Fin k₁ × Fin k₂ ↦ hg_deriv_bdd p.1 p.2
    let B : ℝ := ↑(Finset.univ.sup fun p : Fin k₁ × Fin k₂ ↦ (⟨Mg p, hMg_nn p⟩ : ℝ≥0))
    have hB_nn : 0 ≤ B := NNReal.coe_nonneg _
    have hMg_le (i : Fin k₁) (j : Fin k₂) : Mg (i, j) ≤ B := by
      exact_mod_cast Finset.le_sup (f := fun p : Fin k₁ × Fin k₂ ↦ (⟨Mg p, hMg_nn p⟩ : ℝ≥0))
        (Finset.mem_univ (i, j))
    refine ⟨max B (B * B), le_trans hB_nn (le_max_left _ _), 0, fun a b x ↦ ?_⟩
    obtain ⟨⟨i', j'⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective b
    rw [pow_zero]
    have h1_le : max B (B * B) ≤ max B (B * B) * (1 + 1) := by
      have : 0 ≤ max B (B * B) := le_trans hB_nn (le_max_left _ _)
      linarith
    refine le_trans ?_ h1_le
    by_cases hii' : i = i'
    · subst hii'
      by_cases hjj' : j = j'
      · subst hjj'
        rw [hp2_same]
        have hcr_abs : |∏ i'' ∈ Finset.univ.erase i, rowFactor i'' x| ≤ 1 := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hrow_nonneg _ _)]
          exact Finset.prod_le_one₀ (fun _ _ ↦ hrow_nonneg _ _) (fun _ _ ↦ hrow_le_one _ _)
        have hcc_abs : |∏ k ∈ Finset.univ.erase j, g i k (x (e (i, k)))| ≤ 1 := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _ _)]
          exact Finset.prod_le_one₀ (fun _ _ ↦ hg_nonneg _ _ _) (fun _ _ ↦ hg_le_one _ _ _)
        have hd2 : |deriv (deriv (g i j)) (x (e (i, j)))| ≤ B :=
          ((hMg (i, j) _).2).trans (hMg_le i j)
        calc
          |-(∏ i'' ∈ Finset.univ.erase i, rowFactor i'' x) *
              (∏ k ∈ Finset.univ.erase j, g i k (x (e (i, k)))) *
              deriv (deriv (g i j)) (x (e (i, j)))|
              = |∏ i'' ∈ Finset.univ.erase i, rowFactor i'' x| *
                  |∏ k ∈ Finset.univ.erase j, g i k (x (e (i, k)))| *
                  |deriv (deriv (g i j)) (x (e (i, j)))| := by
                rw [abs_mul, abs_mul, abs_neg]
          _ ≤ 1 * 1 * B := mul_le_mul (mul_le_mul hcr_abs hcc_abs (abs_nonneg _) zero_le_one)
                hd2 (abs_nonneg _) (by norm_num)
          _ = B := by ring
          _ ≤ max B (B * B) := le_max_left _ _
      · rw [hp2_same_row i hjj']
        have hcr_abs : |∏ i'' ∈ Finset.univ.erase i, rowFactor i'' x| ≤ 1 := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hrow_nonneg _ _)]
          exact Finset.prod_le_one₀ (fun _ _ ↦ hrow_nonneg _ _) (fun _ _ ↦ hrow_le_one _ _)
        have hcc_abs : |∏ k ∈ (Finset.univ.erase j).erase j', g i k (x (e (i, k)))| ≤ 1 := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _ _)]
          exact Finset.prod_le_one₀ (fun _ _ ↦ hg_nonneg _ _ _) (fun _ _ ↦ hg_le_one _ _ _)
        have hd1' : |deriv (g i j') (x (e (i, j')))| ≤ B :=
          ((hMg (i, j') _).1).trans (hMg_le i j')
        have hd1 : |deriv (g i j) (x (e (i, j)))| ≤ B :=
          ((hMg (i, j) _).1).trans (hMg_le i j)
        calc
          |-(∏ i'' ∈ Finset.univ.erase i, rowFactor i'' x) *
              (∏ k ∈ (Finset.univ.erase j).erase j', g i k (x (e (i, k)))) *
              deriv (g i j') (x (e (i, j'))) * deriv (g i j) (x (e (i, j)))|
              = (|∏ i'' ∈ Finset.univ.erase i, rowFactor i'' x| *
                  |∏ k ∈ (Finset.univ.erase j).erase j', g i k (x (e (i, k)))|) *
                  (|deriv (g i j') (x (e (i, j')))| * |deriv (g i j) (x (e (i, j)))|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_neg]; ring
          _ ≤ (1 * 1) * (B * B) := mul_le_mul
                (mul_le_mul hcr_abs hcc_abs (abs_nonneg _) zero_le_one)
                (mul_le_mul hd1' hd1 (abs_nonneg _) hB_nn) (by positivity) (by norm_num)
          _ = B * B := by ring
          _ ≤ max B (B * B) := le_max_right _ _
    · rw [hp2_diff_row hii']
      have hcr_abs : |∏ i'' ∈ (Finset.univ.erase i).erase i', rowFactor i'' x| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hrow_nonneg _ _)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ hrow_nonneg _ _) (fun _ _ ↦ hrow_le_one _ _)
      have hcc1 : |∏ k ∈ Finset.univ.erase j', g i' k (x (e (i', k)))| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _ _)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ hg_nonneg _ _ _) (fun _ _ ↦ hg_le_one _ _ _)
      have hcc2 : |∏ k ∈ Finset.univ.erase j, g i k (x (e (i, k)))| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _ _)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ hg_nonneg _ _ _) (fun _ _ ↦ hg_le_one _ _ _)
      have hd1' : |deriv (g i' j') (x (e (i', j')))| ≤ B :=
        ((hMg (i', j') _).1).trans (hMg_le i' j')
      have hd1 : |deriv (g i j) (x (e (i, j)))| ≤ B :=
        ((hMg (i, j) _).1).trans (hMg_le i j)
      calc
        |(∏ i'' ∈ (Finset.univ.erase i).erase i', rowFactor i'' x) *
            (∏ k ∈ Finset.univ.erase j', g i' k (x (e (i', k)))) *
            (∏ k ∈ Finset.univ.erase j, g i k (x (e (i, k)))) *
            deriv (g i' j') (x (e (i', j'))) * deriv (g i j) (x (e (i, j)))|
            = (|∏ i'' ∈ (Finset.univ.erase i).erase i', rowFactor i'' x| *
                (|∏ k ∈ Finset.univ.erase j', g i' k (x (e (i', k)))| *
                 |∏ k ∈ Finset.univ.erase j, g i k (x (e (i, k)))|)) *
                (|deriv (g i' j') (x (e (i', j')))| * |deriv (g i j) (x (e (i, j)))|) := by
              repeat rw [abs_mul]
              ring
        _ ≤ (1 * (1 * 1)) * (B * B) := mul_le_mul
              (mul_le_mul hcr_abs (mul_le_mul hcc1 hcc2 (abs_nonneg _) zero_le_one)
                (by positivity) zero_le_one)
              (mul_le_mul hd1' hd1 (abs_nonneg _) hB_nn) (by positivity) (by positivity)
        _ = B * B := by ring
        _ ≤ max B (B * B) := le_max_right _ _
  have hterm_nonpos (a b : Fin (k₁ * k₂)) (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) :
      (SX a b - SY a b) * partialDeriv2 F a b x ≤ 0 := by
    obtain ⟨⟨i', j'⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective b
    by_cases hii' : i = i'
    · subst hii'
      by_cases hjj' : j = j'
      · subst hjj'
        rw [hdiag (i, j), sub_self, zero_mul]
      · have hcov_ge : 0 ≤ SX (e (i, j')) (e (i, j)) - SY (e (i, j')) (e (i, j)) :=
          sub_nonneg.mpr (hle i j' j)
        have hp2_le : partialDeriv2 F (e (i, j')) (e (i, j)) x ≤ 0 := by
          rw [hp2_same_row i hjj']
          have hnn : 0 ≤ (∏ i'' ∈ Finset.univ.erase i, rowFactor i'' x) *
              (∏ j'' ∈ (Finset.univ.erase j).erase j', g i j'' (x (e (i, j'')))) *
              deriv (g i j') (x (e (i, j'))) * deriv (g i j) (x (e (i, j))) :=
            mul_nonneg (mul_nonneg (mul_nonneg
              (Finset.prod_nonneg fun _ _ ↦ hrow_nonneg _ _)
              (Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _ _))
              (hderiv_g_nonneg i j' _)) (hderiv_g_nonneg i j _)
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hcov_ge hp2_le
    · have hcov_le : SX (e (i', j')) (e (i, j)) - SY (e (i', j')) (e (i, j)) ≤ 0 :=
        sub_nonpos.mpr (hge i' i (Ne.symm hii') j' j)
      have hp2_ge : 0 ≤ partialDeriv2 F (e (i', j')) (e (i, j)) x := by
        rw [hp2_diff_row hii']
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (Finset.prod_nonneg fun _ _ ↦ hrow_nonneg _ _)
          (Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _ _))
          (Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _ _))
          (hderiv_g_nonneg i' j' _)) (hderiv_g_nonneg i j _)
      exact mul_nonpos_of_nonpos_of_nonneg hcov_le hp2_ge
  let Ω' := EuclideanSpace ℝ (Fin (k₁ * k₂)) × EuclideanSpace ℝ (Fin (k₁ * k₂))
  let P' : Measure Ω' := μX.prod μY
  have hX' : HasLaw (Prod.fst : Ω' → EuclideanSpace ℝ (Fin (k₁ * k₂))) μX P' :=
    ⟨measurable_fst.aemeasurable, by simp [P']⟩
  have hY' : HasLaw (Prod.snd : Ω' → EuclideanSpace ℝ (Fin (k₁ * k₂))) μY P' :=
    ⟨measurable_snd.aemeasurable, by simp [P']⟩
  have hindep' : IndepFun (Prod.fst : Ω' → EuclideanSpace ℝ (Fin (k₁ * k₂))) Prod.snd P' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [P', Prod.mk.eta]
  obtain ⟨u₀, _, hmvt⟩ := exists_mem_Ioo_integral_sub_eq_gaussianInterp
    hSX hSY hX' hY' hindep' hF_smooth hF_growth
  have hint_le : ∫ ω, F ω.1 ∂P' ≤ ∫ ω, F ω.2 ∂P' := by
    have hrhs_le : (1 / 2) * ∑ a : Fin (k₁ * k₂), ∑ b : Fin (k₁ * k₂),
        (SX a b - SY a b) *
          ∫ ω, partialDeriv2 F a b (gaussianInterp u₀ Prod.fst Prod.snd ω) ∂P' ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun a _ ↦
        Finset.sum_nonpos fun b _ ↦ ?_)
      rw [← integral_const_mul]
      exact integral_nonpos fun ω ↦ hterm_nonpos a b _
    linarith
  have hFX_eq : ∫ ω, F ω.1 ∂P' = ∫ x, F x ∂μX := by
    conv_rhs => rw [← hX'.map_eq]
    rw [integral_map measurable_fst.aemeasurable
      (by rw [hX'.map_eq]; exact hF_smooth.continuous.aestronglyMeasurable)]
  have hFY_eq : ∫ ω, F ω.2 ∂P' = ∫ y, F y ∂μY := by
    conv_rhs => rw [← hY'.map_eq]
    rw [integral_map measurable_snd.aemeasurable
      (by rw [hY'.map_eq]; exact hF_smooth.continuous.aestronglyMeasurable)]
  rw [hFX_eq, hFY_eq] at hint_le
  set AX : Set (EuclideanSpace ℝ (Fin (k₁ * k₂))) :=
    {x | ∀ i : Fin k₁, ∃ j : Fin k₂, x (e (i, j)) ≤ u i j}
  set AY : Set (EuclideanSpace ℝ (Fin (k₁ * k₂))) :=
    {y | ∀ i : Fin k₁, ∃ j : Fin k₂, y (e (i, j)) ≤ u i j + ε}
  have hAX_eq : AX = ⋂ i : Fin k₁, ⋃ j : Fin k₂, {x | x (e (i, j)) ≤ u i j} := by
    ext x; simp [AX]
  have hAY_eq : AY = ⋂ i : Fin k₁, ⋃ j : Fin k₂, {y | y (e (i, j)) ≤ u i j + ε} := by
    ext y; simp [AY]
  have hAX_meas : MeasurableSet AX := by
    rw [hAX_eq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun j ↦
      measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) (e (i, j))).continuous.measurable
        measurable_const
  have hAY_meas : MeasurableSet AY := by
    rw [hAY_eq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun j ↦
      measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) (e (i, j))).continuous.measurable
        measurable_const
  have hF_nonneg (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) : 0 ≤ F x :=
    Finset.prod_nonneg fun i _ ↦ hrow_nonneg i x
  have hF_le_one (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) : F x ≤ 1 :=
    Finset.prod_le_one₀ (s := Finset.univ)
      (fun i _ ↦ hrow_nonneg i x) (fun i _ ↦ hrow_le_one i x)
  have h1_le_F (x : EuclideanSpace ℝ (Fin (k₁ * k₂))) :
      AX.indicator (fun _ ↦ (1 : ℝ)) x ≤ F x := by
    by_cases hx : x ∈ AX
    · rw [Set.indicator_of_mem hx]
      have h1 : F x = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        obtain ⟨j₀, hj₀⟩ := hx i
        have hg0 : g i j₀ (x (e (i, j₀))) = 0 := by
          change 1 - ψ (x (e (i, j₀)) - u i j₀) = 0
          rw [hψ_one (by linarith), sub_self]
        dsimp only [rowFactor]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hg0, sub_zero]
      linarith
    · rw [Set.indicator_of_notMem hx]
      exact hF_nonneg x
  have hF_le_1 (y : EuclideanSpace ℝ (Fin (k₁ * k₂))) :
      F y ≤ AY.indicator (fun _ ↦ (1 : ℝ)) y := by
    by_cases hy : y ∈ AY
    · rw [Set.indicator_of_mem hy]
      exact hF_le_one y
    · rw [Set.indicator_of_notMem hy]
      simp only [AY, Set.mem_ofPred_eq, not_forall, not_exists, not_le] at hy
      obtain ⟨i₀, hi₀⟩ := hy
      have hrow0 : rowFactor i₀ y = 0 := by
        dsimp only [rowFactor]
        have hprod1 : ∏ j : Fin k₂, g i₀ j (y (e (i₀, j))) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by
            change 1 - ψ (y (e (i₀, j)) - u i₀ j) = 1
            rw [hψ_zero (by linarith [hi₀ j]), sub_zero]
        rw [hprod1, sub_self]
      have hF0 : F y = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hrow0
      linarith
  have hF_int_X : Integrable F μX :=
    (integrable_const (1 : ℝ)).mono' hF_smooth.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hF_nonneg x)]; exact hF_le_one x)
  have hF_int_Y : Integrable F μY :=
    (integrable_const (1 : ℝ)).mono' hF_smooth.continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hF_nonneg y)]; exact hF_le_one y)
  have hμX_le : μX.real AX ≤ ∫ x, F x ∂μX := by
    have hi : ∫ x, AX.indicator (fun _ ↦ (1 : ℝ)) x ∂μX = μX.real AX := by
      rw [integral_indicator hAX_meas]; simp [measureReal_def]
    rw [← hi]
    exact integral_mono ((integrable_const 1).indicator hAX_meas) hF_int_X h1_le_F
  have hμY_ge : ∫ y, F y ∂μY ≤ μY.real AY := by
    have hi : ∫ y, AY.indicator (fun _ ↦ (1 : ℝ)) y ∂μY = μY.real AY := by
      rw [integral_indicator hAY_meas]; simp [measureReal_def]
    rw [← hi]
    exact integral_mono hF_int_Y ((integrable_const 1).indicator hAY_meas) hF_le_1
  linarith

/-- **Gordon's minimax comparison inequality (`≤` tail form).** Let `(X i j)` and `(Y i j)` be
centered Gaussian processes indexed by `Fin k₁ × Fin k₂` with equal variances
`𝔼[X_{ij}^2] = 𝔼[Y_{ij}^2]`, `𝔼[(X_{ij} - X_{ij'})^2] ≤ 𝔼[(Y_{ij} - Y_{ij'})^2]` within each row,
and `𝔼[(X_{ij} - X_{i'j'})^2] ≥ 𝔼[(Y_{ij} - Y_{i'j'})^2]` across distinct rows `i ≠ i'`. Then for
every threshold matrix `(u i j)`,
`ℙ(∀ i, ∃ j, X i j ≤ u i j) ≤ ℙ(∀ i, ∃ j, Y i j ≤ u i j)`. -/
theorem gordon_minimax_prob_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {k₁ k₂ : ℕ}
    {X : Fin k₁ × Fin k₂ → Ω → ℝ} {Y : Fin k₁ × Fin k₂ → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ p, ∫ ω, X p ω ∂P = 0) (hmeanY : ∀ p, ∫ ω', Y p ω' ∂P' = 0)
    (hvar : ∀ p, ∫ ω, (X p ω) ^ 2 ∂P = ∫ ω', (Y p ω') ^ 2 ∂P')
    (hrow : ∀ i : Fin k₁, ∀ j j' : Fin k₂,
      ∫ ω, (X (i, j) ω - X (i, j') ω) ^ 2 ∂P ≤ ∫ ω', (Y (i, j) ω' - Y (i, j') ω') ^ 2 ∂P')
    (hcross : ∀ i i' : Fin k₁, i ≠ i' → ∀ j j' : Fin k₂,
      ∫ ω', (Y (i, j) ω' - Y (i', j') ω') ^ 2 ∂P' ≤ ∫ ω, (X (i, j) ω - X (i', j') ω) ^ 2 ∂P)
    (u : Fin k₁ → Fin k₂ → ℝ) :
    P.real {ω | ∀ i : Fin k₁, ∃ j : Fin k₂, X (i, j) ω ≤ u i j} ≤
      P'.real {ω' | ∀ i : Fin k₁, ∃ j : Fin k₂, Y (i, j) ω' ≤ u i j} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hY.isProbabilityMeasure
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  let ZX : Ω → EuclideanSpace ℝ (Fin (k₁ * k₂)) :=
    fun ω ↦ WithLp.toLp 2 (fun m ↦ X (e.symm m) ω)
  let ZY : Ω' → EuclideanSpace ℝ (Fin (k₁ * k₂)) :=
    fun ω' ↦ WithLp.toLp 2 (fun m ↦ Y (e.symm m) ω')
  have hZX_gauss : HasGaussianLaw ZX P :=
    hasGaussianLaw_toEuclidean_of_isGaussianProcess (hX.comp_right e.symm)
  have hZY_gauss : HasGaussianLaw ZY P' :=
    hasGaussianLaw_toEuclidean_of_isGaussianProcess (hY.comp_right e.symm)
  have hZX_mean (m : Fin (k₁ * k₂)) : ∫ ω, ZX ω m ∂P = 0 := hmeanX (e.symm m)
  have hZY_mean (m : Fin (k₁ * k₂)) : ∫ ω', ZY ω' m ∂P' = 0 := hmeanY (e.symm m)
  obtain ⟨hZX_law, hSX_psd⟩ := hasLaw_multivariateGaussian_zero_of_centered hZX_gauss hZX_mean
  obtain ⟨hZY_law, hSY_psd⟩ := hasLaw_multivariateGaussian_zero_of_centered hZY_gauss hZY_mean
  set SX := TauCeti.covMatrix (P.map ZX)
  set SY := TauCeti.covMatrix (P'.map ZY)
  have hdiag (p : Fin k₁ × Fin k₂) : SX (e p) (e p) = SY (e p) (e p) := by
    dsimp only [SX, SY]
    rw [covMatrix_map_apply_eq_integral_mul_of_centered hZX_gauss hZX_mean,
      covMatrix_map_apply_eq_integral_mul_of_centered hZY_gauss hZY_mean]
    simpa [ZX, ZY, sq] using hvar p
  have hle_cov (i : Fin k₁) (j j' : Fin k₂) :
      SY (e (i, j)) (e (i, j')) ≤ SX (e (i, j)) (e (i, j')) := by
    have hx := integral_sub_sq_eq_of_centered hZX_gauss hZX_mean (e (i, j)) (e (i, j'))
    have hy := integral_sub_sq_eq_of_centered hZY_gauss hZY_mean (e (i, j)) (e (i, j'))
    have hr : ∫ ω, (ZX ω (e (i, j)) - ZX ω (e (i, j'))) ^ 2 ∂P ≤
        ∫ ω', (ZY ω' (e (i, j)) - ZY ω' (e (i, j'))) ^ 2 ∂P' := by
      simpa [ZX, ZY] using hrow i j j'
    linarith [hdiag (i, j), hdiag (i, j')]
  have hge_cov (i i' : Fin k₁) (hii' : i ≠ i') (j j' : Fin k₂) :
      SX (e (i, j)) (e (i', j')) ≤ SY (e (i, j)) (e (i', j')) := by
    have hx := integral_sub_sq_eq_of_centered hZX_gauss hZX_mean (e (i, j)) (e (i', j'))
    have hy := integral_sub_sq_eq_of_centered hZY_gauss hZY_mean (e (i, j)) (e (i', j'))
    have hc : ∫ ω', (ZY ω' (e (i, j)) - ZY ω' (e (i', j'))) ^ 2 ∂P' ≤
        ∫ ω, (ZX ω (e (i, j)) - ZX ω (e (i', j'))) ^ 2 ∂P := by
      simpa [ZX, ZY] using hcross i i' hii' j j'
    linarith [hdiag (i, j), hdiag (i', j')]
  let S_set (ε : ℝ) : Set (EuclideanSpace ℝ (Fin (k₁ * k₂))) :=
    {z | ∀ i : Fin k₁, ∃ j : Fin k₂, z (e (i, j)) ≤ u i j + ε}
  have hS_meas (ε : ℝ) : MeasurableSet (S_set ε) := by
    have heq : S_set ε = ⋂ i : Fin k₁, ⋃ j : Fin k₂, {z | z (e (i, j)) ≤ u i j + ε} := by
      ext z; simp [S_set]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun j ↦
      measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) (e (i, j))).continuous.measurable
        measurable_const
  have hPX_eq : P.real {ω | ∀ i : Fin k₁, ∃ j : Fin k₂, X (i, j) ω ≤ u i j} =
      (multivariateGaussian 0 SX).real (S_set 0) := by
    rw [← hZX_law.map_eq, map_measureReal_apply_of_aemeasurable hZX_gauss.aemeasurable (hS_meas 0)]
    congr 1; ext ω; simp [S_set, ZX]
  have hPY_eq : P'.real {ω' | ∀ i : Fin k₁, ∃ j : Fin k₂, Y (i, j) ω' ≤ u i j} =
      (multivariateGaussian 0 SY).real (S_set 0) := by
    rw [← hZY_law.map_eq, map_measureReal_apply_of_aemeasurable hZY_gauss.aemeasurable (hS_meas 0)]
    congr 1; ext ω'; simp [S_set, ZY]
  rw [hPX_eq, hPY_eq]
  let seq : ℕ → Set (EuclideanSpace ℝ (Fin (k₁ * k₂))) := fun n ↦ S_set (1 / ((n : ℝ) + 1))
  have hseq_anti : Antitone seq := fun m n hmn z hz i ↦ by
    obtain ⟨j, hj⟩ := hz i
    refine ⟨j, hj.trans (add_le_add_right ?_ _)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hseq_inter : (⋂ n : ℕ, seq n) = S_set 0 := by
    ext z
    simp only [Set.mem_iInter, seq, S_set, Set.mem_ofPred_eq, add_zero]
    refine ⟨fun h i ↦ ?_, fun h n i ↦ ?_⟩
    · by_contra! hgt
      rcases Nat.eq_zero_or_pos k₂ with hk₂0 | hk₂_pos
      · obtain ⟨j, -⟩ := h 0 i
        exact Fin.elim0 (hk₂0 ▸ j)
      · have : NeZero k₂ := ⟨hk₂_pos.ne'⟩
        let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin k₂ ↦ z (e (i, j)) - u i j)
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
          sub_pos.mpr (hgt j)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
        obtain ⟨j, hj⟩ := h n i
        have hle_δ : δ ≤ z (e (i, j)) - u i j := Finset.inf'_le _ (Finset.mem_univ j)
        linarith
    · obtain ⟨j, hj⟩ := h i
      exact ⟨j, hj.trans (le_add_of_nonneg_right (by positivity))⟩
  have htend : Tendsto (fun n : ℕ ↦ (multivariateGaussian 0 SY).real (seq n))
      atTop (𝓝 ((multivariateGaussian 0 SY).real (S_set 0))) := by
    rw [← hseq_inter]
    have hm := tendsto_measure_iInter_atTop (μ := multivariateGaussian 0 SY)
      (fun n ↦ (hS_meas _).nullMeasurableSet) hseq_anti ⟨0, measure_ne_top _ _⟩
    exact ((ENNReal.tendsto_toReal (measure_ne_top (multivariateGaussian 0 SY) _)).comp hm).congr
      fun n ↦ rfl
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
  have hstep := gordon_smooth_bump_step hSX_psd hSY_psd e hdiag hle_cov hge_cov u
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  simpa only [S_set, add_zero, seq] using hstep

/-- **Gordon's minimax comparison inequality (`<` tail form).** Under the hypotheses of Gordon's
inequality, for every threshold matrix `(u i j)`,
`ℙ(∀ i, ∃ j, X i j < u i j) ≤ ℙ(∀ i, ∃ j, Y i j < u i j)`. -/
theorem gordon_minimax_prob_lt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {k₁ k₂ : ℕ}
    {X : Fin k₁ × Fin k₂ → Ω → ℝ} {Y : Fin k₁ × Fin k₂ → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ p, ∫ ω, X p ω ∂P = 0) (hmeanY : ∀ p, ∫ ω', Y p ω' ∂P' = 0)
    (hvar : ∀ p, ∫ ω, (X p ω) ^ 2 ∂P = ∫ ω', (Y p ω') ^ 2 ∂P')
    (hrow : ∀ i : Fin k₁, ∀ j j' : Fin k₂,
      ∫ ω, (X (i, j) ω - X (i, j') ω) ^ 2 ∂P ≤ ∫ ω', (Y (i, j) ω' - Y (i, j') ω') ^ 2 ∂P')
    (hcross : ∀ i i' : Fin k₁, i ≠ i' → ∀ j j' : Fin k₂,
      ∫ ω', (Y (i, j) ω' - Y (i', j') ω') ^ 2 ∂P' ≤ ∫ ω, (X (i, j) ω - X (i', j') ω) ^ 2 ∂P)
    (u : Fin k₁ → Fin k₂ → ℝ) :
    P.real {ω | ∀ i : Fin k₁, ∃ j : Fin k₂, X (i, j) ω < u i j} ≤
      P'.real {ω' | ∀ i : Fin k₁, ∃ j : Fin k₂, Y (i, j) ω' < u i j} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hY.isProbabilityMeasure
  let AX (n : ℕ) : Set Ω :=
    {ω | ∀ i : Fin k₁, ∃ j : Fin k₂, X (i, j) ω ≤ u i j - 1 / ((n : ℝ) + 1)}
  have hAX_mono : Monotone AX := fun m n hmn ω hω i ↦ by
    obtain ⟨j, hj⟩ := hω i
    refine ⟨j, hj.trans (sub_le_sub_left ?_ _)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hAX_union : (⋃ n : ℕ, AX n) = {ω | ∀ i : Fin k₁, ∃ j : Fin k₂, X (i, j) ω < u i j} := by
    ext ω
    simp only [Set.mem_iUnion, AX, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ i ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hn i
      exact ⟨j, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    · rcases Nat.eq_zero_or_pos k₁ with hk₁0 | hk₁_pos
      · exact ⟨0, fun i ↦ Fin.elim0 (hk₁0 ▸ i)⟩
      · have : NeZero k₁ := ⟨hk₁_pos.ne'⟩
        choose j hj using h
        let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin k₁ ↦ u i (j i) - X (i, j i) ω)
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
          sub_pos.mpr (hj i)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
        refine ⟨n, fun i ↦ ⟨j i, ?_⟩⟩
        have hle_δ : δ ≤ u i (j i) - X (i, j i) ω := Finset.inf'_le _ (Finset.mem_univ i)
        linarith
  have htendX : Tendsto (fun n : ℕ ↦ P.real (AX n)) atTop
      (𝓝 (P.real {ω | ∀ i : Fin k₁, ∃ j : Fin k₂, X (i, j) ω < u i j})) := by
    rw [← hAX_union]
    have hm := tendsto_measure_iUnion_atTop (μ := P) hAX_mono
    exact ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp hm).congr fun n ↦ rfl
  refine le_of_tendsto htendX (Filter.Eventually.of_forall fun n ↦ ?_)
  have hstep := gordon_minimax_prob_le hX hY hmeanX hmeanY hvar hrow hcross
    (fun i j ↦ u i j - 1 / ((n : ℝ) + 1))
  refine hstep.trans (measureReal_mono fun ω' hω' i ↦ ?_)
  obtain ⟨j, hj⟩ := hω' i
  exact ⟨j, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩

/-! ### 3. Slepian's Inequality -/

/-- **Slepian's inequality (`≤` tail form).** Let `(X i)` and `(Y i)` be centered Gaussian vectors
indexed by `Fin k` with equal variances `𝔼[X_i^2] = 𝔼[Y_i^2]` and
`𝔼[(X_i - X_j)^2] ≤ 𝔼[(Y_i - Y_j)^2]` for all `i, j`. Then for every threshold vector
`u : Fin k → ℝ`, `ℙ(∀ i, Y_i ≤ u_i) ≤ ℙ(∀ i, X_i ≤ u_i)`. -/
theorem slepian_prob_forall_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {k : ℕ}
    {X : Fin k → Ω → ℝ} {Y : Fin k → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ i, ∫ ω, X i ω ∂P = 0) (hmeanY : ∀ i, ∫ ω', Y i ω' ∂P' = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = ∫ ω', (Y i ω') ^ 2 ∂P')
    (hinc : ∀ i j : Fin k, ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ ∫ ω', (Y i ω' - Y j ω') ^ 2 ∂P')
    (u : Fin k → ℝ) :
    P'.real {ω' | ∀ i : Fin k, Y i ω' ≤ u i} ≤ P.real {ω | ∀ i : Fin k, X i ω ≤ u i} := by
  let Y2 : Fin k × Fin 1 → Ω' → ℝ := fun p ω' ↦ Y p.1 ω'
  let X2 : Fin k × Fin 1 → Ω → ℝ := fun p ω ↦ X p.1 ω
  have hstep := gordon_minimax_prob_le (X := Y2) (Y := X2)
    (hY.comp_right Prod.fst) (hX.comp_right Prod.fst)
    (fun p ↦ hmeanY p.1) (fun p ↦ hmeanX p.1)
    (fun p ↦ (hvar p.1).symm)
    (fun i j j' ↦ by
      have hjj' : j = j' := Subsingleton.elim j j'
      subst hjj'; simp [Y2, X2])
    (fun i i' _ _ _ ↦ hinc i i')
    (fun i _ ↦ u i)
  simpa [Y2, X2, Fin.exists_fin_one] using hstep

/-- **Slepian's inequality (`<` tail form for the maximum).** Let `(X i)` and `(Y i)` be centered
Gaussian vectors indexed by `Fin k` (`k ≥ 1`) with equal variances `𝔼[X_i^2] = 𝔼[Y_i^2]` and
`𝔼[(X_i - X_j)^2] ≤ 𝔼[(Y_i - Y_j)^2]` for all `i, j`. Then for every `t : ℝ`,
`ℙ(max_i Y_i < t) ≤ ℙ(max_i X_i < t)`. -/
theorem slepian_prob_max_lt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {k : ℕ} [NeZero k]
    {X : Fin k → Ω → ℝ} {Y : Fin k → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ i, ∫ ω, X i ω ∂P = 0) (hmeanY : ∀ i, ∫ ω', Y i ω' ∂P' = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = ∫ ω', (Y i ω') ^ 2 ∂P')
    (hinc : ∀ i j : Fin k, ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ ∫ ω', (Y i ω' - Y j ω') ^ 2 ∂P')
    (t : ℝ) :
    P'.real {ω' | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Y i ω') < t} ≤
      P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) < t} := by
  let Y2 : Fin k × Fin 1 → Ω' → ℝ := fun p ω' ↦ Y p.1 ω'
  let X2 : Fin k × Fin 1 → Ω → ℝ := fun p ω ↦ X p.1 ω
  have hstep := gordon_minimax_prob_lt (X := Y2) (Y := X2)
    (hY.comp_right Prod.fst) (hX.comp_right Prod.fst)
    (fun p ↦ hmeanY p.1) (fun p ↦ hmeanX p.1)
    (fun p ↦ (hvar p.1).symm)
    (fun i j j' ↦ by
      have hjj' : j = j' := Subsingleton.elim j j'
      subst hjj'; simp [Y2, X2])
    (fun i i' _ _ _ ↦ hinc i i')
    (fun _ _ ↦ t)
  simpa [Y2, X2, Fin.exists_fin_one, Finset.sup'_lt_iff] using hstep

/-- **Slepian's upper tail inequality (`ℙ(max_i X_i > t) ≤ ℙ(max_i Y_i > t)`).** -/
theorem slepian_prob_max_gt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {k : ℕ} [NeZero k]
    {X : Fin k → Ω → ℝ} {Y : Fin k → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ i, ∫ ω, X i ω ∂P = 0) (hmeanY : ∀ i, ∫ ω', Y i ω' ∂P' = 0)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = ∫ ω', (Y i ω') ^ 2 ∂P')
    (hinc : ∀ i j : Fin k, ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ ∫ ω', (Y i ω' - Y j ω') ^ 2 ∂P')
    (t : ℝ) :
    P.real {ω | t < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)} ≤
      P'.real {ω' | t < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Y i ω')} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hY.isProbabilityMeasure
  have hle := slepian_prob_forall_le hX hY hmeanX hmeanY hvar hinc (fun _ ↦ t)
  have hZX_meas := (hasGaussianLaw_toEuclidean_of_isGaussianProcess hX).aemeasurable
  have hZY_meas := (hasGaussianLaw_toEuclidean_of_isGaussianProcess hY).aemeasurable
  have hX_meas (i : Fin k) : AEMeasurable (X i) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp_aemeasurable hZX_meas
  have hY_meas (i : Fin k) : AEMeasurable (Y i) P' :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp_aemeasurable hZY_meas
  set AX : Set Ω := {ω | ∀ i : Fin k, X i ω ≤ t}
  set AY : Set Ω' := {ω' | ∀ i : Fin k, Y i ω' ≤ t}
  have hAX_eq : AX = ⋂ i : Fin k, {ω | X i ω ≤ t} := by ext ω; simp [AX]
  have hAY_eq : AY = ⋂ i : Fin k, {ω' | Y i ω' ≤ t} := by ext ω'; simp [AY]
  have hAX_null : NullMeasurableSet AX P := by
    rw [hAX_eq]
    exact NullMeasurableSet.iInter fun i ↦ (hX_meas i).nullMeasurable measurableSet_Iic
  have hAY_null : NullMeasurableSet AY P' := by
    rw [hAY_eq]
    exact NullMeasurableSet.iInter fun i ↦ (hY_meas i).nullMeasurable measurableSet_Iic
  have hcomplX : {ω | t < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)} = AXᶜ := by
    ext ω; simp [AX, Finset.lt_sup'_iff]
  have hcomplY : {ω' | t < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Y i ω')} = AYᶜ := by
    ext ω'; simp [AY, Finset.lt_sup'_iff]
  rw [hcomplX, hcomplY, probReal_compl_eq_one_sub₀ hAX_null, probReal_compl_eq_one_sub₀ hAY_null]
  linarith

/-! ### 4. Sudakov–Fernique Expectation Inequality and Sudakov Minoration -/

private lemma sum_sub_sq_sqrt_eq {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    (i j : Fin k) :
    ∑ a : Fin k, (CFC.sqrt S i a - CFC.sqrt S j a) ^ 2 = S i i + S j j - 2 * S i j := by
  have hAAT : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := hS.sqrt_mul_transpose_sqrt
  have hentry (p q : Fin k) : ∑ a : Fin k, CFC.sqrt S p a * CFC.sqrt S q a = S p q := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hAAT p) q
  have hexp : ∑ a : Fin k, (CFC.sqrt S i a - CFC.sqrt S j a) ^ 2 =
      (∑ a : Fin k, CFC.sqrt S i a * CFC.sqrt S i a) +
        (∑ a : Fin k, CFC.sqrt S j a * CFC.sqrt S j a) -
        2 * ∑ a : Fin k, CFC.sqrt S i a * CFC.sqrt S j a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hexp, hentry i i, hentry j j, hentry i j]

private lemma integral_sup'_eq_pi_gaussianReal_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} [NeZero k] {Z : Ω → EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z ω i) ∂P =
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : Fin k, CFC.sqrt S i a * g a)
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
  set γ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.continuous.measurable
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let Φ : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) := fun g ↦ L (WithLp.toLp 2 g)
  have hΦ_meas : Measurable Φ := L.continuous.measurable.comp htoLp_meas
  have hmap : γ.map Φ = multivariateGaussian 0 S := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      ← map_pi_eq_stdGaussian]
    exact (Measure.map_map L.continuous.measurable htoLp_meas).symm
  let supFn : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
  have hsup_cont : Continuous supFn :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  calc
    ∫ ω, supFn (Z ω) ∂P = ∫ x, supFn x ∂(P.map Z) :=
      (integral_map hZ.aemeasurable
        (by rw [hZ.map_eq]; exact hsup_cont.aestronglyMeasurable)).symm
    _ = ∫ x, supFn x ∂(γ.map Φ) := by rw [hZ.map_eq, hmap]
    _ = ∫ g, supFn (Φ g) ∂γ := integral_map hΦ_meas.aemeasurable hsup_cont.aestronglyMeasurable
    _ = ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : Fin k, CFC.sqrt S i a * g a) ∂γ :=
      integral_congr_ae (ae_of_all _ fun g ↦ congrArg (Finset.univ.sup' Finset.univ_nonempty)
        (funext fun i ↦ by rw [Matrix.toEuclideanCLM_apply_apply]))

/-- **Sudakov–Fernique inequality.** Let `(X i)` and `(Y i)` be centered Gaussian vectors indexed
by `Fin k` (`k ≥ 1`) satisfying `𝔼[(X_i - X_j)^2] ≤ 𝔼[(Y_i - Y_j)^2]` for all `i, j` (without
requiring equal variances). Then `𝔼[max_i X_i] ≤ 𝔼[max_i Y_i]`. -/
theorem sudakov_fernique_expectation_max_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {k : ℕ} [NeZero k]
    {X : Fin k → Ω → ℝ} {Y : Fin k → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ i, ∫ ω, X i ω ∂P = 0) (hmeanY : ∀ i, ∫ ω', Y i ω' ∂P' = 0)
    (hinc : ∀ i j : Fin k, ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ ∫ ω', (Y i ω' - Y j ω') ^ 2 ∂P') :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P ≤
      ∫ ω', Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Y i ω') ∂P' := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hY.isProbabilityMeasure
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  let ZX : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)
  let ZY : Ω' → EuclideanSpace ℝ (Fin k) := fun ω' ↦ WithLp.toLp 2 (fun i ↦ Y i ω')
  have hZX_gauss : HasGaussianLaw ZX P := hasGaussianLaw_toEuclidean_of_isGaussianProcess hX
  have hZY_gauss : HasGaussianLaw ZY P' := hasGaussianLaw_toEuclidean_of_isGaussianProcess hY
  obtain ⟨hZX_law, hSX_psd⟩ := hasLaw_multivariateGaussian_zero_of_centered hZX_gauss hmeanX
  obtain ⟨hZY_law, hSY_psd⟩ := hasLaw_multivariateGaussian_zero_of_centered hZY_gauss hmeanY
  rw [show (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)) =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ZX ω i) from rfl,
    show (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Y i ω')) =
      fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ZY ω' i) from rfl,
    integral_sup'_eq_pi_gaussianReal_sqrt hZX_law,
    integral_sup'_eq_pi_gaussianReal_sqrt hZY_law]
  refine TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal
    (fun i a ↦ CFC.sqrt (TauCeti.covMatrix (P.map ZX)) i a)
    (fun i a ↦ CFC.sqrt (TauCeti.covMatrix (P'.map ZY)) i a) fun i j ↦ ?_
  rw [sum_sub_sq_sqrt_eq hSX_psd i j, sum_sub_sq_sqrt_eq hSY_psd i j,
    ← integral_sub_sq_eq_of_centered hZX_gauss hmeanX i j,
    ← integral_sub_sq_eq_of_centered hZY_gauss hmeanY i j]
  exact hinc i j

/-- **Sudakov's minoration inequality (repaired `√(log N)` scaling).** Let `(X t)` be a centered
Gaussian process indexed by `T`, and let `S : Finset T` be a nonempty finite subset such that
`√(𝔼[(X i - X j)^2]) ≥ a` for all distinct `i, j ∈ S` (with `a ≥ 0`). Then
`sudakovConst * a * √(log |S|) ≤ 𝔼[sup_{t ∈ S} X_t]`, where `sudakovConst > 1 / 21 > 0` is the
explicit universal positive constant `ProbabilityTheory.sudakovConst`. -/
theorem sudakov_minoration_inequality {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (S : Finset T) (hS : S.Nonempty)
    (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0) {a : ℝ} (ha : 0 ≤ a)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a ≤ √(∫ ω, (X i ω - X j ω) ^ 2 ∂P)) :
    sudakovConst * a * √(Real.log S.card) ≤
      ∫ ω, S.sup' hS (fun t ↦ X t ω) ∂P := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let k : ℕ := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hS
  have : NeZero k := ⟨hk_pos.ne'⟩
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let Y : Fin k → Ω → ℝ := fun i ω ↦ X (e i).1 ω
  have hY_proc : IsGaussianProcess Y P := hX.comp_right (fun i : Fin k ↦ (e i).1)
  have hY_mean (i : Fin k) : ∫ ω, Y i ω ∂P = 0 := hmean (e i).1 (e i).2
  let ZY : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ WithLp.toLp 2 (fun i ↦ Y i ω)
  have hZY_gauss : HasGaussianLaw ZY P := hasGaussianLaw_toEuclidean_of_isGaussianProcess hY_proc
  obtain ⟨hZY_law, hSY_psd⟩ := hasLaw_multivariateGaussian_zero_of_centered hZY_gauss hY_mean
  have hsup_eq (ω : Ω) : S.sup' hS (fun t ↦ X t ω) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ ZY ω i) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hS _ fun t ht ↦ ?_
      let i : Fin k := e.symm ⟨t, ht⟩
      have hi : (e i).1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
      exact hi ▸ Finset.le_sup' (fun j : Fin k ↦ ZY ω j) (Finset.mem_univ i)
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        Finset.le_sup' (fun t ↦ X t ω) (e i).2
  simp_rw [hsup_eq]
  rw [integral_sup'_eq_pi_gaussianReal_sqrt hZY_law]
  have hcard : (S.card : ℝ) = (Fintype.card (Fin k) : ℝ) := by simp [k]
  rw [hcard]
  refine sudakov_minoration_pi_gaussianReal
    (fun i b ↦ CFC.sqrt (TauCeti.covMatrix (P.map ZY)) i b) fun i j hij ↦ ?_
  rw [sum_sub_sq_sqrt_eq hSY_psd i j, ← integral_sub_sq_eq_of_centered hZY_gauss hY_mean i j]
  have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
  have h1 := hsep (e i).1 (e i).2 (e j).1 (e j).2 hne
  have hsq : a ^ 2 ≤ (√(∫ ω, (X (e i).1 ω - X (e j).1 ω) ^ 2 ∂P)) ^ 2 :=
    pow_le_pow_left₀ ha h1 2
  rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq

end Papers.arxiv_2504_12478
