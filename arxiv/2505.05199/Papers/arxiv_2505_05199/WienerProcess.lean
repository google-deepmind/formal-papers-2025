module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Papers.arxiv_2505_05199.KroneckerWeyl
public import Papers.arxiv_2505_05199.GaussianCLT
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.FunctionalLimit.BrokenLine

import PaperLib.Probability.FunctionalLimit.Modulus
import PaperLib.Probability.FunctionalLimit.MaximalInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Functional Convergence to the Planar Wiener Process (Theorem 3)

Formalizes the scaling-limit walk `W_s^N` (`eq:wiener_N`), torus realization `torusScaledWalk`,
broken-line path `torusBrokenWalk`, planar Gaussian/Wiener laws (`planarGaussian`,
`planarWienerMeasure`, `planarWienerFDD`), and Theorem 3 (`thm:Wiener`): independent increments,
Bessel characteristic function and Gaussian limit with polar CDF (`eq:conditionb`), FDD
convergence (`thm_wiener_fdd_scaledWalk`, `thm_wiener_fdd`), and functional weak convergence in
`ProbabilityMeasure C(unitInterval, ℂ)` (`thm_wiener_functional`, `thm_wiener_functional_standard`,
`thm_wiener_of_linearIndependent`).

## Source correspondence

- `SFF_v5.tex` §II (`eq:wiener_N`, `eq:conditionb`, `eq:Lyapunov_wiener`, `thm:Wiener`) and
  Appendix C (`eq:RN_hs`).

## Formalization Notes

- Appendix C (`SFF_v5.tex`) prints `exp(-r^4 / h)` in the unrescaled polar CDF display instead of
  `exp(-r^2 / h)`; the Gaussian density and `eq:conditionb` give the true quadratic exponent
  (witnessed by `counterexample_appendix_C_polar_integral`).
-/

@[expose] public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Topology WithLp

/-! ### Torus scaling-limit walk, broken-line path, and planar Wiener measure -/

/-- Torus representation of the scaling-limit walk `W_s^N` (`eq:wiener_N`). -/
noncomputable def torusScaledWalk {N : ℕ} (d : Fin N → ℝ) (s : ℝ)
    (θ : UnitAddTorus (Fin N)) : ℂ :=
  ((walkScale d)⁻¹ : ℂ) *
    ∑ j : Fin N, if (j : ℕ) < ⌊(N : ℝ) * s⌋₊ then (d j : ℂ) * fourier (-1 : ℤ) (θ j) else 0

lemma torusScaledWalk_def {N : ℕ} (d : Fin N → ℝ) (s : ℝ) (θ : UnitAddTorus (Fin N)) :
    torusScaledWalk d s θ = ((walkScale d)⁻¹ : ℂ) * ∑ j : Fin N,
      if (j : ℕ) < ⌊(N : ℝ) * s⌋₊ then (d j : ℂ) * fourier (-1 : ℤ) (θ j) else 0 := rfl

lemma continuous_torusScaledWalk {N : ℕ} (d : Fin N → ℝ) (s : ℝ) :
    Continuous (torusScaledWalk d s) :=
  continuous_const.mul <| continuous_finsetSum Finset.univ fun j _ ↦ by
    split_ifs <;> [exact continuous_const.mul ((fourier (-1 : ℤ)).continuous.comp
      (continuous_apply j)); exact continuous_const]

lemma torusScaledWalk_torusFlow {N : ℕ} (d E : Fin N → ℝ) (s t : ℝ) :
    torusScaledWalk d s (torusFlow E t) = scaledWalk d E s t := by
  rw [torusScaledWalk_def, scaledWalk_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : (j : ℕ) < ⌊(N : ℝ) * s⌋₊ <;> simp only [hj, ↓reduceIte, fourier_neg_one_torusFlow]

lemma torusScaledWalk_sub_eq {N : ℕ} (d : Fin N → ℝ) {s₁ s₂ : ℝ} (h₁₂ : s₁ ≤ s₂)
    (θ : UnitAddTorus (Fin N)) :
    torusScaledWalk d s₂ θ - torusScaledWalk d s₁ θ =
      ((walkScale d)⁻¹ : ℂ) * ∑ j : Fin N,
        if ⌊(N : ℝ) * s₁⌋₊ ≤ (j : ℕ) ∧ (j : ℕ) < ⌊(N : ℝ) * s₂⌋₊ then
          (d j : ℂ) * fourier (-1 : ℤ) (θ j) else 0 := by
  have hfl := Nat.floor_mono (mul_le_mul_of_nonneg_left h₁₂ (Nat.cast_nonneg N))
  rw [torusScaledWalk_def, torusScaledWalk_def, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : (j : ℕ) < ⌊(N : ℝ) * s₁⌋₊
  · simp [h1, h1.trans_le hfl, not_le.mpr h1]
  · by_cases h2 : (j : ℕ) < ⌊(N : ℝ) * s₂⌋₊ <;> simp [h1, h2, le_of_not_gt h1]

private noncomputable def torusStep {N : ℕ} (d : Fin N → ℝ) (θ : UnitAddTorus (Fin N))
    (j : ℕ) : ℂ :=
  if h : j < N then ((walkScale d)⁻¹ : ℂ) * (d ⟨j, h⟩ : ℂ) * fourier (-1 : ℤ) (θ ⟨j, h⟩) else 0

private lemma torusStep_lt {N : ℕ} (d : Fin N → ℝ) (θ : UnitAddTorus (Fin N)) {j : ℕ} (hj : j < N) :
    torusStep d θ j = ((walkScale d)⁻¹ : ℂ) * (d ⟨j, hj⟩ : ℂ) * fourier (-1 : ℤ) (θ ⟨j, hj⟩) := by
  simp [torusStep, hj]

/-- Continuous broken-line interpolation in `C(unitInterval, ℂ)` of the torus scaling-limit walk
`torusScaledWalk d`. -/
noncomputable def torusBrokenWalk {N : ℕ} (d : Fin N → ℝ)
    (θ : UnitAddTorus (Fin N)) : C(unitInterval, ℂ) :=
  ProbabilityTheory.brokenLine N (fun j ↦ if h : j < N then
    ((walkScale d)⁻¹ : ℂ) * (d ⟨j, h⟩ : ℂ) * fourier (-1 : ℤ) (θ ⟨j, h⟩) else 0)

lemma torusBrokenWalk_def {N : ℕ} (d : Fin N → ℝ) (θ : UnitAddTorus (Fin N)) :
    torusBrokenWalk d θ = ProbabilityTheory.brokenLine N (fun j ↦ if h : j < N then
      ((walkScale d)⁻¹ : ℂ) * (d ⟨j, h⟩ : ℂ) * fourier (-1 : ℤ) (θ ⟨j, h⟩) else 0) := rfl

private lemma torusBrokenWalk_eq_brokenLine {N : ℕ} (d : Fin N → ℝ) (θ : UnitAddTorus (Fin N)) :
    torusBrokenWalk d θ = ProbabilityTheory.brokenLine N (torusStep d θ) := rfl

@[simp]
lemma torusBrokenWalk_apply_zero {N : ℕ} (d : Fin N → ℝ) (θ : UnitAddTorus (Fin N)) :
    torusBrokenWalk d θ 0 = 0 := ProbabilityTheory.brokenLine_apply_zero N (torusStep d θ)

private lemma norm_brokenLine_le_sum (N : ℕ) (x : ℕ → ℂ) (s : unitInterval) :
    ‖ProbabilityTheory.brokenLine N x s‖ ≤ ∑ j ∈ Finset.range N, ‖x j‖ := by
  rcases eq_or_ne N 0 with rfl | hN; · simp [ProbabilityTheory.brokenLine_zero_left]
  rcases eq_or_lt_of_le s.2.2 with hs1 | hs_lt
  · rw [show s = 1 from Subtype.ext hs1, ProbabilityTheory.brokenLine_apply_one]
    exact norm_sum_le _ _
  obtain ⟨hk, hrem⟩ :=
    ProbabilityTheory.brokenLine_sub_sum_range_of_lt_one (Nat.pos_of_ne_zero hN) x hs_lt
  set k := ⌊(N : ℝ) * (s : ℝ)⌋₊
  have h1 : ‖ProbabilityTheory.brokenLine N x s‖ ≤ ‖x k‖ + ∑ j ∈ Finset.range k, ‖x j‖ := by
    simpa only [sub_add_cancel] using (norm_add_le
      (ProbabilityTheory.brokenLine N x s - ∑ j ∈ Finset.range k, x j)
      (∑ j ∈ Finset.range k, x j)).trans (add_le_add hrem (norm_sum_le _ _))
  exact h1.trans (by rw [add_comm, ← Finset.sum_range_succ]; exact
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ norm_nonneg _)

lemma continuous_torusBrokenWalk {N : ℕ} (d : Fin N → ℝ) : Continuous (torusBrokenWalk d) := by
  rw [continuous_iff_continuousAt]; intro θ₀
  change Tendsto (torusBrokenWalk d) (𝓝 θ₀) (𝓝 (torusBrokenWalk d θ₀))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun θ ↦ ∑ j : Fin N, ‖torusStep d θ j.1 - torusStep d θ₀ j.1‖)
    (fun _ ↦ dist_nonneg) (fun θ ↦ (ContinuousMap.dist_le
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun s ↦ by
      rw [dist_eq_norm, torusBrokenWalk_eq_brokenLine, torusBrokenWalk_eq_brokenLine,
        ← ContinuousMap.sub_apply, ← ProbabilityTheory.brokenLine_sub]
      exact (norm_brokenLine_le_sum N (torusStep d θ - torusStep d θ₀) s).trans_eq
        (Fin.sum_univ_eq_sum_range (fun j ↦ ‖torusStep d θ j - torusStep d θ₀ j‖) N).symm) ?_
  rw [show (0 : ℝ) = ∑ _j : Fin N, (0 : ℝ) by simp]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  have hc : Continuous (fun θ : UnitAddTorus (Fin N) ↦ torusStep d θ j.1) := by
    simp only [torusStep_lt d _ j.isLt]; fun_prop
  simpa using ((hc.tendsto θ₀).sub (tendsto_const_nhds (x := torusStep d θ₀ j.1))).norm

private lemma torusScaledWalk_eq_sum_range {N : ℕ} (d : Fin N → ℝ) (s : unitInterval)
    (θ : UnitAddTorus (Fin N)) :
    torusScaledWalk d s θ = ∑ j ∈ Finset.range ⌊(N : ℝ) * (s : ℝ)⌋₊, torusStep d θ j := by
  set k := ⌊(N : ℝ) * (s : ℝ)⌋₊
  have hkN : k ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg N) s.2.2)
  rw [torusScaledWalk_def, Finset.mul_sum, show (∑ j : Fin N, ((walkScale d)⁻¹ : ℂ) *
      if (j : ℕ) < k then (d j : ℂ) * fourier (-1 : ℤ) (θ j) else 0) =
      ∑ j : Fin N, if (j : ℕ) < k then torusStep d θ j else 0 from Finset.sum_congr rfl fun j _ ↦
        by split_ifs <;> simp [torusStep_lt d θ j.isLt, mul_assoc],
    Fin.sum_univ_eq_sum_range (fun j ↦ if j < k then torusStep d θ j else 0) N,
    ← Finset.sum_range_add_sum_Ico _ hkN,
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h,
    Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Finset.mem_Ico.mp hj).1), add_zero]

lemma norm_torusBrokenWalk_sub_torusScaledWalk_le {N : ℕ} (d : Fin N → ℝ)
    (θ : UnitAddTorus (Fin N)) (s : unitInterval) :
    ‖torusBrokenWalk d θ s - torusScaledWalk d s θ‖ ≤
      ((Finset.univ.sup fun j : Fin N ↦ ‖d j / walkScale d‖₊ : ℝ≥0) : ℝ) := by
  rw [torusBrokenWalk_eq_brokenLine, torusScaledWalk_eq_sum_range d s θ]
  refine (ProbabilityTheory.norm_brokenLine_sub_sum_range_le N (torusStep d θ) s).trans ?_
  by_cases hj : ⌊(N : ℝ) * (s : ℝ)⌋₊ < N
  · rw [torusStep_lt d θ hj, mul_assoc, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Complex.norm_real, show ‖fourier (-1 : ℤ) (θ ⟨_, hj⟩)‖ = 1 by rw [fourier_apply,
        Circle.norm_coe], mul_one, ← norm_inv, ← norm_mul, mul_comm, ← div_eq_mul_inv, ← coe_nnNorm]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i : Fin N ↦ ‖d i / walkScale d‖₊)
      (Finset.mem_univ (⟨_, hj⟩ : Fin N)))
  · simp [torusStep, hj]

lemma norm_torusBrokenWalk_sub_torusScaledWalk_le_lyapunov {N : ℕ} (d : Fin N → ℝ)
    (θ : UnitAddTorus (Fin N)) (s : unitInterval) :
    ‖torusBrokenWalk d θ s - torusScaledWalk d s θ‖ ≤ (lyapunovRatio d 2) ^ (1 / 4 : ℝ) := by
  refine (norm_torusBrokenWalk_sub_torusScaledWalk_le d θ s).trans ?_
  rw [← NNReal.coe_mk _ (Real.rpow_nonneg (lyapunovRatio_nonneg d 2) _), NNReal.coe_le_coe,
    Finset.sup_le_iff]; intro j _
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]
  have hsq : |d j / walkScale d| ^ 2 ≤ ((lyapunovRatio d 2) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [sq_abs, ← Real.rpow_natCast ((lyapunovRatio d 2) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul (lyapunovRatio_nonneg d 2), show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      div_pow, walkScale_sq]
    simpa [one_div] using max_sq_div_sum_sq_le_lyapunovRatio d two_pos j
  nlinarith [abs_nonneg (d j / walkScale d),
    Real.rpow_nonneg (lyapunovRatio_nonneg d 2) (1 / 4 : ℝ)]

/-- Isotropic planar Gaussian measure with coordinate variance `v` on `ℂ`. -/
noncomputable def planarGaussianMeasure (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 v).prod (gaussianReal 0 v)).map Complex.equivRealProdCLM.symm

lemma planarGaussianMeasure_def (v : ℝ≥0) : planarGaussianMeasure v =
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map Complex.equivRealProdCLM.symm := rfl

lemma isProbabilityMeasure_planarGaussianMeasure (v : ℝ≥0) :
    IsProbabilityMeasure (planarGaussianMeasure v) :=
  (Measure.isProbabilityMeasure_map_iff
    Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable).mpr inferInstance

/-- `planarGaussianMeasure v` packaged as a `ProbabilityMeasure ℂ`. -/
noncomputable def planarGaussian (v : ℝ≥0) : ProbabilityMeasure ℂ :=
  ⟨planarGaussianMeasure v, isProbabilityMeasure_planarGaussianMeasure v⟩

@[simp]
lemma coe_planarGaussian (v : ℝ≥0) : (planarGaussian v : Measure ℂ) = planarGaussianMeasure v := rfl

lemma planarGaussian_half_eq_stdComplexGaussian : planarGaussian (1 / 2) = stdComplexGaussian :=
  ProbabilityMeasure.toMeasure_injective rfl

/-- Characteristic function of the isotropic planar Gaussian `planarGaussian v`. -/
theorem charFun_planarGaussian (v : ℝ≥0) (k : ℂ) :
    charFun (planarGaussian v : Measure ℂ) k =
      Complex.exp (-(((v : ℝ) * ‖k‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  have h1D (r : ℝ) : ∫ x : ℝ, Complex.exp ((x * r : ℝ) * Complex.I) ∂gaussianReal 0 v =
      Complex.exp (-(((v : ℝ) * r ^ 2 / 2 : ℝ) : ℂ)) := by
    have hc := charFun_gaussianReal (μ := 0) (v := v) r; rw [charFun_apply] at hc
    simp only [RCLike.inner_apply, conj_trivial, mul_comm r] at hc
    rw [hc]; congr 1; push_cast; ring
  have hk : (k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2 = (‖k‖ : ℂ) ^ 2 := by
    exact_mod_cast (by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring :
      k.re ^ 2 + k.im ^ 2 = ‖k‖ ^ 2)
  rw [charFun_apply, coe_planarGaussian, planarGaussianMeasure_def,
    integral_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable (by fun_prop),
    show (fun p : ℝ × ℝ ↦ Complex.exp ((inner ℝ (Complex.equivRealProdCLM.symm p) k : ℝ) *
        Complex.I)) = fun p : ℝ × ℝ ↦ Complex.exp ((p.1 * k.re : ℝ) * Complex.I) *
        Complex.exp ((p.2 * k.im : ℝ) * Complex.I) from funext fun ⟨_, _⟩ ↦ by
      rw [← Complex.exp_add]; congr 1
      simp [Complex.inner, Complex.equivRealProdCLM_symm_apply, Complex.mul_re]; ring,
    MeasureTheory.integral_prod_mul (fun x : ℝ ↦ Complex.exp ((x * k.re : ℝ) * Complex.I))
      (fun y : ℝ ↦ Complex.exp ((y * k.im : ℝ) * Complex.I)),
    h1D k.re, h1D k.im, ← Complex.exp_add]
  congr 1; push_cast; rw [← neg_add, ← add_div, ← mul_add, hk]

/-- Continuous map combining a pair of real paths on `unitInterval` into a complex path. -/
noncomputable def pairToComplexPath :
    C(unitInterval, ℝ) × C(unitInterval, ℝ) → C(unitInterval, ℂ) :=
  fun p ↦ ⟨fun t ↦ Complex.equivRealProdCLM.symm (p.1 t, p.2 t),
    Complex.equivRealProdCLM.symm.continuous.comp (p.1.continuous.prodMk p.2.continuous)⟩

lemma pairToComplexPath_def (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) :
    pairToComplexPath p = ⟨fun t ↦ Complex.equivRealProdCLM.symm (p.1 t, p.2 t),
      Complex.equivRealProdCLM.symm.continuous.comp (p.1.continuous.prodMk p.2.continuous)⟩ := rfl

@[simp]
lemma pairToComplexPath_apply (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) (t : unitInterval) :
    pairToComplexPath p t = Complex.equivRealProdCLM.symm (p.1 t, p.2 t) := rfl

lemma continuous_pairToComplexPath : Continuous pairToComplexPath := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ ?_).continuous
  rw [ContinuousMap.dist_le (by positivity)]; intro t
  rw [dist_eq_norm, pairToComplexPath_apply, pairToComplexPath_apply,
    show Complex.equivRealProdCLM.symm (p.1 t, p.2 t) -
      Complex.equivRealProdCLM.symm (q.1 t, q.2 t) =
      ((p.1 t - q.1 t : ℝ) : ℂ) + ((p.2 t - q.2 t : ℝ) : ℂ) * Complex.I by
      simp [Complex.equivRealProdCLM_symm_apply]; ring]
  exact ((norm_add_le _ _).trans_eq (by rw [Complex.norm_real, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, ← dist_eq_norm, ← dist_eq_norm])).trans <|
    (add_le_add ((ContinuousMap.dist_apply_le_dist t).trans (le_max_left _ _))
      ((ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _))).trans_eq
      (by rw [← two_mul]; norm_cast)

/-- Planar Wiener measure of coordinate variance rate `v` on `C(unitInterval, ℂ)`. -/
noncomputable def planarWienerMeasure (v : ℝ≥0) : ProbabilityMeasure C(unitInterval, ℂ) :=
  ⟨((wienerMeasure v : Measure C(unitInterval, ℝ)).prod
      (wienerMeasure v : Measure C(unitInterval, ℝ))).map pairToComplexPath,
    (Measure.isProbabilityMeasure_map_iff
      continuous_pairToComplexPath.measurable.aemeasurable).mpr inferInstance⟩

lemma planarWienerMeasure_def (v : ℝ≥0) : planarWienerMeasure v =
    ⟨((wienerMeasure v : Measure C(unitInterval, ℝ)).prod
        (wienerMeasure v : Measure C(unitInterval, ℝ))).map pairToComplexPath,
      (Measure.isProbabilityMeasure_map_iff
        continuous_pairToComplexPath.measurable.aemeasurable).mpr inferInstance⟩ := rfl

@[simp]
lemma coe_planarWienerMeasure (v : ℝ≥0) : (planarWienerMeasure v : Measure C(unitInterval, ℂ)) =
    ((wienerMeasure v : Measure C(unitInterval, ℝ)).prod
      (wienerMeasure v : Measure C(unitInterval, ℝ))).map pairToComplexPath := rfl

/-- Finite-dimensional marginal distribution of the variance-`v` planar Wiener measure on
`J → ℂ`. -/
noncomputable def planarWienerFDD (v : ℝ≥0) (J : Finset unitInterval) :
    ProbabilityMeasure (J → ℂ) :=
  ⟨((wienerFDD v J).prod (wienerFDD v J)).map
      (fun p : (J → ℝ) × (J → ℝ) ↦ fun s : J ↦ Complex.equivRealProdCLM.symm (p.1 s, p.2 s)),
    (Measure.isProbabilityMeasure_map_iff
      (continuous_pi fun s : J ↦ Complex.equivRealProdCLM.symm.continuous.comp
        (((continuous_apply s).comp continuous_fst).prodMk
          ((continuous_apply s).comp continuous_snd))).measurable.aemeasurable).mpr inferInstance⟩

lemma planarWienerFDD_def (v : ℝ≥0) (J : Finset unitInterval) : planarWienerFDD v J =
    ⟨((wienerFDD v J).prod (wienerFDD v J)).map
        (fun p : (J → ℝ) × (J → ℝ) ↦ fun s : J ↦ Complex.equivRealProdCLM.symm (p.1 s, p.2 s)),
      (Measure.isProbabilityMeasure_map_iff
        (continuous_pi fun s : J ↦ Complex.equivRealProdCLM.symm.continuous.comp
          (((continuous_apply s).comp continuous_fst).prodMk
            ((continuous_apply s).comp continuous_snd))).measurable.aemeasurable).mpr
        inferInstance⟩ := rfl

@[simp]
lemma coe_planarWienerFDD (v : ℝ≥0) (J : Finset unitInterval) :
    (planarWienerFDD v J : Measure (J → ℂ)) = ((wienerFDD v J).prod (wienerFDD v J)).map
      (fun p : (J → ℝ) × (J → ℝ) ↦ fun s : J ↦ Complex.equivRealProdCLM.symm (p.1 s, p.2 s)) := rfl

private lemma continuous_pairToComplexFun (J : Finset unitInterval) :
    Continuous (fun p : (J → ℝ) × (J → ℝ) ↦ fun s : J ↦
      Complex.equivRealProdCLM.symm (p.1 s, p.2 s)) :=
  continuous_pi fun s : J ↦ Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_apply s).comp continuous_fst).prodMk ((continuous_apply s).comp continuous_snd))

/-- Finite-dimensional marginals of `planarWienerMeasure v` agree with `planarWienerFDD v J`. -/
theorem map_evalFinset_planarWienerMeasure (v : ℝ≥0) (J : Finset unitInterval) :
    (planarWienerMeasure v : Measure C(unitInterval, ℂ)).map (ContinuousMap.evalFinset J) =
      (planarWienerFDD v J : Measure (J → ℂ)) := by
  rw [coe_planarWienerMeasure, coe_planarWienerFDD,
    Measure.map_map (ContinuousMap.measurable_evalFinset J) continuous_pairToComplexPath.measurable,
    show ContinuousMap.evalFinset J ∘ pairToComplexPath =
        (fun p : (J → ℝ) × (J → ℝ) ↦ fun s : J ↦ Complex.equivRealProdCLM.symm (p.1 s, p.2 s)) ∘
          Prod.map (ContinuousMap.evalFinset J) (ContinuousMap.evalFinset J) from
      funext₂ fun _ _ ↦ by simp [ContinuousMap.evalFinset_apply],
    ← Measure.map_map (continuous_pairToComplexFun J).measurable
      ((ContinuousMap.measurable_evalFinset J).prodMap (ContinuousMap.measurable_evalFinset J)),
    ← Measure.map_prod_map _ _ (ContinuousMap.measurable_evalFinset J)
      (ContinuousMap.measurable_evalFinset J), map_evalFinset_wienerMeasure v J]

private theorem charFun_map_toLp_planarWienerFDD (v : ℝ≥0) (J : Finset unitInterval)
    (ξ : WithLp 2 (J → ℂ)) :
    charFun ((planarWienerFDD v J : Measure (J → ℂ)).map (toLp 2)) ξ =
      Complex.exp (-(((v : ℝ) * ∑ s : J, ∑ t : J,
        inner ℝ (ξ.ofLp s) (ξ.ofLp t) * min (s : ℝ) (t : ℝ) : ℝ) : ℂ) / 2) := by
  let g : (J → ℝ) × (J → ℝ) → J → ℂ := fun p s ↦ Complex.equivRealProdCLM.symm (p.1 s, p.2 s)
  have hg : Continuous g := continuous_pairToComplexFun J
  let ξ_re : EuclideanSpace ℝ J := toLp 2 fun s : J ↦ (ξ.ofLp s).re
  let ξ_im : EuclideanSpace ℝ J := toLp 2 fun s : J ↦ (ξ.ofLp s).im
  have hint_eq (p : (J → ℝ) × (J → ℝ)) : inner ℝ (toLp 2 (g p)) ξ =
      inner ℝ (toLp 2 p.1) ξ_re + inner ℝ (toLp 2 p.2) ξ_im := by
    simp only [PiLp.inner_apply, Complex.inner, Complex.equivRealProdCLM_symm_apply,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, RCLike.inner_apply, conj_trivial, ξ_re, ξ_im, g]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1D (η : EuclideanSpace ℝ J) :
      ∫ x : J → ℝ, Complex.exp ((inner ℝ (toLp 2 x) η : ℝ) * Complex.I) ∂(wienerFDD v J) =
        charFun ((wienerFDD v J).map (toLp 2)) η := by
    rw [charFun_apply, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
      (by fun_prop)]
  rw [charFun_apply, coe_planarWienerFDD, show (fun p : (J → ℝ) × (J → ℝ) ↦ fun s : J ↦
      Complex.equivRealProdCLM.symm (p.1 s, p.2 s)) = g from rfl,
    Measure.map_map (PiLp.continuous_toLp 2 _).measurable hg.measurable,
    integral_map ((PiLp.continuous_toLp 2 _).measurable.comp hg.measurable).aemeasurable
      (by fun_prop)]
  simp_rw [Function.comp_apply, hint_eq, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [MeasureTheory.integral_prod_mul
      (fun x : J → ℝ ↦ Complex.exp ((inner ℝ (toLp 2 x) ξ_re : ℝ) * Complex.I))
      (fun y : J → ℝ ↦ Complex.exp ((inner ℝ (toLp 2 y) ξ_im : ℝ) * Complex.I)),
    h1D ξ_re, h1D ξ_im, charFun_map_toLp_wienerFDD, charFun_map_toLp_wienerFDD, ← Complex.exp_add]
  congr 1
  rw [show (∑ s : J, ∑ t : J, inner ℝ (ξ.ofLp s) (ξ.ofLp t) * min (s : ℝ) (t : ℝ)) =
      (∑ s : J, ∑ t : J, ξ_re.ofLp s * ξ_re.ofLp t * min (s : ℝ) (t : ℝ)) +
      (∑ s : J, ∑ t : J, ξ_im.ofLp s * ξ_im.ofLp t * min (s : ℝ) (t : ℝ)) from by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [ξ_re, ξ_im, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring]
  push_cast; ring

/-! ### Condition (a): Independent increments -/

/-- Independent increments of `torusScaledWalk d`: for `s₁ ≤ s₂ ≤ s₃ ≤ s₄`, the increments
`W_{s₂}^N - W_{s₁}^N` and `W_{s₄}^N - W_{s₃}^N` are independent under `torusHaarMeasure N`. -/
theorem indepFun_torusScaledWalk_increments {N : ℕ} (d : Fin N → ℝ) {s₁ s₂ s₃ s₄ : ℝ}
    (h₁₂ : s₁ ≤ s₂) (h₂₃ : s₂ ≤ s₃) (h₃₄ : s₃ ≤ s₄) :
    IndepFun (fun θ ↦ torusScaledWalk d s₂ θ - torusScaledWalk d s₁ θ)
      (fun θ ↦ torusScaledWalk d s₄ θ - torusScaledWalk d s₃ θ) (torusHaarMeasure N) := by
  let S := Finset.univ.filter fun j : Fin N ↦ ⌊(N : ℝ) * s₁⌋₊ ≤ (j : ℕ) ∧ (j : ℕ) < ⌊(N : ℝ) * s₂⌋₊
  let T := Finset.univ.filter fun j : Fin N ↦ ⌊(N : ℝ) * s₃⌋₊ ≤ (j : ℕ) ∧ (j : ℕ) < ⌊(N : ℝ) * s₄⌋₊
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun j hjS hjT ↦ by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hjS hjT
    exact (hjS.2.trans_le (Nat.floor_mono
      (mul_le_mul_of_nonneg_left h₂₃ (Nat.cast_nonneg N)))).not_ge hjT.1
  have hindep : iIndepFun (fun (j : Fin N) (θ : UnitAddTorus (Fin N)) ↦ θ j) (torusHaarMeasure N) :=
    torusHaarMeasure_def N ▸ iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let mk (A : Finset (Fin N)) : (A → UnitAddCircle) → ℂ := fun u ↦
    ((walkScale d)⁻¹ : ℂ) * ∑ j : A, (d j.1 : ℂ) * fourier (-1 : ℤ) (u j)
  have hm (A : Finset (Fin N)) : Measurable (mk A) := by fun_prop
  have hcomp (A : Finset (Fin N)) {a b : ℝ} (hab : a ≤ b)
      (hA : A = Finset.univ.filter fun j : Fin N ↦ ⌊(N : ℝ) * a⌋₊ ≤ (j : ℕ) ∧
        (j : ℕ) < ⌊(N : ℝ) * b⌋₊) :
      (mk A ∘ fun θ (j : A) ↦ θ j) = fun θ ↦ torusScaledWalk d b θ - torusScaledWalk d a θ := by
    ext θ; rw [torusScaledWalk_sub_eq d hab θ]; simp only [Function.comp_apply, mk]; congr 1
    rw [Finset.sum_coe_sort A (fun j ↦ (d j : ℂ) * fourier (-1 : ℤ) (θ j)), hA, Finset.sum_filter]
  simpa only [hcomp S h₁₂ rfl, hcomp T h₃₄ rfl] using
    (hindep.indepFun_finset S T hdisj fun j ↦ measurable_pi_apply j).comp (hm S) (hm T)

/-! ### Condition (b): Increment characteristic function, Gaussian limit, and polar CDF -/

/-- Exact Bessel-product characteristic function of the torus walk increment
`W_{s + h}^N - W_s^N`. -/
theorem charFun_torusLaw_torusScaledWalk_sub {N : ℕ} (d : Fin N → ℝ) {s h : ℝ} (hh : 0 ≤ h)
    (k : ℂ) :
    charFun (torusLaw (fun θ ↦ torusScaledWalk d (s + h) θ - torusScaledWalk d s θ)
      ((continuous_torusScaledWalk d (s + h)).sub (continuous_torusScaledWalk d s)).measurable :
        Measure ℂ) k =
      ∏ j : Fin N,
        if ⌊(N : ℝ) * s⌋₊ ≤ (j : ℕ) ∧ (j : ℕ) < ⌊(N : ℝ) * (s + h)⌋₊ then
          (Real.besselJ 0 ((d j / walkScale d) * ‖k‖) : ℂ) else 1 := by
  let w : Fin N → ℝ := fun j ↦
    if ⌊(N : ℝ) * s⌋₊ ≤ (j : ℕ) ∧ (j : ℕ) < ⌊(N : ℝ) * (s + h)⌋₊ then d j / walkScale d else 0
  have hwalk : (fun θ ↦ torusScaledWalk d (s + h) θ - torusScaledWalk d s θ) = torusWalk w := by
    ext θ; rw [torusScaledWalk_sub_eq d (le_add_of_nonneg_right hh) θ, torusWalk_def,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; split_ifs <;> simp; ring
  rw [show torusLaw (fun θ ↦ torusScaledWalk d (s + h) θ - torusScaledWalk d s θ)
      ((continuous_torusScaledWalk d (s + h)).sub (continuous_torusScaledWalk d s)).measurable =
      torusLaw (torusWalk w) (continuous_torusWalk w).measurable from
      ProbabilityMeasure.toMeasure_injective (by simp only [coe_torusLaw, hwalk]),
    charFun_torusLaw_torusWalk w k]
  exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [w]; split_ifs <;> simp

private lemma tendsto_lyapunovRatio_rpow {N : ℕ → ℕ} {d : ∀ n, Fin (N n) → ℝ}
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n ↦ (lyapunovRatio (d n) 2) ^ p) atTop (𝓝 0) := by
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
      ((tendsto_lyapunovRatio_of_exists.mp hlyap) 2 (by norm_num)))

private lemma tendsto_prod_besselJ_zero_of_lyapunov {N : ℕ → ℕ} {d : ∀ n, Fin (N n) → ℝ}
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    {a : ∀ n, Fin (N n) → ℝ} {C L : ℝ} (hC : ∀ n j, |a n j| ≤ C)
    (hL : Tendsto (fun n ↦ ∑ j : Fin (N n), ((d n j / walkScale (d n)) * a n j) ^ 2)
      atTop (𝓝 L)) :
    Tendsto (fun n ↦ ∏ j : Fin (N n), (Real.besselJ 0 ((d n j / walkScale (d n)) * a n j) : ℂ))
      atTop (𝓝 (Complex.exp (-((L / 4 : ℝ) : ℂ)))) := by
  have hC0 : 0 ≤ C := by
    rcases Nat.eq_zero_or_pos (N 0) with h0 | hpos
    · exact absurd (hd 0) (by simp [h0])
    · exact (abs_nonneg _).trans (hC 0 ⟨0, hpos⟩)
  have ha2 (n) (j) : a n j ^ 2 ≤ C ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hC0]; exact hC n j)
  have hR2 := (tendsto_lyapunovRatio_of_exists.mp hlyap) 2 (by norm_num)
  have hR2s := (tendsto_lyapunovRatio_rpow hlyap (p := 1 / 2) (by norm_num)).mul_const (C ^ 2)
  rw [zero_mul] at hR2s
  have hsmall : ∀ᶠ n in atTop, ∀ j : Fin (N n), |(d n j / walkScale (d n)) * a n j| ≤ 1 := by
    filter_upwards [hR2s.eventually (gt_mem_nhds zero_lt_one)] with n hn j
    have hsq : ((d n j / walkScale (d n)) * a n j) ^ 2 ≤ 1 := by
      rw [mul_pow, div_pow, walkScale_sq]
      exact (mul_le_mul (max_sq_div_sum_sq_le_lyapunovRatio (d n) two_pos j) (ha2 n j)
        (sq_nonneg _) (Real.rpow_nonneg (lyapunovRatio_nonneg (d n) 2) _)).trans hn.le
    nlinarith [sq_abs ((d n j / walkScale (d n)) * a n j),
      abs_nonneg ((d n j / walkScale (d n)) * a n j)]
  have hpow4 (n) : ∑ j : Fin (N n), ((d n j / walkScale (d n)) * a n j) ^ 4 / 8 ≤
      (C ^ 4 / 8) * lyapunovRatio (d n) 2 := by
    rw [lyapunovRatio_def, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have ha4 : a n j ^ 4 ≤ C ^ 4 := by nlinarith [ha2 n j, sq_nonneg (a n j), sq_nonneg C]
    rw [show (∑ i : Fin (N n), d n i ^ 2) ^ (2 : ℝ) = walkScale (d n) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, walkScale_sq]; norm_cast,
      show (d n j ^ 2) ^ (2 : ℝ) = d n j ^ 4 by norm_cast; ring, mul_pow, div_pow]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 (by positivity))
      (by norm_num)).trans_eq (by ring)
  have hlog_lim : Tendsto (fun n ↦ ∑ j : Fin (N n),
      Real.log (Real.besselJ 0 ((d n j / walkScale (d n)) * a n j))) atTop (𝓝 (-(L / 4))) := by
    have hdz : Tendsto (fun n ↦ ∑ j : Fin (N n),
        (Real.log (Real.besselJ 0 ((d n j / walkScale (d n)) * a n j)) +
          ((d n j / walkScale (d n)) * a n j) ^ 2 / 4)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using hR2.const_mul (C ^ 4 / 8))
      filter_upwards [hsmall] with n hn; rw [sub_zero, Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ abs_log_besselJ_zero_add_sq_div_four_le (hn j)).trans (hpow4 n)
    simpa [Finset.sum_add_distrib, ← Finset.sum_div, add_sub_cancel_right] using
      hdz.sub (hL.div_const 4)
  rw [show (fun n ↦ ∏ j : Fin (N n), (Real.besselJ 0 ((d n j / walkScale (d n)) * a n j) : ℂ)) =
      fun n ↦ ((∏ j : Fin (N n), Real.besselJ 0 ((d n j / walkScale (d n)) * a n j) : ℝ) : ℂ) from
    funext fun n ↦ (Complex.ofReal_prod _ _).symm, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  refine Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((Real.continuous_exp.continuousAt.tendsto.comp hlog_lim).congr' ?_)
  filter_upwards [hsmall] with n hn; simp only [Function.comp_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log (besselJ_zero_pos_of_abs_le_one (hn j))

/-- Characteristic function convergence of increments `W_{s + h}^N - W_s^N` to the planar
Gaussian characteristic function `exp(-h ‖k‖^2 / 4)`. -/
theorem tendsto_charFun_torusScaledWalk_sub {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    {s h : ℝ} (hh : 0 ≤ h)
    (hincr : Tendsto (fun n ↦ lyapunovIncrementRatio (d n) 1 h s) atTop (𝓝 h)) (k : ℂ) :
    Tendsto (fun n ↦
        charFun (torusLaw (fun θ ↦ torusScaledWalk (d n) (s + h) θ - torusScaledWalk (d n) s θ)
          ((continuous_torusScaledWalk (d n) (s + h)).sub
            (continuous_torusScaledWalk (d n) s)).measurable : Measure ℂ) k)
      atTop (𝓝 (Complex.exp (-((h * ‖k‖ ^ 2 / 4 : ℝ) : ℂ)))) := by
  let a : ∀ n, Fin (N n) → ℝ := fun n j ↦
    if ⌊(N n : ℝ) * s⌋₊ ≤ (j : ℕ) ∧ (j : ℕ) < ⌊(N n : ℝ) * (s + h)⌋₊ then ‖k‖ else 0
  have hchar (n) :
      charFun (torusLaw (fun θ ↦ torusScaledWalk (d n) (s + h) θ - torusScaledWalk (d n) s θ)
        ((continuous_torusScaledWalk (d n) (s + h)).sub
          (continuous_torusScaledWalk (d n) s)).measurable : Measure ℂ) k =
        ∏ j : Fin (N n), (Real.besselJ 0 ((d n j / walkScale (d n)) * a n j) : ℂ) := by
    rw [charFun_torusLaw_torusScaledWalk_sub (d n) hh k]
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [a]; split_ifs <;> simp
  have hL : Tendsto (fun n ↦ ∑ j : Fin (N n), ((d n j / walkScale (d n)) * a n j) ^ 2)
      atTop (𝓝 (h * ‖k‖ ^ 2)) := by
    simp_rw [show ∀ n, ∑ j : Fin (N n), ((d n j / walkScale (d n)) * a n j) ^ 2 =
        lyapunovIncrementRatio (d n) 1 h s * ‖k‖ ^ 2 from fun n ↦ by
      rw [lyapunovIncrementRatio_def, Real.rpow_one, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [a]; split_ifs <;> simp [mul_pow, div_pow, walkScale_sq]]
    exact hincr.mul_const (‖k‖ ^ 2)
  simpa only [hchar] using tendsto_prod_besselJ_zero_of_lyapunov hd hlyap (C := ‖k‖)
    (fun n j ↦ by dsimp only [a]; split_ifs <;> simp) hL

/-- Weak convergence of torus increments `W_{s + h}^N - W_s^N` to `planarGaussian ⟨h / 2, _⟩`. -/
theorem tendsto_torusLaw_torusScaledWalk_sub {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    {s h : ℝ} (hh : 0 ≤ h)
    (hincr : Tendsto (fun n ↦ lyapunovIncrementRatio (d n) 1 h s) atTop (𝓝 h)) :
    Tendsto (fun n ↦
        torusLaw (fun θ ↦ torusScaledWalk (d n) (s + h) θ - torusScaledWalk (d n) s θ)
          ((continuous_torusScaledWalk (d n) (s + h)).sub
            (continuous_torusScaledWalk (d n) s)).measurable)
      atTop (𝓝 (planarGaussian ⟨h / 2, by positivity⟩)) := by
  let v : ℝ≥0 := ⟨h / 2, div_nonneg hh zero_le_two⟩; have hv : (v : ℝ) = h / 2 := rfl
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun k ↦ ?_
  rw [charFun_planarGaussian v k, hv,
    show -(((h / 2) * ‖k‖ ^ 2 / 2 : ℝ) : ℂ) = -((h * ‖k‖ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring]
  exact tendsto_charFun_torusScaledWalk_sub d hd hlyap hh hincr k

/-- Polar-coordinate CDF integral formula (`eq:conditionb`) for an isotropic planar Gaussian
distribution on `ℂ`. -/
theorem planarGaussian_closedBall_eq_integral {v : ℝ≥0} (hv : 0 < (v : ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (planarGaussian v : Measure ℂ) {z : ℂ | ‖z‖ ≤ ρ} =
      ENNReal.ofReal ((v : ℝ)⁻¹ * ∫ r in (0 : ℝ)..ρ, r * Real.exp (-r ^ 2 / (2 * (v : ℝ)))) := by
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  let S : Set ℂ := {z : ℂ | ‖z‖ ≤ ρ}; have hS : IsClosed S := isClosed_le continuous_norm
    continuous_const
  let g : ℂ → ℝ := fun z ↦ (2 * Real.pi * (v : ℝ))⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * (v : ℝ)))
  have hg_prod (x y : ℝ) :
      gaussianPDFReal 0 v x * gaussianPDFReal 0 v y = g (Complex.equivRealProdCLM.symm (x, y)) := by
    have hnorm : ‖Complex.equivRealProdCLM.symm (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.equivRealProdCLM_symm_apply,
        Complex.normSq_add_mul_I]
    simp only [gaussianPDFReal, sub_zero, g, hnorm]
    rw [mul_mul_mul_comm, ← mul_inv, ← Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (by positivity), ← Real.exp_add]; congr 1; congr 1; ring
  have hmul_eq : (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 v p.1 * (gaussianPDFReal 0 v p.2 *
      S.indicator (fun _ ↦ (1 : ℝ)) (Complex.equivRealProdCLM.symm p))) =
      fun p : ℝ × ℝ ↦ S.indicator g (Complex.equivRealProdCLM.symm p) := by
    ext ⟨x, y⟩; by_cases hmem : Complex.equivRealProdCLM.symm (x, y) ∈ S <;>
      simp [hmem, hg_prod x y]
  have hint_mul : Integrable (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 v p.1 * (gaussianPDFReal 0 v p.2 *
      S.indicator (fun _ ↦ (1 : ℝ)) (Complex.equivRealProdCLM.symm p)))
      (volume.prod volume) := by
    rw [hmul_eq, show (fun p : ℝ × ℝ ↦ S.indicator g (Complex.equivRealProdCLM.symm p)) =
        (Complex.equivRealProdCLM.symm ⁻¹' S).indicator
          (fun p : ℝ × ℝ ↦ g (Complex.equivRealProdCLM.symm p)) from
      funext fun p ↦ by by_cases hp : Complex.equivRealProdCLM.symm p ∈ S <;> simp [hp]]
    exact (((integrable_gaussianPDFReal 0 v).mul_prod (integrable_gaussianPDFReal 0 v)).congr
      (Eventually.of_forall fun p ↦ hg_prod p.1 p.2)).indicator
      (hS.measurableSet.preimage Complex.equivRealProdCLM.symm.continuous.measurable)
  have hrad : ∀ r ∈ Set.uIcc 0 ρ, r • ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) =
      (v : ℝ)⁻¹ * (r * Real.exp (-r ^ 2 / (2 * (v : ℝ)))) := fun r _ ↦ by
    simp_rw [show ∀ θ : ℝ, g (circleMap 0 r θ) =
        (2 * Real.pi * (v : ℝ))⁻¹ * Real.exp (-r ^ 2 / (2 * (v : ℝ))) from
      fun θ ↦ by simp only [g, norm_circleMap_zero, sq_abs], intervalIntegral.integral_const,
      sub_neg_eq_add, ← two_mul, smul_eq_mul]
    field_simp [Real.pi_ne_zero, hv.ne']
  rw [← MeasureTheory.ofReal_measureReal]; congr 1
  rw [Measure.real, coe_planarGaussian, planarGaussianMeasure_def, ← Measure.real,
    ← integral_indicator_one hS.measurableSet, show (1 : ℂ → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
    integral_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable
      ((integrable_const (1 : ℝ)).indicator hS.measurableSet).aestronglyMeasurable,
    integral_prod (fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (Complex.equivRealProdCLM.symm p))
      (Integrable.of_bound (((integrable_const (1 : ℝ)).indicator hS.measurableSet).comp_measurable
        Complex.equivRealProdCLM.symm.continuous.measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ by
          by_cases hp : Complex.equivRealProdCLM.symm p ∈ S <;> simp [hp]))]
  simp_rw [integral_gaussianReal_eq_integral_smul hv_ne, smul_eq_mul, ← integral_const_mul]
  rw [← integral_prod _ hint_mul, ← Measure.volume_eq_prod]
  simp_rw [hmul_eq, show (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) =
    Complex.measurableEquivRealProd.symm from rfl]
  rw [(Complex.volume_preserving_equiv_real_prod.symm).integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding (S.indicator g),
    integral_indicator hS.measurableSet,
    show S = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ρ} by ext z; simp [S],
    TauCeti.integral_annulus_eq_integral_circleMap le_rfl hρ
      (by fun_prop : Continuous g).continuousOn,
    intervalIntegral.integral_congr hrad, intervalIntegral.integral_const_mul]

/-- Closed-form polar CDF evaluation `1 - exp(-ρ^2 / (2 v))` for `planarGaussian v`. -/
theorem planarGaussian_closedBall_eq {v : ℝ≥0} (hv : 0 < (v : ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (planarGaussian v : Measure ℂ) {z : ℂ | ‖z‖ ≤ ρ} =
      ENNReal.ofReal (1 - Real.exp (-ρ ^ 2 / (2 * (v : ℝ)))) := by
  rw [planarGaussian_closedBall_eq_integral hv hρ]; congr 1; have hv0 : (v : ℝ) ≠ 0 := hv.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦
      -(v : ℝ) * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) (fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * (v : ℝ))) (-r / (v : ℝ)) r := by
        convert ((hasDerivAt_pow 2 r).neg).div_const (2 * (v : ℝ)) using 1; field_simp [hv0]; ring
      convert h1.exp.const_mul (-(v : ℝ)) using 1; field_simp [hv0])
    (Continuous.intervalIntegrable (by fun_prop) 0 ρ)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]; field_simp [hv0]; ring

/-- Counterexample witnessing that the polar CDF integral for `planarGaussian (1 / 2)` uses the
quadratic exponent `exp(-r^2)` rather than the quartic exponent `exp(-r^4)` on `[0, 1]`. -/
theorem counterexample_appendix_C_polar_integral :
    (planarGaussian (1 / 2) : Measure ℂ) {z : ℂ | ‖z‖ ≤ 1} =
        ENNReal.ofReal (2 * ∫ r in (0 : ℝ)..1, r * Real.exp (-r ^ 2)) ∧
      (planarGaussian (1 / 2) : Measure ℂ) {z : ℂ | ‖z‖ ≤ 1} ≠
        ENNReal.ofReal (2 * ∫ r in (0 : ℝ)..1, r * Real.exp (-r ^ 4)) := by
  have hv : (0 : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  have hval : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have h1 : (planarGaussian (1 / 2) : Measure ℂ) {z : ℂ | ‖z‖ ≤ 1} =
      ENNReal.ofReal (2 * ∫ r in (0 : ℝ)..1, r * Real.exp (-r ^ 2)) := by
    rw [planarGaussian_closedBall_eq_integral hv zero_le_one, hval]
    congr 1
    norm_num
  refine ⟨h1, ?_⟩
  rw [h1]
  have hlt_int :
      (∫ r in (0 : ℝ)..1, r * Real.exp (-r ^ 2)) <
        ∫ r in (0 : ℝ)..1, r * Real.exp (-r ^ 4) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
      (fun r hr ↦ ?_) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr.1.le
      have hpow : r ^ 4 ≤ r ^ 2 := by
        simpa [show (4 : ℕ) = 2 + 2 from rfl] using
          pow_le_pow_of_le_one hr.1.le hr.2 (by decide : (2 : ℕ) ≤ 4)
      linarith
    · refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
      norm_num
  have hpos_lhs : 0 < 2 * ∫ r in (0 : ℝ)..1, r * Real.exp (-r ^ 2) := by
    have hclosed := planarGaussian_closedBall_eq hv zero_le_one
    rw [h1, hval] at hclosed
    have h1m : 0 < 1 - Real.exp (-1 : ℝ) := by
      have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have h1m' : (1 : ℝ) - Real.exp (-1 ^ 2 / (2 * (1 / 2 : ℝ))) = 1 - Real.exp (-1) := by
      norm_num
    rw [h1m'] at hclosed
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hclosed
    exact (ENNReal.ofReal_pos.mpr h1m).ne hclosed
  have hlt : 2 * (∫ r in (0 : ℝ)..1, r * Real.exp (-r ^ 2)) <
      2 * ∫ r in (0 : ℝ)..1, r * Real.exp (-r ^ 4) := by linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hpos_lhs hlt)).mpr hlt |>.ne

/-! ### Finite-dimensional distribution convergence (`thm_wiener_fdd`) -/

private lemma tendsto_of_tendsto_map_toLp {J : Finset unitInterval}
    {μs : ℕ → ProbabilityMeasure (J → ℂ)} {μ : ProbabilityMeasure (J → ℂ)}
    (h : Tendsto (fun n ↦ (μs n).map (toLp 2)) atTop (𝓝 (μ.map (toLp 2)))) :
    Tendsto μs atTop (𝓝 μ) := by
  have hsimp (ν : ProbabilityMeasure (J → ℂ)) :
      (ν.map (toLp 2)).map (ofLp (p := 2) (V := J → ℂ)) = ν :=
    ProbabilityMeasure.toMeasure_injective <| by
      change ((ν : Measure (J → ℂ)).map (toLp 2)).map ofLp = _
      rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
        (PiLp.continuous_toLp 2 _).measurable]; exact Measure.map_id
  simpa only [Function.comp_def, hsimp] using ((ProbabilityMeasure.continuous_map_of_measurable
    (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℂ)) (PiLp.continuous_ofLp 2 _).measurable).tendsto
    (μ.map (toLp 2))).comp h

private lemma charFun_map_toLp_torusLaw {N : ℕ} {J : Finset unitInterval}
    (Ψ : UnitAddTorus (Fin N) → J → ℂ) (hΨ : Continuous Ψ) (ξ : WithLp 2 (J → ℂ)) :
    charFun (((torusLaw Ψ hΨ.measurable : Measure (J → ℂ))).map (toLp 2)) ξ =
      ∫ θ : UnitAddTorus (Fin N),
        Complex.exp ((inner ℝ (toLp 2 (Ψ θ)) ξ : ℝ) * Complex.I) ∂(torusHaarMeasure N) := by
  rw [charFun_apply, coe_torusLaw, Measure.map_map (PiLp.continuous_toLp 2 _).measurable
    hΨ.measurable, integral_map ((PiLp.continuous_toLp 2 _).measurable.comp
      hΨ.measurable).aemeasurable (by fun_prop)]; rfl

/-- Finite-dimensional distribution convergence of `torusScaledWalk` to
`planarWienerFDD (1 / 2)`. -/
theorem thm_wiener_fdd_scaledWalk {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    (hincr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → s + h ≤ 1 →
      Tendsto (fun n ↦ lyapunovIncrementRatio (d n) 1 h s) atTop (𝓝 h))
    (J : Finset unitInterval) :
    Tendsto (fun n ↦ torusLaw (fun θ (s : J) ↦ torusScaledWalk (d n) (s : ℝ) θ)
        (continuous_pi fun s : J ↦ continuous_torusScaledWalk (d n) (s : ℝ)).measurable)
      atTop (𝓝 (planarWienerFDD (1 / 2) J)) := by
  let Φ (n : ℕ) : UnitAddTorus (Fin (N n)) → J → ℂ := fun θ s ↦ torusScaledWalk (d n) (s : ℝ) θ
  have hΦc (n) : Continuous (Φ n) :=
    continuous_pi fun s : J ↦ continuous_torusScaledWalk (d n) (s : ℝ)
  refine tendsto_of_tendsto_map_toLp (ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_)
  change Tendsto (fun n ↦
      charFun (((torusLaw (Φ n) (hΦc n).measurable : Measure (J → ℂ))).map (toLp 2)) ξ)
    atTop (𝓝 (charFun ((planarWienerFDD (1 / 2) J : Measure (J → ℂ)).map (toLp 2)) ξ))
  rw [charFun_map_toLp_planarWienerFDD]
  let c : ∀ n, Fin (N n) → ℂ := fun n j ↦
    ∑ s : J, if (j : ℕ) < ⌊(N n : ℝ) * (s : ℝ)⌋₊ then ξ.ofLp s else 0
  have hchar (n) :
      charFun (((torusLaw (Φ n) (hΦc n).measurable : Measure (J → ℂ))).map (toLp 2)) ξ =
        ∏ j : Fin (N n), (Real.besselJ 0 ((d n j / walkScale (d n)) * ‖c n j‖) : ℂ) := by
    rw [charFun_map_toLp_torusLaw (Φ n) (hΦc n) ξ]
    have hint_eq (θ : UnitAddTorus (Fin (N n))) : inner ℝ (toLp 2 (Φ n θ)) ξ = ∑ j : Fin (N n),
        inner ℝ (c n j) (((d n j / walkScale (d n) : ℝ) : ℂ) * fourier (-1 : ℤ) (θ j)) := by
      rw [PiLp.inner_apply]; simp_rw [Φ, torusScaledWalk_def, Finset.mul_sum, sum_inner]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm, inner_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hj : (j : ℕ) < ⌊(N n : ℝ) * (s : ℝ)⌋₊
      · simp only [hj, ↓reduceIte]; congr 1; push_cast; ring
      · simp [hj]
    simp_rw [hint_eq, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [integral_prod_torusHaarMeasure (fun j u ↦ Complex.exp ((inner ℝ (c n j)
      (((d n j / walkScale (d n) : ℝ) : ℂ) * fourier (-1 : ℤ) u) : ℝ) * Complex.I))]
    exact Finset.prod_congr rfl fun j _ ↦
      integral_cexp_inner_fourier_haarAddCircle (d n j / walkScale (d n)) (c n j)
  have hC : ∀ n j, |‖c n j‖| ≤ ∑ s : J, ‖ξ.ofLp s‖ := fun n j ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun s _ ↦ by split_ifs <;> simp)
  let L : ℝ := ∑ s : J, ∑ t : J, inner ℝ (ξ.ofLp s) (ξ.ofLp t) * min (s : ℝ) (t : ℝ)
  have hL : Tendsto (fun n ↦ ∑ j : Fin (N n), ((d n j / walkScale (d n)) * ‖c n j‖) ^ 2)
      atTop (𝓝 L) := by
    simp_rw [show ∀ n, ∑ j : Fin (N n), ((d n j / walkScale (d n)) * ‖c n j‖) ^ 2 =
        ∑ s : J, ∑ t : J, inner ℝ (ξ.ofLp s) (ξ.ofLp t) *
          lyapunovIncrementRatio (d n) 1 (min (s : ℝ) (t : ℝ)) 0 from fun n ↦ by
      have hfl_min (s t : J) : ⌊(N n : ℝ) * min (s : ℝ) (t : ℝ)⌋₊ =
          min ⌊(N n : ℝ) * (s : ℝ)⌋₊ ⌊(N n : ℝ) * (t : ℝ)⌋₊ :=
        (Nat.floor_mono.comp (monotone_id.const_mul (Nat.cast_nonneg _))).map_min
      simp_rw [show ∀ j : Fin (N n), ((d n j / walkScale (d n)) * ‖c n j‖) ^ 2 =
          ∑ s : J, ∑ t : J, if (j : ℕ) < ⌊(N n : ℝ) * min (s : ℝ) (t : ℝ)⌋₊ then
            inner ℝ (ξ.ofLp s) (ξ.ofLp t) * (d n j ^ 2 / ∑ i : Fin (N n), d n i ^ 2) else 0 from
        fun j ↦ by
          rw [mul_pow, div_pow, walkScale_sq, ← real_inner_self_eq_norm_sq]
          dsimp only [c]; rw [inner_sum]; simp_rw [sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hs : (j : ℕ) < ⌊(N n : ℝ) * (s : ℝ)⌋₊ <;>
            by_cases ht : (j : ℕ) < ⌊(N n : ℝ) * (t : ℝ)⌋₊ <;>
            simp [hs, ht, hfl_min s t, lt_min_iff]; ring]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [lyapunovIncrementRatio_def, mul_zero, Nat.floor_zero, zero_add]
      simp_rw [Real.rpow_one]; rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hm : (j : ℕ) < ⌊(N n : ℝ) * min (s : ℝ) (t : ℝ)⌋₊ <;> simp [hm, mul_div_assoc]]
    exact tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_finsetSum Finset.univ fun t _ ↦
      tendsto_const_nhds.mul (hincr 0 (min (s : ℝ) (t : ℝ)) le_rfl
        (le_min s.1.2.1 t.1.2.1) (by rw [zero_add]; exact (min_le_left _ _).trans s.1.2.2))
  simp_rw [hchar]; convert tendsto_prod_besselJ_zero_of_lyapunov hd hlyap hC hL using 3
  simp only [L, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; push_cast; ring

private lemma norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  rw [show Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Finite-dimensional distribution convergence of `torusBrokenWalk` to
`planarWienerFDD (1 / 2)`. -/
theorem thm_wiener_fdd {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    (hincr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → s + h ≤ 1 →
      Tendsto (fun n ↦ lyapunovIncrementRatio (d n) 1 h s) atTop (𝓝 h))
    (J : Finset unitInterval) :
    Tendsto (fun n ↦
        (torusLaw (torusBrokenWalk (d n)) (continuous_torusBrokenWalk (d n)).measurable).map
          (ContinuousMap.evalFinset J))
      atTop (𝓝 (planarWienerFDD (1 / 2) J)) := by
  let Φ (n : ℕ) : UnitAddTorus (Fin (N n)) → J → ℂ := fun θ s ↦ torusScaledWalk (d n) (s : ℝ) θ
  have hΦc (n) : Continuous (Φ n) := continuous_pi fun s : J ↦ continuous_torusScaledWalk (d n) s
  let Ψ (n : ℕ) : UnitAddTorus (Fin (N n)) → J → ℂ :=
    ContinuousMap.evalFinset J ∘ torusBrokenWalk (d n)
  have hΨc (n) : Continuous (Ψ n) :=
    (ContinuousMap.continuous_evalFinset J).comp (continuous_torusBrokenWalk (d n))
  have htoLp_c : Continuous (toLp 2 : (J → ℂ) → WithLp 2 (J → ℂ)) := PiLp.continuous_toLp 2 _
  refine tendsto_of_tendsto_map_toLp (ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_)
  have hscaled_cf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
    (((ProbabilityMeasure.continuous_map_of_measurable htoLp_c htoLp_c.measurable).tendsto
      (planarWienerFDD (1 / 2) J)).comp (thm_wiener_fdd_scaledWalk d hd hlyap hincr J))) ξ
  let μB (n : ℕ) : ProbabilityMeasure (WithLp 2 (J → ℂ)) :=
    ((torusLaw (torusBrokenWalk (d n)) (continuous_torusBrokenWalk (d n)).measurable).map
      (ContinuousMap.evalFinset J)).map (toLp 2)
  let μS (n : ℕ) : ProbabilityMeasure (WithLp 2 (J → ℂ)) :=
    (torusLaw (Φ n) (hΦc n).measurable).map (toLp 2)
  have hdiff_zero : Tendsto (fun n ↦ charFun (μB n : Measure _) ξ -
      charFun (μS n : Measure _) ξ) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ ‖ξ‖ * √(J.card : ℝ) * (lyapunovRatio (d n) 2) ^ (1 / 4 : ℝ))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
        simpa using (tendsto_lyapunovRatio_rpow hlyap (p := 1 / 4) (by norm_num)).const_mul
          (‖ξ‖ * √(J.card : ℝ)))
    have hμB : (μB n : Measure (WithLp 2 (J → ℂ))) =
        (torusLaw (Ψ n) (hΨc n).measurable : Measure (J → ℂ)).map (toLp 2) := by
      change ((torusLaw (torusBrokenWalk (d n)) _ : Measure C(unitInterval, ℂ)).map
        (ContinuousMap.evalFinset J)).map (toLp 2) = _
      rw [coe_torusLaw, coe_torusLaw, Measure.map_map (ContinuousMap.measurable_evalFinset J)
        (continuous_torusBrokenWalk (d n)).measurable]
    rw [sub_zero, hμB, charFun_map_toLp_torusLaw (Ψ n) (hΨc n) ξ, show (μS n : Measure _) =
      (torusLaw (Φ n) (hΦc n).measurable : Measure (J → ℂ)).map (toLp 2) from rfl,
      charFun_map_toLp_torusLaw (Φ n) (hΦc n) ξ]
    have : IsProbabilityMeasure (torusHaarMeasure (N n)) :=
      isProbabilityMeasure_torusHaarMeasure (N n)
    have hint (f : UnitAddTorus (Fin (N n)) → J → ℂ) (hf : Continuous f) :
        Integrable (fun θ ↦ Complex.exp ((inner ℝ (toLp 2 (f θ)) ξ : ℝ) * Complex.I))
          (torusHaarMeasure (N n)) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (hint (Ψ n) (hΨc n)) (hint (Φ n) (hΦc n))]
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono ((hint (Ψ n) (hΨc n)).sub (hint (Φ n) (hΦc n))).norm
        (integrable_const (‖ξ‖ * √(J.card : ℝ) * (lyapunovRatio (d n) 2) ^ (1 / 4 : ℝ)))
        fun θ ↦ ?_).trans_eq (by simp)
    refine (norm_cexp_ofReal_mul_I_sub_le _ _).trans ?_
    rw [← Real.norm_eq_abs, ← inner_sub_left]
    refine (abs_real_inner_le_norm (toLp 2 (Ψ n θ) - toLp 2 (Φ n θ)) ξ).trans ?_
    rw [mul_comm _ ‖ξ‖, mul_assoc]; gcongr
    rw [show toLp 2 (Ψ n θ) - toLp 2 (Φ n θ) = toLp 2 (Ψ n θ - Φ n θ) from rfl, PiLp.norm_eq_of_L2]
    have hsum : ∑ s : J, ‖(toLp 2 (Ψ n θ - Φ n θ)).ofLp s‖ ^ 2 ≤
        (J.card : ℝ) * ((lyapunovRatio (d n) 2) ^ (1 / 4 : ℝ)) ^ 2 :=
      (Finset.sum_le_sum fun s _ ↦ pow_le_pow_left₀ (norm_nonneg _) (by
        simpa [ofLp_toLp, Pi.sub_apply, Ψ, Φ, ContinuousMap.evalFinset_apply] using
          norm_torusBrokenWalk_sub_torusScaledWalk_le_lyapunov (d n) θ s.1) 2).trans_eq (by simp)
    exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Real.rpow_nonneg (lyapunovRatio_nonneg (d n) 2) _)])
  have hsum := hdiff_zero.add hscaled_cf; rw [zero_add] at hsum
  exact hsum.congr fun n ↦ sub_add_cancel (charFun (μB n : Measure _) ξ) _

/-! ### Sub-Gaussian tightness and full functional convergence (`thm_wiener_functional`) -/

private lemma integral_fourier_haarAddCircle_clm (m : ℤ) (hm : m ≠ 0) (L : ℂ →L[ℝ] ℝ) :
    ∫ u : UnitAddCircle, L (fourier m u) ∂AddCircle.haarAddCircle = 0 := by
  rw [L.integral_comp_comm ((fourier m).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), integral_fourier_haarAddCircle m,
    ite_eq_right_iff.mpr fun h ↦ absurd h hm, map_zero]

private lemma iIndepFun_extend_zero {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin L → Ω → ℝ} (hX : iIndepFun X μ) :
    iIndepFun (fun r : ℕ ↦ if h : r < L then X ⟨r, h⟩ else fun _ ↦ 0) μ := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff] at hX ⊢; intro s f hf
  have hdich (r : ℕ) (hr : ¬ r < L) (hrs : r ∈ s) : f r = ∅ ∨ f r = Set.univ := by
    obtain ⟨B, -, hB⟩ := hf r hrs
    rw [← hB, show (if h : r < L then X ⟨r, h⟩ else fun _ : Ω ↦ (0 : ℝ)) = fun _ ↦ 0 by simp [hr]]
    by_cases h0 : (0 : ℝ) ∈ B <;> [right; left] <;> (ext ω; simp [h0])
  by_cases hex : ∃ r ∈ s, ¬ r < L ∧ f r = ∅
  · rcases hex with ⟨r, hrs, _, hfr⟩
    rw [show (⋂ i ∈ s, f i) = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun ω h ↦ by
        have := Set.mem_iInter₂.mp h r hrs; simp [hfr] at this,
      measure_empty, Finset.prod_eq_zero hrs (by simp [hfr])]
  · push Not at hex
    have huniv (r : ℕ) (hrs : r ∈ s) (hr : ¬ r < L) : f r = Set.univ :=
      (hdich r hr hrs).resolve_left (hex r hrs (Nat.not_lt.mp hr)).ne_empty
    let g : Fin L → Set Ω := fun i ↦ if (i : ℕ) ∈ s then f i else Set.univ
    have hg : ∀ i ∈ (Finset.univ : Finset (Fin L)),
        MeasurableSet[MeasurableSpace.comap (X i) inferInstance] (g i) := fun i _ ↦ by
      by_cases his : (i : ℕ) ∈ s
      · obtain ⟨B, hBm, hB⟩ := hf i his; exact ⟨B, hBm, by simpa [g, his, i.isLt] using hB⟩
      · simp [g, his]
    rw [show (⋂ r ∈ s, f r) = ⋂ i ∈ (Finset.univ : Finset (Fin L)), g i from by
        ext ω; simp only [Set.mem_iInter, Finset.mem_univ, true_implies]
        exact ⟨fun h i ↦ by by_cases his : (i : ℕ) ∈ s <;> simp [g, his, h], fun h r hrs ↦
          if hr : r < L then by simpa [g, hrs] using h ⟨r, hr⟩ else by simp [huniv r hrs hr]⟩,
      show (∏ r ∈ s, μ (f r)) = ∏ i ∈ (Finset.univ : Finset (Fin L)), μ (g i) from by
        rw [← Finset.prod_subset (Finset.filter_subset (· < L) s) fun r hrs hn ↦ by
              simp only [Finset.mem_filter, not_and] at hn; simp [huniv r hrs (hn hrs)],
          ← Finset.prod_subset (Finset.filter_subset (fun i : Fin L ↦ (i : ℕ) ∈ s) Finset.univ)
            fun i _ hn ↦ by simp_all [g]]
        exact Finset.prod_bij (fun r hr ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩)
          (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).1⟩)
          (fun _ _ _ _ h ↦ congrArg Fin.val h)
          (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩,
            Fin.ext rfl⟩) (fun r hr ↦ by simp [g, (Finset.mem_filter.mp hr).1]),
      hX Finset.univ hg]

private lemma measure_max_coord_sum_Ico_ge_le {N a L : ℕ} (haL : a + L ≤ N) (d : Fin N → ℝ)
    (coord : ℂ →L[ℝ] ℝ) (hnorm : ∀ z : ℂ, |coord z| ≤ ‖z‖)
    {η v : ℝ} (hη : 0 < η) (hv0 : 0 < v)
    (hv : (∑ r : Fin L, (d ⟨a + r.1, by omega⟩ / walkScale d) ^ 2) ≤ v)
    (hv_le : v ≤ (η / 12) ^ 2 / 8) :
    (torusHaarMeasure N)
      {θ | ∃ k ≤ L, η / 12 ≤ |coord (∑ i ∈ Finset.Ico a (a + k), torusStep d θ i)|} ≤
      ENNReal.ofReal (4 * Real.exp (-(η / 24) ^ 2 / (2 * v))) := by
  have : IsProbabilityMeasure (torusHaarMeasure N) := isProbabilityMeasure_torusHaarMeasure N
  let μ := torusHaarMeasure N; let idx : Fin L → Fin N := fun r ↦ ⟨a + r.1, by omega⟩
  have hidx : Function.Injective idx := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [idx] at this; omega)
  let c (r : Fin L) : ℝ := d (idx r) / walkScale d
  let U : ℕ → UnitAddTorus (Fin N) → ℝ := fun r ↦
    if h : r < L then fun θ ↦ c ⟨r, h⟩ * coord (fourier (-1 : ℤ) (θ (idx ⟨r, h⟩))) else fun _ ↦ 0
  have hstep (k : ℕ) (hk : k ≤ L) (θ : UnitAddTorus (Fin N)) :
      coord (∑ i ∈ Finset.Ico a (a + k), torusStep d θ i) = ∑ r ∈ Finset.range k, U r θ := by
    rw [map_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrL : r < L := (Finset.mem_range.mp hr).trans_le hk; have har : a + r < N := by omega
    simp only [U, hrL, ↓reduceDIte, c, idx, torusStep_lt d θ har]
    rw [show ((walkScale d)⁻¹ : ℂ) * (d ⟨a + r, har⟩ : ℂ) =
      ((d ⟨a + r, har⟩ / walkScale d : ℝ) : ℂ) by push_cast; ring,
      ← Complex.real_smul, map_smul, smul_eq_mul]
  have hpi : iIndepFun (fun (i : Fin N) (θ : UnitAddTorus (Fin N)) ↦ θ i) (torusHaarMeasure N) :=
    torusHaarMeasure_def N ▸ iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hU_ind : iIndepFun U μ := iIndepFun_extend_zero ((hpi.precomp hidx).comp
    (fun r u ↦ c r * coord (fourier (-1 : ℤ) u)) (fun _ ↦ by fun_prop))
  have hU_m (r : ℕ) : Measurable (U r) := by dsimp only [U]; split_ifs <;> fun_prop
  have hU_abs (r : Fin L) (θ : UnitAddTorus (Fin N)) :
      |c r * coord (fourier (-1 : ℤ) (θ (idx r)))| ≤ |c r| :=
    (abs_mul _ _).trans_le <| mul_le_of_le_one_right (abs_nonneg _)
      ((hnorm _).trans (by rw [fourier_apply, Circle.norm_coe]))
  have hU_mean (r : ℕ) : ∫ θ, U r θ ∂μ = 0 := by
    dsimp only [U]; split_ifs with h
    · have hmp : MeasurePreserving (Function.eval (idx ⟨r, h⟩)) (torusHaarMeasure N)
          (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
        torusHaarMeasure_def N ▸ measurePreserving_eval _ _
      have heval : ∫ θ, coord (fourier (-1 : ℤ) (θ (idx ⟨r, h⟩))) ∂μ = 0 := by
        have heq : ∫ θ, coord (fourier (-1 : ℤ) (θ (idx ⟨r, h⟩))) ∂μ =
            ∫ u : UnitAddCircle, coord (fourier (-1 : ℤ) u) ∂AddCircle.haarAddCircle := by
          rw [← hmp.map_eq]
          exact (integral_map (f := fun u : UnitAddCircle ↦ coord (fourier (-1 : ℤ) u))
            hmp.measurable.aemeasurable
            (coord.continuous.comp (fourier (-1 : ℤ)).continuous).aestronglyMeasurable).symm
        rw [heq, integral_fourier_haarAddCircle_clm (-1) (by omega) coord]
      rw [integral_const_mul, heval, mul_zero]
    · simp
  let cv (r : ℕ) : ℝ≥0 := if h : r < L then Real.toNNReal (c ⟨r, h⟩ ^ 2) else 0
  have hU_subG (r : ℕ) : HasSubgaussianMGF (U r) (cv r) μ := by
    by_cases h : r < L
    · have hb : ∀ᵐ θ ∂μ, U r θ ∈ Set.Icc (-|c ⟨r, h⟩|) |c ⟨r, h⟩| :=
        Eventually.of_forall fun θ ↦ abs_le.mp (by
          dsimp only [U]; simp only [h, ↓reduceDIte]; exact hU_abs ⟨r, h⟩ θ)
      convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hU_m r).aemeasurable hb (hU_mean r)
        using 1
      apply NNReal.eq
      simp only [cv, h, ↓reduceDIte, Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow,
        NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add, ← two_mul]
      rw [abs_of_nonneg (mul_nonneg zero_le_two (abs_nonneg _)),
        mul_div_cancel_left₀ _ two_ne_zero, sq_abs]
    · simp [U, cv, h]
  have hsum_cv_real : ∑ r ∈ Finset.range L, (cv r : ℝ) ≤ v := by
    have h1 : ∑ r ∈ Finset.range L, (cv r : ℝ) =
        ∑ r ∈ Finset.range L, (if h : r < L then c ⟨r, h⟩ ^ 2 else 0) :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hlt : r < L := Finset.mem_range.mp hr
        simp [cv, hlt, sq_nonneg]
    have h2 : ∑ r ∈ Finset.range L, (if h : r < L then c ⟨r, h⟩ ^ 2 else 0) =
        ∑ r : Fin L, (d ⟨a + r.1, by omega⟩ / walkScale d) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt, c, idx]
    exact (h1.trans h2).le.trans hv
  have hsum_cv : ((∑ r ∈ Finset.range L, cv r : ℝ≥0) : ℝ) ≤ v := by
    rwa [NNReal.coe_sum]
  have hU_var (r : ℕ) : Var[U r; μ] ≤ (cv r : ℝ) := by
    rw [variance_eq_sub ((hU_subG r).memLp 2), hU_mean r, zero_pow two_ne_zero, sub_zero]
    refine (integral_mono ((hU_subG r).memLp 2).integrable_sq (integrable_const (cv r : ℝ))
      fun θ ↦ ?_).trans_eq (by simp)
    dsimp only [Pi.pow_apply, U, cv]; split_ifs with h
    · rw [Real.coe_toNNReal _ (sq_nonneg _)]
      exact sq_le_sq.mpr (hU_abs ⟨r, h⟩ θ)
    · simp
  have hott := measure_exists_le_abs_sum_ge_le_two_mul_of_variance hU_ind
    (fun r _ ↦ (hU_subG r).memLp 2) (fun r _ ↦ hU_mean r) (by positivity : 0 < η / 12)
    ((Finset.sum_le_sum fun r _ ↦ hU_var r).trans (hsum_cv_real.trans hv_le))
  rw [show (η / 12) / 2 = η / 24 by ring] at hott
  let S : UnitAddTorus (Fin N) → ℝ := fun θ ↦ ∑ r ∈ Finset.range L, U r θ
  have hS_subG : HasSubgaussianMGF S (∑ r ∈ Finset.range L, cv r) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hU_ind fun r _ ↦ hU_subG r
  have hS_subG_v : HasSubgaussianMGF S (Real.toNNReal v) μ :=
    ⟨hS_subG.integrable_exp_mul, fun t ↦ (hS_subG.mgf_le t).trans <| Real.exp_le_exp.mpr <| by
      rw [Real.coe_toNNReal v hv0.le]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsum_cv (sq_nonneg t)) zero_le_two⟩
  have htail : μ.real {θ | η / 24 ≤ |S θ|} ≤ 2 * Real.exp (-(η / 24) ^ 2 / (2 * v)) := by
    have hunion : {θ | η / 24 ≤ |S θ|} ⊆ {θ | η / 24 ≤ S θ} ∪ {θ | η / 24 ≤ -S θ} :=
      fun θ (hθ : η / 24 ≤ |S θ|) ↦ by
        rcases le_abs.mp hθ with h1 | h2 <;> [exact Or.inl h1; exact Or.inr h2]
    have hpos := hS_subG_v.measure_ge_le (by positivity : 0 ≤ η / 24)
    have hneg := hS_subG_v.neg.measure_ge_le (by positivity : 0 ≤ η / 24)
    rw [Real.coe_toNNReal v hv0.le] at hpos hneg
    exact ((measureReal_mono hunion (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)).trans ((add_le_add hpos hneg).trans_eq (by ring))
  rw [show {θ | ∃ k ≤ L, η / 12 ≤ |coord (∑ i ∈ Finset.Ico a (a + k), torusStep d θ i)|} =
      {θ | ∃ k ≤ L, η / 12 ≤ |∑ r ∈ Finset.range k, U r θ|} from by
    ext θ; exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hstep k hk θ]]
  have h2 : μ {θ | η / 24 ≤ |S θ|} ≤ ENNReal.ofReal (2 * Real.exp (-(η / 24) ^ 2 / (2 * v))) := by
    rw [← MeasureTheory.ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal htail
  exact hott.trans ((by gcongr : 2 * μ _ ≤ 2 * ENNReal.ofReal _).trans_eq (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring))

private lemma exists_pos_measure_modulusOfContinuity_le
    {T E : Type*} [PseudoMetricSpace T] [CompactSpace T] [PseudoMetricSpace E]
    (μ : Measure C(T, E)) [IsFiniteMeasure μ] {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ > 0, μ {γ : C(T, E) | η ≤ γ.modulusOfContinuity δ} ≤ ε := by
  let s : ℕ → Set C(T, E) := fun k ↦ {γ | η ≤ γ.modulusOfContinuity (1 / (k + 1 : ℝ))}
  have hs_inter : ⋂ k : ℕ, s k = ∅ := by
    ext γ; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, s,
      Set.mem_ofPred_eq, not_le]
    exact ((γ.tendsto_modulusOfContinuity_nhdsWithin_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun _ ↦ Set.mem_Ioi.mpr
          (by positivity)))).eventually (gt_mem_nhds hη)).exists
  have hlim := tendsto_measure_iInter_atTop (s := s)
    (fun k ↦ (measurableSet_le measurable_const
      (ContinuousMap.measurable_modulusOfContinuity _)).nullMeasurableSet)
    (fun _ _ hk _ hγ ↦ hγ.trans <| ContinuousMap.modulusOfContinuity_mono _
      (one_div_le_one_div_of_le (by positivity) (by gcongr))) ⟨0, measure_ne_top μ _⟩
  rw [hs_inter, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds (pos_iff_ne_zero.mpr hε))).exists
  exact ⟨1 / (k + 1 : ℝ), by positivity, le_of_lt hk⟩

private lemma sum_torusStep_sq_le {N m : ℕ} (d : Fin N → ℝ) (j : Fin m) (_hm : 1 ≤ m)
    (hgrid : lyapunovIncrementRatio d 1 (1 / (m : ℝ)) ((j : ℝ) / m) +
      (lyapunovRatio d 2) ^ (1 / 2 : ℝ) ≤ 2 / (m : ℝ)) :
    let a := ⌊(j : ℝ) * (N : ℝ) / m⌋₊
    let b := min N (⌊((j : ℝ) + 1) * (N : ℝ) / m⌋₊ + 1)
    (∑ r : Fin (b - a), (d ⟨a + r.1, by have := r.isLt; omega⟩ / walkScale d) ^ 2) ≤
      2 / (m : ℝ) := by
  intro a b; set L := b - a; set b' := ⌊(N : ℝ) * ((j : ℝ) / m + 1 / (m : ℝ))⌋₊
  let s₀ : Finset (Fin L) := Finset.univ.filter fun r ↦ a + r.1 < b'
  let g : Fin L → Fin N := fun r ↦ ⟨a + r.1, by have := r.isLt; omega⟩
  let f : Fin N → ℝ := fun k ↦ d k ^ 2 / ∑ q, d q ^ 2
  have hg_inj : Set.InjOn g s₀ := fun _ _ _ _ heq ↦
    Fin.ext (by have := congrArg Fin.val heq; dsimp [g] at this; omega)
  have hsum_range : (∑ r : Fin L, f (g r)) ≤ lyapunovIncrementRatio d 1 (1 / (m : ℝ)) ((j : ℝ) / m)
      + (lyapunovRatio d 2) ^ (1 / 2 : ℝ) := by
    rw [← Finset.sum_add_sum_compl s₀]; refine add_le_add ?_ ?_
    · rw [lyapunovIncrementRatio_def, Real.rpow_one, Finset.sum_div]
      simp_rw [Real.rpow_one, ite_div, zero_div]
      have ha_eq : a = ⌊(N : ℝ) * ((j : ℝ) / m)⌋₊ := by dsimp [a]; congr 1; ring
      rw [← Finset.sum_image (f := f) hg_inj, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      rintro k hk; rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      simp only [s₀, g, Finset.mem_filter, Finset.mem_univ, true_and, ← ha_eq] at hr ⊢
      exact ⟨Nat.le_add_right a r.1, hr⟩
    · have hcard : s₀ᶜ.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h₁ r₂ h₂ ↦ by
        simp only [s₀, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          at h₁ h₂
        have hb1 : b ≤ b' + 1 := (Nat.min_le_right _ _).trans_eq (by congr 2; ring)
        have := r₁.isLt; have := r₂.isLt; exact Fin.ext (by omega)
      refine (Finset.sum_le_sum fun r _ ↦ by
        simpa [one_div, f] using max_sq_div_sum_sq_le_lyapunovRatio d two_pos (g r)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (s₀ᶜ.card : ℝ) ≤ 1)
        (Real.rpow_nonneg (lyapunovRatio_nonneg d 2) _)).trans_eq (by rw [one_mul, one_div])
  have heq : (∑ r : Fin L, (d ⟨a + r.1, by have := r.isLt; omega⟩ / walkScale d) ^ 2) =
      ∑ r : Fin L, f (g r) := Finset.sum_congr rfl fun r _ ↦ by simp [f, g, div_pow, walkScale_sq]
  exact heq.trans_le (hsum_range.trans hgrid)

/-- Tightness in `C(unitInterval, ℂ)` of the sequence of broken-line torus walk laws. -/
theorem isTightMeasureSet_torusBrokenWalk {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    (hincr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → s + h ≤ 1 →
      Tendsto (fun n ↦ lyapunovIncrementRatio (d n) 1 h s) atTop (𝓝 h)) :
    IsTightMeasureSet (Set.range fun n ↦
      (torusLaw (torusBrokenWalk (d n)) (continuous_torusBrokenWalk (d n)).measurable :
        Measure C(unitInterval, ℂ))) := by
  let ν (n : ℕ) : Measure C(unitInterval, ℂ) :=
    torusLaw (torusBrokenWalk (d n)) (continuous_torusBrokenWalk (d n)).measurable
  rw [MeasureTheory.isTightMeasureSet_continuousMap_unitInterval_iff_eval_zero_and_modulus]
  refine ⟨isTightMeasureSet_singleton (μ := Measure.dirac (0 : ℂ)).subset ?_, fun η hη ε hε ↦ ?_⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; dsimp only
    have : IsProbabilityMeasure (torusHaarMeasure (N n)) := isProbabilityMeasure_torusHaarMeasure _
    rw [Set.mem_singleton_iff, coe_torusLaw, Measure.map_map (ContinuousMap.measurable_eval 0)
        (continuous_torusBrokenWalk (d n)).measurable,
      show ((fun γ : C(unitInterval, ℂ) ↦ γ 0) ∘ torusBrokenWalk (d n)) = fun _ ↦ (0 : ℂ) from
        funext fun θ ↦ torusBrokenWalk_apply_zero (d n) θ,
      Measure.map_const, measure_univ, one_smul]
  · by_cases htop : ε = ⊤
    · subst htop; exact ⟨1, zero_lt_one, by rintro _ ⟨n, rfl⟩; exact le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have hexp_bound (x : ℝ) (hx : 0 < x) : Real.exp (-x) ≤ 2 / x ^ 2 := by
      have h2 := Real.sum_le_exp_of_nonneg hx.le 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        div_one, pow_zero, zero_add, pow_one] at h2
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (sq_pos_of_pos hx)]
      nlinarith [sq_nonneg x]
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max (16 / (η / 12) ^ 2) (256 / (ε.toReal * (η / 24) ^ 4)))
    let m : ℕ := m₀ + 1; have hm : 1 ≤ m := Nat.succ_pos m₀
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm_gt : max (16 / (η / 12) ^ 2) (256 / (ε.toReal * (η / 24) ^ 4)) < (m : ℝ) :=
      hm₀.trans (by exact_mod_cast Nat.lt_succ_self m₀)
    have hm_var : 2 / (m : ℝ) ≤ (η / 12) ^ 2 / 8 := by
      have h1 : 16 / (η / 12) ^ 2 < m := (le_max_left _ _).trans_lt hm_gt
      rw [div_lt_iff₀ (by positivity)] at h1; rw [div_le_div_iff₀ hm_pos (by positivity)]; linarith
    have hm_tail : 8 * Real.exp (-(η / 24) ^ 2 / (2 * (2 / (m : ℝ)))) ≤ ε.toReal / (m : ℝ) := by
      have h2 : 256 / (ε.toReal * (η / 24) ^ 4) < m := (le_max_right _ _).trans_lt hm_gt
      rw [div_lt_iff₀ (by positivity)] at h2
      have harg : -(η / 24) ^ 2 / (2 * (2 / (m : ℝ))) = -((m : ℝ) * (η / 24) ^ 2 / 4) := by
        field_simp; ring
      rw [harg]
      refine (mul_le_mul_of_nonneg_left (hexp_bound ((m : ℝ) * (η / 24) ^ 2 / 4) (by positivity))
        (by norm_num)).trans ?_
      rw [show 8 * (2 / ((m : ℝ) * (η / 24) ^ 2 / 4) ^ 2) =
        256 / ((m : ℝ) ^ 2 * (η / 24) ^ 4) by field_simp; ring,
        div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith
    have hR2_sqrt := tendsto_lyapunovRatio_rpow hlyap (p := 1 / 2) (by norm_num)
    have hm_le_N : ∀ᶠ n in atTop, m ≤ N n := by
      filter_upwards [hR2_sqrt.eventually (gt_mem_nhds (by positivity : 0 < 1 / (m : ℝ)))] with n hn
      have hsum1 : (∑ j : Fin (N n), d n j ^ 2 / ∑ i : Fin (N n), d n i ^ 2) = 1 := by
        rw [← Finset.sum_div, div_self (hd n).ne']
      have hsum_le : 1 ≤ (N n : ℝ) * (lyapunovRatio (d n) 2) ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← hsum1]
        exact (Finset.sum_le_sum fun j _ ↦ by
          simpa [one_div] using max_sq_div_sum_sq_le_lyapunovRatio (d n) two_pos j).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div])
      exact Nat.cast_le.mp <| le_of_not_gt fun hle ↦ by
        have hmul := (mul_le_mul_of_nonneg_right hle.le
          (Real.rpow_nonneg (lyapunovRatio_nonneg (d n) 2) _)).trans_lt
          (mul_lt_mul_of_pos_left hn hm_pos)
        rw [mul_one_div_cancel hm_pos.ne'] at hmul; linarith
    have hgrid_ev : ∀ j : Fin m, ∀ᶠ n in atTop,
        lyapunovIncrementRatio (d n) 1 (1 / (m : ℝ)) ((j : ℝ) / m) +
          (lyapunovRatio (d n) 2) ^ (1 / 2 : ℝ) ≤ 2 / (m : ℝ) := fun j ↦ by
      have hj_le : (j : ℝ) / m + 1 / (m : ℝ) ≤ 1 := by
        rw [← add_div, div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt j.isLt
      have hlim := (hincr ((j : ℝ) / m) (1 / (m : ℝ)) (by positivity) (by positivity) hj_le).add
        hR2_sqrt
      rw [add_zero] at hlim
      exact hlim.eventually ((gt_mem_nhds
        (show 1 / (m : ℝ) < 2 / (m : ℝ) by gcongr; norm_num)).mono fun _ h ↦ h.le)
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp (hm_le_N.and (Filter.eventually_all.mpr hgrid_ev))
    have htail_large {n : ℕ} (hn : N₀ ≤ n) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδm : δ ≤ 1 / (m : ℝ)) :
        ν n {γ | η ≤ γ.modulusOfContinuity δ} ≤ ε := by
      have hmn : m ≤ N n := (hN₀ n hn).1
      let μ := torusHaarMeasure (N n); have : IsProbabilityMeasure μ :=
        isProbabilityMeasure_torusHaarMeasure (N n)
      let a (j : Fin m) := ⌊(j : ℝ) * (N n : ℝ) / m⌋₊
      let b (j : Fin m) := min (N n) (⌊((j : ℝ) + 1) * (N n : ℝ) / m⌋₊ + 1)
      let B (j : Fin m) := {θ : UnitAddTorus (Fin (N n)) |
        ∃ k ≤ b j - a j, η / 6 ≤ ‖∑ i ∈ Finset.Ico (a j) (a j + k), torusStep (d n) θ i‖}
      rw [show ν n = (torusHaarMeasure (N n)).map (torusBrokenWalk (d n)) from coe_torusLaw _ _,
        Measure.map_apply (continuous_torusBrokenWalk (d n)).measurable
          (measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity δ))]
      have hsub : torusBrokenWalk (d n) ⁻¹' {γ | η ≤ γ.modulusOfContinuity δ} ⊆ ⋃ j, B j :=
        fun θ hθ ↦ by
        rcases Set.mem_iUnion.mp
          (ContinuousMap.setOf_modulusOfContinuity_ge_subset_iUnion_unitInterval hm hδ₀ hδm η hθ)
          with ⟨j, t, ⟨ht₁, ht₂⟩, hdist⟩
        obtain ⟨k, hk_le, hk_dist⟩ := exists_le_sub_dist_brokenLine_le_two_mul_norm_sum_Ico hm hmn
          j.isLt (torusStep (d n) θ) (unitInterval.div_mem (Nat.cast_nonneg j)
            (Nat.cast_nonneg m) (Nat.cast_le.mpr j.isLt.le)) ht₁ ht₂
        rw [← torusBrokenWalk_eq_brokenLine] at hk_dist
        exact Set.mem_iUnion.mpr ⟨j, k, hk_le, by linarith [hdist.trans hk_dist]⟩
      have hcell (j : Fin m) : μ (B j) ≤ ENNReal.ofReal (ε.toReal / (m : ℝ)) := by
        have haN : a j ≤ N n := Nat.floor_le_of_le <| (div_le_iff₀ hm_pos).mpr (by
          nlinarith [show (j : ℝ) ≤ m from Nat.cast_le.mpr j.isLt.le,
            Nat.cast_nonneg (α := ℝ) (N n)])
        have hab : a j ≤ ⌊((j : ℝ) + 1) * (N n : ℝ) / m⌋₊ + 1 :=
          (Nat.floor_mono (div_le_div_of_nonneg_right
            (by nlinarith [Nat.cast_nonneg (α := ℝ) (N n)]) hm_pos.le)).trans (Nat.le_succ _)
        have haL : a j + (b j - a j) ≤ N n := by
          rw [Nat.add_sub_of_le (le_min haN hab)]; exact Nat.min_le_left _ _
        have hsum_c := sum_torusStep_sq_le (d n) j hm ((hN₀ n hn).2 j)
        let E (c : ℂ →L[ℝ] ℝ) := {θ : UnitAddTorus (Fin (N n)) |
          ∃ k ≤ b j - a j, η / 12 ≤ |c (∑ i ∈ Finset.Ico (a j) (a j + k), torusStep (d n) θ i)|}
        have hsplit : B j ⊆ E Complex.reCLM ∪ E Complex.imCLM := by
          rintro θ ⟨k, hk, hnorm⟩; set z := ∑ i ∈ Finset.Ico (a j) (a j + k), torusStep (d n) θ i
          have hle : ‖z‖ ≤ |z.re| + |z.im| := by
            conv_lhs => rw [← Complex.re_add_im z]
            exact (norm_add_le _ _).trans_eq (by simp [Real.norm_eq_abs])
          by_contra hnot
          simp only [E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le,
            Complex.reCLM_apply, Complex.imCLM_apply] at hnot
          linarith [hnot.1 k hk, hnot.2 k hk]
        calc μ (B j) ≤ μ (E Complex.reCLM) + μ (E Complex.imCLM) :=
              (measure_mono hsplit).trans (measure_union_le _ _)
          _ ≤ ENNReal.ofReal (4 * Real.exp (-(η / 24) ^ 2 / (2 * (2 / (m : ℝ))))) +
                ENNReal.ofReal (4 * Real.exp (-(η / 24) ^ 2 / (2 * (2 / (m : ℝ))))) := add_le_add
              (measure_max_coord_sum_Ico_ge_le haL (d n) Complex.reCLM
                (fun z ↦ by simpa using Complex.abs_re_le_norm z) hη (by positivity) hsum_c hm_var)
              (measure_max_coord_sum_Ico_ge_le haL (d n) Complex.imCLM
                (fun z ↦ by simpa using Complex.abs_im_le_norm z) hη (by positivity) hsum_c hm_var)
          _ = ENNReal.ofReal (8 * Real.exp (-(η / 24) ^ 2 / (2 * (2 / (m : ℝ))))) := by
              rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
          _ ≤ ENNReal.ofReal (ε.toReal / (m : ℝ)) := ENNReal.ofReal_le_ofReal hm_tail
      exact ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _)).trans <|
        (Finset.sum_le_sum fun j _ ↦ hcell j).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
            mul_div_cancel₀ _ hm_pos.ne', ENNReal.ofReal_toReal htop])
    choose δ_seq hδ_pos hδ_le using fun n : ℕ ↦
      exists_pos_measure_modulusOfContinuity_le (ν n) hη hε.ne'
    let S : Finset ℝ := insert (1 / (m : ℝ)) ((Finset.range N₀).image δ_seq)
    let δ₀ := S.min' (Finset.insert_nonempty _ _)
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr_im
      · positivity
      · rcases Finset.mem_image.mp hr_im with ⟨n, -, rfl⟩; exact hδ_pos n
    refine ⟨δ₀, hδ₀_pos, ?_⟩
    rintro _ ⟨n, rfl⟩; rcases lt_or_ge n N₀ with hn_lt | hn_ge
    · refine (measure_mono ?_).trans (hδ_le n)
      intro γ (hγ : η ≤ γ.modulusOfContinuity δ₀)
      exact hγ.trans (γ.modulusOfContinuity_mono (S.min'_le _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn_lt)))))
    · exact htail_large hn_ge hδ₀_pos.le (S.min'_le _ (Finset.mem_insert_self _ _))

/-- Functional convergence to planar Brownian motion: if the weights `d n` have positive total
squared mass, satisfy the Lyapunov condition for some `q > 1`, and satisfy the increment-variance
limit `R_1^N(h, s) → h`, then the torus broken-line path laws `torusLaw (torusBrokenWalk (d n))`
converge weakly in `ProbabilityMeasure C(unitInterval, ℂ)` to `planarWienerMeasure (1 / 2)`. -/
theorem thm_wiener_functional {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    (hincr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → s + h ≤ 1 →
      Tendsto (fun n ↦ lyapunovIncrementRatio (d n) 1 h s) atTop (𝓝 h)) :
    Tendsto
      (fun n ↦ torusLaw (torusBrokenWalk (d n)) (continuous_torusBrokenWalk (d n)).measurable)
      atTop (𝓝 (planarWienerMeasure (1 / 2))) := by
  rw [ProbabilityMeasure.tendsto_continuousMap_iff_isTightMeasureSet_and_forall_finset]
  refine ⟨isTightMeasureSet_torusBrokenWalk d hd hlyap hincr, fun J ↦ ?_⟩
  have htarget : (planarWienerMeasure (1 / 2)).map (ContinuousMap.evalFinset J) =
      planarWienerFDD (1 / 2) J :=
    ProbabilityMeasure.toMeasure_injective (map_evalFinset_planarWienerMeasure (1 / 2) J)
  rw [htarget]; exact thm_wiener_fdd d hd hlyap hincr J

private lemma map_smul_sqrt_two_planarWienerMeasure :
    (planarWienerMeasure (1 / 2)).map (fun γ : C(unitInterval, ℂ) ↦ (Real.sqrt 2 : ℝ) • γ) =
      planarWienerMeasure 1 := by
  let sc : C(unitInterval, ℂ) → C(unitInterval, ℂ) := fun γ ↦ (Real.sqrt 2 : ℝ) • γ
  have hsc_c : Continuous sc := continuous_const_smul (Real.sqrt 2 : ℝ)
  rw [ProbabilityMeasure.eq_iff_forall_finset_map_evalFinset_eq]; intro J
  refine ProbabilityMeasure.toMeasure_injective ?_
  change (((planarWienerMeasure (1 / 2) : Measure C(unitInterval, ℂ)).map sc).map
      (ContinuousMap.evalFinset J)) =
    (planarWienerMeasure 1 : Measure C(unitInterval, ℂ)).map (ContinuousMap.evalFinset J)
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset J) hsc_c.measurable,
    map_evalFinset_planarWienerMeasure 1 J,
    show ContinuousMap.evalFinset J ∘ sc =
        (fun y : J → ℂ ↦ (Real.sqrt 2 : ℝ) • y) ∘ ContinuousMap.evalFinset J from
      funext fun _ ↦ by ext s; simp [ContinuousMap.evalFinset_apply, sc],
    ← Measure.map_map (continuous_const_smul _).measurable (ContinuousMap.measurable_evalFinset J),
    map_evalFinset_planarWienerMeasure (1 / 2) J]
  have htoLp := PiLp.continuous_toLp 2 (fun _ : J ↦ ℂ)
  have hofLp := PiLp.continuous_ofLp 2 (fun _ : J ↦ ℂ)
  suffices h : ((planarWienerFDD (1 / 2) J : Measure (J → ℂ)).map
      (fun y : J → ℂ ↦ (Real.sqrt 2 : ℝ) • y)).map (toLp 2) =
      (planarWienerFDD 1 J : Measure (J → ℂ)).map (toLp 2) by
    have h2 := congrArg (Measure.map (ofLp (p := 2) (V := J → ℂ))) h
    rwa [Measure.map_map hofLp.measurable htoLp.measurable,
      Measure.map_map hofLp.measurable htoLp.measurable,
      show ofLp ∘ (toLp 2 : (J → ℂ) → WithLp 2 (J → ℂ)) = id from rfl,
      Measure.map_id, Measure.map_id] at h2
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [Measure.map_map htoLp.measurable (continuous_const_smul _).measurable,
    show (toLp 2 : (J → ℂ) → WithLp 2 (J → ℂ)) ∘ (fun y : J → ℂ ↦ (Real.sqrt 2 : ℝ) • y) =
      (fun z : WithLp 2 (J → ℂ) ↦ (Real.sqrt 2 : ℝ) • z) ∘ (toLp 2) from rfl,
    ← Measure.map_map (continuous_const_smul _).measurable htoLp.measurable,
    charFun_map_smul, charFun_map_toLp_planarWienerFDD, charFun_map_toLp_planarWienerFDD]
  congr 1
  have hsum : ∑ s : J, ∑ t : J,
      inner ℝ (((Real.sqrt 2 : ℝ) • ξ).ofLp s) (((Real.sqrt 2 : ℝ) • ξ).ofLp t) *
        min (s : ℝ) (t : ℝ) =
      2 * ∑ s : J, ∑ t : J, inner ℝ (ξ.ofLp s) (ξ.ofLp t) * min (s : ℝ) (t : ℝ) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [PiLp.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, ← sq, Real.sq_sqrt zero_le_two]; ring
  rw [hsum]; push_cast; ring

/-- Standard-variance functional convergence under the time normalization `s = 2 s'`: rescaling
`torusBrokenWalk` by `√2` yields weak convergence to `planarWienerMeasure 1`. -/
theorem thm_wiener_functional_standard {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    (hincr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → s + h ≤ 1 →
      Tendsto (fun n ↦ lyapunovIncrementRatio (d n) 1 h s) atTop (𝓝 h)) :
    Tendsto (fun n ↦ torusLaw (fun θ ↦ (Real.sqrt 2 : ℝ) • torusBrokenWalk (d n) θ)
        ((continuous_const_smul (Real.sqrt 2 : ℝ)).comp
          (continuous_torusBrokenWalk (d n))).measurable)
      atTop (𝓝 (planarWienerMeasure 1)) := by
  let sc : C(unitInterval, ℂ) → C(unitInterval, ℂ) := fun γ ↦ (Real.sqrt 2 : ℝ) • γ
  have hsc_c : Continuous sc := continuous_const_smul (Real.sqrt 2 : ℝ)
  have hpush := ((ProbabilityMeasure.continuous_map_of_measurable hsc_c hsc_c.measurable).tendsto
    (planarWienerMeasure (1 / 2))).comp (thm_wiener_functional d hd hlyap hincr)
  rw [map_smul_sqrt_two_planarWienerMeasure] at hpush
  refine hpush.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (torusLaw (torusBrokenWalk (d n)) (continuous_torusBrokenWalk (d n)).measurable :
      Measure C(unitInterval, ℂ)).map sc = _
  rw [coe_torusLaw, coe_torusLaw,
    Measure.map_map hsc_c.measurable (continuous_torusBrokenWalk (d n)).measurable]; rfl

/-- Combined Kronecker–Weyl and functional planar Brownian convergence: for `ℚ`-linearly
independent eigenenergies `E n`, finite-time empirical path distributions along `torusFlow (E n)`
converge weakly to the torus laws `torusLaw (torusBrokenWalk (d n))` as the time horizon
`τ k → ∞`, and the torus laws converge weakly in `ProbabilityMeasure C(unitInterval, ℂ)` to
`planarWienerMeasure (1 / 2)` (and to `planarWienerMeasure 1` under `√2` variance rescaling). -/
theorem thm_wiener_of_linearIndependent {N : ℕ → ℕ} (d E : ∀ n, Fin (N n) → ℝ)
    (hE : ∀ n, LinearIndependent ℚ (E n)) (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    (hincr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → s + h ≤ 1 →
      Tendsto (fun n ↦ lyapunovIncrementRatio (d n) 1 h s) atTop (𝓝 h)) :
    (∀ (n : ℕ) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto (fun k ↦ timeWindowLaw (torusBrokenWalk (d n) ∘ torusFlow (E n))
          ((continuous_torusBrokenWalk (d n)).comp (continuous_torusFlow (E n))).measurable
          (hτ_pos k))
        atTop (𝓝 (torusLaw (torusBrokenWalk (d n))
          (continuous_torusBrokenWalk (d n)).measurable))) ∧
    (∀ (n : ℕ) (J : Finset unitInterval) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k),
      Tendsto τ atTop atTop →
      Tendsto (fun k ↦ timeWindowLaw (fun t (s : J) ↦ scaledWalk (d n) (E n) (s : ℝ) t)
          ((continuous_pi fun s : J ↦
            ((continuous_torusScaledWalk (d n) (s : ℝ)).comp
              (continuous_torusFlow (E n))).congr fun t ↦
              torusScaledWalk_torusFlow (d n) (E n) (s : ℝ) t).measurable)
          (hτ_pos k))
        atTop (𝓝 (torusLaw (fun θ (s : J) ↦ torusScaledWalk (d n) (s : ℝ) θ)
          (continuous_pi fun s : J ↦ continuous_torusScaledWalk (d n) (s : ℝ)).measurable))) ∧
    Tendsto
      (fun n ↦ torusLaw (torusBrokenWalk (d n)) (continuous_torusBrokenWalk (d n)).measurable)
      atTop (𝓝 (planarWienerMeasure (1 / 2))) ∧
    Tendsto (fun n ↦ torusLaw (fun θ ↦ (Real.sqrt 2 : ℝ) • torusBrokenWalk (d n) θ)
        ((continuous_const_smul (Real.sqrt 2 : ℝ)).comp
          (continuous_torusBrokenWalk (d n))).measurable)
      atTop (𝓝 (planarWienerMeasure 1)) := by
  refine ⟨fun n τ hτ_pos hτ_top ↦ tendsto_timeWindowLaw_torusLaw (hE n) (torusBrokenWalk (d n))
      (continuous_torusBrokenWalk (d n)) hτ_pos hτ_top, fun n J τ hτ_pos hτ_top ↦ ?_,
    thm_wiener_functional d hd hlyap hincr, thm_wiener_functional_standard d hd hlyap hincr⟩
  simpa only [show (fun θ (s : J) ↦ torusScaledWalk (d n) (s : ℝ) θ) ∘ torusFlow (E n) =
      fun t (s : J) ↦ scaledWalk (d n) (E n) (s : ℝ) t from
      funext₂ fun t s ↦ torusScaledWalk_torusFlow (d n) (E n) (s : ℝ) t] using
    tendsto_timeWindowLaw_torusLaw (hE n)
      (fun θ (s : J) ↦ torusScaledWalk (d n) (s : ℝ) θ)
      (continuous_pi fun s : J ↦ continuous_torusScaledWalk (d n) (s : ℝ)) hτ_pos hτ_top

end Papers.arxiv_2505_05199
