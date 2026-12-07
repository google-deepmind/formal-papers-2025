module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_05966.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.IdentDistrib

/-!
# Non-Vacuity and Separation Witnesses for Adam Sign-Descent Definitions (`arXiv:2507.05966v1`)

Concrete witnesses on `EuclideanSpace ℝ (Fin 2)` and the fair-coin probability space `Bool`
establishing joint inhabitation and strict hierarchy separation for the smoothness, variance, and
structural convergence predicates in `Papers.arxiv_2507_05966.Defs`.

## Main declarations

- `Papers.arxiv_2507_05966.exists_isGeneralizedPowerSmooth_nontrivial`
- `Papers.arxiv_2507_05966.exists_isPowerSmooth_not_isGeneralizedPowerSmooth`
- `Papers.arxiv_2507_05966.exists_hasPAffineVariance_bool`
- `Papers.arxiv_2507_05966.exists_hasConditionalPAffineVariance_bool`
- `Papers.arxiv_2507_05966.exists_conditions_one_two_three_nontrivial`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`,
Section 2.3, Assumptions A, B.1–B.3, C.1–C.3, and Conditions 1–3).

## Formalization Notes

None.
-/

public section

open Optimization Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2507_05966

/-! ### Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 2)` and `Bool` -/

section Witnesses

private noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_fairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (f : Bool → E) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [fairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private noncomputable def coinFiltration (m : MeasurableSpace Bool)
    (hm : m = ⊤) : Filtration ℕ m where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' i := by subst hm; cases i <;> simp

private lemma gradient_half_norm_sq (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * inner ℝ y y := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • (fderivInnerCLM ℝ (id x, id x) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm v x]
    ring
  rw [hclm] at h1
  dsimp only [id_eq] at h1
  rw [← heq] at h1
  simpa [LinearIsometryEquiv.symm_apply_apply] using h1.hasGradientAt.gradient

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` for `HasBoundedInfimum`, `IsLSmooth`,
`IsAffineSmooth`, and `IsGeneralizedPowerSmooth` with `L₀ > 0`, `L₁ > 0`, `0 < q < 1`, and
nonzero gradient. -/
theorem exists_isGeneralizedPowerSmooth_nontrivial :
    ∃ (L₀ L₁ q : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q < 1 ∧
      HasBoundedInfimum F ∧ IsLSmooth L₀ F ∧ IsAffineSmooth L₀ L₁ F ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧ gradient F !₂[1, -2] ≠ 0 := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hgrad : ∀ x, gradient F x = x := gradient_half_norm_sq 2
  have hF_diff : Differentiable ℝ F := by
    have heq : F = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * inner ℝ y y :=
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact (differentiable_id.inner ℝ differentiable_id).const_mul (1 / 2 : ℝ)
  have hB1 : IsLSmooth 1 F := ⟨zero_le_one, hF_diff, fun x y ↦ by
    rw [hgrad y, hgrad x, one_mul, norm_sub_rev]⟩
  have hB2 : IsAffineSmooth 1 1 F := ⟨zero_le_one, zero_le_one, hF_diff, fun x y ↦ by
    rw [hgrad y, hgrad x, norm_sub_rev]
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]⟩
  have hB3 : IsGeneralizedPowerSmooth 1 1 (1 / 2) F :=
    ⟨zero_le_one, zero_le_one, by norm_num, by norm_num, hF_diff, fun x y ↦ by
      rw [hgrad y, hgrad x, norm_sub_rev]
      nlinarith [Real.rpow_nonneg (norm_nonneg x) (1 / 2 : ℝ), norm_nonneg (x - y)]⟩
  have hne : gradient F !₂[1, -2] ≠ 0 := by
    rw [hgrad]
    intro h0
    have h00 : (!₂[1, -2] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by rw [h0]; rfl
    norm_num at h00
  exact ⟨1, 1, 1 / 2, F, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    ⟨0, fun x ↦ by positivity⟩, hB1, hB2, hB3, hne⟩

private lemma norm_fin1 (t : ℝ) : ‖(!₂[t] : EuclideanSpace ℝ (Fin 1))‖ = |t| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Separation witness showing that PaperLib second-order power smoothness
`Optimization.IsPowerSmooth (2 / 3) 1 3 F` on `EuclideanSpace ℝ (Fin 1)` does not imply Peng et
al.'s global first-order Assumption B.3 (`IsGeneralizedPowerSmooth L₀ L₁ q F`) for any constants
`L₀, L₁, q`. -/
theorem exists_isPowerSmooth_not_isGeneralizedPowerSmooth :
    ∃ F : EuclideanSpace ℝ (Fin 1) → ℝ,
      Optimization.IsPowerSmooth (2 / 3) 1 3 F ∧
      ∀ L₀ L₁ q : ℝ, ¬ IsGeneralizedPowerSmooth L₀ L₁ q F := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let g : ℝ → ℝ := fun t ↦ t ^ 4 / 4 + t ^ 2 / 2
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ g (e x)
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin 1), e x = x 0 := fun _ ↦ rfl
  have he_symm : ∀ t : ℝ, e.symm t = !₂[t] := fun t ↦ by ext i; fin_cases i; rfl
  have hg_c2 : ContDiff ℝ 2 g :=
    ((contDiff_id.pow 4).div_const 4).add ((contDiff_id.pow 2).div_const 2)
  have hF_c2 : ContDiff ℝ 2 F := hg_c2.comp e.toContinuousLinearMap.contDiff
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient F x = e.symm ((x 0) ^ 3 + x 0) := fun x ↦ by
    have hdg : HasDerivAt g ((x 0) ^ 3 + x 0) (e x) := by
      have h1 := ((hasDerivAt_pow 4 (e x)).div_const (4 : ℝ)).add
        ((hasDerivAt_pow 2 (e x)).div_const (2 : ℝ))
      convert h1 using 1
      rw [he_apply]
      ring
    have hf : HasFDerivAt F
        (ContinuousLinearMap.toSpanSingleton ℝ ((x 0) ^ 3 + x 0) ∘L e.toContinuousLinearMap) x :=
      hdg.hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (e.symm ((x 0) ^ 3 + x 0)) =
        ContinuousLinearMap.toSpanSingleton ℝ ((x 0) ^ 3 + x 0) ∘L e.toContinuousLinearMap := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul,
        he_symm, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      change v 0 * ((x 0) ^ 3 + x 0) = e v * ((x 0) ^ 3 + x 0)
      rw [he_apply]
    rw [← hdual] at hf
    simpa [LinearIsometryEquiv.symm_apply_apply] using hf.hasGradientAt.gradient
  have hnorm_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖gradient F x‖ = |(x 0) ^ 3 + x 0| := fun x ↦ by rw [hgrad x, he_symm, norm_fin1]
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ (gradient F) x‖ ≤ 1 + 3 * ‖gradient F x‖ ^ ((2 : ℝ) / 3) := fun x ↦ by
    have hderiv_g : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * (x 0) ^ 2 + 1) (e x) := by
      simpa [he_apply] using (hasDerivAt_pow 3 (e x)).fun_add (hasDerivAt_id (e x))
    have hfd : HasFDerivAt (gradient F)
        ((e.symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.toSpanSingleton ℝ (3 * (x 0) ^ 2 + 1)) ∘L
            e.toContinuousLinearMap) x := by
      have hfn : gradient F = fun y ↦ e.symm ((e y) ^ 3 + e y) :=
        funext fun y ↦ by rw [hgrad y, he_apply]
      rw [hfn]
      exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x
        (hderiv_g.hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt)
    rw [hfd.fderiv]
    have hop : ‖(e.symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.toSpanSingleton ℝ (3 * (x 0) ^ 2 + 1)) ∘L
          e.toContinuousLinearMap‖ ≤ 3 * (x 0) ^ 2 + 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearEquiv.coe_coe, smul_eq_mul, he_symm, norm_fin1]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * (x 0) ^ 2 + 1), mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 0) (by positivity)
    have hpow_le : (x 0) ^ 2 ≤ |(x 0) ^ 3 + x 0| ^ ((2 : ℝ) / 3) := by
      have hcube : ((x 0) ^ 2) ^ 3 ≤ (|(x 0) ^ 3 + x 0| ^ ((2 : ℝ) / 3)) ^ 3 := by
        rw [← Real.rpow_natCast (|(x 0) ^ 3 + x 0| ^ ((2 : ℝ) / 3)) 3,
          ← Real.rpow_mul (abs_nonneg _), show ((2 : ℝ) / 3) * (3 : ℕ) = 2 by norm_num,
          Real.rpow_two, sq_abs]
        nlinarith [sq_nonneg (x 0), sq_nonneg ((x 0) ^ 2)]
      by_contra hlt
      push Not at hlt
      exact absurd (pow_lt_pow_left₀ hlt (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num))
        (not_lt.mpr hcube)
    rw [hnorm_grad]
    linarith
  refine ⟨F, ⟨by norm_num, by norm_num, zero_le_one, by norm_num, hF_c2, fun x ↦ ?_⟩,
    fun L₀ L₁ q h ↦ ?_⟩
  · rw [Optimization.powerModulus_apply]; exact hhess x
  · set t : ℝ := max 1 (L₀ + L₁ + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hvt : (!₂[t] : EuclideanSpace ℝ (Fin 1)) 0 = t := rfl
    have hstep := h.norm_gradient_sub_le 0 !₂[t]
    have hg0 : gradient F 0 = 0 := by
      rw [hgrad 0]
      simp only [Fin.isValue, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, map_zero]
    rw [hg0, sub_zero, hnorm_grad !₂[t], norm_zero, zero_sub, norm_neg, norm_fin1, hvt,
      abs_of_pos ht_pos, abs_of_pos (by positivity)] at hstep
    by_cases hq0 : q = 0
    · rw [hq0, Real.rpow_zero, mul_one] at hstep
      have hlt1 : L₀ + L₁ < t := lt_of_lt_of_le (by linarith) (le_max_right 1 (L₀ + L₁ + 1))
      nlinarith [sq_nonneg t]
    · rw [Real.zero_rpow hq0, mul_zero, add_zero] at hstep
      have hlt1 : L₀ < t :=
        lt_of_lt_of_le (by linarith [h.nonneg_right]) (le_max_right 1 (L₀ + L₁ + 1))
      nlinarith [sq_nonneg t]

/-- Nontrivial witness on `Bool` for `IsStochasticGradient` and `HasPAffineVariance` (`p = 1`)
that strictly separates `HasPAffineVariance` from both `HasAffineVariance` and `HasBoundedVariance`
at the same noise parameters. -/
theorem exists_hasPAffineVariance_bool :
    ∃ (ms : MeasureSpace Bool) (ℱ : Filtration ℕ ms.toMeasurableSpace)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ) (x g : ℕ → Bool → EuclideanSpace ℝ (Fin 1)),
      @IsProbabilityMeasure Bool ms.toMeasurableSpace (@volume Bool ms) ∧
      @IsStochasticGradient 1 Bool ms F x g ℱ ∧
      @HasPAffineVariance 1 Bool ms 0 (1 / 2) 1 F x g ∧
      ¬ @HasAffineVariance 1 Bool ms 0 (1 / 2) F x g ∧
      ¬ @HasBoundedVariance 1 Bool ms (1 / 8) F x g := by
  let ms : MeasureSpace Bool := ⟨fairCoinMeasure⟩
  let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_fairCoinMeasure
  let ℱ := coinFiltration ms.toMeasurableSpace rfl
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[1 / 4]
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 1)
    | 0, true => !₂[1 / 2]
    | 0, false => !₂[0]
    | _ + 1, _ => !₂[1 / 4]
  have hgrad : ∀ z, gradient F z = z := gradient_half_norm_sq 1
  have hsg : IsStochasticGradient F x g ℱ := by
    refine ⟨fun _ ↦ stronglyMeasurable_const,
      fun t ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
    cases t with
    | zero =>
      change fairCoinMeasure[g 0 | ⊥] =ᵐ[fairCoinMeasure] fun ω ↦ gradient F (x 0 ω)
      rw [condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      rw [integral_fairCoinMeasure]; simp_rw [hgrad]
      ext i; fin_cases i; simp [g, x]; norm_num
    | succ k =>
      change fairCoinMeasure[g (k + 1) | ⊤] =ᵐ[fairCoinMeasure] fun ω ↦ gradient F (x (k + 1) ω)
      rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
        Integrable.of_finite]
      exact ae_of_all _ fun ω ↦ (hgrad (x (k + 1) ω)).symm
  have hnorm_grad : ∀ t ω, ‖gradient F (x t ω)‖ = 1 / 4 := fun t ω ↦ by
    rw [hgrad]; dsimp only [x]; rw [norm_fin1]; norm_num
  have hdiff : ∀ a b : ℝ, (!₂[a] : EuclideanSpace ℝ (Fin 1)) - (!₂[b] : EuclideanSpace ℝ (Fin 1)) =
      !₂[a - b] := fun a b ↦ by ext i; fin_cases i; rfl
  have hvar0 : ∫ ω, ‖g 0 ω - gradient F (x 0 ω)‖ ^ 2 ∂ℙ = 1 / 16 := by
    change ∫ ω, ‖g 0 ω - gradient F (x 0 ω)‖ ^ 2 ∂fairCoinMeasure = 1 / 16
    rw [integral_fairCoinMeasure]
    have ht : ‖g 0 true - gradient F (x 0 true)‖ ^ 2 = (1 / 16 : ℝ) := by
      rw [hgrad]; dsimp only [g, x]; rw [hdiff, norm_fin1]; norm_num
    have hf : ‖g 0 false - gradient F (x 0 false)‖ ^ 2 = (1 / 16 : ℝ) := by
      rw [hgrad]; dsimp only [g, x]; rw [hdiff, norm_fin1]; norm_num
    rw [ht, hf]; norm_num
  have hvar_succ : ∀ k, ∫ ω, ‖g (k + 1) ω - gradient F (x (k + 1) ω)‖ ^ 2 ∂ℙ = 0 := fun k ↦ by
    have h0 : (fun ω ↦ ‖g (k + 1) ω - gradient F (x (k + 1) ω)‖ ^ 2) = fun _ ↦ 0 :=
      funext fun ω ↦ by simp [g, x, hgrad]
    rw [h0, integral_zero]
  have hpaff : HasPAffineVariance 0 (1 / 2) 1 F x g := by
    refine ⟨le_refl 0, by norm_num, zero_le_one, by norm_num,
      fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    have hrhs : ∫ ω, ‖gradient F (x t ω)‖ ^ (1 : ℝ) ∂ℙ = 1 / 4 := by
      simp_rw [Real.rpow_one, hnorm_grad, integral_const, probReal_univ, one_smul]
    rw [hrhs]; cases t with | zero => rw [hvar0]; norm_num | succ k => rw [hvar_succ k]; norm_num
  have not_aff : ¬ HasAffineVariance 0 (1 / 2) F x g := fun h ↦ by
    have h0 := h.integral_sq_le 0
    have hrhs : ∫ ω, ‖gradient F (x 0 ω)‖ ^ 2 ∂ℙ = 1 / 16 := by
      simp_rw [hnorm_grad, integral_const, probReal_univ, one_smul]; norm_num
    rw [hvar0, hrhs] at h0; norm_num at h0
  have not_bdd : ¬ HasBoundedVariance (1 / 8) F x g := fun h ↦ by
    have h0 := h.integral_sq_le 0; rw [hvar0] at h0; norm_num at h0
  exact ⟨ms, ℱ, F, x, g, isProbabilityMeasure_fairCoinMeasure, hsg, hpaff, not_aff, not_bdd⟩

/-- Nontrivial witness on `Bool` for `IsStochasticGradient`, `HasConditionalPAffineVariance`
(`p = 1`), and `HasConditionalAffineVariance` (`σ₁ = 1`) that strictly separates
`HasConditionalPAffineVariance 0 (1 / 2) 1` from `HasConditionalAffineVariance 0 (1 / 2)` and
`HasConditionalBoundedVariance (1 / 8)` at the same noise parameters. -/
theorem exists_hasConditionalPAffineVariance_bool :
    ∃ (ms : MeasureSpace Bool) (ℱ : Filtration ℕ ms.toMeasurableSpace)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ) (x g : ℕ → Bool → EuclideanSpace ℝ (Fin 1)),
      @IsProbabilityMeasure Bool ms.toMeasurableSpace (@volume Bool ms) ∧
      @IsStochasticGradient 1 Bool ms F x g ℱ ∧
      @HasConditionalPAffineVariance 1 Bool ms 0 (1 / 2) 1 F x g ℱ ∧
      @HasConditionalAffineVariance 1 Bool ms 0 1 F x g ℱ ∧
      ¬ @HasConditionalAffineVariance 1 Bool ms 0 (1 / 2) F x g ℱ ∧
      ¬ @HasConditionalBoundedVariance 1 Bool ms (1 / 8) F x g ℱ := by
  let ms : MeasureSpace Bool := ⟨fairCoinMeasure⟩
  let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_fairCoinMeasure
  let ℱ := coinFiltration ms.toMeasurableSpace rfl
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[1 / 4]
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 1)
    | 0, true => !₂[1 / 2]
    | 0, false => !₂[0]
    | _ + 1, _ => !₂[1 / 4]
  have hgrad : ∀ z, gradient F z = z := gradient_half_norm_sq 1
  have hsg : IsStochasticGradient F x g ℱ := by
    refine ⟨fun _ ↦ stronglyMeasurable_const,
      fun t ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
    cases t with
    | zero =>
      change fairCoinMeasure[g 0 | ⊥] =ᵐ[fairCoinMeasure] fun ω ↦ gradient F (x 0 ω)
      rw [condExp_bot]; refine ae_of_all _ fun _ ↦ ?_
      rw [integral_fairCoinMeasure]; simp_rw [hgrad]
      ext i; fin_cases i; simp [g, x]; norm_num
    | succ k =>
      change fairCoinMeasure[g (k + 1) | ⊤] =ᵐ[fairCoinMeasure] fun ω ↦ gradient F (x (k + 1) ω)
      rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
        Integrable.of_finite]
      exact ae_of_all _ fun ω ↦ (hgrad (x (k + 1) ω)).symm
  have hnorm_grad : ∀ t ω, ‖gradient F (x t ω)‖ = 1 / 4 := fun t ω ↦ by
    rw [hgrad]; dsimp only [x]; rw [norm_fin1]; norm_num
  have hdiff : ∀ a b : ℝ, (!₂[a] : EuclideanSpace ℝ (Fin 1)) - (!₂[b] : EuclideanSpace ℝ (Fin 1)) =
      !₂[a - b] := fun a b ↦ by ext i; fin_cases i; rfl
  have hc0 : (fun ω ↦ ‖g 0 ω - gradient F (x 0 ω)‖ ^ 2) = fun _ ↦ (1 / 16 : ℝ) :=
    funext fun ω ↦ by
      rw [hgrad]; dsimp only [g, x]; cases ω <;> rw [hdiff, norm_fin1] <;> norm_num
  have hc_succ : ∀ k, (fun ω ↦ ‖g (k + 1) ω - gradient F (x (k + 1) ω)‖ ^ 2) = fun _ ↦ (0 : ℝ) :=
    fun k ↦ funext fun ω ↦ by simp [g, x, hgrad]
  have hcond_paff : HasConditionalPAffineVariance 0 (1 / 2) 1 F x g ℱ := by
    refine ⟨le_refl 0, by norm_num, zero_le_one, by norm_num,
      fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    cases t with
    | zero =>
      rw [hc0, condExp_const (ℱ.le 0)]
      exact ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_one, hnorm_grad 0 ω]; norm_num
    | succ k =>
      rw [hc_succ k, condExp_const (ℱ.le (k + 1))]
      exact ae_of_all _ fun ω ↦ by positivity
  have hcond_aff : HasConditionalAffineVariance 0 1 F x g ℱ := by
    refine ⟨le_refl 0, zero_le_one, fun _ ↦ Integrable.of_finite,
      fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    cases t with
    | zero =>
      rw [hc0, condExp_const (ℱ.le 0)]
      exact ae_of_all _ fun ω ↦ by dsimp only; rw [hnorm_grad 0 ω]; norm_num
    | succ k =>
      rw [hc_succ k, condExp_const (ℱ.le (k + 1))]
      exact ae_of_all _ fun ω ↦ by positivity
  have not_cond_aff : ¬ HasConditionalAffineVariance 0 (1 / 2) F x g ℱ := fun h ↦ by
    have h0 := h.condExp_sq_le 0
    rw [hc0, condExp_const (ℱ.le 0)] at h0
    have htrue : (1 / 16 : ℝ) ≤ 0 ^ 2 + (1 / 2 : ℝ) ^ 2 * ‖gradient F (x 0 true)‖ ^ 2 := by
      by_contra hc
      have hsub : ({true} : Set Bool) ⊆
          {b : Bool | ¬ ((1 / 16 : ℝ) ≤ 0 ^ 2 + (1 / 2 : ℝ) ^ 2 * ‖gradient F (x 0 b)‖ ^ 2)} :=
        Set.singleton_subset_iff.mpr hc
      have hle := (measure_mono hsub).trans_eq (ae_iff.mp h0)
      have hpos : (0 : ENNReal) < fairCoinMeasure {true} := by simp [fairCoinMeasure]
      exact hpos.not_ge hle
    rw [hnorm_grad 0 true] at htrue; norm_num at htrue
  have not_cond_bdd : ¬ HasConditionalBoundedVariance (1 / 8) F x g ℱ := fun h ↦ by
    have h0 := h.condExp_sq_le 0
    rw [hc0, condExp_const (ℱ.le 0)] at h0
    have htrue : (1 / 16 : ℝ) ≤ (1 / 8 : ℝ) ^ 2 := by
      by_contra hc
      have hsub : ({true} : Set Bool) ⊆ {b : Bool | ¬ ((1 / 16 : ℝ) ≤ (1 / 8 : ℝ) ^ 2)} :=
        Set.singleton_subset_iff.mpr hc
      have hle := (measure_mono hsub).trans_eq (ae_iff.mp h0)
      have hpos : (0 : ENNReal) < fairCoinMeasure {true} := by simp [fairCoinMeasure]
      exact hpos.not_ge hle
    norm_num at htrue
  exact ⟨ms, ℱ, F, x, g, isProbabilityMeasure_fairCoinMeasure, hsg, hcond_paff, hcond_aff,
    not_cond_aff, not_cond_bdd⟩

private noncomputable def witnessOracle (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, true, _ => !₂[-(1 / 2), -(1 / 2)]
  | 0, false, _ => !₂[-(3 / 2), -(3 / 2)]
  | _ + 1, _, z => gradient F z

private lemma witness_step1_eval (c : ℝ) :
    let cfg : AdamParams := { lr := 1, beta1 := 1 / 2, beta2 := 3 / 4, eps := 1 / 4 }
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
    WithLp.toLp 2 (adamUncorrectedStep cfg (AdamState.init (WithLp.ofLp x₀)) !₂[c, c]).params =
      !₂[-1 - (1 / 2 * c) / (|c| / 2 + 1 / 4), -1 - (1 / 2 * c) / (|c| / 2 + 1 / 4)] := by
  ext j
  have h0 : (![-1, -1] : Fin 2 → ℝ) j = -1 := by fin_cases j <;> rfl
  have hc : (![c, c] : Fin 2 → ℝ) j = c := by fin_cases j <;> rfl
  have hr : (![-1 - (1 / 2 * c) / (|c| / 2 + 1 / 4),
      -1 - (1 / 2 * c) / (|c| / 2 + 1 / 4)] : Fin 2 → ℝ) j =
      -1 - (1 / 2 * c) / (|c| / 2 + 1 / 4) := by fin_cases j <;> rfl
  have hsq : Real.sqrt ((3 / 4 : ℝ) * 0 + (1 - 3 / 4) * c ^ 2) = |c| / 2 := by
    rw [show (3 / 4 : ℝ) * 0 + (1 - 3 / 4) * c ^ 2 = (c / 2) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [adamUncorrectedStep_params, AdamState.init_params, AdamState.init_firstMoment,
    AdamState.init_secondMoment, Pi.zero_apply, h0, hc, hr]
  rw [hsq]
  ring_nf

private lemma witness_ratio2_eval (c₁ c₂ : ℝ) :
    let cfg : AdamParams := { lr := 1, beta1 := 1 / 2, beta2 := 3 / 4, eps := 1 / 4 }
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
    let s₁ := adamUncorrectedStep cfg (AdamState.init (WithLp.ofLp x₀)) !₂[c₁, c₁]
    ∀ j : Fin 2,
      adamUpdateRatio cfg (adamUncorrectedStep cfg s₁ !₂[c₂, c₂]) j =
        |c₁ + 2 * c₂| / (Real.sqrt (3 * c₁ ^ 2 + 4 * c₂ ^ 2) + 1) := fun j ↦ by
  have hc₁ : (![c₁, c₁] : Fin 2 → ℝ) j = c₁ := by fin_cases j <;> rfl
  have hc₂ : (![c₂, c₂] : Fin 2 → ℝ) j = c₂ := by fin_cases j <;> rfl
  simp only [adamUpdateRatio_apply, adamUncorrectedStep_firstMoment,
    adamUncorrectedStep_secondMoment, AdamState.init_firstMoment, AdamState.init_secondMoment,
    Pi.zero_apply, hc₁, hc₂]
  have hsq : Real.sqrt ((3 / 4 : ℝ) * ((3 / 4 : ℝ) * 0 + (1 - 3 / 4) * c₁ ^ 2) +
      (1 - 3 / 4) * c₂ ^ 2) = Real.sqrt (3 * c₁ ^ 2 + 4 * c₂ ^ 2) / 4 := by
    rw [show (3 / 4 : ℝ) * ((3 / 4 : ℝ) * 0 + (1 - 3 / 4) * c₁ ^ 2) + (1 - 3 / 4) * c₂ ^ 2 =
        (3 * c₁ ^ 2 + 4 * c₂ ^ 2) / 4 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  have habs : |(1 / 2 : ℝ) * ((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * c₁) + (1 - 1 / 2) * c₂| =
      |c₁ + 2 * c₂| / 4 := by
    rw [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * c₁) + (1 - 1 / 2) * c₂ =
        (c₁ + 2 * c₂) / 4 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hsq, habs]
  have hpos : 0 < Real.sqrt (3 * c₁ ^ 2 + 4 * c₂ ^ 2) + 1 := by positivity
  field_simp [hpos.ne']

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` and `Bool` for an actual multi-step
(`T = 2`) uncorrected Adam rollout satisfying `IsStochasticGradient`, Conditions 1, 2, and 3
(`HasPathwiseGradNormRatioBound`, `HasExpectedGradNormRatioBound`,
`HasIdenticallyDistributedCoords`, `HasGradL1L2Ratio`), and `HasUncorrelatedUpdateGrad`. -/
theorem exists_conditions_one_two_three_nontrivial :
    ∃ (ms : MeasureSpace Bool) (ℱ : Filtration ℕ ms.toMeasurableSpace)
      (cfg : AdamParams) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (u : ℕ → Bool → Fin 2 → ℝ),
      @IsProbabilityMeasure Bool ms.toMeasurableSpace (@volume Bool ms) ∧
      cfg.IsAdmissible ∧
      @IsStochasticGradient 2 Bool ms F x g ℱ ∧
      @HasPathwiseGradNormRatioBound 2 Bool 2 2 F x ∧
      @HasExpectedGradNormRatioBound 2 Bool ms 2 2 F x ∧
      @HasIdenticallyDistributedCoords 2 Bool ms 2 u ∧
      @HasUncorrelatedUpdateGrad 2 Bool ms 2 F x u ∧
      @HasGradL1L2Ratio 2 Bool 1 2 F x := by
  let ms : MeasureSpace Bool := ⟨fairCoinMeasure⟩
  let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_fairCoinMeasure
  let ℱ := coinFiltration ms.toMeasurableSpace rfl
  let cfg : AdamParams := { lr := 1, beta1 := 1 / 2, beta2 := 3 / 4, eps := 1 / 4 }
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  let st : ℕ → Bool → AdamState (Fin 2) := fun t ω ↦
    adamUncorrectedRollout cfg (fun k z ↦ witnessOracle F k ω z) t
      (AdamState.init (WithLp.ofLp x₀))
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ WithLp.toLp 2 (st t ω).params
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ witnessOracle F t ω (x t ω)
  let u : ℕ → Bool → Fin 2 → ℝ := fun t ω j ↦ adamUpdateRatio cfg (st (t + 1) ω) j
  have hgrad : ∀ z, gradient F z = z := gradient_half_norm_sq 2
  have hcfg : cfg.IsAdmissible := by rw [AdamParams.isAdmissible_iff]; norm_num [cfg]
  have hdiag : ∀ t ω, (st t ω).params 0 = (st t ω).params 1 ∧
      (st t ω).firstMoment 0 = (st t ω).firstMoment 1 ∧
      (st t ω).secondMoment 0 = (st t ω).secondMoment 1 := by
    intro t ω
    induction t with
    | zero => simp [st, x₀]
    | succ t ih =>
      obtain ⟨hp, hm, hv⟩ := ih
      have hg_eq : witnessOracle F (st t ω).step ω (WithLp.toLp 2 (st t ω).params) 0 =
          witnessOracle F (st t ω).step ω (WithLp.toLp 2 (st t ω).params) 1 := by
        cases hstep : (st t ω).step with
        | zero => cases ω <;> rfl
        | succ k => simp [witnessOracle, hgrad, hp]
      simp only [st, adamUncorrectedRollout_succ, adamUncorrectedStep_params,
        adamUncorrectedStep_firstMoment, adamUncorrectedStep_secondMoment, hp, hm, hv, hg_eq,
        and_self]
  have hx0_true : x 0 true = !₂[-1, -1] := rfl
  have hx0_false : x 0 false = !₂[-1, -1] := rfl
  have hx1_true : x 1 true = !₂[-(1 / 2), -(1 / 2)] := by
    rw [show x 1 true = _ from witness_step1_eval (-(1 / 2))]
    norm_num
  have hx1_false : x 1 false = !₂[-(1 / 4), -(1 / 4)] := by
    rw [show x 1 false = _ from witness_step1_eval (-(3 / 2))]
    norm_num
  have hsg : IsStochasticGradient F x g ℱ := by
    refine ⟨fun t ↦ ?_,
      fun t ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
    · cases t with
      | zero =>
        have hx0_const : x 0 = fun _ ↦ x₀ := funext fun ω ↦ by cases ω <;> rfl
        rw [hx0_const]
        exact stronglyMeasurable_const
      | succ k => exact (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
    · cases t with
      | zero =>
        change fairCoinMeasure[g 0 | ⊥] =ᵐ[fairCoinMeasure] fun ω ↦ gradient F (x 0 ω)
        rw [condExp_bot]
        refine ae_of_all _ fun ω ↦ ?_
        rw [integral_fairCoinMeasure]
        simp_rw [hgrad]
        have hω : x 0 ω = !₂[-1, -1] := by cases ω <;> rfl
        rw [hω]
        ext i
        fin_cases i <;> [simp [g, witnessOracle]; simp [g, witnessOracle]] <;> norm_num
      | succ k =>
        change fairCoinMeasure[g (k + 1) | ⊤] =ᵐ[fairCoinMeasure] fun ω ↦ gradient F (x (k + 1) ω)
        rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
          Integrable.of_finite]
        exact ae_of_all _ fun ω ↦ by simp [g, witnessOracle]
  have hC1_path : HasPathwiseGradNormRatioBound 2 2 F x := by
    refine ⟨by norm_num, fun ω ↦ ?_⟩
    set a₀ := ‖gradient F (x 0 ω)‖
    set a₁ := ‖gradient F (x 1 ω)‖
    have ha₀ : 0 ≤ a₀ := norm_nonneg _
    have ha₁ : 0 ≤ a₁ := norm_nonneg _
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    rw [show (2 : ℝ) * (a₀ + a₁) / 2 = a₀ + a₁ by ring, Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (a₀ - a₁)]
  have hC1_exp : HasExpectedGradNormRatioBound 2 2 F x := by
    refine ⟨by norm_num, ?_⟩
    set e2 := ∑ t ∈ Finset.range 2, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ
    set e1 := ∑ t ∈ Finset.range 2, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ
    have he1 : 0 ≤ e1 := Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    have hpt : ∀ t, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
        2 * (∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) ^ 2 := fun t ↦ by
      change ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂fairCoinMeasure ≤
        2 * (∫ ω, ‖gradient F (x t ω)‖ ∂fairCoinMeasure) ^ 2
      rw [integral_fairCoinMeasure, integral_fairCoinMeasure, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      nlinarith [norm_nonneg (gradient F (x t true)), norm_nonneg (gradient F (x t false))]
    have hsum_le : e2 ≤ 2 * e1 ^ 2 := by
      have h0 := hpt 0
      have h1 := hpt 1
      have hi0 : 0 ≤ ∫ ω, ‖gradient F (x 0 ω)‖ ∂ℙ := integral_nonneg fun _ ↦ norm_nonneg _
      have hi1 : 0 ≤ ∫ ω, ‖gradient F (x 1 ω)‖ ∂ℙ := integral_nonneg fun _ ↦ norm_nonneg _
      simp only [e2, e1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      nlinarith
    push_cast
    rw [show (2 : ℝ) * e1 / 2 = e1 by ring, Real.sqrt_le_left he1]
    exact (div_le_div_of_nonneg_right hsum_le (by norm_num)).trans_eq (by ring)
  have hC2 : HasIdenticallyDistributedCoords 2 u := fun t _ j k ↦ by
    have hu_eq : (fun ω ↦ u t ω j) = (fun ω ↦ u t ω k) := funext fun ω ↦ by
      obtain ⟨_, hm, hv⟩ := hdiag (t + 1) ω
      have hj0 : (st (t + 1) ω).firstMoment j = (st (t + 1) ω).firstMoment 0 := by
        fin_cases j <;> [rfl; exact hm.symm]
      have hk0 : (st (t + 1) ω).firstMoment k = (st (t + 1) ω).firstMoment 0 := by
        fin_cases k <;> [rfl; exact hm.symm]
      have vj0 : (st (t + 1) ω).secondMoment j = (st (t + 1) ω).secondMoment 0 := by
        fin_cases j <;> [rfl; exact hv.symm]
      have vk0 : (st (t + 1) ω).secondMoment k = (st (t + 1) ω).secondMoment 0 := by
        fin_cases k <;> [rfl; exact hv.symm]
      simp only [u, adamUpdateRatio_apply, hj0, hk0, vj0, vk0]
    rw [hu_eq]
    exact IdentDistrib.refl Measurable.of_discrete.aemeasurable
  have hUncorr : HasUncorrelatedUpdateGrad 2 F x u := fun t ht j ↦ by
    change (∫ ω, u t ω j ∂fairCoinMeasure) * (∫ ω, |gradient F (x t ω) j| ∂fairCoinMeasure) ≤
      ∫ ω, u t ω j * |gradient F (x t ω) j| ∂fairCoinMeasure
    rw [integral_fairCoinMeasure, integral_fairCoinMeasure, integral_fairCoinMeasure]
    simp only [smul_eq_mul]
    have hcheb : (1 / 2 * u t true j + 1 / 2 * u t false j) *
          (1 / 2 * |gradient F (x t true) j| + 1 / 2 * |gradient F (x t false) j|) ≤
        1 / 2 * (u t true j * |gradient F (x t true) j|) +
          1 / 2 * (u t false j * |gradient F (x t false) j|) ↔
        0 ≤ (u t true j - u t false j) *
          (|gradient F (x t true) j| - |gradient F (x t false) j|) :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hcheb]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : t < 1 + 1) with ht0 | rfl
    · rw [show t = 0 by omega, hx0_true, hx0_false, sub_self, mul_zero]
    · have hg_true : |gradient F (x 1 true) j| = 1 / 2 := by
        have hj : (!₂[-(1 / 2), -(1 / 2)] : EuclideanSpace ℝ (Fin 2)) j = -(1 / 2) := by
          fin_cases j <;> rfl
        rw [hgrad, hx1_true, hj]; norm_num
      have hg_false : |gradient F (x 1 false) j| = 1 / 4 := by
        have hj : (!₂[-(1 / 4), -(1 / 4)] : EuclideanSpace ℝ (Fin 2)) j = -(1 / 4) := by
          fin_cases j <;> rfl
        rw [hgrad, hx1_false, hj]; norm_num
      have hu_true : u 1 true j = 3 / 2 / (Real.sqrt (7 / 4) + 1) := by
        have hs2 : st 2 true = adamUncorrectedStep cfg (st 1 true) !₂[-(1 / 2), -(1 / 2)] := by
          change adamUncorrectedStep cfg (st 1 true)
            (witnessOracle F (st 1 true).step true (x 1 true)) = _
          rw [show (st 1 true).step = 1 from rfl, witnessOracle, hgrad, hx1_true]
        change adamUpdateRatio cfg (st 2 true) j = _
        rw [hs2, show st 1 true = adamUncorrectedStep cfg (AdamState.init (WithLp.ofLp x₀))
            !₂[-(1 / 2), -(1 / 2)] from rfl, witness_ratio2_eval (-(1 / 2)) (-(1 / 2)) j]
        norm_num
      have hu_false : u 1 false j = 2 / (Real.sqrt 7 + 1) := by
        have hs2 : st 2 false = adamUncorrectedStep cfg (st 1 false) !₂[-(1 / 4), -(1 / 4)] := by
          change adamUncorrectedStep cfg (st 1 false)
            (witnessOracle F (st 1 false).step false (x 1 false)) = _
          rw [show (st 1 false).step = 1 from rfl, witnessOracle, hgrad, hx1_false]
        change adamUpdateRatio cfg (st 2 false) j = _
        rw [hs2, show st 1 false = adamUncorrectedStep cfg (AdamState.init (WithLp.ofLp x₀))
            !₂[-(3 / 2), -(3 / 2)] from rfl, witness_ratio2_eval (-(3 / 2)) (-(1 / 4)) j]
        norm_num
      rw [hg_true, hg_false, hu_true, hu_false]
      have hu_le : 2 / (Real.sqrt 7 + 1) ≤ 3 / 2 / (Real.sqrt (7 / 4) + 1) := by
        have h74 : Real.sqrt (7 / 4) = Real.sqrt 7 / 2 := by
          rw [show (7 / 4 : ℝ) = 7 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
            Real.sqrt_sq (by norm_num)]
        rw [div_le_div_iff₀ (by positivity) (by positivity), h74]
        have h7 : 1 ≤ Real.sqrt 7 := by simp
        linarith
      exact mul_nonneg (sub_nonneg.mpr hu_le) (by norm_num)
  have hC3 : HasGradL1L2Ratio 1 2 F x := by
    refine ⟨le_refl 1, fun t _ ω ↦ ?_⟩
    obtain ⟨(hx_eq : x t ω 0 = x t ω 1), _, _⟩ := hdiag t ω
    rw [hgrad, EuclideanSpace.l1Norm_def, Fin.sum_univ_two, ← hx_eq]
    have hnorm : ‖x t ω‖ = Real.sqrt 2 * |x t ω 0| := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, ← hx_eq]
      rw [show |x t ω 0| ^ 2 + |x t ω 0| ^ 2 = 2 * |x t ω 0| ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)]
    rw [hnorm, Nat.cast_ofNat, div_one, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    linarith
  exact ⟨ms, ℱ, cfg, F, x, g, u, isProbabilityMeasure_fairCoinMeasure, hcfg, hsg, hC1_path,
    hC1_exp, hC2, hUncorr, hC3⟩

end Witnesses

end Papers.arxiv_2507_05966
