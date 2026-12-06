module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Zhen Shao, Edward Tansley,
   "Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions",
   arXiv:2501.09734 (v1), https://arxiv.org/abs/2501.09734. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09734.GaussianSketching
public import Papers.arxiv_2501_09734.GenericFramework
public import Papers.arxiv_2501_09734.ModelCalculus

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Subspace Second-Order Convergence of R-ARC (`arXiv:2501.09734v1`, §6.1)

This module formalizes Section 6.1 of `arXiv:2501.09734v1`, proving convergence of fixed-dimension
second-order R-ARC with scaled Gaussian sketches to approximate subspace
second-order critical points (`λ_min(S_k ∇²f(x_k) S_kᵀ) ≥ -ε_H`), under standard Lean axioms,
together with refuting counterexamples for the two Section 6.1 source discrepancies.

## Main declarations

* Assumption 2.1 (`main.tex:1016-1021`), Assumption 2.2,
  and Assumption 2.4 (`main.tex:1140-1142`):
  `IsRARCSecondOrderExecution.satisfiesTrueProbAssumption_subspace`,
  `IsRARCSecondOrderExecution.satisfiesSuccessBelowThreshold_subspace`,
  `IsRARCSecondOrderExecution.satisfiesMonotoneObjective_subspace`.
* Assumption 2.3:
  `subspaceSecondOrderDecreaseFn_le_sub`, `subspaceSecondOrderCappedDecreaseFn_eq_of_mul_le`,
  `subspaceSecondOrderCappedDecreaseFn_satisfiesModelDecrease`,
  `subspaceSecondOrderDecreaseFn_satisfiesModelDecrease_of_κS_eq_zero`.
* Convergence theorem (Theorem 6.1, `main.tex:1152-1186`):
  `measureReal_rarc_subspaceSecondOrder_convergence`,
  `measureReal_rarc_subspaceSecondOrder_convergence_of_κS_le`.
* Source-errata counterexamples:
  `exists_counterexample_secondOrderDecreaseFn_not_monotone`,
  `exists_counterexample_fullSpaceSecondOrderDecreaseFn_not_monotone`,
  `exists_counterexample_subspace_transpose_typo`.

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`, §6.1, lines 997–1190):
  `\label{tmp-2021-12-31-6}`, and the
  unlabelled lemmas and main convergence theorem of Section 6.1.

## Formalization Notes

* When `κ_S > 0`, `subspaceSecondOrderDecreaseFn` (and `fullSpaceSecondOrderDecreaseFn`) is not
  monotone non-decreasing in `α` (`exists_counterexample_secondOrderDecreaseFn_not_monotone`,
  `exists_counterexample_fullSpaceSecondOrderDecreaseFn_not_monotone`). The globally monotone
  envelope `subspaceSecondOrderCappedDecreaseFn` restores Assumption 2.3 for all `κ_S ≥ 0` and
  agrees with `subspaceSecondOrderDecreaseFn` on `(0, α_max]` whenever `κ_S * α_max ≤ 4 S_max²`.
* In the final probability display of Theorem 6.1 (`main.tex:1182`), the sketched Hessian is
  printed as `S_kᵀ ∇²f(x_k) S_k` instead of `S_k ∇²f(x_k) S_kᵀ`;
  `exists_counterexample_subspace_transpose_typo` exhibits an explicit `2 × 2` symmetric `H` and
  matrix `S` with `‖S‖ = 1` where `λ_min(S H Sᵀ) = -1 < -1/2` yet `λ_min(Sᵀ H S) = 0 ≥ -1/2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Assumption 2.1 for subspace second-order true iterations (`main.tex:1016-1021`) -/

private lemma ae_le_condExp_indicator_of_indep_event {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hindep : Indep m₁ m₂ P)
    {B : Set Ω} (hB : MeasurableSet[m₂] B) {c : ℝ} (hc : c ≤ P.real B) :
    ∀ᵐ ω ∂P, c ≤ P[B.indicator (fun _ ↦ (1 : ℝ)) | m₁] ω := by
  have hB_mΩ : MeasurableSet[mΩ] B := hm₂ B hB
  have hind_int : Integrable (B.indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hB_mΩ
  suffices (fun _ ↦ c) ≤ᵐ[P.trim hm₁] P[B.indicator (fun _ ↦ (1 : ℝ)) | m₁] by
    exact ae_le_of_ae_le_trim this
  refine ae_le_of_forall_setIntegral_le
    ((integrable_const c).trim hm₁ stronglyMeasurable_const)
    (integrable_condExp.trim hm₁ stronglyMeasurable_condExp) fun A hA _ ↦ ?_
  rw [← setIntegral_trim hm₁ stronglyMeasurable_const hA,
    ← setIntegral_trim hm₁ stronglyMeasurable_condExp hA, setIntegral_condExp hm₁ hind_int hA,
    setIntegral_const, smul_eq_mul, mul_comm, setIntegral_indicator hB_mΩ, setIntegral_const,
    smul_eq_mul, mul_one]
  have hinter : P (A ∩ B) = P A * P B := (ProbabilityTheory.Indep_iff m₁ m₂ P).mp hindep A B hA hB
  have hreal : P.real (A ∩ B) = P.real A * P.real B := by
    simp [measureReal_def, hinter, ENNReal.toReal_mul]
  rw [hreal, mul_comm (P.real A)]
  exact mul_le_mul_of_nonneg_right hc measureReal_nonneg

/-- **Assumption 2.1 for subspace second-order true iterations (`main.tex:1016-1021`):**
for `1 ≤ l`, any `δS ∈ (0, 1)`, and scaled Gaussian sketches, second-order R-ARC satisfies
`SatisfiesTrueProbAssumption` for `IsSubspaceHessianTrueIter` with
`sMax = 1 + √(d / l) + √(2 * log (1 / δS) / l)`. -/
theorem IsRARCSecondOrderExecution.satisfiesTrueProbAssumption_subspace
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {l d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {cfg : GenericAlgConfig d}
    {κT κS δS : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ℱ : ℕ → MeasurableSpace Ω} {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
    {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    (hl : 1 ≤ l) (hδS0 : 0 < δS) (hδS1 : δS < 1)
    (hexec : IsRARCSecondOrderExecution P cfg κT κS
      (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α) :
    SatisfiesTrueProbAssumption P ℱ
      (fun k ω ↦ IsSubspaceHessianTrueIter (S k ω)
        (1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
          Real.sqrt (2 * Real.log (1 / δS) / (l : ℝ)))) δS := by
  set sMax : ℝ := 1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
    Real.sqrt (2 * Real.log (1 / δS) / (l : ℝ))
  have hE_meas : MeasurableSet {M : Matrix (Fin l) (Fin d) ℝ | ‖M‖ ≤ sMax} :=
    measurableSet_le continuous_norm.measurable measurable_const
  rw [satisfiesTrueProbAssumption_iff]
  refine ⟨hδS0, hδS1, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hpre : {ω | IsSubspaceHessianTrueIter (S k ω) sMax} =
        S k ⁻¹' {M : Matrix (Fin l) (Fin d) ℝ | ‖M‖ ≤ sMax} := by
      ext ω; exact isSubspaceHessianTrueIter_iff
    rw [hpre]
    exact hexec.hS_meas k hE_meas
  · set B : Set Ω := {ω | ‖S k ω‖ ≤ sMax}
    have hind_eq : trueIndicator (fun k ω ↦ IsSubspaceHessianTrueIter (S k ω) sMax) k =
        B.indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω
      by_cases h : IsSubspaceHessianTrueIter (S k ω) sMax
      · rw [trueIndicator_of_true h, Set.indicator_of_mem (isSubspaceHessianTrueIter_iff.mp h)]
      · rw [trueIndicator_of_false h,
          Set.indicator_of_notMem (mt isSubspaceHessianTrueIter_iff.mpr h)]
    have hS_mΩ : Measurable[mΩ] (S k) :=
      @Measurable.mono _ _ (ℱ (k + 1)) mΩ _ _ _ (hexec.hS_meas k) (hexec.hgen.hℱ_le (k + 1)) le_rfl
    have hB_comap : MeasurableSet[MeasurableSpace.comap (S k) inferInstance] B :=
      ⟨{M : Matrix (Fin l) (Fin d) ℝ | ‖M‖ ≤ sMax}, hE_meas, rfl⟩
    have hprob : 1 - δS ≤ P.real B :=
      measureReal_opNorm_scaledGaussian_le (isScaledGaussianLaw_iff.mpr ⟨hl, hexec.hS_law k⟩) hδS0
    rw [hind_eq]
    exact ae_le_condExp_indicator_of_indep_event (hexec.hgen.hℱ_le k) hS_mΩ.comap_le
      (hexec.hS_indep k) hB_comap hprob

/-! ### 2. Decrease-function monotonicity calculus and pointwise bound -/

private lemma stepRatio_eq {sMax κS α : ℝ} (hα : 0 < α) :
    (1 / α) * (2 * sMax ^ 2 / α + κS)⁻¹ ^ 3 = α ^ 2 / (2 * sMax ^ 2 + κS * α) ^ 3 := by
  have h1 : 2 * sMax ^ 2 / α + κS = (2 * sMax ^ 2 + κS * α) / α := by field_simp [hα.ne']
  rw [h1, inv_div, div_pow, one_div, div_eq_mul_inv, inv_mul_eq_div, div_eq_mul_inv]
  field_simp [hα.ne']

private lemma stepRatio_mono_of_mul_le {sMax κS a b : ℝ} (hsMax : 0 < sMax) (hκS : 0 ≤ κS)
    (ha : 0 < a) (hab : a ≤ b) (hb : κS * b ≤ 4 * sMax ^ 2) :
    a ^ 2 / (2 * sMax ^ 2 + κS * a) ^ 3 ≤ b ^ 2 / (2 * sMax ^ 2 + κS * b) ^ 3 := by
  set c : ℝ := 2 * sMax ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ (pow_pos (by positivity) 3) (pow_pos (by positivity) 3)]
  have hdiff : b ^ 2 * (c + κS * a) ^ 3 - a ^ 2 * (c + κS * b) ^ 3 =
      (b - a) * (c ^ 3 * (a + b) + 3 * c ^ 2 * κS * a * b - κS ^ 3 * a ^ 2 * b ^ 2) := by ring
  have hfac : 0 ≤ c ^ 3 * (a + b) + 3 * c ^ 2 * κS * a * b - κS ^ 3 * a ^ 2 * b ^ 2 := by
    by_cases hκ0 : κS = 0
    · rw [hκ0]; simp only [mul_zero, zero_mul, add_zero, zero_pow three_ne_zero, sub_zero]
      positivity
    · have hκp : 0 < κS := lt_of_le_of_ne hκS (Ne.symm hκ0)
      set A : ℝ := κS * a; set B : ℝ := κS * b
      have hA_le : A ≤ 2 * c := by dsimp [A, c]; nlinarith
      have hB_le : B ≤ 2 * c := by dsimp [B, c]; linarith
      have hAB : A * B ≤ 4 * c ^ 2 := by nlinarith [mul_pos hκp ha]
      have hlin : 0 ≤ c * A + c * B - A * B := by
        have : 2 * (c * A + c * B - A * B) = (2 * c - A) * B + (2 * c - B) * A := by ring
        nlinarith [mul_pos hκp ha, mul_pos hκp hb0]
      have heq : κS * (c ^ 3 * (a + b) + 3 * c ^ 2 * κS * a * b - κS ^ 3 * a ^ 2 * b ^ 2) =
          c ^ 2 * (c * A + c * B - A * B) + A * B * (4 * c ^ 2 - A * B) := by dsimp [A, B]; ring
      nlinarith [sq_nonneg c, mul_nonneg (mul_pos hκp ha).le (mul_pos hκp hb0).le]
  nlinarith

private lemma stepRatio_anti_of_le_mul {sMax κS b t : ℝ} (hsMax : 0 < sMax) (hκS : 0 ≤ κS)
    (hb0 : 0 < b) (hbt : b ≤ t) (hb : 4 * sMax ^ 2 ≤ κS * b) :
    t ^ 2 / (2 * sMax ^ 2 + κS * t) ^ 3 ≤ b ^ 2 / (2 * sMax ^ 2 + κS * b) ^ 3 := by
  set c : ℝ := 2 * sMax ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hκp : 0 < κS := by
    by_contra h0; rw [le_antisymm (not_lt.mp h0) hκS, zero_mul] at hb; linarith
  have ht0 : 0 < t := lt_of_lt_of_le hb0 hbt
  rw [div_le_div_iff₀ (pow_pos (by positivity) 3) (pow_pos (by positivity) 3)]
  have hdiff : b ^ 2 * (c + κS * t) ^ 3 - t ^ 2 * (c + κS * b) ^ 3 =
      (t - b) * (κS ^ 3 * b ^ 2 * t ^ 2 - c ^ 3 * (b + t) - 3 * c ^ 2 * κS * b * t) := by ring
  set B : ℝ := κS * b; set T : ℝ := κS * t
  have hB_ge : 2 * c ≤ B := by dsimp [B, c]; linarith
  have hT_ge : 2 * c ≤ T := by dsimp [T, c]; nlinarith
  have hBT : 4 * c ^ 2 ≤ B * T := by nlinarith
  have hlin : 0 ≤ B * T - c * B - c * T := by
    have : 2 * (B * T - c * B - c * T) = (B - 2 * c) * T + (T - 2 * c) * B := by ring
    nlinarith
  have heq : κS * (κS ^ 3 * b ^ 2 * t ^ 2 - c ^ 3 * (b + t) - 3 * c ^ 2 * κS * b * t) =
      c ^ 2 * (B * T - c * B - c * T) + B * T * (B * T - 4 * c ^ 2) := by dsimp [B, T]; ring
  have hfac : 0 ≤ κS ^ 3 * b ^ 2 * t ^ 2 - c ^ 3 * (b + t) - 3 * c ^ 2 * κS * b * t := by
    nlinarith [sq_nonneg c]
  nlinarith

/-- Pointwise subspace second-order model decrease (`\label{h:cubic:secondOrder:subspace}`,
`main.tex:1119-1134`): on a true successful second-order R-ARC step with
`λ_min(S ∇²f(x) Sᵀ) < -ε_H`,
`subspaceSecondOrderDecreaseFn θ sMax κS εH α ≤ f x - f (x + Sᵀ ŝ)`. -/
theorem subspaceSecondOrderDecreaseFn_le_sub {l d : ℕ} (hl : 1 ≤ l)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin l) (Fin d) ℝ} {θ α κT κS sMax εH : ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)}
    (hf : ContDiffAt ℝ 2 f x) (hθ : 0 < θ) (hα : 0 < α) (hκS : 0 ≤ κS)
    (hsMax : 0 < sMax) (hεH : 0 < εH)
    (hstep : IsRARCSecondOrderStep f x S α κT κS sHat)
    (hsucc : IsRARCSuccessful f θ x S sHat)
    (htrue : IsSubspaceHessianTrueIter S sMax)
    (hneg : minSymmEigenvalue (S * hessianMatrix f x * Sᵀ) < -εH) :
    subspaceSecondOrderDecreaseFn θ sMax κS εH α ≤
      f x - f (x + Sᵀ.toEuclideanLin sHat) := by
  have hstep_lb := norm_prolonged_step_ge_of_subspaceHess_neg hl hf hα hκS hεH hsMax
    (isSubspaceHessianTrueIter_iff.mp htrue) hstep hneg
  have hdec := rarc_succ_step_decrease hθ.le (isRARCSecondOrderStep_iff.mp hstep).1 hsucc
  have hpow := pow_le_pow_left₀ (by positivity) hstep_lb 3
  rw [subspaceSecondOrderDecreaseFn_def]
  have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ θ / (3 * α) by positivity)
  have hlhs : (θ * εH ^ 3 / (3 * α)) * (2 * sMax ^ 2 / α + κS)⁻¹ ^ 3 =
      (θ / (3 * α)) * (εH * (2 * sMax ^ 2 / α + κS)⁻¹) ^ 3 := by ring
  linarith

/-- On `(0, αMax]`, `subspaceSecondOrderCappedDecreaseFn` agrees identically with
`subspaceSecondOrderDecreaseFn` whenever `κS * αMax ≤ 4 * sMax²`. -/
theorem subspaceSecondOrderCappedDecreaseFn_eq_of_mul_le {θ αMax sMax κS εH α : ℝ}
    (hθ : 0 < θ) (hsMax : 0 < sMax) (hκS : 0 ≤ κS) (hεH : 0 ≤ εH)
    (hα : 0 < α) (hα_le : α ≤ αMax) (hcap : κS * αMax ≤ 4 * sMax ^ 2) :
    subspaceSecondOrderCappedDecreaseFn θ αMax sMax κS εH α =
      subspaceSecondOrderDecreaseFn θ sMax κS εH α := by
  rw [subspaceSecondOrderCappedDecreaseFn_def, min_eq_left hα_le]
  refine min_eq_left ?_
  have hrew : ∀ t > 0, subspaceSecondOrderDecreaseFn θ sMax κS εH t =
      (θ * εH ^ 3 / 3) * (t ^ 2 / (2 * sMax ^ 2 + κS * t) ^ 3) := fun t ht ↦ by
    rw [subspaceSecondOrderDecreaseFn_def, ← stepRatio_eq ht]; ring
  rw [hrew α hα, hrew αMax (lt_of_lt_of_le hα hα_le)]
  exact mul_le_mul_of_nonneg_left (stepRatio_mono_of_mul_le hsMax hκS hα hα_le hcap) (by positivity)

/-! ### 3. Assumptions 2.2–2.4 and Theorem 6.1 (`main.tex:1026-1186`) -/

section SubspaceConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
  {P : Measure Ω} {cfg : GenericAlgConfig d} {κT κS LH fStar sMax εH δ₁ : ℝ} {N : ℕ}
  {μ : Measure (Matrix (Fin l) (Fin d) ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : ℕ → MeasurableSpace Ω} {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ}
  {sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l)}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}

/-- **Assumption 2.2 for subspace second-order R-ARC (`\label{eq:alphaLow:CBGN:secondOrder}`,
`main.tex:1026-1033`):** when `f` has `L_H`-Lipschitz continuous Hessian (`L_H > 0`), second-order
R-ARC satisfies `SatisfiesSuccessBelowThreshold` with `α_low = 2 * (1 - θ) / L_H`. -/
theorem IsRARCSecondOrderExecution.satisfiesSuccessBelowThreshold_subspace
    (hexec : IsRARCSecondOrderExecution P cfg κT κS μ f ℱ S sHat x α)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) :
    SatisfiesSuccessBelowThreshold (subspaceSecondOrderCrit f x S)
      (fun k ω ↦ IsSubspaceHessianTrueIter (S k ω) sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      α εH (rarcAlphaLow cfg.θ LH) :=
  hexec.satisfiesSuccessBelowThreshold _ _ hLH hLH_pos

/-- **Assumption 2.3 for subspace second-order R-ARC:**
for arbitrary `κS ≥ 0`, `subspaceSecondOrderCappedDecreaseFn` satisfies `SatisfiesModelDecrease`. -/
theorem subspaceSecondOrderCappedDecreaseFn_satisfiesModelDecrease (hl : 1 ≤ l)
    (hf : ContDiff ℝ 2 f) (hsMax : 0 < sMax) (hεH : 0 < εH)
    (hexec : IsRARCSecondOrderExecution P cfg κT κS μ f ℱ S sHat x α) :
    SatisfiesModelDecrease f (subspaceSecondOrderCrit f x S)
      (fun k ω ↦ IsSubspaceHessianTrueIter (S k ω) sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
      (subspaceSecondOrderCappedDecreaseFn cfg.θ cfg.αMax sMax κS) εH := by
  have hθ := cfg.hθ_pos; have hαMax := cfg.hαMax_pos; have hκS := hexec.hκS_nonneg
  have hrew : ∀ z₁ t, 0 < t →
      subspaceSecondOrderDecreaseFn cfg.θ sMax κS z₁ t =
        (cfg.θ * z₁ ^ 3 / 3) * (t ^ 2 / (2 * sMax ^ 2 + κS * t) ^ 3) := fun z₁ t ht ↦ by
    rw [subspaceSecondOrderDecreaseFn_def, ← stepRatio_eq ht]; ring
  rw [satisfiesModelDecrease_iff]
  refine ⟨fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun z₁ z₁' z₂ z₂' hz₁ hz₁' hz₂ hz₂' ↦ ?_,
    fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun k ω htrue hsucc hbef ↦ ?_⟩
  · rw [subspaceSecondOrderCappedDecreaseFn_def, subspaceSecondOrderDecreaseFn_def,
      subspaceSecondOrderDecreaseFn_def]
    have hmin : 0 ≤ min z₂ cfg.αMax := le_min hz₂ hαMax.le
    exact le_min (by positivity) (by positivity)
  · rw [subspaceSecondOrderCappedDecreaseFn_def, subspaceSecondOrderCappedDecreaseFn_def]
    set a := min z₂ cfg.αMax; set b := min z₂' cfg.αMax
    have ha : 0 < a := lt_min hz₂ hαMax
    have hab : a ≤ b := min_le_min hz₂' le_rfl
    have hb0 : 0 < b := lt_of_lt_of_le ha hab
    have hz₁'_pos : 0 < z₁' := lt_of_lt_of_le hz₁ hz₁'
    have hpow : z₁ ^ 3 ≤ z₁' ^ 3 := pow_le_pow_left₀ hz₁.le hz₁' 3
    have h1 : subspaceSecondOrderDecreaseFn cfg.θ sMax κS z₁ cfg.αMax ≤
        subspaceSecondOrderDecreaseFn cfg.θ sMax κS z₁' cfg.αMax := by
      rw [hrew z₁ cfg.αMax hαMax, hrew z₁' cfg.αMax hαMax]
      exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
    have h2 : min (subspaceSecondOrderDecreaseFn cfg.θ sMax κS z₁ a)
        (subspaceSecondOrderDecreaseFn cfg.θ sMax κS z₁ cfg.αMax) ≤
        subspaceSecondOrderDecreaseFn cfg.θ sMax κS z₁' b := by
      by_cases hcase : κS * b ≤ 4 * sMax ^ 2
      · refine (min_le_left _ _).trans ?_
        rw [hrew z₁ a ha, hrew z₁' b hb0]
        exact mul_le_mul (by gcongr) (stepRatio_mono_of_mul_le hsMax hκS ha hab hcase)
          (by positivity) (by positivity)
      · push Not at hcase
        refine (min_le_right _ _).trans ?_
        rw [hrew z₁ cfg.αMax hαMax, hrew z₁' b hb0]
        exact mul_le_mul (by gcongr)
          (stepRatio_anti_of_le_mul hsMax hκS hb0 (min_le_right _ _) hcase.le)
          (by positivity) (by positivity)
    exact le_min h2 ((min_le_right _ _).trans h1)
  · have hm2 : 0 < min z₂ cfg.αMax := lt_min hz₂ hαMax
    rw [subspaceSecondOrderCappedDecreaseFn_def, hrew z₁ (min z₂ cfg.αMax) hm2,
      hrew z₁ cfg.αMax hαMax]
    exact lt_min (mul_pos (by positivity) (div_pos (sq_pos_of_pos hm2) (pow_pos (by positivity) 3)))
      (mul_pos (by positivity) (div_pos (sq_pos_of_pos hαMax) (pow_pos (by positivity) 3)))
  · have hneg : minSymmEigenvalue (S k ω * hessianMatrix f (x k ω) * (S k ω)ᵀ) < -εH := by
      have h := beforeCriticality_iff.mp hbef k le_rfl
      rw [subspaceSecondOrderCrit_apply] at h; linarith
    have hraw := subspaceSecondOrderDecreaseFn_le_sub hl hf.contDiffAt hθ
      (hexec.hgen.α_pos k ω) hκS hsMax hεH (hexec.hstep k ω) hsucc htrue hneg
    rw [subspaceSecondOrderCappedDecreaseFn_def, min_eq_left (hexec.hgen.α_le_αMax k ω)]
    exact (min_le_left _ _).trans hraw

/-- When `κS = 0`, the uncapped `subspaceSecondOrderDecreaseFn` directly satisfies
`SatisfiesModelDecrease` globally on `(0, ∞)`. -/
theorem subspaceSecondOrderDecreaseFn_satisfiesModelDecrease_of_κS_eq_zero (hl : 1 ≤ l)
    (hf : ContDiff ℝ 2 f) (hsMax : 0 < sMax) (hεH : 0 < εH)
    (hexec : IsRARCSecondOrderExecution P cfg κT 0 μ f ℱ S sHat x α) :
    SatisfiesModelDecrease f (subspaceSecondOrderCrit f x S)
      (fun k ω ↦ IsSubspaceHessianTrueIter (S k ω) sMax)
      (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))
      x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
      (subspaceSecondOrderDecreaseFn cfg.θ sMax 0) εH := by
  have hθ := cfg.hθ_pos
  have hrew : ∀ z₁ t, 0 < t →
      subspaceSecondOrderDecreaseFn cfg.θ sMax 0 z₁ t =
        (cfg.θ * z₁ ^ 3 / 3) * (t ^ 2 / (2 * sMax ^ 2) ^ 3) := fun z₁ t ht ↦ by
    have hsr := stepRatio_eq (sMax := sMax) (κS := 0) ht
    simp only [zero_mul, add_zero] at hsr
    rw [subspaceSecondOrderDecreaseFn_def, add_zero]
    linear_combination (cfg.θ * z₁ ^ 3 / 3) * hsr
  rw [satisfiesModelDecrease_iff]
  refine ⟨fun z₁ z₂ hz₁ hz₂ ↦ by rw [subspaceSecondOrderDecreaseFn_def]; positivity,
    fun z₁ z₁' z₂ z₂' hz₁ hz₁' hz₂ hz₂' ↦ ?_,
    fun z₁ z₂ hz₁ hz₂ ↦ by
      rw [hrew z₁ z₂ hz₂]
      exact mul_pos (by positivity) (div_pos (sq_pos_of_pos hz₂) (by positivity)),
    fun k ω htrue hsucc hbef ↦ ?_⟩
  · have hz₁'_pos : 0 < z₁' := lt_of_lt_of_le hz₁ hz₁'
    rw [hrew z₁ z₂ hz₂, hrew z₁' z₂' (lt_of_lt_of_le hz₂ hz₂')]
    exact mul_le_mul (by gcongr)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz₂.le hz₂' 2) (by positivity))
      (by positivity) (by positivity)
  · have hneg : minSymmEigenvalue (S k ω * hessianMatrix f (x k ω) * (S k ω)ᵀ) < -εH := by
      have h := beforeCriticality_iff.mp hbef k le_rfl
      rw [subspaceSecondOrderCrit_apply] at h; linarith
    exact subspaceSecondOrderDecreaseFn_le_sub hl hf.contDiffAt hθ (hexec.hgen.α_pos k ω)
      le_rfl hsMax hεH (hexec.hstep k ω) hsucc htrue hneg

/-- **Assumption 2.4 for subspace second-order R-ARC (`main.tex:1140-1142`):** objective values are
monotonically non-increasing across iterations. -/
theorem IsRARCSecondOrderExecution.satisfiesMonotoneObjective_subspace
    (hexec : IsRARCSecondOrderExecution P cfg κT κS μ f ℱ S sHat x α) :
    SatisfiesMonotoneObjective f x :=
  hexec.satisfiesMonotoneObjective

/-- **Subspace second-order convergence of R-ARC (Theorem 6.1, `main.tex:1152-1186`, with corrected
`S_k ∇²f(x_k) S_kᵀ` criticality and globally monotone capped decrease function):** under scaled
Gaussian sketching (`δS = 1 / 16 < c / (c + 1)²`), `L_H`-Lipschitz Hessian, and `g(1 / 16, δ₁) > 0`,
R-ARC reaches `λ_min(S_k ∇²f(x_k) S_kᵀ) ≥ -ε_H` within `N` iterations with probability at least
`1 - exp (-(δ₁² / 2) * (1 - 1 / 16) * N)`. -/
theorem measureReal_rarc_subspaceSecondOrder_convergence [IsProbabilityMeasure P]
    (hl : 1 ≤ l) (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) (hεH : 0 < εH)
    (hexec : IsRARCSecondOrderExecution P cfg κT κS
      (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α)
    (hδS : (1 / 16 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁) (hg_pos : 0 < iterationPrefactor cfg.c (1 / 16 : ℝ) δ₁)
    (hN :
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l : ℝ)
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c (1 / 16 : ℝ) δ₁ *
        ((f cfg.x₀ - fStar) / subspaceSecondOrderCappedDecreaseFn cfg.θ cfg.αMax sMax κS εH
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) + (τ : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - (1 / 16 : ℝ)) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (subspaceSecondOrderCrit f x S) εH N ω} := by
  set sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l : ℝ)
  have hsMax_eq : 1 + Real.sqrt ((d : ℝ) / (l : ℝ)) +
      Real.sqrt (2 * Real.log (1 / (1 / 16 : ℝ)) / (l : ℝ)) = sMax := by
    have hlog_nn : 0 ≤ 2 * Real.log 16 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
    rw [show (1 / (1 / 16 : ℝ)) = 16 by norm_num, Real.sqrt_div (Nat.cast_nonneg d),
      Real.sqrt_div hlog_nn]
    dsimp only [sMax]; ring
  have hAA2 := hexec.satisfiesTrueProbAssumption_subspace hl (by norm_num : (0 : ℝ) < 1 / 16)
    ((δS_lt_one_fourth_of_lt_div_add_one_sq cfg.hc_pos hδS).trans (by norm_num))
  rw [hsMax_eq] at hAA2
  exact measureReal_reachesCriticalityBy_generic hexec.hgen hfStar hεH hAA2
    (hexec.satisfiesSuccessBelowThreshold_subspace hLH hLH_pos)
    (subspaceSecondOrderCappedDecreaseFn_satisfiesModelDecrease hl hf
      (by dsimp only [sMax]; positivity) hεH hexec)
    hexec.satisfiesMonotoneObjective_subspace hδ₁ hg_pos hN

/-- Specialization of Theorem 6.1 (`main.tex:1152-1186`) stated directly with the uncapped
decrease function `subspaceSecondOrderDecreaseFn` whenever `κS * cfg.αMax ≤ 4 * sMax²`. -/
theorem measureReal_rarc_subspaceSecondOrder_convergence_of_κS_le [IsProbabilityMeasure P]
    (hl : 1 ≤ l) (hf : ContDiff ℝ 2 f) (hfStar : ∀ y, fStar ≤ f y)
    (hLH : TauCeti.HasLipschitzHessian LH f) (hLH_pos : 0 < LH) (hεH : 0 < εH)
    (hexec : IsRARCSecondOrderExecution P cfg κT κS
      (Matrix.scaledGaussianMatrixMeasure l d) f ℱ S sHat x α)
    (hcap : κS * cfg.αMax ≤
      4 * (1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l : ℝ)) ^ 2)
    (hδS : (1 / 16 : ℝ) < (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2)
    (hδ₁ : 0 < δ₁) (hg_pos : 0 < iterationPrefactor cfg.c (1 / 16 : ℝ) δ₁)
    (hN :
      let sMax : ℝ := 1 + (Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log 16)) / Real.sqrt (l : ℝ)
      let τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
      iterationPrefactor cfg.c (1 / 16 : ℝ) δ₁ *
        ((f cfg.x₀ - fStar) / subspaceSecondOrderDecreaseFn cfg.θ sMax κS εH
          (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) + (τ : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - (1 / 16 : ℝ)) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy (subspaceSecondOrderCrit f x S) εH N ω} := by
  set τ : ℕ := tauAlpha cfg (rarcAlphaLow cfg.θ LH)
  have hα_pos : 0 < cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ) :=
    mul_pos cfg.α₀_pos (pow_pos cfg.hγ₁_pos (cfg.c + τ))
  have hα_le : cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ) ≤ cfg.αMax :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ cfg.hγ₁_pos.le cfg.hγ₁_lt_one.le) cfg.α₀_pos.le).trans
      ((mul_one cfg.α₀).le.trans cfg.α₀_le_αMax)
  have heq := subspaceSecondOrderCappedDecreaseFn_eq_of_mul_le cfg.hθ_pos
    (by positivity) hexec.hκS_nonneg hεH.le hα_pos hα_le hcap
  refine measureReal_rarc_subspaceSecondOrder_convergence hl hf hfStar hLH hLH_pos hεH hexec hδS
    hδ₁ hg_pos ?_
  dsimp only at hN ⊢
  rwa [heq]

end SubspaceConvergence

/-! ### 4. Source-errata counterexamples (`§6.1` and `§6.2`) -/

/-- **Counterexample to global monotonicity of `subspaceSecondOrderDecreaseFn`:** for any `θ,
sMax, κS, εH > 0`, taking
`α₁ = 4 sMax² / κS` and `α₂ = 8 sMax² / κS` yields `0 < α₁ < α₂` with
`subspaceSecondOrderDecreaseFn θ sMax κS εH α₂ < subspaceSecondOrderDecreaseFn θ sMax κS εH α₁`. -/
theorem exists_counterexample_secondOrderDecreaseFn_not_monotone
    {θ sMax κS εH : ℝ} (hθ : 0 < θ) (hsMax : 0 < sMax) (hκS : 0 < κS) (hεH : 0 < εH) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ α₁ < α₂ ∧
      subspaceSecondOrderDecreaseFn θ sMax κS εH α₂ <
        subspaceSecondOrderDecreaseFn θ sMax κS εH α₁ := by
  refine ⟨4 * sMax ^ 2 / κS, 8 * sMax ^ 2 / κS, by positivity, ?_, ?_⟩
  · have hpos : 0 < sMax ^ 2 / κS := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · have h1 : subspaceSecondOrderDecreaseFn θ sMax κS εH (4 * sMax ^ 2 / κS) =
        (2 / 81 : ℝ) * (θ * εH ^ 3 / (sMax ^ 2 * κS ^ 2)) := by
      rw [subspaceSecondOrderDecreaseFn_def]
      field_simp [hsMax.ne', hκS.ne']
      ring
    have h2 : subspaceSecondOrderDecreaseFn θ sMax κS εH (8 * sMax ^ 2 / κS) =
        (8 / 375 : ℝ) * (θ * εH ^ 3 / (sMax ^ 2 * κS ^ 2)) := by
      rw [subspaceSecondOrderDecreaseFn_def]
      field_simp [hsMax.ne', hκS.ne']
      ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

/-- **Counterexample to global monotonicity of `fullSpaceSecondOrderDecreaseFn`:** for any `θ,
sMax, κS, εH > 0` and positive curvature
factor `curvatureFactorM εS r l κH > 0`, `fullSpaceSecondOrderDecreaseFn` strictly decreases
between `α₁ = 4 sMax² / κS` and `α₂ = 8 sMax² / κS`. -/
theorem exists_counterexample_fullSpaceSecondOrderDecreaseFn_not_monotone
    {θ sMax κS εS : ℝ} {r l : ℕ} {κH εH : ℝ}
    (hθ : 0 < θ) (hsMax : 0 < sMax) (hκS : 0 < κS) (hεH : 0 < εH)
    (hm : 0 < curvatureFactorM εS r l κH) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ α₁ < α₂ ∧
      fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH α₂ <
        fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH α₁ := by
  obtain ⟨α₁, α₂, hα₁, hlt, hdec⟩ :=
    exists_counterexample_secondOrderDecreaseFn_not_monotone hθ hsMax hκS hεH
  refine ⟨α₁, α₂, hα₁, hlt, ?_⟩
  have hrel : ∀ α, fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH α =
      curvatureFactorM εS r l κH ^ 3 * subspaceSecondOrderDecreaseFn θ sMax κS εH α := fun α ↦ by
    rw [fullSpaceSecondOrderDecreaseFn_def, subspaceSecondOrderDecreaseFn_def]; ring
  rw [hrel α₂, hrel α₁]
  exact mul_lt_mul_of_pos_left hdec (pow_pos hm 3)

private lemma exists_unit_eigenvector_minSymmEigenvalue_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) :
    ∃ y : EuclideanSpace ℝ (Fin 2), ‖y‖ = 1 ∧
      ⟪y, A.toEuclideanLin y⟫_ℝ = minSymmEigenvalue A := by
  rw [minSymmEigenvalue_eq_eigenvaluesInc hA (by decide : 0 < 2),
    Matrix.IsHermitian.eigenvaluesInc_def]
  set j : Fin 2 := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))
    (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))).rev
  refine ⟨hA.eigenvectorBasis j, hA.eigenvectorBasis.orthonormal.1 j, ?_⟩
  have heig : A.toEuclideanLin (hA.eigenvectorBasis j) =
      (hA.eigenvalues j) • hA.eigenvectorBasis j := by
    ext a
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrFun (hA.mulVec_eigenvectorBasis j) a
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 j,
    one_pow, mul_one, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- **Counterexample to the transpose typo in Theorem 6.1 (`main.tex:1182`):**
for the symmetric matrix `H = diag(-1, 0)` and `S = !![0, 0; 1, 0]` (`‖S‖ = 1`),
`λ_min(S H Sᵀ) = -1 < -1/2` whereas `λ_min(Sᵀ H S) = 0 ≥ -1/2`, showing that the printed
`S_kᵀ ∇²f(x_k) S_k` condition is inequivalent to the Section 6.1 criticality condition
`λ_min(S_k ∇²f(x_k) S_kᵀ) ≥ -ε_H`. -/
theorem exists_counterexample_subspace_transpose_typo :
    ∃ (H S : Matrix (Fin 2) (Fin 2) ℝ),
      H.IsSymm ∧ ‖S‖ = 1 ∧
        minSymmEigenvalue (S * H * Sᵀ) = -1 ∧
        minSymmEigenvalue (Sᵀ * H * S) = 0 ∧
        minSymmEigenvalue (S * H * Sᵀ) < -(1 / 2 : ℝ) ∧
        -(1 / 2 : ℝ) ≤ minSymmEigenvalue (Sᵀ * H * S) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  have hH_symm : H.IsSymm := by simp [H, Matrix.IsSymm]
  have hSTS : Sᵀ * S = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
  have hS_norm : ‖S‖ = 1 := by
    have hsq : ‖S‖ * ‖S‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
        hSTS, Matrix.l2_opNorm_diagonal]
      have hle : ‖(![1, 0] : Fin 2 → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp
      have hge : (1 : ℝ) ≤ ‖(![1, 0] : Fin 2 → ℝ)‖ := by
        simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0
      linarith
    nlinarith [norm_nonneg S]
  have hSHST_eq : S * H * Sᵀ = Matrix.diagonal ![0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, H, Matrix.mul_apply, Matrix.vecMul_diagonal]
  have hSTHS_eq : Sᵀ * H * S = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, H, Matrix.mul_apply]
  have hSHST_eig : minSymmEigenvalue (S * H * Sᵀ) = -1 := by
    rw [hSHST_eq]
    have hD_herm : (Matrix.diagonal ![(0 : ℝ), -1]).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp
    have hle : minSymmEigenvalue (Matrix.diagonal ![(0 : ℝ), -1]) ≤ -1 := by
      rw [minSymmEigenvalue_eq_eigenvaluesInc hD_herm (by decide : 0 < 2)]
      let u : Fin 2 → ℝ := ![0, 1]
      have hu : u ≠ 0 := fun h0 ↦ by simpa [u] using congrFun h0 1
      have hrq : Matrix.rayleighQuotient (Matrix.diagonal ![(0 : ℝ), -1]) u = -1 := by
        rw [Matrix.rayleighQuotient_def]
        simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (hD_herm.eigenvaluesInc_zero_le_rayleighQuotient hu).trans_eq hrq
    have hge : -1 ≤ minSymmEigenvalue (Matrix.diagonal ![(0 : ℝ), -1]) := by
      obtain ⟨y, hy_norm, hy_eig⟩ := exists_unit_eigenvector_minSymmEigenvalue_fin2 hD_herm
      have hysq : (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq y
        rw [hy_norm, one_pow, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hquad : ⟪y, (Matrix.diagonal ![(0 : ℝ), -1]).toEuclideanLin y⟫_ℝ = -(y.ofLp 1) ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        ring
      rw [← hy_eig, hquad]
      nlinarith [sq_nonneg (y.ofLp 0)]
    linarith
  have hSTHS_eig : minSymmEigenvalue (Sᵀ * H * S) = 0 := by
    rw [hSTHS_eq]
    have h0_herm : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by simp [Matrix.IsHermitian]
    obtain ⟨y, _, hy_eig⟩ := exists_unit_eigenvector_minSymmEigenvalue_fin2 h0_herm
    rw [← hy_eig]; simp
  refine ⟨H, S, hH_symm, hS_norm, hSHST_eig, hSTHS_eig, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2501_09734
