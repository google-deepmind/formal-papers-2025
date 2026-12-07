module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Babenko, V. Kolesnyk, O. Kovalenko,
   "Some optimal recovery problems for operators on classes of L-space valued functions",
   arXiv:2508.18747 (v1), https://arxiv.org/abs/2508.18747v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2508_18747.Integration
public import Papers.arxiv_2508_18747.DualDeviation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Integral Ostrowski Inequalities and Pointwise Optimal Recovery

Integral Ostrowski and dual Ostrowski inequalities for `setLIntegral`, optimal recovery of the
$L$-space integral on $H^\omega(T, X)$ from Voronoi cell samples, and optimal recovery of
$\lambda(f(t))$ and $P(f(t))$ from weighted and mean-value measurements under standard Lean axioms
(`arXiv:2508.18747v1`).

## Main declarations
* `ostrowski_ineq_setLIntegral`, `sSup_ostrowski_setLIntegral_eq`,
  `iSup_edist_ostrowski_setLIntegral_eq`, `isChiAveraging_integralFunctional`,
  `satisfiesSignedDecomp_lIntegral`, `dual_ostrowski_ineq_setLIntegral_le`,
  `sSup_dual_ostrowski_setLIntegral_eq`, `iSup_edist_dual_ostrowski_setLIntegral_eq`.
* `hoelderBMFSet`, `integralRecoveryMethod`, `pointEvalInfo`,
  `recoveryError_integralRecoveryMethod_le`, `optimalRecoveryError_integral_eq`,
  `isOptimalRecoveryMethod_integralRecoveryMethod`.
* `weightedMeasurementInfo`, `meanValueInfo`, `optimalRecoveryError_pointEval_le`,
  `optimalRecoveryError_pointEval_eq_of_compat`, `optimalRecoveryError_pointEval_eq_of_n_eq_one`,
  `optimalRecoveryError_meanValue_le`, `corollary3_eq_of_compat`, `corollary3_eq_of_n_eq_one`,
  `erratum1_literal_formula_fails`, `erratum2_corollary3_strict_ineq_n_two`,
  `erratum2_theorem5_strict_ineq_n_two`, `corollary3_compat_nonvacuous_n_two`.

## Source correspondence
* Section 3 (Corollary 1, `output.tex:427`, and Corollary 2): `ostrowski_ineq_setLIntegral`,
  `sSup_ostrowski_setLIntegral_eq`, `dual_ostrowski_ineq_setLIntegral_le`,
  `sSup_dual_ostrowski_setLIntegral_eq`.
* Section 4.2 (Theorem 4): `integralRecoveryMethod`, `optimalRecoveryError_integral_eq`,
  `isOptimalRecoveryMethod_integralRecoveryMethod`.
* Section 4.3: `optimalRecoveryError_pointEval_le`,
  `optimalRecoveryError_pointEval_eq_of_compat`, `optimalRecoveryError_pointEval_eq_of_n_eq_one`,
  `optimalRecoveryError_meanValue_le`, `corollary3_eq_of_compat`, `corollary3_eq_of_n_eq_one`.

## Formalization Notes
* Section 4.3 (`output.tex:593`): `Φ*(I(f)) = φ(χ_{i*}) • Λ_{i*}(χ_{i*} • f)` multiplies by
  `φ(χ_{i*})` rather than `(φ(χ_{i*}))⁻¹`; see `erratum1_literal_formula_fails`.
* Section 4.3 (`output.tex:591, 618`): For `n ≥ 2`, the equality claims in Theorem 5 and
  Corollary 3 require multi-measurement compatibility; see `erratum2_corollary3_strict_ineq_n_two`
  and `erratum2_theorem5_strict_ineq_n_two`.
-/

public section

open Filter TopologicalSpace
open MeasureTheory (Measure IsFiniteMeasure)
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_18747

/-! ### 1. Integral Ostrowski Inequality and Sharpness -/

section Ostrowski

private lemma one_smulFun_eq {T X : Type*} [MeasurableSpace T] [MetricSpace X]
    [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X] (f : BoundedMeasurableFun T X) :
    (BoundedMeasurableFun.const T (1 : ℝ)).smulFun f = f :=
  BoundedMeasurableFun.ext fun _ ↦ by simp

private lemma one_mul_omegaDistProfile {T : Type*} [MetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (ω : ModulusOfContinuity) (t : T) :
    BoundedMeasurableFun.const T (1 : ℝ) * omegaDistProfile ω t = omegaDistProfile ω t :=
  BoundedMeasurableFun.ext fun _ ↦ by simp

variable {T X : Type*}
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  {ω : ModulusOfContinuity}

/-- Integral Ostrowski inequality: for `f ∈ H^ω(T, X)` and `0 < μ Q`, the normalized set integral
approximates `P (f t)` within `(μ.real Q)⁻¹ * ∫ s in Q, ω (dist t s) ∂μ`. -/
theorem ostrowski_ineq_setLIntegral (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {Q : Set T} (hQpos : 0 < μ Q) (t : T)
    {f : T → X} (hf : f ∈ hoelderClass ω T X) :
    dist (P (f t)) ((μ.real Q)⁻¹ • setLIntegral P μ Q (BoundedMeasurableFun.ofHoelder hf)) ≤
      (μ.real Q)⁻¹ * ∫ s in Q, ω (dist t s) ∂μ := by
  have hQr : 0 < μ.real Q := ENNReal.toReal_pos hQpos.ne' (MeasureTheory.measure_ne_top μ Q)
  simpa [integralFunctional_const, integralFunctional_apply, one_smulFun_eq,
    one_mul_omegaDistProfile] using measuring_device_deviation_le (ω := ω)
    (isLambdaPhiOperator_setLIntegral P μ Q) (χ := BoundedMeasurableFun.const T (1 : ℝ))
    (fun _ ↦ by simp) (by simpa [integralFunctional_const] using hQr) t hf

/-- Extended-metric (`edist`) form of `ostrowski_ineq_setLIntegral`. -/
theorem edist_ostrowski_ineq_setLIntegral (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {Q : Set T} (hQpos : 0 < μ Q) (t : T)
    {f : T → X} (hf : f ∈ hoelderClass ω T X) :
    edist (P (f t)) ((μ.real Q)⁻¹ • setLIntegral P μ Q (BoundedMeasurableFun.ofHoelder hf)) ≤
      ENNReal.ofReal ((μ.real Q)⁻¹ * ∫ s in Q, ω (dist t s) ∂μ) := by
  rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (ostrowski_ineq_setLIntegral P μ hQpos t hf)

/-- Sharpness of the integral Ostrowski inequality in `ℝ` whenever `X^c ≠ {0}`. -/
theorem sSup_ostrowski_setLIntegral_eq (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {Q : Set T} (hQpos : 0 < μ Q) (t : T)
    (hex : ∃ x : X, IsConvexElem x ∧ x ≠ 0) :
    sSup {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      r = dist (P (f t))
        ((μ.real Q)⁻¹ • setLIntegral P μ Q (BoundedMeasurableFun.ofHoelder hf))} =
      (μ.real Q)⁻¹ * ∫ s in Q, ω (dist t s) ∂μ := by
  rcases hex with ⟨x, hxc, hne⟩
  have hQr : 0 < μ.real Q := ENNReal.toReal_pos hQpos.ne' (MeasureTheory.measure_ne_top μ Q)
  simpa [integralFunctional_const, integralFunctional_apply, one_smulFun_eq,
    one_mul_omegaDistProfile] using sSup_measuring_device_deviation_eq (ω := ω)
    (isLambdaPhiOperator_setLIntegral P μ Q) (χ := BoundedMeasurableFun.const T (1 : ℝ))
    (fun _ ↦ by simp) (by simpa [integralFunctional_const] using hQr) t
    (P.exists_isLambdaExtremalSeq_of_ne_zero hxc hne)

/-- Sharpness of the integral Ostrowski inequality in `ℝ≥0∞` whenever `X^c ≠ {0}`. -/
theorem iSup_edist_ostrowski_setLIntegral_eq (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {Q : Set T} (hQpos : 0 < μ Q) (t : T)
    (hex : ∃ x : X, IsConvexElem x ∧ x ≠ 0) :
    (⨆ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      edist (P (f t))
        ((μ.real Q)⁻¹ • setLIntegral P μ Q (BoundedMeasurableFun.ofHoelder hf))) =
      ENNReal.ofReal ((μ.real Q)⁻¹ * ∫ s in Q, ω (dist t s) ∂μ) := by
  rcases hex with ⟨x, hxc, hne⟩
  have hQr : 0 < μ.real Q := ENNReal.toReal_pos hQpos.ne' (MeasureTheory.measure_ne_top μ Q)
  simpa [integralFunctional_const, integralFunctional_apply, one_smulFun_eq,
    one_mul_omegaDistProfile] using iSup_edist_measuring_device_deviation_eq (ω := ω)
    (isLambdaPhiOperator_setLIntegral P μ Q) (χ := BoundedMeasurableFun.const T (1 : ℝ))
    (fun _ ↦ by simp) (by simpa [integralFunctional_const] using hQr) t
    (P.exists_isLambdaExtremalSeq_of_ne_zero hxc hne)

end Ostrowski

/-! ### 2. Integral $\chi$-Averaging, Signed Decomposition, and Corollary 2 -/

section IntegralChiAveraging

/-- `integralFunctional μ Q` is `χ`-averaging for any `χ` with `integralFunctional μ Q χ ≠ 0`. -/
theorem isChiAveraging_integralFunctional_of_ne_zero {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasure μ] (Q : Set T) {χ : BoundedMeasurableFun T ℝ}
    (hχ : integralFunctional μ Q χ ≠ 0) : IsChiAveraging (integralFunctional μ Q) χ := by
  refine isChiAveraging_iff.mpr ⟨hχ, fun u _ ↦ ?_⟩
  let φ := integralFunctional μ Q; let ψ := centeredProfile φ χ u
  have h1 : ψ.posPart * χ - ψ.negPart * χ = ψ * χ := BoundedMeasurableFun.ext fun s ↦ by
    simp only [BoundedMeasurableFun.sub_apply, BoundedMeasurableFun.mul_apply,
      BoundedMeasurableFun.posPart_apply, BoundedMeasurableFun.negPart_apply, ← sub_mul,
      posPart_sub_negPart]
  have h2 : ψ * χ = u * χ - ((φ χ)⁻¹ * φ (u * χ)) • χ := BoundedMeasurableFun.ext fun s ↦ by
    simp only [ψ, BoundedMeasurableFun.mul_apply, centeredProfile_apply,
      BoundedMeasurableFun.sub_apply, BoundedMeasurableFun.smul_apply, smul_eq_mul, sub_mul,
      mul_assoc]
  refine sub_eq_zero.mp ?_
  rw [← integralFunctional_sub, h1, h2, integralFunctional_sub, integralFunctional_smul]
  change φ (u * χ) - ((φ χ)⁻¹ * φ (u * χ)) * φ χ = 0
  rw [mul_right_comm, inv_mul_cancel₀ hχ, one_mul, sub_self]

/-- `integralFunctional μ Set.univ` is `(indicatorOne hQ)`-averaging for `0 < μ.real Q`. -/
theorem isChiAveraging_integralFunctional {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [IsFiniteMeasure μ] {Q : Set T} (hQ : MeasurableSet Q) (hQpos : 0 < μ.real Q) :
    IsChiAveraging (integralFunctional μ Set.univ) (BoundedMeasurableFun.indicatorOne hQ) :=
  isChiAveraging_integralFunctional_of_ne_zero μ Set.univ
    (by rw [integralFunctional_univ_indicatorOne μ hQ]; exact hQpos.ne')

/-- Set-restricted signed-lift decomposition for `setLIntegral P μ Q`. -/
theorem satisfiesSignedDecomp_setLIntegral {T X : Type*} [MeasurableSpace T]
    [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
    (P : ConvexifyingOperator X) (μ : Measure T) [IsFiniteMeasure μ] (Q : Set T) :
    SatisfiesSignedDecomp P (integralFunctional μ Q) (setLIntegral P μ Q) := by
  refine satisfiesSignedDecomp_iff.mpr fun x hxc hxi u ↦ ?_
  rw [setLIntegral_signedLift_eq_add P μ Q u hxi hxc, P.apply_eq_self_of_isConvexElem hxc,
    P.apply_eq_self_of_isConvexElem (hxi.isConvexElem_invElem hxc).2]
  simp only [integralFunctional_apply, BoundedMeasurableFun.posPart_apply,
    BoundedMeasurableFun.negPart_apply]

/-- `lIntegral P μ` satisfies `SatisfiesSignedDecomp` for `P` and `integralFunctional μ Set.univ`.
-/
theorem satisfiesSignedDecomp_lIntegral {T X : Type*} [MeasurableSpace T]
    [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
    (P : ConvexifyingOperator X) (μ : Measure T) [IsFiniteMeasure μ] :
    SatisfiesSignedDecomp P (integralFunctional μ Set.univ) (lIntegral P μ) := by
  simpa [funext (setLIntegral_univ P μ)] using satisfiesSignedDecomp_setLIntegral P μ Set.univ

end IntegralChiAveraging

section Corollary2

variable {T X : Type*}
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  {ω : ModulusOfContinuity}

/-- Dual Ostrowski upper bound: if `f ∈ H^ω(T, X)` and `∫_Q f dμ = 0`, then
`dist (P (f t)) 0 ≤ (μ.real Q)⁻¹ * ∫ s in Q, ω (dist t s) ∂μ`. -/
theorem dual_ostrowski_ineq_setLIntegral_le (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {Q : Set T} (hQpos : 0 < μ Q) (t : T)
    {f : T → X} (hf : f ∈ hoelderClass ω T X)
    (hzero : setLIntegral P μ Q (BoundedMeasurableFun.ofHoelder hf) = 0) :
    dist (P (f t)) 0 ≤ (μ.real Q)⁻¹ * ∫ s in Q, ω (dist t s) ∂μ := by
  simpa [hzero] using ostrowski_ineq_setLIntegral P μ hQpos t hf

/-- Exact dual Ostrowski supremum in `ℝ` whenever `X^inv ∩ X^c ≠ {0}`. -/
theorem sSup_dual_ostrowski_setLIntegral_eq (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {Q : Set T} (hQ : MeasurableSet Q) (hQpos : 0 < μ Q) (t : T)
    (hex : ∃ x : X, IsInvertibleElem x ∧ IsConvexElem x ∧ x ≠ 0) :
    sSup {r : ℝ | ∃ (f : T → X) (hf : f ∈ hoelderClass ω T X),
      setLIntegral P μ Q (BoundedMeasurableFun.ofHoelder hf) = 0 ∧ r = dist (P (f t)) 0} =
      (μ.real Q)⁻¹ * ∫ s in Q, ω (dist t s) ∂μ := by
  rcases hex with ⟨x, hxi, hxc, hne⟩
  have hQr : 0 < μ.real Q := ENNReal.toReal_pos hQpos.ne' (MeasureTheory.measure_ne_top μ Q)
  have heq := sSup_dual_measuring_device_deviation_eq (ω := ω)
    (isLambdaPhiOperator_lIntegral P μ) (fun s ↦ by by_cases hs : s ∈ Q <;> simp [hs])
    (by simpa [integralFunctional_univ_indicatorOne μ hQ] using hQr)
    (isChiAveraging_integralFunctional μ hQ hQr) (satisfiesSignedDecomp_lIntegral P μ) t
    (P.exists_dualExtremal_seq_of_ne_zero hxi hxc hne)
  rw [integralFunctional_univ_indicatorOne μ hQ, integralFunctional_univ_indicatorOne_mul μ hQ,
    integralFunctional_apply] at heq
  simp_rw [setLIntegral_indicator_smulFun P μ hQ, omegaDistProfile_apply] at heq; exact heq

/-- Exact dual Ostrowski supremum in `ℝ≥0∞` whenever `X^inv ∩ X^c ≠ {0}`. -/
theorem iSup_edist_dual_ostrowski_setLIntegral_eq (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {Q : Set T} (hQ : MeasurableSet Q) (hQpos : 0 < μ Q) (t : T)
    (hex : ∃ x : X, IsInvertibleElem x ∧ IsConvexElem x ∧ x ≠ 0) :
    (⨆ (f : T → X) (hf : f ∈ hoelderClass ω T X)
      (_ : setLIntegral P μ Q (BoundedMeasurableFun.ofHoelder hf) = 0),
      edist (P (f t)) 0) =
      ENNReal.ofReal ((μ.real Q)⁻¹ * ∫ s in Q, ω (dist t s) ∂μ) := by
  rcases hex with ⟨x, hxi, hxc, hne⟩
  have hQr : 0 < μ.real Q := ENNReal.toReal_pos hQpos.ne' (MeasureTheory.measure_ne_top μ Q)
  have heq := iSup_edist_dual_measuring_device_deviation_eq (ω := ω)
    (isLambdaPhiOperator_lIntegral P μ) (fun s ↦ by by_cases hs : s ∈ Q <;> simp [hs])
    (by simpa [integralFunctional_univ_indicatorOne μ hQ] using hQr)
    (isChiAveraging_integralFunctional μ hQ hQr) (satisfiesSignedDecomp_lIntegral P μ) t
    (P.exists_dualExtremal_seq_of_ne_zero hxi hxc hne)
  rw [integralFunctional_univ_indicatorOne μ hQ, integralFunctional_univ_indicatorOne_mul μ hQ,
    integralFunctional_apply] at heq
  simp_rw [setLIntegral_indicator_smulFun P μ hQ, omegaDistProfile_apply] at heq; exact heq

end Corollary2

/-! ### 3. Optimal Recovery of the Integral -/

section IntegralRecoveryDefs

/-- Hölder class `H^ω(T, X)` bundled inside `BoundedMeasurableFun T X`. -/
def hoelderBMFSet (ω : ModulusOfContinuity) (T X : Type*)
    [PseudoMetricSpace T] [MeasurableSpace T] [MetricSpace X] : Set (BoundedMeasurableFun T X) :=
  {f : BoundedMeasurableFun T X | (f : T → X) ∈ hoelderClass ω T X}

theorem hoelderBMFSet_def (ω : ModulusOfContinuity) (T X : Type*)
    [PseudoMetricSpace T] [MeasurableSpace T] [MetricSpace X] :
    hoelderBMFSet ω T X = {f : BoundedMeasurableFun T X | (f : T → X) ∈ hoelderClass ω T X} := by
  rfl

@[simp, grind =] theorem mem_hoelderBMFSet_iff {ω : ModulusOfContinuity} {T X : Type*}
    [PseudoMetricSpace T] [MeasurableSpace T] [MetricSpace X] {f : BoundedMeasurableFun T X} :
    f ∈ hoelderBMFSet ω T X ↔ (f : T → X) ∈ hoelderClass ω T X := by rfl

variable {T X : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- Voronoi-cell quadrature recovery method `Φ*(y) = ∑ i, μ.real (Tᵢ ∩ Q) • yᵢ`. -/
noncomputable def integralRecoveryMethod [AddCommMonoid X] [DistribMulAction ℝ X] {n : ℕ}
    (μ : Measure T) (x : Fin n → T) (Q : Set T) (y : Fin n → X) : X :=
  ∑ i : Fin n, μ.real (voronoiCell x i ∩ Q) • y i

theorem integralRecoveryMethod_def [AddCommMonoid X] [DistribMulAction ℝ X] {n : ℕ}
    (μ : Measure T) (x : Fin n → T) (Q : Set T) (y : Fin n → X) :
    integralRecoveryMethod μ x Q y = ∑ i : Fin n, μ.real (voronoiCell x i ∩ Q) • y i := by rfl

@[simp, grind =] theorem integralRecoveryMethod_apply [AddCommMonoid X] [DistribMulAction ℝ X]
    {n : ℕ} (μ : Measure T) (x : Fin n → T) (Q : Set T) (y : Fin n → X) :
    integralRecoveryMethod μ x Q y = ∑ i : Fin n, μ.real (voronoiCell x i ∩ Q) • y i := by rfl

/-- Point-evaluation information operator `I(f) = (P(f(x₁)), …, P(f(xₙ)))`. -/
def pointEvalInfo [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] {n : ℕ}
    (P : ConvexifyingOperator X) (x : Fin n → T) {ω : ModulusOfContinuity}
    (f : hoelderBMFSet ω T X) : Fin n → X :=
  fun i ↦ P (f.1 (x i))

theorem pointEvalInfo_def [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] {n : ℕ}
    (P : ConvexifyingOperator X) (x : Fin n → T) {ω : ModulusOfContinuity}
    (f : hoelderBMFSet ω T X) : pointEvalInfo P x f = fun i ↦ P (f.1 (x i)) := by rfl

@[simp, grind =] theorem pointEvalInfo_apply [MetricSpace X] [AddCommMonoid X]
    [DistribMulAction ℝ X] {n : ℕ} (P : ConvexifyingOperator X) (x : Fin n → T)
    {ω : ModulusOfContinuity} (f : hoelderBMFSet ω T X) (i : Fin n) :
    pointEvalInfo P x f i = P (f.1 (x i)) := by rfl

end IntegralRecoveryDefs

section IntegralRecovery

private lemma integral_min_omega_nonneg {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]
    {ω : ModulusOfContinuity} {n : ℕ} [NeZero n] (μ : Measure T) (Q : Set T) (x : Fin n → T) :
    0 ≤ ∫ t in Q, (⨅ i : Fin n, ω (dist (x i) t)) ∂μ :=
  MeasureTheory.integral_nonneg fun _ ↦ le_ciInf fun _ ↦ ω.apply_nonneg dist_nonneg

variable {T X : Type*}
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  {ω : ModulusOfContinuity}

/-- The Voronoi quadrature method `integralRecoveryMethod` achieves recovery error at most
`∫_Q min_i ω(dist (x i) t) dμ` in any $L$-space `X`. -/
theorem recoveryError_integralRecoveryMethod_le (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} [NeZero n] (x : Fin n → T) {Q : Set T} (hQ : IsCompact Q) :
    recoveryError (setLIntegral P μ Q) (hoelderBMFSet ω T X) (pointEvalInfo P x)
        (integralRecoveryMethod μ x Q) ≤
      ENNReal.ofReal (∫ t in Q, (⨅ i : Fin n, ω (dist (x i) t)) ∂μ) := by
  rw [recoveryError_le_ofReal_iff (integral_min_omega_nonneg μ Q x)]
  intro f hf
  have hof : BoundedMeasurableFun.ofHoelder hf = f :=
    BoundedMeasurableFun.ext (BoundedMeasurableFun.ofHoelder_apply hf)
  have hcell : ∀ i : Fin n, dist (setLIntegral P μ (voronoiCell x i ∩ Q) f)
      (μ.real (voronoiCell x i ∩ Q) • P (f (x i))) ≤
      ∫ s in voronoiCell x i ∩ Q, ω (dist (x i) s) ∂μ := fun i ↦ by
    by_cases hμ0 : μ (voronoiCell x i ∩ Q) = 0
    · have hzeroL : setLIntegral P μ (voronoiCell x i ∩ Q) f = 0 := dist_le_zero.mp <| by
        have hle := dist_setLIntegral_le P μ (voronoiCell x i ∩ Q) f 0
        rwa [setLIntegral_zero, MeasureTheory.Measure.restrict_eq_zero.mpr hμ0,
          MeasureTheory.integral_zero_measure] at hle
      rw [hzeroL, show μ.real (voronoiCell x i ∩ Q) = 0 by
        simp [MeasureTheory.measureReal_def, hμ0], zero_smul_semilinear, dist_self]
      exact MeasureTheory.integral_nonneg fun _ ↦ ω.apply_nonneg dist_nonneg
    · have hQr : 0 < μ.real (voronoiCell x i ∩ Q) :=
        ENNReal.toReal_pos hμ0 (MeasureTheory.measure_ne_top μ _)
      have host := ostrowski_ineq_setLIntegral P μ (pos_iff_ne_zero.mpr hμ0) (x i) hf
      rw [hof] at host
      have hsmul : μ.real (voronoiCell x i ∩ Q) • ((μ.real (voronoiCell x i ∩ Q))⁻¹ •
          setLIntegral P μ (voronoiCell x i ∩ Q) f) = setLIntegral P μ (voronoiCell x i ∩ Q) f := by
        rw [smul_smul, mul_inv_cancel₀ hQr.ne', one_smul]
      calc dist (setLIntegral P μ (voronoiCell x i ∩ Q) f)
            (μ.real (voronoiCell x i ∩ Q) • P (f (x i)))
          = μ.real (voronoiCell x i ∩ Q) * dist (P (f (x i))) ((μ.real (voronoiCell x i ∩ Q))⁻¹ •
              setLIntegral P μ (voronoiCell x i ∩ Q) f) := by
            conv_lhs => rw [← hsmul]
            rw [IsLSpace.dist_smul_eq, abs_of_pos hQr, dist_comm]
        _ ≤ μ.real (voronoiCell x i ∩ Q) * ((μ.real (voronoiCell x i ∩ Q))⁻¹ *
              ∫ s in voronoiCell x i ∩ Q, ω (dist (x i) s) ∂μ) :=
            mul_le_mul_of_nonneg_left host hQr.le
        _ = ∫ s in voronoiCell x i ∩ Q, ω (dist (x i) s) ∂μ := by
            rw [← mul_assoc, mul_inv_cancel₀ hQr.ne', one_mul]
  have hsum : (∑ i : Fin n, ∫ s in voronoiCell x i ∩ Q, ω (dist (x i) s) ∂μ) =
      ∫ t in Q, (⨅ j : Fin n, ω (dist (x j) t)) ∂μ := by
    let u_min := BoundedMeasurableFun.ofHoelder (infi_omega_dist_mem_hoelderClass (ω := ω) x)
    have hcongr : ∀ i : Fin n, ∫ s in voronoiCell x i ∩ Q, ω (dist (x i) s) ∂μ =
        ∫ s in voronoiCell x i ∩ Q, (⨅ j : Fin n, ω (dist (x j) s)) ∂μ := fun i ↦
      MeasureTheory.setIntegral_congr_fun
        ((measurableSet_voronoiCell x i).inter hQ.measurableSet)
        fun _ hs ↦ omega_eq_infi_of_mem_voronoiCell ω hs.1
    simp_rw [hcongr]
    simpa [setLIntegral_id_eq_setIntegral, u_min] using
      (setLIntegral_eq_sum_inter_of_partition (ConvexifyingOperator.id ℝ) μ Q
        (measurableSet_voronoiCell x) (pairwiseDisjoint_voronoiCell x)
        (iUnion_voronoiCell_eq_univ x) u_min).symm
  calc dist (setLIntegral P μ Q f) (integralRecoveryMethod μ x Q (pointEvalInfo P x ⟨f, hf⟩))
      = dist (∑ i : Fin n, setLIntegral P μ (voronoiCell x i ∩ Q) f)
          (∑ i : Fin n, μ.real (voronoiCell x i ∩ Q) • P (f (x i))) := by
        rw [setLIntegral_eq_sum_inter_of_partition P μ Q (measurableSet_voronoiCell x)
          (pairwiseDisjoint_voronoiCell x) (iUnion_voronoiCell_eq_univ x) f,
          integralRecoveryMethod_apply]; rfl
    _ ≤ ∑ i : Fin n, dist (setLIntegral P μ (voronoiCell x i ∩ Q) f)
          (μ.real (voronoiCell x i ∩ Q) • P (f (x i))) := dist_sum_sum_le Finset.univ _ _
    _ ≤ ∑ i : Fin n, ∫ s in voronoiCell x i ∩ Q, ω (dist (x i) s) ∂μ :=
        Finset.sum_le_sum fun i _ ↦ hcell i
    _ = ∫ t in Q, (⨅ i : Fin n, ω (dist (x i) t)) ∂μ := hsum

/-- Lower bound on optimal recovery of `setLIntegral P μ Q` under `X^inv ∩ X^c ≠ {0}`. -/
theorem le_optimalRecoveryError_integral (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} [NeZero n] (x : Fin n → T) (Q : Set T)
    (hex : ∃ y : X, IsInvertibleElem y ∧ IsConvexElem y ∧ y ≠ 0) :
    ENNReal.ofReal (∫ t in Q, (⨅ i : Fin n, ω (dist (x i) t)) ∂μ) ≤
      optimalRecoveryError (setLIntegral P μ Q) (hoelderBMFSet ω T X) (pointEvalInfo P x) := by
  rcases hex with ⟨y₀, hy₀i, hy₀c, hy₀ne⟩
  rcases exists_invertible_convex_unit_of_ne_zero hy₀i hy₀c hy₀ne with ⟨y, hyi, hyc, hyd⟩
  let u := BoundedMeasurableFun.ofHoelder (infi_omega_dist_mem_hoelderClass (ω := ω) x)
  have hu : ∀ t : T, 0 ≤ u t := fun _ ↦ by
    rw [BoundedMeasurableFun.ofHoelder_apply]
    exact le_ciInf fun _ ↦ ω.apply_nonneg dist_nonneg
  have hu_eq : (u : T → ℝ) = fun t ↦ ⨅ i, ω (dist (x i) t) :=
    funext (BoundedMeasurableFun.ofHoelder_apply _)
  have hf_mem : (u.smulConst y : T → X) ∈ hoelderClass ω T X := by
    rw [funext (u.smulConst_apply y), hu_eq]
    exact nonneg_smul_mem_hoelderClass (infi_omega_dist_mem_hoelderClass x)
      (fun _ ↦ le_ciInf fun _ ↦ ω.apply_nonneg dist_nonneg) hyc hyd.le
  have hg_mem : (u.smulConst (invElem y) : T → X) ∈ hoelderClass ω T X := by
    rw [funext (u.smulConst_apply (invElem y)), hu_eq]
    exact nonneg_smul_mem_hoelderClass (infi_omega_dist_mem_hoelderClass x)
      (fun _ ↦ le_ciInf fun _ ↦ ω.apply_nonneg dist_nonneg)
      (hyi.isConvexElem_invElem hyc).2 (dist_invElem_zero hyi ▸ hyd.le)
  have hinfo : pointEvalInfo P x ⟨u.smulConst y, hf_mem⟩ =
      pointEvalInfo P x ⟨u.smulConst (invElem y), hg_mem⟩ := by
    ext i; simp [pointEvalInfo_apply, u, infi_omega_dist_apply_self]
  have hlow := ofReal_half_dist_le_optimalRecoveryError (Λ := setLIntegral P μ Q)
    (W := hoelderBMFSet ω T X) (I := pointEvalInfo P x)
    (mem_hoelderBMFSet_iff.mpr hf_mem) (mem_hoelderBMFSet_iff.mpr hg_mem) hinfo
  have hint_f : setLIntegral P μ Q (u.smulConst y) =
      (∫ t in Q, (⨅ i : Fin n, ω (dist (x i) t)) ∂μ) • y := by
    rw [setLIntegral_smulConst P μ Q hu y, P.apply_eq_self_of_isConvexElem hyc]; simp [hu_eq]
  have hint_g : setLIntegral P μ Q (u.smulConst (invElem y)) =
      (∫ t in Q, (⨅ i : Fin n, ω (dist (x i) t)) ∂μ) • invElem y := by
    rw [setLIntegral_smulConst P μ Q hu (invElem y),
      P.apply_eq_self_of_isConvexElem (hyi.isConvexElem_invElem hyc).2]; simp [hu_eq]
  have hdist : dist (setLIntegral P μ Q (u.smulConst y))
      (setLIntegral P μ Q (u.smulConst (invElem y))) / 2 =
      ∫ t in Q, (⨅ i : Fin n, ω (dist (x i) t)) ∂μ := by
    rw [hint_f, hint_g, IsLSpace.dist_smul_eq, abs_of_nonneg (integral_min_omega_nonneg μ Q x),
      dist_self_invElem_eq_two_mul hyi hyc, hyd, mul_one]; ring
  simpa [hdist] using hlow

/-- Exact optimal recovery error for the $L$-space integral `setLIntegral P μ Q` on `H^ω(T, X)`
given `pointEvalInfo P x` when `X^inv ∩ X^c ≠ {0}`. -/
theorem optimalRecoveryError_integral_eq (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} [NeZero n] (x : Fin n → T) {Q : Set T} (hQ : IsCompact Q)
    (hex : ∃ y : X, IsInvertibleElem y ∧ IsConvexElem y ∧ y ≠ 0) :
    optimalRecoveryError (setLIntegral P μ Q) (hoelderBMFSet ω T X) (pointEvalInfo P x) =
      ENNReal.ofReal (∫ t in Q, (⨅ i : Fin n, ω (dist (x i) t)) ∂μ) :=
  le_antisymm ((optimalRecoveryError_le _).trans (recoveryError_integralRecoveryMethod_le P μ x hQ))
    (le_optimalRecoveryError_integral P μ x Q hex)

/-- Optimality of the Voronoi quadrature method `integralRecoveryMethod` for `setLIntegral P μ Q`
when `X^inv ∩ X^c ≠ {0}`. -/
theorem isOptimalRecoveryMethod_integralRecoveryMethod (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} [NeZero n] (x : Fin n → T) {Q : Set T} (hQ : IsCompact Q)
    (hex : ∃ y : X, IsInvertibleElem y ∧ IsConvexElem y ∧ y ≠ 0) :
    IsOptimalRecoveryMethod (setLIntegral P μ Q) (hoelderBMFSet ω T X) (pointEvalInfo P x)
      (integralRecoveryMethod μ x Q) :=
  IsOptimalRecoveryMethod.of_recoveryError_le_of_le
    (recoveryError_integralRecoveryMethod_le P μ x hQ)
    (le_optimalRecoveryError_integral P μ x Q hex)

end IntegralRecovery

/-! ### 4. Theorem 5 and Corollary 3: Pointwise Recovery from Weighted Measurements -/

section Theorem5Defs

variable {T X Y : Type*} [PseudoMetricSpace T] [MeasurableSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

/-- Normalized weighted-measurement information `I(f) i = (φ (χ i))⁻¹ • Λ i ((χ i).smulFun f)`.
-/
noncomputable def weightedMeasurementInfo [SMul ℝ Y] {n : ℕ}
    (φ : BoundedMeasurableFun T ℝ → ℝ) (Λ : Fin n → BoundedMeasurableFun T X → Y)
    (χ : Fin n → BoundedMeasurableFun T ℝ) {ω : ModulusOfContinuity}
    (f : hoelderBMFSet ω T X) : Fin n → Y :=
  fun i ↦ (φ (χ i))⁻¹ • Λ i ((χ i).smulFun f.1)

theorem weightedMeasurementInfo_def [SMul ℝ Y] {n : ℕ}
    (φ : BoundedMeasurableFun T ℝ → ℝ) (Λ : Fin n → BoundedMeasurableFun T X → Y)
    (χ : Fin n → BoundedMeasurableFun T ℝ) {ω : ModulusOfContinuity}
    (f : hoelderBMFSet ω T X) :
    weightedMeasurementInfo φ Λ χ f = fun i ↦ (φ (χ i))⁻¹ • Λ i ((χ i).smulFun f.1) := by rfl

@[simp, grind =] theorem weightedMeasurementInfo_apply [SMul ℝ Y] {n : ℕ}
    (φ : BoundedMeasurableFun T ℝ → ℝ) (Λ : Fin n → BoundedMeasurableFun T X → Y)
    (χ : Fin n → BoundedMeasurableFun T ℝ) {ω : ModulusOfContinuity}
    (f : hoelderBMFSet ω T X) (i : Fin n) :
    weightedMeasurementInfo φ Λ χ f i = (φ (χ i))⁻¹ • Λ i ((χ i).smulFun f.1) := by rfl

/-- Mean-value information `I(f) i = (μ.real (Q i))⁻¹ • setLIntegral P μ (Q i) f`. -/
noncomputable def meanValueInfo {n : ℕ} (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] (Q : Fin n → Set T) {ω : ModulusOfContinuity}
    (f : hoelderBMFSet ω T X) : Fin n → X :=
  fun i ↦ (μ.real (Q i))⁻¹ • setLIntegral P μ (Q i) f.1

theorem meanValueInfo_def {n : ℕ} (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] (Q : Fin n → Set T) {ω : ModulusOfContinuity}
    (f : hoelderBMFSet ω T X) :
    meanValueInfo P μ Q f = fun i ↦ (μ.real (Q i))⁻¹ • setLIntegral P μ (Q i) f.1 := by rfl

@[simp, grind =] theorem meanValueInfo_apply {n : ℕ} (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] (Q : Fin n → Set T) {ω : ModulusOfContinuity}
    (f : hoelderBMFSet ω T X) (i : Fin n) :
    meanValueInfo P μ Q f i = (μ.real (Q i))⁻¹ • setLIntegral P μ (Q i) f.1 := by rfl

theorem meanValueInfo_eq_weightedMeasurementInfo (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} {Q : Fin n → Set T} (hQ : ∀ i, MeasurableSet (Q i))
    {ω : ModulusOfContinuity} (f : hoelderBMFSet ω T X) :
    meanValueInfo P μ Q f = weightedMeasurementInfo (integralFunctional μ Set.univ)
      (fun _ ↦ lIntegral P μ) (fun i ↦ BoundedMeasurableFun.indicatorOne (hQ i)) f := by
  funext i; simp [meanValueInfo_apply, weightedMeasurementInfo_apply,
    integralFunctional_univ_indicatorOne, setLIntegral_indicator_smulFun P μ (hQ i)]

end Theorem5Defs

section PointEvalBounds

variable {T X Y : Type*}
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  [MetricSpace Y] [AddCommMonoid Y] [DistribMulAction ℝ Y] [IsLSpace Y]
  {ω : ModulusOfContinuity} {lam : X → Y} {φ : BoundedMeasurableFun T ℝ → ℝ}
  {n : ℕ} {Λ : Fin n → BoundedMeasurableFun T X → Y}
  {χ : Fin n → BoundedMeasurableFun T ℝ}

/-- Unconditional upper bound for coordinate projection `y ↦ y iStar` in pointwise recovery from
weighted measurements. -/
theorem recoveryError_coordMethod_le (hΛ : ∀ i : Fin n, IsLambdaPhiOperator lam φ (Λ i))
    (hχ_nonneg : ∀ i s, 0 ≤ χ i s) (hχ_pos : ∀ i, 0 < φ (χ i)) (t : T) (iStar : Fin n) :
    recoveryError (fun f ↦ lam (f t)) (hoelderBMFSet ω T X)
        (weightedMeasurementInfo φ Λ χ) (fun y ↦ y iStar) ≤
      ENNReal.ofReal ((φ (χ iStar))⁻¹ * φ (χ iStar * omegaDistProfile ω t)) := by
  rw [recoveryError_le_ofReal_iff (deviation_bound_nonneg (hΛ iStar) (hχ_nonneg iStar)
    (hχ_pos iStar) t)]
  intro f hf
  have hof : BoundedMeasurableFun.ofHoelder hf = f :=
    BoundedMeasurableFun.ext (BoundedMeasurableFun.ofHoelder_apply hf)
  simpa [weightedMeasurementInfo_apply, hof] using
    measuring_device_deviation_le (ω := ω) (hΛ iStar) (hχ_nonneg iStar) (hχ_pos iStar) t hf

/-- Unconditional upper bound on optimal pointwise recovery of `lam (f t)` from `n ≥ 1` weighted
`(lam, φ)`-measurements. -/
theorem optimalRecoveryError_pointEval_le [NeZero n]
    (hΛ : ∀ i : Fin n, IsLambdaPhiOperator lam φ (Λ i))
    (hχ_nonneg : ∀ i s, 0 ≤ χ i s) (hχ_pos : ∀ i, 0 < φ (χ i)) (t : T) :
    optimalRecoveryError (fun f ↦ lam (f t)) (hoelderBMFSet ω T X)
        (weightedMeasurementInfo φ Λ χ) ≤
      ENNReal.ofReal (⨅ i : Fin n, (φ (χ i))⁻¹ * φ (χ i * omegaDistProfile ω t)) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rcases Finset.exists_min_image Finset.univ
    (fun i : Fin n ↦ (φ (χ i))⁻¹ * φ (χ i * omegaDistProfile ω t))
    Finset.univ_nonempty with ⟨iStar, _, hiStar⟩
  rw [← le_antisymm (le_ciInf fun i ↦ hiStar i (Finset.mem_univ i))
    (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) iStar)]
  exact (optimalRecoveryError_le _).trans
    (recoveryError_coordMethod_le hΛ hχ_nonneg hχ_pos t iStar)

/-- Lower bound on optimal pointwise recovery of `lam (f t)` under multi-measurement compatibility
of `centeredProfile`. -/
theorem le_optimalRecoveryError_pointEval_of_compat
    (hΛ : ∀ i : Fin n, IsLambdaPhiOperator lam φ (Λ i))
    (hχ_nonneg : ∀ i s, 0 ≤ χ i s) (hχ_pos : ∀ i, 0 < φ (χ i)) (t : T) (iStar : Fin n)
    (hex : ∃ seq : ℕ → X, (∀ k, seq k ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam seq)
    (hcompat : ∀ (j : Fin n) (x : X), x ∈ dualExtremalSet lam → dist x 0 = 1 →
      Λ j ((χ j).smulFun ((centeredProfile φ (χ iStar) (omegaDistProfile ω t)).signedLift x)) =
        Λ j ((χ j).smulFun
          ((centeredProfile φ (χ iStar) (omegaDistProfile ω t)).signedLift (invElem x)))) :
    ENNReal.ofReal ((φ (χ iStar))⁻¹ * φ (χ iStar * omegaDistProfile ω t)) ≤
      optimalRecoveryError (fun f ↦ lam (f t)) (hoelderBMFSet ω T X)
        (weightedMeasurementInfo φ Λ χ) := by
  rcases hex with ⟨seq, hseq_mem, hseq_ext⟩
  let ψ := centeredProfile φ (χ iStar) (omegaDistProfile ω t)
  let C := (φ (χ iStar))⁻¹ * φ (χ iStar * omegaDistProfile ω t)
  have hC : 0 ≤ C := deviation_bound_nonneg (hΛ iStar) (hχ_nonneg iStar) (hχ_pos iStar) t
  refine le_of_tendsto' (ENNReal.tendsto_ofReal
    (by simpa [mul_one] using hseq_ext.tendsto_dist.const_mul C)) fun k ↦ ?_
  have hxk_dist := hseq_ext.dist_eq_one k
  rcases mem_dualExtremalSet_iff.mp (hseq_mem k) with ⟨hxi, hxc, hli, hlc, hmap⟩
  have hfk : ψ.signedLift (seq k) ∈ hoelderBMFSet ω T X := mem_hoelderBMFSet_iff.mpr <| by
    rw [funext (ψ.signedLift_apply (seq k))]
    exact signedLift_mem_hoelderClass
      (centeredProfile_omegaDistProfile_mem_hoelderClass φ (χ iStar) ω t) hxi hxc hxk_dist.le
  have hgk : ψ.signedLift (invElem (seq k)) ∈ hoelderBMFSet ω T X := mem_hoelderBMFSet_iff.mpr <| by
    rw [funext (ψ.signedLift_apply (invElem (seq k)))]
    exact signedLift_mem_hoelderClass
      (centeredProfile_omegaDistProfile_mem_hoelderClass φ (χ iStar) ω t)
      hxi.invElem (hxi.isConvexElem_invElem hxc).2 ((dist_invElem_zero hxi).trans hxk_dist).le
  have hinfo : weightedMeasurementInfo φ Λ χ ⟨ψ.signedLift (seq k), hfk⟩ =
      weightedMeasurementInfo φ Λ χ ⟨ψ.signedLift (invElem (seq k)), hgk⟩ := by
    ext j; simp only [weightedMeasurementInfo_apply]
    rw [hcompat j (seq k) (hseq_mem k) hxk_dist]
  have hlow := ofReal_half_dist_le_optimalRecoveryError
    (Λ := fun f : BoundedMeasurableFun T X ↦ lam (f t))
    (W := hoelderBMFSet ω T X) (I := weightedMeasurementInfo φ Λ χ) hfk hgk hinfo
  have hf_val : ψ.signedLift (seq k) t = C • invElem (seq k) := by
    simpa [ψ, C, BoundedMeasurableFun.mul_comm] using
      signedLift_centeredProfile_omegaDistProfile_apply_self
        (hΛ iStar) (hχ_nonneg iStar) (hχ_pos iStar) ω t (seq k)
  have hg_val : ψ.signedLift (invElem (seq k)) t = C • seq k := by
    simpa [ψ, C, BoundedMeasurableFun.mul_comm, invElem_invElem hxi] using
      signedLift_centeredProfile_omegaDistProfile_apply_self
        (hΛ iStar) (hχ_nonneg iStar) (hχ_pos iStar) ω t (invElem (seq k))
  have hhom := isPosHomogeneous_iff.mp (hΛ iStar).homogeneousLipschitz.isPosHomogeneous hC
  have hdist : dist (lam (ψ.signedLift (seq k) t)) (lam (ψ.signedLift (invElem (seq k)) t)) / 2 =
      C * dist (lam (seq k)) 0 := by
    rw [hf_val, hg_val, hhom (invElem (seq k)), hhom (seq k), hmap,
      IsLSpace.dist_smul_eq, abs_of_nonneg hC, dist_comm, dist_self_invElem_eq_two_mul hli hlc]
    ring
  rwa [hdist] at hlow

/-- Exact optimal pointwise recovery error of `lam (f t)` under multi-measurement compatibility. -/
theorem optimalRecoveryError_pointEval_eq_of_compat [NeZero n]
    (hΛ : ∀ i : Fin n, IsLambdaPhiOperator lam φ (Λ i))
    (hχ_nonneg : ∀ i s, 0 ≤ χ i s) (hχ_pos : ∀ i, 0 < φ (χ i)) (t : T) (iStar : Fin n)
    (hmin : ∀ i : Fin n, (φ (χ iStar))⁻¹ * φ (χ iStar * omegaDistProfile ω t) ≤
      (φ (χ i))⁻¹ * φ (χ i * omegaDistProfile ω t))
    (hex : ∃ seq : ℕ → X, (∀ k, seq k ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam seq)
    (hcompat : ∀ (j : Fin n) (x : X), x ∈ dualExtremalSet lam → dist x 0 = 1 →
      Λ j ((χ j).smulFun ((centeredProfile φ (χ iStar) (omegaDistProfile ω t)).signedLift x)) =
        Λ j ((χ j).smulFun
          ((centeredProfile φ (χ iStar) (omegaDistProfile ω t)).signedLift (invElem x)))) :
    optimalRecoveryError (fun f ↦ lam (f t)) (hoelderBMFSet ω T X)
        (weightedMeasurementInfo φ Λ χ) =
      ENNReal.ofReal (⨅ i : Fin n, (φ (χ i))⁻¹ * φ (χ i * omegaDistProfile ω t)) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [← le_antisymm (le_ciInf hmin) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) iStar)]
  exact le_antisymm
    ((optimalRecoveryError_le _).trans (recoveryError_coordMethod_le hΛ hχ_nonneg hχ_pos t iStar))
    (le_optimalRecoveryError_pointEval_of_compat hΛ hχ_nonneg hχ_pos t iStar hex hcompat)

/-- Under multi-measurement compatibility, coordinate projection `fun y ↦ y iStar` is an optimal
recovery method for `lam (f t)`. -/
theorem isOptimalRecoveryMethod_pointEval_of_compat
    (hΛ : ∀ i : Fin n, IsLambdaPhiOperator lam φ (Λ i))
    (hχ_nonneg : ∀ i s, 0 ≤ χ i s) (hχ_pos : ∀ i, 0 < φ (χ i)) (t : T) (iStar : Fin n)
    (hex : ∃ seq : ℕ → X, (∀ k, seq k ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam seq)
    (hcompat : ∀ (j : Fin n) (x : X), x ∈ dualExtremalSet lam → dist x 0 = 1 →
      Λ j ((χ j).smulFun ((centeredProfile φ (χ iStar) (omegaDistProfile ω t)).signedLift x)) =
        Λ j ((χ j).smulFun
          ((centeredProfile φ (χ iStar) (omegaDistProfile ω t)).signedLift (invElem x)))) :
    IsOptimalRecoveryMethod (fun f ↦ lam (f t)) (hoelderBMFSet ω T X)
      (weightedMeasurementInfo φ Λ χ) (fun y ↦ y iStar) :=
  IsOptimalRecoveryMethod.of_recoveryError_le_of_le
    (recoveryError_coordMethod_le hΛ hχ_nonneg hχ_pos t iStar)
    (le_optimalRecoveryError_pointEval_of_compat hΛ hχ_nonneg hχ_pos t iStar hex hcompat)

omit [MetricSpace Y] [IsLSpace Y] in
private lemma pointEval_n_eq_one_compat {χ : Fin 1 → BoundedMeasurableFun T ℝ}
    {Λ : Fin 1 → BoundedMeasurableFun T X → Y} (hχ_nonneg : ∀ i s, 0 ≤ χ i s)
    (havg : IsChiAveraging φ (χ 0)) (hdecomp : SatisfiesSignedDecomp lam φ (Λ 0)) (t : T) :
    ∀ (j : Fin 1) (x : X), x ∈ dualExtremalSet lam → dist x 0 = 1 →
      Λ j ((χ j).smulFun ((centeredProfile φ (χ 0) (omegaDistProfile ω t)).signedLift x)) =
        Λ j ((χ j).smulFun
          ((centeredProfile φ (χ 0) (omegaDistProfile ω t)).signedLift (invElem x))) := by
  intro j x hx _; have hj : j = 0 := Subsingleton.elim j 0; subst hj
  rw [map_smulFun_signedLift_centeredOmegaProfile_eq_zero (hχ_nonneg 0) havg hdecomp ω t hx,
    map_smulFun_signedLift_centeredOmegaProfile_eq_zero (hχ_nonneg 0) havg hdecomp ω t
      (invElem_mem_dualExtremalSet hx)]

/-- Exact optimal pointwise recovery error of `lam (f t)` from a single (`n = 1`) weighted
measurement. -/
theorem optimalRecoveryError_pointEval_eq_of_n_eq_one
    {Λ : Fin 1 → BoundedMeasurableFun T X → Y} {χ : Fin 1 → BoundedMeasurableFun T ℝ}
    (hΛ : ∀ i : Fin 1, IsLambdaPhiOperator lam φ (Λ i))
    (hχ_nonneg : ∀ i s, 0 ≤ χ i s) (hχ_pos : ∀ i, 0 < φ (χ i))
    (havg : IsChiAveraging φ (χ 0)) (hdecomp : SatisfiesSignedDecomp lam φ (Λ 0)) (t : T)
    (hex : ∃ seq : ℕ → X, (∀ k, seq k ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam seq) :
    optimalRecoveryError (fun f ↦ lam (f t)) (hoelderBMFSet ω T X)
        (weightedMeasurementInfo φ Λ χ) =
      ENNReal.ofReal ((φ (χ 0))⁻¹ * φ (χ 0 * omegaDistProfile ω t)) := by
  simpa using optimalRecoveryError_pointEval_eq_of_compat hΛ hχ_nonneg hχ_pos t 0
    (fun i ↦ by rw [Subsingleton.elim i 0]) hex
    (pointEval_n_eq_one_compat hχ_nonneg havg hdecomp t)

/-- For a single (`n = 1`) weighted measurement, `fun y ↦ y 0` is an optimal recovery method for
`lam (f t)`. -/
theorem isOptimalRecoveryMethod_pointEval_of_n_eq_one
    {Λ : Fin 1 → BoundedMeasurableFun T X → Y} {χ : Fin 1 → BoundedMeasurableFun T ℝ}
    (hΛ : ∀ i : Fin 1, IsLambdaPhiOperator lam φ (Λ i))
    (hχ_nonneg : ∀ i s, 0 ≤ χ i s) (hχ_pos : ∀ i, 0 < φ (χ i))
    (havg : IsChiAveraging φ (χ 0)) (hdecomp : SatisfiesSignedDecomp lam φ (Λ 0)) (t : T)
    (hex : ∃ seq : ℕ → X, (∀ k, seq k ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam seq) :
    IsOptimalRecoveryMethod (fun f ↦ lam (f t)) (hoelderBMFSet ω T X)
      (weightedMeasurementInfo φ Λ χ) (fun y ↦ y 0) :=
  isOptimalRecoveryMethod_pointEval_of_compat hΛ hχ_nonneg hχ_pos t 0 hex
    (pointEval_n_eq_one_compat hχ_nonneg havg hdecomp t)

end PointEvalBounds

section MeanValueBounds

private lemma integrable_omegaDistProfile {T : Type*} [MetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (μ : Measure T) [IsFiniteMeasure μ]
    (Q : Set T) (ω : ModulusOfContinuity) (t : T) :
    MeasureTheory.Integrable (fun s ↦ ω (dist t s)) (μ.restrict Q) := by
  have h := integrable_boundedMeasurableFun (μ.restrict Q) (omegaDistProfile ω t)
  change MeasureTheory.Integrable (fun s ↦ (omegaDistProfile ω t) s) (μ.restrict Q) at h
  simpa only [omegaDistProfile_apply] using h

private lemma indicatorOne_nonneg {T : Type*} [MeasurableSpace T] {Q : Set T}
    (hQ : MeasurableSet Q) (s : T) : 0 ≤ BoundedMeasurableFun.indicatorOne hQ s := by
  by_cases hs : s ∈ Q <;> simp [hs]

private lemma integralFunctional_indicatorOne_pos {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasure μ] {Q : Set T} (hQ : MeasurableSet Q) (hQpos : 0 < μ Q) :
    0 < integralFunctional μ Set.univ (BoundedMeasurableFun.indicatorOne hQ) := by
  rw [integralFunctional_univ_indicatorOne μ hQ]
  exact ENNReal.toReal_pos hQpos.ne' (MeasureTheory.measure_ne_top μ Q)

variable {T X : Type*}
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  {ω : ModulusOfContinuity}

/-- Unconditional upper bound for coordinate projection `y ↦ y iStar` in pointwise recovery of
`P (f t)` from mean values on `Q`. -/
theorem recoveryError_meanValue_coordMethod_le (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} (Q : Fin n → Set T) (hQpos : ∀ i, 0 < μ (Q i))
    (t : T) (iStar : Fin n) :
    recoveryError (fun f ↦ P (f t)) (hoelderBMFSet ω T X)
        (meanValueInfo P μ Q) (fun y ↦ y iStar) ≤
      ENNReal.ofReal ((μ.real (Q iStar))⁻¹ * ∫ s in Q iStar, ω (dist t s) ∂μ) := by
  have hQr : 0 < μ.real (Q iStar) :=
    ENNReal.toReal_pos (hQpos iStar).ne' (MeasureTheory.measure_ne_top μ (Q iStar))
  rw [recoveryError_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hQr.le)
    (MeasureTheory.integral_nonneg fun _ ↦ ω.apply_nonneg dist_nonneg))]
  intro f hf
  have hof : BoundedMeasurableFun.ofHoelder hf = f :=
    BoundedMeasurableFun.ext (BoundedMeasurableFun.ofHoelder_apply hf)
  simpa [meanValueInfo_apply, hof] using ostrowski_ineq_setLIntegral P μ (hQpos iStar) t hf

/-- Unconditional upper bound on `optimalRecoveryError` of `P (f t)` from `n ≥ 1` mean values on
`Q`. -/
theorem optimalRecoveryError_meanValue_le (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} [NeZero n] (Q : Fin n → Set T) (hQpos : ∀ i, 0 < μ (Q i))
    (t : T) :
    optimalRecoveryError (fun f ↦ P (f t)) (hoelderBMFSet ω T X) (meanValueInfo P μ Q) ≤
      ENNReal.ofReal (⨅ i : Fin n, (μ.real (Q i))⁻¹ * ∫ s in Q i, ω (dist t s) ∂μ) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rcases Finset.exists_min_image Finset.univ
    (fun i : Fin n ↦ (μ.real (Q i))⁻¹ * ∫ s in Q i, ω (dist t s) ∂μ)
    Finset.univ_nonempty with ⟨iStar, _, hiStar⟩
  rw [← le_antisymm (le_ciInf fun i ↦ hiStar i (Finset.mem_univ i))
    (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) iStar)]
  exact (optimalRecoveryError_le _).trans
    (recoveryError_meanValue_coordMethod_le P μ Q hQpos t iStar)

private lemma meanValue_compat_of_integral_zero (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} {Q : Fin n → Set T} (hQ : ∀ i, MeasurableSet (Q i))
    (t : T) (iStar : Fin n)
    (hzero : ∀ j : Fin n, ∫ s in Q j, centeredProfile (integralFunctional μ Set.univ)
      (BoundedMeasurableFun.indicatorOne (hQ iStar)) (omegaDistProfile ω t) s ∂μ = 0) :
    ∀ (j : Fin n) (x : X), x ∈ dualExtremalSet P → dist x 0 = 1 →
      lIntegral P μ ((BoundedMeasurableFun.indicatorOne (hQ j)).smulFun
        ((centeredProfile (integralFunctional μ Set.univ)
          (BoundedMeasurableFun.indicatorOne (hQ iStar))
          (omegaDistProfile ω t)).signedLift x)) =
      lIntegral P μ ((BoundedMeasurableFun.indicatorOne (hQ j)).smulFun
        ((centeredProfile (integralFunctional μ Set.univ)
          (BoundedMeasurableFun.indicatorOne (hQ iStar))
          (omegaDistProfile ω t)).signedLift (invElem x))) := by
  intro j x hx _; rcases mem_dualExtremalSet_iff.mp hx with ⟨hxi, hxc, _, _, _⟩
  rw [setLIntegral_indicator_smulFun P μ (hQ j), setLIntegral_indicator_smulFun P μ (hQ j),
    setLIntegral_signedLift P μ (Q j) _ hxi hxc,
    setLIntegral_signedLift P μ (Q j) _ hxi.invElem (hxi.isConvexElem_invElem hxc).2,
    hzero j, posPart_of_nonneg le_rfl, negPart_of_nonneg le_rfl]
  simp [zero_smul_semilinear]

/-- Exact optimal pointwise recovery error of `P (f t)` from mean values on `Q` under
multi-measurement integral centering compatibility. -/
theorem corollary3_eq_of_compat (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} [NeZero n] {Q : Fin n → Set T}
    (hQ : ∀ i, MeasurableSet (Q i)) (hQpos : ∀ i, 0 < μ (Q i)) (t : T) (iStar : Fin n)
    (hmin : ∀ i : Fin n, (μ.real (Q iStar))⁻¹ * ∫ s in Q iStar, ω (dist t s) ∂μ ≤
      (μ.real (Q i))⁻¹ * ∫ s in Q i, ω (dist t s) ∂μ)
    (hex : ∃ x : X, IsInvertibleElem x ∧ IsConvexElem x ∧ x ≠ 0)
    (hcompat : ∀ j : Fin n, ∫ s in Q j, centeredProfile (integralFunctional μ Set.univ)
      (BoundedMeasurableFun.indicatorOne (hQ iStar)) (omegaDistProfile ω t) s ∂μ = 0) :
    optimalRecoveryError (fun f ↦ P (f t)) (hoelderBMFSet ω T X) (meanValueInfo P μ Q) =
      ENNReal.ofReal (⨅ i : Fin n, (μ.real (Q i))⁻¹ * ∫ s in Q i, ω (dist t s) ∂μ) := by
  rcases hex with ⟨x, hxi, hxc, hne⟩
  have hmin' : ∀ i : Fin n, (integralFunctional μ Set.univ
      (BoundedMeasurableFun.indicatorOne (hQ iStar)))⁻¹ * integralFunctional μ Set.univ
      (BoundedMeasurableFun.indicatorOne (hQ iStar) * omegaDistProfile ω t) ≤
      (integralFunctional μ Set.univ (BoundedMeasurableFun.indicatorOne (hQ i)))⁻¹ *
      integralFunctional μ Set.univ (BoundedMeasurableFun.indicatorOne (hQ i) *
      omegaDistProfile ω t) := fun i ↦ by
    simp_rw [integralFunctional_univ_indicatorOne, integralFunctional_univ_indicatorOne_mul,
      integralFunctional_apply, omegaDistProfile_apply]; exact hmin i
  have heq := optimalRecoveryError_pointEval_eq_of_compat (ω := ω)
    (fun _ ↦ isLambdaPhiOperator_lIntegral P μ) (fun i ↦ indicatorOne_nonneg (hQ i))
    (fun i ↦ integralFunctional_indicatorOne_pos μ (hQ i) (hQpos i)) t iStar hmin'
    (P.exists_dualExtremal_seq_of_ne_zero hxi hxc hne)
    (meanValue_compat_of_integral_zero P μ hQ t iStar hcompat)
  rw [← funext (meanValueInfo_eq_weightedMeasurementInfo P μ hQ)] at heq
  simp_rw [integralFunctional_univ_indicatorOne, integralFunctional_univ_indicatorOne_mul,
    integralFunctional_apply, omegaDistProfile_apply] at heq; exact heq

/-- Coordinate projection `fun y ↦ y iStar` is optimal for recovering `P (f t)` from mean values
on `Q` under multi-measurement integral centering compatibility. -/
theorem isOptimalRecoveryMethod_corollary3_of_compat (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {n : ℕ} {Q : Fin n → Set T}
    (hQ : ∀ i, MeasurableSet (Q i)) (hQpos : ∀ i, 0 < μ (Q i)) (t : T) (iStar : Fin n)
    (hex : ∃ x : X, IsInvertibleElem x ∧ IsConvexElem x ∧ x ≠ 0)
    (hcompat : ∀ j : Fin n, ∫ s in Q j, centeredProfile (integralFunctional μ Set.univ)
      (BoundedMeasurableFun.indicatorOne (hQ iStar)) (omegaDistProfile ω t) s ∂μ = 0) :
    IsOptimalRecoveryMethod (fun f ↦ P (f t)) (hoelderBMFSet ω T X)
      (meanValueInfo P μ Q) (fun y ↦ y iStar) := by
  rcases hex with ⟨x, hxi, hxc, hne⟩
  rw [funext (meanValueInfo_eq_weightedMeasurementInfo P μ hQ)]
  exact isOptimalRecoveryMethod_pointEval_of_compat (ω := ω)
    (fun _ ↦ isLambdaPhiOperator_lIntegral P μ) (fun i ↦ indicatorOne_nonneg (hQ i))
    (fun i ↦ integralFunctional_indicatorOne_pos μ (hQ i) (hQpos i)) t iStar
    (P.exists_dualExtremal_seq_of_ne_zero hxi hxc hne)
    (meanValue_compat_of_integral_zero P μ hQ t iStar hcompat)

private lemma corollary3_n_eq_one_compat (μ : Measure T) [IsFiniteMeasure μ]
    {Q : Fin 1 → Set T} (hQ : ∀ i, MeasurableSet (Q i)) (hQpos : ∀ i, 0 < μ (Q i)) (t : T) :
    ∀ j : Fin 1, ∫ s in Q j, centeredProfile (integralFunctional μ Set.univ)
      (BoundedMeasurableFun.indicatorOne (hQ 0)) (omegaDistProfile ω t) s ∂μ = 0 := by
  intro j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
  have hQr : 0 < μ.real (Q 0) :=
    ENNReal.toReal_pos (hQpos 0).ne' (MeasureTheory.measure_ne_top μ (Q 0))
  have hcongr : ∀ s, centeredProfile (integralFunctional μ Set.univ)
      (BoundedMeasurableFun.indicatorOne (hQ 0)) (omegaDistProfile ω t) s =
      ω (dist t s) - (μ.real (Q 0))⁻¹ * ∫ r in Q 0, ω (dist t r) ∂μ := fun s ↦ by
    rw [centeredProfile_apply, integralFunctional_univ_indicatorOne μ (hQ 0),
      integralFunctional_univ_mul_indicatorOne μ (hQ 0), integralFunctional_apply]
    simp_rw [omegaDistProfile_apply]
  simp_rw [hcongr]
  rw [MeasureTheory.integral_sub (integrable_omegaDistProfile μ (Q 0) ω t)
      (MeasureTheory.integrable_const _),
    MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_restrict_apply_univ,
    ← mul_assoc, mul_inv_cancel₀ hQr.ne', one_mul, sub_self]

/-- Exact optimal pointwise recovery error of `P (f t)` from a single (`n = 1`) set mean value. -/
theorem corollary3_eq_of_n_eq_one (P : ConvexifyingOperator X) (μ : Measure T)
    [IsFiniteMeasure μ] {Q : Fin 1 → Set T} (hQ : ∀ i, MeasurableSet (Q i))
    (hQpos : ∀ i, 0 < μ (Q i)) (t : T)
    (hex : ∃ x : X, IsInvertibleElem x ∧ IsConvexElem x ∧ x ≠ 0) :
    optimalRecoveryError (fun f ↦ P (f t)) (hoelderBMFSet ω T X) (meanValueInfo P μ Q) =
      ENNReal.ofReal ((μ.real (Q 0))⁻¹ * ∫ s in Q 0, ω (dist t s) ∂μ) := by
  simpa using corollary3_eq_of_compat (ω := ω) P μ hQ hQpos t 0
    (fun i ↦ by rw [Subsingleton.elim i 0]) hex (corollary3_n_eq_one_compat μ hQ hQpos t)

/-- For a single (`n = 1`) set mean value, `fun y ↦ y 0` is an optimal recovery method for
`P (f t)`. -/
theorem isOptimalRecoveryMethod_corollary3_of_n_eq_one (P : ConvexifyingOperator X)
    (μ : Measure T) [IsFiniteMeasure μ] {Q : Fin 1 → Set T} (hQ : ∀ i, MeasurableSet (Q i))
    (hQpos : ∀ i, 0 < μ (Q i)) (t : T)
    (hex : ∃ x : X, IsInvertibleElem x ∧ IsConvexElem x ∧ x ≠ 0) :
    IsOptimalRecoveryMethod (fun f ↦ P (f t)) (hoelderBMFSet ω T X)
      (meanValueInfo P μ Q) (fun y ↦ y 0) :=
  isOptimalRecoveryMethod_corollary3_of_compat P μ hQ hQpos t 0 hex
    (corollary3_n_eq_one_compat μ hQ hQpos t)

end MeanValueBounds

/-! ### 5. Statement Discrepancy Counterexamples and Multi-Measurement Non-Vacuity -/

section ErrataAndNonVacuity

/-- Subtype Lebesgue measure on the compact unit interval `[0, 1]`. -/
noncomputable def unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume := by rfl

private lemma unitIntervalMeasure_apply {Q : Set (Set.Icc (0 : ℝ) 1)} (hQ : MeasurableSet Q) :
    unitIntervalMeasure Q = MeasureTheory.volume (Subtype.val '' Q) :=
  MeasureTheory.Measure.comap_apply Subtype.val Subtype.coe_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    MeasureTheory.volume hQ

/-- `unitIntervalMeasure` is a finite measure on `[0, 1]`. -/
instance instIsFiniteMeasureUnitInterval : IsFiniteMeasure unitIntervalMeasure where
  measure_univ_lt_top := by
    rw [unitIntervalMeasure_apply MeasurableSet.univ, Subtype.coe_image_univ, Real.volume_Icc]
    simp

private lemma unitInterval_sub_Icc_image {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    Subtype.val '' {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b} = Set.Icc a b := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc]
  exact ⟨fun ⟨_, _, h2, rfl⟩ ↦ h2, fun h ↦ ⟨x, ⟨ha.trans h.1, h.2.trans hb⟩, h, rfl⟩⟩

private lemma unitIntervalMeasure_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitIntervalMeasure {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b} = ENNReal.ofReal (b - a) := by
  have hm : MeasurableSet {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b} :=
    continuous_subtype_val.measurable measurableSet_Icc
  rw [unitIntervalMeasure_apply hm, unitInterval_sub_Icc_image ha hb, Real.volume_Icc]

private lemma setIntegral_unitInterval_Icc_affine {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (α β : ℝ) :
    ∫ s in {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b}, (α * s.1 + β) ∂unitIntervalMeasure =
      α * ((b ^ 2 - a ^ 2) / 2) + β * (b - a) := by
  have hQ : MeasurableSet {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b} :=
    continuous_subtype_val.measurable measurableSet_Icc
  have hind : ({s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b}).indicator
      (fun s : Set.Icc (0 : ℝ) 1 ↦ α * s.1 + β) =
      fun s ↦ (Set.Icc a b).indicator (fun x ↦ α * x + β) s.1 := by
    ext s; simp [Set.indicator]
  have hsub : Set.Icc (0 : ℝ) 1 ∩ Set.Icc a b = Set.Icc a b :=
    Set.inter_eq_right.mpr fun _ hx ↦
      Set.mem_Icc.mpr ⟨ha.trans (Set.mem_Icc.mp hx).1, (Set.mem_Icc.mp hx).2.trans hb⟩
  rw [← MeasureTheory.integral_indicator hQ, hind]
  change ∫ s : Set.Icc (0 : ℝ) 1,
    (Set.Icc a b).indicator (fun x ↦ α * x + β) s.1 ∂unitIntervalMeasure = _
  rw [unitIntervalMeasure, MeasureTheory.integral_subtype_comap measurableSet_Icc,
    MeasureTheory.setIntegral_indicator measurableSet_Icc, hsub,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_add (f := fun x ↦ α * x) (g := fun _ ↦ β)
      ((continuous_const.mul continuous_id).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const_mul (f := fun x : ℝ ↦ x), intervalIntegral.integral_const,
    integral_id, smul_eq_mul, mul_comm (b - a) β]

private lemma setIntegral_unitInterval_dist_of_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (t₀ : Set.Icc (0 : ℝ) 1) (ht : t₀.1 ≤ a) :
    ∫ s in {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b},
      ModulusOfContinuity.id (dist t₀ s) ∂unitIntervalMeasure =
      (b ^ 2 - a ^ 2) / 2 - t₀.1 * (b - a) := by
  have hm : MeasurableSet {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b} :=
    continuous_subtype_val.measurable measurableSet_Icc
  have hcongr : ∫ s in {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b},
      ModulusOfContinuity.id (dist t₀ s) ∂unitIntervalMeasure =
      ∫ s in {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b},
        ((1 : ℝ) * s.1 + -t₀.1) ∂unitIntervalMeasure :=
    MeasureTheory.setIntegral_congr_fun hm fun s hs ↦ by
      simp only [ModulusOfContinuity.id_apply, Subtype.dist_eq, Real.dist_eq]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht.trans hs.1))]; ring
  rw [hcongr, setIntegral_unitInterval_Icc_affine ha hab hb]; ring

private lemma setIntegral_unitInterval_dist_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (t₀ : Set.Icc (0 : ℝ) 1) (ht : b ≤ t₀.1) :
    ∫ s in {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b},
      ModulusOfContinuity.id (dist t₀ s) ∂unitIntervalMeasure =
      t₀.1 * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have hm : MeasurableSet {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b} :=
    continuous_subtype_val.measurable measurableSet_Icc
  have hcongr : ∫ s in {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b},
      ModulusOfContinuity.id (dist t₀ s) ∂unitIntervalMeasure =
      ∫ s in {s : Set.Icc (0 : ℝ) 1 | a ≤ s.1 ∧ s.1 ≤ b},
        ((-1 : ℝ) * s.1 + t₀.1) ∂unitIntervalMeasure :=
    MeasureTheory.setIntegral_congr_fun hm fun s hs ↦ by
      simp only [ModulusOfContinuity.id_apply, Subtype.dist_eq, Real.dist_eq]
      rw [abs_of_nonneg (sub_nonneg.mpr (hs.2.trans ht))]; ring
  rw [hcongr, setIntegral_unitInterval_Icc_affine ha hab hb]; ring

/-- Unnormalized scaling `Φ*(I(f)) = φ(χ_{i*}) • Λ_{i*}(χ_{i*} • f)` (and `φ(χ_{i*}) • (I f i*)`)
incurs unbounded recovery error `⊤` on `T = [0, 1]`, `X = Y = ℝ`, `n = 1`,
`ω = ModulusOfContinuity.id`, `χ₀ = const 2`, where `optimalRecoveryError = ENNReal.ofReal (1 / 2)`.
-/
theorem erratum1_literal_formula_fails :
    let T := Set.Icc (0 : ℝ) 1
    let μ := unitIntervalMeasure
    let lam : ℝ → ℝ := ConvexifyingOperator.id ℝ
    let φ : BoundedMeasurableFun T ℝ → ℝ := integralFunctional μ Set.univ
    let Λ : Fin 1 → BoundedMeasurableFun T ℝ → ℝ := fun _ ↦ lIntegral (ConvexifyingOperator.id ℝ) μ
    let χ : Fin 1 → BoundedMeasurableFun T ℝ := fun _ ↦ BoundedMeasurableFun.const T 2
    let t₀ : T := ⟨0, le_rfl, zero_le_one⟩
    (∀ i, IsLambdaPhiOperator lam φ (Λ i)) ∧ (∀ i s, 0 ≤ χ i s) ∧ (∀ i, 0 < φ (χ i)) ∧
    IsChiAveraging φ (χ 0) ∧ SatisfiesSignedDecomp lam φ (Λ 0) ∧
    (∃ seq : ℕ → ℝ, (∀ k, seq k ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam seq) ∧
    optimalRecoveryError (fun f ↦ lam (f t₀)) (hoelderBMFSet ModulusOfContinuity.id T ℝ)
      (weightedMeasurementInfo φ Λ χ) = ENNReal.ofReal (1 / 2) ∧
    (∀ (Φ_lit Φ_half : (Fin 1 → ℝ) → ℝ), (∀ y, Φ_lit y = φ (χ 0) • (φ (χ 0) • y 0)) →
      (∀ y, Φ_half y = φ (χ 0) • y 0) →
      (∀ f : hoelderBMFSet ModulusOfContinuity.id T ℝ,
        Φ_lit (weightedMeasurementInfo φ Λ χ f) = φ (χ 0) • Λ 0 ((χ 0).smulFun f.1)) ∧
      recoveryError (fun f ↦ lam (f t₀))
        (hoelderBMFSet ModulusOfContinuity.id T ℝ) (weightedMeasurementInfo φ Λ χ) Φ_lit = ⊤ ∧
      recoveryError (fun f ↦ lam (f t₀))
        (hoelderBMFSet ModulusOfContinuity.id T ℝ) (weightedMeasurementInfo φ Λ χ) Φ_half = ⊤ ∧
      ¬ IsOptimalRecoveryMethod (fun f ↦ lam (f t₀))
        (hoelderBMFSet ModulusOfContinuity.id T ℝ) (weightedMeasurementInfo φ Λ χ) Φ_lit ∧
      ¬ IsOptimalRecoveryMethod (fun f ↦ lam (f t₀))
        (hoelderBMFSet ModulusOfContinuity.id T ℝ) (weightedMeasurementInfo φ Λ χ) Φ_half) := by
  intro T μ lam φ Λ χ t₀
  have hμ_univ : μ Set.univ = 1 := by
    have heq : (Set.univ : Set T) = {s : T | (0 : ℝ) ≤ s.1 ∧ s.1 ≤ 1} := by
      ext s; simp [s.2.1, s.2.2]
    rw [heq]; change unitIntervalMeasure {s : T | (0 : ℝ) ≤ s.1 ∧ s.1 ≤ 1} = 1
    rw [unitIntervalMeasure_Icc (a := 0) (b := 1) le_rfl le_rfl]; norm_num
  have hμr_univ : μ.real Set.univ = 1 := by simp [MeasureTheory.measureReal_def, hμ_univ]
  have hφ_chi : φ (χ 0) = 2 := by
    change integralFunctional μ Set.univ (BoundedMeasurableFun.const T 2) = 2
    rw [integralFunctional_const, hμr_univ]; norm_num
  have hΛ : ∀ i : Fin 1, IsLambdaPhiOperator lam φ (Λ i) := fun _ ↦
    isLambdaPhiOperator_lIntegral (ConvexifyingOperator.id ℝ) μ
  have hχ_nonneg : ∀ i s, 0 ≤ χ i s := fun _ _ ↦ by norm_num [χ]
  have hχ_pos : ∀ i, 0 < φ (χ i) := fun i ↦ by rw [Subsingleton.elim i 0, hφ_chi]; norm_num
  have havg : IsChiAveraging φ (χ 0) :=
    isChiAveraging_integralFunctional_of_ne_zero μ Set.univ (by
      change φ (χ 0) ≠ 0; rw [hφ_chi]; norm_num)
  have hdecomp : SatisfiesSignedDecomp lam φ (Λ 0) :=
    satisfiesSignedDecomp_lIntegral (ConvexifyingOperator.id ℝ) μ
  have hex : ∃ seq : ℕ → ℝ, (∀ k, seq k ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam seq :=
    ⟨fun _ ↦ (1 : ℝ), fun _ ↦ convexifying_mem_dualExtremalSet (ConvexifyingOperator.id ℝ)
      ⟨isInvertibleElem_iff.mpr ⟨(-1 : ℝ), add_neg_cancel (1 : ℝ)⟩, isConvexElem_of_module (1 : ℝ)⟩,
      isLambdaExtremalSeq_const_of_convexifying (ConvexifyingOperator.id ℝ)
        (isConvexElem_of_module (1 : ℝ)) (by simp)⟩
  have hopt : optimalRecoveryError (fun f ↦ lam (f t₀))
      (hoelderBMFSet ModulusOfContinuity.id T ℝ) (weightedMeasurementInfo φ Λ χ) =
      ENNReal.ofReal (1 / 2) := by
    rw [optimalRecoveryError_pointEval_eq_of_n_eq_one hΛ hχ_nonneg hχ_pos havg hdecomp t₀ hex,
      hφ_chi]
    congr 1
    have hmul2 : χ 0 * omegaDistProfile ModulusOfContinuity.id t₀ =
        (2 : ℝ) • omegaDistProfile ModulusOfContinuity.id t₀ :=
      BoundedMeasurableFun.ext fun _ ↦ by simp [χ]
    change 2⁻¹ * integralFunctional μ Set.univ
        (χ 0 * omegaDistProfile ModulusOfContinuity.id t₀) = 1 / 2
    rw [hmul2, integralFunctional_smul, integralFunctional_apply]
    have heq : (Set.univ : Set T) = {s : T | (0 : ℝ) ≤ s.1 ∧ s.1 ≤ 1} := by
      ext s; simp [s.2.1, s.2.2]
    have hint : ∫ s in Set.univ, omegaDistProfile ModulusOfContinuity.id t₀ s ∂μ = 1 / 2 := by
      rw [heq]
      simp_rw [omegaDistProfile_apply]
      rw [setIntegral_unitInterval_dist_of_ge (a := 0) (b := 1) le_rfl zero_le_one le_rfl t₀ le_rfl]
      norm_num [t₀]
    rw [hint]; norm_num
  refine ⟨hΛ, hχ_nonneg, hχ_pos, havg, hdecomp, hex, hopt, ?_⟩
  intro Φ_lit Φ_half hlit hhalf
  have hlit_eq : ∀ f : hoelderBMFSet ModulusOfContinuity.id T ℝ,
      Φ_lit (weightedMeasurementInfo φ Λ χ f) = φ (χ 0) • Λ 0 ((χ 0).smulFun f.1) := fun f ↦ by
    rw [hlit, weightedMeasurementInfo_apply, hφ_chi]; simp [smul_eq_mul]
  have hconst_info : ∀ c : ℝ,
      weightedMeasurementInfo (ω := ModulusOfContinuity.id) φ Λ χ ⟨BoundedMeasurableFun.const T c,
        mem_hoelderBMFSet_iff.mpr <| by
          rw [funext (BoundedMeasurableFun.const_apply c)]
          exact const_mem_hoelderClass (ω := ModulusOfContinuity.id) (T := T) c⟩ 0 = c := fun c ↦ by
    have hsmul : (χ 0).smulFun (BoundedMeasurableFun.const T c) =
        BoundedMeasurableFun.const T (2 * c) :=
      BoundedMeasurableFun.ext fun _ ↦ by simp [χ, smul_eq_mul]
    rw [weightedMeasurementInfo_apply, hφ_chi, hsmul]
    change 2⁻¹ • lIntegral (ConvexifyingOperator.id ℝ) μ (BoundedMeasurableFun.const T (2 * c)) = c
    rw [lIntegral_const, hμr_univ]; simp [smul_eq_mul]
  have htop_lit : recoveryError (fun f ↦ lam (f t₀))
      (hoelderBMFSet ModulusOfContinuity.id T ℝ) (weightedMeasurementInfo φ Λ χ) Φ_lit = ⊤ := by
    by_contra hr_top
    set r := recoveryError (fun f ↦ lam (f t₀))
      (hoelderBMFSet ModulusOfContinuity.id T ℝ) (weightedMeasurementInfo φ Λ χ) Φ_lit
    let c : ℝ := r.toReal + 1
    have hc_pos : 0 < c := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    let fc : hoelderBMFSet ModulusOfContinuity.id T ℝ :=
      ⟨BoundedMeasurableFun.const T c, mem_hoelderBMFSet_iff.mpr <| by
        rw [funext (BoundedMeasurableFun.const_apply c)]
        exact const_mem_hoelderClass (ω := ModulusOfContinuity.id) (T := T) c⟩
    have hle : edist (lam (fc.1 t₀)) (Φ_lit (weightedMeasurementInfo φ Λ χ fc)) ≤ r :=
      edist_le_recoveryError (Λ := fun f ↦ lam (f t₀))
        (I := weightedMeasurementInfo φ Λ χ) (Φ := Φ_lit) fc.2
    have hed : edist (lam (fc.1 t₀)) (Φ_lit (weightedMeasurementInfo φ Λ χ fc)) =
        ENNReal.ofReal (3 * c) := by
      rw [hlit, hconst_info, hφ_chi, edist_dist, Real.dist_eq]
      simp only [fc, lam, ConvexifyingOperator.id_apply, BoundedMeasurableFun.const_apply,
        smul_eq_mul]
      rw [show c - 2 * (2 * c) = -(3 * c) by ring, abs_neg, abs_of_nonneg (by positivity)]
    have hreal : 3 * c ≤ r.toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (hed ▸ hle.trans_eq (ENNReal.ofReal_toReal hr_top).symm)
    linarith [show c = r.toReal + 1 from rfl]
  have htop_half : recoveryError (fun f ↦ lam (f t₀))
      (hoelderBMFSet ModulusOfContinuity.id T ℝ) (weightedMeasurementInfo φ Λ χ) Φ_half = ⊤ := by
    by_contra hr_top
    set r := recoveryError (fun f ↦ lam (f t₀))
      (hoelderBMFSet ModulusOfContinuity.id T ℝ) (weightedMeasurementInfo φ Λ χ) Φ_half
    let c : ℝ := r.toReal + 1
    have hc_pos : 0 < c := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    let fc : hoelderBMFSet ModulusOfContinuity.id T ℝ :=
      ⟨BoundedMeasurableFun.const T c, mem_hoelderBMFSet_iff.mpr <| by
        rw [funext (BoundedMeasurableFun.const_apply c)]
        exact const_mem_hoelderClass (ω := ModulusOfContinuity.id) (T := T) c⟩
    have hle : edist (lam (fc.1 t₀)) (Φ_half (weightedMeasurementInfo φ Λ χ fc)) ≤ r :=
      edist_le_recoveryError (Λ := fun f ↦ lam (f t₀))
        (I := weightedMeasurementInfo φ Λ χ) (Φ := Φ_half) fc.2
    have hed : edist (lam (fc.1 t₀)) (Φ_half (weightedMeasurementInfo φ Λ χ fc)) =
        ENNReal.ofReal c := by
      rw [hhalf, hconst_info, hφ_chi, edist_dist, Real.dist_eq]
      simp only [fc, lam, ConvexifyingOperator.id_apply, BoundedMeasurableFun.const_apply,
        smul_eq_mul]
      rw [show c - 2 * c = -c by ring, abs_neg, abs_of_nonneg hc_pos.le]
    have hreal : c ≤ r.toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (hed ▸ hle.trans_eq (ENNReal.ofReal_toReal hr_top).symm)
    linarith [show c = r.toReal + 1 from rfl]
  refine ⟨hlit_eq, htop_lit, htop_half, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isOptimalRecoveryMethod_iff, htop_lit, hopt] at h
    exact ENNReal.ofReal_ne_top h.symm
  · rw [isOptimalRecoveryMethod_iff, htop_half, hopt] at h
    exact ENNReal.ofReal_ne_top h.symm

/-- Strict inequality in optimal recovery of `P (f t₀)` from `n = 2` overlapping interval mean
values on `[0, 1]` (`Q₀ = [0, 1]`, `Q₁ = [1/2, 1]`): the minimum single-set bound is `1 / 2`,
whereas `Φ(y₀, y₁) = 2 * y₀ - y₁` achieves recovery error at most `1 / 4 < 1 / 2`. -/
theorem erratum2_corollary3_strict_ineq_n_two :
    let T := Set.Icc (0 : ℝ) 1
    let P := ConvexifyingOperator.id ℝ
    let μ := unitIntervalMeasure
    let t₀ : T := ⟨0, le_rfl, zero_le_one⟩
    let Q : Fin 2 → Set T := ![Set.univ, {s : T | (1 / 2 : ℝ) ≤ s.1}]
    (∀ i, IsCompact (Q i)) ∧ (∀ i, 0 < μ (Q i)) ∧
    (μ.real (Q 0))⁻¹ * ∫ s in Q 0, ModulusOfContinuity.id (dist t₀ s) ∂μ = 1 / 2 ∧
    (μ.real (Q 1))⁻¹ * ∫ s in Q 1, ModulusOfContinuity.id (dist t₀ s) ∂μ = 3 / 4 ∧
    (⨅ i : Fin 2, (μ.real (Q i))⁻¹ * ∫ s in Q i,
      ModulusOfContinuity.id (dist t₀ s) ∂μ) = 1 / 2 ∧
    recoveryError (fun f ↦ P (f t₀)) (hoelderBMFSet ModulusOfContinuity.id T ℝ)
      (meanValueInfo P μ Q) (fun y ↦ 2 * y 0 - y 1) ≤ ENNReal.ofReal (1 / 4) ∧
    optimalRecoveryError (fun f ↦ P (f t₀)) (hoelderBMFSet ModulusOfContinuity.id T ℝ)
      (meanValueInfo P μ Q) < ENNReal.ofReal (1 / 2) ∧
    ¬ IsOptimalRecoveryMethod (fun f ↦ P (f t₀)) (hoelderBMFSet ModulusOfContinuity.id T ℝ)
      (meanValueInfo P μ Q) (fun y ↦ y 0) := by
  intro T P μ t₀ Q
  have hQ0_cmp : IsCompact (Q 0) := isCompact_univ
  have hQ1_cmp : IsCompact (Q 1) := (isClosed_le continuous_const continuous_subtype_val).isCompact
  have hQ0_eq : Q 0 = {s : T | (0 : ℝ) ≤ s.1 ∧ s.1 ≤ 1} := by ext s; simp [Q, s.2.1, s.2.2]
  have hQ1_eq : Q 1 = {s : T | (1 / 2 : ℝ) ≤ s.1 ∧ s.1 ≤ 1} := by ext s; simp [Q, s.2.2]
  have hμQ0 : μ (Q 0) = 1 := by rw [hQ0_eq, unitIntervalMeasure_Icc le_rfl le_rfl]; norm_num
  have hμQ1 : μ (Q 1) = ENNReal.ofReal (1 / 2) := by
    rw [hQ1_eq, unitIntervalMeasure_Icc (by norm_num) le_rfl]; norm_num
  have hμr0 : μ.real (Q 0) = 1 := by simp [MeasureTheory.measureReal_def, hμQ0]
  have hμr1 : μ.real (Q 1) = 1 / 2 := by simp [MeasureTheory.measureReal_def, hμQ1]
  have hint0 : ∫ s in Q 0, ModulusOfContinuity.id (dist t₀ s) ∂μ = 1 / 2 := by
    rw [hQ0_eq, setIntegral_unitInterval_dist_of_ge le_rfl zero_le_one le_rfl t₀ le_rfl]; norm_num
  have hint1 : ∫ s in Q 1, ModulusOfContinuity.id (dist t₀ s) ∂μ = 3 / 8 := by
    rw [hQ1_eq, setIntegral_unitInterval_dist_of_ge (by norm_num) (by norm_num) le_rfl t₀
      (by norm_num)]; norm_num
  have hval0 : (μ.real (Q 0))⁻¹ * ∫ s in Q 0, ModulusOfContinuity.id (dist t₀ s) ∂μ = 1 / 2 := by
    rw [hμr0, hint0]; norm_num
  have hval1 : (μ.real (Q 1))⁻¹ * ∫ s in Q 1, ModulusOfContinuity.id (dist t₀ s) ∂μ = 3 / 4 := by
    rw [hμr1, hint1]; norm_num
  have hbound : (⨅ i : Fin 2, (μ.real (Q i))⁻¹ * ∫ s in Q i,
      ModulusOfContinuity.id (dist t₀ s) ∂μ) = 1 / 2 := by
    have hrng : (Set.range fun i : Fin 2 ↦ (μ.real (Q i))⁻¹ *
        ∫ s in Q i, ModulusOfContinuity.id (dist t₀ s) ∂μ) = {1 / 2, 3 / 4} := by
      ext r; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
        Set.mem_singleton_iff, hval0, hval1, eq_comm]
    rw [iInf, hrng]; norm_num
  let Q_half : Set T := {s : T | s.1 ≤ (1 / 2 : ℝ)}
  let Q_right : Set T := {s : T | (1 / 2 : ℝ) < s.1}
  have hQ_half_eq : Q_half = {s : T | (0 : ℝ) ≤ s.1 ∧ s.1 ≤ 1 / 2} := by ext s; simp [Q_half, s.2.1]
  have hμQ_half : μ Q_half = ENNReal.ofReal (1 / 2) := by
    rw [hQ_half_eq, unitIntervalMeasure_Icc le_rfl (by norm_num)]; norm_num
  have hμr_half : μ.real Q_half = 1 / 2 := by simp [MeasureTheory.measureReal_def, hμQ_half]
  have hQ_half_pos : 0 < μ Q_half := by rw [hμQ_half]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hint_half : ∫ s in Q_half, ModulusOfContinuity.id (dist t₀ s) ∂μ = 1 / 8 := by
    rw [hQ_half_eq,
      setIntegral_unitInterval_dist_of_ge le_rfl (by norm_num) (by norm_num) t₀ le_rfl]
    norm_num
  have herr_phi : recoveryError (fun f ↦ P (f t₀)) (hoelderBMFSet ModulusOfContinuity.id T ℝ)
      (meanValueInfo P μ Q) (fun y ↦ 2 * y 0 - y 1) ≤ ENNReal.ofReal (1 / 4) := by
    rw [recoveryError_le_ofReal_iff (by norm_num)]; intro f hf
    have hQ_right_meas : MeasurableSet Q_right :=
      continuous_subtype_val.measurable measurableSet_Ioi
    let pt : Set T := {⟨1 / 2, by norm_num, by norm_num⟩}
    have hdisj : Disjoint Q_half Q_right :=
      Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt_of_ge (show s.1 ≤ 1 / 2 from h1) h2
    have hdisj1 : Disjoint pt Q_right := Set.disjoint_left.mpr fun s h1 h2 ↦ by
      rw [Set.mem_singleton_iff] at h1; change (1 / 2 : ℝ) < s.1 at h2
      rw [h1] at h2; norm_num at h2
    have hμ_pt : μ pt = 0 := by rw [unitIntervalMeasure_apply (measurableSet_singleton _)]; simp
    have hzero_pt : setLIntegral P μ pt f = 0 := dist_le_zero.mp <| by
      have hle := dist_setLIntegral_le P μ pt f 0
      rwa [setLIntegral_zero, MeasureTheory.Measure.restrict_eq_zero.mpr hμ_pt,
        MeasureTheory.integral_zero_measure] at hle
    have h0 : setLIntegral P μ (Q 0) f =
        setLIntegral P μ Q_half f + setLIntegral P μ Q_right f := by
      rw [show Q 0 = Q_half ∪ Q_right by ext s; simp [Q, Q_half, Q_right, le_or_gt],
        setLIntegral_union P μ hdisj hQ_right_meas f]
    have h1 : setLIntegral P μ (Q 1) f = setLIntegral P μ Q_right f := by
      have hunion1 : Q 1 = pt ∪ Q_right := by
        ext s; simp only [Q, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_ofPred_eq,
          Set.mem_union, Set.mem_singleton_iff, Q_right, pt, Subtype.ext_iff]
        exact ⟨fun hs ↦ (eq_or_lt_of_le hs).imp Eq.symm id,
          fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩
      rw [hunion1, setLIntegral_union P μ hdisj1 hQ_right_meas f, hzero_pt, zero_add]
    have hphi_eq : 2 * meanValueInfo P μ Q ⟨f, hf⟩ 0 - meanValueInfo P μ Q ⟨f, hf⟩ 1 =
        (μ.real Q_half)⁻¹ • setLIntegral P μ Q_half f := by
      simp only [meanValueInfo_apply, hμr0, hμr1, smul_eq_mul, h0, h1, hμr_half]; ring
    have hof : BoundedMeasurableFun.ofHoelder hf = f :=
      BoundedMeasurableFun.ext (BoundedMeasurableFun.ofHoelder_apply hf)
    have host := ostrowski_ineq_setLIntegral P μ hQ_half_pos t₀ hf
    rw [hof, hμr_half, hint_half] at host
    rw [hphi_eq, hμr_half]; linarith
  have hlt : optimalRecoveryError (fun f ↦ P (f t₀)) (hoelderBMFSet ModulusOfContinuity.id T ℝ)
      (meanValueInfo P μ Q) < ENNReal.ofReal (1 / 2) :=
    (optimalRecoveryError_le _).trans_lt
      (herr_phi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)))
  have hQ_pos' : ∀ i : Fin 2, 0 < μ (Q i) := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [hμQ0]; exact zero_lt_one
    · rw [hμQ1]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  refine ⟨fun i ↦ by fin_cases i <;> assumption, hQ_pos', hval0, hval1, hbound, herr_phi, hlt, ?_⟩
  intro hopt_zero
  let f₁ :=
    BoundedMeasurableFun.ofHoelder (dist_point_mem_hoelderClass (ω := ModulusOfContinuity.id) t₀)
  have hf₁ : f₁ ∈ hoelderBMFSet ModulusOfContinuity.id T ℝ := mem_hoelderBMFSet_iff.mpr <| by
    rw [funext (BoundedMeasurableFun.ofHoelder_apply _)]
    exact dist_point_mem_hoelderClass t₀
  have hset : setLIntegral P μ (Q 0) f₁ = 1 / 2 := by
    rw [setLIntegral_id_eq_setIntegral]; simpa [f₁] using hint0
  have herr_zero : ENNReal.ofReal (1 / 2) ≤
      recoveryError (fun f ↦ P (f t₀)) (hoelderBMFSet ModulusOfContinuity.id T ℝ)
        (meanValueInfo P μ Q) (fun y ↦ y 0) := by
    have hle := edist_le_recoveryError (Λ := fun f ↦ P (f t₀))
      (I := meanValueInfo P μ Q) (Φ := fun y ↦ y 0) hf₁
    rwa [show edist (P (f₁ t₀)) (meanValueInfo P μ Q ⟨f₁, hf₁⟩ 0) = ENNReal.ofReal (1 / 2) by
      rw [edist_dist, Real.dist_eq, meanValueInfo_apply, hμr0, hset]; simp [P, f₁, t₀]] at hle
  rw [isOptimalRecoveryMethod_iff] at hopt_zero
  exact not_lt_of_ge (hopt_zero ▸ herr_zero) hlt

/-- Strict inequality in optimal recovery of `lam (f t)` from `n = 2` weighted `(lam, φ)`
measurements without multi-measurement compatibility. -/
theorem erratum2_theorem5_strict_ineq_n_two :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T) (_ : MeasurableSpace T)
      (_ : BorelSpace T) (lam : ℝ → ℝ) (φ : BoundedMeasurableFun T ℝ → ℝ)
      (Λ : Fin 2 → BoundedMeasurableFun T ℝ → ℝ) (χ : Fin 2 → BoundedMeasurableFun T ℝ) (t : T),
      (∀ i, IsLambdaPhiOperator lam φ (Λ i)) ∧ (∀ i s, 0 ≤ χ i s) ∧ (∀ i, 0 < φ (χ i)) ∧
      (∃ seq : ℕ → ℝ, (∀ k, seq k ∈ dualExtremalSet lam) ∧ IsLambdaExtremalSeq lam seq) ∧
      (∀ i : Fin 2, (φ (χ 0))⁻¹ * φ (χ 0 * omegaDistProfile ModulusOfContinuity.id t) ≤
        (φ (χ i))⁻¹ * φ (χ i * omegaDistProfile ModulusOfContinuity.id t)) ∧
      IsChiAveraging φ (χ 0) ∧ SatisfiesSignedDecomp lam φ (Λ 0) ∧
      optimalRecoveryError (fun f ↦ lam (f t)) (hoelderBMFSet ModulusOfContinuity.id T ℝ)
        (weightedMeasurementInfo φ Λ χ) <
        ENNReal.ofReal (⨅ i : Fin 2,
          (φ (χ i))⁻¹ * φ (χ i * omegaDistProfile ModulusOfContinuity.id t)) := by
  have h2 := erratum2_corollary3_strict_ineq_n_two; dsimp only at h2
  rcases h2 with ⟨hQ_cmp, hQ_pos, hval0, hval1, hbound, _, hlt, _⟩
  let T := Set.Icc (0 : ℝ) 1; let P := ConvexifyingOperator.id ℝ; let μ := unitIntervalMeasure
  let t₀ : T := ⟨0, le_rfl, zero_le_one⟩
  let Q : Fin 2 → Set T := ![Set.univ, {s : T | (1 / 2 : ℝ) ≤ s.1}]
  have hQ_meas : ∀ i : Fin 2, MeasurableSet (Q i) := fun i ↦ (hQ_cmp i).measurableSet
  let φ : BoundedMeasurableFun T ℝ → ℝ := integralFunctional μ Set.univ
  let Λ : Fin 2 → BoundedMeasurableFun T ℝ → ℝ := fun _ ↦ lIntegral P μ
  let χ : Fin 2 → BoundedMeasurableFun T ℝ :=
    fun i ↦ BoundedMeasurableFun.indicatorOne (hQ_meas i)
  have hrewrite : ∀ i : Fin 2, (φ (χ i))⁻¹ * φ (χ i * omegaDistProfile ModulusOfContinuity.id t₀) =
      (μ.real (Q i))⁻¹ * ∫ s in Q i, ModulusOfContinuity.id (dist t₀ s) ∂μ := fun i ↦ by
    change (integralFunctional μ Set.univ (BoundedMeasurableFun.indicatorOne (hQ_meas i)))⁻¹ *
        integralFunctional μ Set.univ
          (BoundedMeasurableFun.indicatorOne (hQ_meas i) *
            omegaDistProfile ModulusOfContinuity.id t₀) = _
    rw [integralFunctional_univ_indicatorOne, integralFunctional_univ_indicatorOne_mul,
      integralFunctional_apply]
    simp_rw [omegaDistProfile_apply]
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, P, φ, Λ, χ, t₀,
    fun _ ↦ isLambdaPhiOperator_lIntegral P μ,
    fun i ↦ indicatorOne_nonneg (hQ_meas i),
    fun i ↦ integralFunctional_indicatorOne_pos μ (hQ_meas i) (hQ_pos i),
    P.exists_dualExtremal_seq_of_ne_zero (isInvertibleElem_iff.mpr ⟨-1, add_neg_cancel 1⟩)
      (isConvexElem_of_module 1) one_ne_zero,
    fun i ↦ by
      fin_cases i
      · exact le_rfl
      · change (φ (χ 0))⁻¹ * φ (χ 0 * omegaDistProfile ModulusOfContinuity.id t₀) ≤
          (φ (χ 1))⁻¹ * φ (χ 1 * omegaDistProfile ModulusOfContinuity.id t₀)
        rw [hrewrite 0, hrewrite 1, hval0, hval1]; norm_num,
    isChiAveraging_integralFunctional μ (hQ_meas 0)
      (ENNReal.toReal_pos (hQ_pos 0).ne' (MeasureTheory.measure_ne_top μ (Q 0))),
    satisfiesSignedDecomp_lIntegral P μ, ?_⟩
  rw [show weightedMeasurementInfo φ Λ χ =
      meanValueInfo (ω := ModulusOfContinuity.id) P μ Q from
    funext fun f ↦ (meanValueInfo_eq_weightedMeasurementInfo P μ hQ_meas f).symm,
    show (⨅ i : Fin 2, (φ (χ i))⁻¹ * φ (χ i * omegaDistProfile ModulusOfContinuity.id t₀)) =
      1 / 2 by simp_rw [hrewrite]; exact hbound]
  exact hlt

/-- Non-vacuity check for `corollary3_eq_of_compat` with `n = 2` on `T = [0, 1]`, `t = 1/2`,
`Q₀ = [0, 1/2]`, `Q₁ = [1/2, 1]`, yielding exact optimal recovery error `1/4`. -/
theorem corollary3_compat_nonvacuous_n_two {X : Type*}
    [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
    (P : ConvexifyingOperator X) (hex : ∃ x : X, IsInvertibleElem x ∧ IsConvexElem x ∧ x ≠ 0) :
    let T := Set.Icc (0 : ℝ) 1; let μ := unitIntervalMeasure
    let t₀ : T := ⟨1 / 2, by norm_num, by norm_num⟩
    let Q : Fin 2 → Set T := ![{s : T | s.1 ≤ (1 / 2 : ℝ)}, {s : T | (1 / 2 : ℝ) ≤ s.1}]
    optimalRecoveryError (fun f ↦ P (f t₀)) (hoelderBMFSet ModulusOfContinuity.id T X)
        (meanValueInfo P μ Q) = ENNReal.ofReal (1 / 4) := by
  intro T μ t₀ Q
  have hQ_meas : ∀ i : Fin 2, MeasurableSet (Q i) := fun i ↦ by
    fin_cases i
    · exact (isClosed_le continuous_subtype_val continuous_const).isCompact.measurableSet
    · exact (isClosed_le continuous_const continuous_subtype_val).isCompact.measurableSet
  have hQ0_eq : Q 0 = {s : T | (0 : ℝ) ≤ s.1 ∧ s.1 ≤ 1 / 2} := by ext s; simp [Q, s.2.1]
  have hQ1_eq : Q 1 = {s : T | (1 / 2 : ℝ) ≤ s.1 ∧ s.1 ≤ 1} := by ext s; simp [Q, s.2.2]
  have hμQ0 : μ (Q 0) = ENNReal.ofReal (1 / 2) := by
    rw [hQ0_eq, unitIntervalMeasure_Icc le_rfl (by norm_num)]; norm_num
  have hμQ1 : μ (Q 1) = ENNReal.ofReal (1 / 2) := by
    rw [hQ1_eq, unitIntervalMeasure_Icc (by norm_num) le_rfl]; norm_num
  have hμr0 : μ.real (Q 0) = 1 / 2 := by simp [MeasureTheory.measureReal_def, hμQ0]
  have hμr1 : μ.real (Q 1) = 1 / 2 := by simp [MeasureTheory.measureReal_def, hμQ1]
  have hQ_pos : ∀ i : Fin 2, 0 < μ (Q i) := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [hμQ0]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    · rw [hμQ1]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hint0 : ∫ s in Q 0, ModulusOfContinuity.id (dist t₀ s) ∂μ = 1 / 8 := by
    rw [hQ0_eq, setIntegral_unitInterval_dist_of_le le_rfl (by norm_num) (by norm_num) t₀ le_rfl]
    norm_num
  have hint1 : ∫ s in Q 1, ModulusOfContinuity.id (dist t₀ s) ∂μ = 1 / 8 := by
    rw [hQ1_eq, setIntegral_unitInterval_dist_of_ge (by norm_num) (by norm_num) le_rfl t₀ le_rfl]
    norm_num
  have hval0 : (μ.real (Q 0))⁻¹ * ∫ s in Q 0, ModulusOfContinuity.id (dist t₀ s) ∂μ = 1 / 4 := by
    rw [hμr0, hint0]; norm_num
  have hval1 : (μ.real (Q 1))⁻¹ * ∫ s in Q 1, ModulusOfContinuity.id (dist t₀ s) ∂μ = 1 / 4 := by
    rw [hμr1, hint1]; norm_num
  have hmin : ∀ i : Fin 2, (μ.real (Q 0))⁻¹ * ∫ s in Q 0, ModulusOfContinuity.id (dist t₀ s) ∂μ ≤
      (μ.real (Q i))⁻¹ * ∫ s in Q i, ModulusOfContinuity.id (dist t₀ s) ∂μ := fun i ↦ by
    fin_cases i
    · exact le_rfl
    · change (μ.real (Q 0))⁻¹ * ∫ s in Q 0, ModulusOfContinuity.id (dist t₀ s) ∂μ ≤
        (μ.real (Q 1))⁻¹ * ∫ s in Q 1, ModulusOfContinuity.id (dist t₀ s) ∂μ
      rw [hval0, hval1]
  have hcompat : ∀ j : Fin 2, ∫ s in Q j, centeredProfile (integralFunctional μ Set.univ)
      (BoundedMeasurableFun.indicatorOne (hQ_meas 0))
      (omegaDistProfile ModulusOfContinuity.id t₀) s ∂μ = 0 := fun j ↦ by
    have hcongr : ∀ s, centeredProfile (integralFunctional μ Set.univ)
        (BoundedMeasurableFun.indicatorOne (hQ_meas 0))
        (omegaDistProfile ModulusOfContinuity.id t₀) s =
        ModulusOfContinuity.id (dist t₀ s) - 1 / 4 := fun s ↦ by
      rw [centeredProfile_apply, integralFunctional_univ_indicatorOne μ (hQ_meas 0),
        integralFunctional_univ_mul_indicatorOne μ (hQ_meas 0), integralFunctional_apply]
      simp_rw [omegaDistProfile_apply]; rw [hμr0, hint0]; norm_num
    simp_rw [hcongr]
    rw [MeasureTheory.integral_sub (integrable_omegaDistProfile μ (Q j) ModulusOfContinuity.id t₀)
        (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_restrict_apply_univ]
    fin_cases j
    · change (∫ s in Q 0, ModulusOfContinuity.id (dist t₀ s) ∂μ) - μ.real (Q 0) * (1 / 4) = 0
      rw [hint0, hμr0]; norm_num
    · change (∫ s in Q 1, ModulusOfContinuity.id (dist t₀ s) ∂μ) - μ.real (Q 1) * (1 / 4) = 0
      rw [hint1, hμr1]; norm_num
  have heq := corollary3_eq_of_compat (ω := ModulusOfContinuity.id) P μ hQ_meas hQ_pos t₀ 0
    hmin hex hcompat
  have hrng : (Set.range fun i : Fin 2 ↦ (μ.real (Q i))⁻¹ *
      ∫ s in Q i, ModulusOfContinuity.id (dist t₀ s) ∂μ) = {1 / 4} := by
    ext r; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_singleton_iff, hval0, hval1]
    exact ⟨fun h ↦ h.elim Eq.symm Eq.symm, fun h ↦ Or.inl h.symm⟩
  rwa [iInf, hrng, csInf_singleton] at heq

end ErrataAndNonVacuity

end Papers.arxiv_2508_18747
