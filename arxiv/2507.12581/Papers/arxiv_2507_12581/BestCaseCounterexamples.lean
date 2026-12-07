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

public import Papers.arxiv_2507_12581.BestCaseRhoOne

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Counterexamples to Unpatched $\rho = 1$ Formulations

Explicit probability-space counterexamples for the unpatched source statements of
Theorem 5 (`rho_1_theorem`, `sections/Appendix_B_theory.tex:50-67`,
`sections/Theorem_rho_plus_one.tex:24`) in Bodik, Huang, and Yu (`arXiv:2507.12581v2`):
* `Papers.arxiv_2507_12581.rho_1_theorem_swapped_index_counterexample`: exhibits the swapped
  `(e_1, u_1)` / `(e_0, l_0)` small-bias inequality failing even on a single stratum `X = Unit`
  with $Z \sim \mathrm{Uniform}[-1, 1]$, $Y(0) = Z$, $Y(1) = \tfrac{1}{2} Z$.
* `Papers.arxiv_2507_12581.rho_1_theorem_crossing_sdRatio_counterexample`: exhibits a two-point
  covariate space `X : Bool` where $b_x$ crosses `1` (`1 / 2` on `false`, `2` on `true`) and all
  repaired small-bias equalities hold alongside $9 / 10$ marginal arm coverage, yet marginal
  $CW(1)$ coverage drops to $4 / 5 < 9 / 10$.

## Source correspondence

* Theorem 5 / `rho_1_theorem` (`sections/Appendix_B_theory.tex:50-67`,
  `sections/Theorem_rho_plus_one.tex:24`): `rho_1_theorem_swapped_index_counterexample`,
  `rho_1_theorem_crossing_sdRatio_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2507_12581

/-! ### 1. Uniform $[-1, 1]$ and Counterexamples for Theorem 5 (`rho_1_theorem`) -/

section RhoOneCounterexamples

private def unifNegOneOne : Measure ℝ :=
  (ENNReal.ofReal (1 / 2)) • (volume.restrict (Set.Icc (-1 : ℝ) 1))

private local instance instIsProbabilityMeasureUnifNegOneOne :
    IsProbabilityMeasure unifNegOneOne := by
  constructor
  rw [unifNegOneOne, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma unifNegOneOne_real_Icc_sub {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    unifNegOneOne.real (Set.Icc a b) = (b - a) / 2 := by
  rw [measureReal_def, unifNegOneOne, smul_apply, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc ha hb), Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma unifNegOneOne_real_Ici {a : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    unifNegOneOne.real (Set.Ici a) = (1 - a) / 2 := by
  have h1 : unifNegOneOne (Set.Ici a) = unifNegOneOne (Set.Icc a 1) := by
    rw [unifNegOneOne, smul_apply, smul_apply,
      Measure.restrict_apply measurableSet_Ici, Measure.restrict_apply measurableSet_Icc]
    congr 2; ext z; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨⟨h1, h3⟩, ha1.trans h1, h3⟩,
      fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, ha1.trans h1, h2⟩⟩
  rw [measureReal_def, h1, ← measureReal_def, unifNegOneOne_real_Icc_sub ha1 le_rfl ha2]

private lemma unifNegOneOne_real_Iic {b : ℝ} (hb1 : -1 ≤ b) (hb2 : b ≤ 1) :
    unifNegOneOne.real (Set.Iic b) = (b + 1) / 2 := by
  have h1 : unifNegOneOne (Set.Iic b) = unifNegOneOne (Set.Icc (-1) b) := by
    rw [unifNegOneOne, smul_apply, smul_apply,
      Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Icc]
    congr 2; ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨⟨h2, h1⟩, h2, h1.trans hb2⟩,
      fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h2, h1, h2.trans hb2⟩⟩
  rw [measureReal_def, h1, ← measureReal_def, unifNegOneOne_real_Icc_sub le_rfl hb2 hb1]; ring

private lemma unifNegOneOne_real_Ici_of_le {a : ℝ} (ha : a ≤ -1) :
    unifNegOneOne.real (Set.Ici a) = 1 := by
  refine le_antisymm measureReal_le_one ?_
  have h1 : unifNegOneOne.real (Set.Ici (-1 : ℝ)) = 1 := by
    rw [unifNegOneOne_real_Ici le_rfl (by norm_num)]; norm_num
  exact h1 ▸ measureReal_mono (Set.Ici_subset_Ici.mpr ha)

private lemma unifNegOneOne_real_Iic_of_ge {b : ℝ} (hb : 1 ≤ b) :
    unifNegOneOne.real (Set.Iic b) = 1 := by
  refine le_antisymm measureReal_le_one ?_
  have h1 : unifNegOneOne.real (Set.Iic (1 : ℝ)) = 1 := by
    rw [unifNegOneOne_real_Iic (by norm_num) le_rfl]; norm_num
  exact h1 ▸ measureReal_mono (Set.Iic_subset_Iic.mpr hb)

private lemma unifNegOneOne_int_var :
    (∫ z, z ∂unifNegOneOne = 0) ∧ Var[(id : ℝ → ℝ); unifNegOneOne] = 1 / 3 := by
  have hint : ∫ z, z ∂unifNegOneOne = 0 := by
    rw [unifNegOneOne, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpow := integral_pow (a := (-1 : ℝ)) (b := 1) 1
    simp only [pow_one] at hpow
    rw [hpow]; norm_num
  refine ⟨hint, ?_⟩
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, hint, sub_zero]
  rw [unifNegOneOne, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hpow := integral_pow (a := (-1 : ℝ)) (b := 1) 2
  rw [hpow]; norm_num

private lemma unifNegOneOne_linear_moments {c : ℝ} (hc : 0 < c) :
    let μ := unifNegOneOne.map (fun z : ℝ ↦ (z, c * z))
    pearsonCorr Prod.fst Prod.snd μ = 1 ∧
      √Var[(Prod.snd : ℝ × ℝ → ℝ); μ] / √Var[(Prod.fst : ℝ × ℝ → ℝ); μ] = c ∧
      (∫ p, p.1 ∂μ) = 0 ∧ (∫ p, p.2 ∂μ) = 0 := by
  obtain ⟨hZ_int, hZ_var⟩ := unifNegOneOne_int_var
  have hm : Measurable (fun z : ℝ ↦ (z, c * z)) :=
    measurable_id.prodMk (measurable_const.mul measurable_id)
  have hv0 : Var[(Prod.fst : ℝ × ℝ → ℝ); unifNegOneOne.map (fun z : ℝ ↦ (z, c * z))] = 1 / 3 := by
    rw [variance_map measurable_fst.aemeasurable hm.aemeasurable]; exact hZ_var
  have hv1 : Var[(Prod.snd : ℝ × ℝ → ℝ); unifNegOneOne.map (fun z : ℝ ↦ (z, c * z))] =
      c ^ 2 * (1 / 3) := by
    rw [variance_map measurable_snd.aemeasurable hm.aemeasurable]
    change Var[fun z : ℝ ↦ c * z; unifNegOneOne] = _
    rw [variance_const_mul]; change c ^ 2 * Var[id; unifNegOneOne] = _; rw [hZ_var]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pearsonCorr_def,
      covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        hm.aemeasurable, hv0, hv1]
    change cov[id, fun z : ℝ ↦ c * id z; unifNegOneOne] / _ = 1
    rw [covariance_const_mul_right, covariance_self measurable_id.aemeasurable, hZ_var,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    have hsq : √(1 / 3 : ℝ) * (c * √(1 / 3 : ℝ)) = c * (1 / 3 : ℝ) := by
      calc √(1 / 3 : ℝ) * (c * √(1 / 3 : ℝ)) = c * (√(1 / 3 : ℝ) * √(1 / 3 : ℝ)) := by ring
        _ = c * (1 / 3 : ℝ) := by rw [Real.mul_self_sqrt (by norm_num)]
    rw [hsq, div_self (by positivity)]
  · rw [hv0, hv1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
      mul_div_cancel_right₀ _ (by positivity)]
  · rw [integral_map hm.aemeasurable measurable_fst.aestronglyMeasurable]; exact hZ_int
  · rw [integral_map hm.aemeasurable measurable_snd.aestronglyMeasurable]
    change ∫ z, c * z ∂unifNegOneOne = 0
    rw [integral_const_mul, hZ_int, mul_zero]

private lemma condDistrib_unit_eq_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → β} (hY : Measurable Y) :
    condDistrib Y (fun _ : Ω ↦ ()) P () = P.map Y := by
  have hprod : P.map (fun ω ↦ ((), Y ω)) =
      (P.map fun _ : Ω ↦ ()) ⊗ₘ Kernel.const Unit (P.map Y) := by
    rw [Measure.compProd_const]
    have hXmap : P.map (fun _ : Ω ↦ ()) = Measure.dirac () := by
      ext s hs; rw [Measure.map_apply measurable_const hs, Measure.dirac_apply' _ hs]
      by_cases h : () ∈ s <;> simp [h]
    rw [hXmap]; ext s hs
    rw [Measure.map_apply (measurable_const.prodMk hY) hs, Measure.prod_apply hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs),
      Measure.map_apply hY (measurable_prodMk_left hs)]; rfl
  have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_const.aemeasurable
    hY.aemeasurable hprod
  have hpos : (P.map fun _ : Ω ↦ ()) {()} ≠ 0 := by
    rw [Measure.map_apply measurable_const (measurableSet_singleton ())]; simp
  by_contra hne
  exact hpos (measure_mono_null (fun x hx ↦ by rcases hx with rfl; exact hne) (ae_iff.mp hae))

/-- **Counterexample 1 to Theorem 5 (`rho_1_theorem`, `sections/Appendix_B_theory.tex:63`, swapped
indices)**: there exists a probability space (`Z ~ Uniform[-1, 1]`, constant covariate `X = Unit`)
with $Y(0) = Z$, $Y(1) = \tfrac{1}{2} Z$ ($\rho = 1$, $b = \tfrac{1}{2} < 1$, $\mu_0 = \mu_1 = 0$)
and $\hat\mu_0 = 21/10$, $l_0 = 29/10$, $\hat\mu_1 = -1/10$, $u_1 = 1/2$, $\tilde\rho = 1$
satisfying all hypotheses of the unpatched source theorem (exact $9/10$ arm coverages and the
source's swapped small-bias inequality $22/10 \le 24/10 + \tfrac{1}{2}(1/10 - 5/10)$), yet
achieving $CW(1)$ coverage $7/10 < 9/10$. -/
theorem rho_1_theorem_swapped_index_counterexample :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℝ → Unit) (Y₀ Y₁ : ℝ → ℝ)
      (μHat₀ μHat₁ l₀ u₁ : ℝ),
      crossWorldCorr P X Y₀ Y₁ () = 1 ∧
        condSdRatio P X Y₀ Y₁ () = 1 / 2 ∧
        0 ≤ l₀ ∧ 0 ≤ u₁ ∧
        P.real {z | μHat₀ - l₀ ≤ Y₀ z} = 9 / 10 ∧
        P.real {z | Y₁ z ≤ μHat₁ + u₁} = 9 / 10 ∧
        let μ₀ := ∫ p, p.1 ∂condDistrib (fun z ↦ (Y₀ z, Y₁ z)) X P ()
        let μ₁ := ∫ p, p.2 ∂condDistrib (fun z ↦ (Y₀ z, Y₁ z)) X P ()
        let b := condSdRatio P X Y₀ Y₁ ()
        (μ₁ - μ₀) - (μHat₁ - μHat₀) ≤
          corrAdjEuclidDist 1 l₀ u₁ + (1 - b) * (condBias₁ μ₁ μHat₁ - u₁) ∧
        P.real {z | Y₁ z - Y₀ z ≤ cwUpper 1 (μHat₁ - μHat₀) l₀ u₁} < 9 / 10 := by
  refine ⟨unifNegOneOne, inferInstance, fun _ ↦ (), fun z ↦ z,
    fun z ↦ (1 / 2 : ℝ) * z, 21 / 10, -1 / 10, 29 / 10, 1 / 2, ?_⟩
  have hY_meas : Measurable (fun z : ℝ ↦ (z, (1 / 2 : ℝ) * z)) :=
    measurable_id.prodMk (measurable_const.mul measurable_id)
  have hcd := condDistrib_unit_eq_map unifNegOneOne hY_meas
  obtain ⟨hcorr, hb, hμ₀, hμ₁⟩ := unifNegOneOne_linear_moments (c := 1 / 2) (by norm_num)
  refine ⟨by rw [crossWorldCorr_apply, hcd]; exact hcorr,
    by rw [condSdRatio_apply, hcd]; exact hb, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · have hset : {z : ℝ | (21 / 10 : ℝ) - 29 / 10 ≤ z} = Set.Ici (-4 / 5) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ici]; constructor <;> intro h <;> linarith
    rw [hset, unifNegOneOne_real_Ici (by norm_num) (by norm_num)]; norm_num
  · have hset : {z : ℝ | (1 / 2 : ℝ) * z ≤ (-1 / 10 : ℝ) + 1 / 2} = Set.Iic (4 / 5) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; constructor <;> intro h <;> linarith
    rw [hset, unifNegOneOne_real_Iic (by norm_num) (by norm_num)]; norm_num
  · dsimp only
    rw [condSdRatio_apply, hcd, hμ₀, hμ₁, hb, corrAdjEuclidDist_one, condBias₁_apply]; norm_num
  · have hcw : cwUpper 1 ((-1 / 10 : ℝ) - 21 / 10) (29 / 10) (1 / 2) = 1 / 5 := by
      rw [cwUpper_eq, corrAdjEuclidDist_one]; norm_num
    rw [hcw]
    have hset : {z : ℝ | (1 / 2 : ℝ) * z - z ≤ (1 / 5 : ℝ)} = Set.Ici (-2 / 5) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ici]; constructor <;> intro h <;> linarith
    rw [hset, unifNegOneOne_real_Ici (by norm_num) (by norm_num)]; norm_num

/-- **Counterexample 2 to Theorem 5 (`rho_1_theorem`, `sections/Appendix_B_theory.tex:50-67`,
crossing $b_x$ regimes)**: on two-point covariate `X : Bool` (`fairBoolMeasure`) and independent
$Z \sim \mathrm{Uniform}[-1, 1]$, with $Y(0) = Z$, $Y(1) = \tfrac{1}{2} Z$ on `false` ($b = 1/2$)
and $Y(1) = 2 Z$ on `true` ($b = 2$), both arms have marginal coverage $9 / 10$, non-negative
half-widths $l_0, u_1 \ge 0$, and the repaired small-bias condition `SmallBiasAt` holds with
equality everywhere, yet marginal $CW(1)$ coverage is $4 / 5 < 9 / 10$. -/
theorem rho_1_theorem_crossing_sdRatio_counterexample :
    ∃ (P : Measure (Bool × ℝ)) (_ : IsProbabilityMeasure P) (X : Bool × ℝ → Bool)
      (Y₀ Y₁ : Bool × ℝ → ℝ) (μHat₀ μHat₁ l₀ u₁ : Bool → ℝ),
      (∀ x, crossWorldCorr P X Y₀ Y₁ x = 1) ∧
        condSdRatio P X Y₀ Y₁ false = 1 / 2 ∧
        condSdRatio P X Y₀ Y₁ true = 2 ∧
        (∀ x, 0 ≤ l₀ x ∧ 0 ≤ u₁ x) ∧
        9 / 10 ≤ P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} ∧
        9 / 10 ≤ P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} ∧
        (∀ x, SmallBiasAt 1 (condSdRatio P X Y₀ Y₁ x)
          (∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
          (∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
          (μHat₀ x) (μHat₁ x) (l₀ x) (u₁ x)) ∧
        P.real {ω | Y₁ ω - Y₀ ω ≤
          cwUpper 1 (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} < 9 / 10 := by
  let _ : IsProbabilityMeasure fairBoolMeasure := instIsProbabilityMeasureFairBoolMeasure
  set P : Measure (Bool × ℝ) := fairBoolMeasure.prod unifNegOneOne
  set X : Bool × ℝ → Bool := Prod.fst
  set Y₀ : Bool × ℝ → ℝ := fun ω ↦ ω.2
  set Y₁ : Bool × ℝ → ℝ := fun ω ↦ if ω.1 then 2 * ω.2 else (1 / 2 : ℝ) * ω.2
  set μHat₀ : Bool → ℝ := fun x ↦ if x then -2 / 5 else 2 / 5
  set μHat₁ : Bool → ℝ := fun x ↦ if x then 1 / 5 else 7 / 10
  set l₀ : Bool → ℝ := fun _ ↦ 1
  set u₁ : Bool → ℝ := fun _ ↦ 1
  refine ⟨P, inferInstance, X, Y₀, Y₁, μHat₀, μHat₁, l₀, u₁, ?_⟩
  have hY₁_meas : Measurable Y₁ :=
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (measurable_const.mul measurable_snd) (measurable_const.mul measurable_snd)
  let φ : Bool → ℝ → ℝ × ℝ := fun x z ↦ (z, if x then 2 * z else (1 / 2 : ℝ) * z)
  have hPX : P.map X = fairBoolMeasure := by
    dsimp only [P, X]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hcd_all : ∀ x : Bool, condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x =
      unifNegOneOne.map (φ x) := by
    let ψ : Bool × ℝ → ℝ × ℝ := fun p ↦ φ p.1 p.2
    have hψ_meas : Measurable ψ := measurable_snd.prodMk hY₁_meas
    let κ' : Kernel Bool (ℝ × ℝ) :=
      ((Kernel.deterministic id measurable_id) ×ₖ Kernel.const Bool unifNegOneOne).map ψ
    have hcomp : P.map (fun ω ↦ (X ω, (Y₀ ω, Y₁ ω))) = P.map X ⊗ₘ κ' := by
      rw [hPX]
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply (measurable_fst.prodMk hψ_meas) hs, Measure.compProd_apply hs,
        Measure.prod_apply ((measurable_fst.prodMk hψ_meas) hs)]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [κ']
      rw [Kernel.map_apply' _ hψ_meas _ (measurable_prodMk_left hs),
        Kernel.deterministic_prod_apply' measurable_id _ _ (hψ_meas (measurable_prodMk_left hs)),
        Kernel.const_apply]
      rfl
    have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
      hψ_meas.aemeasurable hcomp
    rw [hPX] at hae
    intro x
    have hpos : fairBoolMeasure {x} ≠ 0 := by
      rw [fairBoolMeasure_def, smul_apply, add_apply, smul_eq_mul]
      cases x <;> simp
    have hxe : condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x = κ' x := by
      by_contra hne
      have hnull : fairBoolMeasure {b | condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b ≠ κ' b} = 0 :=
        ae_iff.mp hae
      have hsub : {x} ⊆ {b | condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P b ≠ κ' b} := by
        intro b hb; rcases hb with rfl; exact hne
      exact hpos (measure_mono_null hsub hnull)
    rw [hxe]; dsimp only [κ']
    rw [Kernel.map_apply _ hψ_meas, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, id_eq]
    have hdir : (Measure.dirac x).prod unifNegOneOne = unifNegOneOne.map (fun z ↦ (x, z)) := by
      ext u hu
      rw [Measure.prod_apply hu, lintegral_dirac' _ (measurable_measure_prodMk_left hu),
        Measure.map_apply measurable_prodMk_left hu]
    rw [hdir, Measure.map_map hψ_meas measurable_prodMk_left]; rfl
  have hmf := unifNegOneOne_linear_moments (c := 1 / 2) (by norm_num)
  have hmt := unifNegOneOne_linear_moments (c := 2) (by norm_num)
  have hcdf : condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P false =
      unifNegOneOne.map (fun z : ℝ ↦ (z, (1 / 2 : ℝ) * z)) := by
    rw [hcd_all false]; congr 1
  have hcdt : condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P true =
      unifNegOneOne.map (fun z : ℝ ↦ (z, 2 * z)) := by
    rw [hcd_all true]; congr 1
  have hprod_eval : ∀ (S : Set (Bool × ℝ)), MeasurableSet S →
      P.real S = (unifNegOneOne.real (Prod.mk false ⁻¹' S) +
        unifNegOneOne.real (Prod.mk true ⁻¹' S)) / 2 := by
    intro S hS
    rw [measureReal_def, Measure.prod_apply hS,
      ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
        (.of_forall fun _ ↦ measure_lt_top _ _), integral_fairBoolMeasure]; rfl
  have hμ₀_m : Measurable (fun ω : Bool × ℝ ↦ μHat₀ (X ω) - l₀ (X ω)) :=
    (Measurable.of_discrete (f := fun x : Bool ↦ μHat₀ x - l₀ x)).comp measurable_fst
  have hμ₁_m : Measurable (fun ω : Bool × ℝ ↦ μHat₁ (X ω) + u₁ (X ω)) :=
    (Measurable.of_discrete (f := fun x : Bool ↦ μHat₁ x + u₁ x)).comp measurable_fst
  have hcw_m : Measurable
      (fun ω : Bool × ℝ ↦ cwUpper 1 (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))) :=
    (Measurable.of_discrete
      (f := fun x : Bool ↦ cwUpper 1 (μHat₁ x - μHat₀ x) (l₀ x) (u₁ x))).comp measurable_fst
  have hcov₀ : P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} = 9 / 10 := by
    have hS : MeasurableSet {ω : Bool × ℝ | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} :=
      measurableSet_le hμ₀_m measurable_snd
    rw [hprod_eval _ hS]
    have hf : Prod.mk false ⁻¹' {ω : Bool × ℝ | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} =
        Set.Ici (-3 / 5) := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici, X, Y₀, μHat₀, l₀,
        Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro h <;> linarith
    have ht : Prod.mk true ⁻¹' {ω : Bool × ℝ | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} =
        Set.Ici (-7 / 5) := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici, X, Y₀, μHat₀, l₀,
        ↓reduceIte]
      constructor <;> intro h <;> linarith
    rw [hf, ht, unifNegOneOne_real_Ici (by norm_num) (by norm_num),
      unifNegOneOne_real_Ici_of_le (by norm_num)]; norm_num
  have hcov₁ : P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} = 9 / 10 := by
    have hS : MeasurableSet {ω : Bool × ℝ | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} :=
      measurableSet_le hY₁_meas hμ₁_m
    rw [hprod_eval _ hS]
    have hf : Prod.mk false ⁻¹' {ω : Bool × ℝ | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} =
        Set.Iic (17 / 5) := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic, X, Y₁, μHat₁, u₁,
        Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro h <;> linarith
    have ht : Prod.mk true ⁻¹' {ω : Bool × ℝ | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} =
        Set.Iic (3 / 5) := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic, X, Y₁, μHat₁, u₁,
        ↓reduceIte]
      constructor <;> intro h <;> linarith
    rw [hf, ht, unifNegOneOne_real_Iic_of_ge (by norm_num),
      unifNegOneOne_real_Iic (by norm_num) (by norm_num)]; norm_num
  have hite : P.real {ω | Y₁ ω - Y₀ ω ≤
      cwUpper 1 (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} = 4 / 5 := by
    have hS : MeasurableSet {ω : Bool × ℝ |
        Y₁ ω - Y₀ ω ≤ cwUpper 1 (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} :=
      measurableSet_le (hY₁_meas.sub measurable_snd) hcw_m
    rw [hprod_eval _ hS]
    have hcwf : cwUpper 1 (μHat₁ false - μHat₀ false) (l₀ false) (u₁ false) = 3 / 10 := by
      rw [cwUpper_eq, corrAdjEuclidDist_one]; dsimp [μHat₀, μHat₁, l₀, u₁]; norm_num
    have hcwt : cwUpper 1 (μHat₁ true - μHat₀ true) (l₀ true) (u₁ true) = 3 / 5 := by
      rw [cwUpper_eq, corrAdjEuclidDist_one]; dsimp [μHat₀, μHat₁, l₀, u₁]; norm_num
    have hf : Prod.mk false ⁻¹' {ω : Bool × ℝ |
        Y₁ ω - Y₀ ω ≤ cwUpper 1 (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} =
        Set.Ici (-3 / 5) := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici, X, Y₀, Y₁, hcwf,
        Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro h <;> linarith
    have ht : Prod.mk true ⁻¹' {ω : Bool × ℝ |
        Y₁ ω - Y₀ ω ≤ cwUpper 1 (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} =
        Set.Iic (3 / 5) := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic, X, Y₀, Y₁, hcwt,
        ↓reduceIte]
      constructor <;> intro h <;> linarith
    rw [hf, ht, unifNegOneOne_real_Ici (by norm_num) (by norm_num),
      unifNegOneOne_real_Iic (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, fun _ ↦ ⟨zero_le_one, zero_le_one⟩, hcov₀.ge, hcov₁.ge, ?_, ?_⟩
  · intro x; cases x
    · rw [crossWorldCorr_apply, hcdf]; exact hmf.1
    · rw [crossWorldCorr_apply, hcdt]; exact hmt.1
  · rw [condSdRatio_apply, hcdf]; exact hmf.2.1
  · rw [condSdRatio_apply, hcdt]; exact hmt.2.1
  · intro x; cases x
    · rw [smallBiasAt_iff, condSdRatio_apply, hcdf, hmf.2.1, hmf.2.2.1, hmf.2.2.2,
        corrAdjEuclidDist_one, condBias₀_apply, condBias₁_apply]
      dsimp [μHat₀, μHat₁, l₀, u₁]; norm_num
    · rw [smallBiasAt_iff, condSdRatio_apply, hcdt, hmt.2.1, hmt.2.2.1, hmt.2.2.2,
        corrAdjEuclidDist_one, condBias₀_apply, condBias₁_apply]
      dsimp [μHat₀, μHat₁, l₀, u₁]; norm_num
  · rw [hite]; norm_num

end RhoOneCounterexamples

end Papers.arxiv_2507_12581
