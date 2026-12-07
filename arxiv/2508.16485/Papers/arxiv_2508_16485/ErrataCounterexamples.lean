module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.ErrataGlobalDivergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexamples for Compiled Discrepancies (`arXiv:2508.16485v1`)

This module constructs compiling genuine-carrier counterexamples witnessing all remaining
substantive mathematical discrepancies in `arXiv:2508.16485v1` under standard Lean axioms
(companion to `ErrataGlobalDivergence.lean`, which handles the omitted small-step condition in
`thm:global_error_bound`, `thm:global_error_bound_app`, and `thm:W2_convergence`):

1. `erratum_contractivity_omits_sqrt_two` (`thm:main_contractivity_theorem`);
2. `erratum_uld_pos_expansion_2_sign` (`eq:ULD_position_expansion_2`, line 1366);
3. `erratum_momentum_expansion_3_grad_term` (`eq:ULD/QUICSORT_momentum_expansion_3`, lines
   1383, 1543);
4. `erratum_uld_remainder_triple_integrals` (`eq:ULD_position_remainder_expansion_2`, line 1393;
   `thm:ULD_remainder_bounds`, lines 1506–1511);
5. `erratum_uld_remainder_gamma_sq_and_u_factor` (`thm:ULD_remainder_bounds`, lines 1461, 1479,
   1497, 1510, 1879);
6. `erratum_quicsort_split_and_remainder_coeffs` (`eq:approximation_contraction_split`, lines
   1060–1065; `thm:QUICSORT_remainder_bounds`, lines 1740–1796);
7. `erratum_local_error_triple_integral_uncentered` (`thm:local_error_bounds_app`, line 1860;
   `thm:conditional_local_error_bounds_app`, line 1923);
8. `erratum_local_error_omits_L3` (`thm:local_error_bounds_app`, line 1886);
9. `erratum_logistic_potential_prior_factor` (`eq:gaussian_prior` / `eq:log_potential`,
   lines 506–511);
10. `erratum_hessian_bounds_requires_twice_diff` (`eq:n2_f_x_v`, lines 217–218, 989–993).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

/-! ### Private Helpers: Logistic Derivative, Brownian Covariance, and `L_2` Integrals -/

section ErrataHelpers

private lemma lpNorm_const_prob {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : E) :
    lpNorm (fun _ : Ω ↦ c) 2 P = ‖c‖ := by
  have hsq : lpNorm (fun _ : Ω ↦ c) 2 P ^ 2 = ‖c‖ ^ 2 := by
    rw [lpNorm_two_sq_eq_integral aestronglyMeasurable_const]
    simp
  nlinarith [lpNorm_nonneg (f := fun _ : Ω ↦ c) (p := 2) (μ := P), norm_nonneg c]

private lemma lpNorm_neg_eq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (f : Ω → E) (p : ℝ≥0∞) :
    lpNorm (fun ω ↦ -f ω) p P = lpNorm f p P := by
  change (eLpNorm (-f) p P).toReal = (eLpNorm f p P).toReal
  rw [eLpNorm_neg]

private lemma lpNorm_two_le_four {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : MemLp X 4 P) :
    lpNorm X 2 P ≤ lpNorm X 4 P := by
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4)
    (by norm_num) hX.aestronglyMeasurable (μ := P)
  rw [measure_univ] at hle
  simp only [ENNReal.one_rpow, mul_one] at hle
  exact ENNReal.toReal_mono hX.eLpNorm_ne_top hle

private lemma thirdDeriv_logistic_unit :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let y : Fin 1 → ℝ := fun _ ↦ -1
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let f := logisticPotential x y 1
    let κ : ℝ := Real.sigmoid 1 * (1 - Real.sigmoid 1) * (1 - 2 * Real.sigmoid 1)
    HasPotentialA1 (2 * min (1 / 4) (1 / 2)) f ∧
      HasPotentialA2 (2 * max (1 / 4) (1 / 2) + 1 / 4) f ∧
      HasPotentialA3 (1 / 4) f ∧
      HasPotentialA4 (1 / 4) f ∧
      κ < 0 ∧
      ∀ v w : EuclideanSpace ℝ (Fin 2),
        thirdDeriv f z₀ v w = (κ * (v 1 * w 1)) • z₀ := by
  intro x y z₀ f κ
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (-y i) • paramPair (x i) 1
  have hwz : weightProj 1 z₀ = 0 := by
    ext i
    fin_cases i
    rw [weightProj_apply]
    simp [z₀]
  have hbz : biasProj 1 z₀ = 1 := by
    rw [biasProj_apply]
    simp [z₀, Fin.last]
  have hc0 : c 0 = z₀ := by
    dsimp only [c, y, x]
    rw [neg_neg, one_smul, ← hwz, ← hbz, paramPair_weightProj_biasProj]
  have hz0_norm : ‖z₀‖ = 1 := by simp [z₀]
  have hc_norm : ‖c 0‖ = 1 := by rw [hc0, hz0_norm]
  have hsat := logisticPotential_satisfies_A1_to_A4 x y zero_lt_one
  dsimp only at hsat
  simp only [mul_one, Fin.sum_univ_one] at hsat
  rw [show (-y 0) • paramPair (x 0) 1 = c 0 from rfl, hc_norm] at hsat
  simp only [one_pow, mul_one] at hsat
  have hsig_gt : (1 / 2 : ℝ) < Real.sigmoid 1 := by
    have hexp_pos : 0 < 1 + Real.exp (-1) := by positivity
    rw [Real.sigmoid_def, one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) hexp_pos]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hκ : κ < 0 := mul_neg_of_pos_of_neg
    (mul_pos (Real.sigmoid_pos 1) (sub_pos.mpr (Real.sigmoid_lt_one 1))) (by linarith)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 / 2 : ℝ) • innerSL ℝ e₀).smulRight e₀ + (innerSL ℝ z₀).smulRight z₀
  have hgrad_eq : gradient f = fun w ↦ Real.sigmoid ⟪z₀, w⟫ • z₀ + R w := by
    funext w
    have hf_eq : f = logisticCorePotential c (1 / 4) (1 / 2) := by
      dsimp only [f]
      rw [logisticPotential_eq_core x y 1]
      have hc_eq : (fun i : Fin 1 ↦ (-y i) • paramPair (x i) 1) = c := rfl
      rw [hc_eq]
      norm_num
    rw [hf_eq, gradient_logisticCorePotential]
    simp only [Fin.sum_univ_one, hc0]
    congr 1
    have hR : (2 * (1 / 4 : ℝ)) • paramPair (weightProj 1 w) 0 +
        (2 * (1 / 2 : ℝ)) • paramPair (0 : EuclideanSpace ℝ (Fin 1)) (biasProj 1 w) = R w := by
      ext j
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj with rfl | rfl
      · have hL : ((2 * (1 / 4 : ℝ)) • paramPair (weightProj 1 w) 0 +
            (2 * (1 / 2 : ℝ)) • paramPair (0 : EuclideanSpace ℝ (Fin 1)) (biasProj 1 w)) 0 =
            (1 / 2 : ℝ) * w 0 := by
          have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
          calc ((2 * (1 / 4 : ℝ)) • paramPair (weightProj 1 w) 0 +
                (2 * (1 / 2 : ℝ)) • paramPair (0 : EuclideanSpace ℝ (Fin 1))
                  (biasProj 1 w)) 0
              = weightProj 1 ((2 * (1 / 4 : ℝ)) • paramPair (weightProj 1 w) 0 +
                  (2 * (1 / 2 : ℝ)) • paramPair (0 : EuclideanSpace ℝ (Fin 1))
                    (biasProj 1 w)) 0 := by rw [h0, weightProj_apply]
            _ = (1 / 2 : ℝ) * w 0 := by
                  rw [map_add, map_smul, map_smul, weightProj_paramPair, weightProj_paramPair,
                    smul_zero, add_zero, PiLp.smul_apply, weightProj_apply, h0, smul_eq_mul]
                  ring
        rw [hL]
        simp [R, e₀, z₀, smul_eq_mul, PiLp.inner_apply]
      · have hL : ((2 * (1 / 4 : ℝ)) • paramPair (weightProj 1 w) 0 +
            (2 * (1 / 2 : ℝ)) • paramPair (0 : EuclideanSpace ℝ (Fin 1)) (biasProj 1 w)) 1 =
            biasProj 1 w := by
          rw [show (1 : Fin 2) = Fin.last 1 from rfl, ← biasProj_apply (d := 1), map_add,
            map_smul, map_smul, biasProj_paramPair, biasProj_paramPair]
          simp [smul_eq_mul]
        rw [hL]
        simp [R, e₀, z₀, smul_eq_mul, PiLp.inner_apply, biasProj_apply]
    exact hR
  have hs1 : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun u ↦ Real.sigmoid ⟪z₀, u⟫ • z₀)
        (((Real.sigmoid ⟪z₀, w⟫ * (1 - Real.sigmoid ⟪z₀, w⟫)) • innerSL ℝ z₀).smulRight z₀) w :=
    fun w ↦ by
      have hd : HasFDerivAt (fun u ↦ Real.sigmoid ⟪z₀, u⟫)
          ((Real.sigmoid ⟪z₀, w⟫ * (1 - Real.sigmoid ⟪z₀, w⟫)) • innerSL ℝ z₀) w := by
        refine ((Real.hasDerivAt_sigmoid ⟪z₀, w⟫).comp_hasFDerivAt w
          (innerSL ℝ z₀).hasFDerivAt).congr_fderiv ?_
        ext u; simp [smul_eq_mul]
      exact hd.smul_const z₀
  have hhess_eq : hessian f = fun w ↦
      (Real.sigmoid ⟪z₀, w⟫ * (1 - Real.sigmoid ⟪z₀, w⟫)) •
        (innerSL ℝ z₀).smulRight z₀ + R := by
    funext w
    rw [hessian_def, hgrad_eq]
    refine ((hs1 w).fun_add R.hasFDerivAt).fderiv.trans ?_
    ext u i
    simp [ContinuousLinearMap.smulRight_apply]
    ring
  have hs2 : HasFDerivAt (fun w ↦ Real.sigmoid ⟪z₀, w⟫ * (1 - Real.sigmoid ⟪z₀, w⟫))
      (κ • innerSL ℝ z₀) z₀ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.sigmoid t * (1 - Real.sigmoid t)) κ 1 := by
      have hd := Real.hasDerivAt_sigmoid 1
      have h1 := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub hd
      convert hd.fun_mul h1 using 1
      dsimp only [κ]; ring
    have hin : ⟪z₀, z₀⟫ = 1 := by simp [z₀]
    have hmul' : HasDerivAt (fun t : ℝ ↦ Real.sigmoid t * (1 - Real.sigmoid t)) κ ⟪z₀, z₀⟫ :=
      hin.symm ▸ hmul
    refine (hmul'.comp_hasFDerivAt z₀ (innerSL ℝ z₀).hasFDerivAt).congr_fderiv ?_
    ext u; simp [smul_eq_mul]
  refine ⟨hsat.1, hsat.2.1, hsat.2.2.1, hsat.2.2.2, hκ, fun v w ↦ ?_⟩
  have hd_hess : HasFDerivAt (hessian f)
      ((κ • innerSL ℝ z₀).smulRight ((innerSL ℝ z₀).smulRight z₀)) z₀ := by
    rw [hhess_eq]
    exact (hs2.smul_const ((innerSL ℝ z₀).smulRight z₀)).add_const R
  rw [thirdDeriv_def, hd_hess.fderiv]
  have hvv : ⟪z₀, v⟫ = v 1 := by simp [z₀, PiLp.inner_apply]
  have hww : ⟪z₀, w⟫ = w 1 := by simp [z₀, PiLp.inner_apply]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, hvv, hww, smul_smul]
  congr 1
  ring

private lemma abs_integral_inner_le_lpNorm_two {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) P ∧
      |∫ ω, ⟪X ω, Y ω⟫ ∂P| ≤ lpNorm X 2 P * lpNorm Y 2 P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Y ω⟫) P :=
    hX.aestronglyMeasurable.inner hY.aestronglyMeasurable
  have h2 := lpNorm_le_mul_lpNorm_two_mul (p := 1) zero_le_one hm (by simpa using hX)
    (by simpa using hY) (fun ω ↦ by simpa using abs_real_inner_le_norm (X ω) (Y ω))
  refine ⟨h2.1.integrable le_rfl, ?_⟩
  have h1 : |∫ ω, ⟪X ω, Y ω⟫ ∂P| ≤ ∫ ω, ‖⟪X ω, Y ω⟫‖ ∂P := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ ⟪X ω, Y ω⟫)
  rw [← lpNorm_one_eq_integral_norm hm] at h1
  exact h1.trans (by simpa using h2.2)

private lemma gaussian_coord_zero_sq_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hlaw : HasLaw X (gaussianReal 0 u.toNNReal) P) :
    ∫ ω, X ω ∂P = 0 ∧ ∫ ω, (X ω) ^ 2 ∂P = u := by
  have hmean : ∫ ω, X ω ∂P = 0 := by rw [hlaw.integral_eq, integral_id_gaussianReal]
  have hvar : Var[X; P] = u := by
    rw [hlaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal u hu]
  have hv := variance_eq_integral hlaw.aemeasurable
  rw [hmean] at hv
  exact ⟨hmean, by simpa using hv.symm.trans hvar⟩

private lemma brownian_inc_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) :
    (∀ {r : ℝ}, 0 ≤ r →
      MemLp (fun ω ↦ W r ω - W 0 ω) 4 P ∧
        lpNorm (fun ω ↦ W r ω - W 0 ω) 4 P ≤ 3 ^ (1 / 4 : ℝ) * Real.sqrt (d * r) ∧
        ∫ ω, W r ω - W 0 ω ∂P = 0) ∧
    (∀ {s r : ℝ}, 0 ≤ s → s ≤ r →
      ∫ ω, ⟪W r ω - W 0 ω, W s ω - W 0 ω⟫ ∂P = (d : ℝ) * s) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hpart1 : ∀ {r : ℝ}, 0 ≤ r →
      MemLp (fun ω ↦ W r ω - W 0 ω) 4 P ∧
        lpNorm (fun ω ↦ W r ω - W 0 ω) 4 P ≤ 3 ^ (1 / 4 : ℝ) * Real.sqrt (d * r) ∧
        ∫ ω, W r ω - W 0 ω ∂P = 0 := fun {r} hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp
    · have hbm : (fun ω ↦ W r ω - W 0 ω) = bmW W 0 r := funext fun ω ↦ by
        rw [bmW_eq]
      rw [hbm]
      have hrpos' : ((0 : ℝ≥0) : ℝ) < r := by simpa using hrpos
      have hmem : MemLp (bmW W (0 : ℝ≥0) r) 4 P := memLp_bmW hW 0 hrpos' 4
      have hbd := lpNorm_bmW_le hW 0 hrpos' (p := 2) (by omega)
      have hbd' : lpNorm (bmW W 0 r) 4 P ≤ 3 ^ (1 / 4 : ℝ) * Real.sqrt (d * r) :=
        hbd.trans_eq (by norm_num [Nat.doubleFactorial, sub_zero])
      have hint : ∫ ω, bmW W 0 r ω ∂P = 0 := by
        simpa only [← bmVec_zero, NNReal.coe_zero] using integral_bmVec_eq_zero hW 0 hrpos' 0
      exact ⟨hmem, hbd', hint⟩
  refine ⟨hpart1, fun {s r} hs hsr ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hspos
  · simp
  · have hrpos : 0 < r := hspos.trans_le hsr
    let s' : ℝ≥0 := ⟨s, hspos.le⟩
    let r' : ℝ≥0 := ⟨r, hrpos.le⟩
    have hW0 : ∀ ω, W 0 ω = 0 := hW.init_zero
    have hcoord_zero : ∀ t : ℝ, 0 < t → ∀ i : Fin d, ∫ ω, W t ω i ∂P = 0 := fun t ht i ↦ by
      have hm := (hpart1 ht.le).1
      have hi := hm.integrable (by norm_num)
      let ei : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
      have heq : (fun ω ↦ W t ω i) = fun ω ↦ ei (W t ω - W 0 ω) := funext fun ω ↦ by
        simp [ei, hW0]
      rw [heq, ei.integral_comp_comm hi, (hpart1 ht.le).2.2, map_zero]
    have hcoord_mem2 : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, MemLp (fun ω ↦ W t ω i) 2 P :=
      fun t ht i ↦ by
        have hm := (hpart1 ht).1.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
        have h0 : (fun ω ↦ W t ω i) = fun ω ↦ (W t ω - W 0 ω) i := funext fun ω ↦ by
          simp [hW0]
        rw [h0]
        exact hm.norm.mono'
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
            hm.aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W t ω - W 0 ω) i)
    have hcoord_int : ∀ i : Fin d, ∫ ω, W r ω i * W s ω i ∂P = s := fun i ↦ by
      have hsr' : s' ≤ r' := Subtype.mk_le_mk.mpr hsr
      have hcov : cov[fun ω ↦ W r ω i, fun ω ↦ W s ω i; P] = s := by
        have h1 := (hW.coord_preBrownian i).covariance_eval r' s'
        rw [min_eq_right hsr'] at h1
        exact h1
      have hc := covariance_eq_sub (hcoord_mem2 r hrpos.le i) (hcoord_mem2 s hspos.le i)
      dsimp only [Pi.mul_apply] at hc
      rw [hcov, hcoord_zero r hrpos i, hcoord_zero s hspos i, mul_zero, sub_zero] at hc
      exact hc.symm
    have hsum : (fun ω ↦ ⟪W r ω - W 0 ω, W s ω - W 0 ω⟫) =
        fun ω ↦ ∑ i : Fin d, W r ω i * W s ω i := funext fun ω ↦ by
      simp [hW0, PiLp.inner_apply, mul_comm]
    have hi_term : ∀ i : Fin d, Integrable (fun ω ↦ W r ω i * W s ω i) P := fun i ↦
      (hcoord_mem2 r hrpos.le i).integrable_mul (hcoord_mem2 s hspos.le i)
    rw [hsum, integral_finsetSum Finset.univ fun i _ ↦ hi_term i]
    simp_rw [hcoord_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end ErrataHelpers

/-! ### 2. `thm:main_contractivity_theorem` (`√2` Omission) -/

section ContractivityAndTaylorErrata

/-- Counterexample to the omitted `√2` factor in `thm:main_contractivity_theorem`: `L_2`
squared contraction `‖w₁‖² + ‖z₁‖² <= e^{-2 α h} (‖w₀‖² + ‖z₀‖²)` holds while the `ℓ¹` sum
`‖w₁‖ + ‖z₁‖` exceeds `e^{-α h} (‖w₀‖ + ‖z₀‖)` by a factor of `√2`. -/
theorem erratum_contractivity_omits_sqrt_two (α h : ℝ) :
    let P : Measure PUnit := Measure.dirac ()
    let r := Real.exp (-α * h)
    let w₀ : PUnit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 2
    let z₀ : PUnit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let w₁ : PUnit → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 (r * Real.sqrt 2)
    let z₁ : PUnit → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 (r * Real.sqrt 2)
    lpNorm w₁ 2 P ^ 2 + lpNorm z₁ 2 P ^ 2 ≤
        Real.exp (-2 * α * h) * (lpNorm w₀ 2 P ^ 2 + lpNorm z₀ 2 P ^ 2) ∧
      Real.exp (-α * h) * (lpNorm w₀ 2 P + lpNorm z₀ 2 P) < lpNorm w₁ 2 P + lpNorm z₁ 2 P := by
  intro P r w₀ z₀ w₁ z₁
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hr : 0 < r := Real.exp_pos _
  have hw₀ : lpNorm w₀ 2 P = 2 := by
    dsimp only [w₀]; rw [lpNorm_const_prob]; simp
  have hz₀ : lpNorm z₀ 2 P = 0 := by
    dsimp only [z₀]; rw [lpNorm_const_prob]; simp
  have hw₁ : lpNorm w₁ 2 P = r * Real.sqrt 2 := by
    dsimp only [w₁]
    rw [lpNorm_const_prob]
    simp only [PiLp.norm_single, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hr.le (Real.sqrt_nonneg 2))]
  have hz₁ : lpNorm z₁ 2 P = r * Real.sqrt 2 := hw₁
  have hsq : r ^ 2 = Real.exp (-2 * α * h) := by
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hw₀, hz₀, hw₁]
  refine ⟨?_, ?_⟩
  · have h3 : (r * Real.sqrt 2) ^ 2 + (r * Real.sqrt 2) ^ 2 = 4 * r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    linarith [h3, hsq]
  · have hrt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith [hr]

/-- Counterexample to the printed `- (1/2) h² (-γ v₀ - u ∇f)` sign in
`eq:ULD_position_expansion_2` (line 1366): on stationary ULD with `f = quadraticPotential 1`,
`γ = 2`, `u = 1`, flipping `+` to `-` leaves an `Ω(h^2)` residual contradicting any `O(h^3)`
remainder bound. -/
theorem erratum_uld_pos_expansion_2_sign :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin 2)),
      IsStandardBrownianVec W P ∧
      ∀ C : ℝ, ∃ h ∈ Set.Ioc (0 : ℝ) 1,
        C * h ^ 3 < lpNorm (fun ω ↦ uldPos (quadraticPotential 1) 2 1 W x₀ v₀ h ω -
          (x₀ ω + h • v₀ ω + langevinSigma 2 1 • (∫ r₁ in (0 : ℝ)..h, W r₁ ω - W 0 ω) -
            ((1 / 2 : ℝ) * h ^ 2) • (-(2 • v₀ ω) - (1 : ℝ) •
              gradient (quadraticPotential 1) (x₀ ω)) -
            (2 * langevinSigma 2 1) •
              (∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, W r₂ ω - W 0 ω))) 2 P := by
  let f := quadraticPotential (d := 2) 1
  have ha1 : HasPotentialA1 1 f := hasPotentialA1_quadraticPotential zero_lt_one
  have ha2 : HasPotentialA2 1 f := hasPotentialA2_quadraticPotential zero_le_one
  have ha3 : HasPotentialA3 0 f := hasPotentialA3_quadraticPotential 1
  obtain ⟨Ω, mΩ, P, W, x₀, v₀, hW, hm_x₀, hm_v₀, hz₀, hx₀, hv₀, hind_xv, hind_W⟩ :=
    stationaryProductSpace_exists ha1 1
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmem_v₀ : MemLp v₀ 2 P :=
    (memLp_id_gaussianVec zero_le_one ENNReal.ofNat_ne_top).comp_measurePreserving
      ⟨hm_v₀, hv₀.map_eq⟩
  have hmem_x₀ : MemLp x₀ 2 P :=
    (ha1.memLp_id_targetGibbsMeasure (p := 2) ENNReal.ofNat_ne_top).comp_measurePreserving
      ⟨hm_x₀, hx₀.map_eq⟩
  let g : Ω → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ -(2 • v₀ ω) - (1 : ℝ) • gradient f (x₀ ω)
  have hg_mem : MemLp g 2 P := by
    have hgrad : (fun ω ↦ -(2 • v₀ ω) - (1 : ℝ) • gradient f (x₀ ω)) =
        fun ω ↦ -((2 : ℝ) • v₀ ω) - x₀ ω := funext fun ω ↦ by
      rw [one_smul, gradient_quadraticPotential, one_smul]
      congr 1; congr 1; module
    change MemLp (fun ω ↦ -(2 • v₀ ω) - (1 : ℝ) • gradient f (x₀ ω)) 2 P
    rw [hgrad]
    exact (hmem_v₀.const_smul (2 : ℝ)).neg.sub hmem_x₀
  have hg_lb : (2 : ℝ) ≤ lpNorm g 2 P := by
    let g0 : Ω → ℝ := fun ω ↦ 2 * v₀ ω 0 + x₀ ω 0
    have hg0_eq : g0 = fun ω ↦ -g ω 0 := funext fun ω ↦ by
      dsimp only [g0, g, f]
      rw [gradient_quadraticPotential, one_smul, one_smul]
      simp [PiLp.sub_apply, PiLp.smul_apply]
      ring
    have coord_mem : ∀ {X : Ω → EuclideanSpace ℝ (Fin 2)}, MemLp X 2 P →
        MemLp (fun ω ↦ X ω 0) 2 P := fun {X} hX ↦
      hX.norm.mono' ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_aestronglyMeasurable
        hX.aestronglyMeasurable)
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X ω) 0)
    have hm_v0 : MemLp (fun ω ↦ v₀ ω 0) 2 P := coord_mem hmem_v₀
    have hm_x0 : MemLp (fun ω ↦ x₀ ω 0) 2 P := coord_mem hmem_x₀
    have hm_g0 : MemLp g0 2 P := (hm_v0.const_mul 2).add hm_x0
    have hl_le : lpNorm g0 2 P ≤ lpNorm g 2 P := by
      have h0 : lpNorm g0 2 P = lpNorm (fun ω ↦ g ω 0) 2 P := by
        rw [hg0_eq]; exact lpNorm_neg_eq (fun ω ↦ g ω 0) 2
      rw [h0]
      simp only [lpNorm]
      exact ENNReal.toReal_mono hg_mem.eLpNorm_ne_top (eLpNorm_mono_ae
        (coord_mem hg_mem).aestronglyMeasurable
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g ω) 0))
    have hlaw_v0 : HasLaw (fun ω ↦ v₀ ω 0) (gaussianReal 0 (1 : ℝ).toNNReal) P :=
      (hasLaw_coord_gaussianVec (d := 2) zero_le_one 0).comp hv₀
    obtain ⟨hv0_int, hv0_sq⟩ := gaussian_coord_zero_sq_moments zero_le_one hlaw_v0
    have hind0 : IndepFun (fun ω ↦ v₀ ω 0) (fun ω ↦ x₀ ω 0) P :=
      (hind_xv.symm).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
    have hcross : ∫ ω, v₀ ω 0 * x₀ ω 0 ∂P = 0 := by
      rw [hind0.integral_fun_mul_eq_mul_integral
        (hm_v0.integrable one_le_two).aestronglyMeasurable
        (hm_x0.integrable one_le_two).aestronglyMeasurable, hv0_int, zero_mul]
    have hsq_eq : lpNorm g0 2 P ^ 2 =
        4 * ∫ ω, (v₀ ω 0) ^ 2 ∂P + 4 * ∫ ω, v₀ ω 0 * x₀ ω 0 ∂P + ∫ ω, (x₀ ω 0) ^ 2 ∂P := by
      rw [lpNorm_two_sq_eq_integral hm_g0.aestronglyMeasurable]
      have hfn : (fun ω ↦ ‖g0 ω‖ ^ 2) = fun ω ↦
          (4 * (v₀ ω 0 * v₀ ω 0) + 4 * (v₀ ω 0 * x₀ ω 0)) + x₀ ω 0 * x₀ ω 0 := funext fun ω ↦ by
        simp only [g0, Real.norm_eq_abs, sq_abs]; ring
      have hiv := hm_v0.integrable_mul hm_v0
      have hix := hm_x0.integrable_mul hm_x0
      have hivx := hm_v0.integrable_mul hm_x0
      rw [hfn,
        integral_add (f := fun ω ↦ 4 * (v₀ ω 0 * v₀ ω 0) + 4 * (v₀ ω 0 * x₀ ω 0))
          (g := fun ω ↦ x₀ ω 0 * x₀ ω 0) ((hiv.const_mul 4).add (hivx.const_mul 4)) hix,
        integral_add (f := fun ω ↦ 4 * (v₀ ω 0 * v₀ ω 0))
          (g := fun ω ↦ 4 * (v₀ ω 0 * x₀ ω 0)) (hiv.const_mul 4) (hivx.const_mul 4),
        integral_const_mul, integral_const_mul]
      simp_rw [← sq]
    have hsq_ge : (4 : ℝ) ≤ lpNorm g0 2 P ^ 2 := by
      rw [hsq_eq, hv0_sq, hcross]
      linarith [integral_nonneg (μ := P) (fun ω ↦ sq_nonneg (x₀ ω 0))]
    have hg0_ge : 2 ≤ lpNorm g0 2 P := by nlinarith [lpNorm_nonneg (f := g0) (p := 2) (μ := P)]
    exact hg0_ge.trans hl_le
  refine ⟨Ω, mΩ, P, W, x₀, v₀, hW, fun C ↦ ?_⟩
  let K : ℝ := max (uldRemCX2 2 1 1 * Real.sqrt 2) 0
  let Cpos : ℝ := max C 0
  let h : ℝ := min 1 (1 / (Cpos + K + 1))
  have hh_pos : 0 < h := lt_min one_pos (by positivity)
  have hh_le1 : h ≤ 1 := min_le_left _ _
  refine ⟨h, ⟨hh_pos, hh_le1⟩, ?_⟩
  obtain ⟨hrem_bd, _⟩ := uld_remainder_strong_bounds_two ha1 ha2 ha3 (γ := 2) (u := 1)
    (by norm_num) zero_lt_one hW hz₀ hind_W le_rfl hh_pos.le
  have hexp := fun ω ↦ uldPos_expansion_2 ha2 ha3 2 1 hW.continuous_path x₀ v₀ le_rfl hh_pos.le ω
  have hdiff_eq : (fun ω ↦ uldPos f 2 1 W x₀ v₀ h ω -
      (x₀ ω + h • v₀ ω + langevinSigma 2 1 • (∫ r₁ in (0 : ℝ)..h, W r₁ ω - W 0 ω) -
        ((1 / 2 : ℝ) * h ^ 2) • (-(2 • v₀ ω) - (1 : ℝ) • gradient f (x₀ ω)) -
        (2 * langevinSigma 2 1) •
          (∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, W r₂ ω - W 0 ω))) =
      fun ω ↦ h ^ 2 • g ω + uldRemX2 f 2 1 0 h
        (fun r ↦ uldPos f 2 1 W x₀ v₀ r ω) (fun r ↦ uldVel f 2 1 W x₀ v₀ r ω) :=
    funext fun ω ↦ by
      rw [hexp ω, uldPos_zero, uldVel_zero]
      simp only [sub_zero, g]
      module
  rw [hdiff_eq]
  have htri : lpNorm (fun ω ↦ h ^ 2 • g ω) 2 P ≤
      lpNorm (fun ω ↦ h ^ 2 • g ω + uldRemX2 f 2 1 0 h
        (fun r ↦ uldPos f 2 1 W x₀ v₀ r ω) (fun r ↦ uldVel f 2 1 W x₀ v₀ r ω)) 2 P +
      lpNorm (fun ω ↦ -(uldRemX2 f 2 1 0 h
        (fun r ↦ uldPos f 2 1 W x₀ v₀ r ω) (fun r ↦ uldVel f 2 1 W x₀ v₀ r ω))) 2 P := by
    have heq : (fun ω ↦ h ^ 2 • g ω) =
        (fun ω ↦ h ^ 2 • g ω + uldRemX2 f 2 1 0 h
          (fun r ↦ uldPos f 2 1 W x₀ v₀ r ω) (fun r ↦ uldVel f 2 1 W x₀ v₀ r ω)) +
        (fun ω ↦ -(uldRemX2 f 2 1 0 h
          (fun r ↦ uldPos f 2 1 W x₀ v₀ r ω) (fun r ↦ uldVel f 2 1 W x₀ v₀ r ω))) := by
      ext ω; simp
    have hm_err : MemLp (fun ω ↦ h ^ 2 • g ω + uldRemX2 f 2 1 0 h
        (fun r ↦ uldPos f 2 1 W x₀ v₀ r ω) (fun r ↦ uldVel f 2 1 W x₀ v₀ r ω)) 2 P :=
      (hg_mem.const_smul (h ^ 2)).add hrem_bd.1
    rw [heq]
    exact lpNorm_add_le hm_err one_le_two
  have hsmul : lpNorm (fun ω ↦ h ^ 2 • g ω) 2 P = h ^ 2 * lpNorm g 2 P := by
    change lpNorm ((h ^ 2) • g) 2 P = h ^ 2 * lpNorm g 2 P
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (sq_nonneg h)]
  have hneg : lpNorm (fun ω ↦ -(uldRemX2 f 2 1 0 h
      (fun r ↦ uldPos f 2 1 W x₀ v₀ r ω) (fun r ↦ uldVel f 2 1 W x₀ v₀ r ω))) 2 P ≤
      K * h ^ 3 := by
    rw [lpNorm_neg_eq]
    have hrem' : lpNorm (fun ω ↦ uldRemX2 f 2 1 0 h
        (fun r ↦ uldPos f 2 1 W x₀ v₀ r ω) (fun r ↦ uldVel f 2 1 W x₀ v₀ r ω)) 2 P ≤
        uldRemCX2 2 1 1 * Real.sqrt 2 * h ^ 3 := by
      simpa [sub_zero] using hrem_bd.2
    exact hrem'.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh_pos.le 3))
  have hh_bd : (Cpos + K) * h < 2 := by
    have h1 : h ≤ 1 / (Cpos + K + 1) := min_le_right _ _
    have h2 : h * (Cpos + K + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [hh_pos]
  have hlow : 2 * h ^ 2 ≤
      lpNorm (fun ω ↦ h ^ 2 • g ω + uldRemX2 f 2 1 0 h
        (fun r ↦ uldPos f 2 1 W x₀ v₀ r ω) (fun r ↦ uldVel f 2 1 W x₀ v₀ r ω)) 2 P +
      K * h ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hg_lb (sq_nonneg h)
    linarith [htri, hsmul, hneg]
  have hC : C * h ^ 3 ≤ Cpos * h ^ 3 :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh_pos.le 3)
  have hstep : Cpos * h ^ 3 + K * h ^ 3 < 2 * h ^ 2 := by
    calc Cpos * h ^ 3 + K * h ^ 3 = ((Cpos + K) * h) * h ^ 2 := by ring
      _ < 2 * h ^ 2 := mul_lt_mul_of_pos_right hh_bd (sq_pos_of_pos hh_pos)
  linarith

/-- Counterexample to the printed `- u² ∇f ∇f` term in `eq:ULD_momentum_expansion_3` (line 1383)
and `eq:QUICSORT_momentum_expansion_3` (line 1543): on `f = quadraticPotential 1` at `x = e₀`,
`u² ∇²f(x) ∇f(x) = e₀ ≠ -e₀`, and using the opposite sign in `quicsortVNext` leaves an
`Ω(h^3)` error contradicting any `O(h^4)` local remainder bound. -/
theorem erratum_momentum_expansion_3_grad_term :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticPotential 1
    let X : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    hessian f X (gradient f X) = X ∧
    hessian f X (gradient f X) ≠ -gradient f X ∧
    ∀ C : ℝ, ∃ h ∈ Set.Ioc (0 : ℝ) 1,
      C * h ^ 4 < ‖quicsortVNext f 2 1 h X 0 0 0 0 -
        (0 + h • (-(1 : ℝ) • gradient f X) +
          ((1 / 2 : ℝ) * h ^ 2) • ((2 * (1 : ℝ)) • gradient f X) -
          ((1 / 6 : ℝ) * h ^ 3) • (((2 : ℝ) ^ 2 * 1) • gradient f X) -
          ((1 / 6 : ℝ) * h ^ 3) • (1 ^ 2 • gradient f X))‖ := by
  intro f X
  have hgrad_all : ∀ z : EuclideanSpace ℝ (Fin 2), gradient f z = z := fun z ↦ by
    simp [f, gradient_quadraticPotential]
  have hgrad : gradient f X = X := hgrad_all X
  have hL : gradient f = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext y i; simp [f, gradient_quadraticPotential]
  have hhess : ∀ y, hessian f y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun y ↦ by
    rw [hessian_def, hL]; exact (ContinuousLinearMap.id ℝ _).hasFDerivAt.fderiv
  have hhess_val : hessian f X (gradient f X) = X := by rw [hhess X, hgrad]; rfl
  have hne : hessian f X (gradient f X) ≠ -gradient f X := by
    rw [hhess_val, hgrad]
    intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp [X] at h0
    linarith
  refine ⟨hhess_val, hne, fun C ↦ ?_⟩
  let K : ℝ := 3 + max C 0 + 1
  let h : ℝ := min 1 (1 / (3 * K))
  have hh_pos : 0 < h := lt_min one_pos (by positivity)
  have hh_le1 : h ≤ 1 := min_le_left _ _
  refine ⟨h, ⟨hh_pos, hh_le1⟩, ?_⟩
  have hc0 : quicsortC (d := 2) 2 1 0 0 = 0 := by
    rw [quicsortC_def, smul_zero, sub_zero, smul_zero]
  have hv1_0 : quicsortV1 (d := 2) 2 1 0 0 0 = 0 := by
    rw [quicsortV1_def, smul_zero, add_zero, smul_zero, add_zero]
  have hx1 : quicsortX1 2 1 h X 0 0 0 0 = X := by
    rw [quicsortX1_def, hv1_0, hc0, smul_zero, smul_zero, add_zero, add_zero]
  have hx2 : quicsortX2 f 2 1 h X 0 0 0 0 = (1 - phiFn 2 h 1 (1 / 3 : ℝ) * h) • X := by
    rw [quicsortX2_def, hv1_0, hc0, hx1, hgrad, smul_zero, smul_zero, add_zero, add_zero, mul_one]
    module
  let c : ℝ := -(1 / 2 : ℝ) * phiFn 2 h 0 lambdaPlus * h -
    (1 / 2 : ℝ) * phiFn 2 h 0 lambdaMinus * h * (1 - phiFn 2 h 1 (1 / 3 : ℝ) * h)
  have hvnext : quicsortVNext f 2 1 h X 0 0 0 0 = c • X := by
    rw [quicsortVNext_def, quicsortV2_def, hv1_0, hc0, hx1, hx2, hgrad_all, hgrad_all]
    simp only [sub_zero, smul_zero, zero_sub, add_zero, c]
    module
  have hdiff_eq : quicsortVNext f 2 1 h X 0 0 0 0 -
      (0 + h • (-(1 : ℝ) • gradient f X) +
        ((1 / 2 : ℝ) * h ^ 2) • ((2 * (1 : ℝ)) • gradient f X) -
        ((1 / 6 : ℝ) * h ^ 3) • (((2 : ℝ) ^ 2 * 1) • gradient f X) -
        ((1 / 6 : ℝ) * h ^ 3) • (1 ^ 2 • gradient f X)) =
      (c - (-h + h ^ 2 - (5 / 6 : ℝ) * h ^ 3)) • X := by
    rw [hvnext, hgrad]
    module
  let a : ℝ := phiFn 2 h 0 lambdaPlus - (1 - 2 * lambdaPlus * h + 2 * lambdaPlus ^ 2 * h ^ 2)
  let b : ℝ := phiFn 2 h 0 lambdaMinus - (1 - 2 * lambdaMinus * h + 2 * lambdaMinus ^ 2 * h ^ 2)
  let p : ℝ := phiFn 2 h 1 (1 / 3 : ℝ) - (1 / 3 : ℝ) * h
  have ha_bd : |a| ≤ (4 / 3 : ℝ) * h ^ 3 := by
    have h0 := abs_phiFn_zero_sub_quad_le (γ := 2) (by norm_num) hh_pos.le lambdaPlus_pos.le
    have hl : lambdaPlus ^ 3 ≤ 1 := pow_le_one₀ lambdaPlus_pos.le lambdaPlus_lt_one.le
    have ha' : a = phiFn 2 h 0 lambdaPlus -
        (1 - lambdaPlus * 2 * h + (lambdaPlus * 2 * h) ^ 2 / 2) := by
      dsimp only [a]; ring
    rw [ha']
    calc |phiFn 2 h 0 lambdaPlus - (1 - lambdaPlus * 2 * h + (lambdaPlus * 2 * h) ^ 2 / 2)|
        ≤ (1 / 6 : ℝ) * (lambdaPlus * 2 * h) ^ 3 := h0
      _ = (4 / 3 : ℝ) * lambdaPlus ^ 3 * h ^ 3 := by ring
      _ ≤ (4 / 3 : ℝ) * 1 * h ^ 3 := by gcongr
      _ = (4 / 3 : ℝ) * h ^ 3 := by ring
  have hb_bd : |b| ≤ (4 / 3 : ℝ) * h ^ 3 := by
    have h0 := abs_phiFn_zero_sub_quad_le (γ := 2) (by norm_num) hh_pos.le lambdaMinus_pos.le
    have hlm_lt1 : lambdaMinus < 1 := by linarith [lambdaPlus_add_lambdaMinus, lambdaPlus_pos]
    have hl : lambdaMinus ^ 3 ≤ 1 := pow_le_one₀ lambdaMinus_pos.le hlm_lt1.le
    have hb' : b = phiFn 2 h 0 lambdaMinus -
        (1 - lambdaMinus * 2 * h + (lambdaMinus * 2 * h) ^ 2 / 2) := by
      dsimp only [b]; ring
    rw [hb']
    calc |phiFn 2 h 0 lambdaMinus - (1 - lambdaMinus * 2 * h + (lambdaMinus * 2 * h) ^ 2 / 2)|
        ≤ (1 / 6 : ℝ) * (lambdaMinus * 2 * h) ^ 3 := h0
      _ = (4 / 3 : ℝ) * lambdaMinus ^ 3 * h ^ 3 := by ring
      _ ≤ (4 / 3 : ℝ) * 1 * h ^ 3 := by gcongr
      _ = (4 / 3 : ℝ) * h ^ 3 := by ring
  have hp_bd : |p| ≤ (1 / 9 : ℝ) * h ^ 2 := by
    have h0 := abs_phiFn_one_sub_linear_le (γ := 2) (x := (1 / 3 : ℝ))
      (by norm_num) hh_pos.le (by norm_num)
    exact h0.trans_eq (by ring)
  have hphi_m : |phiFn 2 h 0 lambdaMinus| ≤ 1 :=
    abs_phiFn_zero_le (by norm_num) hh_pos.le lambdaMinus_pos.le
  have hlm_lt1 : lambdaMinus < 1 := by linarith [lambdaPlus_add_lambdaMinus, lambdaPlus_pos]
  have hid_c : c - (-h + h ^ 2 - (1 / 2 : ℝ) * h ^ 3) =
      -((1 / 2 : ℝ) * h * a) - (1 / 2 : ℝ) * h * (1 - (1 / 3 : ℝ) * h ^ 2) * b +
        (1 / 2 : ℝ) * h ^ 2 * phiFn 2 h 0 lambdaMinus * p -
        (1 / 3 : ℝ) * lambdaMinus * h ^ 4 + (1 / 3 : ℝ) * lambdaMinus ^ 2 * h ^ 5 := by
    have hpa : phiFn 2 h 0 lambdaPlus =
        1 - 2 * lambdaPlus * h + 2 * lambdaPlus ^ 2 * h ^ 2 + a := by
      dsimp only [a]; ring
    have hpb : phiFn 2 h 0 lambdaMinus =
        1 - 2 * lambdaMinus * h + 2 * lambdaMinus ^ 2 * h ^ 2 + b := by
      dsimp only [b]; ring
    have hpp : phiFn 2 h 1 (1 / 3 : ℝ) = (1 / 3 : ℝ) * h + p := by dsimp only [p]; ring
    dsimp only [c]
    linear_combination -(1 / 2) * h * hpa -
      (1 / 2) * h * (1 - phiFn 2 h 1 (1 / 3 : ℝ) * h) * hpb +
      (1 / 2) * h ^ 2 * phiFn 2 h 0 lambdaMinus * hpp +
      h ^ 2 * lambdaPlus_add_lambdaMinus - h ^ 3 * lambdaPlus_sq_add_lambdaMinus_sq
  have herr_bd : |c - (-h + h ^ 2 - (1 / 2 : ℝ) * h ^ 3)| ≤ 3 * h ^ 4 := by
    have h13 : |1 - (1 / 3 : ℝ) * h ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by nlinarith [sq_nonneg h, hh_le1])]
      nlinarith [sq_nonneg h]
    have h5 : h ^ 5 ≤ h ^ 4 := by nlinarith [pow_nonneg hh_pos.le 4]
    have hsq_lm : lambdaMinus ^ 2 ≤ 1 := pow_le_one₀ lambdaMinus_pos.le hlm_lt1.le
    rw [hid_c]
    have ht := abs_add_le
      (-((1 / 2 : ℝ) * h * a) - (1 / 2 : ℝ) * h * (1 - (1 / 3 : ℝ) * h ^ 2) * b +
        (1 / 2 : ℝ) * h ^ 2 * phiFn 2 h 0 lambdaMinus * p - (1 / 3 : ℝ) * lambdaMinus * h ^ 4)
      ((1 / 3 : ℝ) * lambdaMinus ^ 2 * h ^ 5)
    have ht1 := abs_sub
      (-((1 / 2 : ℝ) * h * a) - (1 / 2 : ℝ) * h * (1 - (1 / 3 : ℝ) * h ^ 2) * b +
        (1 / 2 : ℝ) * h ^ 2 * phiFn 2 h 0 lambdaMinus * p)
      ((1 / 3 : ℝ) * lambdaMinus * h ^ 4)
    have ht2 := abs_add_le
      (-((1 / 2 : ℝ) * h * a) - (1 / 2 : ℝ) * h * (1 - (1 / 3 : ℝ) * h ^ 2) * b)
      ((1 / 2 : ℝ) * h ^ 2 * phiFn 2 h 0 lambdaMinus * p)
    have ht3 := abs_sub (-((1 / 2 : ℝ) * h * a))
      ((1 / 2 : ℝ) * h * (1 - (1 / 3 : ℝ) * h ^ 2) * b)
    have e1 : |(-((1 / 2 : ℝ) * h * a))| ≤ (2 / 3 : ℝ) * h ^ 4 := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hh_pos]
      nlinarith [ha_bd]
    have e2 : |(1 / 2 : ℝ) * h * (1 - (1 / 3 : ℝ) * h ^ 2) * b| ≤ (2 / 3 : ℝ) * h ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hh_pos]
      calc (1 / 2 : ℝ) * h * |1 - 1 / 3 * h ^ 2| * |b|
          ≤ (1 / 2 : ℝ) * h * 1 * ((4 / 3 : ℝ) * h ^ 3) := by gcongr
        _ = (2 / 3 : ℝ) * h ^ 4 := by ring
    have e3 : |(1 / 2 : ℝ) * h ^ 2 * phiFn 2 h 0 lambdaMinus * p| ≤ (1 / 18 : ℝ) * h ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (sq_pos_of_pos hh_pos)]
      calc (1 / 2 : ℝ) * h ^ 2 * |phiFn 2 h 0 lambdaMinus| * |p|
          ≤ (1 / 2 : ℝ) * h ^ 2 * 1 * ((1 / 9 : ℝ) * h ^ 2) := by gcongr
        _ = (1 / 18 : ℝ) * h ^ 4 := by ring
    have e4 : |(1 / 3 : ℝ) * lambdaMinus * h ^ 4| ≤ (1 / 3 : ℝ) * h ^ 4 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) lambdaMinus_pos.le)
        (pow_nonneg hh_pos.le 4))]
      calc (1 / 3 : ℝ) * lambdaMinus * h ^ 4 ≤ (1 / 3 : ℝ) * 1 * h ^ 4 := by gcongr
        _ = (1 / 3 : ℝ) * h ^ 4 := by ring
    have e5 : |(1 / 3 : ℝ) * lambdaMinus ^ 2 * h ^ 5| ≤ (1 / 3 : ℝ) * h ^ 4 := by
      rw [abs_of_nonneg (by positivity)]
      calc (1 / 3 : ℝ) * lambdaMinus ^ 2 * h ^ 5 ≤ (1 / 3 : ℝ) * 1 * h ^ 4 := by gcongr
        _ = (1 / 3 : ℝ) * h ^ 4 := by ring
    linarith [pow_nonneg hh_pos.le 4]
  have hnorm_eq : ‖(c - (-h + h ^ 2 - (5 / 6 : ℝ) * h ^ 3)) • X‖ =
      |c - (-h + h ^ 2 - (5 / 6 : ℝ) * h ^ 3)| := by
    rw [norm_smul, Real.norm_eq_abs, show ‖X‖ = 1 by simp [X], mul_one]
  rw [hdiff_eq, hnorm_eq]
  have hsplit_c : c - (-h + h ^ 2 - (5 / 6 : ℝ) * h ^ 3) =
      (1 / 3 : ℝ) * h ^ 3 + (c - (-h + h ^ 2 - (1 / 2 : ℝ) * h ^ 3)) := by ring
  have hlb : (1 / 3 : ℝ) * h ^ 3 - 3 * h ^ 4 ≤ |c - (-h + h ^ 2 - (5 / 6 : ℝ) * h ^ 3)| := by
    rw [hsplit_c]
    linarith [neg_abs_le (c - (-h + h ^ 2 - (1 / 2 : ℝ) * h ^ 3)),
      le_abs_self ((1 / 3 : ℝ) * h ^ 3 + (c - (-h + h ^ 2 - (1 / 2 : ℝ) * h ^ 3)))]
  have hK_bd : (3 + max C 0) * h < 1 / 3 := by
    have h1 : h ≤ 1 / (3 * K) := min_le_right _ _
    have h2 : h * (3 * K) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have hlt : (3 + max C 0) * h < K * h := by
      have : 3 + max C 0 < K := by dsimp only [K]; linarith
      exact mul_lt_mul_of_pos_right this hh_pos
    have h2' : 3 * (K * h) ≤ 1 := by linarith only [h2, mul_comm h (3 * K), mul_assoc 3 K h]
    linarith only [h2', hlt]
  have hC1 : C * h ^ 4 ≤ max C 0 * h ^ 4 :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh_pos.le 4)
  have hC2 : (3 + max C 0) * h ^ 4 < (1 / 3 : ℝ) * h ^ 3 := by
    calc (3 + max C 0) * h ^ 4 = ((3 + max C 0) * h) * h ^ 3 := by ring
      _ < (1 / 3 : ℝ) * h ^ 3 := mul_lt_mul_of_pos_right hK_bd (pow_pos hh_pos 3)
  linarith only [hlb, hC1, hC2]

/-- Exact iterated integral identities refuting the printed upper limit `t_{n+1}` in
`eq:ULD_position_remainder_expansion_2` (line 1393, `h^3 / 2 ≠ h^3 / 6`) and `h^4 / 24` in
`thm:ULD_remainder_bounds` (lines 1506–1511, `h^4 / 12 ≠ h^4 / 24`). -/
theorem erratum_uld_remainder_triple_integrals {h : ℝ} (hh : 0 < h) :
    (∫ r₁ in (0 : ℝ)..h, ∫ _r₂ in (0 : ℝ)..r₁, ∫ _r₃ in (0 : ℝ)..h, (1 : ℝ)) = h ^ 3 / 2 ∧
      (∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, ∫ _r₃ in (0 : ℝ)..r₂, r₂) = h ^ 4 / 12 ∧
      h ^ 3 / 2 ≠ h ^ 3 / 6 ∧ h ^ 4 / 12 ≠ h ^ 4 / 24 := by
  have h1 : (∫ r₁ in (0 : ℝ)..h, ∫ _r₂ in (0 : ℝ)..r₁, ∫ _r₃ in (0 : ℝ)..h, (1 : ℝ)) =
      h ^ 3 / 2 := by
    have hin : ∀ r₁ : ℝ, (∫ _r₂ in (0 : ℝ)..r₁, ∫ _r₃ in (0 : ℝ)..h, (1 : ℝ)) = h * r₁ := by
      intro r₁; simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [intervalIntegral.integral_congr fun r₁ _ ↦ hin r₁,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  have h2 : (∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, ∫ _r₃ in (0 : ℝ)..r₂, r₂) =
      h ^ 4 / 12 := by
    have hin : ∀ r₁ : ℝ, (∫ r₂ in (0 : ℝ)..r₁, ∫ _r₃ in (0 : ℝ)..r₂, r₂) = r₁ ^ 3 / 3 := by
      intro r₁
      have hi1 : ∀ r₂ : ℝ, (∫ _r₃ in (0 : ℝ)..r₂, r₂) = r₂ ^ 2 := fun r₂ ↦ by
        simp [intervalIntegral.integral_const, smul_eq_mul, sq]
      rw [intervalIntegral.integral_congr fun r₂ _ ↦ hi1 r₂, integral_pow]
      ring
    rw [intervalIntegral.integral_congr fun r₁ _ ↦ hin r₁,
      intervalIntegral.integral_div, integral_pow]
    ring
  refine ⟨h1, h2, ?_, ?_⟩
  · intro heq; exact (pow_pos hh 3).ne' (by linarith)
  · intro heq; exact (pow_pos hh 4).ne' (by linarith)

/-- Counterexample to the unstated `γ² >= 2 u M₁` assumption on lines 1461 and 1879
(`γ = 1, u = 1, m = M₁ = 2`), plus the missing outer `u` factor in `R_x^{(3)}`, `R_v^{(2)}`,
and `R_v^{(3)}` (lines 1479, 1497, 1510): on `logisticPotential`, `‖u • ∇³f(x)(v, v)‖_{L_2}`
scales as `u^2` and exceeds any `C * u` for large `u`. -/
theorem erratum_uld_remainder_gamma_sq_and_u_factor :
    HasPotentialA1 2 (quadraticPotential (d := 2) 2) ∧
      HasPotentialA2 2 (quadraticPotential (d := 2) 2) ∧
      (1 : ℝ) ^ 2 - 1 * 2 < 0 ∧ (1 : ℝ) ^ 2 - 2 * 1 * 2 < 0 ∧
      ∃ (x : Fin 1 → EuclideanSpace ℝ (Fin 1)) (y : Fin 1 → ℝ)
        (z₀ : EuclideanSpace ℝ (Fin 2)),
        let f := logisticPotential x y 1
        0 < lpNorm (fun v : EuclideanSpace ℝ (Fin 2) ↦ thirdDeriv f z₀ v v) 2 (gaussianVec 1) ∧
        ∀ C : ℝ, ∃ u : ℝ, 0 < u ∧
          C * u < lpNorm (fun v : EuclideanSpace ℝ (Fin 2) ↦
            u • thirdDeriv f z₀ v v) 2 (gaussianVec u) := by
  refine ⟨hasPotentialA1_quadraticPotential (by norm_num),
    hasPotentialA2_quadraticPotential (by norm_num), by norm_num, by norm_num, ?_⟩
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y : Fin 1 → ℝ := fun _ ↦ -1
  let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let f := logisticPotential x y 1
  let κ : ℝ := Real.sigmoid 1 * (1 - Real.sigmoid 1) * (1 - 2 * Real.sigmoid 1)
  obtain ⟨_, _, ha3, _, hκ_neg, hthird⟩ := thirdDeriv_logistic_unit
  have hjensen : ∀ {u : ℝ}, 0 < u →
      |κ| * u ^ 2 ≤ lpNorm (fun v : EuclideanSpace ℝ (Fin 2) ↦
        u • thirdDeriv f z₀ v v) 2 (gaussianVec u) := fun {u} hu ↦ by
    have : IsProbabilityMeasure (gaussianVec (d := 2) u) := isProbabilityMeasure_gaussianVec u
    have hlaw1 : HasLaw (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (gaussianReal 0 u.toNNReal)
        (gaussianVec (d := 2) u) := hasLaw_coord_gaussianVec hu.le 1
    have hsq := (gaussian_coord_zero_sq_moments hu.le hlaw1).2
    have hint : ∫ v : EuclideanSpace ℝ (Fin 2), u • thirdDeriv f z₀ v v ∂(gaussianVec (d := 2) u) =
        (u * κ * u) • z₀ := by
      have hfn : (fun v : EuclideanSpace ℝ (Fin 2) ↦ u • thirdDeriv f z₀ v v) =
          fun v ↦ (u * κ * (v 1) ^ 2) • z₀ := funext fun v ↦ by
        rw [hthird v v, smul_smul]; congr 1; ring
      rw [hfn, integral_smul_const, integral_const_mul, hsq]
    have hm4 : MemLp (fun v : EuclideanSpace ℝ (Fin 2) ↦ v) 4 (gaussianVec (d := 2) u) :=
      memLp_id_gaussianVec hu.le ENNReal.ofNat_ne_top
    have hm4' : MemLp (fun v : EuclideanSpace ℝ (Fin 2) ↦ v) (2 * 2) (gaussianVec (d := 2) u) := by
      norm_num; exact hm4
    have hm_t : MemLp (fun v : EuclideanSpace ℝ (Fin 2) ↦ u • thirdDeriv f z₀ v v) 2
        (gaussianVec (d := 2) u) := by
      have hm_meas : AEStronglyMeasurable
          (fun v : EuclideanSpace ℝ (Fin 2) ↦ thirdDeriv f z₀ v v) (gaussianVec (d := 2) u) :=
        (((continuous_const (y := thirdDeriv f z₀)).clm_apply continuous_id).clm_apply
          continuous_id).measurable.aestronglyMeasurable
      have hb := lpNorm_le_mul_lpNorm_two_mul (p := 2) (by positivity) hm_meas hm4' hm4'
        (fun v ↦ ha3.norm_thirdDeriv_apply_le z₀ v v)
      exact hb.1.const_smul u
    have hnorm : ‖∫ v, u • thirdDeriv f z₀ v v ∂(gaussianVec (d := 2) u)‖ = |κ| * u ^ 2 := by
      rw [hint, norm_smul, show ‖z₀‖ = 1 by simp [z₀], mul_one, Real.norm_eq_abs,
        show u * κ * u = κ * u ^ 2 by ring, abs_mul, abs_of_pos (sq_pos_of_pos hu)]
    exact hnorm ▸ norm_integral_le_lpNorm_two hm_t
  refine ⟨x, y, z₀, ?_, fun C ↦ ?_⟩
  · have h1 := hjensen zero_lt_one
    have hpos : 0 < |κ| * (1 : ℝ) ^ 2 := mul_pos (abs_pos.mpr hκ_neg.ne) (by positivity)
    simpa using hpos.trans_le h1
  · let u : ℝ := max (|C| / |κ| + 1) 1
    have hu : 0 < u := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hκu : |C| / |κ| + 1 ≤ u := le_max_left _ _
    have hlt : |C| < |κ| * u := by
      have hκ0 : |κ| ≠ 0 := abs_ne_zero.mpr hκ_neg.ne
      have : |C| + |κ| ≤ |κ| * u := by
        calc |C| + |κ| = |κ| * (|C| / |κ| + 1) := by field_simp [hκ0]
          _ ≤ |κ| * u := mul_le_mul_of_nonneg_left hκu (abs_nonneg κ)
      linarith [abs_pos.mpr hκ_neg.ne]
    refine ⟨u, hu, ?_⟩
    have hCu : C * u ≤ |C| * u := mul_le_mul_of_nonneg_right (le_abs_self C) hu.le
    have hlt2 : |C| * u < |κ| * u ^ 2 := by nlinarith
    exact (hCu.trans_lt hlt2).trans_le (hjensen hu)

/-- Counterexamples to `eq:approximation_contraction_split` (lines 1060–1065: omitted `1 / h` on
`C_n` and wrong `+ σ(H - 6 K)` sign), `quicsortRemCX3` (line 1740: omitted `σ` factor), line 1762
(`1/120` vs `1/60` rounding `8/9 < 1`), line 1781 (dropped `M₁`), and line 1789 (dropped `u²`). -/
theorem erratum_quicsort_split_and_remainder_coeffs :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticPotential 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let mid := quicsortSplit1 f 1 1 2 0 0 e₀ e₀ 0
    quicsortNext f 1 1 2 0 0 e₀ e₀ 0 ≠
      (quicsortSplit2X f 1 1 2 mid.1 mid.2 e₀ 0,
        phiFn 1 2 0 lambdaMinus • mid.2 -
          ((1 / 2 : ℝ) * phiFn 1 2 0 lambdaMinus * 1 * 2) • gradient f mid.1 +
          (phiFn 1 2 1 lambdaMinus / 2) • quicsortC 1 1 e₀ 0 +
          uldSigma 1 1 • (e₀ - (6 : ℝ) • 0)) +
        quicsortCorrection f 1 1 2 0 0 e₀ e₀ 0 ∧
    (100 : ℝ) * 1 * 1 < 100 * uldSigma 100 1 * 1 * 1 ∧
    (8 / 9 : ℝ) < 1 ∧ (1 : ℝ) < 2 * (8 / 9 : ℝ) ∧
    (10 : ℝ) < (10 : ℝ) ^ 2 ∧
    (1 : ℝ) ^ 2 * 1 < (10 : ℝ) ^ 2 * 1 ^ 2 * 1 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro heq
    have hsplit := quicsortNext_eq_split_add_correction (quadraticPotential (d := 2) 1)
      one_ne_zero 1 2 0 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) 0
    rw [hsplit] at heq
    have heq2 := add_right_cancel heq
    have h2 := congrArg Prod.snd heq2
    rw [quicsortSplit2_snd, quicsortSplit2V_def] at h2
    have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h2
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_zero,
      sub_zero, PiLp.single_apply, ite_true, mul_one] at h3
    have hσ : 0 < uldSigma 1 1 := by rw [uldSigma_def]; positivity
    linarith
  · have hσ : (1 : ℝ) < uldSigma 100 1 := by
      rw [uldSigma_def]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith

/-- Counterexample to the uncenteredness claim on lines 1860 (`thm:local_error_bounds_app`) and
1923 (`thm:conditional_local_error_bounds_app`): on stationary `quadraticPotential 1` ULD
(`γ = u = 1`, where `∇³ f ≡ 0`), the inner-product proxy satisfies
`∫ ω, (∫ r₁ in 0..h, ∫ r₂ in 0..r₁, ∫ r₃ in 0..r₂, ⟪v_{r₂}, W_{r₃} - W₀⟫) > 0`
for sufficiently small `h > 0`, showing `(v_{r₂}, W_{r₃} - W₀)` is not centered. -/
theorem erratum_local_error_triple_integral_uncentered :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin 2)),
      IsStandardBrownianVec W P ∧
      ∃ h ∈ Set.Ioc (0 : ℝ) 1,
        0 < ∫ ω, (∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂,
          ⟪uldVel (quadraticPotential 1) 1 1 W x₀ v₀ r₂ ω, W r₃ ω - W 0 ω⟫) ∂P := by
  let f := quadraticPotential (d := 2) 1
  have ha1 : HasPotentialA1 1 f := hasPotentialA1_quadraticPotential zero_lt_one
  have ha2 : HasPotentialA2 1 f := hasPotentialA2_quadraticPotential zero_le_one
  obtain ⟨Ω, mΩ, P, W, x₀, v₀, hW, hm_x₀, hm_v₀, hz₀, hx₀, hv₀, _hind_xv, hind_W⟩ :=
    stationaryProductSpace_exists ha1 1
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hb_inc, hb_cov⟩ := brownian_inc_properties hW
  let Z : ℝ → Ω → EuclideanSpace ℝ (Fin 2) := fun r ω ↦ ∫ s in (0 : ℝ)..r, (W s ω - W 0 ω)
  have hW_c : ∀ ω, Continuous (fun s ↦ W s ω - W 0 ω) := fun ω ↦
    (hW.continuous_path ω).sub continuous_const
  have hW_m : ∀ s : ℝ, Measurable (fun ω ↦ W s ω - W 0 ω) := fun s ↦
    (hW.measurable_eval s).sub (hW.measurable_eval 0)
  have hZ_c : ∀ ω, Continuous (fun r ↦ Z r ω) := fun ω ↦ by
    simpa [Z] using intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) s ↦ W s ω - W 0 ω) ((hW_c ω).comp continuous_snd) continuous_id
  have hZ_m : ∀ r : ℝ, 0 ≤ r → Measurable (Z r) := fun r hr ↦
    measurable_intervalIntegral_of_continuous_of_measurable hr (hW_c ·) fun s _ ↦ hW_m s
  have hZ_shift_m : ∀ r : ℝ, 0 ≤ r →
      Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) inferInstance] (Z r) :=
    fun r hr ↦ by
      have hm_s : ∀ s : ℝ, 0 ≤ s →
          Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) inferInstance]
            (fun ω ↦ W s ω - W 0 ω) := fun s hs ↦ by
        have hcomp : (fun ω ↦ W s ω - W 0 ω) =
            (fun g : ℝ≥0 → EuclideanSpace ℝ (Fin 2) ↦ g s.toNNReal - g 0) ∘
              (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) := by
          ext ω; simp [Real.coe_toNNReal s hs]
        rw [hcomp]
        exact ((measurable_pi_apply s.toNNReal).sub (measurable_pi_apply 0)).comp
          (measurable_iff_comap_le.mpr le_rfl)
      exact measurable_intervalIntegral_of_continuous_of_measurable
        (m := MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) inferInstance)
        hr (hW_c ·) fun s hs ↦ hm_s s hs.1
  have hZ_mem4 : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      MemLp (Z r) 4 P ∧
        lpNorm (Z r) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 * r * Real.sqrt r :=
    fun {r} hr _hr1 ↦ by
      have hc_int : IntegrableOn
          (fun _ : ℝ ↦ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 * Real.sqrt r) (Ioc 0 r) volume :=
        continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hres := memLp_and_lpNorm_intervalIntegral_le hr (by norm_num : (1 : ℝ≥0∞) ≤ 4)
        ENNReal.ofNat_ne_top (fun ω ↦ (hW_c ω).continuousOn) (fun s _ ↦ hW_m s)
        (fun s hs ↦ (hb_inc hs.1).1) hc_int (fun s hs ↦ by
          have h1 := (hb_inc hs.1).2.1
          have hsq : Real.sqrt ((2 : ℕ) * s) ≤ Real.sqrt 2 * Real.sqrt r := by
            rw [Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) (Real.sqrt_nonneg 2)
          exact (h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq (by ring))
      refine ⟨hres.1, hres.2.trans_eq ?_⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
  have hZ_mem2 : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      MemLp (Z r) 2 P ∧
        lpNorm (Z r) 2 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 * r * Real.sqrt r :=
    fun {r} hr hr1 ↦ by
      have h4 := hZ_mem4 hr hr1
      exact ⟨h4.1.mono_exponent (by norm_num), (lpNorm_two_le_four h4.1).trans h4.2⟩
  have hv_mem4 : ∀ {r : ℝ}, 0 ≤ r →
      MemLp (uldVel f 1 1 W x₀ v₀ r) 4 P ∧
        lpNorm (uldVel f 1 1 W x₀ v₀ r) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 :=
    fun {r} hr ↦ ⟨(uld_pos_grad_memLp ha1 ha2 zero_le_one zero_lt_one hW hz₀ hind_W hr
        (p := 2) (by omega)).1,
      by simpa using global_lp_bounds_v_four ha1 ha2 zero_le_one zero_lt_one hW hz₀ hind_W hr⟩
  have hZ_zero : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∫ ω, Z r ω ∂P = 0 := fun {r} hr hr1 ↦ by
    have hsw := integral_intervalIntegral_swap_L2 hr (fun ω ↦ (hW_c ω).continuousOn)
      (fun s _ ↦ hW_m s) (fun s hs ↦ (hb_inc hs.1).1.mono_exponent (by norm_num))
      (C := (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) (fun s hs ↦ by
        have h1 := (hb_inc hs.1).2.1
        have h2 := (lpNorm_two_le_four (hb_inc hs.1).1).trans h1
        exact h2.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by norm_num; linarith [hs.2, hr1])) (by positivity)))
    rw [show (fun ω ↦ Z r ω) = fun ω ↦ ∫ s in (0 : ℝ)..r, (W s ω - W 0 ω) from rfl, hsw]
    have hzero_int : ∫ s in (0 : ℝ)..r, (∫ ω, W s ω - W 0 ω ∂P) =
        ∫ _s in (0 : ℝ)..r, (0 : EuclideanSpace ℝ (Fin 2)) :=
      intervalIntegral.integral_congr fun s hs ↦
        (hb_inc (uIcc_of_le hr ▸ hs).1).2.2
    rw [hzero_int, intervalIntegral.integral_zero]
  have hind_zero_inner : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      ∀ {Y : Ω → EuclideanSpace ℝ (Fin 2)},
        Measurable[MeasurableSpace.comap (fun ω ↦ (x₀ ω, v₀ ω)) inferInstance] Y →
        MemLp Y 2 P →
        ∫ ω, ⟪Y ω, Z r ω⟫ ∂P = 0 := fun {r} hr hr1 {Y} hYm hYmem ↦ by
    have hZ0 := hZ_zero hr hr1
    have hindY : IndepFun Y (Z r) P := by
      have hm1 : MeasurableSpace.comap Y inferInstance ≤
          MeasurableSpace.comap (fun ω ↦ (x₀ ω, v₀ ω)) inferInstance := hYm.comap_le
      have hm2 : MeasurableSpace.comap (Z r) inferInstance ≤
          MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) inferInstance :=
        (hZ_shift_m r hr).comap_le
      exact (IndepFun_iff_Indep _ _ _).mpr
        (indep_of_indep_of_le_left (indep_of_indep_of_le_right
          ((IndepFun_iff_Indep _ _ _).mp hind_W) hm2) hm1)
    have hsum : (fun ω ↦ ⟪Y ω, Z r ω⟫) = fun ω ↦ ∑ i : Fin 2, Y ω i * Z r ω i :=
      funext fun ω ↦ by simp [PiLp.inner_apply, mul_comm]
    have coord_mem2 : ∀ {U : Ω → EuclideanSpace ℝ (Fin 2)}, MemLp U 2 P → ∀ i : Fin 2,
        MemLp (fun ω ↦ U ω i) 2 P := fun {U} hU i ↦
      hU.norm.mono' ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp_aestronglyMeasurable
        hU.aestronglyMeasurable)
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (U ω) i)
    have hterm : ∀ i : Fin 2, ∫ ω, Y ω i * Z r ω i ∂P = 0 := fun i ↦ by
      have hi_ind : IndepFun (fun ω ↦ Y ω i) (fun ω ↦ Z r ω i) P :=
        hindY.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
      have hZi_0 : ∫ ω, Z r ω i ∂P = 0 := by
        let ei : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
        change ∫ ω, ei (Z r ω) ∂P = 0
        rw [ei.integral_comp_comm ((hZ_mem2 hr hr1).1.integrable one_le_two), hZ0, map_zero]
      rw [hi_ind.integral_fun_mul_eq_mul_integral
        (coord_mem2 hYmem i).aestronglyMeasurable
        (coord_mem2 (hZ_mem2 hr hr1).1 i).aestronglyMeasurable, hZi_0, mul_zero]
    have hi_int : ∀ i : Fin 2, Integrable (fun ω ↦ Y ω i * Z r ω i) P := fun i ↦ by
      rw [show (fun ω ↦ Y ω i * Z r ω i) = (fun ω ↦ Y ω i) * (fun ω ↦ Z r ω i) from
        funext fun ω ↦ (Pi.mul_apply (fun ω ↦ Y ω i) (fun ω ↦ Z r ω i) ω).symm]
      exact (coord_mem2 hYmem i).integrable_mul (coord_mem2 (hZ_mem2 hr hr1).1 i)
    rw [hsum, integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    simp [hterm]
  let σ := langevinSigma 1 1
  have hσ_pos : 0 < σ := by simp [σ, langevinSigma_def]
  let C_rem : ℝ := σ * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2 +
    uldRemCV1 1 1 1 * Real.sqrt 2 * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2)
  have hCV1_pos : 0 < uldRemCV1 1 1 1 := uldRemCV1_pos one_pos one_pos zero_le_one
  have hC_nn : 0 ≤ C_rem := by positivity
  have hpt_lb : ∀ {r₂ : ℝ}, 0 ≤ r₂ → r₂ ≤ 1 →
      σ * r₂ ^ 2 - C_rem * r₂ ^ 3 ≤ ∫ ω, ⟪uldVel f 1 1 W x₀ v₀ r₂ ω, Z r₂ ω⟫ ∂P :=
    fun {r₂} hr₂ hr₂1 ↦ by
      obtain ⟨_, hrem_bd⟩ := uld_remainder_strong_bounds_one ha1 ha2 one_pos one_pos hW hz₀
        hind_W le_rfl hr₂
      have hmem_v₀ : MemLp v₀ 2 P :=
        (memLp_id_gaussianVec zero_le_one ENNReal.ofNat_ne_top).comp_measurePreserving
          ⟨hm_v₀, hv₀.map_eq⟩
      have hmem_x₀ : MemLp x₀ 2 P :=
        (ha1.memLp_id_targetGibbsMeasure (p := 2) ENNReal.ofNat_ne_top).comp_measurePreserving
          ⟨hm_x₀, hx₀.map_eq⟩
      have hmem_Z2 := hZ_mem2 hr₂ hr₂1
      have hmem_W2 : MemLp (fun ω ↦ W r₂ ω - W 0 ω) 2 P :=
        (hb_inc hr₂).1.mono_exponent (by norm_num)
      have hdecomp : (fun ω ↦ ⟪uldVel f 1 1 W x₀ v₀ r₂ ω, Z r₂ ω⟫) =
          fun ω ↦ ⟪v₀ ω, Z r₂ ω⟫ + σ * ⟪W r₂ ω - W 0 ω, Z r₂ ω⟫ -
            r₂ * ⟪v₀ ω + x₀ ω, Z r₂ ω⟫ - σ * ‖Z r₂ ω‖ ^ 2 +
            ⟪uldRemV1 f 1 1 0 r₂ (fun s ↦ uldPos f 1 1 W x₀ v₀ s ω)
              (fun s ↦ uldVel f 1 1 W x₀ v₀ s ω), Z r₂ ω⟫ := funext fun ω ↦ by
        rw [uldVel_expansion_1 ha2 1 1 hW.continuous_path x₀ v₀ le_rfl hr₂ ω,
          uldPos_zero, uldVel_zero]
        simp only [sub_zero]
        have hg : gradient f (x₀ ω) = x₀ ω := by simp [f, gradient_quadraticPotential]
        rw [hg]
        dsimp only [σ]
        simp only [one_smul, one_mul, inner_add_left, inner_sub_left, inner_smul_left,
          inner_neg_left, RCLike.conj_to_real]
        rw [show (∫ r₁ in (0 : ℝ)..r₂, W r₁ ω - W 0 ω) = Z r₂ ω from rfl,
          real_inner_self_eq_norm_sq]
        ring
      have hi1 := (abs_integral_inner_le_lpNorm_two hmem_v₀ hmem_Z2.1).1
      have hi2 := ((abs_integral_inner_le_lpNorm_two hmem_W2 hmem_Z2.1).1).const_mul σ
      have hi3 : Integrable (fun ω ↦ r₂ * ⟪v₀ ω + x₀ ω, Z r₂ ω⟫) P :=
        ((abs_integral_inner_le_lpNorm_two (hmem_v₀.add hmem_x₀) hmem_Z2.1).1).const_mul r₂
      have hiZ : Integrable (fun ω ↦ σ * ‖Z r₂ ω‖ ^ 2) P := by
        have hi_sq : Integrable (fun ω ↦ ‖Z r₂ ω‖ ^ 2) P := by
          simp_rw [sq]
          exact hmem_Z2.1.norm.integrable_mul hmem_Z2.1.norm
        exact hi_sq.const_mul σ
      have hi4 := abs_integral_inner_le_lpNorm_two hrem_bd.1 hmem_Z2.1
      have hi12 : Integrable
          (fun ω ↦ ⟪v₀ ω, Z r₂ ω⟫ + σ * ⟪W r₂ ω - W 0 ω, Z r₂ ω⟫) P := hi1.add hi2
      have hi123 : Integrable (fun ω ↦ ⟪v₀ ω, Z r₂ ω⟫ + σ * ⟪W r₂ ω - W 0 ω, Z r₂ ω⟫ -
          r₂ * ⟪v₀ ω + x₀ ω, Z r₂ ω⟫) P := hi12.sub hi3
      have hi1234 : Integrable (fun ω ↦ ⟪v₀ ω, Z r₂ ω⟫ + σ * ⟪W r₂ ω - W 0 ω, Z r₂ ω⟫ -
          r₂ * ⟪v₀ ω + x₀ ω, Z r₂ ω⟫ - σ * ‖Z r₂ ω‖ ^ 2) P := hi123.sub hiZ
      rw [hdecomp,
        integral_add (f := fun ω ↦ ⟪v₀ ω, Z r₂ ω⟫ + σ * ⟪W r₂ ω - W 0 ω, Z r₂ ω⟫ -
          r₂ * ⟪v₀ ω + x₀ ω, Z r₂ ω⟫ - σ * ‖Z r₂ ω‖ ^ 2) hi1234 hi4.1,
        integral_sub (f := fun ω ↦ ⟪v₀ ω, Z r₂ ω⟫ + σ * ⟪W r₂ ω - W 0 ω, Z r₂ ω⟫ -
          r₂ * ⟪v₀ ω + x₀ ω, Z r₂ ω⟫) hi123 hiZ,
        integral_sub (f := fun ω ↦ ⟪v₀ ω, Z r₂ ω⟫ + σ * ⟪W r₂ ω - W 0 ω, Z r₂ ω⟫) hi12 hi3,
        integral_add (f := fun ω ↦ ⟪v₀ ω, Z r₂ ω⟫) hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul]
      have hz1 : ∫ ω, ⟪v₀ ω, Z r₂ ω⟫ ∂P = 0 := hind_zero_inner hr₂ hr₂1
        (measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)) hmem_v₀
      have hz3 : ∫ ω, ⟪v₀ ω + x₀ ω, Z r₂ ω⟫ ∂P = 0 := hind_zero_inner hr₂ hr₂1
        ((measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)).add
          (measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl))) (hmem_v₀.add hmem_x₀)
      have hcross_eq : ∫ ω, ⟪W r₂ ω - W 0 ω, Z r₂ ω⟫ ∂P = r₂ ^ 2 := by
        have hlin : (fun ω ↦ ⟪W r₂ ω - W 0 ω, Z r₂ ω⟫) =
            fun ω ↦ ∫ s in (0 : ℝ)..r₂, ⟪W r₂ ω - W 0 ω, W s ω - W 0 ω⟫ := funext fun ω ↦
          ((innerSL ℝ (W r₂ ω - W 0 ω)).intervalIntegral_comp_comm
            ((hW_c ω).intervalIntegrable 0 r₂)).symm
        have hW_mem4_22 : ∀ {t : ℝ}, 0 ≤ t → MemLp (fun ω ↦ W t ω - W 0 ω) (2 * 2) P :=
          fun {t} ht ↦ by rw [show (2 : ℝ≥0∞) * 2 = 4 from by norm_num]; exact (hb_inc ht).1
        have hW_bd4_22 : ∀ {t : ℝ}, 0 ≤ t →
            lpNorm (fun ω ↦ W t ω - W 0 ω) (2 * 2) P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 * t) :=
          fun {t} ht ↦ by
            rw [show (2 : ℝ≥0∞) * 2 = 4 from by norm_num,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num]
            exact (hb_inc ht).2.1
        have hswap := integral_intervalIntegral_swap_L2 hr₂
          (X := fun s ω ↦ ⟪W r₂ ω - W 0 ω, W s ω - W 0 ω⟫)
          (fun ω ↦ (innerSL ℝ (W r₂ ω - W 0 ω)).continuous.comp_continuousOn
            (hW_c ω).continuousOn)
          (fun s _ ↦ (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).measurable.comp
            ((hW_m r₂).prodMk (hW_m s)))
          (fun s hs ↦ (lpNorm_le_mul_lpNorm_two_mul zero_le_one
            (show AEStronglyMeasurable (fun ω ↦ ⟪W r₂ ω - W 0 ω, W s ω - W 0 ω⟫) P from
              ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).measurable.comp
                ((hW_m r₂).prodMk (hW_m s))).aestronglyMeasurable)
            (hW_mem4_22 hr₂) (hW_mem4_22 hs.1)
            (fun ω ↦ by simpa using
              abs_real_inner_le_norm (W r₂ ω - W 0 ω) (W s ω - W 0 ω))).1)
          (C := ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2) (fun s hs ↦ by
            have hm_inn : AEStronglyMeasurable
                (fun ω ↦ ⟪W r₂ ω - W 0 ω, W s ω - W 0 ω⟫) P :=
              ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).measurable.comp
                ((hW_m r₂).prodMk (hW_m s))).aestronglyMeasurable
            have hle := (lpNorm_le_mul_lpNorm_two_mul (p := 2) zero_le_one hm_inn
              (hW_mem4_22 hr₂) (hW_mem4_22 hs.1)
              (fun ω ↦ by simpa using
                abs_real_inner_le_norm (W r₂ ω - W 0 ω) (W s ω - W 0 ω))).2
            have hr_b := (hW_bd4_22 hr₂).trans (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (show 2 * r₂ ≤ 2 by linarith [hr₂1])) (by positivity))
            have hs_b := (hW_bd4_22 hs.1).trans (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (show 2 * s ≤ 2 by linarith [hs.2, hr₂1])) (by positivity))
            have hle' : lpNorm (fun ω ↦ ⟪W r₂ ω - W 0 ω, W s ω - W 0 ω⟫) 2 P ≤
                lpNorm (fun ω ↦ W r₂ ω - W 0 ω) (2 * 2) P *
                  lpNorm (fun ω ↦ W s ω - W 0 ω) (2 * 2) P := by
              simpa only [one_mul] using hle
            exact hle'.trans ((mul_le_mul hr_b hs_b lpNorm_nonneg (by positivity)).trans_eq
              (sq _).symm))
        rw [hlin, hswap]
        have heval : ∫ s in (0 : ℝ)..r₂, ∫ ω, ⟪W r₂ ω - W 0 ω, W s ω - W 0 ω⟫ ∂P =
            ∫ s in (0 : ℝ)..r₂, (2 : ℝ) * s :=
          intervalIntegral.integral_congr fun s hs ↦ by
            have hs' := uIcc_of_le hr₂ ▸ hs
            simpa using hb_cov hs'.1 hs'.2
        rw [heval, intervalIntegral.integral_const_mul, integral_id]
        ring
      have hZ_sq_bd : σ * ∫ ω, ‖Z r₂ ω‖ ^ 2 ∂P ≤
          σ * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2 * r₂ ^ 3 := by
        rw [← lpNorm_two_sq_eq_integral hmem_Z2.1.aestronglyMeasurable]
        have hsq_le : lpNorm (Z r₂) 2 P ^ 2 ≤
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 * r₂ * Real.sqrt r₂) ^ 2 :=
          pow_le_pow_left₀ lpNorm_nonneg hmem_Z2.2 2
        have hrr : (r₂ * Real.sqrt r₂) ^ 2 = r₂ ^ 3 := by
          rw [mul_pow, Real.sq_sqrt hr₂]; ring
        have hpow_le : lpNorm (Z r₂) 2 P ^ 2 ≤
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2 * r₂ ^ 3 := by
          calc lpNorm (Z r₂) 2 P ^ 2
              ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 * r₂ * Real.sqrt r₂) ^ 2 := hsq_le
            _ = ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2 * (r₂ * Real.sqrt r₂) ^ 2 := by ring
            _ = ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2 * r₂ ^ 3 := by rw [hrr]
        exact (mul_le_mul_of_nonneg_left hpow_le hσ_pos.le).trans_eq (by ring)
      have hrem_abs : |∫ ω, ⟪uldRemV1 f 1 1 0 r₂ (fun s ↦ uldPos f 1 1 W x₀ v₀ s ω)
          (fun s ↦ uldVel f 1 1 W x₀ v₀ s ω), Z r₂ ω⟫ ∂P| ≤
          (uldRemCV1 1 1 1 * Real.sqrt 2 * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2)) * r₂ ^ 3 := by
        refine hi4.2.trans ?_
        have hr_b := hrem_bd.2
        simp only [sub_zero] at hr_b
        have hsqrt1 : Real.sqrt r₂ ≤ 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
        have hZ_b : lpNorm (Z r₂) 2 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 * r₂ :=
          hmem_Z2.2.trans (mul_le_of_le_one_right (by positivity) hsqrt1)
        calc lpNorm _ 2 P * lpNorm (Z r₂) 2 P
            ≤ (uldRemCV1 1 1 1 * Real.sqrt 2 * r₂ ^ 2) *
                ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 * r₂) :=
              mul_le_mul hr_b hZ_b lpNorm_nonneg (by positivity)
          _ = (uldRemCV1 1 1 1 * Real.sqrt 2 * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2)) * r₂ ^ 3 := by
              ring
      rw [hz1, hz3, hcross_eq]
      dsimp only [C_rem]
      linarith [hZ_sq_bd, (abs_le.mp hrem_abs).1]
  let h : ℝ := min 1 (σ / (C_rem + 1))
  have hh_pos : 0 < h := lt_min one_pos (by positivity)
  have hh_le1 : h ≤ 1 := min_le_left _ _
  refine ⟨Ω, mΩ, P, W, x₀, v₀, hW, ?_⟩
  refine ⟨h, ⟨hh_pos, hh_le1⟩, ?_⟩
  let F : ℝ → Ω → ℝ := fun r₂ ω ↦ ⟪uldVel f 1 1 W x₀ v₀ r₂ ω, Z r₂ ω⟫
  have hF_c : ∀ ω, ContinuousOn (fun r₂ ↦ F r₂ ω) (Icc 0 h) := fun ω ↦
    ((continuous_uldVel f 1 1 hW.continuous_path x₀ v₀ ω).inner (hZ_c ω)).continuousOn
  have hF_m : ∀ r₂ ∈ Icc 0 h, Measurable (F r₂) := fun r₂ hr₂ ↦
    (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).measurable.comp
      ((measurable_uldVel ha2 1 1 hW.continuous_path (fun t ↦ hW.measurable_eval t)
        hm_x₀ hm_v₀ hr₂.1).prodMk (hZ_m r₂ hr₂.1))
  have hF_mem2 : ∀ r₂ ∈ Icc 0 h, MemLp (F r₂) 2 P ∧
      lpNorm (F r₂) 2 P ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2 := fun r₂ hr₂ ↦ by
    have hv4 : MemLp (uldVel f 1 1 W x₀ v₀ r₂) (2 * 2) P := by
      rw [show (2 : ℝ≥0∞) * 2 = 4 from by norm_num]; exact (hv_mem4 hr₂.1).1
    have hZ4 : MemLp (Z r₂) (2 * 2) P := by
      rw [show (2 : ℝ≥0∞) * 2 = 4 from by norm_num]; exact (hZ_mem4 hr₂.1 (hr₂.2.trans hh_le1)).1
    have hb := lpNorm_le_mul_lpNorm_two_mul (p := 2) zero_le_one (hF_m r₂ hr₂).aestronglyMeasurable
      hv4 hZ4 (fun ω ↦ by simpa using abs_real_inner_le_norm (uldVel f 1 1 W x₀ v₀ r₂ ω) (Z r₂ ω))
    refine ⟨hb.1, ?_⟩
    have h1 : lpNorm (uldVel f 1 1 W x₀ v₀ r₂) (2 * 2) P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 := by
      rw [show (2 : ℝ≥0∞) * 2 = 4 from by norm_num]; exact (hv_mem4 hr₂.1).2
    have hsqrt1 : Real.sqrt r₂ ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [hr₂.2, hh_le1]⟩
    have h2 : lpNorm (Z r₂) (2 * 2) P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 := by
      rw [show (2 : ℝ≥0∞) * 2 = 4 from by norm_num]
      exact ((hZ_mem4 hr₂.1 (hr₂.2.trans hh_le1)).2.trans
        (mul_le_of_le_one_right (mul_nonneg (by positivity) hr₂.1) hsqrt1)).trans
        (mul_le_of_le_one_right (by positivity) (hr₂.2.trans hh_le1))
    have hb' : lpNorm (F r₂) 2 P ≤
        lpNorm (uldVel f 1 1 W x₀ v₀ r₂) (2 * 2) P * lpNorm (Z r₂) (2 * 2) P := by
      simpa only [one_mul] using hb.2
    exact hb'.trans ((mul_le_mul h1 h2 lpNorm_nonneg (by positivity)).trans_eq (sq _).symm)
  have hG_pr := primitive_pow_bound hh_pos.le (by norm_num) ENNReal.ofNat_ne_top hF_c hF_m
    (fun r₂ hr₂ ↦ (hF_mem2 r₂ hr₂).1) 0 (((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2)
    (fun r₂ hr₂ ↦ by simpa using (hF_mem2 r₂ hr₂).2)
  have hswap1 := integral_intervalIntegral_swap_L2 hh_pos.le hG_pr.1 hG_pr.2.1 hG_pr.2.2.1
    (C := ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2 * h)
    (fun r₁ hr₁ ↦ (hG_pr.2.2.2 r₁ hr₁).trans (by
      simp only [Nat.cast_zero, zero_add, sub_zero, pow_one, div_one]
      exact mul_le_mul_of_nonneg_left hr₁.2 (by positivity)))
  have hlin : (fun ω ↦ ∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, ∫ r₃ in (0 : ℝ)..r₂,
      ⟪uldVel f 1 1 W x₀ v₀ r₂ ω, W r₃ ω - W 0 ω⟫) =
      fun ω ↦ ∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, F r₂ ω := funext fun ω ↦ by
    refine intervalIntegral.integral_congr fun r₁ _ ↦ intervalIntegral.integral_congr fun r₂ _ ↦ ?_
    exact (innerSL ℝ (uldVel f 1 1 W x₀ v₀ r₂ ω)).intervalIntegral_comp_comm
      ((hW_c ω).intervalIntegrable 0 r₂)
  have hswap2 : ∀ r₁ ∈ uIcc 0 h,
      ∫ ω, (∫ r₂ in (0 : ℝ)..r₁, F r₂ ω) ∂P = ∫ r₂ in (0 : ℝ)..r₁, ∫ ω, F r₂ ω ∂P :=
    fun r₁ hr₁ ↦ by
      have hr₁' : r₁ ∈ Icc 0 h := uIcc_of_le hh_pos.le ▸ hr₁
      have hsub : Icc 0 r₁ ⊆ Icc 0 h := Icc_subset_Icc_right hr₁'.2
      have hsw := integral_intervalIntegral_swap_L2 (a := 0) (b := r₁) (X := F) hr₁'.1
        (fun ω ↦ (hF_c ω).mono hsub) (fun r₂ hr₂ ↦ hF_m r₂ (hsub hr₂))
        (fun r₂ hr₂ ↦ (hF_mem2 r₂ (hsub hr₂)).1)
        (C := ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2)
        (fun r₂ hr₂ ↦ (hF_mem2 r₂ (hsub hr₂)).2)
      exact hsw
  rw [hlin, hswap1, intervalIntegral.integral_congr hswap2]
  have hin : ∀ r₁ : ℝ, ∫ r₂ in (0 : ℝ)..r₁, (σ * r₂ ^ 2 - C_rem * r₂ ^ 3) =
      σ / 3 * r₁ ^ 3 - C_rem / 4 * r₁ ^ 4 := fun r₁ ↦ by
    rw [intervalIntegral.integral_sub (f := fun r₂ ↦ σ * r₂ ^ 2) (g := fun r₂ ↦ C_rem * r₂ ^ 3)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 r₁)
      ((continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 r₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    ring
  have hpoly : ∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, (σ * r₂ ^ 2 - C_rem * r₂ ^ 3) =
      σ * h ^ 4 / 12 - C_rem * h ^ 5 / 20 := by
    rw [intervalIntegral.integral_congr fun r₁ _ ↦ hin r₁,
      intervalIntegral.integral_sub (f := fun r₁ ↦ σ / 3 * r₁ ^ 3)
        (g := fun r₁ ↦ C_rem / 4 * r₁ ^ 4)
        ((continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 h)
        ((continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 h),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    ring
  have hmono : σ * h ^ 4 / 12 - C_rem * h ^ 5 / 20 ≤
      ∫ r₁ in (0 : ℝ)..h, ∫ r₂ in (0 : ℝ)..r₁, ∫ ω, F r₂ ω ∂P := by
    rw [← hpoly]
    have hlow_c : IntervalIntegrable
        (fun r₁ ↦ ∫ r₂ in (0 : ℝ)..r₁, (σ * r₂ ^ 2 - C_rem * r₂ ^ 3)) volume 0 h := by
      have hlow_eq :
          (fun r₁ ↦ ∫ r₂ in (0 : ℝ)..r₁, (σ * r₂ ^ 2 - C_rem * r₂ ^ 3)) =
            fun r₁ ↦ σ / 3 * r₁ ^ 3 - C_rem / 4 * r₁ ^ 4 := funext hin
      rw [hlow_eq]
      exact ((continuous_const.mul (continuous_pow 3)).sub
        (continuous_const.mul (continuous_pow 4))).intervalIntegrable 0 h
    have h_ioc : IntegrableOn (fun r₂ ↦ ∫ ω, F r₂ ω ∂P) (Ioc 0 h) volume := by
      let c : ℝ → ℝ := fun r ↦ max 0 (min h r)
      have hc_cont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
      have hc_mem : ∀ r : ℝ, c r ∈ Icc 0 h := fun r ↦
        ⟨le_max_left _ _, max_le hh_pos.le (min_le_left _ _)⟩
      have hc_eq : ∀ {r : ℝ}, r ∈ Icc 0 h → c r = r := fun hr ↦ by
        dsimp only [c]; rw [min_eq_right hr.2, max_eq_right hr.1]
      let F' : ℝ → Ω → ℝ := fun r ω ↦ F (c r) ω
      have hF'_unc : Measurable (Function.uncurry F') :=
        measurable_uncurry_of_continuous_of_measurable
          (fun ω ↦ (hF_c ω).comp_continuous hc_cont hc_mem)
          (fun r ↦ hF_m _ (hc_mem r))
      let B : ℝ := ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2) ^ 2
      let μI : Measure ℝ := volume.restrict (Ioc 0 h)
      have hF'_int : Integrable (Function.uncurry F') (μI.prod P) := by
        refine ⟨hF'_unc.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF'_unc.eNorm.aemeasurable]
        have hinner : ∀ r : ℝ, ∫⁻ ω, ‖Function.uncurry F' (r, ω)‖ₑ ∂P ≤ ENNReal.ofReal B :=
          fun r ↦ by
            have hm_r := (hF_mem2 _ (hc_mem r)).1
            have hl1 : eLpNorm (F' r) 1 P ≤ eLpNorm (F' r) 2 P := by
              simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
                hm_r.aestronglyMeasurable (μ := P)
            have hl1_eq : eLpNorm (F' r) 1 P = ∫⁻ ω, ‖F' r ω‖ₑ ∂P :=
              eLpNorm_one_eq_lintegral_eNorm hm_r.aestronglyMeasurable
            have hl2_le : eLpNorm (F' r) 2 P ≤ ENNReal.ofReal B := by
              rw [← ENNReal.ofReal_toReal hm_r.eLpNorm_lt_top.ne]
              exact ENNReal.ofReal_le_ofReal (hF_mem2 _ (hc_mem r)).2
            exact (hl1_eq ▸ hl1).trans hl2_le
        calc ∫⁻ r, ∫⁻ ω, ‖Function.uncurry F' (r, ω)‖ₑ ∂P ∂μI
            ≤ ∫⁻ _r, ENNReal.ofReal B ∂μI := lintegral_mono hinner
          _ = ENNReal.ofReal B * μI Set.univ := lintegral_const _
          _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μI _)
      refine hF'_int.integral_prod_left.congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
      dsimp only [F', Function.uncurry]
      rw [hc_eq (Ioc_subset_Icc_self hr)]
    have h_int_0h : IntervalIntegrable (fun r₂ ↦ ∫ ω, F r₂ ω ∂P) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mpr h_ioc
    have hhi_int : IntervalIntegrable
        (fun r₁ ↦ ∫ r₂ in (0 : ℝ)..r₁, ∫ ω, F r₂ ω ∂P) volume 0 h :=
      (intervalIntegral.continuousOn_primitive_interval' h_int_0h left_mem_uIcc).intervalIntegrable
    refine intervalIntegral.integral_mono_on hh_pos.le hlow_c hhi_int fun r₁ hr₁ ↦ ?_
    refine intervalIntegral.integral_mono_on hr₁.1 ?_ ?_ fun r₂ hr₂ ↦
      hpt_lb hr₂.1 (hr₂.2.trans (hr₁.2.trans hh_le1))
    · exact ((continuous_const.mul (continuous_pow 2)).sub
        (continuous_const.mul (continuous_pow 3))).intervalIntegrable 0 r₁
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁.1).mpr
        (h_ioc.mono_set (Ioc_subset_Ioc_right hr₁.2))
  have hpos_poly : 0 < σ * h ^ 4 / 12 - C_rem * h ^ 5 / 20 := by
    have h1 : h ≤ σ / (C_rem + 1) := min_le_right _ _
    have h2 : (C_rem + 1) * h ≤ σ := by
      have h2' := (le_div_iff₀ (by positivity)).mp h1
      rwa [mul_comm] at h2'
    have h3 : C_rem * h < σ := by linarith [hh_pos]
    have h4 : 0 < 5 * σ - 3 * C_rem * h := by linarith
    have hpow : 0 < h ^ 4 / 60 := by positivity
    calc (0 : ℝ) < (h ^ 4 / 60) * (5 * σ - 3 * C_rem * h) := mul_pos hpow h4
      _ = σ * h ^ 4 / 12 - C_rem * h ^ 5 / 20 := by ring
  exact hpos_poly.trans_le hmono

/-- Counterexample to the omission of the `L₃` stage third-derivative term on line 1886
(`thm:local_error_bounds_app`): on `logisticPotential`, `-(σ u) • ∇³f(z₀)(v, L₃) ≠ 0`. -/
theorem erratum_local_error_omits_L3 :
    ∃ (x : Fin 1 → EuclideanSpace ℝ (Fin 1)) (y : Fin 1 → ℝ)
      (z₀ v L₃ : EuclideanSpace ℝ (Fin 2)) (m₀ M₁ M₂ M₃ : ℝ),
      HasPotentialA1 m₀ (logisticPotential x y 1) ∧
      HasPotentialA2 M₁ (logisticPotential x y 1) ∧
      HasPotentialA3 M₂ (logisticPotential x y 1) ∧
      HasPotentialA4 M₃ (logisticPotential x y 1) ∧
      -(uldSigma 2 1 * 1) • thirdDeriv (logisticPotential x y 1) z₀ v L₃ ≠ 0 := by
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y : Fin 1 → ℝ := fun _ ↦ -1
  let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  obtain ⟨ha1, ha2, ha3, ha4, hκ_neg, hthird⟩ := thirdDeriv_logistic_unit
  refine ⟨x, y, z₀, z₀, z₀, _, _, _, _, ha1, ha2, ha3, ha4, ?_⟩
  intro h0
  have hc := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h0
  rw [hthird z₀ z₀] at hc
  have hσ : 0 < uldSigma 2 1 := by rw [uldSigma_def]; positivity
  simp only [z₀, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one,
    PiLp.zero_apply] at hc
  nlinarith [mul_neg_of_pos_of_neg hσ hκ_neg]

/-- Counterexample to lines 506–511 (`eq:gaussian_prior` and `eq:log_potential`): the printed
prior factor `1 / (4 vₓ)` disagrees with `1 / (2 vₓ)` (`1/4 ≠ 1/2` at `vₓ = 1`), and moving `+ b`
outside the product in `eq:log_potential` yields `logisticPotential ≠ logisticPotentialLiteral`. -/
theorem erratum_logistic_potential_prior_factor :
    (1 : ℝ) / (4 * 1) ≠ (1 : ℝ) / (2 * 1) ∧
      ∃ (x : Fin 1 → EuclideanSpace ℝ (Fin 1)) (y : Fin 1 → ℝ)
        (z : EuclideanSpace ℝ (Fin 2)),
        logisticPotential x y 1 z ≠ logisticPotentialLiteral x y 1 z := by
  refine ⟨by norm_num, fun _ ↦ 0, fun _ ↦ 1, EuclideanSpace.single 1 1, ?_⟩
  intro h
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  change logisticPotential x y 1 z = logisticPotentialLiteral x y 1 z at h
  have hwz : weightProj 1 z = 0 := by
    ext i; fin_cases i; rw [weightProj_apply]; simp [z]
  have hbz : biasProj 1 z = 1 := by
    rw [biasProj_apply]; simp [z, Fin.last]
  have hL : logisticPotential x y 1 z = Real.softplus (-1) + 1 / 2 := by
    rw [logisticPotential_def, Fin.sum_univ_one, hwz, hbz, inner_zero_left]
    simp [y]
  have hR : logisticPotentialLiteral x y 1 z = Real.softplus 1 + 1 / 2 := by
    rw [logisticPotentialLiteral_eq_core, logisticCorePotential_def, Fin.sum_univ_one, hwz, hbz]
    have hzx : z = paramPair 0 1 := by
      rw [← hwz, ← hbz, paramPair_weightProj_biasProj]
    have hx0 : (-y 0) • x 0 = 0 := by simp [x]
    rw [hzx, hx0, inner_paramPair, inner_zero_left, zero_add, one_mul]
    simp [norm_zero]
  rw [hL, hR] at h
  have hsp : Real.softplus (-1 : ℝ) < Real.softplus (1 : ℝ) :=
    Real.strictMono_softplus (by norm_num)
  linarith

private noncomputable def c11KinkPot (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * (max (x 0) 0) ^ 2

private lemma hasDerivAt_half_max_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (max s 0) ^ 2) (max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max s 0) ^ 2) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by
        simp [max_eq_right hs.le]
    simpa [max_eq_right ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * ε)] with s hs
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, slope_def_field, max_self] at hs ⊢
    by_cases hs0 : s = 0
    · simp only [hs0, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_self, zero_div, abs_zero]
      exact hε
    · have hm : |max s 0| ≤ |s| := by
        by_cases hp : 0 ≤ s
        · simp [max_eq_left hp]
        · simp [max_eq_right (le_of_not_ge hp)]
      have hsq : |max s 0| * |max s 0| ≤ |s| * |s| :=
        mul_le_mul hm hm (abs_nonneg _) (abs_nonneg _)
      have h1 : |((1 / 2 : ℝ) * (max s 0) ^ 2 - (1 / 2 : ℝ) * (0 : ℝ) ^ 2) / s| ≤
          (1 / 2 : ℝ) * |s| := by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_pow, sq,
          div_le_iff₀ (abs_pos.mpr hs0)]
        linarith
      exact h1.trans_lt (by linarith)
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max s 0) ^ 2) =ᶠ[nhds t]
        fun s ↦ (1 / 2 : ℝ) * s ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        simp [max_eq_left hs.le]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
    simpa [max_eq_left ht.le] using hd.congr_of_eventuallyEq hev

private lemma hasGradientAt_c11KinkPot (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt c11KinkPot (x + max (x 0) 0 • EuclideanSpace.single 0 (1 : ℝ)) x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx0 : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪e₀, y⟫ = y 0 := fun y ↦ by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + 0)
      ((1 : ℝ) • x) x := TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x
  have hq' : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
    simpa only [add_zero, one_smul] using hq
  have hproj_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, y⟫)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀) x := by
    convert (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀).hasFDerivAt (x := x)
      using 1
    ext y
    simp [InnerProductSpace.toDual_apply_apply]
  have hcomp : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (max ⟪e₀, y⟫ 0) ^ 2) (max ⟪e₀, x⟫ 0 • e₀) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasDerivAt_half_max_sq ⟪e₀, x⟫).comp_hasFDerivAt x hproj_fd
  have hsum : HasGradientAt ((fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) +
      fun y ↦ (1 / 2 : ℝ) * (max ⟪e₀, y⟫ 0) ^ 2) (x + max ⟪e₀, x⟫ 0 • e₀) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hq'.hasFDerivAt.add hcomp.hasFDerivAt
  have hc11 : c11KinkPot = (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) +
      fun y ↦ (1 / 2 : ℝ) * (max ⟪e₀, y⟫ 0) ^ 2 := by
    ext y; simp [c11KinkPot, hx0]
  rw [hc11, ← hx0]
  exact hsum

private lemma hasPotentialA1_c11KinkPot : HasPotentialA1 1 c11KinkPot := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx0 : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪e₀, y⟫ = y 0 := fun y ↦ by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hdiff : Differentiable ℝ c11KinkPot := fun x ↦ (hasGradientAt_c11KinkPot x).differentiableAt
  have hgrad : ∀ x, gradient c11KinkPot x = x + max (x 0) 0 • e₀ :=
    fun x ↦ (hasGradientAt_c11KinkPot x).gradient
  rw [hasPotentialA1_iff_tangent]
  refine ⟨one_pos, hdiff, fun x y ↦ ?_⟩
  rw [hgrad]
  have hq : (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y - x⟫ + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
      simpa using norm_sub_sq_real x y
    have hsub : ⟪x, y - x⟫ = ⟪x, y⟫ - ‖x‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have he0 : ⟪e₀, y - x⟫ = y 0 - x 0 := hx0 (y - x)
  have hkink : (1 / 2 : ℝ) * (max (x 0) 0) ^ 2 + max (x 0) 0 * (y 0 - x 0) ≤
      (1 / 2 : ℝ) * (max (y 0) 0) ^ 2 := by
    by_cases hx : 0 ≤ x 0 <;> by_cases hy : 0 ≤ y 0
    · simp only [max_eq_left hx, max_eq_left hy]; nlinarith [sq_nonneg (y 0 - x 0)]
    · have hy' : y 0 ≤ 0 := le_of_not_ge hy
      simp only [max_eq_left hx, max_eq_right hy']; nlinarith [sq_nonneg (x 0)]
    · have hx' : x 0 ≤ 0 := le_of_not_ge hx
      simp only [max_eq_right hx', max_eq_left hy]; nlinarith [sq_nonneg (y 0)]
    · have hx' : x 0 ≤ 0 := le_of_not_ge hx
      have hy' : y 0 ≤ 0 := le_of_not_ge hy
      simp [max_eq_right hx', max_eq_right hy']
  simp only [c11KinkPot, inner_add_left, real_inner_smul_left, he0]
  linarith

private lemma hasPotentialA2_c11KinkPot : HasPotentialA2 2 c11KinkPot := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hdiff : Differentiable ℝ c11KinkPot := fun x ↦ (hasGradientAt_c11KinkPot x).differentiableAt
  have hgrad : ∀ x, gradient c11KinkPot x = x + max (x 0) 0 • e₀ :=
    fun x ↦ (hasGradientAt_c11KinkPot x).gradient
  rw [hasPotentialA2_def]
  refine ⟨hdiff, by norm_num, fun x y ↦ ?_⟩
  rw [hgrad, hgrad]
  have hdiff_eq : (x + max (x 0) 0 • e₀) - (y + max (y 0) 0 • e₀) =
      (x - y) + (max (x 0) 0 - max (y 0) 0) • e₀ := by module
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hmax_lip : |max (x 0) 0 - max (y 0) 0| ≤ |x 0 - y 0| := by
    by_cases hx : 0 ≤ x 0 <;> by_cases hy : 0 ≤ y 0
    · simp [max_eq_left hx, max_eq_left hy]
    · have hy' : y 0 ≤ 0 := le_of_not_ge hy
      rw [max_eq_left hx, max_eq_right hy', sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]
      linarith
    · have hx' : x 0 ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hx', max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]
      linarith
    · have hx' : x 0 ≤ 0 := le_of_not_ge hx
      have hy' : y 0 ≤ 0 := le_of_not_ge hy
      simp [max_eq_right hx', max_eq_right hy']
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  rw [hdiff_eq]
  calc ‖(x - y) + (max (x 0) 0 - max (y 0) 0) • e₀‖
      ≤ ‖x - y‖ + ‖(max (x 0) 0 - max (y 0) 0) • e₀‖ := norm_add_le _ _
    _ = ‖x - y‖ + |max (x 0) 0 - max (y 0) 0| := by
        rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add le_rfl (hmax_lip.trans hcoord)
    _ = 2 * ‖x - y‖ := by ring

/-- Counterexample for `eq:n2_f_x_v` (lines 217–218, 989–993): `(A.1)` (`m = 1`) and `(A.2)`
(`M₁ = 2`) hold globally for the `C^{1,1}` potential
`c11KinkPot(x) = (1/2) ‖x‖² + (1/2) max(x₀, 0)²` on `EuclideanSpace ℝ (Fin 2)`, yet
`gradient c11KinkPot` is not differentiable at `0` (so the Hessian does not exist everywhere
under `(A.1)–(A.2)` alone, and Lean's totalized `hessian f 0 = 0` violates
`m ‖v‖ ≤ ‖hessian f 0 v‖`). -/
theorem erratum_hessian_bounds_requires_twice_diff :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasPotentialA1 1 f ∧ HasPotentialA2 2 f ∧
        ¬ DifferentiableAt ℝ (gradient f) 0 ∧ hessian f 0 = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_0 : e₀ 0 = 1 := by simp [e₀]
  have hgrad : ∀ x, gradient c11KinkPot x = x + max (x 0) 0 • e₀ :=
    fun x ↦ (hasGradientAt_c11KinkPot x).gradient
  have hnot_diff : ¬ DifferentiableAt ℝ (gradient c11KinkPot) 0 := by
    intro hda
    have hs : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
    have hfd : HasDerivAt (fun t : ℝ ↦ gradient c11KinkPot (t • e₀))
        (fderiv ℝ (gradient c11KinkPot) 0 e₀) 0 :=
      hda.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hs (by simp)
    let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hline : HasDerivAt (fun t : ℝ ↦ (gradient c11KinkPot (t • e₀)) 0)
        ((fderiv ℝ (gradient c11KinkPot) 0 e₀) 0) 0 :=
      proj0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd
    have hpos_slope := hline.tendsto_slope_zero_right
    have hneg_slope := hline.tendsto_slope_zero_left
    have h2 : (fderiv ℝ (gradient c11KinkPot) 0 e₀) 0 = 2 := by
      refine tendsto_nhds_unique hpos_slope ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [zero_add, zero_smul, smul_eq_mul, hgrad, PiLp.add_apply, PiLp.smul_apply,
        he0_0, mul_one, PiLp.zero_apply, max_self, add_zero, sub_zero, max_eq_left ht.le]
      field_simp [ht.ne']
      ring
    have h1 : (fderiv ℝ (gradient c11KinkPot) 0 e₀) 0 = 1 := by
      refine tendsto_nhds_unique hneg_slope ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      simp only [zero_add, zero_smul, smul_eq_mul, hgrad, PiLp.smul_apply,
        he0_0, mul_one, PiLp.zero_apply, max_self, add_zero, sub_zero, max_eq_right ht.le]
      field_simp [ht.ne]
    linarith
  exact ⟨c11KinkPot, hasPotentialA1_c11KinkPot, hasPotentialA2_c11KinkPot, hnot_diff,
    by rw [hessian_def, fderiv_zero_of_not_differentiableAt hnot_diff]⟩

end ContractivityAndTaylorErrata

end Papers.arxiv_2508_16485

end
