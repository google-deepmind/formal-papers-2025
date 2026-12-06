module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2505_11688.AttackModel
public import Papers.arxiv_2505_11688.AttackFreeRuns

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2505_11688.SubGaussian

/-!
# Two-Point Le Cam Indistinguishability and Minimax Lower Bounds

Minimax lower bounds for identifying nonlinear contractive input-output systems under adversarial
disturbances (`arXiv:2505.11688v3`). Consecutive attack-free run tail bounds and the
piecewise-`tanh` non-contractivity disproof live in `Papers.arxiv_2505_11688.AttackFreeRuns`.

## Main declarations

- `lowerBoundSigmaThreshold`, `lowerBoundSigmaThreshold_def`, `lowerBoundSigmaThreshold_pos`,
  `lowerBoundSigmaThreshold_half_le_rpow`, `lowerBoundSigmaThreshold_le_rpow`,
  `exists_scalar_two_point_lower_bound`, `exists_minimax_lower_bound`,
  `exists_minimax_lower_bound_of_rpow`, `exists_minimax_lower_bound_bigO`.

## Source correspondence (`example_paper.tex`)

- `Theorem 3.5` (Section 3.2.3, lines 550–576; coupled-output and covariance eigenvalue
  bounds in Appendix E, lines 1390–1480):
  `lowerBoundSigmaThreshold`, `exists_scalar_two_point_lower_bound`, `exists_minimax_lower_bound`,
  `exists_minimax_lower_bound_of_rpow`, `exists_minimax_lower_bound_bigO`.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

private abbrev Scal := EuclideanSpace ℝ (Fin 1)
private abbrev Win (τ : ℕ) := PiLp 2 (fun _ : Fin (τ + 1) ↦ Scal)

private noncomputable def unifMeasure (α : Type*) [MeasurableSpace α] [Fintype α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.count

private lemma unifMeasure_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] : unifMeasure α s =
    ((Fintype.card α : ℝ≥0∞)⁻¹) * ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) := by
  rw [unifMeasure, smul_apply, smul_eq_mul, Measure.count_apply_finite s (Set.toFinite s),
    show (Set.toFinite s).toFinset = Finset.univ.filter (· ∈ s) by ext x; simp]

private instance instIsProbabilityMeasureUnifMeasure (α : Type*) [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [Nonempty α] :
    IsProbabilityMeasure (unifMeasure α) := ⟨by
  classical
  rw [unifMeasure_apply Set.univ]; simp [ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]⟩

private lemma unifMeasure_map_equiv {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] (e : α ≃ α) (he : Measurable e) : (unifMeasure α).map e = unifMeasure α := by
  classical
  ext s hs; rw [Measure.map_apply he hs, unifMeasure_apply (e ⁻¹' s), unifMeasure_apply s]
  congr 1; exact congrArg Nat.cast <| Finset.card_bij (fun a _ ↦ e a)
    (fun _ ha ↦ by simpa using ha) (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, by simpa using hb, by simp⟩)

private lemma pi_unifMeasure_eval_preimage {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [Nonempty α] (i : ι) (s : Set α)
    [DecidablePred (· ∈ s)] :
    (Measure.pi (fun _ : ι ↦ unifMeasure α)).real ((fun ω : ι → α ↦ ω i) ⁻¹' s) =
      ((Finset.univ.filter (· ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [measureReal_def, show (fun ω : ι → α ↦ ω i) = Function.eval i from rfl,
    (measurePreserving_eval (fun _ : ι ↦ unifMeasure α) i).measure_preimage
      (Set.toFinite s).measurableSet.nullMeasurableSet, unifMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

private lemma prob_run_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T t l : ℕ} {ξ : ℕ → Ω → ℝ} {p : ℝ} (hm : ∀ s < T, Measurable (ξ s))
    (hb : ∀ s < T, (∀ ω, ξ s ω = 0 ∨ ξ s ω = 1) ∧ μ.real {ω | ξ s ω = 1} = p)
    (hi : iIndepFun (fun i : Fin T ↦ ξ i.val) μ) (htl : t + l ≤ T) :
    μ.real {ω | ∀ k < l, ξ (t + k) ω = 0} = (1 - p) ^ l := by
  have hinj : Function.Injective (fun k : Fin l ↦ (⟨t + k.val, by omega⟩ : Fin T)) :=
    fun k₁ k₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  rw [measureReal_def, show {ω | ∀ k < l, ξ (t + k) ω = 0} = ⋂ k : Fin l, ξ (t + k.val) ⁻¹' {0}
    by ext ω; simp [Fin.forall_iff], (hi.precomp hinj).meas_iInter fun _ ↦
    ⟨{0}, MeasurableSet.singleton 0, rfl⟩, ENNReal.toReal_prod]
  simp_rw [show ∀ k : Fin l, (μ (ξ (t + k.val) ⁻¹' {0})).toReal = 1 - p from
    fun k ↦ prob_ξ_eq_zero hm hb (by omega : t + k.val < T)]
  simp

private lemma prob_maxAttackFreeRun_lt_nat_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ T : ℕ} {ξ : ℕ → Ω → ℝ} {δ : ℝ} (hτ : 1 ≤ τ) (hT : 1 ≤ T) (hδ : δ ∈ Set.Ioc 0 1)
    (hm : ∀ t < T, Measurable (ξ t)) (hb : ∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧
      μ.real {ω | ξ t ω = 1} = 1 / (2 * (τ : ℝ) + 1))
    (hi : iIndepFun (fun i : Fin T ↦ ξ i.val) μ) :
    1 - δ ≤ μ.real {ω | maxAttackFreeRun (fun s ↦ ξ s ω) T <
      Nat.floor ((2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / δ)) + 1} := by
  have := hi.isProbabilityMeasure; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set p : ℝ := 1 / (2 * τ + 1); have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 := div_le_one_of_le₀ (by linarith [(by exact_mod_cast hτ : (1 : ℝ) ≤ τ)])
    (by positivity)
  set B : ℝ := (2 * τ + 1) * Real.log (T / δ); set l : ℕ := Nat.floor B + 1
  by_cases hlT : l ≤ T
  · have hpow_lt : (1 - p) ^ l < δ / T := by
      have h1 : (1 - p) ^ l ≤ Real.exp (-(l : ℝ) * p) :=
        (pow_le_pow_left₀ (sub_nonneg.mpr hp_le)
          (by linarith [Real.add_one_le_exp (-p)] : 1 - p ≤ Real.exp (-p)) l).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)
      have hmul : Real.log (T / δ) < p * l := by
        rw [show Real.log (T / δ) = p * B by
          dsimp [p, B]; field_simp [(by positivity : 2 * (τ : ℝ) + 1 ≠ 0)]]
        exact mul_lt_mul_of_pos_left (by simpa [l] using Nat.lt_floor_add_one B) hp_pos
      exact h1.trans_lt ((Real.exp_lt_exp.mpr (by
        rw [show δ / T = (T / δ)⁻¹ by field_simp, Real.log_inv]; linarith)).trans_eq
        (Real.exp_log (div_pos hδ.1 hT_pos)))
    have hUnion : {ω | hasAttackFreeRun (fun s ↦ ξ s ω) T l} =
        ⋃ t ∈ Finset.range (T + 1 - l), {ω | ∀ k < l, ξ (t + k) ω = 0} := by
      ext ω; simp only [Set.mem_ofPred_eq, hasAttackFreeRun_def, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨t, _, hk⟩ ↦ ⟨t, by omega, hk⟩, fun ⟨t, _, hk⟩ ↦ ⟨t, by omega, hk⟩⟩
    have hMeas : MeasurableSet {ω | hasAttackFreeRun (fun s ↦ ξ s ω) T l} := by
      rw [hUnion]; refine Finset.measurableSet_biUnion _ fun t ht ↦ ?_
      rw [show {ω | ∀ k < l, ξ (t + k) ω = 0} = ⋂ k ∈ Finset.range l, {ω | ξ (t + k) ω = 0}
        by ext ω; simp]
      exact Finset.measurableSet_biInter _ fun k hk ↦ measurableSet_eq_fun
        (hm (t + k) (by rw [Finset.mem_range] at ht hk; omega)) measurable_const
    have hBad : μ.real {ω | hasAttackFreeRun (fun s ↦ ξ s ω) T l} < δ := by
      rw [hUnion]
      have := (measureReal_biUnion_finset_le (Finset.range (T + 1 - l))
        (fun t ↦ {ω | ∀ k < l, ξ (t + k) ω = 0})).trans_eq (by
          rw [Finset.sum_congr rfl fun t ht ↦ prob_run_eq hm hb hi
            (by rw [Finset.mem_range] at ht; omega), Finset.sum_const, Finset.card_range,
            nsmul_eq_mul])
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (by omega : T + 1 - l ≤ T))
        (pow_nonneg (sub_nonneg.mpr hp_le) l)
      have := (mul_lt_mul_of_pos_left hpow_lt hT_pos).trans_eq (mul_div_cancel₀ δ hT_pos.ne')
      linarith
    rw [show {ω | maxAttackFreeRun (fun s ↦ ξ s ω) T < l} =
      ({ω | hasAttackFreeRun (fun s ↦ ξ s ω) T l})ᶜ by ext ω; simp,
      measureReal_compl hMeas, probReal_univ]; linarith
  · rw [show {ω | maxAttackFreeRun (fun s ↦ ξ s ω) T < l} = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ lt_of_le_of_lt (maxAttackFreeRun_le _ T) (by omega),
      probReal_univ]; linarith [hδ.1]

section MinimaxLowerBound

/-- Explicit disturbance sub-Gaussian scale threshold above which adversarial `Bernoulli`-gated
attacks keep the scalar state nonnegative across horizon `T` whenever the maximum attack-free run
is shorter than `⌊(2 * τ + 1) * log (T / δ)⌋ + 1`. -/
noncomputable def lowerBoundSigmaThreshold (ρ : ℝ) (τ T : ℕ) (δ : ℝ) : ℝ :=
  (2 / Real.sqrt (Real.log 2)) * (1 / (1 - ρ)) *
    (1 / ρ) ^ (Nat.floor ((2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / δ)) + 1)

/-- Definitional unfolding of `lowerBoundSigmaThreshold`. -/
theorem lowerBoundSigmaThreshold_def (ρ : ℝ) (τ T : ℕ) (δ : ℝ) :
    lowerBoundSigmaThreshold ρ τ T δ =
      (2 / Real.sqrt (Real.log 2)) * (1 / (1 - ρ)) *
        (1 / ρ) ^ (Nat.floor ((2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / δ)) + 1) := by rfl

/-- Strict positivity of `lowerBoundSigmaThreshold` for `0 < ρ < 1`. -/
theorem lowerBoundSigmaThreshold_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (τ T : ℕ) (δ : ℝ) :
    0 < lowerBoundSigmaThreshold ρ τ T δ := by
  rw [lowerBoundSigmaThreshold_def]; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hρ0 : 0 < ρ := hρ.1; positivity

/-- The half-budget threshold `lowerBoundSigmaThreshold ρ τ T (δ / 2)` is bounded above by the
smooth exponential expression `(3 / (1 - ρ)) * (1 / ρ) ^ (4 * τ * log (2 * T / δ))`. -/
theorem lowerBoundSigmaThreshold_half_le_rpow {ρ δ : ℝ} {τ T : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hτ : 1 ≤ τ) (hT : 2 ≤ T) (hδ : δ ∈ Set.Ioc 0 1) :
    lowerBoundSigmaThreshold ρ τ T (δ / 2) ≤
      (3 / (1 - ρ)) * (1 / ρ) ^ (4 * (τ : ℝ) * Real.log (2 * (T : ℝ) / δ)) := by
  rw [lowerBoundSigmaThreshold_def]
  have hρ0 : 0 < ρ := hρ.1; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrt : 2 / 3 < Real.sqrt (Real.log 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.log_two_gt_d9])
  have hpref : 2 / Real.sqrt (Real.log 2) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have harg : 4 ≤ 2 * (T : ℝ) / δ := by rw [le_div_iff₀ hδ.1]; nlinarith [hδ.2]
  have hlog1 : 1 < Real.log (2 * (T : ℝ) / δ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set L_val : ℝ := Real.log (2 * (T : ℝ) / δ)
  have hexp : ((Nat.floor ((2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / (δ / 2))) + 1 : ℕ) : ℝ) ≤
      4 * (τ : ℝ) * L_val := by
    rw [show (T : ℝ) / (δ / 2) = 2 * (T : ℝ) / δ by ring, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.floor_le (by positivity : 0 ≤ (2 * (τ : ℝ) + 1) * L_val)]
  have hrpow :
      ((1 / ρ) ^ (Nat.floor ((2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / (δ / 2))) + 1) : ℝ) ≤
      (1 / ρ) ^ (4 * (τ : ℝ) * L_val) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hρ0).mpr hρ.2.le) hexp
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hpref (by positivity)) hrpow
    (pow_nonneg (by positivity) _) (by positivity)).trans_eq (by ring)

/-- Smooth exponential upper bound on `lowerBoundSigmaThreshold ρ τ T δ`. -/
theorem lowerBoundSigmaThreshold_le_rpow {ρ δ : ℝ} {τ T : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hτ : 1 ≤ τ) (hT : 2 ≤ T) (hδ : δ ∈ Set.Ioc 0 1) :
    lowerBoundSigmaThreshold ρ τ T δ ≤
      (3 / (1 - ρ)) * (1 / ρ) ^ (4 * (τ : ℝ) * Real.log (2 * (T : ℝ) / δ)) := by
  refine le_trans ?_ (lowerBoundSigmaThreshold_half_le_rpow hρ hτ hT hδ)
  rw [lowerBoundSigmaThreshold_def, lowerBoundSigmaThreshold_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hle_log : Real.log ((T : ℝ) / δ) ≤ Real.log ((T : ℝ) / (δ / 2)) :=
    Real.log_le_log (div_pos hT_pos hδ.1)
      (div_le_div_of_nonneg_left hT_pos.le (by linarith [hδ.1]) (by linarith [hδ.1]))
  have hfl := Nat.add_le_add_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hle_log (by positivity : 0 ≤ 2 * (τ : ℝ) + 1))) 1
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_div hρ.1).mpr hρ.2.le) hfl) (by positivity)

private noncomputable def scalarLinearDyn (ρ : ℝ) (x u w : Scal) : Scal :=
  WithLp.toLp 2 (fun _ ↦ ρ * (x.ofLp 0 + u.ofLp 0 + w.ofLp 0))

private noncomputable def hypercubeReadout (L : ℝ) (K : ℕ) (b : Fin K → Bool)
    (x u : Scal) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun i ↦
    (L / Real.sqrt K) * ((if b i then max (x.ofLp 0) 0 else x.ofLp 0) + u.ofLp 0)

private noncomputable def cleanStateWin (ρ : ℝ) {τ : ℕ} (v : Win τ) : ℝ :=
  ∑ k : Fin τ, ρ ^ (k.val + 1) * (v.ofLp k.succ).ofLp 0

private noncomputable def lowerBoundBasis (ρ lam : ℝ) (τ : ℕ) : Fin 2 → Win τ → ℝ := fun i v ↦
  if i = 0 then lam * (max (cleanStateWin ρ v) 0 + (v.ofLp 0).ofLp 0)
  else (Real.sqrt 2 * lam / ρ ^ τ) * min (cleanStateWin ρ v) 0

private noncomputable def hypercubeMatrix (ρ L lam : ℝ) (τ K : ℕ) (b : Fin K → Bool) :
    Matrix (Fin K) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then L / (Real.sqrt K * lam)
    else if b i then 0 else L * ρ ^ τ / (Real.sqrt 2 * Real.sqrt K * lam)

private lemma norm_fin_one_eq_abs (x : Scal) : ‖x‖ = |x.ofLp 0| := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private lemma min_zero_eq_neg_max (z : ℝ) : min z 0 = -max (-z) 0 := by
  rcases le_total z 0 with h | h <;> simp [h]

private lemma isContractiveIOModel_hypercubeReadout {ρ L : ℝ} {K : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hL : 0 < L) (hK : 1 ≤ K) (b : Fin K → Bool) :
    IsContractiveIOModel Set.univ (scalarLinearDyn ρ) (hypercubeReadout L K b) 1 L ρ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨Set.mem_univ 0, one_pos, hL, hρ.1, hρ.2, by ext i; simp [scalarLinearDyn], ?_, ?_⟩
  · intro x x' u _ u' _; set D : ℝ := ‖x - x'‖ + ‖u - u'‖; have hD : 0 ≤ D := by positivity
    have hsq : ‖hypercubeReadout L K b x u - hypercubeReadout L K b x' u'‖ ^ 2 ≤ (L * D) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin K, ‖(hypercubeReadout L K b x u - hypercubeReadout L K b x' u').ofLp i‖ ^ 2
          ≤ ∑ _ : Fin K, ((L / Real.sqrt K) * D) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            simp only [WithLp.ofLp_sub, hypercubeReadout]
            change |(L / Real.sqrt K) * ((if b i then max (x.ofLp 0) 0 else x.ofLp 0) + u.ofLp 0) -
              (L / Real.sqrt K) * ((if b i then max (x'.ofLp 0) 0 else x'.ofLp 0) + u'.ofLp 0)| ≤ _
            rw [← mul_sub, abs_mul, abs_of_pos (div_pos hL (Real.sqrt_pos.mpr hK_pos))]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hL.le (Real.sqrt_nonneg _))
            have hxu : |(if b i then max (x.ofLp 0) 0 else x.ofLp 0) -
                  (if b i then max (x'.ofLp 0) 0 else x'.ofLp 0)| ≤ |x.ofLp 0 - x'.ofLp 0| := by
              cases b i <;> [simp; simpa using abs_max_sub_max_le_abs (x.ofLp 0) (x'.ofLp 0) 0]
            rw [show ((if b i then max (x.ofLp 0) 0 else x.ofLp 0) + u.ofLp 0) -
                ((if b i then max (x'.ofLp 0) 0 else x'.ofLp 0) + u'.ofLp 0) =
              ((if b i then max (x.ofLp 0) 0 else x.ofLp 0) -
                (if b i then max (x'.ofLp 0) 0 else x'.ofLp 0)) + (u.ofLp 0 - u'.ofLp 0) by ring]
            simpa [D, norm_fin_one_eq_abs] using (abs_add_le _ _).trans (add_le_add hxu le_rfl)
        _ = (L * D) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
              div_pow, Real.sq_sqrt hK_pos.le]; field_simp [hK_pos.ne']
    nlinarith [norm_nonneg (hypercubeReadout L K b x u - hypercubeReadout L K b x' u'),
      mul_nonneg hL.le hD]
  · have hiter : ∀ (k : ℕ) (z z' : Scal) (u w : Fin k → Scal),
        (iterStep (scalarLinearDyn ρ) k z u w - iterStep (scalarLinearDyn ρ) k z' u w).ofLp 0 =
          ρ ^ k * (z - z').ofLp 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        intro z z' u w; rw [iterStep_succ, iterStep_succ, ih]
        simp [scalarLinearDyn, pow_succ]; ring
    intro k x x' u₀ u₀' _ _ w₀ w₀' uTail _ wTail
    rw [iterFromOldest_apply, iterFromOldest_apply, one_mul, norm_fin_one_eq_abs, hiter]
    simp only [scalarLinearDyn, WithLp.ofLp_sub]
    change |ρ ^ k * (ρ * (x.ofLp 0 + u₀.ofLp 0 + w₀.ofLp 0) -
        ρ * (x'.ofLp 0 + u₀'.ofLp 0 + w₀'.ofLp 0))| ≤ _
    rw [show ρ ^ k * (ρ * (x.ofLp 0 + u₀.ofLp 0 + w₀.ofLp 0) -
          ρ * (x'.ofLp 0 + u₀'.ofLp 0 + w₀'.ofLp 0)) = ρ ^ (k + 1) *
        ((x.ofLp 0 - x'.ofLp 0) + (u₀.ofLp 0 - u₀'.ofLp 0) + (w₀.ofLp 0 - w₀'.ofLp 0)) by
        rw [pow_succ]; ring, abs_mul, abs_of_pos (pow_pos hρ.1 _), norm_fin_one_eq_abs,
      norm_fin_one_eq_abs, norm_fin_one_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
      (pow_nonneg hρ.1.le _)

private lemma approxError_hypercubeReadout_eq_zero {ρ L lam : ℝ} {τ K : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hlam : 0 < lam) (b : Fin K → Bool)
    (useq : ℕ → Scal) {t : ℕ} (hτt : τ ≤ t) :
    approxError (scalarLinearDyn ρ) (hypercubeReadout L K b) (lowerBoundBasis ρ lam τ)
      (hypercubeMatrix ρ L lam τ K b) useq t = 0 := by
  have hzero_eq : ∀ (m : ℕ) (u_fin : Fin m → Scal),
      (iterStep (scalarLinearDyn ρ) m 0 u_fin 0).ofLp 0 =
        ∑ j : Fin m, ρ ^ (m - j.val) * (u_fin j).ofLp 0 := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro u_fin; rw [iterStep_castSucc]
      change ρ * ((iterStep (scalarLinearDyn ρ) m 0
        (fun i ↦ u_fin i.castSucc) 0).ofLp 0 + (u_fin (Fin.last m)).ofLp 0 + 0) = _
      rw [add_zero, ih (fun i ↦ u_fin i.castSucc), Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show m + 1 - i.castSucc.val = (m - i.val) + 1 by simp; omega, pow_succ]; ring
      · simp
  have hState : (iterStep (scalarLinearDyn ρ) τ 0 (fun j : Fin τ ↦ useq (t - τ + j.val)) 0).ofLp 0 =
      cleanStateWin ρ (inputWindow useq τ t) := by
    rw [hzero_eq, cleanStateWin]
    let rev : Fin τ ≃ Fin τ :=
      { toFun := fun k ↦ ⟨τ - 1 - k.val, by omega⟩, invFun := fun j ↦ ⟨τ - 1 - j.val, by omega⟩,
        left_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega),
        right_inv := fun j ↦ Fin.ext (by have := j.isLt; dsimp; omega) }
    rw [← rev.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_; have hk := k.isLt
    rw [show τ - (rev k).val = k.val + 1 by change τ - (τ - 1 - k.val) = k.val + 1; omega,
      show t - τ + (rev k).val = t - k.succ.val by
        change t - τ + (τ - 1 - k.val) = t - (k.val + 1); omega, inputWindow_ofLp]
  rw [approxError_def, sub_eq_zero, cleanOutput_apply]; refine WithLp.ofLp_injective 2 ?_; ext i
  rw [show (hypercubeReadout L K b _ (useq t)).ofLp i =
      (L / Real.sqrt K) * ((if b i then max (cleanStateWin ρ (inputWindow useq τ t)) 0
        else cleanStateWin ρ (inputWindow useq τ t)) + (useq t).ofLp 0) by
    simp [hypercubeReadout, hState], Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, hypercubeMatrix,
    Matrix.of_apply, ↓reduceIte, one_ne_zero, basisMap_ofLp, lowerBoundBasis, inputWindow_ofLp,
    Fin.val_zero, Nat.sub_zero]
  set X := cleanStateWin ρ (inputWindow useq τ t); set U0 := (useq t).ofLp 0
  have hρpow : ρ ^ τ ≠ 0 := (pow_pos hρ.1 τ).ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  cases b i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : (L / (Real.sqrt K * lam)) * (lam * (max X 0 + U0)) =
        (L / Real.sqrt K) * (max X 0 + U0) := by field_simp [hlam.ne']
    have h2 : (L * ρ ^ τ / (Real.sqrt 2 * Real.sqrt K * lam)) *
          ((Real.sqrt 2 * lam / ρ ^ τ) * min X 0) = (L / Real.sqrt K) * min X 0 := by
      field_simp [hlam.ne', hρpow, hsqrt2]
    rw [h1, h2, ← mul_add, show max X 0 + U0 + min X 0 = (max X 0 + min X 0) + U0 by ring,
      max_add_min, add_zero]
  · simp only [↓reduceIte, zero_mul, add_zero]; field_simp [hlam.ne']

private abbrev Atom (τ : ℕ) : Type := Bool × Fin (2 * τ + 1)
private abbrev LBSample (τ T : ℕ) : Type := (Fin T ⊕ Fin T) → Atom τ
private noncomputable abbrev lbMeasure (τ T : ℕ) : Measure (LBSample τ T) :=
  Measure.pi (fun _ ↦ unifMeasure (Atom τ))
private noncomputable def lbRad {τ : ℕ} (a : Atom τ) : Scal :=
  WithLp.toLp 2 (fun _ ↦ if a.1 then (1 : ℝ) else -1)
private def lbBern {τ : ℕ} (a : Atom τ) : ℝ := if a.2.val = 0 then 1 else 0
private noncomputable def lbInitState (τ T : ℕ) (σw : ℝ) : LBSample τ T → Scal :=
  fun _ ↦ WithLp.toLp 2 (fun _ ↦ Real.sqrt (Real.log 2) * σw)
private noncomputable def lbInput (τ T t : ℕ) (ω : LBSample τ T) : Scal :=
  if ht : t < T then lbRad (ω (Sum.inl ⟨t, ht⟩)) else 0
private def lbGate (τ T t : ℕ) (ω : LBSample τ T) : ℝ :=
  if ht : t < T then lbBern (ω (Sum.inr ⟨t, ht⟩)) else 0
private noncomputable def lbDisturbance (τ T : ℕ) (σw : ℝ) (t : ℕ) (ω : LBSample τ T) : Scal :=
  WithLp.toLp 2 (fun _ ↦ lbGate τ T t ω * (Real.sqrt (Real.log 2) * σw))

private lemma lbInput_eq_comp {τ T t : ℕ} (ht : t < T) :
    lbInput τ T t = lbRad ∘ fun ω : LBSample τ T ↦ ω (Sum.inl ⟨t, ht⟩) :=
  funext fun ω ↦ by simp [lbInput, ht]

private lemma lbGate_eq_comp {τ T t : ℕ} (ht : t < T) :
    lbGate τ T t = lbBern ∘ fun ω : LBSample τ T ↦ ω (Sum.inr ⟨t, ht⟩) :=
  funext fun ω ↦ by simp [lbGate, ht]

private lemma integral_lbMeasure_eq_zero_of_flip {τ T : ℕ}
    (e : (Fin T ⊕ Fin T) → Atom τ ≃ Atom τ) {q : LBSample τ T → ℝ}
    (hodd : ∀ ω, q (fun idx ↦ e idx (ω idx)) = -q ω) : ∫ ω, q ω ∂lbMeasure τ T = 0 := by
  have hm : (lbMeasure τ T).map (fun (ω : LBSample τ T) idx ↦ e idx (ω idx)) = lbMeasure τ T := by
    simpa [lbMeasure, funext fun idx ↦ unifMeasure_map_equiv (e idx) (measurable_of_finite _)]
      using Measure.pi_map_pi (μ := fun _ : Fin T ⊕ Fin T ↦ unifMeasure (Atom τ))
        (f := fun idx ↦ (e idx : Atom τ → Atom τ)) (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have h1 : ∫ ω, q (fun idx ↦ e idx (ω idx)) ∂lbMeasure τ T = ∫ ω, q ω ∂lbMeasure τ T := by
    conv_rhs => rw [← hm]
    exact (integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite q).aestronglyMeasurable).symm
  have h2 : ∫ ω, q (fun idx ↦ e idx (ω idx)) ∂lbMeasure τ T = -∫ ω, q ω ∂lbMeasure τ T := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ hodd)
  linarith

private lemma lb_inputs_and_basis {ρ lam : ℝ} {τ T : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hτ : 1 ≤ τ) :
    HasNormSubgaussianInputs (lbMeasure τ T) Set.univ (lbInput τ T) T 2 ∧
      IsExcitingBasis (lbMeasure τ T) Set.univ (lowerBoundBasis ρ lam τ) (lbInput τ T) T
        ((Real.sqrt 2 * lam / ρ ^ τ) * ((τ : ℝ) + 1)) lam := by
  set μ := lbMeasure τ T; set φ := lowerBoundBasis ρ lam τ
  have hρpow_pos : 0 < ρ ^ τ := pow_pos hρ.1 τ
  have hu_indep : iIndepFun (fun i : Fin T ↦ lbInput τ T i.val) μ :=
    (((iIndepFun_pi (X := fun _ (a : Atom τ) ↦ a) fun _ ↦ measurable_id.aemeasurable).precomp
      (g := fun i : Fin T ↦ Sum.inl i) Sum.inl_injective).comp (fun _ ↦ lbRad)
      (fun _ ↦ measurable_of_finite _)).congr
      fun i ↦ ae_of_all _ fun ω ↦ (congrFun (lbInput_eq_comp i.isLt) ω).symm
  have hInputs : HasNormSubgaussianInputs μ Set.univ (lbInput τ T) T 2 := by
    refine ⟨two_pos, fun _ _ ↦ measurable_of_finite _, fun _ _ _ ↦ Set.mem_univ _, hu_indep,
      fun t ht ↦ (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two
        (measurable_of_finite _).aestronglyMeasurable two_pos).mpr ⟨Integrable.of_finite, ?_⟩⟩
    have hexp4 : Real.exp ((1 : ℝ) / 4) ≤ 2 := by
      linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := (1 : ℝ) / 4) (by norm_num))).2]
    have hpt : ∀ ω : LBSample τ T, Real.exp (‖lbInput τ T t ω‖ ^ 2 / 2 ^ 2) ≤ 2 := fun ω ↦ by
      have hsq : ‖lbInput τ T t ω‖ ^ 2 = 1 := by
        rw [norm_fin_one_eq_abs, congrFun (lbInput_eq_comp ht) ω]
        simp only [Function.comp_apply, lbRad, sq_abs]; split_ifs <;> norm_num
      rw [hsq, show (1 : ℝ) / 2 ^ 2 = (1 : ℝ) / 4 by norm_num]; exact hexp4
    exact (integral_mono Integrable.of_finite (integrable_const 2) hpt).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hscale_ge : lam ≤ Real.sqrt 2 * lam / ρ ^ τ := by
    rw [le_div_iff₀ hρpow_pos]
    have hρle : ρ ^ τ ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
    have hs2 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hcoord_le : ∀ (w : Win τ) (j : Fin (τ + 1)), |(w.ofLp j).ofLp 0| ≤ ‖w‖ := fun w j ↦ by
    rw [← norm_fin_one_eq_abs]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖w.ofLp l‖) (Finset.mem_univ j)
  have hclean_lip : ∀ v v' : Win τ, |cleanStateWin ρ v - cleanStateWin ρ v'| ≤ (τ : ℝ) * ‖v - v'‖ :=
    fun v v' ↦ by
      rw [cleanStateWin, cleanStateWin, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hρ.1 _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hρ.1.le hρ.2.le)).trans
        (by simpa using hcoord_le (v - v') k.succ)
  have hφ_meas : ∀ i : Fin 2, Measurable (φ i) := fun i ↦ by
    have hcs : Measurable (cleanStateWin ρ (τ := τ)) := by
      unfold cleanStateWin
      exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          (PiLp.continuous_apply 2 (fun _ : Fin (τ + 1) ↦ Scal) k.succ)).measurable
    have hc0 : Measurable (fun v : Win τ ↦ (v.ofLp 0).ofLp 0) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (PiLp.continuous_apply 2 (fun _ : Fin (τ + 1) ↦ Scal) 0)).measurable
    fin_cases i <;> [exact measurable_const.mul ((hcs.max measurable_const).add hc0);
      exact measurable_const.mul (hcs.min measurable_const)]
  have hφ_lip : ∀ (i : Fin 2) (v v' : Win τ),
      |φ i v - φ i v'| ≤ ((Real.sqrt 2 * lam / ρ ^ τ) * ((τ : ℝ) + 1)) * ‖v - v'‖ := fun i v v' ↦ by
    fin_cases i
    · simp only [φ, lowerBoundBasis, Fin.zero_eta, Fin.isValue, ↓reduceIte, ← mul_sub]
      rw [abs_mul, abs_of_pos hlam]
      have h1 : |(max (cleanStateWin ρ v) 0 + (v.ofLp 0).ofLp 0) -
            (max (cleanStateWin ρ v') 0 + (v'.ofLp 0).ofLp 0)| ≤ ((τ : ℝ) + 1) * ‖v - v'‖ := by
        rw [show (max (cleanStateWin ρ v) 0 + (v.ofLp 0).ofLp 0) -
            (max (cleanStateWin ρ v') 0 + (v'.ofLp 0).ofLp 0) = (max (cleanStateWin ρ v) 0 -
            max (cleanStateWin ρ v') 0) + ((v - v').ofLp 0).ofLp 0 by simp; ring]
        linarith [abs_add_le (max (cleanStateWin ρ v) 0 - max (cleanStateWin ρ v') 0)
            (((v - v').ofLp 0).ofLp 0), (abs_max_sub_max_le_abs (cleanStateWin ρ v)
            (cleanStateWin ρ v') 0).trans (hclean_lip v v'), hcoord_le (v - v') 0]
      exact (mul_le_mul_of_nonneg_left h1 hlam.le).trans
        ((mul_le_mul_of_nonneg_right hscale_ge (by positivity)).trans_eq (by ring))
    · simp only [φ, lowerBoundBasis, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, ← mul_sub]
      rw [abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt 2 * lam / ρ ^ τ), min_zero_eq_neg_max,
        min_zero_eq_neg_max, show -max (-cleanStateWin ρ v) 0 - -max (-cleanStateWin ρ v') 0 =
        -(max (-cleanStateWin ρ v) 0 - max (-cleanStateWin ρ v') 0) by ring, abs_neg]
      have h2 := (abs_max_sub_max_le_abs (-cleanStateWin ρ v) (-cleanStateWin ρ v') 0).trans_eq
        (by rw [show -cleanStateWin ρ v - -cleanStateWin ρ v' =
          -(cleanStateWin ρ v - cleanStateWin ρ v') by ring, abs_neg])
      have hle_tau : (τ : ℝ) * ‖v - v'‖ ≤ ((τ : ℝ) + 1) * ‖v - v'‖ := by
        nlinarith [norm_nonneg (v - v')]
      exact (mul_le_mul_of_nonneg_left ((h2.trans (hclean_lip v v')).trans hle_tau)
        (by positivity)).trans_eq (by ring)
  let flipAtom : Atom τ ≃ Atom τ :=
    { toFun := fun a ↦ (!a.1, a.2), invFun := fun a ↦ (!a.1, a.2),
      left_inv := fun a ↦ by simp, right_inv := fun a ↦ by simp }
  let flipAt : (Fin T ⊕ Fin T) → (Fin T ⊕ Fin T) → Atom τ ≃ Atom τ :=
    fun idx₀ idx ↦ if idx = idx₀ then flipAtom else Equiv.refl _
  have hu_sq : ∀ (i : Fin T) (ω : LBSample τ T), ((lbInput τ T i.val ω).ofLp 0) ^ 2 = 1 :=
    fun i ω ↦ by
      simp only [congrFun (lbInput_eq_comp i.isLt) ω, Function.comp_apply, lbRad]
      split_ifs <;> norm_num
  have hu_prod : ∀ i j : Fin T,
      ∫ ω, (lbInput τ T i.val ω).ofLp 0 * (lbInput τ T j.val ω).ofLp 0 ∂μ =
        if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; simp_rw [← sq, hu_sq i]
      rw [integral_const, probReal_univ, one_smul]
    · simp only [hij, ↓reduceIte]
      refine integral_lbMeasure_eq_zero_of_flip (flipAt (Sum.inl i)) fun ω ↦ ?_
      have hne : (Sum.inl j : Fin T ⊕ Fin T) ≠ Sum.inl i := fun h ↦ hij (Sum.inl.inj h).symm
      simp only [congrFun (lbInput_eq_comp i.isLt), congrFun (lbInput_eq_comp j.isLt),
        Function.comp_apply, flipAt, ↓reduceIte, hne, Equiv.refl_apply, flipAtom, lbRad]
      cases b : (ω (Sum.inl i)).1 <;> cases (ω (Sum.inl j)).1 <;> simp [b]
  refine ⟨hInputs, ⟨by positivity, hlam, hφ_meas,
    fun i ↦ by fin_cases i <;> simp [φ, lowerBoundBasis, cleanStateWin],
    fun i v v' _ _ ↦ hφ_lip i v v', fun t ht ↦ ?_⟩⟩
  have ht_ge := (Finset.mem_Ico.mp ht).1; have ht_lt := (Finset.mem_Ico.mp ht).2
  let X_rv : LBSample τ T → ℝ := fun ω ↦ cleanStateWin ρ (inputWindow (fun s ↦ lbInput τ T s ω) τ t)
  let U0_rv : LBSample τ T → ℝ := fun ω ↦ (lbInput τ T t ω).ofLp 0
  have hX_eq : ∀ ω, X_rv ω =
      ∑ k : Fin τ, ρ ^ (k.val + 1) * (lbInput τ T (t - (k.val + 1)) ω).ofLp 0 :=
    fun ω ↦ by simp [X_rv, cleanStateWin, inputWindow_ofLp]
  have hX_sq_ge : ρ ^ (2 * τ) ≤ ∫ ω, (X_rv ω) ^ 2 ∂μ := by
    have hexp : (fun ω ↦ (X_rv ω) ^ 2) = fun ω ↦ ∑ k : Fin τ, ∑ l : Fin τ, ρ ^ (k.val + 1) *
        ρ ^ (l.val + 1) * ((lbInput τ T (t - (k.val + 1)) ω).ofLp 0 *
          (lbInput τ T (t - (l.val + 1)) ω).ofLp 0) := by
      ext ω; rw [hX_eq ω, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hexp, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    have hinner : ∀ k : Fin τ, ∫ ω, (∑ l : Fin τ, ρ ^ (k.val + 1) * ρ ^ (l.val + 1) *
        ((lbInput τ T (t - (k.val + 1)) ω).ofLp 0 *
          (lbInput τ T (t - (l.val + 1)) ω).ofLp 0)) ∂μ = (ρ ^ (k.val + 1)) ^ 2 := fun k ↦ by
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      have hterm : ∀ l : Fin τ, ∫ ω, ρ ^ (k.val + 1) * ρ ^ (l.val + 1) *
          ((lbInput τ T (t - (k.val + 1)) ω).ofLp 0 *
            (lbInput τ T (t - (l.val + 1)) ω).ofLp 0) ∂μ =
          if l = k then (ρ ^ (k.val + 1)) ^ 2 else 0 := fun l ↦ by
        have hk := k.isLt; have hl := l.isLt
        rw [integral_const_mul, hu_prod ⟨t - (k.val + 1), by omega⟩ ⟨t - (l.val + 1), by omega⟩]
        by_cases hlk : l = k
        · subst hlk; simp [sq]
        · have hne : (⟨t - (k.val + 1), by omega⟩ : Fin T) ≠ ⟨t - (l.val + 1), by omega⟩ :=
            fun h ↦ hlk (Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega))
          simp [hlk, hne]
      simp [hterm]
    simp_rw [hinner]; let k_last : Fin τ := ⟨τ - 1, by omega⟩
    rw [← show (ρ ^ (k_last.val + 1)) ^ 2 = ρ ^ (2 * τ) by
      simp [k_last, show τ - 1 + 1 = τ by omega, ← pow_mul, mul_comm]]
    exact Finset.single_le_sum (f := fun k : Fin τ ↦ (ρ ^ (k.val + 1)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k_last)
  have hMinSq : ∫ ω, (min (X_rv ω) 0) ^ 2 ∂μ = (1 / 2) * ∫ ω, (X_rv ω) ^ 2 ∂μ := by
    have hX_flip : ∀ ω, X_rv (fun idx ↦ flipAtom (ω idx)) = -X_rv ω := fun ω ↦ by
      rw [hX_eq, hX_eq, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := k.isLt; have htk : t - (k.val + 1) < T := by omega
      simp only [congrFun (lbInput_eq_comp htk), Function.comp_apply, lbRad, flipAtom]
      cases b : (ω (Sum.inl ⟨t - (k.val + 1), htk⟩)).1 <;> simp [b]
    have hSymm : ∫ ω, (min (X_rv ω) 0) ^ 2 ∂μ = ∫ ω, (max (X_rv ω) 0) ^ 2 ∂μ := by
      have hcomp := integral_lbMeasure_eq_zero_of_flip (τ := τ) (T := T) (fun _ ↦ flipAtom)
        (q := fun ω ↦ (min (X_rv ω) 0) ^ 2 - (max (X_rv ω) 0) ^ 2) fun ω ↦ by
          simp_rw [hX_flip ω, min_zero_eq_neg_max, neg_sq]; ring_nf
      rw [integral_sub Integrable.of_finite Integrable.of_finite] at hcomp; linarith
    have hint := congrArg (fun f ↦ ∫ ω, f ω ∂μ) (show (fun ω ↦ (X_rv ω) ^ 2) =
      fun ω ↦ (max (X_rv ω) 0) ^ 2 + (min (X_rv ω) 0) ^ 2 from funext fun ω ↦ by
        rcases le_total 0 (X_rv ω) with h | h <;> simp [h])
    dsimp only at hint; rw [integral_add Integrable.of_finite Integrable.of_finite, ← hSymm] at hint
    linarith
  have hIndepUX : ∀ g_real : ℝ → ℝ, ∫ ω, U0_rv ω * g_real (X_rv ω) ∂μ = 0 := fun g_real ↦
    integral_lbMeasure_eq_zero_of_flip (flipAt (Sum.inl ⟨t, ht_lt⟩)) fun ω ↦ by
      have hU : U0_rv (fun idx ↦ flipAt (Sum.inl ⟨t, ht_lt⟩) idx (ω idx)) = -U0_rv ω := by
        simp only [U0_rv, congrFun (lbInput_eq_comp ht_lt), Function.comp_apply, flipAt, ↓reduceIte,
          flipAtom, lbRad]; cases b : (ω (Sum.inl ⟨t, ht_lt⟩)).1 <;> simp [b]
      have hX : X_rv (fun idx ↦ flipAt (Sum.inl ⟨t, ht_lt⟩) idx (ω idx)) = X_rv ω := by
        rw [hX_eq, hX_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := k.isLt; have htk : t - (k.val + 1) < T := by omega
        have hne : (Sum.inl ⟨t - (k.val + 1), htk⟩ : Fin T ⊕ Fin T) ≠ Sum.inl ⟨t, ht_lt⟩ :=
          fun h ↦ by have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; omega
        simp [congrFun (lbInput_eq_comp htk), flipAt, hne]
      rw [hU, hX, neg_mul]
  let F : LBSample τ T → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ basisMap φ (inputWindow (fun s ↦ lbInput τ T s ω) τ t)
  have hF0 : ∀ ω, (F ω).ofLp 0 = lam * (max (X_rv ω) 0 + U0_rv ω) := fun ω ↦ by
    simp [F, φ, lowerBoundBasis, inputWindow_ofLp, X_rv, U0_rv]
  have hF1 : ∀ ω, (F ω).ofLp 1 = (Real.sqrt 2 * lam / ρ ^ τ) * min (X_rv ω) 0 := fun ω ↦ by
    simp [F, φ, lowerBoundBasis, X_rv]
  have hG01 : secondMomentMatrix μ F 0 1 = 0 := by
    rw [secondMomentMatrix_apply, show (fun ω ↦ (F ω).ofLp 0 * (F ω).ofLp 1) =
        fun ω ↦ (lam * (Real.sqrt 2 * lam / ρ ^ τ)) * (U0_rv ω * min (X_rv ω) 0) from
      funext fun ω ↦ by
        rw [hF0, hF1]; have ho : max (X_rv ω) 0 * min (X_rv ω) 0 = 0 := by
          rcases le_total 0 (X_rv ω) with h | h <;> simp [h]
        linear_combination (lam * (Real.sqrt 2 * lam / ρ ^ τ)) * ho,
      integral_const_mul, hIndepUX (fun z ↦ min z 0), mul_zero]
  have hG10 : secondMomentMatrix μ F 1 0 = 0 := by
    rw [secondMomentMatrix_apply]; simp_rw [mul_comm ((F _).ofLp 1) ((F _).ofLp 0)]
    exact (secondMomentMatrix_apply _ _ 0 1).symm.trans hG01
  have hG00 : lam ^ 2 ≤ secondMomentMatrix μ F 0 0 := by
    have hpt : (fun ω ↦ (F ω).ofLp 0 * (F ω).ofLp 0) =
        fun ω ↦ lam ^ 2 * ((max (X_rv ω) 0) ^ 2 + 1 + 2 * (U0_rv ω * max (X_rv ω) 0)) := by
      ext ω; rw [hF0]; have hu2 : (U0_rv ω) ^ 2 = 1 := hu_sq ⟨t, ht_lt⟩ ω
      linear_combination (lam ^ 2) * hu2
    rw [secondMomentMatrix_apply, hpt, integral_const_mul,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      hIndepUX (fun z ↦ max z 0), mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    nlinarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (max (X_rv ω) 0)]
  have hG11 : lam ^ 2 ≤ secondMomentMatrix μ F 1 1 := by
    have hpt : (fun ω ↦ (F ω).ofLp 1 * (F ω).ofLp 1) =
        fun ω ↦ (2 * lam ^ 2 / ρ ^ (2 * τ)) * (min (X_rv ω) 0) ^ 2 := by
      ext ω; rw [hF1]; calc ((Real.sqrt 2 * lam / ρ ^ τ) * min (X_rv ω) 0) * _ =
          (Real.sqrt 2 ^ 2 * lam ^ 2 / (ρ ^ τ) ^ 2) * (min (X_rv ω) 0) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt zero_le_two, ← pow_mul, mul_comm τ 2]
    rw [secondMomentMatrix_apply, hpt, integral_const_mul, hMinSq]
    calc lam ^ 2 = (2 * lam ^ 2 / ρ ^ (2 * τ)) * ((1 / 2) * ρ ^ (2 * τ)) := by
          field_simp [(pow_pos hρ.1 (2 * τ)).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX_sq_ge (by norm_num))
            (by have := pow_pos hρ.1 (2 * τ); positivity)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.conjTranspose_apply, star_trivial,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, sub_zero]
    · exact show secondMomentMatrix μ F 1 0 = secondMomentMatrix μ F 0 1 by rw [hG01, hG10]
    · exact show secondMomentMatrix μ F 0 1 = secondMomentMatrix μ F 1 0 by rw [hG01, hG10]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_ne_zero, zero_ne_one,
      ↓reduceIte, mul_one, mul_zero, sub_zero]
    change 0 ≤ x 0 * ((secondMomentMatrix μ F 0 0 - lam ^ 2) * x 0 +
        secondMomentMatrix μ F 0 1 * x 1) +
      x 1 * (secondMomentMatrix μ F 1 0 * x 0 + (secondMomentMatrix μ F 1 1 - lam ^ 2) * x 1)
    rw [hG01, hG10]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma lb_disturbances_and_attackProb {σw : ℝ} {τ T : ℕ} (hσw : 0 < σw) (hτ : 1 ≤ τ) :
    HasNormSubgaussianDisturbances (lbMeasure τ T) (lbInitState τ T σw) (lbInput τ T)
      (lbDisturbance τ T σw) T σw ∧
      HasBoundedAttackProb (lbMeasure τ T) (lbInitState τ T σw) (lbInput τ T)
        (lbDisturbance τ T σw) τ T (1 / (2 * (τ : ℝ) + 1)) ∧
      iIndepFun (fun i : Fin T ↦ lbGate τ T i.val) (lbMeasure τ T) ∧
      (∀ t < T, (∀ ω, lbGate τ T t ω = 0 ∨ lbGate τ T t ω = 1) ∧
        (lbMeasure τ T).real {ω | lbGate τ T t ω = 1} = 1 / (2 * (τ : ℝ) + 1)) := by
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set A : ℝ := Real.sqrt (Real.log 2) * σw; have hA_pos : 0 < A := by positivity
  have hexpA : Real.exp (A ^ 2 / σw ^ 2) = 2 := by
    rw [show A ^ 2 / σw ^ 2 = Real.log 2 by
      dsimp [A]
      rw [mul_pow, Real.sq_sqrt hlog2.le, mul_div_cancel_right₀ _ (sq_pos_of_pos hσw).ne'],
      Real.exp_log two_pos]
  have hx0_psi2 : MemOrliczPsi 2 (fun ω ↦ ‖lbInitState τ T σw ω‖) (lbMeasure τ T) ∧
      psiOrliczNorm 2 (fun ω ↦ ‖lbInitState τ T σw ω‖) (lbMeasure τ T) ≤ σw := by
    refine (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two
      (measurable_of_finite _).aestronglyMeasurable hσw).mpr ⟨Integrable.of_finite, ?_⟩
    simp_rw [show ∀ ω, Real.exp (‖lbInitState τ T σw ω‖ ^ 2 / σw ^ 2) = 2 from fun ω ↦ by
      rw [norm_fin_one_eq_abs]; simp [lbInitState, A, abs_of_pos hA_pos, hexpA]]
    rw [integral_const, probReal_univ, one_smul]
  have hDist : HasNormSubgaussianDisturbances (lbMeasure τ T) (lbInitState τ T σw) (lbInput τ T)
      (lbDisturbance τ T σw) T σw := by
    refine ⟨hσw, measurable_const, fun _ _ ↦ measurable_of_finite _, hx0_psi2, fun t _ ↦ ?_⟩
    have hm_le := ioSigmaAlgebra_le (x₀ := lbInitState τ T σw) (u := lbInput τ T)
      (w := lbDisturbance τ T σw) (t := t) measurable_const
      (fun _ _ ↦ measurable_of_finite _) (fun _ _ ↦ measurable_of_finite _)
    have hpt : ∀ ω, Real.exp (‖lbDisturbance τ T σw t ω‖ ^ 2 / σw ^ 2) ≤ 2 := fun ω ↦ by
      have hle : ‖lbDisturbance τ T σw t ω‖ ≤ A := by
        rw [norm_fin_one_eq_abs]; simp only [lbDisturbance, lbGate, lbBern]
        split_ifs <;> simp [A, abs_of_pos hA_pos, hA_pos.le]
      exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg σw))).trans_eq hexpA
    exact ⟨hm_le, hσw, (measurable_of_finite _).aestronglyMeasurable, Integrable.of_finite,
      (condExp_mono Integrable.of_finite (integrable_const 2) (ae_of_all _ hpt)).trans_eq
        (EventuallyEq.of_eq (condExp_const hm_le (2 : ℝ)))⟩
  let coord : (Fin T ⊕ Fin T) → LBSample τ T → Atom τ := fun idx ω ↦ ω idx
  have hcoord_meas : ∀ idx, Measurable (coord idx) := measurable_pi_apply
  have hcoord_indep : iIndepFun coord (lbMeasure τ T) :=
    iIndepFun_pi (X := fun _ (a : Atom τ) ↦ a) fun _ ↦ measurable_id.aemeasurable
  have hξ_indep : iIndepFun (fun i : Fin T ↦ lbGate τ T i.val) (lbMeasure τ T) :=
    ((hcoord_indep.precomp (g := fun i : Fin T ↦ Sum.inr i) Sum.inr_injective).comp
      (fun _ ↦ lbBern) (fun _ ↦ measurable_of_finite _)).congr
      fun i ↦ ae_of_all _ fun ω ↦ (congrFun (lbGate_eq_comp i.isLt) ω).symm
  have hξu : IndepFun (fun ω (i : Fin T) ↦ lbGate τ T i.val ω)
      (fun ω (i : Fin T) ↦ lbInput τ T i.val ω) (lbMeasure τ T) := by
    let S_ξ : Finset (Fin T ⊕ Fin T) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let S_u : Finset (Fin T ⊕ Fin T) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hfin := hcoord_indep.indepFun_finset S_ξ S_u
      (Finset.disjoint_left.mpr (by simp [S_ξ, S_u])) hcoord_meas
    let proj_ξ : (S_ξ → Atom τ) → Fin T → ℝ := fun q i ↦
      lbBern (q ⟨Sum.inr i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    let proj_u : (S_u → Atom τ) → Fin T → Scal := fun q i ↦
      lbRad (q ⟨Sum.inl i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    exact (hfin.comp (measurable_of_finite proj_ξ) (measurable_of_finite proj_u)).congr
      (ae_of_all _ fun ω ↦ funext fun i ↦ (congrFun (lbGate_eq_comp i.isLt) ω).symm)
      (ae_of_all _ fun ω ↦ funext fun i ↦ (congrFun (lbInput_eq_comp i.isLt) ω).symm)
  have hξ_bern : ∀ t < T, (∀ ω, lbGate τ T t ω = 0 ∨ lbGate τ T t ω = 1) ∧
      (lbMeasure τ T).real {ω | lbGate τ T t ω = 1} = 1 / (2 * (τ : ℝ) + 1) := fun t ht ↦ by
    refine ⟨fun ω ↦ by
      simp only [congrFun (lbGate_eq_comp ht) ω, Function.comp_apply, lbBern]
      split_ifs <;> simp, ?_⟩
    let E_atom : Set (Atom τ) := {a | a.2 = 0}
    have hset : {ω : LBSample τ T | lbGate τ T t ω = 1} =
        (fun ω : LBSample τ T ↦ ω (Sum.inr ⟨t, ht⟩)) ⁻¹' E_atom := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E_atom,
        congrFun (lbGate_eq_comp ht) ω, Function.comp_apply, lbBern, Fin.ext_iff, Fin.val_zero]
      split_ifs with h <;> simp [h]
    have hcard_E : (Finset.univ.filter (· ∈ E_atom)).card = 2 := by
      have hsub : (Finset.univ.filter (· ∈ E_atom)).card = (Finset.univ : Finset Bool).card :=
        Finset.card_bij (fun a _ ↦ a.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ ha₁ a₂ ha₂ h ↦ by
            simp only [Finset.mem_filter, Set.mem_ofPred_eq, E_atom] at ha₁ ha₂
            exact Prod.ext h (ha₁.2.trans ha₂.2.symm))
          (fun b _ ↦ ⟨(b, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [hsub, Finset.card_univ, Fintype.card_bool]
    rw [hset, pi_unifMeasure_eval_preimage, hcard_E]
    simp only [Atom, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [(show (2 * (τ : ℝ) + 1) ≠ 0 by positivity)]
  have hξ_io : ∀ t < T, Indep (MeasurableSpace.comap (lbGate τ T t) inferInstance)
      (ioSigmaAlgebra (lbInitState τ T σw) (lbInput τ T) (lbDisturbance τ T σw) t)
      (lbMeasure τ T) := fun t ht ↦ by
    let S_t : Finset (Fin T ⊕ Fin T) := {Sum.inr ⟨t, ht⟩}
    let S_hist : Finset (Fin T ⊕ Fin T) := (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      ((Finset.univ.filter (fun i : Fin T ↦ i.val < t)).map ⟨Sum.inr, Sum.inr_injective⟩)
    let hist : LBSample τ T → S_hist → Atom τ := fun ω idx ↦ coord idx.1 ω
    have hio_le : ioSigmaAlgebra (lbInitState τ T σw) (lbInput τ T) (lbDisturbance τ T σw) t ≤
        MeasurableSpace.comap hist inferInstance := by
      rw [ioSigmaAlgebra_def]
      refine sup_le (sup_le ?_ (iSup_le fun s ↦ ?_)) (iSup_le fun s ↦ ?_)
      · rw [show lbInitState τ T σw = (fun _ ↦ WithLp.toLp 2 (fun _ ↦ A)) ∘ hist from rfl,
          ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_const.comap_le
      · by_cases hst : s.val < T
        · have hmem : Sum.inl ⟨s.val, hst⟩ ∈ S_hist :=
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨s.val, hst⟩, Finset.mem_univ _, rfl⟩)
          rw [show lbInput τ T s.val = (fun q : S_hist → Atom τ ↦
                lbRad (q ⟨Sum.inl ⟨s.val, hst⟩, hmem⟩)) ∘ hist from lbInput_eq_comp hst,
              ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
        · rw [show lbInput τ T s.val = (fun _ ↦ 0) ∘ hist from
              funext fun _ ↦ by simp [lbInput, hst], ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono measurable_const.comap_le
      · have hsT : s.val < T := lt_trans s.isLt ht
        have hmem : Sum.inr ⟨s.val, hsT⟩ ∈ S_hist := Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨⟨s.val, hsT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩)
        rw [show lbDisturbance τ T σw s.val = (fun q : S_hist → Atom τ ↦
              WithLp.toLp 2 (fun _ ↦ lbBern (q ⟨Sum.inr ⟨s.val, hsT⟩, hmem⟩) * A)) ∘ hist from
            funext fun ω ↦ by simp [lbDisturbance, congrFun (lbGate_eq_comp hsT) ω, hist, coord, A],
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
    refine indep_of_indep_of_le_right ?_ hio_le; rw [← IndepFun_iff_Indep]
    have hfin := hcoord_indep.indepFun_finset S_t S_hist
      (Finset.disjoint_singleton_left.mpr (by simp [S_hist])) hcoord_meas
    let f_t : (S_t → Atom τ) → ℝ := fun q ↦
      lbBern (q ⟨Sum.inr ⟨t, ht⟩, Finset.mem_singleton_self _⟩)
    exact (hfin.comp (measurable_of_finite f_t) measurable_id).congr
      (ae_of_all _ fun ω ↦ (congrFun (lbGate_eq_comp ht) ω).symm) EventuallyEq.rfl
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  exact ⟨hDist, ⟨hτ, by positivity, one_div_lt_one_div_of_lt (by positivity) (by linarith),
    lbGate τ T, fun _ _ ↦ measurable_of_finite _, hξ_bern, hξ_indep, hξu, hξ_io,
    fun _ _ _ h0 ↦ by ext i; simp [lbDisturbance, h0]⟩, hξ_indep, hξ_bern⟩

private lemma lb_prob_rollout_nonneg_ge {ρ δ' σw : ℝ} {τ T : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hτ : 1 ≤ τ) (hT : 1 ≤ T) (hδ' : δ' ∈ Set.Ioc 0 1)
    (hσw : lowerBoundSigmaThreshold ρ τ T δ' ≤ σw) :
    1 - δ' ≤ (lbMeasure τ T).real
      {ω | ∀ t < T, 0 ≤ (disturbedRollout (scalarLinearDyn ρ) (lbInitState τ T σw ω)
        (fun s ↦ lbInput τ T s ω) (fun s ↦ lbDisturbance τ T σw s ω) t).ofLp 0} := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hroll : ∀ (z₀ : Scal) (u w : ℕ → Scal), (∀ i, -1 ≤ (u i).ofLp 0) → (∀ i, 0 ≤ (w i).ofLp 0) →
      ∀ k : ℕ, ρ ^ k * z₀.ofLp 0 - 1 / (1 - ρ) ≤
        (disturbedRollout (scalarLinearDyn ρ) z₀ u w k).ofLp 0 := fun z₀ u w hu hw k ↦ by
    have hshift : ∀ m : ℕ, ρ ^ m * (z₀.ofLp 0 + ρ / (1 - ρ)) ≤
        (disturbedRollout (scalarLinearDyn ρ) z₀ u w m).ofLp 0 + ρ / (1 - ρ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [disturbedRollout_succ]; simp only [scalarLinearDyn]
        have hid : -ρ + ρ / (1 - ρ) = ρ * (ρ / (1 - ρ)) := by field_simp [h1ρ.ne']; ring
        have h1 : (disturbedRollout (scalarLinearDyn ρ) z₀ u w m).ofLp 0 - 1 ≤
            (disturbedRollout (scalarLinearDyn ρ) z₀ u w m).ofLp 0 + (u m).ofLp 0 +
              (w m).ofLp 0 := by linarith [hu m, hw m]
        calc ρ ^ (m + 1) * (z₀.ofLp 0 + ρ / (1 - ρ)) = ρ * (ρ ^ m * (z₀.ofLp 0 + ρ / (1 - ρ))) := by
              rw [pow_succ']; ring
          _ ≤ ρ * ((disturbedRollout (scalarLinearDyn ρ) z₀ u w m).ofLp 0 + ρ / (1 - ρ)) :=
              mul_le_mul_of_nonneg_left ih hρ.1.le
          _ = ρ * ((disturbedRollout (scalarLinearDyn ρ) z₀ u w m).ofLp 0 - 1) + ρ / (1 - ρ) := by
              linear_combination -hid
          _ ≤ ρ * ((disturbedRollout (scalarLinearDyn ρ) z₀ u w m).ofLp 0 +
                (u m).ofLp 0 + (w m).ofLp 0) + ρ / (1 - ρ) := by
              linarith [mul_le_mul_of_nonneg_left h1 hρ.1.le]
    have := hshift k
    have hpos : 0 ≤ ρ ^ k * (ρ / (1 - ρ)) :=
      mul_nonneg (pow_nonneg hρ.1.le k) (div_nonneg hρ.1.le h1ρ.le)
    have hfrac : ρ / (1 - ρ) ≤ 1 / (1 - ρ) := div_le_div_of_nonneg_right hρ.2.le h1ρ.le
    linarith
  have hσw_pos : 0 < σw := (lowerBoundSigmaThreshold_pos hρ τ T δ').trans_le hσw
  obtain ⟨_, _, hξ_indep, hξ_bern⟩ := lb_disturbances_and_attackProb (T := T) hσw_pos hτ
  set l : ℕ := Nat.floor ((2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / δ')) + 1
  set A : ℝ := Real.sqrt (Real.log 2) * σw
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hA_ge : 2 * (1 / (1 - ρ)) * (1 / ρ) ^ l ≤ A := by
    have hmul := mul_le_mul_of_nonneg_left hσw (Real.sqrt_nonneg (Real.log 2))
    rw [lowerBoundSigmaThreshold_def] at hmul
    calc 2 * (1 / (1 - ρ)) * (1 / ρ) ^ l = Real.sqrt (Real.log 2) *
          ((2 / Real.sqrt (Real.log 2)) * (1 / (1 - ρ)) * (1 / ρ) ^ l) := by
            field_simp [(Real.sqrt_pos.mpr hlog2).ne']
      _ ≤ A := hmul
  refine (prob_maxAttackFreeRun_lt_nat_ge hτ hT hδ' (fun _ _ ↦ measurable_of_finite _)
    hξ_bern hξ_indep).trans (measureReal_mono (fun ω hlt_l ↦ ?_) (measure_ne_top _ _))
  have hu_lo : ∀ s, -1 ≤ (lbInput τ T s ω).ofLp 0 := fun s ↦ by
    simp only [lbInput, lbRad]; split_ifs <;> norm_num
  have hw_lo : ∀ s, 0 ≤ (lbDisturbance τ T σw s ω).ofLp 0 := fun s ↦ by
    simp only [lbDisturbance, lbGate, lbBern]; split_ifs <;> positivity
  have hρl_A : 2 * (1 / (1 - ρ)) ≤ ρ ^ l * A := by
    calc 2 * (1 / (1 - ρ)) = ρ ^ l * (2 * (1 / (1 - ρ)) * (1 / ρ) ^ l) := by
          rw [_root_.one_div_pow]; field_simp [(pow_pos hρ.1 l).ne']
      _ ≤ ρ ^ l * A := mul_le_mul_of_nonneg_left hA_ge (pow_nonneg hρ.1.le l)
  have hStrong : ∀ t ≤ T, 1 / (1 - ρ) ≤ (disturbedRollout (scalarLinearDyn ρ) (lbInitState τ T σw ω)
      (fun s ↦ lbInput τ T s ω) (fun s ↦ lbDisturbance τ T σw s ω) t).ofLp 0 := fun t ↦ by
    induction t using Nat.strong_induction_on with | ind t ih =>
    intro htT; by_cases htl : t < l
    · have hbase := hroll (lbInitState τ T σw ω) (fun s ↦ lbInput τ T s ω)
        (fun s ↦ lbDisturbance τ T σw s ω) hu_lo hw_lo t
      have hprod := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hρ.1.le hρ.2.le (by omega) : ρ ^ l ≤ ρ ^ t) (by positivity : 0 ≤ A)
      change ρ ^ t * A - 1 / (1 - ρ) ≤ _ at hbase; linarith
    · have hnotRun := maxAttackFreeRun_lt_iff.mp hlt_l
      rw [hasAttackFreeRun_def] at hnotRun; push Not at hnotRun
      obtain ⟨j, hj_lt, hj_ne⟩ := hnotRun (t - l) (by omega); set s := t - l + j
      have hxs_ge := ih s (by omega) (by omega)
      have hgate1 : lbGate τ T s ω = 1 := ((hξ_bern s (by omega)).1 ω).resolve_left hj_ne
      have hxs1 : ρ * A ≤ (disturbedRollout (scalarLinearDyn ρ) (lbInitState τ T σw ω)
            (fun m ↦ lbInput τ T m ω) (fun m ↦ lbDisturbance τ T σw m ω) (s + 1)).ofLp 0 := by
        rw [disturbedRollout_succ]
        have hws : (lbDisturbance τ T σw s ω).ofLp 0 = A := by simp [lbDisturbance, hgate1, A]
        change ρ * ((disturbedRollout (scalarLinearDyn ρ) (lbInitState τ T σw ω)
          (fun m ↦ lbInput τ T m ω) (fun m ↦ lbDisturbance τ T σw m ω) s).ofLp 0 +
          (lbInput τ T s ω).ofLp 0 + (lbDisturbance τ T σw s ω).ofLp 0) ≥ _
        rw [hws]; have h1_le : 1 ≤ 1 / (1 - ρ) := (one_le_div h1ρ).mpr (by linarith [hρ.1])
        exact mul_le_mul_of_nonneg_left (by linarith [hu_lo s]) hρ.1.le
      set k := t - (s + 1)
      have htail := hroll (disturbedRollout (scalarLinearDyn ρ) (lbInitState τ T σw ω)
          (fun m ↦ lbInput τ T m ω) (fun m ↦ lbDisturbance τ T σw m ω) (s + 1))
        (fun i ↦ lbInput τ T (s + 1 + i) ω) (fun i ↦ lbDisturbance τ T σw (s + 1 + i) ω)
        (fun _ ↦ hu_lo _) (fun _ ↦ hw_lo _) k
      rw [← disturbedRollout_add, ← show t = (s + 1) + k by omega] at htail
      have hle_kl : k + 1 ≤ l := by omega
      have hprod : ρ ^ l * A ≤ ρ ^ k * (ρ * A) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ.1.le hρ.2.le hle_kl)
          (by positivity)).trans_eq (by rw [pow_succ]; ring)
      have hmul_xs1 := mul_le_mul_of_nonneg_left hxs1 (pow_nonneg hρ.1.le k)
      change ρ ^ k * (ρ * A) ≤ ρ ^ k * _ at hmul_xs1; linarith
  exact fun t ht ↦ le_trans (by positivity) (hStrong t ht.le)

/-- Scalar two-point Le Cam indistinguishability lower bound (`r = 1`, `M = 2`): under all five
standing system, basis, input, disturbance, and attack-probability assumptions with zero
approximation error, two `L`-Lipschitz readouts `g₁` and `g₂` have parameter Frobenius separation
at least `(1 / √5) * (ρ ^ τ * L / lam)` while generating identical disturbed output trajectories
across `0 ≤ t < T` with probability at least `1 - δ`. -/
theorem exists_scalar_two_point_lower_bound {ρ L lam δ σw : ℝ} {τ T : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hL : 0 < L) (hlam : 0 < lam) (hτ : 1 ≤ τ)
    (hδ : δ ∈ Set.Ioc 0 1) (hT : max 2 (τ + 1) ≤ T) (hσw : lowerBoundSigmaThreshold ρ τ T δ ≤ σw) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u w : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (φ : Fin 2 → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin 1)) → ℝ) (Lφ : ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g₁ g₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (G₁ G₂ : Matrix (Fin 1) (Fin 2) ℝ),
      IsContractiveIOModel Set.univ f g₁ 1 L ρ ∧ IsContractiveIOModel Set.univ f g₂ 1 L ρ ∧
      IsExcitingBasis μ Set.univ φ u T Lφ lam ∧
      HasDirSubgaussianInputs μ Set.univ u T 2 ∧ HasNormSubgaussianInputs μ Set.univ u T 2 ∧
      HasDirSubgaussianDisturbances μ x₀ u w T σw ∧
      HasNormSubgaussianDisturbances μ x₀ u w T σw ∧
      HasBoundedAttackProb μ x₀ u w τ T (1 / (2 * (τ : ℝ) + 1)) ∧
      (∀ t, τ ≤ t → ∀ ω, approxError f g₁ φ G₁ (fun s ↦ u s ω) t = 0) ∧
      (∀ t, τ ≤ t → ∀ ω, approxError f g₂ φ G₂ (fun s ↦ u s ω) t = 0) ∧
      (1 / Real.sqrt 5) * (ρ ^ τ * L / lam) ≤ ‖G₁ - G₂‖ ∧
      1 - δ ≤ μ.real {ω | ∀ t < T,
        disturbedOutput f g₁ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t =
          disturbedOutput f g₂ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t} ∧
      (∀ (est : (Fin T → EuclideanSpace ℝ (Fin 1)) →
            (Fin T → EuclideanSpace ℝ (Fin 1)) → Matrix (Fin 1) (Fin 2) ℝ) (ω : Ω),
        (∀ t < T, disturbedOutput f g₁ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t =
          disturbedOutput f g₂ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t) →
        (1 / (2 * Real.sqrt 5)) * (ρ ^ τ * L / lam) ≤
          max ‖est (fun t ↦ disturbedOutput f g₁ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t.val)
                (fun t ↦ u t.val ω) - G₁‖
              ‖est (fun t ↦ disturbedOutput f g₂ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t.val)
                (fun t ↦ u t.val ω) - G₂‖) := by
  have hσw_pos : 0 < σw := (lowerBoundSigmaThreshold_pos hρ τ T δ).trans_le hσw
  obtain ⟨hInNorm, hBasis⟩ := lb_inputs_and_basis (T := T) hρ hlam hτ
  obtain ⟨hDistNorm, hAtt, _, _⟩ := lb_disturbances_and_attackProb (T := T) hσw_pos hτ
  let b₁ : Fin 1 → Bool := fun _ ↦ false; let b₂ : Fin 1 → Bool := fun _ ↦ true
  let g₁ := hypercubeReadout L 1 b₁; let g₂ := hypercubeReadout L 1 b₂
  let G₁ := hypercubeMatrix ρ L lam τ 1 b₁; let G₂ := hypercubeMatrix ρ L lam τ 1 b₂
  have hSep : (1 / Real.sqrt 5) * (ρ ^ τ * L / lam) ≤ ‖G₁ - G₂‖ := by
    have hsq : ‖G₁ - G₂‖ ^ 2 = ((1 / Real.sqrt 2) * (ρ ^ τ * L / lam)) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum]; simp [G₁, G₂, hypercubeMatrix, b₁, b₂, Fin.sum_univ_two]; ring
    have h1 : ‖G₁ - G₂‖ = (1 / Real.sqrt 2) * (ρ ^ τ * L / lam) := by
      have : 0 ≤ (1 / Real.sqrt 2) * (ρ ^ τ * L / lam) := by have := pow_pos hρ.1 τ; positivity
      nlinarith [norm_nonneg (G₁ - G₂)]
    have := pow_pos hρ.1 τ; rw [h1]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr two_pos) (Real.sqrt_le_sqrt (by norm_num)))
      (by positivity)
  have hIndist : 1 - δ ≤ (lbMeasure τ T).real {ω | ∀ t < T,
      disturbedOutput (scalarLinearDyn ρ) g₁ (lbInitState τ T σw ω) (fun s ↦ lbInput τ T s ω)
        (fun s ↦ lbDisturbance τ T σw s ω) t =
        disturbedOutput (scalarLinearDyn ρ) g₂ (lbInitState τ T σw ω) (fun s ↦ lbInput τ T s ω)
          (fun s ↦ lbDisturbance τ T σw s ω) t} := by
    refine (lb_prob_rollout_nonneg_ge hρ hτ (by omega) hδ hσw).trans
      (measureReal_mono (fun ω hω t ht ↦ ?_) (measure_ne_top _ _))
    rw [disturbedOutput_apply, disturbedOutput_apply]; refine WithLp.ofLp_injective 2 ?_
    ext i; simp [g₁, g₂, hypercubeReadout, b₁, b₂, max_eq_left (hω t ht)]
  refine ⟨LBSample τ T, inferInstance, lbMeasure τ T, inferInstance, lbInitState τ T σw,
    lbInput τ T, lbDisturbance τ T σw, lowerBoundBasis ρ lam τ,
    (Real.sqrt 2 * lam / ρ ^ τ) * ((τ : ℝ) + 1), scalarLinearDyn ρ, g₁, g₂, G₁, G₂,
    isContractiveIOModel_hypercubeReadout hρ hL le_rfl b₁,
    isContractiveIOModel_hypercubeReadout hρ hL le_rfl b₂,
    hBasis, hInNorm.to_hasDirSubgaussianInputs, hInNorm, hDistNorm.to_hasDirSubgaussianDisturbances,
    hDistNorm, hAtt, fun t hτt ω ↦ approxError_hypercubeReadout_eq_zero hρ hlam b₁ _ hτt,
    fun t hτt ω ↦ approxError_hypercubeReadout_eq_zero hρ hlam b₂ _ hτt, hSep, hIndist,
    fun est ω heq ↦ ?_⟩
  have hy_eq : (fun t : Fin T ↦ disturbedOutput (scalarLinearDyn ρ) g₁ (lbInitState τ T σw ω)
        (fun s ↦ lbInput τ T s ω) (fun s ↦ lbDisturbance τ T σw s ω) t.val) =
      fun t : Fin T ↦ disturbedOutput (scalarLinearDyn ρ) g₂ (lbInitState τ T σw ω)
        (fun s ↦ lbInput τ T s ω) (fun s ↦ lbDisturbance τ T σw s ω) t.val :=
    funext fun t ↦ heq t.val t.isLt
  set M_hat := est (fun t : Fin T ↦ disturbedOutput (scalarLinearDyn ρ) g₁ (lbInitState τ T σw ω)
    (fun s ↦ lbInput τ T s ω) (fun s ↦ lbDisturbance τ T σw s ω) t.val)
    (fun t ↦ lbInput τ T t.val ω)
  rw [← hy_eq]
  have htri : ‖G₁ - G₂‖ ≤ ‖M_hat - G₁‖ + ‖M_hat - G₂‖ :=
    (congrArg norm (by abel : G₁ - G₂ = -(M_hat - G₁) + (M_hat - G₂))).trans_le
      ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
  linarith [le_max_left ‖M_hat - G₁‖ ‖M_hat - G₂‖, le_max_right ‖M_hat - G₁‖ ‖M_hat - G₂‖,
    show (1 / (2 * Real.sqrt 5)) * (ρ ^ τ * L / lam) =
      ((1 / Real.sqrt 5) * (ρ ^ τ * L / lam)) / 2 by ring]

private lemma hypercube_hamming_good_card_ge {K : ℕ} (hK : 1 ≤ K) (c : Fin K → Bool) :
    (1 - 4 / (K : ℝ)) * (2 : ℝ) ^ K ≤
      ((Finset.univ.filter (fun b : Fin K → Bool ↦
        (K : ℝ) / 4 ≤ ∑ i : Fin K, if b i ≠ c i then (1 : ℝ) else 0)).card : ℝ) := by
  let Z : Fin K → (Fin K → Bool) → ℝ := fun i b ↦ (if b i ≠ c i then (1 : ℝ) else -1) / 2
  have hZ_sum : ∀ b : Fin K → Bool, (∑ i : Fin K, if b i ≠ c i then (1 : ℝ) else 0) -
      (K : ℝ) / 2 = ∑ i : Fin K, Z i b := fun b ↦ by
    rw [show (K : ℝ) / 2 = ∑ _ : Fin K, (1 / 2 : ℝ) by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Z]; split_ifs <;> ring
  have hZ_ortho : ∀ i j : Fin K,
      ∑ b : Fin K → Bool, Z i b * Z j b = if i = j then (2 : ℝ) ^ K / 4 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      simp_rw [show ∀ b : Fin K → Bool, Z i b * Z i b = 1 / 4 from
        fun b ↦ by simp only [Z]; split_ifs <;> norm_num, Finset.sum_const, Finset.card_univ]
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
    · simp only [hij, ↓reduceIte]
      let flip_i : (Fin K → Bool) ≃ (Fin K → Bool) :=
        { toFun := fun b ↦ Function.update b i (!b i), invFun := fun b ↦ Function.update b i (!b i),
          left_inv := fun b ↦ by ext l; by_cases h : l = i <;> simp [h],
          right_inv := fun b ↦ by ext l; by_cases h : l = i <;> simp [h] }
      have hneg : ∑ b : Fin K → Bool, Z i (flip_i b) * Z j (flip_i b) =
          -(∑ b : Fin K → Bool, Z i b * Z j b) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        have h1 : Z i (flip_i b) = -Z i b := by
          simp only [Z, flip_i, Equiv.coe_fn_mk, Function.update_self]
          cases b i <;> cases c i <;> norm_num
        rw [h1, show Z j (flip_i b) = Z j b by
            simp [Z, flip_i, Function.update_of_ne (Ne.symm hij)], neg_mul]
      linarith [flip_i.sum_comp (fun b ↦ Z i b * Z j b)]
  have hVar : ∑ b : Fin K → Bool, ((∑ i : Fin K, if b i ≠ c i then (1 : ℝ) else 0) -
      (K : ℝ) / 2) ^ 2 = (K : ℝ) * (2 : ℝ) ^ K / 4 := by
    simp_rw [hZ_sum, sq, Finset.sum_mul]
    have hswap : ∑ b : Fin K → Bool, ∑ i : Fin K, (Z i b * ∑ j : Fin K, Z j b) =
        ∑ i : Fin K, ∑ j : Fin K, ∑ b : Fin K → Bool, Z i b * Z j b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]; simp_rw [hZ_ortho]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  let pBad : (Fin K → Bool) → Prop :=
    fun b ↦ (K : ℝ) / 4 ≤ ∑ i : Fin K, if b i ≠ c i then 1 else 0
  have hBad_le : ((Finset.univ.filter (fun b ↦ ¬ pBad b)).card : ℝ) * ((K : ℝ) ^ 2 / 16) ≤
      (K : ℝ) * (2 : ℝ) ^ K / 4 :=
    calc ((Finset.univ.filter (fun b ↦ ¬ pBad b)).card : ℝ) * ((K : ℝ) ^ 2 / 16)
        = ∑ _ ∈ Finset.univ.filter (fun b ↦ ¬ pBad b), ((K : ℝ) ^ 2 / 16) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b ↦ ¬ pBad b),
            ((∑ i : Fin K, if b i ≠ c i then (1 : ℝ) else 0) - (K : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum fun b hb ↦ by
            have hlt := not_le.mp (Finset.mem_filter.mp hb).2
            calc (K : ℝ) ^ 2 / 16 = ((K : ℝ) / 4) ^ 2 := by ring
              _ ≤ ((K : ℝ) / 2 - ∑ i : Fin K, if b i ≠ c i then (1 : ℝ) else 0) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (by linarith) 2
              _ = _ := by ring
      _ ≤ ∑ b : Fin K → Bool,
            ((∑ i : Fin K, if b i ≠ c i then (1 : ℝ) else 0) - (K : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ = (K : ℝ) * (2 : ℝ) ^ K / 4 := hVar
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hBad_card : ((Finset.univ.filter (fun b ↦ ¬ pBad b)).card : ℝ) ≤
      (4 / (K : ℝ)) * (2 : ℝ) ^ K := by rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]; nlinarith
  have hPart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K → Bool)))
    (p := pBad)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hPart
  have hPartR : ((Finset.univ.filter pBad).card : ℝ) +
      ((Finset.univ.filter (fun b ↦ ¬ pBad b)).card : ℝ) = (2 : ℝ) ^ K := by exact_mod_cast hPart
  linarith

/-- Full `1 - δ` minimax lower bound: for any `0 < ρ < 1`, `L > 0`, `lam > 0`, `τ ≥ 1`,
`δ ∈ (0, 1]`, `T ≥ max 2 (τ + 1)`, and `σw ≥ lowerBoundSigmaThreshold ρ τ T (δ / 2)`, there exist
an output dimension `r ≥ 1`, probability space `(Ω, μ)`, initial state `x₀`, Rademacher inputs `u`,
`Bernoulli(1 / (2 * τ + 1))`-gated disturbances `w`, exciting basis `φ`, and linear dynamics `f`
satisfying all standing input, basis, disturbance, and attack-rate hypotheses such that for
**every** estimator `est`, some `L`-Lipschitz readout `g` with zero approximation error against `G`
suffers Frobenius error at least `(1 / (4 * √5)) * (ρ ^ τ * L / lam)` with probability at least
`1 - δ`. -/
theorem exists_minimax_lower_bound {ρ L lam δ σw : ℝ} {τ T : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hL : 0 < L) (hlam : 0 < lam) (hτ : 1 ≤ τ)
    (hδ : δ ∈ Set.Ioc 0 1) (hT : max 2 (τ + 1) ≤ T)
    (hσw : lowerBoundSigmaThreshold ρ τ T (δ / 2) ≤ σw) :
    ∃ (r : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u w : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (φ : Fin 2 → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin 1)) → ℝ) (Lφ : ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      1 ≤ r ∧ IsExcitingBasis μ Set.univ φ u T Lφ lam ∧
      HasDirSubgaussianInputs μ Set.univ u T 2 ∧ HasNormSubgaussianInputs μ Set.univ u T 2 ∧
      HasDirSubgaussianDisturbances μ x₀ u w T σw ∧
      HasNormSubgaussianDisturbances μ x₀ u w T σw ∧
      HasBoundedAttackProb μ x₀ u w τ T (1 / (2 * (τ : ℝ) + 1)) ∧
      ∀ est : (Fin T → EuclideanSpace ℝ (Fin r)) → (Fin T → EuclideanSpace ℝ (Fin 1)) →
          Matrix (Fin r) (Fin 2) ℝ,
        ∃ (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin r))
          (G : Matrix (Fin r) (Fin 2) ℝ), IsContractiveIOModel Set.univ f g 1 L ρ ∧
          (∀ t, τ ≤ t → ∀ ω, approxError f g φ G (fun s ↦ u s ω) t = 0) ∧
          1 - δ ≤ μ.real {ω | (1 / (4 * Real.sqrt 5)) * (ρ ^ τ * L / lam) ≤
            ‖est (fun t : Fin T ↦ disturbedOutput f g (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t.val)
              (fun t : Fin T ↦ u t.val ω) - G‖} := by
  have hδ_half : δ / 2 ∈ Set.Ioc 0 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hσw_pos : 0 < σw := (lowerBoundSigmaThreshold_pos hρ τ T (δ / 2)).trans_le hσw
  obtain ⟨hInNorm, hBasis⟩ := lb_inputs_and_basis (T := T) hρ hlam hτ
  obtain ⟨hDistNorm, hAtt, _, _⟩ := lb_disturbances_and_attackProb (T := T) hσw_pos hτ
  set K : ℕ := max 1 (Nat.ceil (8 / δ)); have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have h4K : 4 / (K : ℝ) ≤ δ / 2 := by
    have h8K : 8 / δ ≤ (K : ℝ) := (Nat.le_ceil (8 / δ)).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rw [div_le_iff₀ hK_pos]
    have hmul := mul_le_mul_of_nonneg_left h8K (by linarith [hδ.1] : 0 ≤ δ / 2)
    have h8 : (δ / 2) * (8 / δ) = 4 := by field_simp [hδ.1.ne']; ring
    linarith
  refine ⟨K, LBSample τ T, inferInstance, lbMeasure τ T, inferInstance,
    lbInitState τ T σw, lbInput τ T, lbDisturbance τ T σw, lowerBoundBasis ρ lam τ,
    (Real.sqrt 2 * lam / ρ ^ τ) * ((τ : ℝ) + 1), scalarLinearDyn ρ, hK1,
    hBasis, hInNorm.to_hasDirSubgaussianInputs, hInNorm, hDistNorm.to_hasDirSubgaussianDisturbances,
    hDistNorm, hAtt, fun est ↦ ?_⟩
  let E_good : Set (LBSample τ T) := {ω | ∀ t < T, 0 ≤ (disturbedRollout (scalarLinearDyn ρ)
    (lbInitState τ T σw ω) (fun s ↦ lbInput τ T s ω) (fun s ↦ lbDisturbance τ T σw s ω) t).ofLp 0}
  have hProbGood : 1 - δ / 2 ≤ (lbMeasure τ T).real E_good :=
    lb_prob_rollout_nonneg_ge hρ hτ (by omega) hδ_half hσw
  let b0 : Fin K → Bool := fun _ ↦ false
  let M_hat : LBSample τ T → Matrix (Fin K) (Fin 2) ℝ := fun ω ↦
    est (fun t ↦ disturbedOutput (scalarLinearDyn ρ) (hypercubeReadout L K b0)
      (lbInitState τ T σw ω) (fun s ↦ lbInput τ T s ω) (fun s ↦ lbDisturbance τ T σw s ω) t.val)
      (fun t ↦ lbInput τ T t.val ω)
  set Δ : ℝ := L * ρ ^ τ / (Real.sqrt 2 * Real.sqrt K * lam)
  let c_choice : LBSample τ T → Fin K → Bool := fun ω i ↦ decide (M_hat ω i 1 < Δ / 2)
  let A_set : (Fin K → Bool) → Set (LBSample τ T) := fun b ↦
    {ω | ω ∈ E_good ∧ (K : ℝ) / 4 ≤ ∑ i : Fin K, if b i ≠ c_choice ω i then (1 : ℝ) else 0}
  have hSumProb : (2 : ℝ) ^ K * (1 - δ) ≤ ∑ b : Fin K → Bool, (lbMeasure τ T).real (A_set b) := by
    simp_rw [show ∀ b, (lbMeasure τ T).real (A_set b) = ∫ ω, (A_set b).indicator 1 ω ∂lbMeasure τ T
      from fun b ↦ (integral_indicator_one (Set.toFinite _).measurableSet).symm]
    rw [← integral_finsetSum (μ := lbMeasure τ T) Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have hpt : ∀ ω : LBSample τ T, (1 - δ / 2) * (2 : ℝ) ^ K * E_good.indicator 1 ω ≤
          ∑ b : Fin K → Bool, (A_set b).indicator (1 : LBSample τ T → ℝ) ω := fun ω ↦ by
      by_cases hω : ω ∈ E_good
      · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        have hsum_card : (∑ b : Fin K → Bool, (A_set b).indicator (1 : LBSample τ T → ℝ) ω) =
            ((Finset.univ.filter (fun b : Fin K → Bool ↦
              (K : ℝ) / 4 ≤ ∑ i : Fin K, if b i ≠ c_choice ω i then (1 : ℝ) else 0)).card : ℝ) := by
          simp_rw [Set.indicator_apply, Pi.one_apply]; rw [Finset.sum_boole]
          congr 2; ext b; simp [A_set, hω]
        rw [hsum_card]; exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
          (hypercube_hamming_good_card_ge hK1 (c_choice ω))
      · rw [Set.indicator_of_notMem hω, mul_zero]
        exact Finset.sum_nonneg fun b _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hint_lo := integral_mono (μ := lbMeasure τ T) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_const_mul, integral_indicator_one (Set.toFinite E_good).measurableSet] at hint_lo
    have hcoeff_nn : 0 ≤ (1 - δ / 2) * (2 : ℝ) ^ K :=
      mul_nonneg (by linarith [hδ.2]) (pow_nonneg (by norm_num) K)
    calc (2 : ℝ) ^ K * (1 - δ) ≤ (2 : ℝ) ^ K * ((1 - δ / 2) * (1 - δ / 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg δ]) (by positivity)
      _ = (1 - δ / 2) * (2 : ℝ) ^ K * (1 - δ / 2) := by ring
      _ ≤ (1 - δ / 2) * (2 : ℝ) ^ K * (lbMeasure τ T).real E_good :=
          mul_le_mul_of_nonneg_left hProbGood hcoeff_nn
      _ ≤ _ := hint_lo
  have hExistsB : ∃ b : Fin K → Bool, 1 - δ ≤ (lbMeasure τ T).real (A_set b) := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ hlt b
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul] at hsum_lt; push_cast at hsum_lt; linarith
  obtain ⟨b, hb_prob⟩ := hExistsB
  refine ⟨hypercubeReadout L K b, hypercubeMatrix ρ L lam τ K b,
    isContractiveIOModel_hypercubeReadout hρ hL hK1 b,
    fun t hτt ω ↦ approxError_hypercubeReadout_eq_zero hρ hlam b _ hτt,
    hb_prob.trans (measureReal_mono (fun ω ⟨hω_good, hω_ham⟩ ↦ ?_) (measure_ne_top _ _))⟩
  have hy_eq : (fun t : Fin T ↦ disturbedOutput (scalarLinearDyn ρ) (hypercubeReadout L K b)
        (lbInitState τ T σw ω) (fun s ↦ lbInput τ T s ω) (fun s ↦ lbDisturbance τ T σw s ω) t.val) =
      fun t : Fin T ↦ disturbedOutput (scalarLinearDyn ρ) (hypercubeReadout L K b0)
        (lbInitState τ T σw ω) (fun s ↦ lbInput τ T s ω)
        (fun s ↦ lbDisturbance τ T σw s ω) t.val := by
    ext t : 1; rw [disturbedOutput_apply, disturbedOutput_apply]; refine WithLp.ofLp_injective 2 ?_
    ext i; simp only [hypercubeReadout, b0, Bool.false_eq_true, ↓reduceIte]
    cases b i <;> simp [max_eq_left (hω_good t.val t.isLt)]
  rw [Set.mem_ofPred_eq, hy_eq]
  change (1 / (4 * Real.sqrt 5)) * (ρ ^ τ * L / lam) ≤ ‖M_hat ω - hypercubeMatrix ρ L lam τ K b‖
  have hΔ_pos : 0 < Δ := by have := pow_pos hρ.1 τ; positivity
  have hrow_sq : ∀ i : Fin K, (if b i ≠ c_choice ω i then (1 : ℝ) else 0) * (Δ / 2) ^ 2 ≤
      (M_hat ω i 1 - hypercubeMatrix ρ L lam τ K b i 1) ^ 2 := fun i ↦ by
    by_cases hne : b i ≠ c_choice ω i
    · rw [ite_eq_left hne, one_mul]
      simp only [hypercubeMatrix, Matrix.of_apply, one_ne_zero, ↓reduceIte]
      by_cases hlt : M_hat ω i 1 < Δ / 2
      · have hc : c_choice ω i = true := decide_eq_true hlt
        have hbi : b i = false := by cases hb : b i <;> simp_all
        simp only [hbi, Bool.false_eq_true, ↓reduceIte]; nlinarith
      · have hc : c_choice ω i = false := decide_eq_false hlt
        have hbi : b i = true := by cases hb : b i <;> simp_all
        simp only [hbi, ↓reduceIte, sub_zero]; nlinarith [not_lt.mp hlt]
    · rw [ite_eq_right hne, zero_mul]; exact sq_nonneg _
  have hFrobSq : (ρ ^ τ * L / lam) ^ 2 / 80 ≤ ‖M_hat ω - hypercubeMatrix ρ L lam τ K b‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum]
    have hsum1 : ∑ i : Fin K, (M_hat ω i 1 - hypercubeMatrix ρ L lam τ K b i 1) ^ 2 ≤
        ∑ i : Fin K, ∑ j : Fin 2, (M_hat ω i j - hypercubeMatrix ρ L lam τ K b i j) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [Fin.sum_univ_two]
        linarith [sq_nonneg (M_hat ω i 0 - hypercubeMatrix ρ L lam τ K b i 0)]
    have hsum2 : ((K : ℝ) / 4) * (Δ / 2) ^ 2 ≤
        ∑ i : Fin K, (M_hat ω i 1 - hypercubeMatrix ρ L lam τ K b i 1) ^ 2 :=
      calc ((K : ℝ) / 4) * (Δ / 2) ^ 2 ≤
            (∑ i : Fin K, if b i ≠ c_choice ω i then (1 : ℝ) else 0) * (Δ / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hω_ham (sq_nonneg _)
        _ = ∑ i : Fin K, (if b i ≠ c_choice ω i then (1 : ℝ) else 0) * (Δ / 2) ^ 2 :=
            Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hrow_sq i
    have halg : ((K : ℝ) / 4) * (Δ / 2) ^ 2 = (ρ ^ τ * L / lam) ^ 2 / 32 := by
      dsimp only [Δ]; rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt hK_pos.le]; field_simp [hK_pos.ne', hlam.ne']; ring
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)).trans
      (halg.symm.le.trans (hsum2.trans hsum1))
  have hlhs_sq :
      ((1 / (4 * Real.sqrt 5)) * (ρ ^ τ * L / lam)) ^ 2 = (ρ ^ τ * L / lam) ^ 2 / 80 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring
  have hlhs_nonneg : 0 ≤ (1 / (4 * Real.sqrt 5)) * (ρ ^ τ * L / lam) := by
    have := pow_pos hρ.1 τ; positivity
  nlinarith [norm_nonneg (M_hat ω - hypercubeMatrix ρ L lam τ K b)]

/-- Smooth-exponent corollary of `exists_minimax_lower_bound` under the explicit scaling hypothesis
`(3 / (1 - ρ)) * (1 / ρ) ^ (4 * τ * log (2 * T / δ)) ≤ σw`. -/
theorem exists_minimax_lower_bound_of_rpow {ρ L lam δ σw : ℝ} {τ T : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hL : 0 < L) (hlam : 0 < lam) (hτ : 1 ≤ τ)
    (hδ : δ ∈ Set.Ioc 0 1) (hT : max 2 (τ + 1) ≤ T)
    (hσw : (3 / (1 - ρ)) * (1 / ρ) ^ (4 * (τ : ℝ) * Real.log (2 * (T : ℝ) / δ)) ≤ σw) :
    ∃ (r : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u w : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (φ : Fin 2 → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin 1)) → ℝ) (Lφ : ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      1 ≤ r ∧ IsExcitingBasis μ Set.univ φ u T Lφ lam ∧
      HasDirSubgaussianInputs μ Set.univ u T 2 ∧ HasNormSubgaussianInputs μ Set.univ u T 2 ∧
      HasDirSubgaussianDisturbances μ x₀ u w T σw ∧
      HasNormSubgaussianDisturbances μ x₀ u w T σw ∧
      HasBoundedAttackProb μ x₀ u w τ T (1 / (2 * (τ : ℝ) + 1)) ∧
      ∀ est : (Fin T → EuclideanSpace ℝ (Fin r)) → (Fin T → EuclideanSpace ℝ (Fin 1)) →
          Matrix (Fin r) (Fin 2) ℝ,
        ∃ (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin r))
          (G : Matrix (Fin r) (Fin 2) ℝ), IsContractiveIOModel Set.univ f g 1 L ρ ∧
          (∀ t, τ ≤ t → ∀ ω, approxError f g φ G (fun s ↦ u s ω) t = 0) ∧
          1 - δ ≤ μ.real {ω | (1 / (4 * Real.sqrt 5)) * (ρ ^ τ * L / lam) ≤
            ‖est (fun t : Fin T ↦ disturbedOutput f g (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t.val)
              (fun t : Fin T ↦ u t.val ω) - G‖} :=
  exists_minimax_lower_bound hρ hL hlam hτ hδ hT
    ((lowerBoundSigmaThreshold_half_le_rpow hρ hτ (le_trans (le_max_left 2 _) hT) hδ).trans hσw)

/-- Asymptotic `Theorem 3.5` minimax lower bound with exact `Ω(τ log (T / δ))` exponent inside
`(1 / ρ) ^ (...)` (for fixed `ρ ∈ (0, 1)`, without external `3 / (1 - ρ)` or `2 *` factors). -/
theorem exists_minimax_lower_bound_bigO {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    ∃ C_σ > 0, ∃ c_err > 0,
      ∀ {L lam δ σw : ℝ} {τ T : ℕ},
        0 < L → 0 < lam → 1 ≤ τ → δ ∈ Set.Ioc 0 1 → max 2 (τ + 1) ≤ T →
        (1 / ρ) ^ (C_σ * (τ : ℝ) * Real.log ((T : ℝ) / δ)) ≤ σw →
        ∃ (r : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u w : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
          (φ : Fin 2 → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin 1)) → ℝ) (Lφ : ℝ)
          (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
            EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
          1 ≤ r ∧ IsExcitingBasis μ Set.univ φ u T Lφ lam ∧
          HasDirSubgaussianInputs μ Set.univ u T 2 ∧ HasNormSubgaussianInputs μ Set.univ u T 2 ∧
          HasDirSubgaussianDisturbances μ x₀ u w T σw ∧
          HasNormSubgaussianDisturbances μ x₀ u w T σw ∧
          HasBoundedAttackProb μ x₀ u w τ T (1 / (2 * (τ : ℝ) + 1)) ∧
          ∀ est : (Fin T → EuclideanSpace ℝ (Fin r)) → (Fin T → EuclideanSpace ℝ (Fin 1)) →
              Matrix (Fin r) (Fin 2) ℝ,
            ∃ (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin r))
              (G : Matrix (Fin r) (Fin 2) ℝ), IsContractiveIOModel Set.univ f g 1 L ρ ∧
              (∀ t, τ ≤ t → ∀ ω, approxError f g φ G (fun s ↦ u s ω) t = 0) ∧
              1 - δ ≤ μ.real {ω | c_err * (ρ ^ τ * L / lam) ≤
                ‖est (fun t : Fin T ↦
                    disturbedOutput f g (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) t.val)
                  (fun t : Fin T ↦ u t.val ω) - G‖} := by
  have hρ0 : 0 < ρ := hρ.1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hinv_gt1 : 1 < 1 / ρ := (one_lt_div hρ0).mpr hρ.2
  have hlog_inv : 0 < Real.log (1 / ρ) := Real.log_pos hinv_gt1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpref_gt1 : 1 < 3 / (1 - ρ) := (one_lt_div h1ρ).mpr (by linarith only [hρ.1])
  have hlog_pref : 0 < Real.log (3 / (1 - ρ)) := Real.log_pos hpref_gt1
  let c_pref : ℝ := Real.log (3 / (1 - ρ)) / (Real.log (1 / ρ) * Real.log 2)
  have hc_pref_pos : 0 < c_pref := div_pos hlog_pref (mul_pos hlog_inv hlog2)
  refine ⟨8 + c_pref, by linarith only [hc_pref_pos], 1 / (4 * Real.sqrt 5), by positivity, ?_⟩
  intro L lam δ σw τ T hL hlam hτ hδ hT hσw
  have hT2 : 2 ≤ T := le_trans (le_max_left 2 _) hT
  have hTδ_ge2 : (2 : ℝ) ≤ (T : ℝ) / δ := by
    rw [le_div_iff₀ hδ.1]; nlinarith only [hδ.2, show (2 : ℝ) ≤ (T : ℝ) from by exact_mod_cast hT2]
  have hlog_ge : Real.log 2 ≤ Real.log ((T : ℝ) / δ) := Real.log_le_log two_pos hTδ_ge2
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hlog2T : Real.log (2 * (T : ℝ) / δ) ≤ 2 * Real.log ((T : ℝ) / δ) := by
    rw [show 2 * (T : ℝ) / δ = 2 * ((T : ℝ) / δ) by ring,
      Real.log_mul two_ne_zero (div_ne_zero (by positivity) hδ.1.ne')]
    linarith only [hlog_ge]
  have hpref_le : 3 / (1 - ρ) ≤ (1 / ρ) ^ (c_pref * (τ : ℝ) * Real.log ((T : ℝ) / δ)) := by
    rw [Real.rpow_def_of_pos (div_pos one_pos hρ0),
      ← Real.exp_log (by positivity : 0 < 3 / (1 - ρ))]
    refine Real.exp_le_exp.mpr ?_
    have hmul_eq : Real.log (3 / (1 - ρ)) = (c_pref * Real.log 2) * Real.log (1 / ρ) := by
      dsimp [c_pref]; field_simp [hlog_inv.ne', hlog2.ne']
    have hle1 : Real.log 2 ≤ (τ : ℝ) * Real.log ((T : ℝ) / δ) :=
      hlog_ge.trans (le_mul_of_one_le_left (hlog2.le.trans hlog_ge) hτ1)
    rw [hmul_eq, show (c_pref * Real.log 2) * Real.log (1 / ρ) =
        (c_pref * Real.log (1 / ρ)) * Real.log 2 by ring,
      show Real.log (1 / ρ) * (c_pref * (τ : ℝ) * Real.log ((T : ℝ) / δ)) =
        (c_pref * Real.log (1 / ρ)) * ((τ : ℝ) * Real.log ((T : ℝ) / δ)) by ring]
    exact mul_le_mul_of_nonneg_left hle1 (mul_nonneg hc_pref_pos.le hlog_inv.le)
  have hpow_le : (1 / ρ) ^ (4 * (τ : ℝ) * Real.log (2 * (T : ℝ) / δ)) ≤
      (1 / ρ) ^ (8 * (τ : ℝ) * Real.log ((T : ℝ) / δ)) :=
    Real.rpow_le_rpow_of_exponent_le hinv_gt1.le (by nlinarith only [hlog2T, hτ1])
  have hrpow : (3 / (1 - ρ)) * (1 / ρ) ^ (4 * (τ : ℝ) * Real.log (2 * (T : ℝ) / δ)) ≤ σw := by
    calc (3 / (1 - ρ)) * (1 / ρ) ^ (4 * (τ : ℝ) * Real.log (2 * (T : ℝ) / δ))
        ≤ (1 / ρ) ^ (c_pref * (τ : ℝ) * Real.log ((T : ℝ) / δ)) *
            (1 / ρ) ^ (8 * (τ : ℝ) * Real.log ((T : ℝ) / δ)) :=
          mul_le_mul hpref_le hpow_le (by positivity) (by positivity)
      _ = (1 / ρ) ^ ((8 + c_pref) * (τ : ℝ) * Real.log ((T : ℝ) / δ)) := by
          rw [← Real.rpow_add (div_pos one_pos hρ0)]
          congr 1; ring
      _ ≤ σw := hσw
  exact exists_minimax_lower_bound_of_rpow hρ hL hlam hτ hδ hT hrpow

end MinimaxLowerBound

end Papers.arxiv_2505_11688

end
