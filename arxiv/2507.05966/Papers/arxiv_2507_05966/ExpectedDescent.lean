module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_05966.StochasticTrajectories

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2507_05966.DeterministicLemmas
import Papers.arxiv_2507_05966.MomentumTracking

/-!
# One-Step Expected Descent Inequality for Uncorrected Adam (`arXiv:2507.05966v1`)

Pathwise and one-step expected descent inequalities for Adam without bias correction under
generalized $(L_0, L_1, q)$-smoothness, together with a nontrivial stochastic trajectory witness
(`arXiv:2507.05966v1`, Appendix B.3, Eqs. (40)–(43)).

## Main declarations

- `Papers.arxiv_2507_05966.expected_descent_step_le`
- `Papers.arxiv_2507_05966.exists_stochastic_descent_and_momentum_witness`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`,
Appendix B.3, lines 834–890, Eqs. (40)–(43)).

## Implementation notes

- **Step-size factor at `Adam_simple_proof.tex:875`**: Eq. (42) (line 875) writes `γ² R d` before
  Eq. (43) (line 883) restores `γ² R² d`; `expected_descent_step_le` carries
  `cfg.lr ^ 2 * adamRatioBound cfg ^ 2 * d`.
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

private lemma rpow_le_one_sub_add_mul {a q : ℝ} (ha : 0 ≤ a) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    a ^ q ≤ (1 - q) + q * a := by
  simpa only [Real.one_rpow, one_mul, mul_one] using
    Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hq1) hq0 zero_le_one ha
      (sub_add_cancel 1 q)

/-! ### One-step expected descent inequality -/

section ExpectedDescent

private lemma pathwise_descent_step_le {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (t : ℕ) (ω : Ω) (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1)
    (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2)
    (hε : 0 ≤ cfg.eps) (hF : IsGeneralizedPowerSmooth L₀ L₁ q F) :
    F (adamIterate cfg x₀ g (t + 1) ω) ≤
      F (adamIterate cfg x₀ g t ω) -
        cfg.lr * (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
          |gradient F (adamIterate cfg x₀ g t ω) j|) +
        2 * cfg.lr * adamRatioBound cfg * Real.sqrt d *
          ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ +
        (cfg.lr ^ 2 * adamRatioBound cfg ^ 2 * d *
          (effectiveSmoothness L₀ L₁ q +
            q * L₁ * ‖gradient F (adamIterate cfg x₀ g t ω)‖)) / 2 := by
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin d), x = adamIterate cfg x₀ g t ω := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : EuclideanSpace ℝ (Fin d), x' = adamIterate cfg x₀ g (t + 1) ω :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : EuclideanSpace ℝ (Fin d), m = adamFirstMoment cfg x₀ g t ω := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin d → ℝ, u = adamIterateRatio cfg x₀ g t ω := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = adamRatioBound cfg := ⟨_, rfl⟩
  rw [← hx, ← hx', ← hm, ← hu, ← hR]
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hR_nn : 0 ≤ R := hR ▸ (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le
  have hdesc := descent_ineq_of_grad_lip_at hF.differentiable hF.continuous_gradient
    hF.nonneg_left hF.nonneg_right hF.exponent_nonneg (hF.norm_gradient_sub_le x) (y := x')
  have hcoord_ip : ∀ j : Fin d, (x' j - x j) * gradient F x j ≤
      -(cfg.lr * (u j * |gradient F x j|)) + 2 * cfg.lr * R * |m j - gradient F x j| := fun j ↦ by
    have hsplit : (x' j - x j) * gradient F x j = -(cfg.lr * (u j * |gradient F x j|)) +
        cfg.lr * u j * (gradient F x j * (Real.sign (gradient F x j) - Real.sign (m j))) := by
      rw [show x' j - x j = -cfg.lr * (u j * Real.sign (m j)) from by
        rw [hx', hx, hm, hu]; exact adamIterate_sub_eq cfg x₀ g t ω j]
      rcases lt_trichotomy (gradient F x j) 0 with hz | hz | hz
      · rw [Real.sign_of_neg hz, abs_of_neg hz]; ring
      · rw [hz, Real.sign_zero, abs_zero]; ring
      · rw [Real.sign_of_pos hz, abs_of_pos hz]; ring
    have hu_nn : 0 ≤ u j := hu ▸ adamIterateRatio_nonneg cfg x₀ g t ω j hε
    have hu_le : u j ≤ R := by
      rw [hu, hR]; exact adamIterateRatio_le cfg x₀ g t ω j hβ₁ hβ₂0 hβ₂1 hβ hε
    have herr : cfg.lr * u j * (gradient F x j * (Real.sign (gradient F x j) - Real.sign (m j))) ≤
        2 * cfg.lr * R * |m j - gradient F x j| :=
      (mul_le_mul_of_nonneg_left (mul_sign_sub_sign_le (m j) (gradient F x j))
        (mul_nonneg hlr hu_nn)).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu_le hlr) (mul_nonneg zero_le_two (abs_nonneg _))).trans_eq
          (by ring))
    linarith
  have hip : ⟪gradient F x, x' - x⟫_ℝ ≤ -(cfg.lr * (∑ j : Fin d, u j * |gradient F x j|)) +
      2 * cfg.lr * R * Real.sqrt d * ‖m - gradient F x‖ := by
    rw [show ⟪gradient F x, x' - x⟫_ℝ = ∑ j : Fin d, (x' j - x j) * gradient F x j from by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]]
    calc ∑ j : Fin d, (x' j - x j) * gradient F x j
        ≤ ∑ j : Fin d, (-(cfg.lr * (u j * |gradient F x j|)) +
            2 * cfg.lr * R * |m j - gradient F x j|) := Finset.sum_le_sum fun j _ ↦ hcoord_ip j
      _ = -(cfg.lr * (∑ j : Fin d, u j * |gradient F x j|)) +
            2 * cfg.lr * R * EuclideanSpace.l1Norm (m - gradient F x) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            EuclideanSpace.l1Norm_def]; simp_rw [PiLp.sub_apply]
      _ ≤ -(cfg.lr * (∑ j : Fin d, u j * |gradient F x j|)) +
            2 * cfg.lr * R * Real.sqrt d * ‖m - gradient F x‖ :=
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (by simpa only [Fintype.card_fin] using
              EuclideanSpace.l1Norm_le_sqrt_card_mul_norm (m - gradient F x))
            (mul_nonneg (mul_nonneg zero_le_two hlr) hR_nn))).trans_eq (by ring)
  have hquad : ((L₀ + L₁ * ‖gradient F x‖ ^ q) / 2) * ‖x' - x‖ ^ 2 ≤
      (cfg.lr ^ 2 * R ^ 2 * d * (effectiveSmoothness L₀ L₁ q + q * L₁ * ‖gradient F x‖)) / 2 := by
    have hstep : ‖x' - x‖ ^ 2 ≤ cfg.lr ^ 2 * R ^ 2 * d := by
      have hnorm : ‖x' - x‖ ≤ cfg.lr * R * Real.sqrt d := by
        rw [hx', hx, hR]; exact adamIterate_sub_norm_le cfg x₀ g t ω hlr hβ₁ hβ₂0 hβ₂1 hβ hε
      have hsq : ‖x' - x‖ ^ 2 ≤ (cfg.lr * R * Real.sqrt d) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x' - x)]) hnorm
      rwa [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
    have hrpow := rpow_le_one_sub_add_mul (norm_nonneg (gradient F x))
      hF.exponent_nonneg hF.exponent_le_one
    have hs_le : L₀ + L₁ * ‖gradient F x‖ ^ q ≤
        effectiveSmoothness L₀ L₁ q + q * L₁ * ‖gradient F x‖ := by
      rw [effectiveSmoothness_apply]; nlinarith [hF.nonneg_right]
    exact ((mul_le_mul_of_nonneg_left hstep (div_nonneg (add_nonneg hF.nonneg_left
      (mul_nonneg hF.nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))) zero_le_two)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs_le zero_le_two)
        (by positivity))).trans_eq (by ring)
  linarith

/-- One-step expected descent inequality (Eq. (43) of Peng et al., line 883):
under generalized $(L_0, L_1, q)$-smoothness, expected objective value at step `t + 1` is bounded
by the expected value at step `t` minus the sign-descent progress term plus the momentum tracking
error and quadratic smoothness terms. -/
theorem expected_descent_step_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {cfg : AdamParams} {x₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {L₀ L₁ q : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (t : ℕ) (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2)
    (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps)
    (hF : IsGeneralizedPowerSmooth L₀ L₁ q F) (hg : ∀ k : ℕ, Integrable (g k) ℙ) :
    ∫ ω, F (adamIterate cfg x₀ g (t + 1) ω) ∂ℙ ≤
      ∫ ω, F (adamIterate cfg x₀ g t ω) ∂ℙ -
        cfg.lr * ∫ ω, (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
          |gradient F (adamIterate cfg x₀ g t ω) j|) ∂ℙ +
        2 * cfg.lr * adamRatioBound cfg * Real.sqrt d *
          ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ +
        (cfg.lr ^ 2 * adamRatioBound cfg ^ 2 * d *
          (effectiveSmoothness L₀ L₁ q +
            q * L₁ * ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂ℙ)) / 2 := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hR_nn : 0 ≤ adamRatioBound cfg := (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le
  have hg_ae : ∀ k : ℕ, AEMeasurable (g k) ℙ := fun k ↦ (hg k).aestronglyMeasurable.aemeasurable
  have hF_succ_int := hF.integrable_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae (t + 1)
  have hF_t_int := hF.integrable_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae t
  have hgrad_t_int : Integrable (fun ω ↦ gradient F (adamIterate cfg x₀ g t ω)) ℙ :=
    (hF.memLp_gradient_adamIterate cfg x₀ g hlr hβ₁ hβ₂0 hβ₂1 hβ hε hg_ae t 1).integrable le_rfl
  have herr_int : Integrable (fun ω ↦
      ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖) ℙ :=
    ((integrable_adamFirstMoment cfg x₀ g hg t).sub hgrad_t_int).norm
  have hprog_int : Integrable (fun ω ↦ ∑ j : Fin d,
      adamIterateRatio cfg x₀ g t ω j * |gradient F (adamIterate cfg x₀ g t ω) j|) ℙ := by
    obtain ⟨C, hC⟩ := norm_bound_on_adamBall cfg x₀ g t hlr hβ₁ hβ₂0 hβ₂1 hβ hε
      (gradient F) hF.continuous_gradient
    refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.of_bound
      ((aemeasurable_adamIterateRatio cfg x₀ g hg_ae t j).mul
        (continuous_abs.measurable.comp_aemeasurable
          ((EuclideanSpace.proj j).continuous.measurable.comp_aemeasurable
            hgrad_t_int.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable
      (adamRatioBound cfg * max C 0) (ae_of_all ℙ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (adamIterateRatio_nonneg cfg x₀ g t ω j hε), abs_abs]
        exact mul_le_mul (adamIterateRatio_le cfg x₀ g t ω j hβ₁ hβ₂0 hβ₂1 hβ hε)
          ((PiLp.norm_apply_le _ j).trans ((hC ω).trans (le_max_left C 0)))
          (abs_nonneg _) hR_nn)
  have hquad_int : Integrable (fun ω ↦ (cfg.lr ^ 2 * adamRatioBound cfg ^ 2 * d *
      (effectiveSmoothness L₀ L₁ q + q * L₁ * ‖gradient F (adamIterate cfg x₀ g t ω)‖)) / 2) ℙ :=
    (((integrable_const _).add (hgrad_t_int.norm.const_mul _)).const_mul _).div_const 2
  have hR_int : Integrable (fun ω ↦
      (F (adamIterate cfg x₀ g t ω) - cfg.lr * (∑ j : Fin d, adamIterateRatio cfg x₀ g t ω j *
          |gradient F (adamIterate cfg x₀ g t ω) j|) +
        2 * cfg.lr * adamRatioBound cfg * Real.sqrt d *
          ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖) +
        (cfg.lr ^ 2 * adamRatioBound cfg ^ 2 * d * (effectiveSmoothness L₀ L₁ q +
          q * L₁ * ‖gradient F (adamIterate cfg x₀ g t ω)‖)) / 2) ℙ :=
    ((hF_t_int.sub (hprog_int.const_mul cfg.lr)).add (herr_int.const_mul _)).add hquad_int
  have hmono := integral_mono hF_succ_int hR_int fun ω ↦
    pathwise_descent_step_le cfg x₀ g t ω hlr hβ₁ hβ₂0 hβ₂1 hβ hε hF
  rw [integral_add
      (f := fun ω ↦ F (adamIterate cfg x₀ g t ω) - cfg.lr * (∑ j : Fin d,
        adamIterateRatio cfg x₀ g t ω j * |gradient F (adamIterate cfg x₀ g t ω) j|) +
        2 * cfg.lr * adamRatioBound cfg * Real.sqrt d *
          ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖)
      (g := fun ω ↦ (cfg.lr ^ 2 * adamRatioBound cfg ^ 2 * d *
        (effectiveSmoothness L₀ L₁ q + q * L₁ * ‖gradient F (adamIterate cfg x₀ g t ω)‖)) / 2)
      ((hF_t_int.sub (hprog_int.const_mul cfg.lr)).add (herr_int.const_mul _)) hquad_int,
    integral_add
      (f := fun ω ↦ F (adamIterate cfg x₀ g t ω) - cfg.lr * ∑ j : Fin d,
        adamIterateRatio cfg x₀ g t ω j * |gradient F (adamIterate cfg x₀ g t ω) j|)
      (g := fun ω ↦ 2 * cfg.lr * adamRatioBound cfg * Real.sqrt d *
        ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖)
      (hF_t_int.sub (hprog_int.const_mul cfg.lr)) (herr_int.const_mul _),
    integral_sub hF_t_int (hprog_int.const_mul cfg.lr), integral_const_mul cfg.lr,
    integral_const_mul (2 * cfg.lr * adamRatioBound cfg * Real.sqrt d), integral_div,
    integral_const_mul, integral_add (integrable_const _) (hgrad_t_int.norm.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  exact hmono

end ExpectedDescent

/-! ### Concrete non-vacuity witness on a nontrivial stochastic trajectory -/

section NonVacuityWitness

private noncomputable def stochCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_stochCoinMeasure : IsProbabilityMeasure stochCoinMeasure where
  measure_univ := by
    simp only [stochCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_stochCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂stochCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [stochCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private noncomputable def stochCoinFiltration (m : MeasurableSpace Bool) (hm : m = ⊤) :
    Filtration ℕ m where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' i := by subst hm; cases i <;> simp

private lemma gradient_half_norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • (fderivInnerCLM ℝ (id x, id x) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x := by
    ext v; simp [real_inner_comm v x]; ring
  rw [hclm] at h1; dsimp only [id_eq] at h1
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * inner ℝ y y) =
      fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 from funext fun y ↦ by rw [real_inner_self_eq_norm_sq]] at h1
  simpa [LinearIsometryEquiv.symm_apply_apply] using h1.hasGradientAt.gradient

private noncomputable def witnessAdamCfg : AdamParams where
  lr := 1 / 4; beta1 := 1 / 2; beta2 := 3 / 4; eps := 1 / 4

@[simp] private lemma witnessAdamCfg_lr : witnessAdamCfg.lr = 1 / 4 := rfl
@[simp] private lemma witnessAdamCfg_beta1 : witnessAdamCfg.beta1 = 1 / 2 := rfl
@[simp] private lemma witnessAdamCfg_beta2 : witnessAdamCfg.beta2 = 3 / 4 := rfl
@[simp] private lemma witnessAdamCfg_eps : witnessAdamCfg.eps = 1 / 4 := rfl

private noncomputable def witnessStateSeq : ℕ → Bool → AdamState (Fin 2)
  | 0, _ => AdamState.init (WithLp.ofLp !₂[-1, -1])
  | 1, true => adamUncorrectedStep witnessAdamCfg (witnessStateSeq 0 true) !₂[-(1 / 2), -(1 / 2)]
  | 1, false => adamUncorrectedStep witnessAdamCfg (witnessStateSeq 0 false) !₂[-(3 / 2), -(3 / 2)]
  | k + 2, ω => adamUncorrectedStep witnessAdamCfg (witnessStateSeq (k + 1) ω)
      (WithLp.toLp 2 (witnessStateSeq (k + 1) ω).params)

private noncomputable def witnessStochGrad : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, true => !₂[-(1 / 2), -(1 / 2)]
  | 0, false => !₂[-(3 / 2), -(3 / 2)]
  | k + 1, ω => WithLp.toLp 2 (witnessStateSeq (k + 1) ω).params

private lemma adamStateSeq_witness_eq (t : ℕ) (ω : Bool) :
    adamStateSeq witnessAdamCfg !₂[-1, -1] witnessStochGrad t ω = witnessStateSeq t ω := by
  induction t with | zero => rfl | succ t ih =>
    rw [adamStateSeq_succ, ih]; cases t with | zero => cases ω <;> rfl | succ _ => rfl

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` and the fair-coin space `Bool`
instantiating both `momentum_error_avg_le` (`T = 2`, `(L₀, L₁, q) = (1, 1, 1 / 2)`,
`(σ₀, σ₁, p) = (0, 1, 1)`, `C₀ = 2`) and `expected_descent_step_le` (`t = 0`) on a genuinely
stochastic trajectory (`adamIterate cfg x₀ g 1 true ≠ adamIterate cfg x₀ g 1 false`). -/
theorem exists_stochastic_descent_and_momentum_witness :
    ∃ (ms : MeasureSpace Bool) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) → ℝ),
      @IsProbabilityMeasure Bool ms.toMeasurableSpace (@volume Bool ms) ∧
      adamIterate cfg x₀ g 1 true ≠ adamIterate cfg x₀ g 1 false ∧
      @IsStochasticGradient 2 Bool ms F (adamIterate cfg x₀ g) g ℱ ∧
      ((1 : ℝ) / (2 : ℕ)) * ∑ t ∈ Finset.range 2,
        @MeasureTheory.integral Bool ℝ _ _ ms.toMeasurableSpace (@volume Bool ms) (fun ω ↦
          ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖) ≤
        ‖gradient F x₀‖ / ((2 : ℕ) * (1 - cfg.beta1)) +
        Real.sqrt (1 - cfg.beta1) * effectiveNoise 0 1 1 +
        2 * 1 * Real.sqrt (1 * (1 - cfg.beta1)) * (((1 : ℝ) / (2 : ℕ)) * ∑ t ∈ Finset.range 2,
          @MeasureTheory.integral Bool ℝ _ _ ms.toMeasurableSpace (@volume Bool ms)
            (fun ω ↦ ‖gradient F (adamIterate cfg x₀ g t ω)‖)) +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt (2 : ℕ) *
          effectiveSmoothness 1 1 (1 / 2)) / (1 - cfg.beta1) +
        (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt (2 : ℕ) * (1 / 2) * 1) /
          (1 - cfg.beta1) * (((1 : ℝ) / (2 : ℕ)) * ∑ t ∈ Finset.range 2,
            @MeasureTheory.integral Bool ℝ _ _ ms.toMeasurableSpace (@volume Bool ms)
              (fun ω ↦ ‖gradient F (adamIterate cfg x₀ g t ω)‖)) ∧
      @MeasureTheory.integral Bool ℝ _ _ ms.toMeasurableSpace (@volume Bool ms)
          (fun ω ↦ F (adamIterate cfg x₀ g 1 ω)) ≤
        @MeasureTheory.integral Bool ℝ _ _ ms.toMeasurableSpace (@volume Bool ms)
          (fun ω ↦ F (adamIterate cfg x₀ g 0 ω)) -
        cfg.lr * @MeasureTheory.integral Bool ℝ _ _ ms.toMeasurableSpace (@volume Bool ms)
          (fun ω ↦ ∑ j : Fin 2, adamIterateRatio cfg x₀ g 0 ω j *
            |gradient F (adamIterate cfg x₀ g 0 ω) j|) +
        2 * cfg.lr * adamRatioBound cfg * Real.sqrt (2 : ℕ) *
          @MeasureTheory.integral Bool ℝ _ _ ms.toMeasurableSpace (@volume Bool ms) (fun ω ↦
            ‖adamFirstMoment cfg x₀ g 0 ω - gradient F (adamIterate cfg x₀ g 0 ω)‖) +
        (cfg.lr ^ 2 * adamRatioBound cfg ^ 2 * (2 : ℕ) *
          (effectiveSmoothness 1 1 (1 / 2) + (1 / 2) * 1 * @MeasureTheory.integral Bool ℝ _ _
            ms.toMeasurableSpace (@volume Bool ms)
            (fun ω ↦ ‖gradient F (adamIterate cfg x₀ g 0 ω)‖))) / 2 := by
  let ms : MeasureSpace Bool := ⟨stochCoinMeasure⟩; let _ : MeasureSpace Bool := ms
  let _ : IsProbabilityMeasure (ℙ : Measure Bool) := isProbabilityMeasure_stochCoinMeasure
  let ℱ := stochCoinFiltration ms.toMeasurableSpace rfl
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hgrad : ∀ z, gradient F z = z := gradient_half_norm_sq_fin2
  have hF : IsGeneralizedPowerSmooth 1 1 (1 / 2) F := ⟨zero_le_one, zero_le_one, by norm_num,
    by norm_num, (show F = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * inner ℝ y y from
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq]) ▸
      (differentiable_id.inner ℝ differentiable_id).const_mul (1 / 2 : ℝ), fun x y ↦ by
      rw [hgrad y, hgrad x, norm_sub_rev]
      nlinarith [Real.rpow_nonneg (norm_nonneg x) (1 / 2 : ℝ), norm_nonneg (x - y)]⟩
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (witnessStochGrad t) := fun _ ↦
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
  have hsg : IsStochasticGradient F (adamIterate witnessAdamCfg x₀ witnessStochGrad)
      witnessStochGrad ℱ := by
    refine ⟨stronglyAdapted_adamIterate witnessAdamCfg x₀ witnessStochGrad ℱ hsg_meas,
      hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
    cases t with
    | zero =>
      change stochCoinMeasure[witnessStochGrad 0 | ⊥] =ᵐ[stochCoinMeasure] fun ω ↦ gradient F
        (adamIterate witnessAdamCfg x₀ witnessStochGrad 0 ω)
      rw [condExp_bot]; exact ae_of_all _ fun ω ↦ by
        rw [integral_stochCoinMeasure]; simp_rw [hgrad, adamIterate_zero]
        ext i; fin_cases i <;> simp [witnessStochGrad, x₀] <;> norm_num
    | succ k =>
      change stochCoinMeasure[witnessStochGrad (k + 1) | ⊤] =ᵐ[stochCoinMeasure] fun ω ↦
        gradient F (adamIterate witnessAdamCfg x₀ witnessStochGrad (k + 1) ω)
      rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
        Integrable.of_finite]
      exact ae_of_all _ fun ω ↦ by
        simp_rw [hgrad]; rw [adamIterate_def, adamStateSeq_witness_eq]; rfl
  have hpaff : HasConditionalPAffineVariance 0 1 1 F
      (adamIterate witnessAdamCfg x₀ witnessStochGrad) witnessStochGrad ℱ := by
    refine ⟨le_refl 0, zero_le_one, zero_le_one, by norm_num,
      fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    cases t with
    | zero =>
      have hdiff : ∀ ω, ‖witnessStochGrad 0 ω - gradient F (adamIterate witnessAdamCfg x₀
          witnessStochGrad 0 ω)‖ ^ 2 = (1 / 2 : ℝ) := fun ω ↦ by
        rw [hgrad, adamIterate_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        cases ω <;> simp [witnessStochGrad, x₀] <;> norm_num
      have hfn : (fun ω ↦ ‖witnessStochGrad 0 ω - gradient F (adamIterate witnessAdamCfg x₀
          witnessStochGrad 0 ω)‖ ^ 2) = fun _ ↦ (1 / 2 : ℝ) := funext hdiff
      change stochCoinMeasure[fun ω ↦ ‖witnessStochGrad 0 ω - gradient F (adamIterate witnessAdamCfg
        x₀ witnessStochGrad 0 ω)‖ ^ 2 | ⊥] ≤ᵐ[stochCoinMeasure] _
      rw [hfn, condExp_const (bot_le : ⊥ ≤ _)]
      refine ae_of_all _ fun ω ↦ ?_
      have hn0 : ‖gradient F (adamIterate witnessAdamCfg x₀ witnessStochGrad 0 ω)‖ =
          Real.sqrt 2 := by
        rw [hgrad, adamIterate_zero, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [x₀]; norm_num
      dsimp only
      rw [hn0, Real.rpow_one]
      linarith [(by simp : (1 : ℝ) ≤ Real.sqrt 2)]
    | succ k =>
      have h0 : (fun ω ↦ ‖witnessStochGrad (k + 1) ω - gradient F (adamIterate witnessAdamCfg x₀
          witnessStochGrad (k + 1) ω)‖ ^ 2) = fun _ ↦ 0 := funext fun ω ↦ by
        rw [hgrad, adamIterate_def, adamStateSeq_witness_eq]; simp [witnessStochGrad]
      change stochCoinMeasure[fun ω ↦ ‖witnessStochGrad (k + 1) ω - gradient F (adamIterate
        witnessAdamCfg x₀ witnessStochGrad (k + 1) ω)‖ ^ 2 | ⊤] ≤ᵐ[stochCoinMeasure] _
      rw [h0, condExp_const le_rfl]
      exact ae_of_all _ fun ω ↦ by positivity
  have hC₀ : HasPathwiseGradNormRatioBound 2 2 F
      (adamIterate witnessAdamCfg x₀ witnessStochGrad) := by
    refine ⟨by norm_num, fun ω ↦ ?_⟩
    set a₀ := ‖gradient F (adamIterate witnessAdamCfg x₀ witnessStochGrad 0 ω)‖
    set a₁ := ‖gradient F (adamIterate witnessAdamCfg x₀ witnessStochGrad 1 ω)‖
    have ha₀ : 0 ≤ a₀ := norm_nonneg _
    have ha₁ : 0 ≤ a₁ := norm_nonneg _
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    rw [show (2 : ℝ) * (a₀ + a₁) / 2 = a₀ + a₁ by ring, Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (a₀ - a₁)]
  have hne : adamIterate witnessAdamCfg x₀ witnessStochGrad 1 true ≠
      adamIterate witnessAdamCfg x₀ witnessStochGrad 1 false := fun h ↦ by
    have h0 := congrArg (· 0) h; dsimp [x₀, witnessStochGrad] at h0
    rw [show Real.sqrt ((3 / 4 : ℝ) * 0 + (1 - 3 / 4) * (-(1 / 2 : ℝ)) ^ 2) = 1 / 4 from
        (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num),
      show Real.sqrt ((3 / 4 : ℝ) * 0 + (1 - 3 / 4) * (-(3 / 2 : ℝ)) ^ 2) = 3 / 4 from
        (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)] at h0
    norm_num at h0
  exact ⟨ms, ℱ, witnessAdamCfg, x₀, witnessStochGrad, F, isProbabilityMeasure_stochCoinMeasure,
    hne, hsg, momentum_error_avg_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hF hsg hpaff hC₀ (by norm_num),
    expected_descent_step_le (x₀ := x₀) (g := witnessStochGrad) 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF
      (fun _ ↦ Integrable.of_finite (μ := stochCoinMeasure))⟩

end NonVacuityWitness

end Papers.arxiv_2507_05966
