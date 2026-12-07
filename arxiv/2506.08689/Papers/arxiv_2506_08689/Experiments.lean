module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Figueiredo, Steven Adams, Peyman
   Mohajerin Esfahani, Luca Laurenti, "Efficient Uncertainty Propagation with Guarantees in
   Wasserstein Distance", arXiv:2506.08689 (v2), https://arxiv.org/abs/2506.08689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2506_08689.Benchmarks
public import Papers.arxiv_2506_08689.Convergence
public import Papers.arxiv_2506_08689.DynamicalSystems
public import Papers.arxiv_2506_08689.NormApproximation

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Experimental Propagation Mechanisms and Continuous Joint Instantiation

This module formalizes the analytical propagation mechanisms behind Section 8
(`\label{section:experimental-results}`, Subsections 8.1–8.4) of *Efficient Uncertainty
Propagation with Guarantees in Wasserstein Distance* (`arXiv:2506.08689v2`) on the Appendix B
benchmark systems from `Papers.«arxiv-2506.08689».Benchmarks`, together with a continuous
non-atomic joint instantiation on the unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. All results
in this module are proved under standard Lean axioms.

1. **Multi-step benchmark error dynamics and Section 8 propagation mechanisms**:
   - **Quadruple-Tank separable dynamics**: one-step separable Wasserstein decoupling
     (`quadTank_separable_step_bound`, Remark 5) and geometric convergence of the iterative
     state-distribution bound (`quadTankApproxStateDist`, `quadTankErrorSeq`,
     `tendsto_quadTankErrorSeq`, `quadTank_errorDynamics_converges`, Theorem 7.1 & Remark 5).
   - **3D Neural Network Layer**: geometric `limsup` error bound under joint state-noise
     contraction (`nnLayer3_errorDynamics_converges`, Theorem 7.1).
   - **Mountain Car divergence vs. hybrid boundedness**: exponential divergence of pure Lipschitz
     iteration (Remark 3) when $\mathcal{L}_f > 1$
     (`tendsto_atTop_of_one_lt_contractionRecurrenceSeq`) contrasted against uniform boundedness
     under Theorem 5.1 hybrid $(\alpha, 0)$ / $(0, \beta)$ selection (`hybridErrorSeq_le_max`),
     together with concrete separable Mountain Car trajectory boundedness
     (`mountainCarApproxStateDist`, `mountainCar_separable_step_bound`,
     `mountainCar_separable_hybrid_bounded`).
   - **Ambiguity-ball saturation, linear exactness, and contraction**: large-$\theta$ saturation
     of Theorem 5.1 bounds for bounded maps (`boundedFunction_theta_saturation`, instantiated on
     `mountainCarMap`, `boundedLinearMap`, and `nnLayer10Map` in `mountainCar_theta_saturation`,
     `boundedLinear_theta_saturation`, and `nnLayer10_theta_saturation`), exact equivalence of
     local linear and global Lipschitz bounds for continuous linear maps
     (`linearMap_exact_linearization_equality`), and ambiguity-ball contraction under contractive
     dynamics (`contraction_ambiguityBall_shrinks`, instantiated for `boundedLinearMap` in
     `boundedLinear_ambiguityBall_shrinks`).
2. **Continuous non-atomic intended-domain joint instantiations**:
   - Continuous uniform probability distribution `μUnif2` on $[0, 1]^2 \subseteq \mathbb{R}^2$ and
     simultaneous non-atomic instantiation (`intendedDomain_continuous_joint_instantiation`) of
     Theorem 5.1 (`ambiguityBall_pushforward_bound`), Theorem 5.2
     (`zeroAmbiguity_pushforward_bound`), and Theorem 6.2 (`exists_solvesMainProblem_univ`) for
     `boundedLinearMap` and `mountainCarMap`.
   - Continuous uniform probability distribution `μUnif3` on $[0, 1]^3 \subseteq \mathbb{R}^3$ and
     end-to-end non-atomic multi-step instantiation (`nnLayer3_continuous_joint_instantiation`)
     for the `3`-dimensional neural-network layer dynamics `nnLayer3Step`.
   - Strict $\theta \downarrow 0$ gap witness (`thm51_zero_limit_strictly_gt_thm52_witness`,
     Subsection 5.2) separating Theorem 5.1's zero-ambiguity limit from Theorem 5.2's local
     bound.

## Main declarations

- `Papers.«arxiv-2506.08689».quadTank_separable_step_bound`,
  `Papers.«arxiv-2506.08689».quadTankApproxStateDist`,
  `Papers.«arxiv-2506.08689».quadTankErrorSeq`,
  `Papers.«arxiv-2506.08689».tendsto_quadTankErrorSeq`,
  `Papers.«arxiv-2506.08689».quadTank_errorDynamics_converges`,
  `Papers.«arxiv-2506.08689».nnLayer3_errorDynamics_converges`,
  `Papers.«arxiv-2506.08689».tendsto_atTop_of_one_lt_contractionRecurrenceSeq`,
  `Papers.«arxiv-2506.08689».hybridErrorSeq_le_max`,
  `Papers.«arxiv-2506.08689».boundedFunction_theta_saturation`,
  `Papers.«arxiv-2506.08689».linearMap_exact_linearization_equality`,
  `Papers.«arxiv-2506.08689».contraction_ambiguityBall_shrinks`,
  `Papers.«arxiv-2506.08689».mountainCar_theta_saturation`,
  `Papers.«arxiv-2506.08689».boundedLinear_theta_saturation`,
  `Papers.«arxiv-2506.08689».nnLayer10_theta_saturation`,
  `Papers.«arxiv-2506.08689».boundedLinear_ambiguityBall_shrinks`,
  `Papers.«arxiv-2506.08689».mountainCarApproxStateDist`,
  `Papers.«arxiv-2506.08689».mountainCar_separable_step_bound`,
  `Papers.«arxiv-2506.08689».mountainCar_separable_hybrid_bounded`.
- `Papers.«arxiv-2506.08689».μUnif2`, `Papers.«arxiv-2506.08689».μUnif2_def`,
  `Papers.«arxiv-2506.08689».intendedDomain_continuous_joint_instantiation`,
  `Papers.«arxiv-2506.08689».thm51_zero_limit_strictly_gt_thm52_witness`,
  `Papers.«arxiv-2506.08689».μUnif3`, `Papers.«arxiv-2506.08689».μUnif3_def`,
  `Papers.«arxiv-2506.08689».nnLayer3_continuous_joint_instantiation`.

## Source correspondence

- `method_error_bounds.tex`: Section 5 Theorem 5.1 (`\label{th:bound}`), Remark 3
  (`\label{rem:linearSyst}`), and Theorem 5.2 (`\label{th:bound-zero-ball}`).
- `method_discretization.tex` & `dynamical_systems.tex`: Theorem 6.2
  (`\label{prop:convergence-algorithm-error-approx}`), Theorem 7.1
  (`\label{thm:how-to-propagate-stochastic-systems}`), and Remark 5 (`\label{eq:28}`).
- `experiments.tex`: Section 8 (`\label{section:experimental-results}`), Subsections 8.1–8.4,
  Figure 6 (`\label{fig:propagate-ball-theta-sizes}`), and Table 2
  (`\label{table:results-bounds-system-10-time-steps}`).

## Formalization notes

None for the results in this module.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_08689

/-! ### 1. Theoretical Mechanisms Behind Section 8 Observations -/

section TheoreticalMechanisms

private lemma lipschitzWith_quadTankMap :
    LipschitzWith ⟨√(3 / 5), Real.sqrt_nonneg (3 / 5)⟩ quadTankMap :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact quadTank_lipschitz x y

private lemma lipschitzWith_quadTankAdditiveMap :
    LipschitzWith 2 quadTankAdditiveMap := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_two, dist_eq_norm, dist_eq_norm]
  have hz_sq : ‖z₁ - z₂‖ ^ 2 = ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 + ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2 := by
    have h2 : (ENNReal.ofReal 2).toReal = 2 := by norm_num
    rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (ENNReal.ofReal 2).toReal), h2,
      ← Real.rpow_two, ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
      one_div_mul_cancel (by norm_num), Real.rpow_one]
    norm_cast
  have h1_le : ‖z₁.ofLp.1 - z₂.ofLp.1‖ ≤ ‖z₁ - z₂‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (z₁ - z₂)), hz_sq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h2_le : ‖z₁.ofLp.2 - z₂.ofLp.2‖ ≤ ‖z₁ - z₂‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (z₁ - z₂)), hz_sq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hL_le : √(3 / 5) ≤ 1 := ((Real.sqrt_lt' zero_lt_one).2 (by norm_num)).le
  calc ‖quadTankAdditiveMap z₁ - quadTankAdditiveMap z₂‖
      = ‖(quadTankMap z₁.ofLp.1 - quadTankMap z₂.ofLp.1) + (z₁.ofLp.2 - z₂.ofLp.2)‖ := by
          rw [quadTankAdditiveMap_def, quadTankAdditiveMap_def, add_sub_add_comm]
    _ ≤ ‖quadTankMap z₁.ofLp.1 - quadTankMap z₂.ofLp.1‖ + ‖z₁.ofLp.2 - z₂.ofLp.2‖ :=
          norm_add_le _ _
    _ ≤ √(3 / 5) * ‖z₁.ofLp.1 - z₂.ofLp.1‖ + ‖z₁.ofLp.2 - z₂.ofLp.2‖ :=
          add_le_add (quadTank_lipschitz _ _) le_rfl
    _ ≤ 1 * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ :=
          add_le_add (mul_le_mul hL_le h1_le (norm_nonneg _) zero_le_one) h2_le
    _ = 2 * ‖z₁ - z₂‖ := by ring

/-- One-step separable Wasserstein propagation bound for the additive-noise Quadruple-Tank
dynamics `quadTankAdditiveMap`: quantizing the state distribution `P_hat_x` on `(R_x, c_x)` and
the noise distribution `P_w` on `(R_w, c_w)` decouples into
`√(3 / 5) * (wassersteinDist 2 P_x P_hat_x + quantizationError 2 P_hat_x R_x c_x) +
quantizationError 2 P_w R_w c_w`. -/
theorem quadTank_separable_step_bound
    {P_x P_hat_x P_w : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))}
    (hPx : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) 2 Set.univ P_x)
    (hPhat_x : IsFiniteMomentProb
      (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) 2 Set.univ P_hat_x)
    (hPw : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) 2 Set.univ P_w)
    {N_x : ℕ} {R_x : Fin N_x → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))}
    (hRx : IsMeasurablePartitionOf Set.univ R_x)
    (c_x : Fin N_x → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))
    {N_w : ℕ} {R_w : Fin N_w → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))}
    (hRw : IsMeasurablePartitionOf Set.univ R_w)
    (c_w : Fin N_w → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) :
    wassersteinDist 2
        ((jointMeasure 2 P_x P_w).map quadTankAdditiveMap)
        ((jointMeasure 2 (quantizedDist P_hat_x R_x c_x) (quantizedDist P_w R_w c_w)).map
          quadTankAdditiveMap) ≤
      √(3 / 5) * (wassersteinDist 2 P_x P_hat_x + quantizationError 2 P_hat_x R_x c_x) +
        quantizationError 2 P_w R_w c_w := by
  let E₄ := PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)
  let _ : IsProbabilityMeasure P_x := hPx.isProbabilityMeasure
  let _ : IsProbabilityMeasure P_hat_x := hPhat_x.isProbabilityMeasure
  let _ : IsProbabilityMeasure P_w := hPw.isProbabilityMeasure
  let qx : Measure E₄ := quantizedDist P_hat_x R_x c_x
  let qw : Measure E₄ := quantizedDist P_w R_w c_w
  let _ : IsProbabilityMeasure qx := isProbabilityMeasure_quantizedDist hRx.2 c_x P_hat_x
  let _ : IsProbabilityMeasure qw := isProbabilityMeasure_quantizedDist hRw.2 c_w P_w
  have hmap (μ ν : Measure E₄) :
      (jointMeasure 2 μ ν).map quadTankAdditiveMap =
        (μ.prod ν).map (fun z : E₄ × E₄ ↦ quadTankMap z.1 + id z.2) := by
    rw [jointMeasure_def, Measure.map_map measurable_quadTankAdditiveMap
      (MeasurableEquiv.toLp (ENNReal.ofReal 2) (E₄ × E₄)).measurable]
    refine congrArg (fun g ↦ (μ.prod ν).map g) (funext fun ⟨x, w⟩ ↦ ?_)
    rw [Function.comp_apply, id_eq, MeasurableEquiv.coe_toLp, quadTankAdditiveMap_def,
      WithLp.ofLp_toLp]
  rw [hmap P_x P_w, hmap qx qw]
  have hgMom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (P_x.map quadTankMap) :=
    hPx.hasFiniteMoment.map (fun _ ↦ measurable_edist_right) measurable_quadTankMap
      lipschitzWith_quadTankMap
  have hsMom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (P_w.map id) := by
    simpa using hPw.hasFiniteMoment
  have hsep := (separableDynamics_pushforward_bound (by norm_num : (1 : ℝ) ≤ 2) P_x P_hat_x
    hPhat_x.compl_eq_zero P_w P_w hPw.compl_eq_zero measurable_quadTankMap measurable_id
    hgMom hsMom hRx c_x hRw c_w).2
  have hqx_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) qx :=
    hasFiniteMoment_quantizedDist hRx c_x (ENNReal.ofReal 2) hPhat_x.compl_eq_zero
  have hW_fin : TauCeti.wassersteinEDist (ENNReal.ofReal 2) P_x qx ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hPx.hasFiniteMoment hqx_mom
  have hed : TauCeti.wassersteinEDist (ENNReal.ofReal 2)
      (P_x.map quadTankMap) (qx.map quadTankMap) ≤
      ENNReal.ofReal (√(3 / 5) * wassersteinDist 2 P_x qx) := by
    refine (TauCeti.wassersteinEDist_map_le_mul (p := ENNReal.ofReal 2) measurable_edist
      measurable_quadTankMap lipschitzWith_quadTankMap P_x qx).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg (3 / 5)), ofReal_wassersteinDist hW_fin]
    congr 1
    exact (ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg (3 / 5))).symm
  have hstate1 : wassersteinDist 2 (P_x.map quadTankMap) (qx.map quadTankMap) ≤
      √(3 / 5) * wassersteinDist 2 P_x qx := by
    rw [wassersteinDist_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (wassersteinDist_nonneg _ _ _)))
  have htri : wassersteinDist 2 P_x qx ≤
      wassersteinDist 2 P_x P_hat_x + quantizationError 2 P_hat_x R_x c_x :=
    (wassersteinDist_triangle (by norm_num : (1 : ℝ) ≤ 2) hPx.hasFiniteMoment
      hPhat_x.hasFiniteMoment hqx_mom).trans
      (add_le_add le_rfl (wassersteinDist_quantizedDist_le (by norm_num) hPhat_x hRx c_x))
  have hnoise : wassersteinDist 2 (P_w.map id) (qw.map id) ≤ quantizationError 2 P_w R_w c_w := by
    rw [Measure.map_id, Measure.map_id]
    exact wassersteinDist_quantizedDist_le (by norm_num) hPw hRw c_w
  exact hsep.trans (add_le_add
    (hstate1.trans (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _))) hnoise)

/-- Separable discrete state approximation trajectory for `quadTankAdditiveMap` obtained by
independently quantizing the approximate state distribution on `(R_x t, c_x t)` and the additive
noise distribution `μW` on `(R_w t, c_w t)`. -/
def quadTankApproxStateDist
    (μ₀ μW : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)))
    (N_x : ℕ → ℕ)
    (R_x : ∀ t, Fin (N_x t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)))
    (c_x : ∀ t, Fin (N_x t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))
    (N_w : ℕ → ℕ)
    (R_w : ∀ t, Fin (N_w t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)))
    (c_w : ∀ t, Fin (N_w t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) :
    ℕ → Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))
  | 0 => μ₀
  | t + 1 =>
    (jointMeasure 2
      (quantizedDist (quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) (R_x t) (c_x t))
      (quantizedDist μW (R_w t) (c_w t))).map quadTankAdditiveMap

/-- Initial-state equation for `quadTankApproxStateDist`. -/
@[simp]
theorem quadTankApproxStateDist_zero
    (μ₀ μW : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)))
    (N_x : ℕ → ℕ)
    (R_x : ∀ t, Fin (N_x t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)))
    (c_x : ∀ t, Fin (N_x t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))
    (N_w : ℕ → ℕ)
    (R_w : ∀ t, Fin (N_w t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)))
    (c_w : ∀ t, Fin (N_w t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) :
    quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w 0 = μ₀ := by
  rfl

/-- One-step recurrence equation for `quadTankApproxStateDist`. -/
@[simp]
theorem quadTankApproxStateDist_succ
    (μ₀ μW : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)))
    (N_x : ℕ → ℕ)
    (R_x : ∀ t, Fin (N_x t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)))
    (c_x : ∀ t, Fin (N_x t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))
    (N_w : ℕ → ℕ)
    (R_w : ∀ t, Fin (N_w t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)))
    (c_w : ∀ t, Fin (N_w t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) (t : ℕ) :
    quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w (t + 1) =
      (jointMeasure 2
        (quantizedDist (quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) (R_x t) (c_x t))
        (quantizedDist μW (R_w t) (c_w t))).map quadTankAdditiveMap := by
  rfl

/-- Contractive upper-bound recurrence for `quadTankAdditiveMap` under state quantization error
bound `ε_x` and additive noise quantization error bound `ε_w`. -/
def quadTankErrorSeq (ε_x ε_w : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => √(3 / 5) * quadTankErrorSeq ε_x ε_w t + (√(3 / 5) * ε_x + ε_w)

/-- Initial value of `quadTankErrorSeq`. -/
@[simp]
theorem quadTankErrorSeq_zero (ε_x ε_w : ℝ) : quadTankErrorSeq ε_x ε_w 0 = 0 := by
  rfl

/-- One-step recurrence equation for `quadTankErrorSeq`. -/
@[simp]
theorem quadTankErrorSeq_succ (ε_x ε_w : ℝ) (t : ℕ) :
    quadTankErrorSeq ε_x ε_w (t + 1) =
      √(3 / 5) * quadTankErrorSeq ε_x ε_w t + (√(3 / 5) * ε_x + ε_w) := by
  rfl

private lemma quadTankErrorSeq_eq (ε_x ε_w : ℝ) (t : ℕ) :
    quadTankErrorSeq ε_x ε_w t =
      ((√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5))) * (1 - √(3 / 5) ^ t) := by
  have h1L : 1 - √(3 / 5) ≠ 0 :=
    sub_ne_zero.2 ((Real.sqrt_lt' zero_lt_one).2 (by norm_num)).ne'
  induction t with
  | zero => simp
  | succ t ih =>
    rw [quadTankErrorSeq_succ, ih, pow_succ]
    field_simp
    ring

/-- Geometric convergence of `quadTankErrorSeq ε_x ε_w` to
`(√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5))`. -/
theorem tendsto_quadTankErrorSeq (ε_x ε_w : ℝ) :
    Tendsto (quadTankErrorSeq ε_x ε_w) atTop
      (𝓝 ((√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5)))) := by
  have hfn : quadTankErrorSeq ε_x ε_w =
      fun t : ℕ ↦ ((√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5))) * (1 - √(3 / 5) ^ t) :=
    funext (quadTankErrorSeq_eq ε_x ε_w)
  rw [hfn]
  have hpow : Tendsto (fun t : ℕ ↦ √(3 / 5) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
      ((Real.sqrt_lt' zero_lt_one).2 (by norm_num))
  have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - √(3 / 5) ^ t) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  simpa using (tendsto_const_nhds (x := (√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5)))).mul h1

/-- Iterative propagation convergence for the additive-noise Quadruple-Tank system
`quadTankAdditiveMap`: when the state quantization error is at most `ε_x` and the noise
quantization error is at most `ε_w` at every step, the `2`-Wasserstein state approximation error
is bounded at every `t : ℕ` by `quadTankErrorSeq ε_x ε_w t`, which converges as `t → ∞` to
`(√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5))`, bounding the `limsup` of the trajectory error. -/
theorem quadTank_errorDynamics_converges
    {μ₀ μW : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))}
    (hμ₀ : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) 2 Set.univ μ₀)
    (hμW : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) 2 Set.univ μW)
    {N_x : ℕ → ℕ}
    {R_x : ∀ t, Fin (N_x t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))}
    (hRx : ∀ t, IsMeasurablePartitionOf Set.univ (R_x t))
    (c_x : ∀ t, Fin (N_x t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))
    {N_w : ℕ → ℕ}
    {R_w : ∀ t, Fin (N_w t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))}
    (hRw : ∀ t, IsMeasurablePartitionOf Set.univ (R_w t))
    (c_w : ∀ t, Fin (N_w t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))
    {ε_x ε_w : ℝ}
    (hquant_x : ∀ t, quantizationError 2
      (quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) (R_x t) (c_x t) ≤ ε_x)
    (hquant_w : ∀ t, quantizationError 2 μW (R_w t) (c_w t) ≤ ε_w) :
    (∀ t : ℕ,
      wassersteinDist 2 (actualStateDist 2 μ₀ μW quadTankAdditiveMap t)
        (quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) ≤
      quadTankErrorSeq ε_x ε_w t) ∧
    Tendsto (quadTankErrorSeq ε_x ε_w) atTop
      (𝓝 ((√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5)))) ∧
    Filter.limsup (fun t : ℕ ↦
      (wassersteinDist 2 (actualStateDist 2 μ₀ μW quadTankAdditiveMap t)
        (quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) : EReal)) atTop ≤
      (((√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5)) : ℝ) : EReal) := by
  let E₄ := PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)
  have hstep_mom {ν₁ ν₂ : Measure E₄}
      (hν₁ : IsFiniteMomentProb 2 Set.univ ν₁) (hν₂ : IsFiniteMomentProb 2 Set.univ ν₂) :
      IsFiniteMomentProb 2 Set.univ ((jointMeasure 2 ν₁ ν₂).map quadTankAdditiveMap) := by
    have hj := isFiniteMomentProb_jointMeasure hν₁ hν₂
    let _ : IsProbabilityMeasure (jointMeasure 2 ν₁ ν₂) := hj.isProbabilityMeasure
    exact ⟨⟨by rw [Measure.map_apply measurable_quadTankAdditiveMap MeasurableSet.univ,
      preimage_univ, measure_univ]⟩, by simp,
      hj.hasFiniteMoment.map (fun _ ↦ measurable_edist_right) measurable_quadTankAdditiveMap
        lipschitzWith_quadTankAdditiveMap⟩
  have hAct : ∀ t : ℕ, IsFiniteMomentProb 2 Set.univ
      (actualStateDist 2 μ₀ μW quadTankAdditiveMap t) := by
    intro t
    induction t with
    | zero => exact hμ₀
    | succ t ih => exact hstep_mom ih hμW
  have hHat : ∀ t : ℕ, IsFiniteMomentProb 2 Set.univ
      (quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) := by
    intro t
    induction t with
    | zero => exact hμ₀
    | succ t ih =>
      let Phat := quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t
      let _ : IsProbabilityMeasure Phat := ih.isProbabilityMeasure
      let _ : IsProbabilityMeasure μW := hμW.isProbabilityMeasure
      have hqx : IsFiniteMomentProb 2 Set.univ (quantizedDist Phat (R_x t) (c_x t)) :=
        ⟨isProbabilityMeasure_quantizedDist (hRx t).2 (c_x t) Phat, by simp,
          hasFiniteMoment_quantizedDist (hRx t) (c_x t) (ENNReal.ofReal 2) ih.compl_eq_zero⟩
      have hqw : IsFiniteMomentProb 2 Set.univ (quantizedDist μW (R_w t) (c_w t)) :=
        ⟨isProbabilityMeasure_quantizedDist (hRw t).2 (c_w t) μW, by simp,
          hasFiniteMoment_quantizedDist (hRw t) (c_w t) (ENNReal.ofReal 2) hμW.compl_eq_zero⟩
      exact hstep_mom hqx hqw
  have hbound : ∀ t : ℕ,
      wassersteinDist 2 (actualStateDist 2 μ₀ μW quadTankAdditiveMap t)
        (quadTankApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) ≤
      quadTankErrorSeq ε_x ε_w t := by
    intro t
    induction t with
    | zero =>
      rw [actualStateDist_zero, quadTankApproxStateDist_zero, quadTankErrorSeq_zero,
        wassersteinDist_def,
        TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist, ENNReal.toReal_zero]
    | succ t ih =>
      rw [actualStateDist_succ, quadTankApproxStateDist_succ, quadTankErrorSeq_succ]
      refine (quadTank_separable_step_bound (hAct t) (hHat t) hμW (hRx t) (c_x t)
        (hRw t) (c_w t)).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (add_le_add ih (hquant_x t))
        (Real.sqrt_nonneg (3 / 5))
      linarith [hquant_w t]
  have hεx_nn : 0 ≤ ε_x := (quantizationError_nonneg _ _ _ _).trans (hquant_x 0)
  have hεw_nn : 0 ≤ ε_w := (quantizationError_nonneg _ _ _ _).trans (hquant_w 0)
  have h1L_pos : 0 < 1 - √(3 / 5) :=
    sub_pos.2 ((Real.sqrt_lt' zero_lt_one).2 (by norm_num))
  have hc_nn : 0 ≤ (√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5)) :=
    div_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hεx_nn) hεw_nn) h1L_pos.le
  have hseq_le : ∀ t : ℕ,
      quadTankErrorSeq ε_x ε_w t ≤ (√(3 / 5) * ε_x + ε_w) / (1 - √(3 / 5)) := fun t ↦ by
    rw [quadTankErrorSeq_eq]
    exact mul_le_of_le_one_right hc_nn (sub_le_self 1 (pow_nonneg (Real.sqrt_nonneg _) t))
  refine ⟨hbound, tendsto_quadTankErrorSeq ε_x ε_w, ?_⟩
  exact Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
    (Filter.Eventually.of_forall fun t ↦ EReal.coe_le_coe_iff.2 ((hbound t).trans (hseq_le t)))

/-- Iterative propagation convergence for `nnLayer3Step`: since `nnLayer3Step` has global
Lipschitz constant `√37 / 8 < 1`, its `2`-Wasserstein state approximation error `limsup` is
bounded by `((√37 / 8) / (1 - √37 / 8)) * ε`. -/
theorem nnLayer3_errorDynamics_converges
    {X WSet : Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))}
    {μ₀ : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))}
    (hμ₀ : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)) 2 X μ₀)
    {μW : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))}
    (hμW : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)) 2 WSet μW)
    (hfX : ∀ z ∈ jointStateNoiseSet (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))
      (W := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)) 2 X WSet, nnLayer3Step z ∈ X)
    {N : ℕ → ℕ}
    {R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)))}
    (hR : ∀ t, IsMeasurablePartitionOf
      (jointStateNoiseSet (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))
        (W := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)) 2 X WSet) (R t))
    {c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))}
    (hc : ∀ t, ∀ k, c t k ∈
      jointStateNoiseSet (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))
        (W := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)) 2 X WSet)
    {ε : ℝ}
    (hquant : ∀ t,
      quantizationError 2 (approxJointDist 2 μ₀ μW nnLayer3Step N R c t) (R t) (c t) ≤ ε) :
    Filter.limsup (fun t : ℕ ↦
      (wassersteinDist 2 (actualStateDist 2 μ₀ μW nnLayer3Step t)
        (approxStateDist 2 μ₀ μW nnLayer3Step N R c t) : EReal)) atTop ≤
      ((((√37 / 8 : ℝ) / (1 - √37 / 8)) * ε : ℝ) : EReal) := by
  have hL1 : (√37 / 8 : ℝ) < 1 := by
    rw [div_lt_one (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact dynamicalSystem_limsup_bound
    (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))
    (W := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))
    (by norm_num : (1 : ℝ) ≤ 2) hμ₀ hμW measurable_nnLayer3Step hfX (by positivity) hL1
    (fun z₁ _ z₂ _ ↦ nnLayer3_contraction z₁ z₂) hR hc hquant

/-- Exponential divergence of the pure Lipschitz error recurrence when `1 < L_f`, `0 ≤ ε`, and
`0 < θ₁ + ε`: `contractionRecurrenceSeq L_f θ₁ ε t → +∞` as `t → ∞`. -/
theorem tendsto_atTop_of_one_lt_contractionRecurrenceSeq {L_f θ₁ ε : ℝ} (hL : 1 < L_f)
    (hε : 0 ≤ ε) (hpos : 0 < θ₁ + ε) :
    Tendsto (contractionRecurrenceSeq L_f θ₁ ε) atTop atTop := by
  have h1L : 1 - L_f < 0 := sub_neg.2 hL
  have hdiff : 0 < θ₁ - (L_f / (1 - L_f)) * ε := by
    have heq : θ₁ - (L_f / (1 - L_f)) * ε =
        ((1 - L_f) * θ₁ - L_f * ε) / (1 - L_f) := by
      rw [eq_div_iff (ne_of_lt h1L)]
      calc (θ₁ - L_f / (1 - L_f) * ε) * (1 - L_f)
          = θ₁ * (1 - L_f) - (L_f / (1 - L_f) * (1 - L_f)) * ε := by ring
        _ = (1 - L_f) * θ₁ - L_f * ε := by rw [div_mul_cancel₀ _ (ne_of_lt h1L)]; ring
    have hlt : (1 - L_f) * θ₁ - L_f * ε < 0 := by nlinarith
    rw [heq]
    exact div_pos_of_neg_of_neg hlt h1L
  rw [← tendsto_add_atTop_iff_nat 1]
  have hfn : (fun k : ℕ ↦ contractionRecurrenceSeq L_f θ₁ ε (k + 1)) =
      fun k : ℕ ↦ (L_f / (1 - L_f)) * ε + L_f ^ k * (θ₁ - (L_f / (1 - L_f)) * ε) :=
    funext (contractionRecurrenceSeq_succ_eq hL.ne' θ₁ ε)
  rw [hfn]
  exact tendsto_atTop_add_const_left atTop ((L_f / (1 - L_f)) * ε)
    ((tendsto_pow_atTop_atTop_of_one_lt hL).atTop_mul_const hdiff)

/-- Uniform boundedness under hybrid pure-slope / pure-bias selection: whenever a trajectory bound
sequence `(u_t)` satisfies `u_1 = θ_1` and `u_{t+1} ≤ min (L * (u_t + ε)) B` for all `t ≥ 1`, one
has `u_t ≤ max θ_1 B` for all `t ≥ 1`. -/
theorem hybridErrorSeq_le_max {u : ℕ → ℝ} {L θ₁ ε B : ℝ} (hu1 : u 1 = θ₁)
    (hstep : ∀ t ≥ 1, u (t + 1) ≤ min (L * (u t + ε)) B) :
    ∀ t ≥ 1, u t ≤ max θ₁ B := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  induction k with
  | zero => simp [hu1]
  | succ k _ =>
    exact (hstep (k + 1) (by omega)).trans ((min_le_right _ _).trans (le_max_right θ₁ B))

/-- Saturation of ambiguity-ball bounds for bounded maps: if `‖f x - f c_k‖ ^ ρ ≤ B` (`0 ≤ B`) on
`X`, then pure-bias coefficients `(0, fun _ ↦ B)` yield both
`worstCasePushforwardDist ≤ B ^ (1 / ρ)` and `repairedAlg1Bound ≤ B ^ (1 / ρ)` for every ambiguity
radius `θ ≥ 0` and permutation `σ`. -/
theorem boundedFunction_theta_saturation {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ)
    {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R) (c : Fin N → E)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ k : Fin N, ∀ x ∈ X, ‖f x - f (c k)‖ ^ ρ ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (σ : Equiv.Perm (Fin N)) :
    worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤ B ^ (1 / ρ) ∧
    repairedAlg1Bound ρ μ R c θ (fun _ ↦ 0) (fun _ ↦ B) σ ≤ B ^ (1 / ρ) := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hlin : HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) (fun _ ↦ B) :=
    ⟨fun _ ↦ le_rfl, fun _ ↦ hB, fun k x hx ↦ by rw [zero_mul, zero_add]; exact hBound k x hx⟩
  have hX_meas : MeasurableSet X := hR.1.2.1 ▸ MeasurableSet.iUnion hR.2
  have hμX : μ X = 1 := by
    simpa [hμ.compl_eq_zero] using measure_add_measure_compl hX_meas (μ := μ)
  have hsum_prob : (∑ j : Fin N, (μ (R j)).toReal) = 1 := by
    have hunion : (∑ j : Fin N, μ (R j)) = μ X := by
      rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hR.1.2.2 hij) (fun i _ ↦ hR.2 i)]
      simp [hR.1.2.1]
    rw [← ENNReal.toReal_sum fun j _ ↦ measure_ne_top μ _, hunion, hμX, ENNReal.toReal_one]
  have hwc := ambiguityBall_pushforward_bound hρ hf hμ hR c hlin hθ
  dsimp only at hwc
  have hN : 0 < N := pos_of_isFiniteMomentProb_isPartitionOf hμ hR.1
  have hsup0 : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun _ : Fin N ↦ (0 : ℝ)) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin N ↦ (0 : ℝ)) (Finset.mem_univ ⟨0, hN⟩))
  rw [hsup0, zero_mul, zero_add, ← Finset.sum_mul, hsum_prob, one_mul] at hwc
  have hle_B : repairedAlg1Bound ρ μ R c θ (fun _ ↦ 0) (fun _ ↦ B) σ ≤ B ^ (1 / ρ) := by
    rw [repairedAlg1Bound_def]
    refine (Finset.inf'_le (alg1Candidate ρ μ R c θ (fun _ ↦ 0) (fun _ ↦ B) σ)
      (Finset.mem_univ (Fin.last N))).trans ?_
    rw [alg1Candidate_def]
    have hα : alg1ExtendedAlpha (fun _ : Fin N ↦ (0 : ℝ)) σ (Fin.last N) = 0 := by
      rw [alg1ExtendedAlpha_def, dite_eq_right (by simp)]
    have hsum_perm : (∑ j : Fin N, (μ (R (σ j))).toReal) = 1 := by
      rw [Fintype.sum_equiv σ (fun j ↦ (μ (R (σ j))).toReal) (fun i ↦ (μ (R i)).toReal)
        fun _ ↦ rfl, hsum_prob]
    have hbias : alg1PartialBias μ R (fun _ ↦ B) σ (Fin.last N) = B := by
      rw [alg1PartialBias_def]
      have hlt : ∀ j : Fin N, (j : ℕ) < ((Fin.last N : Fin (N + 1)) : ℕ) := fun j ↦ j.isLt
      simp only [hlt, ↓reduceIte, ← Finset.sum_mul, hsum_perm, one_mul]
    rw [hα, zero_mul, zero_add, hbias]
  exact ⟨hwc, hle_B⟩

/-- Exact equivalence of pure-slope norm linearization and global Lipschitz bounds for continuous
linear maps: for `T : E →L[ℝ] F`, setting `α k = ‖T‖ ^ ρ` yields `alg1FixedInitial` equal to
`‖T‖ * (θ + quantizationError ρ μ R c)` whenever `0 < N`. -/
theorem linearMap_exact_linearization_equality {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Measure E) {N : ℕ} (hN : 0 < N)
    (R : Fin N → Set E) (c : Fin N → E) (T : E →L[ℝ] F) (θ : ℝ) :
    HasGlobalNormLinearization ρ Set.univ T c (fun _ ↦ ‖T‖ ^ ρ) (fun _ ↦ 0) ∧
    alg1FixedInitial ρ μ R c (fun _ ↦ ‖T‖ ^ ρ) θ =
      ‖T‖ * (θ + quantizationError ρ μ R c) := by
  have hlin : HasGlobalNormLinearization ρ Set.univ T c (fun _ ↦ ‖T‖ ^ ρ) (fun _ ↦ 0) := by
    refine ⟨fun _ ↦ Real.rpow_nonneg (norm_nonneg T) ρ, fun _ ↦ le_rfl, fun k x _ ↦ ?_⟩
    rw [add_zero, ← map_sub, ← Real.mul_rpow (norm_nonneg T) (norm_nonneg (x - c k))]
    exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm (x - c k)) hρ.le
  refine ⟨hlin, ?_⟩
  rw [alg1FixedInitial_def, dite_eq_left hN]
  have hsup : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun _ : Fin N ↦ ‖T‖ ^ ρ) = ‖T‖ ^ ρ :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin N ↦ ‖T‖ ^ ρ) (Finset.mem_univ ⟨0, hN⟩))
  rw [hsup, ← Real.rpow_mul (norm_nonneg T), mul_one_div_cancel hρ.ne', Real.rpow_one]

/-- Ambiguity-ball contraction condition: when `0 < L < 1`, `0 < θ`, and `θd < ((1 - L) / L) * θ`,
the Lipschitz upper bound `L * (θ + θd)` is strictly smaller than `θ`. -/
theorem contraction_ambiguityBall_shrinks {L θ θd : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hθ : 0 < θ) (hθd : θd < ((1 - L) / L) * θ) :
    L * (θ + θd) < θ := by
  have h1 : L * θd < (1 - L) * θ := by
    calc L * θd < L * (((1 - L) / L) * θ) := mul_lt_mul_of_pos_left hθd hL0
      _ = (1 - L) * θ := by field_simp
  linarith

/-- Ambiguity-ball saturation for `mountainCarMap`: since
`‖mountainCarMap x - mountainCarMap (c k)‖ ^ 2 ≤ 6`, both `worstCasePushforwardDist` and
`repairedAlg1Bound` with pure-bias coefficients `(0, 6)` are bounded by `√6` for every
`θ ≥ 0`. -/
theorem mountainCar_theta_saturation
    {μ : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hμ : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) 2 Set.univ μ)
    {N : ℕ} {R : Fin N → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hR : IsMeasurablePartitionOf Set.univ R)
    (c : Fin N → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
    {θ : ℝ} (hθ : 0 ≤ θ) (σ : Equiv.Perm (Fin N)) :
    worstCasePushforwardDist 2 Set.univ mountainCarMap μ (quantizedDist μ R c) θ ≤ √6 ∧
    repairedAlg1Bound 2 μ R c θ (fun _ ↦ 0) (fun _ ↦ 6) σ ≤ √6 := by
  have hBound : ∀ k : Fin N,
      ∀ x ∈ (Set.univ : Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))),
        ‖mountainCarMap x - mountainCarMap (c k)‖ ^ (2 : ℝ) ≤ 6 := fun k x _ ↦ by
    rw [Real.rpow_two]
    exact mountainCar_bounded x (c k)
  simpa only [← Real.sqrt_eq_rpow 6] using
    boundedFunction_theta_saturation (by norm_num : (1 : ℝ) ≤ 2) measurable_mountainCarMap
      hμ hR c (by norm_num : (0 : ℝ) ≤ 6) hBound hθ σ

/-- Ambiguity-ball saturation for `boundedLinearMap`: since `‖boundedLinearMap x‖ ≤ √8` implies
`‖boundedLinearMap x - boundedLinearMap (c k)‖ ^ 2 ≤ 32`, both `worstCasePushforwardDist` and
`repairedAlg1Bound` with pure-bias coefficients `(0, 32)` are bounded by `√32` for every
`θ ≥ 0`. -/
theorem boundedLinear_theta_saturation
    {μ : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hμ : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) 2 Set.univ μ)
    {N : ℕ} {R : Fin N → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hR : IsMeasurablePartitionOf Set.univ R)
    (c : Fin N → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
    {θ : ℝ} (hθ : 0 ≤ θ) (σ : Equiv.Perm (Fin N)) :
    worstCasePushforwardDist 2 Set.univ boundedLinearMap μ (quantizedDist μ R c) θ ≤ √32 ∧
    repairedAlg1Bound 2 μ R c θ (fun _ ↦ 0) (fun _ ↦ 32) σ ≤ √32 := by
  have hBound : ∀ k : Fin N,
      ∀ x ∈ (Set.univ : Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))),
        ‖boundedLinearMap x - boundedLinearMap (c k)‖ ^ (2 : ℝ) ≤ 32 := fun k x _ ↦ by
    rw [Real.rpow_two]
    have htri : ‖boundedLinearMap x - boundedLinearMap (c k)‖ ≤
        ‖boundedLinearMap x‖ + ‖boundedLinearMap (c k)‖ := norm_sub_le _ _
    have hsum : ‖boundedLinearMap x‖ + ‖boundedLinearMap (c k)‖ ≤ 2 * √8 := by
      linarith [boundedLinear_bounded x, boundedLinear_bounded (c k)]
    have hsq : ‖boundedLinearMap x - boundedLinearMap (c k)‖ ^ 2 ≤ (2 * √8) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (htri.trans hsum) 2
    have h32 : (2 * √8) ^ 2 = 32 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact hsq.trans_eq h32
  simpa only [← Real.sqrt_eq_rpow 32] using
    boundedFunction_theta_saturation (by norm_num : (1 : ℝ) ≤ 2) measurable_boundedLinearMap
      hμ hR c (by norm_num : (0 : ℝ) ≤ 32) hBound hθ σ

/-- Ambiguity-ball saturation for `nnLayer10Map`: since
`‖nnLayer10Map x - nnLayer10Map (c k)‖ ^ 2 ≤ 10`, both `worstCasePushforwardDist` and
`repairedAlg1Bound` with pure-bias coefficients `(0, 10)` are bounded by `√10` for every
`θ ≥ 0`. -/
theorem nnLayer10_theta_saturation
    {μ : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ))}
    (hμ : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ)) 2 Set.univ μ)
    {N : ℕ} {R : Fin N → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ))}
    (hR : IsMeasurablePartitionOf Set.univ R)
    (c : Fin N → PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ))
    {θ : ℝ} (hθ : 0 ≤ θ) (σ : Equiv.Perm (Fin N)) :
    worstCasePushforwardDist 2 Set.univ nnLayer10Map μ (quantizedDist μ R c) θ ≤ √10 ∧
    repairedAlg1Bound 2 μ R c θ (fun _ ↦ 0) (fun _ ↦ 10) σ ≤ √10 := by
  have hBound : ∀ k : Fin N,
      ∀ x ∈ (Set.univ : Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ))),
        ‖nnLayer10Map x - nnLayer10Map (c k)‖ ^ (2 : ℝ) ≤ 10 := fun k x _ ↦ by
    rw [Real.rpow_two]
    exact nnLayer10_bounded x (c k)
  simpa only [← Real.sqrt_eq_rpow 10] using
    boundedFunction_theta_saturation (by norm_num : (1 : ℝ) ≤ 2) measurable_nnLayer10Map
      hμ hR c (by norm_num : (0 : ℝ) ≤ 10) hBound hθ σ

/-- Ambiguity-ball contraction for `boundedLinearMap`: since `boundedLinearMap` is globally
`(19 / 20)`-contractive, whenever `0 < θ` and `quantizationError 2 μ R c < (1 / 19 : ℝ) * θ`, the
worst-case pushforward distance to `quantizedDist μ R c` is strictly less than `θ`. -/
theorem boundedLinear_ambiguityBall_shrinks
    {μ : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hμ : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) 2 Set.univ μ)
    {N : ℕ} {R : Fin N → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hR : IsMeasurablePartitionOf Set.univ R)
    (c : Fin N → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
    {θ : ℝ} (hθ : 0 < θ) (hquant : quantizationError 2 μ R c < (1 / 19 : ℝ) * θ) :
    worstCasePushforwardDist 2 Set.univ boundedLinearMap μ (quantizedDist μ R c) θ < θ := by
  have hlip := ambiguityBall_pushforward_bound_of_lipschitz (by norm_num : (1 : ℝ) ≤ 2)
    measurable_boundedLinearMap (by norm_num : (0 : ℝ) ≤ 19 / 20)
    (fun x _ y _ ↦ boundedLinear_contraction x y) hμ hR (c := c) (fun _ ↦ Set.mem_univ _) hθ.le
  have hshrink := contraction_ambiguityBall_shrinks (L := 19 / 20) (by norm_num) (by norm_num) hθ
    (by simpa only [show (1 - (19 / 20 : ℝ)) / (19 / 20) = 1 / 19 by norm_num] using hquant)
  exact hlip.trans_lt hshrink

/-- Separable discrete state approximation trajectory for `mountainCarAdditiveMap` obtained by
independently quantizing the approximate state distribution on `(R_x t, c_x t)` and the additive
noise distribution `μW` on `(R_w t, c_w t)`. -/
def mountainCarApproxStateDist
    (μ₀ μW : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)))
    (N_x : ℕ → ℕ)
    (R_x : ∀ t, Fin (N_x t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)))
    (c_x : ∀ t, Fin (N_x t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
    (N_w : ℕ → ℕ)
    (R_w : ∀ t, Fin (N_w t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)))
    (c_w : ∀ t, Fin (N_w t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    ℕ → Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
  | 0 => μ₀
  | t + 1 =>
    (jointMeasure 2
      (quantizedDist (mountainCarApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t)
        (R_x t) (c_x t))
      (quantizedDist μW (R_w t) (c_w t))).map mountainCarAdditiveMap

/-- Initial-state equation for `mountainCarApproxStateDist`. -/
@[simp]
theorem mountainCarApproxStateDist_zero
    (μ₀ μW : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)))
    (N_x : ℕ → ℕ)
    (R_x : ∀ t, Fin (N_x t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)))
    (c_x : ∀ t, Fin (N_x t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
    (N_w : ℕ → ℕ)
    (R_w : ∀ t, Fin (N_w t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)))
    (c_w : ∀ t, Fin (N_w t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    mountainCarApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w 0 = μ₀ := by
  rfl

/-- One-step recurrence equation for `mountainCarApproxStateDist`. -/
@[simp]
theorem mountainCarApproxStateDist_succ
    (μ₀ μW : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)))
    (N_x : ℕ → ℕ)
    (R_x : ∀ t, Fin (N_x t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)))
    (c_x : ∀ t, Fin (N_x t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
    (N_w : ℕ → ℕ)
    (R_w : ∀ t, Fin (N_w t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)))
    (c_w : ∀ t, Fin (N_w t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) (t : ℕ) :
    mountainCarApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w (t + 1) =
      (jointMeasure 2
        (quantizedDist (mountainCarApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t)
          (R_x t) (c_x t))
        (quantizedDist μW (R_w t) (c_w t))).map mountainCarAdditiveMap := by
  rfl

private lemma lipschitzWith_mountainCarMap :
    LipschitzWith 2 mountainCarMap :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_two, dist_eq_norm, dist_eq_norm]
    exact mountainCar_lipschitz x y

private lemma lipschitzWith_mountainCarAdditiveMap :
    LipschitzWith 3 mountainCarAdditiveMap :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [show ((3 : ℝ≥0) : ℝ) = 3 by norm_num, dist_eq_norm, dist_eq_norm]
    exact mountainCarAdditive_lipschitz z₁ z₂

/-- One-step separable Wasserstein propagation bound for the additive-noise Mountain Car dynamics
`mountainCarAdditiveMap`: combining global `2`-Lipschitz propagation with uniform range saturation
yields `min (2 * (wassersteinDist 2 P_x P_hat_x + quantizationError 2 P_hat_x R_x c_x)) (√6) +
quantizationError 2 P_w R_w c_w`. -/
theorem mountainCar_separable_step_bound
    {P_x P_hat_x P_w : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hPx : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) 2 Set.univ P_x)
    (hPhat_x : IsFiniteMomentProb
      (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) 2 Set.univ P_hat_x)
    (hPw : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) 2 Set.univ P_w)
    {N_x : ℕ} {R_x : Fin N_x → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hRx : IsMeasurablePartitionOf Set.univ R_x)
    (c_x : Fin N_x → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
    {N_w : ℕ} {R_w : Fin N_w → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hRw : IsMeasurablePartitionOf Set.univ R_w)
    (c_w : Fin N_w → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    wassersteinDist 2
        ((jointMeasure 2 P_x P_w).map mountainCarAdditiveMap)
        ((jointMeasure 2 (quantizedDist P_hat_x R_x c_x) (quantizedDist P_w R_w c_w)).map
          mountainCarAdditiveMap) ≤
      min (2 * (wassersteinDist 2 P_x P_hat_x + quantizationError 2 P_hat_x R_x c_x)) (√6) +
        quantizationError 2 P_w R_w c_w := by
  let E₂ := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)
  let _ : IsProbabilityMeasure P_x := hPx.isProbabilityMeasure
  let _ : IsProbabilityMeasure P_hat_x := hPhat_x.isProbabilityMeasure
  let _ : IsProbabilityMeasure P_w := hPw.isProbabilityMeasure
  let qx : Measure E₂ := quantizedDist P_hat_x R_x c_x
  let qw : Measure E₂ := quantizedDist P_w R_w c_w
  let _ : IsProbabilityMeasure qx := isProbabilityMeasure_quantizedDist hRx.2 c_x P_hat_x
  let _ : IsProbabilityMeasure qw := isProbabilityMeasure_quantizedDist hRw.2 c_w P_w
  have hmap (μ ν : Measure E₂) :
      (jointMeasure 2 μ ν).map mountainCarAdditiveMap =
        (μ.prod ν).map (fun z : E₂ × E₂ ↦ mountainCarMap z.1 + id z.2) := by
    rw [jointMeasure_def, Measure.map_map measurable_mountainCarAdditiveMap
      (MeasurableEquiv.toLp (ENNReal.ofReal 2) (E₂ × E₂)).measurable]
    refine congrArg (fun g ↦ (μ.prod ν).map g) (funext fun ⟨x, w⟩ ↦ ?_)
    rw [Function.comp_apply, id_eq, MeasurableEquiv.coe_toLp, mountainCarAdditiveMap_def,
      WithLp.ofLp_toLp]
  rw [hmap P_x P_w, hmap qx qw]
  have hgMom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (P_x.map mountainCarMap) :=
    hPx.hasFiniteMoment.map (fun _ ↦ measurable_edist_right) measurable_mountainCarMap
      lipschitzWith_mountainCarMap
  have hsMom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (P_w.map id) := by
    simpa using hPw.hasFiniteMoment
  have hsep := (separableDynamics_pushforward_bound (by norm_num : (1 : ℝ) ≤ 2) P_x P_hat_x
    hPhat_x.compl_eq_zero P_w P_w hPw.compl_eq_zero measurable_mountainCarMap measurable_id
    hgMom hsMom hRx c_x hRw c_w).2
  have hqx_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) qx :=
    hasFiniteMoment_quantizedDist hRx c_x (ENNReal.ofReal 2) hPhat_x.compl_eq_zero
  have hW_fin : TauCeti.wassersteinEDist (ENNReal.ofReal 2) P_x qx ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hPx.hasFiniteMoment hqx_mom
  have hed : TauCeti.wassersteinEDist (ENNReal.ofReal 2)
      (P_x.map mountainCarMap) (qx.map mountainCarMap) ≤
      ENNReal.ofReal (2 * wassersteinDist 2 P_x qx) := by
    refine (TauCeti.wassersteinEDist_map_le_mul (p := ENNReal.ofReal 2) measurable_edist
      measurable_mountainCarMap lipschitzWith_mountainCarMap P_x qx).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_wassersteinDist hW_fin]
    congr 1
    exact (ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hstate_lip : wassersteinDist 2 (P_x.map mountainCarMap) (qx.map mountainCarMap) ≤
      2 * (wassersteinDist 2 P_x P_hat_x + quantizationError 2 P_hat_x R_x c_x) := by
    have h1 : wassersteinDist 2 (P_x.map mountainCarMap) (qx.map mountainCarMap) ≤
        2 * wassersteinDist 2 P_x qx := by
      rw [wassersteinDist_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (wassersteinDist_nonneg _ _ _)))
    have htri : wassersteinDist 2 P_x qx ≤
        wassersteinDist 2 P_x P_hat_x + quantizationError 2 P_hat_x R_x c_x :=
      (wassersteinDist_triangle (by norm_num : (1 : ℝ) ≤ 2) hPx.hasFiniteMoment
        hPhat_x.hasFiniteMoment hqx_mom).trans
        (add_le_add le_rfl (wassersteinDist_quantizedDist_le (by norm_num) hPhat_x hRx c_x))
    exact h1.trans (mul_le_mul_of_nonneg_left htri (by norm_num))
  have hstate_sat : wassersteinDist 2 (P_x.map mountainCarMap) (qx.map mountainCarMap) ≤ √6 := by
    let θ := wassersteinDist 2 P_x P_hat_x
    have hθ : 0 ≤ θ := wassersteinDist_nonneg _ _ _
    have hmem : P_x ∈ ambiguityBall 2 Set.univ P_hat_x θ := by
      rw [mem_ambiguityBall_iff_real hPhat_x.hasFiniteMoment hθ, wassersteinDist_comm]
      exact ⟨hPx, le_rfl⟩
    have hfin : worstCasePushforwardEDist 2 Set.univ mountainCarMap P_hat_x qx θ ≠ ⊤ :=
      worstCasePushforwardEDist_quantizedDist_ne_top_of_lipschitz (by norm_num)
        measurable_mountainCarMap (by norm_num) (fun x _ y _ ↦ mountainCar_lipschitz x y)
        hPhat_x hRx (fun _ ↦ Set.mem_univ _) hθ
    exact (wassersteinDist_map_le_worstCasePushforwardDist hfin hmem).trans
      (mountainCar_theta_saturation hPhat_x hRx c_x hθ (Equiv.refl _)).1
  have hnoise : wassersteinDist 2 (P_w.map id) (qw.map id) ≤ quantizationError 2 P_w R_w c_w := by
    rw [Measure.map_id, Measure.map_id]
    exact wassersteinDist_quantizedDist_le (by norm_num) hPw hRw c_w
  exact hsep.trans (add_le_add (le_min hstate_lip hstate_sat) hnoise)

/-- Hybrid boundedness vs. pure Lipschitz divergence for the additive-noise Mountain Car system
`mountainCarAdditiveMap`: under uniform state and noise quantization error bounds `ε_x` and `ε_w`,
the `2`-Wasserstein state approximation error of `mountainCarApproxStateDist` remains uniformly
bounded by `√6 + ε_w` for all `t ≥ 1`, in contrast to the pure Lipschitz recurrence
`contractionRecurrenceSeq 2 θ₁ (ε_x + ε_w)` which diverges to `+∞` whenever
`0 < θ₁ + (ε_x + ε_w)`. -/
theorem mountainCar_separable_hybrid_bounded
    {μ₀ μW : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hμ₀ : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) 2 Set.univ μ₀)
    (hμW : IsFiniteMomentProb (E := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) 2 Set.univ μW)
    {N_x : ℕ → ℕ}
    {R_x : ∀ t, Fin (N_x t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hRx : ∀ t, IsMeasurablePartitionOf Set.univ (R_x t))
    (c_x : ∀ t, Fin (N_x t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
    {N_w : ℕ → ℕ}
    {R_w : ∀ t, Fin (N_w t) → Set (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))}
    (hRw : ∀ t, IsMeasurablePartitionOf Set.univ (R_w t))
    (c_w : ∀ t, Fin (N_w t) → PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))
    {ε_x ε_w : ℝ}
    (hquant_x : ∀ t, quantizationError 2
      (mountainCarApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) (R_x t) (c_x t) ≤ ε_x)
    (hquant_w : ∀ t, quantizationError 2 μW (R_w t) (c_w t) ≤ ε_w) :
    (∀ t ≥ 1,
      wassersteinDist 2 (actualStateDist 2 μ₀ μW mountainCarAdditiveMap t)
        (mountainCarApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) ≤ √6 + ε_w) ∧
    (∀ θ₁, 0 < θ₁ + (ε_x + ε_w) →
      Tendsto (contractionRecurrenceSeq 2 θ₁ (ε_x + ε_w)) atTop atTop) := by
  let E₂ := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)
  have hstep_mom {ν₁ ν₂ : Measure E₂}
      (hν₁ : IsFiniteMomentProb 2 Set.univ ν₁) (hν₂ : IsFiniteMomentProb 2 Set.univ ν₂) :
      IsFiniteMomentProb 2 Set.univ ((jointMeasure 2 ν₁ ν₂).map mountainCarAdditiveMap) := by
    have hj := isFiniteMomentProb_jointMeasure hν₁ hν₂
    let _ : IsProbabilityMeasure (jointMeasure 2 ν₁ ν₂) := hj.isProbabilityMeasure
    exact ⟨⟨by rw [Measure.map_apply measurable_mountainCarAdditiveMap MeasurableSet.univ,
      preimage_univ, measure_univ]⟩, by simp,
      hj.hasFiniteMoment.map (fun _ ↦ measurable_edist_right) measurable_mountainCarAdditiveMap
        lipschitzWith_mountainCarAdditiveMap⟩
  have hAct : ∀ t : ℕ, IsFiniteMomentProb 2 Set.univ
      (actualStateDist 2 μ₀ μW mountainCarAdditiveMap t) := by
    intro t
    induction t with
    | zero => exact hμ₀
    | succ t ih => exact hstep_mom ih hμW
  have hHat : ∀ t : ℕ, IsFiniteMomentProb 2 Set.univ
      (mountainCarApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t) := by
    intro t
    induction t with
    | zero => exact hμ₀
    | succ t ih =>
      let Phat := mountainCarApproxStateDist μ₀ μW N_x R_x c_x N_w R_w c_w t
      let _ : IsProbabilityMeasure Phat := ih.isProbabilityMeasure
      let _ : IsProbabilityMeasure μW := hμW.isProbabilityMeasure
      have hqx : IsFiniteMomentProb 2 Set.univ (quantizedDist Phat (R_x t) (c_x t)) :=
        ⟨isProbabilityMeasure_quantizedDist (hRx t).2 (c_x t) Phat, by simp,
          hasFiniteMoment_quantizedDist (hRx t) (c_x t) (ENNReal.ofReal 2) ih.compl_eq_zero⟩
      have hqw : IsFiniteMomentProb 2 Set.univ (quantizedDist μW (R_w t) (c_w t)) :=
        ⟨isProbabilityMeasure_quantizedDist (hRw t).2 (c_w t) μW, by simp,
          hasFiniteMoment_quantizedDist (hRw t) (c_w t) (ENNReal.ofReal 2) hμW.compl_eq_zero⟩
      exact hstep_mom hqx hqw
  have hεx_nn : 0 ≤ ε_x := (quantizationError_nonneg _ _ _ _).trans (hquant_x 0)
  have hεw_nn : 0 ≤ ε_w := (quantizationError_nonneg _ _ _ _).trans (hquant_w 0)
  refine ⟨fun t ht ↦ ?_, fun θ₁ hpos ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [actualStateDist_succ, mountainCarApproxStateDist_succ]
    exact (mountainCar_separable_step_bound (hAct k) (hHat k) hμW (hRx k) (c_x k)
      (hRw k) (c_w k)).trans (add_le_add (min_le_right _ _) (hquant_w k))
  · exact tendsto_atTop_of_one_lt_contractionRecurrenceSeq (by norm_num)
      (add_nonneg hεx_nn hεw_nn) hpos

end TheoreticalMechanisms

/-! ### 2. Continuous Intended-Domain Joint Instantiation -/

section IntendedDomainInstantiation

private lemma piLp2_fin2_norm_le_of_sq_sum
    {z : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hsum : (z 0) ^ 2 + (z 1) ^ 2 ≤ R ^ 2) :
    ‖z‖ ≤ R := by
  have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    have h2 : (ENNReal.ofReal 2).toReal = 2 := by norm_num
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (ENNReal.ofReal 2).toReal), h2, ← Real.rpow_two,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel (by norm_num), Real.rpow_one, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq hR, ← Real.sqrt_sq (norm_nonneg z), hsq]
  exact Real.sqrt_le_sqrt hsum

/-- Continuous uniform probability measure on the unit square `[0, 1]²` in
`PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)`. -/
def μUnif2 : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :=
  (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).map
    (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 2 → ℝ))

/-- Definitional equation for `μUnif2`. -/
theorem μUnif2_def :
    μUnif2 = (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).map
      (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 2 → ℝ)) := by
  rfl

/-- Simultaneous non-atomic instantiation on the continuous uniform measure `μUnif2` over the unit
square in `ℝ²` (`N = 5` cells from a `2 × 2` grid plus tail cell, positive ambiguity radius
`θ = 1 / 10`): `μUnif2` belongs to `IsFiniteMomentProb 2 Set.univ`, assigns mass `1` to
`[0, 1]²` and `0` to every singleton, and simultaneously satisfies the ambiguity-ball bound, the
zero-ambiguity bound, and arbitrary-accuracy discretization convergence for both
`boundedLinearMap` and `mountainCarMap`. -/
theorem intendedDomain_continuous_joint_instantiation :
    let E₂ := PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)
    let R₅ : Fin (2 ^ 2 + 1) → Set E₂ :=
      hypercubeAugmentedPart 2 Set.univ (fun _ : Fin 2 ↦ 0) 1 2
    let c₅ : Fin (2 ^ 2 + 1) → E₂ :=
      hypercubeAugmentedCenter 2 (fun _ : Fin 2 ↦ 0) 1 2 0
    IsFiniteMomentProb 2 (Set.univ : Set E₂) μUnif2 ∧
    μUnif2 (closedHypercube 2 (fun _ : Fin 2 ↦ 0) 1) = 1 ∧
    (∀ x : E₂, μUnif2 {x} = 0) ∧
    IsMeasurablePartitionOf (Set.univ : Set E₂) R₅ ∧
    worstCasePushforwardDist 2 Set.univ boundedLinearMap μUnif2
        (quantizedDist μUnif2 R₅ c₅) (1 / 10) ≤
      (1 * (1 / 10 + quantizationError 2 μUnif2 R₅ c₅) ^ (2 : ℝ) +
        ∑ k : Fin (2 ^ 2 + 1), (μUnif2 (R₅ k)).toReal * 0) ^ (1 / (2 : ℝ)) ∧
    worstCasePushforwardDist 2 Set.univ mountainCarMap μUnif2
        (quantizedDist μUnif2 R₅ c₅) (1 / 10) ≤
      (4 * (1 / 10 + quantizationError 2 μUnif2 R₅ c₅) ^ (2 : ℝ) +
        ∑ k : Fin (2 ^ 2 + 1), (μUnif2 (R₅ k)).toReal * 0) ^ (1 / (2 : ℝ)) ∧
    wassersteinDist 2 (μUnif2.map boundedLinearMap) ((quantizedDist μUnif2 R₅ c₅).map
        boundedLinearMap) ≤
      (∑ k : Fin (2 ^ 2 + 1), 1 * (∫ x in R₅ k, ‖x - c₅ k‖ ^ (2 : ℝ) ∂μUnif2) +
        ∑ k : Fin (2 ^ 2 + 1), (μUnif2 (R₅ k)).toReal * 0) ^ (1 / (2 : ℝ)) ∧
    wassersteinDist 2 (μUnif2.map mountainCarMap) ((quantizedDist μUnif2 R₅ c₅).map
        mountainCarMap) ≤
      (∑ k : Fin (2 ^ 2 + 1), 4 * (∫ x in R₅ k, ‖x - c₅ k‖ ^ (2 : ℝ) ∂μUnif2) +
        ∑ k : Fin (2 ^ 2 + 1), (μUnif2 (R₅ k)).toReal * 0) ^ (1 / (2 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      (∃ (N : ℕ) (_ : 0 < N) (R : Fin N → Set E₂) (c : Fin N → E₂) (W : ℝ),
        0 ≤ W ∧ SolvesMainProblem 2 Set.univ boundedLinearMap μUnif2 (1 / 10) ε W R c) ∧
      (∃ (N : ℕ) (_ : 0 < N) (R : Fin N → Set E₂) (c : Fin N → E₂) (W : ℝ),
        0 ≤ W ∧ SolvesMainProblem 2 Set.univ mountainCarMap μUnif2 (1 / 10) ε W R c)) := by
  intro E₂ R₅ c₅
  let ν₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν₁_univ : ν₁ Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  let _ : IsProbabilityMeasure ν₁ := ⟨hν₁_univ⟩
  let eLp := MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 2 → ℝ)
  have hμ_prob : IsProbabilityMeasure μUnif2 :=
    ⟨by rw [μUnif2_def, MeasurableEquiv.map_apply, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure μUnif2 := hμ_prob
  have hcube : μUnif2 (closedHypercube 2 (fun _ : Fin 2 ↦ 0) 1) = 1 := by
    rw [μUnif2_def, MeasurableEquiv.map_apply]
    have hpre : eLp ⁻¹' closedHypercube 2 (fun _ : Fin 2 ↦ 0) 1 =
        Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_preimage, closedHypercube_def, Set.mem_ofPred_eq, zero_add, Set.mem_pi,
        Set.mem_univ, forall_const, eLp, MeasurableEquiv.toLp_apply]
    have hIcc : ν₁ (Set.Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; norm_num
    rw [hpre, Measure.pi_pi, Fin.prod_univ_two, hIcc, mul_one]
  have hatom : ∀ x : E₂, μUnif2 {x} = 0 := fun x ↦ by
    rw [μUnif2_def, MeasurableEquiv.map_apply]
    have hpre : eLp ⁻¹' {x} = Set.univ.pi fun i : Fin 2 ↦ {x.ofLp i} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const,
        eLp, MeasurableEquiv.toLp_apply]
      exact ⟨fun h i ↦ congrArg (fun z : E₂ ↦ z.ofLp i) h, fun h ↦ by ext i; exact h i⟩
    have h0 : ν₁ {x.ofLp 0} = 0 :=
      nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    rw [hpre, Measure.pi_pi, Fin.prod_univ_two, h0, zero_mul]
  have hQ_meas : MeasurableSet (closedHypercube 2 (fun _ : Fin 2 ↦ 0) 1) := by
    have heq : closedHypercube 2 (fun _ : Fin 2 ↦ 0) 1 =
        ⋂ m : Fin 2, (fun x : E₂ ↦ x m) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x; simp [closedHypercube_def]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply _ _ m).measurable
  have hQc : μUnif2 (closedHypercube 2 (fun _ : Fin 2 ↦ 0) 1)ᶜ = 0 :=
    (prob_compl_eq_zero_iff hQ_meas).2 hcube
  have hQ_bdd : Bornology.IsBounded (closedHypercube 2 (fun _ : Fin 2 ↦ 0) 1) := by
    refine (Metric.isBounded_closedBall (x := (0 : E₂)) (r := √2)).subset fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine piLp2_fin2_norm_le_of_sq_sum (Real.sqrt_nonneg 2) ?_
    rw [Real.sq_sqrt (by norm_num)]
    rw [mem_closedHypercube_iff] at hy
    have hy0 := hy 0
    have hy1 := hy 1
    nlinarith [hy0.1, hy0.2, hy1.1, hy1.2]
  have hfinMom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μUnif2 :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E₂) hQ_bdd (mem_ae_iff.2 hQc)
  have hμ_fin : IsFiniteMomentProb 2 (Set.univ : Set E₂) μUnif2 :=
    (isFiniteMomentProb_def 2 Set.univ μUnif2).2 ⟨hμ_prob, by simp, hfinMom⟩
  obtain ⟨hR₅, _⟩ := hypercubeAugmentedPart_isMeasurablePartitionOf 2
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set E₂)) (fun _ : Fin 2 ↦ 0)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 0 < 2) (Set.subset_univ _) (Set.mem_univ (0 : E₂))
  have hlin_bl_glob : HasGlobalNormLinearization 2 Set.univ boundedLinearMap c₅
      (fun _ ↦ 1) (fun _ ↦ 0) := by
    rw [hasGlobalNormLinearization_def]
    refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun k x _ ↦ ?_⟩
    rw [one_mul, add_zero, Real.rpow_two, Real.rpow_two]
    have h := boundedLinear_lipschitz x (c₅ k)
    rw [one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hlin_mc_glob : HasGlobalNormLinearization 2 Set.univ mountainCarMap c₅
      (fun _ ↦ 4) (fun _ ↦ 0) := by
    rw [hasGlobalNormLinearization_def]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun k x _ ↦ ?_⟩
    rw [add_zero, Real.rpow_two, Real.rpow_two]
    have h := pow_le_pow_left₀ (norm_nonneg _) (mountainCar_lipschitz x (c₅ k)) 2
    linarith
  have hlin_bl_loc : HasLocalNormLinearization 2 R₅ boundedLinearMap c₅
      (fun _ ↦ 1) (fun _ ↦ 0) := by
    rw [hasLocalNormLinearization_def]
    exact ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun k x _ ↦ hlin_bl_glob.2.2 k x trivial⟩
  have hlin_mc_loc : HasLocalNormLinearization 2 R₅ mountainCarMap c₅
      (fun _ ↦ 4) (fun _ ↦ 0) := by
    rw [hasLocalNormLinearization_def]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun k x _ ↦ hlin_mc_glob.2.2 k x trivial⟩
  have hsup1 : Finset.univ.sup'
      ⟨⟨0, pos_of_isFiniteMomentProb_isPartitionOf hμ_fin hR₅.1⟩, Finset.mem_univ _⟩
      (fun _ : Fin (2 ^ 2 + 1) ↦ (1 : ℝ)) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin (2 ^ 2 + 1) ↦ (1 : ℝ)) (Finset.mem_univ 0))
  have hsup4 : Finset.univ.sup'
      ⟨⟨0, pos_of_isFiniteMomentProb_isPartitionOf hμ_fin hR₅.1⟩, Finset.mem_univ _⟩
      (fun _ : Fin (2 ^ 2 + 1) ↦ (4 : ℝ)) = 4 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin (2 ^ 2 + 1) ↦ (4 : ℝ)) (Finset.mem_univ 0))
  have hwc_bl := ambiguityBall_pushforward_bound (by norm_num : (1 : ℝ) ≤ 2)
    measurable_boundedLinearMap hμ_fin hR₅ c₅ hlin_bl_glob (by norm_num : (0 : ℝ) ≤ 1 / 10)
  dsimp only at hwc_bl
  rw [hsup1] at hwc_bl
  have hwc_mc := ambiguityBall_pushforward_bound (by norm_num : (1 : ℝ) ≤ 2)
    measurable_mountainCarMap hμ_fin hR₅ c₅ hlin_mc_glob (by norm_num : (0 : ℝ) ≤ 1 / 10)
  dsimp only at hwc_mc
  rw [hsup4] at hwc_mc
  refine ⟨hμ_fin, hcube, hatom, hR₅, hwc_bl, hwc_mc,
    zeroAmbiguity_pushforward_bound (by norm_num) measurable_boundedLinearMap hμ_fin hR₅ c₅
      hlin_bl_loc,
    zeroAmbiguity_pushforward_bound (by norm_num) measurable_mountainCarMap hμ_fin hR₅ c₅
      hlin_mc_loc,
    fun ε hε ↦ ⟨exists_solvesMainProblem_univ (by norm_num) measurable_boundedLinearMap
      zero_le_one boundedLinear_lipschitz hμ_fin (by norm_num) hε,
      exists_solvesMainProblem_univ (by norm_num) measurable_mountainCarMap (by norm_num)
        mountainCar_lipschitz hμ_fin (by norm_num) hε⟩⟩

/-- Strict $\theta \downarrow 0$ conservatism gap witness (Subsection 5.2): for
$\mathbb{P} = \delta_0$, $\mathcal{R}_1 = (-\infty, 1]$, $\mathcal{R}_2 = (1, \infty)$,
$c = (1, 2)$, $f(x) = \max(0, x - 1)$, and $\rho = 2$, the $\theta \downarrow 0$ limit of the
global-linearization bound equals `1`, whereas the local-linearization bound equals `0` (matching
the exact pushforward `2`-Wasserstein error). -/
theorem thm51_zero_limit_strictly_gt_thm52_witness :
    let μ : Measure ℝ := Measure.dirac 0
    let R : Fin 2 → Set ℝ := ![{x | x ≤ 1}, {x | 1 < x}]
    let c : Fin 2 → ℝ := ![1, 2]
    let f : ℝ → ℝ := fun x ↦ max 0 (x - 1)
    let αGlob : Fin 2 → ℝ := ![1, 1]
    let αLoc : Fin 2 → ℝ := ![0, 1]
    let β : Fin 2 → ℝ := ![0, 0]
    IsFiniteMomentProb 2 Set.univ μ ∧
    IsMeasurablePartitionOf Set.univ R ∧
    Measurable f ∧
    HasGlobalNormLinearization 2 Set.univ f c αGlob β ∧
    HasLocalNormLinearization 2 R f c αLoc β ∧
    (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ αGlob *
        (0 + quantizationError 2 μ R c) ^ (2 : ℝ) +
      ∑ k : Fin 2, (μ (R k)).toReal * β k) ^ (1 / (2 : ℝ)) = 1 ∧
    (∑ k : Fin 2, αLoc k * (∫ x in R k, ‖x - c k‖ ^ (2 : ℝ) ∂μ) +
      ∑ k : Fin 2, (μ (R k)).toReal * β k) ^ (1 / (2 : ℝ)) = 0 ∧
    0 < (1 : ℝ) ∧
    wassersteinDist 2 (μ.map f) ((quantizedDist μ R c).map f) = 0 := by
  intro μ R c f αGlob αLoc β
  have hμ : IsFiniteMomentProb 2 Set.univ μ :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hR : IsMeasurablePartitionOf Set.univ R := by
    refine ⟨⟨fun _ _ _ ↦ trivial, ?_, ?_⟩, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ≤ 1
      · exact ⟨0, hx⟩
      · exact ⟨1, lt_of_not_ge hx⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact Set.disjoint_left.2 fun x h1 h2 ↦ by dsimp [R] at h1 h2; linarith
      · exact Set.disjoint_left.2 fun x h1 h2 ↦ by dsimp [R] at h1 h2; linarith
    · intro i
      fin_cases i
      · exact measurableSet_Iic
      · exact measurableSet_Ioi
  have hf : Measurable f := measurable_const.max (measurable_id.sub_const 1)
  have hf_lip : ∀ x y : ℝ, |f x - f y| ≤ |x - y| := fun x y ↦ by
    dsimp only [f]
    rcases le_total 0 (x - 1) with hx | hx <;> rcases le_total 0 (y - 1) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, show (x - 1) - (y - 1) = x - y by ring]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith : 0 ≤ x - y)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith : x - y ≤ 0)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  have hlin_glob : HasGlobalNormLinearization 2 Set.univ f c αGlob β := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [αGlob],
      fun k ↦ by fin_cases k <;> norm_num [β], fun k x _ ↦ ?_⟩
    have hαk : αGlob k = 1 := by fin_cases k <;> rfl
    have hβk : β k = 0 := by fin_cases k <;> rfl
    rw [hαk, hβk, one_mul, add_zero, Real.rpow_two, Real.rpow_two, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hf_lip x (c k)) 2
    rw [sq_abs, sq_abs] at hsq
    exact hsq
  have hlin_loc : HasLocalNormLinearization 2 R f c αLoc β := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [αLoc],
      fun k ↦ by fin_cases k <;> norm_num [β], fun k x hx ↦ ?_⟩
    fin_cases k <;> dsimp only
    · have hfx : f x = 0 := max_eq_left (sub_nonpos.2 hx)
      have hfc : f (c 0) = 0 := by simp [f, c]
      simp [hfx, hfc, αLoc, β]
    · change ‖f x - f (c 1)‖ ^ (2 : ℝ) ≤ αLoc 1 * ‖x - c 1‖ ^ (2 : ℝ) + β 1
      have hα1 : αLoc 1 = 1 := rfl
      have hβ1 : β 1 = 0 := rfl
      rw [hα1, hβ1, one_mul, add_zero, Real.rpow_two, Real.rpow_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hf_lip x (c 1)) 2
      rw [sq_abs, sq_abs] at hsq
      exact hsq
  have h0R0 : (0 : ℝ) ∈ R 0 := by dsimp [R]; norm_num
  have h0R1 : (0 : ℝ) ∉ R 1 := by dsimp [R]; norm_num
  have hres0 : μ.restrict (R 0) = Measure.dirac 0 := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter (hR.2 0)),
      Measure.dirac_apply' _ hs]
    by_cases h0s : (0 : ℝ) ∈ s <;> simp [h0s, h0R0]
  have hres1 : μ.restrict (R 1) = 0 := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter (hR.2 1))]
    simp [h0R1]
  have hint0 : ∫ x in R 0, ‖x - c 0‖ ^ (2 : ℝ) ∂μ = 1 := by
    rw [hres0, integral_dirac]
    simp [c]
  have hint1 : ∫ x in R 1, ‖x - c 1‖ ^ (2 : ℝ) ∂μ = 0 := by
    rw [hres1, integral_zero_measure]
  have hqe : quantizationError 2 μ R c = 1 := by
    rw [quantizationError_def, Fin.sum_univ_two, hint0, hint1, add_zero, Real.one_rpow]
  have hsup : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ αGlob = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> norm_num [αGlob])
      (Finset.le_sup' αGlob (Finset.mem_univ 0))
  have hbound51 :
      (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ αGlob *
          (0 + quantizationError 2 μ R c) ^ (2 : ℝ) +
        ∑ k : Fin 2, (μ (R k)).toReal * β k) ^ (1 / (2 : ℝ)) = 1 := by
    rw [hsup, hqe, Fin.sum_univ_two]
    norm_num [β]
  have hbound52 :
      (∑ k : Fin 2, αLoc k * (∫ x in R k, ‖x - c k‖ ^ (2 : ℝ) ∂μ) +
        ∑ k : Fin 2, (μ (R k)).toReal * β k) ^ (1 / (2 : ℝ)) = 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hint0, hint1]
    norm_num [αLoc, β]
  have hwass : wassersteinDist 2 (μ.map f) ((quantizedDist μ R c).map f) = 0 :=
    le_antisymm ((zeroAmbiguity_pushforward_bound (by norm_num) hf hμ hR c hlin_loc).trans_eq
      hbound52) (wassersteinDist_nonneg _ _ _)
  exact ⟨hμ, hR, hf, hlin_glob, hlin_loc, hbound51, hbound52, zero_lt_one, hwass⟩

private lemma piLp2_fin3_norm_le_of_sq_sum
    {z : PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hsum : (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 ≤ R ^ 2) :
    ‖z‖ ≤ R := by
  have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
    have h2 : (ENNReal.ofReal 2).toReal = 2 := by norm_num
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (ENNReal.ofReal 2).toReal), h2, ← Real.rpow_two,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel (by norm_num), Real.rpow_one, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq hR, ← Real.sqrt_sq (norm_nonneg z), hsq]
  exact Real.sqrt_le_sqrt hsum

/-- Continuous uniform probability measure on the unit cube `[0, 1]³` in
`PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)`. -/
def μUnif3 : Measure (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)) :=
  (Measure.pi fun _ : Fin 3 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).map
    (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 3 → ℝ))

/-- Definitional equation for `μUnif3`. -/
theorem μUnif3_def :
    μUnif3 = (Measure.pi fun _ : Fin 3 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).map
      (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 3 → ℝ)) := by
  rfl

/-- End-to-end non-atomic multi-step instantiation for the `3`-dimensional neural-network layer
dynamics `nnLayer3Step` with continuous uniform initial and noise distributions `μUnif3` on
`X₃ = [0, 1]³`, single-cell partition `R t 0 = X₃ × X₃` centered at `0`, uniform quantization error
bound `√6`, inductive `errorDynamicsSeq` bound, nonasymptotic geometric bound, and steady-state
`limsup` bound `((√37 / 8) / (1 - √37 / 8)) * √6`. -/
theorem nnLayer3_continuous_joint_instantiation :
    let E₃ := PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)
    let Z₃ := WithLp (ENNReal.ofReal 2) (E₃ × E₃)
    let X₃ : Set E₃ := closedHypercube 2 (fun _ : Fin 3 ↦ 0) 1
    let N : ℕ → ℕ := fun _ ↦ 1
    let R : ∀ t, Fin (N t) → Set Z₃ := fun _ _ ↦ jointStateNoiseSet 2 X₃ X₃
    let c : ∀ t, Fin (N t) → Z₃ := fun _ _ ↦ 0
    IsFiniteMomentProb 2 X₃ μUnif3 ∧
    μUnif3 X₃ = 1 ∧
    (∀ x : E₃, μUnif3 {x} = 0) ∧
    (∀ z ∈ jointStateNoiseSet 2 X₃ X₃, nnLayer3Step z ∈ X₃) ∧
    (∀ t, IsMeasurablePartitionOf (jointStateNoiseSet 2 X₃ X₃) (R t)) ∧
    (∀ t k, c t k ∈ jointStateNoiseSet 2 X₃ X₃) ∧
    (∀ t, quantizationError 2 (approxJointDist 2 μUnif3 μUnif3 nnLayer3Step N R c t)
      (R t) (c t) ≤ √6) ∧
    (∀ t : ℕ,
      wassersteinDist 2 (actualStateDist 2 μUnif3 μUnif3 nnLayer3Step t)
        (approxStateDist 2 μUnif3 μUnif3 nnLayer3Step N R c t) ≤
      errorDynamicsSeq 2 μUnif3 μUnif3 nnLayer3Step N R c
        (fun _ _ ↦ (√37 / 8) ^ (2 : ℝ)) (fun _ _ ↦ 0) (√6) t) ∧
    (∀ t ≥ 1,
      wassersteinDist 2 (actualStateDist 2 μUnif3 μUnif3 nnLayer3Step t)
        (approxStateDist 2 μUnif3 μUnif3 nnLayer3Step N R c t) ≤
      ((√37 / 8) * (1 - (√37 / 8) ^ t) / (1 - √37 / 8)) * √6) ∧
    Filter.limsup (fun t : ℕ ↦
      (wassersteinDist 2 (actualStateDist 2 μUnif3 μUnif3 nnLayer3Step t)
        (approxStateDist 2 μUnif3 μUnif3 nnLayer3Step N R c t) : EReal)) atTop ≤
      ((((√37 / 8 : ℝ) / (1 - √37 / 8)) * √6 : ℝ) : EReal) := by
  intro E₃ Z₃ X₃ N R c
  let ν₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν₁_univ : ν₁ Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  let _ : IsProbabilityMeasure ν₁ := ⟨hν₁_univ⟩
  let eLp := MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 3 → ℝ)
  have hμ_prob : IsProbabilityMeasure μUnif3 :=
    ⟨by rw [μUnif3_def, MeasurableEquiv.map_apply, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure μUnif3 := hμ_prob
  have hcube : μUnif3 X₃ = 1 := by
    rw [μUnif3_def, MeasurableEquiv.map_apply]
    have hpre : eLp ⁻¹' X₃ = Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1 := by
      ext y
      simp only [X₃, Set.mem_preimage, closedHypercube_def, Set.mem_ofPred_eq, zero_add,
        Set.mem_pi, Set.mem_univ, forall_const, eLp, MeasurableEquiv.toLp_apply]
    have hIcc : ν₁ (Set.Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; norm_num
    rw [hpre, Measure.pi_pi, Fin.prod_univ_three, hIcc, mul_one, mul_one]
  have hatom : ∀ x : E₃, μUnif3 {x} = 0 := fun x ↦ by
    rw [μUnif3_def, MeasurableEquiv.map_apply]
    have hpre : eLp ⁻¹' {x} = Set.univ.pi fun i : Fin 3 ↦ {x.ofLp i} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const,
        eLp, MeasurableEquiv.toLp_apply]
      exact ⟨fun h i ↦ congrArg (fun z : E₃ ↦ z.ofLp i) h, fun h ↦ by ext i; exact h i⟩
    have h0 : ν₁ {x.ofLp 0} = 0 :=
      nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    rw [hpre, Measure.pi_pi, Fin.prod_univ_three, h0, zero_mul, zero_mul]
  have hX₃_meas : MeasurableSet X₃ := by
    have heq : X₃ = ⋂ m : Fin 3, (fun x : E₃ ↦ x m) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [X₃, closedHypercube_def, zero_add, Set.mem_iInter, Set.mem_preimage]
      exact Iff.rfl
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply _ _ m).measurable
  have hX₃c : μUnif3 X₃ᶜ = 0 := (prob_compl_eq_zero_iff hX₃_meas).2 hcube
  have hX₃_norm_sq : ∀ x ∈ X₃, ‖x‖ ^ 2 ≤ 3 := fun x hx ↦ by
    have hle : ‖x‖ ≤ √3 := by
      refine piLp2_fin3_norm_le_of_sq_sum (Real.sqrt_nonneg 3) ?_
      rw [Real.sq_sqrt (by norm_num)]
      rw [mem_closedHypercube_iff] at hx
      have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
      nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, hx2.1, hx2.2]
    calc ‖x‖ ^ 2 ≤ (√3) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle 2
      _ = 3 := Real.sq_sqrt (by norm_num)
  have hX₃_bdd : Bornology.IsBounded X₃ := by
    refine (Metric.isBounded_closedBall (x := (0 : E₃)) (r := √3)).subset fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg y)]
    exact Real.sqrt_le_sqrt (hX₃_norm_sq y hy)
  have hfinMom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μUnif3 :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E₃) hX₃_bdd (mem_ae_iff.2 hX₃c)
  have hμ_fin : IsFiniteMomentProb 2 X₃ μUnif3 := ⟨hμ_prob, hX₃c, hfinMom⟩
  have hfX : ∀ z ∈ jointStateNoiseSet 2 X₃ X₃, nnLayer3Step z ∈ X₃ := fun z _ m ↦ by
    rw [nnLayer3Step_def]
    exact ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le.trans (by norm_num)⟩
  have hJ_meas : MeasurableSet (jointStateNoiseSet 2 X₃ X₃) :=
    measurableSet_jointStateNoiseSet 2 hX₃_meas hX₃_meas
  have hR : ∀ t, IsMeasurablePartitionOf (jointStateNoiseSet 2 X₃ X₃) (R t) := fun t ↦
    ⟨⟨fun _ _ h ↦ h, Set.iUnion_const _, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩,
      fun _ ↦ hJ_meas⟩
  have h0X₃ : (0 : E₃) ∈ X₃ := fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hc : ∀ t k, c t k ∈ jointStateNoiseSet 2 X₃ X₃ := fun _ _ ↦ ⟨h0X₃, h0X₃⟩
  have hApp := isFiniteMomentProb_approxStateDist hμ_fin hμ_fin measurable_nnLayer3Step hfX hR hc
  have hquant : ∀ t,
      quantizationError 2 (approxJointDist 2 μUnif3 μUnif3 nnLayer3Step N R c t) (R t) (c t) ≤
        √6 := by
    intro t
    let Phat := approxJointDist 2 μUnif3 μUnif3 nnLayer3Step N R c t
    have hPhat : IsFiniteMomentProb 2 (jointStateNoiseSet 2 X₃ X₃) Phat :=
      isFiniteMomentProb_jointMeasure (hApp t) hμ_fin
    let _ : IsProbabilityMeasure Phat := hPhat.isProbabilityMeasure
    have hpt_sq : ∀ z ∈ R t 0, ‖z - c t 0‖ ^ (2 : ℝ) ≤ 6 := fun z hz ↦ by
      rw [mem_jointStateNoiseSet_iff] at hz
      have h2 : (ENNReal.ofReal 2).toReal = 2 := by norm_num
      have hz_sq : ‖z‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 := by
        rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (ENNReal.ofReal 2).toReal), h2,
          ← Real.rpow_two, ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _)),
          one_div_mul_cancel (by norm_num), Real.rpow_one]
        norm_cast
      have hsub : ‖z - c t 0‖ ^ (2 : ℝ) = ‖z‖ ^ 2 := by
        change ‖z - 0‖ ^ (2 : ℝ) = ‖z‖ ^ 2
        rw [sub_zero, Real.rpow_two]
      rw [hsub, hz_sq]
      linarith [hX₃_norm_sq z.ofLp.1 hz.1, hX₃_norm_sq z.ofLp.2 hz.2]
    have hint_le : ∫ z in R t 0, ‖z - c t 0‖ ^ (2 : ℝ) ∂Phat ≤ 6 := by
      have hint1 : IntegrableOn (fun z : Z₃ ↦ ‖z - c t 0‖ ^ (2 : ℝ)) (R t 0) Phat :=
        (integrable_norm_sub_rpow (by norm_num) hPhat.hasFiniteMoment (c t 0)).integrableOn
      have hint2 : IntegrableOn (fun _ : Z₃ ↦ (6 : ℝ)) (R t 0) Phat :=
        integrableOn_const (hs := measure_ne_top Phat _)
      refine (setIntegral_mono_on hint1 hint2 ((hR t).2 0) hpt_sq).trans ?_
      rw [setIntegral_const, smul_eq_mul]
      change (Phat (R t 0)).toReal * 6 ≤ 6
      have hprob_le : (Phat (R t 0)).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := Phat) (s := R t 0))
      nlinarith [ENNReal.toReal_nonneg (a := Phat (R t 0))]
    rw [quantizationError_def, Fin.sum_univ_one, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint_le
      (by norm_num)
  have hlin_glob : ∀ t,
      HasGlobalNormLinearization 2 (jointStateNoiseSet 2 X₃ X₃) nnLayer3Step (c t)
        (fun _ ↦ (√37 / 8) ^ (2 : ℝ)) (fun _ ↦ 0) := fun t ↦
    ⟨fun _ ↦ Real.rpow_nonneg (by positivity) 2, fun _ ↦ le_rfl, fun k z _ ↦ by
      rw [add_zero, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (nnLayer3_contraction z (c t k)) (by norm_num)⟩
  have hlin0 : HasLocalNormLinearization 2 (R 0) nnLayer3Step (c 0)
      (fun _ ↦ (√37 / 8) ^ (2 : ℝ)) (fun _ ↦ 0) :=
    ⟨(hlin_glob 0).1, (hlin_glob 0).2.1, fun k z hz ↦ (hlin_glob 0).2.2 k z hz⟩
  have hL1 : (√37 / 8 : ℝ) < 1 := by
    rw [div_lt_one (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have herr_seq := dynamicalSystem_error_bound (by norm_num : (1 : ℝ) ≤ 2) hμ_fin hμ_fin
    measurable_nnLayer3Step hfX hR hc hlin0 (fun t _ ↦ hlin_glob t) hquant
  have hnonasymp : ∀ t ≥ 1,
      wassersteinDist 2 (actualStateDist 2 μUnif3 μUnif3 nnLayer3Step t)
        (approxStateDist 2 μUnif3 μUnif3 nnLayer3Step N R c t) ≤
      ((√37 / 8) * (1 - (√37 / 8) ^ t) / (1 - √37 / 8)) * √6 := fun t ht ↦
    (dynamicalSystem_lipschitz_nonasymptotic (by norm_num : (1 : ℝ) ≤ 2) hμ_fin hμ_fin
      measurable_nnLayer3Step hfX (by positivity) hL1
      (fun z₁ _ z₂ _ ↦ nnLayer3_contraction z₁ z₂) hR hc hquant t ht).1
  have hlimsup := nnLayer3_errorDynamics_converges hμ_fin hμ_fin hfX hR hc hquant
  exact ⟨hμ_fin, hcube, hatom, hfX, hR, hc, hquant, herr_seq, hnonasymp, hlimsup⟩

end IntendedDomainInstantiation

end Papers.arxiv_2506_08689
