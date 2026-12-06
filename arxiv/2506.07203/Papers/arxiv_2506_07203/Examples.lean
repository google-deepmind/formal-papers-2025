module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Piljae Jang, "Adaptive
   Consensus with Exponential Decay", arXiv:2506.07203 (v1), https://arxiv.org/abs/2506.07203v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07203.Defs
public import Papers.arxiv_2506_07203.ExponentialConsensus
public import Papers.arxiv_2506_07203.Krasovskii
public import Papers.arxiv_2506_07203.QuantizedDecay
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Sub-Threshold Coupling Gain Counterexamples and Universal Threshold Sharpness

This module formalizes exact sharpness of the coupling-gain threshold
`1 / (2 * G.algebraicConnectivity) ≤ α` under standard Lean axioms for Woocheol Choi and Piljae
Jang, *Adaptive Consensus with Exponential Decay*, `arXiv:2506.07203v1`:

1. **Concrete two-agent unquantized and quantized counterexamples (`errataGraph`)**:
   On the connected two-agent complete graph `errataGraph` (`errataGraph.algebraicConnectivity = 2`)
   with unstable but controllable scalar agent pair `(errataA, errataB) = (1, 1)`, positive-definite
   CARE solution `errataP = 1 + √2`, bounded continuous regressor `errataPhi` satisfying Concurrent
   Learning Condition 1, and sub-threshold positive coupling gain
   `errataAlpha = 1 / (4 * (1 + √2)) < 1 / (2 * errataGraph.algebraicConnectivity)`:
   - `counterexample_thm1_small_alpha` exhibits a smooth closed-loop trajectory satisfying every
     standing and local assumption of the unquantized protocol whose inter-agent state difference
     grows exponentially as `4 * exp(t / 2)` (`configDiam → +∞`, refuting asymptotic consensus).
   - `counterexample_thm2_small_alpha` proves that for every quantization step `σ > 0`, a global
     forward Krasovskii solution exists from symmetric initial states `(±max 2 (3σ), 0)` and
     **every** global Krasovskii solution from that initial state satisfies
     `(2 * R₀ - σ) * exp(t / 2) + σ ≤ x₀(t) - x₁(t)` for all `t ≥ 0` (`configDiam → +∞`, refuting
     practical `O(σ)` consensus).
2. **Universal threshold sharpness on every connected graph (`exists_blowup_of_lt_threshold`)**:
   For **every** `n ≥ 2`, **every** connected undirected graph `G : SimpleGraph (Fin n)`, and
   **every** `0 < α < 1 / (2 * G.algebraicConnectivity)`, `exists_blowup_of_lt_threshold` constructs
   a scalar stabilizable pair `(A, B)`, positive-definite CARE solution `P`, bounded continuous
   regressor `Φ` satisfying Condition 1, and an exact classical closed-loop trajectory `(x, θHat)`
   aligned with a unit Fiedler eigenvector of `G.lapMatrix ℝ` whose configuration diameter diverges
   exponentially to `+∞` (`¬ Dynamics.ConvergesToConsensus`).

## Main declarations

- **Two-agent sub-threshold counterexample system**:
  `errataGraph`, `errataGraph_connected`, `algebraicConnectivity_errataGraph`, `errataA`, `errataB`,
  `errataP`, `isControllable_errataA_errataB`, `isContinuousStabilizable_errataA_errataB`,
  `isConsensusARE_errata`, `errataPhi`, `continuous_errataPhi`, `isBounded_range_errataPhi`,
  `errataTHist`, `errataXHist`, `isConditionOne_errataPhi`, `errataTheta`, `errataAlpha`,
  `errataAlpha_pos`, `errataAlpha_lt_threshold`, `counterexample_thm1_small_alpha`,
  `counterexample_thm2_small_alpha`.
- **Universal sharpness for every connected graph and every sub-threshold coupling gain**:
  `exists_blowup_of_lt_threshold`.

## Source correspondence

Corresponds to `AdCL_v7.tex` (`arXiv:2506.07203v1`), Sections 2–4
coupling-gain threshold sharpness (`\label{thm-1}`, lines 202, 235–241, 322,
369–379, 442). The Section 5 five-agent simulation benchmark lives in
`Papers.arxiv_2506_07203.Simulation`.

## Formalization notes

- The statements of Theorem 2.2 (`\label{thm-1}`, lines 235–241) and Theorem 4.1 (`\label{thm-2}`,
  lines 369–379) require only `α > 0` from line 202, whereas their Lyapunov proofs invoke
  `α ≥ 1 / (2 * G.algebraicConnectivity)` at lines 322 and 442; `counterexample_thm1_small_alpha`,
  `counterexample_thm2_small_alpha`, and `exists_blowup_of_lt_threshold` confirm that the threshold
  `1 / (2 * G.algebraicConnectivity) ≤ α` is sharp on every connected graph.
-/

@[expose] public section

namespace Papers.arxiv_2506_07203

open Filter MeasureTheory Metric PaperLib Set
open scoped Matrix Topology Matrix.Norms.Elementwise

section PrivateHelpers

private lemma posDef_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (h0 : 0 < M 0 0) : M.PosDef := by
  have hsymm : M.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext <| Fin.forall_fin_one.mpr h)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  calc x 0 * (M 0 0 * x 0) = M 0 0 * x 0 ^ 2 := by ring
    _ > 0 := mul_pos h0 (sq_pos_of_ne_zero hx0)

private lemma tendsto_const_mul_exp_div_two_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c * Real.exp (t / 2)) atTop atTop :=
  Tendsto.const_mul_atTop hc (Real.tendsto_exp_atTop.comp
    (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id))

end PrivateHelpers

/-! ## 1. Sub-Threshold Coupling Gain Counterexamples (`0 < α < 1 / (2 * G.algebraicConnectivity)`)
-/

section SubThresholdCounterexamples

/-- Complete two-agent undirected communication graph on `Fin 2`. -/
def errataGraph : SimpleGraph (Fin 2) := ⊤

theorem errataGraph_def : errataGraph = ⊤ := rfl

@[simp, grind =]
lemma errataGraph_adj (i j : Fin 2) : errataGraph.Adj i j ↔ i ≠ j := by
  rw [errataGraph_def]; exact SimpleGraph.top_adj i j

instance instDecidableRelErrataGraphAdj : DecidableRel errataGraph.Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j) (errataGraph_adj i j).symm

/-- `errataGraph` is connected. -/
theorem errataGraph_connected : errataGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨0, Fin.forall_fin_two.mpr
    ⟨SimpleGraph.Reachable.refl 0, (errataGraph_adj 0 1 |>.mpr (by decide)).reachable⟩⟩

private lemma sum_errataGraph_adj_zero (u : Fin 2 → Fin 1 → ℝ) :
    (∑ j : Fin 2, errataGraph.adjMatrix ℝ 0 j • (u 0 - u j)) 0 = u 0 0 - u 1 0 := by
  simp [Fin.sum_univ_two, SimpleGraph.adjMatrix_apply]

private lemma sum_errataGraph_adj_one (u : Fin 2 → Fin 1 → ℝ) :
    (∑ j : Fin 2, errataGraph.adjMatrix ℝ 1 j • (u 1 - u j)) 0 = u 1 0 - u 0 0 := by
  simp [Fin.sum_univ_two, SimpleGraph.adjMatrix_apply]

/-- The algebraic connectivity of the two-vertex complete graph `errataGraph` equals `2`. -/
theorem algebraicConnectivity_errataGraph : errataGraph.algebraicConnectivity = 2 := by
  have hleast := isLeast_rayleigh_algebraicConnectivity errataGraph (by decide : 2 ≤ 2)
  refine hleast.unique ⟨?_, ?_⟩
  · refine ⟨fun i ↦ if i = 0 then 1 else -1, ?_, ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_two]
    · intro h0; have h1 := congr_fun h0 0; norm_num at h1
    · simp only [dotProduct, lapMatrix_mulVec_apply_sum_adjMatrix, SimpleGraph.adjMatrix_apply,
        errataGraph_adj, Fin.sum_univ_two]
      norm_num
  · rintro r ⟨x, hx_ones, hx_ne, rfl⟩
    have hx_sum : x 0 + x 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hx_ones
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx_ne (by
      ext i; fin_cases i
      · exact h0
      · change x 1 = 0; linarith)
    have hnum : x ⬝ᵥ (errataGraph.lapMatrix ℝ *ᵥ x) = 2 * (x ⬝ᵥ x) := by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [dotProduct, lapMatrix_mulVec_apply_sum_adjMatrix, SimpleGraph.adjMatrix_apply,
        errataGraph_adj, Fin.sum_univ_two, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        h01, h10]
      nlinarith
    have hden : 0 < x ⬝ᵥ x := by
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_pos_of_ne_zero hx0_ne]
    rw [hnum, mul_div_cancel_right₀ 2 hden.ne']

/-- Open-loop `1 × 1` unstable system matrix `errataA = [1]`. -/
def errataA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)

theorem errataA_def : errataA = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =] lemma errataA_apply (i j : Fin 1) : errataA i j = 1 := rfl

/-- Open-loop `1 × 1` input matrix `errataB = [1]`. -/
def errataB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)

theorem errataB_def : errataB = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =] lemma errataB_apply (i j : Fin 1) : errataB i j = 1 := rfl

/-- Exact positive-definite CARE solution `errataP = [1 + √2]` for `(errataA, errataB)`. -/
noncomputable def errataP : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 + Real.sqrt 2

theorem errataP_def : errataP = Matrix.of fun _ _ ↦ 1 + Real.sqrt 2 := rfl

@[simp, grind =] lemma errataP_apply (i j : Fin 1) : errataP i j = 1 + Real.sqrt 2 := rfl

/-- `(errataA, errataB)` is Kalman controllable. -/
theorem isControllable_errataA_errataB : errataA.IsControllable errataB := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v
  have hv : errataB *ᵥ v = v :=
    funext <| Fin.forall_fin_one.mpr (by simp [Matrix.mulVec, dotProduct])
  rw [← hv]; exact Matrix.mulVec_mem_reachableSubmodule errataA errataB v

/-- `(errataA, errataB)` is continuously stabilizable. -/
theorem isContinuousStabilizable_errataA_errataB : errataA.IsContinuousStabilizable errataB :=
  isControllable_errataA_errataB.isContinuousStabilizable

/-- `errataP = [1 + √2]` solves the positive-definite consensus algebraic Riccati equation for
`(errataA, errataB)`. -/
theorem isConsensusARE_errata : IsConsensusARE errataA errataB errataP := by
  rw [isConsensusARE_iff]
  refine ⟨posDef_fin_one (by rw [errataP_apply]; positivity), ?_⟩
  ext i j; revert i j
  refine Fin.forall_fin_one.mpr <| Fin.forall_fin_one.mpr ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply_eq, Matrix.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, errataA_apply, errataB_apply, errataP_apply]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Bounded continuous tent regressor `Φ_i(t, y) = [max 0 (1 - |y 0|)]` supported on `[-1, 1]`. -/
def errataPhi (_i : Fin 2) (_t : ℝ) (y : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ max 0 (1 - |y 0|)

theorem errataPhi_def (i : Fin 2) (t : ℝ) (y : Fin 1 → ℝ) :
    errataPhi i t y = Matrix.of fun _ _ ↦ max 0 (1 - |y 0|) := rfl

@[simp, grind =]
lemma errataPhi_apply (i : Fin 2) (t : ℝ) (y : Fin 1 → ℝ) (k l : Fin 1) :
    errataPhi i t y k l = max 0 (1 - |y 0|) := rfl

private lemma errataPhi_eq_zero_of_one_le {i : Fin 2} {t : ℝ} {y : Fin 1 → ℝ}
    (hy : 1 ≤ |y 0|) : errataPhi i t y = 0 := by
  ext k l; rw [errataPhi_apply, Matrix.zero_apply, max_eq_left (by linarith)]

/-- Joint continuity of `Function.uncurry (errataPhi i)` for each agent `i : Fin 2`. -/
theorem continuous_errataPhi (i : Fin 2) : Continuous (Function.uncurry (errataPhi i)) := by
  refine continuous_matrix fun _ _ ↦ ?_
  simp only [Function.uncurry, errataPhi_apply]
  exact continuous_const.max (continuous_const.sub (((continuous_apply 0).comp continuous_snd).abs))

/-- Every value of `errataPhi i` has entries in `[0, 1]`. -/
theorem range_errataPhi_subset_matrix_Icc (i : Fin 2) :
    Set.range (Function.uncurry (errataPhi i)) ⊆ (Set.Icc (0 : ℝ) 1).matrix := by
  rintro _ ⟨⟨_, y⟩, rfl⟩
  rw [Set.mem_matrix]
  intro _ _
  simp only [Function.uncurry, errataPhi_apply, Set.mem_Icc]
  exact ⟨le_max_left 0 _, max_le zero_le_one (by linarith [abs_nonneg (y 0)])⟩

/-- Global boundedness of `Set.range (Function.uncurry (errataPhi i))` for each agent `i : Fin 2`.
-/
theorem isBounded_range_errataPhi (i : Fin 2) :
    Bornology.IsBounded (Set.range (Function.uncurry (errataPhi i))) :=
  isCompact_Icc.matrix.isBounded.subset (range_errataPhi_subset_matrix_Icc i)

/-- Zero historical sample times for the two-agent counterexample system. -/
def errataTHist : Fin 2 → Fin 1 → ℝ := 0

theorem errataTHist_def : errataTHist = 0 := rfl

@[simp, grind =] lemma errataTHist_apply (i : Fin 2) (k : Fin 1) : errataTHist i k = 0 := rfl

/-- Zero historical state samples for the two-agent counterexample system. -/
def errataXHist : Fin 2 → Fin 1 → Fin 1 → ℝ := 0

theorem errataXHist_def : errataXHist = 0 := rfl

@[simp, grind =] lemma errataXHist_apply (i : Fin 2) (k : Fin 1) : errataXHist i k = 0 := rfl

private lemma historyGram_errataPhi_apply (i : Fin 2) :
    historyGram errataPhi errataTHist errataXHist i 0 0 = 1 := by
  rw [historyGram_def]; simp [Finset.univ_unique, Fin.default_eq_zero, Matrix.mul_apply]

/-- `errataPhi` satisfies Concurrent Learning Condition 1 at `(errataTHist, errataXHist) = (0, 0)`.
-/
theorem isConditionOne_errataPhi : IsConditionOne errataPhi errataTHist errataXHist := by
  rw [isConditionOne_iff_posDef_historyGram]
  exact fun i ↦ posDef_fin_one (by rw [historyGram_errataPhi_apply]; exact zero_lt_one)

/-- Zero true uncertainty parameter vector for the two-agent counterexample system. -/
def errataTheta : Fin 2 → Fin 1 → ℝ := 0

theorem errataTheta_def : errataTheta = 0 := rfl

@[simp, grind =] lemma errataTheta_apply (i : Fin 2) : errataTheta i = 0 := rfl

/-- Sub-threshold positive coupling gain `errataAlpha = 1 / (4 * (1 + √2))`. -/
noncomputable def errataAlpha : ℝ := 1 / (4 * (1 + Real.sqrt 2))

theorem errataAlpha_def : errataAlpha = 1 / (4 * (1 + Real.sqrt 2)) := rfl

/-- Strict positivity `0 < errataAlpha`. -/
theorem errataAlpha_pos : 0 < errataAlpha := by rw [errataAlpha_def]; positivity

/-- `errataAlpha` lies strictly below the Lyapunov threshold
`1 / (2 * errataGraph.algebraicConnectivity) = 1 / 4`. -/
theorem errataAlpha_lt_threshold :
    errataAlpha < 1 / (2 * errataGraph.algebraicConnectivity) := by
  rw [errataAlpha_def, algebraicConnectivity_errataGraph]
  exact one_div_lt_one_div_of_lt (by norm_num)
    (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])

private lemma errataAlpha_mul_feedbackGain :
    errataAlpha * feedbackGain errataB errataP 0 0 = -(1 / 4 : ℝ) := by
  rw [errataAlpha_def, feedbackGain_apply]
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, errataB_apply, errataP_apply]
  have hne : 1 + Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]

/-- **Unquantized sub-threshold coupling gain counterexample.**
When `0 < errataAlpha < 1 / (2 * errataGraph.algebraicConnectivity)`, all standing graph,
stabilizability, CARE, regressor continuity/boundedness, and Condition 1 assumptions hold, yet the
closed-loop trajectory `x(t) = (2 e^{t/2}, -2 e^{t/2})`, `θHat(t) = 0` solves the exact adaptive
consensus and concurrent-learning ODEs on `[0, ∞)` while blowing up exponentially
(`|x₀(t) - x₁(t)| = 4 e^{t/2}` and `configDiam → +∞`, hence `¬ ConvergesToConsensus`). -/
theorem counterexample_thm1_small_alpha :
    2 ≤ 2 ∧
    errataGraph.Connected ∧
    errataA.IsContinuousStabilizable errataB ∧
    IsConsensusARE errataA errataB errataP ∧
    IsConditionOne errataPhi errataTHist errataXHist ∧
    (∀ i : Fin 2, Continuous (Function.uncurry (errataPhi i))) ∧
    (∀ i : Fin 2, Bornology.IsBounded (Set.range (Function.uncurry (errataPhi i)))) ∧
    0 < errataAlpha ∧
    errataAlpha < 1 / (2 * errataGraph.algebraicConnectivity) ∧
    ∃ (x : ℝ → Fin 2 → Fin 1 → ℝ) (θHat : ℝ → Fin 2 → Fin 1 → ℝ),
      IsOpenLoopDynamics errataA errataB errataPhi errataTheta 0 x
        (fun t ↦ adaptiveControl errataGraph errataB errataP errataAlpha errataPhi
          (x t) t (θHat t)) ∧
      (∀ i : Fin 2, ∀ t ≥ 0,
        HasDerivWithinAt (fun s ↦ θHat s i)
          (concurrentUpdateDrift errataGraph errataB errataP errataPhi errataTHist errataXHist
            errataTheta (x t) t (θHat t) i) (Set.Ici 0) t) ∧
      (∀ t ≥ 0, |x t 0 0 - x t 1 0| = 4 * Real.exp (t / 2)) ∧
      Tendsto (Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i))) atTop atTop ∧
      ¬ Dynamics.ConvergesToConsensus (fun i s ↦ WithLp.toLp 2 (x s i)) := by
  refine ⟨le_rfl, errataGraph_connected, isContinuousStabilizable_errataA_errataB,
    isConsensusARE_errata, isConditionOne_errataPhi, continuous_errataPhi,
    isBounded_range_errataPhi, errataAlpha_pos, errataAlpha_lt_threshold, ?_⟩
  let x : ℝ → Fin 2 → Fin 1 → ℝ := fun t i _ ↦
    if i = 0 then 2 * Real.exp (t / 2) else -2 * Real.exp (t / 2)
  let θHat : ℝ → Fin 2 → Fin 1 → ℝ := 0
  have hx0 : ∀ t : ℝ, x t 0 0 = 2 * Real.exp (t / 2) := fun _ ↦ rfl
  have hx1 : ∀ t : ℝ, x t 1 0 = -2 * Real.exp (t / 2) := fun _ ↦ rfl
  have hphi_zero : ∀ i : Fin 2, ∀ t ≥ (0 : ℝ), errataPhi i t (x t i) = 0 := by
    refine Fin.forall_fin_two.mpr ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · refine errataPhi_eq_zero_of_one_le ?_
      rw [hx0, abs_of_nonneg (by positivity)]
      linarith [Real.one_le_exp (by positivity : 0 ≤ t / 2)]
    · refine errataPhi_eq_zero_of_one_le ?_
      have hexp : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by positivity)
      rw [hx1, abs_of_nonpos (by linarith)]; linarith
  have hdiff_abs : ∀ t : ℝ, |x t 0 0 - x t 1 0| = 4 * Real.exp (t / 2) := fun t ↦ by
    rw [hx0, hx1, show 2 * Real.exp (t / 2) - -2 * Real.exp (t / 2) = 4 * Real.exp (t / 2) by ring,
      abs_of_nonneg (by positivity)]
  refine ⟨x, θHat, ?_, ?_, fun t _ ↦ hdiff_abs t, ?_, ?_⟩
  · rw [isOpenLoopDynamics_iff]
    have hd_exp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) (Real.exp (t / 2) / 2) t :=
      fun t ↦ by simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id t).div_const (2 : ℝ)).exp
    refine Fin.forall_fin_two.mpr ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · refine hasDerivWithinAt_pi.mpr <| Fin.forall_fin_one.mpr ?_
      refine (((hd_exp t).const_mul 2).congr_deriv (by ring)).hasDerivWithinAt.congr_deriv ?_
      rw [adaptiveControl_apply, hphi_zero 0 t ht]
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.zero_apply, zero_mul, sub_zero, add_zero, errataTheta_apply, errataA_apply,
        errataB_apply, one_mul, sum_errataGraph_adj_zero, hx0, hx1]
      rw [← mul_assoc errataAlpha, errataAlpha_mul_feedbackGain]; ring
    · refine hasDerivWithinAt_pi.mpr <| Fin.forall_fin_one.mpr ?_
      have hd1 : HasDerivAt (fun s : ℝ ↦ x s 1 0) (-Real.exp (t / 2)) t :=
        ((hd_exp t).const_mul (-2)).congr_deriv (by ring)
      refine hd1.hasDerivWithinAt.congr_deriv ?_
      rw [adaptiveControl_apply, hphi_zero 1 t ht]
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.zero_apply, zero_mul, sub_zero, add_zero, errataTheta_apply, errataA_apply,
        errataB_apply, one_mul, sum_errataGraph_adj_one, hx0, hx1]
      rw [← mul_assoc errataAlpha, errataAlpha_mul_feedbackGain]; ring
  · intro i t ht
    have hdrift0 : concurrentUpdateDrift errataGraph errataB errataP errataPhi errataTHist
        errataXHist errataTheta (x t) t (θHat t) i = 0 := by
      rw [concurrentUpdateDrift_apply, hphi_zero i t ht]
      dsimp only [θHat]; simp [errataTheta_apply]
    rw [hdrift0]; exact hasDerivWithinAt_const t (Set.Ici 0) (0 : Fin 1 → ℝ)
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_const_mul_exp_div_two_atTop (by norm_num : (0 : ℝ) < 4))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    have hcoord : |x t 0 0 - x t 1 0| ≤ ‖WithLp.toLp 2 (x t 0) - WithLp.toLp 2 (x t 1)‖ := by
      simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp 2 (x t 0) - WithLp.toLp 2 (x t 1)) 0
    exact (hdiff_abs t) ▸ hcoord.trans
      (Dynamics.norm_sub_le_configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t 0 1)
  · intro hconv
    rw [Dynamics.convergesToConsensus_iff] at hconv
    have hge4 : ∀ᶠ t in atTop,
        4 ≤ Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h4 : 4 ≤ |x t 0 0 - x t 1 0| := by
        rw [hdiff_abs]; linarith [Real.one_le_exp (by positivity : 0 ≤ t / 2)]
      have hcoord : |x t 0 0 - x t 1 0| ≤ ‖WithLp.toLp 2 (x t 0) - WithLp.toLp 2 (x t 1)‖ := by
        simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs] using
          PiLp.norm_apply_le (WithLp.toLp 2 (x t 0) - WithLp.toLp 2 (x t 1)) 0
      exact h4.trans (hcoord.trans
        (Dynamics.norm_sub_le_configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t 0 1))
    obtain ⟨t, ht4, ht1⟩ := (hge4.and (hconv.eventually (Iio_mem_nhds zero_lt_one))).exists
    linarith

section QuantizedCounterexampleHelpers

private abbrev ErrataState := (Fin 2 → Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ)

private noncomputable def errataQuantizedField (σ : ℝ) (t : ℝ) (z : ErrataState) : ErrataState :=
  (quantizedStateDrift errataGraph errataA errataB errataP errataAlpha σ errataPhi errataTheta
      z.1 t z.2,
    quantizedUpdateDrift errataGraph errataB errataP σ errataPhi errataTHist errataXHist
      errataTheta z.1 t z.2)

private def errataEval00 : ErrataState →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 1 → ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → Fin 1 → ℝ) (Fin 2 → Fin 1 → ℝ)))

private def errataEval10 : ErrataState →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 1 → ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → Fin 1 → ℝ) (Fin 2 → Fin 1 → ℝ)))

private def errataSumCLM : ErrataState →L[ℝ] ℝ := errataEval00 + errataEval10
private def errataDiffCLM : ErrataState →L[ℝ] ℝ := errataEval00 - errataEval10

private lemma errataSumCLM_apply (z : ErrataState) : errataSumCLM z = z.1 0 0 + z.1 1 0 := rfl
private lemma errataDiffCLM_apply (z : ErrataState) : errataDiffCLM z = z.1 0 0 - z.1 1 0 := rfl

private lemma errata_closedLoop_eval (t : ℝ) (z : ErrataState) :
    closedLoopStateDrift errataGraph errataA errataB errataP errataAlpha errataPhi errataTheta
      z.1 t z.2 0 0 =
        (3 / 4 : ℝ) * z.1 0 0 + (1 / 4 : ℝ) * z.1 1 0 - errataPhi 0 t (z.1 0) 0 0 * z.2 0 0 ∧
    closedLoopStateDrift errataGraph errataA errataB errataP errataAlpha errataPhi errataTheta
      z.1 t z.2 1 0 =
        (1 / 4 : ℝ) * z.1 0 0 + (3 / 4 : ℝ) * z.1 1 0 - errataPhi 1 t (z.1 1) 0 0 * z.2 1 0 := by
  constructor
  · rw [closedLoopStateDrift_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, paramErr_apply,
      errataTheta_apply, sub_zero, errataA_apply, errataB_apply, one_mul, sum_errataGraph_adj_zero]
    rw [← mul_assoc errataAlpha, errataAlpha_mul_feedbackGain]; ring
  · rw [closedLoopStateDrift_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, paramErr_apply,
      errataTheta_apply, sub_zero, errataA_apply, errataB_apply, one_mul, sum_errataGraph_adj_one]
    rw [← mul_assoc errataAlpha, errataAlpha_mul_feedbackGain]; ring

private lemma errata_concurrentUpdate_eval (t : ℝ) (z : ErrataState) :
    concurrentUpdateDrift errataGraph errataB errataP errataPhi errataTHist errataXHist
      errataTheta z.1 t z.2 0 0 =
        errataPhi 0 t (z.1 0) 0 0 * (1 + Real.sqrt 2) * (z.1 0 0 - z.1 1 0) - z.2 0 0 ∧
    concurrentUpdateDrift errataGraph errataB errataP errataPhi errataTHist errataXHist
      errataTheta z.1 t z.2 1 0 =
        errataPhi 1 t (z.1 1) 0 0 * (1 + Real.sqrt 2) * (z.1 1 0 - z.1 0 0) - z.2 1 0 := by
  constructor
  · rw [concurrentUpdateDrift_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply, errataB_apply, errataP_apply,
      errataTheta_apply, sub_zero, one_mul, sum_errataGraph_adj_zero, historyGram_errataPhi_apply]
    ring
  · rw [concurrentUpdateDrift_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply, errataB_apply, errataP_apply,
      errataTheta_apply, sub_zero, one_mul, sum_errataGraph_adj_one, historyGram_errataPhi_apply]
    ring

private lemma errata_phi_zero_on_ball {t : ℝ} {z z' : ErrataState}
    (h0 : 3 / 2 ≤ |z.1 0 0|) (h1 : 3 / 2 ≤ |z.1 1 0|)
    (hz' : z' ∈ Metric.ball z (1 / 8)) (i : Fin 2) :
    errataPhi i t (z'.1 i) = 0 := by
  have hdist : ‖z' - z‖ < 1 / 8 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz'
  have hcoord : ∀ j : Fin 2, |z'.1 j 0 - z.1 j 0| < 1 / 8 := fun j ↦ by
    have h1' : ‖(z' - z).1 j 0‖ ≤ ‖(z' - z).1 j‖ := norm_le_pi_norm ((z' - z).1 j) 0
    have h2' : ‖(z' - z).1 j‖ ≤ ‖(z' - z).1‖ := norm_le_pi_norm (z' - z).1 j
    simpa [Real.norm_eq_abs] using ((h1'.trans h2').trans (norm_fst_le (z' - z))).trans_lt hdist
  revert i
  refine Fin.forall_fin_two.mpr ⟨errataPhi_eq_zero_of_one_le ?_, errataPhi_eq_zero_of_one_le ?_⟩
  · have htri := abs_sub_abs_le_abs_sub (z.1 0 0) (z'.1 0 0)
    rw [abs_sub_comm] at htri; linarith [hcoord 0]
  · have htri := abs_sub_abs_le_abs_sub (z.1 1 0) (z'.1 1 0)
    rw [abs_sub_comm] at htri; linarith [hcoord 1]

private lemma errata_stateDrift_on_ball {σ t : ℝ} {z z' : ErrataState}
    (h0 : 3 / 2 ≤ |z.1 0 0|) (h1 : 3 / 2 ≤ |z.1 1 0|)
    (hz' : z' ∈ Metric.ball z (1 / 8)) :
    (errataQuantizedField σ t z').1 0 0 =
      z'.1 0 0 - (1 / 4 : ℝ) * (vecQuantizer σ (z'.1 0) 0 - vecQuantizer σ (z'.1 1) 0) ∧
    (errataQuantizedField σ t z').1 1 0 =
      z'.1 1 0 - (1 / 4 : ℝ) * (vecQuantizer σ (z'.1 1) 0 - vecQuantizer σ (z'.1 0) 0) := by
  have hp0 := errata_phi_zero_on_ball (t := t) h0 h1 hz' 0
  have hp1 := errata_phi_zero_on_ball (t := t) h0 h1 hz' 1
  have hsum0 := sum_errataGraph_adj_zero (fun j ↦ vecQuantizer σ (z'.1 j))
  have hsum1 := sum_errataGraph_adj_one (fun j ↦ vecQuantizer σ (z'.1 j))
  constructor
  · dsimp only [errataQuantizedField]
    rw [quantizedStateDrift_apply, hp0]
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.zero_apply, zero_mul, sub_zero, errataA_apply, errataB_apply, one_mul]
    rw [hsum0, ← mul_assoc errataAlpha, errataAlpha_mul_feedbackGain]; ring
  · dsimp only [errataQuantizedField]
    rw [quantizedStateDrift_apply, hp1]
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.zero_apply, zero_mul, sub_zero, errataA_apply, errataB_apply, one_mul]
    rw [hsum1, ← mul_assoc errataAlpha, errataAlpha_mul_feedbackGain]; ring

private lemma errata_deriv_sum_and_diff_of_mem_krasovskii {σ : ℝ} (hσ : 0 < σ) {t : ℝ}
    {z w : ErrataState} (h0 : 3 / 2 ≤ |z.1 0 0|) (h1 : 3 / 2 ≤ |z.1 1 0|)
    (hw : w ∈ krasovskiiReg (errataQuantizedField σ t) z) :
    errataSumCLM w = errataSumCLM z ∧
      (1 / 2 : ℝ) * errataDiffCLM z - σ / 2 ≤ errataDiffCLM w := by
  constructor
  · have himg : errataSumCLM w ∈
        krasovskiiReg (fun z' ↦ errataSumCLM (errataQuantizedField σ t z')) z :=
      image_clm_subset_krasovskiiReg errataSumCLM (errataQuantizedField σ t) z ⟨w, hw, rfl⟩
    have hnhds : (fun z' ↦ errataSumCLM (errataQuantizedField σ t z')) =ᶠ[𝓝 z] errataSumCLM := by
      filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 8)] with z' hz'
      obtain ⟨heq0, heq1⟩ := errata_stateDrift_on_ball (σ := σ) (t := t) h0 h1 hz'
      rw [errataSumCLM_apply, errataSumCLM_apply, heq0, heq1]; ring
    rw [krasovskiiReg_congr_nhds hnhds,
      krasovskiiReg_eq_singleton_of_continuousAt errataSumCLM.continuous.continuousAt,
      mem_singleton_iff] at himg
    exact himg
  · have himg : errataDiffCLM w ∈
        krasovskiiReg (fun z' ↦ errataDiffCLM (errataQuantizedField σ t z')) z :=
      image_clm_subset_krasovskiiReg errataDiffCLM (errataQuantizedField σ t) z ⟨w, hw, rfl⟩
    let p : ErrataState → ℝ := fun z' ↦ (1 / 2 : ℝ) * errataDiffCLM z'
    let q : ErrataState → ℝ := fun z' ↦
      -(1 / 2 : ℝ) * (quantizerErr σ (z'.1 0 0) - quantizerErr σ (z'.1 1 0))
    have hnhds : (fun z' ↦ errataDiffCLM (errataQuantizedField σ t z')) =ᶠ[𝓝 z]
        fun z' ↦ p z' + q z' := by
      filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 8)] with z' hz'
      obtain ⟨heq0, heq1⟩ := errata_stateDrift_on_ball (σ := σ) (t := t) h0 h1 hz'
      rw [errataDiffCLM_apply, heq0, heq1]; dsimp only [p, q]
      rw [errataDiffCLM_apply, vecQuantizer_apply, vecQuantizer_apply, quantizerErr_def,
        quantizerErr_def]
      ring
    have hp_cont : ContinuousAt p z := (continuous_const.mul errataDiffCLM.continuous).continuousAt
    rw [krasovskiiReg_congr_nhds hnhds, krasovskiiReg_add_of_continuousAt hp_cont] at himg
    obtain ⟨u, hu, hwu⟩ := himg
    have hu_ge : -σ / 2 ≤ u := by
      have hsub := krasovskiiReg_subset_of_closed_convex (f := q) (x := z)
        (C := Set.Ici (-σ / 2)) isClosed_Ici (convex_Ici (-σ / 2))
        ⟨1, zero_lt_one, fun z' _ ↦ by
          have hb0 : |quantizerErr σ (z'.1 0 0)| ≤ σ / 2 := by
            rw [quantizerErr_def]; exact abs_uniformQuantizer_sub_le hσ (z'.1 0 0)
          have hb1 : |quantizerErr σ (z'.1 1 0)| ≤ σ / 2 := by
            rw [quantizerErr_def]; exact abs_uniformQuantizer_sub_le hσ (z'.1 1 0)
          obtain ⟨h0l, h0u⟩ := abs_le.mp hb0
          obtain ⟨h1l, h1u⟩ := abs_le.mp hb1
          change -σ / 2 ≤ -(1 / 2 : ℝ) * (quantizerErr σ (z'.1 0 0) - quantizerErr σ (z'.1 1 0))
          linarith⟩
      exact mem_Ici.mp (hsub hu)
    change (1 / 2 : ℝ) * errataDiffCLM z + u = errataDiffCLM w at hwu
    linarith

private lemma errata_krasovskii_trapped {σ R₀ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T)
    {z : ℝ → ErrataState}
    (hz0_sum : errataSumCLM (z 0) = 0) (hz0_diff : errataDiffCLM (z 0) = 2 * R₀)
    (hsol : IsNonautKrasovskiiSolFrom (errataQuantizedField σ) 0 z)
    (htrap : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      3 / 2 ≤ |(z t).1 0 0| ∧ 3 / 2 ≤ |(z t).1 1 0|) :
    errataSumCLM (z T) = 0 ∧ (2 * R₀ - σ) * Real.exp (T / 2) + σ ≤ errataDiffCLM (z T) := by
  have hac_z : AbsolutelyContinuousOnInterval z 0 T :=
    (isNonautKrasovskiiSolOn_iff.mp (hsol.solOn_of_le hT)).2.1
  let S : ℝ → ℝ := fun t ↦ errataSumCLM (z t)
  let D : ℝ → ℝ := fun t ↦ errataDiffCLM (z t)
  have hS_ac : AbsolutelyContinuousOnInterval S 0 T :=
    hac_z.comp_of_contDiffAt fun _ _ ↦ errataSumCLM.contDiff.contDiffAt
  have hD_ac : AbsolutelyContinuousOnInterval D 0 T :=
    hac_z.comp_of_contDiffAt fun _ _ ↦ errataDiffCLM.contDiff.contDiffAt
  have hW_ac : AbsolutelyContinuousOnInterval (fun t ↦ σ - D t) 0 T :=
    (LipschitzWith.const σ).lipschitzOnWith.absolutelyContinuousOnInterval.sub hD_ac
  have hae_SD : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv S t = S t ∧ deriv (fun s ↦ -S s) t = -S t ∧
        deriv (fun s ↦ σ - D s) t ≤ (1 / 2 : ℝ) * (σ - D t) := by
    filter_upwards [hsol.ae_hasDerivAt_mem hT, htrap] with t ⟨hd_z, hmem_z⟩ ⟨hb0, hb1⟩
    obtain ⟨hsum_eq, hdiff_ge⟩ := errata_deriv_sum_and_diff_of_mem_krasovskii hσ hb0 hb1 hmem_z
    have hdS : HasDerivAt S (errataSumCLM (deriv z t)) t :=
      errataSumCLM.hasFDerivAt.comp_hasDerivAt t hd_z
    have hdD : HasDerivAt D (errataDiffCLM (deriv z t)) t :=
      errataDiffCLM.hasFDerivAt.comp_hasDerivAt t hd_z
    refine ⟨hdS.deriv.trans hsum_eq, (hdS.neg).deriv.trans (by rw [hsum_eq]), ?_⟩
    have hdW : deriv (fun s ↦ σ - D s) t = 0 - errataDiffCLM (deriv z t) :=
      ((hasDerivAt_const t σ).sub hdD).deriv
    rw [hdW]; dsimp only [D]; linarith
  have hS_le : S T ≤ 0 := by
    have h1 := ac_duhamel_of_ae_deriv_le (g := fun _ ↦ 0) (μ := -1) hT hS_ac
      intervalIntegrable_const (hae_SD.mono fun t ht ↦ by linarith [ht.1])
    simpa [S, hz0_sum] using h1
  have hnegS_le : -S T ≤ 0 := by
    have h1 := ac_duhamel_of_ae_deriv_le (g := fun _ ↦ 0) (μ := -1) hT hS_ac.neg
      intervalIntegrable_const (hae_SD.mono fun t ht ↦ by
        change deriv (fun s ↦ -S s) t ≤ - -1 * -S t + 0; linarith [ht.2.1])
    simpa [S, hz0_sum] using h1
  have hW_le : σ - D T ≤ Real.exp (T / 2) * (σ - 2 * R₀) := by
    have h1 := ac_duhamel_of_ae_deriv_le (g := fun _ ↦ 0) (μ := -(1 / 2 : ℝ)) hT hW_ac
      intervalIntegrable_const (hae_SD.mono fun t ht ↦ by linarith [ht.2.2])
    have hexp_eq : -(-(1 / 2 : ℝ)) * (T - 0) = T / 2 := by ring
    have hint_zero : ∫ s in (0 : ℝ)..T, Real.exp (-(-(1 / 2 : ℝ)) * (T - s)) * 0 = 0 := by simp
    have hD0 : D 0 = 2 * R₀ := hz0_diff
    rw [hexp_eq, hint_zero, add_zero, hD0] at h1; exact h1
  exact ⟨by dsimp only [S] at hS_le hnegS_le; linarith, by dsimp only [D] at hW_le; linarith⟩

private lemma exists_errata_quantized_krasovskii {σ : ℝ} (hσ : 0 < σ) (z₀ : ErrataState) :
    ∃ z : ℝ → ErrataState, z 0 = z₀ ∧
      IsNonautKrasovskiiSolFrom (errataQuantizedField σ) 0 z := by
  let W := Fin 2 → Fin 1 → ℝ
  let h : ErrataState → W := fun z i ↦ vecQuantizerErr σ (z.1 i)
  have hMh : ∀ z : ErrataState, ‖h z‖ ≤ σ / 2 := fun z ↦ by
    rw [pi_norm_le_iff_of_nonneg (half_pos hσ).le]; intro i
    rw [pi_norm_le_iff_of_nonneg (half_pos hσ).le]; intro l
    simpa only [h, vecQuantizerErr_apply, quantizerErr_def, Real.norm_eq_abs] using
      abs_uniformQuantizer_sub_le hσ (z.1 i l)
  let g₀ : ℝ × ErrataState → ErrataState := fun p ↦
    (closedLoopStateDrift errataGraph errataA errataB errataP errataAlpha errataPhi errataTheta
        p.2.1 p.1 p.2.2,
      concurrentUpdateDrift errataGraph errataB errataP errataPhi errataTHist errataXHist
        errataTheta p.2.1 p.1 p.2.2)
  let LdiffW : W →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 1 → ℝ) 0) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 1 → ℝ) 1)
  let vecDir : ℝ × ErrataState → ErrataState := fun p ↦
    (fun i _ ↦ if i = 0 then -(1 / 4 : ℝ) else (1 / 4 : ℝ),
      fun i _ ↦ if i = 0
        then errataPhi 0 p.1 (p.2.1 0) 0 0 * (1 + Real.sqrt 2)
        else -(errataPhi 1 p.1 (p.2.1 1) 0 0 * (1 + Real.sqrt 2)))
  let G₁ : ℝ × ErrataState → W →L[ℝ] ErrataState := fun p ↦ LdiffW.smulRight (vecDir p)
  have hc1 : ∀ i : Fin 2, Continuous (fun p : ℝ × ErrataState ↦ p.2.1 i 0) := fun i ↦
    (continuous_apply (0 : Fin 1)).comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have hc2 : ∀ i : Fin 2, Continuous (fun p : ℝ × ErrataState ↦ p.2.2 i 0) := fun i ↦
    (continuous_apply (0 : Fin 1)).comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hphi_cont : ∀ i : Fin 2, Continuous (fun p : ℝ × ErrataState ↦
      errataPhi i p.1 (p.2.1 i) 0 0) := fun i ↦ by
    simp only [errataPhi_apply]; exact continuous_const.max (continuous_const.sub (hc1 i).abs)
  have hphi_abs : ∀ (i : Fin 2) (p : ℝ × ErrataState), |errataPhi i p.1 (p.2.1 i) 0 0| ≤ 1 :=
    fun i p ↦ by
      rw [errataPhi_apply, abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (by linarith [abs_nonneg (p.2.1 i 0)])
  have hg₀_cont : Continuous g₀ := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi <| Fin.forall_fin_two.mpr
        ⟨continuous_pi <| Fin.forall_fin_one.mpr ?_,
         continuous_pi <| Fin.forall_fin_one.mpr ?_⟩
      · rw [show (fun p : ℝ × ErrataState ↦ (g₀ p).1 0 0) = fun p ↦
            (3 / 4 : ℝ) * p.2.1 0 0 + (1 / 4 : ℝ) * p.2.1 1 0 -
              errataPhi 0 p.1 (p.2.1 0) 0 0 * p.2.2 0 0 from
          funext fun p ↦ (errata_closedLoop_eval p.1 p.2).1]
        exact ((continuous_const.mul (hc1 0)).add (continuous_const.mul (hc1 1))).sub
          ((hphi_cont 0).mul (hc2 0))
      · rw [show (fun p : ℝ × ErrataState ↦ (g₀ p).1 1 0) = fun p ↦
            (1 / 4 : ℝ) * p.2.1 0 0 + (3 / 4 : ℝ) * p.2.1 1 0 -
              errataPhi 1 p.1 (p.2.1 1) 0 0 * p.2.2 1 0 from
          funext fun p ↦ (errata_closedLoop_eval p.1 p.2).2]
        exact ((continuous_const.mul (hc1 0)).add (continuous_const.mul (hc1 1))).sub
          ((hphi_cont 1).mul (hc2 1))
    · refine continuous_pi <| Fin.forall_fin_two.mpr
        ⟨continuous_pi <| Fin.forall_fin_one.mpr ?_,
         continuous_pi <| Fin.forall_fin_one.mpr ?_⟩
      · rw [show (fun p : ℝ × ErrataState ↦ (g₀ p).2 0 0) = fun p ↦
            errataPhi 0 p.1 (p.2.1 0) 0 0 * (1 + Real.sqrt 2) * (p.2.1 0 0 - p.2.1 1 0) -
              p.2.2 0 0 from
          funext fun p ↦ (errata_concurrentUpdate_eval p.1 p.2).1]
        exact (((hphi_cont 0).mul continuous_const).mul ((hc1 0).sub (hc1 1))).sub (hc2 0)
      · rw [show (fun p : ℝ × ErrataState ↦ (g₀ p).2 1 0) = fun p ↦
            errataPhi 1 p.1 (p.2.1 1) 0 0 * (1 + Real.sqrt 2) * (p.2.1 1 0 - p.2.1 0 0) -
              p.2.2 1 0 from
          funext fun p ↦ (errata_concurrentUpdate_eval p.1 p.2).2]
        exact (((hphi_cont 1).mul continuous_const).mul ((hc1 1).sub (hc1 0))).sub (hc2 1)
  have hvecDir_cont : Continuous vecDir :=
    Continuous.prodMk
      (continuous_pi <| Fin.forall_fin_two.mpr
        ⟨continuous_pi fun _ ↦ continuous_const, continuous_pi fun _ ↦ continuous_const⟩)
      (continuous_pi <| Fin.forall_fin_two.mpr
        ⟨continuous_pi fun _ ↦ (hphi_cont 0).mul continuous_const,
         continuous_pi fun _ ↦ ((hphi_cont 1).mul continuous_const).neg⟩)
  have hG₁_cont : Continuous G₁ :=
    (ContinuousLinearMap.smulRightL ℝ W ErrataState LdiffW).continuous.comp hvecDir_cont
  have hnorm_le : ∀ {z : ErrataState} {C : ℝ}, 0 ≤ C →
      |z.1 0 0| ≤ C → |z.1 1 0| ≤ C → |z.2 0 0| ≤ C → |z.2 1 0| ≤ C → ‖z‖ ≤ C := by
    intro z C hC h10 h11 h20 h21
    rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hC, pi_norm_le_iff_of_nonneg hC]
    exact ⟨Fin.forall_fin_two.mpr
        ⟨(pi_norm_le_iff_of_nonneg hC).mpr (Fin.forall_fin_one.mpr h10),
         (pi_norm_le_iff_of_nonneg hC).mpr (Fin.forall_fin_one.mpr h11)⟩,
      Fin.forall_fin_two.mpr
        ⟨(pi_norm_le_iff_of_nonneg hC).mpr (Fin.forall_fin_one.mpr h20),
         (pi_norm_le_iff_of_nonneg hC).mpr (Fin.forall_fin_one.mpr h21)⟩⟩
  have hvecDir_norm : ∀ p : ℝ × ErrataState, ‖vecDir p‖ ≤ 1 + Real.sqrt 2 := fun p ↦ by
    have hc_pos : 0 ≤ 1 + Real.sqrt 2 := by positivity
    refine hnorm_le hc_pos ?_ ?_ ?_ ?_
    · change |-(1 / 4 : ℝ)| ≤ 1 + Real.sqrt 2
      rw [abs_of_neg (by norm_num)]; linarith [Real.sqrt_nonneg 2]
    · change |(1 / 4 : ℝ)| ≤ 1 + Real.sqrt 2
      rw [abs_of_pos (by norm_num)]; linarith [Real.sqrt_nonneg 2]
    · change |errataPhi 0 p.1 (p.2.1 0) 0 0 * (1 + Real.sqrt 2)| ≤ 1 + Real.sqrt 2
      rw [abs_mul, abs_of_nonneg hc_pos]; nlinarith [hphi_abs 0 p]
    · change |-(errataPhi 1 p.1 (p.2.1 1) 0 0 * (1 + Real.sqrt 2))| ≤ 1 + Real.sqrt 2
      rw [abs_neg, abs_mul, abs_of_nonneg hc_pos]; nlinarith [hphi_abs 1 p]
  have hG₁_norm : ∀ p : ℝ × ErrataState, ‖G₁ p‖ ≤ 2 * (1 + Real.sqrt 2) := fun p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖(v 0 0 - v 1 0) • vecDir p‖ ≤ 2 * (1 + Real.sqrt 2) * ‖v‖
    rw [norm_smul, Real.norm_eq_abs]
    have hv0 : |v 0 0| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (v 0) 0).trans (norm_le_pi_norm v 0)
    have hv1 : |v 1 0| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (v 1) 0).trans (norm_le_pi_norm v 1)
    calc |v 0 0 - v 1 0| * ‖vecDir p‖
        ≤ (2 * ‖v‖) * (1 + Real.sqrt 2) :=
          mul_le_mul (by linarith [abs_sub (v 0 0) (v 1 0)]) (hvecDir_norm p)
            (norm_nonneg _) (by positivity)
      _ = 2 * (1 + Real.sqrt 2) * ‖v‖ := by ring
  have hg₀_norm : ∀ p : ℝ × ErrataState, ‖g₀ p‖ ≤ (3 + 2 * Real.sqrt 2) * ‖p.2‖ := fun p ↦ by
    set C : ℝ := 3 + 2 * Real.sqrt 2
    have hC_nn : 0 ≤ C * ‖p.2‖ := by dsimp [C]; positivity
    have hz1 : ∀ i : Fin 2, |p.2.1 i 0| ≤ ‖p.2‖ := fun i ↦ by
      simpa [Real.norm_eq_abs] using
        ((norm_le_pi_norm (p.2.1 i) 0).trans (norm_le_pi_norm p.2.1 i)).trans (norm_fst_le p.2)
    have hz2 : ∀ i : Fin 2, |p.2.2 i 0| ≤ ‖p.2‖ := fun i ↦ by
      simpa [Real.norm_eq_abs] using
        ((norm_le_pi_norm (p.2.2 i) 0).trans (norm_le_pi_norm p.2.2 i)).trans (norm_snd_le p.2)
    obtain ⟨hcl0, hcl1⟩ := errata_closedLoop_eval p.1 p.2
    obtain ⟨hcu0, hcu1⟩ := errata_concurrentUpdate_eval p.1 p.2
    refine hnorm_le hC_nn ?_ ?_ ?_ ?_
    · rw [show (g₀ p).1 0 0 = _ from hcl0]
      have hmul : |errataPhi 0 p.1 (p.2.1 0) 0 0 * p.2.2 0 0| ≤ ‖p.2‖ := by
        rw [abs_mul]; nlinarith [hphi_abs 0 p, hz2 0, abs_nonneg (p.2.2 0 0)]
      have hlin : |(3 / 4 : ℝ) * p.2.1 0 0 + (1 / 4 : ℝ) * p.2.1 1 0| ≤ ‖p.2‖ := by
        have h1 := abs_add_le ((3 / 4 : ℝ) * p.2.1 0 0) ((1 / 4 : ℝ) * p.2.1 1 0)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
        linarith [hz1 0, hz1 1]
      dsimp only [C]
      nlinarith [abs_sub ((3 / 4 : ℝ) * p.2.1 0 0 + (1 / 4 : ℝ) * p.2.1 1 0)
        (errataPhi 0 p.1 (p.2.1 0) 0 0 * p.2.2 0 0), Real.sqrt_nonneg 2, norm_nonneg p.2]
    · rw [show (g₀ p).1 1 0 = _ from hcl1]
      have hmul : |errataPhi 1 p.1 (p.2.1 1) 0 0 * p.2.2 1 0| ≤ ‖p.2‖ := by
        rw [abs_mul]; nlinarith [hphi_abs 1 p, hz2 1, abs_nonneg (p.2.2 1 0)]
      have hlin : |(1 / 4 : ℝ) * p.2.1 0 0 + (3 / 4 : ℝ) * p.2.1 1 0| ≤ ‖p.2‖ := by
        have h1 := abs_add_le ((1 / 4 : ℝ) * p.2.1 0 0) ((3 / 4 : ℝ) * p.2.1 1 0)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at h1
        linarith [hz1 0, hz1 1]
      dsimp only [C]
      nlinarith [abs_sub ((1 / 4 : ℝ) * p.2.1 0 0 + (3 / 4 : ℝ) * p.2.1 1 0)
        (errataPhi 1 p.1 (p.2.1 1) 0 0 * p.2.2 1 0), Real.sqrt_nonneg 2, norm_nonneg p.2]
    · rw [show (g₀ p).2 0 0 = _ from hcu0]
      have hdiff : |p.2.1 0 0 - p.2.1 1 0| ≤ 2 * ‖p.2‖ := by
        linarith [abs_sub (p.2.1 0 0) (p.2.1 1 0), hz1 0, hz1 1]
      have hterm1 : |errataPhi 0 p.1 (p.2.1 0) 0 0 * (1 + Real.sqrt 2) *
          (p.2.1 0 0 - p.2.1 1 0)| ≤ 2 * (1 + Real.sqrt 2) * ‖p.2‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + Real.sqrt 2)]
        calc |errataPhi 0 p.1 (p.2.1 0) 0 0| * (1 + Real.sqrt 2) * |p.2.1 0 0 - p.2.1 1 0|
            ≤ (1 * (1 + Real.sqrt 2)) * (2 * ‖p.2‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hphi_abs 0 p) (by positivity))
                hdiff (abs_nonneg _) (by positivity)
          _ = 2 * (1 + Real.sqrt 2) * ‖p.2‖ := by ring
      dsimp only [C]
      linarith [abs_sub (errataPhi 0 p.1 (p.2.1 0) 0 0 * (1 + Real.sqrt 2) *
        (p.2.1 0 0 - p.2.1 1 0)) (p.2.2 0 0), hterm1, hz2 0]
    · rw [show (g₀ p).2 1 0 = _ from hcu1]
      have hdiff : |p.2.1 1 0 - p.2.1 0 0| ≤ 2 * ‖p.2‖ := by
        linarith [abs_sub (p.2.1 1 0) (p.2.1 0 0), hz1 0, hz1 1]
      have hterm1 : |errataPhi 1 p.1 (p.2.1 1) 0 0 * (1 + Real.sqrt 2) *
          (p.2.1 1 0 - p.2.1 0 0)| ≤ 2 * (1 + Real.sqrt 2) * ‖p.2‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + Real.sqrt 2)]
        calc |errataPhi 1 p.1 (p.2.1 1) 0 0| * (1 + Real.sqrt 2) * |p.2.1 1 0 - p.2.1 0 0|
            ≤ (1 * (1 + Real.sqrt 2)) * (2 * ‖p.2‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hphi_abs 1 p) (by positivity))
                hdiff (abs_nonneg _) (by positivity)
          _ = 2 * (1 + Real.sqrt 2) * ‖p.2‖ := by ring
      dsimp only [C]
      linarith [abs_sub (errataPhi 1 p.1 (p.2.1 1) 0 0 * (1 + Real.sqrt 2) *
        (p.2.1 1 0 - p.2.1 0 0)) (p.2.2 1 0), hterm1, hz2 1]
  have hfeq : ∀ (t : ℝ) (z : ErrataState),
      errataQuantizedField σ t z = g₀ (t, z) + G₁ (t, z) (h z) := fun t z ↦ by
    have hLdiff : LdiffW (h z) = vecQuantizerErr σ (z.1 0) 0 - vecQuantizerErr σ (z.1 1) 0 := rfl
    have hqe0 := sum_errataGraph_adj_zero (fun j ↦ vecQuantizerErr σ (z.1 j))
    have hqe1 := sum_errataGraph_adj_one (fun j ↦ vecQuantizerErr σ (z.1 j))
    have hq0 := sum_errataGraph_adj_zero (fun j ↦ vecQuantizer σ (z.1 j))
    have hq1 := sum_errataGraph_adj_one (fun j ↦ vecQuantizer σ (z.1 j))
    refine Prod.ext ?_ ?_
    · ext i k; revert i k
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_⟩
      · change quantizedStateDrift errataGraph errataA errataB errataP errataAlpha σ errataPhi
            errataTheta z.1 t z.2 0 0 =
          closedLoopStateDrift errataGraph errataA errataB errataP errataAlpha errataPhi
            errataTheta z.1 t z.2 0 0 + LdiffW (h z) * -(1 / 4 : ℝ)
        rw [quantizedStateDrift_eq_closedLoopStateDrift_add_err, hLdiff]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, errataB_apply,
          one_mul]
        rw [hqe0, ← mul_assoc errataAlpha, errataAlpha_mul_feedbackGain]; ring
      · change quantizedStateDrift errataGraph errataA errataB errataP errataAlpha σ errataPhi
            errataTheta z.1 t z.2 1 0 =
          closedLoopStateDrift errataGraph errataA errataB errataP errataAlpha errataPhi
            errataTheta z.1 t z.2 1 0 + LdiffW (h z) * (1 / 4 : ℝ)
        rw [quantizedStateDrift_eq_closedLoopStateDrift_add_err, hLdiff]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, errataB_apply,
          one_mul]
        rw [hqe1, ← mul_assoc errataAlpha, errataAlpha_mul_feedbackGain]; ring
    · ext i k; revert i k
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_⟩
      · change quantizedUpdateDrift errataGraph errataB errataP σ errataPhi errataTHist errataXHist
            errataTheta z.1 t z.2 0 0 =
          concurrentUpdateDrift errataGraph errataB errataP errataPhi errataTHist errataXHist
            errataTheta z.1 t z.2 0 0 +
            LdiffW (h z) * (errataPhi 0 t (z.1 0) 0 0 * (1 + Real.sqrt 2))
        rw [quantizedUpdateDrift_apply, (errata_concurrentUpdate_eval t z).1, hLdiff]
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, errataB_apply,
          errataP_apply, errataTheta_apply, sub_zero, one_mul, historyGram_errataPhi_apply]
        rw [hq0, vecQuantizer_apply, vecQuantizer_apply, vecQuantizerErr_apply,
          vecQuantizerErr_apply, quantizerErr_def, quantizerErr_def]
        ring
      · change quantizedUpdateDrift errataGraph errataB errataP σ errataPhi errataTHist errataXHist
            errataTheta z.1 t z.2 1 0 =
          concurrentUpdateDrift errataGraph errataB errataP errataPhi errataTHist errataXHist
            errataTheta z.1 t z.2 1 0 +
            LdiffW (h z) * -(errataPhi 1 t (z.1 1) 0 0 * (1 + Real.sqrt 2))
        rw [quantizedUpdateDrift_apply, (errata_concurrentUpdate_eval t z).2, hLdiff]
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, errataB_apply,
          errataP_apply, errataTheta_apply, sub_zero, one_mul, historyGram_errataPhi_apply]
        rw [hq1, vecQuantizer_apply, vecQuantizer_apply, vecQuantizerErr_apply,
          vecQuantizerErr_apply, quantizerErr_def, quantizerErr_def]
        ring
  obtain ⟨z, hz0, hsol⟩ := exists_isNonautKrasovskiiSolFrom_affine_bounded hg₀_cont hG₁_cont hMh
    (t₀ := 0) (fun T _ ↦ ⟨3 + 2 * Real.sqrt 2, by positivity,
      (1 + Real.sqrt 2) * σ, by positivity, fun t _ y ↦ by
        linarith [hg₀_norm (t, y), mul_le_mul_of_nonneg_right (hG₁_norm (t, y)) (half_pos hσ).le]⟩)
    z₀
  exact ⟨z, hz0, by simpa only [← hfeq] using hsol⟩

end QuantizedCounterexampleHelpers

/-- **Quantized Krasovskii sub-threshold coupling gain counterexample.**
For **every** quantization step `σ > 0`, under the same standing assumptions with
`0 < errataAlpha < 1 / (2 * errataGraph.algebraicConnectivity)`, let `R₀ = max 2 (3 * σ)`,
`x₀(0) = R₀`, `x₁(0) = -R₀`, and `θHat₀ = 0`:
1. There exists at least one global forward Krasovskii solution `z` on `[0, ∞)` starting at
   `(x₀, θHat₀)` for the quantized state and concurrent-learning dynamics;
2. **Every** global forward Krasovskii solution `z` starting at `(x₀, θHat₀)` satisfies
   `(2 * R₀ - σ) * exp(t / 2) + σ ≤ (z t).1 0 0 - (z t).1 1 0` for all `t ≥ 0`, so
   `configDiam → +∞` as `t → +∞` (refuting bounded `O(σ)` practical consensus). -/
theorem counterexample_thm2_small_alpha {σ : ℝ} (hσ : 0 < σ) :
    let R₀ : ℝ := max 2 (3 * σ)
    let x₀ : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then R₀ else -R₀
    let θHat₀ : Fin 2 → Fin 1 → ℝ := 0
    let F : ℝ → ((Fin 2 → Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ)) →
        (Fin 2 → Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) := fun t z ↦
      (quantizedStateDrift errataGraph errataA errataB errataP errataAlpha σ errataPhi errataTheta
          z.1 t z.2,
        quantizedUpdateDrift errataGraph errataB errataP σ errataPhi errataTHist errataXHist
          errataTheta z.1 t z.2)
    (∃ z : ℝ → (Fin 2 → Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ),
      z 0 = (x₀, θHat₀) ∧ IsNonautKrasovskiiSolFrom F 0 z) ∧
    (∀ z : ℝ → (Fin 2 → Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ),
      z 0 = (x₀, θHat₀) → IsNonautKrasovskiiSolFrom F 0 z →
      (∀ t ≥ 0, (2 * R₀ - σ) * Real.exp (t / 2) + σ ≤ (z t).1 0 0 - (z t).1 1 0) ∧
      Tendsto (Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 ((z s).1 i))) atTop atTop) := by
  intro R₀ x₀ θHat₀ F
  have hF_eq : F = errataQuantizedField σ := rfl
  refine ⟨by rw [hF_eq]; exact exists_errata_quantized_krasovskii hσ (x₀, θHat₀), ?_⟩
  intro z hz0 hsol
  rw [hF_eq] at hsol
  have hR₀_ge2 : 2 ≤ R₀ := le_max_left 2 (3 * σ)
  have hR₀_ge3 : 3 * σ ≤ R₀ := le_max_right 2 (3 * σ)
  have hcoef_pos : 0 < 2 * R₀ - σ := by linarith
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hz0_sum : errataSumCLM (z 0) = 0 := by
    rw [hz0, errataSumCLM_apply]; dsimp only [x₀]; simp [h10]
  have hz0_diff : errataDiffCLM (z 0) = 2 * R₀ := by
    rw [hz0, errataDiffCLM_apply]; dsimp only [x₀]; simp only [↓reduceIte, h10]; ring
  have hno_escape : ∀ t ≥ (0 : ℝ), 3 / 2 < (z t).1 0 0 ∧ (z t).1 1 0 < -(3 / 2 : ℝ) := by
    by_contra hbad_ex
    push Not at hbad_ex
    obtain ⟨t₁, ht₁_nn, ht₁_bad⟩ := hbad_ex
    let Bad : Set ℝ := {s ∈ Set.Icc 0 t₁ | (z s).1 0 0 ≤ 3 / 2 ∨ -(3 / 2 : ℝ) ≤ (z s).1 1 0}
    have ht₁_disj : (z t₁).1 0 0 ≤ 3 / 2 ∨ -(3 / 2 : ℝ) ≤ (z t₁).1 1 0 := by
      by_cases h0 : (z t₁).1 0 0 ≤ 3 / 2
      · exact Or.inl h0
      · exact Or.inr (ht₁_bad (not_le.mp h0))
    have hBad_ne : Bad.Nonempty := ⟨t₁, ⟨ht₁_nn, le_rfl⟩, ht₁_disj⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun s hs ↦ hs.1.1⟩
    have hz_cont_Icc : ContinuousOn z (Set.Icc 0 t₁) :=
      hsol.continuousOn.mono Icc_subset_Ici_self
    have hc0 : ContinuousOn (fun s ↦ (z s).1 0 0) (Set.Icc 0 t₁) :=
      errataEval00.continuous.comp_continuousOn hz_cont_Icc
    have hc1 : ContinuousOn (fun s ↦ (z s).1 1 0) (Set.Icc 0 t₁) :=
      errataEval10.continuous.comp_continuousOn hz_cont_Icc
    have hBad_closed : IsClosed Bad := by
      have hB_eq : Bad =
          (Set.Icc 0 t₁ ∩ (fun s ↦ (z s).1 0 0) ⁻¹' Set.Iic (3 / 2)) ∪
          (Set.Icc 0 t₁ ∩ (fun s ↦ (z s).1 1 0) ⁻¹' Set.Ici (-(3 / 2 : ℝ))) := by
        ext s
        simp only [Bad, Set.mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Iic, mem_Ici]
        tauto
      rw [hB_eq]
      exact (hc0.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        (hc1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    set Tstar : ℝ := sInf Bad
    have hTstar_mem : Tstar ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have hae_ne : ∀ᵐ s ∂volume.restrict (Set.Icc 0 Tstar), s ≠ Tstar :=
      ae_restrict_of_ae (by simp [ae_iff])
    have htrap : ∀ᵐ s ∂volume.restrict (Set.Icc 0 Tstar),
        3 / 2 ≤ |(z s).1 0 0| ∧ 3 / 2 ≤ |(z s).1 1 0| := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with s hs hs_ne
      have hs_not_bad : s ∉ Bad := notMem_of_lt_csInf (lt_of_le_of_ne hs.2 hs_ne) hBad_bdd
      have hgt : ¬ ((z s).1 0 0 ≤ 3 / 2 ∨ -(3 / 2 : ℝ) ≤ (z s).1 1 0) :=
        fun h ↦ hs_not_bad ⟨⟨hs.1, hs.2.trans hTstar_mem.1.2⟩, h⟩
      push Not at hgt
      exact ⟨hgt.1.le.trans (le_abs_self _), by linarith [hgt.2, neg_le_abs ((z s).1 1 0)]⟩
    obtain ⟨hsum_T, hdiff_T⟩ :=
      errata_krasovskii_trapped hσ hTstar_mem.1.1 hz0_sum hz0_diff hsol htrap
    rw [errataSumCLM_apply] at hsum_T
    rw [errataDiffCLM_apply] at hdiff_T
    have hexp_ge1 : 1 ≤ Real.exp (Tstar / 2) :=
      Real.one_le_exp (by linarith [hTstar_mem.1.1] : 0 ≤ Tstar / 2)
    have hdiff_ge4 : 4 ≤ (z Tstar).1 0 0 - (z Tstar).1 1 0 := by nlinarith
    rcases hTstar_mem.2 with hle | hge <;> linarith
  have hbound : ∀ t ≥ (0 : ℝ),
      (2 * R₀ - σ) * Real.exp (t / 2) + σ ≤ (z t).1 0 0 - (z t).1 1 0 := fun t ht ↦ by
    have htrap : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
        3 / 2 ≤ |(z s).1 0 0| ∧ 3 / 2 ≤ |(z s).1 1 0| := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      obtain ⟨h0, h1⟩ := hno_escape s hs.1
      exact ⟨h0.le.trans (le_abs_self _), by linarith [h1, neg_le_abs ((z s).1 1 0)]⟩
    exact (errata_krasovskii_trapped hσ ht hz0_sum hz0_diff hsol htrap).2
  refine ⟨hbound, tendsto_atTop_mono' atTop ?_ (tendsto_const_mul_exp_div_two_atTop hcoef_pos)⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hd_ge : (2 * R₀ - σ) * Real.exp (t / 2) ≤ |(z t).1 0 0 - (z t).1 1 0| :=
    (by linarith [hbound t ht] : (2 * R₀ - σ) * Real.exp (t / 2) ≤
      (z t).1 0 0 - (z t).1 1 0).trans (le_abs_self _)
  have hcoord : |(z t).1 0 0 - (z t).1 1 0| ≤
      ‖WithLp.toLp 2 ((z t).1 0) - WithLp.toLp 2 ((z t).1 1)‖ := by
    simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 ((z t).1 0) - WithLp.toLp 2 ((z t).1 1)) 0
  exact hd_ge.trans (hcoord.trans
    (Dynamics.norm_sub_le_configDiam (fun i s ↦ WithLp.toLp 2 ((z s).1 i)) t 0 1))

end SubThresholdCounterexamples

/-! ## 2. Universal Sharpness of the Coupling-Gain Threshold (`exists_blowup_of_lt_threshold`) -/

section UniversalThresholdSharpness

/-- **Universal sharpness of the coupling-gain threshold `1 / (2 * G.algebraicConnectivity) ≤ α`.**
For every `n ≥ 2`, every connected undirected graph `G : SimpleGraph (Fin n)`, and every positive
coupling gain `0 < α < 1 / (2 * G.algebraicConnectivity)`, there exist a scalar controllable
(hence continuously stabilizable) system `(A, B)`, its exact positive-definite CARE solution `P`,
a continuous globally bounded regressor `Φ` satisfying Concurrent Learning Condition 1, and a
classical closed-loop trajectory `(x, θHat)` on `[0, ∞)` aligned with a unit Fiedler eigenvector
of `G.lapMatrix ℝ` whose configuration diameter diverges exponentially to `+∞`
(`¬ Dynamics.ConvergesToConsensus`). -/
theorem exists_blowup_of_lt_threshold {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1 / (2 * G.algebraicConnectivity)) :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (P : Matrix (Fin 1) (Fin 1) ℝ)
      (Φ : Fin n → ℝ → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (tHist : Fin n → Fin 1 → ℝ) (xHist : Fin n → Fin 1 → Fin 1 → ℝ)
      (θ : Fin n → Fin 1 → ℝ)
      (x : ℝ → Fin n → Fin 1 → ℝ) (θHat : ℝ → Fin n → Fin 1 → ℝ),
      A.IsContinuousStabilizable B ∧
      IsConsensusARE A B P ∧
      IsConditionOne Φ tHist xHist ∧
      (∀ i : Fin n, Continuous (Function.uncurry (Φ i))) ∧
      (∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i)))) ∧
      IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ 0 x θHat ∧
      Tendsto (Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i))) atTop atTop ∧
      ¬ Dynamics.ConvergesToConsensus (fun i s ↦ WithLp.toLp 2 (x s i)) := by
  set lam : ℝ := G.algebraicConnectivity
  have hlam : 0 < lam := algebraicConnectivity_pos_of_connected G hn hG
  have h2al_lt : 2 * α * lam < 1 := by
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * lam)).mp hα_lt
    linarith
  set δ : ℝ := 1 - 2 * α * lam
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 1 := by
    have hpos : 0 < 2 * α * lam := by positivity
    dsimp [δ]; linarith
  set a : ℝ := 1 / δ
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_gt_one : 1 < a := by
    dsimp [a]; rw [one_lt_div hδ_pos]; exact hδ_lt
  have haδ : a * δ = 1 := by dsimp [a]; exact one_div_mul_cancel hδ_pos.ne'
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a + Real.sqrt (a ^ 2 + 1)
  have hStab : A.IsContinuousStabilizable B := by
    have hCtrl : A.IsControllable B := by
      rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro v
      have hv : B *ᵥ v = v :=
        funext <| Fin.forall_fin_one.mpr (by simp [B, Matrix.mulVec, dotProduct])
      rw [← hv]; exact Matrix.mulVec_mem_reachableSubmodule A B v
    exact hCtrl.isContinuousStabilizable
  have hARE : IsConsensusARE A B P := by
    rw [isConsensusARE_iff]
    refine ⟨posDef_fin_one (by dsimp [P]; positivity), ?_⟩
    ext i j; revert i j
    refine Fin.forall_fin_one.mpr <| Fin.forall_fin_one.mpr ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply_eq, Matrix.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, A, B, P, Matrix.of_apply]
    nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + 1)]
  set ρ : ℝ := a - α * lam * (a + Real.sqrt (a ^ 2 + 1))
  have hρ_pos : 0 < ρ := by
    have hal_pos : 0 < α * lam := mul_pos hα_pos hlam
    have hal_lt : α * lam < 1 / 2 := by linarith
    have h1_pos : 0 < a * (1 - α * lam) := mul_pos ha_pos (by linarith)
    have h2_pos : 0 < α * lam * Real.sqrt (a ^ 2 + 1) := by positivity
    have hsq_sqrt : (Real.sqrt (a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hsq_diff :
        (a * (1 - α * lam)) ^ 2 - (α * lam * Real.sqrt (a ^ 2 + 1)) ^ 2 =
          a - (α * lam) ^ 2 := by
      have h1 : (α * lam * Real.sqrt (a ^ 2 + 1)) ^ 2 = (α * lam) ^ 2 * (a ^ 2 + 1) := by
        rw [mul_pow, hsq_sqrt]
      rw [h1]
      have h2 : a ^ 2 * δ = a := by
        calc a ^ 2 * δ = a * (a * δ) := by ring
          _ = a := by rw [haδ, mul_one]
      have h3 : (a * (1 - α * lam)) ^ 2 - (α * lam) ^ 2 * (a ^ 2 + 1) =
          a ^ 2 * δ - (α * lam) ^ 2 := by dsimp [δ]; ring
      rw [h3, h2]
    have hsq_lt : (α * lam * Real.sqrt (a ^ 2 + 1)) ^ 2 < (a * (1 - α * lam)) ^ 2 := by
      have hsq_al : (α * lam) ^ 2 < 1 / 4 := by nlinarith
      linarith
    have hlt : α * lam * Real.sqrt (a ^ 2 + 1) < a * (1 - α * lam) := by nlinarith
    dsimp [ρ]; linarith
  let _ : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨u, hu1, hu0, heig⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
  let c : ℝ := 1 + ∑ i : Fin n, if u i = 0 then (0 : ℝ) else 2 / |u i|
  have hsum_nn : 0 ≤ ∑ i : Fin n, if u i = 0 then (0 : ℝ) else 2 / |u i| :=
    Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact le_rfl
      · positivity
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hcu_ge : ∀ i : Fin n, u i ≠ 0 → 2 ≤ c * |u i| := fun i hui ↦ by
    have hle_sum : 2 / |u i| ≤ ∑ j : Fin n, if u j = 0 then (0 : ℝ) else 2 / |u j| := by
      have hterm : (if u i = 0 then (0 : ℝ) else 2 / |u i|) = 2 / |u i| := by simp [hui]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun j ↦ if u j = 0 then (0 : ℝ) else 2 / |u j|)
        (fun j _ ↦ by
          split_ifs
          · exact le_rfl
          · positivity)
        (Finset.mem_univ i)
    have hle_c : 2 / |u i| ≤ c := by dsimp [c]; linarith
    exact (div_le_iff₀ (abs_pos.mpr hui)).mp hle_c
  let Φ : Fin n → ℝ → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ y ↦ Matrix.of fun _ _ ↦ max 0 (1 - |y 0|)
  let tHist : Fin n → Fin 1 → ℝ := 0
  let xHist : Fin n → Fin 1 → Fin 1 → ℝ := 0
  let θ : Fin n → Fin 1 → ℝ := 0
  let θHat : ℝ → Fin n → Fin 1 → ℝ := 0
  let x : ℝ → Fin n → Fin 1 → ℝ := fun t i _ ↦ c * Real.exp (ρ * t) * u i
  have hCond : IsConditionOne Φ tHist xHist := by
    rw [isConditionOne_iff_posDef_historyGram]
    intro i
    refine posDef_fin_one ?_
    rw [historyGram_def]
    simp [Φ, tHist, xHist, Finset.univ_unique, Fin.default_eq_zero, Matrix.mul_apply]
  have hCont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i)) := fun i ↦ by
    refine continuous_matrix fun _ _ ↦ ?_
    simp only [Function.uncurry, Φ, Matrix.of_apply]
    exact continuous_const.max
      (continuous_const.sub (((continuous_apply 0).comp continuous_snd).abs))
  have hBdd : ∀ i : Fin n,
      Bornology.IsBounded (Set.range (Function.uncurry (Φ i))) := fun i ↦ by
      refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).matrix.isBounded.subset ?_
      rintro _ ⟨⟨_, y⟩, rfl⟩
      rw [Set.mem_matrix]
      intro _ _
      simp only [Function.uncurry, Φ, Matrix.of_apply, Set.mem_Icc]
      exact ⟨le_max_left 0 _, max_le zero_le_one (by linarith [abs_nonneg (y 0)])⟩
  have hlap_x : ∀ (t : ℝ) (i : Fin n),
      (∑ j : Fin n, G.adjMatrix ℝ i j • (x t i - x t j)) 0 =
        c * Real.exp (ρ * t) * (lam * u i) := fun t i ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, x]
    have hmul :
        (∑ j : Fin n, G.adjMatrix ℝ i j *
            (c * Real.exp (ρ * t) * u i - c * Real.exp (ρ * t) * u j)) =
          c * Real.exp (ρ * t) * ∑ j : Fin n, G.adjMatrix ℝ i j * (u i - u j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, ← lapMatrix_mulVec_apply_sum_adjMatrix, heig, Pi.smul_apply, smul_eq_mul]
  have hfb : feedbackGain B P 0 0 = -(a + Real.sqrt (a ^ 2 + 1)) := by
    rw [feedbackGain_apply]
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, B, P, Matrix.of_apply]
    ring
  have hTraj : IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ 0 x θHat := by
    rw [isAdaptiveConsensusTrajectory_iff]
    refine ⟨fun i t _ ↦ ?_, fun i t ht ↦ ?_⟩
    · refine hasDerivWithinAt_pi.mpr <| Fin.forall_fin_one.mpr ?_
      have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (ρ * s)) (ρ * Real.exp (ρ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul ρ).exp
      have hd_x : HasDerivAt (fun s : ℝ ↦ x s i 0) (ρ * (c * Real.exp (ρ * t) * u i)) t :=
        ((hd_exp.const_mul c).mul_const (u i)).congr_deriv (by ring)
      refine hd_x.hasDerivWithinAt.congr_deriv ?_
      rw [closedLoopStateDrift_apply]
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        paramErr_apply, θ, θHat, Pi.zero_apply, sub_zero, mul_zero, A, B, Matrix.of_apply,
        one_mul, hlap_x, hfb]
      dsimp only [x, ρ]; ring
    · have hdrift0 : concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i = 0 := by
        ext k; revert k
        refine Fin.forall_fin_one.mpr ?_
        rw [concurrentUpdateDrift_apply]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply, Pi.zero_apply, θ, θHat,
          sub_zero, mul_zero, B, P, Matrix.of_apply, one_mul, hlap_x]
        by_cases hui : u i = 0
        · simp [hui]
        · have hexp_ge : 1 ≤ Real.exp (ρ * t) := Real.one_le_exp (mul_nonneg hρ_pos.le ht)
          have hge1 : 1 ≤ |x t i 0| := by
            have habs : |x t i 0| = (c * |u i|) * Real.exp (ρ * t) := by
              dsimp only [x]
              rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (Real.exp_pos _)]
              ring
            rw [habs]
            nlinarith [hcu_ge i hui]
          have hphi0 : Φ i t (x t i) 0 0 = 0 := by
            dsimp only [Φ]; rw [Matrix.of_apply, max_eq_left (by linarith)]
          rw [hphi0]; ring
      rw [hdrift0]; exact hasDerivWithinAt_const t (Set.Ici 0) (0 : Fin 1 → ℝ)
  have hex : ∃ i₀ j₀ : Fin n, u i₀ ≠ u j₀ := by
    by_contra hall
    push Not at hall
    let i₀ : Fin n := ⟨0, by omega⟩
    have hconst : ∀ i : Fin n, u i = u i₀ := fun i ↦ hall i i₀
    have hsum_eq : ∑ i : Fin n, u i = (n : ℝ) * u i₀ := by
      simp [hconst]
    rw [hu0] at hsum_eq
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hu_zero : u i₀ = 0 := by
      rcases mul_eq_zero.mp hsum_eq.symm with h | h
      · exact absurd h hn_ne
      · exact h
    have hsq_zero : ∑ i : Fin n, u i ^ 2 = 0 := by
      simp [hconst, hu_zero]
    linarith [hu1, hsq_zero]
  obtain ⟨i₀, j₀, hij⟩ := hex
  set K : ℝ := c * |u i₀ - u j₀|
  have hK_pos : 0 < K := mul_pos hc_pos (abs_pos.mpr (sub_ne_zero.mpr hij))
  have hdiam_atTop :
      Tendsto (Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop hK_pos
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hρ_pos tendsto_id)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    have hdiff : K * Real.exp (ρ * t) = |x t i₀ 0 - x t j₀ 0| := by
      dsimp only [K, x]
      have hfac : c * Real.exp (ρ * t) * u i₀ - c * Real.exp (ρ * t) * u j₀ =
          (c * Real.exp (ρ * t)) * (u i₀ - u j₀) := by ring
      rw [hfac, abs_mul, abs_of_pos (mul_pos hc_pos (Real.exp_pos _))]
      ring
    have hcoord : |x t i₀ 0 - x t j₀ 0| ≤
        ‖WithLp.toLp 2 (x t i₀) - WithLp.toLp 2 (x t j₀)‖ := by
      simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp 2 (x t i₀) - WithLp.toLp 2 (x t j₀)) 0
    exact hdiff ▸ hcoord.trans
      (Dynamics.norm_sub_le_configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t i₀ j₀)
  have hnot_conv : ¬ Dynamics.ConvergesToConsensus (fun i s ↦ WithLp.toLp 2 (x s i)) := by
    intro hconv
    rw [Dynamics.convergesToConsensus_iff] at hconv
    obtain ⟨t, ht1, htlt⟩ :=
      ((hdiam_atTop.eventually_ge_atTop (1 : ℝ)).and
        (hconv.eventually (Iio_mem_nhds zero_lt_one))).exists
    linarith
  exact ⟨A, B, P, Φ, tHist, xHist, θ, x, θHat,
    hStab, hARE, hCond, hCont, hBdd, hTraj, hdiam_atTop, hnot_conv⟩

end UniversalThresholdSharpness

end Papers.arxiv_2506_07203
