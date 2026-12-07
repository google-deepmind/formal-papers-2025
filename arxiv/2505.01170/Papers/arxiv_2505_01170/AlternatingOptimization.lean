module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Chenghong Bian, Haotian Wu, Deniz
   Gündüz, "Realizing Fully-Connected Layers Over the Air via Reconfigurable Intelligent
   Surfaces", arXiv:2505.01170 (v2), https://arxiv.org/abs/2505.01170. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01170.CombinerAndRIS
public import Papers.arxiv_2505_01170.PrecoderSubproblem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Alternating Optimization Algorithm, Monotone Convergence, and LoS Non-Vacuity

Formalization in Lean with standard Lean axioms of the overall alternating optimization (AO)
algorithm for the multi-RIS over-the-air fully-connected layer problem `(P1)`, its block-wise
descent and asymptotic stopping properties, a trace-curvature AO step variant, and concrete
multi-RIS line-of-sight (LoS) non-vacuity witnesses:

1. **Single-step alternating optimization operators (`aoStep`, `aoStepTrace`)**:
   - `aoStep`, `aoStep_def`, `aoStep_fst`, `aoStep_snd_fst`, `aoStep_snd_snd`,
     `aoStep_indep_precoder`: sequential update of transmit precoder `F₁` via `precoderOpt`,
     receive combiner `F₂` via `combinerOpt`, and RIS phase shifts `θ` via `risPhaseOpt` with
     spectral curvature bound `risCurvatureBound`.
   - `aoStep_isUnitModulusRIS`, `aoStep_feasible`, `aoStep_block_descent`, `aoStep_obj_le`,
     `aoStep_fixedPoint_feasible`, `aoStep_fixedPoint_block_min`: feasibility preservation,
     exact three-block monotone descent chain, and block-wise optimality of fixed points.
   - `aoStepTrace`, `aoStepTrace_def`, `aoStepTrace_fst`, `aoStepTrace_snd_fst`,
     `aoStepTrace_snd_snd`, `aoStepTrace_feasible`, `aoStepTrace_obj_le`: closed-form
     eigendecomposition-free AO step variant using `risTraceBound`.
2. **Iterative AO trajectory, monotone convergence, and stopping criterion (`aoIterate`)**:
   - `aoIterate`, `aoIterate_def`, `aoIterate_zero`, `aoIterate_succ`, `aoIterate_add`:
     iterated AO sequence starting from an initial triple `(F₁, F₂, θ)`.
   - `aoIterate_feasible`, `aoIterate_feasible_of_pos`: feasibility for all `n` from feasible
     initial data, and for all `n ≥ 1` from arbitrary `(F₂, θ)` initialization.
   - `aoIterate_obj_antitone`, `aoIterate_obj_tendsto`, `aoIterate_obj_tendsto_ciInf`,
     `aoIterate_stopping_criterion`, `aoIterate_stopping_criterion_uninit`: monotone objective
     descent, convergence to a nonnegative limit `L_obj ≥ 0`, and finite-time satisfaction of any
     positive objective-decrease threshold `ε > 0`.
3. **Intended-domain multi-RIS LoS non-vacuity and strict descent**:
   - `airFC_multiRIS_LoS_witness`, `airFC_active_power_LoS_witness`: concrete `N = 2, L = 2`
     multi-RIS rank-one LoS systems with linearly independent steering vectors achieving full
     effective channel rank `2 = W.rank` and strict single-step objective descent under `aoStep`
     in both slack/boundary (`Pmax = 2`) and active (`Pmax = 1`) transmit-power regimes.

## Source correspondence

- `AirFC_Conference.tex` (`arXiv:2505.01170v2`):
  - Section III.4, Algorithm 1 (`\label{alg1}`, lines 299–316): `aoStep`, `aoStep_indep_precoder`,
    `aoStep_feasible`, `aoStep_block_descent`, `aoStep_obj_le`, `aoIterate`,
    `aoIterate_feasible`, `aoIterate_feasible_of_pos`, `aoIterate_obj_antitone`,
    `aoIterate_obj_tendsto`, `aoIterate_stopping_criterion`,
    `aoIterate_stopping_criterion_uninit`.
  - Section III.3–III.4, trace curvature remark (`\mathrm{tr}(\Omega)` bound): `aoStepTrace`,
    `aoStepTrace_feasible`, `aoStepTrace_obj_le`.
  - Section II.B & Section III.4, multi-RIS LoS full-rank realization and strict AO descent:
    `airFC_multiRIS_LoS_witness`, `airFC_active_power_LoS_witness`.
-/

public section

namespace Papers.arxiv_2505_01170

open Filter Matrix PaperLib Set
open scoped ComplexOrder Matrix.Norms.Frobenius Topology

section SingleStepAO

/-! ### 1. Single-step alternating optimization updates and block-wise descent -/

/-- One full alternating optimization iteration updating the transmit precoder `F₁` via
`precoderOpt`, the receive combiner `F₂` via `combinerOpt`, and the multi-RIS phase shifts `θ`
via `risPhaseOpt` with spectral curvature parameter `risCurvatureBound`. -/
noncomputable def aoStep {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ) :=
  let F₁' := precoderOpt sys W Pmax s.2.1 s.2.2
  let F₂' := combinerOpt sys W σSq F₁' s.2.2
  let θ' := risPhaseOpt sys W F₁' F₂' (risCurvatureBound sys F₁' F₂') s.2.2
  (F₁', F₂', θ')

/-- Definitional equation for `aoStep`. -/
theorem aoStep_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    aoStep sys W Pmax σSq s =
      let F₁' := precoderOpt sys W Pmax s.2.1 s.2.2
      let F₂' := combinerOpt sys W σSq F₁' s.2.2
      let θ' := risPhaseOpt sys W F₁' F₂' (risCurvatureBound sys F₁' F₂') s.2.2
      (F₁', F₂', θ') := by
  rfl

/-- Updated transmit precoder component `(aoStep sys W Pmax σSq s).1`. -/
@[simp, grind =]
theorem aoStep_fst {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    (aoStep sys W Pmax σSq s).1 = precoderOpt sys W Pmax s.2.1 s.2.2 := by
  rfl

/-- Updated receive combiner component `(aoStep sys W Pmax σSq s).2.1`. -/
@[simp, grind =]
theorem aoStep_snd_fst {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    (aoStep sys W Pmax σSq s).2.1 =
      combinerOpt sys W σSq (precoderOpt sys W Pmax s.2.1 s.2.2) s.2.2 := by
  rfl

/-- Updated multi-RIS phase-shift component `(aoStep sys W Pmax σSq s).2.2`. -/
@[simp, grind =]
theorem aoStep_snd_snd {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    (aoStep sys W Pmax σSq s).2.2 =
      let F₁' := precoderOpt sys W Pmax s.2.1 s.2.2
      let F₂' := combinerOpt sys W σSq F₁' s.2.2
      risPhaseOpt sys W F₁' F₂' (risCurvatureBound sys F₁' F₂') s.2.2 := by
  rfl

/-- `aoStep` depends only on the receive combiner `F₂` and RIS phase configuration `θ`, not on
the incoming precoder component `F₁`. -/
theorem aoStep_indep_precoder {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (F₁ F₁' F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    aoStep sys W Pmax σSq (F₁, F₂, θ) = aoStep sys W Pmax σSq (F₁', F₂, θ) := by
  rfl

/-- The RIS phase configuration produced by `aoStep` always satisfies `IsUnitModulusRIS`. -/
theorem aoStep_isUnitModulusRIS {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    IsUnitModulusRIS (aoStep sys W Pmax σSq s).2.2 := by
  rw [aoStep_snd_snd]
  exact risPhaseOpt_isUnitModulusRIS sys W _ _ _ s.2.2

/-- Every output of `aoStep` satisfies `AirFCFeasible Pmax` whenever `0 < Pmax`, regardless of
whether the input iterate `s` is feasible. -/
theorem aoStep_feasible {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (σSq : ℝ) (hP : 0 < Pmax)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    AirFCFeasible Pmax (aoStep sys W Pmax σSq s).1 (aoStep sys W Pmax σSq s).2.2 := by
  rw [airFCFeasible_iff, aoStep_fst]
  exact ⟨precoderOpt_norm_sq_le sys W s.2.1 s.2.2 hP, aoStep_isUnitModulusRIS sys W Pmax σSq s⟩

/-- Descent of the combiner and RIS phase updates from the updated precoder `(aoStep ... s).1`
whenever `0 < σSq` and `IsUnitModulusRIS s.2.2`. -/
theorem aoStep_obj_le_after_precoder {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (hθ : IsUnitModulusRIS s.2.2) :
    airFCObj sys W σSq (aoStep sys W Pmax σSq s).1 (aoStep sys W Pmax σSq s).2.1
        (aoStep sys W Pmax σSq s).2.2 ≤
      airFCObj sys W σSq (aoStep sys W Pmax σSq s).1 s.2.1 s.2.2 := by
  rw [aoStep_fst, aoStep_snd_fst, aoStep_snd_snd]
  exact (airFCObj_risPhaseOpt_spectral_le sys W σSq _ _ hθ).trans
    (airFCObj_combinerOpt_le sys W hσ _ s.2.2 s.2.1)

/-- Exact three-stage block-descent chain of `aoStep`: for `0 < Pmax`, `0 < σSq`, and feasible
`s`, the RIS phase update, receive combiner update, and transmit precoder update each
monotonically decrease or preserve `airFCObj`. -/
theorem aoStep_block_descent {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (hfeas : AirFCFeasible Pmax s.1 s.2.2) :
    airFCObj sys W σSq (aoStep sys W Pmax σSq s).1 (aoStep sys W Pmax σSq s).2.1
        (aoStep sys W Pmax σSq s).2.2 ≤
      airFCObj sys W σSq (aoStep sys W Pmax σSq s).1 (aoStep sys W Pmax σSq s).2.1 s.2.2 ∧
    airFCObj sys W σSq (aoStep sys W Pmax σSq s).1 (aoStep sys W Pmax σSq s).2.1 s.2.2 ≤
      airFCObj sys W σSq (aoStep sys W Pmax σSq s).1 s.2.1 s.2.2 ∧
    airFCObj sys W σSq (aoStep sys W Pmax σSq s).1 s.2.1 s.2.2 ≤
      airFCObj sys W σSq s.1 s.2.1 s.2.2 := by
  have hθ : IsUnitModulusRIS s.2.2 := ((airFCFeasible_iff _ _ _).mp hfeas).2
  refine ⟨?_, ?_, ?_⟩
  · rw [aoStep_fst, aoStep_snd_fst, aoStep_snd_snd]
    exact airFCObj_risPhaseOpt_spectral_le sys W σSq _ _ hθ
  · rw [aoStep_fst, aoStep_snd_fst]
    exact airFCObj_combinerOpt_le sys W hσ _ s.2.2 s.2.1
  · rw [aoStep_fst]
    exact airFCObj_precoderOpt_le_of_feasible sys W σSq s.1 s.2.1 s.2.2 hP hfeas

/-- Monotone single-step objective descent under `aoStep` on feasible iterates whenever
`0 < Pmax` and `0 < σSq`. -/
theorem aoStep_obj_le {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (hfeas : AirFCFeasible Pmax s.1 s.2.2) :
    airFCObj sys W σSq (aoStep sys W Pmax σSq s).1 (aoStep sys W Pmax σSq s).2.1
        (aoStep sys W Pmax σSq s).2.2 ≤
      airFCObj sys W σSq s.1 s.2.1 s.2.2 := by
  obtain ⟨h1, h2, h3⟩ := aoStep_block_descent sys W hP hσ s hfeas
  exact (h1.trans h2).trans h3

/-- Any fixed point of `aoStep` is feasible when `0 < Pmax`. -/
theorem aoStep_fixedPoint_feasible {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (σSq : ℝ) (hP : 0 < Pmax)
    {s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)}
    (hfix : aoStep sys W Pmax σSq s = s) :
    AirFCFeasible Pmax s.1 s.2.2 := by
  rw [← hfix]
  exact aoStep_feasible sys W σSq hP s

/-- At any fixed point `s` of `aoStep` (with `0 < Pmax` and `0 < σSq`), `s.1` globally minimizes
the precoder subproblem, `s.2.1` globally minimizes the combiner subproblem, and `s.2.2` globally
minimizes the RIS quadratic majorizer centered at `s.2.2`. -/
theorem aoStep_fixedPoint_block_min {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq)
    {s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)}
    (hfix : aoStep sys W Pmax σSq s = s) :
    IsMinOn (fun F₁ => airFCObj sys W σSq F₁ s.2.1 s.2.2) {F₁ | ‖F₁‖ ^ 2 ≤ Pmax} s.1 ∧
      IsMinOn (fun F₂ => airFCObj sys W σSq s.1 F₂ s.2.2) Set.univ s.2.1 ∧
      IsMinOn (risMajorizer sys W s.1 s.2.1 (risCurvatureBound sys s.1 s.2.1) s.2.2)
        {θ | IsUnitModulusRIS θ} s.2.2 := by
  have h1 : precoderOpt sys W Pmax s.2.1 s.2.2 = s.1 := by
    simpa only [aoStep_fst] using congrArg Prod.fst hfix
  have h2 : combinerOpt sys W σSq s.1 s.2.2 = s.2.1 := by
    have hsnd := congrArg (fun p => p.2.1) hfix
    simpa only [aoStep_snd_fst, h1] using hsnd
  have h3 : risPhaseOpt sys W s.1 s.2.1 (risCurvatureBound sys s.1 s.2.1) s.2.2 = s.2.2 := by
    have htrd := congrArg (fun p => p.2.2) hfix
    simpa only [aoStep_snd_snd, h1, h2] using htrd
  refine ⟨?_, ?_, ?_⟩
  · have hmin := isMinOn_precoderSubproblem_precoderOpt sys W σSq s.2.1 s.2.2 hP
    rwa [h1] at hmin
  · have hmin := isMinOn_combinerSubproblem_combinerOpt sys W hσ s.1 s.2.2
    rwa [h2] at hmin
  · have hmin := isMinOn_risMajorizer_risPhaseOpt sys W s.1 s.2.1
      (risCurvatureBound sys s.1 s.2.1) s.2.2
    rwa [h3] at hmin

/-- Eigendecomposition-free alternating optimization step replacing the spectral bound
`risCurvatureBound` in the RIS MM phase update by the trace bound `risTraceBound`. -/
noncomputable def aoStepTrace {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ) :=
  let F₁' := precoderOpt sys W Pmax s.2.1 s.2.2
  let F₂' := combinerOpt sys W σSq F₁' s.2.2
  let θ' := risPhaseOpt sys W F₁' F₂' (risTraceBound sys F₁' F₂') s.2.2
  (F₁', F₂', θ')

/-- Definitional equation for `aoStepTrace`. -/
theorem aoStepTrace_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    aoStepTrace sys W Pmax σSq s =
      let F₁' := precoderOpt sys W Pmax s.2.1 s.2.2
      let F₂' := combinerOpt sys W σSq F₁' s.2.2
      let θ' := risPhaseOpt sys W F₁' F₂' (risTraceBound sys F₁' F₂') s.2.2
      (F₁', F₂', θ') := by
  rfl

/-- Updated transmit precoder component `(aoStepTrace sys W Pmax σSq s).1`. -/
@[simp, grind =]
theorem aoStepTrace_fst {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    (aoStepTrace sys W Pmax σSq s).1 = precoderOpt sys W Pmax s.2.1 s.2.2 := by
  rfl

/-- Updated receive combiner component `(aoStepTrace sys W Pmax σSq s).2.1`. -/
@[simp, grind =]
theorem aoStepTrace_snd_fst {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    (aoStepTrace sys W Pmax σSq s).2.1 =
      combinerOpt sys W σSq (precoderOpt sys W Pmax s.2.1 s.2.2) s.2.2 := by
  rfl

/-- Updated multi-RIS phase-shift component `(aoStepTrace sys W Pmax σSq s).2.2`. -/
@[simp, grind =]
theorem aoStepTrace_snd_snd {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    (aoStepTrace sys W Pmax σSq s).2.2 =
      let F₁' := precoderOpt sys W Pmax s.2.1 s.2.2
      let F₂' := combinerOpt sys W σSq F₁' s.2.2
      risPhaseOpt sys W F₁' F₂' (risTraceBound sys F₁' F₂') s.2.2 := by
  rfl

/-- Feasibility of `aoStepTrace` whenever `0 < Pmax`. -/
theorem aoStepTrace_feasible {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (σSq : ℝ) (hP : 0 < Pmax)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    AirFCFeasible Pmax (aoStepTrace sys W Pmax σSq s).1 (aoStepTrace sys W Pmax σSq s).2.2 := by
  rw [airFCFeasible_iff, aoStepTrace_fst, aoStepTrace_snd_snd]
  exact ⟨precoderOpt_norm_sq_le sys W s.2.1 s.2.2 hP,
    risPhaseOpt_isUnitModulusRIS sys W _ _ _ s.2.2⟩

/-- Monotone single-step objective descent under `aoStepTrace` on feasible iterates whenever
`0 < Pmax` and `0 < σSq`. -/
theorem aoStepTrace_obj_le {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (hfeas : AirFCFeasible Pmax s.1 s.2.2) :
    airFCObj sys W σSq (aoStepTrace sys W Pmax σSq s).1 (aoStepTrace sys W Pmax σSq s).2.1
        (aoStepTrace sys W Pmax σSq s).2.2 ≤
      airFCObj sys W σSq s.1 s.2.1 s.2.2 := by
  have hθ : IsUnitModulusRIS s.2.2 := ((airFCFeasible_iff _ _ _).mp hfeas).2
  rw [aoStepTrace_fst, aoStepTrace_snd_fst, aoStepTrace_snd_snd]
  exact ((airFCObj_risPhaseOpt_trace_le sys W σSq _ _ hθ).trans
    (airFCObj_combinerOpt_le sys W hσ _ s.2.2 s.2.1)).trans
    (airFCObj_precoderOpt_le_of_feasible sys W σSq s.1 s.2.1 s.2.2 hP hfeas)

end SingleStepAO

section AOConvergence

/-! ### 2. Alternating optimization trajectory, monotone convergence, and stopping criterion -/

/-- `n`-th iterate of alternating optimization `(aoStep sys W Pmax σSq)^[n] s₀` starting from
initial triple `s₀ = (F₁, F₂, θ)`. -/
noncomputable def aoIterate {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (n : ℕ) :
    Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ) :=
  (aoStep sys W Pmax σSq)^[n] s₀

/-- Definitional equation for `aoIterate`. -/
theorem aoIterate_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (n : ℕ) :
    aoIterate sys W Pmax σSq s₀ n = (aoStep sys W Pmax σSq)^[n] s₀ := by
  rfl

/-- At iteration `0`, `aoIterate` equals the initial state `s₀`. -/
@[simp, grind =]
theorem aoIterate_zero {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    aoIterate sys W Pmax σSq s₀ 0 = s₀ := by
  rfl

/-- One-step recursion `aoIterate ... (n + 1) = aoStep ... (aoIterate ... n)`. -/
@[simp, grind =]
theorem aoIterate_succ {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (n : ℕ) :
    aoIterate sys W Pmax σSq s₀ (n + 1) =
      aoStep sys W Pmax σSq (aoIterate sys W Pmax σSq s₀ n) := by
  exact Function.iterate_succ_apply' (aoStep sys W Pmax σSq) n s₀

/-- Semigroup shift identity for `aoIterate`: advancing `m + n` steps equals advancing `m` steps
from the `n`-th iterate. -/
theorem aoIterate_add {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (k n : ℕ) :
    aoIterate sys W Pmax σSq s₀ (k + n) =
      aoIterate sys W Pmax σSq (aoIterate sys W Pmax σSq s₀ n) k := by
  exact Function.iterate_add_apply (aoStep sys W Pmax σSq) k n s₀

/-- Every positive iterate `n ≥ 1` of `aoIterate` satisfies `AirFCFeasible Pmax` whenever
`0 < Pmax`, without any feasibility assumption on `s₀`. -/
theorem aoIterate_feasible_of_pos {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (σSq : ℝ) (hP : 0 < Pmax)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    {n : ℕ} (hn : 1 ≤ n) :
    AirFCFeasible Pmax (aoIterate sys W Pmax σSq s₀ n).1
      (aoIterate sys W Pmax σSq s₀ n).2.2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [aoIterate_succ]
  exact aoStep_feasible sys W σSq hP _

/-- Every iterate `n : ℕ` of `aoIterate` satisfies `AirFCFeasible Pmax` when `0 < Pmax` and
`s₀` is feasible. -/
theorem aoIterate_feasible {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (σSq : ℝ) (hP : 0 < Pmax)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (hfeas : AirFCFeasible Pmax s₀.1 s₀.2.2) (n : ℕ) :
    AirFCFeasible Pmax (aoIterate sys W Pmax σSq s₀ n).1
      (aoIterate sys W Pmax σSq s₀ n).2.2 := by
  rcases n with _ | k
  · exact hfeas
  · rw [aoIterate_succ]
    exact aoStep_feasible sys W σSq hP _

/-- The objective sequence `n ↦ airFCObj ... (aoIterate ... n)` is antitone (monotonically
nonincreasing) whenever `0 < Pmax`, `0 < σSq`, and `s₀` is feasible. -/
theorem aoIterate_obj_antitone {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (hfeas : AirFCFeasible Pmax s₀.1 s₀.2.2) :
    Antitone (fun n => airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
      (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [aoIterate_succ]
  exact aoStep_obj_le sys W hP hσ (aoIterate sys W Pmax σSq s₀ n)
    (aoIterate_feasible sys W σSq hP s₀ hfeas n)

/-- Convergence of the alternating optimization objective sequence to its nonnegative infimum
`⨅ n, obj n` when `0 < Pmax`, `0 < σSq`, and `s₀` is feasible. -/
theorem aoIterate_obj_tendsto_ciInf {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (hfeas : AirFCFeasible Pmax s₀.1 s₀.2.2) :
    Tendsto
      (fun n => airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
        (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2)
      atTop
      (nhds (⨅ n : ℕ, airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
        (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2)) := by
  refine tendsto_atTop_ciInf (aoIterate_obj_antitone sys W hP hσ s₀ hfeas) ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact airFCObj_nonneg sys W hσ.le _ _ _

/-- Monotone convergence of the alternating optimization objective values to a nonnegative limit
`L_obj ≥ 0` bounding the sequence from below. -/
theorem aoIterate_obj_tendsto {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (hfeas : AirFCFeasible Pmax s₀.1 s₀.2.2) :
    ∃ L_obj : ℝ, 0 ≤ L_obj ∧
      (∀ n : ℕ, L_obj ≤ airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
        (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2) ∧
      Tendsto
        (fun n => airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
          (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2)
        atTop (nhds L_obj) := by
  let f : ℕ → ℝ := fun n => airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
    (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2
  have hnn : ∀ n, 0 ≤ f n := fun n => airFCObj_nonneg sys W hσ.le _ _ _
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩
  refine ⟨⨅ n, f n, le_ciInf hnn, fun n => ciInf_le hbdd n,
    aoIterate_obj_tendsto_ciInf sys W hP hσ s₀ hfeas⟩

/-- Asymptotic termination guarantee for the objective-decrease stopping rule: for every threshold
`ε > 0`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, the single-iteration objective decrease
is nonnegative and strictly smaller than `ε`. -/
theorem aoIterate_stopping_criterion {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    (hfeas : AirFCFeasible Pmax s₀.1 s₀.2.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      0 ≤ airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
            (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2 -
          airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ (n + 1)).1
            (aoIterate sys W Pmax σSq s₀ (n + 1)).2.1
            (aoIterate sys W Pmax σSq s₀ (n + 1)).2.2 ∧
      airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
          (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2 -
        airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ (n + 1)).1
          (aoIterate sys W Pmax σSq s₀ (n + 1)).2.1
          (aoIterate sys W Pmax σSq s₀ (n + 1)).2.2 < ε := by
  let f : ℕ → ℝ := fun n => airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
    (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2
  have hanti : Antitone f := aoIterate_obj_antitone sys W hP hσ s₀ hfeas
  obtain ⟨L_obj, _, _, htend⟩ := aoIterate_obj_tendsto sys W hP hσ s₀ hfeas
  have hdiff : Tendsto (fun n => f n - f (n + 1)) atTop (nhds 0) := by
    have hsub : Tendsto (fun n => f n - f (n + 1)) atTop (nhds (L_obj - L_obj)) :=
      htend.sub (htend.comp (tendsto_add_atTop_nat 1))
    rwa [sub_self] at hsub
  have hev : ∀ᶠ n in atTop, f n - f (n + 1) ∈ Set.Iio ε := hdiff (Iio_mem_nhds hε)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn => ⟨sub_nonneg.mpr (hanti (Nat.le_succ n)), hN₀ n hn⟩⟩

/-- Stopping criterion from an arbitrary uninitialized triple `s₀` (requiring only `(F₂, θ)` to
evaluate step `1`): for every `ε > 0`, there exists `N₀ ≥ 1` after which all consecutive objective
decreases lie in `[0, ε)`. -/
theorem aoIterate_stopping_criterion_uninit {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) {Pmax σSq : ℝ}
    (hP : 0 < Pmax) (hσ : 0 < σSq)
    (s₀ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      0 ≤ airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
            (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2 -
          airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ (n + 1)).1
            (aoIterate sys W Pmax σSq s₀ (n + 1)).2.1
            (aoIterate sys W Pmax σSq s₀ (n + 1)).2.2 ∧
      airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ n).1
          (aoIterate sys W Pmax σSq s₀ n).2.1 (aoIterate sys W Pmax σSq s₀ n).2.2 -
        airFCObj sys W σSq (aoIterate sys W Pmax σSq s₀ (n + 1)).1
          (aoIterate sys W Pmax σSq s₀ (n + 1)).2.1
          (aoIterate sys W Pmax σSq s₀ (n + 1)).2.2 < ε := by
  let s₁ := aoStep sys W Pmax σSq s₀
  have hfeas₁ : AirFCFeasible Pmax s₁.1 s₁.2.2 := aoStep_feasible sys W σSq hP s₀
  obtain ⟨M₀, hM₀⟩ := aoIterate_stopping_criterion sys W hP hσ s₁ hfeas₁ hε
  refine ⟨M₀ + 1, Nat.succ_le_succ (Nat.zero_le M₀), fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.succ_le_succ (Nat.zero_le M₀)) hn)
  have hk : M₀ ≤ k := Nat.le_of_succ_le_succ hn
  have hshift₁ : aoIterate sys W Pmax σSq s₀ (k + 1) = aoIterate sys W Pmax σSq s₁ k := by
    simpa only [aoIterate_succ, aoIterate_zero] using aoIterate_add sys W Pmax σSq s₀ k 1
  have hshift₂ : aoIterate sys W Pmax σSq s₀ (k + 1 + 1) =
      aoIterate sys W Pmax σSq s₁ (k + 1) := by
    simpa only [aoIterate_succ, aoIterate_zero] using aoIterate_add sys W Pmax σSq s₀ (k + 1) 1
  rw [hshift₁, hshift₂]
  exact hM₀ k hk

end AOConvergence

section IntendedDomainWitness

/-! ### 3. Multi-RIS LoS non-vacuity and strict descent witnesses -/

private def witnessLoSSystem : MultiRISSystem 2 2 (equalPartitionElements 2 1) where
  Hbar i := Matrix.vecMulVec (fun _ => 1) (star (Pi.single i 1))
  Hhat i := Matrix.vecMulVec (Pi.single i 1) (star (fun _ => 1))

private lemma linearIndependent_fin2_basis :
    LinearIndependent ℂ (fun i : Fin 2 => Pi.single i (1 : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrFun hg i
  fin_cases i <;> simpa [Fin.sum_univ_two, Pi.single_apply] using hi

private lemma frobenius_norm_sq_one_fin2 :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  norm_num

private lemma witnessLoSSystem_effectiveChannel_one :
    witnessLoSSystem.effectiveChannel (fun _ _ => (1 : ℂ)) = 1 := by
  have hterm : ∀ (i r c : Fin 2),
      (witnessLoSSystem.Hhat i *
          Matrix.diagonal (fun _ : Fin (equalPartitionElements 2 1 i) => (1 : ℂ)) *
        witnessLoSSystem.Hbar i) r c =
        (Pi.single i 1 : Fin 2 → ℂ) r * star ((Pi.single i 1 : Fin 2 → ℂ) c) := by
    intro i r c
    simp only [witnessLoSSystem, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change ∑ _ : Fin 1,
      ((Pi.single i 1 : Fin 2 → ℂ) r * star (1 : ℂ)) * (1 : ℂ) *
        ((1 : ℂ) * star ((Pi.single i 1 : Fin 2 → ℂ) c)) = _
    simp
  ext r c
  rw [MultiRISSystem.effectiveChannel_def]
  simp only [Matrix.sum_apply, hterm]
  fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two]

/-- Concrete intended-domain non-vacuity witness with `N = 2` antennas, `L = 2` single-element
surfaces (`m = equalPartitionElements 2 1`), linearly independent rank-one LoS steering vectors
achieving full channel rank `2 = W.rank`, `Pmax = 2 > 0`, `σSq = 1 > 0`, and strict single-step
descent under `aoStep`. -/
theorem airFC_multiRIS_LoS_witness :
    ∃ (sys : MultiRISSystem 2 2 (equalPartitionElements 2 1))
      (W : Matrix (Fin 2) (Fin 2) ℂ)
      (u v : Fin 2 → Fin 2 → ℂ)
      (a b : ∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ)
      (s₀ : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ×
        (∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ)),
      IsRankOneLoSChannel sys u v a b ∧
      LinearIndependent ℂ u ∧
      LinearIndependent ℂ v ∧
      (sys.effectiveChannel s₀.2.2).rank = 2 ∧
      W.rank = 2 ∧
      AirFCFeasible 2 s₀.1 s₀.2.2 ∧
      airFCObj sys W 1 (aoStep sys W 2 1 s₀).1 (aoStep sys W 2 1 s₀).2.1
          (aoStep sys W 2 1 s₀).2.2 <
        airFCObj sys W 1 s₀.1 s₀.2.1 s₀.2.2 := by
  let u : Fin 2 → Fin 2 → ℂ := fun i => Pi.single i 1
  let a : ∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ := fun _ _ => 1
  let θ₀ : ∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ := fun _ _ => 1
  let s₀ : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ×
      (∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ) := (0, 1, θ₀)
  have hH : witnessLoSSystem.effectiveChannel θ₀ = 1 := witnessLoSSystem_effectiveChannel_one
  have hfeas₀ : AirFCFeasible 2 (0 : Matrix (Fin 2) (Fin 2) ℂ) θ₀ := by
    rw [airFCFeasible_iff]
    refine ⟨?_, isUnitModulusRIS_one⟩
    rw [norm_zero]
    norm_num
  refine ⟨witnessLoSSystem, 1, u, u, a, a, s₀, ⟨fun _ => rfl, fun _ => rfl⟩,
    linearIndependent_fin2_basis, linearIndependent_fin2_basis, ?_, ?_, hfeas₀, ?_⟩
  · change (witnessLoSSystem.effectiveChannel θ₀).rank = 2
    rw [hH, Matrix.rank_one, Fintype.card_fin]
  · rw [Matrix.rank_one, Fintype.card_fin]
  · have hP : (0 : ℝ) < 2 := by norm_num
    have hσ : (0 : ℝ) < 1 := by norm_num
    have hstep12 : airFCObj witnessLoSSystem 1 1 (aoStep witnessLoSSystem 1 2 1 s₀).1
          (aoStep witnessLoSSystem 1 2 1 s₀).2.1 (aoStep witnessLoSSystem 1 2 1 s₀).2.2 ≤
        airFCObj witnessLoSSystem 1 1 (aoStep witnessLoSSystem 1 2 1 s₀).1 1 θ₀ :=
      aoStep_obj_le_after_precoder witnessLoSSystem 1 2 hσ s₀ isUnitModulusRIS_one
    have hstep3 : airFCObj witnessLoSSystem 1 1 (aoStep witnessLoSSystem 1 2 1 s₀).1 1 θ₀ ≤
        airFCObj witnessLoSSystem 1 1 1 1 θ₀ := by
      rw [aoStep_fst]
      exact airFCObj_precoderOpt_le witnessLoSSystem 1 1 1 1 θ₀ hP frobenius_norm_sq_one_fin2.le
    have hval_cand : airFCObj witnessLoSSystem 1 1 1 1 θ₀ = 2 := by
      rw [airFCObj_def, hH, Matrix.mul_one, Matrix.mul_one, sub_self, norm_zero,
        frobenius_norm_sq_one_fin2]
      norm_num
    have hval_init : airFCObj witnessLoSSystem 1 1 0 1 θ₀ = 4 := by
      rw [airFCObj_def, hH, Matrix.mul_zero, zero_sub, norm_neg, frobenius_norm_sq_one_fin2]
      norm_num
    change airFCObj witnessLoSSystem 1 1 (aoStep witnessLoSSystem 1 2 1 s₀).1
        (aoStep witnessLoSSystem 1 2 1 s₀).2.1 (aoStep witnessLoSSystem 1 2 1 s₀).2.2 <
      airFCObj witnessLoSSystem 1 1 0 1 θ₀
    linarith

/-- Active transmit-power regime witness (`Pmax = 1 < ‖Υ.pinv * W‖_F^2 = 2`) in the two-RIS
rank-one LoS model: `precoderOptLambda > 0`, the updated precoder saturates `‖F₁'‖_F^2 = Pmax`,
and `aoStep` strictly decreases `airFCObj`. -/
theorem airFC_active_power_LoS_witness :
    ∃ (sys : MultiRISSystem 2 2 (equalPartitionElements 2 1))
      (W : Matrix (Fin 2) (Fin 2) ℂ)
      (s₀ : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ×
        (∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ)),
      (sys.effectiveChannel s₀.2.2).rank = 2 ∧
      AirFCFeasible 1 s₀.1 s₀.2.2 ∧
      0 < precoderOptLambda sys W 1 s₀.2.1 s₀.2.2 ∧
      ‖(aoStep sys W 1 1 s₀).1‖ ^ 2 = 1 ∧
      airFCObj sys W 1 (aoStep sys W 1 1 s₀).1 (aoStep sys W 1 1 s₀).2.1
          (aoStep sys W 1 1 s₀).2.2 <
        airFCObj sys W 1 s₀.1 s₀.2.1 s₀.2.2 := by
  let θ₀ : ∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ := fun _ _ => 1
  let s₀ : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ×
      (∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ) := (0, 1, θ₀)
  have hH : witnessLoSSystem.effectiveChannel θ₀ = 1 := witnessLoSSystem_effectiveChannel_one
  have hΥ : precoderUpsilon witnessLoSSystem 1 θ₀ = 1 := by
    rw [precoderUpsilon_def, hH, Matrix.mul_one]
  have hU : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [Matrix.conjTranspose_one, Matrix.mul_one]
    exact isUnit_one
  have hpinv :
      (precoderUpsilon witnessLoSSystem 1 θ₀).pinv * (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [hΥ, Optimization.pinv_mul_eq_inv_conjTranspose_mul 1 1 hU]
    simp
  have hact :
      (1 : ℝ) <
        ‖(precoderUpsilon witnessLoSSystem 1 θ₀).pinv * (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 := by
    rw [hpinv, frobenius_norm_sq_one_fin2]
    norm_num
  have hP : (0 : ℝ) < 1 := by norm_num
  have hspec := precoderOptLambda_spec_active witnessLoSSystem 1 1 θ₀ hP hact
  have hfeas₀ : AirFCFeasible 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) θ₀ := by
    rw [airFCFeasible_iff]
    refine ⟨?_, isUnitModulusRIS_one⟩
    rw [norm_zero]
    norm_num
  refine ⟨witnessLoSSystem, 1, s₀, ?_, hfeas₀, hspec.1, ?_, ?_⟩
  · change (witnessLoSSystem.effectiveChannel θ₀).rank = 2
    rw [hH, Matrix.rank_one, Fintype.card_fin]
  · rw [aoStep_fst, precoderOpt_eq_cand_of_active witnessLoSSystem 1 1 θ₀ hact]
    exact hspec.2.2
  · let Fhalf : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hFhalf_norm : ‖Fhalf‖ ^ 2 = 2⁻¹ := by
      rw [norm_smul, mul_pow, frobenius_norm_sq_one_fin2]
      norm_num
    have hstep12 : airFCObj witnessLoSSystem 1 1 (aoStep witnessLoSSystem 1 1 1 s₀).1
          (aoStep witnessLoSSystem 1 1 1 s₀).2.1 (aoStep witnessLoSSystem 1 1 1 s₀).2.2 ≤
        airFCObj witnessLoSSystem 1 1 (aoStep witnessLoSSystem 1 1 1 s₀).1 1 θ₀ :=
      aoStep_obj_le_after_precoder witnessLoSSystem 1 1 hP s₀ isUnitModulusRIS_one
    have hstep3 : airFCObj witnessLoSSystem 1 1 (aoStep witnessLoSSystem 1 1 1 s₀).1 1 θ₀ ≤
        airFCObj witnessLoSSystem 1 1 Fhalf 1 θ₀ := by
      rw [aoStep_fst]
      exact airFCObj_precoderOpt_le witnessLoSSystem 1 1 Fhalf 1 θ₀ hP (by linarith)
    have hsub : (1 : Matrix (Fin 2) (Fin 2) ℂ) * witnessLoSSystem.effectiveChannel θ₀ * Fhalf -
        1 = -Fhalf := by
      rw [hH, Matrix.one_mul, Matrix.one_mul]
      ext i j
      simp only [Fhalf, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hval_cand : airFCObj witnessLoSSystem 1 1 Fhalf 1 θ₀ = 5 / 2 := by
      rw [airFCObj_def, hsub, norm_neg, hFhalf_norm, frobenius_norm_sq_one_fin2]
      norm_num
    have hval_init : airFCObj witnessLoSSystem 1 1 0 1 θ₀ = 4 := by
      rw [airFCObj_def, hH, Matrix.mul_zero, zero_sub, norm_neg, frobenius_norm_sq_one_fin2]
      norm_num
    change airFCObj witnessLoSSystem 1 1 (aoStep witnessLoSSystem 1 1 1 s₀).1
        (aoStep witnessLoSSystem 1 1 1 s₀).2.1 (aoStep witnessLoSSystem 1 1 1 s₀).2.2 <
      airFCObj witnessLoSSystem 1 1 0 1 θ₀
    linarith

end IntendedDomainWitness

end Papers.arxiv_2505_01170
