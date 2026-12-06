module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.PerturbationDuhamel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Singular Perturbation Theorem 2.1 & Initial-Condition Disproof

Formalizes the main singular perturbation theorem of Section 2 (Theorem 2.1, `main.tex:299–319`)
and Section 3 of `arXiv:2508.03942` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Disproof of the literal `∃ ρ_f > 0, ∀ ρ_x ρ_y ρ_t > 0` quantifier order (`main.tex:300`)**:
   explicit nonlinear slow-fast Filippov system `counterexampleSystem` (`f_+ = 1`, `f_- = -3/2`,
   `g(x, y, ε) = -x - y`, `h(x, y, ε) = x + 2y`, `y_c(x) = -x`, `x₀ = 0`) satisfying all global
   Section 2 standing assumptions (Assumptions 1–3, `U = univ`, `g(x, y_c(x), 0) = 0`, `C^2` slow
   manifold, uniform Hurwitz stability and exponential decay, global reduced attracting sliding,
   and `h_{rd,x}^0 ≠ 0`) as well as `S_- < T_- < T_+ < S_+`, together with an explicit
   `NonSlidingFullTraj` witness showing that for any `ρ_f > 0`, choosing
   `ρ_y = 2 e^{ρ_t} (ρ_t + 2)` yields fast transient excursion `‖y(ε t) - y(0)‖ > ρ_f ε`. This
   disproves both the literal printed statement (`thm_main_approx_literal_false`) and the
   statement with repaired `-` drift sign (`thm_main_approx_quantifier_order_false`).
2. **Repaired Theorem 2.1 (`thm_main_approx`)**: reversing the quantifier order so `ρ_f > 0` may
   depend on `(ρ_x, ρ_y)` while remaining uniform in the rescaled time horizon `ρ_t > 0`, every
   non-sliding full-system trajectory starting from `(x₀ + ε δ_x, y_c(x₀) + ε δ_y)` with
   `‖δ_x‖ ≤ ρ_x`, `‖δ_y‖ ≤ ρ_y`, `0 < ε < ε_max` satisfies Eq. (11) on
   `t ∈ [0, ρ_t]` with a continuous perturbation `r` bounded uniformly by `ρ_f` across all
   `t ∈ ℝ`, `ε ∈ [0, ε_max]`, `‖δ_x‖ ≤ ρ_x`, `‖δ_y‖ ≤ ρ_y`.

## Main declarations

* `Papers.arxiv_2508_03942.counterexampleSystem`: explicit `C^2` slow-fast Filippov system in
  the repelling sliding regime `S_- < T_- < T_+ < S_+` (`main.tex:300–318`).
* `Papers.arxiv_2508_03942.counterexampleSystem_nonSlidingFullTraj`: joint non-vacuity witness
  of `SlowFastFilippovSystem` and `NonSlidingFullTraj`.
* `Papers.arxiv_2508_03942.thm_main_approx_literal_false`: disproof of the literal quantifier
  order and printed `+` sign in Theorem 2.1 (`main.tex:300, 313`) under all Section 2 assumptions.
* `Papers.arxiv_2508_03942.thm_main_approx_quantifier_order_false`: disproof of the quantifier
  order `∃ ρ_f > 0, ∀ ρ_x ρ_y ρ_t > 0` (`main.tex:300`) even with the repaired `-` fast-drift sign.
* `Papers.arxiv_2508_03942.SlowFastFilippovSystem.thm_main_approx`: repaired Theorem 2.1
  (`∀ ρ_x > 0, ∀ ρ_y > 0, ∃ ρ_f > 0, ∀ ρ_t > 0, ∃ ε_max > 0, ...`) with `ρ_f` independent of
  the rescaled time horizon `ρ_t`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 2
  (`main.tex:299–327`, Theorem 2.1, Eq. (11)) and Section 3 (`main.tex:350–452`).

## Formalization notes

- In `main.tex:300–318` (Theorem 2.1), `ρ_f > 0` is quantified before
  `ρ_x, ρ_y > 0`. Because `r(0, δ_x, δ_y, ε) = 0` whereas at time `τ = 1`, `‖y(ε) - y(0)‖ / ε`
  grows linearly with `‖δ_y‖ ≤ ρ_y`, no `ρ_f` can be uniform over all `ρ_y > 0` even after fixing
  the drift sign. Quantifying `ρ_f` after `(ρ_x, ρ_y)` and independently of `ρ_t > 0` yields
  `thm_main_approx`. See `Papers/arxiv_2508_03942/README.md`.
-/

public section

open Filter Set Topology Metric MeasureTheory

namespace Papers.arxiv_2508_03942

/-! ### 1. Explicit Counterexample System & Disproof of Literal `main.tex:300` Quantifiers -/

private lemma counterexample_gy₀_eq :
    fderiv ℝ (fun y : ℝ ↦ (0 - y : ℝ)) 0 = -(ContinuousLinearMap.id ℝ ℝ) := by
  have h1 : HasFDerivAt (fun y : ℝ ↦ (-1 : ℝ) • y) ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).const_smul (-1 : ℝ)
  have h2 : HasFDerivAt (fun y : ℝ ↦ (0 - y : ℝ)) (-(ContinuousLinearMap.id ℝ ℝ)) 0 := by
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [smul_eq_mul]
    · rw [neg_smul, one_smul]
  exact h2.fderiv

private lemma counterexample_hx₀_eq :
    fderiv ℝ (fun x : ℝ ↦ x + 2 * 0) 0 = ContinuousLinearMap.id ℝ ℝ := by
  have h : HasFDerivAt (fun x : ℝ ↦ x + 2 * 0) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x : ℝ ↦ by simp)
  exact h.fderiv

private lemma counterexample_hy₀_eq :
    fderiv ℝ (fun y : ℝ ↦ (0 : ℝ) + 2 * y) 0 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  have h : HasFDerivAt (fun y : ℝ ↦ (0 : ℝ) + 2 * y) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).const_smul (2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y : ℝ ↦ by simp [smul_eq_mul])
  exact h.fderiv

private lemma counterexample_gx₀_eq :
    fderiv ℝ (fun x : ℝ ↦ (-x - 0 : ℝ)) 0 = -(ContinuousLinearMap.id ℝ ℝ) := by
  have h1 : HasFDerivAt (fun x : ℝ ↦ (-1 : ℝ) • x) ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).const_smul (-1 : ℝ)
  have h2 : HasFDerivAt (fun x : ℝ ↦ (-x - 0 : ℝ)) (-(ContinuousLinearMap.id ℝ ℝ)) 0 := by
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
    · simp [smul_eq_mul]
    · rw [neg_smul, one_smul]
  exact h2.fderiv

private lemma counterexample_gy₀_hurwitz :
    (fderiv ℝ (fun y : ℝ ↦ (-0 - y : ℝ)) (-0)).IsHurwitzStable := by
  rw [neg_zero, counterexample_gy₀_eq]
  exact ContinuousLinearMap.isHurwitzStable_neg_id

private lemma counterexample_gyInv_apply (y : ℝ) :
    (gyInvEquiv (fderiv ℝ (fun y : ℝ ↦ (-0 - y : ℝ)) (-0))
      counterexample_gy₀_hurwitz).symm y = -y := by
  set A := fderiv ℝ (fun y : ℝ ↦ (-0 - y : ℝ)) (-0)
  have hA : A.IsHurwitzStable := counterexample_gy₀_hurwitz
  have h1 : (gyInvEquiv A hA) (-y) = y := by
    rw [gyInvEquiv_apply]
    dsimp [A]
    rw [neg_zero, counterexample_gy₀_eq]
    simp
  conv_lhs => rw [← h1]
  exact (gyInvEquiv A hA).symm_apply_apply (-y)

/-- Explicit `C^2` slow-fast Filippov system on `ℝ × ℝ` (`f_+ = 1`, `f_- = -3/2`,
`g(x, y, ε) = -x - y`, `h(x, y, ε) = x + 2y`, `y_c(x) = -x`, `x₀ = 0`, `U = univ`), satisfying
`S_- = -3 < T_- = -3/2 < T_+ = 1 < S_+ = 2` and `f_{rd,s}^0 = 0` (`main.tex:300–318`). -/
noncomputable def counterexampleSystem : SlowFastFilippovSystem ℝ ℝ where
  fPlus _ _ _ := 1
  fMinus _ _ _ := -3 / 2
  g x y _ := -x - y
  h x y _ := x + 2 * y
  yc x := -x
  x₀ := 0
  U := univ
  isOpen_U := isOpen_univ
  mem_U := trivial
  g_yc_zero := by ring
  h_yc_zero := by ring
  contDiffOn_fPlus := contDiffOn_const
  contDiffOn_fMinus := contDiffOn_const
  contDiffOn_g := ((contDiff_fst.neg).sub (contDiff_fst.comp contDiff_snd)).contDiffOn
  contDiffOn_h := (contDiff_fst.add
    (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).contDiffOn
  gy₀_hurwitz := counterexample_gy₀_hurwitz
  reduced_sliding := by
    rw [ODE.isFilippovAttracting_iff]
    change (fderiv ℝ (fun x ↦ x + 2 * (-0 : ℝ)) 0 -
        (fderiv ℝ (fun y : ℝ ↦ (0 : ℝ) + 2 * y) (-0)).comp
          ((gyInvEquiv _ _).symm.toContinuousLinearMap.comp
            (fderiv ℝ (fun x : ℝ ↦ -x - (-0 : ℝ)) 0))) (1 : ℝ) < 0 ∧
      0 < (fderiv ℝ (fun x ↦ x + 2 * (-0 : ℝ)) 0 -
        (fderiv ℝ (fun y : ℝ ↦ (0 : ℝ) + 2 * y) (-0)).comp
          ((gyInvEquiv _ _).symm.toContinuousLinearMap.comp
            (fderiv ℝ (fun x : ℝ ↦ -x - (-0 : ℝ)) 0))) (-3 / 2 : ℝ)
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    have h1 : ((gyInvEquiv (fderiv ℝ (fun y : ℝ ↦ (-0 - y : ℝ)) (-0))
        counterexample_gy₀_hurwitz).symm : ℝ →L[ℝ] ℝ) (-1 : ℝ) = 1 := by
      change (gyInvEquiv _ _).symm (-1 : ℝ) = 1
      simpa using counterexample_gyInv_apply (-1)
    have h2 : ((gyInvEquiv (fderiv ℝ (fun y : ℝ ↦ (-0 - y : ℝ)) (-0))
        counterexample_gy₀_hurwitz).symm : ℝ →L[ℝ] ℝ) (3 / 2 : ℝ) = -3 / 2 := by
      change (gyInvEquiv _ _).symm (3 / 2 : ℝ) = -3 / 2
      simpa [neg_div] using counterexample_gyInv_apply (3 / 2)
    have hhx1 : fderiv ℝ (fun x ↦ x + 2 * (-0 : ℝ)) 0 = ContinuousLinearMap.id ℝ ℝ := by
      rw [neg_zero]; exact counterexample_hx₀_eq
    have hhy1 : fderiv ℝ (fun y : ℝ ↦ (0 : ℝ) + 2 * y) (-0) =
        (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      rw [neg_zero]; exact counterexample_hy₀_eq
    have hgx1 : fderiv ℝ (fun x : ℝ ↦ -x - (-0 : ℝ)) 0 = -(ContinuousLinearMap.id ℝ ℝ) := by
      rw [neg_zero]; exact counterexample_gx₀_eq
    rw [hhx1, hhy1, hgx1]
    simp only [ContinuousLinearMap.id_apply, smul_apply, neg_apply, smul_eq_mul]
    rw [h1, show -(-3 / 2 : ℝ) = 3 / 2 by ring, h2]
    norm_num

@[simp]
theorem counterexampleSystem_x₀ : counterexampleSystem.x₀ = 0 := by
  dsimp [counterexampleSystem]

@[simp]
theorem counterexampleSystem_yc (x : ℝ) : counterexampleSystem.yc x = -x := by
  dsimp [counterexampleSystem]

private lemma counterexampleSystem_gyInv (y : ℝ) :
    counterexampleSystem.toLinearized.gyInv y = -y := by
  have h1 : counterexampleSystem.toLinearized.gy₀ (-y) = y := by
    rw [SlowFastFilippovSystem.toLinearized_gy₀]
    change fderiv ℝ (fun z : ℝ ↦ (-0 - z : ℝ)) (-0 : ℝ) (-y) = y
    rw [neg_zero, counterexample_gy₀_eq]
    simp
  conv_lhs => rw [← h1]
  exact LinearizedSlowFast.gyInv_gy₀ _ _

theorem counterexampleSystem_levels :
    counterexampleSystem.toLinearized.SMinus = -3 ∧
      counterexampleSystem.toLinearized.TMinus = -3 / 2 ∧
      counterexampleSystem.toLinearized.TPlus = 1 ∧
      counterexampleSystem.toLinearized.SPlus = 2 ∧
      counterexampleSystem.toLinearized.frds₀ = 0 := by
  have hgx : counterexampleSystem.toLinearized.gx₀ = -(ContinuousLinearMap.id ℝ ℝ) := by
    rw [SlowFastFilippovSystem.toLinearized_gx₀]
    change fderiv ℝ (fun x : ℝ ↦ (-x - (-0 : ℝ))) 0 = _
    rw [neg_zero]
    exact counterexample_gx₀_eq
  have hhx : counterexampleSystem.toLinearized.hx₀ = ContinuousLinearMap.id ℝ ℝ := by
    rw [SlowFastFilippovSystem.toLinearized_hx₀]
    change fderiv ℝ (fun x : ℝ ↦ x + 2 * (-0 : ℝ)) 0 = _
    rw [neg_zero]
    exact counterexample_hx₀_eq
  have hhy : counterexampleSystem.toLinearized.hy₀ = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [SlowFastFilippovSystem.toLinearized_hy₀]
    change fderiv ℝ (fun y : ℝ ↦ (0 : ℝ) + 2 * y) (-0 : ℝ) = _
    rw [neg_zero]
    exact counterexample_hy₀_eq
  have hfP : counterexampleSystem.toLinearized.fPlus₀ = 1 :=
    SlowFastFilippovSystem.toLinearized_fPlus₀ _
  have hfM : counterexampleSystem.toLinearized.fMinus₀ = -3 / 2 :=
    SlowFastFilippovSystem.toLinearized_fMinus₀ _
  have hS_m : counterexampleSystem.toLinearized.SMinus = -3 := by
    rw [LinearizedSlowFast.SMinus_def, LinearizedSlowFast.yslMinus_def, hfM, hgx, hhy]
    simp [counterexampleSystem_gyInv]
    norm_num
  have hT_m : counterexampleSystem.toLinearized.TMinus = -3 / 2 := by
    rw [LinearizedSlowFast.TMinus_def, hfM, hhx]; simp
  have hT_p : counterexampleSystem.toLinearized.TPlus = 1 := by
    rw [LinearizedSlowFast.TPlus_def, hfP, hhx]; simp
  have hS_p : counterexampleSystem.toLinearized.SPlus = 2 := by
    rw [LinearizedSlowFast.SPlus_def, LinearizedSlowFast.yslPlus_def, hfP, hgx, hhy]
    simp [counterexampleSystem_gyInv]
  have hf0 : counterexampleSystem.toLinearized.frds₀ = 0 := by
    rw [LinearizedSlowFast.frds₀_eq, LinearizedSlowFast.alphaRd_eq, map_sub,
      LinearizedSlowFast.hrdx₀_fPlus₀_eq, LinearizedSlowFast.hrdx₀_fMinus₀_eq,
      hT_p, hS_p, hT_m, hS_m, hfP, hfM]
    norm_num
  exact ⟨hS_m, hT_m, hT_p, hS_p, hf0⟩

theorem counterexampleSystem_isRepellingSlidingCase :
    counterexampleSystem.toLinearized.IsRepellingSlidingCase := by
  obtain ⟨h1, h2, h3, h4, _⟩ := counterexampleSystem_levels
  rw [LinearizedSlowFast.isRepellingSlidingCase_def, h1, h2, h3, h4]
  norm_num

/-- Joint non-vacuity and explicit non-sliding full-system trajectory for `counterexampleSystem`
starting at `(0, ε ρ_y)` with `ρ_y = 2 e^{ρ_t}(ρ_t + 2)` on `s ∈ [0, ε ρ_t]`: `x(s) = s`,
`y(s) = ε ((ρ_y - 1) e^{-s/ε} + 1 - s/ε)`, staying strictly in `{h > 0}` on `[0, ε ρ_t]`. -/
theorem counterexampleSystem_nonSlidingFullTraj {ρ_t ε : ℝ} (hρt : 0 ≤ ρ_t) (hε : 0 < ε) :
    let ρ_y := 2 * Real.exp ρ_t * (ρ_t + 2)
    let x : ℝ → ℝ := fun s ↦ s
    let y : ℝ → ℝ := fun s ↦ ε * ((ρ_y - 1) * Real.exp (-s / ε) + 1 - s / ε)
    x 0 = counterexampleSystem.x₀ + ε * 0 ∧
    y 0 = counterexampleSystem.yc counterexampleSystem.x₀ + ε * ρ_y ∧
    Nonempty (NonSlidingFullTraj counterexampleSystem ε (ε * ρ_t) x y) := by
  intro ρ_y x y
  have hx0 : x 0 = counterexampleSystem.x₀ + ε * 0 := by simp [x]
  have hy0 : y 0 = counterexampleSystem.yc counterexampleSystem.x₀ + ε * ρ_y := by
    dsimp [y]; simp
  have hpos_h : ∀ s ∈ Icc (0 : ℝ) (ε * ρ_t),
      0 < counterexampleSystem.h (x s) (y s) ε := by
    intro s hs
    have hτ_le : s / ε ≤ ρ_t := (div_le_iff₀ hε).2 (by linarith [hs.2])
    have hexp_ge : Real.exp (-ρ_t) ≤ Real.exp (-s / ε) :=
      Real.exp_le_exp.2 (by rw [neg_div]; exact neg_le_neg hτ_le)
    have hexp_le1 : Real.exp (-s / ε) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs.1) hε.le)
    have hexp_prod : 1 ≤ Real.exp ρ_t * Real.exp (-s / ε) := by
      calc (1 : ℝ) = Real.exp ρ_t * Real.exp (-ρ_t) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ Real.exp ρ_t * Real.exp (-s / ε) := by gcongr
    have hval : counterexampleSystem.h (x s) (y s) ε =
        ε * (2 * ((2 * Real.exp ρ_t * (ρ_t + 2) - 1) * Real.exp (-s / ε)) + 2 - s / ε) := by
      change s + 2 * (ε * ((ρ_y - 1) * Real.exp (-s / ε) + 1 - s / ε)) = _
      have hε0 : ε ≠ 0 := hε.ne'
      dsimp [ρ_y]; field_simp [hε0]; ring
    rw [hval]
    refine mul_pos hε ?_
    have h1 : 2 * (ρ_t + 2) ≤ 2 * Real.exp ρ_t * (ρ_t + 2) * Real.exp (-s / ε) := by
      have : 2 * Real.exp ρ_t * (ρ_t + 2) * Real.exp (-s / ε) =
          2 * (ρ_t + 2) * (Real.exp ρ_t * Real.exp (-s / ε)) := by ring
      rw [this]; nlinarith
    nlinarith
  refine ⟨hx0, hy0, ⟨{
    branch := fun _ ↦ true
    T_nonneg := mul_nonneg hε.le hρt
    eps_pos := hε
    x_cont := continuous_id.continuousOn
    y_cont := by dsimp [y]; fun_prop
    branch_meas := measurable_const
    in_U := fun _ _ ↦ trivial
    branch_pos := fun _ _ _ ↦ rfl
    branch_neg := fun s hs hneg ↦ False.elim ((lt_asymm (hpos_h s hs) hneg))
    x_eq := fun t _ ↦ by
      change t = 0 + ∫ _s in (0 : ℝ)..t, (1 : ℝ)
      simp
    y_deriv := fun t _ ↦ by
      have hder : HasDerivAt y
          (ε * ((ρ_y - 1) * (-(1 / ε) * Real.exp (-t / ε)) - 1 / ε)) t := by
        have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / ε))
            (-(1 / ε) * Real.exp (-t / ε)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ -s / ε) (-(1 / ε)) t := by
            have := (hasDerivAt_id t).neg.div_const ε
            simpa [neg_div, one_div] using this
          simpa [mul_comm] using hlin.exp
        exact ((((he.const_mul (ρ_y - 1)).add_const 1).sub
          ((hasDerivAt_id t).div_const ε)).const_mul ε).congr_deriv (by ring)
      have hrhs : ε⁻¹ • counterexampleSystem.g (x t) (y t) ε =
          ε * ((ρ_y - 1) * (-(1 / ε) * Real.exp (-t / ε)) - 1 / ε) := by
        change ε⁻¹ * (-t - ε * ((ρ_y - 1) * Real.exp (-t / ε) + 1 - t / ε)) = _
        have hε0 : ε ≠ 0 := hε.ne'
        field_simp [hε0]; ring
      rw [hrhs]
      exact hder.hasDerivWithinAt }⟩⟩

private lemma counterexampleSystem_fderiv_gy (x : ℝ) :
    fderiv ℝ (fun y ↦ counterexampleSystem.g x y 0) (counterexampleSystem.yc x) =
      -(ContinuousLinearMap.id ℝ ℝ) := by
  have h1 : HasFDerivAt (fun y : ℝ ↦ (-x : ℝ) + (-1 : ℝ) • y)
      (-(ContinuousLinearMap.id ℝ ℝ)) (-x) := by
    simpa [neg_smul] using ((hasFDerivAt_id (𝕜 := ℝ) (-x)).const_smul (-1 : ℝ)).const_add (-x)
  have h2 : HasFDerivAt (fun y : ℝ ↦ counterexampleSystem.g x y 0)
      (-(ContinuousLinearMap.id ℝ ℝ)) (counterexampleSystem.yc x) :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      change -x - y = -x + (-1 : ℝ) * y; ring)
  exact h2.fderiv

private lemma counterexampleSystem_fderiv_h_reduced (x : ℝ) :
    fderiv ℝ (fun x' ↦ counterexampleSystem.h x' (counterexampleSystem.yc x') 0) x =
      -(ContinuousLinearMap.id ℝ ℝ) := by
  have h1 : HasFDerivAt (fun x' : ℝ ↦ (-1 : ℝ) • x')
      ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x :=
    (hasFDerivAt_id x).const_smul (-1 : ℝ)
  have h2 : HasFDerivAt (fun x' ↦ counterexampleSystem.h x' (counterexampleSystem.yc x') 0)
      (-(ContinuousLinearMap.id ℝ ℝ)) x := by
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ ?_)).congr_fderiv ?_
    · change x' + 2 * (-x') = (-1 : ℝ) * x'; ring
    · rw [neg_smul, one_smul]
  exact h2.fderiv

private lemma counterexampleSystem_hurwitz_uniform :
    ∃ c_stab : ℝ, 0 < c_stab ∧ ∀ (x : ℝ) (z : ℂ),
      Polynomial.aeval z
        ((fderiv ℝ (fun y ↦ counterexampleSystem.g x y 0)
          (counterexampleSystem.yc x) : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly = 0 →
        z.re < -c_stab := by
  refine ⟨1 / 2, by norm_num, fun x z hz ↦ ?_⟩
  rw [counterexampleSystem_fderiv_gy] at hz
  change (-(1 : ℝ →ₗ[ℝ] ℝ)).charpoly.aeval z = 0 at hz
  let b := Module.Basis.singleton (Fin 1) ℝ
  rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly, Matrix.det_fin_one] at hz
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C] at hz
  rw [show LinearMap.toMatrix b b (-(1 : ℝ →ₗ[ℝ] ℝ)) 0 0 = -1 by
    simp [b, LinearMap.toMatrix_apply]] at hz
  rw [sub_eq_zero.1 hz]; norm_num

private lemma counterexampleSystem_exp_decay_uniform :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (x : ℝ) (t : ℝ), 0 ≤ t →
      ‖NormedSpace.exp
        (t • fderiv ℝ (fun y ↦ counterexampleSystem.g x y 0)
          (counterexampleSystem.yc x))‖ ≤ K * Real.exp (-c * t) := by
  obtain ⟨K, c, hK, hc, hdecay⟩ :=
    (ContinuousLinearMap.isHurwitzStable_neg_id (E := ℝ)).exists_exp_decay
  refine ⟨K, c, hK, hc, fun x t ht ↦ ?_⟩
  rw [counterexampleSystem_fderiv_gy]
  exact hdecay t ht

private lemma counterexampleSystem_reduced_sliding_global (x : ℝ) :
    ODE.IsFilippovAttracting
      (fderiv ℝ (fun x' ↦ counterexampleSystem.h x' (counterexampleSystem.yc x') 0)
        x).toLinearMap
      (counterexampleSystem.fPlus x (counterexampleSystem.yc x) 0)
      (counterexampleSystem.fMinus x (counterexampleSystem.yc x) 0) := by
  rw [counterexampleSystem_fderiv_h_reduced, ODE.isFilippovAttracting_iff]
  dsimp [counterexampleSystem]
  simp
  norm_num

private lemma counterexampleSystem_no_uniform_rho_f (v : ℝ) (hv : v = 0) :
    ¬ (∃ ρ_f > 0, ∀ ρ_x ρ_y ρ_t : ℝ, 0 < ρ_x → 0 < ρ_y → 0 < ρ_t →
      ∃ ε_max > 0, ∀ (ε : ℝ) (x : ℝ → ℝ) (y : ℝ → ℝ),
        0 < ε → ε < ε_max →
        ‖x 0 - counterexampleSystem.x₀‖ ≤ ε * ρ_x →
        ‖y 0 - counterexampleSystem.yc counterexampleSystem.x₀‖ ≤ ε * ρ_y →
        NonSlidingFullTraj counterexampleSystem ε (ε * ρ_t) x y →
        ∃ r : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ,
          Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ r p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (∀ t δ_x δ_y ε', ‖δ_x‖ ≤ ρ_x → ‖δ_y‖ ≤ ρ_y → ε' ∈ Icc 0 ε_max →
            ‖r t δ_x δ_y ε'‖ ≤ ρ_f) ∧
          ∀ t ∈ Icc 0 ρ_t,
            (x (ε * t) - x 0, y (ε * t) - y 0) =
              (ε * t) • (counterexampleSystem.toLinearized.frds₀, v) +
                ε • r t (ε⁻¹ • (x 0 - counterexampleSystem.x₀))
                  (ε⁻¹ • (y 0 - counterexampleSystem.yc counterexampleSystem.x₀)) ε) := by
  rintro ⟨ρ_f, hρf, hbound⟩
  let ρ_t : ℝ := ρ_f + 1
  let ρ_y : ℝ := 2 * Real.exp ρ_t * (ρ_t + 2)
  have hρt : 0 < ρ_t := by positivity
  have hρy : 0 < ρ_y := by positivity
  obtain ⟨ε_max, hεmax, htraj⟩ := hbound 1 ρ_y ρ_t zero_lt_one hρy hρt
  let ε : ℝ := ε_max / 2
  have hε : 0 < ε := half_pos hεmax
  have hε_lt : ε < ε_max := half_lt_self hεmax
  obtain ⟨hx0, hy0, ⟨traj⟩⟩ := counterexampleSystem_nonSlidingFullTraj hρt.le hε
  let x : ℝ → ℝ := fun s ↦ s
  let y : ℝ → ℝ := fun s ↦ ε * ((ρ_y - 1) * Real.exp (-s / ε) + 1 - s / ε)
  have hx_norm : ‖x 0 - counterexampleSystem.x₀‖ ≤ ε * 1 := by simp [x]; linarith
  have hy_norm : ‖y 0 - counterexampleSystem.yc counterexampleSystem.x₀‖ ≤ ε * ρ_y := by
    have h0 : y 0 - counterexampleSystem.yc counterexampleSystem.x₀ = ε * ρ_y := by
      dsimp [y]; simp
    rw [h0, Real.norm_eq_abs, abs_of_pos (mul_pos hε hρy)]
  obtain ⟨r, _, hr_bd, hr_eq⟩ := htraj ε x y hε hε_lt hx_norm hy_norm traj
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) ρ_t := ⟨zero_le_one, by dsimp [ρ_t]; linarith⟩
  have heq1 := hr_eq 1 h1_mem
  have hfrd0 : counterexampleSystem.toLinearized.frds₀ = 0 := counterexampleSystem_levels.2.2.2.2
  rw [hfrd0, hv] at heq1
  have hsnd := congrArg Prod.snd heq1
  simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add] at hsnd
  have hy_at_eps : y (ε * 1) - y 0 = -ε * (ρ_y * (1 - Real.exp (-1)) + Real.exp (-1)) := by
    dsimp [y]
    simp only [mul_one, zero_div, neg_zero, Real.exp_zero]
    rw [neg_div, div_self hε.ne']
    ring
  have hdx_norm : ‖ε⁻¹ • (x 0 - counterexampleSystem.x₀)‖ ≤ 1 := by simp [x]
  have hdy_norm : ‖ε⁻¹ • (y 0 - counterexampleSystem.yc counterexampleSystem.x₀)‖ ≤ ρ_y := by
    have h0 : y 0 - counterexampleSystem.yc counterexampleSystem.x₀ = ε * ρ_y := by
      dsimp [y]; simp
    rw [h0, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, Real.norm_of_nonneg hρy.le]
  have hr_le : ‖(r 1 (ε⁻¹ • (x 0 - counterexampleSystem.x₀))
      (ε⁻¹ • (y 0 - counterexampleSystem.yc counterexampleSystem.x₀)) ε).2‖ ≤ ρ_f :=
    (norm_snd_le _).trans (hr_bd 1 _ _ ε hdx_norm hdy_norm ⟨hε.le, hε_lt.le⟩)
  have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hpos_rhs : 0 < ρ_y * (1 - Real.exp (-1)) + Real.exp (-1) := by
    have h1 : 0 < 1 - Real.exp (-1) := by linarith
    have h2 : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    positivity
  have hscale : ε * (ρ_y * (1 - Real.exp (-1)) + Real.exp (-1)) ≤ ε * ρ_f := by
    have h1 : ‖y (ε * 1) - y 0‖ ≤ ε * ρ_f := by
      rw [hsnd, norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left hr_le hε.le
    rwa [hy_at_eps, Real.norm_eq_abs, neg_mul, abs_neg,
      abs_of_pos (mul_pos hε hpos_rhs)] at h1
  have hexp_pos_t : 1 ≤ Real.exp ρ_t := Real.one_le_exp hρt.le
  have hlarge : ρ_f < ρ_y * (1 - Real.exp (-1)) + Real.exp (-1) := by
    have h2 : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    dsimp [ρ_y, ρ_t]
    nlinarith
  have hprod : ε * ρ_f < ε * (ρ_y * (1 - Real.exp (-1)) + Real.exp (-1)) :=
    mul_lt_mul_of_pos_left hlarge hε
  linarith

/-- Disproof of the literal quantifier order and printed `+` sign in Theorem 2.1
(`main.tex:300–318`), even under all global Section 2 standing assumptions (Assumptions 1–3,
`U = univ`, `g(x, y_c(x), 0) = 0`, `C^2` slow manifold, uniform Hurwitz stability and exponential
decay, global reduced attracting sliding, and `h_{rd,x}^0 ≠ 0`): for any `ρ_f > 0`, taking
`counterexampleSystem`, `ρ_x = 1`, `ρ_t = ρ_f + 1`, and `ρ_y = 2 e^{ρ_t}(ρ_t + 2)` yields a
non-sliding trajectory starting at `(0, ε ρ_y)` whose fast coordinate at `t = 1` violates
`|r| ≤ ρ_f`. -/
theorem thm_main_approx_literal_false :
    ¬ (∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        (S : SlowFastFilippovSystem E F),
        S.toLinearized.IsRepellingSlidingCase →
        S.U = univ →
        (∀ x : E, S.g x (S.yc x) 0 = 0) →
        ContDiff ℝ 2 S.yc →
        (∃ c_stab : ℝ, 0 < c_stab ∧ ∀ (x : E) (z : ℂ),
          Polynomial.aeval z
            ((fderiv ℝ (fun y ↦ S.g x y 0) (S.yc x) : F →L[ℝ] F) :
              F →ₗ[ℝ] F).charpoly = 0 →
            z.re < -c_stab) →
        (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (x : E) (t : ℝ), 0 ≤ t →
          ‖NormedSpace.exp (t • fderiv ℝ (fun y ↦ S.g x y 0) (S.yc x))‖ ≤
            K * Real.exp (-c * t)) →
        (∀ x : E, ODE.IsFilippovAttracting
          (fderiv ℝ (fun x' ↦ S.h x' (S.yc x') 0) x).toLinearMap
          (S.fPlus x (S.yc x) 0) (S.fMinus x (S.yc x) 0)) →
        S.toLinearized.hrdx₀ ≠ 0 →
        ∃ ρ_f > 0, ∀ ρ_x ρ_y ρ_t : ℝ, 0 < ρ_x → 0 < ρ_y → 0 < ρ_t →
          ∃ ε_max > 0, ∀ (ε : ℝ) (x : ℝ → E) (y : ℝ → F),
            0 < ε → ε < ε_max →
            ‖x 0 - S.x₀‖ ≤ ε * ρ_x → ‖y 0 - S.yc S.x₀‖ ≤ ε * ρ_y →
            NonSlidingFullTraj S ε (ε * ρ_t) x y →
            ∃ r : ℝ → E → F → ℝ → E × F,
              Continuous (fun p : ℝ × E × F × ℝ ↦ r p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
              (∀ t δ_x δ_y ε', ‖δ_x‖ ≤ ρ_x → ‖δ_y‖ ≤ ρ_y → ε' ∈ Icc 0 ε_max →
                ‖r t δ_x δ_y ε'‖ ≤ ρ_f) ∧
              ∀ t ∈ Icc 0 ρ_t,
                (x (ε * t) - x 0, y (ε * t) - y 0) =
                  (ε * t) • (S.toLinearized.frds₀,
                    S.toLinearized.gyInv (S.toLinearized.gx₀ S.toLinearized.frds₀)) +
                    ε • r t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε) := by
  intro hlit
  have hinst := hlit counterexampleSystem counterexampleSystem_isRepellingSlidingCase rfl
    (fun x ↦ by change -x - (-x) = 0; ring)
    (by change ContDiff ℝ 2 (fun x : ℝ ↦ -x); exact contDiff_id.neg)
    counterexampleSystem_hurwitz_uniform
    counterexampleSystem_exp_decay_uniform
    counterexampleSystem_reduced_sliding_global
    counterexampleSystem.toLinearized.hrdx₀_ne_zero
  exact counterexampleSystem_no_uniform_rho_f _
    (by rw [counterexampleSystem_levels.2.2.2.2, map_zero, map_zero]) hinst

/-- Disproof of the literal quantifier order `∃ ρ_f > 0, ∀ ρ_x ρ_y ρ_t > 0` in
Theorem 2.1 (`main.tex:300`) even with the **repaired** `-` fast-drift sign
`-[g_y^0]^{-1} g_x^0 f_{rd,s}(x_0)` and all global Section 2 standing assumptions: because
`f_{rd,s}^0 = 0` on `counterexampleSystem`, both drift signs give `(0, 0)`, isolating the
quantifier-order discrepancy independently of the drift sign. -/
theorem thm_main_approx_quantifier_order_false :
    ¬ (∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        (S : SlowFastFilippovSystem E F),
        S.toLinearized.IsRepellingSlidingCase →
        S.U = univ →
        (∀ x : E, S.g x (S.yc x) 0 = 0) →
        ContDiff ℝ 2 S.yc →
        (∃ c_stab : ℝ, 0 < c_stab ∧ ∀ (x : E) (z : ℂ),
          Polynomial.aeval z
            ((fderiv ℝ (fun y ↦ S.g x y 0) (S.yc x) : F →L[ℝ] F) :
              F →ₗ[ℝ] F).charpoly = 0 →
            z.re < -c_stab) →
        (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (x : E) (t : ℝ), 0 ≤ t →
          ‖NormedSpace.exp (t • fderiv ℝ (fun y ↦ S.g x y 0) (S.yc x))‖ ≤
            K * Real.exp (-c * t)) →
        (∀ x : E, ODE.IsFilippovAttracting
          (fderiv ℝ (fun x' ↦ S.h x' (S.yc x') 0) x).toLinearMap
          (S.fPlus x (S.yc x) 0) (S.fMinus x (S.yc x) 0)) →
        S.toLinearized.hrdx₀ ≠ 0 →
        ∃ ρ_f > 0, ∀ ρ_x ρ_y ρ_t : ℝ, 0 < ρ_x → 0 < ρ_y → 0 < ρ_t →
          ∃ ε_max > 0, ∀ (ε : ℝ) (x : ℝ → E) (y : ℝ → F),
            0 < ε → ε < ε_max →
            ‖x 0 - S.x₀‖ ≤ ε * ρ_x → ‖y 0 - S.yc S.x₀‖ ≤ ε * ρ_y →
            NonSlidingFullTraj S ε (ε * ρ_t) x y →
            ∃ r : ℝ → E → F → ℝ → E × F,
              Continuous (fun p : ℝ × E × F × ℝ ↦ r p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
              (∀ t δ_x δ_y ε', ‖δ_x‖ ≤ ρ_x → ‖δ_y‖ ≤ ρ_y → ε' ∈ Icc 0 ε_max →
                ‖r t δ_x δ_y ε'‖ ≤ ρ_f) ∧
              ∀ t ∈ Icc 0 ρ_t,
                (x (ε * t) - x 0, y (ε * t) - y 0) =
                  (ε * t) • (S.toLinearized.frds₀,
                    -S.toLinearized.gyInv (S.toLinearized.gx₀ S.toLinearized.frds₀)) +
                    ε • r t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε) := by
  intro hlit
  have hinst := hlit counterexampleSystem counterexampleSystem_isRepellingSlidingCase rfl
    (fun x ↦ by change -x - (-x) = 0; ring)
    (by change ContDiff ℝ 2 (fun x : ℝ ↦ -x); exact contDiff_id.neg)
    counterexampleSystem_hurwitz_uniform
    counterexampleSystem_exp_decay_uniform
    counterexampleSystem_reduced_sliding_global
    counterexampleSystem.toLinearized.hrdx₀_ne_zero
  exact counterexampleSystem_no_uniform_rho_f _
    (by rw [counterexampleSystem_levels.2.2.2.2, map_zero, map_zero, neg_zero]) hinst

/-! ### 2. Repaired Singular Perturbation Theorem 2.1 -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma rescaledX_drift_norm_le {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y)
    {τ B_H B_H0 B_Y B_Y0 δ : ℝ} (hτ : τ ∈ Icc 0 ρ_t)
    (hH_bd : |rescaledH S ε x y τ| ≤ B_H) (hH0_bd : |rescaledH S ε x y 0| ≤ B_H0)
    (hY_bd : ‖rescaledY S ε x y τ‖ ≤ B_Y) (hY0_bd : ‖rescaledY S ε x y 0‖ ≤ B_Y0)
    (hδ_nn : 0 ≤ δ) (hδ_mul : ρ_t * δ ≤ 1)
    (hvx_err : ∀ v ∈ Icc 0 τ,
      ‖(if traj.branch (ε * v) then S.fPlus (x (ε * v)) (y (ε * v)) ε
        else S.fMinus (x (ε * v)) (y (ε * v)) ε) -
       (if traj.branch (ε * v) then S.toLinearized.fPlus₀ else S.toLinearized.fMinus₀)‖ ≤ δ)
    (hrdx_pos : 0 < S.toLinearized.hrdx₀ (S.toLinearized.fMinus₀ - S.toLinearized.fPlus₀)) :
    ‖rescaledX S ε x τ - rescaledX S ε x 0 - τ • S.toLinearized.frds₀‖ ≤
      ((B_H + B_H0 + ‖S.toLinearized.hy₀.comp S.toLinearized.gyInv‖ * (B_Y + B_Y0) +
          ‖S.toLinearized.hrdx₀‖) /
        S.toLinearized.hrdx₀ (S.toLinearized.fMinus₀ - S.toLinearized.fPlus₀)) *
          ‖S.toLinearized.fMinus₀ - S.toLinearized.fPlus₀‖ + 1 := by
  let L := S.toLinearized
  let vx : ℝ → E := fun v ↦
    if traj.branch (ε * v) then S.fPlus (x (ε * v)) (y (ε * v)) ε
    else S.fMinus (x (ε * v)) (y (ε * v)) ε
  let vx₀ : ℝ → E := fun v ↦ if traj.branch (ε * v) then L.fPlus₀ else L.fMinus₀
  let wp : ℝ → ℝ := fun v ↦ if traj.branch (ε * v) then 1 else 0
  let wm : ℝ → ℝ := fun v ↦ if traj.branch (ε * v) then 0 else 1
  let A : Set ℝ := {v : ℝ | traj.branch (ε * v) = true}
  have hA : MeasurableSet A :=
    (traj.branch_meas.comp (measurable_const_mul ε)) (measurableSet_singleton true)
  have hwp_meas : AEStronglyMeasurable wp (volume.restrict (Icc 0 τ)) := by
    have heq : wp = A.piecewise (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) := by
      ext v; simp [wp, A, Set.piecewise]
    rw [heq]
    exact AEStronglyMeasurable.piecewise hA.nullMeasurableSet
      aestronglyMeasurable_const aestronglyMeasurable_const
  have hwm_meas : AEStronglyMeasurable wm (volume.restrict (Icc 0 τ)) := by
    have heq : wm = A.piecewise (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := by
      ext v; simp [wm, A, Set.piecewise]
    rw [heq]
    exact AEStronglyMeasurable.piecewise hA.nullMeasurableSet
      aestronglyMeasurable_const aestronglyMeasurable_const
  have hwp_on : IntegrableOn wp (Icc 0 τ) :=
    Integrable.of_bound hwp_meas 1 (Eventually.of_forall fun v ↦ by
      dsimp [wp]; split_ifs <;> norm_num)
  have hwm_on : IntegrableOn wm (Icc 0 τ) :=
    Integrable.of_bound hwm_meas 1 (Eventually.of_forall fun v ↦ by
      dsimp [wm]; split_ifs <;> norm_num)
  have hwp_int : IntervalIntegrable wp volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).2 hwp_on
  have hwm_int : IntervalIntegrable wm volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).2 hwm_on
  have hwp_smul_int : IntervalIntegrable (fun v ↦ wp v • L.fPlus₀) volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).2 (hwp_on.smul_const L.fPlus₀)
  have hwm_smul_int : IntervalIntegrable (fun v ↦ wm v • L.fMinus₀) volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).2 (hwm_on.smul_const L.fMinus₀)
  let Tp : ℝ := ∫ v in (0 : ℝ)..τ, wp v
  let Tm : ℝ := ∫ v in (0 : ℝ)..τ, wm v
  have hTp_add_Tm : Tp + Tm = τ := by
    rw [← intervalIntegral.integral_add hwp_int hwm_int]
    have h1 : (fun v ↦ wp v + wm v) = fun _ ↦ (1 : ℝ) := by
      ext v; dsimp [wp, wm]; split_ifs <;> norm_num
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hvx₀_eq : vx₀ = fun v ↦ wp v • L.fPlus₀ + wm v • L.fMinus₀ := by
    ext v; dsimp [vx₀, wp, wm]; split_ifs <;> simp
  have hvx₀_int_eq : (∫ v in (0 : ℝ)..τ, vx₀ v) = Tp • L.fPlus₀ + Tm • L.fMinus₀ := by
    rw [hvx₀_eq, intervalIntegral.integral_add hwp_smul_int hwm_smul_int,
      intervalIntegral.integral_smul_const wp L.fPlus₀,
      intervalIntegral.integral_smul_const wm L.fMinus₀]
  have hvx₀_ii : IntervalIntegrable vx₀ volume 0 τ :=
    hvx₀_eq ▸ hwp_smul_int.add hwm_smul_int
  have hvx_ii : IntervalIntegrable vx volume 0 τ :=
    ((integrableOn_rescaled_vel traj).mono_set
      (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable
  let Ex : ℝ → E := fun v ↦ vx v - vx₀ v
  have hEx_ii : IntervalIntegrable Ex volume 0 τ := hvx_ii.sub hvx₀_ii
  have hX_split : rescaledX S ε x τ - rescaledX S ε x 0 =
      (Tp • L.fPlus₀ + Tm • L.fMinus₀) + ∫ v in (0 : ℝ)..τ, Ex v := by
    have h0τ := rescaledX_sub_eq_integral traj ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1
    change rescaledX S ε x τ - rescaledX S ε x 0 = ∫ v in (0 : ℝ)..τ, vx v at h0τ
    have hvx_decomp : (fun v ↦ vx v) = fun v ↦ vx₀ v + Ex v := by ext v; dsimp [Ex]; abel
    rw [h0τ, hvx_decomp, intervalIntegral.integral_add hvx₀_ii hEx_ii, hvx₀_int_eq]
  have hEx_norm : ‖∫ v in (0 : ℝ)..τ, Ex v‖ ≤ 1 := by
    refine (intervalIntegral.norm_integral_le_integral_norm hτ.1).trans ?_
    have hmono := intervalIntegral.integral_mono_on hτ.1 hEx_ii.norm
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ δ) volume 0 τ)
      fun v hv ↦ hvx_err v hv
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_right hτ.2 hδ_nn).trans hδ_mul)
  let δm : ℝ := Tm - τ * L.alphaRd
  have hdrift_eq : Tp • L.fPlus₀ + Tm • L.fMinus₀ - τ • L.frds₀ = δm • (L.fMinus₀ - L.fPlus₀) := by
    rw [L.frds₀_eq]
    have hcoeff : Tp - τ + τ * L.alphaRd = -δm := by dsimp [δm]; linarith
    calc
      Tp • L.fPlus₀ + Tm • L.fMinus₀ - τ • (L.fPlus₀ + L.alphaRd • (L.fMinus₀ - L.fPlus₀))
          = (Tp - τ + τ * L.alphaRd) • L.fPlus₀ + (Tm - τ * L.alphaRd) • L.fMinus₀ := by module
      _ = (-δm) • L.fPlus₀ + δm • L.fMinus₀ := by rw [hcoeff]
      _ = δm • (L.fMinus₀ - L.fPlus₀) := by module
  have hX_drift : rescaledX S ε x τ - rescaledX S ε x 0 - τ • L.frds₀ =
      δm • (L.fMinus₀ - L.fPlus₀) + ∫ v in (0 : ℝ)..τ, Ex v := by
    rw [hX_split, ← hdrift_eq]; abel
  have hhr_from_H : L.hrdx₀ (rescaledX S ε x τ - rescaledX S ε x 0) =
      (rescaledH S ε x y τ - rescaledH S ε x y 0) +
        L.hy₀ (L.gyInv (rescaledY S ε x y τ - rescaledY S ε x y 0)) := by
    simp only [rescaledH_apply, LinearizedSlowFast.switchFun_apply, map_sub]
    ring
  have hhr_abs : |L.hrdx₀ (rescaledX S ε x τ - rescaledX S ε x 0)| ≤
      B_H + B_H0 + ‖L.hy₀.comp L.gyInv‖ * (B_Y + B_Y0) := by
    rw [hhr_from_H]
    have h1 : |rescaledH S ε x y τ - rescaledH S ε x y 0| ≤ B_H + B_H0 :=
      (abs_sub _ _).trans (add_le_add hH_bd hH0_bd)
    have h2 : |L.hy₀ (L.gyInv (rescaledY S ε x y τ - rescaledY S ε x y 0))| ≤
        ‖L.hy₀.comp L.gyInv‖ * (B_Y + B_Y0) := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm (L.hy₀.comp L.gyInv) _).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hY_bd hY0_bd))
          (norm_nonneg _))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hhr_from_drift : L.hrdx₀ (rescaledX S ε x τ - rescaledX S ε x 0) =
      δm * L.hrdx₀ (L.fMinus₀ - L.fPlus₀) + L.hrdx₀ (∫ v in (0 : ℝ)..τ, Ex v) := by
    have hz : L.hrdx₀ (rescaledX S ε x τ - rescaledX S ε x 0 - τ • L.frds₀) =
        L.hrdx₀ (rescaledX S ε x τ - rescaledX S ε x 0) := by
      rw [map_sub, map_smul, L.hrdx₀_frds₀_eq_zero, smul_zero, sub_zero]
    rw [← hz, hX_drift, map_add, map_smul, smul_eq_mul]
  have hEx_hr : |L.hrdx₀ (∫ v in (0 : ℝ)..τ, Ex v)| ≤ ‖L.hrdx₀‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left hEx_norm (norm_nonneg L.hrdx₀))
  have hδm_mul : |δm| * L.hrdx₀ (L.fMinus₀ - L.fPlus₀) ≤
      B_H + B_H0 + ‖L.hy₀.comp L.gyInv‖ * (B_Y + B_Y0) + ‖L.hrdx₀‖ := by
    have heq : δm * L.hrdx₀ (L.fMinus₀ - L.fPlus₀) =
        L.hrdx₀ (rescaledX S ε x τ - rescaledX S ε x 0) - L.hrdx₀ (∫ v in (0 : ℝ)..τ, Ex v) := by
      linarith [hhr_from_drift]
    have habs : |δm * L.hrdx₀ (L.fMinus₀ - L.fPlus₀)| ≤
        B_H + B_H0 + ‖L.hy₀.comp L.gyInv‖ * (B_Y + B_Y0) + ‖L.hrdx₀‖ := by
      rw [heq]
      exact (abs_sub _ _).trans (add_le_add hhr_abs hEx_hr)
    rwa [abs_mul, abs_of_pos hrdx_pos] at habs
  have hδm_bd : |δm| ≤ (B_H + B_H0 + ‖L.hy₀.comp L.gyInv‖ * (B_Y + B_Y0) + ‖L.hrdx₀‖) /
      L.hrdx₀ (L.fMinus₀ - L.fPlus₀) :=
    (le_div_iff₀ hrdx_pos).2 hδm_mul
  rw [hX_drift]
  calc
    ‖δm • (L.fMinus₀ - L.fPlus₀) + ∫ v in (0 : ℝ)..τ, Ex v‖
        ≤ ‖δm • (L.fMinus₀ - L.fPlus₀)‖ + ‖∫ v in (0 : ℝ)..τ, Ex v‖ := norm_add_le _ _
    _ ≤ |δm| * ‖L.fMinus₀ - L.fPlus₀‖ + 1 := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl hEx_norm
    _ ≤ _ := by gcongr

private lemma rescaledYOld_drift_norm_le {S : SlowFastFilippovSystem E F} {ε : ℝ}
    {x : ℝ → E} {y : ℝ → F} (τ : ℝ) {B_Y B_Y0 B_X : ℝ}
    (hY_bd : ‖rescaledY S ε x y τ‖ ≤ B_Y) (hY0_bd : ‖rescaledY S ε x y 0‖ ≤ B_Y0)
    (hX_drift : ‖rescaledX S ε x τ - rescaledX S ε x 0 - τ • S.toLinearized.frds₀‖ ≤ B_X) :
    ‖rescaledYOld S ε y τ - rescaledYOld S ε y 0 -
        τ • (-S.toLinearized.gyInv (S.toLinearized.gx₀ S.toLinearized.frds₀))‖ ≤
      ‖S.toLinearized.gyInv‖ * (B_Y + B_Y0 + ‖S.toLinearized.gx₀‖ * B_X) := by
  let L := S.toLinearized
  have hid : rescaledYOld S ε y τ - rescaledYOld S ε y 0 -
      τ • (-L.gyInv (L.gx₀ L.frds₀)) =
      -L.gyInv (rescaledY S ε x y τ - rescaledY S ε x y 0 +
        L.gx₀ (rescaledX S ε x τ - rescaledX S ε x 0 - τ • L.frds₀)) := by
    dsimp only [L]
    simp only [rescaledY_apply, LinearizedSlowFast.toMovingFast_apply, map_add, map_sub,
      map_neg, map_smul, S.toLinearized.gyInv_gy₀]
    module
  rw [hid, norm_neg]
  refine (ContinuousLinearMap.le_opNorm L.gyInv _).trans ?_
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hY_bd hY0_bd)) ?_)
  exact (ContinuousLinearMap.le_opNorm L.gx₀ _).trans
    (mul_le_mul_of_nonneg_left hX_drift (norm_nonneg _))

/-- **Theorem 2.1 (Eq. (11), `main.tex:299–319`) — Repaired Quantifier Order and Sign**:
For every slow-fast Filippov system `S` with repelling sliding `S_- < T_- < T_+ < S_+` and
initial perturbation bounds `ρ_x, ρ_y > 0`, there exists a uniform perturbation bound `ρ_f > 0`
(independent of the rescaled time horizon `ρ_t > 0`) such that for every `ρ_t > 0` there exists
`ε_max > 0` with the following property: every non-sliding trajectory `(x(s), y(s))` on
`[0, ε ρ_t]` (`0 < ε < ε_max`) starting within `(ε ρ_x, ε ρ_y)` of `(x₀, y_c(x₀))` satisfies
`(x(ε t) - x(0), y(ε t) - y(0)) = (ε t) • (f_{rd,s}^0, -[g_y^0]^{-1} g_x^0 f_{rd,s}^0) + ε • r`
with `r` globally continuous on `ℝ × E × F × ℝ` and bounded by `ρ_f` uniformly in `t ∈ ℝ`,
`‖δ_x‖ ≤ ρ_x`, `‖δ_y‖ ≤ ρ_y`, `ε' ∈ [0, ε_max]`. -/
theorem SlowFastFilippovSystem.thm_main_approx (S : SlowFastFilippovSystem E F)
    (hrep : S.toLinearized.IsRepellingSlidingCase) :
    ∀ ρ_x ρ_y : ℝ, 0 < ρ_x → 0 < ρ_y →
      ∃ ρ_f > 0, ∀ ρ_t : ℝ, 0 < ρ_t →
        ∃ ε_max > 0, ∀ (ε : ℝ) (x : ℝ → E) (y : ℝ → F),
          0 < ε → ε < ε_max →
          ‖x 0 - S.x₀‖ ≤ ε * ρ_x → ‖y 0 - S.yc S.x₀‖ ≤ ε * ρ_y →
          NonSlidingFullTraj S ε (ε * ρ_t) x y →
          ∃ r : ℝ → E → F → ℝ → E × F,
            Continuous (fun p : ℝ × E × F × ℝ ↦ r p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
            (∀ t δ_x δ_y ε', ‖δ_x‖ ≤ ρ_x → ‖δ_y‖ ≤ ρ_y → ε' ∈ Icc 0 ε_max →
              ‖r t δ_x δ_y ε'‖ ≤ ρ_f) ∧
            ∀ t ∈ Icc 0 ρ_t,
              (x (ε * t) - x 0, y (ε * t) - y 0) =
                (ε * t) • (S.toLinearized.frds₀,
                  -S.toLinearized.gyInv (S.toLinearized.gx₀ S.toLinearized.frds₀)) +
                  ε • r t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε := by
  intro ρ_x ρ_y hρx hρy
  let L := S.toLinearized
  have hrep' := hrep
  rw [L.isRepellingSlidingCase_def] at hrep'
  have hc₁ : 0 < L.TMinus - L.SMinus := sub_pos.2 hrep'.1
  have hc₂ : 0 < L.SPlus - L.TPlus := sub_pos.2 hrep'.2.2
  have hrdx_sub_eq : L.hrdx₀ (L.fMinus₀ - L.fPlus₀) =
      (L.TMinus - L.SMinus) + (L.SPlus - L.TPlus) := by
    rw [map_sub, L.hrdx₀_fMinus₀_eq, L.hrdx₀_fPlus₀_eq]; ring
  have hrdx_pos : 0 < L.hrdx₀ (L.fMinus₀ - L.fPlus₀) := by rw [hrdx_sub_eq]; positivity
  obtain ⟨r₀, M, L_f, hr₀, hM, hLf, _, htg, hth, hlip⟩ := S.exists_taylor_lipschitz_bounds
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  let V_f : ℝ := max ‖L.fPlus₀‖ ‖L.fMinus₀‖ + 1
  let B_X0 : ℝ := ρ_x + ‖S.shiftX‖
  let B_YOld0 : ℝ := ρ_y + ‖S.shiftY‖
  let B_Y0 : ℝ := ‖L.gy₀‖ * B_YOld0 + ‖L.gx₀‖ * B_X0
  let B_H0 : ℝ := ‖L.hrdx₀‖ * B_X0 + ‖L.hy₀.comp L.gyInv‖ * B_Y0
  let B_Y : ℝ := K * B_Y0 + (K * ‖L.gx₀‖ * V_f + ‖L.gy₀‖ * K) * α⁻¹
  let B_H : ℝ := max B_H0 1 + 2 * ‖L.hy₀.comp L.gyInv‖ * B_Y
  let B_X : ℝ :=
    ((B_H + B_H0 + ‖L.hy₀.comp L.gyInv‖ * (B_Y + B_Y0) + ‖L.hrdx₀‖) /
      L.hrdx₀ (L.fMinus₀ - L.fPlus₀)) * ‖L.fMinus₀ - L.fPlus₀‖ + 1
  let B_Y_drift : ℝ := ‖L.gyInv‖ * (B_Y + B_Y0 + ‖L.gx₀‖ * B_X)
  let ρ_f : ℝ := max 1 (max B_X B_Y_drift)
  have hVf_nn : 0 ≤ V_f := by dsimp [V_f]; positivity
  have hBX0_pos : 0 < B_X0 := by dsimp [B_X0]; positivity
  have hBYOld0_pos : 0 < B_YOld0 := by dsimp [B_YOld0]; positivity
  have hBY0_nn : 0 ≤ B_Y0 := by dsimp [B_Y0]; positivity
  have hBH0_nn : 0 ≤ B_H0 := by dsimp [B_H0]; positivity
  have hBY_nn : 0 ≤ B_Y := by dsimp [B_Y]; positivity
  have hBH_nn : 0 ≤ B_H := by dsimp [B_H]; positivity
  have hρf_pos : 0 < ρ_f := by positivity
  refine ⟨ρ_f, hρf_pos, fun ρ_t hρt ↦ ?_⟩
  let R_X : ℝ := B_X0 + ρ_t * V_f + 1
  let R_YOld : ℝ := max B_YOld0 (‖L.gyInv‖ * (B_Y + ‖L.gx₀‖ * R_X)) + 1
  let R_max : ℝ := max R_X R_YOld + max ‖S.shiftX‖ ‖S.shiftY‖ + 2
  let c_rd : ℝ := min (-L.hrdx₀ L.fPlus₀) (L.hrdx₀ L.fMinus₀)
  have hRX_gt : B_X0 < R_X := by dsimp [R_X]; nlinarith
  have hRYOld_gt : B_YOld0 < R_YOld := by
    dsimp [R_YOld]; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hRmax_ge3 : 3 ≤ R_max := by
    have hRX1 : 1 ≤ R_X := by dsimp [R_X]; nlinarith
    have hRY1 : 1 ≤ R_YOld := by
      dsimp [R_YOld]
      linarith [le_max_left B_YOld0 (‖L.gyInv‖ * (B_Y + ‖L.gx₀‖ * R_X))]
    have hsh : 0 ≤ max ‖S.shiftX‖ ‖S.shiftY‖ := by positivity
    dsimp [R_max]; linarith [le_max_left R_X R_YOld]
  have hRmax_pos : 0 < R_max := by linarith
  have hcrd_pos : 0 < c_rd :=
    lt_min (neg_pos.2 L.hrdx₀_fPlus₀_neg) L.hrdx₀_fMinus₀_pos
  let ε₁ : ℝ := 1
  let ε₂ : ℝ := r₀ / R_max
  let ε₃ : ℝ := (1 / 2) / (max M 1 * R_max ^ 2)
  let ε₄ : ℝ := 1 / (max L_f 1 * R_max)
  let ε₅ : ℝ := c_rd / (max ‖L.hrdx₀‖ 1 * max L_f 1 * R_max)
  let ε₆ : ℝ := 1 / (max L_f 1 * R_max * ρ_t)
  let ε_max : ℝ := min ε₁ (min ε₂ (min ε₃ (min ε₄ (min ε₅ ε₆))))
  have hεmax_pos : 0 < ε_max := by
    dsimp [ε_max, ε₁, ε₂, ε₃, ε₄, ε₅, ε₆]; positivity
  refine ⟨ε_max, hεmax_pos, fun ε x y hε hε_lt hx0_norm hy0_norm traj ↦ ?_⟩
  have hε_le1 : ε ≤ 1 := (hε_lt.trans_le (min_le_left _ _)).le
  have hεR_r₀ : ε * R_max ≤ r₀ := by
    have hlt : ε < r₀ / R_max := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact ((lt_div_iff₀ hRmax_pos).1 hlt).le
  have hM_half : M * ε * R_max ^ 2 ≤ 1 / 2 := by
    have hlt : ε < ε₃ :=
      hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmul : max M 1 * ε * R_max ^ 2 < 1 / 2 := by
      have := (lt_div_iff₀ (show 0 < max M 1 * R_max ^ 2 by positivity)).1 hlt
      linarith
    have hle : M * ε * R_max ^ 2 ≤ max M 1 * ε * R_max ^ 2 := by
      gcongr; exact le_max_left M 1
    linarith
  have hLf_one : L_f * ε * R_max ≤ 1 := by
    have hlt : ε < ε₄ := hε_lt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hmul : max L_f 1 * ε * R_max < 1 := by
      have := (lt_div_iff₀ (show 0 < max L_f 1 * R_max by positivity)).1 hlt
      linarith
    have hle : L_f * ε * R_max ≤ max L_f 1 * ε * R_max := by gcongr; exact le_max_left L_f 1
    linarith
  have hrd_lip : ‖L.hrdx₀‖ * (L_f * ε * R_max) ≤ c_rd := by
    have hlt : ε < ε₅ := hε_lt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hmul : max ‖L.hrdx₀‖ 1 * (max L_f 1 * ε * R_max) < c_rd := by
      have := (lt_div_iff₀ (show 0 < max ‖L.hrdx₀‖ 1 * max L_f 1 * R_max by positivity)).1 hlt
      linarith
    have hle : ‖L.hrdx₀‖ * (L_f * ε * R_max) ≤ max ‖L.hrdx₀‖ 1 * (max L_f 1 * ε * R_max) := by
      gcongr
      · exact le_max_left _ 1
      · exact le_max_left _ 1
    linarith
  have hdrift_eps : ρ_t * (L_f * ε * R_max) ≤ 1 := by
    have hlt : ε < ε₆ := hε_lt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have hmul : ρ_t * (max L_f 1 * ε * R_max) < 1 := by
      have := (lt_div_iff₀ (show 0 < max L_f 1 * R_max * ρ_t by positivity)).1 hlt
      linarith
    have hle : ρ_t * (L_f * ε * R_max) ≤ ρ_t * (max L_f 1 * ε * R_max) := by
      gcongr; exact le_max_left _ 1
    linarith
  let Xtilde := rescaledX S ε x
  let YtildeOld := rescaledYOld S ε y
  let Ytilde := rescaledY S ε x y
  let H := rescaledH S ε x y
  let vx : ℝ → E := fun v ↦
    if traj.branch (ε * v) then S.fPlus (x (ε * v)) (y (ε * v)) ε
    else S.fMinus (x (ε * v)) (y (ε * v)) ε
  let vx₀ : ℝ → E := fun v ↦ if traj.branch (ε * v) then L.fPlus₀ else L.fMinus₀
  let q : ℝ → E × F × ℝ := fun u ↦ (x (ε * u) - S.x₀, y (ε * u) - S.yc S.x₀, ε)
  have hX0_bd : ‖Xtilde 0‖ ≤ B_X0 := by
    have heq : Xtilde 0 = ε⁻¹ • (x 0 - S.x₀) - S.shiftX := by
      dsimp [Xtilde]
      rw [rescaledX_apply, mul_zero, smul_sub, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
    have h1 : ε⁻¹ * ‖x 0 - S.x₀‖ ≤ ρ_x := by
      calc ε⁻¹ * ‖x 0 - S.x₀‖ ≤ ε⁻¹ * (ε * ρ_x) := by gcongr
        _ = ρ_x := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    linarith
  have hYOld0_bd : ‖YtildeOld 0‖ ≤ B_YOld0 := by
    have heq : YtildeOld 0 = ε⁻¹ • (y 0 - S.yc S.x₀) - S.shiftY := by
      dsimp [YtildeOld]
      rw [rescaledYOld_apply, mul_zero, smul_sub, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
    have h1 : ε⁻¹ * ‖y 0 - S.yc S.x₀‖ ≤ ρ_y := by
      calc ε⁻¹ * ‖y 0 - S.yc S.x₀‖ ≤ ε⁻¹ * (ε * ρ_y) := by gcongr
        _ = ρ_y := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    linarith
  have hY0_bd : ‖Ytilde 0‖ ≤ B_Y0 := by
    rw [show Ytilde 0 = -L.gy₀ (YtildeOld 0) - L.gx₀ (Xtilde 0) by
      dsimp [Ytilde, L, YtildeOld, Xtilde]
      rw [rescaledY_apply, LinearizedSlowFast.toMovingFast_apply]]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hYOld0_bd (norm_nonneg _)))
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hX0_bd (norm_nonneg _)))
  have hH0_bd : |H 0| ≤ B_H0 := by
    rw [show H 0 = L.hrdx₀ (Xtilde 0) - L.hy₀ (L.gyInv (Ytilde 0)) by
      dsimp [H, L, Xtilde, Ytilde]
      rw [rescaledH_apply, LinearizedSlowFast.switchFun_apply]]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hX0_bd (norm_nonneg _))
    · rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm (L.hy₀.comp L.gyInv) _).trans
        (mul_le_mul_of_nonneg_left hY0_bd (norm_nonneg _))
  have hq_bounds_of_ball : ∀ u : ℝ, ‖q u‖ ≤ ε * R_max →
      ‖ε⁻¹ • (S.g (x (ε * u)) (y (ε * u)) ε -
        (L.gx₀ (x (ε * u) - S.x₀) + L.gy₀ (y (ε * u) - S.yc S.x₀) + ε • S.gε₀))‖ ≤ 1 / 2 ∧
      |ε⁻¹ * S.h (x (ε * u)) (y (ε * u)) ε - H u| ≤ 1 / 2 ∧
      ‖vx u - vx₀ u‖ ≤ L_f * ε * R_max ∧
      ‖vx u‖ ≤ V_f ∧
      L.hrdx₀ (S.fPlus (x (ε * u)) (y (ε * u)) ε) ≤ 0 ∧
      0 ≤ L.hrdx₀ (S.fMinus (x (ε * u)) (y (ε * u)) ε) := by
    intro u hqu
    have hqu_r0 : ‖(x (ε * u) - S.x₀, y (ε * u) - S.yc S.x₀, ε)‖ ≤ r₀ := hqu.trans hεR_r₀
    have hxg : S.x₀ + (x (ε * u) - S.x₀) = x (ε * u) := add_sub_cancel _ _
    have hyg : S.yc S.x₀ + (y (ε * u) - S.yc S.x₀) = y (ε * u) := add_sub_cancel _ _
    have hg_err := htg (x (ε * u) - S.x₀) (y (ε * u) - S.yc S.x₀) ε hqu_r0
    have hh_err := hth (x (ε * u) - S.x₀) (y (ε * u) - S.yc S.x₀) ε hqu_r0
    have hlip_u := hlip (x (ε * u) - S.x₀) (y (ε * u) - S.yc S.x₀) ε hqu_r0
    rw [hxg, hyg] at hg_err hh_err hlip_u
    have hsq : ε⁻¹ * (M * ‖q u‖ ^ 2) ≤ 1 / 2 := by
      have h1 : M * ‖q u‖ ^ 2 ≤ M * (ε * R_max) ^ 2 := by gcongr
      calc ε⁻¹ * (M * ‖q u‖ ^ 2)
          ≤ ε⁻¹ * (M * (ε * R_max) ^ 2) := by gcongr
        _ = M * ε * R_max ^ 2 := by field_simp [hε.ne']
        _ ≤ 1 / 2 := hM_half
    have hEg_le : ‖ε⁻¹ • (S.g (x (ε * u)) (y (ε * u)) ε -
        (L.gx₀ (x (ε * u) - S.x₀) + L.gy₀ (y (ε * u) - S.yc S.x₀) + ε • S.gε₀))‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
      exact (mul_le_mul_of_nonneg_left hg_err (inv_pos.2 hε).le).trans hsq
    have hh_le : |ε⁻¹ * S.h (x (ε * u)) (y (ε * u)) ε - H u| ≤ 1 / 2 := by
      have heq : ε⁻¹ * S.h (x (ε * u)) (y (ε * u)) ε - H u =
          ε⁻¹ * (S.h (x (ε * u)) (y (ε * u)) ε -
            (L.hx₀ (x (ε * u) - S.x₀) + L.hy₀ (y (ε * u) - S.yc S.x₀) + ε * S.hε₀)) := by
        have hr := congrArg (fun z : ℝ ↦ ε⁻¹ * z) (rescaledH_eq_linear_h S hε.ne' x y u)
        dsimp [H]
        have hinv : ε⁻¹ * (ε * rescaledH S ε x y u) = rescaledH S ε x y u := by
          rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
        rw [hinv] at hr
        linarith
      rw [heq, abs_mul, abs_of_pos (inv_pos.2 hε)]
      exact (mul_le_mul_of_nonneg_left hh_err (inv_pos.2 hε).le).trans hsq
    have hfp_lip : ‖S.fPlus (x (ε * u)) (y (ε * u)) ε - L.fPlus₀‖ ≤ L_f * ε * R_max :=
      hlip_u.1.trans ((mul_le_mul_of_nonneg_left hqu hLf).trans_eq (by ring))
    have hfm_lip : ‖S.fMinus (x (ε * u)) (y (ε * u)) ε - L.fMinus₀‖ ≤ L_f * ε * R_max :=
      hlip_u.2.trans ((mul_le_mul_of_nonneg_left hqu hLf).trans_eq (by ring))
    have hvx_diff : ‖vx u - vx₀ u‖ ≤ L_f * ε * R_max := by
      dsimp [vx, vx₀]; split_ifs <;> assumption
    have hvx_bd : ‖vx u‖ ≤ V_f := by
      have hfp1 : ‖S.fPlus (x (ε * u)) (y (ε * u)) ε‖ ≤ V_f := by
        have h1 : ‖S.fPlus (x (ε * u)) (y (ε * u)) ε‖ ≤
            ‖L.fPlus₀‖ + ‖S.fPlus (x (ε * u)) (y (ε * u)) ε - L.fPlus₀‖ :=
          norm_le_norm_add_norm_sub' _ _
        dsimp [V_f]; linarith [le_max_left ‖L.fPlus₀‖ ‖L.fMinus₀‖, hfp_lip, hLf_one]
      have hfm1 : ‖S.fMinus (x (ε * u)) (y (ε * u)) ε‖ ≤ V_f := by
        have h1 : ‖S.fMinus (x (ε * u)) (y (ε * u)) ε‖ ≤
            ‖L.fMinus₀‖ + ‖S.fMinus (x (ε * u)) (y (ε * u)) ε - L.fMinus₀‖ :=
          norm_le_norm_add_norm_sub' _ _
        dsimp [V_f]; linarith [le_max_right ‖L.fPlus₀‖ ‖L.fMinus₀‖, hfm_lip, hLf_one]
      dsimp [vx]; split_ifs <;> assumption
    have hfp_rd : L.hrdx₀ (S.fPlus (x (ε * u)) (y (ε * u)) ε) ≤ 0 := by
      have h1 : |L.hrdx₀ (S.fPlus (x (ε * u)) (y (ε * u)) ε - L.fPlus₀)| ≤ c_rd := by
        rw [← Real.norm_eq_abs]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hfp_lip (norm_nonneg _))).trans hrd_lip
      rw [map_sub] at h1
      linarith [(abs_le.1 h1).2, min_le_left (-L.hrdx₀ L.fPlus₀) (L.hrdx₀ L.fMinus₀)]
    have hfm_rd : 0 ≤ L.hrdx₀ (S.fMinus (x (ε * u)) (y (ε * u)) ε) := by
      have h1 : |L.hrdx₀ (S.fMinus (x (ε * u)) (y (ε * u)) ε - L.fMinus₀)| ≤ c_rd := by
        rw [← Real.norm_eq_abs]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hfm_lip (norm_nonneg _))).trans hrd_lip
      rw [map_sub] at h1
      linarith [(abs_le.1 h1).1, min_le_right (-L.hrdx₀ L.fPlus₀) (L.hrdx₀ L.fMinus₀)]
    exact ⟨hEg_le, hh_le, hvx_diff, hvx_bd, hfp_rd, hfm_rd⟩
  have hq_of_rescaled : ∀ u : ℝ, ‖Xtilde u‖ ≤ R_X - 1 → ‖YtildeOld u‖ ≤ R_YOld - 1 →
      ‖q u‖ ≤ ε * (R_max - 1) := by
    intro u hXu hYu
    have hx_n : ‖x (ε * u) - S.x₀‖ ≤ ε * (R_max - 1) := by
      rw [rescaledX_smul_shift S hε.ne', norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have h1 : ‖Xtilde u + S.shiftX‖ ≤ R_X - 1 + ‖S.shiftX‖ :=
        (norm_add_le _ _).trans (add_le_add hXu le_rfl)
      have h2 : R_X - 1 + ‖S.shiftX‖ ≤ R_max - 1 := by
        dsimp [R_max]; linarith [le_max_left R_X R_YOld, le_max_left ‖S.shiftX‖ ‖S.shiftY‖]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hε.le
    have hy_n : ‖y (ε * u) - S.yc S.x₀‖ ≤ ε * (R_max - 1) := by
      rw [rescaledYOld_smul_shift S hε.ne', norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have h1 : ‖YtildeOld u + S.shiftY‖ ≤ R_YOld - 1 + ‖S.shiftY‖ :=
        (norm_add_le _ _).trans (add_le_add hYu le_rfl)
      have h2 : R_YOld - 1 + ‖S.shiftY‖ ≤ R_max - 1 := by
        dsimp [R_max]; linarith [le_max_right R_X R_YOld, le_max_right ‖S.shiftX‖ ‖S.shiftY‖]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hε.le
    have hε_n : ‖ε‖ ≤ ε * (R_max - 1) := by
      rw [Real.norm_eq_abs, abs_of_pos hε]
      exact le_mul_of_one_le_right hε.le (by linarith [hRmax_ge3])
    exact max_le hx_n (max_le hy_n hε_n)
  have hq0_le : ‖q 0‖ ≤ ε * (R_max - 1) :=
    hq_of_rescaled 0
      (by dsimp [R_X]; linarith [hX0_bd, mul_nonneg hρt.le hVf_nn])
      (by
        dsimp [R_YOld]
        linarith [hYOld0_bd, le_max_left B_YOld0 (‖L.gyInv‖ * (B_Y + ‖L.gx₀‖ * R_X))])
  have hq_inside : ∀ τ ∈ Icc 0 ρ_t, (∀ u ∈ Icc 0 τ, ‖q u‖ ≤ ε * R_max) →
      ∀ u ∈ Icc 0 τ,
        ‖Ytilde u‖ ≤ B_Y ∧ ‖Xtilde u‖ ≤ R_X - 1 ∧ ‖YtildeOld u‖ ≤ R_YOld - 1 ∧
          ‖q u‖ ≤ ε * (R_max - 1) := by
    intro τ hτ_mem hq_tau u hu
    have hu_ρt : u ∈ Icc 0 ρ_t := ⟨hu.1, hu.2.trans hτ_mem.2⟩
    have hYu : ‖Ytilde u‖ ≤ B_Y := by
      have h1 := duhamel_movingFast_norm_le traj hK hα hVf_nn hdecay hu_ρt
        (fun w hw ↦ (hq_bounds_of_ball w (hq_tau w ⟨hw.1, hw.2.trans hu.2⟩)).2.2.2.1)
        (fun w hw ↦ (hq_bounds_of_ball w (hq_tau w ⟨hw.1, hw.2.trans hu.2⟩)).1.trans
          (by norm_num))
      dsimp [B_Y]
      exact h1.trans (by gcongr)
    have hXu : ‖Xtilde u‖ ≤ R_X - 1 := by
      have heq := rescaledX_sub_eq_integral traj ⟨le_rfl, hρt.le⟩ hu_ρt hu.1
      have hX_split : Xtilde u = Xtilde 0 + ∫ w in (0 : ℝ)..u, vx w := by rw [← heq]; abel
      rw [hX_split]
      have hI_le : ‖∫ w in (0 : ℝ)..u, vx w‖ ≤ u * V_f := by
        refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
        have hii : IntervalIntegrable (fun w ↦ ‖vx w‖) volume 0 u := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.1]
          exact ((integrableOn_rescaled_vel traj).mono_set
            (Icc_subset_Icc le_rfl hu_ρt.2)).norm
        have hmono := intervalIntegral.integral_mono_on hu.1 hii
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ V_f) volume 0 u)
          fun w hw ↦ (hq_bounds_of_ball w (hq_tau w ⟨hw.1, hw.2.trans hu.2⟩)).2.2.2.1
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      refine (norm_add_le _ _).trans ?_
      have hu_Vf : u * V_f ≤ ρ_t * V_f := mul_le_mul_of_nonneg_right hu_ρt.2 hVf_nn
      dsimp [R_X]; linarith [hX0_bd]
    have hYOldu : ‖YtildeOld u‖ ≤ R_YOld - 1 := by
      have hid : YtildeOld u = -L.gyInv (Ytilde u + L.gx₀ (Xtilde u)) := by
        dsimp [Ytilde, L, YtildeOld, Xtilde]
        rw [rescaledY_apply, LinearizedSlowFast.toMovingFast_apply, sub_add_cancel,
          map_neg, L.gyInv_gy₀, neg_neg]
      rw [hid, norm_neg]
      have h1 : ‖L.gyInv (Ytilde u + L.gx₀ (Xtilde u))‖ ≤ ‖L.gyInv‖ * (B_Y + ‖L.gx₀‖ * R_X) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans (add_le_add hYu ?_)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
      dsimp [R_YOld]
      exact h1.trans (by linarith [le_max_right B_YOld0 (‖L.gyInv‖ * (B_Y + ‖L.gx₀‖ * R_X))])
    exact ⟨hYu, hXu, hYOldu, hq_of_rescaled u hXu hYOldu⟩
  let T_good : Set ℝ := {τ ∈ Icc 0 ρ_t | ∀ u ∈ Icc 0 τ, ‖q u‖ < ε * R_max}
  have h0_mem : (0 : ℝ) ∈ T_good := ⟨⟨le_rfl, hρt.le⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    rw [hu0]; exact hq0_le.trans_lt (mul_lt_mul_of_pos_left (sub_one_lt R_max) hε)⟩
  have hT_ne : T_good.Nonempty := ⟨0, h0_mem⟩
  have hT_bdd : BddAbove T_good := ⟨ρ_t, fun _ hτ ↦ hτ.1.2⟩
  set τ_star : ℝ := sSup T_good
  have hτs_ge : 0 ≤ τ_star := le_csSup hT_bdd h0_mem
  have hτs_le : τ_star ≤ ρ_t := csSup_le hT_ne fun _ hτ ↦ hτ.1.2
  have hq_cont : ContinuousOn q (Icc 0 ρ_t) := by
    have hmul : MapsTo (fun u : ℝ ↦ ε * u) (Icc 0 ρ_t) (Icc 0 (ε * ρ_t)) := fun u hu ↦
      ⟨mul_nonneg hε.le hu.1, mul_le_mul_of_nonneg_left hu.2 hε.le⟩
    exact ((traj.x_cont.comp (continuous_const_mul ε).continuousOn hmul).sub
      continuousOn_const).prodMk
      (((traj.y_cont.comp (continuous_const_mul ε).continuousOn hmul).sub
        continuousOn_const).prodMk continuousOn_const)
  have hq_Ico : ∀ u ∈ Ico 0 τ_star, ‖q u‖ ≤ ε * (R_max - 1) := by
    intro u hu
    obtain ⟨τ, hτ_mem, hu_lt⟩ := exists_lt_of_lt_csSup hT_ne hu.2
    exact (hq_inside τ hτ_mem.1 (fun w hw ↦ (hτ_mem.2 w hw).le) u ⟨hu.1, hu_lt.le⟩).2.2.2
  have hq_τs : ‖q τ_star‖ ≤ ε * (R_max - 1) := by
    rcases eq_or_lt_of_le hτs_ge with h0 | hpos
    · rw [← h0]; exact hq0_le
    · let seq : ℕ → ℝ := fun n ↦ τ_star - τ_star / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Ico 0 τ_star := fun n ↦ by
        have h1 : τ_star / ((n : ℝ) + 2) ≤ τ_star / 2 :=
          div_le_div_of_nonneg_left hpos.le (by norm_num) (by linarith)
        have h2 : 0 < τ_star / ((n : ℝ) + 2) := div_pos hpos (by positivity)
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_Icc : ∀ n : ℕ, seq n ∈ Icc 0 ρ_t := fun n ↦
        ⟨(hseq_mem n).1, (hseq_mem n).2.le.trans hτs_le⟩
      have hseq_lim : Tendsto seq atTop (𝓝 τ_star) := by
        simpa [seq] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      have hseq_within : Tendsto seq atTop (𝓝[Icc 0 ρ_t] τ_star) :=
        tendsto_nhdsWithin_iff.2 ⟨hseq_lim, Eventually.of_forall hseq_Icc⟩
      have hnorm_lim : Tendsto (fun n ↦ ‖q (seq n)‖) atTop (𝓝 ‖q τ_star‖) :=
        ((hq_cont τ_star ⟨hτs_ge, hτs_le⟩).norm).tendsto.comp hseq_within
      exact le_of_tendsto hnorm_lim (Eventually.of_forall fun n ↦ hq_Ico (seq n) (hseq_mem n))
  have hτs_mem : τ_star ∈ T_good := ⟨⟨hτs_ge, hτs_le⟩, fun u hu ↦ by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · exact hq_τs.trans_lt (mul_lt_mul_of_pos_left (sub_one_lt R_max) hε)
    · exact (hq_Ico u ⟨hu.1, hlt⟩).trans_lt (mul_lt_mul_of_pos_left (sub_one_lt R_max) hε)⟩
  have hτs_eq : τ_star = ρ_t := by
    by_contra hne
    have hlt : τ_star < ρ_t := lt_of_le_of_ne hτs_le hne
    have hcont_norm : ContinuousWithinAt (fun u ↦ ‖q u‖) (Icc 0 ρ_t) τ_star :=
      (hq_cont τ_star ⟨hτs_ge, hτs_le⟩).norm
    have hev : ∀ᶠ u in 𝓝[Icc 0 ρ_t] τ_star, ‖q u‖ < ε * R_max :=
      hcont_norm.tendsto.eventually
        (Iio_mem_nhds (hq_τs.trans_lt (mul_lt_mul_of_pos_left (sub_one_lt R_max) hε)))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball_δ⟩ := hev
    let τ' : ℝ := min ρ_t (τ_star + δ / 2)
    have hτ'_gt : τ_star < τ' := lt_min hlt (by linarith)
    have hτ'_mem : τ' ∈ Icc 0 ρ_t := ⟨hτs_ge.trans hτ'_gt.le, min_le_left _ _⟩
    have hτ'_good : τ' ∈ T_good := ⟨hτ'_mem, fun u hu ↦ by
      rcases le_or_gt u τ_star with hle | hgt
      · exact hτs_mem.2 u ⟨hu.1, hle⟩
      · have hdist : dist u τ_star < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
          linarith [hu.2, min_le_right ρ_t (τ_star + δ / 2)]
        exact hball_δ hdist ⟨hu.1, hu.2.trans hτ'_mem.2⟩⟩
    exact not_lt_of_ge (le_csSup hT_bdd hτ'_good) hτ'_gt
  have hq_all : ∀ u ∈ Icc 0 ρ_t, ‖q u‖ ≤ ε * R_max := fun u hu ↦
    (hτs_mem.2 u (hτs_eq ▸ hu)).le
  have hY_all : ∀ τ ∈ Icc 0 ρ_t, ‖Ytilde τ‖ ≤ B_Y := fun τ hτ ↦
    (hq_inside ρ_t ⟨hρt.le, le_rfl⟩ hq_all τ hτ).1
  have hH_all : ∀ τ ∈ Icc 0 ρ_t, |H τ| ≤ B_H := fun τ hτ ↦ by
    have h1 := rescaledH_abs_le traj hBY_nn hτ (fun u hu ↦ hY_all u ⟨hu.1, hu.2.trans hτ.2⟩)
      (fun u hu ↦ (hq_bounds_of_ball u (hq_all u ⟨hu.1, hu.2.trans hτ.2⟩)).2.1)
      (fun u hu ↦ (hq_bounds_of_ball u (hq_all u ⟨hu.1, hu.2.trans hτ.2⟩)).2.2.2.2.1)
      (fun u hu ↦ (hq_bounds_of_ball u (hq_all u ⟨hu.1, hu.2.trans hτ.2⟩)).2.2.2.2.2)
    dsimp [B_H]
    exact h1.trans (by gcongr)
  have hX_drift_all : ∀ τ ∈ Icc 0 ρ_t,
      ‖Xtilde τ - Xtilde 0 - τ • L.frds₀‖ ≤ B_X := fun τ hτ ↦
    rescaledX_drift_norm_le traj hτ (hH_all τ hτ) hH0_bd (hY_all τ hτ) hY0_bd
      (by positivity : 0 ≤ L_f * ε * R_max) hdrift_eps
      (fun v hv ↦ (hq_bounds_of_ball v (hq_all v ⟨hv.1, hv.2.trans hτ.2⟩)).2.2.1) hrdx_pos
  have hYOld_drift_all : ∀ τ ∈ Icc 0 ρ_t,
      ‖YtildeOld τ - YtildeOld 0 - τ • (-L.gyInv (L.gx₀ L.frds₀))‖ ≤ B_Y_drift := fun τ hτ ↦
    rescaledYOld_drift_norm_le τ (hY_all τ hτ) hY0_bd (hX_drift_all τ hτ)
  let proj : ℝ → ℝ := fun t ↦ (Set.projIcc 0 ρ_t hρt.le t : ℝ)
  let r : ℝ → E → F → ℝ → E × F := fun t _ _ _ ↦
    (Xtilde (proj t) - Xtilde 0 - (proj t) • L.frds₀,
     YtildeOld (proj t) - YtildeOld 0 - (proj t) • (-L.gyInv (L.gx₀ L.frds₀)))
  have hproj_cont : Continuous proj := continuous_subtype_val.comp continuous_projIcc
  have hX_proj_cont : Continuous (fun t : ℝ ↦ Xtilde (proj t)) :=
    (continuousOn_rescaledX S hε traj.x_cont).comp_continuous hproj_cont
      fun t ↦ (Set.projIcc 0 ρ_t hρt.le t).2
  have hYOld_proj_cont : Continuous (fun t : ℝ ↦ YtildeOld (proj t)) :=
    (continuousOn_rescaledYOld S hε traj.y_cont).comp_continuous hproj_cont
      fun t ↦ (Set.projIcc 0 ρ_t hρt.le t).2
  have hr_cont : Continuous (fun p : ℝ × E × F × ℝ ↦ r p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have hr1 : Continuous (fun t : ℝ ↦ r t 0 0 0) :=
      ((hX_proj_cont.sub continuous_const).sub (hproj_cont.smul continuous_const)).prodMk
        ((hYOld_proj_cont.sub continuous_const).sub (hproj_cont.smul continuous_const))
    exact hr1.comp continuous_fst
  have hr_bd : ∀ t δ_x δ_y ε', ‖δ_x‖ ≤ ρ_x → ‖δ_y‖ ≤ ρ_y → ε' ∈ Icc 0 ε_max →
      ‖r t δ_x δ_y ε'‖ ≤ ρ_f := fun t _ _ _ _ _ _ ↦ by
    have hpt : proj t ∈ Icc 0 ρ_t := (Set.projIcc 0 ρ_t hρt.le t).2
    refine max_le ?_ ?_
    · exact (hX_drift_all (proj t) hpt).trans ((le_max_left B_X B_Y_drift).trans (le_max_right 1 _))
    · exact (hYOld_drift_all (proj t) hpt).trans
        ((le_max_right B_X B_Y_drift).trans (le_max_right 1 _))
  refine ⟨r, hr_cont, hr_bd, fun t ht ↦ ?_⟩
  have hproj_t : proj t = t := by
    dsimp [proj]; rw [Set.projIcc_of_mem hρt.le ht]
  dsimp only [r]
  rw [hproj_t]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Xtilde, rescaledX_sub_rescaledX, smul_sub, smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul, mul_zero]
    dsimp only [L]
    module
  · simp only [Prod.snd_add, Prod.smul_snd, YtildeOld, rescaledYOld_sub_rescaledYOld, smul_sub,
      smul_smul, mul_inv_cancel₀ hε.ne', one_smul, mul_zero]
    dsimp only [L]
    module

end General

end Papers.arxiv_2508_03942
