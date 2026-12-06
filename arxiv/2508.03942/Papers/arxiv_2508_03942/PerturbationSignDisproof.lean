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

public import Papers.arxiv_2508_03942.Perturbation
public import Papers.arxiv_2508_03942.OneDimStableCycle

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.ProjIcc

/-!
# Full-System Realization of Truncated Systems & Sign Erratum Disproof for Theorem 2.1

Realizes any `LinearizedSlowFast E F` as a genuine `C^2` `SlowFastFilippovSystem E F`, lifts any
truncated `NonSlidingTruncatedTraj` to a full-system `NonSlidingFullTraj` at any `ε > 0`, and
disproves the printed `+ [g_y^0]^{-1} g_x^0 f_{rd,s}^0` sign in Theorem 2.1
(`main.tex:313, 342`) under all global Section 2 standing assumptions (Assumptions 1–3, `U = univ`,
`g(x, y_c(x), 0) = 0`, `C^2` slow manifold, uniform Hurwitz stability and exponential decay, global
reduced attracting sliding, and `h_{rd,x}^0 ≠ 0`) even after repairing the quantifier order.

## Main declarations

* `Papers.arxiv_2508_03942.LinearizedSlowFast.toSlowFastSystem`: canonical `C^2` realization of
  linearized slow-fast data as a `SlowFastFilippovSystem E F`.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.NonSlidingTruncatedTraj.toFullTraj`: exact lifting
  of any truncated piecewise trajectory to a `NonSlidingFullTraj` of `L.toSlowFastSystem`.
* `Papers.arxiv_2508_03942.thm_main_approx_printed_sign_false`: disproof of Theorem 2.1 with the
  printed `+ [g_y^0]^{-1} g_x^0 f_{rd,s}(x_0)` drift term (`main.tex:313, 342`) under all global
  Section 2 assumptions.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 2
  (`main.tex:299–345`, Eq. (11) and display at line 342) and
  Section 7 (Example 1, `main.tex:1167–1176`).

## Formalization notes

- In `main.tex:313` (Eq. (11)) and `main.tex:342`, the fast-variable slow drift
  coefficient is printed as `+[g_y^0]^{-1} g_x^0 f_{rd,s}(x_0)` instead of
  `-[g_y^0]^{-1} g_x^0 f_{rd,s}(x_0)` (using `y_c(x) ≈ y_c(x₀) - [g_y^0]^{-1} g_x^0 (x - x₀)`).
  For Example 1 (`example1Linearized`), `[g_y^0]^{-1} g_x^0 f_{rd,s}^0 = -3/20 ≠ 0`, so the
  printed formula diverges linearly from the exact slow-manifold drift `3/20`
  (`thm_main_approx_printed_sign_false`). See `Papers/arxiv_2508_03942/README.md`.
-/

public section

open Filter Set Topology Metric MeasureTheory

namespace Papers.arxiv_2508_03942

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma gyInvEquiv_symm_toCLM_eq_of_eq {A B : F →L[ℝ] F} (h : A = B)
    (hA : A.IsHurwitzStable) (hB : B.IsHurwitzStable) :
    (gyInvEquiv A hA).symm.toContinuousLinearMap =
      (gyInvEquiv B hB).symm.toContinuousLinearMap := by
  subst h; rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma fderiv_add_clm_fst (T : E →L[ℝ] F) (c : F) (x₀ : E) :
    fderiv ℝ (fun x ↦ T x + c) x₀ = T :=
  (T.hasFDerivAt.add_const c).fderiv

omit [FiniteDimensional ℝ F] in
private lemma fderiv_const_add_clm_snd (T : F →L[ℝ] F) (c : F) (y₀ : F) :
    fderiv ℝ (fun y ↦ c + T y) y₀ = T :=
  (T.hasFDerivAt.const_add c).fderiv

omit [FiniteDimensional ℝ E] in
private lemma fderiv_add_clm_fst_real (T : E →L[ℝ] ℝ) (c : ℝ) (x₀ : E) :
    fderiv ℝ (fun x ↦ T x + c) x₀ = T :=
  (T.hasFDerivAt.add_const c).fderiv

omit [FiniteDimensional ℝ F] in
private lemma fderiv_const_add_clm_snd_real (T : F →L[ℝ] ℝ) (c : ℝ) (y₀ : F) :
    fderiv ℝ (fun y ↦ c + T y) y₀ = T :=
  (T.hasFDerivAt.const_add c).fderiv

/-! ### 1. Exact `C^2` Full-System Realization of `LinearizedSlowFast` -/

/-- Canonical `C^2` nonlinear `SlowFastFilippovSystem` whose vector fields and switching function
coincide globally with the leading-order affine linearization `L` around `x₀ = 0`, `y_c(x) =
-[g_y^0]^{-1} g_x^0 x`. -/
noncomputable def LinearizedSlowFast.toSlowFastSystem (L : LinearizedSlowFast E F) :
    SlowFastFilippovSystem E F where
  fPlus _ _ _ := L.fPlus₀
  fMinus _ _ _ := L.fMinus₀
  g x y _ := L.gx₀ x + L.gy₀ y
  h x y _ := L.hx₀ x + L.hy₀ y
  yc x := -L.gyInv (L.gx₀ x)
  x₀ := 0
  U := univ
  isOpen_U := isOpen_univ
  mem_U := trivial
  g_yc_zero := by simp
  h_yc_zero := by simp
  contDiffOn_fPlus := contDiffOn_const
  contDiffOn_fMinus := contDiffOn_const
  contDiffOn_g := ((L.gx₀.contDiff.comp contDiff_fst).add
    (L.gy₀.contDiff.comp (contDiff_fst.comp contDiff_snd))).contDiffOn
  contDiffOn_h := ((L.hx₀.contDiff.comp contDiff_fst).add
    (L.hy₀.contDiff.comp (contDiff_fst.comp contDiff_snd))).contDiffOn
  gy₀_hurwitz := by
    rw [fderiv_const_add_clm_snd L.gy₀ (L.gx₀ 0) (-L.gyInv (L.gx₀ 0))]
    exact L.gy₀_hurwitz
  reduced_sliding := by
    have hhx := fderiv_add_clm_fst_real L.hx₀ (L.hy₀ (-L.gyInv (L.gx₀ 0))) 0
    have hhy := fderiv_const_add_clm_snd_real L.hy₀ (L.hx₀ 0) (-L.gyInv (L.gx₀ 0))
    have hgx := fderiv_add_clm_fst L.gx₀ (L.gy₀ (-L.gyInv (L.gx₀ 0))) 0
    have hgy := fderiv_const_add_clm_snd L.gy₀ (L.gx₀ 0) (-L.gyInv (L.gx₀ 0))
    have hinv : (gyInvEquiv (fderiv ℝ (fun y ↦ L.gx₀ 0 + L.gy₀ y) (-L.gyInv (L.gx₀ 0)))
        (by rw [hgy]; exact L.gy₀_hurwitz)).symm.toContinuousLinearMap =
        (gyInvEquiv L.gy₀ L.gy₀_hurwitz).symm.toContinuousLinearMap :=
      gyInvEquiv_symm_toCLM_eq_of_eq hgy _ L.gy₀_hurwitz
    change ODE.IsFilippovAttracting
      ((fderiv ℝ (fun x ↦ L.hx₀ x + L.hy₀ (-L.gyInv (L.gx₀ 0))) 0) -
        (fderiv ℝ (fun y ↦ L.hx₀ 0 + L.hy₀ y) (-L.gyInv (L.gx₀ 0))).comp
          ((gyInvEquiv (fderiv ℝ (fun y ↦ L.gx₀ 0 + L.gy₀ y) (-L.gyInv (L.gx₀ 0)))
            _).symm.toContinuousLinearMap.comp
            (fderiv ℝ (fun x ↦ L.gx₀ x + L.gy₀ (-L.gyInv (L.gx₀ 0))) 0))).toLinearMap
      L.fPlus₀ L.fMinus₀
    rw [hhx, hhy, hgx, hinv]
    exact L.reduced_sliding

namespace LinearizedSlowFast

@[simp]
theorem toSlowFastSystem_fPlus (L : LinearizedSlowFast E F) (x : E) (y : F) (ε : ℝ) :
    L.toSlowFastSystem.fPlus x y ε = L.fPlus₀ := by
  dsimp [toSlowFastSystem]

@[simp]
theorem toSlowFastSystem_fMinus (L : LinearizedSlowFast E F) (x : E) (y : F) (ε : ℝ) :
    L.toSlowFastSystem.fMinus x y ε = L.fMinus₀ := by
  dsimp [toSlowFastSystem]

@[simp]
theorem toSlowFastSystem_g (L : LinearizedSlowFast E F) (x : E) (y : F) (ε : ℝ) :
    L.toSlowFastSystem.g x y ε = L.gx₀ x + L.gy₀ y := by
  dsimp [toSlowFastSystem]

@[simp]
theorem toSlowFastSystem_h (L : LinearizedSlowFast E F) (x : E) (y : F) (ε : ℝ) :
    L.toSlowFastSystem.h x y ε = L.hx₀ x + L.hy₀ y := by
  dsimp [toSlowFastSystem]

@[simp]
theorem toSlowFastSystem_yc (L : LinearizedSlowFast E F) (x : E) :
    L.toSlowFastSystem.yc x = -L.gyInv (L.gx₀ x) := by
  dsimp [toSlowFastSystem]

@[simp]
theorem toSlowFastSystem_x₀ (L : LinearizedSlowFast E F) : L.toSlowFastSystem.x₀ = 0 := by
  dsimp [toSlowFastSystem]

theorem toSlowFastSystem_yc_zero (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.yc 0 = 0 := by
  dsimp [toSlowFastSystem]; simp

theorem toSlowFastSystem_toLinearized_fPlus₀ (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.fPlus₀ = L.fPlus₀ :=
  SlowFastFilippovSystem.toLinearized_fPlus₀ _

theorem toSlowFastSystem_toLinearized_fMinus₀ (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.fMinus₀ = L.fMinus₀ :=
  SlowFastFilippovSystem.toLinearized_fMinus₀ _

theorem toSlowFastSystem_toLinearized_gx₀ (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.gx₀ = L.gx₀ := by
  rw [SlowFastFilippovSystem.toLinearized_gx₀]
  exact fderiv_add_clm_fst L.gx₀ _ _

theorem toSlowFastSystem_toLinearized_gy₀ (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.gy₀ = L.gy₀ := by
  rw [SlowFastFilippovSystem.toLinearized_gy₀]
  exact fderiv_const_add_clm_snd L.gy₀ _ _

theorem toSlowFastSystem_toLinearized_hx₀ (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.hx₀ = L.hx₀ := by
  rw [SlowFastFilippovSystem.toLinearized_hx₀]
  exact fderiv_add_clm_fst_real L.hx₀ _ _

theorem toSlowFastSystem_toLinearized_hy₀ (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.hy₀ = L.hy₀ := by
  rw [SlowFastFilippovSystem.toLinearized_hy₀]
  exact fderiv_const_add_clm_snd_real L.hy₀ _ _

@[simp]
theorem toSlowFastSystem_toLinearized_gyInv (L : LinearizedSlowFast E F) (y : F) :
    L.toSlowFastSystem.toLinearized.gyInv y = L.gyInv y := by
  have h1 := L.toSlowFastSystem.toLinearized.gy₀_gyInv y
  rw [L.toSlowFastSystem_toLinearized_gy₀] at h1
  have h2 := congrArg L.gyInv h1
  rwa [L.gyInv_gy₀] at h2

@[simp]
theorem toSlowFastSystem_toLinearized_hrdx₀ (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.hrdx₀ = L.hrdx₀ := by
  ext x
  rw [hrdx₀_apply, hrdx₀_apply, L.toSlowFastSystem_toLinearized_hx₀,
    L.toSlowFastSystem_toLinearized_hy₀, L.toSlowFastSystem_toLinearized_gyInv,
    L.toSlowFastSystem_toLinearized_gx₀]

@[simp]
theorem toSlowFastSystem_toLinearized_TPlus (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.TPlus = L.TPlus := by
  rw [TPlus_def, TPlus_def, L.toSlowFastSystem_toLinearized_hx₀,
    L.toSlowFastSystem_toLinearized_fPlus₀]

@[simp]
theorem toSlowFastSystem_toLinearized_TMinus (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.TMinus = L.TMinus := by
  rw [TMinus_def, TMinus_def, L.toSlowFastSystem_toLinearized_hx₀,
    L.toSlowFastSystem_toLinearized_fMinus₀]

@[simp]
theorem toSlowFastSystem_toLinearized_SPlus (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.SPlus = L.SPlus := by
  rw [SPlus_def, SPlus_def, yslPlus_def, yslPlus_def, L.toSlowFastSystem_toLinearized_hy₀,
    L.toSlowFastSystem_toLinearized_gyInv, L.toSlowFastSystem_toLinearized_gx₀,
    L.toSlowFastSystem_toLinearized_fPlus₀]

@[simp]
theorem toSlowFastSystem_toLinearized_SMinus (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.SMinus = L.SMinus := by
  rw [SMinus_def, SMinus_def, yslMinus_def, yslMinus_def, L.toSlowFastSystem_toLinearized_hy₀,
    L.toSlowFastSystem_toLinearized_gyInv, L.toSlowFastSystem_toLinearized_gx₀,
    L.toSlowFastSystem_toLinearized_fMinus₀]

@[simp]
theorem toSlowFastSystem_toLinearized_alphaRd (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.alphaRd = L.alphaRd := by
  rw [alphaRd_eq, alphaRd_eq, L.toSlowFastSystem_toLinearized_hrdx₀,
    L.toSlowFastSystem_toLinearized_fPlus₀, L.toSlowFastSystem_toLinearized_fMinus₀]

@[simp]
theorem toSlowFastSystem_toLinearized_frds₀ (L : LinearizedSlowFast E F) :
    L.toSlowFastSystem.toLinearized.frds₀ = L.frds₀ := by
  rw [frds₀_eq, frds₀_eq, L.toSlowFastSystem_toLinearized_fPlus₀,
    L.toSlowFastSystem_toLinearized_fMinus₀, L.toSlowFastSystem_toLinearized_alphaRd]

theorem toSlowFastSystem_isRepellingSlidingCase (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) :
    L.toSlowFastSystem.toLinearized.IsRepellingSlidingCase := by
  simpa only [isRepellingSlidingCase_def, toSlowFastSystem_toLinearized_SMinus,
    toSlowFastSystem_toLinearized_TMinus, toSlowFastSystem_toLinearized_TPlus,
    toSlowFastSystem_toLinearized_SPlus] using hrep

/-- General identity `h_y^0 [g_y^0]^{-1} g_x^0 f_{rd,s}^0 = T_+ + α_{rd}^0 (T_- - T_+)`
holding for every `LinearizedSlowFast E F`. -/
theorem hy₀_gyInv_gx₀_frds₀ (L : LinearizedSlowFast E F) :
    L.hy₀ (L.gyInv (L.gx₀ L.frds₀)) = L.TPlus + L.alphaRd * (L.TMinus - L.TPlus) := by
  have h1 : L.hy₀ (L.gyInv (L.gx₀ L.frds₀)) = L.hx₀ L.frds₀ := by
    have h0 := L.hrdx₀_frds₀_eq_zero
    rw [hrdx₀_apply] at h0
    linarith
  rw [h1, frds₀_eq, map_add, map_smul, map_sub, smul_eq_mul, TPlus_def, TMinus_def]

/-! ### 2. Lifting Truncated Piecewise Trajectories to `NonSlidingFullTraj` -/

private lemma seg_continuousOn_piece {L : LinearizedSlowFast E F} {x₀ : E} {y₀ : F}
    {x_t : ℝ → E} {y_t : ℝ → F} (traj : L.NonSlidingTruncatedTraj x₀ y₀ x_t y_t)
    (k : ℕ) :
    ContinuousOn x_t (Icc (traj.τ k) (traj.τ (k + 1))) ∧
      ContinuousOn y_t (Icc (traj.τ k) (traj.τ (k + 1))) := by
  have hx_f : Continuous (fun t : ℝ ↦
      if traj.side k then L.flowXPlus (t - traj.τ k) (x_t (traj.τ k))
      else L.flowXMinus (t - traj.τ k) (x_t (traj.τ k))) := by
    cases hsk : traj.side k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hc : Continuous (fun s : ℝ ↦ L.flowXMinus s (x_t (traj.τ k))) :=
        continuous_iff_continuousAt.2 fun s ↦ (L.hasDerivAt_flowXMinus _ s).continuousAt
      exact hc.comp (continuous_id.sub continuous_const)
    · simp only [↓reduceIte]
      have hc : Continuous (fun s : ℝ ↦ L.flowXPlus s (x_t (traj.τ k))) :=
        continuous_iff_continuousAt.2 fun s ↦ (L.hasDerivAt_flowXPlus _ s).continuousAt
      exact hc.comp (continuous_id.sub continuous_const)
  have hy_f : Continuous (fun t : ℝ ↦
      if traj.side k then L.flowYPlus (t - traj.τ k) (y_t (traj.τ k))
      else L.flowYMinus (t - traj.τ k) (y_t (traj.τ k))) := by
    cases hsk : traj.side k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hc : Continuous (fun s : ℝ ↦ L.flowYMinus s (y_t (traj.τ k))) :=
        continuous_iff_continuousAt.2 fun s ↦ (L.hasDerivAt_flowYMinus _ s).continuousAt
      exact hc.comp (continuous_id.sub continuous_const)
    · simp only [↓reduceIte]
      have hc : Continuous (fun s : ℝ ↦ L.flowYPlus s (y_t (traj.τ k))) :=
        continuous_iff_continuousAt.2 fun s ↦ (L.hasDerivAt_flowYPlus _ s).continuousAt
      exact hc.comp (continuous_id.sub continuous_const)
  refine ⟨hx_f.continuousOn.congr fun t ht ↦ ?_, hy_f.continuousOn.congr fun t ht ↦ ?_⟩
  · have hfl := (traj.segment k).1 t ht
    cases hsk : traj.side k <;> simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hfl ⊢
    · exact hfl.1
    · exact hfl.1
  · have hfl := (traj.segment k).1 t ht
    cases hsk : traj.side k <;> simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hfl ⊢
    · exact hfl.2
    · exact hfl.2

private lemma prefix_continuousOn_tau {L : LinearizedSlowFast E F} {x₀ : E} {y₀ : F}
    {x_t : ℝ → E} {y_t : ℝ → F} (traj : L.NonSlidingTruncatedTraj x₀ y₀ x_t y_t) (n : ℕ) :
    ContinuousOn x_t (Icc 0 (traj.τ n)) ∧ ContinuousOn y_t (Icc 0 (traj.τ n)) := by
  induction n with
  | zero =>
    rw [traj.τ_zero, Icc_self]
    exact ⟨continuousOn_singleton x_t 0, continuousOn_singleton y_t 0⟩
  | succ n ih =>
    have h0n : 0 ≤ traj.τ n := by
      rw [← traj.τ_zero]; exact traj.τ_strictMono.monotone (Nat.zero_le n)
    have hnn1 : traj.τ n ≤ traj.τ (n + 1) := (traj.τ_strictMono (Nat.lt_succ_self n)).le
    have hunion : Icc 0 (traj.τ (n + 1)) = Icc 0 (traj.τ n) ∪ Icc (traj.τ n) (traj.τ (n + 1)) :=
      (Set.Icc_union_Icc_eq_Icc h0n hnn1).symm
    have hseg := seg_continuousOn_piece traj n
    rw [hunion]
    exact ⟨ih.1.union_of_isClosed hseg.1 isClosed_Icc isClosed_Icc,
      ih.2.union_of_isClosed hseg.2 isClosed_Icc isClosed_Icc⟩

private lemma exists_tau_Ico {L : LinearizedSlowFast E F} {x₀ : E} {y₀ : F}
    {x_t : ℝ → E} {y_t : ℝ → F} (traj : L.NonSlidingTruncatedTraj x₀ y₀ x_t y_t)
    {t : ℝ} (ht : 0 ≤ t) : ∃ k : ℕ, t ∈ Ico (traj.τ k) (traj.τ (k + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 traj.τ_tendsto (t + 1))
  have hltN : t < traj.τ N := by linarith [hN N le_rfl]
  clear hN
  induction N with
  | zero => exfalso; rw [traj.τ_zero] at hltN; linarith
  | succ N ih =>
    rcases lt_or_ge t (traj.τ N) with hlt | hge
    · exact ih hlt
    · exact ⟨N, hge, hltN⟩

private lemma seg_fromMovingFast_deriv {L : LinearizedSlowFast E F} {x₀ : E} {y₀ : F}
    {x_t : ℝ → E} {y_t : ℝ → F} (traj : L.NonSlidingTruncatedTraj x₀ y₀ x_t y_t)
    (k : ℕ) (t : ℝ) :
    let Xk := fun u : ℝ ↦ if traj.side k then L.flowXPlus (u - traj.τ k) (x_t (traj.τ k))
      else L.flowXMinus (u - traj.τ k) (x_t (traj.τ k))
    let Yk := fun u : ℝ ↦ if traj.side k then L.flowYPlus (u - traj.τ k) (y_t (traj.τ k))
      else L.flowYMinus (u - traj.τ k) (y_t (traj.τ k))
    HasDerivAt (fun u ↦ L.fromMovingFast (Xk u) (Yk u)) (-Yk t) t := by
  intro Xk Yk
  have hsub : HasDerivAt (fun u : ℝ ↦ u - traj.τ k) 1 t :=
    ((hasDerivAt_id t).sub_const _).congr_deriv (by ring)
  cases hsk : traj.side k
  · have hX : HasDerivAt Xk L.fMinus₀ t := by
      have heq : Xk = (fun s : ℝ ↦ L.flowXMinus s (x_t (traj.τ k))) ∘
          (fun u : ℝ ↦ u - traj.τ k) := by
        ext u; simp [Xk, hsk]
      rw [heq]
      exact ((L.hasDerivAt_flowXMinus (x_t (traj.τ k)) (t - traj.τ k)).scomp t
        hsub).congr_deriv (one_smul ℝ _)
    have hY : HasDerivAt Yk
        (L.gy₀ (L.flowYMinus (t - traj.τ k) (y_t (traj.τ k))) - L.gx₀ L.fMinus₀) t := by
      have heq : Yk = (fun s : ℝ ↦ L.flowYMinus s (y_t (traj.τ k))) ∘
          (fun u : ℝ ↦ u - traj.τ k) := by
        ext u; simp [Yk, hsk]
      rw [heq]
      exact ((L.hasDerivAt_flowYMinus (y_t (traj.τ k)) (t - traj.τ k)).scomp t
        hsub).congr_deriv (one_smul ℝ _)
    have hgX := L.gx₀.hasFDerivAt.comp_hasDerivAt t hX
    have hlin : HasDerivAt (fun u ↦ L.fromMovingFast (Xk u) (Yk u))
        (-L.gyInv ((L.gy₀ (L.flowYMinus (t - traj.τ k) (y_t (traj.τ k))) - L.gx₀ L.fMinus₀) +
          L.gx₀ L.fMinus₀)) t := by
      have heq : (fun u ↦ L.fromMovingFast (Xk u) (Yk u)) =
          fun u ↦ (-L.gyInv) (Yk u + L.gx₀ (Xk u)) := by
        ext u; simp [fromMovingFast_apply]
      rw [heq]
      exact ((-L.gyInv).hasFDerivAt.comp_hasDerivAt t (hY.add hgX)).congr_deriv
        (by simp [neg_apply])
    refine hlin.congr_deriv ?_
    rw [sub_add_cancel, L.gyInv_gy₀]
    simp [Yk, hsk]
  · have hX : HasDerivAt Xk L.fPlus₀ t := by
      have heq : Xk = (fun s : ℝ ↦ L.flowXPlus s (x_t (traj.τ k))) ∘
          (fun u : ℝ ↦ u - traj.τ k) := by
        ext u; simp [Xk, hsk]
      rw [heq]
      exact ((L.hasDerivAt_flowXPlus (x_t (traj.τ k)) (t - traj.τ k)).scomp t
        hsub).congr_deriv (one_smul ℝ _)
    have hY : HasDerivAt Yk
        (L.gy₀ (L.flowYPlus (t - traj.τ k) (y_t (traj.τ k))) - L.gx₀ L.fPlus₀) t := by
      have heq : Yk = (fun s : ℝ ↦ L.flowYPlus s (y_t (traj.τ k))) ∘
          (fun u : ℝ ↦ u - traj.τ k) := by
        ext u; simp [Yk, hsk]
      rw [heq]
      exact ((L.hasDerivAt_flowYPlus (y_t (traj.τ k)) (t - traj.τ k)).scomp t
        hsub).congr_deriv (one_smul ℝ _)
    have hgX := L.gx₀.hasFDerivAt.comp_hasDerivAt t hX
    have hlin : HasDerivAt (fun u ↦ L.fromMovingFast (Xk u) (Yk u))
        (-L.gyInv ((L.gy₀ (L.flowYPlus (t - traj.τ k) (y_t (traj.τ k))) - L.gx₀ L.fPlus₀) +
          L.gx₀ L.fPlus₀)) t := by
      have heq : (fun u ↦ L.fromMovingFast (Xk u) (Yk u)) =
          fun u ↦ (-L.gyInv) (Yk u + L.gx₀ (Xk u)) := by
        ext u; simp [fromMovingFast_apply]
      rw [heq]
      exact ((-L.gyInv).hasFDerivAt.comp_hasDerivAt t (hY.add hgX)).congr_deriv
        (by simp [neg_apply])
    refine hlin.congr_deriv ?_
    rw [sub_add_cancel, L.gyInv_gy₀]
    simp [Yk, hsk]

/-- Exact lifting of any truncated piecewise `NonSlidingTruncatedTraj` `(x_t, y_t)` to a full
system `NonSlidingFullTraj` of `L.toSlowFastSystem` on `[0, ε ρ_t]` (`ε > 0`, `ρ_t ≥ 0`) via
`x(s) = ε • x_t (s / ε)` and `y(s) = ε • fromMovingFast (x_t (s / ε)) (y_t (s / ε))`. -/
noncomputable def NonSlidingTruncatedTraj.toFullTraj {L : LinearizedSlowFast E F}
    {x₀ : E} {y₀ : F} {x_t : ℝ → E} {y_t : ℝ → F}
    (traj : L.NonSlidingTruncatedTraj x₀ y₀ x_t y_t) {ε ρ_t : ℝ}
    (hε : 0 < ε) (hρt : 0 ≤ ρ_t) :
    NonSlidingFullTraj L.toSlowFastSystem ε (ε * ρ_t)
      (fun s ↦ ε • x_t (s / ε))
      (fun s ↦ ε • L.fromMovingFast (x_t (s / ε)) (y_t (s / ε))) := by
  classical
  let P : Set ℝ := ⋃ k : ℕ, if traj.side k then Ico (ε * traj.τ k) (ε * traj.τ (k + 1)) else ∅
  let branch : ℝ → Bool := fun s ↦ if s ∈ P then true else false
  let x : ℝ → E := fun s ↦ ε • x_t (s / ε)
  let y : ℝ → F := fun s ↦ ε • L.fromMovingFast (x_t (s / ε)) (y_t (s / ε))
  have hP_meas : MeasurableSet P :=
    MeasurableSet.iUnion fun k ↦ by
      split_ifs <;> [exact measurableSet_Ico; exact MeasurableSet.empty]
  have hbranch_meas : Measurable branch :=
    Measurable.ite hP_meas measurable_const measurable_const
  have hbranch_Ico : ∀ (k : ℕ) (s : ℝ),
      s ∈ Ico (ε * traj.τ k) (ε * traj.τ (k + 1)) → branch s = traj.side k := by
    intro k s hs
    have hdisj : ∀ m : ℕ, m ≠ k → s ∉ Ico (ε * traj.τ m) (ε * traj.τ (m + 1)) := by
      intro m hne hsm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ε * traj.τ (m + 1) ≤ ε * traj.τ k :=
          mul_le_mul_of_nonneg_left (traj.τ_strictMono.monotone hlt) hε.le
        linarith [hs.1, hsm.2]
      · have hle : ε * traj.τ (k + 1) ≤ ε * traj.τ m :=
          mul_le_mul_of_nonneg_left (traj.τ_strictMono.monotone hgt) hε.le
        linarith [hs.2, hsm.1]
    cases hsk : traj.side k
    · have hs_not : s ∉ P := by
        simp only [P, mem_iUnion]
        rintro ⟨m, hm⟩
        by_cases hmk : m = k
        · subst hmk; simp [hsk] at hm
        · have hne := hdisj m hmk
          split_ifs at hm
          · exact hne hm
          · exact hm
      simp [branch, hs_not]
    · have hs_mem : s ∈ P := by
        simp only [P, mem_iUnion]
        exact ⟨k, by simp [hsk, hs]⟩
      simp [branch, hs_mem]
  have hh_eq : ∀ s : ℝ, L.toSlowFastSystem.h (x s) (y s) ε =
      ε * L.switchFun (x_t (s / ε)) (y_t (s / ε)) := fun s ↦ by
    rw [L.toSlowFastSystem_h]
    dsimp [x, y]
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_add,
      L.hx₀_add_hy₀_eq_switchFun, L.toMovingFast_fromMovingFast]
  have hzero_sw_le : traj.side 0 = false → L.switchFun (x_t 0) (y_t 0) ≤ 0 := by
    intro hs0
    have hseg0 := seg_continuousOn_piece traj 0
    have hsw_cont : ContinuousOn (fun u : ℝ ↦ L.switchFun (x_t u) (y_t u))
        (Icc (traj.τ 0) (traj.τ 1)) := by
      have heq : (fun u : ℝ ↦ L.switchFun (x_t u) (y_t u)) =
          fun u : ℝ ↦ L.hrdx₀ (x_t u) - L.hy₀ (L.gyInv (y_t u)) := by
        ext u; simp [switchFun_apply]
      rw [heq]
      exact (L.hrdx₀.continuous.comp_continuousOn hseg0.1).sub
        ((L.hy₀.comp L.gyInv).continuous.comp_continuousOn hseg0.2)
    have hτ1 : 0 < traj.τ 1 := by rw [← traj.τ_zero]; exact traj.τ_strictMono zero_lt_one
    have hlim : Tendsto (fun u : ℝ ↦ L.switchFun (x_t u) (y_t u))
        (𝓝[Ioo (traj.τ 0) (traj.τ 1)] 0) (𝓝 (L.switchFun (x_t 0) (y_t 0))) := by
      have h0mem : (0 : ℝ) ∈ Icc (traj.τ 0) (traj.τ 1) := ⟨traj.τ_zero.le, hτ1.le⟩
      exact (hsw_cont 0 h0mem).tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have hne_bot : (𝓝[Ioo (traj.τ 0) (traj.τ 1)] (0 : ℝ)).NeBot := by
      rw [traj.τ_zero, ← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hτ1.ne]
      exact ⟨le_rfl, hτ1.le⟩
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu ↦ by
      have hneg := (traj.segment 0).2.1 u hu
      simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hneg
      exact hneg.le)
  have hzero_sw_ge : traj.side 0 = true → 0 ≤ L.switchFun (x_t 0) (y_t 0) := by
    intro hs0
    have hseg0 := seg_continuousOn_piece traj 0
    have hsw_cont : ContinuousOn (fun u : ℝ ↦ L.switchFun (x_t u) (y_t u))
        (Icc (traj.τ 0) (traj.τ 1)) := by
      have heq : (fun u : ℝ ↦ L.switchFun (x_t u) (y_t u)) =
          fun u : ℝ ↦ L.hrdx₀ (x_t u) - L.hy₀ (L.gyInv (y_t u)) := by
        ext u; simp [switchFun_apply]
      rw [heq]
      exact (L.hrdx₀.continuous.comp_continuousOn hseg0.1).sub
        ((L.hy₀.comp L.gyInv).continuous.comp_continuousOn hseg0.2)
    have hτ1 : 0 < traj.τ 1 := by rw [← traj.τ_zero]; exact traj.τ_strictMono zero_lt_one
    have hlim : Tendsto (fun u : ℝ ↦ L.switchFun (x_t u) (y_t u))
        (𝓝[Ioo (traj.τ 0) (traj.τ 1)] 0) (𝓝 (L.switchFun (x_t 0) (y_t 0))) := by
      have h0mem : (0 : ℝ) ∈ Icc (traj.τ 0) (traj.τ 1) := ⟨traj.τ_zero.le, hτ1.le⟩
      exact (hsw_cont 0 h0mem).tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have hne_bot : (𝓝[Ioo (traj.τ 0) (traj.τ 1)] (0 : ℝ)).NeBot := by
      rw [traj.τ_zero, ← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hτ1.ne]
      exact ⟨le_rfl, hτ1.le⟩
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu ↦ by
      have hpos := (traj.segment 0).2.1 u hu
      simp only [hs0, ↓reduceIte] at hpos
      exact hpos.le)
  have hbranch_pos : ∀ s ∈ Icc 0 (ε * ρ_t),
      0 < L.toSlowFastSystem.h (x s) (y s) ε → branch s = true := by
    intro s hs hhpos
    rw [hh_eq] at hhpos
    have hsw_pos : 0 < L.switchFun (x_t (s / ε)) (y_t (s / ε)) :=
      (mul_pos_iff_of_pos_left hε).1 hhpos
    have ht0 : 0 ≤ s / ε := div_nonneg hs.1 hε.le
    obtain ⟨k, hk⟩ := exists_tau_Ico traj ht0
    have hs_Ico : s ∈ Ico (ε * traj.τ k) (ε * traj.τ (k + 1)) :=
      ⟨by simpa [mul_comm] using (le_div_iff₀ hε).1 hk.1,
       by simpa [mul_comm] using (div_lt_iff₀ hε).1 hk.2⟩
    rw [hbranch_Ico k s hs_Ico]
    rcases eq_or_lt_of_le hk.1 with hleft | hlt
    · cases k with
      | zero =>
        rw [traj.τ_zero] at hleft
        rw [← hleft] at hsw_pos
        cases hsk0 : traj.side 0
        · exact False.elim ((not_lt_of_ge (hzero_sw_le hsk0)) hsw_pos)
        · rfl
      | succ k' =>
        have hsw0 := (traj.segment k').2.2
        rw [← hleft, hsw0] at hsw_pos
        exact False.elim (lt_irrefl 0 hsw_pos)
    · have hseg := (traj.segment k).2.1 (s / ε) ⟨hlt, hk.2⟩
      cases hsk : traj.side k
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hseg
        exact False.elim (lt_asymm hsw_pos hseg)
      · rfl
  have hbranch_neg : ∀ s ∈ Icc 0 (ε * ρ_t),
      L.toSlowFastSystem.h (x s) (y s) ε < 0 → branch s = false := by
    intro s hs hhneg
    rw [hh_eq] at hhneg
    have hsw_neg : L.switchFun (x_t (s / ε)) (y_t (s / ε)) < 0 :=
      neg_of_mul_neg_right hhneg hε.le
    have ht0 : 0 ≤ s / ε := div_nonneg hs.1 hε.le
    obtain ⟨k, hk⟩ := exists_tau_Ico traj ht0
    have hs_Ico : s ∈ Ico (ε * traj.τ k) (ε * traj.τ (k + 1)) :=
      ⟨by simpa [mul_comm] using (le_div_iff₀ hε).1 hk.1,
       by simpa [mul_comm] using (div_lt_iff₀ hε).1 hk.2⟩
    rw [hbranch_Ico k s hs_Ico]
    rcases eq_or_lt_of_le hk.1 with hleft | hlt
    · cases k with
      | zero =>
        rw [traj.τ_zero] at hleft
        rw [← hleft] at hsw_neg
        cases hsk0 : traj.side 0
        · rfl
        · exact False.elim ((not_lt_of_ge (hzero_sw_ge hsk0)) hsw_neg)
      | succ k' =>
        have hsw0 := (traj.segment k').2.2
        rw [← hleft, hsw0] at hsw_neg
        exact False.elim (lt_irrefl 0 hsw_neg)
    · have hseg := (traj.segment k).2.1 (s / ε) ⟨hlt, hk.2⟩
      cases hsk : traj.side k
      · rfl
      · simp only [hsk, ↓reduceIte] at hseg
        exact False.elim (lt_asymm hsw_neg hseg)
  let vx : ℝ → E := fun s ↦ if branch s then L.fPlus₀ else L.fMinus₀
  have hvx_seg : ∀ (k : ℕ) (s : ℝ), s ∈ Icc (ε * traj.τ k) (ε * traj.τ (k + 1)) →
      IntervalIntegrable vx volume (ε * traj.τ k) s := by
    intro k s hs
    let vk : E := if traj.side k then L.fPlus₀ else L.fMinus₀
    refine (intervalIntegrable_const (c := vk)).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (ε * traj.τ (k + 1)))),
      ae_restrict_mem measurableSet_uIoc] with u hu hmem
    rw [uIoc_of_le hs.1] at hmem
    have hlt_right : u < ε * traj.τ (k + 1) :=
      lt_of_le_of_ne (hmem.2.trans hs.2) (by simpa using hu)
    dsimp [vx, vk]
    rw [hbranch_Ico k u ⟨hmem.1.le, hlt_right⟩]
  have hvx_prefix : ∀ n : ℕ, IntervalIntegrable vx volume 0 (ε * traj.τ n) := by
    intro n
    induction n with
    | zero => rw [traj.τ_zero, mul_zero]
    | succ n ih =>
      have hnn1 : ε * traj.τ n ≤ ε * traj.τ (n + 1) :=
        mul_le_mul_of_nonneg_left (traj.τ_strictMono (Nat.lt_succ_self n)).le hε.le
      exact ih.trans (hvx_seg n (ε * traj.τ (n + 1)) ⟨hnn1, le_rfl⟩)
  have hx_tau : ∀ n : ℕ, ∀ s ∈ Icc 0 (ε * traj.τ n),
      x s = x 0 + ∫ u in (0 : ℝ)..s, vx u := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [traj.τ_zero, mul_zero, Icc_self, mem_singleton_iff] at hs
      subst hs; simp
    | succ n ih =>
      intro s hs
      rcases le_or_gt s (ε * traj.τ n) with hle | hgt
      · exact ih s ⟨hs.1, hle⟩
      · have h0n : 0 ≤ ε * traj.τ n := mul_nonneg hε.le
          (by rw [← traj.τ_zero]; exact traj.τ_strictMono.monotone (Nat.zero_le n))
        have hbase := ih (ε * traj.τ n) ⟨h0n, le_rfl⟩
        have ht_mem : s / ε ∈ Icc (traj.τ n) (traj.τ (n + 1)) :=
          ⟨(le_div_iff₀ hε).2 (by linarith [hgt]),
           (div_le_iff₀ hε).2 (by linarith [hs.2])⟩
        have hfl := (traj.segment n).1 (s / ε) ht_mem
        let vk : E := if traj.side n then L.fPlus₀ else L.fMinus₀
        have hseg_diff : x s - x (ε * traj.τ n) = (s - ε * traj.τ n) • vk := by
          dsimp [x, vk]
          have hmul_tau : (ε * traj.τ n) / ε = traj.τ n := mul_div_cancel_left₀ _ hε.ne'
          rw [hmul_tau]
          have hcoef : ε * (s / ε - traj.τ n) = s - ε * traj.τ n := by
            rw [mul_sub, mul_div_cancel₀ _ hε.ne']
          cases hsn : traj.side n
          · simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hfl ⊢
            rw [hfl.1, L.flowXMinus_eq, smul_add, add_sub_cancel_left, smul_smul, hcoef]
          · simp only [hsn, ↓reduceIte] at hfl ⊢
            rw [hfl.1, L.flowXPlus_eq, smul_add, add_sub_cancel_left, smul_smul, hcoef]
        have hint_seg : ∫ u in (ε * traj.τ n)..s, vx u = (s - ε * traj.τ n) • vk := by
          have hae : ∀ᵐ u ∂volume, u ∈ uIoc (ε * traj.τ n) s → vx u = vk := by
            filter_upwards [compl_mem_ae_iff.2 (measure_singleton (ε * traj.τ (n + 1)))]
              with u hu hmem
            rw [uIoc_of_le hgt.le] at hmem
            have hlt_right : u < ε * traj.τ (n + 1) :=
              lt_of_le_of_ne (hmem.2.trans hs.2) (by simpa using hu)
            have hIco : u ∈ Ico (ε * traj.τ n) (ε * traj.τ (n + 1)) := ⟨hmem.1.le, hlt_right⟩
            dsimp [vx, vk]; rw [hbranch_Ico n u hIco]
          rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hvx_prefix n) (hvx_seg n s ⟨hgt.le, hs.2⟩)
        rw [← hadd, hint_seg, ← sub_add_cancel (x s) (x (ε * traj.τ n)), hseg_diff, hbase]
        abel
  have hprops :
      ContinuousOn x (Icc 0 (ε * ρ_t)) ∧
      ContinuousOn y (Icc 0 (ε * ρ_t)) ∧
      (∀ t ∈ Icc 0 (ε * ρ_t), x t = x 0 + ∫ s in (0 : ℝ)..t,
        if branch s then L.toSlowFastSystem.fPlus (x s) (y s) ε
        else L.toSlowFastSystem.fMinus (x s) (y s) ε) ∧
      (∀ s ∈ Icc 0 (ε * ρ_t),
        HasDerivWithinAt y (ε⁻¹ • L.toSlowFastSystem.g (x s) (y s) ε)
          (Icc 0 (ε * ρ_t)) s) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 traj.τ_tendsto ρ_t)
    have hρ_le_N : ρ_t ≤ traj.τ N := hN N le_rfl
    have hcont_N := prefix_continuousOn_tau traj N
    have hxt_cont : ContinuousOn x_t (Icc 0 ρ_t) :=
      hcont_N.1.mono (Icc_subset_Icc le_rfl hρ_le_N)
    have hyt_cont : ContinuousOn y_t (Icc 0 ρ_t) :=
      hcont_N.2.mono (Icc_subset_Icc le_rfl hρ_le_N)
    have hmaps_div : MapsTo (fun s : ℝ ↦ s / ε) (Icc 0 (ε * ρ_t)) (Icc 0 ρ_t) := fun s hs ↦
      ⟨div_nonneg hs.1 hε.le, (div_le_iff₀ hε).2 (by linarith [hs.2])⟩
    have hdiv_cont : ContinuousOn (fun s : ℝ ↦ s / ε) (Icc 0 (ε * ρ_t)) :=
      (continuous_id.div_const ε).continuousOn
    have hx_cont : ContinuousOn x (Icc 0 (ε * ρ_t)) :=
      continuousOn_const.smul (hxt_cont.comp hdiv_cont hmaps_div)
    have hy_cont : ContinuousOn y (Icc 0 (ε * ρ_t)) := by
      have hxt_s : ContinuousOn (fun s : ℝ ↦ x_t (s / ε)) (Icc 0 (ε * ρ_t)) :=
        hxt_cont.comp hdiv_cont hmaps_div
      have hyt_s : ContinuousOn (fun s : ℝ ↦ y_t (s / ε)) (Icc 0 (ε * ρ_t)) :=
        hyt_cont.comp hdiv_cont hmaps_div
      have hmf : ContinuousOn (fun s : ℝ ↦ L.fromMovingFast (x_t (s / ε)) (y_t (s / ε)))
          (Icc 0 (ε * ρ_t)) := by
        have heq : (fun s : ℝ ↦ L.fromMovingFast (x_t (s / ε)) (y_t (s / ε))) =
            fun s : ℝ ↦ (-L.gyInv) (y_t (s / ε) + L.gx₀ (x_t (s / ε))) := by
          ext s; simp [fromMovingFast_apply]
        rw [heq]
        exact (-L.gyInv).continuous.comp_continuousOn
          (hyt_s.add (L.gx₀.continuous.comp_continuousOn hxt_s))
      exact continuousOn_const.smul hmf
    have hx_eq : ∀ t ∈ Icc 0 (ε * ρ_t), x t = x 0 + ∫ s in (0 : ℝ)..t,
        if branch s then L.toSlowFastSystem.fPlus (x s) (y s) ε
        else L.toSlowFastSystem.fMinus (x s) (y s) ε := fun t ht ↦ by
      have htN : t ∈ Icc 0 (ε * traj.τ N) :=
        ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left hρ_le_N hε.le)⟩
      simp_rw [L.toSlowFastSystem_fPlus, L.toSlowFastSystem_fMinus]
      exact hx_tau N t htN
    let y_old_t : ℝ → F := fun t ↦ L.fromMovingFast (x_t t) (y_t t)
    have hyold_tau : ∀ n : ℕ, ∀ t ∈ Icc 0 (traj.τ n),
        y_old_t t = y_old_t 0 + ∫ u in (0 : ℝ)..t, (-y_t u) := by
      intro n
      induction n with
      | zero =>
        intro t ht
        rw [traj.τ_zero, Icc_self, mem_singleton_iff] at ht
        subst ht; simp
      | succ n ih =>
        intro t ht
        rcases le_or_gt t (traj.τ n) with hle | hgt
        · exact ih t ⟨ht.1, hle⟩
        · have h0n : 0 ≤ traj.τ n := by
            rw [← traj.τ_zero]; exact traj.τ_strictMono.monotone (Nat.zero_le n)
          have hbase := ih (traj.τ n) ⟨h0n, le_rfl⟩
          let Xk := fun u : ℝ ↦ if traj.side n then L.flowXPlus (u - traj.τ n) (x_t (traj.τ n))
            else L.flowXMinus (u - traj.τ n) (x_t (traj.τ n))
          let Yk := fun u : ℝ ↦ if traj.side n then L.flowYPlus (u - traj.τ n) (y_t (traj.τ n))
            else L.flowYMinus (u - traj.τ n) (y_t (traj.τ n))
          let φ : ℝ → F := fun u ↦ L.fromMovingFast (Xk u) (Yk u)
          have hseg_eq : ∀ u ∈ Icc (traj.τ n) t, Xk u = x_t u ∧ Yk u = y_t u := fun u hu ↦ by
            have hfl := (traj.segment n).1 u ⟨hu.1, hu.2.trans ht.2⟩
            dsimp [Xk, Yk]
            cases hsn : traj.side n <;> simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hfl ⊢
            · exact ⟨hfl.1.symm, hfl.2.symm⟩
            · exact ⟨hfl.1.symm, hfl.2.symm⟩
          have hYk_cont : Continuous (fun u : ℝ ↦ -Yk u) := by
            cases hsn : traj.side n
            · simp only [Yk, hsn, Bool.false_eq_true, ↓reduceIte]
              exact (continuous_iff_continuousAt.2 fun u ↦
                ((L.hasDerivAt_flowYMinus (y_t (traj.τ n)) (u - traj.τ n)).scomp u
                  ((hasDerivAt_id u).sub_const _)).continuousAt).neg
            · simp only [Yk, hsn, ↓reduceIte]
              exact (continuous_iff_continuousAt.2 fun u ↦
                ((L.hasDerivAt_flowYPlus (y_t (traj.τ n)) (u - traj.τ n)).scomp u
                  ((hasDerivAt_id u).sub_const _)).continuousAt).neg
          have hftc : ∫ u in (traj.τ n)..t, (-Yk u) = φ t - φ (traj.τ n) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun u _ ↦ seg_fromMovingFast_deriv traj n u) (hYk_cont.intervalIntegrable _ _)
          have hint_congr : ∫ u in (traj.τ n)..t, (-y_t u) = ∫ u in (traj.τ n)..t, (-Yk u) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [uIcc_of_le hgt.le] at hu
            rw [(hseg_eq u hu).2]
          have hφ_t : φ t = y_old_t t := by
            have hmem : t ∈ Icc (traj.τ n) t := ⟨hgt.le, le_rfl⟩
            dsimp [φ, y_old_t]; rw [(hseg_eq t hmem).1, (hseg_eq t hmem).2]
          have hφ_base : φ (traj.τ n) = y_old_t (traj.τ n) := by
            have hmem : traj.τ n ∈ Icc (traj.τ n) t := ⟨le_rfl, hgt.le⟩
            dsimp [φ, y_old_t]; rw [(hseg_eq (traj.τ n) hmem).1, (hseg_eq (traj.τ n) hmem).2]
          have hii_full : ContinuousOn (fun u : ℝ ↦ -y_t u) (Icc 0 (traj.τ (n + 1))) :=
            (prefix_continuousOn_tau traj (n + 1)).2.neg
          have hii1 : IntervalIntegrable (fun u : ℝ ↦ -y_t u) volume 0 (traj.τ n) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le h0n).2
              ((hii_full.mono (Icc_subset_Icc le_rfl
                (traj.τ_strictMono (Nat.lt_succ_self n)).le)).integrableOn_Icc)
          have hii2 : IntervalIntegrable (fun u : ℝ ↦ -y_t u) volume (traj.τ n) t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).2
              ((hii_full.mono (Icc_subset_Icc h0n ht.2)).integrableOn_Icc)
          have hadd := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
          rw [← hadd, hint_congr, hftc, hφ_t, hφ_base, hbase]
          abel
    let g_ext : ℝ → F := fun w ↦ -y_t (Set.projIcc 0 ρ_t hρt (w / ε))
    have hg_cont : Continuous g_ext :=
      (hyt_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
        (continuous_id.div_const ε))) (fun w ↦ (Set.projIcc 0 ρ_t hρt (w / ε)).2)).neg
    have hy_eq_int : ∀ r ∈ Icc 0 (ε * ρ_t), y r = y 0 + ∫ w in (0 : ℝ)..r, g_ext w := by
      intro r hr
      have hr_div : r / ε ∈ Icc 0 ρ_t := hmaps_div hr
      have hr_N : r / ε ∈ Icc 0 (traj.τ N) := ⟨hr_div.1, hr_div.2.trans hρ_le_N⟩
      have hyold_r := hyold_tau N (r / ε) hr_N
      have hy_split : y r = y 0 + ε • ∫ u in (0 : ℝ)..(r / ε), (-y_t u) := by
        dsimp [y]
        rw [zero_div]
        change ε • y_old_t (r / ε) = ε • y_old_t 0 + ε • ∫ u in (0 : ℝ)..(r / ε), (-y_t u)
        rw [hyold_r, smul_add]
      have hcomp_div : ε • ∫ u in (0 : ℝ)..(r / ε), (-y_t u) =
          ∫ w in (0 : ℝ)..r, (-y_t (w / ε)) := by
        have h1 := intervalIntegral.integral_comp_div (f := fun u ↦ -y_t u) (a := 0) (b := r) hε.ne'
        rw [zero_div] at h1
        exact h1.symm
      have hcongr_ext : ∫ w in (0 : ℝ)..r, (-y_t (w / ε)) = ∫ w in (0 : ℝ)..r, g_ext w := by
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le hr.1] at hw
        have hw_div : w / ε ∈ Icc 0 ρ_t := hmaps_div ⟨hw.1, hw.2.trans hr.2⟩
        dsimp [g_ext]
        rw [Set.projIcc_of_mem hρt hw_div]
      rw [hy_split, hcomp_div, hcongr_ext]
    have hy_deriv : ∀ s ∈ Icc 0 (ε * ρ_t),
        HasDerivWithinAt y (ε⁻¹ • L.toSlowFastSystem.g (x s) (y s) ε) (Icc 0 (ε * ρ_t)) s := by
      intro s hs
      have hftc1 : HasDerivAt (fun r : ℝ ↦ y 0 + ∫ w in (0 : ℝ)..r, g_ext w) (g_ext s) s :=
        (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add (y 0)
      have hgs : g_ext s = ε⁻¹ • L.toSlowFastSystem.g (x s) (y s) ε := by
        have hs_div : s / ε ∈ Icc 0 ρ_t := hmaps_div hs
        have h1 : g_ext s = -y_t (s / ε) := by
          dsimp [g_ext]; rw [Set.projIcc_of_mem hρt hs_div]
        have h2 : L.toSlowFastSystem.g (x s) (y s) ε = ε • (-y_t (s / ε)) := by
          rw [L.toSlowFastSystem_g]
          dsimp [x, y]
          rw [map_smul, map_smul, ← smul_add, fromMovingFast_apply, map_neg, L.gy₀_gyInv]
          congr 1; abel
        rw [h1, h2, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      rw [← hgs]
      exact hftc1.hasDerivWithinAt.congr hy_eq_int (hy_eq_int s hs)
    exact ⟨hx_cont, hy_cont, hx_eq, hy_deriv⟩
  exact {
    branch := branch
    T_nonneg := mul_nonneg hε.le hρt
    eps_pos := hε
    x_cont := hprops.1
    y_cont := hprops.2.1
    branch_meas := hbranch_meas
    in_U := fun _ _ ↦ trivial
    branch_pos := hbranch_pos
    branch_neg := hbranch_neg
    x_eq := hprops.2.2.1
    y_deriv := hprops.2.2.2 }

end LinearizedSlowFast

/-! ### 3. Disproof of Printed `+` Sign in Theorem 2.1 (`main.tex:313, 342`) -/

/-- Disproof of Theorem 2.1 with the printed `+` sign
`+ [g_y^0]^{-1} g_x^0 f_{rd,s}(x_0)` (`main.tex:313, 342`) under all global Section 2 standing
assumptions (Assumptions 1–3, `U = univ`, `g(x, y_c(x), 0) = 0`, `C^2` slow manifold, uniform
Hurwitz stability and exponential decay, global reduced attracting sliding, and `h_{rd,x}^0 ≠ 0`)
even under the repaired quantifier order
(`∀ ρ_x ρ_y > 0, ∃ ρ_f > 0, ∀ ρ_t > 0, ∃ ε_max > 0, ...`): for `example1Linearized` embedded as
a `C^2` `SlowFastFilippovSystem`, `[g_y^0]^{-1} g_x^0 f_{rd,s}^0 = -3/20 ≠ 0`, so the printed fast
drift `-3/20` diverges at rate `3/10` per unit rescaled time from the exact slow-manifold drift
`+3/20` proven in `SlowFastFilippovSystem.thm_main_approx`. -/
theorem thm_main_approx_printed_sign_false :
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
                      S.toLinearized.gyInv (S.toLinearized.gx₀ S.toLinearized.frds₀)) +
                      ε • r t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε) := by
  intro hprinted
  let L := example1Linearized
  let S := L.toSlowFastSystem
  have hL_rep : L.IsRepellingSlidingCase := example1Linearized_isRepellingSlidingCase
  have hS_rep : S.toLinearized.IsRepellingSlidingCase :=
    L.toSlowFastSystem_isRepellingSlidingCase hL_rep
  let v : ℝ := S.toLinearized.gyInv (S.toLinearized.gx₀ S.toLinearized.frds₀)
  have hv_ne : v ≠ 0 := by
    have hvL : v = L.gyInv (L.gx₀ L.frds₀) := by
      simp only [v, S, LinearizedSlowFast.toSlowFastSystem_toLinearized_gyInv,
        LinearizedSlowFast.toSlowFastSystem_toLinearized_gx₀,
        LinearizedSlowFast.toSlowFastSystem_toLinearized_frds₀]
    have hhy := L.hy₀_gyInv_gx₀_frds₀
    obtain ⟨_, hTm, hTp, _⟩ := example1Linearized_levels
    have hal := example1Linearized_alphaRd
    rw [hTp, hTm, hal] at hhy
    have hne0 : L.hy₀ (L.gyInv (L.gx₀ L.frds₀)) ≠ 0 := by linarith
    intro h0
    rw [← hvL, h0, map_zero] at hne0
    exact hne0 rfl
  let y₀ : ℝ := L.yslPlus
  have hy₀_ge : L.TPlus ≤ L.hy₀ y₀ := by rw [← L.SPlus_def]; exact L.TPlus_lt_SPlus.le
  obtain ⟨x₀, hx₀⟩ := L.exists_switchFun_eq_zero y₀
  obtain ⟨x_t, y_t, ⟨traj_trunc⟩⟩ := L.nonSlidingTruncatedTraj_exists hL_rep hx₀ hy₀_ge
  let y₀_old : ℝ := L.fromMovingFast x₀ y₀
  let ρ_x : ℝ := ‖x₀‖ + 1
  let ρ_y : ℝ := ‖y₀_old‖ + 1
  have hρx : 0 < ρ_x := by positivity
  have hρy : 0 < ρ_y := by positivity
  have hS_U : S.U = univ := rfl
  have hS_g_yc : ∀ x : EuclideanSpace ℝ (Fin 2), S.g x (S.yc x) 0 = 0 := fun x ↦ by simp [S]
  have hS_yc_cd : ContDiff ℝ 2 S.yc := by
    change ContDiff ℝ 2 ((-L.gyInv).comp L.gx₀)
    exact ((-L.gyInv).comp L.gx₀).contDiff
  have hS_gy_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun y ↦ S.g x y 0) (S.yc x) = L.gy₀ := fun x ↦ by
    change fderiv ℝ (fun y ↦ L.gx₀ x + L.gy₀ y) (S.yc x) = L.gy₀
    exact fderiv_const_add_clm_snd L.gy₀ (L.gx₀ x) (S.yc x)
  have hS_hurwitz : ∃ c_stab : ℝ, 0 < c_stab ∧ ∀ (x : EuclideanSpace ℝ (Fin 2)) (z : ℂ),
      Polynomial.aeval z
        ((fderiv ℝ (fun y ↦ S.g x y 0) (S.yc x) : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly = 0 →
        z.re < -c_stab := by
    let b := Module.Basis.singleton (Fin 1) ℝ
    have hpoly : ∀ z : ℂ, Polynomial.aeval z (L.gy₀ : ℝ →ₗ[ℝ] ℝ).charpoly =
        z - algebraMap ℝ ℂ (L.gy₀ 1) := by
      intro z
      rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly, Matrix.det_fin_one]
      simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C]
      rw [show LinearMap.toMatrix b b (L.gy₀ : ℝ →ₗ[ℝ] ℝ) 0 0 = L.gy₀ 1 by
        simp [b, LinearMap.toMatrix_apply]]
    have ha_neg : L.gy₀ 1 < 0 := by
      have hre := (ContinuousLinearMap.isHurwitzStable_iff.1 L.gy₀_hurwitz)
        (algebraMap ℝ ℂ (L.gy₀ 1)) (by rw [hpoly, sub_self])
      simpa using hre
    refine ⟨-(L.gy₀ 1) / 2, by linarith, fun x z hz ↦ ?_⟩
    rw [hS_gy_fderiv x, hpoly z, sub_eq_zero] at hz
    rw [hz, Complex.coe_algebraMap, Complex.ofReal_re]; linarith
  have hS_decay : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 ≤ t →
        ‖NormedSpace.exp (t • fderiv ℝ (fun y ↦ S.g x y 0) (S.yc x))‖ ≤
          K * Real.exp (-c * t) := by
    obtain ⟨K, c, hK, hc, hdecay⟩ := L.gy₀_hurwitz.exists_exp_decay
    exact ⟨K, c, hK, hc, fun x t ht ↦ by rw [hS_gy_fderiv x]; exact hdecay t ht⟩
  have hS_sliding : ∀ x : EuclideanSpace ℝ (Fin 2),
      ODE.IsFilippovAttracting
        (fderiv ℝ (fun x' ↦ S.h x' (S.yc x') 0) x).toLinearMap
        (S.fPlus x (S.yc x) 0) (S.fMinus x (S.yc x) 0) := by
    intro x
    have hfun : (fun x' : EuclideanSpace ℝ (Fin 2) ↦ S.h x' (S.yc x') 0) = L.hrdx₀ := by
      ext x'
      simp only [S, LinearizedSlowFast.toSlowFastSystem_h, LinearizedSlowFast.toSlowFastSystem_yc,
        LinearizedSlowFast.hrdx₀_apply, map_neg, sub_eq_add_neg]
    rw [hfun, L.hrdx₀.hasFDerivAt.fderiv, ODE.isFilippovAttracting_iff]
    simp only [S, LinearizedSlowFast.toSlowFastSystem_fPlus,
      LinearizedSlowFast.toSlowFastSystem_fMinus, ContinuousLinearMap.coe_coe]
    exact ⟨L.hrdx₀_fPlus₀_neg, L.hrdx₀_fMinus₀_pos⟩
  have hS_hrdx : S.toLinearized.hrdx₀ ≠ 0 := S.toLinearized.hrdx₀_ne_zero
  obtain ⟨ρ_f, hρf, hbound⟩ := hprinted S hS_rep hS_U hS_g_yc hS_yc_cd hS_hurwitz hS_decay
    hS_sliding hS_hrdx ρ_x ρ_y hρx hρy
  obtain ⟨ρ_f', hρf', hexact⟩ := S.thm_main_approx hS_rep ρ_x ρ_y hρx hρy
  have h2v_pos : 0 < 2 * ‖v‖ := mul_pos zero_lt_two (norm_pos_iff.2 hv_ne)
  let ρ_t : ℝ := (ρ_f + ρ_f' + 1) / (2 * ‖v‖)
  have hρt : 0 < ρ_t := div_pos (by positivity) h2v_pos
  obtain ⟨ε_max₁, hεmax₁, htraj₁⟩ := hbound ρ_t hρt
  obtain ⟨ε_max₂, hεmax₂, htraj₂⟩ := hexact ρ_t hρt
  let ε : ℝ := min ε_max₁ ε_max₂ / 2
  have hε : 0 < ε := half_pos (lt_min hεmax₁ hεmax₂)
  have hε_lt₁ : ε < ε_max₁ := (half_lt_self (lt_min hεmax₁ hεmax₂)).trans_le (min_le_left _ _)
  have hε_lt₂ : ε < ε_max₂ := (half_lt_self (lt_min hεmax₁ hεmax₂)).trans_le (min_le_right _ _)
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ε • x_t (s / ε)
  let y : ℝ → ℝ := fun s ↦ ε • L.fromMovingFast (x_t (s / ε)) (y_t (s / ε))
  have hx0_eq : x 0 = ε • x₀ := by simp [x, zero_div, traj_trunc.init.1]
  have hy0_eq : y 0 = ε • y₀_old := by
    simp [y, y₀_old, zero_div, traj_trunc.init.1, traj_trunc.init.2]
  have hx_norm : ‖x 0 - S.x₀‖ ≤ ε * ρ_x := by
    rw [hx0_eq, show S.x₀ = 0 from L.toSlowFastSystem_x₀, sub_zero, norm_smul,
      Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left (by dsimp [ρ_x]; linarith) hε.le
  have hy_norm : ‖y 0 - S.yc S.x₀‖ ≤ ε * ρ_y := by
    rw [hy0_eq, show S.x₀ = 0 from L.toSlowFastSystem_x₀,
      show S.yc 0 = 0 from L.toSlowFastSystem_yc_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left (by dsimp [ρ_y]; linarith) hε.le
  let traj_full := traj_trunc.toFullTraj hε hρt.le
  obtain ⟨r₁, _, hr₁_bd, hr₁_eq⟩ := htraj₁ ε x y hε hε_lt₁ hx_norm hy_norm traj_full
  obtain ⟨r₂, _, hr₂_bd, hr₂_eq⟩ := htraj₂ ε x y hε hε_lt₂ hx_norm hy_norm traj_full
  have hρt_mem : ρ_t ∈ Icc (0 : ℝ) ρ_t := ⟨hρt.le, le_rfl⟩
  have heq₁ := congrArg Prod.snd (hr₁_eq ρ_t hρt_mem)
  have heq₂ := congrArg Prod.snd (hr₂_eq ρ_t hρt_mem)
  simp only [Prod.snd_add, Prod.smul_snd] at heq₁ heq₂
  have hdiff : (ε * ρ_t) * (2 * v) =
      ε * ((r₂ ρ_t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε).2 -
        (r₁ ρ_t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε).2) := by
    have hsub := congrArg₂ (· - ·) heq₁ heq₂
    rw [sub_self] at hsub
    simp only [smul_eq_mul] at hsub
    dsimp [v]
    linarith
  have hdx_norm : ‖ε⁻¹ • (x 0 - S.x₀)‖ ≤ ρ_x := by
    rw [hx0_eq, show S.x₀ = 0 from L.toSlowFastSystem_x₀, sub_zero, smul_smul,
      inv_mul_cancel₀ hε.ne', one_smul]
    dsimp [ρ_x]; linarith
  have hdy_norm : ‖ε⁻¹ • (y 0 - S.yc S.x₀)‖ ≤ ρ_y := by
    rw [hy0_eq, show S.x₀ = 0 from L.toSlowFastSystem_x₀,
      show S.yc 0 = 0 from L.toSlowFastSystem_yc_zero, sub_zero, smul_smul,
      inv_mul_cancel₀ hε.ne', one_smul]
    dsimp [ρ_y]; linarith
  have hr₁_le : ‖(r₁ ρ_t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε).2‖ ≤ ρ_f :=
    (norm_snd_le _).trans (hr₁_bd ρ_t _ _ ε hdx_norm hdy_norm ⟨hε.le, hε_lt₁.le⟩)
  have hr₂_le : ‖(r₂ ρ_t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε).2‖ ≤ ρ_f' :=
    (norm_snd_le _).trans (hr₂_bd ρ_t _ _ ε hdx_norm hdy_norm ⟨hε.le, hε_lt₂.le⟩)
  have hnorm_eq := congrArg norm hdiff
  simp only [norm_mul, Real.norm_of_nonneg (mul_nonneg hε.le hρt.le),
    Real.norm_of_nonneg hε.le,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hnorm_eq
  have hle_rhs : ε * (ρ_t * (2 * ‖v‖)) ≤ ε * (ρ_f' + ρ_f) := by
    calc
      ε * (ρ_t * (2 * ‖v‖))
          = ε * ρ_t * (2 * ‖v‖) := by ring
      _ = ε * ‖(r₂ ρ_t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε).2 -
            (r₁ ρ_t (ε⁻¹ • (x 0 - S.x₀)) (ε⁻¹ • (y 0 - S.yc S.x₀)) ε).2‖ := hnorm_eq
      _ ≤ ε * (ρ_f' + ρ_f) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add hr₂_le hr₁_le)
  have hcancel : ρ_t * (2 * ‖v‖) ≤ ρ_f' + ρ_f := le_of_mul_le_mul_left hle_rhs hε
  have hprod : ρ_t * (2 * ‖v‖) = ρ_f + ρ_f' + 1 := by
    dsimp [ρ_t]; exact div_mul_cancel₀ _ h2v_pos.ne'
  linarith

end General

end Papers.arxiv_2508_03942
