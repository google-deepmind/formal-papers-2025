module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant A. Joshi, Saviz Mowlavi, Mouhacine
   Benosman, "A Dual Ensemble Kalman Filter Approach to Robust Control of Nonlinear Systems: An
   Application to Partial Differential Equations", arXiv:2508.21684,
   https://arxiv.org/abs/2508.21684v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2508_21684.Helpers

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Counterexamples for Source Discrepancies

Compiling counterexamples for the mathematical discrepancies in
`main.tex` (`arXiv:2508.21684`):

1. `erratum_asymptotic_stability_counterexample`: exhibits a 2D LTI system (`A = !![0, 1; -1, 0]`,
   `B = I₂`, `K̄ = !![0, 0; 0, 1]`, `P̄ = I₂`) where `A - B K̄ = !![0, 1; -1, -1]` is genuinely
   Hurwitz-stable (`trace = -1 < 0`, `det = 1 > 0`), all relaxed standing assumptions hold
   (`0 ≤ ‖d(t, x)‖ < λ(t, x)` for all `(t, x) ∈ [0, ∞) × ℝ²`, `rank B = 2`, and undisturbed
   Lyapunov derivative `≤ 0`), yet an explicit closed-loop trajectory `x(t) = (2 + (t + 1)⁻¹, 0)`
   starting at `x(0) 0 = 3` satisfies `x(t) 0 ≥ 2` for all `t ≥ 0` and `¬ Tendsto x atTop (𝓝 0)`.
2. `erratum_nonlinear_noncoercive_counterexample`: exhibits a `Fin 2` nonlinear control-affine
   system satisfying all standing assumptions of Assumption 4, including
   continuity of the undisturbed Lyapunov derivative and global asymptotic convergence to `0` of
   every undisturbed trajectory, together with an explicit closed-loop trajectory `z(t)` whose
   first coordinate satisfies `z(t) 0 = t + 16` (`¬ Tendsto z atTop (𝓝 0)`) when radial
   unboundedness of `V` is absent.
3. `erratum_alg2_sign_counterexample`: exhibits a 1D LTI system (`A = 0, B = 1, Q = 1, R = 1,
   P_N = 1, x = 1`) where the literal Algorithm 2 formula outputs `+1`, whereas the true
   Hamiltonian minimizer `ū^{(N)} = -R⁻¹ Bᵀ P_N x` is `-1` and strictly decreases the Hamiltonian.
4. `erratum_wide_pseudoinverse_counterexample`: exhibits a `1 × 2` full-row-rank input matrix
   `B = !![1, 0]` (`rank B = 1 = n < m = 2`) where `Bᵀ * B` has determinant `0` (so `(Bᵀ * B)⁻¹`
   is singular), while `B * B.pinv = 1`.
5. `erratum_undisturbed_lyapunov_sign_witness`: verifies on `A = 0, B = 1, K̄ = 1, P̄ = 1, x = 1`
   that `(P̄ *ᵥ x) ⬝ᵥ ((A - B * K̄) *ᵥ x) = -1 < 0`, whereas the negated expression equals `+1 > 0`.
6. `erratum_dre_terminal_weight_counterexample`: exhibits a 1D finite-horizon LQR setup (`T = 1`,
   `A = 0, B = 1, C = 1, R = 1, G = 1`) where solving the DRE `-P' = 1 - P²` with literal
   `P(1) = G = 1` gives `P(t) = 1` and feedback `u₁(t) = -e⁻ᵗ`, whereas `u₂(t) = -3/4` achieves
   strictly lower cost `9/16 < 1/2 + e⁻²/2`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_21684

section PrivateHelpers

private lemma euclidNorm_fin2_fst {a : ℝ} (ha : 0 ≤ a) :
    euclidNorm (![a, 0] : Fin 2 → ℝ) = a := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq ha]

private lemma not_tendsto_zero_of_coord_ge {k : Type*} (i : k) {x : ℝ → k → ℝ} {c : ℝ}
    (hc : 0 < c) (hge : ∀ t : ℝ, 0 ≤ t → c ≤ x t i) :
    ¬ Tendsto x atTop (𝓝 0) := by
  intro htend
  have hcoord : Tendsto (fun t ↦ x t i) atTop (𝓝 0) :=
    (continuous_apply i).continuousAt.tendsto.comp htend
  rw [Metric.tendsto_atTop] at hcoord
  obtain ⟨T, hT⟩ := hcoord c hc
  have ht0 : 0 ≤ max 0 T := le_max_left 0 T
  have h1 : c ≤ x (max 0 T) i := hge (max 0 T) ht0
  have h2 : dist (x (max 0 T) i) 0 < c := hT (max 0 T) (le_max_right 0 T)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans hc.le h1)] at h2
  linarith

private lemma nonlinear_undisturbed_tendsto_zero
    (sys : ControlAffineSystem (Fin 2) (Fin 2))
    (ha : sys.a = fun p ↦ ![-p 0 / (1 + p 0 ^ 2) ^ 2, -p 1 ^ 3])
    (hb : sys.b = fun _ ↦ 1)
    (ubar : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hubar : ubar = fun _ ↦ 0)
    (y : ℝ → (Fin 2 → ℝ))
    (hy : IsUndisturbedTrajectory sys ubar y) :
    Tendsto y atTop (𝓝 0) := by
  rw [isUndisturbedTrajectory_iff] at hy
  let u : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (y t 0 ^ 2 + y t 1 ^ 2)
  let du : ℝ → ℝ := fun t ↦ -(y t 0 ^ 2 / (1 + y t 0 ^ 2) ^ 2) - y t 1 ^ 4
  have hu_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt u (du t) t := by
    intro t ht
    have hyt := hy t ht
    rw [ha, hb, hubar] at hyt
    simp only [Matrix.mulVec_zero, add_zero] at hyt
    have hy0 : HasDerivAt (fun τ ↦ y τ 0) (-(y t 0) / (1 + (y t 0) ^ 2) ^ 2) t := by
      simpa using hasDerivAt_pi.mp hyt 0
    have hy1 : HasDerivAt (fun τ ↦ y τ 1) (-(y t 1) ^ 3) t := by
      simpa using hasDerivAt_pi.mp hyt 1
    refine (((hy0.pow 2).add (hy1.pow 2)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only [du]
    ring
  have hdu_nonpos : ∀ t : ℝ, du t ≤ 0 := by
    intro t
    dsimp only [du]
    have h1 : 0 ≤ y t 0 ^ 2 / (1 + y t 0 ^ 2) ^ 2 := by positivity
    have h2 : 0 ≤ y t 1 ^ 4 := by positivity
    linarith
  have hu_anti : AntitoneOn u (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hu_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hu_deriv t (interior_subset ht)).deriv]
        exact hdu_nonpos t)
  have hu_nonneg : ∀ t : ℝ, 0 ≤ u t := fun t ↦ by
    dsimp only [u]
    positivity
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let c : ℝ := min (ε / (1 + 2 * u 0) ^ 2) (ε ^ 2)
    have hc_pos : 0 < c := by
      dsimp only [c]
      positivity
    refine ⟨max 0 (u 0 / c + 1), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left 0 _) ht
    have ht_gt : u 0 / c < t := by linarith [le_max_right 0 (u 0 / c + 1)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg t)]
    by_contra hnot
    push Not at hnot
    have hall : ∀ s ∈ Set.Icc (0 : ℝ) t, ε ≤ u s := fun s hs ↦
      le_trans hnot (hu_anti hs.1 (le_trans hs.1 hs.2) hs.2)
    let g : ℝ → ℝ := fun s ↦ u s + c * s
    have hg_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt g (du s + c) s := fun s hs ↦ by
      simpa [g, mul_one] using (hu_deriv s hs).fun_add ((hasDerivAt_id s).const_mul c)
    have hg_anti : AntitoneOn g (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs ↦ (hg_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦
          (hg_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      have hsIcc : s ∈ Set.Icc (0 : ℝ) t := interior_subset hs
      rw [(hg_deriv s hsIcc.1).deriv]
      have hus_ge : ε ≤ u s := hall s hsIcc
      have hus_le : u s ≤ u 0 := hu_anti self_mem_Ici hsIcc.1 hsIcc.1
      have hy0_bound : (y s 0) ^ 2 ≤ 2 * u 0 := by
        have hsum : (y s 0) ^ 2 + (y s 1) ^ 2 = 2 * u s := by
          dsimp only [u]
          ring
        nlinarith [sq_nonneg (y s 1)]
      have hcomp : ε ≤ (y s 0) ^ 2 ∨ ε ≤ (y s 1) ^ 2 := by
        by_contra hlt
        push Not at hlt
        have hsum : 2 * u s = (y s 0) ^ 2 + (y s 1) ^ 2 := by
          dsimp only [u]
          ring
        linarith
      rcases hcomp with h0 | h1
      · have hden_pos : 0 < (1 + (y s 0) ^ 2) ^ 2 := by positivity
        have hden_le : (1 + (y s 0) ^ 2) ^ 2 ≤ (1 + 2 * u 0) ^ 2 := by
          have hbase : 1 + (y s 0) ^ 2 ≤ 1 + 2 * u 0 := by linarith
          have hbase_nonneg : 0 ≤ 1 + (y s 0) ^ 2 := by positivity
          nlinarith
        have hfrac : ε / (1 + 2 * u 0) ^ 2 ≤ (y s 0) ^ 2 / (1 + (y s 0) ^ 2) ^ 2 := by
          have hdiv1 : ε / (1 + 2 * u 0) ^ 2 ≤ ε / (1 + (y s 0) ^ 2) ^ 2 :=
            div_le_div_of_nonneg_left hε.le hden_pos hden_le
          have hdiv2 : ε / (1 + (y s 0) ^ 2) ^ 2 ≤ (y s 0) ^ 2 / (1 + (y s 0) ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right h0 hden_pos.le
          linarith
        have hc_le : c ≤ ε / (1 + 2 * u 0) ^ 2 := min_le_left _ _
        have h4_nonneg : 0 ≤ (y s 1) ^ 4 := by positivity
        dsimp only [du]
        linarith
      · have hpow4 : ε ^ 2 ≤ (y s 1) ^ 4 := by
          have hsq4 : (y s 1) ^ 4 = ((y s 1) ^ 2) ^ 2 := by ring
          rw [hsq4]
          nlinarith
        have hc_le : c ≤ ε ^ 2 := min_le_right _ _
        have hfrac_nonneg : 0 ≤ (y s 0) ^ 2 / (1 + (y s 0) ^ 2) ^ 2 := by positivity
        dsimp only [du]
        linarith
    have hgt := hg_anti (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
    dsimp only [g] at hgt
    have hct : u 0 < c * t := (div_lt_iff₀' hc_pos).mp ht_gt
    linarith [hu_nonneg t]
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop]
  intro r hr
  rw [Metric.tendsto_atTop] at hu_tend
  obtain ⟨T, hT⟩ := hu_tend (r ^ 2 / 2) (by positivity)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hut : u t < r ^ 2 / 2 := by
    have hdist := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg t)] at hdist
    exact hdist
  have hsum : (y t 0) ^ 2 + (y t 1) ^ 2 = 2 * u t := by
    dsimp only [u]
    ring
  have hyi_sq : (y t i) ^ 2 < r ^ 2 := by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      nlinarith [sq_nonneg (y t 1)]
    · simp only [Fin.mk_one, Fin.isValue]
      nlinarith [sq_nonneg (y t 0)]
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hyi_sq hr.le)

end PrivateHelpers

/-! ### 1. Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

/-- **Erratum 1 counterexample (`main.tex:213, 259-276`)**:
For the 2D LTI system with `A = !![0, 1; -1, 0]`, `B = I₂`, nominal stabilizing gain
`K̄ = !![0, 0; 0, 1]`, Lyapunov matrix `P̄ = I₂`, `λ(t, x) = 10 (t + 1)²`, and disturbance
`d(t, x) = (10 (t + 1)² - (t + 1)⁻², 2 + (t + 1)⁻¹)`:
1. The undisturbed closed-loop matrix `A - B K̄ = !![0, 1; -1, -1]` is strictly Hurwitz-stable
   (`trace = -1 < 0`, `det = 1 > 0`).
2. Every hypothesis of Assumption 2 holds (`0 ≤ ‖d(t, x)‖ < λ(t, x)` for all
   `(t, x) ∈ [0, ∞) × ℝ²` and `rank B = 2`), and `(P̄ *ᵥ z) ⬝ᵥ ((A - B * K̄) *ᵥ z) ≤ 0`.
3. Yet there exists a smooth closed-loop trajectory `x(t) = (2 + (t + 1)⁻¹, 0)` with `x(0) 0 = 3`
   and `x(t) 0 ≥ 2` for all `t ≥ 0`, refuting `Tendsto x atTop (𝓝 0)` without a uniform margin. -/
theorem erratum_asymptotic_stability_counterexample :
    ∃ (sys : LTISystem (Fin 2) (Fin 2)) (lam : ℝ → (Fin 2 → ℝ) → ℝ)
      (P Kbar : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ → (Fin 2 → ℝ)),
      (sys.A - sys.B * Kbar).IsHurwitzStable ∧
      IsLinearRobustAssumptions sys lam ∧
      P.PosDef ∧
      (∀ z : Fin 2 → ℝ, (P *ᵥ z) ⬝ᵥ ((sys.A - sys.B * Kbar) *ᵥ z) ≤ 0) ∧
      IsControlAffineTrajectory sys.toControlAffine
        (fun t z ↦ -(Kbar *ᵥ z) + linearRobustTerm sys.B P lam t z) x ∧
      x 0 0 = 3 ∧
      (∀ t : ℝ, 0 ≤ t → 2 ≤ x t 0) ∧
      ¬ Tendsto x atTop (𝓝 0) := by
  let sys' : LTISystem (Fin 2) (Fin 2) :=
    { A := !![0, 1; -1, 0]
      B := 1
      d := fun t _ ↦ ![10 * (t + 1) ^ 2 - ((t + 1) ^ 2)⁻¹, 2 + (t + 1)⁻¹] }
  let lam : ℝ → (Fin 2 → ℝ) → ℝ := fun t _ ↦ 10 * (t + 1) ^ 2
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Kbar : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦ ![2 + (t + 1)⁻¹, 0]
  have hx_ge : ∀ t : ℝ, 0 ≤ t → 2 ≤ x t 0 := by
    intro t ht
    have ht1_pos : 0 < t + 1 := by linarith
    have hinv_nonneg : 0 ≤ (t + 1)⁻¹ := inv_nonneg.mpr ht1_pos.le
    simp only [x, Matrix.cons_val_zero]
    linarith
  refine ⟨sys', lam, P, Kbar, x, ?_, ?_, Matrix.PosDef.one, ?_, ?_, ?_, hx_ge,
    not_tendsto_zero_of_coord_ge (0 : Fin 2) (by norm_num) hx_ge⟩
  · rw [Matrix.isHurwitzStable_fin_two_iff]
    simp only [sys', Kbar, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply,
      Matrix.one_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · refine ⟨?_, fun t ht z ↦ ?_⟩
    · rw [Matrix.rank_one, Fintype.card_fin]
    · refine ⟨euclidNorm_nonneg _, ?_⟩
      set u : ℝ := t + 1
      have hu1 : 1 ≤ u := by dsimp only [u]; linarith
      have hu_pos : 0 < u := by linarith
      have hlam_pos : 0 < lam t z := by dsimp only [lam]; positivity
      have hsq : euclidNorm (sys'.d t z) ^ 2 < lam t z ^ 2 := by
        rw [euclidNorm_sq]
        simp only [sys', lam, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, ← pow_two]
        change (10 * u ^ 2 - (u ^ 2)⁻¹) ^ 2 + (2 + u⁻¹) ^ 2 < (10 * u ^ 2) ^ 2
        have h1 : (10 * u ^ 2 - (u ^ 2)⁻¹) ^ 2 = (10 * u ^ 2) ^ 2 - 20 + ((u ^ 2)⁻¹) ^ 2 := by
          field_simp [hu_pos.ne']
          ring
        have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
        have hinv_le : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
        have hinv2_le : (u ^ 2)⁻¹ ≤ 1 := by
          rw [← inv_pow]
          nlinarith
        have hinv2_sq : ((u ^ 2)⁻¹) ^ 2 ≤ 1 := by
          have hinv2_nonneg : 0 ≤ (u ^ 2)⁻¹ := by positivity
          nlinarith
        have hterm2_sq : (2 + u⁻¹) ^ 2 ≤ 9 := by nlinarith
        linarith
      nlinarith [euclidNorm_nonneg (sys'.d t z)]
  · intro z
    have hid : (P *ᵥ z) ⬝ᵥ ((sys'.A - sys'.B * Kbar) *ᵥ z) = -(z 1 ^ 2) := by
      simp [sys', P, Kbar, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
      ring
    rw [hid]
    exact neg_nonpos.mpr (sq_nonneg (z 1))
  · rw [isControlAffineTrajectory_iff]
    intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith
    have ht1_pos : 0 < t + 1 := by linarith
    have hxt0_pos : 0 < x t 0 := by
      simp only [x, Matrix.cons_val_zero]
      positivity
    have hdx : HasDerivAt x ![-((t + 1) ^ 2)⁻¹, 0] t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · have hinv := (((hasDerivAt_id t).add_const (1 : ℝ)).inv ht1).const_add (2 : ℝ)
        refine hinv.congr_deriv ?_
        dsimp
        ring
      · exact hasDerivAt_const t (0 : ℝ)
    refine hdx.congr_deriv ?_
    have hPx_eq : P *ᵥ x t = ![2 + (t + 1)⁻¹, 0] := by
      ext i
      fin_cases i <;> simp [P, x]
    have hPx_ne : P *ᵥ x t ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp only [hPx_eq, Matrix.cons_val_zero, Pi.zero_apply] at h00
      have hinv_pos : 0 < (t + 1)⁻¹ := inv_pos.mpr ht1_pos
      linarith
    have hnorm_Px : euclidNorm (P *ᵥ x t) = 2 + (t + 1)⁻¹ := by
      rw [hPx_eq]
      exact euclidNorm_fin2_fst hxt0_pos.le
    have hud_eq : linearRobustTerm sys'.B P lam t (x t) = ![-10 * (t + 1) ^ 2, 0] := by
      rw [linearRobustTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hPx_ne),
        hnorm_Px, hPx_eq]
      ext i
      fin_cases i
      · simp only [sys', lam, Matrix.pinv_one, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
        change -(10 * (t + 1) ^ 2 / (2 + (t + 1)⁻¹)) * (2 + (t + 1)⁻¹) = -10 * (t + 1) ^ 2
        have hne : 2 + (t + 1)⁻¹ ≠ 0 := hxt0_pos.ne'
        field_simp [hne]
      · simp [sys', Matrix.pinv_one, Matrix.one_mulVec]
    ext i
    fin_cases i
    · simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
        LTISystem.toControlAffine_d, hud_eq, Pi.add_apply, Pi.neg_apply, sys', Kbar, x,
        Matrix.one_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change -((t + 1) ^ 2)⁻¹ =
        (0 * (2 + (t + 1)⁻¹) + 1 * 0) + (-(0 * (2 + (t + 1)⁻¹) + 0 * 0) + -10 * (t + 1) ^ 2) +
          (10 * (t + 1) ^ 2 - ((t + 1) ^ 2)⁻¹)
      ring
    · simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
        LTISystem.toControlAffine_d, hud_eq, Pi.add_apply, Pi.neg_apply, sys', Kbar, x,
        Matrix.one_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (0 : ℝ) =
        (-1 * (2 + (t + 1)⁻¹) + 0 * 0) + (-(0 * (2 + (t + 1)⁻¹) + 1 * 0) + 0) + (2 + (t + 1)⁻¹)
      ring
  · norm_num [x]

/-- **Erratum 1 nonlinear counterexample (Assumption 4, `main.tex:401-456`)**:
On `Fin 2` with bounded non-coercive Lyapunov function `V(p) = (1/2) p₀²/(1 + p₀²) + (1/2) p₁²`,
drift `a(p) = (-p₀/(1 + p₀²)², -p₁³)`, `b(p) = I₂`, nominal `ū = 0`, and `λ(t, _) = 30 (t + 16)²`,
all standing hypotheses of Assumption 4 (`IsNonlinearRobustAssumptions`), continuity of the
undisturbed Lyapunov derivative, and global asymptotic convergence `Tendsto y atTop (𝓝 0)` of
every undisturbed trajectory hold — yet an explicit closed-loop trajectory
`z(t) = (t + 16, 2 / (t + 16))` escapes to infinity (`z(t) 0 = t + 16`, `¬ Tendsto z atTop (𝓝 0)`).
-/
theorem erratum_nonlinear_noncoercive_counterexample :
    ∃ (sys : ControlAffineSystem (Fin 2) (Fin 2)) (ubar : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (V : (Fin 2 → ℝ) → ℝ) (gradV : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (lam : ℝ → (Fin 2 → ℝ) → ℝ) (z : ℝ → (Fin 2 → ℝ)),
      IsNonlinearRobustAssumptions sys ubar V gradV lam ∧
      Continuous (fun p ↦ gradV p ⬝ᵥ (sys.a p + sys.b p *ᵥ ubar p)) ∧
      (∀ y : ℝ → (Fin 2 → ℝ), IsUndisturbedTrajectory sys ubar y → Tendsto y atTop (𝓝 0)) ∧
      IsControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) z ∧
      (∀ t : ℝ, 0 ≤ t → z t 0 = t + 16) ∧
      ¬ Tendsto z atTop (𝓝 0) := by
  let V : (Fin 2 → ℝ) → ℝ := fun p ↦
    (1 / 2 : ℝ) * (p 0 ^ 2 / (1 + p 0 ^ 2)) + (1 / 2 : ℝ) * p 1 ^ 2
  let gradV : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p ↦ ![p 0 / (1 + p 0 ^ 2) ^ 2, p 1]
  let a : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p ↦ ![-p 0 / (1 + p 0 ^ 2) ^ 2, -p 1 ^ 3]
  let ubar : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let z : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t + 16, 2 * (t + 16)⁻¹]
  let lam : ℝ → (Fin 2 → ℝ) → ℝ := fun t _ ↦ 30 * (t + 16) ^ 2
  let d : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t _ ↦
    let dz : Fin 2 → ℝ := ![1, -2 * ((t + 16) ^ 2)⁻¹]
    let g := gradV (z t)
    dz - a (z t) + (lam t 0 / euclidNorm g) • g
  let sys : ControlAffineSystem (Fin 2) (Fin 2) :=
    { a := a
      b := fun _ ↦ 1
      d := d }
  have hz_coord : ∀ t : ℝ, 0 ≤ t → z t 0 = t + 16 := fun t _ ↦ by simp [z]
  have hz_ge16 : ∀ t : ℝ, 0 ≤ t → (16 : ℝ) ≤ z t 0 := fun t ht ↦ by
    rw [hz_coord t ht]
    linarith
  refine ⟨sys, ubar, V, gradV, lam, z, ?_, ?_,
    nonlinear_undisturbed_tendsto_zero sys rfl rfl ubar rfl, ?_, hz_coord,
    not_tendsto_zero_of_coord_ge (0 : Fin 2) (by norm_num) hz_ge16⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p
      rw [hasGradientAt_iff_hasFDerivAt]
      let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
      have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) p0
          (WithLp.toLp 2 p) := p0.hasFDerivAt
      have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) p1
          (WithLp.toLp 2 p) := p1.hasFDerivAt
      have hden : 1 + p 0 ^ 2 ≠ 0 := by positivity
      have hg0 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s ^ 2 / (1 + s ^ 2)))
          (p 0 / (1 + p 0 ^ 2) ^ 2) (p 0) := by
        have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * p 0) (p 0) := by
          simpa using (hasDerivAt_pow 2 (p 0))
        have hq := (hs2.div (hs2.const_add (1 : ℝ)) hden).const_mul (1 / 2 : ℝ)
        refine hq.congr_deriv ?_
        field_simp [hden]
        ring
      have hg1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) (p 1) (p 1) := by
        have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * p 1) (p 1) := by
          simpa using (hasDerivAt_pow 2 (p 1))
        refine (hs2.const_mul (1 / 2 : ℝ)).congr_deriv ?_
        ring
      have hf0 := hg0.comp_hasFDerivAt (WithLp.toLp 2 p) hp0
      have hf1 := hg1.comp_hasFDerivAt (WithLp.toLp 2 p) hp1
      refine (hf0.add hf1).congr_fderiv ?_
      ext v
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two, gradV, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_trivial, p0, p1]
      change (p 0 / (1 + p 0 ^ 2) ^ 2) * v.ofLp 0 + p 1 * v.ofLp 1 =
        v.ofLp 0 * (p 0 / (1 + p 0 ^ 2) ^ 2) + v.ofLp 1 * p 1
      ring
    · refine ⟨by simp [V], fun p hp ↦ ?_⟩
      have hne : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hp
        ext i
        fin_cases i <;> simp [h]
      have h0_nonneg : 0 ≤ p 0 ^ 2 / (1 + p 0 ^ 2) := by positivity
      have h1_nonneg : 0 ≤ p 1 ^ 2 := sq_nonneg _
      dsimp only [V]
      rcases hne with h0 | h1
      · have : 0 < p 0 ^ 2 / (1 + p 0 ^ 2) := div_pos (sq_pos_of_ne_zero h0) (by positivity)
        linarith
      · have : 0 < p 1 ^ 2 := sq_pos_of_ne_zero h1
        linarith
    · intro p hp
      have hne : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hp
        ext i
        fin_cases i <;> simp [h]
      dsimp only [sys, gradV, a, ubar]
      simp only [Matrix.mulVec_zero, add_zero, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hden_pos : 0 < (1 + p 0 ^ 2) ^ 4 := by positivity
      have hterm0 : (p 0 / (1 + p 0 ^ 2) ^ 2) * (-p 0 / (1 + p 0 ^ 2) ^ 2) =
          -(p 0 ^ 2 / (1 + p 0 ^ 2) ^ 4) := by field_simp
      have hterm1 : p 1 * -(p 1 ^ 3) = -((p 1 ^ 2) ^ 2) := by ring
      rw [hterm0, hterm1]
      have ht0_nonneg : 0 ≤ p 0 ^ 2 / (1 + p 0 ^ 2) ^ 4 := by positivity
      have ht1_nonneg : 0 ≤ (p 1 ^ 2) ^ 2 := sq_nonneg _
      rcases hne with h0 | h1
      · have : 0 < p 0 ^ 2 / (1 + p 0 ^ 2) ^ 4 := div_pos (sq_pos_of_ne_zero h0) hden_pos
        linarith
      · have : 0 < (p 1 ^ 2) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 2 h1)
        linarith
    · intro _
      dsimp only [sys]
      rw [Matrix.rank_one, Fintype.card_fin]
    · intro t ht p
      set u : ℝ := t + 16
      have hu : 16 ≤ u := by dsimp only [u]; linarith
      have hu_pos : 0 < u := by linarith
      set g : Fin 2 → ℝ := gradV (z t)
      set dz : Fin 2 → ℝ := ![1, -2 * (u ^ 2)⁻¹]
      set w : Fin 2 → ℝ := dz - a (z t)
      set ng : ℝ := euclidNorm g
      have hg1 : g 1 = 2 * u⁻¹ := by simp [g, gradV, z, u]
      have hg0 : g 0 = u / (1 + u ^ 2) ^ 2 := by simp [g, gradV, z, u]
      have hng_sq : ng ^ 2 = g 0 ^ 2 + g 1 ^ 2 := by
        dsimp only [ng]
        rw [euclidNorm_sq]
        simp [dotProduct, Fin.sum_univ_two, pow_two]
      have hng_pos : 0 < ng := by
        have hg1_pos : 0 < g 1 := by rw [hg1]; positivity
        have hsq_pos : 0 < ng ^ 2 := by rw [hng_sq]; positivity
        nlinarith [euclidNorm_nonneg g]
      have hg0_le3 : g 0 ≤ u⁻¹ ^ 3 := by
        rw [hg0]
        have h1 : u ^ 4 ≤ (1 + u ^ 2) ^ 2 := by nlinarith
        have hpos1 : 0 < (1 + u ^ 2) ^ 2 := by positivity
        have h2 : u / (1 + u ^ 2) ^ 2 ≤ u / u ^ 4 :=
          div_le_div_of_nonneg_left hu_pos.le (pow_pos hu_pos 4) h1
        have h3 : u / u ^ 4 = u⁻¹ ^ 3 := by field_simp [hu_pos.ne']
        linarith
      have hg0_le1 : g 0 ≤ u⁻¹ := by
        have hinv_le : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hinv_nonneg : 0 ≤ u⁻¹ := inv_nonneg.mpr hu_pos.le
        have hinv_sq : u⁻¹ ^ 2 ≤ 1 := by nlinarith
        have : u⁻¹ ^ 3 ≤ u⁻¹ := by nlinarith
        linarith
      have hng_le : ng ≤ 3 * u⁻¹ := by
        have hsq : ng ^ 2 ≤ (3 * u⁻¹) ^ 2 := by
          rw [hng_sq, hg1]
          have hg0_nonneg : 0 ≤ g 0 := by rw [hg0]; positivity
          have hg0_sq : g 0 ^ 2 ≤ u⁻¹ ^ 2 := by nlinarith
          nlinarith [inv_nonneg.mpr hu_pos.le]
        nlinarith [euclidNorm_nonneg g, inv_nonneg.mpr hu_pos.le]
      have hw0 : w 0 = 1 + u / (1 + u ^ 2) ^ 2 := by
        simp [w, dz, a, z, u]
        ring
      have hw1 : w 1 = -2 * (u ^ 2)⁻¹ + 8 * u⁻¹ ^ 3 := by
        simp only [w, dz, a, z, u, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      have hw0_pos : 0 ≤ w 0 := by rw [hw0]; positivity
      have hw0_le : w 0 ≤ 2 := by
        rw [hw0]
        have h1 : u / (1 + u ^ 2) ^ 2 ≤ 1 := by
          have : u ≤ (1 + u ^ 2) ^ 2 := by nlinarith
          exact (div_le_one (by positivity)).mpr this
        linarith
      have hw1_sq : w 1 ^ 2 ≤ 1 := by
        rw [hw1]
        have hinv_nonneg : 0 ≤ u⁻¹ := inv_nonneg.mpr hu_pos.le
        have hinv1 : u⁻¹ ≤ 1 / 16 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) hu
        have hinv2_pow : u⁻¹ ^ 2 ≤ 1 / 256 := by nlinarith
        have hinv2 : (u ^ 2)⁻¹ ≤ 1 / 256 := by
          rw [← inv_pow]
          exact hinv2_pow
        have hinv3 : u⁻¹ ^ 3 ≤ 1 / 4096 := by nlinarith
        have habs_le : |(-2 * (u ^ 2)⁻¹ + 8 * u⁻¹ ^ 3)| ≤ 1 := by
          rw [abs_le]
          constructor <;>
            linarith [inv_pos.mpr (sq_pos_of_pos hu_pos), pow_pos (inv_pos.mpr hu_pos) 3]
        nlinarith [sq_abs (-2 * (u ^ 2)⁻¹ + 8 * u⁻¹ ^ 3), abs_nonneg (-2 * (u ^ 2)⁻¹ + 8 * u⁻¹ ^ 3)]
      have hw_sq : w ⬝ᵥ w ≤ 5 := by
        simp only [dotProduct, Fin.sum_univ_two, ← pow_two]
        have hw0_sq : w 0 ^ 2 ≤ 4 := by nlinarith
        linarith
      have hwg : w ⬝ᵥ g ≤ -u⁻¹ ^ 3 := by
        simp only [dotProduct, Fin.sum_univ_two]
        rw [hw0, hw1, hg0, hg1]
        have hcross0 : (1 + u / (1 + u ^ 2) ^ 2) * (u / (1 + u ^ 2) ^ 2) ≤ 2 * u⁻¹ ^ 3 := by
          have hfac : 1 + u / (1 + u ^ 2) ^ 2 ≤ 2 := by
            have : u / (1 + u ^ 2) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
            linarith
          have hg0_nonneg : 0 ≤ u / (1 + u ^ 2) ^ 2 := by positivity
          have hg0_le : u / (1 + u ^ 2) ^ 2 ≤ u⁻¹ ^ 3 := by rw [← hg0]; exact hg0_le3
          nlinarith
        have hcross1 :
            (-2 * (u ^ 2)⁻¹ + 8 * u⁻¹ ^ 3) * (2 * u⁻¹) = -4 * u⁻¹ ^ 3 + 16 * u⁻¹ ^ 4 := by
          field_simp [hu_pos.ne']
          ring
        have hinv4 : 16 * u⁻¹ ^ 4 ≤ u⁻¹ ^ 3 := by
          have : 16 * u⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ hu_pos]; linarith
          have hinv3_nonneg : 0 ≤ u⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hu_pos.le) 3
          nlinarith [show u⁻¹ ^ 4 = u⁻¹ ^ 3 * u⁻¹ by ring]
        linarith
      have hlam : lam t p = 30 * u ^ 2 := rfl
      have hlam_pos : 0 < lam t p := by rw [hlam]; positivity
      have hd_eq : sys.d t p = w + (lam t p / ng) • g := rfl
      have hd_sq : euclidNorm (sys.d t p) ^ 2 < lam t p ^ 2 := by
        rw [euclidNorm_sq, hd_eq]
        have hgg : g ⬝ᵥ g = ng ^ 2 := (euclidNorm_sq g).symm
        have hexp : (w + (lam t p / ng) • g) ⬝ᵥ (w + (lam t p / ng) • g) =
            w ⬝ᵥ w + 2 * (lam t p / ng) * (w ⬝ᵥ g) + lam t p ^ 2 := by
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hgg]
          have hgw : g ⬝ᵥ w = w ⬝ᵥ g := dotProduct_comm g w
          have hdiv_sq : (lam t p / ng) * ((lam t p / ng) * ng ^ 2) = lam t p ^ 2 := by
            field_simp [hng_pos.ne']
          rw [hgw]
          linarith
        rw [hexp]
        have hcoeff_pos : 0 < 2 * (lam t p / ng) :=
          mul_pos (by norm_num) (div_pos hlam_pos hng_pos)
        have hterm_neg : 2 * (lam t p / ng) * (w ⬝ᵥ g) ≤ -20 := by
          have hmul1 : 2 * (lam t p / ng) * (w ⬝ᵥ g) ≤ 2 * (lam t p / ng) * (-u⁻¹ ^ 3) :=
            mul_le_mul_of_nonneg_left hwg hcoeff_pos.le
          have hmul2 : 20 * u ^ 3 ≤ 2 * (lam t p / ng) := by
            rw [hlam, ← mul_div_assoc, le_div_iff₀ hng_pos]
            have h3 : (20 * u ^ 3) * ng ≤ (20 * u ^ 3) * (3 * u⁻¹) :=
              mul_le_mul_of_nonneg_left hng_le (by positivity)
            have h4 : (20 * u ^ 3) * (3 * u⁻¹) = 60 * u ^ 2 := by
              field_simp [hu_pos.ne']
              ring
            linarith
          have hinv3_nonneg : 0 ≤ u⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hu_pos.le) 3
          have hmul3 : 20 * u ^ 3 * u⁻¹ ^ 3 ≤ 2 * (lam t p / ng) * u⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right hmul2 hinv3_nonneg
          have hprod : 20 * u ^ 3 * u⁻¹ ^ 3 = 20 := by field_simp [hu_pos.ne']
          linarith
        linarith
      refine ⟨euclidNorm_nonneg _, ?_⟩
      nlinarith [euclidNorm_nonneg (sys.d t p)]
  · simp only [gradV, sys, a, ubar, Matrix.mulVec_zero, add_zero, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hq : Continuous (fun p : Fin 2 → ℝ ↦ p 0 / (1 + p 0 ^ 2) ^ 2) :=
      (continuous_apply 0).div
        (((continuous_const.add ((continuous_apply 0).pow 2))).pow 2)
        (fun p ↦ by positivity)
    have hcont : Continuous
        (fun p : Fin 2 → ℝ ↦
          (p 0 / (1 + p 0 ^ 2) ^ 2) * -(p 0 / (1 + p 0 ^ 2) ^ 2) + p 1 * -(p 1 ^ 3)) :=
      (hq.mul hq.neg).add ((continuous_apply 1).mul (((continuous_apply 1).pow 3).neg))
    refine hcont.congr fun p ↦ ?_
    ring
  · rw [isControlAffineTrajectory_iff]
    intro t _
    have ht16 : t + 16 ≠ 0 := by linarith
    have hz0 : HasDerivAt (fun τ ↦ z τ 0) 1 t := by
      simpa [z] using ((hasDerivAt_id t).add_const (16 : ℝ))
    have hz1 : HasDerivAt (fun τ ↦ z τ 1) (-2 * ((t + 16) ^ 2)⁻¹) t := by
      have hid : HasDerivAt (fun τ : ℝ ↦ τ + 16) 1 t := (hasDerivAt_id t).add_const 16
      have hinv := (hid.inv ht16).const_mul (2 : ℝ)
      refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
      · simp [z]
      · ring
    have hdz : HasDerivAt z ![1, -2 * ((t + 16) ^ 2)⁻¹] t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact hz0
      · exact hz1
    refine hdz.congr_deriv ?_
    have hg_ne : gradV (z t) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 1
      simp only [gradV, z, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
      have hpos : 0 < 2 * (t + 16)⁻¹ := by positivity
      linarith
    dsimp only [sys, ubar, d]
    rw [nonlinearRobustControl_def, nonlinearRobustTerm_def]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg_ne]
    simp only [Matrix.pinv_one, Matrix.one_mulVec, zero_add]
    dsimp only [lam]
    rw [neg_smul]
    abel

/-- **Erratum 2 counterexample (Algorithm 2, `main.tex:775`)**:
On the 1D LTI system `A = 0, B = 1, Q = 1, R = 1, P_N = 1` at state `x = 1`, the literal formula
printed in Algorithm 2 (`main.tex:775`) returns `u_lit = 1`, whereas the true unique minimizer of
the simulator Hamiltonian `H(1, u) = u + (1/2)(1 + u²)` is `u* = -R⁻¹ Bᵀ P_N x = -1`, with
`H(1, -1) = 0 < 2 = H(1, 1)`. -/
theorem erratum_alg2_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P_N : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let uLit := algHamiltonianMinimizerLiteral (linearSimHamiltonian A B Q R P_N x) R
    let uTrue := algHamiltonianMinimizer (linearSimHamiltonian A B Q R P_N x) R
    uLit 0 = 1 ∧
      uTrue 0 = -1 ∧
      uTrue = -(Matrix.careGain B R P_N *ᵥ x) ∧
      linearSimHamiltonian A B Q R P_N x uTrue = 0 ∧
      linearSimHamiltonian A B Q R P_N x uLit = 2 := by
  intro A B Q R P_N x uLit uTrue
  have huLit_eq : uLit = fun _ ↦ 1 := by
    ext i
    fin_cases i
    simp [uLit, algHamiltonianMinimizerLiteral_apply, linearSimHamiltonian_apply,
      linearSimulator_apply, A, B, Q, R, P_N, x, dotProduct]
    norm_num
  have huTrue_eq : uTrue = fun _ ↦ -1 := by
    ext i
    fin_cases i
    simp [uTrue, algHamiltonianMinimizer_apply, linearSimHamiltonian_apply,
      linearSimulator_apply, A, B, Q, R, P_N, x, dotProduct]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [huLit_eq]
  · simp [huTrue_eq]
  · ext i
    fin_cases i
    rw [huTrue_eq, Matrix.careGain_def]
    simp [B, R, P_N, x]
  · rw [huTrue_eq]
    simp [A, B, Q, R, P_N, x, linearSimHamiltonian_apply, linearSimulator_apply, dotProduct]
    norm_num
  · rw [huLit_eq]
    simp [A, B, Q, R, P_N, x, linearSimHamiltonian_apply, linearSimulator_apply, dotProduct]
    norm_num

/-- **Erratum 3 counterexample (`main.tex:242, 422`)**:
For the `1 × 2` full-row-rank matrix `B = !![1, 0]` (`n = 1, m = 2`), `B.rank = 1` and
`B * B.pinv = 1`, whereas `Bᵀ * B = !![1, 0; 0, 0]` has determinant `0`, so `(Bᵀ * B)⁻¹` is
non-invertible. -/
theorem erratum_wide_pseudoinverse_counterexample :
    let B : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    B.rank = Fintype.card (Fin 1) ∧
      B * B.pinv = 1 ∧
      (Bᵀ * B).det = 0 := by
  intro B
  have hB_rank : B.rank = Fintype.card (Fin 1) := by
    rw [Matrix.rank_eq_card_iff_vecMul_injective]
    intro v₁ v₂ hv
    ext i
    fin_cases i
    have h0 := congrFun hv 0
    simpa [B, Matrix.vecMul, dotProduct] using h0
  refine ⟨hB_rank, mul_pinv_eq_one_of_rank hB_rank, ?_⟩
  simp [B, Matrix.det_fin_two, Matrix.mul_apply]

/-- **Erratum 4 sign witness (`main.tex:213, 267`)**:
For `A = 0, B = 1, K̄ = 1, P̄ = 1, x = 1`, the true undisturbed Lyapunov derivative
`(P̄ *ᵥ x) ⬝ᵥ ((A - B * K̄) *ᵥ x)` equals `-1 < 0`, whereas the negated expression
`-(x ⬝ᵥ (P̄ *ᵥ ((A - B * K̄) *ᵥ x)))` printed in `main.tex:213, 267` equals `+1 > 0`. -/
theorem erratum_undisturbed_lyapunov_sign_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Kbar : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pbar : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    (Pbar *ᵥ x) ⬝ᵥ ((A - B * Kbar) *ᵥ x) = -1 ∧
      -(x ⬝ᵥ (Pbar *ᵥ ((A - B * Kbar) *ᵥ x))) = 1 := by
  intro A B Kbar Pbar x
  dsimp only [A, B, Kbar, Pbar, x]
  simp [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct]

/-- **Erratum 5 counterexample (`main.tex:187, 203`)**:
For `A = 0, B = 1, C = 1, R = 1, G = 1, T = 1`, the differential Riccati equation with literal
terminal condition `P(1) = G = 1` admits constant solution `P(t) = 1`, whose feedback control
`u₁(t) = -e⁻ᵗ` yields `lqrFiniteHorizonCost = 1/2 + e⁻²/2`. Meanwhile the constant control
`u₂(t) = -3/4` achieves strictly lower cost `9/16 < 1/2 + e⁻²/2`, matching the missing factor
of `2` between the terminal term `x(T)ᵀ G x(T)` (`main.tex:187`) and `P(T) = G` (`main.tex:203`). -/
theorem erratum_dre_terminal_weight_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let x₁ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-t)
    let u₁ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ -Real.exp (-t)
    let x₂ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ 1 - (3 / 4 : ℝ) * t
    let u₂ : ℝ → (Fin 1 → ℝ) := fun _ _ ↦ -(3 / 4 : ℝ)
    IsLQROptimalControlSetup A B C R G ∧
    IsDifferentialRiccatiSolution A B (Cᵀ * C) R G 1 P ∧
    x₁ 0 = x₂ 0 ∧
    (∀ t : ℝ, HasDerivAt x₁ (A *ᵥ x₁ t + B *ᵥ u₁ t) t) ∧
    (∀ t : ℝ, u₁ t = -(Matrix.careGain B R (P t) *ᵥ x₁ t)) ∧
    (∀ t : ℝ, HasDerivAt x₂ (A *ᵥ x₂ t + B *ᵥ u₂ t) t) ∧
    lqrFiniteHorizonCost C R G 1 x₂ u₂ < lqrFiniteHorizonCost C R G 1 x₁ u₁ := by
  intro A B C R G P x₁ u₁ x₂ u₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, Matrix.PosDef.one, Matrix.PosDef.one⟩
    · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin, eq_top_iff]
      intro x _
      simpa [B] using Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := A) (B := B)
        (k := 0) (N := 1) (by omega) x
    · rw [Matrix.isObservable_iff_unobservableSubmoduleUpTo_card, Fintype.card_fin, eq_bot_iff]
      intro x hx
      rw [Matrix.mem_unobservableSubmoduleUpTo_iff] at hx
      simpa [C] using hx 0 (by omega)
  · rw [isDifferentialRiccatiSolution_iff]
    refine ⟨fun t _ ↦ ⟨Matrix.isSymm_one, ?_⟩, rfl⟩
    have hres : -Matrix.careResidual A B R⁻¹ (Cᵀ * C) (P t) = 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [A, B, C, R, P, Matrix.careResidual_def]
    rw [hres]
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_const t ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
  · ext i; simp [x₁, x₂]
  · intro t
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp)
    simpa [x₁, u₁, A, B] using hd
  · intro t
    ext i
    simp [u₁, x₁, B, R, P, Matrix.careGain_def]
  · intro t
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    have hlin : HasDerivAt (fun τ : ℝ ↦ 1 - (3 / 4 : ℝ) * τ) (-(3 / 4 : ℝ)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ -(3 / 4 : ℝ) * τ + 1) (-(3 / 4 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-(3 / 4 : ℝ))).add_const (1 : ℝ)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
      dsimp only
      ring
    simpa [x₂, u₂, A, B] using hlin
  · have hJ₂ : lqrFiniteHorizonCost C R G 1 x₂ u₂ = (9 / 16 : ℝ) := by
      rw [lqrFiniteHorizonCost_def]
      have hterm : x₂ 1 ⬝ᵥ (G *ᵥ x₂ 1) = (1 / 16 : ℝ) := by
        simp [x₂, G, dotProduct]
        norm_num
      have hrun_eq : (fun t : ℝ ↦ lqrRunningCost C R (x₂ t) (u₂ t)) =
          fun t : ℝ ↦ (1 - (3 / 4 : ℝ) * t) ^ 2 + (9 / 16 : ℝ) := by
        ext t
        rw [lqrRunningCost_apply, euclidNorm_sq]
        simp [C, R, x₂, u₂, dotProduct]
        ring
      have hint : ∫ t in (0 : ℝ)..1, ((1 - (3 / 4 : ℝ) * t) ^ 2 + (9 / 16 : ℝ)) = 1 := by
        let F : ℝ → ℝ := fun t ↦ -(4 / 9 : ℝ) * (1 - (3 / 4 : ℝ) * t) ^ 3 + (9 / 16 : ℝ) * t
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt F ((1 - (3 / 4 : ℝ) * t) ^ 2 + (9 / 16 : ℝ)) t := by
          intro t _
          have hlin : HasDerivAt (fun τ : ℝ ↦ 1 - (3 / 4 : ℝ) * τ) (-(3 / 4 : ℝ)) t := by
            have h1 : HasDerivAt (fun τ : ℝ ↦ -(3 / 4 : ℝ) * τ + 1) (-(3 / 4 : ℝ)) t := by
              simpa using ((hasDerivAt_id t).const_mul (-(3 / 4 : ℝ))).add_const (1 : ℝ)
            refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
            dsimp only
            ring
          have hpow := (hlin.pow 3).const_mul (-(4 / 9 : ℝ))
          have ht9 := (hasDerivAt_id t).const_mul (9 / 16 : ℝ)
          refine (hpow.add ht9).congr_deriv ?_
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
        rw [hftc]
        norm_num [F]
      rw [hterm, hrun_eq, hint]
      norm_num
    have hJ₁ : lqrFiniteHorizonCost C R G 1 x₁ u₁ =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-2) := by
      rw [lqrFiniteHorizonCost_def]
      have hterm : x₁ 1 ⬝ᵥ (G *ᵥ x₁ 1) = Real.exp (-2) := by
        simp only [x₁, G, Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton]
        rw [← Real.exp_add]
        ring_nf
      have hrun_eq : (fun t : ℝ ↦ lqrRunningCost C R (x₁ t) (u₁ t)) =
          fun t : ℝ ↦ 2 * Real.exp (-2 * t) := by
        ext t
        rw [lqrRunningCost_apply, euclidNorm_sq]
        simp only [C, R, x₁, u₁, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
          Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
        rw [neg_mul_neg, ← Real.exp_add]
        ring_nf
      have hint : ∫ t in (0 : ℝ)..1, 2 * Real.exp (-2 * t) = 1 - Real.exp (-2) := by
        let F : ℝ → ℝ := fun t ↦ -Real.exp (-2 * t)
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (2 * Real.exp (-2 * t)) t := by
          intro t _
          have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * τ) (-2) t := by
            simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
          refine (h1.exp.neg).congr_deriv ?_
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
        rw [hftc]
        simp [F]
        ring
      rw [hterm, hrun_eq, hint]
      ring
    have hexp_lt : Real.exp 2 < 8 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    have hexp_neg : (1 / 8 : ℝ) < Real.exp (-2) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos 2) hexp_lt
    linarith

end ErrataCounterexamples

end Papers.arxiv_2508_21684
