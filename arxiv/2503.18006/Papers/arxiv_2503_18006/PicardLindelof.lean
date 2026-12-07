module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   "On classical solutions in the stabilization problem for nonholonomic control systems with
   time-varying feedback laws", arXiv:2503.18006 (v2), https://arxiv.org/abs/2503.18006, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312233. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18006.Stabilization
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.Gronwall.Interior
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Picard–Lindelöf Existence of Classical Solutions for Oscillatory Closed-Loop Systems

Proves local and global Picard–Lindelöf existence of classical solutions
(`Papers.arxiv_2503_18006.IsClassicalSolutionOn`) for the nonautonomous oscillatory closed-loop
system `(2.5)`:

* `Papers.arxiv_2503_18006.exists_local_classicalSolution_closedLoop`: for any `C¹` closed-loop
  vector fields `g_0, g_k^I` vanishing at `0` on `D ⊇ Metric.closedBall 0 R` (`R > 0`) and any
  `ε > 0`, `0 ≤ τ ≤ ε`, there exist `δ > 0` and `C ≥ 1` such that every `x⁰ ∈ Metric.ball 0 δ`
  admits a classical solution `x` in `Metric.ball 0 R` on `[0, τ]` with `x 0 = x⁰` and
  `‖x t‖ ≤ C ‖x⁰‖`.
* `Papers.arxiv_2503_18006.exists_global_classicalSolution_closedLoop`: under the hypotheses of
  Theorem 1, there exist `δ > 0` and `ε₂ > 0` such that for every
  `ε ∈ (0, ε₂)` and `x⁰ ∈ Metric.ball 0 δ`, a global classical solution `x` on `[0, +∞)` in `D'`
  exists with `x 0 = x⁰` and converges to `0` as `t → +∞`.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology NNReal

namespace Papers.arxiv_2503_18006

/-! ### 1. Globally Lipschitz Radial Retraction onto `Metric.closedBall 0 R` -/

private def radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  (R / max R ‖x‖) • x

private lemma radialRetract_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ Metric.closedBall (0 : E) R) :
    radialRetract R x = x := by
  have hx_le : ‖x‖ ≤ R := by simpa using hx
  simp [radialRetract, max_eq_left hx_le, div_self hR.ne']

private lemma radialRetract_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x : E) :
    radialRetract R x ∈ Metric.closedBall (0 : E) R := by
  have hm_pos : 0 < max R ‖x‖ := lt_of_lt_of_le hR (le_max_left _ _)
  have hdiv_nonneg : 0 ≤ R / max R ‖x‖ := div_nonneg hR.le hm_pos.le
  rw [Metric.mem_closedBall, dist_zero_right, radialRetract, norm_smul,
    Real.norm_of_nonneg hdiv_nonneg]
  calc (R / max R ‖x‖) * ‖x‖ = R * (‖x‖ / max R ‖x‖) := by ring
    _ ≤ R * 1 := mul_le_mul_of_nonneg_left
        (div_le_one_of_le₀ (le_max_right _ _) hm_pos.le) hR.le
    _ = R := mul_one R

private lemma norm_radialRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x : E) :
    ‖radialRetract R x‖ ≤ ‖x‖ := by
  have hm_pos : 0 < max R ‖x‖ := lt_of_lt_of_le hR (le_max_left _ _)
  have hdiv_nonneg : 0 ≤ R / max R ‖x‖ := div_nonneg hR.le hm_pos.le
  rw [radialRetract, norm_smul, Real.norm_of_nonneg hdiv_nonneg]
  calc (R / max R ‖x‖) * ‖x‖ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (le_max_left _ _) hm_pos.le) (norm_nonneg x)
    _ = ‖x‖ := one_mul ‖x‖

private lemma abs_max_sub_max_le (R a b : ℝ) :
    |max R a - max R b| ≤ |a - b| := by
  rcases le_total R a with ha | ha <;> rcases le_total R b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma norm_radialRetract_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x y : E) :
    ‖radialRetract R x - radialRetract R y‖ ≤ 2 * ‖x - y‖ := by
  set mx := max R ‖x‖
  set my := max R ‖y‖
  have hmx_pos : 0 < mx := lt_of_lt_of_le hR (le_max_left _ _)
  have hmy_pos : 0 < my := lt_of_lt_of_le hR (le_max_left _ _)
  have hdecomp : radialRetract R x - radialRetract R y =
      (R / my) • (x - y) + ((R * (my - mx)) / (mx * my)) • x := by
    dsimp only [radialRetract, mx, my]
    have hsc : R / max R ‖x‖ - R / max R ‖y‖ =
        (R * (max R ‖y‖ - max R ‖x‖)) / (max R ‖x‖ * max R ‖y‖) := by
      field_simp [hmx_pos.ne', hmy_pos.ne']
    rw [← hsc, sub_smul, smul_sub]
    abel
  have h1 : ‖(R / my) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hmy_pos.le)]
    exact (mul_le_mul_of_nonneg_right
      (div_le_one_of_le₀ (le_max_left _ _) hmy_pos.le) (norm_nonneg _)).trans_eq (one_mul _)
  have hdiff_m : |my - mx| ≤ ‖x - y‖ := by
    calc |my - mx| ≤ |‖y‖ - ‖x‖| := abs_max_sub_max_le R ‖y‖ ‖x‖
      _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
      _ = ‖x - y‖ := norm_sub_rev y x
  have h2 : ‖((R * (my - mx)) / (mx * my)) • x‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hR,
      abs_of_pos (mul_pos hmx_pos hmy_pos)]
    have hrew : (R * |my - mx|) / (mx * my) * ‖x‖ = (R / my) * (‖x‖ / mx) * |my - mx| := by ring
    rw [hrew]
    have hRmy : R / my ≤ 1 := div_le_one_of_le₀ (le_max_left _ _) hmy_pos.le
    have hxmx : ‖x‖ / mx ≤ 1 := div_le_one_of_le₀ (le_max_right _ _) hmx_pos.le
    have hprod_le : (R / my) * (‖x‖ / mx) ≤ 1 :=
      (mul_le_mul hRmy hxmx (div_nonneg (norm_nonneg _) hmx_pos.le) zero_le_one).trans_eq
        (mul_one 1)
    calc (R / my) * (‖x‖ / mx) * |my - mx|
        ≤ 1 * |my - mx| := mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
      _ = |my - mx| := one_mul _
      _ ≤ ‖x - y‖ := hdiff_m
  rw [hdecomp]
  calc ‖(R / my) • (x - y) + ((R * (my - mx)) / (mx * my)) • x‖
      ≤ ‖(R / my) • (x - y)‖ + ‖((R * (my - mx)) / (mx * my)) • x‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h1 h2
    _ = 2 * ‖x - y‖ := by ring

/-! ### 2. Global Truncated Picard–Lindelöf Solution and Grönwall Bound -/

private theorem exists_truncated_global_ode {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {S : Finset (Fin m × Fin m)} (hS_ne : ∀ I ∈ S, I.1 ≠ I.2)
    {κ : Fin m × Fin m → ℕ}
    {g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg0 : ContDiffOn ℝ 1 g0 D)
    (hgI : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 1 (gI I k) D)
    (hg0_zero : g0 0 = 0)
    (hgI_zero : ∀ I ∈ S, ∀ k : Fin m, gI I k 0 = 0)
    {R : ℝ} (hR : 0 < R) (hBR : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ D) :
    ∃ L0 ≥ 0, ∃ Lg ≥ 0,
      ∀ (γ : ℝ) {ε : ℝ} (_hε : 0 < ε) (x0 : EuclideanSpace ℝ (Fin n)),
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x0 ∧
          (∀ t : ℝ,
            HasDerivAt x (closedLoopField S κ g0 gI γ ε (radialRetract R (x t)) t) t) ∧
          (∀ t₀ : ℝ, ∀ τ ∈ Icc 0 ε, ∀ s ∈ Icc 0 τ,
            ‖x (t₀ + s)‖ ≤ ‖x t₀‖ *
              Real.exp (L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε)) := by
  let B_R := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  have hconv : Convex ℝ B_R := convex_closedBall 0 R
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B_R := Metric.mem_closedBall_self hR.le
  obtain ⟨_, hDg0_max⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).image_of_continuousOn
      ((hg0.continuousOn_fderiv_of_isOpen hD le_rfl).mono hBR).norm).bddAbove
  let L0 := max 0 (sSup ((fun y ↦ ‖fderiv ℝ g0 y‖) '' B_R))
  have hL0_nonneg : 0 ≤ L0 := le_max_left _ _
  have hDg0 : ∀ y ∈ B_R, ‖fderiv ℝ g0 y‖ ≤ L0 := fun y hy ↦
    (le_csSup ⟨_, hDg0_max⟩ ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  have hDgI_ex : ∀ I ∈ S, ∀ k : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ B_R, ‖fderiv ℝ (gI I k) y‖ ≤ C := by
    intro I hI k
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).image_of_continuousOn
        (((hgI I hI k).continuousOn_fderiv_of_isOpen hD le_rfl).mono hBR).norm).bddAbove
    exact ⟨max 0 M, le_max_left _ _, fun y hy ↦ (hM ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
  choose L_Ik hL_Ik_nonneg hL_Ik_bound using hDgI_ex
  let Lg := ∑ I ∈ S.attach, ∑ k : Fin m, L_Ik I.1 I.2 k
  have hLg_nonneg : 0 ≤ Lg :=
    Finset.sum_nonneg fun I _ ↦ Finset.sum_nonneg fun k _ ↦ hL_Ik_nonneg I.1 I.2 k
  have hDgI : ∀ I ∈ S, ∀ k : Fin m, ∀ y ∈ B_R, ‖fderiv ℝ (gI I k) y‖ ≤ Lg := by
    intro I hI k y hy
    refine (hL_Ik_bound I hI k y hy).trans ?_
    exact (Finset.single_le_sum (fun k' _ ↦ hL_Ik_nonneg I hI k') (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun I' _ ↦ Finset.sum_nonneg fun k' _ ↦ hL_Ik_nonneg I'.1 I'.2 k')
        (Finset.mem_attach S ⟨I, hI⟩))
  have hg0_lip : ∀ z₁ ∈ B_R, ∀ z₂ ∈ B_R, ‖g0 z₁ - g0 z₂‖ ≤ L0 * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hdiff : ∀ z ∈ B_R, HasFDerivWithinAt g0 (fderiv ℝ g0 z) B_R z := fun z hz ↦
      ((hg0.differentiableOn one_ne_zero z (hBR hz)).differentiableAt
        (hD.mem_nhds (hBR hz))).hasFDerivAt.hasFDerivWithinAt
    exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hDg0 hz₂ hz₁
  have hgI_lip : ∀ I ∈ S, ∀ k : Fin m, ∀ z₁ ∈ B_R, ∀ z₂ ∈ B_R,
      ‖gI I k z₁ - gI I k z₂‖ ≤ Lg * ‖z₁ - z₂‖ := by
    intro I hI k z₁ hz₁ z₂ hz₂
    have hdiff : ∀ z ∈ B_R, HasFDerivWithinAt (gI I k) (fderiv ℝ (gI I k) z) B_R z := fun z hz ↦
      (((hgI I hI k).differentiableOn one_ne_zero z (hBR hz)).differentiableAt
        (hD.mem_nhds (hBR hz))).hasFDerivAt.hasFDerivWithinAt
    exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff (hDgI I hI k) hz₂ hz₁
  refine ⟨L0, hL0_nonneg, Lg, hLg_nonneg, fun γ {ε} hε x0 ↦ ?_⟩
  let K_gron := L0 + |γ| * Lg * oscInputBoundConst S κ / Real.sqrt ε
  have hK_nonneg : 0 ≤ K_gron :=
    add_nonneg hL0_nonneg (div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hLg_nonneg)
      (oscInputBoundConst_nonneg S κ)) (Real.sqrt_nonneg _))
  let F_trunc : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t y ↦ closedLoopField S κ g0 gI γ ε (radialRetract R y) t
  have hF_lip_BR : ∀ t : ℝ, ∀ z₁ ∈ B_R, ∀ z₂ ∈ B_R,
      ‖closedLoopField S κ g0 gI γ ε z₁ t - closedLoopField S κ g0 gI γ ε z₂ t‖ ≤
        K_gron * ‖z₁ - z₂‖ := by
    intro t z₁ hz₁ z₂ hz₂
    have hsub_eq : closedLoopField S κ g0 gI γ ε z₁ t - closedLoopField S κ g0 gI γ ε z₂ t =
        (g0 z₁ - g0 z₂) + γ • ∑ I ∈ S, ∑ k : Fin m,
          oscillatingInput m κ I ε k t • (gI I k z₁ - gI I k z₂) := by
      simp only [closedLoopField_def, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [hsub_eq]
    have hosc_sum :
        ‖∑ I ∈ S, ∑ k : Fin m, oscillatingInput m κ I ε k t • (gI I k z₁ - gI I k z₂)‖ ≤
          (oscInputBoundConst S κ / Real.sqrt ε) * (Lg * ‖z₁ - z₂‖) := by
      calc ‖∑ I ∈ S, ∑ k : Fin m, oscillatingInput m κ I ε k t • (gI I k z₁ - gI I k z₂)‖
          ≤ ∑ I ∈ S, ∑ k : Fin m, |oscillatingInput m κ I ε k t| * (Lg * ‖z₁ - z₂‖) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I hI ↦ (norm_sum_le _ _).trans ?_)
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hgI_lip I hI k z₁ hz₁ z₂ hz₂) (abs_nonneg _)
        _ = (∑ I ∈ S, ∑ k : Fin m, |oscillatingInput m κ I ε k t|) * (Lg * ‖z₁ - z₂‖) := by
            simp only [Finset.sum_mul]
        _ ≤ (oscInputBoundConst S κ / Real.sqrt ε) * (Lg * ‖z₁ - z₂‖) :=
            mul_le_mul_of_nonneg_right (oscillatingInput_sum_bound S hS_ne κ ε t)
              (mul_nonneg hLg_nonneg (norm_nonneg _))
    calc ‖(g0 z₁ - g0 z₂) + γ • ∑ I ∈ S, ∑ k : Fin m,
            oscillatingInput m κ I ε k t • (gI I k z₁ - gI I k z₂)‖
        ≤ ‖g0 z₁ - g0 z₂‖ + |γ| * ‖∑ I ∈ S, ∑ k : Fin m,
            oscillatingInput m κ I ε k t • (gI I k z₁ - gI I k z₂)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ L0 * ‖z₁ - z₂‖ + |γ| * ((oscInputBoundConst S κ / Real.sqrt ε) * (Lg * ‖z₁ - z₂‖)) :=
          add_le_add (hg0_lip z₁ hz₁ z₂ hz₂) (mul_le_mul_of_nonneg_left hosc_sum (abs_nonneg _))
      _ = K_gron * ‖z₁ - z₂‖ := by dsimp only [K_gron]; ring
  have hF_zero : ∀ t : ℝ, closedLoopField S κ g0 gI γ ε 0 t = 0 := by
    intro t
    have hsum0 : (∑ I ∈ S, ∑ k : Fin m, oscillatingInput m κ I ε k t • gI I k 0) = 0 :=
      Finset.sum_eq_zero fun I hI ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hgI_zero I hI k]
    simp [closedLoopField_def, hg0_zero, hsum0]
  have hF_norm_BR : ∀ t : ℝ, ∀ z ∈ B_R,
      ‖closedLoopField S κ g0 gI γ ε z t‖ ≤ K_gron * ‖z‖ := by
    intro t z hz
    simpa [hF_zero t] using hF_lip_BR t z hz 0 h0B
  let K_nn : ℝ≥0 := ⟨2 * K_gron, by positivity⟩
  let L_nn : ℝ≥0 := ⟨K_gron * R, by positivity⟩
  have hF_trunc_lip : ∀ t : ℝ, LipschitzWith K_nn (F_trunc t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖F_trunc t y₁ - F_trunc t y₂‖
        ≤ K_gron * ‖radialRetract R y₁ - radialRetract R y₂‖ :=
          hF_lip_BR t _ (radialRetract_mem_closedBall hR y₁) _ (radialRetract_mem_closedBall hR y₂)
      _ ≤ K_gron * (2 * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left (norm_radialRetract_sub_le hR y₁ y₂) hK_nonneg
      _ = (K_nn : ℝ) * ‖y₁ - y₂‖ := by
          change K_gron * (2 * ‖y₁ - y₂‖) = (2 * K_gron) * ‖y₁ - y₂‖
          ring
  have hF_trunc_cont : ∀ y : EuclideanSpace ℝ (Fin n), Continuous (fun t ↦ F_trunc t y) := by
    intro y
    have hosc_c : ∀ I k, Continuous (oscillatingInput m κ I ε k) := fun I k ↦ by
      rw [funext (oscillatingInput_def m κ I ε k)]
      split_ifs <;> fun_prop
    dsimp only [F_trunc, closedLoopField_def]
    fun_prop
  have hF_trunc_norm_lin : ∀ t : ℝ, ∀ y : EuclideanSpace ℝ (Fin n),
      ‖F_trunc t y‖ ≤ K_gron * ‖y‖ := by
    intro t y
    calc ‖F_trunc t y‖
        ≤ K_gron * ‖radialRetract R y‖ := hF_norm_BR t _ (radialRetract_mem_closedBall hR y)
      _ ≤ K_gron * ‖y‖ := mul_le_mul_of_nonneg_left (norm_radialRetract_le hR y) hK_nonneg
  have hF_trunc_norm_bdd : ∀ t : ℝ, ∀ y : EuclideanSpace ℝ (Fin n),
      ‖F_trunc t y‖ ≤ L_nn := by
    intro t y
    calc ‖F_trunc t y‖
        ≤ K_gron * ‖radialRetract R y‖ := hF_norm_BR t _ (radialRetract_mem_closedBall hR y)
      _ ≤ K_gron * R := by
          refine mul_le_mul_of_nonneg_left ?_ hK_nonneg
          simpa using radialRetract_mem_closedBall hR y
      _ = L_nn := rfl
  have hloc_ex : ∀ N : ℕ, ∃ α : ℝ → EuclideanSpace ℝ (Fin n),
      α 0 = x0 ∧
      ∀ t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1), HasDerivAt α (F_trunc t (α t)) t := by
    intro N
    let T_N : ℝ := (N : ℝ) + 1
    have hT_pos : 0 < T_N := by positivity
    let t₀_N : Icc (-T_N) T_N := ⟨0, by linarith, by linarith⟩
    let a_N : ℝ≥0 := L_nn * ⟨T_N, hT_pos.le⟩
    have hpl : IsPicardLindelof F_trunc t₀_N x0 a_N 0 L_nn K_nn :=
      { lipschitzOnWith := fun t _ ↦ (hF_trunc_lip t).lipschitzOnWith
        continuousOn := fun y _ ↦ (hF_trunc_cont y).continuousOn
        norm_le := fun t _ y _ ↦ hF_trunc_norm_bdd t y
        mul_max_le := by
          change (L_nn : ℝ) * max (T_N - 0) (0 - -T_N) ≤ (L_nn : ℝ) * T_N - 0
          simp only [sub_zero, zero_sub, neg_neg, max_self, le_rfl] }
    obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨α, hα0, fun t ht ↦ ?_⟩
    exact (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  choose α hα0 hαd using hloc_ex
  have huniq : ∀ {M N : ℕ}, M ≤ N →
      EqOn (α M) (α N) (Ioo (-((M : ℝ) + 1)) ((M : ℝ) + 1)) := by
    intro M N hMN
    have hM_le_N : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hMN 1
    have hsub : Ioo (-((M : ℝ) + 1)) ((M : ℝ) + 1) ⊆ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht0 : (0 : ℝ) ∈ Ioo (-((M : ℝ) + 1)) ((M : ℝ) + 1) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) M], by positivity⟩
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ ↦ univ)
      (fun t _ ↦ (hF_trunc_lip t).lipschitzOnWith) ht0
      (fun t ht ↦ ⟨hαd M t ht, trivial⟩)
      (fun t ht ↦ ⟨hαd N t (hsub ht), trivial⟩)
      ((hα0 M).trans (hα0 N).symm)
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ α ⌊|t|⌋₊ t
  have hx0 : x 0 = x0 := by
    dsimp only [x]
    rw [abs_zero, Nat.floor_zero]
    exact hα0 0
  have hx_deriv : ∀ t₁ : ℝ, HasDerivAt x (F_trunc t₁ (x t₁)) t₁ := by
    intro t₁
    let N := ⌊|t₁|⌋₊ + 1
    have ht₁_lt_N : |t₁| < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one |t₁|
    have ht₁_Ioo : t₁ ∈ Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp ht₁_lt_N
    have hev : x =ᶠ[𝓝 t₁] α N := by
      filter_upwards [Ioo_mem_nhds ht₁_Ioo.1 ht₁_Ioo.2] with s hs
      have hs_abs : |s| < (N : ℝ) := abs_lt.mpr hs
      have hfloor_lt : ⌊|s|⌋₊ < N := (Nat.floor_lt (abs_nonneg s)).mpr hs_abs
      have hs_mem : s ∈ Ioo (-((⌊|s|⌋₊ : ℝ) + 1)) ((⌊|s|⌋₊ : ℝ) + 1) :=
        abs_lt.mp (Nat.lt_floor_add_one |s|)
      exact huniq hfloor_lt.le hs_mem
    have ht₁_N1 : t₁ ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) :=
      ⟨by linarith [ht₁_Ioo.1], by linarith [ht₁_Ioo.2]⟩
    have hxt₁ : x t₁ = α N t₁ := hev.eq_of_nhds
    rw [hxt₁]
    exact (hαd N t₁ ht₁_N1).congr_of_eventuallyEq hev
  refine ⟨x, hx0, hx_deriv, fun t₀ τ hτ s hs ↦ ?_⟩
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ x (u + t₀)
  have hy_deriv : ∀ u : ℝ, HasDerivAt y (F_trunc (u + t₀) (y u)) u := fun u ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ r + t₀) 1 u := (hasDerivAt_id u).add_const t₀
    have hcomp := (hx_deriv (u + t₀)).scomp u hd
    rw [one_smul] at hcomp
    exact hcomp
  have hy_cont : ContinuousOn y (Icc 0 τ) :=
    fun u _ ↦ (hy_deriv u).continuousAt.continuousWithinAt
  have hrhs : ∀ u ∈ Ioo 0 τ, ‖F_trunc (u + t₀) (y u)‖ ≤ K_gron * ‖y u‖ + 0 := fun u _ ↦ by
    rw [add_zero]
    exact hF_trunc_norm_lin (u + t₀) (y u)
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (t₀ := 0) ⟨le_rfl, hτ.1⟩ hy_cont (fun u _ ↦ hy_deriv u) le_rfl hrhs s hs
  rw [sub_zero, abs_of_nonneg hs.1] at hgron
  have hgron_le : gronwallBound ‖y 0‖ K_gron 0 s ≤ ‖y 0‖ * Real.exp (K_gron * s) := by
    unfold gronwallBound
    split_ifs with hK0
    · simp [hK0]
    · ring_nf; exact le_rfl
  have hKs_le : K_gron * s ≤ L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε := by
    have h1 : K_gron * s ≤ K_gron * ε :=
      mul_le_mul_of_nonneg_left (hs.2.trans hτ.2) hK_nonneg
    have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have h2 : K_gron * ε = L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε := by
      dsimp only [K_gron]
      calc (L0 + |γ| * Lg * oscInputBoundConst S κ / Real.sqrt ε) * ε
          = L0 * ε + |γ| * Lg * oscInputBoundConst S κ * (ε / Real.sqrt ε) := by ring
        _ = L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε := by
            congr 2
            rw [div_eq_iff hsqrt_ne, Real.mul_self_sqrt hε.le]
    linarith
  have hres := hgron.trans (hgron_le.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKs_le) (norm_nonneg _)))
  dsimp only [y] at hres
  rwa [zero_add, add_comm s t₀] at hres

/-! ### 3. Public Local and Global `IsClassicalSolutionOn` Existence Theorems -/

/-- **Local Picard–Lindelöf classical solution existence for `(2.5)`.**
On any closed ball `Metric.closedBall 0 R ⊆ D` (`R > 0`) where `g_0` and `g_k^I` are `C¹` and
vanish at `0`, for every `γ ∈ ℝ`, `ε > 0`, and `0 ≤ τ ≤ ε`, there exist `δ > 0` (`δ ≤ R`) and
`C_gron ≥ 1` such that every initial state `x⁰ ∈ Metric.ball 0 δ` admits a classical solution `x`
of `(2.5)` in `Metric.ball 0 R` on `[0, τ]` satisfying `x 0 = x⁰` and `‖x t‖ ≤ C_gron ‖x⁰‖`. -/
theorem exists_local_classicalSolution_closedLoop {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {S : Finset (Fin m × Fin m)} (hS_ne : ∀ I ∈ S, I.1 ≠ I.2)
    {κ : Fin m × Fin m → ℕ}
    {g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg0 : ContDiffOn ℝ 1 g0 D)
    (hgI : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 1 (gI I k) D)
    (hg0_zero : g0 0 = 0)
    (hgI_zero : ∀ I ∈ S, ∀ k : Fin m, gI I k 0 = 0)
    {R : ℝ} (hR : 0 < R) (hBR : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ D)
    (γ : ℝ) {ε τ : ℝ} (hε : 0 < ε) (hτ : τ ∈ Icc 0 ε) :
    ∃ δ > 0, δ ≤ R ∧ ∃ C_gron ≥ 1,
      ∀ x0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x0 ∧
          IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (Icc 0 τ) x ∧
          ∀ t ∈ Icc 0 τ, ‖x t‖ ≤ C_gron * ‖x0‖ := by
  obtain ⟨L0, hL0, Lg, hLg, htrunc⟩ :=
    exists_truncated_global_ode hD hS_ne hg0 hgI hg0_zero hgI_zero hR hBR
  let C_gron := Real.exp (L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε)
  have hC_ge_one : 1 ≤ C_gron := Real.one_le_exp (add_nonneg (mul_nonneg hL0 hε.le)
    (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hLg) (oscInputBoundConst_nonneg S κ))
      (Real.sqrt_nonneg _)))
  have hC_pos : 0 < C_gron := lt_of_lt_of_le zero_lt_one hC_ge_one
  let δ := R / (2 * C_gron)
  have hδ_pos : 0 < δ := div_pos hR (by linarith)
  have hδ_le_R : δ ≤ R := by
    dsimp only [δ]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨δ, hδ_pos, hδ_le_R, C_gron, hC_ge_one, fun x0 hx0 ↦ ?_⟩
  obtain ⟨x, hx_init, hx_deriv, hx_gron⟩ := htrunc γ hε x0
  have hx0_norm : ‖x0‖ < δ := by simpa [Metric.mem_ball] using hx0
  have hbound : ∀ t ∈ Icc 0 τ, ‖x t‖ ≤ C_gron * ‖x0‖ := by
    intro t ht
    have h := hx_gron 0 τ hτ t ht
    rw [zero_add, hx_init, mul_comm] at h
    exact h
  have hin_ball : ∀ t ∈ Icc 0 τ, x t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖x t‖ ≤ C_gron * ‖x0‖ := hbound t ht
      _ < C_gron * δ := mul_lt_mul_of_pos_left hx0_norm hC_pos
      _ = R / 2 := by
          dsimp only [δ]
          field_simp [hC_pos.ne']
      _ < R := half_lt_self hR
  refine ⟨x, hx_init, fun t ht ↦ ⟨hin_ball t ht, ?_⟩, hbound⟩
  have hmem_cb : x t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    Metric.ball_subset_closedBall (hin_ball t ht)
  simpa [radialRetract_eq_self hR hmem_cb] using hx_deriv t

/-- **Global Picard–Lindelöf classical solution existence and asymptotic stabilization (Theorem 1
with existence).**
Under the exact hypotheses of Theorem 1 (`asymptotic_stabilization_closedLoop`), there exist
`δ > 0` (`Metric.ball 0 δ ⊆ D'`) and `ε₂ > 0` such that for every `ε ∈ (0, ε₂)`:
1. for every initial state `x⁰ ∈ Metric.ball 0 δ`, there exists a global classical solution `x`
   of `(2.5)` evolving in `D'` on `[0, +∞)` with `x 0 = x⁰` and `‖x(t)‖ → 0` as `t → +∞`;
2. every global classical solution of `(2.5)` in `D` on `[0, +∞)` starting in `Metric.ball 0 δ`
   converges to `0` as `t → +∞`. -/
theorem exists_global_classicalSolution_closedLoop {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {S : Finset (Fin m × Fin m)} (hS_ne : ∀ I ∈ S, I.1 ≠ I.2)
    {κ : Fin m × Fin m → ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 2 V D)
    {g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg0 : ContDiffOn ℝ 2 g0 D)
    (hgI : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 2 (gI I k) D)
    {γ : ℝ}
    {D' : Set (EuclideanSpace ℝ (Fin n))} (hD'D : D' ⊆ D)
    (h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D')
    (hV_pos : IsPositiveDefiniteOn V D')
    (hW_neg : IsNegativeDefiniteOn (lyapunovMainPart S g0 gI V γ) D')
    {ε_bar c_r : ℝ} (hε_bar : 0 < ε_bar) (hc_r : 0 < c_r)
    (hrem : ∀ x0 ∈ D', ∀ ε ∈ Ioc 0 ε_bar, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x0 →
      IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D' (Icc 0 ε) x →
      |((V (x ε) - V x0) / ε - lyapunovMainPart S g0 gI V γ x0) / Real.sqrt ε| ≤
        -c_r * lyapunovMainPart S g0 gI V γ x0)
    (hg0_zero : g0 0 = 0)
    (hgI_zero : ∀ I ∈ S, ∀ k : Fin m, gI I k 0 = 0) :
    ∃ δ > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D' ∧
      ∃ ε₂ > 0, ∀ ε ∈ Ioo 0 ε₂,
        (∀ x0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ,
          ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
            x 0 = x0 ∧
            IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D' (Ici 0) x ∧
            Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0)) ∧
        (∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ →
          IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D (Ici 0) x →
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0)) := by
  obtain ⟨δ_stab, hδ_stab_pos, hball_stab, ε_stab, hε_stab_pos, hconv_all⟩ :=
    asymptotic_stabilization_closedLoop hD hS_ne hV hg0 hgI hD'D h0_int hV_pos hW_neg
      hε_bar hc_r hrem hg0_zero hgI_zero
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨δ_stab, hδ_stab_pos, hball_stab, ε_stab, hε_stab_pos, fun ε hε ↦ ⟨?_, hconv_all ε hε⟩⟩
    intro x0 _
    refine ⟨fun _ ↦ 0, Subsingleton.elim _ _, fun t _ ↦ ⟨interior_subset h0_int, ?_⟩, by simp⟩
    have hF0 : closedLoopField S κ g0 gI γ ε 0 t = 0 := Subsingleton.elim _ _
    rw [hF0]
    exact hasDerivAt_const t 0
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨r_int, hr_int, hball_int⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp h0_int)
  let B_out := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r_int
  have hB_out_D' : B_out ⊆ D' := hball_int
  have hB_out_D : B_out ⊆ D := hB_out_D'.trans hD'D
  have hV_cont : ContinuousOn V D' := hV.continuousOn.mono hD'D
  have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r_int).Nonempty :=
    NormedSpace.sphere_nonempty.mpr hr_int.le
  obtain ⟨y_sph, hy_sph_mem, hy_sph_min⟩ := (isCompact_sphere 0 r_int).exists_isMinOn hsph_ne
    (hV_cont.mono (Metric.sphere_subset_closedBall.trans hB_out_D'))
  have hm_sph_pos : 0 < V y_sph := by
    refine hV_pos.2 y_sph (hB_out_D' (Metric.sphere_subset_closedBall hy_sph_mem)) fun hy0 ↦ ?_
    rw [Metric.mem_sphere, hy0, dist_self] at hy_sph_mem
    linarith
  let d := V y_sph / 2
  have hd_pos : 0 < d := half_pos hm_sph_pos
  let L_d : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ B_out | V y ≤ d}
  have hLd_Bout : L_d ⊆ B_out := fun _ hy ↦ hy.1
  have hLd_D' : L_d ⊆ D' := hLd_Bout.trans hB_out_D'
  have h0_Ld : (0 : EuclideanSpace ℝ (Fin n)) ∈ L_d :=
    ⟨Metric.mem_closedBall_self hr_int.le, by rw [hV_pos.1]; exact hd_pos.le⟩
  have hLd_compact : IsCompact L_d :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r_int).of_isClosed_subset
      ((hV_cont.mono hB_out_D').preimage_isClosed_of_isClosed
        Metric.isClosed_closedBall isClosed_Iic) hLd_Bout
  have hLd_strict : ∀ y ∈ L_d, ‖y‖ < r_int := by
    intro y hy
    have hle : ‖y‖ ≤ r_int := by simpa [B_out] using hy.1
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hmin : V y_sph ≤ V y := hy_sph_min (by simpa using heq)
    have hVy : V y ≤ d := hy.2
    dsimp only [d] at hVy
    linarith
  obtain ⟨y_max, hy_max_mem, hy_max_isMax⟩ :=
    hLd_compact.exists_isMaxOn ⟨0, h0_Ld⟩ continuous_norm.continuousOn
  let r_max := ‖y_max‖
  have hr_max_lt : r_max < r_int := hLd_strict y_max hy_max_mem
  let r_mid := (r_max + r_int) / 2
  have hr_max_lt_mid : r_max < r_mid := by dsimp [r_mid]; linarith
  have hr_mid_lt_int : r_mid < r_int := by dsimp [r_mid]; linarith
  have hr_mid_pos : 0 < r_mid := lt_of_le_of_lt (norm_nonneg y_max) hr_max_lt_mid
  have hV_cont_0 : ContinuousAt V 0 :=
    (hV_cont 0 (hB_out_D' (Metric.mem_closedBall_self hr_int.le))).continuousAt
      (mem_interior_iff_mem_nhds.mp h0_int)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_V⟩ :=
    Metric.nhds_basis_ball.eventually_iff.mp (Metric.tendsto_nhds.mp hV_cont_0 d hd_pos)
  let δ := min δ_stab (min δ₀ r_int)
  have hδ_pos : 0 < δ := lt_min hδ_stab_pos (lt_min hδ₀_pos hr_int)
  have hball_Ld : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ L_d := by
    intro y hy
    have hy_min : dist y 0 < min δ₀ r_int := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    have hy1 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ₀ :=
      Metric.mem_ball.mpr (hy_min.trans_le (min_le_left _ _))
    have hy2 : dist y 0 < r_int := hy_min.trans_le (min_le_right _ _)
    have hdist := hδ₀_V hy1
    rw [Real.dist_eq, hV_pos.1, sub_zero] at hdist
    exact ⟨Metric.mem_closedBall.mpr hy2.le, (le_abs_self _).trans hdist.le⟩
  obtain ⟨L0, hL0_nonneg, Lg, hLg_nonneg, htrunc⟩ :=
    exists_truncated_global_ode hD hS_ne (hg0.of_le one_le_two)
      (fun I hI k ↦ (hgI I hI k).of_le one_le_two) hg0_zero hgI_zero hr_int hB_out_D
  let K_exp := L0 + |γ| * Lg * oscInputBoundConst S κ
  have hK_exp_nonneg : 0 ≤ K_exp :=
    add_nonneg hL0_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hLg_nonneg)
      (oscInputBoundConst_nonneg S κ))
  let ratio := r_int / r_mid
  have hratio_gt_one : 1 < ratio := (one_lt_div hr_mid_pos).mpr hr_mid_lt_int
  let ε₁ := min 1 ((Real.log ratio / (K_exp + 1)) ^ 2)
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one
    (sq_pos_of_pos (div_pos (Real.log_pos hratio_gt_one) (by linarith)))
  have hexp_le_ratio : ∀ ε ∈ Ioc 0 ε₁,
      Real.exp (L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε) ≤ ratio := by
    intro ε hε
    have hε_le1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε_le1
    have hε_le_sqrt : ε ≤ Real.sqrt ε := by
      calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.1.le).symm
        _ ≤ 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right hsqrt_le1 (Real.sqrt_nonneg _)
        _ = Real.sqrt ε := one_mul _
    have hε_bound : L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε ≤ Real.log ratio := by
      have hε_sq : ε ≤ (Real.log ratio / (K_exp + 1)) ^ 2 := hε.2.trans (min_le_right _ _)
      have hratio_nonneg : 0 ≤ Real.log ratio / (K_exp + 1) :=
        div_nonneg (Real.log_nonneg hratio_gt_one.le) (by linarith)
      have hsqrt_log : Real.sqrt ε ≤ Real.log ratio / (K_exp + 1) := by
        calc Real.sqrt ε
            ≤ Real.sqrt ((Real.log ratio / (K_exp + 1)) ^ 2) := Real.sqrt_le_sqrt hε_sq
          _ = Real.log ratio / (K_exp + 1) := Real.sqrt_sq hratio_nonneg
      have hmul : Real.sqrt ε * (K_exp + 1) ≤ Real.log ratio :=
        (le_div_iff₀ (by linarith)).mp hsqrt_log
      dsimp only [K_exp] at hmul ⊢
      have hL0_le : L0 * ε ≤ L0 * Real.sqrt ε := mul_le_mul_of_nonneg_left hε_le_sqrt hL0_nonneg
      nlinarith [hL0_le, Real.sqrt_nonneg ε]
    exact (Real.exp_le_exp.mpr hε_bound).trans_eq
      (Real.exp_log (lt_trans zero_lt_one hratio_gt_one))
  let ε₂ := min ε_stab (min ε₁ (min ε_bar (1 / (2 * c_r) ^ 2)))
  have hε₂_pos : 0 < ε₂ := lt_min hε_stab_pos
    (lt_min hε₁_pos (lt_min hε_bar (div_pos zero_lt_one (sq_pos_of_pos (by linarith)))))
  refine ⟨δ, hδ_pos, (Metric.ball_subset_ball (min_le_left _ _)).trans hball_stab,
    ε₂, hε₂_pos, fun ε hε ↦ ⟨?_, fun x hx0 hsol ↦
      hconv_all ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ x
        (Metric.ball_subset_ball (min_le_left _ _) hx0) hsol⟩⟩
  intro x0 hx0
  have hε_pos : 0 < ε := hε.1
  have hε_rest : ε < min ε₁ (min ε_bar (1 / (2 * c_r) ^ 2)) :=
    hε.2.trans_le (min_le_right _ _)
  have hε_le1 : ε ≤ ε₁ := hε_rest.le.trans (min_le_left _ _)
  have hε_le_bar : ε ≤ ε_bar := hε_rest.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsqrt_cr : Real.sqrt ε * c_r ≤ 1 / 2 := by
    have hε_cr : ε ≤ 1 / (2 * c_r) ^ 2 :=
      hε_rest.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : Real.sqrt ε ≤ 1 / (2 * c_r) := by
      calc Real.sqrt ε ≤ Real.sqrt (1 / (2 * c_r) ^ 2) := Real.sqrt_le_sqrt hε_cr
        _ = 1 / (2 * c_r) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith)]
    calc Real.sqrt ε * c_r ≤ (1 / (2 * c_r)) * c_r := mul_le_mul_of_nonneg_right hsq hc_r.le
      _ = 1 / 2 := by field_simp [hc_r.ne']
  obtain ⟨x, hx_init, hx_deriv, hx_gron⟩ := htrunc γ hε_pos x0
  have hstep : ∀ j : ℕ, x ((j : ℝ) * ε) ∈ L_d →
      (∀ s ∈ Icc 0 ε, x ((j : ℝ) * ε + s) ∈ B_out) ∧ x (((j + 1 : ℕ) : ℝ) * ε) ∈ L_d := by
    intro j hj_Ld
    have hj_lt_mid : ‖x ((j : ℝ) * ε)‖ < r_mid := (hy_max_isMax hj_Ld).trans_lt hr_max_lt_mid
    have hin_Bout : ∀ s ∈ Icc 0 ε, x ((j : ℝ) * ε + s) ∈ B_out := by
      intro s hs
      have hg := hx_gron ((j : ℝ) * ε) ε ⟨hε_pos.le, le_rfl⟩ s hs
      have hle : ‖x ((j : ℝ) * ε + s)‖ ≤ r_int := by
        calc ‖x ((j : ℝ) * ε + s)‖
            ≤ ‖x ((j : ℝ) * ε)‖ * ratio :=
              hg.trans (mul_le_mul_of_nonneg_left (hexp_le_ratio ε ⟨hε_pos, hε_le1⟩)
                (norm_nonneg _))
          _ ≤ r_mid * ratio := mul_le_mul_of_nonneg_right hj_lt_mid.le
              (lt_trans zero_lt_one hratio_gt_one).le
          _ = r_int := mul_div_cancel₀ r_int hr_mid_pos.ne'
      simpa [B_out] using hle
    let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x (s + (j : ℝ) * ε)
    have hy_sol : IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D' (Icc 0 ε) y := by
      intro s hs
      have hy_B : y s ∈ B_out := by
        dsimp only [y]
        rw [add_comm]
        exact hin_Bout s hs
      refine ⟨hB_out_D' hy_B, ?_⟩
      have hd_lin : HasDerivAt (fun u : ℝ ↦ u + (j : ℝ) * ε) 1 s :=
        (hasDerivAt_id s).add_const _
      have hcomp := (hx_deriv (s + (j : ℝ) * ε)).scomp s hd_lin
      rw [one_smul, radialRetract_eq_self hr_int hy_B,
        closedLoopField_add_nat_mul S κ g0 gI γ hε_pos.ne'] at hcomp
      exact hcomp
    have hy0_eq : y 0 = x ((j : ℝ) * ε) := by dsimp only [y]; rw [zero_add]
    have hr_bound := hrem (y 0) (hLd_D' (hy0_eq ▸ hj_Ld)) ε ⟨hε_pos, hε_le_bar⟩
      y rfl hy_sol
    set W0 := lyapunovMainPart S g0 gI V γ (y 0)
    have hW0_nonpos : W0 ≤ 0 := by
      by_cases hy00 : y 0 = 0
      · simp [W0, hy00, hW_neg.1]
      · exact le_of_lt (hW_neg.2 (y 0) (hLd_D' (hy0_eq ▸ hj_Ld)) hy00)
    have hV_decr : V (y ε) ≤ V (y 0) + (ε / 2) * W0 := by
      have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
      have hr_le : ((V (y ε) - V (y 0)) / ε - W0) / Real.sqrt ε ≤ -c_r * W0 :=
        (le_abs_self _).trans hr_bound
      have h1 : (V (y ε) - V (y 0)) / ε - W0 ≤ Real.sqrt ε * (-c_r * W0) := by
        rw [div_le_iff₀ hsqrt_pos] at hr_le; linarith
      have h2 : V (y ε) - V (y 0) ≤ ε * (W0 * (1 - Real.sqrt ε * c_r)) := by
        have h1' : (V (y ε) - V (y 0)) / ε ≤ W0 * (1 - Real.sqrt ε * c_r) := by linarith
        rwa [div_le_iff₀ hε_pos, mul_comm] at h1'
      have h3 : W0 * (1 - Real.sqrt ε * c_r) ≤ W0 * (1 / 2) :=
        mul_le_mul_of_nonpos_left (by linarith) hW0_nonpos
      nlinarith
    have hV_le_d : V (y ε) ≤ d := by
      have hy0_le_d : V (y 0) ≤ d := hy0_eq ▸ hj_Ld.2
      nlinarith
    have heq_next : ((j + 1 : ℕ) : ℝ) * ε = ε + (j : ℝ) * ε := by push_cast; ring
    refine ⟨hin_Bout, ?_⟩
    rw [heq_next]
    exact ⟨by rw [add_comm]; exact hin_Bout ε ⟨hε_pos.le, le_rfl⟩, hV_le_d⟩
  have hiter_Ld : ∀ j : ℕ, x ((j : ℝ) * ε) ∈ L_d := by
    intro j
    induction j with
    | zero => simpa [hx_init] using hball_Ld hx0
    | succ j ih => exact (hstep j ih).2
  have hx_Bout_all : ∀ t ∈ Ici (0 : ℝ), x t ∈ B_out := by
    intro t ht
    let j := ⌊t / ε⌋₊
    have hj_le : (j : ℝ) * ε ≤ t := (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg ht hε_pos.le))
    have hj_lt : t < ((j : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε_pos).mp (Nat.lt_floor_add_one (t / ε))
    let s := t - (j : ℝ) * ε
    have hs : s ∈ Icc 0 ε := ⟨by linarith, by linarith⟩
    have ht_eq : t = (j : ℝ) * ε + s := by dsimp only [s]; ring
    rw [ht_eq]
    exact (hstep j (hiter_Ld j)).1 s hs
  have hsol_D' : IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D' (Ici 0) x := by
    intro t ht
    have hxB : x t ∈ B_out := hx_Bout_all t ht
    refine ⟨hB_out_D' hxB, ?_⟩
    simpa [radialRetract_eq_self hr_int hxB] using hx_deriv t
  have hsol_D : IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D (Ici 0) x :=
    fun t ht ↦ ⟨hD'D (hsol_D' t ht).1, (hsol_D' t ht).2⟩
  refine ⟨x, hx_init, hsol_D', ?_⟩
  exact hconv_all ε ⟨hε_pos, hε.2.trans_le (min_le_left _ _)⟩ x
    (hx_init.symm ▸ Metric.ball_subset_ball (min_le_left _ _) hx0) hsol_D

end Papers.arxiv_2503_18006
