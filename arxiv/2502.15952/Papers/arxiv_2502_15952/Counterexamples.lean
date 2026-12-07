module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.Examples
public import Papers.arxiv_2502_15952.FeedForward
public import Papers.arxiv_2502_15952.FlowEstimates

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexamples and Source-Errata Witnesses

Genuine-carrier counterexamples and typographical witnesses accompanying
`README.md#formalization-notes` for Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations
* `errata_second_kkt_op_norm_counterexample`: refutes `‖∇² N(w_*)‖_op ≤ L(L - 1) N(w_*)`.
* `coneCexH`, `coneCexH_isPosHomogNetwork`, `errata_inn_pd_ineq_two_counterexample`: 2-homogeneous
  network refuting two-ray cone monotonicity for `L = 2` without bounded ray ratio `t₂ / t₁`.
* `linLoss`, `deepBlowupWStar`, `errata_deep_unbounded_loss_blowup`: 2-layer `ffNet` (`L = 3`) with
  smooth convex linear loss exhibiting finite-time blowup of `gfSol` without lower boundedness.
* `errata_err_bd_gf_backward_blowup`: refutes backward existence on `[-1, 1]` for `L = 2`, `sqLoss`.
* `errata_euler_thm_typo`, `errata_ex_2hm_delta10_false`, `errata_ex_2hm_ncf_init_typo`,
  `errata_rate_ineq_g0_typo`, `errata_remark_diff_escape_denom_typo`: typographical witnesses.

## Source correspondence
* `sample.tex`: Lem. `\label{euler_thm}` (line 724),
  Lem. `\label{second_kkt}` / Eq. `\label{kkt_op_norm}` (lines 729–739), Lem. `\label{inn_pd_ineq}`
  / Eq. `\label{inn_pd1}` (lines 803–809), Sec. `\label{sec_Lhm}` & `\label{sec_implications}`,
  Lem. `\label{rate_ineq}` (line 1173), Lem. `\label{err_bd_gf}` (lines 1184–1189),
  Ex. `\label{ex_2hm}` (lines 316, 2580), App. `\label{additonal_results}` (line 2611).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev bpDims : Fin 3 → ℕ := ![1, 2, 1]
private abbrev Ebp := EuclideanSpace ℝ (Fin (ffTotalDim bpDims))

private lemma abs_coord_le_norm2 (w : E2) (i : Fin 2) : |w i| ≤ ‖w‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i
private lemma norm_sq_eq_coords (w : E2) : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_eucl2_le_abs_add (w : E2) : ‖w‖ ≤ |w 0| + |w 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
  exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)])
private lemma contDiffAt_norm_eucl2 {w : E2} (hw : w ≠ 0) :
    ContDiffAt ℝ 2 (fun u : E2 ↦ ‖u‖) w := by
  have hr_pos : 0 < (w 0) ^ 2 + (w 1) ^ 2 := (by rw [← norm_sq_eq_coords]; positivity)
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hr : ContDiffAt ℝ 2 (fun u ↦ (p0 u) ^ 2 + (p1 u) ^ 2) w :=
    ((p0.contDiff (n := 2)).contDiffAt.pow 2).add ((p1.contDiff (n := 2)).contDiffAt.pow 2)
  exact (hr.sqrt hr_pos.ne').congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
    dsimp [p0, p1]; rw [← norm_sq_eq_coords, Real.sqrt_sq (norm_nonneg u)])

/-! ### 1. Hessian Operator-Norm Counterexample -/

/-- For `ex2H` (`L = 2`), `ex2DataX`, `y = ![1, -3]`, and `sqLoss`, `ex2WStar` is a
`16`-second-order positive KKT point (`N(w_*) = 2`) with `‖∇² N(w_*)‖_op > L(L - 1) N(w_*)`. -/
theorem errata_second_kkt_op_norm_counterexample :
    IsPosHomogNetwork ex2H 2 ∧ IsSmoothConvexLoss sqLoss (![1, -3]) ∧
      IsSecondOrderKKT (neuralCorrelation ex2H ex2DataX (![1, -3]) sqLoss) 16 ex2WStar ∧
      0 < neuralCorrelation ex2H ex2DataX (![1, -3]) sqLoss ex2WStar ∧
      (2 : ℝ) * (2 - 1) * neuralCorrelation ex2H ex2DataX (![1, -3]) sqLoss ex2WStar <
        ‖fderiv ℝ (∇ (neuralCorrelation ex2H ex2DataX (![1, -3]) sqLoss)) ex2WStar‖ := by
  let y : Fin 2 → ℝ := ![1, -3]; let N := neuralCorrelation ex2H ex2DataX y sqLoss
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hN_eq : ∀ w : E2, N w = 2 * (p0 w) ^ 2 - 6 * (p1 w) ^ 2 := fun w ↦ by
    change neuralCorrelation ex2H ex2DataX y sqLoss w = _
    rw [neuralCorrelation_apply, Fin.sum_univ_two]; simp_rw [deriv_sqLoss]
    simp only [ex2H_apply, ex2DataX_apply, y, p0, p1, PiLp.proj_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]; ring
  have hN_grad : ∀ w : E2, ∇ N w = WithLp.toLp 2 ![4 * w 0, -12 * w 1] := fun w ↦ by
    change ∇ (neuralCorrelation ex2H ex2DataX y sqLoss) w = _
    rw [neuralCorrelation_gradient_eq ex2H_isPosHomogNetwork ex2DataX y sqLoss w, Fin.sum_univ_two]
    ext i; fin_cases i <;>
    · change ((-deriv (fun p ↦ sqLoss p (y 0)) 0) • ∇ (ex2H (ex2DataX 0)) w +
        (-deriv (fun p ↦ sqLoss p (y 1)) 0) • ∇ (ex2H (ex2DataX 1)) w) _ = _
      simp_rw [deriv_sqLoss]; simp [y, ex2H_gradient_eq]; ring
  let L_op : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![4 * w 0, -12 * w 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hL_eq : (∇ N) = L_op := (by ext w i; fin_cases i <;> simp [hN_grad, L_op])
  have hfd_grad : fderiv ℝ (∇ N) ex2WStar = L_op := hL_eq ▸ L_op.hasFDerivAt.fderiv
  have hcd : ContDiff ℝ 2 N := (funext hN_eq) ▸ ((contDiff_const.mul
    ((p0.contDiff (n := 2)).pow 2)).sub (contDiff_const.mul ((p1.contDiff (n := 2)).pow 2)))
  have hwstar : ‖ex2WStar‖ = 1 := (by rw [EuclideanSpace.norm_eq]; simp)
  have hNwstar : N ex2WStar = 2 := (by rw [hN_eq]; simp [p0, p1])
  refine ⟨ex2H_isPosHomogNetwork, isSmoothConvexLoss_sqLoss y, ?_,
    by change 0 < N ex2WStar; linarith, ?_⟩
  · refine ⟨hcd.contDiffAt, by norm_num, 2, hwstar,
      by change ∇ N ex2WStar = _; rw [hN_grad]; ext i; fin_cases i <;> simp; norm_num,
      fun b hb hbo ↦ ?_⟩
    have hb0 : b 0 = 0 := (by simpa [PiLp.inner_apply, Fin.sum_univ_two] using hbo)
    have hb1 : b 1 ^ 2 = 1 :=
      (by have hsq := congrArg (· ^ 2) hb; rw [norm_sq_eq_coords, hb0] at hsq; linarith)
    rw [fderiv_two_eq_inner_fderiv_gradient (hL_eq ▸ L_op.differentiableAt), hfd_grad]
    simp only [L_op, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, hb0]; nlinarith [hb1]
  · change (2 : ℝ) * (2 - 1) * N ex2WStar < ‖fderiv ℝ (∇ N) ex2WStar‖; rw [hNwstar, hfd_grad]
    let e1 : E2 := WithLp.toLp 2 ![0, 1]; have hbound := L_op.le_opNorm e1
    rw [show ‖L_op e1‖ = 12 by rw [EuclideanSpace.norm_eq]; simp [L_op, e1],
      show ‖e1‖ = 1 by rw [EuclideanSpace.norm_eq]; simp [e1], mul_one] at hbound; linarith

/-! ### 2. Unbounded-Ratio `L = 2` Cone Monotonicity Counterexample -/

/-- Two-homogeneous $C^1$ network $\mathcal{H}(z; w) = z_0 (w_0^2 + w_1^3 / \|w\|_2)$. -/
noncomputable def coneCexH (z : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z 0 * ((w 0) ^ 2 + (w 1) ^ 3 / ‖w‖)
theorem coneCexH_def : coneCexH = fun (z : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 2))
    ↦ z 0 * ((w 0) ^ 2 + (w 1) ^ 3 / ‖w‖) := by rfl
@[simp, grind =] theorem coneCexH_apply (z : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) : coneCexH z w = z 0 * ((w 0) ^ 2 + (w 1) ^ 3 / ‖w‖) := by rfl

private noncomputable def conePerturb (w : E2) : ℝ := (w 1) ^ 3 / ‖w‖
private noncomputable def conePerturbGrad (w : E2) : E2 := WithLp.toLp 2
  ![-(w 0) * (w 1) ^ 3 / ‖w‖ ^ 3, (3 * (w 0) ^ 2 * (w 1) ^ 2 + 2 * (w 1) ^ 4) / ‖w‖ ^ 3]
private lemma norm_conePerturbGrad_le (w : E2) : ‖conePerturbGrad w‖ ≤ 6 * ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw, show conePerturbGrad 0 = 0 by ext i; fin_cases i <;> simp [conePerturbGrad]]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw; have hpos3 : 0 < ‖w‖ ^ 3 := pow_pos hpos 3
    have hg0 : |conePerturbGrad w 0| ≤ ‖w‖ := by
      change |-(w 0) * (w 1) ^ 3 / ‖w‖ ^ 3| ≤ ‖w‖
      rw [abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos hpos3, div_le_iff₀ hpos3]
      exact mul_le_mul (abs_coord_le_norm2 w 0)
        (pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm2 w 1) 3) (by positivity) hpos.le
    have hg1 : |conePerturbGrad w 1| ≤ 5 * ‖w‖ := by
      change |(3 * (w 0) ^ 2 * (w 1) ^ 2 + 2 * (w 1) ^ 4) / ‖w‖ ^ 3| ≤ 5 * ‖w‖
      rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos hpos3, div_le_iff₀ hpos3]
      have hw0 : (w 0) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [norm_sq_eq_coords w, sq_nonneg (w 1)]
      have hw1 : (w 1) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [norm_sq_eq_coords w, sq_nonneg (w 0)]
      have h1 : (w 0) ^ 2 * (w 1) ^ 2 ≤ ‖w‖ ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul hw0 hw1 (sq_nonneg _) (sq_nonneg _)
      have h2 : (w 1) ^ 2 * (w 1) ^ 2 ≤ ‖w‖ ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul hw1 hw1 (sq_nonneg _) (sq_nonneg _)
      calc 3 * (w 0) ^ 2 * (w 1) ^ 2 + 2 * (w 1) ^ 4
          = 3 * ((w 0) ^ 2 * (w 1) ^ 2) + 2 * ((w 1) ^ 2 * (w 1) ^ 2) := by ring
        _ ≤ 3 * (‖w‖ ^ 2 * ‖w‖ ^ 2) + 2 * (‖w‖ ^ 2 * ‖w‖ ^ 2) := by linarith
        _ = 5 * ‖w‖ * ‖w‖ ^ 3 := by ring
    linarith [norm_eucl2_le_abs_add (conePerturbGrad w)]
private lemma conePerturbGrad_smul {c : ℝ} (hc : 0 < c) (w : E2) :
    conePerturbGrad (c • w) = c • conePerturbGrad w := by
  by_cases hw : w = 0
  · ext i; fin_cases i <;> simp [conePerturbGrad, hw]
  · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hcn : ‖c • w‖ = c * ‖w‖ := (by rw [norm_smul, Real.norm_of_nonneg hc.le])
    ext i; fin_cases i
    · change -(c * w 0) * (c * w 1) ^ 3 / ‖c • w‖ ^ 3 = c * (-(w 0) * (w 1) ^ 3 / ‖w‖ ^ 3)
      rw [hcn]; field_simp [hc.ne', hwn]
    · change (3 * (c * w 0) ^ 2 * (c * w 1) ^ 2 + 2 * (c * w 1) ^ 4) / ‖c • w‖ ^ 3 =
        c * ((3 * (w 0) ^ 2 * (w 1) ^ 2 + 2 * (w 1) ^ 4) / ‖w‖ ^ 3)
      rw [hcn]; field_simp [hc.ne', hwn]
private lemma hasGradientAt_conePerturb (w : E2) :
    HasGradientAt conePerturb (conePerturbGrad w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]; by_cases hw : w = 0
  · subst hw; rw [show conePerturbGrad 0 = 0 by ext i; fin_cases i <;> simp [conePerturbGrad],
      map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E2) hε] with u hu
    rw [zero_add, show conePerturb 0 = 0 by simp [conePerturb], sub_zero, zero_apply, sub_zero,
      Real.norm_eq_abs]; by_cases hu0 : u = 0
    · simp [conePerturb, hu0]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hlt : ‖u‖ < ε := (by simpa [mem_ball_zero_iff] using hu)
      dsimp [conePerturb]; rw [abs_div, abs_pow, abs_of_pos hun]
      calc |u 1| ^ 3 / ‖u‖ ≤ ‖u‖ ^ 3 / ‖u‖ := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm2 u 1) 3) hun.le
        _ = ‖u‖ * ‖u‖ := by field_simp [hun.ne']
        _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right hlt.le hun.le
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hr_pos : 0 < (w 0) ^ 2 + (w 1) ^ 2 := (by rw [← norm_sq_eq_coords]; positivity)
    let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hr_fd : HasFDerivAt (fun u ↦ (u 0) ^ 2 + (u 1) ^ 2) ((2 * w 0) • p0 + (2 * w 1) • p1) w :=
      ((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).congr_fderiv (by ext v; simp [p0, p1])
    have hnorm_eq : ∀ u : E2, ‖u‖ = Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := fun u ↦ by
      rw [← norm_sq_eq_coords, Real.sqrt_sq (norm_nonneg u)]
    have hinv_d : HasDerivAt (fun s : ℝ ↦ (Real.sqrt s)⁻¹)
        (-(1 / (2 * ‖w‖)) / ‖w‖ ^ 2) ((w 0) ^ 2 + (w 1) ^ 2) := by
      have hs := (Real.hasDerivAt_sqrt hr_pos.ne').inv (Real.sqrt_pos.mpr hr_pos).ne'
      rw [← hnorm_eq w] at hs; exact hs.congr_deriv (by field_simp [hpos.ne'])
    have hcomp_fd := hinv_d.comp_hasFDerivAt_of_eq w hr_fd rfl
    have hinv_fd : HasFDerivAt (fun u : E2 ↦ ‖u‖⁻¹)
        ((-(1 / (2 * ‖w‖)) / ‖w‖ ^ 2) • ((2 * w 0) • p0 + (2 * w 1) • p1)) w :=
      hcomp_fd.congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp [Function.comp]; rw [hnorm_eq u])
    have hnum_fd : HasFDerivAt (fun u : E2 ↦ (u 1) ^ 3) ((3 * (w 1) ^ 2) • p1) w :=
      (p1.hasFDerivAt.pow 3).congr_fderiv (by ext v; simp [p1])
    refine ((hnum_fd.mul hinv_fd).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ div_eq_mul_inv ((u 1) ^ 3) ‖u‖)).congr_fderiv ?_
    ext v; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [conePerturbGrad, add_apply, smul_apply, p0, p1, PiLp.proj_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp [hpos.ne']; linear_combination (3 * (w 1) ^ 2 * v 1) * norm_sq_eq_coords w
private lemma contDiffAt_conePerturbGrad {w : E2} (hw : w ≠ 0) :
    ContDiffAt ℝ 2 conePerturbGrad w := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : ContDiffAt ℝ 2 p0 w := (p0.contDiff (n := 2)).contDiffAt
  have hp1 : ContDiffAt ℝ 2 p1 w := (p1.contDiff (n := 2)).contDiffAt
  have hden := (contDiffAt_norm_eucl2 hw).pow 3
  have hden_ne : ‖w‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.mpr hw)
  have hc0 := (hp0.neg.mul (hp1.pow 3)).div hden hden_ne
  have hc1 := ((((contDiffAt_const (c := (3 : ℝ))).mul (hp0.pow 2)).mul (hp1.pow 2)).add
    ((contDiffAt_const (c := (2 : ℝ))).mul (hp1.pow 4))).div hden hden_ne
  let e0 : E2 := WithLp.toLp 2 ![1, 0]; let e1 : E2 := WithLp.toLp 2 ![0, 1]
  exact ((hc0.smul (contDiffAt_const (c := e0))).add (hc1.smul
    (contDiffAt_const (c := e1)))).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by ext i; fin_cases i <;> simp [conePerturbGrad, p0, p1, e0, e1])
private lemma continuous_conePerturbGrad : Continuous conePerturbGrad := by
  rw [continuous_iff_continuousAt]; intro w; by_cases hw : w = 0
  · subst hw; rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε / 7, by positivity, fun u hu ↦ ?_⟩
    rw [show conePerturbGrad 0 = 0 by ext i; fin_cases i <;> simp [conePerturbGrad],
      dist_zero_right]
    linarith [norm_conePerturbGrad_le u, show ‖u‖ < ε / 7 by simpa [dist_zero_right] using hu]
  · exact (contDiffAt_conePerturbGrad hw).continuousAt
private lemma exists_fderiv_bound_conePerturbGrad :
    ∃ C ≥ (0 : ℝ), ∀ w : E2, w ≠ 0 → ‖fderiv ℝ conePerturbGrad w‖ ≤ C := by
  let S := Metric.sphere (0 : E2) 1
  have hcont_S : ContinuousOn (fun u ↦ ‖fderiv ℝ conePerturbGrad u‖) S := fun u hu ↦ by
    have hu_ne : u ≠ 0 := fun h0 ↦
      (by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu; norm_num at hu)
    exact ((((contDiffAt_conePerturbGrad hu_ne).of_le one_le_two).fderiv_right
      (m := 0) le_rfl).continuousAt.norm).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : E2) 1).image_of_continuousOn hcont_S).bddAbove
  refine ⟨max M 0, le_max_right M 0, fun w hw ↦ ?_⟩
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw; let u : E2 := ‖w‖⁻¹ • w
  have hu_S : u ∈ S := (by rw [mem_sphere_zero_iff_norm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne'])
  have hu_ne : u ≠ 0 := fun h0 ↦
    (by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu_S; norm_num at hu_S)
  have hdiff_u := ((contDiffAt_conePerturbGrad hu_ne).of_le one_le_two).differentiableAt one_ne_zero
  have hcomp := (hdiff_u.hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul ‖w‖⁻¹)).const_smul ‖w‖
  have hfun : (fun y ↦ ‖w‖ • conePerturbGrad (‖w‖⁻¹ • y)) = conePerturbGrad := funext fun y ↦ by
    rw [conePerturbGrad_smul (inv_pos.mpr hwn) y, smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
  change HasFDerivAt (fun y ↦ ‖w‖ • conePerturbGrad (‖w‖⁻¹ • y)) _ w at hcomp; rw [hfun] at hcomp
  have hfderiv_eq : fderiv ℝ conePerturbGrad w = fderiv ℝ conePerturbGrad u :=
    hcomp.fderiv.trans (by ext v i; simp [smul_smul, mul_inv_cancel₀ hwn.ne'])
  rw [hfderiv_eq]; exact (hM ⟨u, hu_S, rfl⟩).trans (le_max_left M 0)
private lemma locallyLipschitz_conePerturbGrad : LocallyLipschitz conePerturbGrad := by
  obtain ⟨C, hC_nn, hC_bd⟩ := exists_fderiv_bound_conePerturbGrad
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC_nn⟩) fun u v ↦ ?_).locallyLipschitz
  simp only [dist_eq_norm]; change ‖conePerturbGrad u - conePerturbGrad v‖ ≤ C * ‖u - v‖
  by_cases huv : u = v
  · simp [huv]
  · let d := v - u; let nv : E2 := WithLp.toLp 2 ![-(d 1), d 0]
    have hnv_pos : 0 < ‖nv‖ ^ 2 := by
      rw [show ‖nv‖ ^ 2 = ‖d‖ ^ 2 by rw [norm_sq_eq_coords, norm_sq_eq_coords]; simp [nv]; ring]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huv)))
    have horth : ⟪d, nv⟫_ℝ = 0 := (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [nv]; ring)
    let ε₀ : ℝ := -⟪u, nv⟫_ℝ / ‖nv‖ ^ 2; let ε_hi : ℝ := if 0 < ε₀ then ε₀ else 1
    have hε_hi_pos : 0 < ε_hi := (by dsimp [ε_hi]; split_ifs with h <;> linarith)
    have hev_bd : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ‖conePerturbGrad (u + ε • nv) - conePerturbGrad (v + ε • nv)‖ ≤ C * ‖u - v‖ := by
      filter_upwards [Ioo_mem_nhdsGT hε_hi_pos] with ε hε
      have hε_ne : ε ≠ ε₀ := by
        dsimp [ε_hi] at hε
        split_ifs at hε with h0
        · exact hε.2.ne
        · linarith [hε.1]
      let u' := u + ε • nv; let v' := v + ε • nv
      have hseg : ∀ z ∈ segment ℝ u' v', z ≠ 0 := fun z hz hz0 ↦ by
        rcases hz with ⟨a, b, _, _, hab, rfl⟩
        have hz_eq : a • u' + b • v' = u + b • d + ε • nv := by
          rw [show a = 1 - b by linarith]; ext i; fin_cases i <;> simp [u', v', d] <;> ring
        have hin : ⟪u + b • d + ε • nv, nv⟫_ℝ = 0 := (by rw [← hz_eq, hz0, inner_zero_left])
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, horth, mul_zero, add_zero] at hin
        exact hε_ne (by dsimp [ε₀]; rw [eq_div_iff hnv_pos.ne']; linarith)
      have hdiff_seg : ∀ z ∈ segment ℝ u' v',
          HasFDerivWithinAt conePerturbGrad (fderiv ℝ conePerturbGrad z) (segment ℝ u' v') z :=
        fun z hz ↦ (((contDiffAt_conePerturbGrad (hseg z hz)).of_le one_le_two).differentiableAt
          one_ne_zero).hasFDerivAt.hasFDerivWithinAt
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff_seg
        (fun z hz ↦ hC_bd z (hseg z hz)) (convex_segment u' v')
        (right_mem_segment ℝ u' v') (left_mem_segment ℝ u' v')
      rwa [show u' - v' = u - v by dsimp [u', v']; abel] at hmvt
    have hc : Continuous fun ε : ℝ ↦
        ‖conePerturbGrad (u + ε • nv) - conePerturbGrad (v + ε • nv)‖ :=
      ((continuous_conePerturbGrad.comp (continuous_const.add (continuous_id.smul
        continuous_const))).sub (continuous_conePerturbGrad.comp (continuous_const.add
        (continuous_id.smul continuous_const)))).norm
    exact le_of_tendsto (by simpa only [zero_smul, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) hev_bd
private lemma hasGradientAt_coneCexH (z : E1) (w : E2) :
    HasGradientAt (coneCexH z) (z 0 • (WithLp.toLp 2 ![2 * w 0, 0] + conePerturbGrad w)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 := (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hsum := ((hp0.pow 2).add (hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_conePerturb w))).const_smul (z 0)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [smul_apply, add_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Nat.reduceSub, pow_one]
  ring

/-- `coneCexH` satisfies `IsPosHomogNetwork coneCexH 2`. -/
theorem coneCexH_isPosHomogNetwork : IsPosHomogNetwork coneCexH 2 where
  deg_ge_two := le_rfl
  posHomog z c hc w := by
    simp only [coneCexH_apply, PiLp.smul_apply, smul_eq_mul, Real.rpow_two]; by_cases hw : w = 0
    · simp [hw]
    · rw [norm_smul, Real.norm_of_nonneg hc.le]; field_simp [hc.ne', norm_ne_zero_iff.mpr hw]
  differentiable z w := (hasGradientAt_coneCexH z w).differentiableAt
  locallyLipschitz_grad z := by
    let L0 : E2 →L[ℝ] E2 := ((2 : ℝ) • EuclideanSpace.proj (0 : Fin 2)).smulRight ex2WStar
    have hgrad_eq : (fun w ↦ ∇ (coneCexH z) w) = fun w ↦ z 0 • (L0 w + conePerturbGrad w) :=
      funext fun w ↦ by rw [(hasGradientAt_coneCexH z w).gradient]; ext i; fin_cases i <;> simp [L0]
    rw [hgrad_eq]; exact (ContinuousLinearMap.lsmul ℝ ℝ (z 0)).lipschitzWith.locallyLipschitz.comp
      (L0.lipschitzWith.locallyLipschitz.add locallyLipschitz_conePerturbGrad)

/-- For `L = 2`, `coneCexH` and `sqLoss` admit a `2`-second-order positive KKT point `ex2WStar` of
`N(w) = w_0^2 + w_1^3 / ‖w‖` violating two-ray cone monotonicity for unbounded ratio `t₂ / t₁`. -/
theorem errata_inn_pd_ineq_two_counterexample :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    let y : Fin 1 → ℝ := ![1 / 2]; let N := neuralCorrelation coneCexH x y sqLoss
    IsPosHomogNetwork coneCexH 2 ∧ IsSmoothConvexLoss sqLoss y ∧
      IsSecondOrderKKT N 2 ex2WStar ∧ 0 < N ex2WStar ∧
      (∀ γ > (0 : ℝ), ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧ 1 - γ ≤ ⟪w, ex2WStar⟫_ℝ ∧
        ∃ t₁ ≥ (0 : ℝ), ∃ t₂ ≥ t₁,
          0 < ⟪∇ N (t₁ • w) - ∇ N (t₂ • ex2WStar), t₁ • w - t₂ • ex2WStar⟫_ℝ -
            2 * N ex2WStar * ‖t₁ • w - t₂ • ex2WStar‖ ^ 2 ∧
          0 < ⟪t₁ • ∇ N w - t₂ • ∇ N ex2WStar, t₁ • w - t₂ • ex2WStar⟫_ℝ -
            2 * N ex2WStar * ‖t₁ • w - t₂ • ex2WStar‖ ^ 2) := by
  intro x y N
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hN_eq : ∀ w : E2, N w = (p0 w) ^ 2 + conePerturb w := fun w ↦ by
    change neuralCorrelation coneCexH x y sqLoss w = _
    rw [neuralCorrelation_apply, Fin.sum_univ_one, deriv_sqLoss]; simp [x, y, p0, conePerturb]
  have hN_grad : ∀ w : E2, ∇ N w = WithLp.toLp 2 ![2 * w 0, 0] + conePerturbGrad w := fun w ↦ by
    change ∇ (neuralCorrelation coneCexH x y sqLoss) w = _
    rw [neuralCorrelation_gradient_eq coneCexH_isPosHomogNetwork x y sqLoss w, Fin.sum_univ_one,
      deriv_sqLoss, (hasGradientAt_coneCexH (x 0) w).gradient]; ext i; fin_cases i <;> simp [x, y]
  have hwstar : ‖ex2WStar‖ = 1 := (by rw [EuclideanSpace.norm_eq]; simp)
  have hwstar_ne : ex2WStar ≠ 0 := fun h ↦ (by rw [h, norm_zero] at hwstar; norm_num at hwstar)
  have hNwstar : N ex2WStar = 1 := (by rw [hN_eq]; simp [p0, conePerturb, hwstar])
  have hg_wstar : conePerturbGrad ex2WStar = 0 := (by ext i; fin_cases i <;> simp [conePerturbGrad])
  let gAux : E2 → E2 := fun u ↦
    WithLp.toLp 2 ![-(u 0) * u 1 / ‖u‖ ^ 3, (3 * (u 0) ^ 2 + 2 * (u 1) ^ 2) / ‖u‖ ^ 3]
  have hgAux_diff : DifferentiableAt ℝ gAux ex2WStar := by
    have hp0 : ContDiffAt ℝ 1 p0 ex2WStar := (p0.contDiff (n := 1)).contDiffAt
    have hp1 : ContDiffAt ℝ 1 p1 ex2WStar := (p1.contDiff (n := 1)).contDiffAt
    have hden := ((contDiffAt_norm_eucl2 hwstar_ne).of_le one_le_two).pow 3
    have hden_ne : ‖ex2WStar‖ ^ 3 ≠ 0 := (by rw [hwstar]; norm_num)
    have hc0 := (hp0.neg.mul hp1).div hden hden_ne
    have hc1 := (((contDiffAt_const (c := (3 : ℝ))).mul (hp0.pow 2)).add
      ((contDiffAt_const (c := (2 : ℝ))).mul (hp1.pow 2))).div hden hden_ne
    let e0 : E2 := WithLp.toLp 2 ![1, 0]; let e1 : E2 := WithLp.toLp 2 ![0, 1]
    exact (((hc0.smul (contDiffAt_const (c := e0))).add
      (hc1.smul (contDiffAt_const (c := e1)))).congr_of_eventuallyEq (Eventually.of_forall fun u ↦
        by ext i; fin_cases i <;> simp [gAux, p0, p1, e0, e1])).differentiableAt one_ne_zero
  have hfd_g_zero : HasFDerivAt conePerturbGrad (0 : E2 →L[ℝ] E2) ex2WStar := by
    rw [show conePerturbGrad = fun u ↦ ((p1 u : ℝ) ^ 2) • gAux u by
      funext u; ext i; fin_cases i <;> simp [conePerturbGrad, gAux, p1] <;> ring]
    have hsq0 : HasFDerivAt (fun u ↦ (p1 u) ^ 2) 0 ex2WStar :=
      (p1.hasFDerivAt.pow 2).congr_fderiv (by ext v; simp [p1])
    exact (hsq0.smul hgAux_diff.hasFDerivAt).congr_fderiv (by ext v; simp [p1])
  refine ⟨coneCexH_isPosHomogNetwork, isSmoothConvexLoss_sqLoss y, ?_, by linarith, ?_⟩
  · have hcd_N : ContDiffAt ℝ 2 N ex2WStar := (funext hN_eq) ▸
      (((p0.contDiff (n := 2)).contDiffAt.pow 2).add (((p1.contDiff (n := 2)).contDiffAt.pow 3).div
        (contDiffAt_norm_eucl2 hwstar_ne) (by rw [hwstar]; exact one_ne_zero)))
    let L0 : E2 →L[ℝ] E2 := ((2 : ℝ) • EuclideanSpace.proj (0 : Fin 2)).smulRight ex2WStar
    have hfd_grad : HasFDerivAt (∇ N) L0 ex2WStar := by
      rw [show (∇ N) = fun w ↦ L0 w + conePerturbGrad w by
        funext w; rw [hN_grad]; ext i; fin_cases i <;> simp [L0]]
      exact ((L0.hasFDerivAt (x := ex2WStar)).add hfd_g_zero).congr_fderiv (add_zero L0)
    refine ⟨hcd_N, zero_lt_two, 1, hwstar, by ext i; fin_cases i <;> simp [hN_grad, hg_wstar],
      fun b _ hbo ↦ ?_⟩
    have hb0 : b 0 = 0 := (by simpa [PiLp.inner_apply, Fin.sum_univ_two] using hbo)
    rw [fderiv_two_eq_inner_fderiv_gradient hfd_grad.differentiableAt, hfd_grad.fderiv]
    simp [L0, hb0]
  · intro γ hγ; let ε : ℝ := min (1 / 2) (Real.sqrt γ)
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr hγ)
    have hε_sq_le : ε ^ 2 ≤ γ :=
      (pow_le_pow_left₀ hε_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hγ.le)
    let r : ℝ := Real.sqrt (1 + ε ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    let w : E2 := WithLp.toLp 2 ![1 / r, ε / r]
    have hw_norm : ‖w‖ = 1 := by
      refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg w])
      rw [norm_sq_eq_coords]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hr_sq : r ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hr_pos.ne']; linarith
    have hw_align : 1 - γ ≤ ⟪w, ex2WStar⟫_ℝ := by
      have hin : ⟪w, ex2WStar⟫_ℝ = 1 / r := (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w])
      have hr_le : r ≤ 1 + ε ^ 2 :=
        (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg ε])
      have h1 : 1 - ε ^ 2 ≤ 1 / (1 + ε ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith [pow_nonneg (sq_nonneg ε) 2])
      linarith [div_le_div_of_nonneg_left zero_le_one hr_pos hr_le]
    let a : ℝ := w 0 * (w 1) ^ 3
    have ha_pos : 0 < a := mul_pos (div_pos zero_lt_one hr_pos) (pow_pos (div_pos hε_pos hr_pos) 3)
    let b0 : ℝ := (∇ N w) 0 * w 0 + (∇ N w) 1 * w 1 - 2 * ((w 0) ^ 2 + (w 1) ^ 2)
    let t₂ : ℝ := max 1 ((|b0| + 1) / a); have ht₂_ge1 : 1 ≤ t₂ := le_max_left _ _
    have hgrad_w0 : (∇ N w) 0 = 2 * w 0 - w 0 * (w 1) ^ 3 :=
      (by rw [hN_grad]; simp [conePerturbGrad, hw_norm]; ring)
    have hgw0 : (∇ N ex2WStar) 0 = 2 := (by rw [hN_grad, hg_wstar]; simp)
    have hgw1 : (∇ N ex2WStar) 1 = 0 := (by rw [hN_grad, hg_wstar]; simp)
    have hQ_eq : ⟪(1 : ℝ) • ∇ N w - t₂ • ∇ N ex2WStar, (1 : ℝ) • w - t₂ • ex2WStar⟫_ℝ -
        2 * N ex2WStar * ‖(1 : ℝ) • w - t₂ • ex2WStar‖ ^ 2 = a * t₂ + b0 := by
      rw [hNwstar, one_smul, one_smul, norm_sq_eq_coords, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
        hgw0, hgw1, ex2WStar_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
        mul_one]; dsimp [a, b0]; linear_combination (-t₂) * hgrad_w0
    have hQ_pos : 0 < a * t₂ + b0 := by
      have hat₂ : |b0| + 1 ≤ a * t₂ := by
        calc |b0| + 1 = a * ((|b0| + 1) / a) := by field_simp [ha_pos.ne']
          _ ≤ a * t₂ := mul_le_mul_of_nonneg_left (le_max_right _ _) ha_pos.le
      linarith [neg_abs_le b0]
    have hN_hom := neuralCorrelation_isPosHomog coneCexH_isPosHomogNetwork x y sqLoss
    have hsmul1 : ∇ N ((1 : ℝ) • w) = (1 : ℝ) • ∇ N w := (by simp)
    have hsmul2 : ∇ N (t₂ • ex2WStar) = t₂ • ∇ N ex2WStar := by
      have he := euler_gradient_smul hN_hom (zero_lt_one.trans_le ht₂_ge1) ex2WStar
      rwa [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one] at he
    exact ⟨w, hw_norm, hw_align, 1, zero_le_one, t₂, ht₂_ge1,
      by rw [hsmul1, hsmul2, hQ_eq]; exact hQ_pos, by rw [hQ_eq]; exact hQ_pos⟩

/-! ### 3. Deep Homogeneous Finite-Time Blowup for Unbounded Convex Loss -/

/-- Smooth convex linear loss $\ell(p, q) = -p$, unbounded below (`K = 1`). -/
def linLoss (p _q : ℝ) : ℝ := -p
theorem linLoss_def : linLoss = fun p _q ↦ -p := by rfl
@[simp, grind =] theorem linLoss_apply (p q : ℝ) : linLoss p q = -p := by rfl
private lemma deriv_linLoss (p q : ℝ) : deriv (fun u ↦ linLoss u q) p = -1 := by simp
private lemma isSmoothConvexLoss_linLoss {n : ℕ} (y : Fin n → ℝ) :
    IsSmoothConvexLoss linLoss y :=
  IsSmoothConvexLoss.of_contDiff_two (K := 1) zero_lt_one (fun _ ↦ contDiff_id.neg)
    (fun i _ ↦ by rw [funext fun u ↦ deriv_linLoss u (y i), deriv_const]; norm_num)
    (fun _ _ _ ↦ by rw [deriv_linLoss, deriv_linLoss]; norm_num)
private noncomputable def deepBlowupWeights :
    ∀ l : Fin 2, Matrix (Fin (bpDims l.succ)) (Fin (bpDims l.castSucc)) ℝ
  | ⟨0, _⟩ => Matrix.of fun i _ ↦ if i.val = 0 then Real.sqrt (2 / 3) else 0
  | ⟨1, _⟩ => Matrix.of fun _ j ↦ if j.val = 0 then Real.sqrt (1 / 3) else 0

/-- Balanced unit-norm second-order KKT direction $w_*$ for the 2-layer width-`![1, 2, 1]`
quadratic-activation `ffNet` (`W_1 = [\sqrt{2/3}, 0]^\top`, `W_2 = [\sqrt{1/3}, 0]`). -/
noncomputable def deepBlowupWStar : EuclideanSpace ℝ (Fin (ffTotalDim (![1, 2, 1] : Fin 3 → ℕ))) :=
  ffPack bpDims deepBlowupWeights
theorem ffUnpack_deepBlowupWStar (l : Fin 2) (i : Fin ((![1, 2, 1] : Fin 3 → ℕ) l.succ))
    (j : Fin ((![1, 2, 1] : Fin 3 → ℕ) l.castSucc)) :
    ffUnpack (![1, 2, 1] : Fin 3 → ℕ) deepBlowupWStar l i j = match l with
      | ⟨0, _⟩ => if i.val = 0 then Real.sqrt (2 / 3) else 0
      | ⟨1, _⟩ => if j.val = 0 then Real.sqrt (1 / 3) else 0 := by
  rw [show deepBlowupWStar = ffPack bpDims deepBlowupWeights from rfl, ffUnpack_ffPack]
  fin_cases l <;> rfl

private lemma maximalForwardTime_cubic_ray {N : ℕ}
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hv : LocallyLipschitz v)
    {wstar : EuclideanSpace ℝ (Fin N)} (hwstar : ‖wstar‖ = 1) {μ : ℝ} (hμ : 0 < μ)
    (hray : ∀ c > (0 : ℝ), v (c • wstar) = (μ * c ^ 2) • wstar) {a : ℝ} (ha : 0 < a) :
    maximalForwardTime v (a • wstar) = (((1 / a) / μ : ℝ) : WithTop ℝ) ∧
      ∀ t ∈ Ico (0 : ℝ) ((1 / a) / μ),
        maximalForwardSol v (a • wstar) t = (a / (1 - a * μ * t)) • wstar := by
  let Tb : ℝ := (1 / a) / μ; have hTb_pos : 0 < Tb := (by positivity)
  let r : ℝ → ℝ := fun s ↦ a / (1 - a * μ * s); let z := fun s ↦ r s • wstar
  have haμTb : a * μ * Tb = 1 := (by dsimp [Tb]; field_simp [ha.ne', hμ.ne'])
  have hden_pos : ∀ s < Tb, 0 < 1 - a * μ * s := fun s hs ↦ by
    linarith [mul_lt_mul_of_pos_left hs (mul_pos ha hμ)]
  have hz_sol : ∀ t ∈ Ico (0 : ℝ) Tb, ODE.IsLocalForwardODESol v univ (a • wstar) t z :=
    fun t ht ↦ ⟨ht.1, by simp [z, r], fun _ _ ↦ mem_univ _, fun s hs ↦ by
      have hdp := hden_pos s (hs.2.trans_lt ht.2)
      have hd_den : HasDerivAt (fun τ ↦ 1 - a * μ * τ) (-(a * μ)) s :=
        (by simpa using ((hasDerivAt_id' s).const_mul (a * μ)).const_sub 1)
      have hd_r : HasDerivAt r (μ * (r s) ^ 2) s := ((hasDerivAt_const s a).div hd_den
        hdp.ne').congr_deriv (by dsimp [r]; field_simp [hdp.ne']; ring)
      rw [show v (z s) = (μ * (r s) ^ 2) • wstar from hray (r s) (div_pos ha hdp)]
      exact (hd_r.smul_const wstar).hasDerivWithinAt⟩
  have heq_lt : ∀ t ∈ Ico (0 : ℝ) Tb, (t : WithTop ℝ) < maximalForwardTime v (a • wstar) ∧
      maximalForwardSol v (a • wstar) t = z t := fun t ht ↦ by
    obtain ⟨hlt, heq⟩ := maximalForwardSol_eqOn_of_isLocalForwardODESol hv (hz_sol t ht)
    exact ⟨hlt, (heq ⟨ht.1, le_rfl⟩).symm⟩
  have hge_Tb : (Tb : WithTop ℝ) ≤ maximalForwardTime v (a • wstar) := by
    cases hm : maximalForwardTime v (a • wstar) with
    | top => exact le_top
    | coe Tm =>
      rw [WithTop.coe_le_coe]; by_contra hlt; push Not at hlt
      have h1 := (heq_lt (max 0 ((Tm + Tb) / 2)) ⟨le_max_left _ _, max_lt hTb_pos (by linarith)⟩).1
      rw [hm, WithTop.coe_lt_coe] at h1; linarith [le_max_right 0 ((Tm + Tb) / 2)]
  have hnot_gt : ¬ ((Tb : WithTop ℝ) < maximalForwardTime v (a • wstar)) := fun hgt ↦ by
    let f : ℝ → ℝ := fun s ↦ (1 - a * μ * s) * ‖maximalForwardSol v (a • wstar) s‖
    have hf_cont : ContinuousOn f (Icc 0 Tb) :=
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
        (maximalForwardSol_continuousOn hv (a • wstar) hTb_pos.le hgt).norm
    have hf_lim : Tendsto f (𝓝[<] Tb) (𝓝 (f Tb)) :=
      (hf_cont Tb ⟨hTb_pos.le, le_rfl⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT hTb_pos) Ioo_subset_Icc_self)
    have hf_Tb : f Tb = 0 := (by dsimp [f]; rw [haμTb, sub_self, zero_mul])
    have hf_eq : f =ᶠ[𝓝[<] Tb] fun _ ↦ a := by
      filter_upwards [Ioo_mem_nhdsLT hTb_pos] with s hs; have hdp := hden_pos s hs.2
      dsimp [f]; rw [(heq_lt s ⟨hs.1.le, hs.2⟩).2]; dsimp [z, r]
      rw [norm_smul, Real.norm_of_nonneg (div_pos ha hdp).le, hwstar, mul_one,
        mul_div_cancel₀ _ hdp.ne']
    exact ha.ne' (tendsto_nhds_unique (hf_Tb ▸ hf_lim) (tendsto_const_nhds.congr' hf_eq.symm)).symm
  exact ⟨le_antisymm (not_lt.mp hnot_gt) hge_Tb, fun t ht ↦ (heq_lt t ht).2⟩

/-- Without lower boundedness of the loss, gradient flow on a genuine 2-layer `ffNet` (`M = 2`,
`dims = ![1, 2, 1]`, `p = 2`, `α = 1`, `L = 3 > 2`) with smooth convex `linLoss` initialized near
`deepBlowupWStar ∈ stableSet` blows up in finite time `(1 / δ ^ (L - 2)) / (L (L - 2) N(w_*))`. -/
theorem errata_deep_unbounded_loss_blowup :
    let H : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin (ffTotalDim (![1, 2, 1] : Fin 3 → ℕ))) → ℝ :=
      fun z w ↦ ffNet (M := 2) (dims := ![1, 2, 1]) rfl (polyLeakyReLU 1 2) z w
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]; let y : Fin 1 → ℝ := ![1]
    IsPosHomogNetwork H 3 ∧ IsSmoothConvexLoss linLoss y ∧
      IsSecondOrderKKT (neuralCorrelation H x y linLoss) (2 / Real.sqrt 3) deepBlowupWStar ∧
      0 < neuralCorrelation H x y linLoss deepBlowupWStar ∧
      deepBlowupWStar ∈ stableSet H x y linLoss deepBlowupWStar ∧
      ∀ δ > (0 : ℝ), gfMaxTime H x y linLoss (δ • deepBlowupWStar) = (((1 / δ ^ ((3 : ℝ) - 2)) /
        (3 * (3 - 2) * neuralCorrelation H x y linLoss deepBlowupWStar) : ℝ) : WithTop ℝ) := by
  intro H x y; have hℓ : IsSmoothConvexLoss linLoss y := isSmoothConvexLoss_linLoss y
  have hH : IsPosHomogNetwork H 3 := by
    have h0 := ffNet_isPosHomogNetwork (M := 2) (dims := ![1, 2, 1]) le_rfl rfl 1 (Or.inl le_rfl)
    rwa [show (ffHomogDeg 2 2 : ℝ) = 3 by rw [(by decide : ffHomogDeg 2 2 = 3)]; norm_num] at h0
  let l0 : Fin 2 := 0; let l1 : Fin 2 := 1
  let i02 : Fin (bpDims l0.succ) := ⟨0, by decide⟩; let i12 : Fin (bpDims l0.succ) := ⟨1, by decide⟩
  let j01 : Fin (bpDims l0.castSucc) := ⟨0, by decide⟩
  let r01 : Fin (bpDims l1.succ) := ⟨0, by decide⟩
  let s02 : Fin (bpDims l1.castSucc) := ⟨0, by decide⟩
  let s12 : Fin (bpDims l1.castSucc) := ⟨1, by decide⟩
  let idx00 := ffIdxEquiv bpDims ⟨0, (i02, j01)⟩; let idx01 := ffIdxEquiv bpDims ⟨0, (i12, j01)⟩
  let idx10 := ffIdxEquiv bpDims ⟨1, (r01, s02)⟩; let idx11 := ffIdxEquiv bpDims ⟨1, (r01, s12)⟩
  let pr (k : Fin (ffTotalDim bpDims)) : Ebp →L[ℝ] ℝ := EuclideanSpace.proj k
  let c00 := pr idx00; let c01 := pr idx01; let c10 := pr idx10; let c11 := pr idx11
  let e00 := EuclideanSpace.single idx00 (1 : ℝ); let e01 := EuclideanSpace.single idx01 (1 : ℝ)
  let e10 := EuclideanSpace.single idx10 (1 : ℝ); let e11 := EuclideanSpace.single idx11 (1 : ℝ)
  let N := neuralCorrelation H x y linLoss
  have hH_eval : ∀ w, H (x 0) w = c10 w * (c00 w) ^ 2 + c11 w * (c01 w) ^ 2 := fun w ↦ by
    let z0 : EuclideanSpace ℝ (Fin (bpDims 0)) := x 0
    refine (ffNet_apply (M := 2) (dims := bpDims) (by decide) (polyLeakyReLU 1 2) z0 w).trans ?_
    rw [ffLayerAct_succ (l' := 1)]; simp only [Nat.reduceAdd, lt_self_iff_false, ↓reduceIte]
    simp_rw [ffLayerAct_succ (l' := 0)]
    simp only [Nat.reduceAdd, Nat.one_lt_ofNat, ↓reduceIte, ffLayerAct_zero, polyLeakyReLU_apply,
      one_mul, max_self, ffUnpack_apply]
    change ∑ a : Fin 2, w (ffIdxEquiv bpDims ⟨1, (r01, a)⟩) *
      (∑ r : Fin 1, w (ffIdxEquiv bpDims ⟨0, (a, r)⟩) * (x 0) r) ^ 2 = _
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, x, Matrix.cons_val_zero, Fin.isValue, mul_one]
    rfl
  have hN_eq : ∀ w, N w = c10 w * (c00 w) ^ 2 + c11 w * (c01 w) ^ 2 := fun w ↦ by
    change neuralCorrelation H x y linLoss w = _
    rw [neuralCorrelation_apply, Fin.sum_univ_one, deriv_linLoss, neg_neg, one_mul, hH_eval]
  have hvf_eq : (fun w ↦ -trainingLossGrad H x y linLoss w) = fun w ↦ ∇ N w := funext fun w ↦ by
    change -trainingLossGrad H x y linLoss w = ∇ (neuralCorrelation H x y linLoss) w
    rw [trainingLossGrad_apply, neuralCorrelation_gradient_eq hH x y linLoss w, Fin.sum_univ_one,
      Fin.sum_univ_one, deriv_linLoss, deriv_linLoss]; simp
  have hinner4 : ∀ u v : Ebp,
      ⟪u, v⟫_ℝ = c00 u * c00 v + c01 u * c01 v + c10 u * c10 v + c11 u * c11 v := fun u v ↦ by
    conv_lhs => rw [← ffPack_ffUnpack bpDims u, ← ffPack_ffUnpack bpDims v]
    rw [inner_ffPack]; simp_rw [ffUnpack_apply]; rw [Fin.sum_univ_two]
    change (∑ i : Fin 2, ∑ j : Fin 1, _) + (∑ i : Fin 1, ∑ j : Fin 2, _) = _
    simp only [Fin.sum_univ_two, Fin.sum_univ_one]
    change c00 u * c00 v + c01 u * c01 v + (c10 u * c10 v + c11 u * c11 v) = _; ring
  have hdecomp : ∀ u, u = c00 u • e00 + c01 u • e01 + c10 u • e10 + c11 u • e11 := fun u ↦
    ext_inner_right ℝ fun v ↦ by rw [hinner4]; simp [e00, e01, e10, e11, c00, c01, c10, c11, pr,
      inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  let hup := ffUnpack_apply bpDims deepBlowupWStar
  have hw00 : c00 deepBlowupWStar = Real.sqrt (2 / 3) := (hup 0 i02 j01).symm.trans
    (by simpa [i02] using ffUnpack_deepBlowupWStar 0 i02 j01)
  have hw01 : c01 deepBlowupWStar = 0 := (hup 0 i12 j01).symm.trans
    (by simpa [i12] using ffUnpack_deepBlowupWStar 0 i12 j01)
  have hw10 : c10 deepBlowupWStar = Real.sqrt (1 / 3) := (hup 1 r01 s02).symm.trans
    (by simpa [s02] using ffUnpack_deepBlowupWStar 1 r01 s02)
  have hw11 : c11 deepBlowupWStar = 0 := (hup 1 r01 s12).symm.trans
    (by simpa [s12] using ffUnpack_deepBlowupWStar 1 r01 s12)
  have hwstar_norm : ‖deepBlowupWStar‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg deepBlowupWStar])
    rw [← real_inner_self_eq_norm_sq, hinner4, hw00, hw01, hw10, hw11]
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / 3),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / 3)]
  have hNwstar : N deepBlowupWStar = 2 / (3 * Real.sqrt 3) := by
    rw [hN_eq, hw00, hw01, hw10, hw11, Real.sq_sqrt (by positivity),
      Real.sqrt_div zero_le_one 3, Real.sqrt_one]; ring
  have hNpos : 0 < N deepBlowupWStar := (by rw [hNwstar]; positivity)
  have hgrad_N : ∀ w, ∇ N w = (2 * c00 w * c10 w) • e00 + (2 * c01 w * c11 w) • e01 +
      (c00 w ^ 2) • e10 + (c01 w ^ 2) • e11 := fun w ↦ by
    refine HasGradientAt.gradient ?_; rw [funext hN_eq, hasGradientAt_iff_hasFDerivAt]
    have hd1 := (c10.hasFDerivAt (x := w)).mul ((c00.hasFDerivAt (x := w)).pow 2)
    have hd2 := (c11.hasFDerivAt (x := w)).mul ((c01.hasFDerivAt (x := w)).pow 2)
    refine (hd1.add hd2).congr_fderiv ?_; ext b; rw [InnerProductSpace.toDual_apply_apply]
    simp only [e00, e01, e10, e11, c00, c01, c10, c11, pr, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul, add_apply, smul_apply,
      PiLp.proj_apply, smul_eq_mul, Nat.reduceSub, pow_one]; ring
  have hgrad_wstar : ∇ N deepBlowupWStar = (2 * (1 / Real.sqrt 3)) • deepBlowupWStar := by
    rw [hgrad_N]; conv_rhs => rw [hdecomp deepBlowupWStar]
    simp only [smul_add, smul_smul, hw00, hw01, hw10, hw11, mul_zero, zero_pow two_ne_zero,
      zero_smul, add_zero]
    rw [Real.sq_sqrt (by positivity), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3,
      Real.sqrt_div zero_le_one 3, Real.sqrt_one]
    have h23 : (2 / 3 : ℝ) = 2 * (1 / Real.sqrt 3) * (1 / Real.sqrt 3) := by
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 3 ≠ 0 := (by positivity); field_simp [hne]; linarith
    rw [h23]; congr 1; congr 1; ring
  have hkkt : IsSecondOrderKKT N (2 / Real.sqrt 3) deepBlowupWStar := by
    have hcd_N : ContDiff ℝ 2 N := (funext hN_eq) ▸
      (((c10.contDiff (n := 2)).mul ((c00.contDiff (n := 2)).pow 2)).add
        ((c11.contDiff (n := 2)).mul ((c01.contDiff (n := 2)).pow 2)))
    let H_op := ((2 * c10 deepBlowupWStar) • c00 + (2 * c00 deepBlowupWStar) • c10).smulRight e00 +
      ((2 * c00 deepBlowupWStar) • c00).smulRight e10
    have hgrad_fd : HasFDerivAt (∇ N) H_op deepBlowupWStar := by
      rw [funext hgrad_N]
      have hd00 : HasFDerivAt (fun w ↦ 2 * c00 w * c10 w)
          ((2 * c10 deepBlowupWStar) • c00 + (2 * c00 deepBlowupWStar) • c10) deepBlowupWStar :=
        ((c00.hasFDerivAt.const_mul 2).mul c10.hasFDerivAt).congr_fderiv (by ext b; simp; ring)
      have hd01 : HasFDerivAt (fun w ↦ 2 * c01 w * c11 w) 0 deepBlowupWStar :=
        ((c01.hasFDerivAt.const_mul 2).mul c11.hasFDerivAt).congr_fderiv
          (by ext b; simp [hw01, hw11])
      have hd10 : HasFDerivAt (fun w ↦ c00 w ^ 2) ((2 * c00 deepBlowupWStar) • c00)
          deepBlowupWStar := (c00.hasFDerivAt.pow 2).congr_fderiv (by ext b; simp)
      have hd11 : HasFDerivAt (fun w ↦ c01 w ^ 2) 0 deepBlowupWStar :=
        (c01.hasFDerivAt.pow 2).congr_fderiv (by ext b; simp [hw01])
      exact ((((hd00.smul_const e00).add (hd01.smul_const e01)).add
        (hd10.smul_const e10)).add (hd11.smul_const e11)).congr_fderiv (by ext b; simp [H_op])
    refine ⟨hcd_N.contDiffAt, by positivity, 1 / Real.sqrt 3, hwstar_norm, hgrad_wstar,
      fun b _ hbo ↦ ?_⟩
    rw [fderiv_two_eq_inner_fderiv_gradient hgrad_fd.differentiableAt, hgrad_fd.fderiv]
    have hb10 : c10 b = -Real.sqrt 2 * c00 b := by
      rw [hinner4, hw00, hw01, hw10, hw11, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3,
        Real.sqrt_div zero_le_one 3, Real.sqrt_one] at hbo
      have hne : Real.sqrt 3 ≠ 0 := (by positivity); field_simp [hne] at hbo; linarith
    rw [show ⟪H_op b, b⟫_ℝ = (2 * c10 deepBlowupWStar * c00 b +
        2 * c00 deepBlowupWStar * c10 b) * c00 b + (2 * c00 deepBlowupWStar * c00 b) * c10 b by
      simp [H_op, e00, e10, c00, c10, pr, inner_add_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left],
      hw00, hw10, hb10, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3,
      Real.sqrt_div zero_le_one 3, Real.sqrt_one]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hquad_eq : (2 * (1 / Real.sqrt 3) * c00 b +
          2 * (Real.sqrt 2 / Real.sqrt 3) * (-Real.sqrt 2 * c00 b)) * c00 b +
        2 * (Real.sqrt 2 / Real.sqrt 3) * c00 b * (-Real.sqrt 2 * c00 b) =
        -(6 / Real.sqrt 3) * (c00 b) ^ 2 := by
      have hne : Real.sqrt 3 ≠ 0 := (by positivity)
      field_simp [hne]; linear_combination (-4 * (c00 b) ^ 2) * hsq2
    rw [hquad_eq, show (2 : ℝ) * (1 / Real.sqrt 3) = 2 / Real.sqrt 3 by ring]
    linarith [show 0 ≤ (6 / Real.sqrt 3) * (c00 b) ^ 2 by positivity]
  have hv_lip := neuralCorrelation_locallyLipschitz_grad hH x y linLoss
  let μ : ℝ := 3 * N deepBlowupWStar; have hμ_pos : 0 < μ := (by positivity)
  have hray : ∀ c > (0 : ℝ), ∇ N (c • deepBlowupWStar) = (μ * c ^ 2) • deepBlowupWStar :=
    fun c hc ↦ by
    have heul := euler_gradient_smul (neuralCorrelation_isPosHomog hH x y linLoss) hc
      deepBlowupWStar
    rw [heul, hgrad_wstar, show (2 * (1 / Real.sqrt 3) : ℝ) = μ by dsimp [μ]; rw [hNwstar]; ring,
      show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, smul_smul, mul_comm]
  refine ⟨hH, hℓ, hkkt, hNpos, ?_, ?_⟩
  · obtain ⟨hmax1, hsol1⟩ := maximalForwardTime_cubic_ray hv_lip hwstar_norm hμ_pos hray zero_lt_one
    rw [mem_stableSet_iff]; refine ⟨hwstar_norm, ?_⟩
    change Tendsto (fun t ↦ ‖maximalForwardSol (fun u ↦ ∇ N u) deepBlowupWStar t‖⁻¹ •
        maximalForwardSol (fun u ↦ ∇ N u) deepBlowupWStar t)
      (ncfApproachFilter (maximalForwardTime (fun u ↦ ∇ N u) deepBlowupWStar)) (𝓝 deepBlowupWStar)
    rw [one_smul] at hmax1 hsol1; rw [hmax1, ncfApproachFilter_coe]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by positivity : 0 < (1 / (1 : ℝ)) / μ)] with t ht
    rw [hsol1 t ⟨ht.1.le, ht.2⟩]
    have hden : 0 < 1 - 1 * μ * t := by
      have : 1 * μ * t < 1 * μ * ((1 / 1) / μ) := mul_lt_mul_of_pos_left ht.2 (by positivity)
      have h1 : (1 : ℝ) * μ * ((1 / 1) / μ) = 1 := (by field_simp [hμ_pos.ne']); linarith
    have hr_pos : 0 < (1 : ℝ) / (1 - 1 * μ * t) := div_pos zero_lt_one hden
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hwstar_norm, mul_one, smul_smul,
      inv_mul_cancel₀ hr_pos.ne', one_smul]
  · intro δ hδ
    change maximalForwardTime (fun w ↦ -trainingLossGrad H x y linLoss w) (δ • deepBlowupWStar) =
      (((1 / δ ^ ((3 : ℝ) - 2)) / (3 * (3 - 2) * N deepBlowupWStar) : ℝ) : WithTop ℝ)
    rw [hvf_eq, (maximalForwardTime_cubic_ray hv_lip hwstar_norm hμ_pos hray hδ).1]
    congr 1; dsimp [μ]; rw [show ((3 : ℝ) - 2) = 1 by norm_num, Real.rpow_one]; ring

/-! ### 4. Finite-Time Backward Blowup (`L = 2`, `sqLoss`) -/

/-- For `ex2H` (`L = 2`) and `sqLoss` on `(ex2DataX, ex2DataY)`, no local ODE solution of
`\dot{u} = -\nabla \mathcal{L}(u)` exists on `[-1, 1]` through `u(0) = (3, 0)`. -/
theorem errata_err_bd_gf_backward_blowup :
    IsPosHomogNetwork ex2H 2 ∧ IsSmoothConvexLoss sqLoss ex2DataY ∧
      ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 2), u 0 = WithLp.toLp 2 ![3, 0] ∧
        ODE.IsLocalODESolIcc
          (fun w ↦ -trainingLossGrad ex2H ex2DataX ex2DataY sqLoss w) univ (-1) 1 u := by
  refine ⟨ex2H_isPosHomogNetwork, isSmoothConvexLoss_sqLoss ex2DataY, ?_⟩; rintro ⟨u, hu0, hu_sol⟩
  have hw_sol : ODE.IsLocalODESolIcc (trainingLossGrad ex2H ex2DataX ex2DataY sqLoss)
      univ 0 1 (fun s ↦ u (-s)) := by
    have hrev := (hu_sol.restrict_Icc le_rfl (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one).timeReverse
    rwa [show (-(fun w ↦ -trainingLossGrad ex2H ex2DataX ex2DataY sqLoss w)) =
      trainingLossGrad ex2H ex2DataX ex2DataY sqLoss by ext w; simp, neg_zero, neg_neg] at hrev
  let v : ℝ → ℝ := fun s ↦ u (-s) 0; have hv0 : v 0 = 3 := (by dsimp [v]; rw [neg_zero, hu0]; simp)
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hv_cont : ContinuousOn v (Icc 0 1) := p0.continuous.comp_continuousOn hw_sol.continuousOn
  have hv_deriv : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt v (4 * v s * (v s ^ 2 - 4)) (Ici s) s := fun s hs ↦
    (p0.hasFDerivAt.comp_hasDerivWithinAt s (hw_sol.hasDerivWithinAt_Ici hs)).congr_deriv
      (by change (trainingLossGrad ex2H ex2DataX ex2DataY sqLoss (u (-s))) 0 = _
          rw [ex_2hm_trainingLossGrad]; rfl)
  have hv_gt : ∀ s ∈ Icc (0 : ℝ) 1, 5 / 2 < v s := by
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | v s ≤ 5 / 2}
    have hS_empty : S = ∅ := by
      by_contra hne; obtain ⟨s', hs'⟩ := nonempty_iff_ne_empty.mpr hne; let s0 := sInf S
      have hmem : s0 ∈ S := (hv_cont.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic).csInf_mem ⟨s', hs'⟩ ⟨0, fun _ h ↦ h.1.1⟩
      have hs0_pos : 0 < s0 := lt_of_le_of_ne hmem.1.1 fun h0 ↦ by
        have := hmem.2; rw [← h0, hv0] at this; norm_num at this
      have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -v s) (lam := 0)
        ((hv_cont.mono (Icc_subset_Icc_right hmem.1.2)).neg)
        (fun s hs ↦ (hv_deriv s ⟨hs.1, hs.2.trans_le hmem.1.2⟩).neg)
        (fun s hs ↦ by
          have hgt : 5 / 2 < v s := by
            by_contra hle; exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
              ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hle⟩)
          nlinarith) ⟨hs0_pos.le, le_rfl⟩
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, hv0] at hgron; linarith [hmem.2]
    intro s hs; by_contra hle; have hm : s ∈ S := ⟨hs, not_lt.mp hle⟩; rw [hS_empty] at hm; exact hm
  let g : ℝ → ℝ := fun s ↦ 1 / (v s) ^ 2 + 2 * s
  have hg_cont : ContinuousOn g (Icc 0 1) := (continuousOn_const.div (hv_cont.pow 2) fun s hs ↦
    pow_ne_zero 2 (by linarith [hv_gt s hs])).add (continuousOn_const.mul continuousOn_id)
  have hg_d : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt g (-(2 * (4 * v s * (v s ^ 2 - 4)) / (v s) ^ 3) + 2) (Ici s) s :=
    fun s hs ↦ by
      have hvp : 0 < v s := (by linarith [hv_gt s (Ico_subset_Icc_self hs)])
      have hinv_d := (hasDerivWithinAt_const s (Ici s) (1 : ℝ)).div ((hv_deriv s hs).pow 2)
        (pow_ne_zero 2 hvp.ne')
      have hlin_d : HasDerivWithinAt (fun τ : ℝ ↦ 2 * τ) 2 (Ici s) s :=
        (by simpa using ((hasDerivAt_id' s).const_mul 2).hasDerivWithinAt)
      refine (hinv_d.add hlin_d).congr_deriv ?_
      simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hvp.ne']; ring
  have hg_le : ∀ s ∈ Ico (0 : ℝ) 1,
      -(2 * (4 * v s * (v s ^ 2 - 4)) / (v s) ^ 3) + 2 ≤ -0 * g s := fun s hs ↦ by
    have hgt : 5 / 2 < v s := hv_gt s (Ico_subset_Icc_self hs)
    linarith [(le_div_iff₀ (pow_pos (by linarith : 0 < v s) 3)).mpr
      (by nlinarith : 2 * (v s) ^ 3 ≤ 2 * (4 * v s * (v s ^ 2 - 4)))]
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hg_cont hg_d hg_le
    ⟨zero_le_one, le_rfl⟩
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hgron
  have hg0 : g 0 = 1 / 9 := (by dsimp [g]; rw [hv0]; norm_num)
  linarith [show 2 ≤ g 1 by dsimp [g]; linarith [div_nonneg zero_le_one (sq_nonneg (v 1))]]

/-! ### 5. Typographical and Asymptotic Source Discrepancies -/

/-- Witness that for `ex2H` (`L = 2`), `ex2H z (c • w) ≠ c ^ (2 - 1) * ex2H z w` whereas
`∇ (ex2H z) (c • w) = c ^ (2 - 1) • ∇ (ex2H z) w`. -/
theorem errata_euler_thm_typo :
    IsPosHomogNetwork ex2H 2 ∧
      ex2H ex2WStar ((2 : ℝ) • ex2WStar) ≠ (2 : ℝ) ^ ((2 : ℝ) - 1) * ex2H ex2WStar ex2WStar ∧
      ∇ (ex2H ex2WStar) ((2 : ℝ) • ex2WStar) =
        (2 : ℝ) ^ ((2 : ℝ) - 1) • ∇ (ex2H ex2WStar) ex2WStar :=
  ⟨ex2H_isPosHomogNetwork, by simp [ex2H_apply]; norm_num,
    euler_gradient_smul (ex2H_isPosHomogNetwork.posHomog ex2WStar) zero_lt_two ex2WStar⟩

/-- Refutation of an `O(δ ^ 10)` saddle-approach bound at `κ = 1` along `gfSol` from `δ • ex2W0` at
`t_esc δ = log(1 / δ) / 4 + log(1 / δ) / (2 N(w_*))`, where `2 - gfSol ... 0 = Θ(δ ^ 8)`. -/
theorem errata_ex_2hm_delta10_false :
    let Nstar := neuralCorrelation ex2H ex2DataX ex2DataY sqLoss ex2WStar
    let t_esc := fun δ : ℝ ↦ Real.log (1 / δ) / 4 + Real.log (1 / δ) / (2 * Nstar)
    ¬ ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      |gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) (t_esc δ) 0 - 2| ≤ C * δ ^ 10 := by
  intro Nstar t_esc; rintro ⟨C, hC, δ₀, hδ₀, hbd⟩
  let δ : ℝ := min (1 / 2) (min (δ₀ / 2) (1 / (C + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hδ₀) (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _; have hδ_lt1 : δ < 1 := hδ_half.trans_lt (by norm_num)
  have hδ_lt_δ₀ : δ < δ₀ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
  have hC_δ2 : C * δ ^ 2 ≤ 1 := by
    have hle : δ * (C + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith [hδ_pos, hδ_lt1, hC]
  have hNstar : Nstar = 8 := ex_2hm_ncf_wstar
  have ht_nn : 0 ≤ t_esc δ := by
    dsimp [t_esc]; rw [hNstar]
    have hln : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_lt1.le)
    positivity
  have hsol := ex_2hm_gfSol_w0 ⟨hδ_pos, hδ_lt1⟩ ht_nn
  have hexp32 : Real.exp (-32 * t_esc δ) = δ ^ 10 := by
    rw [show -32 * t_esc δ = (10 : ℕ) * Real.log δ by
      dsimp [t_esc]; rw [hNstar, one_div, Real.log_inv]; norm_num; ring,
      Real.exp_nat_mul, Real.exp_log hδ_pos]
  let u : ℝ := (8 - δ ^ 2) * δ ^ 8
  have hu_ge : 7 * δ ^ 8 ≤ u :=
    mul_le_mul_of_nonneg_right (by nlinarith [hδ_pos, hδ_half]) (by positivity)
  have hu_le1 : u ≤ 1 :=
    (mul_le_mul (b := 8) (d := (1 / 2 : ℝ) ^ 8) (by nlinarith [sq_nonneg δ])
      (pow_le_pow_left₀ hδ_pos.le hδ_half 8) (by positivity) (by norm_num)).trans (by norm_num)
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hw0_eq : gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) (t_esc δ) 0 =
      2 / Real.sqrt (1 + u) := by
    rw [hsol]; change 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t_esc δ)) =
      2 / Real.sqrt (1 + u)
    rw [hexp32, show δ ^ 2 + (8 - δ ^ 2) * δ ^ 10 = δ ^ 2 * (1 + u) by dsimp [u]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ_pos.le]; field_simp [hδ_pos.ne']
  have hw0_ub : 2 / Real.sqrt (1 + u) ≤ 2 - u / 3 := by
    have h1 : 2 / Real.sqrt (1 + u) ≤ 2 / (1 + u / 3) := div_le_div_of_nonneg_left zero_le_two
      (by positivity) (Real.le_sqrt_of_sq_le (by nlinarith [hu_pos, hu_le1]))
    exact h1.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith [hu_pos, hu_le1]))
  have hlow : 2 * δ ^ 8 ≤ |gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) (t_esc δ) 0 - 2| := by
    rw [hw0_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hhigh : |gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) (t_esc δ) 0 - 2| ≤ δ ^ 8 :=
    (hbd δ ⟨hδ_pos, hδ_lt_δ₀⟩).trans (by
      calc C * δ ^ 10 = (C * δ ^ 2) * δ ^ 8 := by ring
        _ ≤ 1 * δ ^ 8 := mul_le_mul_of_nonneg_right hC_δ2 (by positivity)
        _ = δ ^ 8 := one_mul _)
  linarith [pow_pos hδ_pos 8]

/-- Witness that `ncfSol` initialized at `ex2W0` does not equal `(√2, √2)` at `t = 0`. -/
theorem errata_ex_2hm_ncf_init_typo :
    ncfSol ex2H ex2DataX ex2DataY sqLoss ex2W0 0 ≠
      WithLp.toLp 2 ![Real.sqrt 2, Real.sqrt 2] := by
  rw [ncfSol_zero]; intro h
  have hmul := congrArg (· * Real.sqrt 2) (congrArg (fun v : E2 ↦ v 0) h)
  simp only [ex2W0_apply, Matrix.cons_val_zero] at hmul
  rw [one_div_mul_cancel (by positivity), Real.mul_self_sqrt zero_le_two] at hmul; norm_num at hmul

/-- Witness that for `g(0) = (T - 0) ^ (1 / (L - 2)) • w_*` (`‖w_*‖ = 1`), `‖g(0)‖ ^ (L - 2) = T`
rather than `1 / T`. -/
theorem errata_rate_ineq_g0_typo :
    let L : ℝ := 3; let T : ℝ := 2
    0 < T ∧ ‖ex2WStar‖ = 1 ∧
      ‖(T - 0) ^ (1 / (L - 2)) • ex2WStar‖ ^ (L - 2) = T ∧ T ≠ 1 / T := by
  have hw : ‖ex2WStar‖ = 1 := (by rw [EuclideanSpace.norm_eq]; simp)
  refine ⟨zero_lt_two, hw, ?_, by norm_num⟩; norm_num [norm_smul, hw]

/-- Witness that replacing `L (L - 2) N(w_*)` by `L (L - 2 N(w_*))` in the deep escape-time
denominator reverses the asymptotic dominance inequality when `L - 2 N(w_*) < 0`. -/
theorem errata_remark_diff_escape_denom_typo :
    let L : ℝ := 3; let Nbar : ℝ := 2; let κ : ℝ := 1; let ε : ℝ := 1
    2 < L ∧ 0 < Nbar ∧ 0 < κ ∧ 0 < ε ∧ ∀ δ ∈ Ioo (0 : ℝ) 1,
      (1 / δ ^ (L - 2)) / (L * (L - 2 * Nbar)) < Real.log (1 / (δ * ε)) / κ := by
  refine ⟨by norm_num, zero_lt_two, zero_lt_one, zero_lt_one, fun δ hδ ↦ ?_⟩
  have hlhs : (1 / δ ^ ((3 : ℝ) - 2)) / ((3 : ℝ) * (3 - 2 * 2)) < 0 := by
    rw [show ((3 : ℝ) - 2) = 1 by norm_num, Real.rpow_one,
      show ((3 : ℝ) * (3 - 2 * 2)) = -3 by norm_num]
    exact div_neg_of_pos_of_neg (div_pos zero_lt_one hδ.1) (by norm_num)
  exact hlhs.trans (by rw [mul_one, div_one]; exact Real.log_pos ((one_lt_div hδ.1).mpr hδ.2))

end Papers.arxiv_2502_15952
