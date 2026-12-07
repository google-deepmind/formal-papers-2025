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

public import Papers.arxiv_2502_15952.TwoHomogeneous
public import Papers.arxiv_2502_15952.ZeroKKTExample

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Two-Homogeneous Concrete Example and Non-Vacuity (`ex_2hm`, `fig:psi_p_ex`)

Formalization of Example `\label{ex_2hm}` (Section `\label{sec_2hm}`, Figure `\label{fig:psi_p_ex}`,
and Appendix `\label{additonal_results}`) and the intended-domain joint non-vacuity witness for
`main_thm_twoHomog` from Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `ex2H`, `ex2DataX`, `ex2DataY`, `ex2WStar`, `ex2W0`: concrete 2-homogeneous network and
  2-point square-loss dataset from `\label{ex_2hm}`.
* `ex_2hm_kkt`, `ex_2hm_ncfSol`, `ex_2hm_stableSet`, `ex_2hm_gfSol_w0`, `ex_2hm_gfSol_wstar`,
  `ex_2hm_escapeLimit`, `ex_2hm_limits_distinct`, `ex_2hm_asymptotics`: exact ODE trajectories,
  distinct saddle `(2, 0)` vs. global minimum `(2, 1)` limits, and exact asymptotic rates.
* `main_thm_twoHomog_nonvacuous`: joint non-vacuity witness for `main_thm_twoHomog`.

## Source correspondence

* `sample.tex`:
  - Ex. `\label{ex_2hm}` (lines 288–319, Fig. `\label{fig:psi_p_ex}`, App. lines 2579–2597).

## Formalization Notes

* Inside Example `\label{ex_2hm}`, line 316 writes `2 - O(\delta^{10})` for the first coordinate
  at `t = \ln(\kappa/\delta)/4 + \ln(\kappa/\delta)/(2\mathcal{N}(w_*))`, whereas canceling
  `\delta^2` in `\sqrt{\delta^2 + (8-\delta^2)(\delta/\kappa)^{10}}` yields
  `2 - \Theta(\delta^8)` (`ex_2hm_asymptotics`); similarly, inside the proof (line 2580),
  `\bm{\phi}(t, \mathbf{w}_0) = (\sqrt{2} e^{16t}, \sqrt{2} e^{4t})` has factor `\sqrt{2}` in
  place of `1/\sqrt{2}` for `\mathbf{w}_0 = (1/\sqrt{2}, 1/\sqrt{2})` (`ex_2hm_ncfSol`).
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section Example2HM

private lemma tendsto_eucl2 {α : Type*} {F : Filter α} {f : α → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} (h0 : Tendsto (fun s ↦ f s 0) F (𝓝 (v 0)))
    (h1 : Tendsto (fun s ↦ f s 1) F (𝓝 (v 1))) : Tendsto f F (𝓝 v) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have heq : ∀ u : EuclideanSpace ℝ (Fin 2), u = (u 0) • e0 + (u 1) • e1 := fun u ↦ by
    ext i; fin_cases i <;> simp [e0, e1]
  rw [show f = fun s ↦ (f s 0) • e0 + (f s 1) • e1 from funext fun s ↦ heq (f s), heq v]
  exact (h0.smul_const e0).add (h1.smul_const e1)

private lemma hasDerivAt_eucl2 {y : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hd0 : HasDerivAt (fun τ ↦ y τ 0) (v 0) s)
    (hd1 : HasDerivAt (fun τ ↦ y τ 1) (v 1) s) :
    HasDerivAt y v s := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have heq : ∀ u : EuclideanSpace ℝ (Fin 2), u = (u 0) • e0 + (u 1) • e1 := fun u ↦ by
    ext i; fin_cases i <;> simp [e0, e1]
  have hsum : HasDerivAt (fun τ ↦ (y τ 0) • e0 + (y τ 1) • e1) ((v 0) • e0 + (v 1) • e1) s :=
    (hd0.smul_const e0).add (hd1.smul_const e1)
  exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ heq (y τ))).congr_deriv
    (heq v).symm

/-- Two-homogeneous network $\mathcal{H}(z; w) = w_0^2 z_0 + w_1^2 z_1$ (`ex_2hm`). -/
def ex2H (z w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (w 0) ^ 2 * z 0 + (w 1) ^ 2 * z 1

theorem ex2H_def (z w : EuclideanSpace ℝ (Fin 2)) :
    ex2H z w = (w 0) ^ 2 * z 0 + (w 1) ^ 2 * z 1 := rfl

@[simp, grind =]
theorem ex2H_apply (z w : EuclideanSpace ℝ (Fin 2)) :
    ex2H z w = (w 0) ^ 2 * z 0 + (w 1) ^ 2 * z 1 := rfl

private lemma hasGradientAt_ex2H (z w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (ex2H z) (WithLp.toLp 2 ![2 * w 0 * z 0, 2 * w 1 * z 1]) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 := (EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hp1 := (EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hsum := ((hp0.pow 2).mul_const (z 0)).add ((hp1.pow 2).mul_const (z 1))
  refine hsum.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [add_apply, smul_apply, PiLp.proj_apply, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  ring

theorem ex2H_gradient_eq (z w : EuclideanSpace ℝ (Fin 2)) :
    ∇ (ex2H z) w = WithLp.toLp 2 ![2 * w 0 * z 0, 2 * w 1 * z 1] :=
  (hasGradientAt_ex2H z w).gradient

theorem ex2H_isPosHomogNetwork : IsPosHomogNetwork ex2H 2 where
  deg_ge_two := le_rfl
  posHomog z c _ w := by
    simp only [ex2H_apply, PiLp.smul_apply, smul_eq_mul, Real.rpow_two]
    ring
  differentiable z w := (hasGradientAt_ex2H z w).differentiableAt
  locallyLipschitz_grad z := by
    have heq : (fun w ↦ ∇ (ex2H z) w) =
        fun w ↦ WithLp.toLp 2 ![2 * w 0 * z 0, 2 * w 1 * z 1] :=
      funext (ex2H_gradient_eq z)
    rw [heq]
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ WithLp.toLp 2 ![2 * w 0 * z 0, 2 * w 1 * z 1]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }
    change LocallyLipschitz (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    exact L.lipschitzWith.locallyLipschitz

/-- Training inputs $x_0 = (1, 0), x_1 = (0, 1)$ of Example `ex_2hm`. -/
noncomputable def ex2DataX : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

theorem ex2DataX_def :
    ex2DataX = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := rfl

@[simp, grind =]
theorem ex2DataX_apply (i : Fin 2) :
    ex2DataX i = (![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] :
      Fin 2 → EuclideanSpace ℝ (Fin 2)) i := rfl

/-- Training targets $y = (4, 1)$ of Example `ex_2hm`. -/
def ex2DataY : Fin 2 → ℝ := ![4, 1]

theorem ex2DataY_def : ex2DataY = ![4, 1] := rfl

@[simp, grind =]
theorem ex2DataY_apply (i : Fin 2) :
    ex2DataY i = (![4, 1] : Fin 2 → ℝ) i := rfl

/-- Unit KKT direction $w_* = (1, 0)$ of Example `ex_2hm`. -/
noncomputable def ex2WStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

theorem ex2WStar_def : ex2WStar = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =]
theorem ex2WStar_apply (i : Fin 2) :
    ex2WStar i = (![1, 0] : Fin 2 → ℝ) i := rfl

/-- Unit stable-set initialization $w_0 = (1/\sqrt{2}, 1/\sqrt{2})$ of Example `ex_2hm`. -/
noncomputable def ex2W0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]

theorem ex2W0_def :
    ex2W0 = WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := rfl

@[simp, grind =]
theorem ex2W0_apply (i : Fin 2) :
    ex2W0 i = (![1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ) i := rfl

theorem ex_2hm_trainingLoss (w : EuclideanSpace ℝ (Fin 2)) :
    trainingLoss ex2H ex2DataX ex2DataY sqLoss w =
      (w 0 ^ 2 - 4) ^ 2 + (w 1 ^ 2 - 1) ^ 2 := by
  simp [trainingLoss_apply, Fin.sum_univ_two, ex2H_apply]

theorem ex_2hm_trainingLossGrad (w : EuclideanSpace ℝ (Fin 2)) :
    trainingLossGrad ex2H ex2DataX ex2DataY sqLoss w =
      WithLp.toLp 2 ![4 * w 0 * (w 0 ^ 2 - 4), 4 * w 1 * (w 1 ^ 2 - 1)] := by
  rw [trainingLossGrad_apply, Fin.sum_univ_two]
  ext i
  fin_cases i
  · change (deriv (fun u ↦ sqLoss u (ex2DataY 0)) (ex2H (ex2DataX 0) w) •
        ∇ (ex2H (ex2DataX 0)) w +
      deriv (fun u ↦ sqLoss u (ex2DataY 1)) (ex2H (ex2DataX 1) w) •
        ∇ (ex2H (ex2DataX 1)) w) 0 = 4 * w 0 * (w 0 ^ 2 - 4)
    simp_rw [deriv_sqLoss]
    simp [ex2H_gradient_eq]; ring
  · change (deriv (fun u ↦ sqLoss u (ex2DataY 0)) (ex2H (ex2DataX 0) w) •
        ∇ (ex2H (ex2DataX 0)) w +
      deriv (fun u ↦ sqLoss u (ex2DataY 1)) (ex2H (ex2DataX 1) w) •
        ∇ (ex2H (ex2DataX 1)) w) 1 = 4 * w 1 * (w 1 ^ 2 - 1)
    simp_rw [deriv_sqLoss]
    simp [ex2H_gradient_eq]; ring

theorem ex_2hm_ncf (w : EuclideanSpace ℝ (Fin 2)) :
    neuralCorrelation ex2H ex2DataX ex2DataY sqLoss w = 8 * w 0 ^ 2 + 2 * w 1 ^ 2 := by
  rw [neuralCorrelation_apply, Fin.sum_univ_two]
  simp_rw [deriv_sqLoss]
  simp only [ex2H_apply, ex2DataX_apply, ex2DataY_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  ring

theorem ex_2hm_ncf_grad (w : EuclideanSpace ℝ (Fin 2)) :
    ∇ (neuralCorrelation ex2H ex2DataX ex2DataY sqLoss) w =
      WithLp.toLp 2 ![16 * w 0, 4 * w 1] := by
  rw [neuralCorrelation_gradient_eq ex2H_isPosHomogNetwork ex2DataX ex2DataY sqLoss w,
    Fin.sum_univ_two]
  ext i
  fin_cases i
  · change ((-deriv (fun p ↦ sqLoss p (ex2DataY 0)) 0) • ∇ (ex2H (ex2DataX 0)) w +
      (-deriv (fun p ↦ sqLoss p (ex2DataY 1)) 0) • ∇ (ex2H (ex2DataX 1)) w) 0 = 16 * w 0
    simp_rw [deriv_sqLoss]
    simp [ex2H_gradient_eq]; ring
  · change ((-deriv (fun p ↦ sqLoss p (ex2DataY 0)) 0) • ∇ (ex2H (ex2DataX 0)) w +
      (-deriv (fun p ↦ sqLoss p (ex2DataY 1)) 0) • ∇ (ex2H (ex2DataX 1)) w) 1 = 4 * w 1
    simp_rw [deriv_sqLoss]
    simp [ex2H_gradient_eq]; ring

theorem ex_2hm_ncf_wstar :
    neuralCorrelation ex2H ex2DataX ex2DataY sqLoss ex2WStar = 8 := by
  rw [ex_2hm_ncf]
  simp

theorem ex_2hm_kkt :
    IsSecondOrderKKT (neuralCorrelation ex2H ex2DataX ex2DataY sqLoss) 12 ex2WStar := by
  let N := neuralCorrelation ex2H ex2DataX ex2DataY sqLoss
  have hNfun : N = fun w : EuclideanSpace ℝ (Fin 2) ↦ 8 * (w 0) ^ 2 + 2 * (w 1) ^ 2 :=
    funext ex_2hm_ncf
  have hcd : ContDiff ℝ 2 N := by
    rw [hNfun]
    have hp0 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    exact (contDiff_const.mul (hp0.pow 2)).add (contDiff_const.mul (hp1.pow 2))
  have hwstar : ‖ex2WStar‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  have hgrad : ∇ N ex2WStar = (2 * (8 : ℝ)) • ex2WStar := by
    ext i; fin_cases i
    · change (∇ N ex2WStar) 0 = ((2 * (8 : ℝ)) • ex2WStar) 0
      simp [N, ex_2hm_ncf_grad]; norm_num
    · change (∇ N ex2WStar) 1 = ((2 * (8 : ℝ)) • ex2WStar) 1
      simp [N, ex_2hm_ncf_grad]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 ![16 * w 0, 4 * w 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hL : (∇ N) = L := by ext w i; fin_cases i <;> simp [N, ex_2hm_ncf_grad, L]
  have hgrad_diff : Differentiable ℝ (∇ N) := by
    rw [hL]; exact L.differentiable
  have hhess : ∀ b : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ N) ex2WStar b b = 16 * b 0 ^ 2 + 4 * b 1 ^ 2 := fun b ↦ by
    rw [fderiv_two_eq_inner_fderiv_gradient (hgrad_diff ex2WStar), hL, L.hasFDerivAt.fderiv]
    simp [L, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  refine ⟨hcd.contDiffAt, by norm_num, 8, hwstar, hgrad, fun b hb hbo ↦ ?_⟩
  have hb0 : b 0 = 0 := by simpa [PiLp.inner_apply, Fin.sum_univ_two] using hbo
  have hb1 : b 1 ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) hb
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hb0, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add] at hsq
    linarith
  rw [hhess b, hb0, hb1]
  norm_num

theorem ex_2hm_ncfSol (t : ℝ) (ht : 0 ≤ t) :
    ncfMaxTime ex2H ex2DataX ex2DataY sqLoss ex2W0 = ⊤ ∧
      ncfSol ex2H ex2DataX ex2DataY sqLoss ex2W0 t =
        WithLp.toLp 2 ![Real.exp (16 * t) / Real.sqrt 2, Real.exp (4 * t) / Real.sqrt 2] := by
  have hv := neuralCorrelation_locallyLipschitz_grad ex2H_isPosHomogNetwork ex2DataX ex2DataY sqLoss
  have hmax : ncfMaxTime ex2H ex2DataX ex2DataY sqLoss ex2W0 = ⊤ :=
    ncfMaxTime_eq_top_of_two ex2H_isPosHomogNetwork ex2DataX ex2DataY sqLoss ex2W0
  let y : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![Real.exp (16 * s) / Real.sqrt 2, Real.exp (4 * s) / Real.sqrt 2]
  have hy0 : y 0 = ex2W0 := by ext i; fin_cases i <;> simp [y]
  have hy_d : ∀ s : ℝ, HasDerivAt y
      (∇ (neuralCorrelation ex2H ex2DataX ex2DataY sqLoss) (y s)) s := fun s ↦ by
    rw [ex_2hm_ncf_grad]
    have hd0 : HasDerivAt (fun τ : ℝ ↦ y τ 0)
        ((WithLp.toLp 2 ![16 * y s 0, 4 * y s 1] : EuclideanSpace ℝ (Fin 2)) 0) s := by
      have h := (((hasDerivAt_id' s).const_mul 16).exp).div_const (Real.sqrt 2)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      dsimp only [y]; simp; ring
    have hd1 : HasDerivAt (fun τ : ℝ ↦ y τ 1)
        ((WithLp.toLp 2 ![16 * y s 0, 4 * y s 1] : EuclideanSpace ℝ (Fin 2)) 1) s := by
      have h := (((hasDerivAt_id' s).const_mul 4).exp).div_const (Real.sqrt 2)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      dsimp only [y]; simp; ring
    exact hasDerivAt_eucl2 hd0 hd1
  have hloc : ODE.IsLocalForwardODESol
      (fun u ↦ ∇ (neuralCorrelation ex2H ex2DataX ex2DataY sqLoss) u) univ ex2W0 t y :=
    ⟨ht, hy0, fun _ _ ↦ mem_univ _, fun s _ ↦ (hy_d s).hasDerivWithinAt⟩
  have heq := (maximalForwardSol_eqOn_of_isLocalForwardODESol hv hloc).2 ⟨ht, le_rfl⟩
  exact ⟨hmax, heq.symm⟩

theorem ex_2hm_stableSet :
    ex2W0 ∈ stableSet ex2H ex2DataX ex2DataY sqLoss ex2WStar := by
  rw [mem_stableSet_iff, (ex_2hm_ncfSol 0 le_rfl).1, ncfApproachFilter_top]
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp only [ex2W0_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  · have hcoord0 : Tendsto (fun t : ℝ ↦
        (‖ncfSol ex2H ex2DataX ex2DataY sqLoss ex2W0 t‖⁻¹ •
          ncfSol ex2H ex2DataX ex2DataY sqLoss ex2W0 t) 0) atTop (𝓝 1) := by
      have hlim : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt (1 + Real.exp (-24 * t))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun t : ℝ ↦ -24 * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
        have hbot : Tendsto (fun t : ℝ ↦ Real.exp (-24 * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp h0
        have hexp : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-24 * t)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add hbot
        rw [add_zero] at hexp
        have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + Real.exp (-24 * t))) atTop (𝓝 1) := by
          simpa only [Real.sqrt_one] using hexp.sqrt
        have hdiv : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt (1 + Real.exp (-24 * t)))
            atTop (𝓝 (1 / 1)) :=
          tendsto_const_nhds.div hsq one_ne_zero
        rwa [div_one] at hdiv
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [(ex_2hm_ncfSol t ht).2]
      have hsq : Real.exp (16 * t) ^ 2 / 2 + Real.exp (4 * t) ^ 2 / 2 =
          (Real.exp (16 * t) ^ 2 / 2) * (1 + Real.exp (-24 * t)) := by
        have hexp : Real.exp (4 * t) ^ 2 = Real.exp (16 * t) ^ 2 * Real.exp (-24 * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      have hnorm : ‖(WithLp.toLp 2
          ![Real.exp (16 * t) / Real.sqrt 2, Real.exp (4 * t) / Real.sqrt 2] :
            EuclideanSpace ℝ (Fin 2))‖ =
          (Real.exp (16 * t) / Real.sqrt 2) * Real.sqrt (1 + Real.exp (-24 * t)) := by
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs, div_pow, Real.sq_sqrt zero_le_two]
        rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _) 2,
          Real.sqrt_sq (Real.exp_pos _).le]
      simp only [PiLp.smul_apply, smul_eq_mul, hnorm, Matrix.cons_val_zero]
      have ha : Real.exp (16 * t) / Real.sqrt 2 ≠ 0 := by positivity
      have hb : Real.sqrt (1 + Real.exp (-24 * t)) ≠ 0 := by positivity
      field_simp [ha, hb]
    have hcoord1 : Tendsto (fun t : ℝ ↦
        (‖ncfSol ex2H ex2DataX ex2DataY sqLoss ex2W0 t‖⁻¹ •
          ncfSol ex2H ex2DataX ex2DataY sqLoss ex2W0 t) 1) atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-12 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [(ex_2hm_ncfSol t ht).2]
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [(ex_2hm_ncfSol t ht).2]
        have hle : Real.exp (16 * t) / Real.sqrt 2 ≤ ‖(WithLp.toLp 2
            ![Real.exp (16 * t) / Real.sqrt 2, Real.exp (4 * t) / Real.sqrt 2] :
              EuclideanSpace ℝ (Fin 2))‖ := by
          have h := PiLp.norm_apply_le (WithLp.toLp 2
            ![Real.exp (16 * t) / Real.sqrt 2, Real.exp (4 * t) / Real.sqrt 2] :
              EuclideanSpace ℝ (Fin 2)) 0
          simpa [Real.norm_of_nonneg (by positivity :
            0 ≤ Real.exp (16 * t) / Real.sqrt 2)] using h
        have hpos1 : 0 < Real.exp (16 * t) / Real.sqrt 2 := by positivity
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
        calc ‖(WithLp.toLp 2
              ![Real.exp (16 * t) / Real.sqrt 2, Real.exp (4 * t) / Real.sqrt 2] :
                EuclideanSpace ℝ (Fin 2))‖⁻¹ * (Real.exp (4 * t) / Real.sqrt 2)
            ≤ (Real.exp (16 * t) / Real.sqrt 2)⁻¹ * (Real.exp (4 * t) / Real.sqrt 2) := by
                gcongr
          _ = Real.exp (-12 * t) := by
                have hexp : Real.exp (4 * t) = Real.exp (16 * t) * Real.exp (-12 * t) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [hexp]
                field_simp [(Real.exp_pos (16 * t)).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    refine tendsto_eucl2 ?_ ?_
    · simpa [ex2WStar_apply] using hcoord0
    · simpa [ex2WStar_apply] using hcoord1

private lemma hasDerivAt_logistic_inv_sqrt {a b t : ℝ} (ha : 0 < a) (hb : a < b) :
    let D := fun s : ℝ ↦ a ^ 2 + (b ^ 2 - a ^ 2) * Real.exp (-8 * b ^ 2 * s)
    let f := fun s : ℝ ↦ (Real.sqrt (b ^ 2) * a) / Real.sqrt (D s)
    HasDerivAt f (-4 * f t * (f t ^ 2 - b ^ 2)) t := by
  intro D f
  have hD_pos : ∀ s : ℝ, 0 < D s := fun s ↦ by
    have hdiff : 0 < b ^ 2 - a ^ 2 := by nlinarith
    positivity
  have hD_d : HasDerivAt D (-8 * b ^ 2 * (b ^ 2 - a ^ 2) * Real.exp (-8 * b ^ 2 * t)) t := by
    have he := (((hasDerivAt_id' t).const_mul (-8 * b ^ 2)).exp).const_mul (b ^ 2 - a ^ 2)
    exact (he.const_add (a ^ 2)).congr_deriv (by simp; ring)
  have hsq_d : HasDerivAt (fun s ↦ Real.sqrt (D s))
      ((-8 * b ^ 2 * (b ^ 2 - a ^ 2) * Real.exp (-8 * b ^ 2 * t)) / (2 * Real.sqrt (D t))) t :=
    hD_d.sqrt (hD_pos t).ne'
  have hf_d : HasDerivAt f
      ((0 * Real.sqrt (D t) - (Real.sqrt (b ^ 2) * a) *
          ((-8 * b ^ 2 * (b ^ 2 - a ^ 2) * Real.exp (-8 * b ^ 2 * t)) / (2 * Real.sqrt (D t)))) /
        (Real.sqrt (D t)) ^ 2) t :=
    (hasDerivAt_const t (Real.sqrt (b ^ 2) * a)).div hsq_d (Real.sqrt_pos.mpr (hD_pos t)).ne'
  refine hf_d.congr_deriv ?_
  have hsqD : (Real.sqrt (D t)) ^ 2 = D t := Real.sq_sqrt (hD_pos t).le
  have hsqb : (Real.sqrt (b ^ 2)) ^ 2 = b ^ 2 := Real.sq_sqrt (sq_nonneg b)
  have hD_sub : (b ^ 2 - a ^ 2) * Real.exp (-8 * b ^ 2 * t) = D t - a ^ 2 := by dsimp [D]; ring
  have hrtD_ne : Real.sqrt (D t) ≠ 0 := (Real.sqrt_pos.mpr (hD_pos t)).ne'
  have hD_ne : D t ≠ 0 := (hD_pos t).ne'
  dsimp [f]
  calc (0 * Real.sqrt (D t) - Real.sqrt (b ^ 2) * a *
          (-8 * b ^ 2 * (b ^ 2 - a ^ 2) * Real.exp (-8 * b ^ 2 * t) / (2 * Real.sqrt (D t)))) /
          Real.sqrt (D t) ^ 2
      = (4 * Real.sqrt (b ^ 2) * a * b ^ 2 * (D t - a ^ 2)) / (Real.sqrt (D t) * D t) := by
          rw [mul_assoc (-8 * b ^ 2), hD_sub, hsqD]; field_simp [hrtD_ne, hD_ne]; ring
    _ = -4 * (Real.sqrt (b ^ 2) * a / Real.sqrt (D t)) *
          ((Real.sqrt (b ^ 2) * a / Real.sqrt (D t)) ^ 2 - b ^ 2) := by
          rw [div_pow, mul_pow, hsqb, hsqD]; field_simp [hrtD_ne, hD_ne]; ring

theorem ex_2hm_gfSol_w0 {δ : ℝ} (hδ : δ ∈ Ioo 0 1) {t : ℝ} (ht : 0 ≤ t) :
    gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) t =
      WithLp.toLp 2
        ![2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t)),
          δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t))] := by
  have hv := (trainingLossGrad_locallyLipschitz ex2H_isPosHomogNetwork
    (isSmoothConvexLoss_sqLoss ex2DataY) ex2DataX).neg
  let a₁ : ℝ := δ / Real.sqrt 2
  have ha1_pos : 0 < a₁ := div_pos hδ.1 (Real.sqrt_pos.mpr zero_lt_two)
  have hrt2_gt : 1 < Real.sqrt 2 := by
    have h := Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
    simpa only [Real.sqrt_one] using h
  have ha1_lt1 : a₁ < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr (hδ.2.trans hrt2_gt)
  have ha1_lt2 : a₁ < 2 := ha1_lt1.trans one_lt_two
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2
    ![2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * s)),
      δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * s))]
  have hy_eq0 : ∀ s : ℝ,
      y s 0 = (Real.sqrt ((2 : ℝ) ^ 2) * a₁) /
        Real.sqrt (a₁ ^ 2 + ((2 : ℝ) ^ 2 - a₁ ^ 2) * Real.exp (-8 * (2 : ℝ) ^ 2 * s)) := fun s ↦ by
    have hrt4 : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq zero_le_two
    have ha1_sq : a₁ ^ 2 = δ ^ 2 / 2 := by simp [a₁, div_pow, Real.sq_sqrt zero_le_two]
    have hd1 : a₁ ^ 2 + ((2 : ℝ) ^ 2 - a₁ ^ 2) * Real.exp (-8 * (2 : ℝ) ^ 2 * s) =
        (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * s)) / 2 := by
      rw [ha1_sq, show (-8 * (2 : ℝ) ^ 2 * s : ℝ) = -32 * s by ring]; ring
    change 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * s)) = _
    rw [hrt4, hd1]
    have h8 : 0 < 8 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
    rw [Real.sqrt_div (add_pos (sq_pos_of_pos hδ.1) (mul_pos h8 (Real.exp_pos _))).le 2]
    dsimp [a₁]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have hy_eq1 : ∀ s : ℝ,
      y s 1 = (Real.sqrt ((1 : ℝ) ^ 2) * a₁) /
        Real.sqrt (a₁ ^ 2 + ((1 : ℝ) ^ 2 - a₁ ^ 2) * Real.exp (-8 * (1 : ℝ) ^ 2 * s)) := fun s ↦ by
    have hrt1 : Real.sqrt ((1 : ℝ) ^ 2) = 1 := Real.sqrt_sq zero_le_one
    have ha1_sq : a₁ ^ 2 = δ ^ 2 / 2 := by simp [a₁, div_pow, Real.sq_sqrt zero_le_two]
    have hd2 : a₁ ^ 2 + ((1 : ℝ) ^ 2 - a₁ ^ 2) * Real.exp (-8 * (1 : ℝ) ^ 2 * s) =
        (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * s)) / 2 := by
      rw [ha1_sq, show (-8 * (1 : ℝ) ^ 2 * s : ℝ) = -8 * s by ring]; ring
    change δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * s)) = _
    rw [hrt1, hd2]
    have h2 : 0 < 2 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
    rw [Real.sqrt_div (add_pos (sq_pos_of_pos hδ.1) (mul_pos h2 (Real.exp_pos _))).le 2]
    dsimp [a₁]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have hy0 : y 0 = δ • ex2W0 := by
    ext i
    fin_cases i
    · change 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * 0)) = δ * (1 / Real.sqrt 2)
      have hrt : Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * 0)) = 2 * Real.sqrt 2 := by
        rw [mul_zero, Real.exp_zero, mul_one,
          show δ ^ 2 + (8 - δ ^ 2) = 2 ^ 2 * 2 by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq zero_le_two]
      rw [hrt]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    · change δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * 0)) = δ * (1 / Real.sqrt 2)
      have hrt : Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * 0)) = Real.sqrt 2 := by
        rw [mul_zero, Real.exp_zero, mul_one, show δ ^ 2 + (2 - δ ^ 2) = 2 by ring]
      rw [hrt]; ring
  have hy_d : ∀ s : ℝ, HasDerivAt y (-trainingLossGrad ex2H ex2DataX ex2DataY sqLoss (y s)) s :=
    fun s ↦ by
    have hd0 : HasDerivAt (fun τ ↦ y τ 0) (-4 * y s 0 * (y s 0 ^ 2 - 4)) s := by
      have h : HasDerivAt (fun τ ↦ y τ 0) _ s :=
        (hasDerivAt_logistic_inv_sqrt ha1_pos ha1_lt2 (t := s)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ hy_eq0 τ)
      refine h.congr_deriv ?_
      dsimp only
      rw [← hy_eq0 s]; norm_num
    have hd1 : HasDerivAt (fun τ ↦ y τ 1) (-4 * y s 1 * (y s 1 ^ 2 - 1)) s := by
      have h : HasDerivAt (fun τ ↦ y τ 1) _ s :=
        (hasDerivAt_logistic_inv_sqrt ha1_pos ha1_lt1 (t := s)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ hy_eq1 τ)
      refine h.congr_deriv ?_
      dsimp only
      rw [← hy_eq1 s]; norm_num
    rw [ex_2hm_trainingLossGrad]
    exact hasDerivAt_eucl2
      (hd0.congr_deriv (by change _ = -(4 * y s 0 * (y s 0 ^ 2 - 4)); ring))
      (hd1.congr_deriv (by change _ = -(4 * y s 1 * (y s 1 ^ 2 - 1)); ring))
  have hloc : ODE.IsLocalForwardODESol
      (fun w ↦ -trainingLossGrad ex2H ex2DataX ex2DataY sqLoss w) univ (δ • ex2W0) t y :=
    ⟨ht, hy0, fun _ _ ↦ mem_univ _, fun s _ ↦ (hy_d s).hasDerivWithinAt⟩
  exact (maximalForwardSol_eqOn_of_isLocalForwardODESol hv hloc).2 ⟨ht, le_rfl⟩ |>.symm

theorem ex_2hm_gfSol_wstar {δ : ℝ} (hδ : δ ∈ Ioo 0 1) {t : ℝ} (ht : 0 ≤ t) :
    gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2WStar) t =
      WithLp.toLp 2 ![2 * δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t)), 0] := by
  have hv := (trainingLossGrad_locallyLipschitz ex2H_isPosHomogNetwork
    (isSmoothConvexLoss_sqLoss ex2DataY) ex2DataX).neg
  have hδ2 : δ < 2 := hδ.2.trans one_lt_two
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    WithLp.toLp 2 ![2 * δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * s)), 0]
  have hy_eq0 : ∀ s : ℝ,
      y s 0 = (Real.sqrt ((2 : ℝ) ^ 2) * δ) /
        Real.sqrt (δ ^ 2 + ((2 : ℝ) ^ 2 - δ ^ 2) * Real.exp (-8 * (2 : ℝ) ^ 2 * s)) := fun s ↦ by
    change 2 * δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * s)) = _
    rw [Real.sqrt_sq zero_le_two, show ((2 : ℝ) ^ 2 - δ ^ 2) = 4 - δ ^ 2 by norm_num,
      show (-8 * (2 : ℝ) ^ 2 * s : ℝ) = -32 * s by ring]
  have hy0 : y 0 = δ • ex2WStar := by
    ext i
    fin_cases i
    · change 2 * δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * 0)) = δ * 1
      have hrt : Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * 0)) = 2 := by
        rw [mul_zero, Real.exp_zero, mul_one, show δ ^ 2 + (4 - δ ^ 2) = 2 ^ 2 by ring,
          Real.sqrt_sq zero_le_two]
      rw [hrt]; ring
    · change 0 = δ * 0; ring
  have hy_d : ∀ s : ℝ, HasDerivAt y (-trainingLossGrad ex2H ex2DataX ex2DataY sqLoss (y s)) s :=
    fun s ↦ by
    have hd0 : HasDerivAt (fun τ ↦ y τ 0) (-4 * y s 0 * (y s 0 ^ 2 - 4)) s := by
      have h : HasDerivAt (fun τ ↦ y τ 0) _ s :=
        (hasDerivAt_logistic_inv_sqrt hδ.1 hδ2 (t := s)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ hy_eq0 τ)
      refine h.congr_deriv ?_
      dsimp only
      rw [← hy_eq0 s]; norm_num
    have hd1 : HasDerivAt (fun τ ↦ y τ 1) 0 s := hasDerivAt_const s 0
    rw [ex_2hm_trainingLossGrad]
    exact hasDerivAt_eucl2
      (hd0.congr_deriv (by change _ = -(4 * y s 0 * (y s 0 ^ 2 - 4)); ring))
      (hd1.congr_deriv (by change 0 = -(4 * (y s 1) * ((y s 1) ^ 2 - 1)); simp [y]))
  have hloc : ODE.IsLocalForwardODESol
      (fun w ↦ -trainingLossGrad ex2H ex2DataX ex2DataY sqLoss w) univ (δ • ex2WStar) t y :=
    ⟨ht, hy0, fun _ _ ↦ mem_univ _, fun s _ ↦ (hy_d s).hasDerivWithinAt⟩
  exact (maximalForwardSol_eqOn_of_isLocalForwardODESol hv hloc).2 ⟨ht, le_rfl⟩ |>.symm

theorem ex_2hm_escapeLimit (t : ℝ) :
    escapeLimitTwoHomog ex2H ex2DataX ex2DataY sqLoss ex2WStar t =
      WithLp.toLp 2 ![2 / Real.sqrt (1 + 4 * Real.exp (-32 * t)), 0] := by
  have htend : Tendsto (fun δ : ℝ ↦
      gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2WStar)
        (t + Real.log (1 / δ) / (2 * neuralCorrelation ex2H ex2DataX ex2DataY sqLoss ex2WStar)))
      (𝓝[>] (0 : ℝ)) (𝓝 (WithLp.toLp 2 ![2 / Real.sqrt (1 + 4 * Real.exp (-32 * t)), 0])) := by
    have hlim0 : Tendsto (fun δ : ℝ ↦
        2 / Real.sqrt (1 + (4 - δ ^ 2) * Real.exp (-32 * t))) (𝓝[>] (0 : ℝ))
        (𝓝 (2 / Real.sqrt (1 + 4 * Real.exp (-32 * t)))) := by
      have hc : ContinuousAt (fun δ : ℝ ↦
          2 / Real.sqrt (1 + (4 - δ ^ 2) * Real.exp (-32 * t))) 0 := by
        refine continuousAt_const.div (ContinuousAt.sqrt ?_) (by positivity)
        exact continuousAt_const.add ((continuousAt_const.sub (continuousAt_id.pow 2)).mul
          continuousAt_const)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2WStar)
          (t + Real.log (1 / δ) / (2 * neuralCorrelation ex2H ex2DataX ex2DataY sqLoss ex2WStar)) =
        WithLp.toLp 2 ![2 / Real.sqrt (1 + (4 - δ ^ 2) * Real.exp (-32 * t)), 0] := by
      let δ₀ : ℝ := min 1 (Real.exp (16 * t))
      refine mem_of_superset (Ioo_mem_nhdsGT (by positivity : 0 < δ₀)) fun δ hδ ↦ ?_
      change gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2WStar)
          (t + Real.log (1 / δ) / (2 * neuralCorrelation ex2H ex2DataX ex2DataY sqLoss ex2WStar)) =
        WithLp.toLp 2 ![2 / Real.sqrt (1 + (4 - δ ^ 2) * Real.exp (-32 * t)), 0]
      have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
      have hδ_exp : δ < Real.exp (16 * t) := hδ.2.trans_le (min_le_right _ _)
      have ht_nn : 0 ≤ t + Real.log (1 / δ) /
          (2 * neuralCorrelation ex2H ex2DataX ex2DataY sqLoss ex2WStar) := by
        rw [ex_2hm_ncf_wstar, one_div, Real.log_inv]
        have hlog : Real.log δ < 16 * t := by
          simpa only [Real.log_exp] using Real.log_lt_log hδ.1 hδ_exp
        linarith
      rw [ex_2hm_gfSol_wstar hδ1 ht_nn, ex_2hm_ncf_wstar]
      have hexp : Real.exp (-32 * (t + Real.log (1 / δ) / (2 * 8))) =
          Real.exp (-32 * t) * δ ^ 2 := by
        have h1 : -32 * (t + Real.log (1 / δ) / (2 * 8)) = -32 * t + (2 : ℕ) * Real.log δ := by
          rw [one_div, Real.log_inv]; norm_num; ring
        rw [h1, Real.exp_add, Real.exp_nat_mul, Real.exp_log hδ.1]
      have hsqrt : Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * (Real.exp (-32 * t) * δ ^ 2)) =
          δ * Real.sqrt (1 + (4 - δ ^ 2) * Real.exp (-32 * t)) := by
        rw [show δ ^ 2 + (4 - δ ^ 2) * (Real.exp (-32 * t) * δ ^ 2) =
            δ ^ 2 * (1 + (4 - δ ^ 2) * Real.exp (-32 * t)) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.1.le]
      ext i
      fin_cases i
      · change 2 * δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * _)) =
          2 / Real.sqrt (1 + (4 - δ ^ 2) * Real.exp (-32 * t))
        rw [hexp, hsqrt]
        field_simp [hδ.1.ne']
      · simp
    have hlim_vec : Tendsto (fun δ : ℝ ↦
        (WithLp.toLp 2 ![2 / Real.sqrt (1 + (4 - δ ^ 2) * Real.exp (-32 * t)), 0] :
          EuclideanSpace ℝ (Fin 2))) (𝓝[>] (0 : ℝ))
        (𝓝 (WithLp.toLp 2 ![2 / Real.sqrt (1 + 4 * Real.exp (-32 * t)), 0])) :=
      tendsto_eucl2 hlim0 tendsto_const_nhds
    exact hlim_vec.congr' (hev.mono fun _ h ↦ h.symm)
  exact htend.limUnder_eq

theorem ex_2hm_limits_distinct :
    Tendsto (escapeLimitTwoHomog ex2H ex2DataX ex2DataY sqLoss ex2WStar) atTop
        (𝓝 (WithLp.toLp 2 ![2, 0])) ∧
      trainingLossGrad ex2H ex2DataX ex2DataY sqLoss (WithLp.toLp 2 ![2, 0]) = 0 ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1,
        Tendsto (gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0)) atTop
          (𝓝 (WithLp.toLp 2 ![2, 1]))) ∧
      trainingLossGrad ex2H ex2DataX ex2DataY sqLoss (WithLp.toLp 2 ![2, 1]) = 0 ∧
      (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![2, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlim0 : Tendsto (fun t : ℝ ↦ 2 / Real.sqrt (1 + 4 * Real.exp (-32 * t))) atTop (𝓝 2) := by
      have hbot : Tendsto (fun t : ℝ ↦ Real.exp (-32 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
      have hexp : Tendsto (fun t : ℝ ↦ 1 + 4 * Real.exp (-32 * t)) atTop (𝓝 (1 + 4 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hbot)
      rw [mul_zero, add_zero] at hexp
      have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + 4 * Real.exp (-32 * t))) atTop (𝓝 1) := by
        simpa only [Real.sqrt_one] using hexp.sqrt
      have hdiv : Tendsto (fun t : ℝ ↦ 2 / Real.sqrt (1 + 4 * Real.exp (-32 * t)))
          atTop (𝓝 (2 / 1)) :=
        tendsto_const_nhds.div hsq one_ne_zero
      rwa [div_one] at hdiv
    refine tendsto_eucl2 ?_ ?_
    · simpa [ex_2hm_escapeLimit] using hlim0
    · simp [ex_2hm_escapeLimit]
  · rw [ex_2hm_trainingLossGrad]
    ext i; fin_cases i
    · change 4 * (2 : ℝ) * ((2 : ℝ) ^ 2 - 4) = 0; norm_num
    · change 4 * (0 : ℝ) * ((0 : ℝ) ^ 2 - 1) = 0; norm_num
  · intro δ hδ
    have hlim0 : Tendsto (fun t : ℝ ↦
        2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t))) atTop (𝓝 2) := by
      have hbot : Tendsto (fun t : ℝ ↦ Real.exp (-32 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
      have hexp : Tendsto (fun t : ℝ ↦ δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t))
          atTop (𝓝 (δ ^ 2 + (8 - δ ^ 2) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hbot)
      rw [mul_zero, add_zero] at hexp
      have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t)))
          atTop (𝓝 δ) := by
        simpa only [Real.sqrt_sq hδ.1.le] using hexp.sqrt
      have hdiv : Tendsto (fun t : ℝ ↦
          2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t)))
          atTop (𝓝 (2 * δ / δ)) :=
        tendsto_const_nhds.div hsq hδ.1.ne'
      rwa [mul_div_cancel_right₀ 2 hδ.1.ne'] at hdiv
    have hlim1 : Tendsto (fun t : ℝ ↦
        δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t))) atTop (𝓝 1) := by
      have hbot : Tendsto (fun t : ℝ ↦ Real.exp (-8 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
      have hexp : Tendsto (fun t : ℝ ↦ δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t))
          atTop (𝓝 (δ ^ 2 + (2 - δ ^ 2) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hbot)
      rw [mul_zero, add_zero] at hexp
      have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)))
          atTop (𝓝 δ) := by
        simpa only [Real.sqrt_sq hδ.1.le] using hexp.sqrt
      have hdiv : Tendsto (fun t : ℝ ↦
          δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)))
          atTop (𝓝 (δ / δ)) :=
        tendsto_const_nhds.div hsq hδ.1.ne'
      rwa [div_self hδ.1.ne'] at hdiv
    refine tendsto_eucl2 ?_ ?_
    · refine hlim0.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change _ = gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) t 0
      rw [ex_2hm_gfSol_w0 hδ ht]; rfl
    · refine hlim1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change _ = gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) t 1
      rw [ex_2hm_gfSol_w0 hδ ht]; rfl
  · rw [ex_2hm_trainingLossGrad]
    ext i; fin_cases i
    · change 4 * (2 : ℝ) * ((2 : ℝ) ^ 2 - 4) = 0; norm_num
    · change 4 * (1 : ℝ) * ((1 : ℝ) ^ 2 - 1) = 0; norm_num
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num at h1

theorem ex_2hm_asymptotics :
    (∀ γ ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioo (0 : ℝ) 1,
      let t := (1 - γ) * Real.log (1 / δ) / (2 * 8)
      ‖gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2WStar) t‖ ≤ 2 * δ ^ γ ∧
        ‖gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) t‖ ≤ 3 * δ ^ γ) ∧
      (∀ κ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) (min 1 κ),
        let t := Real.log (κ / δ) / (2 * 8)
        let w := gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) t
        w 0 ∈ Icc (2 / Real.sqrt (1 + 8 / κ ^ 2)) 2 ∧
          w 1 ∈ Ioo 0 (κ ^ (1 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) ∧
      (∀ κ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) (min 1 κ),
        let t := Real.log (κ / δ) / 4 + Real.log (κ / δ) / (2 * 8)
        let w := gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0) t
        w 0 ∈ Icc (2 - (8 / κ ^ 10) * δ ^ 8) 2 ∧
          w 1 ∈ Ioo 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ δ hδ t
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr hδ.2.le)
    have ht_nn : 0 ≤ t := by
      dsimp [t]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2.le) hlog_nn) (by norm_num)
    have hδ_mem : δ ∈ Ioo 0 1 := hδ
    have hexp32 : Real.exp (-32 * t) = δ ^ (2 * (1 - γ)) := by
      have hid : -32 * t = Real.log δ * (2 * (1 - γ)) := by
        dsimp [t]; rw [one_div, Real.log_inv]; ring
      rw [hid, Real.exp_mul, Real.exp_log hδ.1]
    have hexp8 : Real.exp (-8 * t) = δ ^ ((1 - γ) / 2) := by
      have hid : -8 * t = Real.log δ * ((1 - γ) / 2) := by
        dsimp [t]; rw [one_div, Real.log_inv]; ring
      rw [hid, Real.exp_mul, Real.exp_log hδ.1]
    have hbd1 : 2 * δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t)) ≤ 2 * δ ^ γ := by
      have hpow_ge : δ ^ (2 * (1 - γ)) ≤ δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t) := by
        rw [hexp32]
        have h1 : 1 ≤ 4 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
        have h2 : δ ^ (2 * (1 - γ)) ≤ (4 - δ ^ 2) * δ ^ (2 * (1 - γ)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hδ.1.le _) h1
        linarith [sq_nonneg δ]
      have hrt : δ ^ (1 - γ) ≤ Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t)) := by
        calc δ ^ (1 - γ) = Real.sqrt ((δ ^ (1 - γ)) ^ 2) :=
              (Real.sqrt_sq (Real.rpow_nonneg hδ.1.le _)).symm
          _ = Real.sqrt (δ ^ (2 * (1 - γ))) := by
              rw [← Real.rpow_natCast (δ ^ (1 - γ)) 2, ← Real.rpow_mul hδ.1.le]; congr 2; ring
          _ ≤ Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t)) := Real.sqrt_le_sqrt hpow_ge
      have hdiv : δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t)) ≤
          δ / δ ^ (1 - γ) := div_le_div_of_nonneg_left hδ.1.le (Real.rpow_pos_of_pos hδ.1 _) hrt
      have hpow_eq : δ / δ ^ (1 - γ) = δ ^ γ := by
        calc δ / δ ^ (1 - γ) = δ ^ (1 : ℝ) * δ ^ (-(1 - γ)) := by
              rw [Real.rpow_one, Real.rpow_neg hδ.1.le, div_eq_mul_inv]
          _ = δ ^ γ := by rw [← Real.rpow_add hδ.1]; congr 1; ring
      calc 2 * δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t))
          = 2 * (δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t))) := by ring
        _ ≤ 2 * (δ / δ ^ (1 - γ)) := mul_le_mul_of_nonneg_left hdiv zero_le_two
        _ = 2 * δ ^ γ := by rw [hpow_eq]
    have hbd2 : 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t)) ≤ 2 * δ ^ γ := by
      have hle : δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t) ≤
          δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t) := by
        have := (Real.exp_pos (-32 * t)).le
        nlinarith
      have h4pos : 0 < 4 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
      have hden_pos : 0 < Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t)) :=
        Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos hδ.1) (mul_pos h4pos (Real.exp_pos _)))
      calc 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t))
          ≤ 2 * δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t)) :=
            div_le_div_of_nonneg_left (mul_pos zero_lt_two hδ.1).le hden_pos
              (Real.sqrt_le_sqrt hle)
        _ ≤ 2 * δ ^ γ := hbd1
    have hbd3 : δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) ≤ δ ^ γ := by
      have hpow_ge : δ ^ ((1 - γ) / 2) ≤ δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t) := by
        rw [hexp8]
        have h1 : 1 ≤ 2 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
        have h2 : δ ^ ((1 - γ) / 2) ≤ (2 - δ ^ 2) * δ ^ ((1 - γ) / 2) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hδ.1.le _) h1
        linarith [sq_nonneg δ]
      have hrt : δ ^ ((1 - γ) / 4) ≤ Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) := by
        calc δ ^ ((1 - γ) / 4) = Real.sqrt ((δ ^ ((1 - γ) / 4)) ^ 2) :=
              (Real.sqrt_sq (Real.rpow_nonneg hδ.1.le _)).symm
          _ = Real.sqrt (δ ^ ((1 - γ) / 2)) := by
              rw [← Real.rpow_natCast (δ ^ ((1 - γ) / 4)) 2, ← Real.rpow_mul hδ.1.le]; congr 2; ring
          _ ≤ Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) := Real.sqrt_le_sqrt hpow_ge
      have hdiv : δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) ≤
          δ / δ ^ ((1 - γ) / 4) :=
        div_le_div_of_nonneg_left hδ.1.le (Real.rpow_pos_of_pos hδ.1 _) hrt
      have hpow_eq : δ / δ ^ ((1 - γ) / 4) = δ ^ ((3 + γ) / 4) := by
        calc δ / δ ^ ((1 - γ) / 4) = δ ^ (1 : ℝ) * δ ^ (-((1 - γ) / 4)) := by
              rw [Real.rpow_one, Real.rpow_neg hδ.1.le, div_eq_mul_inv]
          _ = δ ^ ((3 + γ) / 4) := by rw [← Real.rpow_add hδ.1]; congr 1; ring
      have hmono : δ ^ ((3 + γ) / 4) ≤ δ ^ γ :=
        Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2.le (by linarith [hγ.2])
      exact hdiv.trans (hpow_eq ▸ hmono)
    refine ⟨?_, ?_⟩
    · rw [ex_2hm_gfSol_wstar hδ_mem ht_nn, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      have h0nn : 0 ≤ 2 * δ / Real.sqrt (δ ^ 2 + (4 - δ ^ 2) * Real.exp (-32 * t)) :=
        div_nonneg (mul_pos zero_lt_two hδ.1).le (Real.sqrt_nonneg _)
      rw [abs_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (abs_nonneg _), abs_of_nonneg h0nn]
      exact hbd1
    · rw [ex_2hm_gfSol_w0 hδ_mem ht_nn]
      have hsplit : (WithLp.toLp 2
          ![2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t)),
            δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t))] :
            EuclideanSpace ℝ (Fin 2)) =
          (2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t))) •
            (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
          (δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t))) •
            (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
        ext i; fin_cases i <;> simp
      have hn1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      have hn2 : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      have hnn1 : 0 ≤ 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t)) :=
        div_nonneg (mul_pos zero_lt_two hδ.1).le (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) :=
        div_nonneg hδ.1.le (Real.sqrt_nonneg _)
      rw [hsplit]
      calc ‖(2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t))) •
              (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
            (δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t))) •
              (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖
          ≤ ‖(2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t))) •
              (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ +
            ‖(δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t))) •
              (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ := norm_add_le _ _
        _ = 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t)) +
              δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) := by
            rw [norm_smul, norm_smul, hn1, hn2, mul_one, mul_one,
              Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
        _ ≤ 2 * δ ^ γ + δ ^ γ := add_le_add hbd2 hbd3
        _ = 3 * δ ^ γ := by ring
  · intro κ hκ δ hδ t w
    have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
    have hδκ : δ < κ := hδ.2.trans_le (min_le_right _ _)
    have ht_nn : 0 ≤ t :=
      div_nonneg (Real.log_nonneg ((one_le_div hδ.1).mpr hδκ.le)) (by norm_num)
    have hw_eq := ex_2hm_gfSol_w0 hδ1 ht_nn
    have hlog_inv : Real.log (κ / δ) = -Real.log (δ / κ) := by
      rw [show κ / δ = (δ / κ)⁻¹ by rw [inv_div], Real.log_inv]
    have hexp32 : Real.exp (-32 * t) = (δ / κ) ^ 2 := by
      have hid : -32 * t = (2 : ℕ) * Real.log (δ / κ) := by
        dsimp [t]; rw [hlog_inv]; norm_num; ring
      rw [hid, Real.exp_nat_mul, Real.exp_log (div_pos hδ.1 hκ)]
    have hexp8 : Real.exp (-8 * t) = (δ / κ) ^ (1 / 2 : ℝ) := by
      have hid : -8 * t = Real.log (δ / κ) * (1 / 2 : ℝ) := by
        dsimp [t]; rw [hlog_inv]; ring
      rw [hid, Real.exp_mul, Real.exp_log (div_pos hδ.1 hκ)]
    refine ⟨?_, ?_⟩
    · have hw0 : w 0 = 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t)) := by
        dsimp [w]; rw [hw_eq]; rfl
      rw [hw0, hexp32]
      have hlow : Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 2) ≤
          δ * Real.sqrt (1 + 8 / κ ^ 2) := by
        have hid : δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 2 ≤ δ ^ 2 * (1 + 8 / κ ^ 2) := by
          have h1 : (8 - δ ^ 2) * (δ / κ) ^ 2 ≤ 8 * (δ ^ 2 / κ ^ 2) := by
            rw [div_pow]; gcongr; linarith [sq_nonneg δ]
          linarith [show δ ^ 2 * (1 + 8 / κ ^ 2) = δ ^ 2 + 8 * (δ ^ 2 / κ ^ 2) by ring]
        calc Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 2)
            ≤ Real.sqrt (δ ^ 2 * (1 + 8 / κ ^ 2)) := Real.sqrt_le_sqrt hid
          _ = δ * Real.sqrt (1 + 8 / κ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.1.le]
      have hhigh : δ ≤ Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 2) := by
        have hpos : 0 ≤ (8 - δ ^ 2) * (δ / κ) ^ 2 :=
          mul_nonneg (by nlinarith [hδ1.1, hδ1.2]) (sq_nonneg _)
        calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.1.le).symm
          _ ≤ Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right hpos)
      have h8pos : 0 < 8 - δ ^ 2 := by nlinarith [hδ1.1, hδ1.2]
      have hden_pos : 0 < Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 2) :=
        Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos hδ.1)
          (mul_pos h8pos (sq_pos_of_pos (div_pos hδ.1 hκ))))
      refine ⟨?_, ?_⟩
      · calc 2 / Real.sqrt (1 + 8 / κ ^ 2) = (2 * δ) / (δ * Real.sqrt (1 + 8 / κ ^ 2)) := by
              field_simp [hδ.1.ne']
          _ ≤ (2 * δ) / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 2) :=
              div_le_div_of_nonneg_left (mul_pos zero_lt_two hδ.1).le hden_pos hlow
      · calc 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 2) ≤ (2 * δ) / δ :=
              div_le_div_of_nonneg_left (mul_pos zero_lt_two hδ.1).le hδ.1 hhigh
          _ = 2 := mul_div_cancel_right₀ 2 hδ.1.ne'
    · have hw1 : w 1 = δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) := by
        dsimp [w]; rw [hw_eq]; rfl
      rw [hw1, hexp8]
      have hden_pos : 0 < δ ^ 2 + (2 - δ ^ 2) * (δ / κ) ^ (1 / 2 : ℝ) :=
        add_pos (sq_pos_of_pos hδ.1) (mul_pos (by nlinarith [hδ1.1, hδ1.2])
          (Real.rpow_pos_of_pos (div_pos hδ.1 hκ) _))
      refine ⟨div_pos hδ.1 (Real.sqrt_pos.mpr hden_pos), ?_⟩
      have hden_gt : (δ / κ) ^ (1 / 2 : ℝ) < δ ^ 2 + (2 - δ ^ 2) * (δ / κ) ^ (1 / 2 : ℝ) := by
        have h1 : 1 < 2 - δ ^ 2 := by nlinarith [hδ1.1, hδ1.2]
        have h2 : (δ / κ) ^ (1 / 2 : ℝ) < (2 - δ ^ 2) * (δ / κ) ^ (1 / 2 : ℝ) :=
          lt_mul_of_one_lt_left (Real.rpow_pos_of_pos (div_pos hδ.1 hκ) _) h1
        linarith [sq_pos_of_pos hδ.1]
      have hrt : (δ / κ) ^ (1 / 4 : ℝ) <
          Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * (δ / κ) ^ (1 / 2 : ℝ)) := by
        calc (δ / κ) ^ (1 / 4 : ℝ) = Real.sqrt (((δ / κ) ^ (1 / 4 : ℝ)) ^ 2) :=
              (Real.sqrt_sq (Real.rpow_nonneg (div_pos hδ.1 hκ).le _)).symm
          _ = Real.sqrt ((δ / κ) ^ (1 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast ((δ / κ) ^ (1 / 4 : ℝ)) 2,
                ← Real.rpow_mul (div_pos hδ.1 hκ).le]; congr 2; norm_num
          _ < Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * (δ / κ) ^ (1 / 2 : ℝ)) :=
              Real.sqrt_lt_sqrt (Real.rpow_nonneg (div_pos hδ.1 hκ).le _) hden_gt
      calc δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * (δ / κ) ^ (1 / 2 : ℝ))
          < δ / (δ / κ) ^ (1 / 4 : ℝ) :=
            div_lt_div_of_pos_left hδ.1 (Real.rpow_pos_of_pos (div_pos hδ.1 hκ) _) hrt
        _ = κ ^ (1 / 4 : ℝ) * δ ^ (3 / 4 : ℝ) := by
            rw [Real.div_rpow hδ.1.le hκ.le, div_div_eq_mul_div,
              show δ * κ ^ (1 / 4 : ℝ) / δ ^ (1 / 4 : ℝ) =
                κ ^ (1 / 4 : ℝ) * (δ ^ (1 : ℝ) * δ ^ (-(1 / 4 : ℝ))) by
                  rw [Real.rpow_one, Real.rpow_neg hδ.1.le, div_eq_mul_inv]; ring,
              ← Real.rpow_add hδ.1]
            congr 2; norm_num
  · intro κ hκ δ hδ t w
    have hδ1 : δ ∈ Ioo 0 1 := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
    have hδκ : δ < κ := hδ.2.trans_le (min_le_right _ _)
    have ht_nn : 0 ≤ t := by
      have hln : 0 ≤ Real.log (κ / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr hδκ.le)
      dsimp [t]; positivity
    have hw_eq := ex_2hm_gfSol_w0 hδ1 ht_nn
    have hlog_inv : Real.log (κ / δ) = -Real.log (δ / κ) := by
      rw [show κ / δ = (δ / κ)⁻¹ by rw [inv_div], Real.log_inv]
    have hexp32 : Real.exp (-32 * t) = (δ / κ) ^ 10 := by
      have hid : -32 * t = (10 : ℕ) * Real.log (δ / κ) := by
        dsimp [t]; rw [hlog_inv]; norm_num; ring
      rw [hid, Real.exp_nat_mul, Real.exp_log (div_pos hδ.1 hκ)]
    refine ⟨?_, ?_⟩
    · have hw0 : w 0 = 2 * δ / Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * Real.exp (-32 * t)) := by
        dsimp [w]; rw [hw_eq]; rfl
      rw [hw0, hexp32]
      let u : ℝ := (8 - δ ^ 2) * δ ^ 8 / κ ^ 10
      have hu_nn : 0 ≤ u := by
        have h8 : 0 ≤ 8 - δ ^ 2 := by nlinarith [hδ1.1, hδ1.2]
        dsimp [u]; positivity
      have hid : δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 10 = δ ^ 2 * (1 + u) := by
        dsimp [u]; rw [div_pow]; ring
      have hsqrt : Real.sqrt (δ ^ 2 + (8 - δ ^ 2) * (δ / κ) ^ 10) = δ * Real.sqrt (1 + u) := by
        rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.1.le]
      rw [hsqrt, show (2 * δ) / (δ * Real.sqrt (1 + u)) = 2 / Real.sqrt (1 + u) by
        field_simp [hδ.1.ne']]
      refine ⟨?_, ?_⟩
      · have hrt_le : Real.sqrt (1 + u) ≤ 1 + u / 2 :=
          (Real.sqrt_le_left (by positivity : 0 ≤ 1 + u / 2)).mpr (by nlinarith [sq_nonneg u])
        have hdiv : 2 / (1 + u / 2) ≤ 2 / Real.sqrt (1 + u) :=
          div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr (by linarith)) hrt_le
        have hlin : 2 - u ≤ 2 / (1 + u / 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg u]
        have hu_le : u ≤ (8 / κ ^ 10) * δ ^ 8 := by
          calc (8 - δ ^ 2) * δ ^ 8 / κ ^ 10 ≤ 8 * δ ^ 8 / κ ^ 10 := by
                gcongr; linarith [sq_nonneg δ]
            _ = (8 / κ ^ 10) * δ ^ 8 := by ring
        linarith
      · have h1 : 1 ≤ Real.sqrt (1 + u) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith)
        calc 2 / Real.sqrt (1 + u) ≤ 2 / 1 := div_le_div_of_nonneg_left zero_le_two zero_lt_one h1
          _ = 2 := div_one 2
    · have hw1 : w 1 = δ / Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) := by
        dsimp [w]; rw [hw_eq]; rfl
      rw [hw1]
      have hpos_term : 0 < (2 - δ ^ 2) * Real.exp (-8 * t) :=
        mul_pos (by nlinarith [hδ1.1, hδ1.2]) (Real.exp_pos _)
      have hden_pos : 0 < δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t) :=
        add_pos (sq_pos_of_pos hδ.1) hpos_term
      have hrt_gt : δ < Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) := by
        calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.1.le).symm
          _ < Real.sqrt (δ ^ 2 + (2 - δ ^ 2) * Real.exp (-8 * t)) :=
              Real.sqrt_lt_sqrt (sq_nonneg δ) (lt_add_of_pos_right _ hpos_term)
      exact ⟨div_pos hδ.1 (Real.sqrt_pos.mpr hden_pos),
        (div_lt_one (Real.sqrt_pos.mpr hden_pos)).mpr hrt_gt⟩

/-- Joint intended-domain non-vacuity witness for **Theorem `main_thm_2hm`** (`main_thm_twoHomog`)
using `ex2H`, `(ex2DataX, ex2DataY)`, `sqLoss`, `ex2WStar`, and `ex2W0 ∈ stableSet`. -/
theorem main_thm_twoHomog_nonvacuous :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ κ₂ ≥ κ₁,
      ∃ η > (0 : ℝ), ∃ δtilde b : ℝ → ℝ,
        (∀ t : ℝ, Tendsto (fun δ : ℝ ↦
          gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2WStar)
            (t + Real.log (1 / δ) / (2 * 8)))
          (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitTwoHomog ex2H ex2DataX ex2DataY sqLoss ex2WStar t))) ∧
        trainingLoss ex2H ex2DataX ex2DataY sqLoss
            (escapeLimitTwoHomog ex2H ex2DataX ex2DataY sqLoss ex2WStar 0) ≤
          trainingLoss ex2H ex2DataX ex2DataY sqLoss 0 - η ∧
        (∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          ∀ t ∈ Icc (-Ttilde) Ttilde,
            ‖gfSol ex2H ex2DataX ex2DataY sqLoss (δ • ex2W0)
                (t + T₁ + Real.log (1 / b δ) / (2 * 8) + Real.log (1 / δtilde δ) / (2 * 8)) -
              escapeLimitTwoHomog ex2H ex2DataX ex2DataY sqLoss ex2WStar t‖ ≤
              Ctilde * δ ^ (12 / (12 + 8 * 8) : ℝ)) := by
  have hNpos : 0 < neuralCorrelation ex2H ex2DataX ex2DataY sqLoss ex2WStar := by
    rw [ex_2hm_ncf_wstar]; norm_num
  obtain ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, η, hη, δtilde, b,
    htend, _, _, _, hloss, hmain⟩ :=
    main_thm_twoHomog ex2H_isPosHomogNetwork (isSmoothConvexLoss_sqLoss ex2DataY) ex2DataX
      ex_2hm_kkt hNpos ex_2hm_stableSet
  rw [ex_2hm_ncf_wstar] at htend
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, η, hη, δtilde, b, htend, hloss,
    fun Ttilde ↦ ?_⟩
  obtain ⟨Ctilde, hCtilde, δ₀, hδ₀, hbd⟩ := hmain Ttilde
  refine ⟨Ctilde, hCtilde, δ₀, hδ₀, fun δ hδ t ht ↦ ?_⟩
  have h1 := (hbd δ hδ).2.2.2 t ht
  rwa [ex_2hm_ncf_wstar] at h1

end Example2HM

end Papers.arxiv_2502_15952
