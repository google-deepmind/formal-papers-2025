module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonathan Efroni, Ben Kretzu, Daniel Jiang,
   Jalaj Bhandari, Zheqing, Zhu, Karen Ullrich, "Aligned Multi Objective Optimization",
   arXiv:2502.14096 (v2), https://arxiv.org/abs/2502.14096v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14096.Recurrences
public import Papers.arxiv_2502_14096.Structural

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `CAMOO` Convergence Theorems (`arXiv:2502.14096v2`)

Convergence analysis of weighted gradient descent with the Curvature-Aligned Multi-Objective
Optimizer (`CAMOO`) in both the exact aligned (`AMOO`) and approximate (`ε-AAMOO`) settings from
Yonathan Efroni, Ben Kretzu, Daniel Jiang, Jalaj Bhandari, Zheqing (Bill) Zhu, and Karen Ullrich,
*"Aligned Multi Objective Optimization"* (`arXiv:2502.14096v2`).

## Main declarations

* `Papers.arxiv_2502_14096.exact_amoo_convergence`: global two-regime convergence rate for
  `CAMOO` with step size `1 / (2 * β)` and minimum weight `μ_G / (8 * m * β)` under exact
  objective alignment.
* `Papers.arxiv_2502_14096.epsilon_camoo_convergence`: global two-regime approximate convergence
  rate for `CAMOO` toward any `xStarEps ∈ epsApproxSolutionSet f ε` in the `ε-AAMOO` setting.
* `Papers.arxiv_2502_14096.informal_epsilon_aamoo_camoo`: `ε ^ (1 / 4)` asymptotic residual
  form of the `CAMOO` approximate convergence guarantee.

## Source correspondence

Read against `main_paper.tex` and `appendix.tex`
(`arXiv:2502.14096v2`):

* `\label{thm:exact_amoo_convergence}`: `exact_amoo_convergence`.
* `\label{thm:epsilon_camoo_convergence}`: `epsilon_camoo_convergence`.
* `\label{thm:informal_epsilon_AAMOO}` (`CAMOO` case): `informal_epsilon_aamoo_camoo`.

## Formalization Notes

In `appendix.tex` (lines 351 and 480 of `arXiv:2502.14096v2`), substituting
`ω(t) ≥ t ^ 2 / (2 * (1 + t))` into the intermediate descent bound drops a factor of `1 / 2`.
The theorem statements `\label{thm:exact_amoo_convergence}` and
`\label{thm:epsilon_camoo_convergence}` nevertheless hold verbatim and are proved below via a
weighted-sum directional curvature Gronwall inequality.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2502_14096

variable {m n : ℕ}

/-! ### 1. Weighted-sum directional curvature Gronwall and co-coercivity helpers -/

private lemma rpow_three_div_two_eq_mul_sqrt {q : ℝ} (hq : 0 ≤ q) :
    q ^ ((3 : ℝ) / 2) = q * Real.sqrt q := by
  rcases hq.eq_or_lt with rfl | hpos
  · simp
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma gradient_eq_zero_of_isMinOn {F : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hF : TauCeti.HasLipschitzGrad β F (gradient F)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : IsMinOn F Set.univ y) : gradient F y = 0 := by
  have h0 := smooth_gradient_norm_le hF hy y
  rw [sub_self, mul_zero] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))

private lemma weightedGDStep_norm_sq (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {β : ℝ}
    (hβ : 0 < β) (w : Fin m → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖weightedGDStep f (1 / (2 * β)) w x - y‖ ^ 2 =
      ‖x - y‖ ^ 2 - (1 / β) * ⟪gradient (weightedObjective f w) x, x - y⟫_ℝ +
        (1 / (4 * β ^ 2)) * ‖gradient (weightedObjective f w) x‖ ^ 2 := by
  rw [weightedGDStep_apply, show x - (1 / (2 * β)) • gradient (weightedObjective f w) x - y =
    (x - y) - (1 / (2 * β)) • gradient (weightedObjective f w) x by abel,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * β))]
  field_simp [hβ.ne']; ring

private lemma inv_one_add_le_integral_exp_neg {a : ℝ} (ha : 0 ≤ a) :
    (1 + a)⁻¹ ≤ ∫ t in (0 : ℝ)..1, Real.exp (-a * t) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · have hna : -a ≠ 0 := by linarith
    have hint : ∫ t in (0 : ℝ)..1, Real.exp (-a * t) = (1 - Real.exp (-a)) / a := by
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x) / (-a)) (Real.exp (-a * t)) t := fun t _ ↦
        (((by simpa using (hasDerivAt_id t).const_mul (-a) :
          HasDerivAt (fun x : ℝ ↦ -a * x) (-a) t).exp).div_const (-a)).congr_deriv
          (by field_simp [hna])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-a * t)).intervalIntegrable 0 1)]
      simp only [mul_one, mul_zero, Real.exp_zero]; field_simp [hna]; ring
    have h1a : 0 < 1 + a := by linarith
    have hexp_le : Real.exp (-a) ≤ (1 + a)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ h1a (by linarith [Real.add_one_le_exp a])
    have hnum : a / (1 + a) ≤ 1 - Real.exp (-a) := by
      have : 1 - (1 + a)⁻¹ = a / (1 + a) := by field_simp [h1a.ne']; ring
      linarith
    rw [hint, ← show (a / (1 + a)) / a = (1 + a)⁻¹ by field_simp [h1a.ne', ha_pos.ne']]
    exact div_le_div_of_nonneg_right hnum ha_pos.le

private lemma integral_linear_prod (c a : ℝ) :
    ∫ t in (0 : ℝ)..1, (c - t) * (1 - a * t) = c - (1 + c * a) / 2 + a / 3 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ c * s - (1 + c * a) / 2 * s ^ 2 + a / 3 * s ^ 3)
        ((c - t) * (1 - a * t)) t := fun t _ ↦
    ((((hasDerivAt_id t).const_mul c).fun_sub ((hasDerivAt_pow 2 t).const_mul ((1 + c * a) / 2))
      ).fun_add ((hasDerivAt_pow 3 t).const_mul (a / 3))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ (c - t) * (1 - a * t)).intervalIntegrable 0 1)]
  ring

private lemma line_derivs_three {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ 3 F)
    (x d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (x + s • d)) ⟪gradient F (x + t • d), d⟫_ℝ t ∧
      HasDerivAt (fun s : ℝ ↦ ⟪gradient F (x + s • d), d⟫_ℝ)
        (d.ofLp ⬝ᵥ (Optimization.hessianMat F (x + t • d) *ᵥ d.ofLp)) t ∧
      HasDerivAt (fun s : ℝ ↦ d.ofLp ⬝ᵥ (Optimization.hessianMat F (x + s • d) *ᵥ d.ofLp))
        (iteratedFDeriv ℝ 3 F (x + t • d) ![d, d, d]) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Function.comp_def, toDual_apply_apply] using
      ((hF.differentiable (by norm_num) (x + t • d)).hasGradientAt.hasFDerivAt).comp_hasDerivAt
        t hγ
  · have hg' := (hF.of_le (by norm_num)).contDiffAt.hasDerivAt_gradient_comp hγ
    have heq : ⟪d, TauCeti.hessianOperator F (x + t • d) d⟫_ℝ =
        d.ofLp ⬝ᵥ (Optimization.hessianMat F (x + t • d) *ᵥ d.ofLp) := by
      rw [real_inner_comm, ← Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator]
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm, heq] using
      (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hg'
  · have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 F) (x + t • d) :=
      (hF.contDiffAt (x := x + t • d)).differentiableAt_iteratedFDeriv
        (by norm_num : (2 : WithTop ℕ∞) < 3)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ ![d, d]
    have hcomp := (ev.hasFDerivAt.comp (x + t • d) hd2.hasFDerivAt).comp_hasDerivAt t hγ
    have heq : (fun s : ℝ ↦ d.ofLp ⬝ᵥ (Optimization.hessianMat F (x + s • d) *ᵥ d.ofLp)) =
        (⇑ev ∘ iteratedFDeriv ℝ 2 F) ∘ fun s : ℝ ↦ x + s • d := by
      ext s; rw [Function.comp_apply, Function.comp_apply, ContinuousMultilinearMap.apply_apply,
        Optimization.dotProduct_hessianMat_mulVec, iteratedFDeriv_two_apply]; rfl
    have h3 : (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 F) (x + t • d))) d =
        iteratedFDeriv ℝ 3 F (x + t • d) ![d, d, d] := by
      have htail : Fin.tail ![d, d, d] = ![d, d] := by ext i; fin_cases i <;> rfl
      change fderiv ℝ (iteratedFDeriv ℝ 2 F) (x + t • d) d ![d, d] = _
      rw [iteratedFDeriv_succ_apply_left (m := ![d, d, d]), htail]; rfl
    rwa [← heq, h3] at hcomp

private lemma abs_iteratedFDeriv_three_weightedObjective_le
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Msc : ℝ} (hβ : 0 < β)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Msc)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (z d : EuclideanSpace ℝ (Fin n)) :
    |iteratedFDeriv ℝ 3 (weightedObjective f w) z ![d, d, d]| ≤
      (2 * Msc * Real.sqrt β * ‖d‖) *
        (d.ofLp ⬝ᵥ (Optimization.hessianMat (weightedObjective f w) z *ᵥ d.ofLp)) := by
  have h3_sum : iteratedFDeriv ℝ 3 (weightedObjective f w) z ![d, d, d] =
      ∑ i : Fin m, w i * iteratedFDeriv ℝ 3 (f i) z ![d, d, d] := by
    rw [show weightedObjective f w = ∑ i : Fin m, fun y ↦ w i * f i y by
      ext y; simp [weightedObjective_apply],
      iteratedFDeriv_sum_apply fun i _ ↦ (contDiff_const.mul (hf_sc i).contDiff).contDiffAt]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ w i * f i y) = fun y ↦ w i • f i y from funext fun y ↦ smul_eq_mul _ _,
      iteratedFDeriv_const_smul_apply' (hf_sc i).contDiff.contDiffAt]; rfl
  have h2_sum : d.ofLp ⬝ᵥ (Optimization.hessianMat (weightedObjective f w) z *ᵥ d.ofLp) =
      ∑ i : Fin m, w i * (d.ofLp ⬝ᵥ (Optimization.hessianMat (f i) z *ᵥ d.ofLp)) := by
    rw [hessianMat_weightedObjective (fun i ↦ (hf_sc i).contDiff.of_le (by norm_num)) w z]
    simp [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [h3_sum, h2_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  set q : ℝ := d.ofLp ⬝ᵥ (Optimization.hessianMat (f i) z *ᵥ d.ofLp)
  have hq_nn : 0 ≤ q := by
    simpa only [q, star_trivial] using (Optimization.posSemidef_hessianMat
      ((hf_sc i).contDiff.of_le (by norm_num)) (hf_sc i).convexOn z).dotProduct_mulVec_nonneg d.ofLp
  have hsqrt_le : Real.sqrt q ≤ Real.sqrt β * ‖d‖ := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hβ.le]
    exact Optimization.dotProduct_hessianMat_le_of_hasLipschitzGrad (hf_sc i).contDiff
      (hf_smooth i) z d
  have h3_i : |iteratedFDeriv ℝ 3 (f i) z ![d, d, d]| ≤ (2 * Msc * Real.sqrt β * ‖d‖) * q := by
    have hbd := (hf_sc i).bound z d
    rw [rpow_three_div_two_eq_mul_sqrt hq_nn] at hbd
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hq_nn)
      (mul_nonneg zero_le_two (hf_sc i).nonneg)]
  rw [abs_mul, abs_of_nonneg (hw i)]
  linarith [mul_le_mul_of_nonneg_left h3_i (hw i)]

private lemma weightedObjective_gronwall_curv_bounds [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Msc : ℝ} (hβ : 0 < β)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Msc)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : EuclideanSpace ℝ (Fin n)) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := weightedObjective f w
    let d : EuclideanSpace ℝ (Fin n) := y - x
    let q₀ : ℝ := d.ofLp ⬝ᵥ (Optimization.hessianMat F x *ᵥ d.ofLp)
    let a : ℝ := 2 * Msc * Real.sqrt β * ‖d‖
    q₀ / (1 + a) ≤ ⟪gradient F y, d⟫_ℝ - ⟪gradient F x, d⟫_ℝ ∧
      q₀ * (1 / 2 - a / 6) ≤ F y - F x - ⟪gradient F x, d⟫_ℝ ∧
      q₀ * (3 / 2 - 2 * a / 3) - ‖gradient F y‖ * ‖d‖ ≤
        2 * ⟪gradient F x, x - y⟫_ℝ - (F x - F y) ∧
      q₀ / (1 + a) - ‖gradient F y‖ * ‖d‖ ≤
        2 * ⟪gradient F x, x - y⟫_ℝ - (F x - F y) := by
  intro F d q₀ a
  have hMsc : 0 ≤ Msc := (hf_sc ⟨0, NeZero.pos m⟩).nonneg
  have hF_c3 : ContDiff ℝ 3 F := weightedObjective_contDiff (fun i ↦ (hf_sc i).contDiff) w
  have hF_conv : ConvexOn ℝ Set.univ F :=
    weightedObjective_convexOn (fun i ↦ (hf_sc i).convexOn) hw
  have hq₀_nn : 0 ≤ q₀ := by
    simpa only [q₀, star_trivial] using (Optimization.posSemidef_hessianMat
      (hF_c3.of_le (by norm_num)) hF_conv x).dotProduct_mulVec_nonneg d.ofLp
  let g : ℝ → ℝ := fun t ↦ F (x + t • d)
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient F (x + t • d), d⟫_ℝ
  let g'' : ℝ → ℝ := fun t ↦ d.ofLp ⬝ᵥ (Optimization.hessianMat F (x + t • d) *ᵥ d.ofLp)
  let g''' : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 3 F (x + t • d) ![d, d, d]
  have hd_g : ∀ t, HasDerivAt g (g' t) t := fun t ↦ (line_derivs_three hF_c3 x d t).1
  have hd_g' : ∀ t, HasDerivAt g' (g'' t) t := fun t ↦ (line_derivs_three hF_c3 x d t).2.1
  have hd_g'' : ∀ t, HasDerivAt g'' (g''' t) t := fun t ↦ (line_derivs_three hF_c3 x d t).2.2
  have hg''_cont : Continuous g'' := continuous_iff_continuousAt.mpr fun t ↦ (hd_g'' t).continuousAt
  have hcont_lin : ∀ c : ℝ, Continuous fun t : ℝ ↦ (c - t) * g'' t := fun c ↦
    (continuous_const.sub continuous_id).mul hg''_cont
  have hgron : ∀ t ∈ Set.Icc (0 : ℝ) 1, q₀ * Real.exp (-a * t) ≤ g'' t := by
    have hd_φ : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) * g'' s)
        (Real.exp (a * t) * (a * g'' t + g''' t)) t := fun t ↦
      (((by simpa using (hasDerivAt_id t).const_mul a :
        HasDerivAt (fun s : ℝ ↦ a * s) a t).exp).fun_mul (hd_g'' t)).congr_deriv (by ring)
    have hmono : MonotoneOn (fun t : ℝ ↦ Real.exp (a * t) * g'' t) (Set.Icc (0 : ℝ) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
        (fun t _ ↦ (hd_φ t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hd_φ t).hasDerivWithinAt) fun t _ ↦ mul_nonneg (Real.exp_pos _).le <| by
          linarith [(abs_le.mp (abs_iteratedFDeriv_three_weightedObjective_le hβ hf_smooth hf_sc
            hw (x + t • d) d)).1]
    intro t ht
    have h0t := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [mul_zero, Real.exp_zero, one_mul, g'', zero_smul, add_zero] at h0t
    calc q₀ * Real.exp (-a * t) ≤ (Real.exp (a * t) * g'' t) * Real.exp (-a * t) :=
          mul_le_mul_of_nonneg_right h0t (Real.exp_pos _).le
      _ = g'' t := by rw [mul_comm (Real.exp (a * t)), mul_assoc, ← Real.exp_add]; simp
  have hI1 : q₀ / (1 + a) ≤ ∫ t in (0 : ℝ)..1, g'' t := by
    have hint := intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ ↦ q₀ * Real.exp (-a * t)).intervalIntegrable
        (μ := volume) 0 1) (hg''_cont.intervalIntegrable (μ := volume) 0 1) hgron
    rw [intervalIntegral.integral_const_mul] at hint
    exact ((div_eq_mul_inv q₀ (1 + a)).le.trans
      (mul_le_mul_of_nonneg_left (inv_one_add_le_integral_exp_neg (by positivity)) hq₀_nn)).trans
      hint
  have hint_lin : ∀ c : ℝ, 1 ≤ c →
      q₀ * (c - (1 + c * a) / 2 + a / 3) ≤ ∫ t in (0 : ℝ)..1, (c - t) * g'' t := fun c hc ↦ by
    have hint := intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ ↦ q₀ * ((c - t) * (1 - a * t))).intervalIntegrable
        (μ := volume) 0 1) ((hcont_lin c).intervalIntegrable (μ := volume) 0 1) fun t ht ↦ by
          have hexp : 1 - a * t ≤ Real.exp (-a * t) := by linarith [Real.add_one_le_exp (-a * t)]
          linarith [mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hexp hq₀_nn).trans (hgron t ht))
            (by linarith [ht.2] : 0 ≤ c - t)]
    rwa [intervalIntegral.integral_const_mul, integral_linear_prod c a] at hint
  have hd_sub : ∀ c t : ℝ, HasDerivAt (fun s : ℝ ↦ c - s) (-1) t := fun c t ↦ by
    simpa using (hasDerivAt_const t c).fun_sub (hasDerivAt_id t)
  have hneg_d : x - y = -d := by simp only [d]; abel
  have hcomb_eq : 2 * ⟪gradient F x, x - y⟫_ℝ - (F x - F y) =
      ⟪gradient F y, x - y⟫_ℝ + ∫ t in (0 : ℝ)..1, (2 - t) * g'' t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (((hd_sub 2 t).fun_mul (hd_g' t)).fun_add (hd_g t)).congr_deriv (by ring))
      ((hcont_lin 2).intervalIntegrable 0 1)
    simp only [g, g', zero_smul, add_zero, one_smul, d, add_sub_cancel] at hftc
    rw [hneg_d, inner_neg_right, inner_neg_right]; dsimp [d] at hftc ⊢; linarith
  have hcs : -‖gradient F y‖ * ‖d‖ ≤ ⟪gradient F y, x - y⟫_ℝ := by
    have habs := abs_real_inner_le_norm (gradient F y) (x - y)
    rw [show ‖x - y‖ = ‖d‖ by rw [hneg_d, norm_neg]] at habs; linarith [(abs_le.mp habs).1]
  refine ⟨?_, ?_, by linarith [hint_lin 2 (by norm_num)], ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_g' t)
      (hg''_cont.intervalIntegrable 0 1)
    simp only [g', zero_smul, add_zero, one_smul, d, add_sub_cancel] at hftc; linarith
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((hd_g t).fun_add ((hd_sub 1 t).fun_mul (hd_g' t))).congr_deriv (by ring))
      ((hcont_lin 1).intervalIntegrable 0 1)
    simp only [g, g', zero_smul, add_zero, one_smul, d, add_sub_cancel] at hftc
    linarith [hint_lin 1 le_rfl]
  · have hint_ge := intervalIntegral.integral_mono_on zero_le_one
      (hg''_cont.intervalIntegrable (μ := volume) 0 1)
      ((hcont_lin 2).intervalIntegrable (μ := volume) 0 1) fun t ht ↦ by
        have hg''_nn : 0 ≤ g'' t := by
          simpa only [g'', star_trivial] using (Optimization.posSemidef_hessianMat
            (hF_c3.of_le (by norm_num)) hF_conv (x + t • d)).dotProduct_mulVec_nonneg d.ofLp
        nlinarith only [ht.2, hg''_nn]
    linarith

private lemma norm_gradient_sq_le_beta_inner_of_isMinOn
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ} (hβ : 0 < β)
    (hF_smooth : TauCeti.HasLipschitzGrad β F (gradient F))
    (hF_conv : ConvexOn ℝ Set.univ F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : IsMinOn F Set.univ y)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient F x‖ ^ 2 ≤ β * ⟪gradient F x, x - y⟫_ℝ := by
  set z : EuclideanSpace ℝ (Fin n) := y + β⁻¹ • gradient F x
  have hup := smooth_quadratic_upper hF_smooth y z
  rw [gradient_eq_zero_of_isMinOn hF_smooth hy, inner_zero_left, add_zero,
    show z - y = β⁻¹ • gradient F x by simp only [z]; abel, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), mul_pow,
    show β / 2 * ((β⁻¹) ^ 2 * ‖gradient F x‖ ^ 2) = ‖gradient F x‖ ^ 2 / (2 * β) by
      field_simp [hβ.ne']] at hup
  have hlow := hF_conv.add_inner_le_of_hasFDerivAt
    ((hF_smooth.hasFDerivAt x).differentiableAt.hasGradientAt.hasFDerivAt) z
  rw [show z - x = -(x - y) + β⁻¹ • gradient F x by simp only [z]; abel, inner_add_right,
    inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show β⁻¹ * ‖gradient F x‖ ^ 2 = 2 * (‖gradient F x‖ ^ 2 / (2 * β)) by
      field_simp [hβ.ne']] at hlow
  have hhalf : ‖gradient F x‖ ^ 2 / (2 * β) ≤ F x - F y := by
    rw [div_le_iff₀ (by positivity)]; linarith [smooth_gradient_norm_le hF_smooth hy x]
  have hcomb : ‖gradient F x‖ ^ 2 / β ≤ ⟪gradient F x, x - y⟫_ℝ := by
    have : ‖gradient F x‖ ^ 2 / β = 2 * (‖gradient F x‖ ^ 2 / (2 * β)) := by field_simp [hβ.ne']
    linarith
  rwa [div_le_iff₀ hβ, mul_comm] at hcomb

private lemma camoo_quad_lower_bound [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Mf : ℝ} (hβ : 0 < β)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hμG : 0 < globalAdaptiveStrongConvex f)
    {x : EuclideanSpace ℝ (Fin n)} {w : Fin m → ℝ}
    (hw : IsCamooWeight f (globalAdaptiveStrongConvex f / (8 * m * β)) x w)
    (d : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.IsProbDist w ∧
      (7 / 8) * globalAdaptiveStrongConvex f * ‖d‖ ^ 2 ≤
        d.ofLp ⬝ᵥ (Optimization.hessianMat (weightedObjective f w) x *ᵥ d.ofLp) := by
  set μG : ℝ := globalAdaptiveStrongConvex f
  set wmin : ℝ := μG / (8 * m * β)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hc2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ (hf_sc i).contDiff.of_le (by norm_num)
  have hconv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ (hf_sc i).convexOn
  have hμG_le : μG ≤ β := globalAdaptiveStrongConvex_le hf_smooth (fun i ↦ (hf_sc i).contDiff)
  have hwmin_nn : 0 ≤ wmin := by positivity
  have hmw_le : (m : ℝ) * wmin ≤ 1 / 8 := by
    rw [show (m : ℝ) * wmin = μG / (8 * β) by dsimp [wmin]; field_simp [hm_pos.ne', hβ.ne'],
      div_le_iff₀ (by positivity)]; linarith
  have hw_pair := isCamooWeight_iff.mp hw
  obtain ⟨wStar, hwStar, hμ_le⟩ := exists_isProbDist_le_minEigenvalue hc2 hconv x
  have hproj := wmin_minimal_eigenvalue_mul hc2 hconv hwmin_nn (by linarith) hwStar x
  have hlam : (7 / 8) * μG ≤
      minEigenvalue (∑ i : Fin m, w i • Optimization.hessianMat (f i) x) :=
    (mul_le_mul (by linarith : 7 / 8 ≤ 1 - (m : ℝ) * wmin) hμ_le hμG.le (by linarith)).trans
      (hproj.2.trans (hw_pair.2 hproj.1))
  have hray := minEigenvalue_mul_norm_sq_le (isHermitian_hessianMat_weightedObjective hc2 w x) d
  rw [show ⟪d, (∑ i : Fin m, w i • Optimization.hessianMat (f i) x).toEuclideanLin d⟫_ℝ =
      d.ofLp ⬝ᵥ ((∑ i : Fin m, w i • Optimization.hessianMat (f i) x) *ᵥ d.ofLp) by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm],
    ← hessianMat_weightedObjective hc2 w x] at hray
  rw [← hessianMat_weightedObjective hc2 w x] at hlam
  exact ⟨InMinWeightSimplex.isProbDist hwmin_nn hw_pair.1,
    (mul_le_mul_of_nonneg_right hlam (sq_nonneg ‖d‖)).trans hray⟩

private lemma gronwall_coeff_le_two_thirds_alpha2 [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Mf r : ℝ} (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hμG : 0 < globalAdaptiveStrongConvex f) (hr : 0 ≤ r) :
    2 * Mf * Real.sqrt β * r ≤
      (2 / 3) * (3 * Real.sqrt m * β * Mf / Real.sqrt (globalAdaptiveStrongConvex f)) * r := by
  set μG : ℝ := globalAdaptiveStrongConvex f
  have hμG_le : μG ≤ β := globalAdaptiveStrongConvex_le hf_smooth (fun i ↦ (hf_sc i).contDiff)
  have hsqrt_m : 1 ≤ Real.sqrt m := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos m) : (1 : ℝ) ≤ m)
  have hsqrt_le : Real.sqrt β ≤ Real.sqrt m * β / Real.sqrt μG := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hμG)]
    have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hμG_le) (Real.sqrt_nonneg β)
    rw [Real.mul_self_sqrt hβ.le] at h1; nlinarith only [h1, hsqrt_m, hβ]
  have h2 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * Mf)
  rw [show 2 * Mf * (Real.sqrt m * β / Real.sqrt μG) =
    (2 / 3) * (3 * Real.sqrt m * β * Mf / Real.sqrt μG) by ring] at h2
  exact mul_le_mul_of_nonneg_right h2 hr

/-! ### 2. Exact AMOO convergence of `CAMOO` -/

/-- Global two-regime convergence rate for `Weighted-GD` with the `CAMOO` weight optimizer and
step size `1 / (2 * β)` on `β`-smooth, `Mf`-self-concordant objectives sharing a common minimizer
`xStar` with positive global adaptive strong convexity `μG`. -/
theorem exact_amoo_convergence [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {β Mf : ℝ} (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsCommonMinimizer f xStar)
    (hμG : 0 < globalAdaptiveStrongConvex f)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w : ℕ → Fin m → ℝ}
    (hw : ∀ k, IsCamooWeight f (globalAdaptiveStrongConvex f / (8 * m * β)) (x k) (w k))
    (hx : ∀ k, x (k + 1) = weightedGDStep f (1 / (2 * β)) (w k) (x k)) (k : ℕ) :
    let μG : ℝ := globalAdaptiveStrongConvex f
    let k₀ : ℕ := Int.toNat ⌈16 * β *
      (‖x 0 - xStar‖ * (3 * Real.sqrt m * β * Mf) - Real.sqrt μG) /
      (3 * μG ^ ((3 : ℝ) / 2))⌉
    if k₀ ≤ k then
      ‖x k - xStar‖ ≤ ‖x k₀ - xStar‖ * (1 - 3 * μG / (8 * β)) ^ (((k - k₀ : ℕ) : ℝ) / 2)
    else
      ‖x k - xStar‖ ≤
        ‖x 0 - xStar‖ - k * (μG ^ ((3 : ℝ) / 2) / (16 * β ^ 2 * Real.sqrt m * Mf)) := by
  intro μG k₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hμG_le : μG ≤ β := globalAdaptiveStrongConvex_le hf_smooth (fun i ↦ (hf_sc i).contDiff)
  set α₁ : ℝ := 3 * μG / (4 * β)
  set α₂ : ℝ := 3 * Real.sqrt m * β * Mf / Real.sqrt μG
  set r : ℕ → ℝ := fun j ↦ ‖x j - xStar‖
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₁_le : α₁ ≤ 3 / 4 := by dsimp [α₁]; rw [div_le_iff₀ (by positivity)]; linarith
  have hα₂_pos : 0 < α₂ := by positivity
  have hstep : ∀ j : ℕ,
      r (j + 1) ^ 2 ≤ r j ^ 2 - (21 / 32) * (μG / β) * (r j ^ 2 / (1 + (2 / 3) * α₂ * r j)) := by
    intro j
    set F := weightedObjective f (w j)
    obtain ⟨hw_prob, hq₀_ge⟩ := camoo_quad_lower_bound hβ hf_smooth hf_sc hμG (hw j) (xStar - x j)
    have hF_smooth := weightedObjective_hasLipschitzGrad hf_smooth hw_prob.1 hw_prob.2
    have hF_conv := weightedObjective_convexOn (fun i ↦ (hf_sc i).convexOn) hw_prob.1
    have hF_min : IsMinOn F Set.univ xStar := fun z _ ↦ optimality_of_x_star hxStar hw_prob.1 z
    have hnorm_d : ‖xStar - x j‖ = r j := by
      dsimp [r]; rw [show xStar - x j = -(x j - xStar) by abel, norm_neg]
    have hdesc1 : r (j + 1) ^ 2 ≤ r j ^ 2 - (3 / (4 * β)) * ⟪gradient F (x j), x j - xStar⟫_ℝ := by
      have : r (j + 1) ^ 2 = r j ^ 2 - (1 / β) * ⟪gradient F (x j), x j - xStar⟫_ℝ +
          (1 / (4 * β ^ 2)) * ‖gradient F (x j)‖ ^ 2 := by
        dsimp [r]; rw [hx j]; exact weightedGDStep_norm_sq f hβ (w j) (x j) xStar
      have := mul_le_mul_of_nonneg_left
        (norm_gradient_sq_le_beta_inner_of_isMinOn hβ hF_smooth hF_conv hF_min (x j))
        (by positivity : 0 ≤ 1 / (4 * β ^ 2))
      have : (1 / (4 * β ^ 2)) * (β * ⟪gradient F (x j), x j - xStar⟫_ℝ) =
          (1 / (4 * β)) * ⟪gradient F (x j), x j - xStar⟫_ℝ := by field_simp [hβ.ne']
      have : (1 / β - 1 / (4 * β)) * ⟪gradient F (x j), x j - xStar⟫_ℝ =
          (3 / (4 * β)) * ⟪gradient F (x j), x j - xStar⟫_ℝ := by field_simp [hβ.ne']; ring
      linarith
    have hgron := (weightedObjective_gronwall_curv_bounds hβ hf_smooth hf_sc hw_prob.1
      (x j) xStar).1
    dsimp only at hgron
    rw [gradient_eq_zero_of_isMinOn hF_smooth hF_min, inner_zero_left,
      show ⟪gradient F (x j), xStar - x j⟫_ℝ = -⟪gradient F (x j), x j - xStar⟫_ℝ by
        rw [show xStar - x j = -(x j - xStar) by abel, inner_neg_right], zero_sub, neg_neg] at hgron
    have ha_le : 2 * Mf * Real.sqrt β * ‖xStar - x j‖ ≤ (2 / 3) * α₂ * r j := by
      rw [hnorm_d]
      exact gronwall_coeff_le_two_thirds_alpha2 hβ hMf hf_smooth hf_sc hμG (norm_nonneg _)
    set q₀ : ℝ := (xStar - x j).ofLp ⬝ᵥ (Optimization.hessianMat F (x j) *ᵥ (xStar - x j).ofLp)
    have hq₀_ge' : (7 / 8) * μG * r j ^ 2 ≤ q₀ := by rwa [hnorm_d] at hq₀_ge
    have hq₀_nn : 0 ≤ q₀ := by
      linarith [mul_nonneg (by positivity : 0 ≤ (7 / 8) * μG) (sq_nonneg (r j))]
    have hinner_ge : (7 / 8) * μG * r j ^ 2 / (1 + (2 / 3) * α₂ * r j) ≤
        ⟪gradient F (x j), x j - xStar⟫_ℝ :=
      ((div_le_div_of_nonneg_right hq₀_ge' (by positivity)).trans
        (div_le_div_of_nonneg_left hq₀_nn (by positivity) (by linarith))).trans hgron
    have := mul_le_mul_of_nonneg_left hinner_ge (by positivity : 0 ≤ 3 / (4 * β))
    have : (3 / (4 * β)) * ((7 / 8) * μG * r j ^ 2 / (1 + (2 / 3) * α₂ * r j)) =
        (21 / 32) * (μG / β) * (r j ^ 2 / (1 + (2 / 3) * α₂ * r j)) := by ring
    linarith
  have h_inc : ∀ j : ℕ, 1 / α₂ < r j → r (j + 1) ≤ r j - α₁ / (4 * α₂) := fun j hj ↦ by
    have h1lt : 1 < α₂ * r j := by rwa [div_lt_iff₀' hα₂_pos] at hj
    have hfrac : r j ^ 2 / ((5 / 3) * (α₂ * r j)) ≤ r j ^ 2 / (1 + (2 / 3) * α₂ * r j) := by
      gcongr; linarith
    have : (21 / 32) * (μG / β) * (r j ^ 2 / ((5 / 3) * (α₂ * r j))) =
        (63 / 160) * (μG / (β * α₂)) * r j := by field_simp [hβ.ne', hα₂_pos.ne']; ring
    have hcoeff : α₁ / (2 * α₂) ≤ (63 / 160) * (μG / (β * α₂)) := by
      rw [show α₁ / (2 * α₂) = (60 / 160) * (μG / (β * α₂)) by
        dsimp [α₁]; field_simp [hβ.ne', hα₂_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hsq1 : r (j + 1) ^ 2 ≤ (r j - α₁ / (4 * α₂)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ (21 / 32) * (μG / β))
      have := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (x j - xStar))
      have : (r j - α₁ / (4 * α₂)) ^ 2 =
          r j ^ 2 - (α₁ / (2 * α₂)) * r j + (α₁ / (4 * α₂)) ^ 2 := by ring
      linarith [hstep j, sq_nonneg (α₁ / (4 * α₂))]
    have hr_ge : α₁ / (4 * α₂) ≤ r j := by
      have : α₁ / (4 * α₂) < 1 / α₂ := by
        rw [div_lt_div_iff₀ (by positivity) hα₂_pos]; nlinarith only [hα₁_le, hα₂_pos]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (sub_nonneg.mpr hr_ge) hsq1
  have h_lin : ∀ j : ℕ, r j ≤ 1 / α₂ →
      r (j + 1) ≤ 1 / α₂ ∧ r (j + 1) ^ 2 ≤ (1 - α₁ / 2) * r j ^ 2 + 0 := fun j hj ↦ by
    have hle1 : α₂ * r j ≤ 1 := by rwa [le_div_iff₀' hα₂_pos] at hj
    have hfrac : r j ^ 2 / (5 / 3) ≤ r j ^ 2 / (1 + (2 / 3) * α₂ * r j) := by gcongr; linarith
    have : (21 / 32) * (μG / β) * (r j ^ 2 / (5 / 3)) = (63 / 160) * (μG / β) * r j ^ 2 := by ring
    have hcoeff : α₁ / 2 ≤ (63 / 160) * (μG / β) := by
      rw [show α₁ / 2 = (60 / 160) * (μG / β) by dsimp [α₁]; ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hquad : r (j + 1) ^ 2 ≤ (1 - α₁ / 2) * r j ^ 2 := by
      have := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ (21 / 32) * (μG / β))
      have := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (r j))
      linarith [hstep j]
    exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by nlinarith only [hquad, pow_le_pow_left₀ (norm_nonneg _) hj 2, hα₁_pos, sq_nonneg (r j)]),
      by linarith⟩
  have hmain := two_regime_sq_iteration_bound (fun j ↦ norm_nonneg (x j - xStar))
    (by positivity : 0 < α₁ / (4 * α₂)) (by linarith : 0 < 1 - α₁ / 2)
    (by linarith : 1 - α₁ / 2 < 1) le_rfl h_inc h_lin k
  have hμ32 : μG ^ ((3 : ℝ) / 2) = μG * Real.sqrt μG := rpow_three_div_two_eq_mul_sqrt hμG.le
  have hsq_μ : Real.sqrt μG ≠ 0 := (Real.sqrt_pos.mpr hμG).ne'
  have hsq_m : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hk₀_eq : (‖x 0 - xStar‖ - 1 / α₂) / (α₁ / (4 * α₂)) =
      16 * β * (‖x 0 - xStar‖ * (3 * Real.sqrt m * β * Mf) - Real.sqrt μG) /
        (3 * μG ^ ((3 : ℝ) / 2)) := by
    rw [hμ32]; dsimp [α₁, α₂]; field_simp [hβ.ne', hMf.ne', hμG.ne', hsq_μ, hsq_m]; ring
  have hρ_eq : 1 - α₁ / 2 = 1 - 3 * μG / (8 * β) := by dsimp [α₁]; ring
  have hδ_eq : α₁ / (4 * α₂) * (k : ℝ) =
      (k : ℝ) * (μG ^ ((3 : ℝ) / 2) / (16 * β ^ 2 * Real.sqrt m * Mf)) := by
    rw [hμ32]; dsimp [α₁, α₂]; field_simp [hβ.ne', hMf.ne', hμG.ne', hsq_μ, hsq_m]; ring
  simpa only [hk₀_eq, hρ_eq, hδ_eq, zero_div, Real.sqrt_zero, add_zero] using hmain

/-! ### 3. Approximate `ε`-AAMOO convergence of `CAMOO` -/

private lemma epsilon_camoo_step_invariants [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {β Mf ε α₁ α₂ : ℝ} (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hμG : 0 < globalAdaptiveStrongConvex f) (hε_pos : 0 < ε)
    (hα₁_eq : α₁ = 3 * globalAdaptiveStrongConvex f / (4 * β))
    (hα₂_eq : α₂ = 3 * Real.sqrt m * β * Mf / Real.sqrt (globalAdaptiveStrongConvex f))
    (hε_div_β : ε / β ≤ α₁ ^ 2 / (256 * α₂ ^ 2))
    {xStarEps : EuclideanSpace ℝ (Fin n)} (hxStarEps : xStarEps ∈ epsApproxSolutionSet f ε)
    {x : EuclideanSpace ℝ (Fin n)} {w : Fin m → ℝ}
    (hw : IsCamooWeight f (globalAdaptiveStrongConvex f / (8 * m * β)) x w) :
    let r : ℝ := ‖x - xStarEps‖
    let r' : ℝ := ‖weightedGDStep f (1 / (2 * β)) w x - xStarEps‖
    (1 / α₂ < r → r' ≤ r - α₁ / (16 * α₂)) ∧
      (r ≤ 1 / α₂ → r' ≤ 1 / α₂ ∧ r' ^ 2 ≤ (1 - α₁ / 2) * r ^ 2 + ε / β) := by
  intro r r'
  set μG : ℝ := globalAdaptiveStrongConvex f
  set F : EuclideanSpace ℝ (Fin n) → ℝ := weightedObjective f w
  set q₀ : ℝ := (xStarEps - x).ofLp ⬝ᵥ (Optimization.hessianMat F x *ᵥ (xStarEps - x).ofLp)
  set a : ℝ := 2 * Mf * Real.sqrt β * r
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hμG_le : μG ≤ β := globalAdaptiveStrongConvex_le hf_smooth (fun i ↦ (hf_sc i).contDiff)
  have hα₁_pos : 0 < α₁ := by rw [hα₁_eq]; positivity
  have hα₁_le : α₁ ≤ 3 / 4 := by rw [hα₁_eq, div_le_iff₀ (by positivity)]; linarith
  have hα₂_pos : 0 < α₂ := by rw [hα₂_eq]; positivity
  have hε_half_le : ε / (2 * β) ≤ α₁ ^ 2 / (512 * α₂ ^ 2) := by
    linarith [show ε / (2 * β) = (1 / 2) * (ε / β) by ring,
      show (1 / 2) * (α₁ ^ 2 / (256 * α₂ ^ 2)) = α₁ ^ 2 / (512 * α₂ ^ 2) by ring]
  have hsqrt_ε : Real.sqrt (2 * β * ε) / (2 * β) ≤ α₁ / (22 * α₂) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [div_pow, Real.sq_sqrt (by positivity),
      show 2 * β * ε / (2 * β) ^ 2 = ε / (2 * β) by field_simp [hβ.ne'],
      show (α₁ / (22 * α₂)) ^ 2 = α₁ ^ 2 / (484 * α₂ ^ 2) by ring]
    refine hε_half_le.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg α₁, sq_nonneg α₂]
  obtain ⟨hw_prob, hq₀_ge⟩ := camoo_quad_lower_bound hβ hf_smooth hf_sc hμG hw (xStarEps - x)
  have hnorm_d : ‖xStarEps - x‖ = r := by
    dsimp [r]; rw [show xStarEps - x = -(x - xStarEps) by abel, norm_neg]
  have hq₀_ge' : (7 / 8) * μG * r ^ 2 ≤ q₀ := by rwa [hnorm_d] at hq₀_ge
  have hq₀_nn : 0 ≤ q₀ := by linarith [mul_nonneg (by positivity : 0 ≤ (7 / 8) * μG) (sq_nonneg r)]
  have ha_le : a ≤ (2 / 3) * α₂ * r := by
    rw [hα₂_eq]
    exact gronwall_coeff_le_two_thirds_alpha2 hβ hMf hf_smooth hf_sc hμG (norm_nonneg _)
  have hF_smooth := weightedObjective_hasLipschitzGrad hf_smooth hw_prob.1 hw_prob.2
  choose xStarI hxStarI_min hxStarI_gap using mem_epsApproxSolutionSet.mp hxStarEps
  set fStar : ℝ := ∑ i : Fin m, w i * f i (xStarI i)
  have hfStar_le : ∀ z, fStar ≤ F z := fun z ↦ by
    rw [show F z = ∑ i : Fin m, w i * f i z from weightedObjective_apply f w z]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hxStarI_min i (mem_univ z)) (hw_prob.1 i)
  have hgap : F xStarEps - fStar ≤ ε := by
    rw [show F xStarEps = ∑ i : Fin m, w i * f i xStarEps from weightedObjective_apply f w xStarEps,
      show fStar = ∑ i : Fin m, w i * f i (xStarI i) from rfl, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin m, (w i * f i xStarEps - w i * f i (xStarI i))
        = ∑ i : Fin m, w i * (f i xStarEps - f i (xStarI i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin m, w i * ε :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxStarI_gap i) (hw_prob.1 i)
      _ = ε := by rw [← Finset.sum_mul, hw_prob.2, one_mul]
  have hgrad_xeps : ‖gradient F xStarEps‖ ≤ Real.sqrt (2 * β * ε) :=
    le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) <| by
      rw [Real.sq_sqrt (by positivity)]
      exact (smooth_gradient_norm_le_of_le hF_smooth hβ hfStar_le xStarEps).trans
        (mul_le_mul_of_nonneg_left hgap (by positivity))
  have hexp : r' ^ 2 ≤ r ^ 2 - (1 / β) * ⟪gradient F x, x - xStarEps⟫_ℝ +
      (1 / (2 * β)) * (F x - fStar) := by
    have := weightedGDStep_norm_sq f hβ w x xStarEps
    have := mul_le_mul_of_nonneg_left (smooth_gradient_norm_le_of_le hF_smooth hβ hfStar_le x)
      (by positivity : 0 ≤ 1 / (4 * β ^ 2))
    linarith [show (1 / (4 * β ^ 2)) * (2 * β * (F x - fStar)) =
      (1 / (2 * β)) * (F x - fStar) by field_simp [hβ.ne']; ring]
  obtain ⟨_, hgr2, hgr3, hgr4⟩ :=
    weightedObjective_gronwall_curv_bounds hβ hf_smooth hf_sc hw_prob.1 x xStarEps
  have hgr2' : q₀ * (1 / 2 - a / 6) ≤ F xStarEps - F x - ⟪gradient F x, xStarEps - x⟫_ℝ := by
    simpa only [hnorm_d] using hgr2
  have hgr3' : q₀ * (3 / 2 - 2 * a / 3) - ‖gradient F xStarEps‖ * r ≤
      2 * ⟪gradient F x, x - xStarEps⟫_ℝ - (F x - F xStarEps) := by simpa only [hnorm_d] using hgr3
  have hgr4' : q₀ / (1 + a) - ‖gradient F xStarEps‖ * r ≤
      2 * ⟪gradient F x, x - xStarEps⟫_ℝ - (F x - F xStarEps) := by simpa only [hnorm_d] using hgr4
  have hlin_err : (1 / (2 * β)) * (‖gradient F xStarEps‖ * r) ≤ (α₁ / (22 * α₂)) * r := by
    have h1 : (1 / (2 * β)) * ‖gradient F xStarEps‖ ≤ α₁ / (22 * α₂) :=
      (by ring : (1 / (2 * β)) * ‖gradient F xStarEps‖ = ‖gradient F xStarEps‖ / (2 * β)).le.trans
        ((div_le_div_of_nonneg_right hgrad_xeps (by positivity)).trans hsqrt_ε)
    linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (x - xStarEps))]
  have hb2_base : r' ^ 2 ≤ r ^ 2 - (1 / (2 * β)) *
      (2 * ⟪gradient F x, x - xStarEps⟫_ℝ - (F x - F xStarEps)) + ε / (2 * β) := by
    have : (1 / (2 * β)) * (F xStarEps - fStar) ≤ ε / (2 * β) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hgap (by positivity)
    linarith [show r ^ 2 - (1 / β) * ⟪gradient F x, x - xStarEps⟫_ℝ +
        (1 / (2 * β)) * (F x - fStar) =
      r ^ 2 - (1 / (2 * β)) * (2 * ⟪gradient F x, x - xStarEps⟫_ℝ - (F x - F xStarEps)) +
        (1 / (2 * β)) * (F xStarEps - fStar) by ring]
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have h1lt : 1 < α₂ * r := by rwa [div_lt_iff₀' hα₂_pos] at hj
    have hq_div : (7 / 20) * (α₁ / α₂) * r ≤ (1 / (2 * β)) * (q₀ / (1 + a)) := by
      have h1 : (7 / 8) * μG * r ^ 2 / ((5 / 3) * (α₂ * r)) ≤ q₀ / (1 + a) :=
        (div_le_div_of_nonneg_right hq₀_ge' (by positivity)).trans
          (div_le_div_of_nonneg_left hq₀_nn (by positivity) (by linarith))
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * β)),
        show (1 / (2 * β)) * ((7 / 8) * μG * r ^ 2 / ((5 / 3) * (α₂ * r))) =
          (7 / 20) * (α₁ / α₂) * r by rw [hα₁_eq]; field_simp [hβ.ne', hα₂_pos.ne']; ring]
    have hε_term : ε / (2 * β) ≤ (1 / 512) * (α₁ / α₂) * r :=
      hε_half_le.trans <| ((div_le_div_of_nonneg_right (by nlinarith only [hα₁_pos, hα₁_le])
        (by positivity : 0 ≤ 512 * α₂ ^ 2)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hj.le (by positivity))
    have hsq1 : r' ^ 2 ≤ (r - α₁ / (16 * α₂)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hgr4' (by positivity : 0 ≤ 1 / (2 * β))
      have := mul_le_mul_of_nonneg_right (by norm_num : (1 / 8 + 1 / 22 + 1 / 512 : ℝ) ≤ 7 / 20)
        (by positivity : 0 ≤ (α₁ / α₂) * r)
      linarith [sq_nonneg (α₁ / (16 * α₂)),
        show (r - α₁ / (16 * α₂)) ^ 2 - (r ^ 2 - (1 / 8) * ((α₁ / α₂) * r)) =
          (α₁ / (16 * α₂)) ^ 2 by ring,
        show α₁ / (22 * α₂) * r = (1 / 22) * ((α₁ / α₂) * r) by ring,
        show (1 / 512) * (α₁ / α₂) * r = (1 / 512) * ((α₁ / α₂) * r) by ring,
        show (7 / 20) * (α₁ / α₂) * r = (7 / 20) * ((α₁ / α₂) * r) by ring]
    have hr_ge : α₁ / (16 * α₂) ≤ r := by
      have : α₁ / (16 * α₂) < 1 / α₂ := by
        rw [div_lt_div_iff₀ (by positivity) hα₂_pos]; nlinarith only [hα₁_le, hα₂_pos]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (sub_nonneg.mpr hr_ge) hsq1
  · have hquad : r' ^ 2 ≤ (1 - α₁ / 2) * r ^ 2 + ε / β := by
      by_cases hsmall : r ≤ 1 / (2 * α₂)
      · rw [show ⟪gradient F x, x - xStarEps⟫_ℝ = -⟪gradient F x, xStarEps - x⟫_ℝ by
          rw [show x - xStarEps = -(xStarEps - x) by abel, inner_neg_right]] at hexp
        have ha_small : a ≤ 1 / 3 := by
          have h1 := mul_le_mul_of_nonneg_left hsmall hα₂_pos.le
          rw [show α₂ * (1 / (2 * α₂)) = 1 / 2 by field_simp [hα₂_pos.ne']] at h1; linarith
        have := mul_le_mul_of_nonneg_left hgr2' (by positivity : 0 ≤ 1 / β)
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul hq₀_ge' (by linarith : 4 / 9 ≤ 1 / 2 - a / 6) (by norm_num) hq₀_nn)
          (by positivity : 0 ≤ 1 / β)
        have : (α₁ / 2) * r ^ 2 ≤ (1 / β) * ((7 / 8) * μG * r ^ 2 * (4 / 9)) := by
          rw [show (1 / β) * ((7 / 8) * μG * r ^ 2 * (4 / 9)) = (7 / 18) * (μG / β) * r ^ 2 by
            ring, show (α₁ / 2) * r ^ 2 = (3 / 8) * (μG / β) * r ^ 2 by rw [hα₁_eq]; ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (sq_nonneg r)
        have : (1 / β) * (F xStarEps - fStar) ≤ ε / β := by
          rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hgap hβ.le
        have : 0 ≤ (1 / (2 * β)) * (F x - fStar) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (hfStar_le x))
        linarith [show r ^ 2 - (1 / β) * (-⟪gradient F x, xStarEps - x⟫_ℝ) +
              (1 / (2 * β)) * (F x - fStar) =
            r ^ 2 - (1 / β) * (F xStarEps - F x - ⟪gradient F x, xStarEps - x⟫_ℝ) +
              (1 / β) * (F xStarEps - fStar) - (1 / (2 * β)) * (F x - fStar) by ring]
      · push Not at hsmall
        have ha_med : a ≤ 2 / 3 := by
          have : α₂ * r ≤ 1 := by rwa [le_div_iff₀' hα₂_pos] at hj
          linarith
        have := mul_le_mul_of_nonneg_left hgr3' (by positivity : 0 ≤ 1 / (2 * β))
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul hq₀_ge' (by linarith : 19 / 18 ≤ 3 / 2 - 2 * a / 3) (by norm_num) hq₀_nn)
          (by positivity : 0 ≤ 1 / (2 * β))
        have hlin_sq : (α₁ / (22 * α₂)) * r ≤ (1 / 11) * (α₁ * r ^ 2) := by
          have h1 : 1 / α₂ ≤ 2 * r := by
            linarith [mul_le_mul_of_nonneg_left hsmall.le zero_le_two,
              show 2 * (1 / (2 * α₂)) = 1 / α₂ by ring]
          linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (α₁ / 22) * r),
            show (α₁ / 22) * r * (1 / α₂) = (α₁ / (22 * α₂)) * r by ring,
            show (α₁ / 22) * r * (2 * r) = (1 / 11) * (α₁ * r ^ 2) by ring]
        have : ε / (2 * β) ≤ ε / β := div_le_div_of_nonneg_left hε_pos.le hβ (by linarith)
        have := mul_le_mul_of_nonneg_right
          (by norm_num : (1 : ℝ) / 2 + 1 / 11 ≤ 133 / 216) (by positivity : 0 ≤ α₁ * r ^ 2)
        linarith [show (1 / (2 * β)) * ((7 / 8) * μG * r ^ 2 * (19 / 18)) =
            (133 / 216) * (α₁ * r ^ 2) by rw [hα₁_eq]; ring,
          show (1 - α₁ / 2) * r ^ 2 = r ^ 2 - (1 / 2) * (α₁ * r ^ 2) by ring]
    have hstay_sq : r' ^ 2 ≤ (1 / α₂) ^ 2 := by
      have hε_small : ε / β ≤ (α₁ / 2) * (1 / α₂) ^ 2 := by
        refine hε_div_β.trans ?_
        rw [show (α₁ / 2) * (1 / α₂) ^ 2 = α₁ / (2 * α₂ ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul_of_nonneg_right (by nlinarith only [hα₁_pos, hα₁_le] :
          α₁ ^ 2 ≤ 128 * α₁) (by positivity : 0 ≤ 2 * α₂ ^ 2)]
      have h1 : (1 - α₁ / 2) * r ^ 2 ≤ (1 - α₁ / 2) * (1 / α₂) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj 2) (by linarith)
      linarith
    exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hstay_sq, hquad⟩

/-- Global two-regime approximate convergence rate for `Weighted-GD` with the `CAMOO` weight
optimizer and step size `1 / (2 * β)` toward any point `xStarEps` in the `ε`-approximate solution
set `epsApproxSolutionSet f ε`. -/
theorem epsilon_camoo_convergence [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {β Mf ε : ℝ} (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hμG : 0 < globalAdaptiveStrongConvex f) (hε_pos : 0 < ε)
    (hε_le : ε ≤ globalAdaptiveStrongConvex f ^ 3 / (4 ^ 6 * m * β ^ 3 * Mf ^ 2))
    {xStarEps : EuclideanSpace ℝ (Fin n)} (hxStarEps : xStarEps ∈ epsApproxSolutionSet f ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w : ℕ → Fin m → ℝ}
    (hw : ∀ k, IsCamooWeight f (globalAdaptiveStrongConvex f / (8 * m * β)) (x k) (w k))
    (hx : ∀ k, x (k + 1) = weightedGDStep f (1 / (2 * β)) (w k) (x k)) (k : ℕ) :
    let μG : ℝ := globalAdaptiveStrongConvex f
    let k₀ : ℕ := Int.toNat ⌈64 * β *
      (3 * Real.sqrt m * β * Mf * ‖x 0 - xStarEps‖ / Real.sqrt μG - 1) / (3 * μG)⌉
    if k₀ ≤ k then
      ‖x k - xStarEps‖ ≤
        ‖x k₀ - xStarEps‖ * (1 - 3 * μG / (8 * β)) ^ (((k - k₀ : ℕ) : ℝ) / 2) +
          Real.sqrt (8 / (3 * μG) * ε)
    else
      ‖x k - xStarEps‖ ≤
        ‖x 0 - xStarEps‖ - k * (μG ^ ((3 : ℝ) / 2) / (4 ^ 3 * β ^ 2 * Real.sqrt m * Mf)) := by
  intro μG k₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hμG_le : μG ≤ β := globalAdaptiveStrongConvex_le hf_smooth (fun i ↦ (hf_sc i).contDiff)
  set α₁ : ℝ := 3 * μG / (4 * β)
  set α₂ : ℝ := 3 * Real.sqrt m * β * Mf / Real.sqrt μG
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₁_le : α₁ ≤ 3 / 4 := by dsimp [α₁]; rw [div_le_iff₀ (by positivity)]; linarith
  have hα₂_pos : 0 < α₂ := by positivity
  have hε_div_β : ε / β ≤ α₁ ^ 2 / (256 * α₂ ^ 2) := by
    rw [show α₁ ^ 2 / (256 * α₂ ^ 2) = μG ^ 3 / (4 ^ 6 * m * β ^ 4 * Mf ^ 2) by
        dsimp [α₁, α₂]
        simp only [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]
        rw [Real.sq_sqrt hμG.le]
        field_simp [hβ.ne', hMf.ne', hμG.ne', hm_pos.ne']; ring,
      ← show μG ^ 3 / (4 ^ 6 * m * β ^ 3 * Mf ^ 2) / β =
        μG ^ 3 / (4 ^ 6 * m * β ^ 4 * Mf ^ 2) by field_simp [hβ.ne', hMf.ne', hm_pos.ne']]
    exact div_le_div_of_nonneg_right hε_le hβ.le
  have hinv := fun j ↦ epsilon_camoo_step_invariants (α₁ := α₁) (α₂ := α₂) hβ hMf hf_smooth hf_sc
    hμG hε_pos rfl rfl hε_div_β hxStarEps (hw j)
  have hmain := two_regime_sq_iteration_bound (fun j ↦ norm_nonneg (x j - xStarEps))
    (by positivity : 0 < α₁ / (16 * α₂)) (by linarith : 0 < 1 - α₁ / 2)
    (by linarith : 1 - α₁ / 2 < 1) (by positivity : 0 ≤ ε / β)
    (fun j hj ↦ by rw [hx j]; exact (hinv j).1 hj)
    (fun j hj ↦ by rw [hx j]; exact (hinv j).2 hj) k
  have hsq_μ : Real.sqrt μG ≠ 0 := (Real.sqrt_pos.mpr hμG).ne'
  have hsq_m : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  simpa only [
    show (‖x 0 - xStarEps‖ - 1 / α₂) / (α₁ / (16 * α₂)) =
        64 * β * (3 * Real.sqrt m * β * Mf * ‖x 0 - xStarEps‖ / Real.sqrt μG - 1) / (3 * μG) by
      dsimp [α₁, α₂]; field_simp [hβ.ne', hMf.ne', hμG.ne', hsq_μ, hsq_m]; ring,
    show 1 - α₁ / 2 = 1 - 3 * μG / (8 * β) by dsimp [α₁]; ring,
    show (ε / β) / (1 - (1 - 3 * μG / (8 * β))) = 8 / (3 * μG) * ε by
      field_simp [hβ.ne', hμG.ne']; ring,
    show α₁ / (16 * α₂) * (k : ℝ) =
        (k : ℝ) * (μG ^ ((3 : ℝ) / 2) / (4 ^ 3 * β ^ 2 * Real.sqrt m * Mf)) by
      rw [rpow_three_div_two_eq_mul_sqrt hμG.le]; dsimp [α₁, α₂]
      field_simp [hβ.ne', hMf.ne', hμG.ne', hsq_μ, hsq_m]; ring] using hmain

/-- Asymptotic `ε ^ (1 / 4)` residual form of the approximate `ε`-AAMOO convergence guarantee for
`Weighted-GD` with the `CAMOO` weight optimizer. -/
theorem informal_epsilon_aamoo_camoo [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {β Mf ε : ℝ} (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hμG : 0 < globalAdaptiveStrongConvex f) (hε_pos : 0 < ε)
    (hε_le : ε ≤ globalAdaptiveStrongConvex f ^ 3 / (4 ^ 6 * m * β ^ 3 * Mf ^ 2))
    {xStarEps : EuclideanSpace ℝ (Fin n)} (hxStarEps : xStarEps ∈ epsApproxSolutionSet f ε)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w : ℕ → Fin m → ℝ}
    (hw : ∀ k, IsCamooWeight f (globalAdaptiveStrongConvex f / (8 * m * β)) (x k) (w k))
    (hx : ∀ k, x (k + 1) = weightedGDStep f (1 / (2 * β)) (w k) (x k)) (k : ℕ) :
    let μG : ℝ := globalAdaptiveStrongConvex f
    let k₀ : ℕ := Int.toNat ⌈64 * β *
      (3 * Real.sqrt m * β * Mf * ‖x 0 - xStarEps‖ / Real.sqrt μG - 1) / (3 * μG)⌉
    let f₂ : ℝ := Real.sqrt (8 / (3 * μG)) *
      (μG ^ 3 / (4 ^ 6 * m * β ^ 3 * Mf ^ 2)) ^ ((1 : ℝ) / 4)
    let f₃ : ℝ := μG ^ ((3 : ℝ) / 2) / (4 ^ 3 * β ^ 2 * Real.sqrt m * Mf)
    if k₀ ≤ k then
      ‖x k - xStarEps‖ ≤
        ‖x k₀ - xStarEps‖ * (1 - 3 * μG / (8 * β)) ^ (((k - k₀ : ℕ) : ℝ) / 2) +
          f₂ * ε ^ ((1 : ℝ) / 4)
    else
      ‖x k - xStarEps‖ ≤ ‖x 0 - xStarEps‖ - f₃ * k := by
  intro μG k₀ f₂ f₃
  have hmain := epsilon_camoo_convergence hβ hMf hf_smooth hf_sc hμG hε_pos hε_le hxStarEps
    hw hx k
  dsimp only at hmain
  split_ifs at hmain ⊢ with hk
  · have hmul_ε : Real.sqrt ε = ε ^ ((1 : ℝ) / 4) * ε ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε_pos]; norm_num
    have hsqrt_le : Real.sqrt (8 / (3 * μG) * ε) ≤ f₂ * ε ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_mul (by positivity), hmul_ε, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε_pos.le hε_le (by norm_num))
          (Real.sqrt_nonneg _)) (by positivity)
    linarith
  · dsimp [f₃]; linarith

end Papers.arxiv_2502_14096
