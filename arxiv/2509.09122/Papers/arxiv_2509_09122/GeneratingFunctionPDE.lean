module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09122.CharacteristicKernel
public import Papers.arxiv_2509_09122.Model
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Analytical Expression of the Bivariate Generating Function via Peano–Baker Series

Formalization of Appendix E (`\eqref{solution1}`–`\eqref{chain}`) of Yuntao Lu and Yunxin Zhang,
*Approximation Error of the Burst Approximation for a Stochastic Gene Expression Model*
(`arXiv:2509.09122v3`), proved under standard Lean axioms. Exports `generatorKernelMatrix`,
`peanoBakerGenFun`, `dysonTermDeriv`, `peanoBakerGenFun_satisfies_pde`,
`peanoBakerGenFun_differentiableAt`, `peanoBakerGenFun_unique`,
`matrixGenFun_eq_peanoBakerGenFun`, and `peanoBakerGenFun_figOneRates_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix.Norms.Operator Nat Interval Topology

namespace Papers.arxiv_2509_09122

/-! ### Parametric Dyson / Peano–Baker Derivatives -/

section PeanoBakerDef

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Time-dependent generator kernel matrix `H(s; z, w; t) = D₀ + h(s; z, w; t) D₁`. -/
noncomputable def generatorKernelMatrix (R : GeneExpressionRates S) (z w t s : ℝ) :
    Matrix S S ℝ := R.D₀ + kernelH R s z w t • R.D₁

/-- Peano–Baker (Dyson) series solution `𝒢(z, w; t)` in `\eqref{solution1}`. -/
noncomputable def peanoBakerGenFun (R : GeneExpressionRates S) (z w t : ℝ) : Matrix S S ℝ :=
  TauCeti.dysonSeries (generatorKernelMatrix R z w t) t

/-- Unfolding lemma for `peanoBakerGenFun`. -/
theorem peanoBakerGenFun_def (R : GeneExpressionRates S) (z w t : ℝ) :
    peanoBakerGenFun R z w t = TauCeti.dysonSeries (generatorKernelMatrix R z w t) t := rfl

/-- Initial condition `𝒢(z, w; 0) = I` for the Peano–Baker series `\eqref{solution1}`. -/
theorem peanoBakerGenFun_zero (R : GeneExpressionRates S) (z w : ℝ) :
    peanoBakerGenFun R z w 0 = 1 :=
  TauCeti.dysonSeries_zero _

end PeanoBakerDef

section DysonDeriv

/-- Recursive product-rule derivative of the `n`-th Dyson iterated integral with respect to an
external parameter (`\eqref{chain}`). -/
noncomputable def dysonTermDeriv {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p dp : ℝ → B) : ℕ → ℝ → B
  | 0 => fun _ ↦ 0
  | n + 1 => fun t ↦ ∫ s in (0 : ℝ)..t,
      (dysonTermDeriv p dp n s * p s + TauCeti.dysonTerm p n s * dp s)

/-- Zero parameter derivative gives `dysonTermDeriv p 0 n t = 0`. -/
theorem dysonTermDeriv_zero_right {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p : ℝ → B) (n : ℕ) (t : ℝ) :
    dysonTermDeriv p 0 n t = 0 := by
  induction n generalizing t with | zero => rfl | succ n ih => simp [dysonTermDeriv, ih]

private lemma continuous_dysonTermDeriv {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {p dp : ℝ → B} (hp : Continuous p) (hdp : Continuous dp) (n : ℕ) :
    Continuous (dysonTermDeriv p dp n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact intervalIntegral.continuous_primitive (fun _ _ ↦
      ((ih.mul hp).add ((TauCeti.continuous_dysonTerm hp n).mul hdp)).intervalIntegrable _ _) 0

/-- Additivity of `dysonTermDeriv` in the path derivative `dp`. -/
theorem dysonTermDeriv_add {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {p dp₁ dp₂ : ℝ → B} (hp : Continuous p) (hdp₁ : Continuous dp₁) (hdp₂ : Continuous dp₂)
    (n : ℕ) (t : ℝ) :
    dysonTermDeriv p (dp₁ + dp₂) n t = dysonTermDeriv p dp₁ n t + dysonTermDeriv p dp₂ n t := by
  induction n generalizing t with
  | zero => simp [dysonTermDeriv]
  | succ n ih =>
    have hcont : ∀ {dp : ℝ → B}, Continuous dp → Continuous fun s ↦
        dysonTermDeriv p dp n s * p s + TauCeti.dysonTerm p n s * dp s := fun hdp ↦
      ((continuous_dysonTermDeriv hp hdp n).mul hp).add
        ((TauCeti.continuous_dysonTerm hp n).mul hdp)
    simp only [dysonTermDeriv]
    rw [show (fun s ↦ dysonTermDeriv p (dp₁ + dp₂) n s * p s +
        TauCeti.dysonTerm p n s * (dp₁ + dp₂) s) =
      fun s ↦ (dysonTermDeriv p dp₁ n s * p s + TauCeti.dysonTerm p n s * dp₁ s) +
        (dysonTermDeriv p dp₂ n s * p s + TauCeti.dysonTerm p n s * dp₂ s) from funext fun s ↦ by
        simp only [ih, Pi.add_apply, add_mul, mul_add]; abel]
    exact intervalIntegral.integral_add ((hcont hdp₁).intervalIntegrable _ _)
      ((hcont hdp₂).intervalIntegrable _ _)

/-- Scalar linearity of `dysonTermDeriv` in the path derivative `dp`. -/
theorem dysonTermDeriv_smul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {p dp : ℝ → B} (c : ℝ) (n : ℕ) (t : ℝ) :
    dysonTermDeriv p (c • dp) n t = c • dysonTermDeriv p dp n t := by
  induction n generalizing t with
  | zero => simp [dysonTermDeriv]
  | succ n ih =>
    simp only [dysonTermDeriv]
    rw [show (fun s ↦ dysonTermDeriv p (c • dp) n s * p s + TauCeti.dysonTerm p n s * (c • dp) s) =
        fun s ↦ c • (dysonTermDeriv p dp n s * p s + TauCeti.dysonTerm p n s * dp s) from
          funext fun s ↦ by simp only [ih, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_add],
      intervalIntegral.integral_smul]

private lemma continuous_parametric_dysonTermDeriv {X B : Type*} [TopologicalSpace X]
    [NormedRing B] [NormedAlgebra ℝ B] {p dp : X → ℝ → B}
    (hp : Continuous (Function.uncurry p)) (hdp : Continuous (Function.uncurry dp)) (n : ℕ) :
    Continuous fun q : X × ℝ ↦ dysonTermDeriv (p q.1) (dp q.1) n q.2 := by
  induction n with
  | zero => simpa [dysonTermDeriv] using continuous_const
  | succ n ih =>
    simp_rw [dysonTermDeriv]
    exact intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun x s ↦ dysonTermDeriv (p x) (dp x) n s * p x s +
        TauCeti.dysonTerm (p x) n s * dp x s)
      ((ih.mul hp).add ((TauCeti.continuous_parametric_dysonTerm hp n).mul hdp))

private lemma hasDerivAt_dysonTerm_param {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {p dp : ℝ → ℝ → B} (hp : Continuous (Function.uncurry p))
    (hdp : Continuous (Function.uncurry dp)) {θ₀ r : ℝ}
    (hp_deriv : ∀ θ ∈ Metric.ball θ₀ r, ∀ s : ℝ, HasDerivAt (fun ξ ↦ p ξ s) (dp θ s) θ)
    (n : ℕ) {θ : ℝ} (hθ : θ ∈ Metric.ball θ₀ r) (t : ℝ) :
    HasDerivAt (fun ξ ↦ TauCeti.dysonTerm (p ξ) n t) (dysonTermDeriv (p θ) (dp θ) n t) θ := by
  induction n generalizing θ t with
  | zero => simpa [dysonTermDeriv] using hasDerivAt_const θ (1 : B)
  | succ n ih =>
    simp_rw [TauCeti.dysonTerm_succ, dysonTermDeriv]
    let F : ℝ → ℝ → B := fun ξ s ↦ TauCeti.dysonTerm (p ξ) n s * p ξ s
    let F' : ℝ → ℝ → B := fun ξ s ↦
      dysonTermDeriv (p ξ) (dp ξ) n s * p ξ s + TauCeti.dysonTerm (p ξ) n s * dp ξ s
    have hF : Continuous (Function.uncurry F) :=
      (TauCeti.continuous_parametric_dysonTerm hp n).mul hp
    have hF' : Continuous (Function.uncurry F') :=
      ((continuous_parametric_dysonTermDeriv hp hdp n).mul hp).add
        ((TauCeti.continuous_parametric_dysonTerm hp n).mul hdp)
    obtain ⟨M, hM⟩ := ((isCompact_closedBall θ₀ r).prod isCompact_uIcc).exists_bound_of_continuousOn
      (hF'.norm.continuousOn (s := Metric.closedBall θ₀ r ×ˢ uIcc 0 t))
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds hθ)
      (Eventually.of_forall fun ξ ↦ (hF.comp (Continuous.prodMk_right ξ)).aestronglyMeasurable)
      ((hF.comp (Continuous.prodMk_right θ)).intervalIntegrable 0 t)
      (hF'.comp (Continuous.prodMk_right θ)).aestronglyMeasurable
      (Eventually.of_forall fun s hs ξ hξ ↦ (by
        simpa [Real.norm_eq_abs, abs_norm] using
          hM (ξ, s) ⟨Metric.ball_subset_closedBall hξ, Set.uIoc_subset_uIcc hs⟩))
      (intervalIntegrable_const (c := M))
      (Eventually.of_forall fun s _ ξ hξ ↦ (ih hξ s).mul (hp_deriv ξ hξ s))).2

private lemma abs_sub_le_of_mem_uIcc {a da s : ℝ} (hs : s ∈ uIcc a (a + da)) :
    |s - a| ≤ |da| := by
  rcases Set.mem_uIcc.1 hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
    exact abs_le.2 ⟨by linarith [neg_abs_le da, abs_nonneg da],
      by linarith [le_abs_self da, abs_nonneg da]⟩

private lemma norm_dysonTermDeriv_le {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {p dp : ℝ → B} {R M D : ℝ} (hM1 : 1 ≤ M) (hD0 : 0 ≤ D)
    (hp : ∀ s, |s| ≤ R → ‖p s‖ ≤ M) (hdp : ∀ s, |s| ≤ R → ‖dp s‖ ≤ D)
    (n : ℕ) {t : ℝ} (ht : |t| ≤ R) :
    ‖dysonTermDeriv p dp n t‖ ≤ ‖(1 : B)‖ * D * (n : ℝ) * (M * |t|) ^ n / n ! := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  induction n generalizing t with
  | zero => simp [dysonTermDeriv]
  | succ n ih =>
    set K := ‖(1 : B)‖ * D * ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) / (n ! : ℝ)
    have hbound : ∀ s ∈ Ι (0 : ℝ) t,
        ‖dysonTermDeriv p dp n s * p s + TauCeti.dysonTerm p n s * dp s‖ ≤ K * |s| ^ n := by
      intro s hs
      have hst : |s| ≤ |t| := by
        simpa using abs_sub_le_of_mem_uIcc (a := 0) (da :=
          t) (by simpa using Set.uIoc_subset_uIcc hs)
      have h1 : ‖dysonTermDeriv p dp n s * p s‖ ≤
          ‖(1 : B)‖ * D * (n : ℝ) * M ^ (n + 1) * |s| ^ n / (n ! : ℝ) :=
        (norm_mul_le _ _).trans ((mul_le_mul (ih (hst.trans ht)) (hp s (hst.trans ht))
          (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow, pow_succ]; ring))
      have h2 : ‖TauCeti.dysonTerm p n s * dp s‖ ≤
          ‖(1 : B)‖ * D * M ^ (n + 1) * |s| ^ n / (n ! : ℝ) :=
        (norm_mul_le _ _).trans ((mul_le_mul (TauCeti.norm_dysonTerm_le hp n (hst.trans ht))
          (hdp s (hst.trans ht)) (norm_nonneg _) (by positivity)).trans <|
          (le_mul_of_one_le_right (by positivity) hM1).trans_eq (by rw [mul_pow, pow_succ]; ring))
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      simp only [K, Nat.cast_add, Nat.cast_one]; ring
    rw [dysonTermDeriv]
    refine (norm_integral_le_abs_of_norm_le
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hbound)
      ((by fun_prop : Continuous fun s : ℝ ↦ K * |s| ^ n).intervalIntegrable _ _)).trans_eq ?_
    have hint : |∫ s in 0..t, |s| ^ n| = |t| ^ (n + 1) / (n + 1) := by
      have h := integral_pow_abs_sub_uIoc (a := 0) (b := t) (n := n)
      simp only [sub_zero] at h; rw [abs_intervalIntegral_eq, h, abs_of_nonneg (by positivity)]
    rw [intervalIntegral.integral_const_mul, abs_mul, hint, abs_of_nonneg (by positivity),
      Nat.factorial_succ]
    simp only [K]; push_cast; field_simp; ring

private lemma summable_norm_dysonTermDeriv_bound (B : Type*) [NormedRing B] (D R : ℝ) :
    Summable fun n : ℕ ↦ ‖(1 : B)‖ * D * (n : ℝ) * R ^ n / n ! := by
  rw [← summable_nat_add_iff 1]
  refine ((Real.summable_pow_div_factorial R).mul_left (‖(1 : B)‖ * D * R)).congr fun n ↦ ?_
  rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

private lemma summable_dysonTermDeriv {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {p dp : ℝ → B} (hp : Continuous p) (hdp : Continuous dp) (t : ℝ) :
    Summable fun n ↦ dysonTermDeriv p dp n t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp.continuousOn (s := Icc (-|t|) |t|))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdp.continuousOn (s := Icc (-|t|) |t|))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨by linarith [abs_nonneg t], abs_nonneg t⟩)
  refine .of_norm_bounded (summable_norm_dysonTermDeriv_bound B D (max C 1 * |t|)) fun n ↦
    norm_dysonTermDeriv_le (le_max_right C 1) hD0
      (fun s hs ↦ (hC s (abs_le.1 hs)).trans (le_max_left C 1))
      (fun s hs ↦ hD s (abs_le.1 hs)) n le_rfl

private lemma exists_bound_closedBall_prod_Icc {X B : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [NormedAddCommGroup B] {p : X → ℝ → B} (hp : Continuous (Function.uncurry p))
    (x₀ : X) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall x₀ r, ∀ s, |s| ≤ R → ‖p x s‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ r).prod isCompact_Icc).exists_bound_of_continuousOn
    (hp.norm.continuousOn (s := Metric.closedBall x₀ r ×ˢ Icc (-R) R))
  refine ⟨C, (norm_nonneg (p x₀ 0)).trans ?_, fun x hx s hs ↦ ?_⟩
  · simpa [Real.norm_eq_abs, abs_norm] using
      hC (x₀, 0) ⟨Metric.mem_closedBall_self hr, ⟨neg_nonpos.2 hR, hR⟩⟩
  · simpa [Real.norm_eq_abs, abs_norm] using hC (x, s) ⟨hx, abs_le.1 hs⟩

private lemma hasDerivAt_dysonSeries_param {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {p dp : ℝ → ℝ → B} (hp : Continuous (Function.uncurry p))
    (hdp : Continuous (Function.uncurry dp)) {θ₀ r : ℝ} (hr : 0 < r)
    (hp_deriv : ∀ θ ∈ Metric.ball θ₀ r, ∀ s : ℝ, HasDerivAt (fun ξ ↦ p ξ s) (dp θ s) θ)
    (t : ℝ) :
    HasDerivAt (fun ξ ↦ TauCeti.dysonSeries (p ξ) t)
      (∑' n, dysonTermDeriv (p θ₀) (dp θ₀) n t) θ₀ := by
  set r' := r / 2; have hr' : 0 < r' := half_pos hr
  obtain ⟨C, _, hC⟩ := exists_bound_closedBall_prod_Icc hp θ₀ hr'.le (abs_nonneg t)
  obtain ⟨D, hD0, hD⟩ := exists_bound_closedBall_prod_Icc hdp θ₀ hr'.le (abs_nonneg t)
  rw [show (fun ξ ↦ TauCeti.dysonSeries (p ξ) t) = fun ξ ↦ ∑' n, TauCeti.dysonTerm (p ξ) n t from
    funext fun ξ ↦ ((TauCeti.hasSum_dysonSeries (hp.comp (Continuous.prodMk_right ξ))
      t).tsum_eq).symm]
  refine hasDerivAt_tsum_of_isPreconnected (summable_norm_dysonTermDeriv_bound B D (max C 1 * |t|))
    Metric.isOpen_ball (convex_ball θ₀ r').isPreconnected (fun n ξ hξ ↦
      hasDerivAt_dysonTerm_param hp hdp hp_deriv n
        ((Metric.closedBall_subset_ball (half_lt_self hr)) (Metric.ball_subset_closedBall hξ)) t)
    (fun n ξ hξ ↦ norm_dysonTermDeriv_le (le_max_right C 1) hD0
      (fun s hs ↦ (hC ξ (Metric.ball_subset_closedBall hξ) s hs).trans (le_max_left C 1))
      (fun s hs ↦ hD ξ (Metric.ball_subset_closedBall hξ) s hs) n le_rfl)
    (Metric.mem_ball_self hr') (TauCeti.summable_dysonTerm
      (hp.comp (Continuous.prodMk_right θ₀)) t) (Metric.mem_ball_self hr')

private lemma continuousOn_tsum_dysonTermDeriv_closedBall {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {p dp : (ℝ × ℝ × ℝ) → ℝ → B}
    (hp : Continuous (Function.uncurry p)) (hdp : Continuous (Function.uncurry dp))
    (x₀ : ℝ × ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ∑' n, dysonTermDeriv (p q) (dp q) n q.2.2)
      (Metric.closedBall x₀ r) := by
  have hR : 0 ≤ |x₀.2.2| + r := by linarith [abs_nonneg x₀.2.2]
  obtain ⟨C, _, hC⟩ := exists_bound_closedBall_prod_Icc hp x₀ hr hR
  obtain ⟨D, hD0, hD⟩ := exists_bound_closedBall_prod_Icc hdp x₀ hr hR
  have hqt_le : ∀ q ∈ Metric.closedBall x₀ r, |q.2.2| ≤ |x₀.2.2| + r := fun q hq ↦ by
    have hdist := Metric.mem_closedBall.1 hq; simp only [Prod.dist_eq, Real.dist_eq] at hdist
    linarith [abs_sub_abs_le_abs_sub q.2.2 x₀.2.2,
      (le_max_right _ _).trans ((le_max_right _ _).trans hdist)]
  refine continuousOn_tsum (fun n ↦ ((continuous_parametric_dysonTermDeriv hp hdp n).comp
      (continuous_id.prodMk (continuous_snd.comp continuous_snd))).continuousOn)
    (summable_norm_dysonTermDeriv_bound B D (max C 1 * (|x₀.2.2| + r))) fun n q hq ↦ ?_
  have hM0 : 0 ≤ max C 1 := by positivity
  exact (norm_dysonTermDeriv_le (le_max_right C 1) hD0
    (fun s hs ↦ (hC q hq s hs).trans (le_max_left C 1)) (fun s hs ↦ hD q hq s hs) n
    (hqt_le q hq)).trans (by gcongr; exact hqt_le q hq)

private lemma norm_sub_smul_le_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f D : ℝ → E} {v : E} {x dx c : ℝ} (hf : ∀ s ∈ uIcc x (x + dx), HasDerivAt f (D s) s)
    (hD : ∀ s ∈ uIcc x (x + dx), ‖D s - v‖ ≤ c) : ‖f (x + dx) - f x - dx • v‖ ≤ c * |dx| := by
  have hdiff : ∀ s ∈ uIcc x (x + dx),
      HasDerivWithinAt (fun u ↦ f u - u • v) (D s - v) (uIcc x (x + dx)) s := fun s hs ↦
    (((hf s hs).sub ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)).hasDerivWithinAt
  have hle := (convex_uIcc x (x + dx)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hD left_mem_uIcc right_mem_uIcc
  rw [show (f (x + dx) - (x + dx) • v) - (f x - x • v) = f (x + dx) - f x - dx • v by
    rw [add_smul]; abel, show ‖(x + dx) - x‖ = |dx| from (by simp [Real.norm_eq_abs])] at hle
  exact hle

private lemma hasDerivAt_diag {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F F₂ : ℝ → ℝ → B} {F₁ : B} {t : ℝ} (hF₁ : HasDerivAt (fun τ ↦ F τ t) F₁ t)
    (hF₂ : ∀ τ₁ τ₂, HasDerivAt (F τ₁) (F₂ τ₁ τ₂) τ₂)
    (hF₂_cont : ContinuousAt (Function.uncurry F₂) (t, t)) :
    HasDerivAt (fun τ ↦ F τ τ) (F₁ + F₂ t t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1 hF₂_cont (c / 2) hc2
  have hF₁' := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hF₁) hc2
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁, hF₁'] with h hh₁ hh₂
  have hmvt : ‖F (t + h) (t + h) - F (t + h) t - h • F₂ t t‖ ≤ c / 2 * ‖h‖ := by
    refine (norm_sub_smul_le_mvt (c := c / 2) (fun s _ ↦ hF₂ (t + h) s) fun s hs ↦ ?_).trans_eq
      (by simp [Real.norm_eq_abs])
    have hst : |s - t| ≤ |h| := abs_sub_le_of_mem_uIcc hs
    have hdist : dist (t + h, s) (t, t) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
      exact max_lt (by simpa [Real.dist_eq] using hh₁)
        (hst.trans_lt (by simpa [Real.dist_eq] using hh₁))
    simpa only [Function.uncurry_apply_pair, dist_eq_norm] using (hball₁ hdist).le
  rw [show (F (t + h) (t + h) - F t t) - h • (F₁ + F₂ t t) =
      (F (t + h) (t + h) - F (t + h) t - h • F₂ t t) +
        (F (t + h) t - F t t - h • F₁) by rw [smul_add]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hmvt hh₂).trans_eq (by ring))

private lemma differentiableAt_of_partial_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F Gz Gw Gt : ℝ × ℝ × ℝ → E} {z w t r : ℝ} (hr : 0 < r)
    (hGz_diff : ∀ q ∈ Metric.ball (z, w, t) r,
      HasDerivAt (fun ζ ↦ F (ζ, q.2.1, q.2.2)) (Gz q) q.1)
    (hGw_diff : ∀ q ∈ Metric.ball (z, w, t) r,
      HasDerivAt (fun ω ↦ F (q.1, ω, q.2.2)) (Gw q) q.2.1)
    (hGt_diff : ∀ q ∈ Metric.ball (z, w, t) r,
      HasDerivAt (fun τ ↦ F (q.1, q.2.1, τ)) (Gt q) q.2.2)
    (hGz_cont : ContinuousAt Gz (z, w, t)) (hGw_cont : ContinuousAt Gw (z, w, t))
    (hGt_cont : ContinuousAt Gt (z, w, t)) : DifferentiableAt ℝ F (z, w, t) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (Gz (z, w, t)) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (Gw (z, w, t)) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (Gt (z, w, t))
  refine HasFDerivAt.differentiableAt (f' := L) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; have hc3 : 0 < c / 3 := by linarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1 hGz_cont (c / 3) hc3
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.1 hGw_cont (c / 3) hc3
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.continuousAt_iff.1 hGt_cont (c / 3) hc3
  set δ := min r (min δ₁ (min δ₂ δ₃))
  have hδ : 0 < δ := lt_min hr (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) hδ] with h hh
  have hhnorm : ‖h‖ < δ := by simpa [dist_zero_right] using Metric.mem_ball.1 hh
  have h1 : |h.1| ≤ ‖h‖ := norm_fst_le h
  have h2 : |h.2.1| ≤ ‖h‖ := (norm_fst_le h.2).trans (norm_snd_le h)
  have h3 : |h.2.2| ≤ ‖h‖ := (norm_snd_le h.2).trans (norm_snd_le h)
  have h0z : |z - z| ≤ ‖h‖ := by simp
  have h0w : |w - w| ≤ ‖h‖ := by simp
  have hw1 : |w + h.2.1 - w| ≤ ‖h‖ := by simpa using h2
  have ht1 : |t + h.2.2 - t| ≤ ‖h‖ := by simpa using h3
  have hdist : ∀ {a b c' : ℝ}, |a - z| ≤ ‖h‖ → |b - w| ≤ ‖h‖ → |c' - t| ≤ ‖h‖ →
      dist (a, b, c') (z, w, t) < δ := fun ha hb hc' ↦ by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt (ha.trans_lt hhnorm) (max_lt (hb.trans_lt hhnorm) (hc'.trans_lt hhnorm))
  have hz1 : ∀ {ζ}, ζ ∈ uIcc z (z + h.1) → |ζ - z| ≤ ‖h‖ := fun hζ ↦
    (abs_sub_le_of_mem_uIcc (a := z) (da := h.1) hζ).trans h1
  have hw_s : ∀ {ω}, ω ∈ uIcc w (w + h.2.1) → |ω - w| ≤ ‖h‖ := fun hω ↦
    (abs_sub_le_of_mem_uIcc (a := w) (da := h.2.1) hω).trans h2
  have ht_s : ∀ {τ}, τ ∈ uIcc t (t + h.2.2) → |τ - t| ≤ ‖h‖ := fun hτ ↦
    (abs_sub_le_of_mem_uIcc (a := t) (da := h.2.2) hτ).trans h3
  have hm1 := norm_sub_smul_le_mvt (f := fun ζ ↦ F (ζ, w + h.2.1, t + h.2.2))
    (D := fun ζ ↦ Gz (ζ, w + h.2.1, t + h.2.2)) (v := Gz (z, w, t)) (c := c / 3)
    (fun ζ hζ ↦ hGz_diff _ ((hdist (hz1 hζ) hw1 ht1).trans_le (min_le_left _ _)))
    (fun ζ hζ ↦ by simpa only [dist_eq_norm] using
      (hball₁ ((hdist (hz1 hζ) hw1 ht1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hm2 := norm_sub_smul_le_mvt (f := fun ω ↦ F (z, ω, t + h.2.2))
    (D := fun ω ↦ Gw (z, ω, t + h.2.2)) (v := Gw (z, w, t)) (c := c / 3)
    (fun ω hω ↦ hGw_diff _ ((hdist h0z (hw_s hω) ht1).trans_le (min_le_left _ _)))
    (fun ω hω ↦ by simpa only [dist_eq_norm] using (hball₂ ((hdist h0z (hw_s hω) ht1).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).le)
  have hm3 := norm_sub_smul_le_mvt (f := fun τ ↦ F (z, w, τ))
    (D := fun τ ↦ Gt (z, w, τ)) (v := Gt (z, w, t)) (c := c / 3)
    (fun τ hτ ↦ hGt_diff _ ((hdist h0z h0w (ht_s hτ)).trans_le (min_le_left _ _)))
    (fun τ hτ ↦ by simpa only [dist_eq_norm] using (hball₃ ((hdist h0z h0w (ht_s hτ)).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).le)
  have htel : F ((z, w, t) + h) - F (z, w, t) - L h =
      (F (z + h.1, w + h.2.1, t + h.2.2) - F (z, w + h.2.1, t + h.2.2) - h.1 • Gz (z, w, t)) +
        (F (z, w + h.2.1, t + h.2.2) - F (z, w, t + h.2.2) - h.2.1 • Gw (z, w, t)) +
        (F (z, w, t + h.2.2) - F (z, w, t) - h.2.2 • Gt (z, w, t)) := by
    have hL : L h = h.1 • Gz (z, w, t) + h.2.1 • Gw (z, w, t) + h.2.2 • Gt (z, w, t) := by simp [L]
    rw [hL]; change F (z + h.1, w + h.2.1, t + h.2.2) - F (z, w, t) - _ = _; abel
  have htri : ‖(F (z + h.1, w + h.2.1, t + h.2.2) - F (z, w + h.2.1, t + h.2.2) -
        h.1 • Gz (z, w, t)) +
      (F (z, w + h.2.1, t + h.2.2) - F (z, w, t + h.2.2) - h.2.1 • Gw (z, w, t)) +
      (F (z, w, t + h.2.2) - F (z, w, t) - h.2.2 • Gt (z, w, t))‖ ≤
      c / 3 * |h.1| + c / 3 * |h.2.1| + c / 3 * |h.2.2| :=
    le_trans (norm_add_le _ _)
      (add_le_add (le_trans (norm_add_le _ _) (add_le_add hm1 hm2)) hm3)
  calc ‖F ((z, w, t) + h) - F (z, w, t) - L h‖
      ≤ c / 3 * |h.1| + c / 3 * |h.2.1| + c / 3 * |h.2.2| := by rwa [htel]
    _ ≤ c / 3 * ‖h‖ + c / 3 * ‖h‖ + c / 3 * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by ring

private lemma continuous_kernelH_ts {S : Type*} (R : GeneExpressionRates S) (z : ℝ) {w : ℝ}
    (hv : 0 < R.v) (hw : w < 1) : Continuous fun q : ℝ × ℝ ↦ kernelH R q.2 z w q.1 := by
  simpa only [Function.comp_def, min_self] using (continuous_kernelH_clamp R hv hw).comp
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2, z, w, q.1))

end DysonDeriv

/-! ### PDE Verification, Differentiability, Uniqueness, and CME Identification -/

section PeanoBakerPDE

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma continuousAt_pdeOp (R : GeneExpressionRates S) {F Gz Gw : ℝ × ℝ × ℝ → Matrix S S ℝ}
    {x₀ : ℝ × ℝ × ℝ} (hF : ContinuousAt F x₀) (hGz : ContinuousAt Gz x₀)
    (hGw : ContinuousAt Gw x₀) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ F q * R.D₀ + q.1 • (F q * R.D₁) +
      pdeCoeffA R q.1 q.2.1 • Gz q + pdeCoeffB R q.2.1 • Gw q) x₀ := by
  have ha : Continuous fun q : ℝ × ℝ × ℝ ↦ pdeCoeffA R q.1 q.2.1 := by
    change Continuous fun q : ℝ × ℝ × ℝ ↦ R.u * (1 - q.1) + R.v * q.1 * (q.2.1 - 1); fun_prop
  have hb : Continuous fun q : ℝ × ℝ × ℝ ↦ pdeCoeffB R q.2.1 := by
    change Continuous fun q : ℝ × ℝ × ℝ ↦ R.δ * (1 - q.2.1); fun_prop
  exact (((hF.mul continuousAt_const).add (continuousAt_fst.smul (hF.mul continuousAt_const))).add
    (ha.continuousAt.smul hGz)).add (hb.continuousAt.smul hGw)

private lemma hasDerivAt_peanoBakerGenFun_t (R : GeneExpressionRates S) (z : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun τ ↦ TauCeti.dysonSeries (generatorKernelMatrix R z w τ) t)
      (∑' n, dysonTermDeriv (generatorKernelMatrix R z w t)
        (fun s ↦ deriv (fun τ ↦ kernelH R s z w τ) t • R.D₁) n t) t := by
  have hk := continuous_kernelH_ts R z hv hw
  have hdk : Continuous fun q : ℝ × ℝ ↦ deriv (fun τ ↦ kernelH R q.2 z w τ) q.1 := by
    simpa only [Function.comp_def, min_self] using (continuous_deriv_kernelH_t_clamp R hv hw).comp
      (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2, z, w, q.1))
  have hp_c : Continuous (Function.uncurry fun τ s ↦ generatorKernelMatrix R z w τ s) := by
    dsimp [Function.uncurry, generatorKernelMatrix]; fun_prop
  have hdp_c : Continuous (Function.uncurry fun τ s ↦
      deriv (fun u ↦ kernelH R s z w u) τ • R.D₁) := by unfold Function.uncurry; fun_prop
  exact hasDerivAt_dysonSeries_param hp_c hdp_c zero_lt_one (fun τ _ s ↦
    have hd := hasDerivAt_kernelH_t R s z τ hv hw
    ((hd.smul_const R.D₁).const_add R.D₀).congr_deriv (by rw [hd.deriv])) t

private lemma hasDerivAt_peanoBakerGenFun_z (R : GeneExpressionRates S) (z : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun ζ ↦ peanoBakerGenFun R ζ w t)
      (∑' n, dysonTermDeriv (generatorKernelMatrix R z w t)
        (fun s ↦ deriv (fun ζ ↦ kernelH R s ζ w t) z • R.D₁) n t) z := by
  have hk : Continuous fun q : ℝ × ℝ ↦ kernelH R q.2 q.1 w t := by
    simpa only [Function.comp_def, min_self] using (continuous_kernelH_clamp R hv hw).comp
      (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2, q.1, w, t))
  have hdk : Continuous fun q : ℝ × ℝ ↦ deriv (fun ζ ↦ kernelH R q.2 ζ w t) q.1 := by
    simpa only [Function.comp_def, min_self] using
      (continuous_deriv_kernelH_z_clamp R (w₁ := w)).comp
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2, q.1, w, t))
  have hp_c : Continuous (Function.uncurry fun ζ s ↦ generatorKernelMatrix R ζ w t s) := by
    dsimp [Function.uncurry, generatorKernelMatrix]; fun_prop
  have hdp_c : Continuous (Function.uncurry fun ζ s ↦
      deriv (fun u ↦ kernelH R s u w t) ζ • R.D₁) := by unfold Function.uncurry; fun_prop
  exact hasDerivAt_dysonSeries_param hp_c hdp_c zero_lt_one (fun ζ _ s ↦
    have hd := hasDerivAt_kernelH_z R s ζ w t
    ((hd.smul_const R.D₁).const_add R.D₀).congr_deriv (by rw [hd.deriv])) t

private lemma hasDerivAt_peanoBakerGenFun_w (R : GeneExpressionRates S) (z : ℝ) {w : ℝ} (t : ℝ)
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun ω ↦ peanoBakerGenFun R z ω t)
      (∑' n, dysonTermDeriv (generatorKernelMatrix R z w t)
        (fun s ↦ deriv (fun ω ↦ kernelH R s z ω t) w • R.D₁) n t) w := by
  set w₁ := (w + 1) / 2; set r := (1 - w) / 2
  have hw₁ : w₁ < 1 := by simp only [w₁]; linarith
  have hr : 0 < r := by simp only [r]; linarith
  let p : ℝ → ℝ → Matrix S S ℝ := fun ω s ↦ R.D₀ + kernelH R s z (min ω w₁) t • R.D₁
  let dp : ℝ → ℝ → Matrix S S ℝ := fun ω s ↦ deriv (fun u ↦ kernelH R s z u t) (min ω w₁) • R.D₁
  have hk := (continuous_kernelH_clamp R hv hw₁).comp
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2, z, q.1, t))
  have hdk := (continuous_deriv_kernelH_w_clamp R hv hw₁).comp
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2, z, q.1, t))
  dsimp only [Function.comp_def] at hk hdk
  have hp_c : Continuous (Function.uncurry p) := by dsimp [Function.uncurry, p]; fun_prop
  have hdp_c : Continuous (Function.uncurry dp) := by dsimp [Function.uncurry, dp]; fun_prop
  have hball_lt : ∀ ω ∈ Metric.ball w r, ω < w₁ := fun ω hω ↦ by
    have hlt := (abs_lt.1 (by simpa [Real.dist_eq] using Metric.mem_ball.1 hω)).2
    dsimp only [r, w₁] at *; linarith
  have hp_eq_ball : ∀ ω ∈ Metric.ball w r, p ω = generatorKernelMatrix R z ω t := fun ω hω ↦ by
    ext s i j; simp [p, generatorKernelMatrix, min_eq_left (hball_lt ω hω).le]
  have hparam := hasDerivAt_dysonSeries_param hp_c hdp_c hr (fun ω hω s ↦
    have hd := hasDerivAt_kernelH_w R s z t hv ((hball_lt ω hω).trans hw₁)
    (((hd.smul_const R.D₁).const_add R.D₀).congr_deriv (by
      simp only [dp, min_eq_left (hball_lt ω hω).le, hd.deriv])).congr_of_eventuallyEq <|
      Eventually.mono (Metric.isOpen_ball.mem_nhds hω) fun ξ hξ ↦
        congrFun (hp_eq_ball ξ hξ) s) t
  have hdp_w : dp w = fun s ↦ deriv (fun ω ↦ kernelH R s z ω t) w • R.D₁ := by
    ext s i j; simp [dp, min_eq_left (by simp only [w₁]; linarith : w ≤ w₁)]
  rw [hp_eq_ball w (Metric.mem_ball_self hr), hdp_w] at hparam
  refine hparam.congr_of_eventuallyEq <| Eventually.mono
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) fun ω hω ↦ ?_
  dsimp only [peanoBakerGenFun]; rw [hp_eq_ball ω hω]

/-- **Generating Function PDE (Appendix E, `\eqref{partial1}`)**: for `w < 1` and `0 < R.v`,
`peanoBakerGenFun R z w t` solves `∂_t 𝒢 = 𝒢 D₀ + z 𝒢 D₁ + a(z, w) ∂_z 𝒢 + b(w) ∂_w 𝒢`. -/
theorem peanoBakerGenFun_satisfies_pde (R : GeneExpressionRates S) {z w t : ℝ}
    (hv : 0 < R.v) (hw : w < 1) :
    HasDerivAt (fun τ ↦ peanoBakerGenFun R z w τ)
      (peanoBakerGenFun R z w t * R.D₀ + z • (peanoBakerGenFun R z w t * R.D₁) +
        pdeCoeffA R z w • deriv (fun ζ ↦ peanoBakerGenFun R ζ w t) z +
        pdeCoeffB R w • deriv (fun ω ↦ peanoBakerGenFun R z ω t) w) t := by
  have hk_ts := continuous_kernelH_ts R z hv hw
  have hp_ts : Continuous (Function.uncurry (fun τ s ↦ generatorKernelMatrix R z w τ s)) := by
    unfold Function.uncurry generatorKernelMatrix; fun_prop
  have hp_s : ∀ τ, Continuous (generatorKernelMatrix R z w τ) := fun τ ↦
    hp_ts.comp (Continuous.prodMk_right τ)
  let F : ℝ → ℝ → Matrix S S ℝ := fun τ₁ τ₂ ↦
    TauCeti.dysonSeries (generatorKernelMatrix R z w τ₁) τ₂
  let F₂ : ℝ → ℝ → Matrix S S ℝ := fun τ₁ τ₂ ↦ F τ₁ τ₂ * generatorKernelMatrix R z w τ₁ τ₂
  have hdiag := hasDerivAt_diag (hasDerivAt_peanoBakerGenFun_t R z t hv hw)
    (fun τ₁ τ₂ ↦ TauCeti.hasDerivAt_dysonSeries (hp_s τ₁) τ₂)
    ((TauCeti.continuous_parametric_dysonSeries hp_ts).mul hp_ts).continuousAt
  let p := generatorKernelMatrix R z w t
  let dp_t : ℝ → Matrix S S ℝ := fun s ↦ deriv (fun τ ↦ kernelH R s z w τ) t • R.D₁
  let dp_z : ℝ → Matrix S S ℝ := fun s ↦ deriv (fun ζ ↦ kernelH R s ζ w t) z • R.D₁
  let dp_w : ℝ → Matrix S S ℝ := fun s ↦ deriv (fun ω ↦ kernelH R s z ω t) w • R.D₁
  have hdk_z : Continuous fun s : ℝ ↦ deriv (fun ζ ↦ kernelH R s ζ w t) z := by
    simpa only [Function.comp_def, min_self] using
      (continuous_deriv_kernelH_z_clamp R (w₁ := w)).comp
        (by fun_prop : Continuous fun s : ℝ ↦ (s, z, w, t))
  have hdk_w : Continuous fun s : ℝ ↦ deriv (fun ω ↦ kernelH R s z ω t) w := by
    simpa only [Function.comp_def, min_self] using (continuous_deriv_kernelH_w_clamp R hv hw).comp
      (by fun_prop : Continuous fun s : ℝ ↦ (s, z, w, t))
  have hdp_z_cont : Continuous dp_z := hdk_z.smul continuous_const
  have hdp_w_cont : Continuous dp_w := hdk_w.smul continuous_const
  have hdp_lin : dp_t = pdeCoeffA R z w • dp_z + pdeCoeffB R w • dp_w := by
    ext s i j
    simp only [dp_t, dp_z, dp_w, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, kernelH_satisfies_transport_pde R s z t hv hw]; ring
  have hsum_z : Summable fun n ↦ dysonTermDeriv p dp_z n t :=
    summable_dysonTermDeriv (hp_s t) hdp_z_cont t
  have hsum_w : Summable fun n ↦ dysonTermDeriv p dp_w n t :=
    summable_dysonTermDeriv (hp_s t) hdp_w_cont t
  have hF₁_eq : (∑' n, dysonTermDeriv p dp_t n t) =
      pdeCoeffA R z w • deriv (fun ζ ↦ peanoBakerGenFun R ζ w t) z +
        pdeCoeffB R w • deriv (fun ω ↦ peanoBakerGenFun R z ω t) w := by
    rw [tsum_congr fun n ↦ by
        rw [hdp_lin, dysonTermDeriv_add (hp_s t) (hdp_z_cont.const_smul _)
          (hdp_w_cont.const_smul _), dysonTermDeriv_smul, dysonTermDeriv_smul],
      (hsum_z.const_smul (pdeCoeffA R z w)).tsum_add (hsum_w.const_smul (pdeCoeffB R w)),
      hsum_z.tsum_const_smul (pdeCoeffA R z w), hsum_w.tsum_const_smul (pdeCoeffB R w)]
    exact congrArg₂ (· + ·)
      (congrArg (pdeCoeffA R z w • ·) (hasDerivAt_peanoBakerGenFun_z R z t hv hw).deriv.symm)
      (congrArg (pdeCoeffB R w • ·) (hasDerivAt_peanoBakerGenFun_w R z t hv hw).deriv.symm)
  refine hdiag.congr_deriv ?_
  change (∑' n, dysonTermDeriv p dp_t n t) + F₂ t t = _
  rw [hF₁_eq, show F₂ t t = peanoBakerGenFun R z w t * R.D₀ +
      z • (peanoBakerGenFun R z w t * R.D₁) from (by
    simp only [F₂, F, peanoBakerGenFun, generatorKernelMatrix, kernelH_self, mul_add,
      mul_smul_comm])]
  abel

/-- **Joint Fréchet Differentiability on `{w < 1}`**: for `0 < R.v` and `w < 1`,
`(z, w, t) ↦ peanoBakerGenFun R z w t` is Fréchet differentiable at `(z, w, t)`. -/
theorem peanoBakerGenFun_differentiableAt (R : GeneExpressionRates S) {z w t : ℝ}
    (hv : 0 < R.v) (hw : w < 1) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ peanoBakerGenFun R q.1 q.2.1 q.2.2) (z, w, t) := by
  set r := min ((1 - w) / 2) 1; set w₁ := (w + 1) / 2
  have hr : 0 < r := lt_min (half_pos (sub_pos.2 hw)) zero_lt_one
  have hw₁ : w₁ < 1 := by simp only [w₁]; linarith
  let p_c : (ℝ × ℝ × ℝ) → ℝ → Matrix S S ℝ := fun q s ↦
    R.D₀ + kernelH R s q.1 (min q.2.1 w₁) q.2.2 • R.D₁
  let dp_z : (ℝ × ℝ × ℝ) → ℝ → Matrix S S ℝ := fun q s ↦
    deriv (fun ζ ↦ kernelH R s ζ (min q.2.1 w₁) q.2.2) q.1 • R.D₁
  let dp_w : (ℝ × ℝ × ℝ) → ℝ → Matrix S S ℝ := fun q s ↦
    deriv (fun ω ↦ kernelH R s q.1 ω q.2.2) (min q.2.1 w₁) • R.D₁
  let coord : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ × ℝ := fun qs ↦ (qs.2, qs.1.1, qs.1.2.1, qs.1.2.2)
  have hcoord : Continuous coord := by fun_prop
  have hk := (continuous_kernelH_clamp R hv hw₁).comp hcoord
  have hdkz := (continuous_deriv_kernelH_z_clamp R (w₁ := w₁)).comp hcoord
  have hdkw := (continuous_deriv_kernelH_w_clamp R hv hw₁).comp hcoord
  dsimp only [Function.comp_def, coord] at hk hdkz hdkw
  have hp_c : Continuous (Function.uncurry p_c) := by unfold Function.uncurry p_c; fun_prop
  have hdpz_c : Continuous (Function.uncurry dp_z) := by unfold Function.uncurry dp_z; fun_prop
  have hdpw_c : Continuous (Function.uncurry dp_w) := by unfold Function.uncurry dp_w; fun_prop
  have hqw_le : ∀ q ∈ Metric.ball (z, w, t) r, q.2.1 ≤ w₁ := fun q hq ↦ by
    have hdist := Metric.mem_ball.1 hq; rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq] at hdist
    have hlt := (abs_lt.1 (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hdist)).2
    have hr2 : r ≤ (1 - w) / 2 := min_le_left _ _; dsimp only [w₁]; linarith
  have hqw1 : ∀ q ∈ Metric.ball (z, w, t) r, q.2.1 < 1 := fun q hq ↦ (hqw_le q hq).trans_lt hw₁
  let F : ℝ × ℝ × ℝ → Matrix S S ℝ := fun q ↦ peanoBakerGenFun R q.1 q.2.1 q.2.2
  let Gz : ℝ × ℝ × ℝ → Matrix S S ℝ := fun q ↦ deriv (fun ζ ↦ peanoBakerGenFun R ζ q.2.1 q.2.2) q.1
  let Gw : ℝ × ℝ × ℝ → Matrix S S ℝ := fun q ↦ deriv (fun ω ↦ peanoBakerGenFun R q.1 ω q.2.2) q.2.1
  have hp_eq : ∀ q ∈ Metric.ball (z, w, t) r, p_c q = generatorKernelMatrix R q.1 q.2.1 q.2.2 :=
    fun q hq ↦ by ext s i j; simp [p_c, generatorKernelMatrix, min_eq_left (hqw_le q hq)]
  have hnhds : Metric.ball (z, w, t) r ∈ 𝓝 (z, w, t) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have hF_cont : ContinuousAt F (z, w, t) :=
    (((TauCeti.continuous_parametric_dysonSeries hp_c).comp
      (continuous_id.prodMk (continuous_snd.comp continuous_snd))).continuousAt).congr
      (Eventually.mono hnhds fun q hq ↦ by
        dsimp only [F, peanoBakerGenFun, Function.comp_def, id_eq]; rw [hp_eq q hq])
  have hGz_cont : ContinuousAt Gz (z, w, t) :=
    (((continuousOn_tsum_dysonTermDeriv_closedBall hp_c hdpz_c (z, w, t) r hr.le).mono
      Metric.ball_subset_closedBall).congr (g := Gz) fun q hq ↦
        (hasDerivAt_peanoBakerGenFun_z R q.1 q.2.2 hv (hqw1 q hq)).deriv.trans
          (tsum_congr fun n ↦ by
            rw [← hp_eq q hq, show (fun s ↦ deriv (fun ζ ↦ kernelH R s ζ q.2.1 q.2.2) q.1 •
              R.D₁) = dp_z q from (by ext; simp [dp_z, min_eq_left (hqw_le q hq)])])).continuousAt
      hnhds
  have hGw_cont : ContinuousAt Gw (z, w, t) :=
    (((continuousOn_tsum_dysonTermDeriv_closedBall hp_c hdpw_c (z, w, t) r hr.le).mono
      Metric.ball_subset_closedBall).congr (g := Gw) fun q hq ↦
        (hasDerivAt_peanoBakerGenFun_w R q.1 q.2.2 hv (hqw1 q hq)).deriv.trans
          (tsum_congr fun n ↦ by
            rw [← hp_eq q hq, show (fun s ↦ deriv (fun ω ↦ kernelH R s q.1 ω q.2.2) q.2.1 •
              R.D₁) = dp_w q from (by ext; simp [dp_w, min_eq_left (hqw_le q hq)])])).continuousAt
      hnhds
  exact differentiableAt_of_partial_continuous hr
    (fun q hq ↦ have hd := hasDerivAt_peanoBakerGenFun_z R q.1 q.2.2 hv (hqw1 q hq)
      hd.congr_deriv hd.deriv.symm)
    (fun q hq ↦ have hd := hasDerivAt_peanoBakerGenFun_w R q.1 q.2.2 hv (hqw1 q hq)
      hd.congr_deriv hd.deriv.symm)
    (fun q hq ↦ have hd := peanoBakerGenFun_satisfies_pde R hv (hqw1 q hq)
      hd.congr_deriv hd.deriv.symm)
    hGz_cont hGw_cont ((continuousAt_pdeOp R hF_cont hGz_cont hGw_cont).congr
      (Eventually.mono hnhds fun q hq ↦
        (peanoBakerGenFun_satisfies_pde R hv (hqw1 q hq)).deriv.symm))

/-- **Uniqueness of the Generating Function PDE (`\eqref{partial1}`, `\eqref{solution1}`)**:
any `G` Fréchet differentiable on `{w' < 1}` solving `\eqref{partial1}` with `G(z', w'; 0) = I`
agrees with `peanoBakerGenFun R z w t` for all `w < 1` and `0 < R.v`. -/
theorem peanoBakerGenFun_unique (R : GeneExpressionRates S)
    {G : ℝ → ℝ → ℝ → Matrix S S ℝ} {z w t : ℝ} (hv : 0 < R.v) (hw : w < 1)
    (hdiff : ∀ z' w' τ : ℝ, w' < 1 →
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) (z', w', τ))
    (hpde : ∀ z' w' τ : ℝ, w' < 1 →
      deriv (fun s ↦ G z' w' s) τ =
        G z' w' τ * R.D₀ + z' • (G z' w' τ * R.D₁) +
          pdeCoeffA R z' w' • deriv (fun ζ ↦ G ζ w' τ) z' +
          pdeCoeffB R w' • deriv (fun ω ↦ G z' ω τ) w')
    (hinit : ∀ z' w' : ℝ, w' < 1 → G z' w' 0 = 1) :
    G z w t = peanoBakerGenFun R z w t := by
  let F : ℝ × ℝ × ℝ → Matrix S S ℝ := fun q ↦ G q.1 q.2.1 q.2.2
  let γ : ℝ → ℝ × ℝ × ℝ := fun s ↦ (kernelH R s z w t, charW R s w t, s)
  have hode : ∀ s : ℝ,
      HasDerivAt (fun σ ↦ F (γ σ)) (F (γ s) * generatorKernelMatrix R z w t s) s := by
    intro s; set zs := kernelH R s z w t; set ws := charW R s w t
    have hws : ws < 1 := charW_lt_one R s t hw
    obtain ⟨L, hL⟩ := hdiff zs ws s hws
    have hdz : deriv (fun ζ ↦ G ζ ws s) zs = L (1, 0, 0) :=
      (HasFDerivAt.comp_hasDerivAt (f := fun ζ : ℝ ↦ (ζ, ws, s)) zs hL
        ((hasDerivAt_id' zs).prodMk
          ((hasDerivAt_const zs ws).prodMk (hasDerivAt_const zs s)))).deriv
    have hdw : deriv (fun ω ↦ G zs ω s) ws = L (0, 1, 0) :=
      (HasFDerivAt.comp_hasDerivAt (f := fun ω : ℝ ↦ (zs, ω, s)) ws hL
        ((hasDerivAt_const ws zs).prodMk
          ((hasDerivAt_id' ws).prodMk (hasDerivAt_const ws s)))).deriv
    have hdt : deriv (fun τ ↦ G zs ws τ) s = L (0, 0, 1) :=
      (HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ (zs, ws, τ)) s hL
        ((hasDerivAt_const s zs).prodMk
          ((hasDerivAt_const s ws).prodMk (hasDerivAt_id' s)))).deriv
    refine (HasFDerivAt.comp_hasDerivAt (f := γ) s hL (HasDerivAt.prodMk
      (hasDerivAt_kernelH_s R s z t hv hw) (HasDerivAt.prodMk (hasDerivAt_charW_s R s w t)
        (hasDerivAt_id s)))).congr_deriv ?_
    have hlin : L (-pdeCoeffA R zs ws, -pdeCoeffB R ws, 1) =
        (-pdeCoeffA R zs ws) • L (1, 0, 0) +
          (-pdeCoeffB R ws) • L (0, 1, 0) + (1 : ℝ) • L (0, 0, 1) := by
      rw [show (-pdeCoeffA R zs ws, -pdeCoeffB R ws, (1 : ℝ)) = (-pdeCoeffA R zs ws) • (1, 0, 0) +
        (-pdeCoeffB R ws) • (0, 1, 0) + (1 : ℝ) • (0, 0, 1) by simp]
      change L.toLinearMap _ = _
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
        LinearMap.map_smul]; rfl
    exact hlin.trans (by
      rw [← hdz, ← hdw, ← hdt, one_smul, hpde zs ws s hws]
      simp only [F, γ, zs, ws, generatorKernelMatrix, mul_add, mul_smul_comm, neg_smul]; abel)
  have hk_s : Continuous fun s : ℝ ↦ kernelH R s z w t :=
    (continuous_kernelH_ts R z hv hw).comp (continuous_const.prodMk continuous_id)
  have heq := TauCeti.eq_mul_dysonSeries
    (by unfold generatorKernelMatrix; fun_prop : Continuous (generatorKernelMatrix R z w t)) hode t
  have hlhs : F (γ t) = G z w t := by simp only [F, γ, kernelH_self, charW_self]
  have hrhs0 : F (γ 0) = 1 := hinit (kernelH R 0 z w t) (charW R 0 w t) (charW_lt_one R 0 t hw)
  rw [hlhs, hrhs0, one_mul] at heq; exact heq

private lemma continuousOn_tsum_weighted_prod {P : ℝ → ℕ → ℕ → Matrix S S ℝ}
    (hP : ∀ m n, Continuous fun σ ↦ P σ m n) {s : Set (ℝ × ℝ × ℝ)} {M : ℕ × ℕ → ℝ}
    (hM : Summable M)
    (hs : ∀ q ∈ s, ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|q.1| + 1) ^ p.1 * (|q.2.1| + 1) ^ p.2) *
        ‖P q.2.2 p.1 p.2‖ ≤ M p)
    (a b : ℕ → ℝ) (ha : ∀ k, |a k| ≤ (k : ℝ) + 1) (hb : ∀ k, |b k| ≤ (k : ℝ) + 1)
    (ja jb : ℕ → ℕ) (hja : ∀ k, ja k ≤ k) (hjb : ∀ k, jb k ≤ k) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
      ∑' p : ℕ × ℕ, (a p.1 * q.1 ^ ja p.1 * (b p.2 * q.2.1 ^ jb p.2)) • P q.2.2 p.1 p.2) s := by
  have hfac : ∀ {c x : ℝ} {j k : ℕ}, |c| ≤ (k : ℝ) + 1 → j ≤ k →
      |c| * |x| ^ j ≤ ((k : ℝ) + 1) * (|x| + 1) ^ k := fun {c x j k} hc hj ↦
    mul_le_mul hc ((pow_le_pow_left₀ (abs_nonneg _) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hj)) (pow_nonneg (abs_nonneg _) _)
      (by positivity)
  refine continuousOn_tsum (fun p ↦ (((continuous_const.mul (continuous_fst.pow (ja p.1))).mul
      (continuous_const.mul ((continuous_fst.comp continuous_snd).pow (jb p.2)))).smul
      ((hP p.1 p.2).comp (continuous_snd.comp continuous_snd))).continuousOn) hM fun p q hq ↦ ?_
  refine le_trans ?_ (hs q hq p)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (hfac (x := q.1) (ha p.1) (hja p.1))
    (hfac (x := q.2.1) (hb p.2) (hjb p.2)) (by positivity) (by positivity))
    (norm_nonneg _)).trans_eq (by ring)

/-- **Identification of the CME Generating Function with the Peano–Baker Series**: for a matrix CME
solution `P` on `ℝ` with `P 0 0 0 = 1`, `P 0 m n = 0` (`(m, n) ≠ (0, 0)`), and local weighted
domination on `{w' < 1}`, `matrixGenFun P t z w = peanoBakerGenFun R z w t` (`0 < R.v`, `w < 1`). -/
theorem matrixGenFun_eq_peanoBakerGenFun (R : GeneExpressionRates S)
    {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ} {z w t : ℝ} (hv : 0 < R.v) (hw : w < 1)
    (h00 : P 0 0 0 = 1) (hzero : ∀ m n, (m, n) ≠ (0, 0) → P 0 m n = 0)
    (hcme : ∀ τ : ℝ, SatisfiesCME R P dP τ)
    (hdom : ∀ z' w' τ : ℝ, w' < 1 → ∃ r > 0, ∃ M : ℕ × ℕ → ℝ, Summable M ∧
      ∀ σ ∈ Metric.ball τ r, ∀ p : ℕ × ℕ,
        ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z'| + 1) ^ p.1 * (|w'| + 1) ^ p.2) *
          ‖P σ p.1 p.2‖ ≤ M p) :
    matrixGenFun P t z w = peanoBakerGenFun R z w t := by
  refine peanoBakerGenFun_unique R (G := fun z' w' τ ↦ matrixGenFun P τ z' w') hv hw ?_ ?_
    (fun z' w' _ ↦ matrixGenFun_init_eq_one h00 hzero z' w')
  · intro z' w' τ _
    obtain ⟨r, hr, M, hM, hdom''⟩ := hdom (|z'| + 1) (-(|w'| + 1)) τ (by linarith [abs_nonneg w'])
    set r' := min r 1; have hr' : 0 < r' := lt_min hr zero_lt_one
    have hP_cont : ∀ m n : ℕ, Continuous fun σ ↦ P σ m n := fun m n ↦
      continuous_iff_continuousAt.2 fun σ ↦ ((hcme σ).1 m n).continuousAt
    have hq_dist : ∀ q ∈ Metric.ball (z', w', τ) r', dist q.2.2 τ < r := fun q hq ↦ by
      have hdist := Metric.mem_ball.1 hq; rw [Prod.dist_eq, Prod.dist_eq] at hdist
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt
        (hdist.trans_le (min_le_left _ _))
    have hq_le : ∀ {x y : ℝ}, |x - y| < r' → |x| + 1 ≤ |y| + 2 := fun {x y} hxy ↦ by
      linarith [abs_sub_abs_le_abs_sub x y, hxy.trans_le (min_le_right r 1)]
    have hball_dom : ∀ q ∈ Metric.ball (z', w', τ) r', ∀ σ ∈ Metric.ball q.2.2 (r - dist q.2.2 τ),
        ∀ p : ℕ × ℕ, ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|q.1| + 1) ^ p.1 * (|q.2.1| + 1) ^ p.2) *
          ‖P σ p.1 p.2‖ ≤ M p := fun q hq σ hσ p ↦ by
      have hdist := Metric.mem_ball.1 hq
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
      have hq1 : |q.1| + 1 ≤ |(|z'| + 1)| + 1 := (hq_le (lt_of_le_of_lt (le_max_left _ _)
        hdist)).trans_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ |z'| + 1)]; ring)
      have hq2 : |q.2.1| + 1 ≤ |-(|w'| + 1)| + 1 := (hq_le (lt_of_le_of_lt
        ((le_max_left _ _).trans (le_max_right _ _)) hdist)).trans_eq
          (by rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ |w'| + 1)]; ring)
      refine le_trans ?_ (hdom'' σ (Metric.mem_ball.2 ((dist_triangle σ q.2.2 τ).trans_lt
        (by linarith [Metric.mem_ball.1 hσ]))) p)
      gcongr
    have hq_dom : ∀ q ∈ Metric.ball (z', w', τ) r', ∀ p : ℕ × ℕ,
        ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|q.1| + 1) ^ p.1 * (|q.2.1| + 1) ^ p.2) *
          ‖P q.2.2 p.1 p.2‖ ≤ M p := fun q hq p ↦
      hball_dom q hq q.2.2 (Metric.mem_ball_self (sub_pos.2 (hq_dist q hq))) p
    let F : ℝ × ℝ × ℝ → Matrix S S ℝ := fun q ↦ matrixGenFun P q.2.2 q.1 q.2.1
    let Gz : ℝ × ℝ × ℝ → Matrix S S ℝ := fun q ↦
      ∑' p : ℕ × ℕ, ((p.1 : ℝ) * q.1 ^ (p.1 - 1) * q.2.1 ^ p.2) • P q.2.2 p.1 p.2
    let Gw : ℝ × ℝ × ℝ → Matrix S S ℝ := fun q ↦
      ∑' p : ℕ × ℕ, (q.1 ^ p.1 * ((p.2 : ℝ) * q.2.1 ^ (p.2 - 1))) • P q.2.2 p.1 p.2
    have hnhds := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr' : (z', w', τ) ∈ _)
    have h1 : ∀ k : ℕ, |(1 : ℝ)| ≤ (k : ℝ) + 1 := fun _ ↦ by simp
    have hk : ∀ k : ℕ, |(k : ℝ)| ≤ (k : ℝ) + 1 := fun _ ↦ by simp
    have hF_c : ContinuousAt F (z', w', τ) := ((continuousOn_tsum_weighted_prod hP_cont hM hq_dom
      (fun _ ↦ 1) (fun _ ↦ 1) h1 h1 id id (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).congr fun q _ ↦
        tsum_congr fun p ↦ by simp only [one_mul, id_eq]).continuousAt hnhds
    have hGz_c : ContinuousAt Gz (z', w', τ) := ((continuousOn_tsum_weighted_prod hP_cont hM hq_dom
      (fun k ↦ (k : ℝ)) (fun _ ↦ 1) hk h1 (fun k ↦ k - 1) id (fun k ↦ Nat.sub_le k 1)
      (fun _ ↦ le_rfl)).congr fun q _ ↦ tsum_congr fun p ↦ by simp).continuousAt hnhds
    have hGw_c : ContinuousAt Gw (z', w', τ) := ((continuousOn_tsum_weighted_prod hP_cont hM hq_dom
      (fun _ ↦ 1) (fun k ↦ (k : ℝ)) h1 hk id (fun k ↦ k - 1) (fun _ ↦ le_rfl)
      (fun k ↦ Nat.sub_le k 1)).congr fun q _ ↦ tsum_congr fun p ↦ by simp).continuousAt hnhds
    have hsumm : ∀ q ∈ Metric.ball (z', w', τ) r', Summable fun p : ℕ × ℕ ↦
        ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|q.1| + 1) ^ p.1 * (|q.2.1| + 1) ^ p.2) *
          ‖P q.2.2 p.1 p.2‖ := fun q hq ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (hq_dom q hq) hM
    have hGz_d : ∀ q ∈ Metric.ball (z', w', τ) r', HasDerivAt (fun ζ ↦ F (ζ, q.2.1, q.2.2))
        (Gz q) q.1 := fun q hq ↦ hasDerivAt_matrixGenFun_z (hsumm q hq)
    have hGw_d : ∀ q ∈ Metric.ball (z', w', τ) r', HasDerivAt (fun ω ↦ F (q.1, ω, q.2.2))
        (Gw q) q.2.1 := fun q hq ↦ hasDerivAt_matrixGenFun_w (hsumm q hq)
    exact differentiableAt_of_partial_continuous hr' hGz_d hGw_d
      (fun q hq ↦ (cme_implies_genFun_pde R (sub_pos.2 (hq_dist q hq)) (fun σ _ ↦ hcme σ) hM
        (hball_dom q hq)).congr_deriv (congrArg₂ (fun x y ↦ F q * R.D₀ + q.1 • (F q * R.D₁) +
          pdeCoeffA R q.1 q.2.1 • x + pdeCoeffB R q.2.1 • y) (hGz_d q hq).deriv (hGw_d q hq).deriv))
      hGz_c hGw_c (continuousAt_pdeOp R hF_c hGz_c hGw_c)
  · intro z' w' τ hw'
    obtain ⟨r, hr, M, hM, hdom'⟩ := hdom z' w' τ hw'
    exact (cme_implies_genFun_pde R hr (fun σ _ ↦ hcme σ) hM hdom').deriv

/-- Non-vacuity witness for `figOneRates` at `(0, 0, 1)` with `t = 0` initial value and full
`{w' < 1}` Fréchet differentiability required by `peanoBakerGenFun_unique`. -/
theorem peanoBakerGenFun_figOneRates_witness :
    peanoBakerGenFun figOneRates 0 0 0 = 1 ∧
      HasDerivAt (fun τ ↦ peanoBakerGenFun figOneRates 0 0 τ)
        (peanoBakerGenFun figOneRates 0 0 1 * figOneRates.D₀ +
          (0 : ℝ) • (peanoBakerGenFun figOneRates 0 0 1 * figOneRates.D₁) +
          pdeCoeffA figOneRates 0 0 • deriv (fun ζ ↦ peanoBakerGenFun figOneRates ζ 0 1) 0 +
          pdeCoeffB figOneRates 0 • deriv (fun ω ↦ peanoBakerGenFun figOneRates 0 ω 1) 0) 1 ∧
      (∀ z' w' τ : ℝ, w' < 1 → DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℝ ↦ peanoBakerGenFun figOneRates q.1 q.2.1 q.2.2) (z', w', τ)) := by
  have hv : 0 < figOneRates.v := by rw [figOneRates_v]; norm_num
  exact ⟨peanoBakerGenFun_zero figOneRates 0 0,
    peanoBakerGenFun_satisfies_pde figOneRates hv (by norm_num),
    fun _ _ _ hw' ↦ peanoBakerGenFun_differentiableAt figOneRates hv hw'⟩

end PeanoBakerPDE

end Papers.arxiv_2509_09122
