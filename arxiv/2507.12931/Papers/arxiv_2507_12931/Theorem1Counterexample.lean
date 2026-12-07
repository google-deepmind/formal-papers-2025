module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongze Tan, Yuchen Li, "Improving DAPO from
   a Mixed-Policy Perspective", arXiv:2507.12931 (v3), https://arxiv.org/abs/2507.12931v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2507_12931.Foundations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Counterexample to the Literal $\sqrt{K \underline{w}}$ Denominator in Theorem 1

This module constructs an explicit, genuine probabilistic and stochastic counterexample showing
that the literal displayed bound in Theorem 1 of Hongze Tan and Yuchen Li, *Improving DAPO from a
Mixed-Policy Perspective*, `arXiv:2507.12931v3` (`main.tex`, lines 71–80), which places
$\underline{w}$ inside the square root
$$\min_{0 \le k \le K - 1} \mathbb{E}\left[\|\nabla J(\theta^k)\|^2\right]
  \le \sqrt{\frac{2(J(\theta^*) - J(\theta^0)) L \bar{w}}{K \underline{w}}}\,\sigma,$$
fails when $0 < \underline{w} < 1$, under standard Lean axioms.

## Construction

1. A $C^1$ piecewise-smooth $1$-Lipschitz-smooth objective `counterexampleObj : ℝ → ℝ` with
   $1$-bounded gradient `counterexampleGrad θ = max 0 (min 1 (5 / 2 - θ))`, satisfying
   $J(0) = 0$ and global maximum $J(5 / 2) = 2$.
2. Genuine positive probability distributions $\pi_\theta = (1/1000, 999/1000)$ and
   $\pi_\phi = (999/1000, 1/1000)$ on `Fin 2`, clipping bounds $\underline{w} = 1/16$ and
   $\bar{w} = 1$, and the i.i.d. product probability measure $\mu = \nu^{\otimes 100}$ on
   $\Omega = \mathrm{Fin}\; 100 \to \mathrm{Fin}\; 2$ with step-wise clipped importance-weighted
   gradient estimator $G_k(\theta, \omega) = w(\omega_k)\,\nabla J(\theta)$.
3. At the scheduled learning rate $\alpha = c / \sqrt{100} = 1 / 5$, along the high-probability
   event $\omega_0 \equiv 0$ (which has $\mu(\{\omega_0\}) = (999/1000)^{100} \ge 9/10$), the
   iterates satisfy $\theta^k(\omega_0) = k / 80 < 3 / 2$ for every $k < 100$, so
   $\|\nabla J(\theta^k(\omega_0))\|^2 = 1$ and hence
   $\mathbb{E}[\|\nabla J(\theta^k)\|^2] \ge 9 / 10 > 4 / 5 =
   \sqrt{2 (2 - 0) \cdot 1 \cdot 1 / (100 \cdot (1/16))} \cdot 1$.

## Main declarations

- `Papers.arxiv_2507_12931.counterexampleObj`
- `Papers.arxiv_2507_12931.counterexampleGrad`
- `Papers.arxiv_2507_12931.hasDerivAt_counterexampleObj`
- `Papers.arxiv_2507_12931.gradient_counterexampleObj`
- `Papers.arxiv_2507_12931.counterexampleObj_isLipschitzSmooth`
- `Papers.arxiv_2507_12931.counterexampleObj_mem_finiteSumLipschitzSmooth`
- `Papers.arxiv_2507_12931.counterexampleObj_hasBoundedGradient`
- `Papers.arxiv_2507_12931.counterexample_theorem1_sqrt_w_low`
- `Papers.arxiv_2507_12931.counterexample_theorem1_sqrt_w_low_deterministic`

## Source correspondence

Corresponds to the Section 2 Theorem 1 discrepancy note documented in
`Papers/arxiv_2507_12931/README.md` (`## Formalization Notes`) for
`main.tex` (lines 71–80), complementing the repaired convergence
bound `min_expected_grad_norm_sq_le_repaired` in `Papers/arxiv_2507_12931/Foundations.lean`.
-/

public section

open Filter Set MeasureTheory InnerProductSpace
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2507_12931

/-! ### 1. Piecewise-smooth $1$-Lipschitz-smooth objective with $1$-bounded gradient -/

section Objective

/-- Piecewise-smooth $C^1$ objective on $\mathbb{R}$: linear with slope $1$ on $(-\infty, 3/2]$,
concave quadratic $2 - \frac{1}{2}(5/2 - \theta)^2$ on $(3/2, 5/2]$, and constant $2$ on
$(5/2, \infty)$. -/
noncomputable def counterexampleObj (θ : ℝ) : ℝ :=
  if θ ≤ 3 / 2 then θ
  else if θ ≤ 5 / 2 then 2 - (1 / 2) * (5 / 2 - θ) ^ 2
  else 2

/-- Definitional unfolding of `counterexampleObj`. -/
theorem counterexampleObj_def :
    counterexampleObj = fun θ : ℝ ↦
      if θ ≤ 3 / 2 then θ
      else if θ ≤ 5 / 2 then 2 - (1 / 2) * (5 / 2 - θ) ^ 2
      else 2 := by
  ext θ
  unfold counterexampleObj
  rfl

@[simp, grind =]
theorem counterexampleObj_apply (θ : ℝ) :
    counterexampleObj θ =
      if θ ≤ 3 / 2 then θ
      else if θ ≤ 5 / 2 then 2 - (1 / 2) * (5 / 2 - θ) ^ 2
      else 2 := by
  unfold counterexampleObj
  rfl

/-- Derivative $\theta \mapsto \max(0, \min(1, 5/2 - \theta))$ of `counterexampleObj`. -/
noncomputable def counterexampleGrad (θ : ℝ) : ℝ := max 0 (min 1 (5 / 2 - θ))

/-- Definitional unfolding of `counterexampleGrad`. -/
theorem counterexampleGrad_def :
    counterexampleGrad = fun θ : ℝ ↦ max 0 (min 1 (5 / 2 - θ)) := by
  ext θ
  unfold counterexampleGrad
  rfl

@[simp, grind =]
theorem counterexampleGrad_apply (θ : ℝ) :
    counterexampleGrad θ = max 0 (min 1 (5 / 2 - θ)) := by
  unfold counterexampleGrad
  rfl

/-- Initial value $J(0) = 0$. -/
theorem counterexampleObj_zero : counterexampleObj 0 = 0 := by
  rw [counterexampleObj_apply]
  norm_num

/-- Optimal value $J(5/2) = 2$. -/
theorem counterexampleObj_opt : counterexampleObj (5 / 2) = 2 := by
  rw [counterexampleObj_apply]
  norm_num

/-- Global optimality: $J(\theta) \le J(5/2)$ for all $\theta \in \mathbb{R}$. -/
theorem counterexampleObj_le_at_opt : ∀ θ : ℝ, counterexampleObj θ ≤ counterexampleObj (5 / 2) := by
  intro θ
  rw [counterexampleObj_opt, counterexampleObj_apply]
  split_ifs with h₁ h₂
  · linarith
  · nlinarith [sq_nonneg (5 / 2 - θ)]
  · exact le_rfl

/-- Derivative of the middle quadratic branch $\theta \mapsto 2 - \frac{1}{2}(5/2 - \theta)^2$. -/
private theorem hasDerivAt_quadBranch (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 - (1 / 2) * (5 / 2 - x) ^ 2) (5 / 2 - θ) θ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 5 / 2 - x) (-1) θ := (hasDerivAt_id θ).const_sub (5 / 2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (5 / 2 - x) ^ 2) (2 * (5 / 2 - θ) ^ (2 - 1) * (-1)) θ :=
    h1.pow 2
  have h3 := (h2.const_mul (1 / 2 : ℝ)).const_sub (2 : ℝ)
  convert h3 using 1
  ring

/-- `counterexampleObj` agrees with the quadratic branch on $[3/2, 5/2]$. -/
private theorem counterexampleObj_eq_quadBranch {x : ℝ} (hx₁ : 3 / 2 ≤ x) (hx₂ : x ≤ 5 / 2) :
    counterexampleObj x = 2 - (1 / 2) * (5 / 2 - x) ^ 2 := by
  rw [counterexampleObj_apply]
  rcases eq_or_lt_of_le hx₁ with rfl | hlt
  · norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ (hlt.not_ge h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hx₂).elim]

/-- `counterexampleObj` equals $2$ for all $x \ge 5/2$. -/
private theorem counterexampleObj_eq_two {x : ℝ} (hx : 5 / 2 ≤ x) :
    counterexampleObj x = 2 := by
  rw [counterexampleObj_apply]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
      ite_eq_right_iff.mpr fun h ↦ (hlt.not_ge h).elim]

/-- `counterexampleObj` is everywhere differentiable with derivative `counterexampleGrad`. -/
theorem hasDerivAt_counterexampleObj (θ : ℝ) :
    HasDerivAt counterexampleObj (counterexampleGrad θ) θ := by
  rcases lt_trichotomy θ (3 / 2) with hlt₁ | rfl | hgt₁
  · have hgrad : counterexampleGrad θ = 1 := by
      rw [counterexampleGrad_apply, min_eq_left (by linarith), max_eq_right (by norm_num)]
    rw [hgrad]
    refine (hasDerivAt_id θ).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt₁] with x hx
    rw [counterexampleObj_apply, ite_eq_left_iff.mpr (fun h ↦ (h (le_of_lt hx)).elim)]
    rfl
  · have hgrad : counterexampleGrad (3 / 2) = 1 := by
      rw [counterexampleGrad_apply]
      norm_num
    rw [hgrad]
    have hleft : HasDerivWithinAt counterexampleObj 1 (Iic (3 / 2)) (3 / 2) := by
      refine (hasDerivAt_id (3 / 2 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : x ≤ 3 / 2 := hx
        rw [counterexampleObj_apply, ite_eq_left_iff.mpr (fun h ↦ (h hx').elim)]
        rfl
      · rw [counterexampleObj_apply, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
        rfl
    have hright : HasDerivWithinAt counterexampleObj 1 (Ici (3 / 2)) (3 / 2) := by
      have hquad : HasDerivAt (fun x : ℝ ↦ 2 - (1 / 2) * (5 / 2 - x) ^ 2) 1 (3 / 2) := by
        convert hasDerivAt_quadBranch (3 / 2) using 1
        norm_num
      refine hquad.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · have hmem : Ico (3 / 2 : ℝ) (5 / 2) ∈ 𝓝[Ici (3 / 2)] (3 / 2) := by
          rw [← Ici_inter_Iio]
          exact inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num : (3 / 2 : ℝ) < 5 / 2))
        filter_upwards [hmem] with x hx
        exact counterexampleObj_eq_quadBranch hx.1 (le_of_lt hx.2)
      · exact counterexampleObj_eq_quadBranch le_rfl (by norm_num)
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · rcases lt_trichotomy θ (5 / 2) with hlt₂ | rfl | hgt₂
    · have hgrad : counterexampleGrad θ = 5 / 2 - θ := by
        rw [counterexampleGrad_apply, min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hgrad]
      refine (hasDerivAt_quadBranch θ).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt₁ hlt₂] with x hx
      exact counterexampleObj_eq_quadBranch (le_of_lt hx.1) (le_of_lt hx.2)
    · have hgrad : counterexampleGrad (5 / 2) = 0 := by
        rw [counterexampleGrad_apply]
        norm_num
      rw [hgrad]
      have hleft : HasDerivWithinAt counterexampleObj 0 (Iic (5 / 2)) (5 / 2) := by
        have hquad : HasDerivAt (fun x : ℝ ↦ 2 - (1 / 2) * (5 / 2 - x) ^ 2) 0 (5 / 2) := by
          convert hasDerivAt_quadBranch (5 / 2) using 1
          norm_num
        refine hquad.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · have hmem : Ioc (3 / 2 : ℝ) (5 / 2) ∈ 𝓝[Iic (5 / 2)] (5 / 2) := by
            rw [← Ioi_inter_Iic, inter_comm]
            exact inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 5 / 2))
          filter_upwards [hmem] with x hx
          exact counterexampleObj_eq_quadBranch (le_of_lt hx.1) hx.2
        · exact counterexampleObj_eq_quadBranch (by norm_num) le_rfl
      have hright : HasDerivWithinAt counterexampleObj 0 (Ici (5 / 2)) (5 / 2) := by
        refine (hasDerivAt_const (5 / 2 : ℝ) (2 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact counterexampleObj_eq_two hx
        · exact counterexampleObj_eq_two le_rfl
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion
    · have hgrad : counterexampleGrad θ = 0 := by
        rw [counterexampleGrad_apply, min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hgrad]
      refine (hasDerivAt_const θ (2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt₂] with x hx
      exact counterexampleObj_eq_two (le_of_lt hx)

/-- The Hilbert-space gradient of `counterexampleObj` equals `counterexampleGrad`. -/
theorem gradient_counterexampleObj : ∀ θ : ℝ, ∇ counterexampleObj θ = counterexampleGrad θ := by
  intro θ
  rw [gradient_eq_deriv', (hasDerivAt_counterexampleObj θ).deriv]

/-- `counterexampleObj` is $1$-Lipschitz smooth. -/
theorem counterexampleObj_isLipschitzSmooth : IsLipschitzSmooth counterexampleObj 1 := by
  rw [isLipschitzSmooth_iff]
  refine ⟨zero_le_one, fun θ ↦ (hasDerivAt_counterexampleObj θ).differentiableAt, fun θ₁ θ₂ ↦ ?_⟩
  rw [gradient_counterexampleObj, gradient_counterexampleObj, one_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hclip : ∀ x : ℝ, counterexampleGrad x = clipInterval 0 1 (5 / 2 - x) := fun x ↦ by
    rw [counterexampleGrad_apply, clipInterval_apply]
  rw [hclip θ₁, hclip θ₂]
  have hlip := abs_clipInterval_sub_clipInterval_le 0 1 (5 / 2 - θ₁) (5 / 2 - θ₂)
  have hsub : 5 / 2 - θ₁ - (5 / 2 - θ₂) = -(θ₁ - θ₂) := by ring
  rw [hsub, abs_neg] at hlip
  exact hlip

/-- `counterexampleObj` belongs to the $1$-component $1$-Lipschitz-smooth class
$\mathcal{J}_1(1)$. -/
theorem counterexampleObj_mem_finiteSumLipschitzSmooth :
    counterexampleObj ∈ finiteSumLipschitzSmooth 1 1 :=
  mem_finiteSumLipschitzSmooth_of_isLipschitzSmooth Nat.one_pos counterexampleObj_isLipschitzSmooth

/-- `counterexampleObj` has $1$-bounded gradient everywhere. -/
theorem counterexampleObj_hasBoundedGradient : HasBoundedGradient counterexampleObj 1 := by
  rw [hasBoundedGradient_iff]
  intro θ
  rw [gradient_counterexampleObj, Real.norm_eq_abs, abs_le]
  have hclip : counterexampleGrad θ = clipInterval 0 1 (5 / 2 - θ) := by
    rw [counterexampleGrad_apply, clipInterval_apply]
  rw [hclip]
  have hlo : 0 ≤ clipInterval 0 1 (5 / 2 - θ) := le_clipInterval 0 1 _
  have hhi : clipInterval 0 1 (5 / 2 - θ) ≤ 1 := clipInterval_le zero_le_one _
  constructor <;> linarith

end Objective

/-! ### 2. Genuine stochastic and deterministic counterexamples to the $\sqrt{K\underline{w}}$
bound -/

section Counterexample

/-- Target policy distribution $\pi_\theta = (1/1000, 999/1000)$ on `Fin 2`. -/
private noncomputable def targetPolicy : Fin 2 → ℝ := ![1 / 1000, 999 / 1000]

/-- Behavior policy distribution $\pi_\phi = (999/1000, 1/1000)$ on `Fin 2`. -/
private noncomputable def behaviorPolicy : Fin 2 → ℝ := ![999 / 1000, 1 / 1000]

/-- Single-step probability measure on `Fin 2` with weights $\pi_\phi = (999/1000, 1/1000)$. -/
private noncomputable def stepMeasure : Measure (Fin 2) :=
  ENNReal.ofReal (999 / 1000) • Measure.dirac (0 : Fin 2) +
    ENNReal.ofReal (1 / 1000) • Measure.dirac (1 : Fin 2)

/-- `stepMeasure` is a probability measure on `Fin 2`. -/
private theorem isProbabilityMeasure_stepMeasure : IsProbabilityMeasure stepMeasure := by
  refine ⟨?_⟩
  simp only [stepMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Mass of `{0}` under `stepMeasure`. -/
private theorem stepMeasure_singleton_zero :
    stepMeasure ({0} : Set (Fin 2)) = ENNReal.ofReal (999 / 1000) := by
  have h01 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by simp
  simp [stepMeasure, h01]

/-- Mass of `{v}` under `stepMeasure` equals `behaviorPolicy v`. -/
private theorem stepMeasure_singleton (v : Fin 2) :
    stepMeasure ({v} : Set (Fin 2)) = ENNReal.ofReal (behaviorPolicy v) := by
  fin_cases v
  · simpa [behaviorPolicy] using stepMeasure_singleton_zero
  · have h01 : (0 : Fin 2) ∉ ({1} : Set (Fin 2)) := by simp
    simp [stepMeasure, behaviorPolicy, h01]

/-- I.i.d. product probability measure $\nu^{\otimes 100}$ on `Fin 100 → Fin 2`. -/
private noncomputable def prodMeasure : Measure (Fin 100 → Fin 2) :=
  Measure.pi fun _ : Fin 100 ↦ stepMeasure

/-- Each coordinate $\omega_k$ under `prodMeasure` has law `behaviorPolicy`. -/
private theorem prodMeasure_eval_eq (k : Fin 100) (v : Fin 2) :
    (prodMeasure {ω | ω k = v}).toReal = behaviorPolicy v := by
  have : IsProbabilityMeasure stepMeasure := isProbabilityMeasure_stepMeasure
  have hset : {ω : Fin 100 → Fin 2 | ω k = v} =
      Set.univ.pi (fun j : Fin 100 ↦ if j = k then ({v} : Set (Fin 2)) else Set.univ) := by
    ext ω
    simp
  rw [hset, prodMeasure, Measure.pi_pi]
  have hprod : ∏ j : Fin 100, stepMeasure (if j = k then ({v} : Set (Fin 2)) else Set.univ) =
      stepMeasure ({v} : Set (Fin 2)) := by
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  rw [hprod, stepMeasure_singleton, ENNReal.toReal_ofReal]
  fin_cases v <;> norm_num [behaviorPolicy]

/-- Clipped importance weight at $v = 0$ equals $\underline{w} = 1 / 16$. -/
private theorem clippedWeight_zero :
    clippedImportanceWeight (1 / 16) 1 targetPolicy behaviorPolicy 0 = 1 / 16 := by
  rw [clippedImportanceWeight_apply, importanceRatio_apply, clipInterval_apply]
  simp only [targetPolicy, behaviorPolicy, Matrix.cons_val_zero]
  norm_num

/-- Scheduled learning rate equals $1 / 5$ for $J(\theta^*) = 2$, $J(\theta^0) = 0$, $L = 1$,
$\sigma = 1$, $\bar{w} = 1$, $K = 100$. -/
private theorem counterexample_learningRate :
    constantLearningRate (counterexampleObj (5 / 2)) (counterexampleObj 0) 1 1 1 100 = 1 / 5 := by
  rw [counterexampleObj_opt, counterexampleObj_zero, constantLearningRate_def, rateConstant_def]
  have h4 : Real.sqrt (2 * (2 - 0) / (1 * 1 ^ 2 * 1)) = 2 := by
    rw [show (2 * (2 - 0) / (1 * 1 ^ 2 * 1) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, Nat.cast_ofNat, h100]
  norm_num

/-- Stochastic clipped importance-weighted gradient estimator for the $K = 100$ counterexample. -/
private noncomputable def counterexampleEstimator :
    ℕ → ℝ → (Fin 100 → Fin 2) → ℝ :=
  fun k θ ω ↦
    clippedImportanceWeight (1 / 16) 1 targetPolicy behaviorPolicy
        (if h : k < 100 then ω ⟨k, h⟩ else 0) *
      ∇ counterexampleObj θ

/-- Along the constant-zero outcome $\omega_0 \equiv 0$, the iterates equal $k / 80$ for all
$k \le 100$. -/
private theorem iterates_at_zero_path :
    ∀ k ≤ 100,
      stochPolicyGradAscent counterexampleEstimator (1 / 5) 0 k (fun _ ↦ 0) = (k : ℝ) / 80 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [stochPolicyGradAscent_zero]
  | succ k ih =>
    intro hk
    have hk_lt : k < 100 := Nat.lt_of_succ_le hk
    have hprev := ih hk_lt.le
    rw [stochPolicyGradAscent_succ, hprev]
    have hgrad : ∇ counterexampleObj ((k : ℝ) / 80) = 1 := by
      rw [gradient_counterexampleObj, counterexampleGrad_apply]
      have hk_le : (k : ℝ) ≤ 99 := by exact_mod_cast Nat.le_sub_one_of_lt hk_lt
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    have hd : (if h : k < 100 then (fun _ : Fin 100 ↦ (0 : Fin 2)) ⟨k, h⟩ else 0) = 0 := by
      simp [hk_lt]
    simp only [counterexampleEstimator, hd, clippedWeight_zero, hgrad, smul_eq_mul]
    push_cast
    ring

/-- Bernoulli lower bound $(999 / 1000)^{100} \ge 9 / 10$. -/
private theorem nine_tenths_le_pow : (9 / 10 : ℝ) ≤ (999 / 1000 : ℝ) ^ 100 := by
  have h := one_add_mul_le_pow (a := -(1 / 1000 : ℝ)) (by norm_num) 100
  have hlhs : 1 + (100 : ℕ) * (-(1 / 1000 : ℝ)) = 9 / 10 := by norm_num
  have hrhs : (1 + -(1 / 1000 : ℝ)) ^ 100 = (999 / 1000 : ℝ) ^ 100 := by norm_num
  linarith

/-- Genuine stochastic counterexample to the literal $\sqrt{K \underline{w}}$ denominator in
Theorem 1 when $0 < \underline{w} < 1$: every standing and local hypothesis holds jointly on a
genuine i.i.d. product probability space $(\mathrm{Fin}\; 100 \to \mathrm{Fin}\; 2, \mu)$ with
positive policies $\pi_\theta, \pi_\phi$ on `Fin 2` and marginal law $\mu(\omega_k = v) =
\pi_\phi(v)$, yet the minimum expected squared gradient norm strictly exceeds
$\sqrt{2 (J(\theta^*) - J(\theta^0)) L \bar{w} / (K \underline{w})}\,\sigma$. -/
theorem counterexample_theorem1_sqrt_w_low :
    ∃ (J : ℝ → ℝ) (π_θ π_φ : Fin 2 → ℝ) (μ : Measure (Fin 100 → Fin 2))
      (G : ℕ → ℝ → (Fin 100 → Fin 2) → ℝ) (L σ w_low w_high θ₀ θ_star : ℝ),
      IsProbabilityMeasure μ ∧
      (∀ v, 0 < π_θ v) ∧ (∑ v : Fin 2, π_θ v = 1) ∧
      (∀ v, 0 < π_φ v) ∧ (∑ v : Fin 2, π_φ v = 1) ∧
      (∀ (k : Fin 100) (v : Fin 2), (μ {ω | ω k = v}).toReal = π_φ v) ∧
      (∀ k (hk : k < 100) θ ω,
        G k θ ω = clippedImportanceWeight w_low w_high π_θ π_φ (ω ⟨k, hk⟩) * ∇ J θ) ∧
      J ∈ finiteSumLipschitzSmooth 1 L ∧ 0 < L ∧ HasBoundedGradient J σ ∧ 0 < σ ∧
      (∀ θ, J θ ≤ J θ_star) ∧ 0 < w_low ∧ w_low < 1 ∧ w_low ≤ w_high ∧
      (∀ v, clippedImportanceWeight w_low w_high π_θ π_φ v ∈ Icc w_low w_high) ∧
      let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high 100
      (∀ k ≤ 100, Integrable (fun ω ↦ J (stochPolicyGradAscent G α θ₀ k ω)) μ) ∧
      (∀ k < 100, let θ_k := stochPolicyGradAscent G α θ₀ k
        w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ) ∧
      (∀ k < 100, let θ_k := stochPolicyGradAscent G α θ₀ k
        ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) ∧
      Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (100 * w_low)) * σ <
        (Finset.univ : Finset (Fin 100)).inf' Finset.univ_nonempty
          (fun k ↦ ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) := by
  have : IsProbabilityMeasure stepMeasure := isProbabilityMeasure_stepMeasure
  have hprob : IsProbabilityMeasure prodMeasure := by
    dsimp only [prodMeasure]
    infer_instance
  refine ⟨counterexampleObj, targetPolicy, behaviorPolicy, prodMeasure, counterexampleEstimator,
    1, 1, 1 / 16, 1, 0, 5 / 2, hprob, ?_, ?_, ?_, ?_, prodMeasure_eval_eq, ?_,
    counterexampleObj_mem_finiteSumLipschitzSmooth, zero_lt_one,
    counterexampleObj_hasBoundedGradient, zero_lt_one,
    counterexampleObj_le_at_opt, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [targetPolicy]
  · simp [Fin.sum_univ_two, targetPolicy]; norm_num
  · intro v
    fin_cases v <;> simp [behaviorPolicy]
  · simp [Fin.sum_univ_two, behaviorPolicy]; norm_num
  · intro k hk θ ω
    simp [counterexampleEstimator, hk]
  · intro v
    exact clippedImportanceWeight_mem_Icc (by norm_num) targetPolicy behaviorPolicy v
  · intro k _
    exact Integrable.of_finite
  · intro k hk
    dsimp only
    let θ_k := stochPolicyGradAscent counterexampleEstimator
      (constantLearningRate (counterexampleObj (5 / 2)) (counterexampleObj 0) 1 1 1 100) 0 k
    rw [← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
    have hw : (1 / 16 : ℝ) ≤
        clippedImportanceWeight (1 / 16) 1 targetPolicy behaviorPolicy (ω ⟨k, hk⟩) :=
      le_clippedImportanceWeight _ _ _ _ _
    have hG : counterexampleEstimator k (θ_k ω) ω =
        clippedImportanceWeight (1 / 16) 1 targetPolicy behaviorPolicy (ω ⟨k, hk⟩) •
          ∇ counterexampleObj (θ_k ω) := by
      simp [counterexampleEstimator, hk]
    rw [hG, inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  · intro k hk
    dsimp only
    let θ_k := stochPolicyGradAscent counterexampleEstimator
      (constantLearningRate (counterexampleObj (5 / 2)) (counterexampleObj 0) 1 1 1 100) 0 k
    have hconst : ∫ _ : Fin 100 → Fin 2, (1 * 1 ^ 2 : ℝ) ∂prodMeasure = 1 * 1 ^ 2 := by
      simp
    rw [← hconst]
    refine integral_mono Integrable.of_finite (integrable_const _) fun ω ↦ ?_
    have hw_lo : (0 : ℝ) ≤
        clippedImportanceWeight (1 / 16) 1 targetPolicy behaviorPolicy (ω ⟨k, hk⟩) :=
      (by norm_num : (0 : ℝ) ≤ 1 / 16).trans (le_clippedImportanceWeight _ _ _ _ _)
    have hw_hi :
        clippedImportanceWeight (1 / 16) 1 targetPolicy behaviorPolicy (ω ⟨k, hk⟩) ≤ 1 :=
      clippedImportanceWeight_le (by norm_num) _ _ _
    have hgrad : ‖∇ counterexampleObj (θ_k ω)‖ ≤ 1 := counterexampleObj_hasBoundedGradient (θ_k ω)
    have hG : counterexampleEstimator k (θ_k ω) ω =
        clippedImportanceWeight (1 / 16) 1 targetPolicy behaviorPolicy (ω ⟨k, hk⟩) *
          ∇ counterexampleObj (θ_k ω) := by
      simp [counterexampleEstimator, hk]
    rw [hG, norm_mul, mul_pow, Real.norm_of_nonneg hw_lo]
    have hw_sq :
        clippedImportanceWeight (1 / 16) 1 targetPolicy behaviorPolicy (ω ⟨k, hk⟩) ^ 2 ≤ 1 := by
      nlinarith
    have hg_sq : ‖∇ counterexampleObj (θ_k ω)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (∇ counterexampleObj (θ_k ω))]
    nlinarith
      [sq_nonneg (clippedImportanceWeight (1 / 16) 1 targetPolicy behaviorPolicy (ω ⟨k, hk⟩))]
  · rw [counterexample_learningRate]
    have hpaper :
        Real.sqrt (2 * (counterexampleObj (5 / 2) - counterexampleObj 0) * 1 * 1 /
          (100 * (1 / 16))) * 1 = 4 / 5 := by
      rw [counterexampleObj_opt, counterexampleObj_zero]
      have harg : (2 * (2 - 0) * 1 * 1 / (100 * (1 / 16)) : ℝ) = (4 / 5) ^ 2 := by norm_num
      rw [harg, Real.sqrt_sq (by norm_num), mul_one]
    rw [hpaper]
    have hmass : (prodMeasure ({(fun _ : Fin 100 ↦ (0 : Fin 2))} : Set (Fin 100 → Fin 2))).toReal =
        (999 / 1000 : ℝ) ^ 100 := by
      rw [prodMeasure, Measure.pi_singleton]
      simp only [stepMeasure_singleton_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    have hinf :
        (9 / 10 : ℝ) ≤ (Finset.univ : Finset (Fin 100)).inf' Finset.univ_nonempty
          (fun k ↦ ∫ ω, ‖∇ counterexampleObj
            (stochPolicyGradAscent counterexampleEstimator (1 / 5) 0 k ω)‖ ^ 2 ∂prodMeasure) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      let ω₀ : Fin 100 → Fin 2 := fun _ ↦ 0
      have hθ : stochPolicyGradAscent counterexampleEstimator (1 / 5) 0 k ω₀ = (k : ℝ) / 80 :=
        iterates_at_zero_path k k.isLt.le
      have hgrad_one : ‖∇ counterexampleObj
          (stochPolicyGradAscent counterexampleEstimator (1 / 5) 0 k ω₀)‖ ^ 2 = 1 := by
        rw [hθ, gradient_counterexampleObj, counterexampleGrad_apply]
        have hk_le : (k : ℝ) ≤ 99 := by exact_mod_cast Nat.le_sub_one_of_lt k.isLt
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        norm_num
      have hset :
          ∫ ω in ({ω₀} : Set (Fin 100 → Fin 2)),
              ‖∇ counterexampleObj
                (stochPolicyGradAscent counterexampleEstimator (1 / 5) 0 k ω)‖ ^ 2 ∂prodMeasure ≤
            ∫ ω,
              ‖∇ counterexampleObj
                (stochPolicyGradAscent counterexampleEstimator (1 / 5) 0 k ω)‖ ^ 2 ∂prodMeasure :=
        setIntegral_le_integral Integrable.of_finite (Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac,
        smul_eq_mul, hgrad_one, mul_one, hmass] at hset
      exact nine_tenths_le_pow.trans hset
    linarith

/-- Deterministic corollary of the $\sqrt{K \underline{w}}$ counterexample using constant weight
$w_k = \underline{w} = 1 / 16$ in `policyGradientIterates`. -/
theorem counterexample_theorem1_sqrt_w_low_deterministic :
    ∃ (J : ℝ → ℝ) (L σ w_low w_high θ₀ θ_star : ℝ) (w : ℕ → ℝ),
      J ∈ finiteSumLipschitzSmooth 1 L ∧ 0 < L ∧ HasBoundedGradient J σ ∧ 0 < σ ∧
      (∀ θ, J θ ≤ J θ_star) ∧ 0 < w_low ∧ w_low < 1 ∧ w_low ≤ w_high ∧ w_high ≤ 1 ∧
      (∀ k < 100, w k ∈ Icc w_low w_high) ∧
      let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high 100
      Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (100 * w_low)) * σ <
        (Finset.univ : Finset (Fin 100)).inf' Finset.univ_nonempty
          (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) := by
  refine ⟨counterexampleObj, 1, 1, 1 / 16, 1, 0, 5 / 2, fun _ ↦ 1 / 16,
    counterexampleObj_mem_finiteSumLipschitzSmooth, zero_lt_one,
    counterexampleObj_hasBoundedGradient, zero_lt_one,
    counterexampleObj_le_at_opt, by norm_num, by norm_num, by norm_num, le_rfl,
    fun _ _ ↦ ⟨le_rfl, by norm_num⟩, ?_⟩
  dsimp only
  rw [counterexample_learningRate]
  have hiter : ∀ k ≤ 100,
      policyGradientIterates counterexampleObj (1 / 5) (fun _ ↦ 1 / 16) 0 k = (k : ℝ) / 80 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < 100 := Nat.lt_of_succ_le hk
      rw [policyGradientIterates_succ, ih hk_lt.le, gradient_counterexampleObj,
        counterexampleGrad_apply]
      have hk_le : (k : ℝ) ≤ 99 := by exact_mod_cast Nat.le_sub_one_of_lt hk_lt
      rw [min_eq_left (by linarith), max_eq_right (by norm_num), smul_eq_mul]
      push_cast
      ring
  have hpaper :
      Real.sqrt (2 * (counterexampleObj (5 / 2) - counterexampleObj 0) * 1 * 1 /
        (100 * (1 / 16))) * 1 = 4 / 5 := by
    rw [counterexampleObj_opt, counterexampleObj_zero]
    have harg : (2 * (2 - 0) * 1 * 1 / (100 * (1 / 16)) : ℝ) = (4 / 5) ^ 2 := by norm_num
    rw [harg, Real.sqrt_sq (by norm_num), mul_one]
  rw [hpaper]
  have hinf : (1 : ℝ) ≤ (Finset.univ : Finset (Fin 100)).inf' Finset.univ_nonempty
      (fun k ↦ ‖∇ counterexampleObj
        (policyGradientIterates counterexampleObj (1 / 5) (fun _ ↦ 1 / 16) 0 k)‖ ^ 2) := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
    rw [hiter k k.isLt.le, gradient_counterexampleObj, counterexampleGrad_apply]
    have hk_le : (k : ℝ) ≤ 99 := by exact_mod_cast Nat.le_sub_one_of_lt k.isLt
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    norm_num
  linarith

end Counterexample

end Papers.arxiv_2507_12931
