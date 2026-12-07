module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09075.SQHMethod
public import Papers.arxiv_2509_09075.ReproductiveRatio
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Policy-Maker Cost Functional, Closed-Form SQH Minimizer, Bang-No-Bang, and Scenarios 1–3

Concrete cost functional (`\eqref{eq:rl}`), closed-form Borel-measurable SQH pointwise minimizer
`policyAuxHMinimizer` (unconditional Algorithm 1 convergence on `\eqref{eq:rl}`), $L^1$
bang-no-bang property ($d_2 = 0$), invariant initial condition `paperInitState`, and joint
non-vacuity across Figure 1 Scenarios 1–3 (`arXiv:2509.09075v3`).

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 5 (lines 602–714):
  `\eqref{eq:rl}`, Figure 1 (`\label{fig:params}`), initial state (line 612), and Scenarios 1–3.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2509_09075

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-! ### 1. Policy-Maker Cost Functional `\eqref{eq:rl}` -/

/-- State running cost $r(x) = c_1 (I + I^*) + c_2 N^*$ (`\eqref{eq:rl}`). -/
def policyRunningCost (c₁ c₂ : ℝ) (x : E₆) : ℝ := c₁ * (x 1 + x 4) + c₂ * noncompliantPop x

theorem policyRunningCost_def (c₁ c₂ : ℝ) (x : E₆) :
    policyRunningCost c₁ c₂ x = c₁ * (x 1 + x 4) + c₂ * noncompliantPop x := by rfl

@[simp] theorem policyRunningCost_apply (c₁ c₂ : ℝ) (x : E₆) :
    policyRunningCost c₁ c₂ x = c₁ * (x 1 + x 4) + c₂ * (x 3 + x 4 + x 5) := by
  rw [policyRunningCost_def, noncompliantPop_def]

/-- Constant gradient vector $\nabla r(x) = (0, c_1, 0, c_2, c_1 + c_2, c_2)$. -/
noncomputable def policyRunningGrad (c₁ c₂ : ℝ) : E₆ :=
  WithLp.toLp 2 ![0, c₁, 0, c₂, c₁ + c₂, c₂]

theorem policyRunningGrad_def (c₁ c₂ : ℝ) :
    policyRunningGrad c₁ c₂ = WithLp.toLp 2 ![0, c₁, 0, c₂, c₁ + c₂, c₂] := by rfl

theorem policyRunningCost_eq_inner (c₁ c₂ : ℝ) (x : E₆) :
    policyRunningCost c₁ c₂ x = inner ℝ (policyRunningGrad c₁ c₂) x := by
  rw [PiLp.inner_apply, Fin.sum_univ_six, policyRunningCost_apply]
  simp only [RCLike.inner_apply, conj_trivial, policyRunningGrad]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem hasGradientAt_policyRunningCost (c₁ c₂ : ℝ) (x : E₆) :
    HasGradientAt (policyRunningCost c₁ c₂) (policyRunningGrad c₁ c₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : policyRunningCost c₁ c₂ =
      ⇑(InnerProductSpace.toDual ℝ E₆ (policyRunningGrad c₁ c₂)) :=
    funext fun y ↦ by rw [policyRunningCost_eq_inner, InnerProductSpace.toDual_apply_apply]
  exact heq ▸ (InnerProductSpace.toDual ℝ E₆ (policyRunningGrad c₁ c₂)).hasFDerivAt

theorem lipschitzWith_policyRunningGrad (c₁ c₂ : ℝ) :
    LipschitzWith 0 (fun _ : E₆ ↦ policyRunningGrad c₁ c₂) := LipschitzWith.const _

theorem continuous_policyRunningCost (c₁ c₂ : ℝ) : Continuous (policyRunningCost c₁ c₂) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasGradientAt_policyRunningCost c₁ c₂ x).continuousAt

theorem lowerSemicontinuousOn_policyRunningCost (c₁ c₂ : ℝ) :
    LowerSemicontinuousOn (policyRunningCost c₁ c₂) (ODE.nonnegOrthant (Fin 6)) :=
  (continuous_policyRunningCost c₁ c₂).continuousOn.lowerSemicontinuousOn

theorem convexOn_policyRunningCost (c₁ c₂ : ℝ) :
    ConvexOn ℝ (ODE.nonnegOrthant (Fin 6)) (policyRunningCost c₁ c₂) := by
  refine ⟨ODE.convex_nonnegOrthant (Fin 6), fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [policyRunningCost_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact le_of_eq (by ring)

/-- Control running cost $\ell(u) = d_1 \sum_i |u_i| + \frac{d_2}{2} \sum_i u_i^2$
(`\eqref{eq:rl}`). -/
noncomputable def policyControlCost (d₁ d₂ : ℝ) (u : E₄) : ℝ :=
  d₁ * (|u 0| + |u 1| + |u 2| + |u 3|) + (d₂ / 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)

theorem policyControlCost_def (d₁ d₂ : ℝ) (u : E₄) :
    policyControlCost d₁ d₂ u = d₁ * (|u 0| + |u 1| + |u 2| + |u 3|) +
      (d₂ / 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by rfl

@[simp] theorem policyControlCost_apply (d₁ d₂ : ℝ) (u : E₄) :
    policyControlCost d₁ d₂ u = d₁ * (|u 0| + |u 1| + |u 2| + |u 3|) +
      (d₂ / 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by rfl

theorem continuous_policyControlCost (d₁ d₂ : ℝ) : Continuous (policyControlCost d₁ d₂) := by
  have hc (i : Fin 4) : Continuous (fun u : E₄ ↦ u i) := (EuclideanSpace.proj i).continuous
  rw [show policyControlCost d₁ d₂ = fun u ↦ d₁ * (|u 0| + |u 1| + |u 2| + |u 3|) +
      (d₂ / 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) from rfl]; fun_prop

theorem lowerSemicontinuousOn_policyControlCost (αMax ηMax μMax νMax d₁ d₂ : ℝ) :
    LowerSemicontinuousOn (policyControlCost d₁ d₂) (admissibleControlBox αMax ηMax μMax νMax) :=
  (continuous_policyControlCost d₁ d₂).continuousOn.lowerSemicontinuousOn

theorem integrableOn_policyControlCost {αMax ηMax μMax νMax T d₁ d₂ : ℝ} {u : ℝ → E₄}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    IntegrableOn (fun t ↦ policyControlCost d₁ d₂ (u t)) (Icc 0 T) := by
  let B : ℝ := max 0 (αMax + ηMax + μMax + νMax)
  refine (integrableOn_const (C := |d₁| * (4 * B) + |d₂ / 2| * (4 * B ^ 2))
    (hs := measure_Icc_lt_top.ne) (hC := eNorm_ne_top)).mono'
    ((continuous_policyControlCost d₁ d₂).comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
  filter_upwards [hu.ae_mem] with t ht
  have hc (i : Fin 4) : |u t i| ≤ B := (PiLp.norm_apply_le (u t) i).trans
    ((norm_le_of_mem_admissibleControlBox ht).trans (le_max_right _ _))
  have hsq (i : Fin 4) : u t i ^ 2 ≤ B ^ 2 :=
    (sq_abs (u t i)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
  have h1 : 0 ≤ |u t 0| + |u t 1| + |u t 2| + |u t 3| := by positivity
  have h2 : 0 ≤ u t 0 ^ 2 + u t 1 ^ 2 + u t 2 ^ 2 + u t 3 ^ 2 := by positivity
  rw [Real.norm_eq_abs, policyControlCost_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [hc 0, hc 1, hc 2, hc 3])
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left (by linarith [hsq 0, hsq 1, hsq 2, hsq 3])
      (abs_nonneg _))

theorem convexOn_policyControlCost {αMax ηMax μMax νMax d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    ConvexOn ℝ (admissibleControlBox αMax ηMax μMax νMax) (policyControlCost d₁ d₂) := by
  refine ⟨convex_admissibleControlBox αMax ηMax μMax νMax, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have habs (i : Fin 4) : |(a • u + b • v) i| ≤ a * |u i| + b * |v i| := by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * u i) (b * v i)
  have hsq (i : Fin 4) : ((a • u + b • v) i) ^ 2 ≤ a * u i ^ 2 + b * v i ^ 2 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u i - v i))]
  simp only [policyControlCost_apply, smul_eq_mul]
  have hL1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (habs 0) (habs 1))
    (add_le_add (habs 2) (habs 3))) hd₁
  have hL2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hsq 0) (hsq 1))
    (add_le_add (hsq 2) (hsq 3))) (show 0 ≤ d₂ / 2 by positivity)
  linarith

/-! ### 2. Closed-Form Measurable SQH Minimizer and Unconditional Convergence -/

/-- Exact closed-form global minimizer of `z ↦ a * z ^ 2 + b * z` on `[0, M]` (`M ≥ 0`). -/
noncomputable def quadMinOnIcc (a b M : ℝ) : ℝ :=
  if 0 < a then min M (max 0 (-b / (2 * a))) else if 0 ≤ a * M + b then 0 else M

theorem quadMinOnIcc_def (a b M : ℝ) :
    quadMinOnIcc a b M = if 0 < a then min M (max 0 (-b / (2 * a)))
      else if 0 ≤ a * M + b then 0 else M := by rfl

theorem quadMinOnIcc_mem_Icc {M : ℝ} (hM : 0 ≤ M) (a b : ℝ) :
    quadMinOnIcc a b M ∈ Icc 0 M := by
  rw [quadMinOnIcc_def]; split_ifs
  exacts [⟨le_min hM (le_max_left _ _), min_le_left _ _⟩, ⟨le_rfl, hM⟩, ⟨hM, le_rfl⟩]

theorem quadMinOnIcc_isMinOn {M : ℝ} (hM : 0 ≤ M) (a b : ℝ) :
    IsMinOn (fun z ↦ a * z ^ 2 + b * z) (Icc 0 M) (quadMinOnIcc a b M) := by
  intro z hz; dsimp only; rw [quadMinOnIcc_def]
  split_ifs with ha hlin
  · have ha2 : 2 * a ≠ 0 := by linarith
    by_cases hneg : -b / (2 * a) ≤ 0
    · rw [max_eq_left hneg, min_eq_right hM]
      have hb : 0 ≤ b := by
        have := mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ 2 * a by linarith)
        rw [div_mul_cancel₀ _ ha2] at this; linarith
      simpa using add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (mul_nonneg hb hz.1)
    · push Not at hneg; rw [max_eq_right hneg.le]
      by_cases hhi : M ≤ -b / (2 * a)
      · rw [min_eq_left hhi]
        have h2 : 2 * a * M + b ≤ 0 := by
          have := mul_le_mul_of_nonneg_right hhi (show 0 ≤ 2 * a by linarith)
          rw [div_mul_cancel₀ _ ha2] at this; linarith
        exact sub_nonneg.mp (by
          rw [show a * z ^ 2 + b * z - (a * M ^ 2 + b * M) =
            a * (z - M) ^ 2 + (M - z) * (-(2 * a * M + b)) by ring]
          exact add_nonneg (mul_nonneg ha.le (sq_nonneg _))
            (mul_nonneg (sub_nonneg.mpr hz.2) (neg_nonneg.mpr h2)))
      · push Not at hhi; rw [min_eq_right hhi.le]; set m := -b / (2 * a)
        have hv : 2 * a * m + b = 0 := by dsimp [m]; rw [mul_div_cancel₀ _ ha2]; ring
        exact sub_nonneg.mp (by
          rw [show a * z ^ 2 + b * z - (a * m ^ 2 + b * m) =
            a * (z - m) ^ 2 + (z - m) * (2 * a * m + b) by ring, hv, mul_zero, add_zero]
          exact mul_nonneg ha.le (sq_nonneg _))
  · have hcomb : z * (a * M + b) ≤ a * z ^ 2 + b * z := sub_nonneg.mp (by
      rw [show a * z ^ 2 + b * z - z * (a * M + b) = (-a) * z * (M - z) by ring]
      exact mul_nonneg (mul_nonneg (neg_nonneg.mpr (not_lt.mp ha)) hz.1) (sub_nonneg.mpr hz.2))
    simpa using (mul_nonneg hz.1 hlin).trans hcomb
  · exact sub_nonneg.mp (by
      rw [show a * z ^ 2 + b * z - (a * M ^ 2 + b * M) =
        (-a) * z * (M - z) + (M - z) * (-(a * M + b)) by ring]
      exact add_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (not_lt.mp ha)) hz.1)
        (sub_nonneg.mpr hz.2)) (mul_nonneg (sub_nonneg.mpr hz.2)
        (neg_nonneg.mpr (not_le.mp hlin).le)))

theorem measurable_quadMinOnIcc (M : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ quadMinOnIcc q.1 q.2 M) := by
  unfold quadMinOnIcc
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_const.min (measurable_const.max
      (measurable_snd.neg.div (measurable_const.mul measurable_fst))))
    (Measurable.ite (measurableSet_le measurable_const
      ((measurable_fst.mul_const M).add measurable_snd)) measurable_const measurable_const)

private noncomputable def auxHAlphaA (β d₂ ε : ℝ) (x p : E₆) : ℝ :=
  β * x 0 * x 1 * (p 1 - p 0) + d₂ / 2 + ε

private noncomputable def auxHAlphaB (β d₁ ε : ℝ) (x p : E₆) (u : E₄) : ℝ :=
  -2 * β * x 0 * x 1 * (p 1 - p 0) - β * x 0 * x 4 * (p 1 - p 0) -
    β * x 3 * x 1 * (p 4 - p 3) + d₁ - 2 * ε * u 0

private def auxHEtaB (d₁ ε : ℝ) (x p : E₆) (u : E₄) : ℝ := x 1 * (p 2 - p 1) + d₁ - 2 * ε * u 1

private def auxHMuB (d₁ ε : ℝ) (x p : E₆) (u : E₄) : ℝ :=
  noncompliantPop x * (x 0 * (p 0 - p 3) + x 1 * (p 1 - p 4) + x 2 * (p 2 - p 5)) +
    d₁ - 2 * ε * u 2

private def auxHNuB (d₁ ε : ℝ) (x p : E₆) (u : E₄) : ℝ :=
  x 3 * (p 0 - p 3) + x 4 * (p 1 - p 4) + x 5 * (p 2 - p 5) + d₁ - 2 * ε * u 3

private theorem auxHamiltonian_policy_sub_eq
    {b δ β γ ξ μStar c₁ c₂ d₁ d₂ ε : ℝ} {x p : E₆} {u w₁ w₂ : E₄}
    (hw₁ : ∀ i : Fin 4, 0 ≤ w₁ i) (hw₂ : ∀ i : Fin 4, 0 ≤ w₂ i) :
    auxHamiltonian b δ β γ ξ μStar (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂)
        ε x p u w₂ -
      auxHamiltonian b δ β γ ξ μStar (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂)
        ε x p u w₁ =
      ((auxHAlphaA β d₂ ε x p * w₂ 0 ^ 2 + auxHAlphaB β d₁ ε x p u * w₂ 0) -
        (auxHAlphaA β d₂ ε x p * w₁ 0 ^ 2 + auxHAlphaB β d₁ ε x p u * w₁ 0)) +
      (((d₂ / 2 + ε) * w₂ 1 ^ 2 + auxHEtaB d₁ ε x p u * w₂ 1) -
        ((d₂ / 2 + ε) * w₁ 1 ^ 2 + auxHEtaB d₁ ε x p u * w₁ 1)) +
      (((d₂ / 2 + ε) * w₂ 2 ^ 2 + auxHMuB d₁ ε x p u * w₂ 2) -
        ((d₂ / 2 + ε) * w₁ 2 ^ 2 + auxHMuB d₁ ε x p u * w₁ 2)) +
      (((d₂ / 2 + ε) * w₂ 3 ^ 2 + auxHNuB d₁ ε x p u * w₂ 3) -
        ((d₂ / 2 + ε) * w₁ 3 ^ 2 + auxHNuB d₁ ε x p u * w₁ 3)) := by
  simp only [auxHamiltonian_apply, PiLp.inner_apply, Fin.sum_univ_six, RCLike.inner_apply,
    conj_trivial, behavioralSIRDrift_apply_0, behavioralSIRDrift_apply_1,
    behavioralSIRDrift_apply_2, behavioralSIRDrift_apply_3, behavioralSIRDrift_apply_4,
    behavioralSIRDrift_apply_5, noncompliantPop_def, policyControlCost_apply,
    abs_of_nonneg (hw₁ 0), abs_of_nonneg (hw₁ 1), abs_of_nonneg (hw₁ 2), abs_of_nonneg (hw₁ 3),
    abs_of_nonneg (hw₂ 0), abs_of_nonneg (hw₂ 1), abs_of_nonneg (hw₂ 2), abs_of_nonneg (hw₂ 3),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, PiLp.sub_apply,
    auxHAlphaA, auxHAlphaB, auxHEtaB, auxHMuB, auxHNuB]
  ring

/-- Explicit closed-form pointwise minimizer of `\mathcal{H}_\varepsilon`
(`\eqref{eq:newControls}`) for `\eqref{eq:rl}`. -/
noncomputable def policyAuxHMinimizer
    (β αMax ηMax μMax νMax d₁ d₂ ε : ℝ) (x p : ℝ → E₆) (u : ℝ → E₄) (t : ℝ) : E₄ :=
  WithLp.toLp 2 ![
    quadMinOnIcc (auxHAlphaA β d₂ ε (x t) (p t)) (auxHAlphaB β d₁ ε (x t) (p t) (u t)) αMax,
    quadMinOnIcc (d₂ / 2 + ε) (auxHEtaB d₁ ε (x t) (p t) (u t)) ηMax,
    quadMinOnIcc (d₂ / 2 + ε) (auxHMuB d₁ ε (x t) (p t) (u t)) μMax,
    quadMinOnIcc (d₂ / 2 + ε) (auxHNuB d₁ ε (x t) (p t) (u t)) νMax]

theorem policyAuxHMinimizer_mem_box
    {β αMax ηMax μMax νMax d₁ d₂ ε : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax)
    (x p : ℝ → E₆) (u : ℝ → E₄) (t : ℝ) :
    policyAuxHMinimizer β αMax ηMax μMax νMax d₁ d₂ ε x p u t ∈
      admissibleControlBox αMax ηMax μMax νMax :=
  mem_admissibleControlBox_iff.mpr ⟨quadMinOnIcc_mem_Icc hα _ _, quadMinOnIcc_mem_Icc hη _ _,
    quadMinOnIcc_mem_Icc hμ _ _, quadMinOnIcc_mem_Icc hν _ _⟩

private lemma measurable_policyAuxHMinimizer_pt (β αMax ηMax μMax νMax d₁ d₂ ε : ℝ) :
    Measurable (fun q : E₆ × E₆ × E₄ ↦ policyAuxHMinimizer β αMax ηMax μMax νMax
      d₁ d₂ ε (fun _ ↦ q.1) (fun _ ↦ q.2.1) (fun _ ↦ q.2.2) 0) := by
  have hx (j : Fin 6) : Continuous (fun q : E₆ × E₆ × E₄ ↦ q.1 j) :=
    (EuclideanSpace.proj j).continuous.comp continuous_fst
  have hp (j : Fin 6) : Continuous (fun q : E₆ × E₆ × E₄ ↦ q.2.1 j) :=
    (EuclideanSpace.proj j).continuous.comp (continuous_fst.comp continuous_snd)
  have hu (j : Fin 4) : Continuous (fun q : E₆ × E₆ × E₄ ↦ q.2.2 j) :=
    (EuclideanSpace.proj j).continuous.comp (continuous_snd.comp continuous_snd)
  have hn : Continuous (fun q : E₆ × E₆ × E₄ ↦ noncompliantPop q.1) :=
    continuous_noncompliantPop.comp continuous_fst
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  fin_cases i
  · exact (measurable_quadMinOnIcc αMax).comp
      ((by dsimp only; fun_prop : Continuous _).measurable.prodMk
        (by dsimp only; fun_prop : Continuous _).measurable)
  · exact (measurable_quadMinOnIcc ηMax).comp
      (measurable_const.prodMk (by dsimp only; fun_prop : Continuous _).measurable)
  · exact (measurable_quadMinOnIcc μMax).comp
      (measurable_const.prodMk (by dsimp only; fun_prop : Continuous _).measurable)
  · exact (measurable_quadMinOnIcc νMax).comp
      (measurable_const.prodMk (by dsimp only; fun_prop : Continuous _).measurable)

theorem aestronglyMeasurable_policyAuxHMinimizer
    {T β αMax ηMax μMax νMax d₁ d₂ ε : ℝ} {x p : ℝ → E₆} {u : ℝ → E₄}
    (hx : AEStronglyMeasurable x (volume.restrict (Icc 0 T)))
    (hp : AEStronglyMeasurable p (volume.restrict (Icc 0 T)))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    AEStronglyMeasurable (policyAuxHMinimizer β αMax ηMax μMax νMax d₁ d₂ ε x p u)
      (volume.restrict (Icc 0 T)) :=
  ((measurable_policyAuxHMinimizer_pt β αMax ηMax μMax νMax d₁ d₂ ε).comp_aemeasurable
    (hx.aemeasurable.prodMk (hp.aemeasurable.prodMk hu.aemeasurable))).aestronglyMeasurable

theorem isPointwiseAuxHMinimizer_policyAuxHMinimizer
    (b δ β γ ξ μStar : ℝ) {αMax ηMax μMax νMax T : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax)
    (c₁ c₂ d₁ d₂ ε : ℝ) (x p : ℝ → E₆) (u : ℝ → E₄) :
    IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T
      (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂) ε x p u
      (policyAuxHMinimizer β αMax ηMax μMax νMax d₁ d₂ ε x p u) := by
  rw [isPointwiseAuxHMinimizer_iff]; intro t _
  refine ⟨policyAuxHMinimizer_mem_box hα hη hμ hν x p u t, fun w hw ↦ ?_⟩
  set uN := policyAuxHMinimizer β αMax ηMax μMax νMax d₁ d₂ ε x p u t
  have hwB := mem_admissibleControlBox_iff.mp hw
  have huN := mem_admissibleControlBox_iff.mp
    (policyAuxHMinimizer_mem_box hα hη hμ hν x p u t (β := β) (d₁ := d₁) (d₂ := d₂) (ε := ε))
  have hdiff := auxHamiltonian_policy_sub_eq (b := b) (δ := δ) (β := β) (γ := γ) (ξ := ξ)
    (μStar := μStar) (c₁ := c₁) (c₂ := c₂) (d₁ := d₁) (d₂ := d₂) (ε := ε) (x := x t) (p := p t)
    (u := u t) (w₁ := uN) (w₂ := w)
    (fun i ↦ by fin_cases i <;>
      first | exact huN.1.1 | exact huN.2.1.1 | exact huN.2.2.1.1 | exact huN.2.2.2.1)
    (fun i ↦ by fin_cases i <;>
      first | exact hwB.1.1 | exact hwB.2.1.1 | exact hwB.2.2.1.1 | exact hwB.2.2.2.1)
  have h0 : auxHAlphaA β d₂ ε (x t) (p t) * uN 0 ^ 2 +
      auxHAlphaB β d₁ ε (x t) (p t) (u t) * uN 0 ≤ _ := quadMinOnIcc_isMinOn hα _ _ hwB.1
  have h1 : (d₂ / 2 + ε) * uN 1 ^ 2 + auxHEtaB d₁ ε (x t) (p t) (u t) * uN 1 ≤ _ :=
    quadMinOnIcc_isMinOn hη _ _ hwB.2.1
  have h2 : (d₂ / 2 + ε) * uN 2 ^ 2 + auxHMuB d₁ ε (x t) (p t) (u t) * uN 2 ≤ _ :=
    quadMinOnIcc_isMinOn hμ _ _ hwB.2.2.1
  have h3 : (d₂ / 2 + ε) * uN 3 ^ 2 + auxHNuB d₁ ε (x t) (p t) (u t) * uN 3 ≤ _ :=
    quadMinOnIcc_isMinOn hν _ _ hwB.2.2.2
  linarith

/-- Unconditional SQH convergence (`Theorem 4.2` + `Theorem 4.3`) on `\eqref{eq:rl}` using the
explicit Borel-measurable minimizer `policyAuxHMinimizer`. -/
theorem exists_policySQHSequence
    {b δ β γ ξ μStar αMax ηMax μMax νMax T c₁ c₂ d₁ d₂ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hξ : ξ ∈ Icc 0 1)
    (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1) (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax)
    (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax) (hT : 0 ≤ T) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    {x₀ : E₆} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {lam ζ ρ ε₀ : ℝ} (hlam : 1 < lam) (hζ : ζ ∈ Ioo 0 1) (hρ : 0 < ρ) (hε₀ : 0 < ε₀)
    {u₀ : ℝ → E₄} (hu₀ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₀) :
    ∃ (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ) (JStar : ℝ),
      IsSQHSequence b δ β γ ξ μStar αMax ηMax μMax νMax T x₀
        (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂) (fun _ ↦ policyRunningGrad c₁ c₂) ρ
        u_seq x_seq p_seq ε_seq ∧ u_seq 0 = u₀ ∧
      Antitone (fun k ↦ costFunctional (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂)
        T (x_seq k) (u_seq k)) ∧
      Tendsto (fun k ↦ costFunctional (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂)
        T (x_seq k) (u_seq k)) atTop (𝓝 JStar) ∧
      sInf (reducedCost b δ β γ ξ μStar (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂)
        T x₀ '' {u | IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u}) ≤ JStar ∧
      Tendsto (fun k ↦ ∫ t in 0..T, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ t in 0..T, ‖x_seq (k + 1) t - x_seq k t‖ ^ 2) atTop (𝓝 0) := by
  have hsel : ∀ ε > 0, ∀ x p : ℝ → E₆, ∀ u : ℝ → E₄,
      AEStronglyMeasurable x (volume.restrict (Icc 0 T)) →
      AEStronglyMeasurable p (volume.restrict (Icc 0 T)) →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T
        (policyAuxHMinimizer β αMax ηMax μMax νMax d₁ d₂ ε x p u) ∧
      IsPointwiseAuxHMinimizer b δ β γ ξ μStar αMax ηMax μMax νMax T
        (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂) ε x p u
        (policyAuxHMinimizer β αMax ηMax μMax νMax d₁ d₂ ε x p u) := fun ε _ x p u hx hp hu ↦
    ⟨isMeasurableAdmissibleControl_iff.mpr ⟨aestronglyMeasurable_policyAuxHMinimizer hx hp
      hu.aestronglyMeasurable, Eventually.of_forall fun t ↦
      policyAuxHMinimizer_mem_box hα0 hη0 hμ0 hν0 x p u t⟩,
      isPointwiseAuxHMinimizer_policyAuxHMinimizer b δ β γ ξ μStar hα0 hη0 hμ0 hν0
        c₁ c₂ d₁ d₂ ε x p u⟩
  obtain ⟨u_seq, x_seq, p_seq, ε_seq, hsqh, hu0_eq, _⟩ := exists_isSQHSequence
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ (hasGradientAt_policyRunningCost c₁ c₂)
    (lipschitzWith_policyRunningGrad c₁ c₂) (fun _ hu' ↦ integrableOn_policyControlCost hu')
    hsel hlam hζ hρ hε₀ hu₀
  have hrc := convexOn_policyRunningCost c₁ c₂
  have hrl := lowerSemicontinuousOn_policyRunningCost c₁ c₂
  have hcc := convexOn_policyControlCost (αMax := αMax) (ηMax := ηMax) (μMax := μMax)
    (νMax := νMax) hd₁ hd₂
  have hcl := lowerSemicontinuousOn_policyControlCost αMax ηMax μMax νMax d₁ d₂
  obtain ⟨JStar, htend, _, hinf⟩ := sqhSequence_tendsto_cost
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hrc hrl hcc hcl hsqh
  exact ⟨u_seq, x_seq, p_seq, ε_seq, JStar, hsqh, hu0_eq, sqhSequence_antitone_cost hT hsqh,
    htend, hinf,
    sqhSequence_tendsto_L2_control_diff
      hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hrc hrl hcc hcl hsqh,
    sqhSequence_tendsto_L2_state_diff
      hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hrc hrl hcc hcl hsqh⟩

/-! ### 3. Bang-No-Bang Structure for $L^1$ Control Cost ($d_2 = 0$) -/

private lemma bang_coord_of_min {M c u : ℝ} (hu : u ∈ Icc 0 M) (hc : c ≠ 0)
    (hle : ∀ z ∈ Icc 0 M, 0 ≤ c * z - c * u) : u ∈ ({0, M} : Set ℝ) := by
  have hM : 0 ≤ M := hu.1.trans hu.2
  have h0 : 0 ≤ c * (0 - u) := by simpa [mul_sub] using hle 0 ⟨le_rfl, hM⟩
  have h1 : 0 ≤ c * (M - u) := by simpa [mul_sub] using hle M ⟨hM, le_rfl⟩
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · right; by_contra hne
    exact absurd (mul_neg_of_neg_of_pos hlt (sub_pos.mpr (lt_of_le_of_ne hu.2 hne))) h1.not_gt
  · left; by_contra hne
    exact absurd (mul_neg_of_pos_of_neg hgt (sub_neg.mpr (lt_of_le_of_ne hu.1 (Ne.symm hne))))
      h0.not_gt

private lemma quadMinOnIcc_zero_mem (b M : ℝ) : quadMinOnIcc 0 b M ∈ ({0, M} : Set ℝ) := by
  simp only [quadMinOnIcc_def, lt_self_iff_false, ↓reduceIte]; split_ifs <;> simp

private lemma vec4_eval (a b c d : ℝ) :
    (![a, b, c, d] : Fin 4 → ℝ) 0 = a ∧ (![a, b, c, d] : Fin 4 → ℝ) 1 = b ∧
    (![a, b, c, d] : Fin 4 → ℝ) 2 = c ∧ (![a, b, c, d] : Fin 4 → ℝ) 3 = d := ⟨rfl, rfl, rfl, rfl⟩

/-- **Bang-no-bang property (`Revised_Manuscript1_clean.tex`, line 680)**: when $d_2 = 0$, the
Hamiltonian is affine in $(\eta, \mu, \nu)$ while remaining quadratic in $\alpha$. -/
theorem bangNoBang_of_d2_eq_zero
    {b δ β γ ξ μStar αMax ηMax μMax νMax c₁ c₂ d₁ : ℝ}
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax) (x p : E₆) :
    (∃ uHat ∈ admissibleControlBox αMax ηMax μMax νMax,
      (∀ w ∈ admissibleControlBox αMax ηMax μMax νMax,
        behavioralHamiltonian b δ β γ ξ μStar (policyRunningCost c₁ c₂)
          (policyControlCost d₁ 0) x p uHat ≤
          behavioralHamiltonian b δ β γ ξ μStar (policyRunningCost c₁ c₂)
            (policyControlCost d₁ 0) x p w) ∧
      uHat 1 ∈ ({0, ηMax} : Set ℝ) ∧ uHat 2 ∈ ({0, μMax} : Set ℝ) ∧
      uHat 3 ∈ ({0, νMax} : Set ℝ)) ∧
    (∀ uMin ∈ admissibleControlBox αMax ηMax μMax νMax,
      (∀ w ∈ admissibleControlBox αMax ηMax μMax νMax,
        behavioralHamiltonian b δ β γ ξ μStar (policyRunningCost c₁ c₂)
          (policyControlCost d₁ 0) x p uMin ≤
          behavioralHamiltonian b δ β γ ξ μStar (policyRunningCost c₁ c₂)
            (policyControlCost d₁ 0) x p w) →
      (x 1 * (p 2 - p 1) + d₁ ≠ 0 → uMin 1 ∈ ({0, ηMax} : Set ℝ)) ∧
      (noncompliantPop x * (x 0 * (p 0 - p 3) + x 1 * (p 1 - p 4) + x 2 * (p 2 - p 5)) +
          d₁ ≠ 0 → uMin 2 ∈ ({0, μMax} : Set ℝ)) ∧
      (x 3 * (p 0 - p 3) + x 4 * (p 1 - p 4) + x 5 * (p 2 - p 5) + d₁ ≠ 0 →
        uMin 3 ∈ ({0, νMax} : Set ℝ))) := by
  constructor
  · have hmin := (isPointwiseAuxHMinimizer_iff.mp (isPointwiseAuxHMinimizer_policyAuxHMinimizer
      b δ β γ ξ μStar hα hη hμ hν c₁ c₂ d₁ 0 0 (T := 0) (fun _ ↦ x) (fun _ ↦ p) 0))
      0 ⟨le_rfl, le_rfl⟩
    refine ⟨_, hmin.1, fun w hw ↦ ?_, ?_, ?_, ?_⟩
    · have hle := hmin.2 w hw; rw [auxHamiltonian_def] at hle; simpa using hle
    · simpa [policyAuxHMinimizer] using quadMinOnIcc_zero_mem (auxHEtaB d₁ 0 x p 0) ηMax
    · simpa [policyAuxHMinimizer] using quadMinOnIcc_zero_mem (auxHMuB d₁ 0 x p 0) μMax
    · simpa [policyAuxHMinimizer] using quadMinOnIcc_zero_mem (auxHNuB d₁ 0 x p 0) νMax
  · intro uMin huMin hmin
    have huB := mem_admissibleControlBox_iff.mp huMin
    have hu_nn (i : Fin 4) : 0 ≤ uMin i := by
      fin_cases i <;> simp [huB.1.1, huB.2.1.1, huB.2.2.1.1, huB.2.2.2.1]
    have hsub : ∀ w : E₄, w ∈ admissibleControlBox αMax ηMax μMax νMax →
        (∀ i : Fin 4, 0 ≤ w i) →
        0 ≤ ((auxHAlphaA β 0 0 x p * w 0 ^ 2 + auxHAlphaB β d₁ 0 x p 0 * w 0) -
          (auxHAlphaA β 0 0 x p * uMin 0 ^ 2 + auxHAlphaB β d₁ 0 x p 0 * uMin 0)) +
          ((auxHEtaB d₁ 0 x p 0 * w 1) - (auxHEtaB d₁ 0 x p 0 * uMin 1)) +
          ((auxHMuB d₁ 0 x p 0 * w 2) - (auxHMuB d₁ 0 x p 0 * uMin 2)) +
          ((auxHNuB d₁ 0 x p 0 * w 3) - (auxHNuB d₁ 0 x p 0 * uMin 3)) := fun w hwm hw ↦ by
      have heq := auxHamiltonian_policy_sub_eq (b := b) (δ := δ) (β := β) (γ := γ) (ξ := ξ)
        (μStar := μStar) (c₁ := c₁) (c₂ := c₂) (d₁ := d₁) (d₂ := 0) (ε := 0) (x := x) (p := p)
        (u := 0) (w₁ := uMin) (w₂ := w) hu_nn hw
      simp only [zero_div, add_zero, zero_mul, zero_add] at heq
      rw [← heq, auxHamiltonian_def]; simpa using sub_nonneg.mpr (hmin w hwm)
    refine ⟨fun hs ↦ bang_coord_of_min huB.2.1 hs fun z hz ↦ ?_,
      fun hs ↦ bang_coord_of_min huB.2.2.1 hs fun z hz ↦ ?_,
      fun hs ↦ bang_coord_of_min huB.2.2.2 hs fun z hz ↦ ?_⟩
    · have h := hsub (WithLp.toLp 2 ![uMin 0, z, uMin 2, uMin 3])
        (mem_admissibleControlBox_iff.mpr ⟨huB.1, hz, huB.2.2.1, huB.2.2.2⟩)
        (fun i ↦ by fin_cases i <;> simp [hu_nn 0, hz.1, hu_nn 2, hu_nn 3])
      simp only [auxHEtaB, (vec4_eval _ _ _ _).1, (vec4_eval _ _ _ _).2.1,
        (vec4_eval _ _ _ _).2.2.1, (vec4_eval _ _ _ _).2.2.2] at h; linarith
    · have h := hsub (WithLp.toLp 2 ![uMin 0, uMin 1, z, uMin 3])
        (mem_admissibleControlBox_iff.mpr ⟨huB.1, huB.2.1, hz, huB.2.2.2⟩)
        (fun i ↦ by fin_cases i <;> simp [hu_nn 0, hu_nn 1, hz.1, hu_nn 3])
      simp only [auxHMuB, (vec4_eval _ _ _ _).1, (vec4_eval _ _ _ _).2.1,
        (vec4_eval _ _ _ _).2.2.1, (vec4_eval _ _ _ _).2.2.2] at h; linarith
    · have h := hsub (WithLp.toLp 2 ![uMin 0, uMin 1, uMin 2, z])
        (mem_admissibleControlBox_iff.mpr ⟨huB.1, huB.2.1, huB.2.2.1, hz⟩)
        (fun i ↦ by fin_cases i <;> simp [hu_nn 0, hu_nn 1, hu_nn 2, hz.1])
      simp only [auxHNuB, (vec4_eval _ _ _ _).1, (vec4_eval _ _ _ _).2.1,
        (vec4_eval _ _ _ _).2.2.1, (vec4_eval _ _ _ _).2.2.2] at h; linarith

/-! ### 4. Initial Condition, Figure 1 Scenarios 1–3, and Joint Non-Vacuity -/

/-- Initial condition `(0.69, 0.01, 0, 0.29, 0.01, 0)` used across Section 5 (line 612). -/
noncomputable def paperInitState : E₆ :=
  WithLp.toLp 2 ![69 / 100, 1 / 100, 0, 29 / 100, 1 / 100, 0]

theorem paperInitState_mem_nonnegOrthant : paperInitState ∈ ODE.nonnegOrthant (Fin 6) := by
  intro i; fin_cases i <;> simp [paperInitState] <;> norm_num

@[simp] theorem totalPop_paperInitState : totalPop paperInitState = 1 := by
  rw [totalPop_eq_sum_coords]; simp [paperInitState]; norm_num

/-- Total-population invariance (`totalPop (x t) = 1` for `t ∈ [0, T]`) when `b = δ` starting from
`paperInitState` (line 612). -/
theorem paperInitState_totalPop_invariant
    {b β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hβ : 0 < β) (hγ : 0 < γ) (hξ : ξ ∈ Icc 0 1)
    (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1) (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax)
    (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax) (hT : 0 ≤ T)
    {u : ℝ → E₄} (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    ∀ t ∈ Icc 0 T, totalPop (controlToState b b β γ ξ μStar T paperInitState u t) = 1 := by
  intro t ht
  have htot := (isBehavioralCaratheodorySol_controlToState hb hb hβ hγ hξ hα0 hα1 hη0 hμ0 hμS
    hν0 hT paperInitState_mem_nonnegOrthant hu).2.2.1 t ht
  rw [htot, totalPop_paperInitState, div_self hb.ne', sub_self, zero_mul, add_zero]

/-- Birth rate $b = 0.01$ (Fig. 1). -/ noncomputable def paperBirthRate : ℝ := 1 / 100
/-- Death rate $\delta = 0.01$ (Fig. 1). -/ noncomputable def paperDeathRate : ℝ := 1 / 100
/-- Recovery rate $\gamma = 0.2$ (Fig. 1). -/ noncomputable def paperGamma : ℝ := 2 / 10
/-- Max NPI rate $\overline{\alpha} = 0.5$. -/ noncomputable def paperAlphaMax : ℝ := 1 / 2
/-- Max treatment rate $\overline{\eta} = 0.1$. -/ noncomputable def paperEtaMax : ℝ := 1 / 10
/-- Max rehab rate $\overline{\nu} = 0.1$. -/ noncomputable def paperNuMax : ℝ := 1 / 10
/-- Time horizon $T = 100$. -/ noncomputable def paperHorizon : ℝ := 100
/-- $L^1$ control cost $d_1 = 0.1$. -/ noncomputable def paperD1 : ℝ := 1 / 10
/-- SQH scale $\lambda = 1.1$. -/ noncomputable def paperSQHLam : ℝ := 11 / 10
/-- SQH shrink $\zeta = 0.9$. -/ noncomputable def paperSQHZeta : ℝ := 9 / 10
/-- SQH rate $\rho = 10^{-9}$. -/ noncomputable def paperSQHRho : ℝ := (10 : ℝ) ^ (-9 : ℤ)
/-- SQH initial $\varepsilon_0 = 1$. -/ noncomputable def paperSQHEps0 : ℝ := 1
/-- SQH tol $\kappa = 10^{-8}$. -/ noncomputable def paperSQHKappa : ℝ := (10 : ℝ) ^ (-8 : ℤ)
/-- SQH max steps $k_{\max} = 10000$. -/ def paperSQHKMax : ℕ := 10000
/-- Scenario 1 $\beta = 0.4$. -/ noncomputable def scenario1Beta : ℝ := 4 / 10
/-- Scenario 1 $\xi = 0$. -/ noncomputable def scenario1Xi : ℝ := 0
/-- Scenario 1 $\mu^* = 0.1$. -/ noncomputable def scenario1MuStar : ℝ := 1 / 10
/-- Scenario 1 $\overline{\mu} = 0.05$. -/ noncomputable def scenario1MuMax : ℝ := 1 / 20
/-- Scenario 2 $\beta = 0.6$. -/ noncomputable def scenario2Beta : ℝ := 6 / 10
/-- Scenario 2 $\xi = 0.3$. -/ noncomputable def scenario2Xi : ℝ := 3 / 10
/-- Scenario 2 $\mu^* = 0.2$. -/ noncomputable def scenario2MuStar : ℝ := 2 / 10
/-- Scenario 2 $\overline{\mu} = 0.1$. -/ noncomputable def scenario2MuMax : ℝ := 1 / 10
/-- Scenario 3 $\beta = 0.4$. -/ noncomputable def scenario3Beta : ℝ := 4 / 10
/-- Scenario 3 $\mu^* = 0.3$. -/ noncomputable def scenario3MuStar : ℝ := 3 / 10
/-- Scenario 3 $\overline{\mu} = 0.15$. -/ noncomputable def scenario3MuMax : ℝ := 3 / 20

/-- Scenario 1 uncontrolled reproductive ratio (`40 / 21 > 1`, line 641) at $\mathrm{DFE}_1$ and
$\mathrm{DFE}_2 = (1/10, 9/10)$. -/
theorem scenario1_uncontrolled_reprodRatio_gt_one :
    reprodRatio scenario1Beta paperGamma paperDeathRate scenario1MuStar 0 0 0 0
      (dfe1Susceptible paperBirthRate paperDeathRate) 0 = 40 / 21 ∧
    1 < reprodRatio scenario1Beta paperGamma paperDeathRate scenario1MuStar 0 0 0 0
      (dfe1Susceptible paperBirthRate paperDeathRate) 0 ∧
    dfeState (dfe2Compliant paperDeathRate scenario1MuStar 0 0)
      (dfe2Noncompliant paperBirthRate paperDeathRate scenario1MuStar 0 0) ∈
        ODE.nonnegOrthant (Fin 6) ∧
    reprodRatio scenario1Beta paperGamma paperDeathRate scenario1MuStar 0 0 0 0
      (dfe2Compliant paperDeathRate scenario1MuStar 0 0)
      (dfe2Noncompliant paperBirthRate paperDeathRate scenario1MuStar 0 0) = 40 / 21 := by
  rw [reprodRatio_def, reprodRatio_def, dfe1Susceptible_def, dfe2Compliant_def,
    dfe2Noncompliant_def, dfeState_mem_nonnegOrthant_iff]
  unfold scenario1Beta scenario1MuStar paperBirthRate paperDeathRate paperGamma; norm_num

/-- Scenario 1 at maximal controls: $\mathrm{DFE}_2$ leaves $\mathbb{R}^6_{\ge 0}$ (regime `(i)`)
and $\mathscr{R}_0(b/\delta, 0) = 10 / 31 < 1$ (line 641). -/
theorem scenario1_maxControl_reprodRatio_lt_one :
    paperBirthRate / paperDeathRate <
      (paperNuMax + paperDeathRate) / (scenario1MuStar - scenario1MuMax) ∧
    reprodRatio scenario1Beta paperGamma paperDeathRate scenario1MuStar
      paperAlphaMax paperEtaMax scenario1MuMax paperNuMax
      (dfe1Susceptible paperBirthRate paperDeathRate) 0 = 10 / 31 ∧
    reprodRatio scenario1Beta paperGamma paperDeathRate scenario1MuStar
      paperAlphaMax paperEtaMax scenario1MuMax paperNuMax
      (dfe1Susceptible paperBirthRate paperDeathRate) 0 < 1 := by
  rw [reprodRatio_def, dfe1Susceptible_def]
  unfold scenario1Beta scenario1MuStar scenario1MuMax paperBirthRate paperDeathRate paperGamma
    paperAlphaMax paperEtaMax paperNuMax
  norm_num

/-- Scenario 1 with $\mu = \nu = 0$ (line 678): $\mathrm{DFE}_2 = (1/10, 9/10)$ remains physical
(regime `(ii)`) and $\mathscr{R}_0(s_2, s_2^*) = 493 / 280 > 1$. -/
theorem scenario1_noMuNu_reprodRatio_gt_one :
    (0 + paperDeathRate) / (scenario1MuStar - 0) < paperBirthRate / paperDeathRate ∧
    reprodRatio scenario1Beta paperGamma paperDeathRate scenario1MuStar
      paperAlphaMax paperEtaMax 0 0
      (dfe2Compliant paperDeathRate scenario1MuStar 0 0)
      (dfe2Noncompliant paperBirthRate paperDeathRate scenario1MuStar 0 0) = 493 / 280 ∧
    1 < reprodRatio scenario1Beta paperGamma paperDeathRate scenario1MuStar
      paperAlphaMax paperEtaMax 0 0
      (dfe2Compliant paperDeathRate scenario1MuStar 0 0)
      (dfe2Noncompliant paperBirthRate paperDeathRate scenario1MuStar 0 0) := by
  rw [reprodRatio_def, dfe2Compliant_def, dfe2Noncompliant_def]
  unfold scenario1Beta scenario1MuStar paperBirthRate paperDeathRate paperGamma paperAlphaMax
    paperEtaMax
  norm_num

/-- Joint non-vacuity instantiating Propositions 2.1–2.2, Theorem 3.1, Lemma 4.1, and Theorems
4.2–4.3 simultaneously on `\eqref{eq:rl}` and `paperInitState`. -/
theorem scenario_joint_nonvacuity {β ξ μStar μMax c₁ c₂ d₁ d₂ M : ℝ}
    (hβ : 0 < β) (hξ : ξ ∈ Icc 0 1) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hM : 0 ≤ M) :
    (∀ t ∈ Icc 0 paperHorizon, totalPop (controlToState paperBirthRate paperDeathRate β paperGamma ξ
      μStar paperHorizon paperInitState 0 t) = 1) ∧
    (AntitoneOn (fun α ↦ reprodRatio β paperGamma paperDeathRate μStar α 0 0 0
      (dfe3Compliant paperBirthRate paperDeathRate μStar 0 0 ξ)
      (dfe3Noncompliant paperBirthRate paperDeathRate μStar 0 0 ξ)) (Icc 0 1)) ∧
    (∃ uOpt ∈ admissibleControls paperAlphaMax paperEtaMax μMax paperNuMax M paperHorizon,
      ∃ xOpt : ℝ → E₆, IsBehavioralCaratheodorySol paperBirthRate paperDeathRate β paperGamma ξ
          μStar paperHorizon paperInitState uOpt xOpt ∧
        ∀ u ∈ admissibleControls paperAlphaMax paperEtaMax μMax paperNuMax M paperHorizon,
          ∀ x : ℝ → E₆, IsBehavioralCaratheodorySol paperBirthRate paperDeathRate β paperGamma ξ
              μStar paperHorizon paperInitState u x →
            costFunctional (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂)
              paperHorizon xOpt uOpt ≤
              costFunctional (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂)
                paperHorizon x u) ∧
    (∃ c > 0, ∀ {u uNext : ℝ → E₄},
      IsMeasurableAdmissibleControl paperAlphaMax paperEtaMax μMax paperNuMax paperHorizon u →
      IsMeasurableAdmissibleControl paperAlphaMax paperEtaMax μMax paperNuMax paperHorizon uNext →
      ∀ ε : ℝ,
      let x := controlToState paperBirthRate paperDeathRate β paperGamma ξ μStar
        paperHorizon paperInitState u
      let xNext := controlToState paperBirthRate paperDeathRate β paperGamma ξ μStar
        paperHorizon paperInitState uNext
      let p := costateSol paperBirthRate paperDeathRate β paperGamma ξ μStar
        paperHorizon (fun _ ↦ policyRunningGrad c₁ c₂) x u
      IsPointwiseAuxHMinimizer paperBirthRate paperDeathRate β paperGamma ξ μStar paperAlphaMax
          paperEtaMax μMax paperNuMax paperHorizon (policyRunningCost c₁ c₂)
          (policyControlCost d₁ d₂) ε x p u uNext →
        costFunctional (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂)
            paperHorizon xNext uNext -
          costFunctional (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂) paperHorizon x u ≤
          -(ε - c) * ∫ t in 0..paperHorizon, ‖uNext t - u t‖ ^ 2) ∧
    (∃ (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ) (JStar : ℝ),
      IsSQHSequence paperBirthRate paperDeathRate β paperGamma ξ μStar paperAlphaMax paperEtaMax
        μMax paperNuMax paperHorizon paperInitState (policyRunningCost c₁ c₂)
        (policyControlCost d₁ d₂) (fun _ ↦ policyRunningGrad c₁ c₂) paperSQHRho
        u_seq x_seq p_seq ε_seq ∧
      Tendsto (fun k ↦ costFunctional (policyRunningCost c₁ c₂) (policyControlCost d₁ d₂)
        paperHorizon (x_seq k) (u_seq k)) atTop (𝓝 JStar) ∧
      Tendsto (fun k ↦ ∫ t in 0..paperHorizon, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ t in 0..paperHorizon, ‖x_seq (k + 1) t - x_seq k t‖ ^ 2)
        atTop (𝓝 0)) := by
  have ⟨hb, hδ, hγ, hα0, hα1, hη0, hν0, hT⟩ : 0 < paperBirthRate ∧ 0 < paperDeathRate ∧
      0 < paperGamma ∧ 0 ≤ paperAlphaMax ∧ paperAlphaMax ≤ 1 ∧ 0 ≤ paperEtaMax ∧
      0 ≤ paperNuMax ∧ 0 ≤ paperHorizon := by
    unfold paperBirthRate paperDeathRate paperGamma paperAlphaMax paperEtaMax paperNuMax
      paperHorizon; norm_num
  have hu0 : IsMeasurableAdmissibleControl paperAlphaMax paperEtaMax μMax paperNuMax
      paperHorizon 0 :=
    isMeasurableAdmissibleControl_const _ (zero_mem_admissibleControlBox hα0 hη0 hμ0 hν0)
  obtain ⟨uOpt, huOpt, xOpt, hxOpt, _, hopt⟩ := exists_optimalControl_trajectory
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hM hT paperInitState_mem_nonnegOrthant
    (convexOn_policyRunningCost c₁ c₂) (lowerSemicontinuousOn_policyRunningCost c₁ c₂)
    (convexOn_policyControlCost hd₁ hd₂)
    (lowerSemicontinuousOn_policyControlCost paperAlphaMax paperEtaMax μMax paperNuMax d₁ d₂)
  obtain ⟨c, hc, hdec⟩ := sqh_sufficient_decrease_of_minimizer
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT paperInitState_mem_nonnegOrthant
    (hasGradientAt_policyRunningCost c₁ c₂) (lipschitzWith_policyRunningGrad c₁ c₂)
  obtain ⟨u_seq, x_seq, p_seq, ε_seq, JStar, hsqh, _, _, htend, _, hctrl, hstate⟩ :=
    exists_policySQHSequence hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hd₁ hd₂
      paperInitState_mem_nonnegOrthant
      (show 1 < paperSQHLam by unfold paperSQHLam; norm_num)
      (show paperSQHZeta ∈ Ioo 0 1 by unfold paperSQHZeta; norm_num)
      (show 0 < paperSQHRho by unfold paperSQHRho; positivity)
      (show 0 < paperSQHEps0 by unfold paperSQHEps0; norm_num) hu0
  exact ⟨paperInitState_totalPop_invariant (b := paperBirthRate) hb hβ hγ hξ hα0 hα1 hη0 hμ0 hμS
      hν0 hT hu0,
    antitoneOn_reprodRatio_alpha hβ.le hγ hδ le_rfl (hμ0.trans hμS) le_rfl
      (dfe3Compliant_nonneg hb.le hδ le_rfl (hμ0.trans hμS) hξ)
      (dfe3Noncompliant_nonneg hb.le hδ le_rfl (hμ0.trans hμS) hξ.1),
    ⟨uOpt, huOpt, xOpt, hxOpt, hopt⟩,
    ⟨c, hc, fun hu huN ε ↦ hdec _ ε hu huN
      (integrableOn_policyControlCost hu) (integrableOn_policyControlCost huN)⟩,
    ⟨u_seq, x_seq, p_seq, ε_seq, JStar, hsqh, htend, hctrl, hstate⟩⟩

/-- Joint non-vacuity on Figure 1 Scenario 1 ($c_1 = 1, c_2 = 0.05, d_1 = d_2 = 0.1$). -/
theorem scenario1_balanced_joint_nonvacuity :
    (∀ t ∈ Icc 0 paperHorizon, totalPop (controlToState paperBirthRate paperDeathRate scenario1Beta
      paperGamma scenario1Xi scenario1MuStar paperHorizon paperInitState 0 t) = 1) ∧
    (∃ uOpt ∈ admissibleControls paperAlphaMax paperEtaMax scenario1MuMax paperNuMax 1 paperHorizon,
      ∃ xOpt : ℝ → E₆, IsBehavioralCaratheodorySol paperBirthRate paperDeathRate scenario1Beta
        paperGamma scenario1Xi scenario1MuStar paperHorizon paperInitState uOpt xOpt) ∧
    (∃ (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ) (JStar : ℝ),
      IsSQHSequence paperBirthRate paperDeathRate scenario1Beta paperGamma scenario1Xi
        scenario1MuStar paperAlphaMax paperEtaMax scenario1MuMax paperNuMax paperHorizon
        paperInitState (policyRunningCost 1 (1 / 20)) (policyControlCost paperD1 (1 / 10))
        (fun _ ↦ policyRunningGrad 1 (1 / 20)) paperSQHRho u_seq x_seq p_seq ε_seq ∧
      Tendsto (fun k ↦ costFunctional (policyRunningCost 1 (1 / 20))
        (policyControlCost paperD1 (1 / 10)) paperHorizon (x_seq k) (u_seq k))
        atTop (𝓝 JStar)) := by
  have ⟨h1, _, ⟨uOpt, huOpt, xOpt, hxOpt, _⟩, _, ⟨u_seq, x_seq, p_seq, ε_seq, JStar, hsqh,
      htend, _⟩⟩ := scenario_joint_nonvacuity (β := scenario1Beta) (ξ := scenario1Xi)
    (μStar := scenario1MuStar) (μMax := scenario1MuMax) (c₁ := 1) (c₂ := 1 / 20)
    (d₁ := paperD1) (d₂ := 1 / 10) (M := 1)
    (by unfold scenario1Beta; norm_num) (by unfold scenario1Xi; norm_num)
    (by unfold scenario1MuMax; norm_num) (by unfold scenario1MuMax scenario1MuStar; norm_num)
    (by unfold paperD1; norm_num) (by norm_num) zero_le_one
  exact ⟨h1, ⟨uOpt, huOpt, xOpt, hxOpt⟩, ⟨u_seq, x_seq, p_seq, ε_seq, JStar, hsqh, htend⟩⟩

/-- Joint non-vacuity on Figure 1 Scenario 1 with $L^1$ control cost ($d_2 = 0$), including
bang-no-bang structure in $(\eta, \mu, \nu)$. -/
theorem scenario1_L1_joint_nonvacuity (x p : E₆) :
    (∃ uHat ∈ admissibleControlBox paperAlphaMax paperEtaMax scenario1MuMax paperNuMax,
      (∀ w ∈ admissibleControlBox paperAlphaMax paperEtaMax scenario1MuMax paperNuMax,
        behavioralHamiltonian paperBirthRate paperDeathRate scenario1Beta paperGamma scenario1Xi
          scenario1MuStar (policyRunningCost 1 0) (policyControlCost paperD1 0) x p uHat ≤
          behavioralHamiltonian paperBirthRate paperDeathRate scenario1Beta paperGamma scenario1Xi
            scenario1MuStar (policyRunningCost 1 0) (policyControlCost paperD1 0) x p w) ∧
      uHat 1 ∈ ({0, paperEtaMax} : Set ℝ) ∧ uHat 2 ∈ ({0, scenario1MuMax} : Set ℝ) ∧
      uHat 3 ∈ ({0, paperNuMax} : Set ℝ)) ∧
    (∃ (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ) (JStar : ℝ),
      IsSQHSequence paperBirthRate paperDeathRate scenario1Beta paperGamma scenario1Xi
        scenario1MuStar paperAlphaMax paperEtaMax scenario1MuMax paperNuMax paperHorizon
        paperInitState (policyRunningCost 1 0) (policyControlCost paperD1 0)
        (fun _ ↦ policyRunningGrad 1 0) paperSQHRho u_seq x_seq p_seq ε_seq ∧
      Tendsto (fun k ↦ costFunctional (policyRunningCost 1 0) (policyControlCost paperD1 0)
        paperHorizon (x_seq k) (u_seq k)) atTop (𝓝 JStar)) := by
  have ⟨_, _, _, _, ⟨u_seq, x_seq, p_seq, ε_seq, JStar, hsqh, htend, _, _⟩⟩ :=
    scenario_joint_nonvacuity (β := scenario1Beta) (ξ := scenario1Xi)
      (μStar := scenario1MuStar) (μMax := scenario1MuMax) (c₁ := 1) (c₂ := 0)
      (d₁ := paperD1) (d₂ := 0) (M := 1)
      (by unfold scenario1Beta; norm_num) (by unfold scenario1Xi; norm_num)
      (by unfold scenario1MuMax; norm_num) (by unfold scenario1MuMax scenario1MuStar; norm_num)
      (by unfold paperD1; norm_num) le_rfl zero_le_one
  exact ⟨(bangNoBang_of_d2_eq_zero (b := paperBirthRate) (δ := paperDeathRate)
    (β := scenario1Beta) (γ := paperGamma) (ξ := scenario1Xi) (μStar := scenario1MuStar)
    (c₁ := 1) (c₂ := 0) (d₁ := paperD1) (by unfold paperAlphaMax; norm_num)
    (by unfold paperEtaMax; norm_num) (by unfold scenario1MuMax; norm_num)
    (by unfold paperNuMax; norm_num) x p).1, ⟨u_seq, x_seq, p_seq, ε_seq, JStar, hsqh, htend⟩⟩

/-- Joint non-vacuity on Figure 1 Scenario 2 ($\beta = 0.6, \xi = 0.3, \mu^* = 0.2,
\overline{\mu} = 0.1, c_1 = 1, c_2 = 0.01, d_1 = d_2 = 0.1$). -/
theorem scenario2_joint_nonvacuity :
    dfeState (dfe3Compliant paperBirthRate paperDeathRate scenario2MuStar 0 0 scenario2Xi)
      (dfe3Noncompliant paperBirthRate paperDeathRate scenario2MuStar 0 0 scenario2Xi) ∈
        ODE.nonnegOrthant (Fin 6) ∧
    (∃ (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ),
      IsSQHSequence paperBirthRate paperDeathRate scenario2Beta paperGamma scenario2Xi
        scenario2MuStar paperAlphaMax paperEtaMax scenario2MuMax paperNuMax paperHorizon
        paperInitState (policyRunningCost 1 (1 / 100)) (policyControlCost paperD1 (1 / 10))
        (fun _ ↦ policyRunningGrad 1 (1 / 100)) paperSQHRho u_seq x_seq p_seq ε_seq ∧
      Tendsto (fun k ↦ ∫ t in 0..paperHorizon, ‖x_seq (k + 1) t - x_seq k t‖ ^ 2)
        atTop (𝓝 0)) := by
  have ⟨_, _, _, _, ⟨u_seq, x_seq, p_seq, ε_seq, _, hsqh, _, _, hstate⟩⟩ :=
    scenario_joint_nonvacuity (β := scenario2Beta) (ξ := scenario2Xi)
      (μStar := scenario2MuStar) (μMax := scenario2MuMax) (c₁ := 1) (c₂ := 1 / 100)
      (d₁ := paperD1) (d₂ := 1 / 10) (M := 1)
      (by unfold scenario2Beta; norm_num) (by unfold scenario2Xi; norm_num)
      (by unfold scenario2MuMax; norm_num) (by unfold scenario2MuMax scenario2MuStar; norm_num)
      (by unfold paperD1; norm_num) (by norm_num) zero_le_one
  exact ⟨dfe3_mem_nonnegOrthant (by unfold paperBirthRate; norm_num)
    (by unfold paperDeathRate; norm_num) le_rfl (by unfold scenario2MuStar; norm_num)
    (by unfold scenario2Xi; norm_num), ⟨u_seq, x_seq, p_seq, ε_seq, hsqh, hstate⟩⟩

/-- Joint non-vacuity on Figure 1 Scenario 3 ($\beta = 0.4, \mu^* = 0.3, \overline{\mu} = 0.15$)
across all tested $\xi \in \{0, 1/4, 1/2, 1\}$. -/
theorem scenario3_joint_nonvacuity (ξ : ℝ) (hξ : ξ ∈ ({0, 1 / 4, 1 / 2, 1} : Set ℝ)) :
    (∀ t ∈ Icc 0 paperHorizon, totalPop (controlToState paperBirthRate paperDeathRate scenario3Beta
      paperGamma ξ scenario3MuStar paperHorizon paperInitState 0 t) = 1) ∧
    (∃ (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ),
      IsSQHSequence paperBirthRate paperDeathRate scenario3Beta paperGamma ξ
        scenario3MuStar paperAlphaMax paperEtaMax scenario3MuMax paperNuMax paperHorizon
        paperInitState (policyRunningCost 1 (1 / 20)) (policyControlCost paperD1 (1 / 10))
        (fun _ ↦ policyRunningGrad 1 (1 / 20)) paperSQHRho u_seq x_seq p_seq ε_seq ∧
      Tendsto (fun k ↦ ∫ t in 0..paperHorizon, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2)
        atTop (𝓝 0)) := by
  have hξ_mem : ξ ∈ Icc 0 1 := by rcases hξ with rfl | rfl | rfl | rfl <;> norm_num
  have ⟨h1, _, _, _, ⟨u_seq, x_seq, p_seq, ε_seq, _, hsqh, _, hctrl, _⟩⟩ :=
    scenario_joint_nonvacuity (β := scenario3Beta) (ξ := ξ) (μStar := scenario3MuStar)
      (μMax := scenario3MuMax) (c₁ := 1) (c₂ := 1 / 20) (d₁ := paperD1) (d₂ := 1 / 10) (M := 1)
      (by unfold scenario3Beta; norm_num) hξ_mem (by unfold scenario3MuMax; norm_num)
      (by unfold scenario3MuMax scenario3MuStar; norm_num) (by unfold paperD1; norm_num)
      (by norm_num) zero_le_one
  exact ⟨h1, ⟨u_seq, x_seq, p_seq, ε_seq, hsqh, hctrl⟩⟩

/-- Non-vacuity of the conditional BV lower bound `sqhSequence_min_admissibleControls_le_of_mem`
on Scenario 1 balanced weights (`M = 1`) at $\mathrm{DFE}_1$ initialized at `u₀ = 0`. -/
theorem scenario1_dfe1_sqh_bv_nonvacuity :
    let x₀ : E₆ := dfeState (dfe1Susceptible paperBirthRate paperDeathRate) 0
    let r := policyRunningCost 1 (1 / 20); let ℓ := policyControlCost paperD1 (1 / 10)
    let Jred := reducedCost paperBirthRate paperDeathRate scenario1Beta paperGamma scenario1Xi
      scenario1MuStar r ℓ paperHorizon x₀
    let Uad := admissibleControls paperAlphaMax paperEtaMax scenario1MuMax paperNuMax 1 paperHorizon
    x₀ ∈ ODE.nonnegOrthant (Fin 6) ∧ (0 : ℝ → E₄) ∈ Uad ∧ IsMinOn Jred Uad 0 ∧
      ∃ (u_seq : ℕ → ℝ → E₄) (x_seq p_seq : ℕ → ℝ → E₆) (ε_seq : ℕ → ℝ) (JStar : ℝ),
        IsSQHSequence paperBirthRate paperDeathRate scenario1Beta paperGamma scenario1Xi
          scenario1MuStar paperAlphaMax paperEtaMax scenario1MuMax paperNuMax paperHorizon x₀ r ℓ
          (fun _ ↦ policyRunningGrad 1 (1 / 20)) paperSQHRho u_seq x_seq p_seq ε_seq ∧
        Tendsto (fun k ↦ costFunctional r ℓ paperHorizon (x_seq k) (u_seq k)) atTop (𝓝 JStar) ∧
        (∀ k, u_seq k ∈ Uad) ∧ Jred 0 ≤ JStar ∧ sInf (Jred '' Uad) ≤ JStar ∧ JStar = 0 := by
  intro x₀ r ℓ Jred Uad
  have ⟨hb, hδ, hβ, hγ, hα0, hα1, hη0, hμ0, hμS, hν0, hT, hd₁, hd₂, hlam, hρ, hε₀⟩ :
      0 < paperBirthRate ∧ 0 < paperDeathRate ∧ 0 < scenario1Beta ∧ 0 < paperGamma ∧
      0 ≤ paperAlphaMax ∧ paperAlphaMax ≤ 1 ∧ 0 ≤ paperEtaMax ∧ 0 ≤ scenario1MuMax ∧
      scenario1MuMax ≤ scenario1MuStar ∧ 0 ≤ paperNuMax ∧ 0 ≤ paperHorizon ∧ 0 ≤ paperD1 ∧
      0 ≤ (1 / 10 : ℝ) ∧ 1 < paperSQHLam ∧ 0 < paperSQHRho ∧ 0 < paperSQHEps0 := by
    unfold paperBirthRate paperDeathRate scenario1Beta paperGamma paperAlphaMax paperEtaMax
      scenario1MuMax scenario1MuStar paperNuMax paperHorizon paperD1 paperSQHLam paperSQHRho
      paperSQHEps0; norm_num
  have hξ : scenario1Xi ∈ Icc (0 : ℝ) 1 := by unfold scenario1Xi; norm_num
  have hζ : paperSQHZeta ∈ Ioo (0 : ℝ) 1 := by unfold paperSQHZeta; norm_num
  have hx₀ := dfe1_mem_nonnegOrthant (b := paperBirthRate) (δ := paperDeathRate) hb.le hδ.le
  have hU0 := zero_mem_admissibleControls paperHorizon hα0 hη0 hμ0 hν0 zero_le_one
  have hu0 := (mem_admissibleControls_iff.mp hU0).2.1
  have hstate : ∀ u, IsMeasurableAdmissibleControl paperAlphaMax paperEtaMax scenario1MuMax
      paperNuMax paperHorizon u → EqOn (controlToState paperBirthRate paperDeathRate scenario1Beta
        paperGamma scenario1Xi scenario1MuStar paperHorizon x₀ u) (fun _ ↦ x₀)
        (Icc 0 paperHorizon) := fun u hu ↦ by
    have hdrift (t : ℝ) : behavioralSIRDrift paperBirthRate paperDeathRate scenario1Beta
        paperGamma scenario1Xi scenario1MuStar x₀ (u t) = 0 := by
      rw [show u t = constControl (u t 0) (u t 1) (u t 2) (u t 3) from by
        ext i; fin_cases i <;> simp, ← autonomousBehavioralSIRDrift_def,
        show scenario1Xi = 0 from rfl]
      exact autonomousBehavioralSIRDrift_dfe1_eq_zero hδ.ne'
    have hint0 : IntegrableOn (fun t ↦ behavioralSIRDrift paperBirthRate paperDeathRate
        scenario1Beta paperGamma scenario1Xi scenario1MuStar x₀ (u t)) (Icc 0 paperHorizon) := by
      simp [hdrift]
    obtain ⟨hac, hder⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := fun _ ↦ x₀) hT hint0).mpr fun t _ ↦ by simp [hdrift]
    have hsol := (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS
      hν0 hT hx₀ hu).1
    exact hsol.eqOn hu hu EventuallyEq.rfl
      (isBehavioralCaratheodorySol_iff.mpr ⟨hT, rfl, hac, hder⟩)
  have hx₀_r : r x₀ = 0 := by simp [r, x₀]
  have hℓ_nn (w : E₄) : 0 ≤ ℓ w := by
    simp only [ℓ, policyControlCost_apply]
    exact add_nonneg (mul_nonneg hd₁ (by positivity)) (by positivity)
  have hJ_nn (u) (hu : IsMeasurableAdmissibleControl paperAlphaMax paperEtaMax scenario1MuMax
      paperNuMax paperHorizon u) : 0 ≤ Jred u := by
    dsimp only [Jred]; rw [reducedCost_apply]
    refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
    rw [hstate u hu ht, hx₀_r, zero_add]; exact hℓ_nn (u t)
  have hJ0 : Jred 0 = 0 := by
    dsimp only [Jred]; rw [reducedCost_apply]
    have hc : EqOn (fun t ↦ r (controlToState paperBirthRate paperDeathRate scenario1Beta
        paperGamma scenario1Xi scenario1MuStar paperHorizon x₀ 0 t) + ℓ ((0 : ℝ → E₄) t))
        (fun _ ↦ 0) (uIcc 0 paperHorizon) := fun t ht ↦ by
      dsimp only; rw [hstate 0 hu0 (uIcc_of_le hT ▸ ht), hx₀_r]; simp [ℓ]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  have hmin : IsMinOn Jred Uad 0 := fun u hu ↦
    hJ0.symm ▸ hJ_nn u (mem_admissibleControls_iff.mp hu).2.1
  obtain ⟨u_seq, x_seq, p_seq, ε_seq, JStar, hsqh, hu0_eq, _, htend, _, _, _⟩ :=
    exists_policySQHSequence (c₁ := 1) (c₂ := 1 / 20)
      hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hd₁ hd₂ hx₀ hlam hζ hρ hε₀ hu0
  have hsqh_step := (isSQHSequence_iff.mp hsqh).2
  have hu_ae : ∀ k, u_seq k =ᵐ[volume.restrict (Icc 0 paperHorizon)] 0 := fun k ↦ by
    induction k with
    | zero => rw [hu0_eq]
    | succ k ih =>
        have hJk : Jred (u_seq k) = 0 := by
          dsimp only [Jred]; rw [reducedCost_def]
          refine (costFunctional_congr_ae hT ((ae_restrict_mem measurableSet_Icc).mono
            (controlToState_eqOn_of_ae_eq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
              (hsqh_step k).2.1 ih)) ih).trans ?_
          simpa only [Jred, reducedCost_def] using hJ0
        have hdec := (hsqh_step k).2.2.2.2.2
        have hJ_succ : 0 ≤ Jred (u_seq (k + 1)) := hJ_nn (u_seq (k + 1)) (hsqh_step (k + 1)).2.1
        have hmul_nonpos : paperSQHRho *
            ∫ t in 0..paperHorizon, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2 ≤ 0 := by
          dsimp only [Jred] at hJk hJ_succ; linarith
        have hint0 : ∫ t in 0..paperHorizon, ‖u_seq (k + 1) t - u_seq k t‖ ^ 2 = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hmul_nonpos hρ)
            (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
        have hiv : IntervalIntegrable (fun t ↦ ‖u_seq (k + 1) t - u_seq k t‖ ^ 2) volume 0
            paperHorizon := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          ((((hsqh_step (k + 1)).2.1.memLp 2).sub
            ((hsqh_step k).2.1.memLp 2)).integrable_norm_pow two_ne_zero)
        have hiff := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hiv).mp hint0
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at ih ⊢
        have hstep_ae : u_seq (k + 1) =ᵐ[volume.restrict (Ioc 0 paperHorizon)] u_seq k :=
          Eventually.mono (ae_mono (Measure.restrict_mono subset_union_left le_rfl) hiff)
            fun t ht ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
        exact hstep_ae.trans ih
  have hu_mem : ∀ k, u_seq k ∈ Uad := fun k ↦ admissibleControls_congr_ae hU0 (hu_ae k).symm
  have ⟨hle0, hinf⟩ := sqhSequence_min_admissibleControls_le_of_mem hb hδ hβ hγ hξ hα0 hα1 hη0
    hμ0 hμS hν0 hT hx₀ (convexOn_policyRunningCost 1 (1 / 20))
    (lowerSemicontinuousOn_policyRunningCost 1 (1 / 20)) (convexOn_policyControlCost hd₁ hd₂)
    (lowerSemicontinuousOn_policyControlCost _ _ _ _ _ _) hsqh hu_mem htend hU0 hmin
  have hcost0 : ∀ k, costFunctional r ℓ paperHorizon (x_seq k) (u_seq k) = 0 := fun k ↦ by
    rw [(hsqh_step k).2.2.1]
    refine (costFunctional_congr_ae hT ((ae_restrict_mem measurableSet_Icc).mono
      (controlToState_eqOn_of_ae_eq hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
        (hsqh_step k).2.1 (hu_ae k))) (hu_ae k)).trans ?_
    simpa only [Jred, reducedCost_def] using hJ0
  have hlim0 : Tendsto (fun k ↦ costFunctional r ℓ paperHorizon (x_seq k) (u_seq k))
      atTop (𝓝 0) := by simp_rw [hcost0]; exact tendsto_const_nhds
  exact ⟨hx₀, hU0, hmin, u_seq, x_seq, p_seq, ε_seq, JStar, hsqh, htend, hu_mem, hle0, hinf,
    tendsto_nhds_unique htend hlim0⟩

end Papers.arxiv_2509_09075
