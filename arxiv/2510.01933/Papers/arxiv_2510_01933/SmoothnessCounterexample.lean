module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thor Catteau, Benjamin Glancy, Allen
   Holder, Angela Milkowski, Alexa Renner, Connor Tasik, Rebecca Testa, "Central Path Art",
   arXiv:2510.01933 (v1), https://arxiv.org/abs/2510.01933v1, DOI:
   https://doi.org/10.1080/17513472.2026.2713542. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01933.ImplicitRegularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv

/-!
# Smoothness Counterexample for $C^2$ Constraint Mappings

Counterexample to the $C^2$ regularity claim in Theorem 2 (`CentralPathArt_arXiv.tex:353-357`)
of Catteau, Glancy, Holder, Milkowski, Renner, Tasik, and Testa, *Central Path Art*
(`arXiv:2510.01933v1`):

For $G : \mathbb{R}^1 \to \mathbb{R}^2$ given by $g_1(x) = x + \frac{1}{6}|x|^3 - 2$ and
$g_2(x) = -x - 1$ with objective vector $c = (-1)$, all standing assumptions of Section 2 hold
($G \in C^2$, $\nabla G(x)$ has full column rank everywhere, $g_1$ and $g_2$ are convex,
$\{x \mid G(x) \le 0\}$ is compact, and $\{x \mid G(x) < 0\}$ is nonempty), yet the unique primal
central path $x(\mu)$ fails to be twice differentiable at $\mu = 2$ (where $x(2) = 0$ and
$x'(2) = 1/5$, while $x'(\mu)$ has distinct left and right derivatives at $\mu = 2$).

## Main declarations

- `Papers.arxiv_2510_01933.exists_c2_system_not_twice_differentiable_primalPath`
- `Papers.arxiv_2510_01933.exists_c2_system_not_contDiffOn_two_primalPath`
-/

public section

namespace Papers.arxiv_2510_01933

open Filter Set
open scoped Matrix Topology

section SmoothnessCounterexample

private noncomputable def ceG1 (x : ℝ) : ℝ := x + |x| ^ 3 / 6 - 2

private noncomputable def ceG1' (x : ℝ) : ℝ := 1 + x * |x| / 2

private lemma hasDerivAt_ceG1 (x : ℝ) : HasDerivAt ceG1 (ceG1' x) x := by
  by_cases hx : 0 < x
  · have hev : ceG1 =ᶠ[𝓝 x] fun t ↦ t + t ^ 3 / 6 - 2 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simp [ceG1, abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ t + t ^ 3 / 6 - 2) (1 + x * x / 2) x := by
      refine (((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)).sub_const 2).congr_deriv ?_
      norm_num; ring
    simpa [ceG1', abs_of_pos hx] using hd.congr_of_eventuallyEq hev
  · by_cases hx0 : x < 0
    · have hev : ceG1 =ᶠ[𝓝 x] fun t ↦ t - t ^ 3 / 6 - 2 := by
        filter_upwards [Iio_mem_nhds hx0] with t ht
        simp [ceG1, abs_of_neg ht]; ring
      have hd : HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6 - 2) (1 - x * x / 2) x := by
        refine
          (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).sub_const 2).congr_deriv ?_
        norm_num; ring
      have hval : 1 - x * x / 2 = ceG1' x := by simp [ceG1', abs_of_neg hx0]; ring
      rw [← hval]
      exact hd.congr_of_eventuallyEq hev
    · have hx_eq : x = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hx0)
      subst hx_eq
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hev : (fun t : ℝ ↦ t⁻¹ • (ceG1 (0 + t) - ceG1 0)) =ᶠ[𝓝[≠] 0]
          fun t ↦ 1 + t * |t| / 6 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [zero_add, ceG1, abs_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div,
          add_zero, zero_sub, smul_eq_mul]
        have habs : |t| ^ 3 = t * t * |t| := by
          calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
            _ = t ^ 2 * |t| := by rw [sq_abs]
            _ = t * t * |t| := by ring
        rw [habs]
        field_simp [ht]
        ring
      have hlim : Tendsto (fun t : ℝ ↦ 1 + t * |t| / 6) (𝓝[≠] 0) (𝓝 1) := by
        have hc : Continuous (fun t : ℝ ↦ 1 + t * |t| / 6) :=
          continuous_const.add ((continuous_id.mul continuous_abs).div_const 6)
        have h0 : ContinuousAt (fun t : ℝ ↦ 1 + t * |t| / 6) 0 := hc.continuousAt
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      simpa [ceG1'] using hlim.congr' hev.symm

private lemma hasDerivAt_ceG1' (x : ℝ) : HasDerivAt ceG1' |x| x := by
  by_cases hx : 0 < x
  · have hev : ceG1' =ᶠ[𝓝 x] fun t ↦ 1 + t ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simp [ceG1', abs_of_pos ht]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / 2) x x := by
      refine ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv ?_
      norm_num
    simpa [abs_of_pos hx] using hd.congr_of_eventuallyEq hev
  · by_cases hx0 : x < 0
    · have hev : ceG1' =ᶠ[𝓝 x] fun t ↦ 1 - t ^ 2 / 2 := by
        filter_upwards [Iio_mem_nhds hx0] with t ht
        simp [ceG1', abs_of_neg ht]; ring
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-x) x := by
        refine ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv ?_
        norm_num
      simpa [abs_of_neg hx0] using hd.congr_of_eventuallyEq hev
    · have hx_eq : x = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hx0)
      subst hx_eq
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hev : (fun t : ℝ ↦ t⁻¹ • (ceG1' (0 + t) - ceG1' 0)) =ᶠ[𝓝[≠] 0]
          fun t ↦ |t| / 2 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [zero_add, ceG1', abs_zero, mul_zero, zero_div, add_zero, smul_eq_mul]
        field_simp [ht]
        ring
      have hlim : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ |t| / 2) := continuous_abs.div_const 2
        have h0 : ContinuousAt (fun t : ℝ ↦ |t| / 2) 0 := hc.continuousAt
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hlim.congr' hev.symm

private noncomputable def ceMap (x : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![ceG1 (x 0), -x 0 - 1]

private lemma jac_ceMap_00 (x : Fin 1 → ℝ) : jac ceMap x 0 0 = ceG1' (x 0) := by
  rw [jac_apply]
  have hp : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp := (hasDerivAt_ceG1 (x 0)).hasFDerivAt.comp x hp
  change fderiv ℝ (ceG1 ∘ fun y : Fin 1 → ℝ ↦ y 0) x (Pi.single 0 1) = ceG1' (x 0)
  rw [hcomp.fderiv]
  simp

private lemma jac_ceMap_10 (x : Fin 1 → ℝ) : jac ceMap x 1 0 = -1 := by
  rw [jac_apply]
  have hp : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Fin 1 → ℝ ↦ -y 0 - 1)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x :=
    hp.neg.sub_const 1
  change fderiv ℝ (fun y : Fin 1 → ℝ ↦ -y 0 - 1) x (Pi.single 0 1) = -1
  rw [hcomp.fderiv]
  simp

private noncomputable def ceSystem : SmoothConvexSystem 2 1 where
  G := ceMap
  contDiff_G := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · dsimp only
      have hcd2 : ContDiff ℝ 2 ceG1 := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
        refine ⟨fun x ↦ (hasDerivAt_ceG1 x).differentiableAt,
          fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
        have hfd : fderiv ℝ ceG1 =
            fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ceG1' x) := by
          ext x
          rw [(hasDerivAt_ceG1 x).hasFDerivAt.fderiv]
          simp
        rw [hfd]
        refine (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.comp ?_
        rw [contDiff_one_iff_fderiv]
        refine ⟨fun x ↦ (hasDerivAt_ceG1' x).differentiableAt, ?_⟩
        have hfd' : fderiv ℝ ceG1' =
            fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) |x| := by
          ext x
          rw [(hasDerivAt_ceG1' x).hasFDerivAt.fderiv]
          simp
        rw [hfd']
        exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp continuous_abs
      exact hcd2.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff
    · dsimp only
      exact ((ContinuousLinearMap.proj
        (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff.neg).sub contDiff_const
  fullColumnRank x := by
    intro u v huv
    have h1 := congr_fun huv 1
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, jac_ceMap_10] at h1
    ext j; fin_cases j
    simp only [Fin.zero_eta]
    linarith
  convex_component i := by
    fin_cases i
    · dsimp only
      have hconv1 : ConvexOn ℝ Set.univ ceG1 := by
        refine convexOn_of_deriv2_nonneg convex_univ
          (Differentiable.continuous fun x ↦ (hasDerivAt_ceG1 x).differentiableAt).continuousOn
          (fun x _ ↦ ((hasDerivAt_ceG1 x).differentiableAt).differentiableWithinAt)
          ?_ ?_
        · have hderiv_eq : deriv ceG1 = ceG1' := funext fun x ↦ (hasDerivAt_ceG1 x).deriv
          rw [hderiv_eq]
          exact fun x _ ↦ ((hasDerivAt_ceG1' x).differentiableAt).differentiableWithinAt
        · intro x _
          have hderiv_eq : deriv ceG1 = ceG1' := funext fun x ↦ (hasDerivAt_ceG1 x).deriv
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
            hderiv_eq, (hasDerivAt_ceG1' x).deriv]
          exact abs_nonneg x
      exact hconv1.comp_linearMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).toLinearMap
    · dsimp only
      have hconv2 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ -t - 1) := by
        have hlin : ConvexOn ℝ Set.univ (fun t : ℝ ↦ -t) :=
          (-LinearMap.id (R := ℝ) (M := ℝ)).convexOn convex_univ
        exact hlin.add_const (-1)
      exact hconv2.comp_linearMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).toLinearMap
  isCompact_feasible := by
    have hsub : {x : Fin 1 → ℝ | ∀ i, ceMap x i ≤ 0} ⊆ Set.Icc (fun _ ↦ -1) (fun _ ↦ 2) := by
      intro x hx
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · fin_cases j
        have h1 := hx 1
        simp only [ceMap, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.zero_eta] at h1 ⊢
        linarith
      · fin_cases j
        have h0 := hx 0
        simp only [ceMap, Matrix.cons_val_zero, ceG1, Fin.zero_eta] at h0 ⊢
        have habs : 0 ≤ |x 0| ^ 3 / 6 := by positivity
        linarith
    have hclosed : IsClosed {x : Fin 1 → ℝ | ∀ i, ceMap x i ≤ 0} := by
      have heq : {x : Fin 1 → ℝ | ∀ i, ceMap x i ≤ 0} =
          ⋂ i : Fin 2, {x : Fin 1 → ℝ | ceMap x i ≤ 0} := by
        ext x; simp
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
      fin_cases i
      · dsimp only
        have hcont1 : Continuous ceG1 :=
          Differentiable.continuous fun t ↦ (hasDerivAt_ceG1 t).differentiableAt
        exact hcont1.comp (continuous_apply 0)
      · dsimp only
        exact ((continuous_apply 0).neg).sub continuous_const
    exact isCompact_Icc.of_isClosed_subset hclosed hsub
  nonempty_strictInterior := ⟨0, fun i ↦ by fin_cases i <;> norm_num [ceMap, ceG1]⟩

private lemma not_differentiableAt_deriv_ceSystem :
    ¬ DifferentiableAt ℝ (deriv (fun μ ↦ primalPath ceSystem ![-1] μ 0)) 2 := by
  let x : ℝ → ℝ := fun μ ↦ primalPath ceSystem ![-1] μ 0
  have hx_cd1 : ContDiffOn ℝ 1 x (Set.Ioi 0) :=
    (contDiffOn_pi.mp (contDiffOn_primalPath ceSystem ![-1] le_rfl ceSystem.contDiff_G)) 0
  have hx2 : x 2 = 0 := by
    have hkkt2 : kktSystem ceSystem.G ![-1] 2 0 ![2, 1] ![1, 2] := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext j; fin_cases j
        dsimp only
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
        change ∑ i : Fin 2, jac ceMap 0 i 0 * ![1, 2] i = ![-1] 0
        rw [Fin.sum_univ_two, jac_ceMap_00 0, jac_ceMap_10 0]
        norm_num [ceG1']
      · ext i; fin_cases i
        · simp [ceSystem, ceMap, ceG1]
        · simp [ceSystem, ceMap]
      · intro i; fin_cases i <;> norm_num
      · intro i; fin_cases i <;> norm_num
      · intro i; fin_cases i <;> norm_num
    exact congr_fun (eq_paths_of_kktSystem ceSystem ![-1] (by norm_num) hkkt2).1.symm 0
  have hkkt_rel : ∀ μ > 0,
      μ * (ceG1' (x μ) / (-ceG1 (x μ)) - 1 / (x μ + 1)) = -1 ∧
        0 < -ceG1 (x μ) ∧ 0 < x μ + 1 := by
    intro μ hμ
    have hk := kktSystem_paths ceSystem ![-1] hμ
    have hs0 : slackPath ceSystem ![-1] μ 0 = -ceG1 (x μ) := by
      have := congr_fun hk.2.1 0
      change ceG1 (x μ) + slackPath ceSystem ![-1] μ 0 = 0 at this
      linarith
    have hs1 : slackPath ceSystem ![-1] μ 1 = x μ + 1 := by
      have := congr_fun hk.2.1 1
      change (-x μ - 1) + slackPath ceSystem ![-1] μ 1 = 0 at this
      linarith
    have hs0_pos : 0 < -ceG1 (x μ) := by rw [← hs0]; exact hk.2.2.2.1 0
    have hs1_pos : 0 < x μ + 1 := by rw [← hs1]; exact hk.2.2.2.1 1
    have hy0 : dualPath ceSystem ![-1] μ 0 = μ / (-ceG1 (x μ)) := by
      rw [← hs0]
      exact eq_div_of_mul_eq (hk.2.2.2.1 0).ne' ((mul_comm _ _).trans (hk.2.2.1 0))
    have hy1 : dualPath ceSystem ![-1] μ 1 = μ / (x μ + 1) := by
      rw [← hs1]
      exact eq_div_of_mul_eq (hk.2.2.2.1 1).ne' ((mul_comm _ _).trans (hk.2.2.1 1))
    have hstat0 := congr_fun hk.1 0
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Matrix.cons_val_zero] at hstat0
    change ∑ i : Fin 2, jac ceMap (primalPath ceSystem ![-1] μ) i 0 *
      dualPath ceSystem ![-1] μ i = -1 at hstat0
    rw [Fin.sum_univ_two, jac_ceMap_00 _, jac_ceMap_10 _, hy0, hy1] at hstat0
    refine ⟨?_, hs0_pos, hs1_pos⟩
    have hlin : ceG1' (x μ) * (μ / -ceG1 (x μ)) + -1 * (μ / (x μ + 1)) = -1 := hstat0
    linarith [show μ * (ceG1' (x μ) / -ceG1 (x μ) - 1 / (x μ + 1)) =
      ceG1' (x μ) * (μ / -ceG1 (x μ)) + -1 * (μ / (x μ + 1)) by ring]
  let B : ℝ → ℝ := fun μ ↦
    μ * ((|x μ| * (-ceG1 (x μ)) + (ceG1' (x μ)) ^ 2) / (-ceG1 (x μ)) ^ 2 + 1 / (x μ + 1) ^ 2)
  have hB_pos : ∀ μ > 0, 0 < B μ := fun μ hμ ↦ by
    obtain ⟨_, hs0, hs1⟩ := hkkt_rel μ hμ
    have h1 : 0 ≤ |x μ| * (-ceG1 (x μ)) := mul_nonneg (abs_nonneg _) hs0.le
    have h2 : 0 < (ceG1' (x μ)) ^ 2 := sq_pos_of_pos (by
      dsimp [ceG1']
      have : -1 < x μ * |x μ| := by
        by_cases hx : 0 ≤ x μ
        · have : 0 ≤ x μ * |x μ| := by positivity
          linarith
        · push Not at hx
          rw [abs_of_neg hx]
          nlinarith
      linarith)
    have h3 : 0 < (-ceG1 (x μ)) ^ 2 := sq_pos_of_pos hs0
    have h4 : 0 < (x μ + 1) ^ 2 := sq_pos_of_pos hs1
    dsimp [B]
    positivity
  have hderiv_x : ∀ μ > 0, deriv x μ = 1 / (μ * B μ) := fun μ hμ ↦ by
    have hxd : HasDerivAt x (deriv x μ) μ :=
      ((hx_cd1.contDiffAt (Ioi_mem_nhds hμ)).differentiableAt one_ne_zero).hasDerivAt
    obtain ⟨heq_μ, hs0, hs1⟩ := hkkt_rel μ hμ
    have hnum_d : HasDerivAt (fun t ↦ ceG1' (x t)) (|x μ| * deriv x μ) μ :=
      (hasDerivAt_ceG1' (x μ)).comp μ hxd
    have hden0_d : HasDerivAt (fun t ↦ -ceG1 (x t)) (-ceG1' (x μ) * deriv x μ) μ :=
      (((hasDerivAt_ceG1 (x μ)).comp μ hxd).neg).congr_deriv (by ring)
    have hden1_d : HasDerivAt (fun t ↦ x t + 1) (deriv x μ) μ := hxd.add_const 1
    have hq0_d : HasDerivAt (fun t ↦ ceG1' (x t) / (-ceG1 (x t)))
        ((|x μ| * deriv x μ * (-ceG1 (x μ)) - ceG1' (x μ) * (-ceG1' (x μ) * deriv x μ)) /
          (-ceG1 (x μ)) ^ 2) μ :=
      hnum_d.div hden0_d hs0.ne'
    have hq1_d : HasDerivAt (fun t ↦ 1 / (x t + 1))
        ((0 * (x μ + 1) - 1 * deriv x μ) / (x μ + 1) ^ 2) μ :=
      (hasDerivAt_const μ (1 : ℝ)).div hden1_d hs1.ne'
    have hprod_d := (hasDerivAt_id μ).mul (hq0_d.sub hq1_d)
    have hconst_d :
        HasDerivAt (fun t : ℝ ↦ t * (ceG1' (x t) / (-ceG1 (x t)) - 1 / (x t + 1))) 0 μ := by
      have hev : (fun t : ℝ ↦ t * (ceG1' (x t) / (-ceG1 (x t)) - 1 / (x t + 1))) =ᶠ[𝓝 μ]
          fun _ ↦ -1 := by
        filter_upwards [Ioi_mem_nhds hμ] with t ht
        exact (hkkt_rel t ht).1
      exact (hasDerivAt_const μ (-1 : ℝ)).congr_of_eventuallyEq hev
    have h0 := hprod_d.unique hconst_d
    simp only [id_eq, one_mul, zero_mul, zero_sub, Pi.sub_apply] at h0
    have hq_val : ceG1' (x μ) / (-ceG1 (x μ)) - 1 / (x μ + 1) = -1 / μ := by
      have := heq_μ; field_simp [hμ.ne'] at this ⊢; linarith
    rw [hq_val] at h0
    have halg : -1 / μ + μ * (((|x μ| * deriv x μ * (-ceG1 (x μ)) -
        ceG1' (x μ) * (-ceG1' (x μ) * deriv x μ)) / (-ceG1 (x μ)) ^ 2) -
        -deriv x μ / (x μ + 1) ^ 2) = -1 / μ + B μ * deriv x μ := by
      dsimp [B]; ring
    rw [halg] at h0
    have hB_ne : B μ ≠ 0 := (hB_pos μ hμ).ne'
    field_simp [hμ.ne', hB_ne] at h0 ⊢
    linarith
  have hdx2 : deriv x 2 = 1 / 5 := by
    rw [hderiv_x 2 (by norm_num)]
    have hB2 : B 2 = 5 / 2 := by
      dsimp [B]; rw [hx2]; norm_num [ceG1, ceG1']
    rw [hB2]; norm_num
  intro hdiff2
  have habs_x_diff : DifferentiableAt ℝ (fun μ ↦ |x μ|) 2 := by
    let rhs : ℝ → ℝ := fun μ ↦
      ((-ceG1 (x μ)) ^ 2 * (1 / (μ ^ 2 * deriv x μ) - 1 / (x μ + 1) ^ 2) -
        (ceG1' (x μ)) ^ 2) / (-ceG1 (x μ))
    have hev_abs : (fun μ ↦ |x μ|) =ᶠ[𝓝 (2 : ℝ)] rhs := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with μ hμ
      obtain ⟨_, hs0, hs1⟩ := hkkt_rel μ hμ
      have hdx := hderiv_x μ hμ
      have hB_ne : B μ ≠ 0 := (hB_pos μ hμ).ne'
      have hdx_ne : deriv x μ ≠ 0 := by
        rw [hdx]; exact one_div_ne_zero (mul_ne_zero hμ.ne' hB_ne)
      have hstep1 : (|x μ| * (-ceG1 (x μ)) + (ceG1' (x μ)) ^ 2) / (-ceG1 (x μ)) ^ 2 +
          1 / (x μ + 1) ^ 2 = 1 / (μ ^ 2 * deriv x μ) := by
        have h1 : deriv x μ * (μ * B μ) = 1 := by
          rw [hdx, one_div_mul_cancel (mul_ne_zero hμ.ne' hB_ne)]
        dsimp [B] at h1
        rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hμ.ne') hdx_ne)]
        linarith
      have hstep2 : (|x μ| * (-ceG1 (x μ)) + (ceG1' (x μ)) ^ 2) / (-ceG1 (x μ)) ^ 2 =
          1 / (μ ^ 2 * deriv x μ) - 1 / (x μ + 1) ^ 2 := by linarith
      have hstep3 : |x μ| * (-ceG1 (x μ)) + (ceG1' (x μ)) ^ 2 =
          (-ceG1 (x μ)) ^ 2 * (1 / (μ ^ 2 * deriv x μ) - 1 / (x μ + 1) ^ 2) := by
        rw [div_eq_iff (sq_pos_of_pos hs0).ne'] at hstep2
        linarith
      dsimp [rhs]
      rw [eq_div_iff hs0.ne']
      linarith
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev_abs
    have hx_d2 : DifferentiableAt ℝ x 2 :=
      (hx_cd1.contDiffAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))).differentiableAt
        one_ne_zero
    have hce1_d2 : DifferentiableAt ℝ (fun μ ↦ -ceG1 (x μ)) 2 :=
      ((hasDerivAt_ceG1 (x 2)).differentiableAt.comp 2 hx_d2).neg
    have hce1'_d2 : DifferentiableAt ℝ (fun μ ↦ ceG1' (x μ)) 2 :=
      (hasDerivAt_ceG1' (x 2)).differentiableAt.comp 2 hx_d2
    have hden_ne : (2 : ℝ) ^ 2 * deriv x 2 ≠ 0 := by rw [hdx2]; norm_num
    have hs1_ne : x 2 + 1 ≠ 0 := by rw [hx2]; norm_num
    have hs0_ne : -ceG1 (x 2) ≠ 0 := by rw [hx2]; norm_num [ceG1]
    exact (((hce1_d2.pow 2).mul
        (((differentiableAt_const (1 : ℝ)).div
          ((differentiableAt_id.pow 2).mul hdiff2) hden_ne).sub
          ((differentiableAt_const (1 : ℝ)).div
            ((hx_d2.add_const 1).pow 2) (pow_ne_zero 2 hs1_ne)))).sub
        (hce1'_d2.pow 2)).div
      hce1_d2 hs0_ne
  have hx_d2 : DifferentiableAt ℝ x 2 :=
    ((hx_cd1.contDiffAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))).differentiableAt one_ne_zero)
  have hpos_r : ∀ᶠ μ in 𝓝[>] (2 : ℝ), 0 < x μ := by
    have hslope : Tendsto (fun μ : ℝ ↦ (x μ - x 2) / (μ - 2)) (𝓝[>] 2) (𝓝 (1 / 5)) := by
      rw [← hdx2]
      have hs := hx_d2.hasDerivAt.hasDerivWithinAt (s := Set.Ioi (2 : ℝ))
      have hdiff_set : Set.Ioi (2 : ℝ) \ {2} = Set.Ioi 2 := by ext t; simp
      rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set] at hs
      exact hs.congr fun μ ↦ slope_def_field x 2 μ
    filter_upwards [hslope.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)),
      self_mem_nhdsWithin] with μ h1 h2
    have hμ2 : 0 < μ - 2 := sub_pos.mpr h2
    rw [hx2, sub_zero, div_pos_iff_of_pos_right hμ2] at h1
    exact h1
  have hneg_l : ∀ᶠ μ in 𝓝[<] (2 : ℝ), x μ < 0 := by
    have hslope : Tendsto (fun μ : ℝ ↦ (x μ - x 2) / (μ - 2)) (𝓝[<] 2) (𝓝 (1 / 5)) := by
      rw [← hdx2]
      have hs := hx_d2.hasDerivAt.hasDerivWithinAt (s := Set.Iio (2 : ℝ))
      have hdiff_set : Set.Iio (2 : ℝ) \ {2} = Set.Iio 2 := by ext t; simp
      rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set] at hs
      exact hs.congr fun μ ↦ slope_def_field x 2 μ
    filter_upwards [hslope.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)),
      self_mem_nhdsWithin] with μ h1 h2
    have hμ2 : μ - 2 < 0 := sub_neg.mpr h2
    rw [hx2, sub_zero] at h1
    by_contra hnonneg
    push Not at hnonneg
    have : x μ / (μ - 2) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnonneg hμ2.le
    linarith
  have hd_r : HasDerivWithinAt (fun μ ↦ |x μ|) (1 / 5) (Set.Ioi 2) 2 := by
    have hev : (fun μ ↦ |x μ|) =ᶠ[𝓝[>] (2 : ℝ)] x := hpos_r.mono fun μ hμ ↦ abs_of_pos hμ
    rw [← hdx2]
    exact (hx_d2.hasDerivAt.hasDerivWithinAt).congr_of_eventuallyEq hev (by rw [hx2, abs_zero])
  have hd_l : HasDerivWithinAt (fun μ ↦ |x μ|) (-1 / 5) (Set.Iio 2) 2 := by
    have hev : (fun μ ↦ |x μ|) =ᶠ[𝓝[<] (2 : ℝ)] fun μ ↦ -x μ :=
      hneg_l.mono fun μ hμ ↦ abs_of_neg hμ
    have hneg_d : HasDerivAt (fun μ ↦ -x μ) (-1 / 5) 2 := by
      convert hx_d2.hasDerivAt.neg using 1
      rw [hdx2]; ring
    exact (hneg_d.hasDerivWithinAt).congr_of_eventuallyEq hev (by simp [hx2])
  have heq_r : deriv (fun μ ↦ |x μ|) 2 = 1 / 5 :=
    ContinuousLinearMap.toSpanSingleton_inj.mp
      ((uniqueDiffWithinAt_Ioi 2).eq (habs_x_diff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 2))
        hd_r)
  have heq_l : deriv (fun μ ↦ |x μ|) 2 = -1 / 5 :=
    ContinuousLinearMap.toSpanSingleton_inj.mp
      ((uniqueDiffWithinAt_Iio 2).eq (habs_x_diff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 2))
        hd_l)
  linarith

/-- **Counterexample to Theorem 2**: There exists a system
`S : SmoothConvexSystem 2 1` satisfying every standing assumption of Section 2 ($G \in C^2$, full
column rank everywhere, convex components, compact feasible set, nonempty strict interior) and
`c : Fin 1 → ℝ` such that the unique primal central path `μ ↦ primalPath S c μ 0` is $C^1$ on
`(0, ∞)` (`ContDiffOn ℝ 1`) yet fails to be twice differentiable at `μ = 2`. -/
theorem exists_c2_system_not_twice_differentiable_primalPath :
    ∃ (S : SmoothConvexSystem 2 1) (c : Fin 1 → ℝ),
      ContDiffOn ℝ 1 (fun μ ↦ primalPath S c μ 0) (Set.Ioi 0) ∧
      ¬ DifferentiableAt ℝ (deriv (fun μ ↦ primalPath S c μ 0)) 2 :=
  ⟨ceSystem, ![-1],
    (contDiffOn_pi.mp (contDiffOn_primalPath ceSystem ![-1] le_rfl ceSystem.contDiff_G)) 0,
    not_differentiableAt_deriv_ceSystem⟩

/-- Direct refutation of the unconditioned $C^2$ regularity claim in Theorem 2
(lines 353–357) for `primalPath`: there exist a standing-assumption
system `S : SmoothConvexSystem 2 1` ($G \in C^2$) and objective `c : Fin 1 → ℝ` whose primal
central path `primalPath S c` is $C^1$ on `(0, ∞)` (`ContDiffOn ℝ 1`) yet fails to be $C^2$ on
`(0, ∞)` (`¬ ContDiffOn ℝ 2`). -/
theorem exists_c2_system_not_contDiffOn_two_primalPath :
    ∃ (S : SmoothConvexSystem 2 1) (c : Fin 1 → ℝ),
      ContDiffOn ℝ 1 (primalPath S c) (Set.Ioi 0) ∧
      ¬ ContDiffOn ℝ 2 (primalPath S c) (Set.Ioi 0) := by
  refine ⟨ceSystem, ![-1], contDiffOn_primalPath ceSystem ![-1] le_rfl ceSystem.contDiff_G, ?_⟩
  intro hcd2
  have h0 : ContDiffAt ℝ 2 (fun μ ↦ primalPath ceSystem ![-1] μ 0) 2 :=
    ((contDiffOn_pi.mp hcd2) 0).contDiffAt (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun μ ↦ primalPath ceSystem ![-1] μ 0)) 2 :=
    (h0.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  exact not_differentiableAt_deriv_ceSystem (hfd.clm_apply (differentiableAt_const (1 : ℝ)))

end SmoothnessCounterexample

end Papers.arxiv_2510_01933
