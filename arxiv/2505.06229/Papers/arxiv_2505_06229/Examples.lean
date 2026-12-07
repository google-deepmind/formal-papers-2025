module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, M. Mursaleen,
   "Neural Network Operator-Based Fractal Approximation: Smoothness Preservation and Convergence
   Analysis", arXiv:2505.06229 (v2), https://arxiv.org/abs/2505.06229. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2505_06229.NeuralFractalApprox
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Examples for Neural Network $\alpha$-Fractal Approximation

Formalization of the three numerical examples added in Bhat, Khan, and Mursaleen
(`arXiv:2505.06229v2`, `AA_AK_MI_Fractal_2026.tex`):

1. **Example 3.1 (lines 390–459)**: The quintic sigmoidal activation function
   `Papers.arxiv_2505_06229.quinticSigmoidal` (Eq. (23)) in $\mathcal{A}(1/2)$, the
   10-node partition `Papers.arxiv_2505_06229.example31Partition` of $[0, 1]$, the target
   function $f(x) = 2\sin(2x)$ (`Papers.arxiv_2505_06229.example31Target`), and uniform
   convergence corollaries via Theorem 3.1 ($|\alpha|_\infty \to 0$) and
   Theorem 3.2 ($n \to \infty$, including $\alpha = 2/5$ as in Fig. 2).
2. **Example 3.2 (lines 462–497)**: The Weierstrass cosine series
   `Papers.arxiv_2505_06229.weierstrassFun`, termwise summability
   (`Papers.arxiv_2505_06229.summable_weierstrassTerm`), continuity via the Weierstrass M-test
   (`Papers.arxiv_2505_06229.continuous_weierstrassFun`), verification of
   $1 + \frac{3}{2}\pi < \frac{1}{2} \cdot 13$ (`example3_2_param_cond`), and uniform convergence
   on $[0, 1]$ (`Papers.arxiv_2505_06229.tendsto_example3_2_atTop`) for
   `Papers.arxiv_2505_06229.example32Target`
   ($g(x) = \sum_{\eta=0}^\infty 2^{-\eta}\cos(13^\eta \pi x)$).
3. **Example 5.1 (lines 669–698)**: Double-sequence uniform convergence of the
   discrete neural network $\alpha$-fractal approximation $f_{n, N}^\alpha$ of $2\sin(2x)$ on
   uniform partitions of $[0, 1]$ with `quinticSigmoidal`
   (`Papers.arxiv_2505_06229.tendsto_example5_1_atTop`), instantiating Theorem 5.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06229

open Dynamics Filter Set
open scoped Topology

section QuinticSigmoidal

private noncomputable def quinticPoly (x : ℝ) : ℝ :=
  10 * (x + 1 / 2) ^ 3 - 15 * (x + 1 / 2) ^ 4 + 6 * (x + 1 / 2) ^ 5

private lemma quinticPoly_neg_half : quinticPoly (-(1 / 2)) = 0 := by
  norm_num [quinticPoly]

private lemma quinticPoly_half : quinticPoly (1 / 2) = 1 := by
  norm_num [quinticPoly]

private lemma hasDerivAt_quinticPoly (x : ℝ) :
    HasDerivAt quinticPoly (30 * (x + 1 / 2) ^ 2 * (1 / 2 - x) ^ 2) x := by
  have hx : HasDerivAt (fun t : ℝ ↦ t + 1 / 2) 1 x := (hasDerivAt_id x).add_const (1 / 2)
  have h3 : HasDerivAt (fun t : ℝ ↦ 10 * (t + 1 / 2) ^ 3)
      (10 * (3 * (x + 1 / 2) ^ 2 * 1)) x := (hx.pow 3).const_mul 10
  have h4 : HasDerivAt (fun t : ℝ ↦ 15 * (t + 1 / 2) ^ 4)
      (15 * (4 * (x + 1 / 2) ^ 3 * 1)) x := (hx.pow 4).const_mul 15
  have h5 : HasDerivAt (fun t : ℝ ↦ 6 * (t + 1 / 2) ^ 5)
      (6 * (5 * (x + 1 / 2) ^ 4 * 1)) x := (hx.pow 5).const_mul 6
  have hsum : HasDerivAt quinticPoly
      (10 * (3 * (x + 1 / 2) ^ 2 * 1) - 15 * (4 * (x + 1 / 2) ^ 3 * 1) +
        6 * (5 * (x + 1 / 2) ^ 4 * 1)) x :=
    (h3.sub h4).add h5
  refine hsum.congr_deriv ?_
  ring

private lemma monotone_quinticPoly : Monotone quinticPoly := by
  refine monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_quinticPoly x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_quinticPoly x).deriv]
  positivity

/-- Quintic $C^2$ smoothstep sigmoidal activation function supported on $[-1/2, 1/2]$, equal to
$10(x + 1/2)^3 - 15(x + 1/2)^4 + 6(x + 1/2)^5$ on $[-1/2, 1/2]$. -/
noncomputable def quinticSigmoidal (x : ℝ) : ℝ :=
  if x ≤ -(1 / 2) then 0
  else if (1 / 2 : ℝ) ≤ x then 1
  else 10 * (x + 1 / 2) ^ 3 - 15 * (x + 1 / 2) ^ 4 + 6 * (x + 1 / 2) ^ 5

/-- Definitional equation for `quinticSigmoidal`. -/
lemma quinticSigmoidal_def :
    quinticSigmoidal = fun x : ℝ ↦
      if x ≤ -(1 / 2) then 0
      else if (1 / 2 : ℝ) ≤ x then 1
      else 10 * (x + 1 / 2) ^ 3 - 15 * (x + 1 / 2) ^ 4 + 6 * (x + 1 / 2) ^ 5 := by
  rfl

/-- Pointwise evaluation of `quinticSigmoidal`. -/
@[grind =] theorem quinticSigmoidal_apply (x : ℝ) :
    quinticSigmoidal x =
      if x ≤ -(1 / 2) then 0
      else if (1 / 2 : ℝ) ≤ x then 1
      else 10 * (x + 1 / 2) ^ 3 - 15 * (x + 1 / 2) ^ 4 + 6 * (x + 1 / 2) ^ 5 := by
  rfl

/-- Left saturation of `quinticSigmoidal` for $x \le -1/2$. -/
theorem quinticSigmoidal_of_le_neg_half {x : ℝ} (hx : x ≤ -(1 / 2)) :
    quinticSigmoidal x = 0 := by
  rw [quinticSigmoidal_apply]
  split_ifs
  rfl

/-- Right saturation of `quinticSigmoidal` for $1/2 \le x$. -/
theorem quinticSigmoidal_of_half_le {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    quinticSigmoidal x = 1 := by
  rw [quinticSigmoidal_apply]
  split_ifs
  · linarith
  · rfl

/-- Polynomial expression for `quinticSigmoidal` on $[-1/2, 1/2]$. -/
theorem quinticSigmoidal_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
    quinticSigmoidal x =
      10 * (x + 1 / 2) ^ 3 - 15 * (x + 1 / 2) ^ 4 + 6 * (x + 1 / 2) ^ 5 := by
  rw [quinticSigmoidal_apply]
  split_ifs with hlo hhi
  · have : x = -(1 / 2) := le_antisymm hlo hx.1
    subst this
    norm_num
  · have : x = 1 / 2 := le_antisymm hx.2 hhi
    subst this
    norm_num
  · rfl

private lemma quinticSigmoidal_eq_quinticPoly_clamp (x : ℝ) :
    quinticSigmoidal x = quinticPoly (min (max x (-(1 / 2))) (1 / 2)) := by
  by_cases hlo : x ≤ -(1 / 2)
  · have hclamp : min (max x (-(1 / 2))) (1 / 2) = -(1 / 2) := by
      rw [max_eq_right hlo, min_eq_left (by norm_num)]
    rw [quinticSigmoidal_of_le_neg_half hlo, hclamp, quinticPoly_neg_half]
  · by_cases hhi : (1 / 2 : ℝ) ≤ x
    · have hclamp : min (max x (-(1 / 2))) (1 / 2) = 1 / 2 := by
        rw [max_eq_left (by linarith), min_eq_right hhi]
      rw [quinticSigmoidal_of_half_le hhi, hclamp, quinticPoly_half]
    · have hx_mem : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) :=
        ⟨(lt_of_not_ge hlo).le, (lt_of_not_ge hhi).le⟩
      have hclamp : min (max x (-(1 / 2))) (1 / 2) = x := by
        rw [max_eq_left hx_mem.1, min_eq_left hx_mem.2]
      rw [quinticSigmoidal_of_mem_Icc hx_mem, hclamp, quinticPoly]

/-- Global continuity of `quinticSigmoidal` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_quinticSigmoidal : Continuous quinticSigmoidal := by
  have h_eq : quinticSigmoidal =
      fun x : ℝ ↦ quinticPoly (min (max x (-(1 / 2))) (1 / 2)) :=
    funext quinticSigmoidal_eq_quinticPoly_clamp
  rw [h_eq]
  unfold quinticPoly
  fun_prop

/-- Monotonicity of `quinticSigmoidal` on $\mathbb{R}$. -/
theorem monotone_quinticSigmoidal : Monotone quinticSigmoidal := by
  intro x y hxy
  rw [quinticSigmoidal_eq_quinticPoly_clamp, quinticSigmoidal_eq_quinticPoly_clamp]
  exact monotone_quinticPoly
    ((monotone_id.max monotone_const).min monotone_const hxy)

/-- Membership of `quinticSigmoidal` in the Qian–Yu sigmoidal class $\mathcal{A}(1/2)$. -/
theorem inSigmoidalClass_quinticSigmoidal : InSigmoidalClass (1 / 2) quinticSigmoidal :=
  ⟨by norm_num, monotone_quinticSigmoidal,
    fun _ hx ↦ quinticSigmoidal_of_half_le hx,
    fun _ hx ↦ quinticSigmoidal_of_le_neg_half hx⟩

end QuinticSigmoidal

section Example3_1

/-- Ten-point partition $\Delta = [0, 0.11, 0.24, 0.35, 0.46, 0.57, 0.69, 0.79, 0.9, 1.0]$ of
$[0, 1]$. -/
noncomputable def example31Partition : Fin 10 → ℝ :=
  ![0, 11 / 100, 24 / 100, 35 / 100, 46 / 100, 57 / 100, 69 / 100, 79 / 100, 9 / 10, 1]

/-- Definitional equation for `example31Partition`. -/
lemma example3_1Partition_def :
    example31Partition =
      ![0, 11 / 100, 24 / 100, 35 / 100, 46 / 100, 57 / 100, 69 / 100, 79 / 100, 9 / 10, 1] := by
  rfl

/-- Initial node of `example31Partition`. -/
theorem example3_1Partition_zero : example31Partition 0 = 0 := by
  rfl

/-- Terminal node of `example31Partition`. -/
theorem example3_1Partition_last : example31Partition (Fin.last 9) = 1 := by
  rfl

/-- Interval $[p_0, p_9]$ determined by `example31Partition` equals $[0, 1]$. -/
theorem Icc_example3_1Partition :
    Set.Icc (example31Partition 0) (example31Partition (Fin.last 9)) = Set.Icc (0 : ℝ) 1 := by
  rw [example3_1Partition_zero, example3_1Partition_last]

/-- Strict monotonicity of `example31Partition`. -/
theorem strictMono_example3_1Partition : StrictMono example31Partition := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [example31Partition]

/-- Continuous target function $f(x) = 2 \sin(2 x)$ on $[0, 1]$. -/
noncomputable def example31Target : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ 2 * Real.sin (2 * x.1), by fun_prop⟩

/-- Definitional equation for `example31Target`. -/
lemma example3_1Target_def :
    ⇑example31Target = fun x : Set.Icc (0 : ℝ) 1 ↦ 2 * Real.sin (2 * x.1) := by
  rfl

/-- Pointwise evaluation of `example31Target`. -/
@[simp, grind =] theorem example3_1Target_apply (x : Set.Icc (0 : ℝ) 1) :
    example31Target x = 2 * Real.sin (2 * x.1) := by
  rfl

/-- Canonical continuous embedding from the partition interval of `example31Partition` to
$[0, 1]$. -/
noncomputable def example31Domain :
    C(Set.Icc (example31Partition 0) (example31Partition (Fin.last 9)), Set.Icc (0 : ℝ) 1) :=
  ⟨fun x ↦ ⟨x.1, by rw [← Icc_example3_1Partition]; exact x.2⟩,
    continuous_subtype_val.subtype_mk fun x ↦ by rw [← Icc_example3_1Partition]; exact x.2⟩

/-- Definitional equation for the coercion of `example31Domain`. -/
lemma example3_1Domain_def :
    (fun x ↦ (example31Domain x : ℝ)) = Subtype.val := by
  rfl

/-- Pointwise coercion of `example31Domain`. -/
@[grind =] theorem example3_1Domain_apply
    (x : Set.Icc (example31Partition 0) (example31Partition (Fin.last 9))) :
    (example31Domain x : ℝ) = x.1 := by
  rfl

/-- Uniform convergence of the neural network $\alpha$-fractal approximants of $2 \sin(2 x)$ on
`example31Partition` with `quinticSigmoidal` as $|\alpha|_\infty \to 0$. -/
theorem tendsto_example3_1_of_maxScale_tendsto_zero {ι : Type*} {l : Filter ι}
    {α : ι → Fin 9 → ℝ} (hα : ∀ k, IsRBVerticallyContractive (α k))
    {n : ℕ} (hn : 0 < n)
    (htend : Tendsto (fun k ↦ (rbMaxScale (α k) : ℝ)) l (𝓝 0)) :
    Tendsto
      (fun k ↦ nnAlphaFractalMap inSigmoidalClass_quinticSigmoidal
        continuous_quinticSigmoidal strictMono_example3_1Partition (hα k) hn
        (example31Target.comp example31Domain))
      l (𝓝 (example31Target.comp example31Domain)) :=
  tendsto_nnAlphaFractalMap_of_maxScale_tendsto_zero inSigmoidalClass_quinticSigmoidal
    continuous_quinticSigmoidal strictMono_example3_1Partition hα hn
    (example31Target.comp example31Domain) htend

/-- Pointwise uniform convergence `TendstoUniformlyOn` of `nnAlphaFractalFun` for
$f(x) = 2 \sin(2 x)$ on $[0, 1]$ with `example31Partition` and `quinticSigmoidal` as
$|\alpha|_\infty \to 0$. -/
theorem tendstoUniformlyOn_example3_1_of_maxScale_tendsto_zero {ι : Type*} {l : Filter ι}
    {α : ι → Fin 9 → ℝ} (hα : ∀ k, IsRBVerticallyContractive (α k))
    {n : ℕ} (hn : 0 < n)
    (htend : Tendsto (fun k ↦ (rbMaxScale (α k) : ℝ)) l (𝓝 0)) :
    TendstoUniformlyOn
      (fun k ↦ nnAlphaFractalFun inSigmoidalClass_quinticSigmoidal
        continuous_quinticSigmoidal strictMono_example3_1Partition (hα k) hn
        (by fun_prop : ContinuousOn (fun x : ℝ ↦ 2 * Real.sin (2 * x))
          (Set.Icc (example31Partition 0) (example31Partition (Fin.last 9)))))
      (fun x ↦ 2 * Real.sin (2 * x)) l (Set.Icc (0 : ℝ) 1) := by
  simpa only [Icc_example3_1Partition] using
    tendstoUniformlyOn_nnAlphaFractalFun_of_maxScale_tendsto_zero
      inSigmoidalClass_quinticSigmoidal continuous_quinticSigmoidal
      strictMono_example3_1Partition hα hn _ htend

/-- Uniform convergence of the neural network $\alpha$-fractal approximants of $2 \sin(2 x)$ on
`example31Partition` with `quinticSigmoidal` as $n \to \infty$ for any contractive scaling
vector $\alpha$. -/
theorem tendsto_example3_1_atTop {α : Fin 9 → ℝ} (hα : IsRBVerticallyContractive α) :
    Tendsto
      (fun n : ℕ ↦ nnAlphaFractalMap inSigmoidalClass_quinticSigmoidal
        continuous_quinticSigmoidal strictMono_example3_1Partition hα (Nat.succ_pos n)
        (example31Target.comp example31Domain))
      atTop (𝓝 (example31Target.comp example31Domain)) :=
  tendsto_nnAlphaFractalMap inSigmoidalClass_quinticSigmoidal
    continuous_quinticSigmoidal strictMono_example3_1Partition hα
    (example31Target.comp example31Domain)

/-- Constant vertical scaling vectors with $|c| < 1$ are vertically contractive. -/
theorem isRBVerticallyContractive_const {N : ℕ} {c : ℝ} (hc : |c| < 1) :
    IsRBVerticallyContractive (fun _ : Fin N ↦ c) := fun _ ↦ hc

/-- Concrete fixed-scale witness $\alpha \equiv 2/5$ ($0.4$) for uniform convergence of the
neural network $\alpha$-fractal approximants of $2 \sin(2 x)$ as $n \to \infty$. -/
theorem tendsto_example3_1_atTop_two_fifths :
    Tendsto
      (fun n : ℕ ↦ nnAlphaFractalMap inSigmoidalClass_quinticSigmoidal
        continuous_quinticSigmoidal strictMono_example3_1Partition
        (isRBVerticallyContractive_const (N := 9) (c := 2 / 5) (by norm_num))
        (Nat.succ_pos n) (example31Target.comp example31Domain))
      atTop (𝓝 (example31Target.comp example31Domain)) :=
  tendsto_example3_1_atTop _

end Example3_1

section Example3_2

/-- Weierstrass cosine series $g(x) = \sum_{\eta=0}^\infty \gamma^\eta \cos(\beta^\eta \pi x)$. -/
noncomputable def weierstrassFun (γ β x : ℝ) : ℝ :=
  ∑' η : ℕ, γ ^ η * Real.cos (β ^ η * Real.pi * x)

/-- Definitional equation for `weierstrassFun`. -/
lemma weierstrassFun_def (γ β : ℝ) :
    weierstrassFun γ β = fun x ↦ ∑' η : ℕ, γ ^ η * Real.cos (β ^ η * Real.pi * x) := by
  rfl

/-- Pointwise evaluation of `weierstrassFun`. -/
@[simp, grind =] theorem weierstrassFun_apply (γ β x : ℝ) :
    weierstrassFun γ β x = ∑' η : ℕ, γ ^ η * Real.cos (β ^ η * Real.pi * x) := by
  rfl

/-- Termwise summability of the Weierstrass series for $0 \le \gamma < 1$. -/
theorem summable_weierstrassTerm {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (β x : ℝ) :
    Summable (fun η : ℕ ↦ γ ^ η * Real.cos (β ^ η * Real.pi * x)) := by
  refine .of_norm_bounded (summable_geometric_of_lt_one hγ0 hγ1) fun η ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 η)]
  exact mul_le_of_le_one_right (pow_nonneg hγ0 η) (Real.abs_cos_le_one _)

/-- Global continuity of `weierstrassFun γ β` on $\mathbb{R}$ for $0 \le \gamma < 1$ via the
Weierstrass M-test (`continuous_tsum`). -/
@[fun_prop] theorem continuous_weierstrassFun {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (β : ℝ) :
    Continuous (weierstrassFun γ β) := by
  rw [weierstrassFun_def]
  refine continuous_tsum (fun η ↦ by fun_prop) (summable_geometric_of_lt_one hγ0 hγ1)
    fun η x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 η)]
  exact mul_le_of_le_one_right (pow_nonneg hγ0 η) (Real.abs_cos_le_one _)

/-- Verification of the Weierstrass non-differentiability parameter condition
$1 + \frac{3}{2}\pi < \gamma \beta$ for $\gamma = 1/2$ and $\beta = 13$. -/
theorem example3_2_param_cond : 1 + 3 / 2 * Real.pi < (1 / 2 : ℝ) * 13 := by
  linarith [Real.pi_lt_d2]

/-- Continuous Weierstrass target function $g(x) = \sum_{\eta=0}^\infty (1/2)^\eta
\cos(13^\eta \pi x)$ on $[0, 1]$. -/
noncomputable def example32Target : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ weierstrassFun (1 / 2) 13 x.1,
    (continuous_weierstrassFun (by norm_num) (by norm_num) 13).comp continuous_subtype_val⟩

/-- Definitional equation for `example32Target`. -/
lemma example3_2Target_def :
    ⇑example32Target = fun x : Set.Icc (0 : ℝ) 1 ↦ weierstrassFun (1 / 2) 13 x.1 := by
  rfl

/-- Pointwise evaluation of `example32Target`. -/
@[grind =] theorem example3_2Target_apply (x : Set.Icc (0 : ℝ) 1) :
    example32Target x = weierstrassFun (1 / 2) 13 x.1 := by
  rfl

/-- Uniform convergence of the neural network $\alpha$-fractal approximants of the Weierstrass
function `example32Target` on `example31Partition` with `quinticSigmoidal` as
$n \to \infty$. -/
theorem tendsto_example3_2_atTop {α : Fin 9 → ℝ} (hα : IsRBVerticallyContractive α) :
    Tendsto
      (fun n : ℕ ↦ nnAlphaFractalMap inSigmoidalClass_quinticSigmoidal
        continuous_quinticSigmoidal strictMono_example3_1Partition hα (Nat.succ_pos n)
        (example32Target.comp example31Domain))
      atTop (𝓝 (example32Target.comp example31Domain)) :=
  tendsto_nnAlphaFractalMap inSigmoidalClass_quinticSigmoidal
    continuous_quinticSigmoidal strictMono_example3_1Partition hα
    (example32Target.comp example31Domain)

/-- Concrete witness $\alpha \equiv 1/5$ ($0.2$) for uniform convergence of the neural network
$\alpha$-fractal approximants of `example32Target` as $n \to \infty$. -/
theorem tendsto_example3_2_atTop_one_fifth :
    Tendsto
      (fun n : ℕ ↦ nnAlphaFractalMap inSigmoidalClass_quinticSigmoidal
        continuous_quinticSigmoidal strictMono_example3_1Partition
        (isRBVerticallyContractive_const (N := 9) (c := 1 / 5) (by norm_num))
        (Nat.succ_pos n) (example32Target.comp example31Domain))
      atTop (𝓝 (example32Target.comp example31Domain)) :=
  tendsto_example3_2_atTop _

end Example3_2

section Example5_1

/-- Double-sequence uniform convergence of discrete neural network $\alpha$-fractal
approximants $f_{n, N}^{\alpha(N)}$ of $f(x) = 2\sin(2x)$ on uniform partitions of $[0, 1]$
with `quinticSigmoidal` as $(n, N) \to (\infty, \infty)$ under any uniformly bounded
vertical contraction $\sup_{N, i} |\alpha_i(N)| \le \kappa < 1$. -/
theorem tendsto_example5_1_atTop {α : ∀ N : ℕ, Fin N → ℝ}
    (hα : ∃ κ < 1, ∀ (N : ℕ) (i : Fin N), |α N i| ≤ κ) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        discreteNNAlphaFractalMap inSigmoidalClass_quinticSigmoidal
          continuous_quinticSigmoidal zero_lt_one
          (Nat.succ_pos p.1) (Nat.succ_pos p.2)
          (fun i ↦ lt_of_le_of_lt (hα.choose_spec.2 (p.2 + 1) i) hα.choose_spec.1)
          example31Target)
      (atTop ×ˢ atTop) (𝓝 example31Target) :=
  tendsto_discreteNNAlphaFractalMap inSigmoidalClass_quinticSigmoidal
    continuous_quinticSigmoidal zero_lt_one hα example31Target

/-- Concrete constant-scale instantiation of discrete double-sequence convergence for
$f(x) = 2\sin(2x)$ with uniform scaling $c$ satisfying $|c| < 1$. -/
theorem tendsto_example5_1_atTop_const {c : ℝ} (hc : |c| < 1) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        discreteNNAlphaFractalMap inSigmoidalClass_quinticSigmoidal
          continuous_quinticSigmoidal zero_lt_one
          (Nat.succ_pos p.1) (Nat.succ_pos p.2)
          (isRBVerticallyContractive_const (N := p.2 + 1) hc)
          example31Target)
      (atTop ×ˢ atTop) (𝓝 example31Target) := by
  have hα : ∃ κ < 1, ∀ (N : ℕ) (i : Fin N), |(fun _ : Fin N ↦ c) i| ≤ κ :=
    ⟨|c|, hc, fun _ _ ↦ le_rfl⟩
  simpa using tendsto_example5_1_atTop hα

end Example5_1

end Papers.arxiv_2505_06229
