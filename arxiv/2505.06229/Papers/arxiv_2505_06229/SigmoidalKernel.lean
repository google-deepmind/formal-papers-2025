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

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidalOperator.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.SecantAdjoint
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Sigmoidal Activation Kernels and Qian–Yu Neural Network Interpolation Operators

Formalization of Section 1 and Sections 3 and 5 of Bhat, Khan, and Mursaleen
(`arXiv:2505.06229v2`): the sigmoidal predicate `NumericalAnalysis.IsSigmoidal` (Definition 1.1),
the compactly supported sigmoidal class $\mathcal{A}(m)$ (Definition 1.2), the
activation kernel $\xi(x) = \rho(x + m) - \rho(x - m)$ (Eq. (1), written $\sigma$ in
Lean parameters) with Qian–Yu properties P1–P3, uniform partitions built on
`NumericalAnalysis.uniformNode`, and the Qian–Yu neural network interpolation operator $S_{n,\rho}$
(written $S_{n,\sigma}$ below) on $C([a, b], \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2505_06229.InSigmoidalClass`,
  `Papers.arxiv_2505_06229.InSigmoidalClass.pos`,
  `Papers.arxiv_2505_06229.InSigmoidalClass.monotone`,
  `Papers.arxiv_2505_06229.InSigmoidalClass.eq_one_of_le`,
  `Papers.arxiv_2505_06229.InSigmoidalClass.eq_zero_of_le`,
  `Papers.arxiv_2505_06229.InSigmoidalClass.isSigmoidal`,
  `Papers.arxiv_2505_06229.InSigmoidalClass.nonneg`,
  `Papers.arxiv_2505_06229.InSigmoidalClass.le_one`.
- `Papers.arxiv_2505_06229.sigmoidalKernel`,
  `Papers.arxiv_2505_06229.continuous_sigmoidalKernel`,
  `Papers.arxiv_2505_06229.sigmoidalKernel_monotoneOn_Iic`,
  `Papers.arxiv_2505_06229.sigmoidalKernel_antitoneOn_Ici`,
  `Papers.arxiv_2505_06229.sigmoidalKernel_eq_zero_of_abs_ge`,
  `Papers.arxiv_2505_06229.support_sigmoidalKernel_subset`,
  `Papers.arxiv_2505_06229.sigmoidalKernel_partition_two`,
  `Papers.arxiv_2505_06229.sigmoidalKernel_nonneg`,
  `Papers.arxiv_2505_06229.sigmoidalKernel_le_one`,
  `Papers.arxiv_2505_06229.sigmoidalKernel_zero`,
  `Papers.arxiv_2505_06229.sigmoidalKernel_two_mul_int`,
  `Papers.arxiv_2505_06229.rampSigmoidal`,
  `Papers.arxiv_2505_06229.continuous_rampSigmoidal`,
  `Papers.arxiv_2505_06229.inSigmoidalClass_rampSigmoidal`.
- `Papers.arxiv_2505_06229.uniformNode_mem_Icc`,
  `Papers.arxiv_2505_06229.uniformPartition`,
  `Papers.arxiv_2505_06229.uniformPartition_def`,
  `Papers.arxiv_2505_06229.uniformPartition_apply`,
  `Papers.arxiv_2505_06229.uniformPartition_zero`,
  `Papers.arxiv_2505_06229.uniformPartition_last`,
  `Papers.arxiv_2505_06229.uniformPartition_last_of_neZero`,
  `Papers.arxiv_2505_06229.Icc_uniformPartition`,
  `Papers.arxiv_2505_06229.uniformPartition_mem_Icc`,
  `Papers.arxiv_2505_06229.strictMono_uniformPartition`,
  `Papers.arxiv_2505_06229.uniformPartition_eq_linear`.
- `Papers.arxiv_2505_06229.nnInterpEval`, `Papers.arxiv_2505_06229.continuous_nnInterpEval`,
  `Papers.arxiv_2505_06229.nnInterpEval_add`, `Papers.arxiv_2505_06229.nnInterpEval_smul`,
  `Papers.arxiv_2505_06229.nnInterpMap`, `Papers.arxiv_2505_06229.nnInterpMap_eq_nnInterpEval`,
  `Papers.arxiv_2505_06229.nnInterpMap_add`, `Papers.arxiv_2505_06229.nnInterpMap_smul`,
  `Papers.arxiv_2505_06229.nnInterpCLM`, `Papers.arxiv_2505_06229.nnInterpCLM_apply`.
- `Papers.arxiv_2505_06229.nnInterpEval_node`, `Papers.arxiv_2505_06229.nnInterpMap_node`,
  `Papers.arxiv_2505_06229.nnInterpMap_left`, `Papers.arxiv_2505_06229.nnInterpMap_right`,
  `Papers.arxiv_2505_06229.sum_sigmoidalKernel_eq_one`,
  `Papers.arxiv_2505_06229.norm_nnInterpMap_le`,
  `Papers.arxiv_2505_06229.norm_nnInterpCLM_le_one`,
  `Papers.arxiv_2505_06229.abs_sub_nnInterpEval_le_modulus`,
  `Papers.arxiv_2505_06229.norm_sub_nnInterpMap_le_modulus`,
  `Papers.arxiv_2505_06229.tendstoUniformlyOn_nnInterpEval`,
  `Papers.arxiv_2505_06229.tendsto_nnInterpMap`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`):
  - Section 1, Definition 1.1 (lines 107–111):
    `NumericalAnalysis.IsSigmoidal` (reused from
    `PaperLib.NumericalAnalysis.SigmoidalOperator.Defs`)
  - Section 1, Definition 1.2 (lines 115–121):
    `Papers.arxiv_2505_06229.InSigmoidalClass`
  - Section 1, Eq. (1) (lines 124–126) and standard Qian–Yu
    properties P1–P3:
    `Papers.arxiv_2505_06229.sigmoidalKernel`,
    `Papers.arxiv_2505_06229.sigmoidalKernel_monotoneOn_Iic`,
    `Papers.arxiv_2505_06229.sigmoidalKernel_antitoneOn_Ici`,
    `Papers.arxiv_2505_06229.support_sigmoidalKernel_subset`,
    `Papers.arxiv_2505_06229.sigmoidalKernel_partition_two`
  - Section 3 (lines 220–223) and Section 5 (lines 612–615),
    Qian–Yu operator $S_{n,\rho}$:
    `NumericalAnalysis.uniformNode` (reused from
    `PaperLib.NumericalAnalysis.TimeIntegration.SecantAdjoint`),
    `Papers.arxiv_2505_06229.uniformNode_mem_Icc`,
    `Papers.arxiv_2505_06229.uniformPartition`,
    `Papers.arxiv_2505_06229.nnInterpEval`,
    `Papers.arxiv_2505_06229.nnInterpMap`, `Papers.arxiv_2505_06229.nnInterpCLM`,
    `Papers.arxiv_2505_06229.nnInterpEval_node`, `Papers.arxiv_2505_06229.nnInterpMap_node`,
    `Papers.arxiv_2505_06229.nnInterpMap_left`, `Papers.arxiv_2505_06229.nnInterpMap_right`,
    `Papers.arxiv_2505_06229.sum_sigmoidalKernel_eq_one`,
    `Papers.arxiv_2505_06229.norm_nnInterpMap_le`,
    `Papers.arxiv_2505_06229.norm_nnInterpCLM_le_one`,
    `Papers.arxiv_2505_06229.abs_sub_nnInterpEval_le_modulus`,
    `Papers.arxiv_2505_06229.norm_sub_nnInterpMap_le_modulus`,
    `Papers.arxiv_2505_06229.tendsto_nnInterpMap`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2505_06229

open NumericalAnalysis (uniformNode uniformNode_def uniformNode_zero uniformNode_self)

section SigmoidalAndKernel

/-- For $m > 0$, the Qian–Yu class $\mathcal{A}(m)$ consists of nondecreasing functions
$\sigma : \mathbb{R} \to \mathbb{R}$ with $\sigma(x) = 1$ for $x \ge m$ and $\sigma(x) = 0$
for $x \le -m$. -/
@[expose] def InSigmoidalClass (m : ℝ) (σ : ℝ → ℝ) : Prop :=
  0 < m ∧ Monotone σ ∧ (∀ x, m ≤ x → σ x = 1) ∧ (∀ x, x ≤ -m → σ x = 0)

/-- Definitional equation for `InSigmoidalClass`. -/
lemma inSigmoidalClass_def (m : ℝ) (σ : ℝ → ℝ) :
    InSigmoidalClass m σ =
      (0 < m ∧ Monotone σ ∧ (∀ x, m ≤ x → σ x = 1) ∧ (∀ x, x ≤ -m → σ x = 0)) := rfl

/-- Characterization of `InSigmoidalClass`. -/
@[simp, grind =] lemma inSigmoidalClass_iff {m : ℝ} {σ : ℝ → ℝ} :
    InSigmoidalClass m σ ↔
      0 < m ∧ Monotone σ ∧ (∀ x, m ≤ x → σ x = 1) ∧ (∀ x, x ≤ -m → σ x = 0) := Iff.rfl

/-- Positivity of the scale parameter $m$ for $\sigma \in \mathcal{A}(m)$. -/
theorem InSigmoidalClass.pos {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) : 0 < m := hσ.1

/-- Monotonicity of $\sigma \in \mathcal{A}(m)$. -/
theorem InSigmoidalClass.monotone {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) :
    Monotone σ := hσ.2.1

/-- Right saturation $\sigma(x) = 1$ for $x \ge m$ when $\sigma \in \mathcal{A}(m)$. -/
theorem InSigmoidalClass.eq_one_of_le {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {x : ℝ} (hx : m ≤ x) : σ x = 1 := hσ.2.2.1 x hx

/-- Left saturation $\sigma(x) = 0$ for $x \le -m$ when $\sigma \in \mathcal{A}(m)$. -/
theorem InSigmoidalClass.eq_zero_of_le {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {x : ℝ} (hx : x ≤ -m) : σ x = 0 := hσ.2.2.2 x hx

/-- Every function in the Qian–Yu class $\mathcal{A}(m)$ is sigmoidal. -/
theorem InSigmoidalClass.isSigmoidal {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) :
    PaperLib.NumericalAnalysis.IsSigmoidal σ := by
  refine PaperLib.NumericalAnalysis.isSigmoidal_iff.mpr ⟨hσ.2.1.measurable, ?_, ?_⟩
  · exact tendsto_const_nhds.congr'
      (eventuallyEq_of_mem (Iic_mem_atBot (-m)) fun x hx ↦ (hσ.2.2.2 x hx).symm)
  · exact tendsto_const_nhds.congr'
      (eventuallyEq_of_mem (Ici_mem_atTop m) fun x hx ↦ (hσ.2.2.1 x hx).symm)

/-- Every function in $\mathcal{A}(m)$ is everywhere nonnegative. -/
theorem InSigmoidalClass.nonneg {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (x : ℝ) :
    0 ≤ σ x := by
  by_cases hx : x ≤ -m
  · rw [hσ.2.2.2 x hx]
  · have hle : -m ≤ x := le_of_not_ge hx
    simpa [hσ.2.2.2 (-m) le_rfl] using hσ.2.1 hle

/-- Every function in $\mathcal{A}(m)$ is bounded above by $1$. -/
theorem InSigmoidalClass.le_one {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (x : ℝ) :
    σ x ≤ 1 := by
  by_cases hx : m ≤ x
  · rw [hσ.2.2.1 x hx]
  · have hle : x ≤ m := le_of_not_ge hx
    simpa [hσ.2.2.1 m le_rfl] using hσ.2.1 hle

/-- The translation-difference kernel $\xi(x) = \sigma(x + m) - \sigma(x - m)$. -/
@[expose] noncomputable def sigmoidalKernel (m : ℝ) (σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ (x + m) - σ (x - m)

/-- Definitional equation for `sigmoidalKernel`. -/
lemma sigmoidalKernel_def (m : ℝ) (σ : ℝ → ℝ) :
    sigmoidalKernel m σ = fun x ↦ σ (x + m) - σ (x - m) := rfl

/-- Pointwise evaluation of `sigmoidalKernel`. -/
@[simp, grind =] lemma sigmoidalKernel_apply (m : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    sigmoidalKernel m σ x = σ (x + m) - σ (x - m) := rfl

/-- Continuity of `sigmoidalKernel m σ` when $\sigma$ is continuous. -/
@[fun_prop] theorem continuous_sigmoidalKernel {m : ℝ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (sigmoidalKernel m σ) := by
  rw [sigmoidalKernel_def]
  fun_prop

private lemma sigmoidalKernel_eq_of_nonpos {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {x : ℝ} (hx : x ≤ 0) : sigmoidalKernel m σ x = σ (x + m) := by
  rw [sigmoidalKernel_apply, hσ.2.2.2 (x - m) (by linarith), sub_zero]

private lemma sigmoidalKernel_eq_of_nonneg {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {x : ℝ} (hx : 0 ≤ x) : sigmoidalKernel m σ x = 1 - σ (x - m) := by
  rw [sigmoidalKernel_apply, hσ.2.2.1 (x + m) (by linarith)]

/-- Property P1 (left monotonicity): for $\sigma \in \mathcal{A}(m)$, `sigmoidalKernel m σ` is
nondecreasing on $(-\infty, 0]$. -/
theorem sigmoidalKernel_monotoneOn_Iic {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) :
    MonotoneOn (sigmoidalKernel m σ) (Set.Iic 0) := by
  intro x hx y hy hxy
  rw [sigmoidalKernel_eq_of_nonpos hσ hx, sigmoidalKernel_eq_of_nonpos hσ hy]
  exact hσ.2.1 (by linarith)

/-- Property P1 (right antitonicity): for $\sigma \in \mathcal{A}(m)$, `sigmoidalKernel m σ` is
nonincreasing on $[0, \infty)$. -/
theorem sigmoidalKernel_antitoneOn_Ici {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) :
    AntitoneOn (sigmoidalKernel m σ) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [sigmoidalKernel_eq_of_nonneg hσ hx, sigmoidalKernel_eq_of_nonneg hσ hy]
  exact sub_le_sub_left (hσ.2.1 (by linarith)) 1

/-- Vanishing of `sigmoidalKernel m σ x` for $|x| \ge 2m$. -/
theorem sigmoidalKernel_eq_zero_of_abs_ge {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {x : ℝ} (hx : 2 * m ≤ |x|) : sigmoidalKernel m σ x = 0 := by
  have hm : 0 < m := hσ.1
  rw [sigmoidalKernel_apply]
  rcases le_abs.mp hx with hpos | hneg
  · rw [hσ.2.2.1 (x + m) (by linarith), hσ.2.2.1 (x - m) (by linarith), sub_self]
  · rw [hσ.2.2.2 (x + m) (by linarith), hσ.2.2.2 (x - m) (by linarith), sub_self]

/-- Property P2 (compact support): for $\sigma \in \mathcal{A}(m)$, the support of
`sigmoidalKernel m σ` is contained in $[-2m, 2m]$. -/
theorem support_sigmoidalKernel_subset {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) :
    Function.support (sigmoidalKernel m σ) ⊆ Set.Icc (-2 * m) (2 * m) := by
  intro x hx
  have hlt : |x| < 2 * m := lt_of_not_ge fun hge ↦ hx (sigmoidalKernel_eq_zero_of_abs_ge hσ hge)
  rcases abs_lt.mp hlt with ⟨h1, h2⟩
  exact ⟨by linarith, h2.le⟩

/-- Property P3 (two-term partition of unity): for $\sigma \in \mathcal{A}(m)$ and
$x \in [0, 2m]$, $\xi(x) + \xi(x - 2m) = 1$. -/
theorem sigmoidalKernel_partition_two {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * m)) :
    sigmoidalKernel m σ x + sigmoidalKernel m σ (x - 2 * m) = 1 := by
  rw [sigmoidalKernel_apply, sigmoidalKernel_apply]
  have h1 : σ (x + m) = 1 := hσ.2.2.1 (x + m) (by linarith [hx.1])
  have h2 : σ (x - 2 * m - m) = 0 := hσ.2.2.2 (x - 2 * m - m) (by linarith [hx.2])
  have heq : x - 2 * m + m = x - m := by ring
  rw [h1, h2, heq]
  ring

/-- Nonnegativity of `sigmoidalKernel m σ` for $\sigma \in \mathcal{A}(m)$. -/
theorem sigmoidalKernel_nonneg {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (x : ℝ) :
    0 ≤ sigmoidalKernel m σ x := by
  rw [sigmoidalKernel_apply]
  exact sub_nonneg.mpr (hσ.2.1 (by linarith [hσ.1]))

/-- Upper bound `sigmoidalKernel m σ x ≤ 1` for $\sigma \in \mathcal{A}(m)$. -/
theorem sigmoidalKernel_le_one {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (x : ℝ) :
    sigmoidalKernel m σ x ≤ 1 := by
  rw [sigmoidalKernel_apply]
  linarith [hσ.le_one (x + m), hσ.nonneg (x - m)]

/-- Center value $\xi(0) = 1$ for $\sigma \in \mathcal{A}(m)$. -/
theorem sigmoidalKernel_zero {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) :
    sigmoidalKernel m σ 0 = 1 := by
  rw [sigmoidalKernel_eq_of_nonpos hσ le_rfl, zero_add]
  exact hσ.2.2.1 m le_rfl

/-- Evaluation of `sigmoidalKernel m σ` at integer multiples $2ml$ ($l \in \mathbb{Z}$). -/
theorem sigmoidalKernel_two_mul_int {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ) (l : ℤ) :
    sigmoidalKernel m σ (2 * m * l) = if l = 0 then 1 else 0 := by
  by_cases hl : l = 0
  · subst hl
    rw [Int.cast_zero, mul_zero, sigmoidalKernel_zero hσ]
    simp only [↓reduceIte]
  · simp only [hl, ↓reduceIte]
    refine sigmoidalKernel_eq_zero_of_abs_ge hσ ?_
    have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
    have hm : 0 ≤ 2 * m := by linarith [hσ.1]
    rw [abs_mul, abs_of_nonneg hm]
    nlinarith

/-- Standard piecewise-linear ramp sigmoidal function
$\sigma_m(x) = \max\bigl(0, \min\bigl(1, \frac{x + m}{2m}\bigr)\bigr)$ in $\mathcal{A}(m)$. -/
@[expose] noncomputable def rampSigmoidal (m x : ℝ) : ℝ :=
  max 0 (min 1 ((x + m) / (2 * m)))

/-- Definitional equation for `rampSigmoidal`. -/
lemma rampSigmoidal_def (m : ℝ) :
    rampSigmoidal m = fun x ↦ max 0 (min 1 ((x + m) / (2 * m))) := rfl

/-- Pointwise evaluation of `rampSigmoidal`. -/
@[simp] lemma rampSigmoidal_apply (m x : ℝ) :
    rampSigmoidal m x = max 0 (min 1 ((x + m) / (2 * m))) := rfl

/-- Continuity of `rampSigmoidal m` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_rampSigmoidal (m : ℝ) : Continuous (rampSigmoidal m) := by
  rw [rampSigmoidal_def]
  fun_prop

/-- For every $m > 0$, `rampSigmoidal m` belongs to the Qian–Yu class $\mathcal{A}(m)$. -/
theorem inSigmoidalClass_rampSigmoidal {m : ℝ} (hm : 0 < m) :
    InSigmoidalClass m (rampSigmoidal m) := by
  refine ⟨hm, fun x y hxy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [rampSigmoidal_apply, rampSigmoidal_apply]
    exact max_le_max_left 0
      (min_le_min_left 1 (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  · rw [rampSigmoidal_apply]
    have h1 : 1 ≤ (x + m) / (2 * m) := (one_le_div (by positivity)).mpr (by linarith)
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · rw [rampSigmoidal_apply]
    have h0 : (x + m) / (2 * m) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

end SigmoidalAndKernel

section QianYuOperator

/-- For $a \le b$ and $k \le n$, the uniform node $a_k$ lies in $[a, b]$. -/
theorem uniformNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    NumericalAnalysis.uniformNode a b n k ∈ Set.Icc a b := by
  rw [uniformNode_def]
  rcases eq_or_ne n 0 with rfl | hn
  · have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simpa using hab
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hh_nonneg : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_nonneg), ?_⟩
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    calc
      a + (k : ℝ) * ((b - a) / n) ≤ a + (n : ℝ) * ((b - a) / n) := by
        linarith [mul_le_mul_of_nonneg_right hkn hh_nonneg]
      _ = b := by
        have hn' : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        ring

/-- Uniform $N$-subinterval partition $x_k = a + k \frac{b - a}{N}$ of $[a, b]$ indexed by
`Fin (N + 1)`. -/
@[expose] noncomputable def uniformPartition (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  NumericalAnalysis.uniformNode a b N k.1

/-- Definitional equation for `uniformPartition`. -/
lemma uniformPartition_def (a b : ℝ) (N : ℕ) :
    uniformPartition a b N = fun k : Fin (N + 1) ↦ NumericalAnalysis.uniformNode a b N k.1 := rfl

/-- Pointwise evaluation of `uniformPartition`. -/
@[simp, grind =] lemma uniformPartition_apply (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    uniformPartition a b N k = NumericalAnalysis.uniformNode a b N k.1 := rfl

/-- Initial node $x_0 = a$ of `uniformPartition`. -/
theorem uniformPartition_zero (a b : ℝ) (N : ℕ) : uniformPartition a b N 0 = a :=
  uniformNode_zero a b N

/-- Terminal node $x_N = b$ of `uniformPartition` for $0 < N$. -/
theorem uniformPartition_last (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    uniformPartition a b N (Fin.last N) = b :=
  uniformNode_self a b hN.ne'

/-- Terminal node $x_N = b$ of `uniformPartition` when `NeZero N`. -/
theorem uniformPartition_last_of_neZero (a b : ℝ) (N : ℕ) [NeZero N] :
    uniformPartition a b N (Fin.last N) = b :=
  uniformPartition_last a b (NeZero.pos N)

/-- Interval $[x_0, x_N]$ of `uniformPartition` equals $[a, b]$ for $0 < N$. -/
theorem Icc_uniformPartition (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    Set.Icc (uniformPartition a b N 0) (uniformPartition a b N (Fin.last N)) = Set.Icc a b := by
  rw [uniformPartition_zero, uniformPartition_last a b hN]

/-- Each node of `uniformPartition a b N` lies in $[a, b]$ when $a \le b$. -/
theorem uniformPartition_mem_Icc {a b : ℝ} (hab : a ≤ b) (N : ℕ) (k : Fin (N + 1)) :
    uniformPartition a b N k ∈ Set.Icc a b :=
  uniformNode_mem_Icc hab N (Nat.le_of_lt_succ k.2)

/-- Strict monotonicity of `uniformPartition a b N` when $a < b$. -/
theorem strictMono_uniformPartition {a b : ℝ} (hab : a < b) (N : ℕ) :
    StrictMono (uniformPartition a b N) := by
  cases N with
  | zero => intro i j hij; omega
  | succ m => exact NumericalAnalysis.strictMono_uniformNode hab (Nat.succ_pos m)

/-- Linear spacing identity for `uniformPartition` when $0 < N$. -/
theorem uniformPartition_eq_linear (a b : ℝ) {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    uniformPartition a b N k =
      uniformPartition a b N 0 +
        (k : ℝ) * ((uniformPartition a b N (Fin.last N) - uniformPartition a b N 0) / N) := by
  rw [uniformPartition_zero, uniformPartition_last a b hN, uniformPartition_apply, uniformNode_def]

/-- Pointwise evaluation of the Qian–Yu neural network interpolation operator
$S_{n, \sigma}(f, x) = \sum_{k=0}^{n} f(a_k) \xi\bigl(\frac{2m}{h}(x - a_k)\bigr)$
with $h = (b - a) / n$. -/
@[expose] noncomputable def nnInterpEval (m : ℝ) (σ : ℝ → ℝ) (a b : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    f (uniformNode a b n k) *
      sigmoidalKernel m σ (2 * m / ((b - a) / n) * (x - uniformNode a b n k))

/-- Definitional equation for `nnInterpEval`. -/
lemma nnInterpEval_def (m : ℝ) (σ : ℝ → ℝ) (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    nnInterpEval m σ a b n f = fun x ↦
      ∑ k ∈ Finset.range (n + 1),
        f (uniformNode a b n k) *
          sigmoidalKernel m σ (2 * m / ((b - a) / n) * (x - uniformNode a b n k)) := rfl

/-- Pointwise expansion of `nnInterpEval`. -/
lemma nnInterpEval_apply (m : ℝ) (σ : ℝ → ℝ) (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    nnInterpEval m σ a b n f x =
      ∑ k ∈ Finset.range (n + 1),
        f (uniformNode a b n k) *
          sigmoidalKernel m σ (2 * m / ((b - a) / n) * (x - uniformNode a b n k)) := rfl

/-- Continuity of $x \mapsto S_{n, \sigma}(f, x)$ when $\sigma$ is continuous. -/
@[fun_prop] theorem continuous_nnInterpEval {m : ℝ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) : Continuous (nnInterpEval m σ a b n f) := by
  rw [nnInterpEval_def]
  fun_prop

/-- Pointwise additivity of `nnInterpEval` in the function argument. -/
theorem nnInterpEval_add (m : ℝ) (σ : ℝ → ℝ) (a b : ℝ) (n : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    nnInterpEval m σ a b n (f + g) x =
      nnInterpEval m σ a b n f x + nnInterpEval m σ a b n g x := by
  simp only [nnInterpEval_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Pointwise homogeneity of `nnInterpEval` in the function argument. -/
theorem nnInterpEval_smul (m : ℝ) (σ : ℝ → ℝ) (a b : ℝ) (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    nnInterpEval m σ a b n (c • f) x = c * nnInterpEval m σ a b n f x := by
  simp only [nnInterpEval_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- The Qian–Yu neural network interpolation operator acting on $C([a, b], \mathbb{R})$ by
clamping arguments outside $[a, b]$ via $u \mapsto \min(\max(u, a), b)$. -/
@[expose] noncomputable def nnInterpMap (m : ℝ) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) : C(Set.Icc a b, ℝ) where
  toFun := fun x ↦
    nnInterpEval m σ a b n
      (fun u ↦ f ⟨min (max u a) b,
        le_min (le_max_right u a) (x.2.1.trans x.2.2), min_le_right _ b⟩) x
  continuous_toFun := by
    by_cases hab : a ≤ b
    · have hcont : Continuous (fun x : Set.Icc a b ↦
          nnInterpEval m σ a b n
            (fun u ↦ f ⟨min (max u a) b,
              le_min (le_max_right u a) hab, min_le_right _ b⟩) x) :=
        (continuous_nnInterpEval hσ a b n _).comp continuous_subtype_val
      exact hcont
    · have hemp : IsEmpty (Set.Icc a b) := ⟨fun x ↦ hab (x.2.1.trans x.2.2)⟩
      exact continuous_of_discreteTopology

/-- Definitional equation for `nnInterpMap`. -/
lemma nnInterpMap_def (m : ℝ) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    nnInterpMap m σ hσ a b n f =
      ⟨fun x ↦ nnInterpEval m σ a b n
        (fun u ↦ f ⟨min (max u a) b,
          le_min (le_max_right u a) (x.2.1.trans x.2.2), min_le_right _ b⟩) x,
        (nnInterpMap m σ hσ a b n f).continuous_toFun⟩ := rfl

/-- Pointwise evaluation of `nnInterpMap`. -/
@[simp] theorem nnInterpMap_apply (m : ℝ) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    nnInterpMap m σ hσ a b n f x =
      nnInterpEval m σ a b n
        (fun u ↦ f ⟨min (max u a) b,
          le_min (le_max_right u a) (x.2.1.trans x.2.2), min_le_right _ b⟩) x := rfl

/-- Agreement of `nnInterpMap` with `nnInterpEval` on $[a, b]$ for any real extension of $f$. -/
theorem nnInterpMap_eq_nnInterpEval {m : ℝ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (f : C(Set.Icc a b, ℝ)) (g : ℝ → ℝ)
    (hg : ∀ u (hu : u ∈ Set.Icc a b), g u = f ⟨u, hu⟩) (x : Set.Icc a b) :
    nnInterpMap m σ hσ a b n f x = nnInterpEval m σ a b n g x := by
  rw [nnInterpMap_apply, nnInterpEval_apply, nnInterpEval_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmem : uniformNode a b n k ∈ Set.Icc a b :=
    uniformNode_mem_Icc hab n (Finset.mem_range_succ_iff.mp hk)
  have hclamp : (⟨min (max (uniformNode a b n k) a) b,
      le_min (le_max_right (uniformNode a b n k) a) (x.2.1.trans x.2.2),
      min_le_right _ b⟩ : Set.Icc a b) = ⟨uniformNode a b n k, hmem⟩ := by
    ext
    simp [max_eq_left hmem.1, min_eq_left hmem.2]
  rw [hclamp, hg (uniformNode a b n k) hmem]

/-- Additivity of `nnInterpMap` on $C([a, b], \mathbb{R})$. -/
theorem nnInterpMap_add (m : ℝ) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (a b : ℝ) (n : ℕ) (f g : C(Set.Icc a b, ℝ)) :
    nnInterpMap m σ hσ a b n (f + g) =
      nnInterpMap m σ hσ a b n f + nnInterpMap m σ hσ a b n g := by
  ext x
  simp only [nnInterpMap_apply, ContinuousMap.add_apply]
  exact nnInterpEval_add m σ a b n _ _ x

/-- Scalar homogeneity of `nnInterpMap` on $C([a, b], \mathbb{R})$. -/
theorem nnInterpMap_smul (m : ℝ) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (a b : ℝ) (n : ℕ) (c : ℝ) (f : C(Set.Icc a b, ℝ)) :
    nnInterpMap m σ hσ a b n (c • f) = c • nnInterpMap m σ hσ a b n f := by
  ext x
  simp only [nnInterpMap_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact nnInterpEval_smul m σ a b n c _ x

/-- The Qian–Yu neural network interpolation operator as a bounded linear operator
$S_{n, \sigma} : C([a, b], \mathbb{R}) \to_L C([a, b], \mathbb{R})$. -/
@[expose] noncomputable def nnInterpCLM (m : ℝ) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (a b : ℝ) (n : ℕ) : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
  let basis : ℕ → C(Set.Icc a b, ℝ) := fun k ↦
    ⟨fun x ↦ sigmoidalKernel m σ (2 * m / ((b - a) / n) * ((x : ℝ) - uniformNode a b n k)),
      by fun_prop⟩
  LinearMap.mkContinuous
    { toFun := nnInterpMap m σ hσ a b n
      map_add' := nnInterpMap_add m σ hσ a b n
      map_smul' := nnInterpMap_smul m σ hσ a b n }
    (∑ k ∈ Finset.range (n + 1), ‖basis k‖)
    fun f ↦ by
      rw [ContinuousMap.norm_le _
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg f))]
      intro x
      rw [LinearMap.coe_mk, AddHom.coe_mk, nnInterpMap_apply, nnInterpEval_apply, Real.norm_eq_abs]
      calc
        |∑ k ∈ Finset.range (n + 1),
            f ⟨min (max (uniformNode a b n k) a) b,
              le_min (le_max_right (uniformNode a b n k) a) (x.2.1.trans x.2.2),
              min_le_right _ b⟩ *
              sigmoidalKernel m σ (2 * m / ((b - a) / n) * ((x : ℝ) - uniformNode a b n k))|
          ≤ ∑ k ∈ Finset.range (n + 1),
              |f ⟨min (max (uniformNode a b n k) a) b,
                le_min (le_max_right (uniformNode a b n k) a) (x.2.1.trans x.2.2),
                min_le_right _ b⟩ *
                sigmoidalKernel m σ
                  (2 * m / ((b - a) / n) * ((x : ℝ) - uniformNode a b n k))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), ‖f‖ * ‖basis k‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (f.norm_coe_le_norm _)
              ((basis k).norm_coe_le_norm x) (abs_nonneg _) (norm_nonneg f)
        _ = (∑ k ∈ Finset.range (n + 1), ‖basis k‖) * ‖f‖ := by
            rw [← Finset.mul_sum, mul_comm]

/-- Definitional equation for `nnInterpCLM`. -/
lemma nnInterpCLM_def (m : ℝ) (σ : ℝ → ℝ) (hσ : Continuous σ) (a b : ℝ) (n : ℕ) :
    ⇑(nnInterpCLM m σ hσ a b n) = nnInterpMap m σ hσ a b n := rfl

/-- Evaluation of `nnInterpCLM` on `f : C(Set.Icc a b, ℝ)`. -/
@[simp] theorem nnInterpCLM_apply (m : ℝ) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    nnInterpCLM m σ hσ a b n f = nnInterpMap m σ hσ a b n f := rfl

end QianYuOperator

section QianYuProperties

/-- Exact node interpolation for `nnInterpEval`: for $a < b$, $0 < n$, and
$\sigma \in \mathcal{A}(m)$, $S_{n, \sigma}(f, a_j) = f(a_j)$ for all $j \le n$. -/
theorem nnInterpEval_node {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ)
    {j : ℕ} (hj : j ≤ n) :
    nnInterpEval m σ a b n f (uniformNode a b n j) = f (uniformNode a b n j) := by
  rw [nnInterpEval_apply]
  have hh_ne : (b - a) / n ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hab.ne') (Nat.cast_ne_zero.mpr hn.ne')
  have hterm : ∀ k : ℕ,
      sigmoidalKernel m σ
        (2 * m / ((b - a) / n) * (uniformNode a b n j - uniformNode a b n k)) =
      if k = j then 1 else 0 := fun k ↦ by
    have harg : 2 * m / ((b - a) / n) * (uniformNode a b n j - uniformNode a b n k) =
        2 * m * (((j : ℤ) - k : ℤ) : ℝ) := by
      rw [uniformNode_def, uniformNode_def]
      push_cast
      field_simp
      ring
    rw [harg, sigmoidalKernel_two_mul_int hσ ((j : ℤ) - k)]
    have hiff : (j : ℤ) - k = 0 ↔ k = j := by omega
    simp [hiff]
  rw [Finset.sum_eq_single j]
  · rw [hterm j]
    simp only [↓reduceIte, mul_one]
  · intro k _ hkj
    rw [hterm k]
    simp only [hkj, ↓reduceIte, mul_zero]
  · intro hjmem
    exact False.elim (hjmem (Finset.mem_range_succ_iff.mpr hj))

/-- Exact node interpolation for `nnInterpMap` on $C([a, b], \mathbb{R})$ at $a_j$ ($j \le n$). -/
theorem nnInterpMap_node {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hσc : Continuous σ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    (f : C(Set.Icc a b, ℝ)) {j : ℕ} (hj : j ≤ n) :
    nnInterpMap m σ hσc a b n f ⟨uniformNode a b n j, uniformNode_mem_Icc hab.le n hj⟩ =
      f ⟨uniformNode a b n j, uniformNode_mem_Icc hab.le n hj⟩ := by
  rw [nnInterpMap_apply]
  rw [nnInterpEval_node hσ hab hn _ hj]
  have hmem := uniformNode_mem_Icc hab.le n hj
  congr 1
  ext
  simp [max_eq_left hmem.1, min_eq_left hmem.2]

/-- Left-endpoint interpolation $S_{n, \sigma}(f, a) = f(a)$ for $a < b$ and $0 < n$. -/
theorem nnInterpMap_left {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hσc : Continuous σ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    (f : C(Set.Icc a b, ℝ)) :
    nnInterpMap m σ hσc a b n f ⟨a, left_mem_Icc.mpr hab.le⟩ =
      f ⟨a, left_mem_Icc.mpr hab.le⟩ := by
  have h := nnInterpMap_node hσ hσc hab hn f (Nat.zero_le n)
  have hpt : (⟨uniformNode a b n 0, uniformNode_mem_Icc hab.le n (Nat.zero_le n)⟩ :
      Set.Icc a b) = ⟨a, left_mem_Icc.mpr hab.le⟩ := Subtype.ext (uniformNode_zero a b n)
  simpa only [hpt] using h

/-- Right-endpoint interpolation $S_{n, \sigma}(f, b) = f(b)$ for $a < b$ and $0 < n$. -/
theorem nnInterpMap_right {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hσc : Continuous σ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    (f : C(Set.Icc a b, ℝ)) :
    nnInterpMap m σ hσc a b n f ⟨b, right_mem_Icc.mpr hab.le⟩ =
      f ⟨b, right_mem_Icc.mpr hab.le⟩ := by
  have h := nnInterpMap_node hσ hσc hab hn f le_rfl
  have hpt : (⟨uniformNode a b n n, uniformNode_mem_Icc hab.le n le_rfl⟩ :
      Set.Icc a b) = ⟨b, right_mem_Icc.mpr hab.le⟩ :=
    Subtype.ext (uniformNode_self a b hn.ne')
  simpa only [hpt] using h

private lemma exists_subinterval_index {n : ℕ} (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t) (htn : t ≤ n) :
    ∃ j : ℕ, j < n ∧ (j : ℝ) ≤ t ∧ t ≤ (j + 1 : ℕ) := by
  by_cases htop : t = n
  · refine ⟨n - 1, Nat.sub_lt hn Nat.one_pos, ?_, ?_⟩
    · rw [Nat.cast_pred hn]
      linarith
    · rw [Nat.sub_add_cancel hn]
      exact htop.le
  · have ht_lt : t < n := lt_of_le_of_ne htn htop
    refine ⟨⌊t⌋₊, ?_, Nat.floor_le ht0, by push_cast; exact (Nat.lt_floor_add_one t).le⟩
    exact Nat.cast_lt.mp ((Nat.floor_le ht0).trans_lt ht_lt)

/-- Partition of unity on $[a, b]$: for $a < b$, $0 < n$, and $\sigma \in \mathcal{A}(m)$,
$\sum_{k=0}^{n} \xi\bigl(\frac{2m}{h}(x - a_k)\bigr) = 1$ for every $x \in [a, b]$. -/
theorem sum_sigmoidalKernel_eq_one {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ k ∈ Finset.range (n + 1),
      sigmoidalKernel m σ (2 * m / ((b - a) / n) * (x - uniformNode a b n k)) = 1 := by
  set h : ℝ := (b - a) / n
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  have hh_ne : h ≠ 0 := hh_pos.ne'
  set t : ℝ := (x - a) / h
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le
  have htn : t ≤ n := by
    rw [div_le_iff₀ hh_pos]
    calc
      x - a ≤ b - a := sub_le_sub_right hx.2 a
      _ = (n : ℝ) * h := by
        dsimp [h]
        field_simp
  obtain ⟨j, hj_lt, hj_le, hj_ge⟩ := exists_subinterval_index hn ht0 htn
  have harg : ∀ k : ℕ,
      2 * m / h * (x - uniformNode a b n k) = 2 * m * (t - k) := fun k ↦ by
    rw [uniformNode_def]
    dsimp [t, h]
    field_simp
    ring
  simp_rw [harg]
  have hzero : ∀ k ∈ Finset.range (n + 1), k ≠ j → k ≠ j + 1 →
      sigmoidalKernel m σ (2 * m * (t - k)) = 0 := by
    intro k _ hkj hkj1
    refine sigmoidalKernel_eq_zero_of_abs_ge hσ ?_
    have hm_pos : 0 < m := hσ.1
    rcases lt_or_gt_of_ne hkj with hk_lt | hk_gt
    · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk_lt
      have htk : 1 ≤ t - k := by linarith
      exact (by nlinarith : 2 * m ≤ 2 * m * (t - k)).trans (le_abs_self _)
    · have hk2 : j + 2 ≤ k := by omega
      have hk2' : (j : ℝ) + 2 ≤ k := by exact_mod_cast hk2
      have htk : t - k ≤ -1 := by
        have hj1 : (j + 1 : ℕ) = (j : ℝ) + 1 := by push_cast; rfl
        linarith
      exact (by nlinarith : 2 * m ≤ -(2 * m * (t - k))).trans (neg_le_abs _)
  have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hj_lt)
  have hj1_mem : j + 1 ∈ (Finset.range (n + 1)).erase j :=
    Finset.mem_erase.mpr ⟨Nat.succ_ne_self j, Finset.mem_range.mpr (Nat.succ_lt_succ hj_lt)⟩
  rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj1_mem]
  have hrem : ∑ k ∈ ((Finset.range (n + 1)).erase j).erase (j + 1),
      sigmoidalKernel m σ (2 * m * (t - k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact hzero k hk.2.2 hk.2.1 hk.1
  rw [hrem, add_zero]
  set u : ℝ := 2 * m * (t - j)
  have hu : u ∈ Set.Icc 0 (2 * m) := by
    have hm_pos : 0 < m := hσ.1
    have hj1 : (j + 1 : ℕ) = (j : ℝ) + 1 := by push_cast; rfl
    rw [hj1] at hj_ge
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hj_le), by nlinarith⟩
  have hu2 : 2 * m * (t - ((j + 1 : ℕ) : ℝ)) = u - 2 * m := by
    push_cast
    dsimp [u]
    ring
  rw [hu2]
  exact sigmoidalKernel_partition_two hσ hu

/-- Nonexpansiveness of `nnInterpMap` in the supremum norm on $C([a, b], \mathbb{R})$:
$\|S_{n, \sigma} f\|_\infty \le \|f\|_\infty$. -/
theorem norm_nnInterpMap_le {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hσc : Continuous σ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    (f : C(Set.Icc a b, ℝ)) :
    ‖nnInterpMap m σ hσc a b n f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  rw [nnInterpMap_apply, nnInterpEval_apply, Real.norm_eq_abs]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      sigmoidalKernel m σ (2 * m / ((b - a) / n) * ((x : ℝ) - uniformNode a b n k)) = 1 :=
    sum_sigmoidalKernel_eq_one hσ hab hn x.2
  calc
    |∑ k ∈ Finset.range (n + 1),
        f ⟨min (max (uniformNode a b n k) a) b,
          le_min (le_max_right (uniformNode a b n k) a) (x.2.1.trans x.2.2),
          min_le_right _ b⟩ *
          sigmoidalKernel m σ (2 * m / ((b - a) / n) * ((x : ℝ) - uniformNode a b n k))|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |f ⟨min (max (uniformNode a b n k) a) b,
            le_min (le_max_right (uniformNode a b n k) a) (x.2.1.trans x.2.2),
            min_le_right _ b⟩ *
            sigmoidalKernel m σ (2 * m / ((b - a) / n) * ((x : ℝ) - uniformNode a b n k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          ‖f‖ * sigmoidalKernel m σ
            (2 * m / ((b - a) / n) * ((x : ℝ) - uniformNode a b n k)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hw : 0 ≤ sigmoidalKernel m σ
            (2 * m / ((b - a) / n) * ((x : ℝ) - uniformNode a b n k)) :=
          sigmoidalKernel_nonneg hσ _
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) hw
    _ = ‖f‖ * ∑ k ∈ Finset.range (n + 1),
          sigmoidalKernel m σ (2 * m / ((b - a) / n) * ((x : ℝ) - uniformNode a b n k)) := by
        rw [← Finset.mul_sum]
    _ = ‖f‖ := by rw [hsum, mul_one]

/-- Operator norm bound $\|S_{n, \sigma}\| \le 1$ on $C([a, b], \mathbb{R})$. -/
theorem norm_nnInterpCLM_le_one {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hσc : Continuous σ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    ‖nnInterpCLM m σ hσc a b n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [nnInterpCLM_apply]
  exact (norm_nnInterpMap_le hσ hσc hab hn f).trans_eq (one_mul ‖f‖).symm

/-- Pointwise quantitative modulus-of-continuity error bound for `nnInterpEval` on $[a, b]$:
$|f(x) - S_{n, \sigma}(f, x)| \le \omega_{[a, b]}\bigl(f, \frac{b - a}{n}\bigr)$. -/
theorem abs_sub_nnInterpEval_le_modulus {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x - nnInterpEval m σ a b n f x| ≤
      Metric.modulusOfContinuityOn f (Set.Icc a b) ((b - a) / n) := by
  set h : ℝ := (b - a) / n
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  have hsum : ∑ k ∈ Finset.range (n + 1),
      sigmoidalKernel m σ (2 * m / h * (x - uniformNode a b n k)) = 1 :=
    sum_sigmoidalKernel_eq_one hσ hab hn hx
  have hbdd : Bornology.IsBounded (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf).isBounded
  have hdiff : f x - nnInterpEval m σ a b n f x =
      ∑ k ∈ Finset.range (n + 1),
        (f x - f (uniformNode a b n k)) *
          sigmoidalKernel m σ (2 * m / h * (x - uniformNode a b n k)) := by
    rw [nnInterpEval_apply]
    change f x - ∑ k ∈ Finset.range (n + 1),
        f (uniformNode a b n k) * sigmoidalKernel m σ (2 * m / h * (x - uniformNode a b n k)) = _
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
  rw [hdiff]
  calc
    |∑ k ∈ Finset.range (n + 1),
        (f x - f (uniformNode a b n k)) *
          sigmoidalKernel m σ (2 * m / h * (x - uniformNode a b n k))|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |(f x - f (uniformNode a b n k)) *
            sigmoidalKernel m σ (2 * m / h * (x - uniformNode a b n k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          Metric.modulusOfContinuityOn f (Set.Icc a b) h *
            sigmoidalKernel m σ (2 * m / h * (x - uniformNode a b n k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        set w : ℝ := sigmoidalKernel m σ (2 * m / h * (x - uniformNode a b n k))
        have hw_nonneg : 0 ≤ w := sigmoidalKernel_nonneg hσ _
        rw [abs_mul, abs_of_nonneg hw_nonneg]
        by_cases hdist : |x - uniformNode a b n k| ≤ h
        · have hk_mem : uniformNode a b n k ∈ Set.Icc a b :=
            uniformNode_mem_Icc hab.le n (Finset.mem_range_succ_iff.mp hk)
          have hosc : |f x - f (uniformNode a b n k)| ≤
              Metric.modulusOfContinuityOn f (Set.Icc a b) h := by
            simpa [Real.norm_eq_abs, Real.dist_eq] using
              Metric.norm_sub_le_modulusOfContinuityOn hbdd hx hk_mem hdist
          exact mul_le_mul_of_nonneg_right hosc hw_nonneg
        · have hgt : h ≤ |x - uniformNode a b n k| := (lt_of_not_ge hdist).le
          have habs : 2 * m ≤ |2 * m / h * (x - uniformNode a b n k)| := by
            rw [abs_mul, abs_div, abs_of_pos (by linarith [hσ.1]), abs_of_pos hh_pos]
            calc
              2 * m = (2 * m / h) * h := by field_simp
              _ ≤ (2 * m / h) * |x - uniformNode a b n k| :=
                mul_le_mul_of_nonneg_left hgt (div_nonneg (by linarith [hσ.1]) hh_pos.le)
          have hw0 : w = 0 := sigmoidalKernel_eq_zero_of_abs_ge hσ habs
          simp [hw0]
    _ = Metric.modulusOfContinuityOn f (Set.Icc a b) h *
          ∑ k ∈ Finset.range (n + 1),
            sigmoidalKernel m σ (2 * m / h * (x - uniformNode a b n k)) := by
        rw [← Finset.mul_sum]
    _ = Metric.modulusOfContinuityOn f (Set.Icc a b) h := by rw [hsum, mul_one]

/-- Uniform quantitative modulus-of-continuity error bound on $C([a, b], \mathbb{R})$:
$\|f - S_{n, \sigma} f\|_\infty \le \omega\bigl(f, \frac{b - a}{n}\bigr)$. -/
theorem norm_sub_nnInterpMap_le_modulus {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hσc : Continuous σ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    (f : C(Set.Icc a b, ℝ)) :
    ‖f - nnInterpMap m σ hσc a b n f‖ ≤
      Metric.modulusOfContinuity f ((b - a) / n) := by
  let g : ℝ → ℝ := fun u ↦
    f ⟨min (max u a) b, le_min (le_max_right u a) hab.le, min_le_right _ b⟩
  have hg_cont : Continuous g := by fun_prop
  have hg_eq : ∀ u (hu : u ∈ Set.Icc a b), g u = f ⟨u, hu⟩ := fun u hu ↦ by
    dsimp [g]
    congr 1
    ext
    simp [max_eq_left hu.1, min_eq_left hu.2]
  have hmod : Metric.modulusOfContinuity f ((b - a) / n) =
      Metric.modulusOfContinuityOn g (Set.Icc a b) ((b - a) / n) := by
    rw [← Metric.modulusOfContinuity_comp_subtype (Set.Icc a b) ((b - a) / n)]
    congr 1
    ext x
    exact (hg_eq x x.2).symm
  rw [hmod, ContinuousMap.norm_le _
    (Metric.modulusOfContinuityOn_nonneg g (Set.Icc a b) ((b - a) / n))]
  intro x
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs,
    nnInterpMap_eq_nnInterpEval hσc hab.le n f g hg_eq x, ← hg_eq x x.2]
  exact abs_sub_nnInterpEval_le_modulus hσ hab hn hg_cont.continuousOn x.2

/-- Uniform convergence of the Qian–Yu neural network interpolation operator:
$S_{n, \sigma} f \to f$ in $C([a, b], \mathbb{R})$ as $n \to \infty$ for every $a < b$,
$\sigma \in \mathcal{A}(m)$ continuous, and $f \in C([a, b], \mathbb{R})$. -/
theorem tendsto_nnInterpMap {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hσc : Continuous σ) {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    Tendsto (fun n ↦ nnInterpMap m σ hσc a b n f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hstep_pos : ∀ᶠ n : ℕ in atTop, 0 < (b - a) / (n : ℝ) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)⟩
  have hstep_lim : Tendsto (fun n : ℕ ↦ (b - a) / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) hstep_pos
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hmod_lim : Tendsto (fun n : ℕ ↦ Metric.modulusOfContinuity f ((b - a) / n))
      atTop (𝓝 0) :=
    (Metric.tendsto_modulusOfContinuity_of_compactSpace f).comp hstep_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hmod_lim
  rw [norm_sub_rev]
  exact norm_sub_nnInterpMap_le_modulus hσ hσc hab hn f

/-- Uniform convergence of `nnInterpEval` on $[a, b]$ for any function continuous on $[a, b]$. -/
theorem tendstoUniformlyOn_nnInterpEval {m : ℝ} {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    TendstoUniformlyOn (fun n ↦ nnInterpEval m σ a b n f) f atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hstep_pos : ∀ᶠ n : ℕ in atTop, 0 < (b - a) / (n : ℝ) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)⟩
  have hstep_lim : Tendsto (fun n : ℕ ↦ (b - a) / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) hstep_pos
  have hmod_lim : Tendsto (fun n : ℕ ↦ Metric.modulusOfContinuityOn f (Set.Icc a b) ((b - a) / n))
      atTop (𝓝 0) :=
    (Metric.tendsto_modulusOfContinuityOn_of_isCompact isCompact_Icc hf).comp hstep_lim
  have hmod_lt : ∀ᶠ n : ℕ in atTop,
      Metric.modulusOfContinuityOn f (Set.Icc a b) ((b - a) / n) < ε :=
    hmod_lim.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop 1, hmod_lt] with n hn hlt x hx
  rw [Real.dist_eq]
  exact (abs_sub_nnInterpEval_le_modulus hσ hab hn hf hx).trans_lt hlt

end QianYuProperties

end Papers.arxiv_2505_06229
