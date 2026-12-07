module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent-Daniel Yun, "Insights from Gradient
   Dynamics: Gradient Autoscaled Normalization", arXiv:2509.03677 (v2),
   https://arxiv.org/abs/2509.03677v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gradient Dynamics Statistics, Eligible Tensor Filtering, and Log-Std Autoscaling

Formalization of Sections 2 and 3.1–3.2 (and Appendix A Z-score normalization) of
Vincent-Daniel Yun, *"Insights from Gradient Dynamics: Gradient Autoscaled Normalization"*
(`arXiv:2509.03677v2`), built on canonical finite-sample centering (`ProbabilityTheory.centerVec`)
and Bessel-corrected sample standard deviation (`ProbabilityTheory.unbiasedSampleStdDev`).

## Main declarations

- `Papers.arxiv_2509_03677.zNorm`, `Papers.arxiv_2509_03677.regZNorm`: layer-wise Z-score
  gradient normalization and its $\epsilon$-stabilized variant, with shift invariance, positive
  scale invariance, exact $1 / \mathrm{Std}(g)$ norm scaling
  (`norm_toLp_zNorm_eq_centeredL2Norm_div_std`), and small-variance amplification
  (`zNorm_amplification_of_small_std`).
- `Papers.arxiv_2509_03677.eligibleLayers`,
  `Papers.arxiv_2509_03677.aggregatedEligibleGrad`,
  `Papers.arxiv_2509_03677.globalGradStdDev`: filtering to parameter tensors of rank $> 1$,
  concatenation across eligible layers, and global gradient standard deviation $s_t$.
- `Papers.arxiv_2509_03677.rawAutoscaleFactor`,
  `Papers.arxiv_2509_03677.autoscaleFactor`,
  `Papers.arxiv_2509_03677.adaptiveExponent`,
  `Papers.arxiv_2509_03677.adaptiveExponentSimplified`,
  `Papers.arxiv_2509_03677.adaptiveAutoscale`: the log-std autoscale map $a_t$ and one-shot
  curvature exponent $p_t \in \{1, 2\}$, monotonicity in $s_t$, and downscaling safeguard
  (`adaptiveAutoscale_ge_two_of_four_le`).
- `Papers.arxiv_2509_03677.rawAutoscaleFactor_two_ne_autoscaleFactor_two`,
  `Papers.arxiv_2509_03677.not_autoscaleFactor_le_one`,
  `Papers.arxiv_2509_03677.not_rawAutoscaleFactor_le_one`,
  `Papers.arxiv_2509_03677.autoscale_counterexample_on_network`: compiling counterexamples
  (including a concrete multi-layer network realization with $s_t = 1$) documenting the algebraic
  simplification discrepancy for $p_t = 2$ and the upper-bound claim $a_t \le 1$.

## Source correspondence

- `contents/problem.tex`, Section 2.1: `zNorm`, `zNorm_const_mul_pos`,
  `norm_toLp_zNorm_eq_centeredL2Norm_div_std`, `zNorm_amplification_of_small_std`.
- `contents/0-relatedworks.tex`, Appendix A: `regZNorm`.
- `contents/3-methodology.tex`, Section 3.1–3.2:
  `eligibleLayers`, `aggregatedEligibleGrad`, `globalGradStdDev`, `rawAutoscaleFactor`,
  `autoscaleFactor`, `adaptiveExponent`, `adaptiveExponentSimplified`, `adaptiveAutoscale`,
  `autoscaleFactor_mono_of_le_one`, `autoscaleFactor_two_le_one_of_four_le`,
  `adaptiveAutoscale_ge_two_of_four_le`.
- `contents/4-theoretical-analysis.tex`, Section 4: `not_autoscaleFactor_le_one`,
  `not_rawAutoscaleFactor_le_one`, `autoscale_counterexample_on_network`.

## Formalization Notes

1. In `contents/3-methodology.tex` (Eq. (1)), the unsimplified expression
   $((0.5 + (0.5(|\log s_t| + \epsilon))^{-1}) - 0.5) \cdot 2^{p_t}$ simplifies to
   $2^{p_t + 1} / (|\log s_t| + \epsilon)$, which agrees with $(4 / (|\log s_t| + \epsilon))^{p_t}$
   for $p_t = 1$ (`rawAutoscaleFactor_eq_autoscaleFactor_one`) but differs whenever $p_t = 2$ and
   $|\log s_t| + \epsilon \ne 2$ (`rawAutoscaleFactor_two_ne_autoscaleFactor_two`).
2. In `contents/4-theoretical-analysis.tex`, the prose states $a_t \in (0, 1]$, which fails when
   $|\log s_t| + \epsilon < 4$ (`not_autoscaleFactor_le_one`,
   `autoscale_counterexample_on_network`).
-/

@[expose] public section

namespace Papers.arxiv_2509_03677

section ZScoreNormalization

variable {ι : Type*} [Fintype ι]

/-- Layer-wise Z-score gradient normalization $(g - \mu_g) / \mathrm{Std}(g)$, totalized to $0$
when $\mathrm{Std}(g) = 0$. -/
noncomputable def zNorm (g : ι → ℝ) (i : ι) : ℝ :=
  ProbabilityTheory.centerVec g i / ProbabilityTheory.unbiasedSampleStdDev g

/-- Definitional unfolding of `zNorm`. -/
lemma zNorm_def (g : ι → ℝ) :
    zNorm g = fun i ↦ ProbabilityTheory.centerVec g i / ProbabilityTheory.unbiasedSampleStdDev g :=
  rfl

/-- Pointwise evaluation of `zNorm`. -/
@[simp]
lemma zNorm_apply (g : ι → ℝ) (i : ι) :
    zNorm g i = ProbabilityTheory.centerVec g i / ProbabilityTheory.unbiasedSampleStdDev g :=
  rfl

/-- Stabilized Z-score gradient normalization $(g - \mu_g) / (\mathrm{Std}(g) + \epsilon)$. -/
noncomputable def regZNorm (ε : ℝ) (g : ι → ℝ) (i : ι) : ℝ :=
  ProbabilityTheory.centerVec g i / (ProbabilityTheory.unbiasedSampleStdDev g + ε)

/-- Definitional unfolding of `regZNorm`. -/
lemma regZNorm_def (ε : ℝ) (g : ι → ℝ) :
    regZNorm ε g =
      fun i ↦ ProbabilityTheory.centerVec g i / (ProbabilityTheory.unbiasedSampleStdDev g + ε) :=
  rfl

/-- Pointwise evaluation of `regZNorm`. -/
@[simp]
lemma regZNorm_apply (ε : ℝ) (g : ι → ℝ) (i : ι) :
    regZNorm ε g i =
      ProbabilityTheory.centerVec g i / (ProbabilityTheory.unbiasedSampleStdDev g + ε) :=
  rfl

/-- Coordinates of `zNorm g` sum to zero. -/
theorem sum_zNorm (g : ι → ℝ) : ∑ i : ι, zNorm g i = 0 := by
  simp only [zNorm_apply, ← Finset.sum_div, ProbabilityTheory.sum_centerVec, zero_div]

/-- Empirical mean of `zNorm g` vanishes. -/
theorem sampleMean_zNorm (g : ι → ℝ) : ProbabilityTheory.sampleMean (zNorm g) = 0 := by
  rw [ProbabilityTheory.sampleMean_apply, sum_zNorm, zero_div]

/-- Coordinates of `regZNorm ε g` sum to zero. -/
theorem sum_regZNorm (ε : ℝ) (g : ι → ℝ) : ∑ i : ι, regZNorm ε g i = 0 := by
  simp only [regZNorm_apply, ← Finset.sum_div, ProbabilityTheory.sum_centerVec, zero_div]

/-- Empirical mean of `regZNorm ε g` vanishes. -/
theorem sampleMean_regZNorm (ε : ℝ) (g : ι → ℝ) :
    ProbabilityTheory.sampleMean (regZNorm ε g) = 0 := by
  rw [ProbabilityTheory.sampleMean_apply, sum_regZNorm, zero_div]

/-- Constant-shift invariance of `zNorm`. -/
theorem zNorm_add_const (g : ι → ℝ) (c : ℝ) : zNorm (fun i ↦ g i + c) = zNorm g := by
  ext i
  rw [zNorm_apply, ProbabilityTheory.centerVec_add_const,
    ProbabilityTheory.unbiasedSampleStdDev_add_const, zNorm_apply]

/-- Constant-shift invariance of `regZNorm`. -/
theorem regZNorm_add_const (ε : ℝ) (g : ι → ℝ) (c : ℝ) :
    regZNorm ε (fun i ↦ g i + c) = regZNorm ε g := by
  ext i
  rw [regZNorm_apply, ProbabilityTheory.centerVec_add_const,
    ProbabilityTheory.unbiasedSampleStdDev_add_const, regZNorm_apply]

/-- Positive scaling invariance of `zNorm`: multiplying a layer's gradient by any $c > 0$
leaves its Z-normalized output completely unchanged. -/
theorem zNorm_const_mul_pos {c : ℝ} (hc : 0 < c) (g : ι → ℝ) :
    zNorm (fun i ↦ c * g i) = zNorm g := by
  ext i
  simp only [zNorm_apply, ProbabilityTheory.centerVec_const_mul,
    ProbabilityTheory.unbiasedSampleStdDev_const_mul, abs_of_pos hc]
  exact mul_div_mul_left _ _ hc.ne'

/-- For any non-constant gradient vector on at least two coordinates, `zNorm g` has fixed
Euclidean norm $\sqrt{|\iota| - 1}$ regardless of how small the gradient magnitude is. -/
theorem norm_toLp_zNorm_eq_sqrt_card_sub_one (hcard : 2 ≤ Fintype.card ι) {g : ι → ℝ}
    (hg : ∃ i j, g i ≠ g j) :
    ‖WithLp.toLp 2 (zNorm g)‖ = √((Fintype.card ι : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hden_pos : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have hvar_ne : ProbabilityTheory.unbiasedSampleVariance g ≠ 0 := by
    rw [ne_eq, ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hcard]
    push Not
    exact hg
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, zNorm_apply, div_pow, ← Finset.sum_div,
    ProbabilityTheory.unbiasedSampleStdDev_sq]
  have hsum : ∑ i : ι, ProbabilityTheory.centerVec g i ^ 2 =
      ProbabilityTheory.unbiasedSampleVariance g * ((Fintype.card ι : ℝ) - 1) := by
    rw [ProbabilityTheory.unbiasedSampleVariance_def]
    simp only [ProbabilityTheory.centerVec_apply]
    exact (div_mul_cancel₀ _ hden_pos.ne').symm
  rw [hsum, mul_div_cancel_left₀ _ hvar_ne]

/-- Exact $1 / \mathrm{Std}(g)$ norm scaling of `zNorm`: on any finite index set, the Euclidean
norm of `zNorm g` equals `centeredL2Norm g / unbiasedSampleStdDev g`. -/
theorem norm_toLp_zNorm_eq_centeredL2Norm_div_std (g : ι → ℝ) :
    ‖WithLp.toLp 2 (zNorm g)‖ =
      ProbabilityTheory.centeredL2Norm g / ProbabilityTheory.unbiasedSampleStdDev g := by
  rw [EuclideanSpace.norm_eq, ProbabilityTheory.centeredL2Norm_apply]
  simp only [Real.norm_eq_abs, sq_abs, zNorm_apply, div_pow, ← Finset.sum_div]
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_sq (ProbabilityTheory.unbiasedSampleStdDev_nonneg g)]

/-- Small-variance amplification of `zNorm`: whenever a non-constant layer has sample standard
deviation $0 < \mathrm{Std}(g) < M^{-1}$, Z-score normalization amplifies the centered $\ell_2$
norm by a factor strictly greater than $M$. -/
theorem zNorm_amplification_of_small_std (hcard : 2 ≤ Fintype.card ι) {g : ι → ℝ}
    (hg : ∃ i j, g i ≠ g j) {M : ℝ} (hM : 0 < M)
    (hstd : ProbabilityTheory.unbiasedSampleStdDev g < 1 / M) :
    M * ProbabilityTheory.centeredL2Norm g < ‖WithLp.toLp 2 (zNorm g)‖ := by
  have hvar_ne : ProbabilityTheory.unbiasedSampleVariance g ≠ 0 := by
    rw [ne_eq, ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hcard]
    push Not
    exact hg
  have hstd_pos : 0 < ProbabilityTheory.unbiasedSampleStdDev g :=
    lt_of_le_of_ne (ProbabilityTheory.unbiasedSampleStdDev_nonneg g)
      (fun h ↦ hvar_ne (by rw [← ProbabilityTheory.unbiasedSampleStdDev_sq, ← h, sq, zero_mul]))
  have hc_pos : 0 < ProbabilityTheory.centeredL2Norm g :=
    (ProbabilityTheory.centeredL2Norm_pos_iff_exists_ne g).mpr hg
  rw [norm_toLp_zNorm_eq_centeredL2Norm_div_std, lt_div_iff₀ hstd_pos]
  have hMstd : M * ProbabilityTheory.unbiasedSampleStdDev g < 1 := by
    have := mul_lt_mul_of_pos_left hstd hM
    rwa [mul_one_div_cancel hM.ne'] at this
  calc
    M * ProbabilityTheory.centeredL2Norm g * ProbabilityTheory.unbiasedSampleStdDev g
      = (M * ProbabilityTheory.unbiasedSampleStdDev g) * ProbabilityTheory.centeredL2Norm g := by
          ring
    _ < 1 * ProbabilityTheory.centeredL2Norm g := mul_lt_mul_of_pos_right hMstd hc_pos
    _ = ProbabilityTheory.centeredL2Norm g := one_mul _

end ZScoreNormalization

section GlobalGradientStats

/-- Eligible layer index set $\mathcal{S}_t = \{l : \mathrm{rank}(G^{(l)}) > 1\}$,
excluding rank-$0$ scalars and rank-$1$ bias vectors. -/
def eligibleLayers {L : ℕ} (rank : Fin L → ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun l ↦ 1 < rank l

/-- Membership characterization for `eligibleLayers`. -/
@[simp]
lemma mem_eligibleLayers_iff {L : ℕ} (rank : Fin L → ℕ) (l : Fin L) :
    l ∈ eligibleLayers rank ↔ 1 < rank l := by
  simp [eligibleLayers]

/-- Canonical coordinate index type across all eligible layers $l \in \mathcal{S}_t$. -/
abbrev EligibleCoord {L : ℕ} (rank : Fin L → ℕ) (ι : Fin L → Type*) : Type _ :=
  (p : {l : Fin L // l ∈ eligibleLayers rank}) × ι p.1

/-- Aggregated gradient vector $\mathbf{g}_t = \bigoplus_{l \in \mathcal{S}_t}
\mathrm{vec}(G^{(l)})$ concatenated across all eligible layers. -/
def aggregatedEligibleGrad {L : ℕ} (rank : Fin L → ℕ) {ι : Fin L → Type*}
    (G : ∀ l : Fin L, ι l → ℝ) (q : EligibleCoord rank ι) : ℝ :=
  G q.1.1 q.2

/-- Definitional unfolding of `aggregatedEligibleGrad`. -/
lemma aggregatedEligibleGrad_def {L : ℕ} (rank : Fin L → ℕ) {ι : Fin L → Type*}
    (G : ∀ l : Fin L, ι l → ℝ) :
    aggregatedEligibleGrad rank G = fun q ↦ G q.1.1 q.2 :=
  rfl

/-- Pointwise evaluation of `aggregatedEligibleGrad`. -/
@[simp]
lemma aggregatedEligibleGrad_apply {L : ℕ} (rank : Fin L → ℕ) {ι : Fin L → Type*}
    (G : ∀ l : Fin L, ι l → ℝ) (q : EligibleCoord rank ι) :
    aggregatedEligibleGrad rank G q = G q.1.1 q.2 :=
  rfl

/-- Global gradient standard deviation $s_t = \mathrm{Std}(\mathbf{g}_t)$ computed over all
coordinates of eligible layers $l \in \mathcal{S}_t$. -/
noncomputable def globalGradStdDev {L : ℕ} (rank : Fin L → ℕ) {ι : Fin L → Type*}
    [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleStdDev (aggregatedEligibleGrad rank G)

/-- Definitional unfolding of `globalGradStdDev`. -/
lemma globalGradStdDev_def {L : ℕ} (rank : Fin L → ℕ) {ι : Fin L → Type*}
    [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ) :
    globalGradStdDev rank G =
      ProbabilityTheory.unbiasedSampleStdDev (aggregatedEligibleGrad rank G) :=
  rfl

/-- `globalGradStdDev` is unconditionally nonnegative. -/
theorem globalGradStdDev_nonneg {L : ℕ} (rank : Fin L → ℕ) {ι : Fin L → Type*}
    [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ) :
    0 ≤ globalGradStdDev rank G :=
  ProbabilityTheory.unbiasedSampleStdDev_nonneg _

/-- Positive homogeneity of `globalGradStdDev`: scaling all layers by $c$ scales $s_t$ by $|c|$. -/
theorem globalGradStdDev_const_mul {L : ℕ} (rank : Fin L → ℕ) {ι : Fin L → Type*}
    [∀ l, Fintype (ι l)] (c : ℝ) (G : ∀ l : Fin L, ι l → ℝ) :
    globalGradStdDev rank (fun l i ↦ c * G l i) = |c| * globalGradStdDev rank G := by
  rw [globalGradStdDev_def, globalGradStdDev_def]
  exact ProbabilityTheory.unbiasedSampleStdDev_const_mul c (aggregatedEligibleGrad rank G)

/-- When no layer has rank $> 1$, `globalGradStdDev` evaluates to $0$. -/
theorem globalGradStdDev_eq_zero_of_no_eligible {L : ℕ} {rank : Fin L → ℕ}
    (hrank : ∀ l, rank l ≤ 1) {ι : Fin L → Type*} [∀ l, Fintype (ι l)]
    (G : ∀ l : Fin L, ι l → ℝ) :
    globalGradStdDev rank G = 0 := by
  have hempty : IsEmpty (EligibleCoord rank ι) := by
    refine ⟨fun q ↦ ?_⟩
    have h1 := (mem_eligibleLayers_iff rank q.1.1).mp q.1.2
    have h2 := hrank q.1.1
    omega
  rw [globalGradStdDev_def, ProbabilityTheory.unbiasedSampleStdDev_def,
    ProbabilityTheory.unbiasedSampleVariance_of_isEmpty, Real.sqrt_zero]

end GlobalGradientStats

section AutoscaleMap

/-- Unsimplified log-std autoscale formula from Eq. (1) of Section 3.2:
$((0.5 + (0.5(|\log s| + \epsilon))^{-1}) - 0.5) \cdot 2^p$. -/
noncomputable def rawAutoscaleFactor (ε s : ℝ) (p : ℕ) : ℝ :=
  ((0.5 + 1 / (0.5 * (|Real.log s| + ε))) - 0.5) * (2 : ℝ) ^ p

/-- Simplified log-std autoscale formula from Section 3.2:
$a(s, p) = (4 / (|\log s| + \epsilon))^p$. -/
noncomputable def autoscaleFactor (ε s : ℝ) (p : ℕ) : ℝ :=
  (4 / (|Real.log s| + ε)) ^ p

/-- Definitional unfolding of `rawAutoscaleFactor`. -/
lemma rawAutoscaleFactor_def (ε s : ℝ) (p : ℕ) :
    rawAutoscaleFactor ε s p =
      ((0.5 + 1 / (0.5 * (|Real.log s| + ε))) - 0.5) * (2 : ℝ) ^ p :=
  rfl

/-- Definitional unfolding of `autoscaleFactor`. -/
lemma autoscaleFactor_def (ε s : ℝ) (p : ℕ) :
    autoscaleFactor ε s p = (4 / (|Real.log s| + ε)) ^ p :=
  rfl

/-- Exact algebraic reduction of `rawAutoscaleFactor`: it equals $2^{p+1} / (|\log s| + \epsilon)$
whenever $|\log s| + \epsilon \ne 0$. -/
theorem rawAutoscaleFactor_eq_div {ε s : ℝ} (h : |Real.log s| + ε ≠ 0) (p : ℕ) :
    rawAutoscaleFactor ε s p = (2 : ℝ) ^ (p + 1) / (|Real.log s| + ε) := by
  rw [rawAutoscaleFactor_def, pow_succ]
  field_simp [h]
  ring

/-- For $p = 1$, `rawAutoscaleFactor` and `autoscaleFactor` agree identically whenever
$|\log s| + \epsilon \ne 0$. -/
theorem rawAutoscaleFactor_eq_autoscaleFactor_one {ε s : ℝ} (h : |Real.log s| + ε ≠ 0) :
    rawAutoscaleFactor ε s 1 = autoscaleFactor ε s 1 := by
  rw [rawAutoscaleFactor_eq_div h 1, autoscaleFactor_def, pow_one]
  norm_num

/-- Positivity of `rawAutoscaleFactor` for every $\epsilon > 0$. -/
theorem rawAutoscaleFactor_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) (p : ℕ) :
    0 < rawAutoscaleFactor ε s p := by
  have hden : 0 < |Real.log s| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  rw [rawAutoscaleFactor_eq_div hden.ne' p]
  positivity

/-- Positivity of `autoscaleFactor` for every $\epsilon > 0$. -/
theorem autoscaleFactor_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) (p : ℕ) :
    0 < autoscaleFactor ε s p := by
  have hden : 0 < |Real.log s| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  rw [autoscaleFactor_def]
  positivity

/-- One-shot adaptive curvature exponent rule $p_t \in \{1, 2\}$ from Eq. (1):
sets $p_t = 1$ for $t \ge 2$ when the initial quadratic autoscale $a_1 < 0.5$, and $p_t = 2$
otherwise (using the unsimplified Eq. (1) initial value). -/
noncomputable def adaptiveExponent (ε s₁ : ℝ) (t : ℕ) : ℕ :=
  if 2 ≤ t ∧ rawAutoscaleFactor ε s₁ 2 < 0.5 then 1 else 2

/-- Definitional unfolding of `adaptiveExponent`. -/
lemma adaptiveExponent_def (ε s₁ : ℝ) (t : ℕ) :
    adaptiveExponent ε s₁ t =
      if 2 ≤ t ∧ rawAutoscaleFactor ε s₁ 2 < 0.5 then 1 else 2 :=
  rfl

/-- At iteration $t = 1$, `adaptiveExponent` selects $p_1 = 2$. -/
@[simp]
lemma adaptiveExponent_one (ε s₁ : ℝ) : adaptiveExponent ε s₁ 1 = 2 := by
  simp [adaptiveExponent_def]

/-- One-shot adaptive curvature exponent rule $p_t \in \{1, 2\}$ using the simplified formula
`autoscaleFactor ε s₁ 2 < 0.5`. -/
noncomputable def adaptiveExponentSimplified (ε s₁ : ℝ) (t : ℕ) : ℕ :=
  if 2 ≤ t ∧ autoscaleFactor ε s₁ 2 < 0.5 then 1 else 2

/-- Definitional unfolding of `adaptiveExponentSimplified`. -/
lemma adaptiveExponentSimplified_def (ε s₁ : ℝ) (t : ℕ) :
    adaptiveExponentSimplified ε s₁ t =
      if 2 ≤ t ∧ autoscaleFactor ε s₁ 2 < 0.5 then 1 else 2 :=
  rfl

/-- At iteration $t = 1$, `adaptiveExponentSimplified` selects $p_1 = 2$. -/
@[simp]
lemma adaptiveExponentSimplified_one (ε s₁ : ℝ) : adaptiveExponentSimplified ε s₁ 1 = 2 := by
  simp [adaptiveExponentSimplified_def]

/-- Full adaptive autoscale multiplier $a_t$ using the simplified autoscale map and one-shot
safeguard exponent. -/
noncomputable def adaptiveAutoscale (ε s₁ s : ℝ) (t : ℕ) : ℝ :=
  autoscaleFactor ε s (adaptiveExponentSimplified ε s₁ t)

/-- Definitional unfolding of `adaptiveAutoscale`. -/
lemma adaptiveAutoscale_def (ε s₁ s : ℝ) (t : ℕ) :
    adaptiveAutoscale ε s₁ s t =
      autoscaleFactor ε s (adaptiveExponentSimplified ε s₁ t) :=
  rfl

/-- `adaptiveExponentSimplified` always lies in $\{1, 2\}$. -/
theorem adaptiveExponentSimplified_bounds (ε s₁ : ℝ) (t : ℕ) :
    1 ≤ adaptiveExponentSimplified ε s₁ t ∧ adaptiveExponentSimplified ε s₁ t ≤ 2 := by
  rw [adaptiveExponentSimplified_def]
  split_ifs <;> omega

/-- `adaptiveAutoscale` is strictly positive for every $\epsilon > 0$. -/
theorem adaptiveAutoscale_pos {ε : ℝ} (hε : 0 < ε) (s₁ s : ℝ) (t : ℕ) :
    0 < adaptiveAutoscale ε s₁ s t :=
  autoscaleFactor_pos hε s _

/-- For $0 < s_1 \le s_2 \le 1$, `autoscaleFactor ε s p` is monotone increasing in $s$: as $s$
decreases toward $0$, $|\log s|$ grows and the scaling factor diminishes. -/
theorem autoscaleFactor_mono_of_le_one {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hs₁ : 0 < s₁)
    (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) (p : ℕ) :
    autoscaleFactor ε s₁ p ≤ autoscaleFactor ε s₂ p := by
  have hlog_le : Real.log s₁ ≤ Real.log s₂ := Real.log_le_log hs₁ hs
  have hlog₂_nonpos : Real.log s₂ ≤ 0 := Real.log_nonpos (hs₁.trans_le hs).le hs₂
  have hlog₁_nonpos : Real.log s₁ ≤ 0 := hlog_le.trans hlog₂_nonpos
  have habs : |Real.log s₂| ≤ |Real.log s₁| := by
    rw [abs_of_nonpos hlog₂_nonpos, abs_of_nonpos hlog₁_nonpos]
    linarith
  have hden₂_pos : 0 < |Real.log s₂| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  rw [autoscaleFactor_def, autoscaleFactor_def]
  gcongr

/-- For $1 \le s_1 \le s_2$, `autoscaleFactor ε s p` is antitone in $s$. -/
theorem autoscaleFactor_anti_of_one_le {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hs₁ : 1 ≤ s₁)
    (hs : s₁ ≤ s₂) (p : ℕ) :
    autoscaleFactor ε s₂ p ≤ autoscaleFactor ε s₁ p := by
  have hs₁_pos : 0 < s₁ := zero_lt_one.trans_le hs₁
  have hlog_le : Real.log s₁ ≤ Real.log s₂ := Real.log_le_log hs₁_pos hs
  have hlog₁_nonneg : 0 ≤ Real.log s₁ := Real.log_nonneg hs₁
  have hlog₂_nonneg : 0 ≤ Real.log s₂ := hlog₁_nonneg.trans hlog_le
  have habs : |Real.log s₁| ≤ |Real.log s₂| := by
    rw [abs_of_nonneg hlog₁_nonneg, abs_of_nonneg hlog₂_nonneg]
    exact hlog_le
  have hden₁_pos : 0 < |Real.log s₁| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  rw [autoscaleFactor_def, autoscaleFactor_def]
  gcongr

/-- One-shot downscaling safeguard: whenever $4 \le |\log s| + \epsilon$, switching from the
quadratic exponent $p = 2$ to the linear exponent $p = 1$ prevents excessive shrinkage,
satisfying $a(s, 2) \le a(s, 1)$. -/
theorem autoscaleFactor_two_le_one_of_four_le {ε s : ℝ} (h : 4 ≤ |Real.log s| + ε) :
    autoscaleFactor ε s 2 ≤ autoscaleFactor ε s 1 := by
  have hden_pos : 0 < |Real.log s| + ε := by linarith
  have hbase_le : 4 / (|Real.log s| + ε) ≤ 1 := (div_le_one hden_pos).mpr h
  have hbase_nonneg : 0 ≤ 4 / (|Real.log s| + ε) := by positivity
  rw [autoscaleFactor_def, autoscaleFactor_def, pow_two, pow_one]
  nlinarith

/-- End-to-end one-shot safeguard property of `adaptiveAutoscale`: whenever $4 \le |\log s| +
\epsilon$, the adaptive autoscale factor never shrinks more aggressively than the quadratic
mapping $p = 2$, i.e., `autoscaleFactor ε s 2 ≤ adaptiveAutoscale ε s₁ s t`. -/
theorem adaptiveAutoscale_ge_two_of_four_le {ε s₁ s : ℝ} (h : 4 ≤ |Real.log s| + ε) (t : ℕ) :
    autoscaleFactor ε s 2 ≤ adaptiveAutoscale ε s₁ s t := by
  rw [adaptiveAutoscale_def, adaptiveExponentSimplified_def]
  split_ifs
  · exact autoscaleFactor_two_le_one_of_four_le h
  · exact le_rfl

/-- Counterexample for Discrepancy 1: for $p = 2$, $s = 1$, and $\epsilon = 10^{-8}$, Eq. (1)
equals $8 \cdot 10^8$ whereas $(4 / (|\log s| + \epsilon))^2 = 16 \cdot 10^{16}$. -/
theorem rawAutoscaleFactor_two_ne_autoscaleFactor_two :
    rawAutoscaleFactor (1e-8) 1 2 ≠ autoscaleFactor (1e-8) 1 2 := by
  rw [rawAutoscaleFactor_def, autoscaleFactor_def, Real.log_one, abs_zero, zero_add]
  norm_num

/-- Counterexample for Discrepancy 2: at $s = 1$ and $\epsilon = 10^{-8}$, the autoscale factor
satisfies $a_t > 1$, refuting the claim $a_t \in (0, 1]$ in Section 4. -/
theorem not_autoscaleFactor_le_one : ¬ (autoscaleFactor (1e-8) 1 2 ≤ 1) := by
  rw [autoscaleFactor_def, Real.log_one, abs_zero, zero_add]
  norm_num

/-- Counterexample for Discrepancy 2 on Eq. (1): at $s = 1$ and $\epsilon = 10^{-8}$,
`rawAutoscaleFactor` also exceeds $1$. -/
theorem not_rawAutoscaleFactor_le_one : ¬ (rawAutoscaleFactor (1e-8) 1 2 ≤ 1) := by
  rw [rawAutoscaleFactor_def, Real.log_one, abs_zero, zero_add]
  norm_num

/-- Concrete multi-layer network realization of Discrepancies 1 and 2: on a 2-layer network with
a rank-2 weight matrix (`Fin 3 × Fin 3`) and a rank-1 bias vector (`Fin 3`) whose eligible
gradient entries are four $+1$s, four $-1$s, and one $0$, the global unbiased standard deviation
equals $s_1 = 1$. At the paper's stabilizer $\epsilon = 10^{-8}$ and iteration $t = 1$
($p_1 = 2$), Eq. (1) disagrees with $(4 / (|\log s_1| + \epsilon))^{p_1}$, and both expressions
strictly exceed $1$. -/
theorem autoscale_counterexample_on_network :
    let rank : Fin 2 → ℕ := ![2, 1]
    let ι : Fin 2 → Type := fun l ↦ match l with
      | ⟨0, _⟩ => Fin 3 × Fin 3
      | ⟨1, _⟩ => Fin 3
    let _ : ∀ l : Fin 2, Fintype (ι l) := fun l ↦ match l with
      | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 3 × Fin 3))
      | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 3))
    let G : ∀ l : Fin 2, ι l → ℝ := fun l ↦ match l with
      | ⟨0, _⟩ => fun q ↦
          if q.1 = 0 then (1 : ℝ)
          else if q.1 = 1 then (-1 : ℝ)
          else if q.2 = 0 then (1 : ℝ)
          else if q.2 = 1 then (-1 : ℝ)
          else (0 : ℝ)
      | ⟨1, _⟩ => fun _ ↦ (7 : ℝ)
    let s := globalGradStdDev rank G
    s = 1 ∧
      rawAutoscaleFactor (1e-8) s (adaptiveExponent (1e-8) s 1) ≠
        adaptiveAutoscale (1e-8) s s 1 ∧
      ¬ (adaptiveAutoscale (1e-8) s s 1 ≤ 1) ∧
      ¬ (rawAutoscaleFactor (1e-8) s (adaptiveExponent (1e-8) s 1) ≤ 1) := by
  dsimp only
  let rank : Fin 2 → ℕ := ![2, 1]
  let ι : Fin 2 → Type := fun l ↦ match l with
    | ⟨0, _⟩ => Fin 3 × Fin 3
    | ⟨1, _⟩ => Fin 3
  let _ : ∀ l : Fin 2, Fintype (ι l) := fun l ↦ match l with
    | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 3 × Fin 3))
    | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 3))
  let G : ∀ l : Fin 2, ι l → ℝ := fun l ↦ match l with
    | ⟨0, _⟩ => fun q ↦
        if q.1 = 0 then (1 : ℝ)
        else if q.1 = 1 then (-1 : ℝ)
        else if q.2 = 0 then (1 : ℝ)
        else if q.2 = 1 then (-1 : ℝ)
        else (0 : ℝ)
    | ⟨1, _⟩ => fun _ ↦ (7 : ℝ)
  have h0 : (0 : Fin 2) ∈ eligibleLayers rank := by simp [rank]
  have h1 : (1 : Fin 2) ∉ eligibleLayers rank := by simp [rank]
  let e : (Fin 3 × Fin 3) ≃ EligibleCoord rank ι :=
    { toFun := fun q ↦ ⟨⟨0, h0⟩, q⟩
      invFun := fun p ↦ match p with
        | ⟨⟨⟨0, _⟩, _⟩, q⟩ => q
        | ⟨⟨⟨1, _⟩, hl⟩, _⟩ => absurd hl h1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ match p with
        | ⟨⟨⟨0, _⟩, _⟩, _⟩ => rfl
        | ⟨⟨⟨1, _⟩, hl⟩, _⟩ => absurd hl h1 }
  have hs : globalGradStdDev rank G = 1 := by
    rw [globalGradStdDev_def, ← ProbabilityTheory.unbiasedSampleStdDev_comp_equiv e]
    rw [ProbabilityTheory.unbiasedSampleStdDev_def, ProbabilityTheory.unbiasedSampleVariance_def]
    have hmean : ProbabilityTheory.sampleMean (aggregatedEligibleGrad rank G ∘ e) = 0 := by
      rw [ProbabilityTheory.sampleMean_apply]
      have hsum : ∑ x : Fin 3 × Fin 3, (aggregatedEligibleGrad rank G ∘ e) x = 0 := by
        rw [Fintype.sum_prod_type]
        simp [e, G, Fin.sum_univ_three]
      rw [hsum, zero_div]
    rw [hmean]
    have hsq : ∑ x : Fin 3 × Fin 3, ((aggregatedEligibleGrad rank G ∘ e) x - 0) ^ 2 = 8 := by
      rw [Fintype.sum_prod_type]
      simp [e, G, Fin.sum_univ_three]
      norm_num
    rw [hsq]
    have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
    rw [hcard]
    norm_num
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [hs, adaptiveExponent_one, adaptiveAutoscale_def, adaptiveExponentSimplified_one]
    exact rawAutoscaleFactor_two_ne_autoscaleFactor_two
  · rw [hs, adaptiveAutoscale_def, adaptiveExponentSimplified_one]
    exact not_autoscaleFactor_le_one
  · rw [hs, adaptiveExponent_one]
    exact not_rawAutoscaleFactor_le_one

end AutoscaleMap

end Papers.arxiv_2509_03677
