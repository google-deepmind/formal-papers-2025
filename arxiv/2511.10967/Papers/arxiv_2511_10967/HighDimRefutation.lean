module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Zhang, James C. Spall,
   "Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm",
   arXiv:2511.10967 (v2), https://arxiv.org/abs/2511.10967v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10967.HighDimStandardGaussian
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Refutation of Literal Theorem 4.3

This module constructs the explicit oscillating-Gaussian counterexample family
$p_{K, i}(x) \propto \exp\bigl(-x^2 / 2 + \cos(K \cdot 2^i x) / (K \cdot 2^i)\bigr)$
(`oscillatingGaussian`) and proves a standard-Lean-axioms disproof of the literal
statement of Theorem 4.3 (`\label{0.23}`, `root.tex:489-519`) of `arXiv:2511.10967v2`:

1. **Counterexample family `oscillatingGaussian`**: every component $p_{1000, i}$ is a symmetric,
   strictly positive $C^2$ (indeed $C^\infty$) probability density with finite variance bounded
   uniformly below by $e^{-2/1000} > 0$, strictly positive Fisher information with
   $\bar m_d \to \bar m = 3/2 \in (0, \infty)$, and finite moments
   $\mathbb{E}_{p_i}[((\log p_i)')^2]$, $\mathbb{E}_{p_i}[|(\log p_i)'|^3]$, and
   $\mathbb{E}_{p_i}[|(\log p_i)''|]$.
2. **Product-density sandwich and asymptotic gap**: because
   $\sum_{i=0}^{d-1} 2 / (1000 \cdot 2^i) \le 1 / 250$ uniformly in $d$, the product density
   $\pi_d$ stays within $e^{\pm 1/250}$ of the standard Gaussian product density, so its
   accepted-increment rate matches $\bar m = 1$ rather than $\bar m = 3/2$. Consequently, at
   $\ell = 2$ and $\bar m = 3/2$, the scaled diagonal remainder satisfies
   $d\,(R_d)_{00} \le -1/100$ for all sufficiently large $d$
   (`eventually_oscillatingGaussian_remainder_le`).
3. **Disproof theorems**: `not_theorem43_diagonal_remainder` (existential form) and
   `not_theorem43_literal` (negated-`∀` form) refute the literal diagonal remainder claim
   $(R_d)_{ii} = o(d^{-1})$ of Theorem 4.3 under every standing and local hypothesis stated in
   `root.tex:489-519`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Complex
open scoped Topology ENNReal NNReal Matrix

namespace Papers.arxiv_2511_10967

/-! ### Counterexample family `oscillatingGaussian` and disproof of Theorem 4.3 -/

/-- Unnormalized oscillating Gaussian weight
$w_{K, i}(x) = \exp\bigl(-\frac{x^2}{2} + \frac{\cos(K \cdot 2^i x)}{K \cdot 2^i}\bigr)$. -/
def oscWeight (K : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 / 2) + Real.cos (K * (2 : ℝ) ^ i * x) / (K * (2 : ℝ) ^ i))

/-- Definitional formula for `oscWeight`. -/
theorem oscWeight_def (K : ℝ) (i : ℕ) :
    oscWeight K i = fun x : ℝ ↦
      Real.exp (-(x ^ 2 / 2) + Real.cos (K * (2 : ℝ) ^ i * x) / (K * (2 : ℝ) ^ i)) := by rfl

/-- Pointwise evaluation of `oscWeight`. -/
@[simp, grind =]
theorem oscWeight_apply (K : ℝ) (i : ℕ) (x : ℝ) :
    oscWeight K i x =
      Real.exp (-(x ^ 2 / 2) + Real.cos (K * (2 : ℝ) ^ i * x) / (K * (2 : ℝ) ^ i)) := by rfl

/-- Normalization constant $Z_{K, i} = \int_{\mathbb{R}} w_{K, i}(x)\,\mathrm{d}x$ of the
oscillating Gaussian family. -/
def oscNormConst (K : ℝ) (i : ℕ) : ℝ := ∫ x : ℝ, oscWeight K i x

/-- Definitional formula for `oscNormConst`. -/
theorem oscNormConst_def (K : ℝ) (i : ℕ) :
    oscNormConst K i = ∫ x : ℝ, oscWeight K i x := by rfl

/-- Oscillating Gaussian univariate density $p_{K, i}(x) = w_{K, i}(x) / Z_{K, i}$ providing a
counterexample to literal Theorem 4.3 (`\label{0.23}`, `root.tex:489-519`). -/
def oscillatingGaussian (K : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  oscWeight K i x / oscNormConst K i

/-- Definitional formula for `oscillatingGaussian`. -/
theorem oscillatingGaussian_def (K : ℝ) (i : ℕ) :
    oscillatingGaussian K i = fun x : ℝ ↦ oscWeight K i x / oscNormConst K i := by rfl

/-- Pointwise evaluation of `oscillatingGaussian`. -/
@[simp, grind =]
theorem oscillatingGaussian_apply (K : ℝ) (i : ℕ) (x : ℝ) :
    oscillatingGaussian K i x = oscWeight K i x / oscNormConst K i := by rfl

private lemma oscWeight_bounds {K : ℝ} (hK : 0 < K) (i : ℕ) (x : ℝ) :
    Real.exp (-1 / (K * (2 : ℝ) ^ i)) * (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x) ≤
        oscWeight K i x ∧
      oscWeight K i x ≤
        Real.exp (1 / (K * (2 : ℝ) ^ i)) * (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x) := by
  have hω : 0 < K * (2 : ℝ) ^ i := mul_pos hK (pow_pos two_pos i)
  have hcos1 : -1 ≤ Real.cos (K * (2 : ℝ) ^ i * x) := Real.neg_one_le_cos _
  have hcos2 : Real.cos (K * (2 : ℝ) ^ i * x) ≤ 1 := Real.cos_le_one _
  have hγ : Real.sqrt (2 * Real.pi) * gaussianTarget 0 x = Real.exp (-(x ^ 2 / 2)) := by
    rw [gaussianTarget_apply, sub_zero, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    congr 1; ring
  rw [oscWeight_apply, hγ, ← Real.exp_add, ← Real.exp_add]
  constructor
  · refine Real.exp_le_exp.mpr ?_
    have hdiv : -1 / (K * (2 : ℝ) ^ i) ≤ Real.cos (K * (2 : ℝ) ^ i * x) / (K * (2 : ℝ) ^ i) :=
      div_le_div_of_nonneg_right hcos1 hω.le
    linarith
  · refine Real.exp_le_exp.mpr ?_
    have hdiv : Real.cos (K * (2 : ℝ) ^ i * x) / (K * (2 : ℝ) ^ i) ≤ 1 / (K * (2 : ℝ) ^ i) :=
      div_le_div_of_nonneg_right hcos2 hω.le
    linarith

private lemma integrable_oscWeight {K : ℝ} (hK : 0 < K) (i : ℕ) :
    Integrable (oscWeight K i) volume := by
  have hcont : Continuous (oscWeight K i) := by
    rw [oscWeight_def]; fun_prop
  have hdom : Integrable (fun x : ℝ ↦
      Real.exp (1 / (K * (2 : ℝ) ^ i)) * (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x)) volume :=
    ((isProbDensity_gaussianTarget 0).integrable.const_mul _).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ oscWeight K i x := by rw [oscWeight_apply]; exact (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  exact (oscWeight_bounds hK i x).2

private lemma oscNormConst_bounds {K : ℝ} (hK : 0 < K) (i : ℕ) :
    Real.exp (-1 / (K * (2 : ℝ) ^ i)) * Real.sqrt (2 * Real.pi) ≤ oscNormConst K i ∧
      oscNormConst K i ≤ Real.exp (1 / (K * (2 : ℝ) ^ i)) * Real.sqrt (2 * Real.pi) := by
  rw [oscNormConst_def]
  have hπ := isProbDensity_gaussianTarget 0
  have h1 : (∫ x : ℝ,
      Real.exp (-1 / (K * (2 : ℝ) ^ i)) * (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x)) =
      Real.exp (-1 / (K * (2 : ℝ) ^ i)) * Real.sqrt (2 * Real.pi) := by
    rw [integral_const_mul, integral_const_mul, hπ.integral_eq_one, mul_one]
  have h2 : (∫ x : ℝ,
      Real.exp (1 / (K * (2 : ℝ) ^ i)) * (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x)) =
      Real.exp (1 / (K * (2 : ℝ) ^ i)) * Real.sqrt (2 * Real.pi) := by
    rw [integral_const_mul, integral_const_mul, hπ.integral_eq_one, mul_one]
  constructor
  · rw [← h1]
    exact integral_mono ((hπ.integrable.const_mul _).const_mul _) (integrable_oscWeight hK i)
      fun x ↦ (oscWeight_bounds hK i x).1
  · rw [← h2]
    exact integral_mono (integrable_oscWeight hK i) ((hπ.integrable.const_mul _).const_mul _)
      fun x ↦ (oscWeight_bounds hK i x).2

/-- Uniform lower sandwich for `oscillatingGaussian`:
$e^{-2 / (K \cdot 2^i)}\,\pi_{\mathrm{g}}(x \mid 0) \le p_{K, i}(x)$. -/
theorem oscillatingGaussian_ge {K : ℝ} (hK : 0 < K) (i : ℕ) (x : ℝ) :
    Real.exp (-2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x ≤ oscillatingGaussian K i x := by
  have hb_w := (oscWeight_bounds hK i x).1
  have hb_Z := oscNormConst_bounds hK i
  have hZ_pos : 0 < oscNormConst K i := lt_of_lt_of_le (by positivity) hb_Z.1
  rw [oscillatingGaussian_apply, le_div_iff₀ hZ_pos]
  calc
    Real.exp (-2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x * oscNormConst K i
      ≤ Real.exp (-2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x *
          (Real.exp (1 / (K * (2 : ℝ) ^ i)) * Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hb_Z.2
          (mul_nonneg (Real.exp_pos _).le (gaussianTarget_pos 0 x).le)
    _ = Real.exp (-1 / (K * (2 : ℝ) ^ i)) * (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x) := by
        have hexp : Real.exp (-2 / (K * (2 : ℝ) ^ i)) * Real.exp (1 / (K * (2 : ℝ) ^ i)) =
            Real.exp (-1 / (K * (2 : ℝ) ^ i)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (-2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x *
              (Real.exp (1 / (K * (2 : ℝ) ^ i)) * Real.sqrt (2 * Real.pi))
            = (Real.exp (-2 / (K * (2 : ℝ) ^ i)) * Real.exp (1 / (K * (2 : ℝ) ^ i))) *
                (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x) := by ring
          _ = Real.exp (-1 / (K * (2 : ℝ) ^ i)) *
                (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x) := by rw [hexp]
    _ ≤ oscWeight K i x := hb_w

/-- Uniform upper sandwich for `oscillatingGaussian`:
$p_{K, i}(x) \le e^{2 / (K \cdot 2^i)}\,\pi_{\mathrm{g}}(x \mid 0)$. -/
theorem oscillatingGaussian_le {K : ℝ} (hK : 0 < K) (i : ℕ) (x : ℝ) :
    oscillatingGaussian K i x ≤ Real.exp (2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x := by
  have hb_w := (oscWeight_bounds hK i x).2
  have hb_Z := oscNormConst_bounds hK i
  have hZ_pos : 0 < oscNormConst K i := lt_of_lt_of_le (by positivity) hb_Z.1
  rw [oscillatingGaussian_apply, div_le_iff₀ hZ_pos]
  calc
    oscWeight K i x
      ≤ Real.exp (1 / (K * (2 : ℝ) ^ i)) * (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x) := hb_w
    _ = Real.exp (2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x *
          (Real.exp (-1 / (K * (2 : ℝ) ^ i)) * Real.sqrt (2 * Real.pi)) := by
        have hexp : Real.exp (2 / (K * (2 : ℝ) ^ i)) * Real.exp (-1 / (K * (2 : ℝ) ^ i)) =
            Real.exp (1 / (K * (2 : ℝ) ^ i)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (1 / (K * (2 : ℝ) ^ i)) * (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x)
            = (Real.exp (2 / (K * (2 : ℝ) ^ i)) * Real.exp (-1 / (K * (2 : ℝ) ^ i))) *
                (Real.sqrt (2 * Real.pi) * gaussianTarget 0 x) := by rw [hexp]
          _ = Real.exp (2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x *
                (Real.exp (-1 / (K * (2 : ℝ) ^ i)) * Real.sqrt (2 * Real.pi)) := by ring
    _ ≤ Real.exp (2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x * oscNormConst K i :=
        mul_le_mul_of_nonneg_left hb_Z.1
          (mul_nonneg (Real.exp_pos _).le (gaussianTarget_pos 0 x).le)

/-- Strict positivity of `oscillatingGaussian K i x` for $K > 0$. -/
theorem oscillatingGaussian_pos {K : ℝ} (hK : 0 < K) (i : ℕ) (x : ℝ) :
    0 < oscillatingGaussian K i x :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (gaussianTarget_pos 0 x))
    (oscillatingGaussian_ge hK i x)

/-- Symmetry about $0$ of `oscillatingGaussian K i`. -/
theorem isSymmetric0_oscillatingGaussian (K : ℝ) (i : ℕ) :
    IsSymmetric0 (oscillatingGaussian K i) :=
  isSymmetric0_iff.mpr fun x ↦ by
    simp only [oscillatingGaussian_apply, oscWeight_apply, neg_sq, mul_neg, Real.cos_neg]

/-- `oscillatingGaussian K i` is $C^2$ (indeed $C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_oscillatingGaussian (K : ℝ) (i : ℕ) :
    ContDiff ℝ 2 (oscillatingGaussian K i) := by
  rw [oscillatingGaussian_def]
  simp_rw [oscWeight_apply]
  fun_prop

/-- `oscillatingGaussian K i` satisfies `IsTargetDensity` for every $K > 0$ and
$i \in \mathbb{N}$. -/
theorem isTargetDensity_oscillatingGaussian {K : ℝ} (hK : 0 < K) (i : ℕ) :
    IsTargetDensity (oscillatingGaussian K i) := by
  have hZ_pos : 0 < oscNormConst K i := lt_of_lt_of_le (by positivity) (oscNormConst_bounds hK i).1
  have hcont : Continuous (oscillatingGaussian K i) :=
    (contDiff_oscillatingGaussian K i).continuous
  have hint : Integrable (oscillatingGaussian K i) volume :=
    (integrable_oscWeight hK i).div_const _
  have hprob : IsProbDensity (oscillatingGaussian K i) := by
    refine ⟨hcont.measurable, fun x ↦ (oscillatingGaussian_pos hK i x).le, hint, ?_⟩
    rw [oscillatingGaussian_def, integral_div, ← oscNormConst_def, div_self hZ_pos.ne']
  have hπ := isTargetDensity_gaussianTarget 0
  refine ⟨hprob, ?_, ?_⟩
  · refine (hπ.integrable_mul_id.norm.const_mul (Real.exp (2 / (K * (2 : ℝ) ^ i)))).mono'
      (continuous_id.mul hcont).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (oscillatingGaussian_pos hK i x).le,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianTarget_pos 0 x).le]
    have hle := oscillatingGaussian_le hK i x
    calc
      |x| * oscillatingGaussian K i x
        ≤ |x| * (Real.exp (2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg x)
      _ = Real.exp (2 / (K * (2 : ℝ) ^ i)) * (|x| * gaussianTarget 0 x) := by ring
  · refine (hπ.integrable_mul_sq.const_mul (Real.exp (2 / (K * (2 : ℝ) ^ i)))).mono'
      ((continuous_pow 2).mul hcont).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (oscillatingGaussian_pos hK i x).le)]
    calc
      x ^ 2 * oscillatingGaussian K i x
        ≤ x ^ 2 * (Real.exp (2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x) :=
          mul_le_mul_of_nonneg_left (oscillatingGaussian_le hK i x) (sq_nonneg x)
      _ = Real.exp (2 / (K * (2 : ℝ) ^ i)) * (x ^ 2 * gaussianTarget 0 x) := by ring

/-- Uniform positive lower bound on the variance of `oscillatingGaussian K i`:
$e^{-2/K} \le \mathrm{Var}_{p_{K,i}}(X)$. -/
theorem targetVar_oscillatingGaussian_ge {K : ℝ} (hK : 0 < K) (i : ℕ) :
    Real.exp (-2 / K) ≤ targetVar (oscillatingGaussian K i) := by
  have hmean : targetMean (oscillatingGaussian K i) = 0 := by
    rw [targetMean_def]
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun x : ℝ ↦ x * oscillatingGaussian K i x) volume
    have hflip : (fun x : ℝ ↦ (-x) * oscillatingGaussian K i (-x)) =
        fun x : ℝ ↦ -(x * oscillatingGaussian K i x) := by
      ext x
      rw [(isSymmetric0_iff.mp (isSymmetric0_oscillatingGaussian K i)) x]
      ring
    rw [hflip, integral_neg] at hneg
    linarith
  rw [targetVar_def, hmean]
  simp only [sub_zero]
  have hω_ge : K ≤ K * (2 : ℝ) ^ i := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith
  have hexp_ge : Real.exp (-2 / K) ≤ Real.exp (-2 / (K * (2 : ℝ) ^ i)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 2 / (K * (2 : ℝ) ^ i) ≤ 2 / K :=
      div_le_div_of_nonneg_left (by norm_num) hK hω_ge
    have h2 : -2 / K = -(2 / K) := by ring
    have h3 : -2 / (K * (2 : ℝ) ^ i) = -(2 / (K * (2 : ℝ) ^ i)) := by ring
    linarith
  have hvar_std : (∫ x : ℝ, x ^ 2 * gaussianTarget 0 x) = 1 := by
    have h := targetVar_gaussianTarget 0
    simp only [targetVar_def, targetMean_gaussianTarget, sub_zero] at h
    exact h
  have hlow : Real.exp (-2 / (K * (2 : ℝ) ^ i)) ≤
      ∫ x : ℝ, x ^ 2 * oscillatingGaussian K i x := by
    have h1 : Real.exp (-2 / (K * (2 : ℝ) ^ i)) =
        ∫ x : ℝ, Real.exp (-2 / (K * (2 : ℝ) ^ i)) * (x ^ 2 * gaussianTarget 0 x) := by
      rw [integral_const_mul, hvar_std, mul_one]
    rw [h1]
    refine integral_mono
      ((isTargetDensity_gaussianTarget 0).integrable_mul_sq.const_mul _)
      (isTargetDensity_oscillatingGaussian hK i).integrable_mul_sq fun x ↦ ?_
    have hge := oscillatingGaussian_ge hK i x
    calc
      Real.exp (-2 / (K * (2 : ℝ) ^ i)) * (x ^ 2 * gaussianTarget 0 x)
        = x ^ 2 * (Real.exp (-2 / (K * (2 : ℝ) ^ i)) * gaussianTarget 0 x) := by ring
      _ ≤ x ^ 2 * oscillatingGaussian K i x := mul_le_mul_of_nonneg_left hge (sq_nonneg x)
  exact hexp_ge.trans hlow

private lemma deriv_log_oscillatingGaussian {K : ℝ} (hK : 0 < K) (i : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.log (oscillatingGaussian K i t)) x =
      -x - Real.sin (K * (2 : ℝ) ^ i * x) := by
  have hω : K * (2 : ℝ) ^ i ≠ 0 := (mul_pos hK (pow_pos two_pos i)).ne'
  have hZ_pos : 0 < oscNormConst K i := lt_of_lt_of_le (by positivity) (oscNormConst_bounds hK i).1
  have hlog : (fun t : ℝ ↦ Real.log (oscillatingGaussian K i t)) =
      fun t : ℝ ↦
        -(t ^ 2 / 2) + Real.cos (K * (2 : ℝ) ^ i * t) / (K * (2 : ℝ) ^ i) -
          Real.log (oscNormConst K i) := by
    ext t
    rw [oscillatingGaussian_apply, oscWeight_apply, Real.log_div (Real.exp_ne_zero _) hZ_pos.ne',
      Real.log_exp]
  rw [hlog]
  have hd1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x :=
    (((hasDerivAt_id x).pow 2).div_const 2).neg.congr_deriv (by simp)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.cos (K * (2 : ℝ) ^ i * t) / (K * (2 : ℝ) ^ i))
      (-Real.sin (K * (2 : ℝ) ^ i * x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ K * (2 : ℝ) ^ i * t) (K * (2 : ℝ) ^ i) x := by
      simpa using (hasDerivAt_id x).const_mul (K * (2 : ℝ) ^ i)
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (K * (2 : ℝ) ^ i * t))
        (-Real.sin (K * (2 : ℝ) ^ i * x) * (K * (2 : ℝ) ^ i)) x :=
      (Real.hasDerivAt_cos _).comp x hlin
    exact (hcos.div_const (K * (2 : ℝ) ^ i)).congr_deriv (by field_simp [hω])
  exact (((hd1.add hd2).sub (hasDerivAt_const x _)).congr_deriv (by ring)).deriv

private lemma deriv_deriv_log_oscillatingGaussian {K : ℝ} (hK : 0 < K) (i : ℕ) (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.log (oscillatingGaussian K i t))) x =
      -1 - K * (2 : ℝ) ^ i * Real.cos (K * (2 : ℝ) ^ i * x) := by
  have heq : deriv (fun t : ℝ ↦ Real.log (oscillatingGaussian K i t)) =
      fun t : ℝ ↦ -t - Real.sin (K * (2 : ℝ) ^ i * t) :=
    funext (deriv_log_oscillatingGaussian hK i)
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ ↦ K * (2 : ℝ) ^ i * t) (K * (2 : ℝ) ^ i) x := by
    simpa using (hasDerivAt_id x).const_mul (K * (2 : ℝ) ^ i)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (K * (2 : ℝ) ^ i * t))
      (Real.cos (K * (2 : ℝ) ^ i * x) * (K * (2 : ℝ) ^ i)) x :=
    (Real.hasDerivAt_sin _).comp x hlin
  exact (((hasDerivAt_id x).neg.sub hsin).congr_deriv (by ring)).deriv

private lemma integral_cos_gaussianReal_zero_one (t : ℝ) :
    (∫ x : ℝ, Real.cos (t * x) ∂gaussianReal 0 1) = Real.exp (-t ^ 2 / 2) := by
  have hcf := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at hcf
  have hre := congr_arg Complex.re hcf
  have hint_c : Integrable (fun x : ℝ ↦ cexp (↑t * ↑x * I)) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    have heq : (t : ℂ) * ↑x * I = ↑(t * x) * I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hre_int : (∫ x : ℝ, cexp (↑t * ↑x * I) ∂gaussianReal 0 1).re =
      ∫ x : ℝ, (cexp (↑t * ↑x * I)).re ∂gaussianReal 0 1 :=
    (integral_re hint_c).symm
  rw [hre_int] at hre
  have hfun : (fun x : ℝ ↦ (cexp (↑t * ↑x * I)).re) = fun x : ℝ ↦ Real.cos (t * x) := by
    ext x
    have heq : (t : ℂ) * ↑x * I = ↑(t * x) * I := by push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_re]
  rw [hfun] at hre
  have hrhs : (cexp (↑t * 0 * I - ↑(1 : ℝ≥0) * ↑t ^ 2 / 2)).re = Real.exp (-t ^ 2 / 2) := by
    have heq : (t : ℂ) * 0 * I - ↑(1 : ℝ≥0) * ↑t ^ 2 / 2 = ↑(-t ^ 2 / 2 : ℝ) := by
      push_cast; ring
    rw [heq, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact hre.trans hrhs

private lemma integral_mul_sin_gaussianReal_zero_one (t : ℝ) :
    (∫ x : ℝ, x * Real.sin (t * x) ∂gaussianReal 0 1) = t * Real.exp (-t ^ 2 / 2) := by
  have hd_int : HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, Real.cos (s * x) ∂gaussianReal 0 1)
      (∫ x : ℝ, -x * Real.sin (t * x) ∂gaussianReal 0 1) t := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
      (F := fun s x : ℝ ↦ Real.cos (s * x))
      (F' := fun s x : ℝ ↦ -x * Real.sin (s * x))
      (bound := fun x : ℝ ↦ |x|)
      (s := univ) (x₀ := t) univ_mem
      (Eventually.of_forall fun s ↦ by fun_prop)
      ((integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
      (by fun_prop)
      (ae_of_all _ fun x s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _))
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
      (ae_of_all _ fun x s _ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ r * x) x s := by
          simpa using (hasDerivAt_id s).mul_const x
        exact ((Real.hasDerivAt_cos _).comp s hlin).congr_deriv (by ring))
    exact h.2
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t :=
      (((hasDerivAt_id t).pow 2).neg.div_const 2).congr_deriv (by simp; ring)
    exact (h1.exp).congr_deriv (by ring)
  have heq_fn : (fun s : ℝ ↦ ∫ x : ℝ, Real.cos (s * x) ∂gaussianReal 0 1) =
      fun s : ℝ ↦ Real.exp (-s ^ 2 / 2) := funext integral_cos_gaussianReal_zero_one
  rw [heq_fn] at hd_int
  have huniq := hd_int.unique hd_exp
  have hneg : (∫ x : ℝ, -x * Real.sin (t * x) ∂gaussianReal 0 1) =
      -(∫ x : ℝ, x * Real.sin (t * x) ∂gaussianReal 0 1) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  linarith

private lemma integral_score_sq_gaussianStd (ω : ℝ) :
    (∫ x : ℝ, (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) =
      3 / 2 + 2 * ω * Real.exp (-ω ^ 2 / 2) - (1 / 2 : ℝ) * Real.exp (-2 * ω ^ 2) := by
  have hbridge : (∫ x : ℝ, (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) =
      ∫ x : ℝ, (x + Real.sin (ω * x)) ^ 2 ∂gaussianReal 0 1 := by
    rw [integral_gaussianReal_eq_integral_smul (μ := 0) one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [gaussianTarget_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
  rw [hbridge]
  have hexp : (fun x : ℝ ↦ (x + Real.sin (ω * x)) ^ 2) =
      fun x : ℝ ↦ (x ^ 2 + 2 * (x * Real.sin (ω * x))) +
        ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (2 * ω * x)) := by
    ext x
    have hcos : Real.cos (2 * ω * x) = 1 - 2 * (Real.sin (ω * x)) ^ 2 := by
      have h := Real.cos_two_mul (ω * x)
      have hsc := Real.sin_sq_add_cos_sq (ω * x)
      have harg : 2 * ω * x = 2 * (ω * x) := by ring
      rw [harg, h]
      linarith
    linarith
  have hi1 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  have hi2 : Integrable (fun x : ℝ ↦ 2 * (x * Real.sin (ω * x))) (gaussianReal 0 1) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul 2).mono'
      (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)) (by norm_num)
  have hi3 : Integrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) (gaussianReal 0 1) := integrable_const _
  have hi4 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * ω * x)) (gaussianReal 0 1) :=
    (integrable_const (1 / 2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _))
  have hi12 : Integrable (fun x : ℝ ↦ x ^ 2 + 2 * (x * Real.sin (ω * x))) (gaussianReal 0 1) :=
    hi1.add hi2
  have hi34 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (2 * ω * x))
      (gaussianReal 0 1) :=
    hi3.sub hi4
  rw [hexp, integral_add hi12 hi34, integral_add hi1 hi2, integral_sub hi3 hi4,
    integral_const_mul, integral_const_mul, integral_const,
    TauCeti.Probability.integral_sq_gaussianReal, integral_mul_sin_gaussianReal_zero_one,
    integral_cos_gaussianReal_zero_one]
  simp only [NNReal.coe_one, sq, zero_mul, add_zero, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]
  have hpow : -(2 * ω * (2 * ω)) / 2 = -2 * (ω * ω) := by ring
  rw [hpow]
  ring

/-- Every `oscillatingGaussian K i` ($K > 0$) has strictly positive Fisher information, and
its Fisher information satisfies $m_{K, i} \to 3/2$ as $i \to \infty$. -/
theorem fisherInfo_oscillatingGaussian_pos {K : ℝ} (hK : 0 < K) (i : ℕ) :
    0 < fisherInfo (oscillatingGaussian K i) := by
  set ω : ℝ := K * (2 : ℝ) ^ i
  have hω : 0 < ω := mul_pos hK (pow_pos two_pos i)
  have hI_ge : 1 ≤ ∫ x : ℝ, (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x := by
    rw [integral_score_sq_gaussianStd]
    have h1 : 0 ≤ 2 * ω * Real.exp (-ω ^ 2 / 2) := by positivity
    have h2 : Real.exp (-2 * ω ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ω])
    linarith
  have hint_std : Integrable (fun x : ℝ ↦ (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x)
      volume := by
    have hdom := ((isTargetDensity_gaussianTarget 0).integrable_mul_sq.add
      (isProbDensity_gaussianTarget 0).integrable).const_mul 2
    refine hdom.mono' (by
      have hc : Continuous (fun x : ℝ ↦ (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) := by
        simp_rw [gaussianTarget_apply]; fun_prop
      exact hc.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hπ := (gaussianTarget_pos 0 x).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hπ)]
    have hsq : (x + Real.sin (ω * x)) ^ 2 ≤ 2 * (x ^ 2 + 1) := by
      have hs : (Real.sin (ω * x)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith [sq_nonneg (x - Real.sin (ω * x))]
    dsimp only [Pi.add_apply]
    calc
      (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x
        ≤ (2 * (x ^ 2 + 1)) * gaussianTarget 0 x := mul_le_mul_of_nonneg_right hsq hπ
      _ = 2 * (x ^ 2 * gaussianTarget 0 x + gaussianTarget 0 x) := by ring
  have hint_osc : Integrable (fun x : ℝ ↦
      (deriv (fun t ↦ Real.log (oscillatingGaussian K i t)) x) ^ 2 *
        oscillatingGaussian K i x) volume := by
    simp_rw [deriv_log_oscillatingGaussian hK i]
    have hdom := hint_std.const_mul (Real.exp (2 / ω))
    refine hdom.mono' (by
      have hc : Continuous (fun x : ℝ ↦ (-x - Real.sin (ω * x)) ^ 2 *
          oscillatingGaussian K i x) :=
        (((continuous_id.neg).sub (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).pow 2).mul
          (contDiff_oscillatingGaussian K i).continuous
      exact hc.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hp := (oscillatingGaussian_pos hK i x).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
    have hsq : (-x - Real.sin (ω * x)) ^ 2 = (x + Real.sin (ω * x)) ^ 2 := by ring
    rw [hsq]
    calc
      (x + Real.sin (ω * x)) ^ 2 * oscillatingGaussian K i x
        ≤ (x + Real.sin (ω * x)) ^ 2 * (Real.exp (2 / ω) * gaussianTarget 0 x) :=
          mul_le_mul_of_nonneg_left (oscillatingGaussian_le hK i x) (sq_nonneg _)
      _ = Real.exp (2 / ω) * ((x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) := by ring
  have hlow : Real.exp (-2 / ω) * (∫ x : ℝ, (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) ≤
      fisherInfo (oscillatingGaussian K i) := by
    rw [fisherInfo_def, ← integral_const_mul]
    refine integral_mono (hint_std.const_mul _) hint_osc fun x ↦ ?_
    rw [deriv_log_oscillatingGaussian hK i x]
    have hsq : (-x - Real.sin (ω * x)) ^ 2 = (x + Real.sin (ω * x)) ^ 2 := by ring
    rw [hsq]
    calc
      Real.exp (-2 / ω) * ((x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x)
        = (x + Real.sin (ω * x)) ^ 2 * (Real.exp (-2 / ω) * gaussianTarget 0 x) := by ring
      _ ≤ (x + Real.sin (ω * x)) ^ 2 * oscillatingGaussian K i x :=
          mul_le_mul_of_nonneg_left (oscillatingGaussian_ge hK i x) (sq_nonneg _)
  have hpos : 0 < Real.exp (-2 / ω) * 1 := mul_pos (Real.exp_pos _) one_pos
  exact hpos.trans_le ((mul_le_mul_of_nonneg_left hI_ge (Real.exp_pos _).le).trans hlow)

/-- The average Fisher information $\bar m_d$ of `oscillatingGaussian K` converges to $3/2$
as $d \to \infty$ for every $K > 0$. -/
theorem tendsto_avgFisherInfo_oscillatingGaussian {K : ℝ} (hK : 0 < K) :
    Tendsto (fun d : ℕ ↦ avgFisherInfo (fun i : Fin d ↦ oscillatingGaussian K i.val))
      atTop (𝓝 (3 / 2 : ℝ)) := by
  have hω_top : Tendsto (fun i : ℕ ↦ K * (2 : ℝ) ^ i) atTop atTop :=
    Tendsto.const_mul_atTop hK (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hinv_0 : Tendsto (fun i : ℕ ↦ (K * (2 : ℝ) ^ i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hω_top
  have hexp_lo : Tendsto (fun i : ℕ ↦ Real.exp (-2 / (K * (2 : ℝ) ^ i))) atTop (𝓝 1) := by
    have harg : Tendsto (fun i : ℕ ↦ -2 / (K * (2 : ℝ) ^ i)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (-2 : ℝ))).mul hinv_0
    have h := (Real.continuous_exp.tendsto 0).comp harg
    rw [Real.exp_zero] at h
    exact h
  have hexp_hi : Tendsto (fun i : ℕ ↦ Real.exp (2 / (K * (2 : ℝ) ^ i))) atTop (𝓝 1) := by
    have harg : Tendsto (fun i : ℕ ↦ 2 / (K * (2 : ℝ) ^ i)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv_0
    have h := (Real.continuous_exp.tendsto 0).comp harg
    rw [Real.exp_zero] at h
    exact h
  have hI_lim : Tendsto
      (fun i : ℕ ↦ ∫ x : ℝ, (x + Real.sin (K * (2 : ℝ) ^ i * x)) ^ 2 * gaussianTarget 0 x)
      atTop (𝓝 (3 / 2 : ℝ)) := by
    simp_rw [integral_score_sq_gaussianStd]
    have hterm1 : Tendsto (fun i : ℕ ↦
        2 * (K * (2 : ℝ) ^ i) * Real.exp (-(K * (2 : ℝ) ^ i) ^ 2 / 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun i ↦ by positivity) (fun i ↦ ?_)
        (show Tendsto (fun i : ℕ ↦ 4 * (K * (2 : ℝ) ^ i)⁻¹) atTop (𝓝 0) by
          simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hinv_0)
      set ω : ℝ := K * (2 : ℝ) ^ i
      have hω : 0 < ω := mul_pos hK (pow_pos two_pos i)
      have hexp_ge : ω ^ 2 / 2 ≤ Real.exp (ω ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (ω ^ 2 / 2)]
      have hexp_le : Real.exp (-ω ^ 2 / 2) ≤ 2 / ω ^ 2 := by
        have hrew : -ω ^ 2 / 2 = -(ω ^ 2 / 2) := by ring
        rw [hrew, Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hω), inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith
      calc
        2 * ω * Real.exp (-ω ^ 2 / 2)
          ≤ 2 * ω * (2 / ω ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 4 * ω⁻¹ := by field_simp [hω.ne']; ring
    have hterm2 : Tendsto (fun i : ℕ ↦
        (1 / 2 : ℝ) * Real.exp (-2 * (K * (2 : ℝ) ^ i) ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun i ↦ by positivity) (fun i ↦ ?_)
        (show Tendsto (fun i : ℕ ↦ (1 / 4 : ℝ) * ((K * (2 : ℝ) ^ i)⁻¹ * (K * (2 : ℝ) ^ i)⁻¹))
            atTop (𝓝 0) by
          simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (hinv_0.mul hinv_0))
      set ω : ℝ := K * (2 : ℝ) ^ i
      have hω : 0 < ω := mul_pos hK (pow_pos two_pos i)
      have hexp_ge : 2 * ω ^ 2 ≤ Real.exp (2 * ω ^ 2) := by
        linarith [Real.add_one_le_exp (2 * ω ^ 2)]
      have hexp_le : Real.exp (-2 * ω ^ 2) ≤ 1 / (2 * ω ^ 2) := by
        have hrew : -2 * ω ^ 2 = -(2 * ω ^ 2) := by ring
        rw [hrew, Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith
      calc
        (1 / 2 : ℝ) * Real.exp (-2 * ω ^ 2)
          ≤ (1 / 2 : ℝ) * (1 / (2 * ω ^ 2)) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = (1 / 4 : ℝ) * (ω⁻¹ * ω⁻¹) := by field_simp [hω.ne']; ring
    simpa using ((tendsto_const_nhds (x := (3 / 2 : ℝ))).add hterm1).sub hterm2
  have hfi_lim : Tendsto (fun i : ℕ ↦ fisherInfo (oscillatingGaussian K i))
      atTop (𝓝 (3 / 2 : ℝ)) := by
    have hlo_t : Tendsto (fun i : ℕ ↦
        Real.exp (-2 / (K * (2 : ℝ) ^ i)) *
          ∫ x : ℝ, (x + Real.sin (K * (2 : ℝ) ^ i * x)) ^ 2 * gaussianTarget 0 x)
        atTop (𝓝 (3 / 2 : ℝ)) := by
      have h := hexp_lo.mul hI_lim
      rwa [one_mul] at h
    have hhi_t : Tendsto (fun i : ℕ ↦
        Real.exp (2 / (K * (2 : ℝ) ^ i)) *
          ∫ x : ℝ, (x + Real.sin (K * (2 : ℝ) ^ i * x)) ^ 2 * gaussianTarget 0 x)
        atTop (𝓝 (3 / 2 : ℝ)) := by
      have h := hexp_hi.mul hI_lim
      rwa [one_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t hhi_t ?_ ?_
    · intro i
      dsimp only
      set ω : ℝ := K * (2 : ℝ) ^ i
      have hint_std : Integrable (fun x : ℝ ↦ (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x)
          volume := by
        have hdom := ((isTargetDensity_gaussianTarget 0).integrable_mul_sq.add
          (isProbDensity_gaussianTarget 0).integrable).const_mul 2
        refine hdom.mono' (by
          have hc : Continuous (fun x : ℝ ↦ (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) := by
            simp_rw [gaussianTarget_apply]; fun_prop
          exact hc.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
        have hπ := (gaussianTarget_pos 0 x).le
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hπ)]
        have hsq : (x + Real.sin (ω * x)) ^ 2 ≤ 2 * (x ^ 2 + 1) := by
          have hs : (Real.sin (ω * x)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
          nlinarith [sq_nonneg (x - Real.sin (ω * x))]
        dsimp only [Pi.add_apply]
        calc
          (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x
            ≤ (2 * (x ^ 2 + 1)) * gaussianTarget 0 x := mul_le_mul_of_nonneg_right hsq hπ
          _ = 2 * (x ^ 2 * gaussianTarget 0 x + gaussianTarget 0 x) := by ring
      have hint_osc : Integrable (fun x : ℝ ↦
          (deriv (fun t ↦ Real.log (oscillatingGaussian K i t)) x) ^ 2 *
            oscillatingGaussian K i x) volume := by
        simp_rw [deriv_log_oscillatingGaussian hK i]
        refine (hint_std.const_mul (Real.exp (2 / ω))).mono' (by
          have hc : Continuous (fun x : ℝ ↦ (-x - Real.sin (ω * x)) ^ 2 *
              oscillatingGaussian K i x) :=
            (((continuous_id.neg).sub (Real.continuous_sin.comp
              (continuous_const.mul continuous_id))).pow 2).mul
              (contDiff_oscillatingGaussian K i).continuous
          exact hc.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
        have hp := (oscillatingGaussian_pos hK i x).le
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
        have hsq : (-x - Real.sin (ω * x)) ^ 2 = (x + Real.sin (ω * x)) ^ 2 := by ring
        rw [hsq]
        calc
          (x + Real.sin (ω * x)) ^ 2 * oscillatingGaussian K i x
            ≤ (x + Real.sin (ω * x)) ^ 2 * (Real.exp (2 / ω) * gaussianTarget 0 x) :=
              mul_le_mul_of_nonneg_left (oscillatingGaussian_le hK i x) (sq_nonneg _)
          _ = Real.exp (2 / ω) * ((x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) := by ring
      rw [fisherInfo_def, ← integral_const_mul]
      refine integral_mono (hint_std.const_mul _) hint_osc fun x ↦ ?_
      rw [deriv_log_oscillatingGaussian hK i x]
      have hsq : (-x - Real.sin (ω * x)) ^ 2 = (x + Real.sin (ω * x)) ^ 2 := by ring
      rw [hsq]
      calc
        Real.exp (-2 / ω) * ((x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x)
          = (x + Real.sin (ω * x)) ^ 2 * (Real.exp (-2 / ω) * gaussianTarget 0 x) := by ring
        _ ≤ (x + Real.sin (ω * x)) ^ 2 * oscillatingGaussian K i x :=
            mul_le_mul_of_nonneg_left (oscillatingGaussian_ge hK i x) (sq_nonneg _)
    · intro i
      dsimp only
      set ω : ℝ := K * (2 : ℝ) ^ i
      have hint_std : Integrable (fun x : ℝ ↦ (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x)
          volume := by
        have hdom := ((isTargetDensity_gaussianTarget 0).integrable_mul_sq.add
          (isProbDensity_gaussianTarget 0).integrable).const_mul 2
        refine hdom.mono' (by
          have hc : Continuous (fun x : ℝ ↦ (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) := by
            simp_rw [gaussianTarget_apply]; fun_prop
          exact hc.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
        have hπ := (gaussianTarget_pos 0 x).le
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hπ)]
        have hsq : (x + Real.sin (ω * x)) ^ 2 ≤ 2 * (x ^ 2 + 1) := by
          have hs : (Real.sin (ω * x)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
          nlinarith [sq_nonneg (x - Real.sin (ω * x))]
        dsimp only [Pi.add_apply]
        calc
          (x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x
            ≤ (2 * (x ^ 2 + 1)) * gaussianTarget 0 x := mul_le_mul_of_nonneg_right hsq hπ
          _ = 2 * (x ^ 2 * gaussianTarget 0 x + gaussianTarget 0 x) := by ring
      have hint_osc : Integrable (fun x : ℝ ↦
          (deriv (fun t ↦ Real.log (oscillatingGaussian K i t)) x) ^ 2 *
            oscillatingGaussian K i x) volume := by
        simp_rw [deriv_log_oscillatingGaussian hK i]
        refine (hint_std.const_mul (Real.exp (2 / ω))).mono' (by
          have hc : Continuous (fun x : ℝ ↦ (-x - Real.sin (ω * x)) ^ 2 *
              oscillatingGaussian K i x) :=
            (((continuous_id.neg).sub (Real.continuous_sin.comp
              (continuous_const.mul continuous_id))).pow 2).mul
              (contDiff_oscillatingGaussian K i).continuous
          exact hc.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
        have hp := (oscillatingGaussian_pos hK i x).le
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
        have hsq : (-x - Real.sin (ω * x)) ^ 2 = (x + Real.sin (ω * x)) ^ 2 := by ring
        rw [hsq]
        calc
          (x + Real.sin (ω * x)) ^ 2 * oscillatingGaussian K i x
            ≤ (x + Real.sin (ω * x)) ^ 2 * (Real.exp (2 / ω) * gaussianTarget 0 x) :=
              mul_le_mul_of_nonneg_left (oscillatingGaussian_le hK i x) (sq_nonneg _)
          _ = Real.exp (2 / ω) * ((x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) := by ring
      rw [fisherInfo_def, ← integral_const_mul]
      refine integral_mono hint_osc (hint_std.const_mul _) fun x ↦ ?_
      rw [deriv_log_oscillatingGaussian hK i x]
      have hsq : (-x - Real.sin (ω * x)) ^ 2 = (x + Real.sin (ω * x)) ^ 2 := by ring
      rw [hsq]
      calc
        (x + Real.sin (ω * x)) ^ 2 * oscillatingGaussian K i x
          ≤ (x + Real.sin (ω * x)) ^ 2 * (Real.exp (2 / ω) * gaussianTarget 0 x) :=
            mul_le_mul_of_nonneg_left (oscillatingGaussian_le hK i x) (sq_nonneg _)
        _ = Real.exp (2 / ω) * ((x + Real.sin (ω * x)) ^ 2 * gaussianTarget 0 x) := by ring
  have hces := hfi_lim.cesaro
  refine hces.congr fun d ↦ ?_
  rw [avgFisherInfo_def, Fin.sum_univ_eq_sum_range (fun i ↦ fisherInfo (oscillatingGaussian K i))]

private lemma sum_geom_inv_two_le (d : ℕ) :
    ∑ i : Fin d, ((2 : ℝ) ^ i.val)⁻¹ ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((2 : ℝ) ^ i)⁻¹)]
  have hrew : ∀ i : ℕ, ((2 : ℝ) ^ i)⁻¹ = ((1 / 2 : ℝ) ^ i) := fun i ↦ by
    rw [one_div, inv_pow]
  simp_rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
  have halg : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ d) := by ring
  linarith

private lemma productTargetDensity_oscillatingGaussian_ge {d : ℕ} (x : Fin d → ℝ) :
    Real.exp (-1 / 250) * productTargetDensity (fun _ : Fin d ↦ gaussianTarget 0) x ≤
      productTargetDensity (fun i : Fin d ↦ oscillatingGaussian 1000 i.val) x := by
  have hK : (0 : ℝ) < 1000 := by norm_num
  have hprod_ge :
      (∏ i : Fin d, Real.exp (-2 / (1000 * (2 : ℝ) ^ i.val))) *
        productTargetDensity (fun _ : Fin d ↦ gaussianTarget 0) x ≤
      productTargetDensity (fun i : Fin d ↦ oscillatingGaussian 1000 i.val) x := by
    rw [productTargetDensity_apply, productTargetDensity_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (gaussianTarget_pos 0 (x i)).le)
      (fun i _ ↦ oscillatingGaussian_ge hK i.val (x i))
  have hexp_ge : Real.exp (-1 / 250) ≤ ∏ i : Fin d, Real.exp (-2 / (1000 * (2 : ℝ) ^ i.val)) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum : ∑ i : Fin d, (-2 / (1000 * (2 : ℝ) ^ i.val)) =
        -(1 / 500 : ℝ) * ∑ i : Fin d, ((2 : ℝ) ^ i.val)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    linarith [sum_geom_inv_two_le d]
  exact (mul_le_mul_of_nonneg_right hexp_ge
    (productTargetDensity_nonneg (fun _ u ↦ (gaussianTarget_pos 0 u).le) x)).trans hprod_ge

private lemma acceptedIncrementMatrix_oscillatingGaussian_ge {d : ℕ} (hd : 0 < d) :
    Real.exp (-1 / 250) *
        acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
          (gaussianRWProposalDensity d 2) ⟨0, hd⟩ ⟨0, hd⟩ ≤
      acceptedIncrementMatrix (fun i : Fin d ↦ oscillatingGaussian 1000 i.val)
        (gaussianRWProposalDensity d 2) ⟨0, hd⟩ ⟨0, hd⟩ := by
  set pStd : Fin d → ℝ → ℝ := fun _ ↦ gaussianTarget 0
  set pOsc : Fin d → ℝ → ℝ := fun i ↦ oscillatingGaussian 1000 i.val
  have hK : (0 : ℝ) < 1000 := by norm_num
  have hStd_int := integrable_acceptedIncrement_prod hd (by norm_num : (0 : ℝ) < 2)
    (fun _ ↦ isTargetDensity_gaussianTarget 0) ⟨0, hd⟩ ⟨0, hd⟩
  have hOsc_int := integrable_acceptedIncrement_prod hd (by norm_num : (0 : ℝ) < 2)
    (fun i ↦ isTargetDensity_oscillatingGaussian hK i.val) ⟨0, hd⟩ ⟨0, hd⟩
  rw [acceptedIncrementMatrix_apply, acceptedIncrementMatrix_apply,
    ← integral_prod _ hStd_int, ← integral_prod _ hOsc_int, ← integral_const_mul]
  refine integral_mono (hStd_int.const_mul _) hOsc_int fun xz ↦ ?_
  have hstd_min : mhProductAccept pStd xz.1 (xz.1 + xz.2) * productTargetDensity pStd xz.1 =
      min (productTargetDensity pStd xz.1) (productTargetDensity pStd (xz.1 + xz.2)) := by
    rw [mul_comm, mul_mhProductAccept_eq_min (fun _ u ↦ (gaussianTarget_pos 0 u).le)]
  have hosc_min : mhProductAccept pOsc xz.1 (xz.1 + xz.2) * productTargetDensity pOsc xz.1 =
      min (productTargetDensity pOsc xz.1) (productTargetDensity pOsc (xz.1 + xz.2)) := by
    rw [mul_comm, mul_mhProductAccept_eq_min
      (fun i u ↦ (oscillatingGaussian_pos hK i.val u).le)]
  have hmin_ge :
      Real.exp (-1 / 250) *
          min (productTargetDensity pStd xz.1) (productTargetDensity pStd (xz.1 + xz.2)) ≤
        min (productTargetDensity pOsc xz.1) (productTargetDensity pOsc (xz.1 + xz.2)) := by
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    exact min_le_min (productTargetDensity_oscillatingGaussian_ge xz.1)
      (productTargetDensity_oscillatingGaussian_ge (xz.1 + xz.2))
  have hfac : 0 ≤ (xz.2 ⟨0, hd⟩) ^ 2 * gaussianRWProposalDensity d 2 xz.2 :=
    mul_nonneg (sq_nonneg _) (gaussianRWProposalDensity_nonneg d 2 xz.2)
  calc
    Real.exp (-1 / 250) *
        (mhProductAccept pStd xz.1 (xz.1 + xz.2) * xz.2 ⟨0, hd⟩ * xz.2 ⟨0, hd⟩ *
          gaussianRWProposalDensity d 2 xz.2 * productTargetDensity pStd xz.1)
      = (Real.exp (-1 / 250) *
          (mhProductAccept pStd xz.1 (xz.1 + xz.2) * productTargetDensity pStd xz.1)) *
          ((xz.2 ⟨0, hd⟩) ^ 2 * gaussianRWProposalDensity d 2 xz.2) := by ring
    _ ≤ (mhProductAccept pOsc xz.1 (xz.1 + xz.2) * productTargetDensity pOsc xz.1) *
          ((xz.2 ⟨0, hd⟩) ^ 2 * gaussianRWProposalDensity d 2 xz.2) := by
        rw [hstd_min, hosc_min]
        exact mul_le_mul_of_nonneg_right hmin_ge hfac
    _ = mhProductAccept pOsc xz.1 (xz.1 + xz.2) * xz.2 ⟨0, hd⟩ * xz.2 ⟨0, hd⟩ *
          gaussianRWProposalDensity d 2 xz.2 * productTargetDensity pOsc xz.1 := by ring

private lemma numerical_cdf_gap :
    4 * cdf (gaussianReal 0 1) (-Real.sqrt (3 / 2)) -
      4 * Real.exp (-1 / 250) * cdf (gaussianReal 0 1) (-1) < -(1 / 50 : ℝ) := by
  have hsqrt : (6 / 5 : ℝ) < Real.sqrt (3 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hcdf_lt : cdf (gaussianReal 0 1) (-Real.sqrt (3 / 2)) <
      cdf (gaussianReal 0 1) (-(6 / 5 : ℝ)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
  have hgap : (1 / 45 : ℝ) ≤
      cdf (gaussianReal 0 1) (-1) - cdf (gaussianReal 0 1) (-(6 / 5 : ℝ)) := by
    have hftc : cdf (gaussianReal 0 1) (-1) - cdf (gaussianReal 0 1) (-(6 / 5 : ℝ)) =
        ∫ t in (-(6 / 5 : ℝ))..(-1 : ℝ), gaussianPDFReal 0 1 t := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
        ((integrable_gaussianPDFReal 0 1).intervalIntegrable)
    rw [hftc]
    have hconst : (1 / 45 : ℝ) = ∫ _t in (-(6 / 5 : ℝ))..(-1 : ℝ), (1 / 9 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const (integrable_gaussianPDFReal 0 1).intervalIntegrable fun t ht ↦ ?_
    rw [gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      exact hsqrt_lt.le
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-t ^ 2 / 2) := by
      have ht2 : t ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
      have he1 : Real.exp (t ^ 2 / 2) ≤ 3 := by
        have h1 : Real.exp (t ^ 2 / 2) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_one_lt_d9]
      have hrew : -t ^ 2 / 2 = -(t ^ 2 / 2) := by ring
      rw [hrew, Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      exact he1
    have hmul := mul_le_mul hinv_ge hexp_ge (by norm_num) (by positivity)
    linarith
  have hexp_lb : 1 - (1 / 250 : ℝ) ≤ Real.exp (-1 / 250) := by
    linarith [Real.add_one_le_exp (-1 / 250 : ℝ)]
  have hcdf_half : cdf (gaussianReal 0 1) (-1) ≤ 1 / 2 := by
    have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (by norm_num : (-1 : ℝ) ≤ 0)
    rwa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hmono
  have hcdf_pos : 0 < cdf (gaussianReal 0 1) (-1) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)
  nlinarith

/-- Quantitative asymptotic upper bound on the scaled diagonal remainder for
`oscillatingGaussian 1000` at $\ell = 2$, $\bar m = 3/2$: eventually
$d\,\bigl(\mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1})_{00} - (\boldsymbol{A}_d)_{00}\bigr)
\le -1/100$. -/
theorem eventually_oscillatingGaussian_remainder_le :
    ∀ᶠ d : ℕ in atTop,
      if hd : 0 < d then
        (d : ℝ) *
          (mhProductUnitLagCovMatrix (fun i : Fin d ↦ oscillatingGaussian 1000 i.val)
            (gaussianRWProposalDensity d 2) ⟨0, hd⟩ ⟨0, hd⟩ -
          leadingCovMatrix (fun i : Fin d ↦ targetVar (oscillatingGaussian 1000 i.val))
            2 (3 / 2) ⟨0, hd⟩ ⟨0, hd⟩) ≤ -(1 / 100 : ℝ)
      else True := by
  have hK : (0 : ℝ) < 1000 := by norm_num
  have hlim := tendsto_mul_acceptedIncrementMatrix_gaussianStd (by norm_num : (0 : ℝ) < 2)
  let L : ℝ := 4 * cdf (gaussianReal 0 1) (-Real.sqrt (3 / 2)) -
    4 * Real.exp (-1 / 250) * cdf (gaussianReal 0 1) (-1)
  have hL_lt : L < -(1 / 100 : ℝ) := numerical_cdf_gap.trans (by norm_num)
  have hupper_tendsto : Tendsto
      (fun d : ℕ ↦
        4 * cdf (gaussianReal 0 1) (-Real.sqrt (3 / 2)) -
          (1 / 2 : ℝ) * Real.exp (-1 / 250) *
            (if hd : 0 < d then
              (d : ℝ) * acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
                (gaussianRWProposalDensity d 2) ⟨0, hd⟩ ⟨0, hd⟩
            else 0))
      atTop (𝓝 L) := by
    have h1 := (tendsto_const_nhds (x := 4 * cdf (gaussianReal 0 1) (-Real.sqrt (3 / 2)))).sub
      ((tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.exp (-1 / 250))).mul hlim)
    have hLeq : 4 * cdf (gaussianReal 0 1) (-Real.sqrt (3 / 2)) -
        (1 / 2 : ℝ) * Real.exp (-1 / 250) *
          ((2 : ℝ) ^ 2 * (2 * cdf (gaussianReal 0 1) (-(2 : ℝ) / 2))) = L := by
      have harg : (-(2 : ℝ) / 2) = -1 := by norm_num
      rw [harg]
      dsimp only [L]
      ring
    rwa [hLeq] at h1
  have hev_lt : ∀ᶠ d : ℕ in atTop,
      4 * cdf (gaussianReal 0 1) (-Real.sqrt (3 / 2)) -
        (1 / 2 : ℝ) * Real.exp (-1 / 250) *
          (if hd : 0 < d then
            (d : ℝ) * acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
              (gaussianRWProposalDensity d 2) ⟨0, hd⟩ ⟨0, hd⟩
          else 0) < -(1 / 100 : ℝ) :=
    (tendsto_order.mp hupper_tendsto).2 (-(1 / 100 : ℝ)) hL_lt
  filter_upwards [hev_lt, eventually_ge_atTop 1] with d hd_lt hd1
  have hd_pos : 0 < d := hd1
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
  simp only [hd_pos, ↓reduceDIte] at hd_lt ⊢
  rw [mhProductUnitLagCovMatrix_gaussianRW_eq hd_pos (by norm_num)
    (fun i ↦ isTargetDensity_oscillatingGaussian hK i.val) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩,
    targetCovMatrix_def, Matrix.diagonal_apply_eq, leadingCovMatrix_apply_self]
  have harg : -((2 : ℝ) * Real.sqrt (3 / 2) / 2) = -Real.sqrt (3 / 2) := by ring
  rw [harg]
  have hrew : (d : ℝ) *
      (targetVar (oscillatingGaussian 1000 0) -
        (1 / 2 : ℝ) *
          acceptedIncrementMatrix (fun i : Fin d ↦ oscillatingGaussian 1000 i.val)
            (gaussianRWProposalDensity d 2) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩ -
        (targetVar (oscillatingGaussian 1000 0) -
          (2 : ℝ) ^ 2 / (2 * (d : ℝ)) * (2 * cdf (gaussianReal 0 1) (-Real.sqrt (3 / 2))))) =
      4 * cdf (gaussianReal 0 1) (-Real.sqrt (3 / 2)) -
        (1 / 2 : ℝ) *
          ((d : ℝ) * acceptedIncrementMatrix (fun i : Fin d ↦ oscillatingGaussian 1000 i.val)
            (gaussianRWProposalDensity d 2) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩) := by
    field_simp [hd_ne]
    ring
  rw [hrew]
  have hacc := acceptedIncrementMatrix_oscillatingGaussian_ge hd_pos
  have hmul :
      (1 / 2 : ℝ) * Real.exp (-1 / 250) *
          ((d : ℝ) * acceptedIncrementMatrix (fun _ : Fin d ↦ gaussianTarget 0)
            (gaussianRWProposalDensity d 2) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩) ≤
        (1 / 2 : ℝ) *
          ((d : ℝ) * acceptedIncrementMatrix (fun i : Fin d ↦ oscillatingGaussian 1000 i.val)
            (gaussianRWProposalDensity d 2) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩) := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have := mul_le_mul_of_nonneg_left hacc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hd_nn)
    linarith
  linarith

/-- **Disproof of Theorem 4.3 (`\label{0.23}`, `root.tex:489-519`, existential form)**:
There exists a sequence of symmetric, strictly positive $C^2$ target densities $p_i$ with
uniformly bounded-below variances, finite second and third log-derivative moments, finite first
second-log-derivative moments, $\ell > 0$, and $\bar m = \lim_{d\to\infty}\bar m_d \in (0,\infty)$
(witnessed by `oscillatingGaussian 1000`, $\ell = 2$, $\bar m = 3/2$), for which the diagonal
remainder $R_{d, 00} = \mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1})_{00} -
(\boldsymbol{A}_d)_{00}$ is **not** $o(d^{-1})$. -/
theorem not_theorem43_diagonal_remainder :
    ∃ (p : ℕ → ℝ → ℝ) (ℓ mBar : ℝ),
      (∀ i, IsTargetDensity (p i)) ∧
      (∀ i, IsSymmetric0 (p i)) ∧
      (∀ i x, 0 < p i x) ∧
      (∀ i, ContDiff ℝ 2 (p i)) ∧
      (∀ i, 0 < targetVar (p i)) ∧
      (∀ i, 0 < fisherInfo (p i)) ∧
      (∀ i, Integrable (fun x : ℝ ↦ (deriv (fun t ↦ Real.log (p i t)) x) ^ 2 * p i x) volume) ∧
      (∀ i, Integrable (fun x : ℝ ↦ |deriv (fun t ↦ Real.log (p i t)) x| ^ 3 * p i x) volume) ∧
      (∀ i, Integrable (fun x : ℝ ↦ |deriv (deriv (fun t ↦ Real.log (p i t))) x| * p i x)
        volume) ∧
      0 < ℓ ∧ 0 < mBar ∧
      Tendsto (fun d : ℕ ↦ avgFisherInfo (fun i : Fin d ↦ p i.val)) atTop (𝓝 mBar) ∧
      ¬ Tendsto
        (fun d : ℕ ↦
          if hd : 0 < d then
            (d : ℝ) *
              (mhProductUnitLagCovMatrix (fun i : Fin d ↦ p i.val)
                (gaussianRWProposalDensity d ℓ) ⟨0, hd⟩ ⟨0, hd⟩ -
              leadingCovMatrix (fun i : Fin d ↦ targetVar (p i.val)) ℓ mBar ⟨0, hd⟩ ⟨0, hd⟩)
          else 0)
        atTop (𝓝 0) := by
  have hK : (0 : ℝ) < 1000 := by norm_num
  refine ⟨oscillatingGaussian 1000, 2, 3 / 2,
    fun i ↦ isTargetDensity_oscillatingGaussian hK i,
    fun i ↦ isSymmetric0_oscillatingGaussian 1000 i,
    fun i x ↦ oscillatingGaussian_pos hK i x,
    fun i ↦ contDiff_oscillatingGaussian 1000 i,
    fun i ↦ lt_of_lt_of_le (Real.exp_pos _) (targetVar_oscillatingGaussian_ge hK i),
    fun i ↦ fisherInfo_oscillatingGaussian_pos hK i,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    by norm_num, by norm_num,
    tendsto_avgFisherInfo_oscillatingGaussian hK, ?_⟩
  · set ω : ℝ := 1000 * (2 : ℝ) ^ i
    simp_rw [deriv_log_oscillatingGaussian hK i]
    have hdom := (((isTargetDensity_oscillatingGaussian hK i).integrable_mul_sq.add
      (isTargetDensity_oscillatingGaussian hK i).integrable).const_mul 2)
    refine hdom.mono' ((((continuous_id.neg.sub
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).pow 2).mul
      (contDiff_oscillatingGaussian 1000 i).continuous).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hp := (oscillatingGaussian_pos hK i x).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
    have hsq : (-x - Real.sin (ω * x)) ^ 2 ≤ 2 * (x ^ 2 + 1) := by
      have hs : (Real.sin (ω * x)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith [sq_nonneg (x - Real.sin (ω * x))]
    dsimp only [Pi.add_apply]
    calc
      (-x - Real.sin (ω * x)) ^ 2 * oscillatingGaussian 1000 i x
        ≤ (2 * (x ^ 2 + 1)) * oscillatingGaussian 1000 i x := mul_le_mul_of_nonneg_right hsq hp
      _ = 2 * (x ^ 2 * oscillatingGaussian 1000 i x + oscillatingGaussian 1000 i x) := by ring
  · set ω : ℝ := 1000 * (2 : ℝ) ^ i
    simp_rw [deriv_log_oscillatingGaussian hK i]
    have h4 : Integrable (fun x : ℝ ↦ x ^ 4 * gaussianTarget 0 x) volume :=
      (integrable_mul_gaussianPDFReal_pow one_ne_zero 4).congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [gaussianTarget_eq_gaussianPDFReal])
    have hdom := (((isProbDensity_gaussianTarget 0).integrable.add h4).const_mul
      (8 * Real.exp (2 / ω)))
    refine hdom.mono' (((((continuous_id.neg.sub
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).abs).pow 3).mul
      (contDiff_oscillatingGaussian 1000 i).continuous).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hp := (oscillatingGaussian_pos hK i x).le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) 3) hp)]
    have hab : |-x - Real.sin (ω * x)| ≤ |x| + 1 := by
      have h1 : |-x - Real.sin (ω * x)| = |x + Real.sin (ω * x)| := by
        rw [← abs_neg]; congr 1; ring
      rw [h1]
      exact (abs_add_le x _).trans (add_le_add le_rfl (Real.abs_sin_le_one _))
    have hcub : |-x - Real.sin (ω * x)| ^ 3 ≤ 8 * (1 + x ^ 4) := by
      have h1 : |-x - Real.sin (ω * x)| ^ 3 ≤ (|x| + 1) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hab 3
      have h2 : |x| ^ 4 = x ^ 4 := by
        calc
          |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [sq_abs]
          _ = x ^ 4 := by ring
      have h3 : 0 ≤ (|x| - 1) ^ 2 * (|x| ^ 2 + |x| + 1) := by positivity
      have h4' : 0 ≤ (|x| - 1) ^ 2 * (|x| ^ 2 + 2 * |x| + 3) := by positivity
      nlinarith [abs_nonneg x, h1, h2, h3, h4']
    dsimp only [Pi.add_apply]
    calc
      |-x - Real.sin (ω * x)| ^ 3 * oscillatingGaussian 1000 i x
        ≤ (8 * (1 + x ^ 4)) * (Real.exp (2 / ω) * gaussianTarget 0 x) :=
          mul_le_mul hcub (oscillatingGaussian_le hK i x) hp (by positivity)
      _ = 8 * Real.exp (2 / ω) * (gaussianTarget 0 x + x ^ 4 * gaussianTarget 0 x) := by ring
  · set ω : ℝ := 1000 * (2 : ℝ) ^ i
    simp_rw [deriv_deriv_log_oscillatingGaussian hK i]
    have hdom := (isTargetDensity_oscillatingGaussian hK i).integrable.const_mul (1 + ω)
    refine hdom.mono' ((((continuous_const.sub
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).abs).mul
      (contDiff_oscillatingGaussian 1000 i).continuous).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hp := (oscillatingGaussian_pos hK i x).le
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hp)]
    have hab : |-1 - ω * Real.cos (ω * x)| ≤ 1 + ω := by
      have h1 : |-1 - ω * Real.cos (ω * x)| = |1 + ω * Real.cos (ω * x)| := by
        rw [← abs_neg]; congr 1; ring
      rw [h1]
      have hω0 : 0 ≤ ω := by positivity
      calc
        |1 + ω * Real.cos (ω * x)| ≤ |1| + |ω * Real.cos (ω * x)| := abs_add_le _ _
        _ = 1 + ω * |Real.cos (ω * x)| := by rw [abs_one, abs_mul, abs_of_nonneg hω0]
        _ ≤ 1 + ω * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hω0)
        _ = 1 + ω := by ring
    exact mul_le_mul_of_nonneg_right hab hp
  · intro hlim
    have hev_gt : ∀ᶠ d : ℕ in atTop,
        -(1 / 100 : ℝ) <
          if hd : 0 < d then
            (d : ℝ) *
              (mhProductUnitLagCovMatrix (fun i : Fin d ↦ oscillatingGaussian 1000 i.val)
                (gaussianRWProposalDensity d 2) ⟨0, hd⟩ ⟨0, hd⟩ -
              leadingCovMatrix (fun i : Fin d ↦ targetVar (oscillatingGaussian 1000 i.val))
                2 (3 / 2) ⟨0, hd⟩ ⟨0, hd⟩)
          else 0 :=
      (tendsto_order.mp hlim).1 (-(1 / 100 : ℝ)) (by norm_num)
    obtain ⟨d, hd_le, hd_gt, hd1⟩ :=
      (eventually_oscillatingGaussian_remainder_le.and (hev_gt.and (eventually_ge_atTop 1))).exists
    have hd_pos : 0 < d := hd1
    simp only [hd_pos, ↓reduceDIte] at hd_le hd_gt
    linarith

/-- **Disproof of literal Theorem 4.3 (`\label{0.23}`, `root.tex:489-519`, negated-`∀`
form)**: the literal universal statement of Theorem 4.3 asserting that the diagonal remainder of
$\mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1})$ relative to `leadingCovMatrix` is
$o(d^{-1})$ under the stated hypotheses is false. -/
theorem not_theorem43_literal :
    ¬ ∀ (p : ℕ → ℝ → ℝ) (ℓ mBar : ℝ),
      (∀ i, IsTargetDensity (p i)) →
      (∀ i x, 0 < p i x) →
      (∀ i, ContDiff ℝ 2 (p i)) →
      (∀ i, 0 < targetVar (p i)) →
      (∀ i, 0 < fisherInfo (p i)) →
      (∀ i, Integrable (fun x : ℝ ↦ (deriv (fun t ↦ Real.log (p i t)) x) ^ 2 * p i x) volume) →
      (∀ i, Integrable (fun x : ℝ ↦ |deriv (fun t ↦ Real.log (p i t)) x| ^ 3 * p i x) volume) →
      (∀ i, Integrable (fun x : ℝ ↦ |deriv (deriv (fun t ↦ Real.log (p i t))) x| * p i x)
        volume) →
      0 < ℓ → 0 < mBar →
      Tendsto (fun d : ℕ ↦ avgFisherInfo (fun i : Fin d ↦ p i.val)) atTop (𝓝 mBar) →
      Tendsto
        (fun d : ℕ ↦
          if hd : 0 < d then
            (d : ℝ) *
              (mhProductUnitLagCovMatrix (fun i : Fin d ↦ p i.val)
                (gaussianRWProposalDensity d ℓ) ⟨0, hd⟩ ⟨0, hd⟩ -
              leadingCovMatrix (fun i : Fin d ↦ targetVar (p i.val)) ℓ mBar ⟨0, hd⟩ ⟨0, hd⟩)
          else 0)
        atTop (𝓝 0) := by
  intro hall
  obtain ⟨p, ℓ, mBar, h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hnot⟩ :=
    not_theorem43_diagonal_remainder
  exact hnot (hall p ℓ mBar h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)

end Papers.arxiv_2511_10967

end
