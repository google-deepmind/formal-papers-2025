module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Wainwright, "Wild refitting for
   black box prediction", arXiv:2506.21460 (v1), https://arxiv.org/abs/2506.21460. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib
public import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Problem Setup, Excess Risk, Penalized Least Squares, and Variation Penalties

This module formalizes, under standard Lean axioms, the general and fixed-design regression
frameworks, empirical inner products and norms, localized function balls, population and empirical
excess risks (including the empirical probability measure $\mathbb{P}_n$ specialization), true
optimism, penalized, extended-real indicator, and constrained least-squares $M$-estimators,
compact-set minimizer existence, firm non-expansiveness, and equispaced-grid $q$-variation,
Tikhonov, and total-variation penalties from Martin J. Wainwright, *"Wild refitting for black box
prediction"* (`arXiv:2506.21460v2`).

## Main declarations

- Empirical inner product, norms, and localized balls:
  `Papers.arxiv_2506_21460.empInner`, `Papers.arxiv_2506_21460.empInnerVec`,
  `Papers.arxiv_2506_21460.empNormSq`, `Papers.arxiv_2506_21460.empNorm`,
  `Papers.arxiv_2506_21460.vecEmpNormSq`, `Papers.arxiv_2506_21460.vecEmpNorm`,
  `Papers.arxiv_2506_21460.vecInfNorm`, `Papers.arxiv_2506_21460.empBall`,
  `Papers.arxiv_2506_21460.empNormSq_eq_zero_iff`,
  `Papers.arxiv_2506_21460.empNorm_eq_zero_iff`,
  `Papers.arxiv_2506_21460.abs_empInner_le_empNorm_mul`,
  `Papers.arxiv_2506_21460.abs_empInnerVec_le_vecEmpNorm_mul`,
  `Papers.arxiv_2506_21460.empNorm_add_le`,
  `Papers.arxiv_2506_21460.empNorm_sub_le`,
  `Papers.arxiv_2506_21460.sum_sq_mul_le_of_empNorm_le`,
  `Papers.arxiv_2506_21460.empBall_subset_empBall_of_shift`.
- General, empirical-measure, and fixed-design excess risk and true optimism:
  `Papers.arxiv_2506_21460.generalSqRisk`, `Papers.arxiv_2506_21460.generalExcessRisk`,
  `Papers.arxiv_2506_21460.generalExcessRisk_eq_integral_sq`,
  `Papers.arxiv_2506_21460.generalExcessRisk_nonneg`,
  `Papers.arxiv_2506_21460.generalExcessRisk_eq_integral_sq_of_condExp`,
  `Papers.arxiv_2506_21460.generalExcessRisk_nonneg_of_condExp`,
  `Papers.arxiv_2506_21460.empProbMeasure`,
  `Papers.arxiv_2506_21460.isProbabilityMeasure_empProbMeasure`,
  `Papers.arxiv_2506_21460.generalSqRisk_empProbMeasure`,
  `Papers.arxiv_2506_21460.generalExcessRisk_empProbMeasure_eq_empExcessRisk`,
  `Papers.arxiv_2506_21460.generalExcessRisk_empProbMeasure_noiseless`,
  `Papers.arxiv_2506_21460.generalExcessRisk_empProbMeasure_of_orth`,
  `Papers.arxiv_2506_21460.popExcessRisk`, `Papers.arxiv_2506_21460.empExcessRisk`,
  `Papers.arxiv_2506_21460.trueOptimism`, `Papers.arxiv_2506_21460.popExcessRisk_nonneg`,
  `Papers.arxiv_2506_21460.exists_empExcessRisk_lt_zero`,
  `Papers.arxiv_2506_21460.popExcessRisk_eq_empExcessRisk_add_two_mul_trueOptimism`.
- Penalized, extended-real indicator, and constrained least-squares $M$-estimation and firm
  non-expansiveness:
  `Papers.arxiv_2506_21460.penalizedLeastSquaresObj`,
  `Papers.arxiv_2506_21460.IsPenalizedLeastSquaresEst`,
  `Papers.arxiv_2506_21460.IsNoiselessPenalizedProj`,
  `Papers.arxiv_2506_21460.isNoiselessPenalizedProj_iff`,
  `Papers.arxiv_2506_21460.IsConstrainedLeastSquaresEst`,
  `Papers.arxiv_2506_21460.indicatorEvalPenalty`,
  `Papers.arxiv_2506_21460.extendedPenalizedLeastSquaresObj`,
  `Papers.arxiv_2506_21460.IsExtendedPenalizedLeastSquaresEst`,
  `Papers.arxiv_2506_21460.IsNoiselessExtendedPenalizedProj`,
  `Papers.arxiv_2506_21460.isExtendedPenalizedLeastSquaresEst_indicator_iff`,
  `Papers.arxiv_2506_21460.isNoiselessExtendedPenalizedProj_indicator_iff`,
  `Papers.arxiv_2506_21460.exists_isConstrainedLeastSquaresEst_of_isCompact`,
  `Papers.arxiv_2506_21460.exists_isNoiselessProj_of_isCompact`,
  `Papers.arxiv_2506_21460.exists_constrainedLeastSquaresMap_of_isCompact`,
  `Papers.arxiv_2506_21460.IsFirmlyNonExpansiveAround`,
  `Papers.arxiv_2506_21460.empNorm_le_vecEmpNorm_of_isFirmlyNonExpansiveAround`,
  `Papers.arxiv_2506_21460.variational_ineq_of_isConstrainedLeastSquaresEst`,
  `Papers.arxiv_2506_21460.empNorm_sub_eq_zero_of_isConstrainedLeastSquaresEst`,
  `Papers.arxiv_2506_21460.empNormSq_sub_le_empInnerVec_of_isConstrainedLeastSquaresEst`,
  `Papers.arxiv_2506_21460.empNorm_sub_le_vecEmpNorm_of_isConstrainedLeastSquaresEst`,
  `Papers.arxiv_2506_21460.empNormSq_sub_le_empInnerVec_of_convex_constrainedLeastSquares`,
  `Papers.arxiv_2506_21460.isFirmlyNonExpansiveAround_of_convex_constrainedLeastSquares`.
- Equispaced grid and variation penalties:
  `Papers.arxiv_2506_21460.equispacedGrid`, `Papers.arxiv_2506_21460.qVariationPenalty`,
  `Papers.arxiv_2506_21460.tikhonovPenalty`, `Papers.arxiv_2506_21460.tvPenalty`,
  `Papers.arxiv_2506_21460.qVariationPenalty_zero`,
  `Papers.arxiv_2506_21460.qVariationPenalty_zero_const`,
  `Papers.arxiv_2506_21460.qVariationPenalty_eq_rpow_of_pos`,
  `Papers.arxiv_2506_21460.qVariationPenalty_two`,
  `Papers.arxiv_2506_21460.qVariationPenalty_one`,
  `Papers.arxiv_2506_21460.qVariationPenalty_nonneg`,
  `Papers.arxiv_2506_21460.convexOn_tikhonovPenalty`,
  `Papers.arxiv_2506_21460.convexOn_tvPenalty`.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 1: general squared-error risk and population excess risk
    over a covariate-response distribution and its $L^2$ orthogonality identity and
    non-negativity.
  - Section 2.1: penalized least-squares $M$-estimation,
    empirical distribution $\mathbb{P}_n$ placing mass $1/n$ at each design point, empirical inner
    product, empirical $L^2(\mathbb{P}_n)$ norm, and localized empirical balls (including ball-shift
    inclusion used in `\label{SecLemZopt2Wild}`).
  - Section 2.2:
    fixed-design population excess risk, empirical excess risk (including a concrete negative
    realization), and true optimism decomposition.
  - Section 2.4: equispaced grid $x_i = i / n$ on
    $(0, 1]$ and the $q$-variation penalty family $\sum_{i=1}^{n-1} |f(x_{i+1}) - f(x_i)|^q$
    (guarded at $q = 0$ via indicator jump count) specializing to Tikhonov ($q = 2$) and total
    variation ($q = 1$).
  - Section 3.1: extended-real indicator penalty,
    noiseless penalized projection, constrained least-squares over compact coordinate images,
    uniqueness on the design points over convex classes, and firm non-expansiveness.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2506_21460

/-! ### 1. Empirical inner product, norm, and localized ball -/

/-- The empirical inner product $\langle f, g \rangle_n = \frac{1}{n} \sum_{i=1}^n f(x_i) g(x_i)$
associated with fixed covariates $x_1, \dots, x_n \in \mathcal{X}$. -/
noncomputable def empInner {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) * g (x i)

/-- The empirical inner product $\langle u, f \rangle_n = \frac{1}{n} \sum_{i=1}^n u_i f(x_i)$
between a vector $u \in \mathbb{R}^n$ and a function $f : \mathcal{X} \to \mathbb{R}$ evaluated at
fixed covariates $x_1, \dots, x_n$. -/
noncomputable def empInnerVec {X : Type*} {n : ℕ} (x : Fin n → X) (u : Fin n → ℝ)
    (f : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, u i * f (x i)

/-- The squared empirical norm $\|f\|_n^2 = \frac{1}{n} \sum_{i=1}^n f(x_i)^2$ associated with
fixed covariates $x_1, \dots, x_n \in \mathcal{X}$. -/
noncomputable def empNormSq {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i)) ^ 2

/-- The empirical norm $\|f\|_n = \sqrt{\frac{1}{n} \sum_{i=1}^n f(x_i)^2}$ associated with fixed
covariates $x_1, \dots, x_n \in \mathcal{X}$. -/
noncomputable def empNorm {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) : ℝ :=
  Real.sqrt (empNormSq x f)

/-- The squared empirical norm $\|u\|_n^2 = \frac{1}{n} \sum_{i=1}^n u_i^2$ of a vector
$u \in \mathbb{R}^n$. -/
noncomputable def vecEmpNormSq {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (u i) ^ 2

/-- The empirical norm $\|u\|_n = \sqrt{\frac{1}{n} \sum_{i=1}^n u_i^2}$ of a vector
$u \in \mathbb{R}^n$. -/
noncomputable def vecEmpNorm {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (vecEmpNormSq u)

/-- The $\ell_\infty$ norm $\|u\|_\infty = \max_{1 \le i \le n} |u_i|$ (with value $0$ when
$n = 0$) of a vector $u \in \mathbb{R}^n$. -/
noncomputable def vecInfNorm {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  Finset.fold max 0 (fun i : Fin n ↦ |u i|) Finset.univ

/-- The localized empirical ball $\mathbb{B}_r(g) = \{f \in \mathcal{F} \mid \|f - g\|_n \le r\}$
inside a function class $\mathcal{F}$ centered at $g$ with radius $r$. -/
def empBall {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ)) (g : X → ℝ) (r : ℝ) :
    Set (X → ℝ) :=
  {f ∈ F | empNorm x (f - g) ≤ r}

private lemma fold_max_le_iff {α : Type*} (s : Finset α) (b c : ℝ) (f : α → ℝ) :
    s.fold max b f ≤ c ↔ b ≤ c ∧ ∀ i ∈ s, f i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    constructor
    · rintro ⟨hfa, hb, hs⟩
      refine ⟨hb, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hfa
      · exact hs i hi
    · rintro ⟨hb, hs⟩
      exact ⟨hs a (Finset.mem_insert_self a s), hb, fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)⟩

/-- Characterization of non-negative upper bounds on the vector $\ell_\infty$ norm `vecInfNorm`. -/
theorem vecInfNorm_le_iff {n : ℕ} {u : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    vecInfNorm u ≤ c ↔ ∀ i : Fin n, |u i| ≤ c := by
  rw [vecInfNorm, fold_max_le_iff]
  simp [hc]

/-- The vector $\ell_\infty$ norm `vecInfNorm u` is always non-negative. -/
@[simp]
theorem vecInfNorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecInfNorm u := by
  have h : vecInfNorm u ≤ vecInfNorm u := le_rfl
  rw [vecInfNorm, fold_max_le_iff] at h
  exact h.1

/-- Each coordinate magnitude $|u_i|$ is bounded above by `vecInfNorm u`. -/
theorem abs_le_vecInfNorm {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : |u i| ≤ vecInfNorm u := by
  have h : vecInfNorm u ≤ vecInfNorm u := le_rfl
  rw [vecInfNorm, fold_max_le_iff] at h
  exact h.2 i (Finset.mem_univ i)

/-- Each squared coordinate $u_i^2$ is bounded above by `(vecInfNorm u) ^ 2`. -/
theorem sq_le_vecInfNorm_sq {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    (u i) ^ 2 ≤ (vecInfNorm u) ^ 2 := by
  rw [← sq_abs (u i)]
  exact pow_le_pow_left₀ (abs_nonneg (u i)) (abs_le_vecInfNorm u i) 2

/-- The squared empirical norm `empNormSq x f` is non-negative. -/
@[simp]
theorem empNormSq_nonneg {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    0 ≤ empNormSq x f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The empirical norm `empNorm x f` is non-negative. -/
@[simp]
theorem empNorm_nonneg {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    0 ≤ empNorm x f :=
  Real.sqrt_nonneg _

/-- Squaring `empNorm x f` recovers `empNormSq x f`. -/
@[simp]
theorem empNorm_sq {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    (empNorm x f) ^ 2 = empNormSq x f :=
  Real.sq_sqrt (empNormSq_nonneg x f)

/-- For a positive sample size $n > 0$, the squared empirical norm `empNormSq x f` vanishes if and
only if $f$ vanishes at every design point $x_i$. -/
theorem empNormSq_eq_zero_iff {X : Type*} {n : ℕ} {x : Fin n → X} {f : X → ℝ} (hn : 0 < n) :
    empNormSq x f = 0 ↔ ∀ i : Fin n, f (x i) = 0 := by
  unfold empNormSq
  have hn_inv : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [mul_eq_zero, or_iff_right hn_inv,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (f (x i)))]
  simp

/-- For a positive sample size $n > 0$, the empirical norm `empNorm x f` vanishes if and only if
$f$ vanishes at every design point $x_i$. -/
theorem empNorm_eq_zero_iff {X : Type*} {n : ℕ} {x : Fin n → X} {f : X → ℝ} (hn : 0 < n) :
    empNorm x f = 0 ↔ ∀ i : Fin n, f (x i) = 0 := by
  rw [empNorm, Real.sqrt_eq_zero (empNormSq_nonneg x f), empNormSq_eq_zero_iff hn]

/-- The squared vector empirical norm `vecEmpNormSq u` is non-negative. -/
@[simp]
theorem vecEmpNormSq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecEmpNormSq u :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The vector empirical norm `vecEmpNorm u` is non-negative. -/
@[simp]
theorem vecEmpNorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecEmpNorm u :=
  Real.sqrt_nonneg _

/-- Squaring `vecEmpNorm u` recovers `vecEmpNormSq u`. -/
@[simp]
theorem vecEmpNorm_sq {n : ℕ} (u : Fin n → ℝ) : (vecEmpNorm u) ^ 2 = vecEmpNormSq u :=
  Real.sq_sqrt (vecEmpNormSq_nonneg u)

/-- The squared empirical norm equals the empirical inner product of a function with itself. -/
theorem empNormSq_eq_empInner_self {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    empNormSq x f = empInner x f f := by
  simp [empNormSq, empInner, sq]

/-- Symmetry of the empirical inner product. -/
theorem empInner_comm {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    empInner x f g = empInner x g f := by
  unfold empInner
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (f (x i)) (g (x i))

/-- Left additivity of the empirical inner product. -/
theorem empInner_add_left {X : Type*} {n : ℕ} (x : Fin n → X) (f₁ f₂ g : X → ℝ) :
    empInner x (f₁ + f₂) g = empInner x f₁ g + empInner x f₂ g := by
  unfold empInner
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Right additivity of the empirical inner product. -/
theorem empInner_add_right {X : Type*} {n : ℕ} (x : Fin n → X) (f g₁ g₂ : X → ℝ) :
    empInner x f (g₁ + g₂) = empInner x f g₁ + empInner x f g₂ := by
  unfold empInner
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_add]

/-- Left subtraction in the empirical inner product. -/
theorem empInner_sub_left {X : Type*} {n : ℕ} (x : Fin n → X) (f₁ f₂ g : X → ℝ) :
    empInner x (f₁ - f₂) g = empInner x f₁ g - empInner x f₂ g := by
  unfold empInner
  simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Right subtraction in the empirical inner product. -/
theorem empInner_sub_right {X : Type*} {n : ℕ} (x : Fin n → X) (f g₁ g₂ : X → ℝ) :
    empInner x f (g₁ - g₂) = empInner x f g₁ - empInner x f g₂ := by
  unfold empInner
  simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_sub]

/-- Left scalar multiplication in the empirical inner product. -/
theorem empInner_smul_left {X : Type*} {n : ℕ} (x : Fin n → X) (c : ℝ) (f g : X → ℝ) :
    empInner x (c • f) g = c * empInner x f g := by
  unfold empInner
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Right scalar multiplication in the empirical inner product. -/
theorem empInner_smul_right {X : Type*} {n : ℕ} (x : Fin n → X) (c : ℝ) (f g : X → ℝ) :
    empInner x f (c • g) = c * empInner x f g := by
  rw [empInner_comm, empInner_smul_left, empInner_comm]

/-- The empirical inner product with zero on the left vanishes. -/
@[simp]
theorem empInner_zero_left {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    empInner x 0 f = 0 := by
  simp [empInner]

/-- The empirical inner product with zero on the right vanishes. -/
@[simp]
theorem empInner_zero_right {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    empInner x f 0 = 0 := by
  simp [empInner]

/-- The squared empirical norm of the zero function is zero. -/
@[simp]
theorem empNormSq_zero {X : Type*} {n : ℕ} (x : Fin n → X) :
    empNormSq x (0 : X → ℝ) = 0 := by
  simp [empNormSq]

/-- The empirical norm of the zero function is zero. -/
@[simp]
theorem empNorm_zero {X : Type*} {n : ℕ} (x : Fin n → X) :
    empNorm x (0 : X → ℝ) = 0 := by
  simp [empNorm]

/-- Negation invariance of `empNormSq`. -/
@[simp]
theorem empNormSq_neg {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    empNormSq x (-f) = empNormSq x f := by
  simp [empNormSq]

/-- Negation invariance of `empNorm`. -/
@[simp]
theorem empNorm_neg {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    empNorm x (-f) = empNorm x f := by
  simp [empNorm]

/-- Symmetry of `empNormSq` under subtraction. -/
theorem empNormSq_sub_comm {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    empNormSq x (f - g) = empNormSq x (g - f) := by
  rw [← empNormSq_neg, neg_sub]

/-- Symmetry of `empNorm` under subtraction. -/
theorem empNorm_sub_comm {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    empNorm x (f - g) = empNorm x (g - f) := by
  rw [empNorm, empNormSq_sub_comm, ← empNorm]

/-- Scalar homogeneity of `empNormSq`. -/
theorem empNormSq_smul {X : Type*} {n : ℕ} (x : Fin n → X) (c : ℝ) (f : X → ℝ) :
    empNormSq x (c • f) = c ^ 2 * empNormSq x f := by
  rw [empNormSq_eq_empInner_self, empInner_smul_left, empInner_smul_right,
    ← empNormSq_eq_empInner_self]
  ring

/-- Positive homogeneity of `empNorm`. -/
theorem empNorm_smul {X : Type*} {n : ℕ} (x : Fin n → X) (c : ℝ) (f : X → ℝ) :
    empNorm x (c • f) = |c| * empNorm x f := by
  rw [empNorm, empNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← empNorm]

/-- `empInnerVec` applied to `(fun i ↦ f (x i))` coincides with `empInner`. -/
theorem empInnerVec_eq_empInner {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    empInnerVec x (fun i ↦ f (x i)) g = empInner x f g :=
  rfl

/-- Left additivity of `empInnerVec`. -/
theorem empInnerVec_add_left {X : Type*} {n : ℕ} (x : Fin n → X) (u₁ u₂ : Fin n → ℝ)
    (f : X → ℝ) :
    empInnerVec x (u₁ + u₂) f = empInnerVec x u₁ f + empInnerVec x u₂ f := by
  unfold empInnerVec
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Right additivity of `empInnerVec`. -/
theorem empInnerVec_add_right {X : Type*} {n : ℕ} (x : Fin n → X) (u : Fin n → ℝ)
    (f₁ f₂ : X → ℝ) :
    empInnerVec x u (f₁ + f₂) = empInnerVec x u f₁ + empInnerVec x u f₂ := by
  unfold empInnerVec
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_add]

/-- Left subtraction in `empInnerVec`. -/
theorem empInnerVec_sub_left {X : Type*} {n : ℕ} (x : Fin n → X) (u₁ u₂ : Fin n → ℝ)
    (f : X → ℝ) :
    empInnerVec x (u₁ - u₂) f = empInnerVec x u₁ f - empInnerVec x u₂ f := by
  unfold empInnerVec
  simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Right subtraction in `empInnerVec`. -/
theorem empInnerVec_sub_right {X : Type*} {n : ℕ} (x : Fin n → X) (u : Fin n → ℝ)
    (f₁ f₂ : X → ℝ) :
    empInnerVec x u (f₁ - f₂) = empInnerVec x u f₁ - empInnerVec x u f₂ := by
  unfold empInnerVec
  simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_sub]

/-- Right scalar multiplication in `empInnerVec`. -/
theorem empInnerVec_smul_right {X : Type*} {n : ℕ} (x : Fin n → X) (u : Fin n → ℝ)
    (c : ℝ) (f : X → ℝ) :
    empInnerVec x u (c • f) = c * empInnerVec x u f := by
  unfold empInnerVec
  simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (u _) c, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- `empInnerVec` vanishes when the right argument is zero. -/
@[simp]
theorem empInnerVec_zero_right {X : Type*} {n : ℕ} (x : Fin n → X) (u : Fin n → ℝ) :
    empInnerVec x u 0 = 0 := by
  simp [empInnerVec]

/-- Binomial expansion of the squared empirical norm of a difference. -/
theorem empNormSq_sub {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    empNormSq x (f - g) = empNormSq x f - 2 * empInner x f g + empNormSq x g := by
  simp only [empNormSq_eq_empInner_self, empInner_sub_left, empInner_sub_right,
    empInner_comm x g f]
  ring

/-- Binomial expansion of the squared empirical norm of a sum. -/
theorem empNormSq_add {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    empNormSq x (f + g) = empNormSq x f + 2 * empInner x f g + empNormSq x g := by
  simp only [empNormSq_eq_empInner_self, empInner_add_left, empInner_add_right,
    empInner_comm x g f]
  ring

/-- Cauchy–Schwarz inequality for `empInnerVec`:
$|\langle u, f \rangle_n| \le \|u\|_n \|f\|_n$. -/
theorem abs_empInnerVec_le_vecEmpNorm_mul {X : Type*} {n : ℕ} (x : Fin n → X)
    (u : Fin n → ℝ) (f : X → ℝ) :
    |empInnerVec x u f| ≤ vecEmpNorm u * empNorm x f := by
  have hcs : (∑ i : Fin n, u i * f (x i)) ^ 2 ≤
      (∑ i : Fin n, (u i) ^ 2) * (∑ i : Fin n, (f (x i)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i ↦ f (x i))
  have hmul : (empInnerVec x u f) ^ 2 ≤ (vecEmpNorm u * empNorm x f) ^ 2 := by
    rw [mul_pow, vecEmpNorm_sq, empNorm_sq]
    unfold empInnerVec vecEmpNormSq empNormSq
    calc
      ((n : ℝ)⁻¹ * ∑ i : Fin n, u i * f (x i)) ^ 2
          = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, u i * f (x i)) ^ 2 := by ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((∑ i : Fin n, (u i) ^ 2) * (∑ i : Fin n, (f (x i)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, (u i) ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i)) ^ 2) := by
          ring
  exact abs_le.mpr
    (abs_le_of_sq_le_sq' hmul (mul_nonneg (vecEmpNorm_nonneg u) (empNorm_nonneg x f)))

/-- Cauchy–Schwarz inequality for `empInner`:
$|\langle f, g \rangle_n| \le \|f\|_n \|g\|_n$. -/
theorem abs_empInner_le_empNorm_mul {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    |empInner x f g| ≤ empNorm x f * empNorm x g :=
  abs_empInnerVec_le_vecEmpNorm_mul x (fun i ↦ f (x i)) g

/-- Triangle inequality for the empirical norm `empNorm`:
$\|f + g\|_n \le \|f\|_n + \|g\|_n$. -/
theorem empNorm_add_le {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    empNorm x (f + g) ≤ empNorm x f + empNorm x g := by
  have hcs : empInner x f g ≤ empNorm x f * empNorm x g :=
    (le_abs_self _).trans (abs_empInner_le_empNorm_mul x f g)
  have hsq : (empNorm x (f + g)) ^ 2 ≤ (empNorm x f + empNorm x g) ^ 2 := by
    rw [empNorm_sq, empNormSq_add, add_sq, empNorm_sq, empNorm_sq]
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq (add_nonneg (empNorm_nonneg x f) (empNorm_nonneg x g))
    (by simpa only [sq] using hsq)

/-- Triangle inequality for differences in the empirical norm `empNorm`:
$\|f - g\|_n \le \|f - h\|_n + \|h - g\|_n$. -/
theorem empNorm_sub_le {X : Type*} {n : ℕ} (x : Fin n → X) (f h g : X → ℝ) :
    empNorm x (f - g) ≤ empNorm x (f - h) + empNorm x (h - g) := by
  have heq : f - g = (f - h) + (h - g) := sub_add_sub_cancel f h g |>.symm
  rw [heq]
  exact empNorm_add_le x (f - h) (h - g)

/-- Quadratic coordinate-sum bound under an empirical norm bound: if $\|f - g\|_n \le r$, then
$\sum_{i=1}^n \left(\frac{1}{n} u_i (f(x_i) - g(x_i))\right)^2 \le \frac{\|u\|_\infty^2}{n} r^2$.
-/
theorem sum_sq_mul_le_of_empNorm_sub_le {X : Type*} {n : ℕ} {x : Fin n → X}
    {f g : X → ℝ} {r : ℝ} (u : Fin n → ℝ) (hfg : empNorm x (f - g) ≤ r) :
    ∑ i : Fin n, ((n : ℝ)⁻¹ * u i * (f (x i) - g (x i))) ^ 2 ≤
      ((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) * r ^ 2 := by
  have hr : 0 ≤ r := (empNorm_nonneg x (f - g)).trans hfg
  have hterm : ∀ i : Fin n,
      ((n : ℝ)⁻¹ * u i * (f (x i) - g (x i))) ^ 2 ≤
        ((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) * ((n : ℝ)⁻¹ * (f (x i) - g (x i)) ^ 2) := fun i ↦ by
    calc
      ((n : ℝ)⁻¹ * u i * (f (x i) - g (x i))) ^ 2
          = (u i) ^ 2 * (((n : ℝ)⁻¹) ^ 2 * (f (x i) - g (x i)) ^ 2) := by ring
      _ ≤ (vecInfNorm u) ^ 2 * (((n : ℝ)⁻¹) ^ 2 * (f (x i) - g (x i)) ^ 2) :=
          mul_le_mul_of_nonneg_right (sq_le_vecInfNorm_sq u i) (by positivity)
      _ = ((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) * ((n : ℝ)⁻¹ * (f (x i) - g (x i)) ^ 2) := by ring
  calc
    ∑ i : Fin n, ((n : ℝ)⁻¹ * u i * (f (x i) - g (x i))) ^ 2
        ≤ ∑ i : Fin n, ((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) *
            ((n : ℝ)⁻¹ * (f (x i) - g (x i)) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) * empNormSq x (f - g) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        rfl
    _ = ((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) * (empNorm x (f - g)) ^ 2 := by
        rw [empNorm_sq]
    _ ≤ ((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) * r ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (empNorm_nonneg x (f - g)) hfg 2) (by positivity)

/-- Quadratic coordinate-sum bound for $f \in \mathbb{B}_r(g)$:
$\sum_{i=1}^n \left(\frac{1}{n} u_i (f(x_i) - g(x_i))\right)^2 \le \frac{\|u\|_\infty^2}{n} r^2$.
-/
theorem sum_sq_mul_le_of_empNorm_le {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {f g : X → ℝ} {r : ℝ} (u : Fin n → ℝ) (hf : f ∈ empBall x F g r) :
    ∑ i : Fin n, ((n : ℝ)⁻¹ * u i * (f (x i) - g (x i))) ^ 2 ≤
      ((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) * r ^ 2 :=
  sum_sq_mul_le_of_empNorm_sub_le u hf.2

/-- Square-root Euclidean norm form of `sum_sq_mul_le_of_empNorm_le` for $f \in \mathbb{B}_r(g)$:
$\sqrt{\sum_{i=1}^n \left(\frac{1}{n} u_i (f(x_i) - g(x_i))\right)^2}
\le \frac{\|u\|_\infty r}{\sqrt{n}}$. -/
theorem sqrt_sum_sq_mul_le_of_empNorm_le {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {f g : X → ℝ} {r : ℝ} (u : Fin n → ℝ) (hf : f ∈ empBall x F g r) :
    Real.sqrt (∑ i : Fin n, ((n : ℝ)⁻¹ * u i * (f (x i) - g (x i))) ^ 2) ≤
      vecInfNorm u * r / Real.sqrt (n : ℝ) := by
  have hr : 0 ≤ r := (empNorm_nonneg x (f - g)).trans hf.2
  calc
    Real.sqrt (∑ i : Fin n, ((n : ℝ)⁻¹ * u i * (f (x i) - g (x i))) ^ 2)
        ≤ Real.sqrt (((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) * r ^ 2) :=
        Real.sqrt_le_sqrt (sum_sq_mul_le_of_empNorm_le u hf)
    _ = vecInfNorm u * r / Real.sqrt (n : ℝ) := by
        rw [show ((n : ℝ)⁻¹ * (vecInfNorm u) ^ 2) * r ^ 2 =
            (vecInfNorm u * r) ^ 2 / (n : ℝ) by ring,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg (vecInfNorm_nonneg u) hr)]

/-- Center membership in an empirical ball of non-negative radius. -/
theorem self_mem_empBall {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)} {g : X → ℝ}
    {r : ℝ} (hg : g ∈ F) (hr : 0 ≤ r) :
    g ∈ empBall x F g r := by
  refine ⟨hg, ?_⟩
  rw [sub_self, empNorm_zero]
  exact hr

/-- Monotonicity of empirical balls in the radius. -/
theorem empBall_mono {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)} {g : X → ℝ}
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    empBall x F g r₁ ⊆ empBall x F g r₂ :=
  fun _ hf ↦ ⟨hf.1, hf.2.trans h⟩

/-- Ball-shift inclusion: if $\|\widehat{f} - f^\dagger\|_n \le \widehat{r}$, then
$\mathbb{B}_r(f^\dagger) \subseteq \mathbb{B}_{r + \widehat{r}}(\widehat{f})$. -/
theorem empBall_subset_empBall_of_shift {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {fproj fhat : X → ℝ} {r rhat : ℝ} (hshift : empNorm x (fhat - fproj) ≤ rhat) :
    empBall x F fproj r ⊆ empBall x F fhat (r + rhat) := by
  intro f hf
  refine ⟨hf.1, ?_⟩
  calc
    empNorm x (f - fhat)
        ≤ empNorm x (f - fproj) + empNorm x (fproj - fhat) := empNorm_sub_le x f fproj fhat
    _ = empNorm x (f - fproj) + empNorm x (fhat - fproj) := by rw [empNorm_sub_comm x fproj fhat]
    _ ≤ r + rhat := add_le_add hf.2 hshift

/-! ### 2. Excess risk and true optimism -/

/-- General random-design squared-error risk
$\overline{R}(f) = \int_\Omega (Y(\omega) - f(X(\omega)))^2 \, d\mu(\omega)$ of a predictor
$f : \mathcal{X} \to \mathbb{R}$ with respect to covariate $X$ and response $Y$ under $\mu$. -/
noncomputable def generalSqRisk {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (cov : Ω → X)
    (resp : Ω → ℝ) (f : X → ℝ) : ℝ :=
  ∫ ω, (resp ω - f (cov ω)) ^ 2 ∂μ

/-- General random-design population excess risk
$\overline{\mathcal{E}}(f) = \overline{R}(f) - \overline{R}(f^*)$ relative to a reference
regression function $f^* : \mathcal{X} \to \mathbb{R}$. -/
noncomputable def generalExcessRisk {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cov : Ω → X) (resp : Ω → ℝ) (fstar f : X → ℝ) : ℝ :=
  generalSqRisk μ cov resp f - generalSqRisk μ cov resp fstar

/-- Under $L^2$ integrability and residual orthogonality
$\int_\Omega (Y(\omega) - f^*(X(\omega))) (f(X(\omega)) - f^*(X(\omega))) \, d\mu(\omega) = 0$,
the general population excess risk equals $\int_\Omega (f(X(\omega)) - f^*(X(\omega)))^2 \, d\mu$.
-/
theorem generalExcessRisk_eq_integral_sq {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cov : Ω → X} {resp : Ω → ℝ} {fstar f : X → ℝ}
    (hf : Integrable (fun ω ↦ (resp ω - f (cov ω)) ^ 2) μ)
    (hfstar : Integrable (fun ω ↦ (resp ω - fstar (cov ω)) ^ 2) μ)
    (hdiff : Integrable (fun ω ↦ (f (cov ω) - fstar (cov ω)) ^ 2) μ)
    (hcross : Integrable (fun ω ↦ (resp ω - fstar (cov ω)) * (f (cov ω) - fstar (cov ω))) μ)
    (horth : ∫ ω, (resp ω - fstar (cov ω)) * (f (cov ω) - fstar (cov ω)) ∂μ = 0) :
    generalExcessRisk μ cov resp fstar f = ∫ ω, (f (cov ω) - fstar (cov ω)) ^ 2 ∂μ := by
  unfold generalExcessRisk generalSqRisk
  rw [← integral_sub hf hfstar]
  have hpoint :
      (fun ω ↦ (resp ω - f (cov ω)) ^ 2 - (resp ω - fstar (cov ω)) ^ 2) =
        fun ω ↦ (f (cov ω) - fstar (cov ω)) ^ 2 -
          2 * ((resp ω - fstar (cov ω)) * (f (cov ω) - fstar (cov ω))) := by
    ext ω
    ring
  rw [hpoint, integral_sub hdiff (hcross.const_mul 2), integral_const_mul, horth]
  ring

/-- Under $L^2$ integrability and residual orthogonality, the general population excess risk is
non-negative. -/
theorem generalExcessRisk_nonneg {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cov : Ω → X} {resp : Ω → ℝ} {fstar f : X → ℝ}
    (hf : Integrable (fun ω ↦ (resp ω - f (cov ω)) ^ 2) μ)
    (hfstar : Integrable (fun ω ↦ (resp ω - fstar (cov ω)) ^ 2) μ)
    (hdiff : Integrable (fun ω ↦ (f (cov ω) - fstar (cov ω)) ^ 2) μ)
    (hcross : Integrable (fun ω ↦ (resp ω - fstar (cov ω)) * (f (cov ω) - fstar (cov ω))) μ)
    (horth : ∫ ω, (resp ω - fstar (cov ω)) * (f (cov ω) - fstar (cov ω)) ∂μ = 0) :
    0 ≤ generalExcessRisk μ cov resp fstar f := by
  rw [generalExcessRisk_eq_integral_sq hf hfstar hdiff hcross horth]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- When $f^*$ is the conditional expectation regression function satisfying
$\mu[Y \mid \sigma(X)] =_{\mathrm{a.e.}} f^* \circ X$ on a finite-measure space and
$Y, f \circ X, f^* \circ X \in L^2(\mu)$, the population excess risk equals
$\int_\Omega (f(X(\omega)) - f^*(X(\omega)))^2 \, d\mu(\omega)$. -/
theorem generalExcessRisk_eq_integral_sq_of_condExp {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [mX : MeasurableSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]
    {cov : Ω → X} {resp : Ω → ℝ} {fstar f : X → ℝ}
    (hcov : Measurable cov) (hf_meas : Measurable f) (hfstar_meas : Measurable fstar)
    (hresp : MemLp resp 2 μ) (hfL2 : MemLp (f ∘ cov) 2 μ) (hfstarL2 : MemLp (fstar ∘ cov) 2 μ)
    (hcond : μ[resp | mX.comap cov] =ᵐ[μ] (fstar ∘ cov)) :
    generalExcessRisk μ cov resp fstar f = ∫ ω, (f (cov ω) - fstar (cov ω)) ^ 2 ∂μ := by
  have hm : mX.comap cov ≤ mΩ := hcov.comap_le
  have _ : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  let g : Ω → ℝ := fun ω ↦ f (cov ω) - fstar (cov ω)
  have hg_meas : Measurable[mX.comap cov] g :=
    (hf_meas.sub hfstar_meas).comp (Measurable.of_comap_le le_rfl)
  have hg_L2 : MemLp g 2 μ := hfL2.sub hfstarL2
  have hres_L2 : MemLp (fun ω ↦ resp ω - fstar (cov ω)) 2 μ := hresp.sub hfstarL2
  have hf_int : Integrable (fun ω ↦ (resp ω - f (cov ω)) ^ 2) μ := (hresp.sub hfL2).integrable_sq
  have hfstar_int : Integrable (fun ω ↦ (resp ω - fstar (cov ω)) ^ 2) μ := hres_L2.integrable_sq
  have hdiff_int : Integrable (fun ω ↦ (f (cov ω) - fstar (cov ω)) ^ 2) μ := hg_L2.integrable_sq
  have hcross_int : Integrable (fun ω ↦ (resp ω - fstar (cov ω)) * g ω) μ :=
    hres_L2.integrable_mul hg_L2
  have hresp_g_int : Integrable (resp * g) μ := hresp.integrable_mul hg_L2
  have hfstar_g_int : Integrable ((fstar ∘ cov) * g) μ := hfstarL2.integrable_mul hg_L2
  have hresp_int : Integrable resp μ := hresp.integrable one_le_two
  have hpull : μ[resp * g | mX.comap cov] =ᵐ[μ] (fstar ∘ cov) * g :=
    (condExp_mul_of_stronglyMeasurable_right (m := mX.comap cov)
      hg_meas.stronglyMeasurable hresp_g_int hresp_int).trans (hcond.mul Filter.EventuallyEq.rfl)
  have hint_eq : ∫ ω, (resp * g) ω ∂μ = ∫ ω, ((fstar ∘ cov) * g) ω ∂μ := by
    calc
      ∫ ω, (resp * g) ω ∂μ = ∫ ω, μ[resp * g | mX.comap cov] ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, ((fstar ∘ cov) * g) ω ∂μ := integral_congr_ae hpull
  have horth : ∫ ω, (resp ω - fstar (cov ω)) * g ω ∂μ = 0 := by
    have hsub_eq : (fun ω ↦ (resp ω - fstar (cov ω)) * g ω) =
        fun ω ↦ (resp * g) ω - ((fstar ∘ cov) * g) ω := by
      ext ω
      simp only [Pi.mul_apply, Function.comp_apply]
      ring
    rw [hsub_eq, integral_sub hresp_g_int hfstar_g_int, hint_eq, sub_self]
  exact generalExcessRisk_eq_integral_sq hf_int hfstar_int hdiff_int hcross_int horth

/-- When $f^*$ is the conditional expectation regression function satisfying
$\mu[Y \mid \sigma(X)] =_{\mathrm{a.e.}} f^* \circ X$ on a finite-measure space and
$Y, f \circ X, f^* \circ X \in L^2(\mu)$, the population excess risk is non-negative. -/
theorem generalExcessRisk_nonneg_of_condExp {Ω X : Type*} [MeasurableSpace Ω]
    [mX : MeasurableSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]
    {cov : Ω → X} {resp : Ω → ℝ} {fstar f : X → ℝ}
    (hcov : Measurable cov) (hf_meas : Measurable f) (hfstar_meas : Measurable fstar)
    (hresp : MemLp resp 2 μ) (hfL2 : MemLp (f ∘ cov) 2 μ) (hfstarL2 : MemLp (fstar ∘ cov) 2 μ)
    (hcond : μ[resp | mX.comap cov] =ᵐ[μ] (fstar ∘ cov)) :
    0 ≤ generalExcessRisk μ cov resp fstar f := by
  rw [generalExcessRisk_eq_integral_sq_of_condExp hcov hf_meas hfstar_meas hresp hfL2 hfstarL2
    hcond]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Fixed-design population excess risk
$\overline{\mathcal{E}}(\widehat{f}) = \|\widehat{f} - f^*\|_n^2 =
\frac{1}{n} \sum_{i=1}^n (\widehat{f}(x_i) - f^*(x_i))^2$. -/
noncomputable def popExcessRisk {X : Type*} {n : ℕ} (x : Fin n → X) (fstar fhat : X → ℝ) : ℝ :=
  empNormSq x (fhat - fstar)

/-- Empirical excess risk
$\widehat{\mathcal{E}}_n(\widehat{f}) = \frac{1}{n} \sum_{i=1}^n (y_i - \widehat{f}(x_i))^2 -
\frac{1}{n} \sum_{i=1}^n (y_i - f^*(x_i))^2$. -/
noncomputable def empExcessRisk {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fstar fhat : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ((y i - fhat (x i)) ^ 2 - (y i - fstar (x i)) ^ 2)

/-- True optimism
$\mathrm{Opt}^\star(\widehat{f}) = \langle w, \widehat{f} - f^* \rangle_n =
\frac{1}{n} \sum_{i=1}^n w_i (\widehat{f}(x_i) - f^*(x_i))$. -/
noncomputable def trueOptimism {X : Type*} {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ)
    (fstar fhat : X → ℝ) : ℝ :=
  empInnerVec x w (fhat - fstar)

/-- The fixed-design population excess risk is always non-negative. -/
@[simp]
theorem popExcessRisk_nonneg {X : Type*} {n : ℕ} (x : Fin n → X) (fstar fhat : X → ℝ) :
    0 ≤ popExcessRisk x fstar fhat :=
  empNormSq_nonneg x (fhat - fstar)

/-- In contrast to the population excess risk, the empirical excess risk can be strictly negative.
-/
theorem exists_empExcessRisk_lt_zero :
    ∃ (x : Fin 1 → ℝ) (y : Fin 1 → ℝ) (fstar fhat : ℝ → ℝ),
      empExcessRisk x y fstar fhat < 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  norm_num [empExcessRisk]

/-- Optimism decomposition: for additive-noise observations $y_i = f^*(x_i) + w_i$,
$\overline{\mathcal{E}}(\widehat{f}) = \widehat{\mathcal{E}}_n(\widehat{f}) +
2 \mathrm{Opt}^\star(\widehat{f})$. -/
theorem popExcessRisk_eq_empExcessRisk_add_two_mul_trueOptimism {X : Type*} {n : ℕ}
    (x : Fin n → X) (fstar fhat : X → ℝ) (w : Fin n → ℝ) :
    popExcessRisk x fstar fhat =
      empExcessRisk x (fun i ↦ fstar (x i) + w i) fstar fhat +
        2 * trueOptimism x w fstar fhat := by
  unfold popExcessRisk empExcessRisk trueOptimism empNormSq empInnerVec
  have hsum :
      (∑ i : Fin n, (fhat (x i) - fstar (x i)) ^ 2) =
        (∑ i : Fin n,
          ((fstar (x i) + w i - fhat (x i)) ^ 2 - (fstar (x i) + w i - fstar (x i)) ^ 2)) +
        2 * ∑ i : Fin n, w i * (fhat (x i) - fstar (x i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, ((fhat - fstar) (x i)) ^ 2
        = (n : ℝ)⁻¹ * ∑ i : Fin n, (fhat (x i) - fstar (x i)) ^ 2 := rfl
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((fstar (x i) + w i - fhat (x i)) ^ 2 - (fstar (x i) + w i - fstar (x i)) ^ 2) +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, w i * ((fhat - fstar) (x i))) := by
        rw [hsum]
        simp only [Pi.sub_apply]
        ring

/-- Empirical probability measure $\mathbb{P}_n$ placing uniform mass $1/n$ on each index
$i \in \{0, \dots, n-1\}$ (via `ProbabilityTheory.uniformOn`). -/
noncomputable def empProbMeasure (n : ℕ) : Measure (Fin n) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))

/-- Definitional unfolding of `empProbMeasure`. -/
theorem empProbMeasure_def (n : ℕ) :
    empProbMeasure n = ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) :=
  rfl

/-- For every positive sample size $n > 0$, `empProbMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_empProbMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (empProbMeasure n) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empProbMeasure, ← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

/-- Under `empProbMeasure n`, `generalSqRisk` equals the fixed-design empirical squared error
$\frac{1}{n} \sum_{i=1}^n (y_i - f(x_i))^2$. -/
theorem generalSqRisk_empProbMeasure {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (f : X → ℝ) :
    generalSqRisk (empProbMeasure n) x y f =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f (x i)) ^ 2 := by
  unfold generalSqRisk empProbMeasure
  rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, Fintype.card_fin]

/-- Under `empProbMeasure n`, `generalExcessRisk` coincides with the fixed-design empirical excess
risk `empExcessRisk x y fstar f`. -/
theorem generalExcessRisk_empProbMeasure_eq_empExcessRisk {X : Type*} {n : ℕ}
    (x : Fin n → X) (y : Fin n → ℝ) (fstar f : X → ℝ) :
    generalExcessRisk (empProbMeasure n) x y fstar f = empExcessRisk x y fstar f := by
  unfold generalExcessRisk empExcessRisk
  rw [generalSqRisk_empProbMeasure, generalSqRisk_empProbMeasure, ← mul_sub,
    ← Finset.sum_sub_distrib]

/-- Under noiseless fixed-design evaluation $y_i = f^*(x_i)$ with `empProbMeasure n`,
`generalExcessRisk` equals `popExcessRisk x fstar f`. -/
theorem generalExcessRisk_empProbMeasure_noiseless {X : Type*} {n : ℕ}
    (x : Fin n → X) (fstar f : X → ℝ) :
    generalExcessRisk (empProbMeasure n) x (fun i ↦ fstar (x i)) fstar f =
      popExcessRisk x fstar f := by
  rw [generalExcessRisk_empProbMeasure_eq_empExcessRisk]
  have h := popExcessRisk_eq_empExcessRisk_add_two_mul_trueOptimism x fstar f 0
  simpa [trueOptimism, empInnerVec] using h.symm

/-- When the residual vector $y_i - f^*(x_i)$ is empirically orthogonal to $f - f^*$ under
`empInnerVec`, `generalExcessRisk` over `empProbMeasure n` equals `popExcessRisk x fstar f`. -/
theorem generalExcessRisk_empProbMeasure_of_orth {X : Type*} {n : ℕ}
    (x : Fin n → X) (y : Fin n → ℝ) (fstar f : X → ℝ)
    (horth : empInnerVec x (fun i ↦ y i - fstar (x i)) (f - fstar) = 0) :
    generalExcessRisk (empProbMeasure n) x y fstar f = popExcessRisk x fstar f := by
  have hy : y = fun i ↦ fstar (x i) + (y i - fstar (x i)) := by
    ext i
    ring
  rw [generalExcessRisk_empProbMeasure_eq_empExcessRisk]
  conv_lhs => rw [hy]
  have h := popExcessRisk_eq_empExcessRisk_add_two_mul_trueOptimism x fstar f
    (fun i ↦ y i - fstar (x i))
  have hopt : trueOptimism x (fun i ↦ y i - fstar (x i)) fstar f = 0 := horth
  linarith

/-! ### 3. Penalized least-squares M-estimators, noiseless projection, and firm non-expansiveness -/

/-- The penalized least-squares objective
$\frac{1}{n} \sum_{i=1}^n (y_i - f(x_i))^2 + \mathcal{P}(f)$. -/
noncomputable def penalizedLeastSquaresObj {X : Type*} {n : ℕ} (x : Fin n → X)
    (P : (X → ℝ) → ℝ) (y : Fin n → ℝ) (f : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f (x i)) ^ 2 + P f

/-- Predicate stating that $\widehat{f} \in \mathcal{F}$ is a global minimizer of the penalized
least-squares objective over $\mathcal{F}$. -/
def IsPenalizedLeastSquaresEst {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (P : (X → ℝ) → ℝ) (y : Fin n → ℝ) (fhat : X → ℝ) : Prop :=
  fhat ∈ F ∧ ∀ f ∈ F, penalizedLeastSquaresObj x P y fhat ≤ penalizedLeastSquaresObj x P y f

/-- Predicate stating that $f^\dagger \in \mathcal{F}$ is a noiseless penalized projection of $f^*$
onto $\mathcal{F}$, minimizing $\|f - f^*\|_n^2 + \mathcal{P}(f)$ over $f \in \mathcal{F}$. -/
def IsNoiselessPenalizedProj {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (P : (X → ℝ) → ℝ) (fstar fproj : X → ℝ) : Prop :=
  IsPenalizedLeastSquaresEst x F P (fun i ↦ fstar (x i)) fproj

/-- Characterization of `IsNoiselessPenalizedProj` in terms of the squared empirical norm
$\|f - f^*\|_n^2 + \mathcal{P}(f)$. -/
theorem isNoiselessPenalizedProj_iff {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (P : (X → ℝ) → ℝ) (fstar fproj : X → ℝ) :
    IsNoiselessPenalizedProj x F P fstar fproj ↔
      fproj ∈ F ∧
        ∀ f ∈ F, empNormSq x (fproj - fstar) + P fproj ≤ empNormSq x (f - fstar) + P f := by
  have heq : ∀ f : X → ℝ,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (fstar (x i) - f (x i)) ^ 2) = empNormSq x (f - fstar) := fun f ↦ by
    unfold empNormSq
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  simp [IsNoiselessPenalizedProj, IsPenalizedLeastSquaresEst, penalizedLeastSquaresObj, heq]

/-- Predicate stating that $\widehat{f} \in \mathcal{F}$ is a constrained least-squares estimator
over $\mathcal{F}$ minimizing $\frac{1}{n} \sum_{i=1}^n (y_i - f(x_i))^2$ over $f \in \mathcal{F}$.
-/
def IsConstrainedLeastSquaresEst {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat : X → ℝ) : Prop :=
  fhat ∈ F ∧
    ∀ f ∈ F, (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - fhat (x i)) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f (x i)) ^ 2

/-- Constrained least-squares estimation coincides with penalized least-squares estimation under
the identically zero penalty on $\mathcal{F}$. -/
theorem isConstrainedLeastSquaresEst_iff_isPenalizedLeastSquaresEst_zero {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (y : Fin n → ℝ) (fhat : X → ℝ) :
    IsConstrainedLeastSquaresEst x F y fhat ↔
      IsPenalizedLeastSquaresEst x F (fun _ ↦ 0) y fhat := by
  simp [IsConstrainedLeastSquaresEst, IsPenalizedLeastSquaresEst, penalizedLeastSquaresObj]

/-- Extended-real indicator penalty $\mathcal{P}(f) = 0$ if $(f(x_1), \dots, f(x_n)) \in C$ and
$+\infty$ otherwise, taking values in `WithTop ℝ`. -/
noncomputable def indicatorEvalPenalty {X : Type*} {n : ℕ} (x : Fin n → X)
    (C : Set (Fin n → ℝ)) (f : X → ℝ) : WithTop ℝ :=
  @ite (WithTop ℝ) ((fun i ↦ f (x i)) ∈ C) (Classical.propDecidable _) 0 ⊤

/-- Penalized least-squares objective with extended-real penalty `P : (X → ℝ) → WithTop ℝ`. -/
noncomputable def extendedPenalizedLeastSquaresObj {X : Type*} {n : ℕ} (x : Fin n → X)
    (P : (X → ℝ) → WithTop ℝ) (y : Fin n → ℝ) (f : X → ℝ) : WithTop ℝ :=
  (((n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f (x i)) ^ 2 : ℝ) : WithTop ℝ) + P f

/-- Predicate stating that $\widehat{f} \in \mathcal{F}$ minimizes the extended-real penalized
least-squares objective over $\mathcal{F}$. -/
def IsExtendedPenalizedLeastSquaresEst {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (P : (X → ℝ) → WithTop ℝ) (y : Fin n → ℝ) (fhat : X → ℝ) : Prop :=
  fhat ∈ F ∧
    ∀ f ∈ F, extendedPenalizedLeastSquaresObj x P y fhat ≤
      extendedPenalizedLeastSquaresObj x P y f

/-- Noiseless penalized projection $f^\dagger$ for an extended-real penalty
$\mathcal{P} : (\mathcal{X} \to \mathbb{R}) \to \mathbb{R} \cup \{+\infty\}$. -/
def IsNoiselessExtendedPenalizedProj {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (P : (X → ℝ) → WithTop ℝ) (fstar fproj : X → ℝ) : Prop :=
  IsExtendedPenalizedLeastSquaresEst x F P (fun i ↦ fstar (x i)) fproj

/-- When $\{f \in \mathcal{F} \mid f(x_1^n) \in C\}$ is non-empty, extended-real penalized least
squares with the indicator penalty `indicatorEvalPenalty x C` coincides with constrained least
squares over $\{f \in \mathcal{F} \mid f(x_1^n) \in C\}$. -/
theorem isExtendedPenalizedLeastSquaresEst_indicator_iff {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (C : Set (Fin n → ℝ)) (y : Fin n → ℝ) (fhat : X → ℝ)
    (hne : ∃ f ∈ F, (fun i ↦ f (x i)) ∈ C) :
    IsExtendedPenalizedLeastSquaresEst x F (indicatorEvalPenalty x C) y fhat ↔
      IsConstrainedLeastSquaresEst x {f ∈ F | (fun i ↦ f (x i)) ∈ C} y fhat := by
  classical
  constructor
  · rintro ⟨hfhat_F, hmin⟩
    rcases hne with ⟨f₀, hf₀_F, hf₀_C⟩
    have hfhat_C : (fun i ↦ fhat (x i)) ∈ C := by
      by_contra hnot
      have hle := hmin f₀ hf₀_F
      have htop : extendedPenalizedLeastSquaresObj x (indicatorEvalPenalty x C) y fhat = ⊤ := by
        simp [extendedPenalizedLeastSquaresObj, indicatorEvalPenalty, hnot]
      have hfin : extendedPenalizedLeastSquaresObj x (indicatorEvalPenalty x C) y f₀ =
          (((n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f₀ (x i)) ^ 2 : ℝ) : WithTop ℝ) := by
        simp [extendedPenalizedLeastSquaresObj, indicatorEvalPenalty, hf₀_C]
      rw [htop, hfin, top_le_iff] at hle
      exact WithTop.coe_ne_top hle
    refine ⟨⟨hfhat_F, hfhat_C⟩, ?_⟩
    rintro f ⟨hf_F, hf_C⟩
    have hle := hmin f hf_F
    simpa only [extendedPenalizedLeastSquaresObj, indicatorEvalPenalty, hfhat_C, hf_C,
      ↓reduceIte, add_zero, WithTop.coe_le_coe] using hle
  · rintro ⟨⟨hfhat_F, hfhat_C⟩, hmin⟩
    refine ⟨hfhat_F, fun f hf_F ↦ ?_⟩
    by_cases hf_C : (fun i ↦ f (x i)) ∈ C
    · have hle := hmin f ⟨hf_F, hf_C⟩
      simpa only [extendedPenalizedLeastSquaresObj, indicatorEvalPenalty, hfhat_C, hf_C,
        ↓reduceIte, add_zero, WithTop.coe_le_coe] using hle
    · have htop : extendedPenalizedLeastSquaresObj x (indicatorEvalPenalty x C) y f = ⊤ := by
        simp [extendedPenalizedLeastSquaresObj, indicatorEvalPenalty, hf_C]
      rw [htop]
      exact le_top

/-- When $\{f \in \mathcal{F} \mid f(x_1^n) \in C\}$ is non-empty, noiseless projection under
`indicatorEvalPenalty x C` coincides with constrained noiseless projection onto
$\{f \in \mathcal{F} \mid f(x_1^n) \in C\}$. -/
theorem isNoiselessExtendedPenalizedProj_indicator_iff {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (C : Set (Fin n → ℝ)) (fstar fproj : X → ℝ)
    (hne : ∃ f ∈ F, (fun i ↦ f (x i)) ∈ C) :
    IsNoiselessExtendedPenalizedProj x F (indicatorEvalPenalty x C) fstar fproj ↔
      IsConstrainedLeastSquaresEst x {f ∈ F | (fun i ↦ f (x i)) ∈ C}
        (fun i ↦ fstar (x i)) fproj :=
  isExtendedPenalizedLeastSquaresEst_indicator_iff x F C (fun i ↦ fstar (x i)) fproj hne

/-- If $\mathcal{F}$ is non-empty and its evaluation image
$\{(f(x_1), \dots, f(x_n)) \mid f \in \mathcal{F}\} \subseteq \mathbb{R}^n$ is compact, then a
constrained least-squares estimator exists for every response vector $y \in \mathbb{R}^n$. -/
theorem exists_isConstrainedLeastSquaresEst_of_isCompact {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} (hF : F.Nonempty)
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F)) :
    ∀ y : Fin n → ℝ, ∃ fhat, IsConstrainedLeastSquaresEst x F y fhat := by
  intro y
  set φ : (Fin n → ℝ) → ℝ := fun v ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - v i) ^ 2
  have hφ_cont : Continuous φ := by fun_prop
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hK.exists_isMinOn (hF.image _) hφ_cont.continuousOn
  rcases hv₀_mem with ⟨fhat, hfhat_mem, rfl⟩
  refine ⟨fhat, hfhat_mem, fun f hf ↦ ?_⟩
  exact hv₀_min ⟨f, hf, rfl⟩

/-- Under non-emptiness of $\mathcal{F}$ and compactness of its design-point evaluation image in
$\mathbb{R}^n$, a noiseless projection $f^\dagger$ onto $\mathcal{F}$ exists for any $f^*$. -/
theorem exists_isNoiselessProj_of_isCompact {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} (hF : F.Nonempty)
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F)) (fstar : X → ℝ) :
    ∃ fproj, IsNoiselessPenalizedProj x F (fun _ ↦ 0) fstar fproj := by
  obtain ⟨fproj, hfproj⟩ := exists_isConstrainedLeastSquaresEst_of_isCompact hF hK
    (fun i ↦ fstar (x i))
  exact ⟨fproj, (isConstrainedLeastSquaresEst_iff_isPenalizedLeastSquaresEst_zero x F
    (fun i ↦ fstar (x i)) fproj).mp hfproj⟩

/-- Under non-emptiness of $\mathcal{F}$ and compactness of its design-point evaluation image in
$\mathbb{R}^n$, there exists an estimation map $\mathcal{M} : \mathbb{R}^n \to (\mathcal{X} \to
\mathbb{R})$ selecting a constrained least-squares estimator for every response vector $y$. -/
theorem exists_constrainedLeastSquaresMap_of_isCompact {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} (hF : F.Nonempty)
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F)) :
    ∃ M : (Fin n → ℝ) → (X → ℝ), ∀ y, IsConstrainedLeastSquaresEst x F y (M y) :=
  ⟨fun y ↦ (exists_isConstrainedLeastSquaresEst_of_isCompact hF hK y).choose,
    fun y ↦ (exists_isConstrainedLeastSquaresEst_of_isCompact hF hK y).choose_spec⟩

/-- Predicate stating that an estimation mapping $\mathcal{M} : \mathbb{R}^n \to (\mathcal{X} \to
\mathbb{R})$ is firmly non-expansive around $f^*$: for every perturbation $u \in \mathbb{R}^n$,
$\|\mathcal{M}(f^*(x_1^n) + u) - \mathcal{M}(f^*(x_1^n))\|_n^2 \le
\langle u, \mathcal{M}(f^*(x_1^n) + u) - \mathcal{M}(f^*(x_1^n)) \rangle_n$. -/
def IsFirmlyNonExpansiveAround {X : Type*} {n : ℕ} (x : Fin n → X)
    (M : (Fin n → ℝ) → (X → ℝ)) (fstar : X → ℝ) : Prop :=
  ∀ u : Fin n → ℝ,
    empNormSq x (M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i))) ≤
      empInnerVec x u (M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i)))

/-- Firm non-expansiveness around $f^*$ implies $\ell_2(\mathbb{P}_n)$ non-expansiveness around
$f^*$: $\|\mathcal{M}(f^*(x_1^n) + u) - \mathcal{M}(f^*(x_1^n))\|_n \le \|u\|_n$. -/
theorem empNorm_le_vecEmpNorm_of_isFirmlyNonExpansiveAround {X : Type*} {n : ℕ}
    {x : Fin n → X} {M : (Fin n → ℝ) → (X → ℝ)} {fstar : X → ℝ}
    (hM : IsFirmlyNonExpansiveAround x M fstar) (u : Fin n → ℝ) :
    empNorm x (M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i))) ≤ vecEmpNorm u := by
  set d : X → ℝ := M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i))
  by_cases hd : empNorm x d = 0
  · rw [hd]
    exact vecEmpNorm_nonneg u
  · have hd_pos : 0 < empNorm x d := lt_of_le_of_ne (empNorm_nonneg x d) (Ne.symm hd)
    have h1 : (empNorm x d) ^ 2 ≤ vecEmpNorm u * empNorm x d := by
      rw [empNorm_sq]
      exact (hM u).trans ((le_abs_self _).trans (abs_empInnerVec_le_vecEmpNorm_mul x u d))
    rw [sq] at h1
    exact le_of_mul_le_mul_right h1 hd_pos

/-- First-order variational inequality for constrained least-squares estimation over a convex
function class $\mathcal{F}$: for any $g \in \mathcal{F}$,
$\langle y - \widehat{f}, g - \widehat{f} \rangle_n \le 0$. -/
theorem variational_ineq_of_isConstrainedLeastSquaresEst {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} {y : Fin n → ℝ} {fhat : X → ℝ}
    (hF : Convex ℝ F) (hfhat : IsConstrainedLeastSquaresEst x F y fhat)
    {g : X → ℝ} (hg : g ∈ F) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - fhat (x i)) * (g (x i) - fhat (x i)) ≤ 0 := by
  set A : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - fhat (x i)) * (g (x i) - fhat (x i))
  set B : ℝ := empNormSq x (g - fhat)
  have hB : 0 ≤ B := empNormSq_nonneg x (g - fhat)
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * A ≤ t * B := by
    intro t ht0 ht1
    have hft_mem : (1 - t) • fhat + t • g ∈ F :=
      hF hfhat.1 hg (by linarith) ht0.le (by ring)
    have hmin := hfhat.2 ((1 - t) • fhat + t • g) hft_mem
    have hexpand :
        (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - (((1 - t) • fhat + t • g) (x i))) ^ 2 =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - fhat (x i)) ^ 2 - 2 * t * A + t ^ 2 * B := by
      dsimp only [A, B, empNormSq]
      simp_rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hsum :
          ∑ i : Fin n, (y i - ((1 - t) * fhat (x i) + t * g (x i))) ^ 2 =
            (∑ i : Fin n, (y i - fhat (x i)) ^ 2) -
              2 * t * (∑ i : Fin n, (y i - fhat (x i)) * (g (x i) - fhat (x i))) +
              t ^ 2 * (∑ i : Fin n, (g (x i) - fhat (x i)) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsum]
      ring
    rw [hexpand] at hmin
    have hmul : t * (2 * A) ≤ t * (t * B) := by linarith
    exact le_of_mul_le_mul_left hmul ht0
  by_contra! hA
  set t : ℝ := min 1 (A / (B + 1))
  have ht_pos : 0 < t := lt_min one_pos (div_pos hA (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ A / (B + 1) := min_le_right _ _
  have h2A : 2 * A ≤ t * B := hstep t ht_pos ht_le_one
  have htB : t * B < A := by
    calc
      t * B ≤ (A / (B + 1)) * B := mul_le_mul_of_nonneg_right ht_le_div hB
      _ < (A / (B + 1)) * (B + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one B) (div_pos hA (by linarith))
      _ = A := div_mul_cancel₀ A (by linarith)
  linarith

/-- Any two constrained least-squares estimators for the same response vector $y$ over a convex
function class $\mathcal{F}$ have zero empirical norm difference $\|f_1 - f_2\|_n = 0$. -/
theorem empNorm_sub_eq_zero_of_isConstrainedLeastSquaresEst {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} {y : Fin n → ℝ} {f₁ f₂ : X → ℝ}
    (hF : Convex ℝ F) (hf₁ : IsConstrainedLeastSquaresEst x F y f₁)
    (hf₂ : IsConstrainedLeastSquaresEst x F y f₂) :
    empNorm x (f₁ - f₂) = 0 := by
  have h1 := variational_ineq_of_isConstrainedLeastSquaresEst hF hf₁ hf₂.1
  have h2 := variational_ineq_of_isConstrainedLeastSquaresEst hF hf₂ hf₁.1
  have hsq_le : empNormSq x (f₁ - f₂) ≤ 0 := by
    have hident :
        empNormSq x (f₁ - f₂) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f₁ (x i)) * (f₂ (x i) - f₁ (x i)) +
            (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f₂ (x i)) * (f₁ (x i) - f₂ (x i)) := by
      unfold empNormSq
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply]
      ring
    linarith
  have hsq_zero : empNormSq x (f₁ - f₂) = 0 :=
    le_antisymm hsq_le (empNormSq_nonneg x (f₁ - f₂))
  simp [empNorm, hsq_zero]

/-- Global firm non-expansiveness between any two constrained least-squares estimators over a
convex function class $\mathcal{F}$: if $f_1$ minimizes the constrained least-squares objective for
$y_1$ and $f_2$ minimizes it for $y_2$, then
$\|f_1 - f_2\|_n^2 \le \langle y_1 - y_2, f_1 - f_2 \rangle_n$. -/
theorem empNormSq_sub_le_empInnerVec_of_isConstrainedLeastSquaresEst {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} {y₁ y₂ : Fin n → ℝ} {f₁ f₂ : X → ℝ}
    (hF : Convex ℝ F) (hf₁ : IsConstrainedLeastSquaresEst x F y₁ f₁)
    (hf₂ : IsConstrainedLeastSquaresEst x F y₂ f₂) :
    empNormSq x (f₁ - f₂) ≤ empInnerVec x (y₁ - y₂) (f₁ - f₂) := by
  have h1 := variational_ineq_of_isConstrainedLeastSquaresEst hF hf₁ hf₂.1
  have h2 := variational_ineq_of_isConstrainedLeastSquaresEst hF hf₂ hf₁.1
  have hdiff :
      empNormSq x (f₁ - f₂) - empInnerVec x (y₁ - y₂) (f₁ - f₂) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (y₁ i - f₁ (x i)) * (f₂ (x i) - f₁ (x i)) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, (y₂ i - f₂ (x i)) * (f₁ (x i) - f₂ (x i)) := by
    unfold empNormSq empInnerVec
    rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  linarith

/-- Global $\ell_2(\mathbb{P}_n)$ non-expansiveness between any two constrained least-squares
estimators over a convex function class $\mathcal{F}$:
$\|f_1 - f_2\|_n \le \|y_1 - y_2\|_n$. -/
theorem empNorm_sub_le_vecEmpNorm_of_isConstrainedLeastSquaresEst {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} {y₁ y₂ : Fin n → ℝ} {f₁ f₂ : X → ℝ}
    (hF : Convex ℝ F) (hf₁ : IsConstrainedLeastSquaresEst x F y₁ f₁)
    (hf₂ : IsConstrainedLeastSquaresEst x F y₂ f₂) :
    empNorm x (f₁ - f₂) ≤ vecEmpNorm (y₁ - y₂) := by
  by_cases hd : empNorm x (f₁ - f₂) = 0
  · rw [hd]
    exact vecEmpNorm_nonneg (y₁ - y₂)
  · have hd_pos : 0 < empNorm x (f₁ - f₂) :=
      lt_of_le_of_ne (empNorm_nonneg x (f₁ - f₂)) (Ne.symm hd)
    have h1 : (empNorm x (f₁ - f₂)) ^ 2 ≤ vecEmpNorm (y₁ - y₂) * empNorm x (f₁ - f₂) := by
      rw [empNorm_sq]
      exact (empNormSq_sub_le_empInnerVec_of_isConstrainedLeastSquaresEst hF hf₁ hf₂).trans
        ((le_abs_self _).trans (abs_empInnerVec_le_vecEmpNorm_mul x (y₁ - y₂) (f₁ - f₂)))
    rw [sq] at h1
    exact le_of_mul_le_mul_right h1 hd_pos

/-- Pairwise firm non-expansiveness inequality for constrained least-squares estimators over a
convex function class $\mathcal{F}$: if $\widehat{f}$ minimizes the constrained least-squares
objective for $y_i = f^*(x_i) + w_i$ and $f^\dagger$ minimizes it for $f^*(x_i)$, then
$\|\widehat{f} - f^\dagger\|_n^2 \le \langle w, \widehat{f} - f^\dagger \rangle_n$. -/
theorem empNormSq_sub_le_empInnerVec_of_convex_constrainedLeastSquares {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} {fstar fhat fproj : X → ℝ} {w : Fin n → ℝ}
    (hF : Convex ℝ F)
    (hfhat : IsConstrainedLeastSquaresEst x F (fun i ↦ fstar (x i) + w i) fhat)
    (hfproj : IsConstrainedLeastSquaresEst x F (fun i ↦ fstar (x i)) fproj) :
    empNormSq x (fhat - fproj) ≤ empInnerVec x w (fhat - fproj) := by
  have h1 := variational_ineq_of_isConstrainedLeastSquaresEst hF hfhat hfproj.1
  have h2 := variational_ineq_of_isConstrainedLeastSquaresEst hF hfproj hfhat.1
  have hdiff :
      empNormSq x (fhat - fproj) - empInnerVec x w (fhat - fproj) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (fstar (x i) + w i - fhat (x i)) * (fproj (x i) - fhat (x i)) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, (fstar (x i) - fproj (x i)) * (fhat (x i) - fproj (x i)) := by
    unfold empNormSq empInnerVec
    rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  linarith

/-- Any selection $\mathcal{M} : \mathbb{R}^n \to (\mathcal{X} \to \mathbb{R})$ of constrained
least-squares estimators over a convex function class $\mathcal{F}$ is firmly non-expansive around
every $f^*$. -/
theorem isFirmlyNonExpansiveAround_of_convex_constrainedLeastSquares {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} {M : (Fin n → ℝ) → (X → ℝ)} (fstar : X → ℝ)
    (hF : Convex ℝ F) (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y)) :
    IsFirmlyNonExpansiveAround x M fstar :=
  fun u ↦ empNormSq_sub_le_empInnerVec_of_convex_constrainedLeastSquares hF
    (hM (fun i ↦ fstar (x i) + u i)) (hM (fun i ↦ fstar (x i)))

/-! ### 4. Equispaced grid and variation penalties -/

/-- The equispaced grid $x_i = (i + 1) / n \in (0, 1]$ indexed by $i \in \{0, \dots, n - 1\}$,
representing $\{1 / n, 2 / n, \dots, 1\}$. -/
noncomputable def equispacedGrid (n : ℕ) (i : Fin n) : ℝ :=
  ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)

/-- Discrete $q$-variation penalty $\mathcal{P}_q(f) = \sum_{i=1}^{n-1} |f(x_{i+1}) - f(x_i)|^q$
on the equispaced grid $x_i = i / n$ for $q \ge 0$, guarded at $q = 0$ by the $\ell_0$ jump count
$\sum_{i=1}^{n-1} \mathbf{1}_{f(x_{i+1}) \ne f(x_i)}$ so constant increments contribute $0$. -/
noncomputable def qVariationPenalty {n : ℕ} (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  if q = 0 then
    ∑ i : Fin (n - 1),
      if f (equispacedGrid n ⟨i.val + 1, by omega⟩) =
          f (equispacedGrid n ⟨i.val, by omega⟩) then (0 : ℝ) else 1
  else
    ∑ i : Fin (n - 1),
      |f (equispacedGrid n ⟨i.val + 1, by omega⟩) -
        f (equispacedGrid n ⟨i.val, by omega⟩)| ^ q

/-- At exponent $q = 0$, the $q$-variation penalty counts nonzero adjacent differences on the
equispaced grid. -/
@[simp]
theorem qVariationPenalty_zero {n : ℕ} (f : ℝ → ℝ) :
    qVariationPenalty (n := n) 0 f =
      ∑ i : Fin (n - 1),
        if f (equispacedGrid n ⟨i.val + 1, by omega⟩) =
            f (equispacedGrid n ⟨i.val, by omega⟩) then (0 : ℝ) else 1 := by
  simp [qVariationPenalty]

/-- At exponent $q = 0$, any constant function has zero $q$-variation penalty. -/
theorem qVariationPenalty_zero_const {n : ℕ} (c : ℝ) :
    qVariationPenalty (n := n) 0 (fun _ ↦ c) = 0 := by
  simp [qVariationPenalty_zero]

/-- For any positive exponent $q > 0$, `qVariationPenalty` equals the sum of $q$-th powers of
adjacent absolute differences on the equispaced grid. -/
theorem qVariationPenalty_eq_rpow_of_pos {n : ℕ} {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) :
    qVariationPenalty (n := n) q f =
      ∑ i : Fin (n - 1),
        |f (equispacedGrid n ⟨i.val + 1, by omega⟩) -
          f (equispacedGrid n ⟨i.val, by omega⟩)| ^ q := by
  simp [qVariationPenalty, hq.ne']

/-- Discrete Tikhonov ($q = 2$) penalty $\sum_{i=1}^{n-1} (f(x_{i+1}) - f(x_i))^2$ on the
equispaced grid. -/
noncomputable def tikhonovPenalty {n : ℕ} (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (n - 1),
    (f (equispacedGrid n ⟨i.val + 1, by omega⟩) -
      f (equispacedGrid n ⟨i.val, by omega⟩)) ^ 2

/-- Discrete total-variation ($q = 1$) penalty $\sum_{i=1}^{n-1} |f(x_{i+1}) - f(x_i)|$ on the
equispaced grid. -/
noncomputable def tvPenalty {n : ℕ} (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (n - 1),
    |f (equispacedGrid n ⟨i.val + 1, by omega⟩) -
      f (equispacedGrid n ⟨i.val, by omega⟩)|

/-- At exponent $q = 2$, the $q$-variation penalty coincides with the Tikhonov penalty. -/
@[simp]
theorem qVariationPenalty_two {n : ℕ} (f : ℝ → ℝ) :
    qVariationPenalty (n := n) 2 f = tikhonovPenalty (n := n) f := by
  rw [qVariationPenalty_eq_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold tikhonovPenalty
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

/-- At exponent $q = 1$, the $q$-variation penalty coincides with the total-variation penalty. -/
@[simp]
theorem qVariationPenalty_one {n : ℕ} (f : ℝ → ℝ) :
    qVariationPenalty (n := n) 1 f = tvPenalty (n := n) f := by
  rw [qVariationPenalty_eq_rpow_of_pos one_pos]
  unfold tvPenalty
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Real.rpow_one _

/-- The discrete $q$-variation penalty is always non-negative. -/
theorem qVariationPenalty_nonneg {n : ℕ} (q : ℝ) (f : ℝ → ℝ) :
    0 ≤ qVariationPenalty (n := n) q f := by
  unfold qVariationPenalty
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  · exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q

/-- Convexity of the discrete Tikhonov penalty on the space of functions $\mathbb{R} \to
\mathbb{R}$. -/
theorem convexOn_tikhonovPenalty {n : ℕ} :
    ConvexOn ℝ Set.univ (tikhonovPenalty (n := n)) := by
  refine ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  unfold tikhonovPenalty
  simp_rw [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set u : ℝ := f (equispacedGrid n ⟨i.val + 1, by omega⟩) -
    f (equispacedGrid n ⟨i.val, by omega⟩)
  set v : ℝ := g (equispacedGrid n ⟨i.val + 1, by omega⟩) -
    g (equispacedGrid n ⟨i.val, by omega⟩)
  have hlin :
      (a • f + b • g) (equispacedGrid n ⟨i.val + 1, by omega⟩) -
          (a • f + b • g) (equispacedGrid n ⟨i.val, by omega⟩) =
        a * u + b * v := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    ring
  rw [hlin]
  have hdiff :
      a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc
      a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (u - v) ^ 2 := by positivity
  linarith

/-- Convexity of the discrete total-variation penalty on the space of functions $\mathbb{R} \to
\mathbb{R}$. -/
theorem convexOn_tvPenalty {n : ℕ} :
    ConvexOn ℝ Set.univ (tvPenalty (n := n)) := by
  refine ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  unfold tvPenalty
  simp_rw [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set u : ℝ := f (equispacedGrid n ⟨i.val + 1, by omega⟩) -
    f (equispacedGrid n ⟨i.val, by omega⟩)
  set v : ℝ := g (equispacedGrid n ⟨i.val + 1, by omega⟩) -
    g (equispacedGrid n ⟨i.val, by omega⟩)
  have hlin :
      (a • f + b • g) (equispacedGrid n ⟨i.val + 1, by omega⟩) -
          (a • f + b • g) (equispacedGrid n ⟨i.val, by omega⟩) =
        a * u + b * v := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    ring
  rw [hlin]
  calc
    |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le (a * u) (b * v)
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

end Papers.arxiv_2506_21460
