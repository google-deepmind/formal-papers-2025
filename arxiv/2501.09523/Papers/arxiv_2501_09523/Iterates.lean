module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Firmino, Laurentiu Leustean, "Rates
   of (T-)asymptotic regularity of the generalized Krasnoselskii-Mann-type iteration",
   arXiv:2501.09523, https://arxiv.org/abs/2501.09523v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.QuantitativeRates.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Convex.Uniform.Modulus

import PaperLib.Probability.GenericChaining.UniformConvexity

/-!
# Generalized Krasnoselskii--Mann-Type Iteration and Uniform Convexity Estimates

Formalizes Sections 1, 2, and 2.1 of Paulo Firmino and Laurențiu Leuștean,
"Rates of ($T$-)asymptotic regularity of the generalized Krasnoselskii-Mann-type iteration"
(`arXiv:2501.09523v2`):

- **Regularity predicates (Section 1)**: `IsTAsymptoticallyRegular`,
  `IsRateOfTAsymptoticRegularity`, and bridges to `IsAsymptoticallyRegular` and
  `IsRateOfAsymptoticRegularity`.
- **Generalized Krasnoselskii--Mann iteration and upper-bound sequence (Section 2)**: `genKM`,
  `genKMUpperBound`, and the fundamental norm inequalities for nonexpansive maps and their fixed
  points.
- **Modulus of uniform convexity and main uniform-convexity estimates (Subsection 2.1)**:
  `IsUniformConvexModulus`, equivalence with `UniformConvexSpace` via
  `TauCeti.modulusOfConvexity`, the Hilbert-space modulus `hilbertModulus` ($\varepsilon^2 / 8$),
  generalized convex-combination contraction, and the two uniform-convexity descent bounds for the
  iteration.

## Main declarations

- `IsTAsymptoticallyRegular`, `isTAsymptoticallyRegular_def`, `isTAsymptoticallyRegular_iff`,
  `IsRateOfTAsymptoticRegularity`, `isRateOfTAsymptoticRegularity_def`,
  `isRateOfTAsymptoticRegularity_iff`, `isTAsymptoticallyRegular_of_isRateOfTAsymptoticRegularity`,
  `isRateOfAsymptoticRegularity_iff_norm_succ_sub`, `isAsymptoticallyRegular_iff_norm_succ_sub`
- `genKM`, `genKM_def`, `genKM_zero`, `genKM_succ`, `genKMUpperBound`, `genKMUpperBound_def`,
  `genKMUpperBound_zero`, `genKMUpperBound_succ`, `genKMUpperBound_mono`,
  `genKMUpperBound_nonneg`
- `norm_genKM_succ_sub_le`, `norm_genKM_sub_le_genKMUpperBound`,
  `norm_genKM_succ_sub_self_le_two_mul_upperBound`, `norm_genKM_sub_map_le`,
  `norm_genKM_sub_map_le_upperBound`, `norm_genKM_sub_map_le_of_mem_fixedPoints`,
  `norm_genKM_sub_map_le_upperBound_of_mem_fixedPoints`, `norm_genKM_succ_sub_self_le`,
  `norm_genKM_succ_sub_map_le`
- `IsUniformConvexModulus`, `isUniformConvexModulus_def`, `isUniformConvexModulus_iff`,
  `IsUniformConvexModulus.pos`, `IsUniformConvexModulus.le_one`,
  `IsUniformConvexModulus.midpoint_le`, `IsUniformConvexModulus.uniformConvexSpace`,
  `isUniformConvexModulus_modulusOfConvexity`,
  `uniformConvexSpace_iff_exists_isUniformConvexModulus`,
  `hilbertModulus`, `hilbertModulus_def`, `hilbertModulus_apply`,
  `isUniformConvexModulus_innerProductSpace`, `norm_combo_sub_le_of_isUniformConvexModulus`,
  `norm_genKM_combo_sub_le_basic`, `norm_genKM_combo_sub_le_special`

## Source correspondence

Anchored to `main.tex` (`arXiv:2501.09523v2`, Sections 1, 2, 2.1):
- Section 1 ($T$-asymptotic regularity and rates): `IsTAsymptoticallyRegular`,
  `IsRateOfTAsymptoticRegularity`, `isTAsymptoticallyRegular_of_isRateOfTAsymptoticRegularity`,
  `isRateOfAsymptoticRegularity_iff_norm_succ_sub`, `isAsymptoticallyRegular_iff_norm_succ_sub`
- `\eqref{def-gen-KM}`: `genKM`
- Section 2 ($K_{z,n}$): `genKMUpperBound`, `genKMUpperBound_zero`, `genKMUpperBound_succ`,
  `genKMUpperBound_mono`
- `\eqref{ineq-xn+1-z-xn-z}`: `norm_genKM_succ_sub_le`
- `\eqref{ineq-xn-z-Kzn}`: `norm_genKM_sub_le_genKMUpperBound`
- `\eqref{ineq-xn+1-xn}`: `norm_genKM_succ_sub_self_le_two_mul_upperBound`
- `\eqref{ineq-xn-Txn}`: `norm_genKM_sub_map_le`, `norm_genKM_sub_map_le_upperBound`
- `\label{cor-xn-Txn-xn-z-fixed-point}`: `norm_genKM_sub_map_le_of_mem_fixedPoints`,
  `norm_genKM_sub_map_le_upperBound_of_mem_fixedPoints`
- `\eqref{ineq-xnp1-xn}`: `norm_genKM_succ_sub_self_le`
- `\eqref{ineq-xnp1-Txnp1}`: `norm_genKM_succ_sub_map_le`
- `\eqref{uc-normed-def}` and Hilbert modulus: `IsUniformConvexModulus`,
  `isUniformConvexModulus_modulusOfConvexity`,
  `uniformConvexSpace_iff_exists_isUniformConvexModulus`,
  `hilbertModulus`, `isUniformConvexModulus_innerProductSpace`
- `\label{uc-normed-def-modulus-r-lambda}`: `norm_combo_sub_le_of_isUniformConvexModulus`
- `\label{main-lemma-xn-uc}`, `\label{main-lemma-xn-uc-basic}`: `norm_genKM_combo_sub_le_basic`
- `\label{main-lemma-xn-uc}`, `\label{main-lemma-xn-uc-special}`: `norm_genKM_combo_sub_le_special`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_09523

section Regularity

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in a normed space is $T$-asymptotically regular if
$\|x_n - T(x_n)\| \to 0$ as $n \to \infty$. -/
def IsTAsymptoticallyRegular {X : Type*} [NormedAddCommGroup X] (T : X → X) (x : ℕ → X) : Prop :=
  Filter.Tendsto (fun n ↦ ‖x n - T (x n)‖) Filter.atTop (nhds 0)

/-- Definitional equality for `IsTAsymptoticallyRegular`. -/
theorem isTAsymptoticallyRegular_def {X : Type*} [NormedAddCommGroup X] (T : X → X)
    (x : ℕ → X) :
    IsTAsymptoticallyRegular T x =
      Filter.Tendsto (fun n ↦ ‖x n - T (x n)‖) Filter.atTop (nhds 0) :=
  rfl

/-- Characterization of `IsTAsymptoticallyRegular`. -/
@[simp, grind =]
theorem isTAsymptoticallyRegular_iff {X : Type*} [NormedAddCommGroup X] {T : X → X}
    {x : ℕ → X} :
    IsTAsymptoticallyRegular T x ↔
      Filter.Tendsto (fun n ↦ ‖x n - T (x n)‖) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- A mapping $\varphi : \mathbb{N} \to \mathbb{N}$ is a rate of $T$-asymptotic regularity of
$(x_n)_{n \in \mathbb{N}}$ if it is a rate of convergence of $(\|x_n - T(x_n)\|)$ towards $0$. -/
def IsRateOfTAsymptoticRegularity {X : Type*} [NormedAddCommGroup X] (T : X → X)
    (x : ℕ → X) (φ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ ‖x n - T (x n)‖) 0 φ

/-- Definitional equality for `IsRateOfTAsymptoticRegularity`. -/
theorem isRateOfTAsymptoticRegularity_def {X : Type*} [NormedAddCommGroup X] (T : X → X)
    (x : ℕ → X) (φ : ℕ → ℕ) :
    IsRateOfTAsymptoticRegularity T x φ =
      IsRateOfConvergence (fun n ↦ ‖x n - T (x n)‖) 0 φ :=
  rfl

/-- Pointwise characterization of `IsRateOfTAsymptoticRegularity`. -/
@[simp, grind =]
theorem isRateOfTAsymptoticRegularity_iff {X : Type*} [NormedAddCommGroup X] {T : X → X}
    {x : ℕ → X} {φ : ℕ → ℕ} :
    IsRateOfTAsymptoticRegularity T x φ ↔
      ∀ k n : ℕ, φ k ≤ n → ‖x n - T (x n)‖ ≤ 1 / ((k : ℝ) + 1) := by
  rw [isRateOfTAsymptoticRegularity_def, isRateOfConvergence_iff]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]

/-- Any sequence admitting a rate of $T$-asymptotic regularity is $T$-asymptotically regular. -/
theorem isTAsymptoticallyRegular_of_isRateOfTAsymptoticRegularity
    {X : Type*} [NormedAddCommGroup X] {T : X → X} {x : ℕ → X} {φ : ℕ → ℕ}
    (hφ : IsRateOfTAsymptoticRegularity T x φ) : IsTAsymptoticallyRegular T x :=
  tendsto_of_isRateOfConvergence hφ

/-- Pointwise norm characterization of `IsRateOfAsymptoticRegularity` in terms of
$\|x_{n+1} - x_n\|$. -/
theorem isRateOfAsymptoticRegularity_iff_norm_succ_sub {X : Type*} [NormedAddCommGroup X]
    {x : ℕ → X} {ψ : ℕ → ℕ} :
    IsRateOfAsymptoticRegularity x ψ ↔
      ∀ k n : ℕ, ψ k ≤ n → ‖x (n + 1) - x n‖ ≤ 1 / ((k : ℝ) + 1) := by
  simp only [isRateOfAsymptoticRegularity_iff, dist_eq_norm, norm_sub_rev]

/-- Norm characterization of `IsAsymptoticallyRegular` in terms of $\|x_{n+1} - x_n\| \to 0$. -/
theorem isAsymptoticallyRegular_iff_norm_succ_sub {X : Type*} [NormedAddCommGroup X]
    {x : ℕ → X} :
    IsAsymptoticallyRegular x ↔
      Filter.Tendsto (fun n ↦ ‖x (n + 1) - x n‖) Filter.atTop (nhds 0) := by
  simp only [isAsymptoticallyRegular_iff, dist_eq_norm, norm_sub_rev]

end Regularity

section GenKM

/-- The generalized Krasnoselskii--Mann-type iteration defined by $x_0 = x$ and
$x_{n+1} = \alpha_n x_n + \beta_n T(x_n) + r_n$. -/
def genKM {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (α β : ℕ → ℝ) (r : ℕ → X)
    (x : X) : ℕ → X :=
  Nat.rec x (fun n y ↦ α n • y + β n • T y + r n)

/-- Definitional equality for `genKM`. -/
theorem genKM_def {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (α β : ℕ → ℝ)
    (r : ℕ → X) (x : X) :
    genKM T α β r x = Nat.rec x (fun n y ↦ α n • y + β n • T y + r n) :=
  rfl

/-- Initial value of the generalized Krasnoselskii--Mann-type iteration at $n = 0$. -/
@[simp, grind =]
theorem genKM_zero {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (α β : ℕ → ℝ)
    (r : ℕ → X) (x : X) :
    genKM T α β r x 0 = x :=
  rfl

/-- Recursive step of the generalized Krasnoselskii--Mann-type iteration at $n + 1$. -/
@[simp, grind =]
theorem genKM_succ {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (α β : ℕ → ℝ)
    (r : ℕ → X) (x : X) (n : ℕ) :
    genKM T α β r x (n + 1) =
      α n • genKM T α β r x n + β n • T (genKM T α β r x n) + r n :=
  rfl

/-- The upper-bound sequence
$K_{z,n} = \|x - z\| + \sum_{i=0}^{n-1} \beta_i \|T(z) - z\| +
\sum_{i=0}^{n-1} (1 - \alpha_i - \beta_i) \|z\| + \sum_{i=0}^{n-1} \|r_i\|$. -/
def genKMUpperBound {X : Type*} [NormedAddCommGroup X] (T : X → X) (α β : ℕ → ℝ) (r : ℕ → X)
    (x z : X) (n : ℕ) : ℝ :=
  ‖x - z‖ + (∑ i ∈ Finset.range n, β i * ‖T z - z‖) +
    (∑ i ∈ Finset.range n, (1 - α i - β i) * ‖z‖) + ∑ i ∈ Finset.range n, ‖r i‖

/-- Definitional equality for `genKMUpperBound`. -/
theorem genKMUpperBound_def {X : Type*} [NormedAddCommGroup X] (T : X → X) (α β : ℕ → ℝ)
    (r : ℕ → X) (x z : X) (n : ℕ) :
    genKMUpperBound T α β r x z n =
      ‖x - z‖ + (∑ i ∈ Finset.range n, β i * ‖T z - z‖) +
        (∑ i ∈ Finset.range n, (1 - α i - β i) * ‖z‖) + ∑ i ∈ Finset.range n, ‖r i‖ :=
  rfl

/-- At $n = 0$, `genKMUpperBound` equals $\|x - z\|$. -/
@[simp, grind =]
theorem genKMUpperBound_zero {X : Type*} [NormedAddCommGroup X] (T : X → X) (α β : ℕ → ℝ)
    (r : ℕ → X) (x z : X) :
    genKMUpperBound T α β r x z 0 = ‖x - z‖ := by
  simp [genKMUpperBound]

/-- Recursive increment identity for `genKMUpperBound` at $n + 1$. -/
@[simp, grind =]
theorem genKMUpperBound_succ {X : Type*} [NormedAddCommGroup X] (T : X → X) (α β : ℕ → ℝ)
    (r : ℕ → X) (x z : X) (n : ℕ) :
    genKMUpperBound T α β r x z (n + 1) =
      genKMUpperBound T α β r x z n + β n * ‖T z - z‖ + (1 - α n - β n) * ‖z‖ + ‖r n‖ := by
  simp only [genKMUpperBound, Finset.sum_range_succ]
  ring

/-- When $\beta_i \ge 0$ and $\alpha_i + \beta_i \le 1$ for all $i \in \mathbb{N}$, the sequence
`genKMUpperBound` is monotone in $n$. -/
theorem genKMUpperBound_mono {X : Type*} [NormedAddCommGroup X] (T : X → X) {α β : ℕ → ℝ}
    (r : ℕ → X) (x z : X) (hβ : ∀ i, 0 ≤ β i) (hαβ : ∀ i, α i + β i ≤ 1) :
    Monotone (genKMUpperBound T α β r x z) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [genKMUpperBound_succ]
  have h1 : 0 ≤ β n * ‖T z - z‖ := mul_nonneg (hβ n) (norm_nonneg _)
  have h2 : 0 ≤ (1 - α n - β n) * ‖z‖ := mul_nonneg (by linarith [hαβ n]) (norm_nonneg _)
  have h3 : 0 ≤ ‖r n‖ := norm_nonneg _
  linarith

/-- Nonnegativity of `genKMUpperBound` when $\beta_i \ge 0$ and $\alpha_i + \beta_i \le 1$. -/
theorem genKMUpperBound_nonneg {X : Type*} [NormedAddCommGroup X] (T : X → X) {α β : ℕ → ℝ}
    (r : ℕ → X) (x z : X) (hβ : ∀ i, 0 ≤ β i) (hαβ : ∀ i, α i + β i ≤ 1) (n : ℕ) :
    0 ≤ genKMUpperBound T α β r x z n :=
  (norm_nonneg (x - z)).trans ((genKMUpperBound_zero T α β r x z).symm.trans_le
    (genKMUpperBound_mono T r x z hβ hαβ (Nat.zero_le n)))

/-- One-step distance bound $\|x_{n+1} - z\| \le (\alpha_n + \beta_n)\|x_n - z\| +
\beta_n \|T(z) - z\| + (1 - \alpha_n - \beta_n)\|z\| + \|r_n\|$ for a nonexpansive map $T$. -/
theorem norm_genKM_succ_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ k, α k + β k ≤ 1) (r : ℕ → X) (x z : X) (n : ℕ) :
    ‖genKM T α β r x (n + 1) - z‖ ≤
      (α n + β n) * ‖genKM T α β r x n - z‖ + β n * ‖T z - z‖ +
        (1 - α n - β n) * ‖z‖ + ‖r n‖ := by
  set y : X := genKM T α β r x n
  have hrew : genKM T α β r x (n + 1) - z =
      α n • (y - z) + β n • (T y - z) + (r n - (1 - α n - β n) • z) := by
    rw [genKM_succ]
    change α n • y + β n • T y + r n - z =
      α n • (y - z) + β n • (T y - z) + (r n - (1 - α n - β n) • z)
    module
  have h1 : ‖α n • (y - z)‖ = α n * ‖y - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hα n).1]
  have h2 : ‖β n • (T y - z)‖ ≤ β n * (‖y - z‖ + ‖T z - z‖) := by
    rw [norm_smul, Real.norm_of_nonneg (hβ n).1]
    refine mul_le_mul_of_nonneg_left ?_ (hβ n).1
    have hTyz : ‖T y - T z‖ ≤ ‖y - z‖ := hT (Set.mem_univ y) (Set.mem_univ z)
    have htri : ‖T y - z‖ ≤ ‖T y - T z‖ + ‖T z - z‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (T y - T z) (T z - z)
    linarith
  have h3 : ‖r n - (1 - α n - β n) • z‖ ≤ ‖r n‖ + (1 - α n - β n) * ‖z‖ := by
    have hsub_nn : 0 ≤ 1 - α n - β n := by linarith [hαβ n]
    calc ‖r n - (1 - α n - β n) • z‖
        ≤ ‖r n‖ + ‖(1 - α n - β n) • z‖ := norm_sub_le _ _
      _ = ‖r n‖ + (1 - α n - β n) * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hsub_nn]
  have htri : ‖genKM T α β r x (n + 1) - z‖ ≤
      ‖α n • (y - z)‖ + ‖β n • (T y - z)‖ + ‖r n - (1 - α n - β n) • z‖ := by
    rw [hrew]
    linarith [norm_add_le (α n • (y - z) + β n • (T y - z)) (r n - (1 - α n - β n) • z),
      norm_add_le (α n • (y - z)) (β n • (T y - z))]
  linarith

/-- Uniform upper bound $\|x_n - z\| \le K_{z,n}$ for all $n \in \mathbb{N}$ and $z \in X$. -/
theorem norm_genKM_sub_le_genKMUpperBound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ k, α k + β k ≤ 1) (r : ℕ → X) (x z : X) (n : ℕ) :
    ‖genKM T α β r x n - z‖ ≤ genKMUpperBound T α β r x z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := norm_genKM_succ_sub_le hT hα hβ hαβ r x z n
    have hmul : (α n + β n) * ‖genKM T α β r x n - z‖ ≤ ‖genKM T α β r x n - z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (hαβ n)
    rw [genKMUpperBound_succ]
    linarith

/-- Consecutive iterate displacement bound $\|x_{n+1} - x_n\| \le 2 K_{z,n+1}$. -/
theorem norm_genKM_succ_sub_self_le_two_mul_upperBound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ k, α k + β k ≤ 1) (r : ℕ → X) (x z : X) (n : ℕ) :
    ‖genKM T α β r x (n + 1) - genKM T α β r x n‖ ≤
      2 * genKMUpperBound T α β r x z (n + 1) := by
  have h1 := norm_genKM_sub_le_genKMUpperBound hT hα hβ hαβ r x z (n + 1)
  have h2 := norm_genKM_sub_le_genKMUpperBound hT hα hβ hαβ r x z n
  have hmono : genKMUpperBound T α β r x z n ≤ genKMUpperBound T α β r x z (n + 1) :=
    genKMUpperBound_mono T r x z (fun k ↦ (hβ k).1) hαβ (Nat.le_succ n)
  have htri : ‖genKM T α β r x (n + 1) - genKM T α β r x n‖ ≤
      ‖genKM T α β r x (n + 1) - z‖ + ‖genKM T α β r x n - z‖ := by
    have hsum : genKM T α β r x (n + 1) - genKM T α β r x n =
        (genKM T α β r x (n + 1) - z) + (z - genKM T α β r x n) := by
      abel
    rw [hsum]
    linarith [norm_add_le (genKM T α β r x (n + 1) - z) (z - genKM T α β r x n),
      norm_sub_rev z (genKM T α β r x n)]
  linarith

/-- Residual bound $\|x_n - T(x_n)\| \le 2 \|x_n - z\| + \|z - T(z)\|$ for a nonexpansive map
$T$. -/
theorem norm_genKM_sub_map_le {X : Type*} [NormedAddCommGroup X] [Module ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) (α β : ℕ → ℝ) (r : ℕ → X)
    (x z : X) (n : ℕ) :
    ‖genKM T α β r x n - T (genKM T α β r x n)‖ ≤
      2 * ‖genKM T α β r x n - z‖ + ‖z - T z‖ := by
  set y : X := genKM T α β r x n
  have hTy : ‖T z - T y‖ ≤ ‖z - y‖ := hT (Set.mem_univ z) (Set.mem_univ y)
  have htri : ‖y - T y‖ ≤ ‖y - z‖ + ‖z - T z‖ + ‖T z - T y‖ := by
    have hsum : y - T y = (y - z) + (z - T z) + (T z - T y) := by abel
    rw [hsum]
    linarith [norm_add_le ((y - z) + (z - T z)) (T z - T y), norm_add_le (y - z) (z - T z)]
  rw [norm_sub_rev z y] at hTy
  linarith

/-- Residual upper bound $\|x_n - T(x_n)\| \le 2 K_{z,n} + \|z - T(z)\|$. -/
theorem norm_genKM_sub_map_le_upperBound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ k, α k + β k ≤ 1) (r : ℕ → X) (x z : X) (n : ℕ) :
    ‖genKM T α β r x n - T (genKM T α β r x n)‖ ≤
      2 * genKMUpperBound T α β r x z n + ‖z - T z‖ := by
  have h1 := norm_genKM_sub_map_le hT α β r x z n
  have h2 := norm_genKM_sub_le_genKMUpperBound hT hα hβ hαβ r x z n
  linarith

/-- Residual bound $\|x_n - T(x_n)\| \le 2 \|x_n - z\|$ when $z \in \mathrm{Fix}(T)$. -/
theorem norm_genKM_sub_map_le_of_mem_fixedPoints {X : Type*} [NormedAddCommGroup X] [Module ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) (α β : ℕ → ℝ) (r : ℕ → X) (x : X)
    {z : X} (hz : z ∈ Function.fixedPoints T) (n : ℕ) :
    ‖genKM T α β r x n - T (genKM T α β r x n)‖ ≤ 2 * ‖genKM T α β r x n - z‖ := by
  have h1 := norm_genKM_sub_map_le hT α β r x z n
  have hTz : T z = z := hz
  rw [hTz, sub_self, norm_zero, add_zero] at h1
  exact h1

/-- Residual upper bound $\|x_n - T(x_n)\| \le 2 K_{z,n}$ when $z \in \mathrm{Fix}(T)$. -/
theorem norm_genKM_sub_map_le_upperBound_of_mem_fixedPoints {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ k, α k + β k ≤ 1) (r : ℕ → X) (x : X)
    {z : X} (hz : z ∈ Function.fixedPoints T) (n : ℕ) :
    ‖genKM T α β r x n - T (genKM T α β r x n)‖ ≤ 2 * genKMUpperBound T α β r x z n := by
  have h1 := norm_genKM_sub_map_le_upperBound hT hα hβ hαβ r x z n
  have hTz : T z = z := hz
  rw [hTz, sub_self, norm_zero, add_zero] at h1
  exact h1

/-- Step displacement bound
$\|x_{n+1} - x_n\| \le \beta_n \|x_n - T(x_n)\| + (1 - \alpha_n - \beta_n)\|x_n\| + \|r_n\|$. -/
theorem norm_genKM_succ_sub_self_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X → X) {α β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k) (hαβ : ∀ k, α k + β k ≤ 1)
    (r : ℕ → X) (x : X) (n : ℕ) :
    ‖genKM T α β r x (n + 1) - genKM T α β r x n‖ ≤
      β n * ‖genKM T α β r x n - T (genKM T α β r x n)‖ +
        (1 - α n - β n) * ‖genKM T α β r x n‖ + ‖r n‖ := by
  set y : X := genKM T α β r x n
  have hrew : genKM T α β r x (n + 1) - y =
      β n • (T y - y) - (1 - α n - β n) • y + r n := by
    rw [genKM_succ]
    change α n • y + β n • T y + r n - y = β n • (T y - y) - (1 - α n - β n) • y + r n
    module
  have htri : ‖genKM T α β r x (n + 1) - y‖ ≤
      ‖β n • (T y - y)‖ + ‖(1 - α n - β n) • y‖ + ‖r n‖ := by
    rw [hrew]
    linarith [norm_add_le (β n • (T y - y) - (1 - α n - β n) • y) (r n),
      norm_sub_le (β n • (T y - y)) ((1 - α n - β n) • y)]
  have h1 : ‖β n • (T y - y)‖ = β n * ‖y - T y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hβ n), norm_sub_rev]
  have h2 : ‖(1 - α n - β n) • y‖ = (1 - α n - β n) * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hαβ n])]
  linarith

/-- One-step residual growth bound
$\|x_{n+1} - T(x_{n+1})\| \le \|x_n - T(x_n)\| + 2(1 - \alpha_n - \beta_n)\|x_n\| + 2\|r_n\|$. -/
theorem norm_genKM_succ_sub_map_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T) {α β : ℕ → ℝ}
    (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1) (hαβ : ∀ k, α k + β k ≤ 1)
    (r : ℕ → X) (x : X) (n : ℕ) :
    ‖genKM T α β r x (n + 1) - T (genKM T α β r x (n + 1))‖ ≤
      ‖genKM T α β r x n - T (genKM T α β r x n)‖ +
        2 * (1 - α n - β n) * ‖genKM T α β r x n‖ + 2 * ‖r n‖ := by
  set y : X := genKM T α β r x n
  set y1 : X := genKM T α β r x (n + 1)
  have hrew : T y1 - y1 =
      (T y1 - T y) + (1 - β n) • (T y - y) + (1 - α n - β n) • y - r n := by
    change T y1 - genKM T α β r x (n + 1) =
      (T y1 - T y) + (1 - β n) • (T y - y) + (1 - α n - β n) • y - r n
    rw [genKM_succ]
    change T y1 - (α n • y + β n • T y + r n) =
      (T y1 - T y) + (1 - β n) • (T y - y) + (1 - α n - β n) • y - r n
    module
  have htri : ‖y1 - T y1‖ ≤
      ‖T y1 - T y‖ + ‖(1 - β n) • (T y - y)‖ + ‖(1 - α n - β n) • y‖ + ‖r n‖ := by
    rw [norm_sub_rev, hrew]
    linarith [norm_sub_le ((T y1 - T y) + (1 - β n) • (T y - y) + (1 - α n - β n) • y) (r n),
      norm_add_le ((T y1 - T y) + (1 - β n) • (T y - y)) ((1 - α n - β n) • y),
      norm_add_le (T y1 - T y) ((1 - β n) • (T y - y))]
  have hTy : ‖T y1 - T y‖ ≤ ‖y1 - y‖ := hT (Set.mem_univ y1) (Set.mem_univ y)
  have hy1y := norm_genKM_succ_sub_self_le T (fun k ↦ (hβ k).1) hαβ r x n
  have h1 : ‖(1 - β n) • (T y - y)‖ = (1 - β n) * ‖y - T y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hβ n).2), norm_sub_rev]
  have h2 : ‖(1 - α n - β n) • y‖ = (1 - α n - β n) * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hαβ n])]
  linarith

end GenKM

section UniformConvexity

/-- A mapping $\eta : \mathbb{R} \to \mathbb{R}$ is a modulus of uniform convexity of a real normed
space $X$ if for all $\varepsilon \in (0, 2]$, $\eta(\varepsilon) \in (0, 1]$ and
$\|\frac{1}{2}(x + y)\| \le 1 - \eta(\varepsilon)$ whenever $\|x\| \le 1$, $\|y\| \le 1$, and
$\|x - y\| \ge \varepsilon$. -/
def IsUniformConvexModulus (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
    0 < η ε ∧ η ε ≤ 1 ∧
      ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - η ε

/-- Definitional equality for `IsUniformConvexModulus`. -/
theorem isUniformConvexModulus_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : ℝ → ℝ) :
    IsUniformConvexModulus X η =
      (∀ ε : ℝ, 0 < ε → ε ≤ 2 →
        0 < η ε ∧ η ε ≤ 1 ∧
          ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - η ε) :=
  rfl

/-- Characterization of `IsUniformConvexModulus`. -/
@[simp, grind =]
theorem isUniformConvexModulus_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} :
    IsUniformConvexModulus X η ↔
      ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
        0 < η ε ∧ η ε ≤ 1 ∧
          ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - η ε :=
  Iff.rfl

/-- Positivity of a modulus of uniform convexity on $(0, 2]$. -/
theorem IsUniformConvexModulus.pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {ε : ℝ} (hε₀ : 0 < ε) (hε₂ : ε ≤ 2) :
    0 < η ε :=
  (hη ε hε₀ hε₂).1

/-- Upper bound $\eta(\varepsilon) \le 1$ on $(0, 2]$ for a modulus of uniform convexity. -/
theorem IsUniformConvexModulus.le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {ε : ℝ} (hε₀ : 0 < ε) (hε₂ : ε ≤ 2) :
    η ε ≤ 1 :=
  (hη ε hε₀ hε₂).2.1

/-- Midpoint contraction inequality from a modulus of uniform convexity. -/
theorem IsUniformConvexModulus.midpoint_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {ε : ℝ} (hε₀ : 0 < ε) (hε₂ : ε ≤ 2)
    {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ε ≤ ‖x - y‖) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - η ε :=
  (hη ε hε₀ hε₂).2.2 x y hx hy hxy

/-- Any normed space admitting a modulus of uniform convexity is a `UniformConvexSpace`. -/
theorem IsUniformConvexModulus.uniformConvexSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) : UniformConvexSpace X := by
  refine ⟨fun ε hε ↦ ⟨2 * η (min ε 2), mul_pos two_pos (hη.pos (lt_min hε two_pos)
    (min_le_right ε 2)), fun x hx y hy hxy ↦ ?_⟩⟩
  have hmid := hη.midpoint_le (lt_min hε two_pos) (min_le_right ε 2) hx.le hy.le
    ((min_le_left ε 2).trans hxy)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hmid
  linarith

/-- In any `UniformConvexSpace`, `TauCeti.modulusOfConvexity X` is a modulus of uniform
convexity. -/
theorem isUniformConvexModulus_modulusOfConvexity (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X] :
    IsUniformConvexModulus X (TauCeti.modulusOfConvexity X) := by
  intro ε hε₀ _
  refine ⟨TauCeti.modulusOfConvexity_pos X hε₀, TauCeti.modulusOfConvexity_le_one X ε, ?_⟩
  intro x y hx hy hxy
  have hle := TauCeti.modulusOfConvexity_le X hx hy hxy
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith

/-- A real normed space is uniformly convex if and only if it admits a modulus of uniform
convexity. -/
theorem uniformConvexSpace_iff_exists_isUniformConvexModulus {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    UniformConvexSpace X ↔ ∃ η, IsUniformConvexModulus X η :=
  ⟨fun _ ↦ ⟨TauCeti.modulusOfConvexity X, isUniformConvexModulus_modulusOfConvexity X⟩,
   fun ⟨_, hη⟩ ↦ hη.uniformConvexSpace⟩

/-- The canonical Hilbert-space modulus of uniform convexity
$\eta(\varepsilon) = \varepsilon^2 / 8$. -/
noncomputable def hilbertModulus (ε : ℝ) : ℝ := ε ^ 2 / 8

/-- Definitional equality for `hilbertModulus`. -/
theorem hilbertModulus_def : hilbertModulus = fun ε ↦ ε ^ 2 / 8 := rfl

/-- Pointwise evaluation formula for `hilbertModulus`. -/
@[simp, grind =]
theorem hilbertModulus_apply (ε : ℝ) : hilbertModulus ε = ε ^ 2 / 8 := rfl

/-- Every real inner product space admits `hilbertModulus` ($\varepsilon \mapsto \varepsilon^2 / 8$)
as a modulus of uniform convexity. -/
theorem isUniformConvexModulus_innerProductSpace {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    IsUniformConvexModulus X hilbertModulus := by
  intro ε hε₀ hε₂
  refine ⟨by rw [hilbertModulus_apply]; positivity, ?_, ?_⟩
  · rw [hilbertModulus_apply]
    nlinarith
  · intro x y hx hy hxy
    have huc := ProbabilityTheory.isUniformlyPConvex_innerProductSpace (E := X) x y hx hy
    rw [Real.rpow_two] at huc
    have hsq : ε ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hε₀.le hxy 2
    rw [hilbertModulus_apply]
    linarith

private lemma norm_combo_le_of_isUniformConvexModulus_unit {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {ε t : ℝ} (hε₀ : 0 < ε)
    (hε₂ : ε ≤ 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ε ≤ ‖x - y‖) :
    ‖(1 - t) • x + t • y‖ ≤ 1 - 2 * t * (1 - t) * η ε := by
  have hhalf : ∀ {s : ℝ} {u v : X}, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ε ≤ ‖u - v‖ → 0 ≤ s → s ≤ 1 / 2 →
      ‖(1 - s) • u + s • v‖ ≤ 1 - 2 * s * (1 - s) * η ε := by
    intro s u v hu hv huv hs₀ hs_half
    have hrew : (1 - s) • u + s • v =
        (1 - 2 * s) • u + (2 * s) • ((1 / 2 : ℝ) • (u + v)) := by
      module
    have hmid := hη.midpoint_le hε₀ hε₂ hu hv huv
    have htri : ‖(1 - s) • u + s • v‖ ≤
        ‖(1 - 2 * s) • u‖ + ‖(2 * s) • ((1 / 2 : ℝ) • (u + v))‖ := by
      rw [hrew]
      exact norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)] at htri
    have h1 : (1 - 2 * s) * ‖u‖ ≤ 1 - 2 * s := mul_le_of_le_one_right (by linarith) hu
    have h2 : (2 * s) * ‖(1 / 2 : ℝ) • (u + v)‖ ≤ (2 * s) * (1 - η ε) :=
      mul_le_mul_of_nonneg_left hmid (by linarith)
    have h3 : 2 * s * (1 - s) * η ε ≤ 2 * s * η ε :=
      by nlinarith [mul_nonneg hs₀ (hη.pos hε₀ hε₂).le]
    linarith
  rcases le_total t (1 / 2) with ht_le | ht_ge
  · exact hhalf hx hy hxy ht.1 ht_le
  · have hsym : (1 - t) • x + t • y = (1 - (1 - t)) • y + (1 - t) • x := by module
    rw [hsym]
    have hle := hhalf hy hx (by rwa [norm_sub_rev]) (sub_nonneg.mpr ht.2) (by linarith)
    linarith

/-- Scaled convex-combination contraction in a uniformly convex space with modulus $\eta$: if
$\|u - a\| \le s$, $\|v - a\| \le s$, and $\|u - v\| \ge \varepsilon s$ for $\varepsilon \in (0, 2]$
and $s > 0$, then $\|(1 - t) u + t v - a\| \le (1 - 2 t (1 - t) \eta(\varepsilon)) s$ for all
$t \in [0, 1]$. -/
theorem norm_combo_sub_le_of_isUniformConvexModulus {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {ε s t : ℝ} (hε₀ : 0 < ε)
    (hε₂ : ε ≤ 2) (hs : 0 < s) {u v a : X} (hu : ‖u - a‖ ≤ s) (hv : ‖v - a‖ ≤ s)
    (huv : ε * s ≤ ‖u - v‖) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - t) • u + t • v - a‖ ≤ (1 - 2 * t * (1 - t) * η ε) * s := by
  set x₀ : X := s⁻¹ • (u - a)
  set y₀ : X := s⁻¹ • (v - a)
  have hs_inv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  have hx₀ : ‖x₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs_inv]
    exact inv_mul_le_one_of_le₀ hu hs.le
  have hy₀ : ‖y₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs_inv]
    exact inv_mul_le_one_of_le₀ hv hs.le
  have hx₀y₀ : ε ≤ ‖x₀ - y₀‖ := by
    have hdiff : x₀ - y₀ = s⁻¹ • (u - v) := by
      dsimp only [x₀, y₀]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hs_inv]
    calc ε = s⁻¹ * (ε * s) := by field_simp [hs.ne']
      _ ≤ s⁻¹ * ‖u - v‖ := mul_le_mul_of_nonneg_left huv hs_inv
  have hcomb : (1 - t) • u + t • v - a = s • ((1 - t) • x₀ + t • y₀) := by
    dsimp only [x₀, y₀]
    rw [smul_add, smul_comm s (1 - t), smul_comm s t,
      smul_inv_smul₀ hs.ne', smul_inv_smul₀ hs.ne']
    module
  rw [hcomb, norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_combo_le_of_isUniformConvexModulus_unit hη hε₀ hε₂ ht hx₀ hy₀ hx₀y₀) hs.le

/-- Basic uniform-convexity descent estimate for the convex combination
$\alpha_n x_n + \beta_n T(x_n)$ around a fixed point $z$ when
$\gamma \le \|x_n - z\| \le \delta$ and $\|x_n - T(x_n)\| \ge \theta$. -/
theorem norm_genKM_combo_sub_le_basic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {α β : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ k, α k + β k ≤ 1) {r : ℕ → X} {x z : X} (hz : z ∈ Function.fixedPoints T)
    {n : ℕ} (hn : 0 < α n + β n) {γ δ θ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hγ_le : γ ≤ ‖genKM T α β r x n - z‖) (h_le : ‖genKM T α β r x n - z‖ ≤ δ)
    (hθ_le : θ ≤ ‖genKM T α β r x n - T (genKM T α β r x n)‖) :
    ‖α n • genKM T α β r x n + β n • T (genKM T α β r x n) - (α n + β n) • z‖ ≤
      ‖genKM T α β r x n - z‖ - (2 * γ * α n * β n / (α n + β n)) * η (θ / δ) := by
  set y : X := genKM T α β r x n
  set c : ℝ := α n + β n
  set t : ℝ := β n / c
  have hynz : 0 < ‖y - z‖ := hγ.trans_le hγ_le
  have hfix : ‖y - T y‖ ≤ 2 * ‖y - z‖ :=
    norm_genKM_sub_map_le_of_mem_fixedPoints hT α β r x hz n
  have hε₀ : 0 < θ / δ := div_pos hθ hδ
  have hε₂ : θ / δ ≤ 2 := (div_le_iff₀ hδ).mpr (by linarith)
  have hs : 0 < c * ‖y - z‖ := mul_pos hn hynz
  have hu : ‖c • y - c • z‖ ≤ c * ‖y - z‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hn.le]
  have hv : ‖c • T y - c • z‖ ≤ c * ‖y - z‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hn.le]
    have hTz : T z = z := hz
    have hTy : ‖T y - z‖ ≤ ‖y - z‖ := by
      nth_rw 1 [← hTz]
      exact hT (Set.mem_univ y) (Set.mem_univ z)
    exact mul_le_mul_of_nonneg_left hTy hn.le
  have huv : (θ / δ) * (c * ‖y - z‖) ≤ ‖c • y - c • T y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hn.le]
    calc (θ / δ) * (c * ‖y - z‖) = c * (θ * (‖y - z‖ / δ)) := by ring
      _ ≤ c * (θ * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((div_le_one hδ).mpr h_le) hθ.le) hn.le
      _ = c * θ := by rw [mul_one]
      _ ≤ c * ‖y - T y‖ := mul_le_mul_of_nonneg_left hθ_le hn.le
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hβ n).1 hn.le, (div_le_one hn).mpr (by linarith [(hα n).1])⟩
  have huc := norm_combo_sub_le_of_isUniformConvexModulus hη hε₀ hε₂ hs hu hv huv ht
  have hcomb : (1 - t) • (c • y) + t • (c • T y) - c • z = α n • y + β n • T y - c • z := by
    dsimp only [t]
    rw [smul_smul, smul_smul, show (1 - β n / c) * c = α n by
        field_simp [hn.ne']; dsimp only [c]; ring,
      div_mul_cancel₀ _ hn.ne']
  have hrhs : (1 - 2 * t * (1 - t) * η (θ / δ)) * (c * ‖y - z‖) =
      c * ‖y - z‖ - (2 * ‖y - z‖ * α n * β n / c) * η (θ / δ) := by
    dsimp only [t]
    have hc_eq : c = α n + β n := rfl
    field_simp [hn.ne']
    rw [hc_eq]
    ring
  rw [hcomb, hrhs] at huc
  have hfirst : c * ‖y - z‖ ≤ ‖y - z‖ := mul_le_of_le_one_left (norm_nonneg _) (hαβ n)
  have hcoeff : 0 ≤ (2 * α n * β n / c) * η (θ / δ) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hα n).1) (hβ n).1) hn.le)
      (hη.pos hε₀ hε₂).le
  have hsecond : (2 * γ * α n * β n / c) * η (θ / δ) ≤
      (2 * ‖y - z‖ * α n * β n / c) * η (θ / δ) := by
    have hmul := mul_le_mul_of_nonneg_right hγ_le hcoeff
    linarith [show γ * ((2 * α n * β n / c) * η (θ / δ)) =
        (2 * γ * α n * β n / c) * η (θ / δ) by ring,
      show ‖y - z‖ * ((2 * α n * β n / c) * η (θ / δ)) =
        (2 * ‖y - z‖ * α n * β n / c) * η (θ / δ) by ring]
  linarith

/-- Specialized uniform-convexity descent estimate when $\eta(\varepsilon) =
\varepsilon \tilde{\eta}(\varepsilon)$ with $\tilde{\eta}$ monotone on $(0, 2]$, eliminating
the lower bound $\gamma$ on $\|x_n - z\|$. -/
theorem norm_genKM_combo_sub_le_special {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {α β : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : ∀ k, α k + β k ≤ 1) {r : ℕ → X} {x z : X} (hz : z ∈ Function.fixedPoints T)
    {n : ℕ} (hn : 0 < α n + β n) {η_tilde : ℝ → ℝ}
    (hdecomp : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, η ε = ε * η_tilde ε)
    (hmono : MonotoneOn η_tilde (Set.Ioc (0 : ℝ) 2)) {δ_star θ : ℝ}
    (hδ : 0 < δ_star) (hθ : 0 < θ) (h_le : ‖genKM T α β r x n - z‖ ≤ δ_star)
    (hθ_le : θ ≤ ‖genKM T α β r x n - T (genKM T α β r x n)‖) :
    ‖α n • genKM T α β r x n + β n • T (genKM T α β r x n) - (α n + β n) • z‖ ≤
      ‖genKM T α β r x n - z‖ - (2 * θ * α n * β n / (α n + β n)) * η_tilde (θ / δ_star) := by
  set y : X := genKM T α β r x n
  have hfix : ‖y - T y‖ ≤ 2 * ‖y - z‖ :=
    norm_genKM_sub_map_le_of_mem_fixedPoints hT α β r x hz n
  have hynz : 0 < ‖y - z‖ := by linarith
  have hbasic :=
    norm_genKM_combo_sub_le_basic hη hT hα hβ hαβ hz hn hynz hynz hθ le_rfl le_rfl hθ_le
  have hmem1 : θ / δ_star ∈ Set.Ioc (0 : ℝ) 2 :=
    ⟨div_pos hθ hδ, (div_le_iff₀ hδ).mpr (by linarith)⟩
  have hmem2 : θ / ‖y - z‖ ∈ Set.Ioc (0 : ℝ) 2 :=
    ⟨div_pos hθ hynz, (div_le_iff₀ hynz).mpr (by linarith)⟩
  have hfrac : θ / δ_star ≤ θ / ‖y - z‖ := div_le_div_of_nonneg_left hθ.le hynz h_le
  have hη_eq : η (θ / ‖y - z‖) = (θ / ‖y - z‖) * η_tilde (θ / ‖y - z‖) := hdecomp _ hmem2
  have hη_mono : η_tilde (θ / δ_star) ≤ η_tilde (θ / ‖y - z‖) := hmono hmem1 hmem2 hfrac
  have hcoeff : 0 ≤ 2 * θ * α n * β n / (α n + β n) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hθ.le) (hα n).1) (hβ n).1) hn.le
  have heq : (2 * ‖y - z‖ * α n * β n / (α n + β n)) * η (θ / ‖y - z‖) =
      (2 * θ * α n * β n / (α n + β n)) * η_tilde (θ / ‖y - z‖) := by
    rw [hη_eq]
    field_simp [hynz.ne']
  have hle_term : (2 * θ * α n * β n / (α n + β n)) * η_tilde (θ / δ_star) ≤
      (2 * θ * α n * β n / (α n + β n)) * η_tilde (θ / ‖y - z‖) :=
    mul_le_mul_of_nonneg_left hη_mono hcoeff
  linarith

end UniformConvexity

end Papers.arxiv_2501_09523
