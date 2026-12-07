module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Vu, Konstantinos Slavakis, "Online
   reinforcement learning via sparse Gaussian mixture model Q-functions", arXiv:2509.14585 (v3),
   https://arxiv.org/abs/2509.14585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2509_14585.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.PosDef

/-!
# Hadamard Overparametrization, Joint Smoothness, and Active-Component Sparsity

This module formalizes the Hadamard weight overparametrization equivalence to $\ell_{2/J}$
quasi-norm regularization, full joint $C^\infty$ smoothness of the regularized empirical
Bellman-residual objective across all parameters $(\boldsymbol{\Upsilon}, \boldsymbol{M},
\boldsymbol{C})$ on the open parameter manifold $\mathfrak{M}_K$, non-differentiability of direct
$\ell_p$ penalties ($0 < p \le 1$) at zero, and active-component pruning invariance from
Minh Vu and Konstantinos Slavakis, *Online Reinforcement Learning via Sparse Gaussian Mixture Model
Q-Functions* (`arXiv:2509.14585v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_14585.quasiNormPow`,
  `Papers.arxiv_2509_14585.quasiNormPow_mul_le_sum_frobeniusNormSq`,
  `Papers.arxiv_2509_14585.balancedHadamardFactors`,
  `Papers.arxiv_2509_14585.isLeast_sum_frobeniusNormSq_hadamardWeights`,
  `Papers.arxiv_2509_14585.sInf_sum_frobeniusNormSq_eq_quasiNormPow`, and
  `Papers.arxiv_2509_14585.sInf_hadamardRegularizer_eq_mul_quasiNormPow`:
  Exact variational equivalence between Frobenius-norm Hadamard regularization and $\ell_{2/J}$
  quasi-norm regularization.
* `Papers.arxiv_2509_14585.SGMMParamAmbient`, `Papers.arxiv_2509_14585.sgmmParamOpenSet`,
  `Papers.arxiv_2509_14585.isOpen_sgmmParamOpenSet`, and
  `Papers.arxiv_2509_14585.SGMMParams.toAmbient`: Ambient Euclidean parameter space and open
  positive-definite parameter domain $\mathfrak{M}_K$.
* `Papers.arxiv_2509_14585.contDiffOn_matrix_inv_isUnit`,
  `Papers.arxiv_2509_14585.contDiffOn_ambientMahalanobisQuad`,
  `Papers.arxiv_2509_14585.contDiffOn_ambientGaussianComponent`,
  `Papers.arxiv_2509_14585.contDiffOn_ambientEvalSGMM`,
  `Papers.arxiv_2509_14585.contDiffOn_ambientEmpiricalParamLoss`, and
  `Papers.arxiv_2509_14585.contDiffOn_ambientRegularizedParamLoss`:
  Full joint $C^\infty$ smoothness in all parameters $(\boldsymbol{\Upsilon}, \boldsymbol{M},
  \boldsymbol{C})$ on the open manifold domain $\mathfrak{M}_K$.
* `Papers.arxiv_2509_14585.not_differentiableAt_abs_rpow_zero`: Non-differentiability of
  $x \mapsto |x|^p$ at $0$ for $0 < p \le 1$.
* `Papers.arxiv_2509_14585.IsActiveComponent`, `Papers.arxiv_2509_14585.IsActiveGaussian`,
  `Papers.arxiv_2509_14585.evalSGMM_eq_sum_activeComponents`, and
  `Papers.arxiv_2509_14585.evalSGMM_eq_sum_activeGaussians`: Active-component pruning invariance.

## Source correspondence

* Section II.B (`MV.tex`, lines 205–268): Hadamard overparametrization, $\ell_{2/J}$ quasi-norm
  equivalence, smoothness of Equation (3b) on $\mathfrak{M}_K$, and non-smoothness of direct
  $\ell_p$ penalties.
* Section IV (`MV.tex`, lines 744–769): Active Gaussian component sparsity and pruning invariance.
-/

public section

namespace Papers.arxiv_2509_14585

open Filter Matrix Topology
open scoped Matrix

/-! ### Hadamard Overparametrization and $\ell_{2/J}$ Quasi-Norm Equivalence -/

/-- The $\ell_{2/J}$ quasi-norm power
$\|\boldsymbol{\Xi}\|_{2/J}^{2/J} \coloneqq \sum_{k=1}^K \sum_{a \in \mathfrak{A}}
|[\boldsymbol{\Xi}]_{k, a}|^{2/J}$ of an effective weight matrix
$\boldsymbol{\Xi} \in \mathbb{R}^{K \times N_a}$. -/
noncomputable def quasiNormPow {K : ℕ} {A : Type*} [Fintype A] (J : ℕ)
    (Ξ : WeightMatrix K A) : ℝ :=
  ∑ k : Fin K, ∑ a : A, |Ξ k a| ^ ((2 : ℝ) / (J : ℝ))

theorem quasiNormPow_def {K : ℕ} {A : Type*} [Fintype A] (J : ℕ) (Ξ : WeightMatrix K A) :
    quasiNormPow J Ξ = ∑ k : Fin K, ∑ a : A, |Ξ k a| ^ ((2 : ℝ) / (J : ℝ)) := by rfl

theorem quasiNormPow_nonneg {K : ℕ} {A : Type*} [Fintype A] (J : ℕ) (Ξ : WeightMatrix K A) :
    0 ≤ quasiNormPow J Ξ := by
  rw [quasiNormPow_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

@[simp]
theorem quasiNormPow_zero {K : ℕ} {A : Type*} [Fintype A] {J : ℕ} (hJ : 0 < J) :
    quasiNormPow J (0 : WeightMatrix K A) = 0 := by
  have hexp : (2 : ℝ) / (J : ℝ) ≠ 0 := div_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hJ.ne')
  simp [quasiNormPow_def, Real.zero_rpow hexp]

theorem quasiNormPow_eq_zero_iff {K : ℕ} {A : Type*} [Fintype A] {J : ℕ} (hJ : 0 < J)
    (Ξ : WeightMatrix K A) :
    quasiNormPow J Ξ = 0 ↔ Ξ = 0 := by
  have hexp : (0 : ℝ) < (2 : ℝ) / (J : ℝ) := by positivity
  rw [quasiNormPow_def]
  refine (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans ?_
  constructor
  · intro h
    ext k a
    have hka := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
      Real.rpow_nonneg (abs_nonneg (Ξ k a')) _).mp (h k (Finset.mem_univ k)) a (Finset.mem_univ a)
    have habs : |Ξ k a| = 0 := (Real.rpow_eq_zero (abs_nonneg _) hexp.ne').mp hka
    exact abs_eq_zero.mp habs
  · rintro rfl
    intro k _
    simp [Real.zero_rpow hexp.ne']

/-- For $J = 1$ (no Hadamard overparametrization), $\|\boldsymbol{\Xi}\|_{2/1}^{2/1}$ coincides
with the squared Frobenius norm $\|\boldsymbol{\Xi}\|_{\mathrm{F}}^2$. -/
theorem quasiNormPow_one_eq_frobeniusNormSq {K : ℕ} {A : Type*} [Fintype A]
    (Ξ : WeightMatrix K A) :
    quasiNormPow 1 Ξ = frobeniusNormSq Ξ := by
  rw [quasiNormPow_def, frobeniusNormSq_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  norm_num [sq_abs]

/-- For $J = 2$, $\|\boldsymbol{\Xi}\|_{2/2}^{2/2}$ coincides with the classical entrywise
$\ell_1$ norm $\sum_{k=1}^K \sum_{a \in \mathfrak{A}} |[\boldsymbol{\Xi}]_{k, a}|$. -/
theorem quasiNormPow_two_eq_l1Norm {K : ℕ} {A : Type*} [Fintype A]
    (Ξ : WeightMatrix K A) :
    quasiNormPow 2 Ξ = ∑ k : Fin K, ∑ a : A, |Ξ k a| := by
  rw [quasiNormPow_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  norm_num

/-- For $J > 2$, the induced quasi-norm exponent $p = 2/J$ satisfies $0 < 2/J < 1$, confirming
that Hadamard overparametrization of depth $J > 2$ induces a strictly sub-$\ell_1$ nonconvex
quasi-norm. -/
theorem two_div_lt_one_of_two_lt {J : ℕ} (hJ : 2 < J) :
    0 < (2 : ℝ) / (J : ℝ) ∧ (2 : ℝ) / (J : ℝ) < 1 := by
  have hJ2 : (2 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  exact hJ2

private lemma entry_am_gm_hadamard {J : ℕ} (hJ : 0 < J) (v : Fin J → ℝ) :
    (J : ℝ) * |∏ j : Fin J, v j| ^ ((2 : ℝ) / (J : ℝ)) ≤ ∑ j : Fin J, (v j) ^ 2 := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  let w : Fin J → ℝ := fun _ ↦ (J : ℝ)⁻¹
  let z : Fin J → ℝ := fun j ↦ (v j) ^ 2
  have hw : ∀ j ∈ (Finset.univ : Finset (Fin J)), 0 ≤ w j := fun _ _ ↦ by positivity
  have hw_sum : ∑ j : Fin J, w j = 1 := by simp [w, hJ_pos.ne']
  have hz : ∀ j ∈ (Finset.univ : Finset (Fin J)), 0 ≤ z j := fun j _ ↦ sq_nonneg (v j)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw hw_sum hz
  have hprod_lhs :
      |∏ j : Fin J, v j| ^ ((2 : ℝ) / (J : ℝ)) = ∏ j : Fin J, z j ^ w j := by
    rw [Finset.abs_prod,
      ← Real.finsetProd_rpow Finset.univ (fun j ↦ |v j|) (fun j _ ↦ abs_nonneg (v j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [z, w]
    rw [div_eq_mul_inv, Real.rpow_mul (abs_nonneg (v j)), Real.rpow_two, sq_abs]
  have hsum_rhs : (∑ j : Fin J, w j * z j) = (J : ℝ)⁻¹ * ∑ j : Fin J, (v j) ^ 2 := by
    dsimp only [w, z]
    rw [← Finset.mul_sum]
  rw [← hprod_lhs, hsum_rhs] at hamgm
  calc
    (J : ℝ) * |∏ j : Fin J, v j| ^ ((2 : ℝ) / (J : ℝ))
      ≤ (J : ℝ) * ((J : ℝ)⁻¹ * ∑ j : Fin J, (v j) ^ 2) :=
        mul_le_mul_of_nonneg_left hamgm hJ_pos.le
    _ = ∑ j : Fin J, (v j) ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hJ_pos.ne', one_mul]

/-- AM-GM lower bound for Hadamard overparametrization: for every $J \ge 1$ and every family of
weight factors $\boldsymbol{\Upsilon}_1, \ldots, \boldsymbol{\Upsilon}_J \in
\mathbb{R}^{K \times N_a}$,
$J \|\bigodot_{j=1}^J \boldsymbol{\Upsilon}_j\|_{2/J}^{2/J} \le
\sum_{j=1}^J \|\boldsymbol{\Upsilon}_j\|_{\mathrm{F}}^2$. -/
theorem quasiNormPow_mul_le_sum_frobeniusNormSq {J K : ℕ} {A : Type*} [Fintype A]
    (hJ : 0 < J) (Υ : Fin J → WeightMatrix K A) :
    (J : ℝ) * quasiNormPow J (hadamardWeights Υ) ≤ ∑ j : Fin J, frobeniusNormSq (Υ j) := by
  rw [quasiNormPow_def]
  simp_rw [frobeniusNormSq_def, hadamardWeights_apply]
  rw [Finset.mul_sum]
  calc
    (∑ k : Fin K, (J : ℝ) * ∑ a : A, |∏ j : Fin J, Υ j k a| ^ ((2 : ℝ) / (J : ℝ)))
      = ∑ k : Fin K, ∑ a : A, (J : ℝ) * |∏ j : Fin J, Υ j k a| ^ ((2 : ℝ) / (J : ℝ)) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ k : Fin K, ∑ a : A, ∑ j : Fin J, (Υ j k a) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun a _ ↦
          entry_am_gm_hadamard hJ (fun j ↦ Υ j k a)
    _ = ∑ k : Fin K, ∑ j : Fin J, ∑ a : A, (Υ j k a) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ j : Fin J, ∑ k : Fin K, ∑ a : A, (Υ j k a) ^ 2 :=
        Finset.sum_comm

/-- Optimal balanced Hadamard factorization of a target weight matrix
$\boldsymbol{\Xi} \in \mathbb{R}^{K \times N_a}$ into $J \ge 1$ factors
$\boldsymbol{\Upsilon}_1, \ldots, \boldsymbol{\Upsilon}_J \in \mathbb{R}^{K \times N_a}$ of equal
entrywise magnitude $|[\boldsymbol{\Xi}]_{k, a}|^{1/J}$. -/
noncomputable def balancedHadamardFactors {J K : ℕ} {A : Type*} (hJ : 0 < J)
    (Ξ : WeightMatrix K A) (j : Fin J) : WeightMatrix K A :=
  fun k a ↦
    if j = ⟨0, hJ⟩ then
      (if 0 ≤ Ξ k a then 1 else -1) * |Ξ k a| ^ ((1 : ℝ) / (J : ℝ))
    else
      |Ξ k a| ^ ((1 : ℝ) / (J : ℝ))

theorem balancedHadamardFactors_apply {J K : ℕ} {A : Type*} (hJ : 0 < J)
    (Ξ : WeightMatrix K A) (j : Fin J) (k : Fin K) (a : A) :
    balancedHadamardFactors hJ Ξ j k a =
      if j = ⟨0, hJ⟩ then
        (if 0 ≤ Ξ k a then 1 else -1) * |Ξ k a| ^ ((1 : ℝ) / (J : ℝ))
      else
        |Ξ k a| ^ ((1 : ℝ) / (J : ℝ)) := by rfl

/-- The balanced Hadamard factors multiply entrywise to recover $\boldsymbol{\Xi}$:
$\bigodot_{j=1}^J \mathrm{balancedHadamardFactors}(hJ, \boldsymbol{\Xi})_j = \boldsymbol{\Xi}$. -/
@[simp]
theorem hadamardWeights_balancedHadamardFactors {J K : ℕ} {A : Type*} (hJ : 0 < J)
    (Ξ : WeightMatrix K A) :
    hadamardWeights (balancedHadamardFactors hJ Ξ) = Ξ := by
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  ext k a
  rw [hadamardWeights_apply]
  simp_rw [balancedHadamardFactors_apply]
  let j₀ : Fin J := ⟨0, hJ⟩
  have hprod :
      (∏ j : Fin J,
        (if j = j₀ then (if 0 ≤ Ξ k a then (1 : ℝ) else -1) * |Ξ k a| ^ ((1 : ℝ) / (J : ℝ))
          else |Ξ k a| ^ ((1 : ℝ) / (J : ℝ)))) =
      (if 0 ≤ Ξ k a then (1 : ℝ) else -1) * ∏ _j : Fin J, |Ξ k a| ^ ((1 : ℝ) / (J : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun _ : Fin J ↦ |Ξ k a| ^ ((1 : ℝ) / (J : ℝ))) (Finset.mem_univ j₀)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ j₀ := Finset.ne_of_mem_erase hj
    simp [hjne]
  rw [hprod, Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg (Ξ k a)), one_div_mul_cancel hJ_ne, Real.rpow_one]
  by_cases hnonneg : 0 ≤ Ξ k a
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnonneg)), one_mul, abs_of_nonneg hnonneg]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnonneg h)),
      abs_of_neg (not_le.mp hnonneg)]
    ring

/-- Every factor in the balanced Hadamard factorization of $\boldsymbol{\Xi}$ has squared Frobenius
norm equal to $\|\boldsymbol{\Xi}\|_{2/J}^{2/J}$. -/
@[simp]
theorem frobeniusNormSq_balancedHadamardFactors {J K : ℕ} {A : Type*} [Fintype A]
    (hJ : 0 < J) (Ξ : WeightMatrix K A) (j : Fin J) :
    frobeniusNormSq (balancedHadamardFactors hJ Ξ j) = quasiNormPow J Ξ := by
  rw [frobeniusNormSq_def, quasiNormPow_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [balancedHadamardFactors_apply]
  have hsq :
      (|Ξ k a| ^ ((1 : ℝ) / (J : ℝ))) ^ 2 = |Ξ k a| ^ ((2 : ℝ) / (J : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg (Ξ k a))]
    norm_num [div_eq_mul_inv, mul_comm]
  by_cases hj : j = ⟨0, hJ⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj)), mul_pow]
    have hsign : (if 0 ≤ Ξ k a then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    rw [hsign, one_mul, hsq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h)), hsq]

/-- The sum of squared Frobenius norms of the balanced Hadamard factors of $\boldsymbol{\Xi}$
attains the AM-GM lower bound $J \|\boldsymbol{\Xi}\|_{2/J}^{2/J}$. -/
theorem sum_frobeniusNormSq_balancedHadamardFactors {J K : ℕ} {A : Type*} [Fintype A]
    (hJ : 0 < J) (Ξ : WeightMatrix K A) :
    (∑ j : Fin J, frobeniusNormSq (balancedHadamardFactors hJ Ξ j)) =
      (J : ℝ) * quasiNormPow J Ξ := by
  simp [frobeniusNormSq_balancedHadamardFactors]

/-- Exact variational minimum characterization of the $\ell_{2/J}$ quasi-norm via Hadamard
overparametrization: $J \|\boldsymbol{\Xi}\|_{2/J}^{2/J}$ is the least element of
$\{\sum_{j=1}^J \|\boldsymbol{\Upsilon}_j\|_{\mathrm{F}}^2 \mid
\bigodot_{j=1}^J \boldsymbol{\Upsilon}_j = \boldsymbol{\Xi}\}$. -/
theorem isLeast_sum_frobeniusNormSq_hadamardWeights {J K : ℕ} {A : Type*} [Fintype A]
    (hJ : 0 < J) (Ξ : WeightMatrix K A) :
    IsLeast
      {r : ℝ | ∃ Υ : Fin J → WeightMatrix K A,
        hadamardWeights Υ = Ξ ∧ r = ∑ j : Fin J, frobeniusNormSq (Υ j)}
      ((J : ℝ) * quasiNormPow J Ξ) := by
  refine ⟨⟨balancedHadamardFactors hJ Ξ, hadamardWeights_balancedHadamardFactors hJ Ξ,
    (sum_frobeniusNormSq_balancedHadamardFactors hJ Ξ).symm⟩, ?_⟩
  rintro r ⟨Υ, rfl, rfl⟩
  exact quasiNormPow_mul_le_sum_frobeniusNormSq hJ Υ

/-- Infimum formulation of the variational identity between Frobenius-regularized Hadamard factors
and the $\ell_{2/J}$ quasi-norm:
$\inf\{\sum_{j=1}^J \|\boldsymbol{\Upsilon}_j\|_{\mathrm{F}}^2 \mid
\bigodot_{j=1}^J \boldsymbol{\Upsilon}_j = \boldsymbol{\Xi}\} =
J \|\boldsymbol{\Xi}\|_{2/J}^{2/J}$. -/
theorem sInf_sum_frobeniusNormSq_eq_quasiNormPow {J K : ℕ} {A : Type*} [Fintype A]
    (hJ : 0 < J) (Ξ : WeightMatrix K A) :
    sInf {r : ℝ | ∃ Υ : Fin J → WeightMatrix K A,
      hadamardWeights Υ = Ξ ∧ r = ∑ j : Fin J, frobeniusNormSq (Υ j)} =
    (J : ℝ) * quasiNormPow J Ξ :=
  (isLeast_sum_frobeniusNormSq_hadamardWeights hJ Ξ).csInf_eq

/-- Scaled variational infimum for the Hadamard regularizer
$\mathscr{R}(\boldsymbol{\Omega}) = \rho \sum_{j=1}^J \|\boldsymbol{\Upsilon}_j\|_{\mathrm{F}}^2$
with $\rho \ge 0$: minimizing $\mathscr{R}$ over all Hadamard factorizations of $\boldsymbol{\Xi}$
yields $\rho J \|\boldsymbol{\Xi}\|_{2/J}^{2/J}$. -/
theorem isLeast_hadamardRegularizer_hadamardWeights {J K : ℕ} {A : Type*} [Fintype A]
    (hJ : 0 < J) {ρ : ℝ} (hρ : 0 ≤ ρ) (Ξ : WeightMatrix K A) :
    IsLeast
      {r : ℝ | ∃ Υ : Fin J → WeightMatrix K A,
        hadamardWeights Υ = Ξ ∧ r = ρ * ∑ j : Fin J, frobeniusNormSq (Υ j)}
      (ρ * ((J : ℝ) * quasiNormPow J Ξ)) := by
  refine ⟨⟨balancedHadamardFactors hJ Ξ, hadamardWeights_balancedHadamardFactors hJ Ξ, by
    rw [sum_frobeniusNormSq_balancedHadamardFactors]⟩, ?_⟩
  rintro r ⟨Υ, rfl, rfl⟩
  exact mul_le_mul_of_nonneg_left (quasiNormPow_mul_le_sum_frobeniusNormSq hJ Υ) hρ

theorem sInf_hadamardRegularizer_eq_mul_quasiNormPow {J K : ℕ} {A : Type*} [Fintype A]
    (hJ : 0 < J) {ρ : ℝ} (hρ : 0 ≤ ρ) (Ξ : WeightMatrix K A) :
    sInf {r : ℝ | ∃ Υ : Fin J → WeightMatrix K A,
      hadamardWeights Υ = Ξ ∧ r = ρ * ∑ j : Fin J, frobeniusNormSq (Υ j)} =
    ρ * ((J : ℝ) * quasiNormPow J Ξ) :=
  (isLeast_hadamardRegularizer_hadamardWeights hJ hρ Ξ).csInf_eq

/-! ### Ambient Parameter Space and Open Positive-Definite Domain $\mathfrak{M}_K$ -/

/-- Ambient Euclidean parameter space
$(\mathbb{R}^{K \times N_a})^J \times (\mathbb{R}^{D_s})^K \times (\mathrm{Sym}_{D_s})^K$
containing the parameter manifold $\mathfrak{M}_K$ as an open subset. -/
abbrev SGMMParamAmbient (Ds K J : ℕ) (A : Type*) : Type _ :=
  (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds) × (Fin K → SymmMatrix Ds)

/-- Open positive-definite parameter domain corresponding to
$\mathfrak{M}_K = (\mathbb{R}^{K \times N_a})^J \times \mathbb{R}^{D_s \times K} \times
(\mathbb{S}_{++}^{D_s})^K$ inside `SGMMParamAmbient Ds K J A`. -/
def sgmmParamOpenSet (Ds K J : ℕ) (A : Type*) : Set (SGMMParamAmbient Ds K J A) :=
  {p | ∀ k : Fin K, (p.2.2 k : Matrix (Fin Ds) (Fin Ds) ℝ).PosDef}

theorem sgmmParamOpenSet_def (Ds K J : ℕ) (A : Type*) :
    sgmmParamOpenSet Ds K J A =
      {p | ∀ k : Fin K, (p.2.2 k : Matrix (Fin Ds) (Fin Ds) ℝ).PosDef} := by rfl

@[simp]
theorem mem_sgmmParamOpenSet_iff {Ds K J : ℕ} {A : Type*} (p : SGMMParamAmbient Ds K J A) :
    p ∈ sgmmParamOpenSet Ds K J A ↔
      ∀ k : Fin K, (p.2.2 k : Matrix (Fin Ds) (Fin Ds) ℝ).PosDef := by rfl

/-- The parameter domain $\mathfrak{M}_K$ is an open subset of the ambient Euclidean parameter
space `SGMMParamAmbient Ds K J A`. -/
theorem isOpen_sgmmParamOpenSet (Ds K J : ℕ) (A : Type*) :
    IsOpen (sgmmParamOpenSet Ds K J A) := by
  have hset : sgmmParamOpenSet Ds K J A =
      ⋂ k : Fin K, (fun p : SGMMParamAmbient Ds K J A ↦ p.2.2 k) ⁻¹'
        {C : SymmMatrix Ds | (C : Matrix (Fin Ds) (Fin Ds) ℝ).PosDef} := by
    ext p
    simp [sgmmParamOpenSet_def]
  rw [hset]
  refine isOpen_iInter_of_finite fun k ↦
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage ?_
  exact (continuous_apply k).comp (continuous_snd.comp continuous_snd)

/-- Canonical coordinate embedding of $\boldsymbol{\Omega} \in \mathfrak{M}_K$ into the ambient
Euclidean parameter space `SGMMParamAmbient Ds K J A`. -/
def SGMMParams.toAmbient {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A) :
    SGMMParamAmbient Ds K J A :=
  (Ω.upsilon, Ω.means, fun k ↦ (Ω.covs k).1)

theorem SGMMParams.toAmbient_def {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A) :
    Ω.toAmbient = (Ω.upsilon, Ω.means, fun k ↦ (Ω.covs k).1) := by rfl

theorem SGMMParams.toAmbient_injective {Ds K J : ℕ} {A : Type*} :
    Function.Injective (SGMMParams.toAmbient (Ds := Ds) (K := K) (J := J) (A := A)) := by
  intro Ω₁ Ω₂ h
  simp only [SGMMParams.toAmbient_def, Prod.mk.injEq] at h
  rcases h with ⟨hu, hm, hc⟩
  exact SGMMParams.ext hu hm (funext fun k ↦ Subtype.ext (congrFun hc k))

theorem SGMMParams.toAmbient_mem_openSet {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A) :
    Ω.toAmbient ∈ sgmmParamOpenSet Ds K J A := fun k ↦ by
  simpa [SGMMParams.toAmbient_def, PDMatrix.toMatrix_def] using PDMatrix.posDef (Ω.covs k)

/-- Ambient Mahalanobis quadratic form
$(\boldsymbol{s} - \boldsymbol{m})^{\intercal} \boldsymbol{C}^{-1}
(\boldsymbol{s} - \boldsymbol{m})$ defined for any symmetric matrix
$\boldsymbol{C} \in \mathrm{Sym}_{D_s}$. -/
noncomputable def ambientMahalanobisQuad {Ds : ℕ} (s m : StateVec Ds) (C : SymmMatrix Ds) : ℝ :=
  dotProduct (s.ofLp - m.ofLp) ((C : Matrix (Fin Ds) (Fin Ds) ℝ)⁻¹ *ᵥ (s.ofLp - m.ofLp))

theorem ambientMahalanobisQuad_def {Ds : ℕ} (s m : StateVec Ds) (C : SymmMatrix Ds) :
    ambientMahalanobisQuad s m C =
      dotProduct (s.ofLp - m.ofLp) ((C : Matrix (Fin Ds) (Fin Ds) ℝ)⁻¹ *ᵥ (s.ofLp - m.ofLp)) := by
  rfl

@[simp]
theorem ambientMahalanobisQuad_pdMatrix {Ds : ℕ} (s m : StateVec Ds) (C : PDMatrix Ds) :
    ambientMahalanobisQuad s m C.1 = mahalanobisQuad s m C := by
  rw [ambientMahalanobisQuad_def, mahalanobisQuad_def, PDMatrix.toMatrix_def]

/-- Ambient unnormalized Gaussian component
$\mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m}, \boldsymbol{C}) =
\exp\bigl[-(\boldsymbol{s} - \boldsymbol{m})^{\intercal} \boldsymbol{C}^{-1}
(\boldsymbol{s} - \boldsymbol{m})\bigr]$ for $\boldsymbol{C} \in \mathrm{Sym}_{D_s}$. -/
noncomputable def ambientGaussianComponent {Ds : ℕ} (m : StateVec Ds) (C : SymmMatrix Ds)
    (s : StateVec Ds) : ℝ :=
  Real.exp (-ambientMahalanobisQuad s m C)

theorem ambientGaussianComponent_def {Ds : ℕ} (m : StateVec Ds) (C : SymmMatrix Ds)
    (s : StateVec Ds) :
    ambientGaussianComponent m C s = Real.exp (-ambientMahalanobisQuad s m C) := by rfl

@[simp]
theorem ambientGaussianComponent_pdMatrix {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    (s : StateVec Ds) :
    ambientGaussianComponent m C.1 s = gaussianComponent m C s := by
  rw [ambientGaussianComponent_def, gaussianComponent_def, ambientMahalanobisQuad_pdMatrix]

/-- Ambient evaluation of an S-GMM-QF on `SGMMParamAmbient Ds K J A`. -/
noncomputable def ambientEvalSGMM {Ds K J : ℕ} {A : Type*} (p : SGMMParamAmbient Ds K J A)
    (s : StateVec Ds) (a : A) : ℝ :=
  ∑ k : Fin K, (∏ j : Fin J, p.1 j k a) * ambientGaussianComponent (p.2.1 k) (p.2.2 k) s

theorem ambientEvalSGMM_def {Ds K J : ℕ} {A : Type*} (p : SGMMParamAmbient Ds K J A)
    (s : StateVec Ds) (a : A) :
    ambientEvalSGMM p s a =
      ∑ k : Fin K, (∏ j : Fin J, p.1 j k a) * ambientGaussianComponent (p.2.1 k) (p.2.2 k) s := by
  rfl

@[simp]
theorem ambientEvalSGMM_toAmbient {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (s : StateVec Ds) (a : A) :
    ambientEvalSGMM Ω.toAmbient s a = evalSGMM Ω s a := by
  rw [ambientEvalSGMM_def, SGMMParams.toAmbient_def, evalSGMM_def]
  simp only [ambientGaussianComponent_pdMatrix]

/-- Ambient empirical Bellman-residual / TD loss $L_\mu$ on `SGMMParamAmbient Ds K J A`. -/
noncomputable def ambientEmpiricalParamLoss {Ds K J T : ℕ} {A : Type*}
    (p : SGMMParamAmbient Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T,
    (ambientEvalSGMM p (D t).state (D t).action - (D t).reward -
      α * Qbar ((D t).nextState, μ (D t).nextState)) ^ 2

theorem ambientEmpiricalParamLoss_def {Ds K J T : ℕ} {A : Type*}
    (p : SGMMParamAmbient Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    ambientEmpiricalParamLoss p Qbar μ α D =
      (1 / (T : ℝ)) * ∑ t : Fin T,
        (ambientEvalSGMM p (D t).state (D t).action - (D t).reward -
          α * Qbar ((D t).nextState, μ (D t).nextState)) ^ 2 := by rfl

@[simp]
theorem ambientEmpiricalParamLoss_toAmbient {Ds K J T : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (D : Fin T → ExperienceTuple Ds A) :
    ambientEmpiricalParamLoss Ω.toAmbient Qbar μ α D = empiricalParamLoss Ω Qbar μ α D := by
  rw [ambientEmpiricalParamLoss_def, empiricalParamLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ambientEvalSGMM_toAmbient, tdErrorSample_def]

/-- Ambient Hadamard Frobenius regularizer $\mathscr{R}$ on `SGMMParamAmbient Ds K J A`. -/
def ambientHadamardRegularizer {Ds K J : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (p : SGMMParamAmbient Ds K J A) : ℝ :=
  ρ * ∑ j : Fin J, frobeniusNormSq (p.1 j)

theorem ambientHadamardRegularizer_def {Ds K J : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (p : SGMMParamAmbient Ds K J A) :
    ambientHadamardRegularizer ρ p = ρ * ∑ j : Fin J, frobeniusNormSq (p.1 j) := by rfl

@[simp]
theorem ambientHadamardRegularizer_toAmbient {Ds K J : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (Ω : SGMMParams Ds K J A) :
    ambientHadamardRegularizer ρ Ω.toAmbient = hadamardRegularizer ρ Ω := by
  rw [ambientHadamardRegularizer_def, SGMMParams.toAmbient_def, hadamardRegularizer_def]

/-- Ambient regularized Bellman-residual / TD objective $\mathscr{L}_\mu = L_\mu + \mathscr{R}$ on
`SGMMParamAmbient Ds K J A`. -/
noncomputable def ambientRegularizedParamLoss {Ds K J T : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (p : SGMMParamAmbient Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) : ℝ :=
  ambientEmpiricalParamLoss p Qbar μ α D + ambientHadamardRegularizer ρ p

theorem ambientRegularizedParamLoss_def {Ds K J T : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (p : SGMMParamAmbient Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    ambientRegularizedParamLoss ρ p Qbar μ α D =
      ambientEmpiricalParamLoss p Qbar μ α D + ambientHadamardRegularizer ρ p := by rfl

@[simp]
theorem ambientRegularizedParamLoss_toAmbient {Ds K J T : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    ambientRegularizedParamLoss ρ Ω.toAmbient Qbar μ α D =
      regularizedParamLoss ρ Ω Qbar μ α D := by
  rw [ambientRegularizedParamLoss_def, regularizedParamLoss_def,
    ambientEmpiricalParamLoss_toAmbient, ambientHadamardRegularizer_toAmbient]

/-! ### Full Joint $C^\infty$ Smoothness in $(\boldsymbol{\Upsilon}, \boldsymbol{M},
\boldsymbol{C})$ on $\mathfrak{M}_K$ -/

section JointSmoothness

open scoped Matrix.Norms.Elementwise

private lemma contDiff_ofLp_coord {Ds : ℕ} (i : Fin Ds) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun v : StateVec Ds ↦ v.ofLp i) :=
  (contDiff_apply ℝ (fun _ : Fin Ds ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Ds ↦ ℝ)).contDiff

private lemma contDiff_matrix_entry {m k : Type*} [Fintype m] [Fintype k] (i : m) (j : k)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun M : Matrix m k ℝ ↦ M i j) := by
  have h1 : ContDiff ℝ n (fun M : Matrix m k ℝ ↦ M i) := contDiff_apply ℝ (fun _ : m ↦ k → ℝ) i
  have h2 : ContDiff ℝ n (fun r : k → ℝ ↦ r j) := contDiff_apply ℝ (fun _ : k ↦ ℝ) j
  exact h2.comp h1

private lemma contDiff_matrix_det {Ds : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun C : Matrix (Fin Ds) (Fin Ds) ℝ ↦ C.det) := by
  have hfun : (fun C : Matrix (Fin Ds) (Fin Ds) ℝ ↦ C.det) =
      fun C ↦ ∑ σ : Equiv.Perm (Fin Ds),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin Ds, C (σ i) i := by
    ext C
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact contDiff_matrix_entry (σ i) i

private lemma contDiff_matrix_updateRow_const {Ds : ℕ} (j : Fin Ds) (v : Fin Ds → ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun C : Matrix (Fin Ds) (Fin Ds) ℝ ↦ C.updateRow j v) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simpa [Matrix.updateRow_self] using (contDiff_const : ContDiff ℝ n
      (fun _ : Matrix (Fin Ds) (Fin Ds) ℝ ↦ v c))
  · simpa [Matrix.updateRow_ne hr] using contDiff_matrix_entry r c

private lemma contDiff_matrix_adjugate_entry {Ds : ℕ} (i j : Fin Ds) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun C : Matrix (Fin Ds) (Fin Ds) ℝ ↦ C.adjugate i j) := by
  have hfun : (fun C : Matrix (Fin Ds) (Fin Ds) ℝ ↦ C.adjugate i j) =
      fun C ↦ (C.updateRow j (Pi.single i 1)).det := by
    ext C
    exact Matrix.adjugate_apply C i j
  rw [hfun]
  exact contDiff_matrix_det.comp (contDiff_matrix_updateRow_const j (Pi.single i 1))

private lemma contDiff_symmMatrix_coe {Ds : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun C : SymmMatrix Ds ↦ (C : Matrix (Fin Ds) (Fin Ds) ℝ)) :=
  ({ toFun := Subtype.val
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     cont := continuous_subtype_val } :
      SymmMatrix Ds →L[ℝ] Matrix (Fin Ds) (Fin Ds) ℝ).contDiff

/-- Matrix inversion $C \mapsto C^{-1}$ is $C^\infty$ (in fact analytic) on the open general
linear group $\{C \in \mathbb{R}^{D_s \times D_s} \mid \mathrm{IsUnit}(C)\}$. -/
theorem contDiffOn_matrix_inv_isUnit {Ds : ℕ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun C : Matrix (Fin Ds) (Fin Ds) ℝ ↦ C⁻¹)
      {C : Matrix (Fin Ds) (Fin Ds) ℝ | IsUnit C} := by
  intro C hC
  have hdet_ne : C.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C).mp hC |>.ne_zero
  have hdet_inv : ContDiffAt ℝ n (fun M : Matrix (Fin Ds) (Fin Ds) ℝ ↦ M.det⁻¹) C :=
    contDiff_matrix_det.contDiffAt.inv hdet_ne
  have hinv_at : ContDiffAt ℝ n (fun M : Matrix (Fin Ds) (Fin Ds) ℝ ↦ M⁻¹) C := by
    have heq : (fun M : Matrix (Fin Ds) (Fin Ds) ℝ ↦ M⁻¹) =
        fun M ↦ M.det⁻¹ • M.adjugate := by
      ext M i j
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply]
    rw [heq]
    refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
    simpa [Matrix.smul_apply, smul_eq_mul] using
      hdet_inv.mul (contDiff_matrix_adjugate_entry i j).contDiffAt
  exact hinv_at.contDiffWithinAt

/-- Full joint $C^\infty$ smoothness of the Mahalanobis quadratic form
$(\boldsymbol{s}, \boldsymbol{m}, \boldsymbol{C}) \mapsto
(\boldsymbol{s} - \boldsymbol{m})^{\intercal} \boldsymbol{C}^{-1}
(\boldsymbol{s} - \boldsymbol{m})$ in all three variables on the open positive-definite domain. -/
theorem contDiffOn_ambientMahalanobisQuad {Ds : ℕ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n
      (fun x : StateVec Ds × StateVec Ds × SymmMatrix Ds ↦
        ambientMahalanobisQuad x.1 x.2.1 x.2.2)
      {x : StateVec Ds × StateVec Ds × SymmMatrix Ds |
        (x.2.2 : Matrix (Fin Ds) (Fin Ds) ℝ).PosDef} := by
  have hfun :
      (fun x : StateVec Ds × StateVec Ds × SymmMatrix Ds ↦
        ambientMahalanobisQuad x.1 x.2.1 x.2.2) =
      fun x ↦ ∑ i : Fin Ds, (x.1.ofLp i - x.2.1.ofLp i) *
        ∑ j : Fin Ds, ((x.2.2 : Matrix (Fin Ds) (Fin Ds) ℝ)⁻¹ i j) *
          (x.1.ofLp j - x.2.1.ofLp j) := by
    ext x
    rw [ambientMahalanobisQuad_def]
    simp [dotProduct, mulVec]
  rw [hfun]
  have hinv : ContDiffOn ℝ n
      (fun x : StateVec Ds × StateVec Ds × SymmMatrix Ds ↦
        (x.2.2 : Matrix (Fin Ds) (Fin Ds) ℝ)⁻¹)
      {x : StateVec Ds × StateVec Ds × SymmMatrix Ds |
        (x.2.2 : Matrix (Fin Ds) (Fin Ds) ℝ).PosDef} := by
    refine contDiffOn_matrix_inv_isUnit.comp
      ((contDiff_symmMatrix_coe.comp (contDiff_snd.comp contDiff_snd)).contDiffOn) ?_
    intro x hx
    exact hx.isUnit
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.mul ?_ (ContDiffOn.sum fun j _ ↦ ContDiffOn.mul ?_ ?_)
  · exact (((contDiff_ofLp_coord i).comp contDiff_fst).sub
      ((contDiff_ofLp_coord i).comp (contDiff_fst.comp contDiff_snd))).contDiffOn
  · exact (contDiff_matrix_entry i j).comp_contDiffOn hinv
  · exact (((contDiff_ofLp_coord j).comp contDiff_fst).sub
      ((contDiff_ofLp_coord j).comp (contDiff_fst.comp contDiff_snd))).contDiffOn

/-- Full joint $C^\infty$ smoothness of the Gaussian component
$(\boldsymbol{m}, \boldsymbol{C}, \boldsymbol{s}) \mapsto
\mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m}, \boldsymbol{C})$ in all variables on the open
positive-definite domain. -/
theorem contDiffOn_ambientGaussianComponent {Ds : ℕ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n
      (fun x : StateVec Ds × SymmMatrix Ds × StateVec Ds ↦
        ambientGaussianComponent x.1 x.2.1 x.2.2)
      {x : StateVec Ds × SymmMatrix Ds × StateVec Ds |
        (x.2.1 : Matrix (Fin Ds) (Fin Ds) ℝ).PosDef} := by
  have hperm : ContDiff ℝ n
      (fun x : StateVec Ds × SymmMatrix Ds × StateVec Ds ↦ (x.2.2, x.1, x.2.1)) :=
    (contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hquad : ContDiffOn ℝ n
      (fun x : StateVec Ds × SymmMatrix Ds × StateVec Ds ↦
        -ambientMahalanobisQuad x.2.2 x.1 x.2.1)
      {x : StateVec Ds × SymmMatrix Ds × StateVec Ds |
        (x.2.1 : Matrix (Fin Ds) (Fin Ds) ℝ).PosDef} :=
    (contDiffOn_ambientMahalanobisQuad.comp hperm.contDiffOn fun _ hx ↦ hx).neg
  have hfun :
      (fun x : StateVec Ds × SymmMatrix Ds × StateVec Ds ↦
        ambientGaussianComponent x.1 x.2.1 x.2.2) =
      fun x ↦ Real.exp (-ambientMahalanobisQuad x.2.2 x.1 x.2.1) :=
    funext fun x ↦ ambientGaussianComponent_def x.1 x.2.1 x.2.2
  rw [hfun]
  exact hquad.exp

/-- Full joint $C^\infty$ smoothness of the S-GMM-QF evaluation map
$(\boldsymbol{\Upsilon}, \boldsymbol{M}, \boldsymbol{C}) \mapsto
Q_{\boldsymbol{\Omega}}(\boldsymbol{s}, a)$ in all parameters on the open manifold domain
$\mathfrak{M}_K$. -/
theorem contDiffOn_ambientEvalSGMM {Ds K J : ℕ} {A : Type*} [Fintype A]
    (s : StateVec Ds) (a : A) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n
      (fun p : SGMMParamAmbient Ds K J A ↦ ambientEvalSGMM p s a)
      (sgmmParamOpenSet Ds K J A) := by
  simp_rw [ambientEvalSGMM_def]
  refine ContDiffOn.sum fun k _ ↦ ContDiffOn.mul ?_ ?_
  · refine (contDiff_prod fun j _ ↦ ?_).contDiffOn
    have hproj_j : ContDiff ℝ n (fun p : SGMMParamAmbient Ds K J A ↦ p.1 j) :=
      (contDiff_apply ℝ (fun _ : Fin J ↦ WeightMatrix K A) j).comp contDiff_fst
    exact (contDiff_matrix_entry k a).comp hproj_j
  · have hproj_mc : ContDiff ℝ n
        (fun p : SGMMParamAmbient Ds K J A ↦ (p.2.1 k, p.2.2 k, s)) :=
      ((contDiff_apply ℝ (fun _ : Fin K ↦ StateVec Ds) k).comp
        (contDiff_fst.comp contDiff_snd)).prodMk
      (((contDiff_apply ℝ (fun _ : Fin K ↦ SymmMatrix Ds) k).comp
        (contDiff_snd.comp contDiff_snd)).prodMk contDiff_const)
    exact contDiffOn_ambientGaussianComponent.comp hproj_mc.contDiffOn fun p hp ↦ hp k

/-- Full joint $C^\infty$ smoothness of the empirical Bellman-residual / TD loss
$L_\mu(\boldsymbol{\Omega}; \overline{Q}, \mathcal{D})$ in all parameters
$(\boldsymbol{\Upsilon}, \boldsymbol{M}, \boldsymbol{C})$ on $\mathfrak{M}_K$. -/
theorem contDiffOn_ambientEmpiricalParamLoss {Ds K J T : ℕ} {A : Type*} [Fintype A]
    (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (D : Fin T → ExperienceTuple Ds A) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n
      (fun p : SGMMParamAmbient Ds K J A ↦ ambientEmpiricalParamLoss p Qbar μ α D)
      (sgmmParamOpenSet Ds K J A) := by
  simp_rw [ambientEmpiricalParamLoss_def]
  refine contDiffOn_const.mul (ContDiffOn.sum fun t _ ↦ ?_)
  exact (((contDiffOn_ambientEvalSGMM (D t).state (D t).action).sub contDiffOn_const).sub
    contDiffOn_const).pow 2

/-- The squared Frobenius norm $\boldsymbol{\Upsilon} \mapsto
\|\boldsymbol{\Upsilon}\|_{\mathrm{F}}^2$ is $C^\infty$-smooth on
$\mathbb{R}^{K \times N_a}$. -/
theorem contDiff_frobeniusNormSq {K : ℕ} {A : Type*} [Fintype A] {n : WithTop ℕ∞} :
    ContDiff ℝ n (frobeniusNormSq : WeightMatrix K A → ℝ) := by
  have hfun : (frobeniusNormSq : WeightMatrix K A → ℝ) =
      fun Υ : WeightMatrix K A ↦ ∑ k : Fin K, ∑ a : A, (Υ k a) ^ 2 :=
    funext frobeniusNormSq_def
  rw [hfun]
  refine ContDiff.sum fun k _ ↦ ContDiff.sum fun a _ ↦ ?_
  exact (contDiff_matrix_entry k a).pow 2

/-- The ambient Hadamard weight regularizer
$(\boldsymbol{\Upsilon}, \boldsymbol{M}, \boldsymbol{C}) \mapsto
\rho \sum_{j=1}^J \|\boldsymbol{\Upsilon}_j\|_{\mathrm{F}}^2$ is globally $C^\infty$-smooth. -/
theorem contDiff_ambientHadamardRegularizer {Ds K J : ℕ} {A : Type*} [Fintype A]
    (ρ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : SGMMParamAmbient Ds K J A ↦ ambientHadamardRegularizer ρ p) := by
  simp_rw [ambientHadamardRegularizer_def]
  refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
  exact contDiff_frobeniusNormSq.comp
    ((contDiff_apply ℝ (fun _ : Fin J ↦ WeightMatrix K A) j).comp contDiff_fst)

/-- Full joint $C^\infty$ smoothness of the Hadamard-regularized Bellman-residual / TD objective
$\mathscr{L}_\mu(\boldsymbol{\Omega}; \overline{Q}, \mathcal{D})$ in all parameters
$(\boldsymbol{\Upsilon}, \boldsymbol{M}, \boldsymbol{C})$ on the open manifold domain
$\mathfrak{M}_K$. -/
theorem contDiffOn_ambientRegularizedParamLoss {Ds K J T : ℕ} {A : Type*} [Fintype A]
    (ρ : ℝ) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (D : Fin T → ExperienceTuple Ds A) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n
      (fun p : SGMMParamAmbient Ds K J A ↦ ambientRegularizedParamLoss ρ p Qbar μ α D)
      (sgmmParamOpenSet Ds K J A) :=
  (contDiffOn_ambientEmpiricalParamLoss Qbar μ α D).add
    (contDiff_ambientHadamardRegularizer ρ).contDiffOn

/-! ### Partial-Variable Smoothness Corollaries and Non-Smoothness of $\ell_p$ Penalties -/

/-- The Mahalanobis quadratic form
$(\boldsymbol{s}, \boldsymbol{m}) \mapsto (\boldsymbol{s} - \boldsymbol{m})^{\intercal}
\boldsymbol{C}^{-1} (\boldsymbol{s} - \boldsymbol{m})$ is $C^\infty$-smooth on
$\mathbb{R}^{D_s} \times \mathbb{R}^{D_s}$. -/
theorem contDiff_mahalanobisQuad {Ds : ℕ} (C : PDMatrix Ds) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun sm : StateVec Ds × StateVec Ds ↦ mahalanobisQuad sm.1 sm.2 C) := by
  have hmap : ContDiff ℝ n (fun sm : StateVec Ds × StateVec Ds ↦ (sm.1, sm.2, C.1)) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hmem : ∀ sm : StateVec Ds × StateVec Ds,
      (sm.1, sm.2, C.1) ∈ {x : StateVec Ds × StateVec Ds × SymmMatrix Ds |
        (x.2.2 : Matrix (Fin Ds) (Fin Ds) ℝ).PosDef} := fun _ ↦ by
    simpa [PDMatrix.toMatrix_def] using PDMatrix.posDef C
  have hcomp : ContDiff ℝ n
      (fun sm : StateVec Ds × StateVec Ds ↦ ambientMahalanobisQuad sm.1 sm.2 C.1) :=
    contDiffOn_ambientMahalanobisQuad.comp_contDiff hmap hmem
  simpa only [ambientMahalanobisQuad_pdMatrix] using hcomp

/-- The Gaussian component
$(\boldsymbol{m}, \boldsymbol{s}) \mapsto \mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m},
\boldsymbol{C})$ is $C^\infty$-smooth in $(\boldsymbol{m}, \boldsymbol{s}) \in
\mathbb{R}^{D_s} \times \mathbb{R}^{D_s}$. -/
theorem contDiff_gaussianComponent {Ds : ℕ} (C : PDMatrix Ds) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun ms : StateVec Ds × StateVec Ds ↦ gaussianComponent ms.1 C ms.2) := by
  simp_rw [gaussianComponent_def]
  have hq : ContDiff ℝ n (fun ms : StateVec Ds × StateVec Ds ↦ -mahalanobisQuad ms.2 ms.1 C) :=
    ((contDiff_mahalanobisQuad C).comp (contDiff_snd.prodMk contDiff_fst)).neg
  exact Real.contDiff_exp.comp hq

/-- For fixed mean $\boldsymbol{m}$ and covariance $\boldsymbol{C}$, the Gaussian component
$\boldsymbol{s} \mapsto \mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m}, \boldsymbol{C})$ is
$C^\infty$-smooth on $\mathbb{R}^{D_s}$. -/
theorem contDiff_gaussianComponent_state {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (gaussianComponent m C) :=
  (contDiff_gaussianComponent C).comp (contDiff_const.prodMk contDiff_id)

/-- For fixed state $\boldsymbol{s}$ and covariance $\boldsymbol{C}$, the map
$\boldsymbol{m} \mapsto \mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m}, \boldsymbol{C})$ is
$C^\infty$-smooth on $\mathbb{R}^{D_s}$. -/
theorem contDiff_gaussianComponent_mean {Ds : ℕ} (C : PDMatrix Ds) (s : StateVec Ds)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun m : StateVec Ds ↦ gaussianComponent m C s) :=
  (contDiff_gaussianComponent C).comp (contDiff_id.prodMk contDiff_const)

/-- For fixed covariances $\boldsymbol{C}_1, \ldots, \boldsymbol{C}_K \in \mathbb{S}_{++}^{D_s}$
and state-action pair $(\boldsymbol{s}, a)$, the S-GMM-QF evaluation map
$(\boldsymbol{\Upsilon}, \boldsymbol{M}) \mapsto Q_{\boldsymbol{\Omega}}(\boldsymbol{s}, a)$ is
$C^\infty$-smooth. -/
theorem contDiff_evalSGMM_upsilon_means {Ds K J : ℕ} {A : Type*} [Fintype A]
    (C : Fin K → PDMatrix Ds) (s : StateVec Ds) (a : A) {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun p : (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds) ↦
        evalSGMM ⟨p.1, p.2, C⟩ s a) := by
  have hemb : ContDiff ℝ n
      (fun p : (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds) ↦
        (p.1, p.2, fun k ↦ (C k).1)) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hmem : ∀ p : (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds),
      (p.1, p.2, fun k ↦ (C k).1) ∈ sgmmParamOpenSet Ds K J A := fun _ k ↦ by
    simpa [PDMatrix.toMatrix_def] using PDMatrix.posDef (C k)
  have hfun :
      (fun p : (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds) ↦
        evalSGMM ⟨p.1, p.2, C⟩ s a) =
      (fun q : SGMMParamAmbient Ds K J A ↦ ambientEvalSGMM q s a) ∘
        fun p ↦ (p.1, p.2, fun k ↦ (C k).1) :=
    funext fun p ↦ (ambientEvalSGMM_toAmbient ⟨p.1, p.2, C⟩ s a).symm
  rw [hfun]
  exact (contDiffOn_ambientEvalSGMM s a).comp_contDiff hemb hmem

/-- Smoothness ($C^\infty$) of the Hadamard-regularized Bellman-residual / TD objective
$\mathscr{L}_\mu(\boldsymbol{\Omega}; \overline{Q}, \mathcal{D})$ in the Euclidean parameters
$(\boldsymbol{\Upsilon}_1, \ldots, \boldsymbol{\Upsilon}_J, \boldsymbol{M})$ for fixed
positive definite covariances $\boldsymbol{C}_1, \ldots, \boldsymbol{C}_K$. -/
theorem contDiff_regularizedParamLoss_upsilon_means {Ds K J T : ℕ} {A : Type*} [Fintype A]
    (ρ : ℝ) (C : Fin K → PDMatrix Ds) (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A) {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun p : (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds) ↦
        regularizedParamLoss ρ ⟨p.1, p.2, C⟩ Qbar μ α D) := by
  have hemb : ContDiff ℝ n
      (fun p : (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds) ↦
        (p.1, p.2, fun k ↦ (C k).1)) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hmem : ∀ p : (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds),
      (p.1, p.2, fun k ↦ (C k).1) ∈ sgmmParamOpenSet Ds K J A := fun _ k ↦ by
    simpa [PDMatrix.toMatrix_def] using PDMatrix.posDef (C k)
  have hfun :
      (fun p : (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds) ↦
        regularizedParamLoss ρ ⟨p.1, p.2, C⟩ Qbar μ α D) =
      (fun q : SGMMParamAmbient Ds K J A ↦ ambientRegularizedParamLoss ρ q Qbar μ α D) ∘
        fun p ↦ (p.1, p.2, fun k ↦ (C k).1) :=
    funext fun p ↦ (ambientRegularizedParamLoss_toAmbient ρ ⟨p.1, p.2, C⟩ Qbar μ α D).symm
  rw [hfun]
  exact (contDiffOn_ambientRegularizedParamLoss ρ Qbar μ α D).comp_contDiff hemb hmem

end JointSmoothness

/-- In contrast to the $C^\infty$ Hadamard regularizer, the direct sparsity-inducing $\ell_p$
penalty $x \mapsto |x|^p$ with $0 < p \le 1$ is non-differentiable at $x = 0$. -/
theorem not_differentiableAt_abs_rpow_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ¬DifferentiableAt ℝ (fun x : ℝ ↦ |x| ^ p) 0 := by
  intro hdiff
  let f : ℝ → ℝ := fun x ↦ |x| ^ p
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [abs_zero, Real.zero_rpow hp₀.ne']
  have hmin : IsLocalMin f 0 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [hf0]
    exact Real.rpow_nonneg (abs_nonneg x) p
  have hderiv0 : deriv f 0 = 0 := hmin.deriv_eq_zero
  have htendsto : Tendsto (fun t : ℝ ↦ t⁻¹ * f t) (𝓝[>] (0 : ℝ)) (𝓝 (deriv f 0)) := by
    simpa [f, hf0, smul_eq_mul, Real.zero_rpow hp₀.ne'] using
      hdiff.hasDerivAt.tendsto_slope_zero_right
  have hge1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ t⁻¹ * f t := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ 1 := ht.2
    dsimp only [f]
    rw [abs_of_pos ht_pos]
    have hrpow : t ^ (1 : ℝ) ≤ t ^ p :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le hp₁
    rw [Real.rpow_one] at hrpow
    calc
      (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht_pos.ne').symm
      _ ≤ t⁻¹ * t ^ p := mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr ht_pos.le)
  have h1le0 : (1 : ℝ) ≤ deriv f 0 := ge_of_tendsto htendsto hge1
  linarith

/-! ### Active-Component Sparsity and Pruning Invariance -/

/-- A Gaussian mixture component $k \in \overline{1, K}$ is active for action $a \in \mathfrak{A}$
under parameters $\boldsymbol{\Omega} \in \mathfrak{M}_K$ if its effective Hadamard weight
$\xi_k(a) = \prod_{j=1}^J \upsilon_{k, j}(a)$ is nonzero. -/
def IsActiveComponent {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (k : Fin K) (a : A) : Prop :=
  Ω.effectiveWeights k a ≠ 0

theorem isActiveComponent_iff {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (k : Fin K) (a : A) :
    IsActiveComponent Ω k a ↔ Ω.effectiveWeights k a ≠ 0 := Iff.rfl

/-- Under Hadamard weight factorization $\xi_k(a) = \prod_{j=1}^J \upsilon_{k, j}(a)$, component
$k$ is active for action $a$ if and only if every Hadamard factor $\upsilon_{k, j}(a)$ is nonzero;
vanishing of any single factor $j \in \overline{1, J}$ prunes component $k$ for action $a$. -/
theorem isActiveComponent_iff_forall_upsilon_ne_zero {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (k : Fin K) (a : A) :
    IsActiveComponent Ω k a ↔ ∀ j : Fin J, Ω.upsilon j k a ≠ 0 := by
  rw [isActiveComponent_iff, SGMMParams.effectiveWeights_apply, Finset.prod_ne_zero_iff]
  simp

/-- A Gaussian component $k \in \overline{1, K}$ is active across the action space $\mathfrak{A}$
if it has a nonzero effective weight for at least one action $a \in \mathfrak{A}$. -/
def IsActiveGaussian {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A) (k : Fin K) : Prop :=
  ∃ a : A, Ω.effectiveWeights k a ≠ 0

theorem isActiveGaussian_iff {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A) (k : Fin K) :
    IsActiveGaussian Ω k ↔ ∃ a : A, Ω.effectiveWeights k a ≠ 0 := Iff.rfl

theorem isActiveGaussian_of_isActiveComponent {Ds K J : ℕ} {A : Type*}
    {Ω : SGMMParams Ds K J A} {k : Fin K} {a : A} (h : IsActiveComponent Ω k a) :
    IsActiveGaussian Ω k := ⟨a, h⟩

/-- The finite set of active Gaussian components for a specific action $a \in \mathfrak{A}$. -/
noncomputable def activeComponentsFinset {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (a : A) : Finset (Fin K) := by
  classical exact Finset.univ.filter (fun k : Fin K ↦ IsActiveComponent Ω k a)

@[simp]
theorem mem_activeComponentsFinset_iff {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (a : A) (k : Fin K) :
    k ∈ activeComponentsFinset Ω a ↔ IsActiveComponent Ω k a := by
  classical simp [activeComponentsFinset]

/-- The finite set of Gaussian components that are active for at least one action $a \in
\mathfrak{A}$. -/
noncomputable def activeGaussiansFinset {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) : Finset (Fin K) := by
  classical exact Finset.univ.filter (fun k : Fin K ↦ IsActiveGaussian Ω k)

@[simp]
theorem mem_activeGaussiansFinset_iff {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (k : Fin K) :
    k ∈ activeGaussiansFinset Ω ↔ IsActiveGaussian Ω k := by
  classical simp [activeGaussiansFinset]

/-- Pruning all inactive components for action $a$ leaves the Q-function value
$Q_{\boldsymbol{\Omega}}(\boldsymbol{s}, a)$ identically unchanged. -/
theorem evalSGMM_eq_sum_activeComponents {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (s : StateVec Ds) (a : A) :
    evalSGMM Ω s a =
      ∑ k ∈ activeComponentsFinset Ω a,
        Ω.effectiveWeights k a * gaussianComponent (Ω.means k) (Ω.covs k) s := by
  classical
  rw [evalSGMM_eq_sum_effectiveWeights]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  rw [mem_activeComponentsFinset_iff, isActiveComponent_iff, not_not] at hk
  rw [hk, zero_mul]

/-- Pruning all globally inactive Gaussians ($\xi_k(a) = 0$ for all $a \in \mathfrak{A}$) leaves
the Q-function $Q_{\boldsymbol{\Omega}}(\boldsymbol{s}, a)$ identically unchanged for every state
$\boldsymbol{s}$ and action $a$. -/
theorem evalSGMM_eq_sum_activeGaussians {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (s : StateVec Ds) (a : A) :
    evalSGMM Ω s a =
      ∑ k ∈ activeGaussiansFinset Ω,
        Ω.effectiveWeights k a * gaussianComponent (Ω.means k) (Ω.covs k) s := by
  classical
  rw [evalSGMM_eq_sum_effectiveWeights]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  rw [mem_activeGaussiansFinset_iff, isActiveGaussian_iff, not_exists] at hk
  rw [not_not.mp (hk a), zero_mul]

end Papers.arxiv_2509_14585
