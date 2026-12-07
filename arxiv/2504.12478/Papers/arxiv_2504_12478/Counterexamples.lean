module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Diaconu, "Moment Inequalities for
   Suprema of Gaussian Random Processes", arXiv:2504.12478, https://arxiv.org/abs/2504.12478.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2504_12478.MomentInequalities

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Intended-Domain Non-Vacuity Witness and Source Discrepancy Counterexamples

This module provides:
1. A joint intended-domain non-vacuity witness (`theorem1_corollary_intended_domain_nonvacuous`)
   instantiating both Theorem 1 (`moment_sup_abs_process_le_of_cov_le`) and the Section 2
   Corollary (`moment_sup_abs_le_of_sq_sub_le`) at `m = 2` on genuine non-degenerate centered
   Gaussian processes `X, Y` indexed by `Fin 2`, where `Y` has non-diagonal covariance matrix
   `Σ^Y = 2 I_2 + J_2` (`Var(Y_i) = 3`, `Cov(Y_0, Y_1) = 1`) and `X` has covariance `Σ^X = I_2`.
2. Compiling counterexamples on genuine centered Gaussian processes for the two false
   statements in Section 1 of `arXiv:2504.12478v2` documented in `README.md#formalization-notes`:
   * `gordon_reversed_cross_row_counterexample`: a 2×1 centered Gaussian array pair `(X, Y)` with
     `X_{0,0} = X_{1,0} ~ N(0, 1)` and `Y_{0,0}, Y_{1,0}` i.i.d. `N(0, 1)` satisfying equal
     variances, same-row increment bounds, and the printed `≤` cross-row increment bound of
     `\eqref{gordon}` (line 68), yet
     `ℙ(min_u max_t Y_{ut} ≥ 0) = 1/4 < 1/2 = ℙ(min_u max_t X_{ut} ≥ 0)`.
   * `sudakov_minoration_without_log_counterexample`: a 2-point `1`-separated standard Gaussian
     pair `(X_0, X_1)` refuting the unlogged Sudakov display `𝔼[sup X_t] ≥ c ε √𝒩(T, d, ε)`
     (line 74) at `c = 1, ε = 1, N = 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal ENNReal

namespace Papers.arxiv_2504_12478

/-! ### 1. Gaussian Coordinate Moment Helpers -/

private lemma isGaussianProcess_euclidean_coord
    {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} :
    IsGaussianProcess
      (fun (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) ↦ x i)
      (multivariateGaussian 0 S) where
  hasGaussianLaw I := by
    have : IsGaussian (multivariateGaussian 0 S) := inferInstance
    have hid : HasGaussianLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        (multivariateGaussian 0 S) :=
      ⟨aemeasurable_id, by simpa using this⟩
    let L : EuclideanSpace ℝ (Fin k) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i : I ↦ EuclideanSpace.proj (𝕜 := ℝ) i.1
    exact hid.map_fun L

private lemma integral_euclidean_coord_zero
    {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (i : Fin k) :
    ∫ x : EuclideanSpace ℝ (Fin k), x i ∂multivariateGaussian 0 S = 0 := by
  have : IsGaussian (multivariateGaussian 0 S) := inferInstance
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian 0 S))
  simp only [integral_id_multivariateGaussian', map_zero] at h
  exact h

private lemma integral_euclidean_coord_mul
    {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (i j : Fin k) :
    ∫ x : EuclideanSpace ℝ (Fin k), x i * x j ∂multivariateGaussian 0 S = S i j := by
  have : IsGaussian (multivariateGaussian 0 S) := inferInstance
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) 2
      (multivariateGaussian 0 S) := IsGaussian.memLp_two_id
  have hi : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) 2 (multivariateGaussian 0 S) :=
    hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hj : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) 2 (multivariateGaussian 0 S) :=
    hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k))) hS
    (i := i) (j := j)
  rw [covariance_eq_sub hi hj, integral_euclidean_coord_zero i,
    integral_euclidean_coord_zero j] at hcov
  simpa using hcov

private lemma integral_euclidean_coord_sq_sub
    {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (i j : Fin k) :
    ∫ x : EuclideanSpace ℝ (Fin k), (x i - x j) ^ 2 ∂multivariateGaussian 0 S =
      S i i + S j j - 2 * S i j := by
  have : IsGaussian (multivariateGaussian 0 S) := inferInstance
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) 2
      (multivariateGaussian 0 S) := IsGaussian.memLp_two_id
  have hi : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) 2 (multivariateGaussian 0 S) :=
    hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hj : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) 2 (multivariateGaussian 0 S) :=
    hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ x i ^ 2)
      (multivariateGaussian 0 S) :=
    (hi.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hj2 : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ x j ^ 2)
      (multivariateGaussian 0 S) :=
    (hj.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hij : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ x i * x j)
      (multivariateGaussian 0 S) := hi.integrable_mul hj
  have hfun : (fun x : EuclideanSpace ℝ (Fin k) ↦ (x i - x j) ^ 2) =
      fun x ↦ (x i ^ 2 + x j ^ 2) - 2 * (x i * x j) := by ext x; ring
  rw [hfun]
  have hint_sub := integral_sub (hi2.add hj2) (hij.const_mul 2)
  have hint_add := integral_add hi2 hj2
  have hint_mul := integral_const_mul (2 : ℝ) (fun x : EuclideanSpace ℝ (Fin k) ↦ x i * x j)
    (μ := multivariateGaussian 0 S)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hint_sub hint_add
  have h_ii : ∫ x : EuclideanSpace ℝ (Fin k), x i ^ 2 ∂multivariateGaussian 0 S = S i i := by
    simpa only [sq] using integral_euclidean_coord_mul hS i i
  have h_jj : ∫ x : EuclideanSpace ℝ (Fin k), x j ^ 2 ∂multivariateGaussian 0 S = S j j := by
    simpa only [sq] using integral_euclidean_coord_mul hS j j
  have h_ij := integral_euclidean_coord_mul hS i j
  linarith

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness for Theorem 1 and Section 2 Corollary -/

/-- **Intended-domain non-vacuity witness** for Theorem 1 (`moment_sup_abs_process_le_of_cov_le`)
and the Section 2 Corollary (`moment_sup_abs_le_of_sq_sub_le`): there exist non-degenerate
centered Gaussian processes `X` (`Σ^X = I_2`) and `Y` (`Σ^Y = 2 I_2 + J_2`, positively correlated
with `Var(Y_i) = 3` and `Cov(Y_0, Y_1) = 1 ≠ 0`) indexed by `Fin 2` satisfying all hypotheses of
Theorem 1 and the Section 2 Corollary simultaneously, yielding the non-trivial second-moment
comparison `𝔼[(max_i |X_i|)^2] ≤ 𝔼[(max_i |Y_i|)^2]`. -/
theorem theorem1_corollary_intended_domain_nonvacuous :
    ∃ (PX PY : Measure (EuclideanSpace ℝ (Fin 2)))
      (X : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (Y : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsGaussianProcess X PX ∧
      IsGaussianProcess Y PY ∧
      (∀ i : Fin 2, ∫ x, X i x ∂PX = 0) ∧
      (∀ i : Fin 2, ∫ y, Y i y ∂PY = 0) ∧
      (∫ y, Y 0 y * Y 1 y ∂PY = 1) ∧
      (∀ i j : Fin 2,
        2 * |(∫ x, X i x * X j x ∂PX) - (∫ y, Y i y * Y j y ∂PY)| ≤
          (∫ y, Y i y ^ 2 ∂PY) - (∫ x, X i x ^ 2 ∂PX) +
            ((∫ y, Y j y ^ 2 ∂PY) - (∫ x, X j x ^ 2 ∂PX))) ∧
      (∀ i j : Fin 2,
        ∫ x, (X i x - X j x) ^ 2 ∂PX ≤ ∫ y, (Y i y - Y j y) ^ 2 ∂PY) ∧
      (∫ x, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X i x|) ^ (2 : ℝ) ∂PX ≤
        ∫ y, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i y|) ^ (2 : ℝ) ∂PY) := by
  let SX : Matrix (Fin 2) (Fin 2) ℝ := 1
  let SY : Matrix (Fin 2) (Fin 2) ℝ :=
    (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + onesMatrix 2
  have hSX : SX.PosSemidef := Matrix.PosSemidef.one
  have hSY : SY.PosSemidef :=
    (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)).add (onesMatrix_posSemidef 2)
  let PX : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 SX
  let PY : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 SY
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ x i
  let Y : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y ↦ y i
  have hX : IsGaussianProcess X PX := isGaussianProcess_euclidean_coord
  have hY : IsGaussianProcess Y PY := isGaussianProcess_euclidean_coord
  have hmeanX : ∀ i : Fin 2, ∫ x, X i x ∂PX = 0 := integral_euclidean_coord_zero
  have hmeanY : ∀ i : Fin 2, ∫ y, Y i y ∂PY = 0 := integral_euclidean_coord_zero
  have hcov_01 : ∫ y, Y 0 y * Y 1 y ∂PY = 1 := by
    rw [integral_euclidean_coord_mul hSY 0 1]
    simp [SY, onesMatrix_apply]
  have hcond_thm1 : ∀ i j : Fin 2,
      2 * |(∫ x, X i x * X j x ∂PX) - (∫ y, Y i y * Y j y ∂PY)| ≤
        (∫ y, Y i y ^ 2 ∂PY) - (∫ x, X i x ^ 2 ∂PX) +
          ((∫ y, Y j y ^ 2 ∂PY) - (∫ x, X j x ^ 2 ∂PX)) := by
    intro i j
    simp only [sq]
    rw [integral_euclidean_coord_mul hSX i j, integral_euclidean_coord_mul hSY i j,
      integral_euclidean_coord_mul hSY i i, integral_euclidean_coord_mul hSX i i,
      integral_euclidean_coord_mul hSY j j, integral_euclidean_coord_mul hSX j j]
    fin_cases i <;> fin_cases j <;>
      simp [SX, SY, onesMatrix_apply] <;> norm_num
  have hinc : ∀ i j : Fin 2,
      ∫ x, (X i x - X j x) ^ 2 ∂PX ≤ ∫ y, (Y i y - Y j y) ^ 2 ∂PY := by
    intro i j
    rw [integral_euclidean_coord_sq_sub hSX i j, integral_euclidean_coord_sq_sub hSY i j]
    fin_cases i <;> fin_cases j <;>
      simp [SX, SY, onesMatrix_apply] <;> norm_num
  refine ⟨PX, PY, X, Y, hX, hY, hmeanX, hmeanY, hcov_01, hcond_thm1, hinc, ?_⟩
  exact moment_sup_abs_process_le_of_cov_le hX hY hmeanX hmeanY hcond_thm1
    (by norm_num : (1 : ℝ) ≤ 2)

/-! ### 3. Counterexample 1 (`README.md#formalization-notes`): Gordon's Inequality
(`\label{gordon}`, Line 68) -/

private lemma stdGaussian_real_Ici_zero :
    (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) = 1 / 2 := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal)) (-1 : ℝ)
    have hfn : (fun x : ℝ ↦ (-1 : ℝ) * x) = fun x : ℝ ↦ -x := by ext x; ring
    rw [hfn] at h1
    simpa using h1
  have hIic_eq : (gaussianReal 0 1) (Set.Iic (0 : ℝ)) =
      (gaussianReal 0 1) (Set.Ici (0 : ℝ)) := by
    conv_lhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    simp
  have hunion : (gaussianReal 0 1) (Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ)) = 1 := by
    have hset : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := by
      ext x; simp
    rw [hset, measure_univ]
  have hinter : (gaussianReal 0 1) (Set.Iic (0 : ℝ) ∩ Set.Ici (0 : ℝ)) = 0 := by
    have hset : Set.Iic (0 : ℝ) ∩ Set.Ici (0 : ℝ) = ({0} : Set ℝ) := by
      ext x; simp [le_antisymm_iff]
    rw [hset, gaussianReal_of_var_ne_zero _ one_ne_zero]
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  have hsum := measure_union_add_inter (μ := gaussianReal 0 1)
    (s := Set.Iic (0 : ℝ)) (t := Set.Ici (0 : ℝ)) measurableSet_Ici
  rw [hunion, hinter, add_zero, hIic_eq, ← two_mul] at hsum
  have hreal : 2 * (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) = 1 := by
    have h2 : (2 : ℝ≥0∞) * (gaussianReal 0 1) (Set.Ici (0 : ℝ)) = 1 := hsum.symm
    have htoReal := congrArg ENNReal.toReal h2
    simpa [Measure.real, ENNReal.toReal_mul] using htoReal
  linarith

/-- **Counterexample to Equation `\eqref{gordon}` as printed on line 68 of `arXiv:2504.12478v2`:**
Take `U = Fin 2`, `T = Fin 1`, `X_{0,0} = X_{1,0} = Z ~ N(0, 1)`, and `Y_{0,0}, Y_{1,0}` i.i.d.
`N(0, 1)`. Then `(X, Y)` are centered Gaussian processes with `𝔼[X_{ut}^2] = 𝔼[Y_{ut}^2] = 1`,
same-row increments `𝔼[(X_{ut} - X_{us})^2] = 0 ≤ 0 = 𝔼[(Y_{ut} - Y_{us})^2]`, and the printed
`≤` cross-row increment condition `𝔼[(X_{ut} - X_{vs})^2] = 0 ≤ 2 = 𝔼[(Y_{ut} - Y_{vs})^2]`
(`u ≠ v`), yet at `τ = 0`,
`ℙ(min_u max_t Y_{ut} ≥ 0) = 1/4 < 1/2 = ℙ(min_u max_t X_{ut} ≥ 0)`. -/
theorem gordon_reversed_cross_row_counterexample :
    ∃ (PX : Measure ℝ) (PY : Measure (ℝ × ℝ))
      (X : Fin 2 → Fin 1 → ℝ → ℝ)
      (Y : Fin 2 → Fin 1 → ℝ × ℝ → ℝ),
      IsGaussianProcess (Function.uncurry X) PX ∧
      IsGaussianProcess (Function.uncurry Y) PY ∧
      (∀ u t, ∫ z, X u t z ∂PX = 0) ∧
      (∀ u t, ∫ q, Y u t q ∂PY = 0) ∧
      (∀ u t, ∫ z, (X u t z) ^ 2 ∂PX = ∫ q, (Y u t q) ^ 2 ∂PY) ∧
      (∀ u s t, ∫ z, (X u t z - X u s z) ^ 2 ∂PX ≤ ∫ q, (Y u t q - Y u s q) ^ 2 ∂PY) ∧
      (∀ u v s t, u ≠ v →
        ∫ z, (X u t z - X v s z) ^ 2 ∂PX ≤ ∫ q, (Y u t q - Y v s q) ^ 2 ∂PY) ∧
      (PY.real {q | ∀ u : Fin 2, (0 : ℝ) ≤
          Finset.univ.sup' Finset.univ_nonempty fun t : Fin 1 ↦ Y u t q} <
        PX.real {z | ∀ u : Fin 2, (0 : ℝ) ≤
          Finset.univ.sup' Finset.univ_nonempty fun t : Fin 1 ↦ X u t z}) := by
  let PX : Measure ℝ := gaussianReal 0 1
  let PY : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let X : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ z ↦ z
  let Y : Fin 2 → Fin 1 → ℝ × ℝ → ℝ := fun u _ q ↦ if u = 0 then q.1 else q.2
  have hX_id : HasGaussianLaw (id : ℝ → ℝ) PX := by
    have : IsGaussian (gaussianReal 0 1) := inferInstance
    exact ⟨aemeasurable_id, by simpa [PX] using this⟩
  have hX_gp : IsGaussianProcess (Function.uncurry X) PX :=
    ⟨fun I ↦ hX_id.map_fun (ContinuousLinearMap.pi fun _ : I ↦ ContinuousLinearMap.id ℝ ℝ)⟩
  have hY0 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) PY := measurePreserving_fst.hasLaw
  have hY1 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) PY := measurePreserving_snd.hasLaw
  have hind_Y : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) PY :=
    (indepFun_iff_hasLaw_prodMk_prod hY0 hY1).2 HasLaw.id
  have hY_pair : HasGaussianLaw (fun q : ℝ × ℝ ↦ (q.1, q.2)) PY :=
    hind_Y.hasGaussianLaw hY0.hasGaussianLaw hY1.hasGaussianLaw
  have hY_gp : IsGaussianProcess (Function.uncurry Y) PY := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ × ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun idx : I ↦
      if idx.1.1 = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
    have hfn : (fun q : ℝ × ℝ ↦ I.restrict (Function.uncurry Y · q)) = fun q ↦ L (q.1, q.2) := by
      ext q idx
      simp only [L, ContinuousLinearMap.pi_apply, Finset.restrict_def, Function.uncurry, Y]
      split_ifs <;> rfl
    rw [hfn]
    exact hY_pair.map_fun L
  have hmean_std : ∫ z : ℝ, z ∂gaussianReal 0 1 = 0 := by
    change ∫ z : ℝ, id z ∂gaussianReal 0 1 = 0
    simp
  have hvar_std : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
    rw [variance_eq_sub IsGaussian.memLp_two_id] at hv
    simp only [id_eq, Pi.pow_apply] at hv
    rw [hmean_std] at hv
    simpa using hv
  have hmeanX : ∀ u t, ∫ z, X u t z ∂PX = 0 := fun _ _ ↦ hmean_std
  have hmeanY : ∀ u t, ∫ q, Y u t q ∂PY = 0 := by
    intro u _
    fin_cases u
    · change ∫ q : ℝ × ℝ, id q.1 ∂PY = 0
      rw [← integral_map hY0.aemeasurable aestronglyMeasurable_id, hY0.map_eq]
      exact hmean_std
    · change ∫ q : ℝ × ℝ, id q.2 ∂PY = 0
      rw [← integral_map hY1.aemeasurable aestronglyMeasurable_id, hY1.map_eq]
      exact hmean_std
  have hvar_eq : ∀ u t, ∫ z, (X u t z) ^ 2 ∂PX = ∫ q, (Y u t q) ^ 2 ∂PY := by
    intro u _
    have hmeas_sq : Measurable (fun z : ℝ ↦ z ^ 2) := measurable_id.pow_const 2
    fin_cases u
    · change (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = ∫ q : ℝ × ℝ, q.1 ^ 2 ∂PY
      rw [← integral_map hY0.aemeasurable hmeas_sq.aestronglyMeasurable, hY0.map_eq]
    · change (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = ∫ q : ℝ × ℝ, q.2 ^ 2 ∂PY
      rw [← integral_map hY1.aemeasurable hmeas_sq.aestronglyMeasurable, hY1.map_eq]
  have hsame : ∀ u s t,
      ∫ z, (X u t z - X u s z) ^ 2 ∂PX ≤ ∫ q, (Y u t q - Y u s q) ^ 2 ∂PY := by
    intro u s t
    fin_cases s; fin_cases t
    simp [X, Y]
  have hcross : ∀ u v s t, u ≠ v →
      ∫ z, (X u t z - X v s z) ^ 2 ∂PX ≤ ∫ q, (Y u t q - Y v s q) ^ 2 ∂PY := by
    intro u v s t _
    have hX0 : ∫ z, (X u t z - X v s z) ^ 2 ∂PX = 0 := by simp [X]
    rw [hX0]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hprobX : PX.real {z | ∀ u : Fin 2, (0 : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty fun t : Fin 1 ↦ X u t z} = 1 / 2 := by
    have hset : {z : ℝ | ∀ u : Fin 2, (0 : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty fun t : Fin 1 ↦ X u t z} = Set.Ici 0 := by
      ext z
      simp [X]
    rw [hset]
    exact stdGaussian_real_Ici_zero
  have hprobY : PY.real {q | ∀ u : Fin 2, (0 : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty fun t : Fin 1 ↦ Y u t q} = 1 / 4 := by
    have hset : {q : ℝ × ℝ | ∀ u : Fin 2, (0 : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty fun t : Fin 1 ↦ Y u t q} =
        Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
      ext q
      simp [Y, Fin.forall_fin_two, Prod.le_def]
    rw [hset]
    simp only [PY, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have hhalf : ((gaussianReal 0 1) (Set.Ici (0 : ℝ))).toReal = 1 / 2 :=
      stdGaussian_real_Ici_zero
    rw [hhalf]
    norm_num
  refine ⟨PX, PY, X, Y, hX_gp, hY_gp, hmeanX, hmeanY, hvar_eq, hsame, hcross, ?_⟩
  rw [hprobX, hprobY]
  norm_num

/-! ### 4. Counterexample 2 (`README.md#formalization-notes`): Sudakov's Minoration Remark (Line
74) -/

/-- **Counterexample to Sudakov's minoration remark as printed on line 74 of `arXiv:2504.12478v2`:**
Take two i.i.d. standard Gaussian variables `X_0, X_1 ~ N(0, 1)` (`N = 2`), which are
`1`-separated (`√𝔼[(X_0 - X_1)^2] = √2 ≥ 1`). At `c = 1, ε = 1`, the unlogged right-hand side is
`c * ε * √N = √2`, whereas `𝔼[max(X_0, X_1)] = (1/2) 𝔼[|X_0 - X_1|] ≤ √2 / 2 < √2`. -/
theorem sudakov_minoration_without_log_counterexample :
    ∃ (P : Measure (ℝ × ℝ)) (X : Fin 2 → ℝ × ℝ → ℝ),
      IsGaussianProcess X P ∧
      (∀ i : Fin 2, ∫ q, X i q ∂P = 0) ∧
      (1 ≤ √(∫ q, (X 0 q - X 1 q) ^ 2 ∂P)) ∧
      (∫ q, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ X i q) ∂P <
        (1 : ℝ) * 1 * √2) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let X : Fin 2 → ℝ × ℝ → ℝ := fun i q ↦ if i = 0 then q.1 else q.2
  have hX0 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) P := measurePreserving_fst.hasLaw
  have hX1 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) P := measurePreserving_snd.hasLaw
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX0 hX1).2 HasLaw.id
  have hpair : HasGaussianLaw (fun q : ℝ × ℝ ↦ (q.1, q.2)) P :=
    hind.hasGaussianLaw hX0.hasGaussianLaw hX1.hasGaussianLaw
  have hX_gp : IsGaussianProcess X P := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ × ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun idx : I ↦
      if idx.1 = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
    have hfn : (fun q : ℝ × ℝ ↦ I.restrict (X · q)) = fun q ↦ L (q.1, q.2) := by
      ext q idx
      simp only [L, ContinuousLinearMap.pi_apply, Finset.restrict_def, X]
      split_ifs <;> rfl
    rw [hfn]
    exact hpair.map_fun L
  have hmean_std : ∫ z : ℝ, z ∂gaussianReal 0 1 = 0 := by
    change ∫ z : ℝ, id z ∂gaussianReal 0 1 = 0
    simp
  have hvar_std : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
    rw [variance_eq_sub IsGaussian.memLp_two_id] at hv
    simp only [id_eq, Pi.pow_apply] at hv
    rw [hmean_std] at hv
    simpa using hv
  have hmeanX : ∀ i : Fin 2, ∫ q, X i q ∂P = 0 := by
    intro i; fin_cases i
    · change ∫ q : ℝ × ℝ, id q.1 ∂P = 0
      rw [← integral_map hX0.aemeasurable aestronglyMeasurable_id, hX0.map_eq]; exact hmean_std
    · change ∫ q : ℝ × ℝ, id q.2 ∂P = 0
      rw [← integral_map hX1.aemeasurable aestronglyMeasurable_id, hX1.map_eq]; exact hmean_std
  have hmem0 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := by
    have hm1 : MemLp (id : ℝ → ℝ) 2 (P.map Prod.fst) := by
      rw [hX0.map_eq]; exact IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff hm1.aestronglyMeasurable hX0.aemeasurable).mp hm1
  have hmem1 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P := by
    have hm1 : MemLp (id : ℝ → ℝ) 2 (P.map Prod.snd) := by
      rw [hX1.map_eq]; exact IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff hm1.aestronglyMeasurable hX1.aemeasurable).mp hm1
  have h0sq : ∫ q : ℝ × ℝ, q.1 ^ 2 ∂P = 1 := by
    have hm : Measurable (fun z : ℝ ↦ z ^ 2) := measurable_id.pow_const 2
    rw [← integral_map hX0.aemeasurable hm.aestronglyMeasurable, hX0.map_eq]; exact hvar_std
  have h1sq : ∫ q : ℝ × ℝ, q.2 ^ 2 ∂P = 1 := by
    have hm : Measurable (fun z : ℝ ↦ z ^ 2) := measurable_id.pow_const 2
    rw [← integral_map hX1.aemeasurable hm.aestronglyMeasurable, hX1.map_eq]; exact hvar_std
  have h01 : ∫ q : ℝ × ℝ, q.1 * q.2 ∂P = 0 := by
    have hcov := hind.covariance_eq_zero hmem0 hmem1
    rw [covariance_eq_sub hmem0 hmem1] at hcov
    dsimp only [Pi.mul_apply] at hcov
    have h0 : ∫ q : ℝ × ℝ, q.1 ∂P = 0 := by simpa [X] using hmeanX 0
    have h1 : ∫ q : ℝ × ℝ, q.2 ∂P = 0 := by simpa [X] using hmeanX 1
    rw [h0, h1, mul_zero, sub_zero] at hcov
    exact hcov
  have hdiff_sq : ∫ q : ℝ × ℝ, (X 0 q - X 1 q) ^ 2 ∂P = 2 := by
    have hfun : (fun q : ℝ × ℝ ↦ (X 0 q - X 1 q) ^ 2) =
        fun q ↦ (q.1 ^ 2 + q.2 ^ 2) - 2 * (q.1 * q.2) := by
      ext q; simp [X]; ring
    rw [hfun]
    have hq1_2 : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2) P :=
      (hmem0.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun q ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hq2_2 : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2) P :=
      (hmem1.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun q ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hq12 : Integrable (fun q : ℝ × ℝ ↦ q.1 * q.2) P := hmem0.integrable_mul hmem1
    have hint_sub := integral_sub (hq1_2.add hq2_2) (hq12.const_mul 2)
    have hint_add := integral_add hq1_2 hq2_2
    have hint_mul := integral_const_mul (2 : ℝ) (fun q : ℝ × ℝ ↦ q.1 * q.2) (μ := P)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hint_sub hint_add
    linarith
  have hsep : 1 ≤ √(∫ q, (X 0 q - X 1 q) ^ 2 ∂P) := by
    rw [hdiff_sq]
    have h1 : (1 : ℝ) = √1 := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hdiff_mem : MemLp (fun q : ℝ × ℝ ↦ X 0 q - X 1 q) 2 P := by
    have heq : (fun q : ℝ × ℝ ↦ X 0 q - X 1 q) = fun q ↦ q.1 - q.2 := by ext q; simp [X]
    rw [heq]
    exact hmem0.sub hmem1
  have habs_le : ∫ q : ℝ × ℝ, |X 0 q - X 1 q| ∂P ≤ √2 := by
    have hsq_le : (∫ q : ℝ × ℝ, |X 0 q - X 1 q| ∂P) ^ 2 ≤
        ∫ q : ℝ × ℝ, (X 0 q - X 1 q) ^ 2 ∂P := by
      have hvar_nn : 0 ≤ Var[fun q : ℝ × ℝ ↦ ‖X 0 q - X 1 q‖; P] := variance_nonneg _ _
      rw [variance_eq_sub hdiff_mem.norm] at hvar_nn
      simp only [Real.norm_eq_abs, sq_abs, Pi.pow_apply] at hvar_nn
      linarith
    rw [hdiff_sq] at hsq_le
    calc
      ∫ q : ℝ × ℝ, |X 0 q - X 1 q| ∂P
          = √((∫ q : ℝ × ℝ, |X 0 q - X 1 q| ∂P) ^ 2) :=
            (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm
      _ ≤ √2 := Real.sqrt_le_sqrt hsq_le
  have hmax_lt :
      ∫ q, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ X i q) ∂P <
        (1 : ℝ) * 1 * √2 := by
    have hsup_eq :
        (fun q : ℝ × ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ X i q)) =
          fun q ↦ ((1 / 2 : ℝ) * X 0 q + (1 / 2 : ℝ) * X 1 q) +
            (1 / 2 : ℝ) * |X 0 q - X 1 q| := by
      ext q
      have hfin : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ X i q) =
          max (X 0 q) (X 1 q) := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact max_le (Finset.le_sup' (fun i : Fin 2 ↦ X i q) (Finset.mem_univ 0))
            (Finset.le_sup' (fun i : Fin 2 ↦ X i q) (Finset.mem_univ 1))
      rw [hfin]
      rcases le_total (X 0 q) (X 1 q) with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
    rw [hsup_eq]
    have hint0 : Integrable (X 0) P := hmem0.integrable one_le_two
    have hint1 : Integrable (X 1) P := hmem1.integrable one_le_two
    have hint_abs : Integrable (fun q : ℝ × ℝ ↦ |X 0 q - X 1 q|) P :=
      (hdiff_mem.integrable one_le_two).norm
    have hint_sum1 := integral_add
      ((hint0.const_mul (1 / 2)).add (hint1.const_mul (1 / 2)))
      (hint_abs.const_mul (1 / 2))
    have hint_sum2 := integral_add (hint0.const_mul (1 / 2)) (hint1.const_mul (1 / 2))
    have hcm0 := integral_const_mul (1 / 2 : ℝ) (X 0) (μ := P)
    have hcm1 := integral_const_mul (1 / 2 : ℝ) (X 1) (μ := P)
    have hcma := integral_const_mul (1 / 2 : ℝ) (fun q : ℝ × ℝ ↦ |X 0 q - X 1 q|) (μ := P)
    dsimp only [Pi.add_apply] at hint_sum1 hint_sum2
    have h0m := hmeanX 0
    have h1m := hmeanX 1
    have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨P, X, hX_gp, hmeanX, hsep, hmax_lt⟩

end Papers.arxiv_2504_12478

end
