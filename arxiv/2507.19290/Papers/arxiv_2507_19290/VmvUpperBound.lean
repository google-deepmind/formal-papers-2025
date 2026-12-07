module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import Papers.arxiv_2507_19290.QueryModel
public import TauCeti.Probability.Distributions.Rademacher.Basic

import all Papers.arxiv_2507_19290.QueryModel
import PaperLib.Probability.Concentration.HansonWright.Hutchinson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Pi

/-!
# Vector-Matrix-Vector Query Upper Bound for Finite Matrix Families

Formalizes Appendix A.1 of `arXiv:2507.19290v2`:

1. **Rademacher bilinear-form moments (`vmvSingleEst`)**: For independent Rademacher vectors
   `x, y ∈ {-1, 1}^n` and any `C : Matrix (Fin n) (Fin n) ℝ`, the estimator `(xᵀ C y)^2` is
   unbiased (`𝔼[(xᵀ C y)^2] = ‖C‖_F^2`), has fourth moment at most `9 * ‖C‖_F^4`, and satisfies
   the sharp variance bound `Var[(xᵀ C y)^2] ≤ 8 * ‖C‖_F^4`.
2. **Median-of-Means estimator (`vmvBlockEst`, `vmvMedianEst`)**: Averaging `b = ⌈288 / ε^2⌉`
   independent samples per block drives the block failure probability (`> (ε / 3) ‖C‖_F^2`) below
   `1 / 4` by Chebyshev's inequality, and taking the median over
   `K = max 4 ⌈8 * log (2 * |F| / δ)⌉` independent blocks concentrates within `(1 ± ε / 3) ‖C‖_F^2`
   with failure probability at most `δ / (2 * |F|)`.
3. **Explicit `AdaptiveVmvAlg` (`vmvApproxAlg`, `vmv_finite_family_upper_bound`)**: Issues
   `K * b` non-adaptive VMV queries `(x_{j,i}, y_{j,i}) ↦ x_{j,i}ᵀ A y_{j,i}` once, reuses those
   responses via `xᵀ (A - B) y = xᵀ A y - xᵀ B y` across all `B ∈ F`, and returns the empirical
   minimizer achieving `‖A - B̃‖_F ≤ (1 + ε) * optFrob A F` with probability `> 1 - δ` in
   `O(log(|F| / δ) / ε^2)` VMV queries.

## Formalization Notes

- `\label{clm:vmv}` proof (`main.tex` L1007, L1015):
  1. L1007 drops off-diagonal cross-pairings in `𝔼[(xᵀ C y)^4]` and claims
     `Var[(xᵀ C y)^2] ≤ ‖C‖_F^4`. For `C = 1_{2 × 2}`, `Var[(xᵀ C y)^2] = 48 > 16 = ‖C‖_F^4`
     (proved explicitly in `exists_fin_two_vmv_variance_gt_frobenius_pow_four`); the true sharp
     universal bound is `Var[(xᵀ C y)^2] ≤ 8 * ‖C‖_F^4`.
  2. L1015 writes `m = 1 / (36 ε^2)` (missing the reciprocal `36 / ε^2` and the factor `8`);
     using `b = ⌈288 / ε^2⌉` yields Chebyshev probability `≤ 1 / 4` and preserves the claimed
     `O(log(|F| / δ) / ε^2)` query complexity.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Rademacher Vector-Matrix-Vector Moments -/

section VmvMoments

/-- Product of `n` independent Rademacher laws on `Fin n → ℝ`. -/
def rademacherVec (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure

/-- Unfolding of `rademacherVec`. -/
lemma rademacherVec_def (n : ℕ) :
    rademacherVec n = Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure := by rfl

/-- `rademacherVec n` is a probability measure. -/
instance isProbabilityMeasure_rademacherVec (n : ℕ) :
    IsProbabilityMeasure (rademacherVec n) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Single-sample space of an independent Rademacher vector pair `(x, y) ∈ ℝ^n × ℝ^n`. -/
abbrev VmvSingle (n : ℕ) : Type := (Fin n → ℝ) × (Fin n → ℝ)

/-- Joint product law of two independent `n`-dimensional Rademacher vectors. -/
def vmvSingleMeasure (n : ℕ) : Measure (VmvSingle n) :=
  (rademacherVec n).prod (rademacherVec n)

/-- Unfolding of `vmvSingleMeasure`. -/
lemma vmvSingleMeasure_def (n : ℕ) :
    vmvSingleMeasure n = (rademacherVec n).prod (rademacherVec n) := by rfl

/-- `vmvSingleMeasure n` is a probability measure. -/
instance isProbabilityMeasure_vmvSingleMeasure (n : ℕ) :
    IsProbabilityMeasure (vmvSingleMeasure n) := by
  rw [vmvSingleMeasure_def]
  infer_instance

/-- Single-sample VMV squared Frobenius estimator `(xᵀ C y)^2`. -/
def vmvSingleEst {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : VmvSingle n) : ℝ :=
  (p.1 ⬝ᵥ (C *ᵥ p.2)) ^ 2

/-- Unfolding of `vmvSingleEst`. -/
lemma vmvSingleEst_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : VmvSingle n) :
    vmvSingleEst C p = (p.1 ⬝ᵥ (C *ᵥ p.2)) ^ 2 := by rfl

private lemma ae_sign_rademacherVec (n : ℕ) :
    ∀ᵐ x ∂rademacherVec n, ∀ i : Fin n, x i = 1 ∨ x i = -1 := by
  rw [ae_all_iff]
  intro i
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq

private lemma memLp_dotProduct_pow_rademacherVec {n : ℕ} (u : Fin n → ℝ) (k : ℕ) (p : ENNReal) :
    MemLp (fun x : Fin n → ℝ ↦ (x ⬝ᵥ u) ^ k) p (rademacherVec n) := by
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ (x ⬝ᵥ u) ^ k) := by
    simp_rw [dotProduct]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).mul measurable_const).pow_const k
  refine MemLp.of_bound hmeas.aestronglyMeasurable ((∑ i : Fin n, |u i|) ^ k) ?_
  filter_upwards [ae_sign_rademacherVec n] with x hx
  have habs : |x ⬝ᵥ u| ≤ ∑ i : Fin n, |u i| := by
    calc |∑ i : Fin n, x i * u i|
        ≤ ∑ i : Fin n, |x i * u i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |u i| := Finset.sum_congr rfl fun i _ ↦ by
          rcases hx i with h | h <;> simp [h]
  simpa [Real.norm_eq_abs, abs_pow] using
    pow_le_pow_left₀ (abs_nonneg _) habs k

private lemma ae_bound_vmvSingleEst {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ∀ᵐ p ∂vmvSingleMeasure n,
      ‖vmvSingleEst C p‖ ≤ (∑ i : Fin n, ∑ j : Fin n, |C i j|) ^ 2 := by
  let S : Set (Fin n → ℝ) := {x | ∀ i : Fin n, x i = 1 ∨ x i = -1}
  have hS : ∀ᵐ x ∂rademacherVec n, x ∈ S := ae_sign_rademacherVec n
  rw [vmvSingleMeasure_def]
  filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hS).and
    (Measure.quasiMeasurePreserving_snd.ae hS)] with p ⟨hx, hy⟩
  have hdot : |p.1 ⬝ᵥ (C *ᵥ p.2)| ≤ ∑ i : Fin n, ∑ j : Fin n, |C i j| := by
    have hrow (i : Fin n) : |∑ j : Fin n, C i j * p.2 j| ≤ ∑ j : Fin n, |C i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul]; rcases hy j with h | h <;> simp [h])
    calc |∑ i : Fin n, p.1 i * (∑ j : Fin n, C i j * p.2 j)|
        ≤ ∑ i : Fin n, |p.1 i * ∑ j : Fin n, C i j * p.2 j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |∑ j : Fin n, C i j * p.2 j| := Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul]; rcases hx i with h | h <;> simp [h]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |C i j| := Finset.sum_le_sum fun i _ ↦ hrow i
  rw [vmvSingleEst_def, Real.norm_eq_abs, abs_sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hdot 2

private lemma measurable_vmvSingleEst {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (vmvSingleEst C) := by
  have hdot : Measurable (fun p : VmvSingle n ↦ p.1 ⬝ᵥ (C *ᵥ p.2)) := by
    simp_rw [dotProduct, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
  exact hdot.pow_const 2

private lemma memLp_vmvSingleEst {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (q : ENNReal) :
    MemLp (vmvSingleEst C) q (vmvSingleMeasure n) :=
  MemLp.of_bound (measurable_vmvSingleEst C).aestronglyMeasurable
    ((∑ i : Fin n, ∑ j : Fin n, |C i j|) ^ 2) (ae_bound_vmvSingleEst C)

private lemma hasLaw_rademacherVec_coord {n : ℕ} :
    iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) (rademacherVec n) ∧
      ∀ i : Fin n, HasLaw (fun x : Fin n → ℝ ↦ x i)
        TauCeti.Probability.rademacherMeasure (rademacherVec n) :=
  ⟨iIndepFun_pi (X := fun _ (t : ℝ) ↦ t) fun _ ↦ aemeasurable_id,
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq⟩⟩

private lemma hutchinson_vecMulVec_eq {n : ℕ} (u : Fin n → ℝ) :
    hutchinsonEst (Matrix.vecMulVec u u) (fun i x ↦ x i) = fun x ↦ (x ⬝ᵥ u) ^ 2 := by
  funext x
  simp only [hutchinsonEst_def, quadForm_def, Matrix.vecMulVec_apply, dotProduct, sq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_dotProduct_sq_rademacherVec {n : ℕ} (u : Fin n → ℝ) :
    ∫ x, (x ⬝ᵥ u) ^ 2 ∂rademacherVec n = u ⬝ᵥ u := by
  have ⟨hind, hlaw⟩ := hasLaw_rademacherVec_coord (n := n)
  have htr := integral_hutchinsonEst_eq_trace_rademacher (Matrix.vecMulVec u u) hind hlaw
  rw [hutchinson_vecMulVec_eq u] at htr
  simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct] using htr

private lemma integral_dotProduct_pow_four_rademacherVec {n : ℕ} (u : Fin n → ℝ) :
    ∫ x, (x ⬝ᵥ u) ^ 4 ∂rademacherVec n ≤ 3 * (u ⬝ᵥ u) ^ 2 := by
  have ⟨hind, hlaw⟩ := hasLaw_rademacherVec_coord (n := n)
  let M := Matrix.vecMulVec u u
  have hvar := variance_hutchinsonEst_rademacher_general M hind hlaw
  rw [hutchinson_vecMulVec_eq u] at hvar
  have hvar_le : variance (fun x : Fin n → ℝ ↦ (x ⬝ᵥ u) ^ 2) (rademacherVec n) ≤
      2 * (u ⬝ᵥ u) ^ 2 := by
    rw [hvar]
    have hterm (i j : Fin n) :
        M.offDiagPart i j * (M.offDiagPart i j + M.offDiagPart j i) ≤ 2 * (u i ^ 2 * u j ^ 2) := by
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.offDiagPart_apply_diag, mul_zero, zero_add]
        positivity
      · simp only [Matrix.offDiagPart_apply_of_ne M hij,
          Matrix.offDiagPart_apply_of_ne M (Ne.symm hij), M, Matrix.vecMulVec_apply]
        linarith [sq_nonneg (u i * u j)]
    calc ∑ i : Fin n, ∑ j : Fin n, M.offDiagPart i j * (M.offDiagPart i j + M.offDiagPart j i)
        ≤ ∑ i : Fin n, ∑ j : Fin n, 2 * (u i ^ 2 * u j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = 2 * (u ⬝ᵥ u) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, dotProduct, sq]
  have hmem : MemLp (fun x : Fin n → ℝ ↦ (x ⬝ᵥ u) ^ 2) 2 (rademacherVec n) :=
    memLp_dotProduct_pow_rademacherVec u 2 2
  have hsub := variance_eq_sub hmem
  have hsq_eq : (∫ x : Fin n → ℝ, ((fun z ↦ (z ⬝ᵥ u) ^ 2) ^ 2) x ∂rademacherVec n) =
      ∫ x : Fin n → ℝ, (x ⬝ᵥ u) ^ 4 ∂rademacherVec n := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.pow_apply]; ring
  rw [hsq_eq, integral_dotProduct_sq_rademacherVec] at hsub
  linarith

private lemma integral_dotProduct_sq_mul_sq_rademacherVec {n : ℕ} (r s : Fin n → ℝ) :
    ∫ y, (y ⬝ᵥ r) ^ 2 * (y ⬝ᵥ s) ^ 2 ∂rademacherVec n ≤ 3 * (r ⬝ᵥ r) * (s ⬝ᵥ s) := by
  let α : ℝ := r ⬝ᵥ r
  let β : ℝ := s ⬝ᵥ s
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (r i)
  have hβ_nn : 0 ≤ β := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (s i)
  rcases hα_nn.eq_or_lt with hα0 | hα_pos
  · simp [dotProduct_self_eq_zero.mp hα0.symm]
  rcases hβ_nn.eq_or_lt with hβ0 | hβ_pos
  · simp [dotProduct_self_eq_zero.mp hβ0.symm]
  have hpt (y : Fin n → ℝ) : 2 * α * β * ((y ⬝ᵥ r) ^ 2 * (y ⬝ᵥ s) ^ 2) ≤
      β ^ 2 * (y ⬝ᵥ r) ^ 4 + α ^ 2 * (y ⬝ᵥ s) ^ 4 := by
    nlinarith [sq_nonneg (β * (y ⬝ᵥ r) ^ 2 - α * (y ⬝ᵥ s) ^ 2)]
  have hir : Integrable (fun y ↦ (y ⬝ᵥ r) ^ 4) (rademacherVec n) :=
    (memLp_dotProduct_pow_rademacherVec r 4 1).integrable le_rfl
  have his : Integrable (fun y ↦ (y ⬝ᵥ s) ^ 4) (rademacherVec n) :=
    (memLp_dotProduct_pow_rademacherVec s 4 1).integrable le_rfl
  have himul : Integrable (fun y ↦ (y ⬝ᵥ r) ^ 2 * (y ⬝ᵥ s) ^ 2) (rademacherVec n) := by
    simpa [Pi.mul_def] using (memLp_dotProduct_pow_rademacherVec r 2 2).integrable_mul
      (memLp_dotProduct_pow_rademacherVec s 2 2)
  have hint := integral_mono (himul.const_mul (2 * α * β))
    ((hir.const_mul (β ^ 2)).add (his.const_mul (α ^ 2))) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_const_mul, integral_add (hir.const_mul (β ^ 2)) (his.const_mul (α ^ 2)),
    integral_const_mul, integral_const_mul] at hint
  have hcomb : 2 * α * β * ∫ y, (y ⬝ᵥ r) ^ 2 * (y ⬝ᵥ s) ^ 2 ∂rademacherVec n ≤
      6 * α ^ 2 * β ^ 2 := by
    have h4r := integral_dotProduct_pow_four_rademacherVec r
    have h4s := integral_dotProduct_pow_four_rademacherVec s
    nlinarith [sq_nonneg α, sq_nonneg β]
  have hpos : 0 < 2 * α * β := by positivity
  nlinarith

private lemma frobenius_norm_sq_eq_sum_row_dot {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2) = ∑ i : Fin n, C i ⬝ᵥ C i := by
  open scoped Matrix.Norms.Frobenius in
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [dotProduct, sq]

/-- Unbiasedness of the Rademacher VMV Frobenius estimator: `𝔼[(xᵀ C y)^2] = ‖C‖_F^2`. -/
theorem integral_vmvSingleEst_eq_frobenius_sq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ∫ p, vmvSingleEst C p ∂vmvSingleMeasure n =
      (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2) := by
  have hint : Integrable (vmvSingleEst C) (vmvSingleMeasure n) :=
    (memLp_vmvSingleEst C 1).integrable le_rfl
  rw [vmvSingleMeasure_def, integral_prod_symm _ (by simpa [vmvSingleMeasure_def] using hint)]
  have hinner (y : Fin n → ℝ) :
      ∫ x, vmvSingleEst C (x, y) ∂rademacherVec n = ∑ i : Fin n, (y ⬝ᵥ C i) ^ 2 := by
    rw [show (fun x ↦ vmvSingleEst C (x, y)) = fun x ↦ (x ⬝ᵥ (C *ᵥ y)) ^ 2 from rfl,
      integral_dotProduct_sq_rademacherVec]
    simp only [dotProduct, Matrix.mulVec, sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (C i j) (y j)]
  simp_rw [hinner]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (memLp_dotProduct_pow_rademacherVec (C i) 2 1).integrable le_rfl]
  simp_rw [integral_dotProduct_sq_rademacherVec]
  exact (frobenius_norm_sq_eq_sum_row_dot C).symm

/-- Fourth-moment bound for the Rademacher VMV estimator: `𝔼[(xᵀ C y)^4] ≤ 9 ‖C‖_F^4`. -/
theorem integral_vmvSingleEst_sq_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ∫ p, (vmvSingleEst C p) ^ 2 ∂vmvSingleMeasure n ≤
      9 * (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 4) := by
  have hmem : MemLp (vmvSingleEst C) 2 (vmvSingleMeasure n) := memLp_vmvSingleEst C 2
  have hint : Integrable (fun p ↦ (vmvSingleEst C p) ^ 2) (vmvSingleMeasure n) := by
    simpa [sq, Pi.mul_def] using hmem.integrable_mul hmem
  rw [vmvSingleMeasure_def, integral_prod_symm _ (by simpa [vmvSingleMeasure_def] using hint)]
  have hinner (y : Fin n → ℝ) :
      ∫ x, (vmvSingleEst C (x, y)) ^ 2 ∂rademacherVec n ≤
        3 * ∑ i : Fin n, ∑ k : Fin n, (y ⬝ᵥ C i) ^ 2 * (y ⬝ᵥ C k) ^ 2 := by
    have hpow : (fun x ↦ (vmvSingleEst C (x, y)) ^ 2) = fun x ↦ (x ⬝ᵥ (C *ᵥ y)) ^ 4 := by
      funext x; simp only [vmvSingleEst_def]; ring
    rw [hpow]
    refine (integral_dotProduct_pow_four_rademacherVec (C *ᵥ y)).trans_eq ?_
    have hdot : (C *ᵥ y) ⬝ᵥ (C *ᵥ y) = ∑ i : Fin n, (y ⬝ᵥ C i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, sq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (C i j) (y j)]
    rw [hdot, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hint_ik (i k : Fin n) :
      Integrable (fun y : Fin n → ℝ ↦ (y ⬝ᵥ C i) ^ 2 * (y ⬝ᵥ C k) ^ 2) (rademacherVec n) := by
    simpa [Pi.mul_def] using (memLp_dotProduct_pow_rademacherVec (C i) 2 2).integrable_mul
      (memLp_dotProduct_pow_rademacherVec (C k) 2 2)
  have hrhs_int : Integrable (fun y : Fin n → ℝ ↦
      3 * ∑ i : Fin n, ∑ k : Fin n, (y ⬝ᵥ C i) ^ 2 * (y ⬝ᵥ C k) ^ 2) (rademacherVec n) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_ik i k).const_mul 3
  refine (integral_mono hint.integral_prod_right hrhs_int hinner).trans ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hint_ik i k]
  simp_rw [integral_finsetSum Finset.univ fun k _ ↦ hint_ik _ k]
  have hsum_le : ∑ i : Fin n, ∑ k : Fin n,
        ∫ y : Fin n → ℝ, (y ⬝ᵥ C i) ^ 2 * (y ⬝ᵥ C k) ^ 2 ∂rademacherVec n ≤
      ∑ i : Fin n, ∑ k : Fin n, 3 * (C i ⬝ᵥ C i) * (C k ⬝ᵥ C k) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
      integral_dotProduct_sq_mul_sq_rademacherVec (C i) (C k)
  refine (mul_le_mul_of_nonneg_left hsum_le zero_le_three).trans_eq ?_
  have hnorm4 : (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 4) =
      (∑ i : Fin n, C i ⬝ᵥ C i) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [show (‖C‖ : ℝ) ^ 4 = (‖C‖ ^ 2) ^ 2 by ring, frobenius_norm_sq_eq_sum_row_dot]
  rw [hnorm4, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; ring_nf

/-- Sharp universal variance bound: `Var[(xᵀ C y)^2] ≤ 8 ‖C‖_F^4` for all `C : ℝ^{n × n}`. -/
theorem variance_vmvSingleEst_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Var[vmvSingleEst C; vmvSingleMeasure n] ≤
      8 * (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 4) := by
  have hmem : MemLp (vmvSingleEst C) 2 (vmvSingleMeasure n) := memLp_vmvSingleEst C 2
  rw [variance_eq_sub hmem, integral_vmvSingleEst_eq_frobenius_sq]
  have h4 := integral_vmvSingleEst_sq_le C
  have hsq : ∫ p, ((vmvSingleEst C) ^ 2) p ∂vmvSingleMeasure n =
      ∫ p, (vmvSingleEst C p) ^ 2 ∂vmvSingleMeasure n := rfl
  rw [hsq]
  open scoped Matrix.Norms.Frobenius in
  have hp4 : (‖C‖ ^ 2) ^ 2 = ‖C‖ ^ 4 := by ring
  linarith

/-- Erratum witness for `\label{clm:vmv}` L1007: for `C = 1_{2 × 2}`, `Var[(xᵀ C y)^2] = 48`
exceeds `‖C‖_F^4 = 16` by a factor of `3`, refuting `Var[(xᵀ C y)^2] ≤ ‖C‖_F^4`. -/
theorem exists_fin_two_vmv_variance_gt_frobenius_pow_four :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      Var[vmvSingleEst C; vmvSingleMeasure 2] = 48 ∧
      (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 4) = 16 ∧
      (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 4) <
        Var[vmvSingleEst C; vmvSingleMeasure 2] := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hnorm2 : (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2) = 4 := by
    rw [frobenius_norm_sq_eq_sum_row_dot, Fin.sum_univ_two]
    simp [C, dotProduct]
    norm_num
  have hnorm4 : (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 4) = 16 := by
    open scoped Matrix.Norms.Frobenius in
    rw [show ‖C‖ ^ 4 = (‖C‖ ^ 2) ^ 2 by ring, hnorm2]
    norm_num
  have h4_vec : ∫ x : Fin 2 → ℝ, (x 0 + x 1) ^ 4 ∂rademacherVec 2 = 8 := by
    have hae : ∀ᵐ x ∂rademacherVec 2, (x 0 + x 1) ^ 4 = 8 + 8 * (x 0 * x 1) := by
      filter_upwards [ae_sign_rademacherVec 2] with x hx
      have hx0 : x 0 ^ 2 = 1 := by rcases hx 0 with h | h <;> norm_num [h]
      have hx1 : x 1 ^ 2 = 1 := by rcases hx 1 with h | h <;> norm_num [h]
      calc (x 0 + x 1) ^ 4
          = (x 0 ^ 2 + 2 * (x 0 * x 1) + x 1 ^ 2) ^ 2 := by ring
        _ = (2 + 2 * (x 0 * x 1)) ^ 2 := by rw [hx0, hx1]; ring
        _ = 4 + 8 * (x 0 * x 1) + 4 * (x 0 ^ 2 * x 1 ^ 2) := by ring
        _ = 8 + 8 * (x 0 * x 1) := by rw [hx0, hx1]; ring
    have hint_prod : Integrable (fun x : Fin 2 → ℝ ↦ 8 * (x 0 * x 1)) (rademacherVec 2) :=
      (Integrable.of_bound (by fun_prop) 1 (by
        filter_upwards [ae_sign_rademacherVec 2] with x hx
        rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> simp [h0, h1])).const_mul 8
    have h01 : ∫ x : Fin 2 → ℝ, x 0 * x 1 ∂rademacherVec 2 = 0 := by
      have hid : (fun x : Fin 2 → ℝ ↦ x 0 * x 1) = fun x ↦ ∏ i : Fin 2, x i ^ 1 := by
        funext x; rw [Fin.prod_univ_two]; simp
      rw [hid, rademacherVec_def, integral_fintype_prod_eq_prod (fun _ t ↦ t ^ 1),
        Fin.prod_univ_two]
      simp
    rw [integral_congr_ae hae, integral_add (integrable_const 8) hint_prod, integral_const,
      integral_const_mul, h01]
    simp
  have h4_pair : ∫ p, (vmvSingleEst C p) ^ 2 ∂vmvSingleMeasure 2 = 64 := by
    have hfactor : (fun p : VmvSingle 2 ↦ (vmvSingleEst C p) ^ 2) =
        fun p ↦ (p.1 0 + p.1 1) ^ 4 * (p.2 0 + p.2 1) ^ 4 := by
      funext p
      simp only [vmvSingleEst_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, C, Matrix.of_apply]
      ring
    rw [hfactor, vmvSingleMeasure_def]
    exact (integral_prod_mul (fun x : Fin 2 → ℝ ↦ (x 0 + x 1) ^ 4)
      (fun y : Fin 2 → ℝ ↦ (y 0 + y 1) ^ 4)).trans (by rw [h4_vec]; norm_num)
  have hvar : Var[vmvSingleEst C; vmvSingleMeasure 2] = 48 := by
    rw [variance_eq_sub (memLp_vmvSingleEst C 2), integral_vmvSingleEst_eq_frobenius_sq, hnorm2]
    change (∫ p, (vmvSingleEst C p) ^ 2 ∂vmvSingleMeasure 2) - 4 ^ 2 = 48
    rw [h4_pair]
    norm_num
  exact ⟨C, hvar, hnorm4, by linarith⟩

end VmvMoments

/-! ### 2. Block Averaging, Chebyshev Bound, and Median-of-Means Concentration -/

section MedianOfMeansEstimator

/-- Multi-block sample space of `K` independent blocks of `b` Rademacher vector pairs. -/
abbrev VmvSpace (K b n : ℕ) : Type := Fin K → Fin b → VmvSingle n

/-- Product probability measure on `VmvSpace K b n`. -/
def vmvMeasure (K b n : ℕ) : Measure (VmvSpace K b n) :=
  Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin b ↦ vmvSingleMeasure n

/-- Unfolding of `vmvMeasure`. -/
lemma vmvMeasure_def (K b n : ℕ) :
    vmvMeasure K b n = Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin b ↦ vmvSingleMeasure n :=
  by rfl

/-- `vmvMeasure K b n` is a probability measure. -/
instance isProbabilityMeasure_vmvMeasure (K b n : ℕ) :
    IsProbabilityMeasure (vmvMeasure K b n) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Block average estimator `S_j(C)` over `b` independent Rademacher vector pairs. -/
def vmvBlockEst {K b n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ω : VmvSpace K b n)
    (j : Fin K) : ℝ :=
  sampleMean (fun i ↦ vmvSingleEst C (ω j i))

/-- Median-of-Means estimator `median_j S_j(C)` across `K` independent blocks. -/
def vmvMedianEst {K b n : ℕ} [NeZero K] (C : Matrix (Fin n) (Fin n) ℝ)
    (ω : VmvSpace K b n) : ℝ :=
  medianOfMeans (fun j i ↦ vmvSingleEst C (ω j i))

private lemma vmvMedianEst_eq_apply {K b n : ℕ} [NeZero K] (C : Matrix (Fin n) (Fin n) ℝ)
    (ω : VmvSpace K b n) :
    vmvMedianEst C ω = centralSampleMedian (fun j ↦ vmvBlockEst C ω j) := by
  rw [vmvMedianEst, medianOfMeans_apply]
  rfl

private lemma measurable_vmvBlockEst {K b n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (j : Fin K) :
    Measurable (fun ω : VmvSpace K b n ↦ vmvBlockEst C ω j) := by
  change Measurable (fun ω : VmvSpace K b n ↦ sampleMean (fun i ↦ vmvSingleEst C (ω j i)))
  exact measurable_sampleMean_fin.comp (measurable_pi_iff.mpr fun i ↦
    (measurable_vmvSingleEst C).comp ((measurable_pi_apply i).comp (measurable_pi_apply j)))

private lemma measurable_vmvMedianEst {K b n : ℕ} [NeZero K] (C : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (vmvMedianEst C : VmvSpace K b n → ℝ) := by
  have hvec : Measurable (fun ω : VmvSpace K b n ↦ fun j : Fin K ↦ fun i : Fin b ↦
      vmvSingleEst C (ω j i)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_vmvSingleEst C).comp ((measurable_pi_apply i).comp (measurable_pi_apply j))
  exact measurable_medianOfMeans.comp hvec

private lemma measureReal_lt_abs_vmvBlockEst_sub_le_fourth {K b n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hb : 288 / ε ^ 2 ≤ (b : ℝ))
    (hC : (open scoped Matrix.Norms.Frobenius in ‖C‖) ≠ 0) (j : Fin K) :
    (vmvMeasure K b n).real
        {ω | (ε / 3) * (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2) <
          |vmvBlockEst C ω j - (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2)|} ≤
      1 / 4 := by
  have hb_pos : 0 < b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb)
  have : NeZero b := ⟨hb_pos.ne'⟩
  let ν : Measure (Fin b → VmvSingle n) := Measure.pi fun _ : Fin b ↦ vmvSingleMeasure n
  have hmp : MeasurePreserving (fun ω : VmvSpace K b n ↦ ω j) (vmvMeasure K b n) ν :=
    measurePreserving_eval (fun _ : Fin K ↦ ν) j
  let t : ℝ := (ε / 3) * (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2)
  have ht_pos : 0 < t := by open scoped Matrix.Norms.Frobenius in positivity
  let S : Set (Fin b → VmvSingle n) :=
    {x | t ≤ |(∑ i : Fin b, vmvSingleEst C (x i)) / (b : ℝ) -
      ∫ a, vmvSingleEst C a ∂vmvSingleMeasure n|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_vmvSingleEst C).comp (measurable_pi_apply i)).div_const (b : ℝ)).sub
      measurable_const))
  have hsub : {ω : VmvSpace K b n | t < |vmvBlockEst C ω j -
      (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2)|} ⊆ (fun ω ↦ ω j) ⁻¹' S := by
    intro ω hω
    have hω' : t < |vmvBlockEst C ω j - (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2)| := hω
    simpa [S, vmvBlockEst, sampleMean_apply, integral_vmvSingleEst_eq_frobenius_sq] using hω'.le
  have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin b)
    (memLp_vmvSingleEst C 2) ht_pos
  simp only [Fintype.card_fin] at hcheb
  have hpre_eq : (vmvMeasure K b n).real ((fun ω : VmvSpace K b n ↦ ω j) ⁻¹' S) = ν.real S := by
    rw [measureReal_def, measureReal_def, ← hmp.measure_preimage hS_meas.nullMeasurableSet]
  have hS_real : ν.real S ≤ Var[vmvSingleEst C; vmvSingleMeasure n] / ((b : ℝ) * t ^ 2) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) hcheb
  have hvar_bd : Var[vmvSingleEst C; vmvSingleMeasure n] / ((b : ℝ) * t ^ 2) ≤ 1 / 4 := by
    have hC4 : (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 4) =
        (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2) ^ 2 := by
      open scoped Matrix.Norms.Frobenius in ring
    rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hb_pos) (sq_pos_of_pos ht_pos))]
    calc Var[vmvSingleEst C; vmvSingleMeasure n]
        ≤ 8 * (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 4) := variance_vmvSingleEst_le C
      _ = (288 / ε ^ 2) * (t ^ 2 / 4) := by
          dsimp only [t]; rw [hC4]; field_simp [hε0.ne']; ring
      _ ≤ (b : ℝ) * (t ^ 2 / 4) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 1 / 4 * ((b : ℝ) * t ^ 2) := by ring
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hpre_eq ▸ hS_real.trans hvar_bd)

/-- Median-of-Means concentration for the VMV Frobenius estimator across `K` blocks of size `b`.
-/
theorem measureReal_lt_abs_vmvMedianEst_sub_le {K b n : ℕ} [NeZero K]
    (C : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hb : 288 / ε ^ 2 ≤ (b : ℝ)) :
    (vmvMeasure K b n).real
        {ω | (ε / 3) * (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2) <
          |vmvMedianEst C ω - (open scoped Matrix.Norms.Frobenius in ‖C‖ ^ 2)|} ≤
      Real.exp (-(K : ℝ) / 8) := by
  open scoped Matrix.Norms.Frobenius in
  by_cases hC0 : ‖C‖ = 0
  · have hC_mat : C = 0 := norm_eq_zero.mp hC0
    have hempty : {ω : VmvSpace K b n | (ε / 3) * ‖C‖ ^ 2 < |vmvMedianEst C ω - ‖C‖ ^ 2|} =
        ∅ := by
      ext ω
      have hmed0 : vmvMedianEst (0 : Matrix (Fin n) (Fin n) ℝ) ω = 0 := by
        have hzero : (fun (j : Fin K) (i : Fin b) ↦ vmvSingleEst 0 (ω j i)) =
            fun _ _ ↦ 0 := by
          funext j i; simp [vmvSingleEst]
        change medianOfMeans (fun (j : Fin K) (i : Fin b) ↦ vmvSingleEst 0 (ω j i)) = 0
        rw [hzero]
        by_cases hb0 : b = 0
        · subst hb0; exact medianOfMeans_zero_right _
        · have : NeZero b := ⟨hb0⟩; exact medianOfMeans_const 0
      simp [hC_mat, hmed0]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · let X : Fin K → VmvSpace K b n → Fin b → ℝ := fun j ω i ↦ vmvSingleEst C (ω j i)
    have hX_ind : iIndepFun X (vmvMeasure K b n) :=
      (iIndepFun_pi (X := fun (_ : Fin K) (u : Fin b → VmvSingle n) ↦ u)
        fun _ ↦ aemeasurable_id).comp
        (fun _ (u : Fin b → VmvSingle n) i ↦ vmvSingleEst C (u i))
        (fun _ ↦ measurable_pi_iff.mpr fun i ↦
          (measurable_vmvSingleEst C).comp (measurable_pi_apply i))
    have hmean_ind : iIndepFun (fun j ω ↦ sampleMean (X j ω)) (vmvMeasure K b n) :=
      iIndepFun.sampleMean hX_ind
    have hmean_meas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) (vmvMeasure K b n) :=
      fun j ↦ (measurable_vmvBlockEst C j).aemeasurable
    have hblk : ∀ j, (vmvMeasure K b n).real
        {ω | (ε / 3) * ‖C‖ ^ 2 < |sampleMean (X j ω) - ‖C‖ ^ 2|} ≤ 1 / 4 :=
      fun j ↦ measureReal_lt_abs_vmvBlockEst_sub_le_fourth C hε0 hb hC0 j
    exact measureReal_lt_abs_medianOfMeans_sub_le hmean_ind hmean_meas hblk le_rfl

end MedianOfMeansEstimator

/-! ### 3. Explicit VMV Algorithm and `clm:vmv` Upper Bound -/

section VmvAlgorithm

private lemma vmv_evalPrefix_last {n m : ℕ} {Ω Out : Type*} (alg : AdaptiveVmvAlg n m Ω Out)
    (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k + 1 ≤ m) :
    alg.evalPrefix ω A (k + 1) hk (Fin.last k) =
      let xy := alg.step ⟨k, hk⟩ ω (alg.evalPrefix ω A k (Nat.le_of_succ_le hk))
      xy.1 ⬝ᵥ (A *ᵥ xy.2) := by
  change @Fin.snoc k (fun _ ↦ ℝ) _ _ (Fin.last k) = _
  rw [Fin.snoc_last]

private lemma vmv_evalPrefix_castSucc {n m : ℕ} {Ω Out : Type*} (alg : AdaptiveVmvAlg n m Ω Out)
    (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k + 1 ≤ m) (j : Fin k) :
    alg.evalPrefix ω A (k + 1) hk j.castSucc =
      alg.evalPrefix ω A k (Nat.le_of_succ_le hk) j := by
  change @Fin.snoc k (fun _ ↦ ℝ) _ _ j.castSucc = _
  rw [Fin.snoc_castSucc]

private lemma vmv_evalAnswers_eq {n m : ℕ} {Ω Out : Type*} (alg : AdaptiveVmvAlg n m Ω Out)
    (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    alg.evalAnswers ω A = alg.evalPrefix ω A m le_rfl := by rfl

/-- Explicit VMV algorithm issuing `K * b` non-adaptive Rademacher pairs `(x, y)` and returning
the `B ∈ F` minimizing the Median-of-Means Frobenius estimator of `A - B`. -/
def vmvApproxAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (K b : ℕ) [NeZero K] :
    AdaptiveVmvAlg n (K * b) (VmvSpace K b n) (Matrix (Fin n) (Fin n) ℝ) where
  step k ω _ := ω (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  output ω ans :=
    let e := finsetIdx F
    (finArgminPair F.card hF.card_pos
      (fun idx ↦ medianOfMeans fun j i ↦
        (ans (finProdFinEquiv (j, i)) -
          (ω j i).1 ⬝ᵥ ((e idx : Matrix (Fin n) (Fin n) ℝ) *ᵥ (ω j i).2)) ^ 2)
      (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).2

/-- `vmvApproxAlg` is jointly measurable. -/
theorem isMeasurable_vmvApproxAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (K b : ℕ) [NeZero K] :
    (vmvApproxAlg F hF K b).IsMeasurable := by
  let e := finsetIdx F
  refine ⟨fun k ↦ (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst), ?_⟩
  refine measurable_snd.comp (measurable_finArgminPair F.card hF.card_pos
    (fun idx (p : VmvSpace K b n × (Fin (K * b) → ℝ)) ↦
      medianOfMeans fun j i ↦
        (p.2 (finProdFinEquiv (j, i)) -
          (p.1 j i).1 ⬝ᵥ ((e idx : Matrix (Fin n) (Fin n) ℝ) *ᵥ (p.1 j i).2)) ^ 2)
    (fun idx _ ↦ (e idx : Matrix (Fin n) (Fin n) ℝ)) (fun idx ↦ ?_)
    (fun _ ↦ measurable_const))
  refine measurable_medianOfMeans.comp (measurable_pi_iff.mpr fun j ↦
    measurable_pi_iff.mpr fun i ↦ ?_)
  have hans : Measurable (fun p : VmvSpace K b n × (Fin (K * b) → ℝ) ↦
      p.2 (finProdFinEquiv (j, i))) :=
    (measurable_pi_apply _).comp measurable_snd
  have hx : Measurable (fun p : VmvSpace K b n × (Fin (K * b) → ℝ) ↦ (p.1 j i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply j).comp measurable_fst))
  have hy : Measurable (fun p : VmvSpace K b n × (Fin (K * b) → ℝ) ↦ (p.1 j i).2) :=
    measurable_snd.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply j).comp measurable_fst))
  have hdot : Measurable (fun p : VmvSpace K b n × (Fin (K * b) → ℝ) ↦
      (p.1 j i).1 ⬝ᵥ ((e idx : Matrix (Fin n) (Fin n) ℝ) *ᵥ (p.1 j i).2)) := by
    simp_rw [dotProduct, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_pi_apply r).comp hx).mul
        (Finset.measurable_sum Finset.univ fun c _ ↦
          measurable_const.mul ((measurable_pi_apply c).comp hy))
  exact (hans.sub hdot).pow_const 2

private lemma evalPrefix_vmvApproxAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (K b : ℕ) [NeZero K] (ω : VmvSpace K b n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (r : ℕ) (hr : r ≤ K * b) (k : Fin r),
      (vmvApproxAlg F hF K b).evalPrefix ω A r hr k =
        let p := ω (finProdFinEquiv.symm ⟨k.1, lt_of_lt_of_le k.isLt hr⟩).1
          (finProdFinEquiv.symm ⟨k.1, lt_of_lt_of_le k.isLt hr⟩).2
        p.1 ⬝ᵥ (A *ᵥ p.2)
  | 0, _, k => Fin.elim0 k
  | r + 1, hr, k => by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · rw [vmv_evalPrefix_last]
      rfl
    · rw [vmv_evalPrefix_castSucc]
      exact evalPrefix_vmvApproxAlg F hF K b ω A r (Nat.le_of_succ_le hr) k'

private lemma run_vmvApproxAlg_eq {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (K b : ℕ) [NeZero K] (ω : VmvSpace K b n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    let e := finsetIdx F
    (vmvApproxAlg F hF K b).run ω A =
      (finArgminPair F.card hF.card_pos
        (fun idx ↦ vmvMedianEst (A - (e idx : Matrix (Fin n) (Fin n) ℝ)) ω)
        (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).2 := by
  intro e
  rw [AdaptiveVmvAlg.run_def, vmv_evalAnswers_eq]
  change (finArgminPair F.card hF.card_pos (fun idx ↦ medianOfMeans fun j i ↦
    ((vmvApproxAlg F hF K b).evalPrefix ω A (K * b) le_rfl (finProdFinEquiv (j, i)) -
      (ω j i).1 ⬝ᵥ ((e idx : Matrix (Fin n) (Fin n) ℝ) *ᵥ (ω j i).2)) ^ 2)
    (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).2 = _
  congr 2
  funext idx
  congr 1
  funext j i
  rw [evalPrefix_vmvApproxAlg F hF K b ω A (K * b) le_rfl (finProdFinEquiv (j, i))]
  simp only [Fin.eta, Equiv.symm_apply_apply, vmvSingleEst_def, Matrix.sub_mulVec, dotProduct_sub]

/-- The output of `vmvApproxAlg` always belongs to the candidate family `F`. -/
theorem mem_vmvApproxAlg_run {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (K b : ℕ) [NeZero K] (ω : VmvSpace K b n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (vmvApproxAlg F hF K b).run ω A ∈ F := by
  let e := finsetIdx F
  obtain ⟨idx, hEq, _⟩ := finArgminPair_mem_and_min F.card hF.card_pos
    (fun idx ↦ vmvMedianEst (A - (e idx : Matrix (Fin n) (Fin n) ℝ)) ω)
    (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))
  rw [run_vmvApproxAlg_eq, hEq]
  exact (e idx).2

/-- The output of `vmvApproxAlg` minimizes the Median-of-Means estimator `vmvMedianEst (A - ·) ω`
over `F`. -/
theorem vmvMedianEst_vmvApproxAlg_run_le {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (K b : ℕ) [NeZero K] (ω : VmvSpace K b n)
    (A : Matrix (Fin n) (Fin n) ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ F) :
    vmvMedianEst (A - (vmvApproxAlg F hF K b).run ω A) ω ≤ vmvMedianEst (A - B) ω := by
  let e := finsetIdx F
  obtain ⟨idx, hEq, hmin⟩ := finArgminPair_mem_and_min F.card hF.card_pos
    (fun idx ↦ vmvMedianEst (A - (e idx : Matrix (Fin n) (Fin n) ℝ)) ω)
    (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))
  rw [run_vmvApproxAlg_eq, hEq]
  let idxB := e.symm ⟨B, hB⟩
  have heB : (e idxB : Matrix (Fin n) (Fin n) ℝ) = B :=
    congrArg Subtype.val (e.apply_symm_apply ⟨B, hB⟩)
  simpa only [heB] using hmin idxB

private lemma div_one_sub_le_one_add {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 + ε / 3) / (1 - ε / 3) ≤ 1 + ε := by
  have hden : 0 < 1 - ε / 3 := by linarith
  rw [div_le_iff₀ hden]
  nlinarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

/-- **Appendix A.1**: For every nonempty finite matrix family `F ⊆ ℝ^{n × n}`
and `ε, δ ∈ (0, 1)`, there is a randomized measurable `AdaptiveVmvAlg` issuing
`m = O(log(|F| / δ) / ε^2)` vector-matrix-vector queries to `A` that outputs `B̃ ∈ F` with
`‖A - B̃‖_F ≤ (1 + ε) * optFrob A F` with probability strictly greater than `1 - δ`. -/
theorem vmv_finite_family_upper_bound {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (m : ℕ) (alg : AdaptiveVmvAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
      alg.IsMeasurable ∧
      (m : ℝ) ≤ 2890 * (Real.log (2 * (F.card : ℝ) / δ)) / ε ^ 2 ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        1 - δ < P.real {ω | alg.run ω A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤
            (1 + ε) * optFrob A F} := by
  let b : ℕ := Nat.ceil (288 / ε ^ 2)
  let K : ℕ := Nat.ceil (8 * Real.log (2 * (F.card : ℝ) / δ))
  have hF_pos : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF.card_pos
  have hratio_gt2 : 2 < 2 * (F.card : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (2 * (F.card : ℝ) / δ) :=
    Real.log_le_log zero_lt_two hratio_gt2.le
  have hlog_pos : 0 < Real.log (2 * (F.card : ℝ) / δ) := lt_of_lt_of_le hlog2_pos hlog_ge
  have hK_ge : 8 * Real.log (2 * (F.card : ℝ) / δ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
    exact Nat.cast_pos.mp this
  let : NeZero K := ⟨hK_pos.ne'⟩
  have hb_ge : 288 / ε ^ 2 ≤ (b : ℝ) := Nat.le_ceil _
  have hK_ub : (K : ℝ) ≤ 10 * Real.log (2 * (F.card : ℝ) / δ) := by
    have hceil_lt : (K : ℝ) < 8 * Real.log (2 * (F.card : ℝ) / δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith [half_lt_log_two, hlog_ge]
  have hb_ub : (b : ℝ) ≤ 289 / ε ^ 2 := by
    have hceil_lt : (b : ℝ) < 288 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hεsq_lt : ε ^ 2 < 1 := by nlinarith
    have hone_le : (1 : ℝ) ≤ 1 / ε ^ 2 := (one_le_div (by positivity)).mpr hεsq_lt.le
    calc (b : ℝ) ≤ 288 / ε ^ 2 + 1 := hceil_lt.le
      _ ≤ 288 / ε ^ 2 + 1 / ε ^ 2 := by linarith
      _ = 289 / ε ^ 2 := by ring
  let alg := vmvApproxAlg F hF K b
  refine ⟨VmvSpace K b n, inferInstance, vmvMeasure K b n, inferInstance, K * b, alg,
    isMeasurable_vmvApproxAlg F hF K b, ?_, ?_⟩
  · push_cast
    have hprod : (K : ℝ) * (b : ℝ) ≤
        (10 * Real.log (2 * (F.card : ℝ) / δ)) * (289 / ε ^ 2) :=
      mul_le_mul hK_ub hb_ub (by positivity) (by positivity)
    exact hprod.trans_eq (by ring)
  · intro A
    let Bad : Matrix (Fin n) (Fin n) ℝ → Set (VmvSpace K b n) := fun B ↦
      {ω | (ε / 3) * (open scoped Matrix.Norms.Frobenius in ‖A - B‖ ^ 2) <
        |vmvMedianEst (A - B) ω - (open scoped Matrix.Norms.Frobenius in ‖A - B‖ ^ 2)|}
    let Good : Set (VmvSpace K b n) := (⋃ B ∈ F, Bad B)ᶜ
    have hBad_meas (B : Matrix (Fin n) (Fin n) ℝ) : MeasurableSet (Bad B) :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_vmvMedianEst (A - B)).sub measurable_const))
    have hUnion_meas : MeasurableSet (⋃ B ∈ F, Bad B) :=
      Finset.measurableSet_biUnion F fun B _ ↦ hBad_meas B
    have hBad_bound (B : Matrix (Fin n) (Fin n) ℝ) :
        (vmvMeasure K b n).real (Bad B) ≤ δ / (2 * (F.card : ℝ)) := by
      refine (measureReal_lt_abs_vmvMedianEst_sub_le (A - B) hε0 hb_ge).trans ?_
      refine (Real.exp_le_exp.mpr (by linarith : -(K : ℝ) / 8 ≤
        -Real.log (2 * (F.card : ℝ) / δ))).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hUnion_bound : (vmvMeasure K b n).real (⋃ B ∈ F, Bad B) ≤ δ / 2 := by
      calc (vmvMeasure K b n).real (⋃ B ∈ F, Bad B)
          ≤ ∑ B ∈ F, (vmvMeasure K b n).real (Bad B) := measureReal_biUnion_finset_le F Bad
        _ ≤ ∑ _B ∈ F, δ / (2 * (F.card : ℝ)) := Finset.sum_le_sum fun B _ ↦ hBad_bound B
        _ = δ / 2 := by simp; field_simp [(Nat.cast_pos.mpr hF.card_pos).ne']
    have hGood_prob : 1 - δ < (vmvMeasure K b n).real Good := by
      have hcompl : (vmvMeasure K b n).real Good = 1 - (vmvMeasure K b n).real (⋃ B ∈ F, Bad B) :=
        by rw [measureReal_compl hUnion_meas]; simp
      linarith
    have hGood_sub : Good ⊆ {ω | alg.run ω A ∈ F ∧
        (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (1 + ε) * optFrob A F} := by
      intro ω hω
      simp only [Good, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hω
      have hgood : ∀ B ∈ F,
          |vmvMedianEst (A - B) ω - (open scoped Matrix.Norms.Frobenius in ‖A - B‖ ^ 2)| ≤
            (ε / 3) * (open scoped Matrix.Norms.Frobenius in ‖A - B‖ ^ 2) :=
        fun B hB ↦ not_lt.mp (hω B hB)
      let Btilde := alg.run ω A
      have hBtilde_mem : Btilde ∈ F := mem_vmvApproxAlg_run F hF K b ω A
      refine ⟨hBtilde_mem, ?_⟩
      obtain ⟨Bstar, hBstar_mem, hBstar_opt⟩ := exists_mem_frobenius_norm_eq_optFrob A hF
      have hmin_est := vmvMedianEst_vmvApproxAlg_run_le F hF K b ω A hBstar_mem
      have hlow := (abs_sub_le_iff.mp (hgood Btilde hBtilde_mem)).2
      have hhigh := (abs_sub_le_iff.mp (hgood Bstar hBstar_mem)).1
      open scoped Matrix.Norms.Frobenius in
      have hsq_le : ‖A - Btilde‖ ^ 2 ≤ (1 + ε) * ‖A - Bstar‖ ^ 2 := by
        have hden : 0 < 1 - ε / 3 := by linarith
        have hdiv : ‖A - Btilde‖ ^ 2 ≤ ((1 + ε / 3) / (1 - ε / 3)) * ‖A - Bstar‖ ^ 2 := by
          have hdiv1 : ‖A - Btilde‖ ^ 2 ≤ ((1 + ε / 3) * ‖A - Bstar‖ ^ 2) / (1 - ε / 3) :=
            (le_div_iff₀ hden).mpr (by linarith)
          exact hdiv1.trans_eq (by ring)
        exact hdiv.trans (mul_le_mul_of_nonneg_right (div_one_sub_le_one_add hε0 hε1) (sq_nonneg _))
      open scoped Matrix.Norms.Frobenius in
      have hsq2 : ‖A - Btilde‖ ^ 2 ≤ ((1 + ε) * optFrob A F) ^ 2 := by
        rw [← hBstar_opt, mul_pow]
        exact hsq_le.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
      open scoped Matrix.Norms.Frobenius in
      exact le_of_sq_le_sq hsq2 (mul_nonneg (by linarith) (optFrob_nonneg A F))
    exact hGood_prob.trans_le (measureReal_mono hGood_sub (measure_ne_top _ _))

/-- **Appendix A.1**: For every nonempty finite matrix family `F ⊆ ℝ^{n × n}`
and `ε, δ ∈ (0, 1)`, there is a randomized measurable `AdaptiveVmvAlg` issuing
`m ≤ 5780 * log(|F| / δ) / ε^2` vector-matrix-vector queries to `A` that outputs `B̃ ∈ F` with
`‖A - B̃‖_F ≤ (1 + ε) * optFrob A F` with probability strictly greater than `1 - δ`. -/
theorem clm_vmv {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (m : ℕ) (alg : AdaptiveVmvAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
      alg.IsMeasurable ∧
      (m : ℝ) ≤ 5780 * Real.log ((F.card : ℝ) / δ) / ε ^ 2 ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        1 - δ < P.real {ω | alg.run ω A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (1 + ε) * optFrob A F} := by
  by_cases hcard : 2 ≤ F.card
  · obtain ⟨Ω, _, P, _, m, alg, halg, hm, hrun⟩ :=
      vmv_finite_family_upper_bound F hF hε0 hε1 hδ0 hδ1
    have htwo_le : (2 : ℝ) ≤ (F.card : ℝ) / δ := by
      have : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
      rw [le_div_iff₀ hδ0]; nlinarith
    have hlog_mul : Real.log (2 * (F.card : ℝ) / δ) ≤ 2 * Real.log ((F.card : ℝ) / δ) := by
      rw [mul_div_assoc, Real.log_mul two_ne_zero (by positivity)]
      linarith [Real.log_le_log zero_lt_two htwo_le]
    refine ⟨Ω, inferInstance, P, inferInstance, m, alg, halg, hm.trans ?_, hrun⟩
    calc 2890 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2
        ≤ 2890 * (2 * Real.log ((F.card : ℝ) / δ)) / ε ^ 2 := by gcongr
      _ = 5780 * Real.log ((F.card : ℝ) / δ) / ε ^ 2 := by ring
  · obtain ⟨B₀, rfl⟩ := Finset.card_eq_one.mp (le_antisymm (by omega) hF.card_pos)
    let alg : AdaptiveVmvAlg n 0 PUnit (Matrix (Fin n) (Fin n) ℝ) :=
      { step := fun k ↦ Fin.elim0 k, output := fun _ _ ↦ B₀ }
    have halg : alg.IsMeasurable := ⟨fun k ↦ Fin.elim0 k, measurable_const⟩
    refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, inferInstance, 0, alg, halg, ?_,
      fun A ↦ ?_⟩
    · have h1le : (1 : ℝ) ≤ (({B₀} : Finset (Matrix (Fin n) (Fin n) ℝ)).card : ℝ) / δ := by
        rw [Finset.card_singleton, Nat.cast_one, one_le_div hδ0]; exact hδ1.le
      rw [Nat.cast_zero]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg h1le)) (sq_nonneg _)
    · have hopt : (open scoped Matrix.Norms.Frobenius in ‖A - B₀‖) ≤
          (1 + ε) * optFrob A {B₀} := by
        open scoped Matrix.Norms.Frobenius in
        obtain ⟨B, hB, hBopt⟩ :=
          exists_mem_frobenius_norm_eq_optFrob A ⟨B₀, Finset.mem_singleton_self _⟩
        rw [Finset.mem_singleton.mp hB] at hBopt
        exact hBopt ▸ le_mul_of_one_le_left (norm_nonneg _) (by linarith)
      rw [show {ω : PUnit | alg.run ω A ∈ ({B₀} : Finset _) ∧
          (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (1 + ε) * optFrob A {B₀}} =
          Set.univ by ext ω; simp [alg, AdaptiveVmvAlg.run_def, hopt], probReal_univ]
      linarith

end VmvAlgorithm

end Papers.arxiv_2507_19290
