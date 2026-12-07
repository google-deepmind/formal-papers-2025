module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabia Bayer, Remco I. Leine, "Explicit
   error bounds and guaranteed convergence of the Koopman-Hill projection stability method for
   linear time-periodic dynamics", arXiv:2503.21318v2, https://arxiv.org/abs/2503.21318, DOI:
   https://doi.org/10.1007/s00332-026-10287-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Induced Matrix $\ell^p$ Operator Norms and Koopman--Hill Block Matrix Calculus

Develops the induced $\ell^p$ continuous linear operator embedding `lpOp` for square matrices over
complete nontrivially normed fields, including algebraic/topological equivalences, submultiplicative
and $\ell^\infty$ row-sum norm bounds, and series, continuity, derivative, and exponential transfer
over $\mathbb{C}$ under `Matrix.Norms.Operator`, together with the ordered Fourier product
`fourierProd` and $(2N+1) \times (2N+1)$ block-matrix and block-diagonal exponential calculus on
`BlockIdx`.

## Main declarations

* `lpOp`, `lpOpLinearEquiv`, `lpOpAlgEquiv`, `lpOp_injective`, `lpOp_surjective`,
  `continuous_lpOp`, `continuous_lpOp_symm`, `norm_lpOp_one_le`, `norm_lpOp_mul_le`,
  `norm_lpOp_listProd_le`, `norm_lpOp_top_le`.
* `lpOp_exp`, `summable_iff_summable_lpOp`, `summable_norm_iff_summable_norm_lpOp`, `lpOp_tsum`,
  `hasSum_lpOp_iff`, `continuous_iff_continuous_lpOp`, `hasDerivAt_lpOp_iff`.
* `fourierProd`, `norm_lpOp_fourierProd_le`.
* `BlockIdx`, `blockEntry`, `ofBlocks`, `colBlockEntry`, `ofColBlocks`, `rowBlockEntry`,
  `ofRowBlocks`, `blockDiag`, `colBlockEntry_mul`, `rowBlockEntry_mul_colBlocks`,
  `blockEntry_exp_blockDiag`, `colBlockEntry_exp_smul_blockDiag_mul`.

## Source correspondence

* `main.tex` (`arXiv:2503.21318v2`): Section 2.1
  (`\label{eq:background:KoopHill}`), Section 2.2 (`\label{def:intindex}`,
  `\label{eq:background:def_Jp}`), Section 3 (`\label{eq:proof:KoopHill:Q_defin}`), and Section 5.3
  (`\label{eq:proof:Q:ode}`).

-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open Matrix
open scoped Matrix ENNReal

/-! ### Induced $\ell^p$ matrix operators and analytic transfer -/

section General

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable [Fintype ι] [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The continuous `𝕜`-linear endomorphism on `WithLp p (ι → 𝕜)` induced by `A : Matrix ι ι 𝕜`. -/
noncomputable def lpOp (A : Matrix ι ι 𝕜) : WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜) :=
  (Matrix.toLpLin p p A).toContinuousLinearMap

/-- Definitional unfolding of `lpOp`. -/
theorem lpOp_def (A : Matrix ι ι 𝕜) :
    lpOp p A = (Matrix.toLpLin p p A).toContinuousLinearMap := rfl

@[simp, grind =] theorem lpOp_apply (A : Matrix ι ι 𝕜) (x : WithLp p (ι → 𝕜)) :
    lpOp p A x = WithLp.toLp p (A *ᵥ WithLp.ofLp x) := rfl

@[simp, grind =] theorem lpOp_zero : lpOp p (0 : Matrix ι ι 𝕜) = 0 := by ext x i; simp
@[simp, grind =] theorem lpOp_one : lpOp p (1 : Matrix ι ι 𝕜) = 1 := by ext x i; simp
@[simp, grind =] theorem lpOp_add (A B : Matrix ι ι 𝕜) :
    lpOp p (A + B) = lpOp p A + lpOp p B := by ext x i; simp [add_mulVec]
@[simp, grind =] theorem lpOp_neg (A : Matrix ι ι 𝕜) : lpOp p (-A) = -lpOp p A := by
  ext x i; simp [neg_mulVec]
@[simp, grind =] theorem lpOp_sub (A B : Matrix ι ι 𝕜) :
    lpOp p (A - B) = lpOp p A - lpOp p B := by ext x i; simp [sub_mulVec]
@[simp, grind =] theorem lpOp_smul (c : 𝕜) (A : Matrix ι ι 𝕜) :
    lpOp p (c • A) = c • lpOp p A := by ext x i; simp [smul_mulVec]
@[simp, grind =] theorem lpOp_mul (A B : Matrix ι ι 𝕜) :
    lpOp p (A * B) = lpOp p A * lpOp p B := by
  ext x i; simp [ContinuousLinearMap.mul_def, mulVec_mulVec]
@[simp, grind =] theorem lpOp_pow (A : Matrix ι ι 𝕜) (k : ℕ) :
    lpOp p (A ^ k) = lpOp p A ^ k := by
  induction k with | zero => simp | succ k ih => simp [pow_succ, ih]

/-- The `𝕜`-linear equivalence between square matrices and continuous linear endomorphisms of
`WithLp p (ι → 𝕜)`. -/
noncomputable def lpOpLinearEquiv :
    Matrix ι ι 𝕜 ≃ₗ[𝕜] (WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)) :=
  (Matrix.toLpLin p p).trans LinearMap.toContinuousLinearMap

@[simp, grind =] theorem lpOpLinearEquiv_apply (A : Matrix ι ι 𝕜) :
    lpOpLinearEquiv p A = lpOp p A := rfl
@[simp, grind =] theorem lpOp_lpOpLinearEquiv_symm
    (f : WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)) :
    lpOp p ((lpOpLinearEquiv p).symm f) = f := (lpOpLinearEquiv p).apply_symm_apply f
@[simp, grind =] theorem lpOpLinearEquiv_symm_lpOp (A : Matrix ι ι 𝕜) :
    (lpOpLinearEquiv p).symm (lpOp p A) = A := (lpOpLinearEquiv p).symm_apply_apply A

/-- Evaluation formula for the inverse of `lpOpLinearEquiv`. -/
theorem lpOpLinearEquiv_symm_apply (f : WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)) :
    (lpOpLinearEquiv p).symm f = (Matrix.toLpLin p p).symm (f : WithLp p (ι → 𝕜) →ₗ[𝕜] _) := rfl

/-- The `𝕜`-algebra equivalence between square matrices and continuous linear endomorphisms of
`WithLp p (ι → 𝕜)`. -/
noncomputable def lpOpAlgEquiv :
    Matrix ι ι 𝕜 ≃ₐ[𝕜] (WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)) :=
  AlgEquiv.ofLinearEquiv (lpOpLinearEquiv p) (lpOp_one p) (lpOp_mul p)

@[simp, grind =] theorem lpOpAlgEquiv_apply (A : Matrix ι ι 𝕜) :
    lpOpAlgEquiv p A = lpOp p A := rfl
@[simp, grind =] theorem lpOp_lpOpAlgEquiv_symm
    (f : WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)) :
    lpOp p ((lpOpAlgEquiv p).symm f) = f := (lpOpAlgEquiv p).apply_symm_apply f
@[simp, grind =] theorem lpOpAlgEquiv_symm_lpOp (A : Matrix ι ι 𝕜) :
    (lpOpAlgEquiv p).symm (lpOp p A) = A := (lpOpAlgEquiv p).symm_apply_apply A

/-- Injectivity of `lpOp p`. -/
theorem lpOp_injective :
    Function.Injective (lpOp p : Matrix ι ι 𝕜 → WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)) :=
  (lpOpLinearEquiv p).injective

/-- Surjectivity of `lpOp p`. -/
theorem lpOp_surjective :
    Function.Surjective (lpOp p : Matrix ι ι 𝕜 → WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)) :=
  (lpOpLinearEquiv p).surjective

private lemma norm_lpOp_le_sum (A : Matrix ι ι 𝕜) : ‖lpOp p A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
  have hdecomp : lpOp p A x = ∑ i, PiLp.single p i ((lpOp p A x).ofLp i) := by
    ext k; simp [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hdecomp]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [PiLp.norm_single]
  calc ∑ i : ι, ‖(lpOp p A x).ofLp i‖
    _ ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
      rw [lpOp_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _))
    _ = (∑ i, ∑ j, ‖A i j‖) * ‖x‖ := by simp_rw [← Finset.sum_mul]

/-- Continuity of `A ↦ lpOp p A`. -/
theorem continuous_lpOp :
    Continuous (lpOp p : Matrix ι ι 𝕜 → WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)) := by
  refine continuous_iff_continuousAt.2 fun A₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hcont : Continuous fun A : Matrix ι ι 𝕜 ↦ ∑ i, ∑ j, ‖A i j - A₀ i j‖ := by fun_prop
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun A ↦ lpOp_sub p A A₀ ▸ norm_lpOp_le_sum p (A - A₀))
    (by simpa using hcont.tendsto A₀)

/-- Continuity of the inverse of `lpOpLinearEquiv p`. -/
theorem continuous_lpOp_symm : Continuous ((lpOpLinearEquiv p (𝕜 := 𝕜) (ι := ι)).symm) := by
  have hcoord : ∀ i j (f : WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)),
      (lpOpLinearEquiv p).symm f i j = (f (PiLp.single p j 1)).ofLp i := by
    intro i j f
    have hf := congrArg (fun g : WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜) ↦
      (g (PiLp.single p j 1)).ofLp i) (lpOp_lpOpLinearEquiv_symm p f)
    rw [lpOp_apply] at hf
    simpa using hf
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [hcoord i j]
  exact (PiLp.continuous_apply p (fun _ : ι ↦ 𝕜) i).comp
    (continuous_eval_const (F := WithLp p (ι → 𝕜) →L[𝕜] WithLp p (ι → 𝕜)) (PiLp.single p j 1))

/-- Operator norm bound for the identity matrix on `WithLp p (ι → 𝕜)`. -/
theorem norm_lpOp_one_le : ‖lpOp p (1 : Matrix ι ι 𝕜)‖ ≤ 1 := by
  rw [lpOp_one]; exact ContinuousLinearMap.norm_id_le

/-- Submultiplicativity of the induced $\ell^p$ operator norm. -/
theorem norm_lpOp_mul_le (A B : Matrix ι ι 𝕜) : ‖lpOp p (A * B)‖ ≤ ‖lpOp p A‖ * ‖lpOp p B‖ := by
  rw [lpOp_mul]; exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Induced $\ell^p$ operator norm bound for a list product of square matrices. -/
theorem norm_lpOp_listProd_le (L : List (Matrix ι ι 𝕜)) :
    ‖lpOp p L.prod‖ ≤ (L.map fun A ↦ ‖lpOp p A‖).prod := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil]; exact norm_lpOp_one_le p
  | cons A L ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    calc ‖lpOp p (A * L.prod)‖
      _ ≤ ‖lpOp p A‖ * ‖lpOp p L.prod‖ := norm_lpOp_mul_le p A L.prod
      _ ≤ ‖lpOp p A‖ * (L.map fun B ↦ ‖lpOp p B‖).prod :=
        mul_le_mul_of_nonneg_left ih (norm_nonneg _)

/-- The $\ell^\infty$ operator norm of a matrix is bounded by any nonnegative uniform upper bound
on its row $\ell^1$-sums. -/
theorem norm_lpOp_top_le {A : Matrix ι ι 𝕜} {r : ℝ}
    (hA : ∀ i, ∑ j, ‖A i j‖ ≤ r) (hr : 0 ≤ r) : ‖lpOp ⊤ A‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x ↦ ?_
  by_cases hι : Nonempty ι
  · rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    rw [lpOp_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
    calc ‖∑ j, A i j * x.ofLp j‖
      _ ≤ ∑ j, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
      _ = ∑ j, ‖A i j‖ * ‖x.ofLp j‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑ j, ‖A i j‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
      _ = (∑ j, ‖A i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ r * ‖x‖ := mul_le_mul_of_nonneg_right (hA i) (norm_nonneg x)
  · rw [not_nonempty_iff] at hι
    have : Subsingleton (WithLp ⊤ (ι → 𝕜)) := ⟨fun u v ↦ by ext i; exact False.elim (hι.false i)⟩
    rw [Subsingleton.elim (lpOp ⊤ A x) 0, norm_zero]
    exact mul_nonneg hr (norm_nonneg x)

end General

section OperatorComplex

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]

private noncomputable def lpOpCLE :
    Matrix ι ι ℂ ≃L[ℂ] (WithLp p (ι → ℂ) →L[ℂ] WithLp p (ι → ℂ)) where
  toLinearEquiv := lpOpLinearEquiv p
  continuous_toFun := continuous_lpOp p
  continuous_invFun := continuous_lpOp_symm p

/-- Under the operator norm on `Matrix ι ι ℂ`, `lpOp p` commutes with `NormedSpace.exp`. -/
theorem lpOp_exp (A : Matrix ι ι ℂ) : lpOp p (NormedSpace.exp A) = NormedSpace.exp (lpOp p A) :=
  NormedSpace.map_exp (lpOpAlgEquiv p) (continuous_lpOp p) A

/-- A family of matrices is summable iff its image under `lpOp p` is summable. -/
theorem summable_iff_summable_lpOp {α : Type*} {f : α → Matrix ι ι ℂ} :
    Summable f ↔ Summable (fun k ↦ lpOp p (f k)) :=
  (lpOpCLE p).summable.symm

/-- A family of matrices is norm-summable iff its `lpOp p` operator norms are summable. -/
theorem summable_norm_iff_summable_norm_lpOp {α : Type*} {f : α → Matrix ι ι ℂ} :
    Summable (fun k ↦ ‖f k‖) ↔ Summable (fun k ↦ ‖lpOp p (f k)‖) := by
  have hfwd : ∀ A : Matrix ι ι ℂ, ‖lpOp p A‖ ≤ (Fintype.card ι : ℝ) * ‖A‖ := fun A ↦ by
    refine (norm_lpOp_le_sum p A).trans ?_
    calc ∑ i : ι, ∑ j : ι, ‖A i j‖
      _ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [Matrix.linfty_opNorm_def]
        simp only [← coe_nnNorm, ← NNReal.coe_sum, NNReal.coe_le_coe]
        exact Finset.le_sup (f := fun r : ι ↦ ∑ j : ι, ‖A r j‖₊) (Finset.mem_univ i)
      _ = (Fintype.card ι : ℝ) * ‖A‖ := by simp [nsmul_eq_mul]
  have hbwd : ∀ A : Matrix ι ι ℂ, ‖A‖ ≤ (Fintype.card ι : ℝ) * ‖lpOp p A‖ := fun A ↦ by
    have hentry : ∀ i j : ι, ‖A i j‖₊ ≤ ‖lpOp p A‖₊ := fun i j ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
      let eⱼ : WithLp p (ι → ℂ) := PiLp.single p j 1
      have hval : A i j = (lpOp p A eⱼ).ofLp i := by simp [eⱼ]
      rw [hval]
      calc ‖(lpOp p A eⱼ).ofLp i‖
        _ ≤ ‖lpOp p A eⱼ‖ := PiLp.norm_apply_le _ i
        _ ≤ ‖lpOp p A‖ * ‖eⱼ‖ := (lpOp p A).le_opNorm eⱼ
        _ = ‖lpOp p A‖ := by simp [eⱼ]
    rw [Matrix.linfty_opNorm_def, ← NNReal.coe_natCast, ← coe_nnNorm (lpOp p A), ← NNReal.coe_mul,
      NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    calc ∑ j : ι, ‖A i j‖₊
      _ ≤ ∑ _j : ι, ‖lpOp p A‖₊ := Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (Fintype.card ι : NNReal) * ‖lpOp p A‖₊ := by simp [nsmul_eq_mul]
  exact
    ⟨fun hf ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hfwd (f k)) (hf.mul_left _),
     fun hf ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbwd (f k)) (hf.mul_left _)⟩

/-- `lpOp p` commutes with infinite sums `tsum`. -/
theorem lpOp_tsum {α : Type*} (f : α → Matrix ι ι ℂ) :
    lpOp p (∑' k, f k) = ∑' k, lpOp p (f k) := (lpOpCLE p).map_tsum

/-- Infinite sum characterization under `lpOp p`. -/
theorem hasSum_lpOp_iff {α : Type*} {f : α → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} :
    HasSum (fun k ↦ lpOp p (f k)) (lpOp p A) ↔ HasSum f A := (lpOpCLE p).hasSum'

/-- Continuity characterization under `lpOp p`. -/
theorem continuous_iff_continuous_lpOp {X : Type*} [TopologicalSpace X] {f : X → Matrix ι ι ℂ} :
    Continuous f ↔ Continuous (fun x ↦ lpOp p (f x)) :=
  ⟨fun hf ↦ (continuous_lpOp p).comp hf, fun hf ↦ by
    have hback : Continuous fun x ↦ (lpOpLinearEquiv p).symm (lpOp p (f x)) :=
      (continuous_lpOp_symm p).comp hf
    simpa using hback⟩

/-- Derivative characterization under `lpOp p` for scalar base fields `𝕜'` embedding
into `ℂ`. -/
theorem hasDerivAt_lpOp_iff {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜' ℂ]
    {f : 𝕜' → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {t : 𝕜'} :
    HasDerivAt (fun s ↦ lpOp p (f s)) (lpOp p f') t ↔ HasDerivAt f f' t := by
  let e : Matrix ι ι ℂ →L[𝕜'] (WithLp p (ι → ℂ) →L[ℂ] WithLp p (ι → ℂ)) :=
    (lpOpCLE p).toContinuousLinearMap.restrictScalars 𝕜'
  let eInv : (WithLp p (ι → ℂ) →L[ℂ] WithLp p (ι → ℂ)) →L[𝕜'] Matrix ι ι ℂ :=
    (lpOpCLE p).symm.toContinuousLinearMap.restrictScalars 𝕜'
  constructor
  · intro hf
    have hback : HasDerivAt (fun s ↦ (lpOpCLE p).symm ((lpOpCLE p) (f s)))
        ((lpOpCLE p).symm ((lpOpCLE p) f')) t := eInv.hasFDerivAt.comp_hasDerivAt t hf
    simpa using hback
  · intro hf
    exact e.hasFDerivAt.comp_hasDerivAt t hf

end OperatorComplex

/-! ### Ordered Fourier products and Hill block-matrix calculus -/

section FourierProd

/-- The ordered product of Fourier coefficient matrices indexed by an integer tuple
`q : Fin m → ℤ`. -/
def fourierProd {n : ℕ} (J : ℤ → Matrix (Fin n) (Fin n) ℂ) {m : ℕ} (q : Fin m → ℤ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (List.ofFn fun k : Fin m ↦ J (q k)).prod

/-- Definitional unfolding of `fourierProd`. -/
theorem fourierProd_def {n : ℕ} (J : ℤ → Matrix (Fin n) (Fin n) ℂ) {m : ℕ} (q : Fin m → ℤ) :
    fourierProd J q = (List.ofFn fun k : Fin m ↦ J (q k)).prod := rfl

@[simp, grind =] theorem fourierProd_zero {n : ℕ} (J : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (q : Fin 0 → ℤ) : fourierProd J q = 1 := by simp [fourierProd_def]
@[simp, grind =] theorem fourierProd_one {n : ℕ} (J : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (q : Fin 1 → ℤ) : fourierProd J q = J (q 0) := by simp [fourierProd_def]
@[simp, grind =] theorem fourierProd_cons {n : ℕ} (J : ℤ → Matrix (Fin n) (Fin n) ℂ)
    {m : ℕ} (k : ℤ) (q : Fin m → ℤ) :
    fourierProd J (Fin.cons k q) = J k * fourierProd J q := by
  simp [fourierProd_def, List.ofFn_succ]
@[simp, grind =] theorem fourierProd_snoc {n : ℕ} (J : ℤ → Matrix (Fin n) (Fin n) ℂ)
    {m : ℕ} (q : Fin m → ℤ) (k : ℤ) :
    fourierProd J (Fin.snoc q k) = fourierProd J q * J k := by
  rw [fourierProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton]
  simp [fourierProd_def]

/-- Splitting an ordered Fourier product at its leading factor. -/
theorem fourierProd_succ {n : ℕ} (J : ℤ → Matrix (Fin n) (Fin n) ℂ)
    {m : ℕ} (q : Fin (m + 1) → ℤ) :
    fourierProd J q = J (q 0) * fourierProd J (Fin.tail q) := by
  simpa [Fin.cons_self_tail] using fourierProd_cons J (q 0) (Fin.tail q)

/-- Operator norm bound for an ordered Fourier product in terms of the norms of its factors. -/
theorem norm_lpOp_fourierProd_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : ℤ → Matrix (Fin n) (Fin n) ℂ) {m : ℕ} (q : Fin m → ℤ) :
    ‖lpOp p (fourierProd J q)‖ ≤ ∏ k : Fin m, ‖lpOp p (J (q k))‖ := by
  rw [fourierProd_def]
  refine (norm_lpOp_listProd_le p _).trans_eq ?_
  rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl

end FourierProd

section BlockMatrices

/-- Finite frequency-block index set `{-N, ..., N}` of cardinality `2 * N + 1`. -/
abbrev BlockIdx (N : ℕ) := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Extract the `(j, k)`-th `n × n` block from a `(2N + 1) × (2N + 1)` block matrix. -/
def blockEntry {N n : ℕ} (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ)
    (j k : BlockIdx N) : Matrix (Fin n) (Fin n) ℂ := fun r s ↦ M (j, r) (k, s)

/-- Assemble a `(2N + 1) × (2N + 1)` block matrix from its `n × n` blocks. -/
def ofBlocks {N n : ℕ} (B : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ := fun a b ↦ B a.1 b.1 a.2 b.2

/-- Extract the `j`-th `n × n` block from a vertically stacked column of `2N + 1` blocks. -/
def colBlockEntry {N n : ℕ} (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    Matrix (Fin n) (Fin n) ℂ := fun r s ↦ Q (j, r) s

/-- Assemble a vertically stacked column of `2N + 1` blocks from its `n × n` blocks. -/
def ofColBlocks {N n : ℕ} (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (BlockIdx N × Fin n) (Fin n) ℂ := fun a s ↦ B a.1 a.2 s

/-- Extract the `j`-th `n × n` block from a horizontally stacked row of `2N + 1` blocks. -/
def rowBlockEntry {N n : ℕ} (C : Matrix (Fin n) (BlockIdx N × Fin n) ℂ) (j : BlockIdx N) :
    Matrix (Fin n) (Fin n) ℂ := fun r s ↦ C r (j, s)

/-- Assemble a horizontally stacked row of `2N + 1` blocks from its `n × n` blocks. -/
def ofRowBlocks {N n : ℕ} (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (BlockIdx N × Fin n) ℂ := fun r b ↦ B b.1 r b.2

/-- Block-diagonal matrix with scalar multiple `d j • 1` in the `(j, j)` block. -/
def blockDiag {N n : ℕ} (d : BlockIdx N → ℂ) :
    Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ := Matrix.diagonal fun a ↦ d a.1

/-! #### `blockEntry` and `ofBlocks` API -/

/-- Definitional unfolding of `blockEntry`. -/
theorem blockEntry_def {N n : ℕ} (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ)
    (j k : BlockIdx N) : blockEntry M j k = fun r s ↦ M (j, r) (k, s) := rfl
@[simp, grind =] theorem blockEntry_apply {N n : ℕ}
    (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) (j k : BlockIdx N) (r s : Fin n) :
    blockEntry M j k r s = M (j, r) (k, s) := rfl
/-- Definitional unfolding of `ofBlocks`. -/
theorem ofBlocks_def {N n : ℕ} (B : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofBlocks B = fun a b ↦ B a.1 b.1 a.2 b.2 := rfl
@[simp, grind =] theorem ofBlocks_apply {N n : ℕ}
    (B : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) (a b : BlockIdx N × Fin n) :
    ofBlocks B a b = B a.1 b.1 a.2 b.2 := rfl
@[simp, grind =] theorem blockEntry_ofBlocks {N n : ℕ}
    (B : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) (j k : BlockIdx N) :
    blockEntry (ofBlocks B) j k = B j k := rfl
@[simp, grind =] theorem ofBlocks_blockEntry {N n : ℕ}
    (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) :
    ofBlocks (blockEntry M) = M := rfl

/-- Extensionality for `(2N + 1) × (2N + 1)` block matrices via their `blockEntry` blocks. -/
theorem blockEntry_ext {N n : ℕ} {M₁ M₂ : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ}
    (h : ∀ j k, blockEntry M₁ j k = blockEntry M₂ j k) : M₁ = M₂ := by
  ext ⟨j, r⟩ ⟨k, s⟩; exact congr_fun (congr_fun (h j k) r) s
/-- Extensionality equivalence for `blockEntry`. -/
theorem blockEntry_ext_iff {N n : ℕ}
    {M₁ M₂ : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ} :
    M₁ = M₂ ↔ ∀ j k, blockEntry M₁ j k = blockEntry M₂ j k :=
  ⟨fun h _ _ ↦ h ▸ rfl, blockEntry_ext⟩
/-- Injectivity of `ofBlocks`. -/
theorem ofBlocks_injective {N n : ℕ} : Function.Injective (ofBlocks (N := N) (n := n)) := by
  intro B₁ B₂ h; ext j k r s
  exact congr_fun (congr_fun (congr_arg (fun M ↦ blockEntry M j k) h) r) s

@[simp, grind =] theorem blockEntry_zero {N n : ℕ} (j k : BlockIdx N) :
    blockEntry (0 : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) j k = 0 := rfl
@[simp, grind =] theorem blockEntry_one {N n : ℕ} (j k : BlockIdx N) :
    blockEntry (1 : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) j k =
      if j = k then 1 else 0 := by
  ext r s; by_cases hjk : j = k <;> simp [hjk, Matrix.one_apply]
@[simp, grind =] theorem blockEntry_add {N n : ℕ}
    (M₁ M₂ : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) (j k : BlockIdx N) :
    blockEntry (M₁ + M₂) j k = blockEntry M₁ j k + blockEntry M₂ j k := rfl
@[simp, grind =] theorem blockEntry_neg {N n : ℕ}
    (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) (j k : BlockIdx N) :
    blockEntry (-M) j k = -blockEntry M j k := rfl
@[simp, grind =] theorem blockEntry_sub {N n : ℕ}
    (M₁ M₂ : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) (j k : BlockIdx N) :
    blockEntry (M₁ - M₂) j k = blockEntry M₁ j k - blockEntry M₂ j k := rfl
@[simp, grind =] theorem blockEntry_smul {N n : ℕ} (c : ℂ)
    (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) (j k : BlockIdx N) :
    blockEntry (c • M) j k = c • blockEntry M j k := rfl

/-- Block multiplication formula for `blockEntry`. -/
theorem blockEntry_mul {N n : ℕ}
    (M₁ M₂ : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) (j k : BlockIdx N) :
    blockEntry (M₁ * M₂) j k = ∑ l : BlockIdx N, blockEntry M₁ j l * blockEntry M₂ l k := by
  ext r s; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

@[simp, grind =] theorem ofBlocks_zero {N n : ℕ} :
    ofBlocks (0 : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) = 0 := rfl
@[simp, grind =] theorem ofBlocks_add {N n : ℕ}
    (B₁ B₂ : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofBlocks (B₁ + B₂) = ofBlocks B₁ + ofBlocks B₂ := rfl
@[simp, grind =] theorem ofBlocks_neg {N n : ℕ}
    (B : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofBlocks (-B) = -ofBlocks B := rfl
@[simp, grind =] theorem ofBlocks_sub {N n : ℕ}
    (B₁ B₂ : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofBlocks (B₁ - B₂) = ofBlocks B₁ - ofBlocks B₂ := rfl
@[simp, grind =] theorem ofBlocks_smul {N n : ℕ} (c : ℂ)
    (B : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofBlocks (c • B) = c • ofBlocks B := rfl

/-- Block representation of the identity matrix via `ofBlocks`. -/
theorem ofBlocks_one {N n : ℕ} :
    ofBlocks (fun j k : BlockIdx N ↦ if j = k then (1 : Matrix (Fin n) (Fin n) ℂ) else 0) = 1 :=
  blockEntry_ext fun _ _ ↦ by simp
/-- Block multiplication formula for `ofBlocks`. -/
theorem ofBlocks_mul {N n : ℕ} (B₁ B₂ : BlockIdx N → BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofBlocks B₁ * ofBlocks B₂ = ofBlocks fun j k ↦ ∑ l : BlockIdx N, B₁ j l * B₂ l k :=
  blockEntry_ext fun _ _ ↦ by simp [blockEntry_mul]

/-! #### `colBlockEntry` and `ofColBlocks` API -/

/-- Definitional unfolding of `colBlockEntry`. -/
theorem colBlockEntry_def {N n : ℕ} (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ)
    (j : BlockIdx N) : colBlockEntry Q j = fun r s ↦ Q (j, r) s := rfl
@[simp, grind =] theorem colBlockEntry_apply {N n : ℕ}
    (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) (j : BlockIdx N) (r s : Fin n) :
    colBlockEntry Q j r s = Q (j, r) s := rfl
/-- Definitional unfolding of `ofColBlocks`. -/
theorem ofColBlocks_def {N n : ℕ} (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofColBlocks B = fun a s ↦ B a.1 a.2 s := rfl
@[simp, grind =] theorem ofColBlocks_apply {N n : ℕ}
    (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) (a : BlockIdx N × Fin n) (s : Fin n) :
    ofColBlocks B a s = B a.1 a.2 s := rfl
@[simp, grind =] theorem colBlockEntry_ofColBlocks {N n : ℕ}
    (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    colBlockEntry (ofColBlocks B) j = B j := rfl
@[simp, grind =] theorem ofColBlocks_colBlockEntry {N n : ℕ}
    (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) : ofColBlocks (colBlockEntry Q) = Q := rfl

/-- Extensionality for vertically stacked block matrices via `colBlockEntry`. -/
theorem colBlockEntry_ext {N n : ℕ} {Q₁ Q₂ : Matrix (BlockIdx N × Fin n) (Fin n) ℂ}
    (h : ∀ j, colBlockEntry Q₁ j = colBlockEntry Q₂ j) : Q₁ = Q₂ := by
  ext ⟨j, r⟩ s; exact congr_fun (congr_fun (h j) r) s
/-- Extensionality equivalence for `colBlockEntry`. -/
theorem colBlockEntry_ext_iff {N n : ℕ} {Q₁ Q₂ : Matrix (BlockIdx N × Fin n) (Fin n) ℂ} :
    Q₁ = Q₂ ↔ ∀ j, colBlockEntry Q₁ j = colBlockEntry Q₂ j :=
  ⟨fun h _ ↦ h ▸ rfl, colBlockEntry_ext⟩
/-- Injectivity of `ofColBlocks`. -/
theorem ofColBlocks_injective {N n : ℕ} :
    Function.Injective (ofColBlocks (N := N) (n := n)) := by
  intro B₁ B₂ h; ext j r s
  exact congr_fun (congr_fun (congr_arg (fun Q ↦ colBlockEntry Q j) h) r) s

@[simp, grind =] theorem colBlockEntry_zero {N n : ℕ} (j : BlockIdx N) :
    colBlockEntry (0 : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) j = 0 := rfl
@[simp, grind =] theorem colBlockEntry_add {N n : ℕ}
    (Q₁ Q₂ : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    colBlockEntry (Q₁ + Q₂) j = colBlockEntry Q₁ j + colBlockEntry Q₂ j := rfl
@[simp, grind =] theorem colBlockEntry_neg {N n : ℕ}
    (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    colBlockEntry (-Q) j = -colBlockEntry Q j := rfl
@[simp, grind =] theorem colBlockEntry_sub {N n : ℕ}
    (Q₁ Q₂ : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    colBlockEntry (Q₁ - Q₂) j = colBlockEntry Q₁ j - colBlockEntry Q₂ j := rfl
@[simp, grind =] theorem colBlockEntry_smul {N n : ℕ} (c : ℂ)
    (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    colBlockEntry (c • Q) j = c • colBlockEntry Q j := rfl

@[simp, grind =] theorem ofColBlocks_zero {N n : ℕ} :
    ofColBlocks (0 : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) = 0 := rfl
@[simp, grind =] theorem ofColBlocks_add {N n : ℕ}
    (B₁ B₂ : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofColBlocks (B₁ + B₂) = ofColBlocks B₁ + ofColBlocks B₂ := rfl
@[simp, grind =] theorem ofColBlocks_neg {N n : ℕ}
    (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) : ofColBlocks (-B) = -ofColBlocks B := rfl
@[simp, grind =] theorem ofColBlocks_sub {N n : ℕ}
    (B₁ B₂ : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofColBlocks (B₁ - B₂) = ofColBlocks B₁ - ofColBlocks B₂ := rfl
@[simp, grind =] theorem ofColBlocks_smul {N n : ℕ} (c : ℂ)
    (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) : ofColBlocks (c • B) = c • ofColBlocks B := rfl

/-- Block-matrix action on a column of blocks. -/
theorem colBlockEntry_mul {N n : ℕ} (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ)
    (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    colBlockEntry (M * Q) j = ∑ k : BlockIdx N, blockEntry M j k * colBlockEntry Q k := by
  ext r s; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-! #### `rowBlockEntry` and `ofRowBlocks` API -/

/-- Definitional unfolding of `rowBlockEntry`. -/
theorem rowBlockEntry_def {N n : ℕ} (C : Matrix (Fin n) (BlockIdx N × Fin n) ℂ)
    (j : BlockIdx N) : rowBlockEntry C j = fun r s ↦ C r (j, s) := rfl
@[simp, grind =] theorem rowBlockEntry_apply {N n : ℕ}
    (C : Matrix (Fin n) (BlockIdx N × Fin n) ℂ) (j : BlockIdx N) (r s : Fin n) :
    rowBlockEntry C j r s = C r (j, s) := rfl
/-- Definitional unfolding of `ofRowBlocks`. -/
theorem ofRowBlocks_def {N n : ℕ} (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofRowBlocks B = fun r b ↦ B b.1 r b.2 := rfl
@[simp, grind =] theorem ofRowBlocks_apply {N n : ℕ}
    (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) (r : Fin n) (b : BlockIdx N × Fin n) :
    ofRowBlocks B r b = B b.1 r b.2 := rfl
@[simp, grind =] theorem rowBlockEntry_ofRowBlocks {N n : ℕ}
    (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    rowBlockEntry (ofRowBlocks B) j = B j := rfl
@[simp, grind =] theorem ofRowBlocks_rowBlockEntry {N n : ℕ}
    (C : Matrix (Fin n) (BlockIdx N × Fin n) ℂ) : ofRowBlocks (rowBlockEntry C) = C := rfl

/-- Extensionality for horizontally stacked block matrices via `rowBlockEntry`. -/
theorem rowBlockEntry_ext {N n : ℕ} {C₁ C₂ : Matrix (Fin n) (BlockIdx N × Fin n) ℂ}
    (h : ∀ j, rowBlockEntry C₁ j = rowBlockEntry C₂ j) : C₁ = C₂ := by
  ext r ⟨j, s⟩; exact congr_fun (congr_fun (h j) r) s
/-- Extensionality equivalence for `rowBlockEntry`. -/
theorem rowBlockEntry_ext_iff {N n : ℕ} {C₁ C₂ : Matrix (Fin n) (BlockIdx N × Fin n) ℂ} :
    C₁ = C₂ ↔ ∀ j, rowBlockEntry C₁ j = rowBlockEntry C₂ j :=
  ⟨fun h _ ↦ h ▸ rfl, rowBlockEntry_ext⟩
/-- Injectivity of `ofRowBlocks`. -/
theorem ofRowBlocks_injective {N n : ℕ} :
    Function.Injective (ofRowBlocks (N := N) (n := n)) := by
  intro B₁ B₂ h; ext j r s
  exact congr_fun (congr_fun (congr_arg (fun C ↦ rowBlockEntry C j) h) r) s

@[simp, grind =] theorem rowBlockEntry_zero {N n : ℕ} (j : BlockIdx N) :
    rowBlockEntry (0 : Matrix (Fin n) (BlockIdx N × Fin n) ℂ) j = 0 := rfl
@[simp, grind =] theorem rowBlockEntry_add {N n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (BlockIdx N × Fin n) ℂ) (j : BlockIdx N) :
    rowBlockEntry (C₁ + C₂) j = rowBlockEntry C₁ j + rowBlockEntry C₂ j := rfl
@[simp, grind =] theorem rowBlockEntry_neg {N n : ℕ}
    (C : Matrix (Fin n) (BlockIdx N × Fin n) ℂ) (j : BlockIdx N) :
    rowBlockEntry (-C) j = -rowBlockEntry C j := rfl
@[simp, grind =] theorem rowBlockEntry_sub {N n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (BlockIdx N × Fin n) ℂ) (j : BlockIdx N) :
    rowBlockEntry (C₁ - C₂) j = rowBlockEntry C₁ j - rowBlockEntry C₂ j := rfl
@[simp, grind =] theorem rowBlockEntry_smul {N n : ℕ} (c : ℂ)
    (C : Matrix (Fin n) (BlockIdx N × Fin n) ℂ) (j : BlockIdx N) :
    rowBlockEntry (c • C) j = c • rowBlockEntry C j := rfl

@[simp, grind =] theorem ofRowBlocks_zero {N n : ℕ} :
    ofRowBlocks (0 : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) = 0 := rfl
@[simp, grind =] theorem ofRowBlocks_add {N n : ℕ}
    (B₁ B₂ : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofRowBlocks (B₁ + B₂) = ofRowBlocks B₁ + ofRowBlocks B₂ := rfl
@[simp, grind =] theorem ofRowBlocks_neg {N n : ℕ}
    (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) : ofRowBlocks (-B) = -ofRowBlocks B := rfl
@[simp, grind =] theorem ofRowBlocks_sub {N n : ℕ}
    (B₁ B₂ : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
    ofRowBlocks (B₁ - B₂) = ofRowBlocks B₁ - ofRowBlocks B₂ := rfl
@[simp, grind =] theorem ofRowBlocks_smul {N n : ℕ} (c : ℂ)
    (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) : ofRowBlocks (c • B) = c • ofRowBlocks B := rfl

/-- Right block-matrix action on a row of blocks. -/
theorem rowBlockEntry_mul {N n : ℕ} (C : Matrix (Fin n) (BlockIdx N × Fin n) ℂ)
    (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) (k : BlockIdx N) :
    rowBlockEntry (C * M) k = ∑ j : BlockIdx N, rowBlockEntry C j * blockEntry M j k := by
  ext r s; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Contraction of a horizontal row of blocks with a vertical column of blocks. -/
theorem rowBlockEntry_mul_colBlocks {N n : ℕ} (C : Matrix (Fin n) (BlockIdx N × Fin n) ℂ)
    (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) :
    C * Q = ∑ k : BlockIdx N, rowBlockEntry C k * colBlockEntry Q k := by
  ext r s; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-! #### `blockDiag` and exponential block formulas -/

/-- Definitional unfolding of `blockDiag`. -/
theorem blockDiag_def {N n : ℕ} (d : BlockIdx N → ℂ) :
    blockDiag (n := n) d = Matrix.diagonal fun a ↦ d a.1 := rfl
/-- Entrywise evaluation of `blockDiag`. -/
theorem blockDiag_apply {N n : ℕ} (d : BlockIdx N → ℂ) (a b : BlockIdx N × Fin n) :
    blockDiag d a b = if a = b then d a.1 else 0 := Matrix.diagonal_apply _ _ _
@[simp, grind =] theorem blockDiag_apply_eq {N n : ℕ} (d : BlockIdx N → ℂ)
    (a : BlockIdx N × Fin n) : blockDiag d a a = d a.1 := Matrix.diagonal_apply_eq _ _
@[simp, grind =] theorem blockDiag_apply_ne {N n : ℕ} (d : BlockIdx N → ℂ)
    {a b : BlockIdx N × Fin n} (h : a ≠ b) : blockDiag d a b = 0 := Matrix.diagonal_apply_ne _ h
@[simp, grind =] theorem blockEntry_blockDiag {N n : ℕ} (d : BlockIdx N → ℂ) (j k : BlockIdx N) :
    blockEntry (blockDiag (n := n) d) j k = if j = k then d j • 1 else 0 := by
  ext r s
  by_cases hjk : j = k
  · subst hjk; by_cases hrs : r = s <;> simp [hrs, blockDiag_def]
  · simp [hjk, blockDiag_def]

@[simp, grind =] theorem blockDiag_zero {N n : ℕ} :
    blockDiag (n := n) (0 : BlockIdx N → ℂ) = 0 := by
  ext a b; by_cases h : a = b <;> simp [h]
@[simp, grind =] theorem blockDiag_one {N n : ℕ} :
    blockDiag (n := n) (1 : BlockIdx N → ℂ) = 1 := Matrix.diagonal_one
@[simp, grind =] theorem blockDiag_add {N n : ℕ} (d₁ d₂ : BlockIdx N → ℂ) :
    blockDiag (n := n) (d₁ + d₂) = blockDiag d₁ + blockDiag d₂ := by
  ext a b; by_cases h : a = b <;> simp [h]
@[simp, grind =] theorem blockDiag_neg {N n : ℕ} (d : BlockIdx N → ℂ) :
    blockDiag (n := n) (-d) = -blockDiag d := by
  ext a b; by_cases h : a = b <;> simp [h]
@[simp, grind =] theorem blockDiag_sub {N n : ℕ} (d₁ d₂ : BlockIdx N → ℂ) :
    blockDiag (n := n) (d₁ - d₂) = blockDiag d₁ - blockDiag d₂ := by
  ext a b; by_cases h : a = b <;> simp [h]
@[simp, grind =] theorem blockDiag_smul {N n : ℕ} (c : ℂ) (d : BlockIdx N → ℂ) :
    blockDiag (n := n) (c • d) = c • blockDiag d := Matrix.diagonal_smul c _
@[simp, grind =] theorem blockDiag_mul {N n : ℕ} (d₁ d₂ : BlockIdx N → ℂ) :
    blockDiag (n := n) (d₁ * d₂) = blockDiag d₁ * blockDiag d₂ :=
  (Matrix.diagonal_mul_diagonal _ _).symm

@[simp, grind =] theorem blockEntry_blockDiag_mul {N n : ℕ} (d : BlockIdx N → ℂ)
    (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) (j k : BlockIdx N) :
    blockEntry (blockDiag d * M) j k = d j • blockEntry M j k := by
  ext r s; simp [blockDiag_def, Matrix.diagonal_mul]
@[simp, grind =] theorem blockEntry_mul_blockDiag {N n : ℕ}
    (M : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ) (d : BlockIdx N → ℂ)
    (j k : BlockIdx N) :
    blockEntry (M * blockDiag d) j k = d k • blockEntry M j k := by
  ext r s; simp [blockDiag_def, Matrix.mul_diagonal, mul_comm]
@[simp, grind =] theorem colBlockEntry_blockDiag_mul {N n : ℕ} (d : BlockIdx N → ℂ)
    (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    colBlockEntry (blockDiag d * Q) j = d j • colBlockEntry Q j := by
  ext r s; simp [blockDiag_def, Matrix.diagonal_mul]
@[simp, grind =] theorem rowBlockEntry_mul_blockDiag {N n : ℕ}
    (C : Matrix (Fin n) (BlockIdx N × Fin n) ℂ) (d : BlockIdx N → ℂ) (j : BlockIdx N) :
    rowBlockEntry (C * blockDiag d) j = d j • rowBlockEntry C j := by
  ext r s; simp [blockDiag_def, Matrix.mul_diagonal, mul_comm]
@[simp, grind =] theorem exp_blockDiag {N n : ℕ} (d : BlockIdx N → ℂ) :
    NormedSpace.exp (blockDiag (n := n) d) = blockDiag fun j ↦ Complex.exp (d j) := by
  rw [blockDiag_def, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]; rfl

/-- Block entry of the matrix exponential of a block-diagonal matrix. -/
theorem blockEntry_exp_blockDiag {N n : ℕ} (d : BlockIdx N → ℂ) (j k : BlockIdx N) :
    blockEntry (NormedSpace.exp (blockDiag (n := n) d)) j k =
      if j = k then Complex.exp (d j) • 1 else 0 := by
  simp

/-- Action of `NormedSpace.exp (c • blockDiag d)` on a vertical column of blocks. -/
theorem colBlockEntry_exp_smul_blockDiag_mul {N n : ℕ} (c : ℂ) (d : BlockIdx N → ℂ)
    (Q : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    colBlockEntry (NormedSpace.exp (c • blockDiag (n := n) d) * Q) j =
      Complex.exp (c * d j) • colBlockEntry Q j := by
  rw [← blockDiag_smul, exp_blockDiag, colBlockEntry_blockDiag_mul]; rfl

end BlockMatrices

end Papers.arxiv_2503_21318
