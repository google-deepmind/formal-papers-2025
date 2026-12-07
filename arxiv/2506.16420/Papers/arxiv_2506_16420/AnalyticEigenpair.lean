module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2506_16420.GrassmannBlockDiag
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-!
# Real-Analytic Perturbation of Simple Eigenpairs and Real-Symmetric Eigenbases

Real-analytic perturbation theory for simple eigenvalues and normalized eigenvectors of Hermitian
and real-symmetric matrix families, Hellmann–Feynman first derivatives, and local continuity of
commuting orthogonal projectors, under standard Lean axioms (`arXiv:2506.16420v2`, Section 4).

## Main declarations

* `Real.analyticAt_sqrt`: real analyticity of `Real.sqrt` on `(0, \infty)`.
* `exists_analytic_simple_eigenpair`, `exists_analytic_simple_eigenpair_of_basis`: real-analytic
  simple eigenvalue `E(\eta)` and normalized eigenvector `v(\eta)` of a Hermitian matrix family
  `H(\eta)` with Hellmann–Feynman first derivative.
* `exists_analytic_realSymm_eigenbasis`: real-analytic orthonormal eigenbasis `\Phi(\eta)` and
  eigenvalues `\varepsilon(\eta)` of a real-symmetric matrix family with simple spectrum at `0`.
* `commute_projector_eq_diag_of_near`: local identification of a continuous idempotent projector
  commuting with `H(\eta)` with `\Phi(\eta) \mathrm{blockProj} \Phi(\eta)^T`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.1
  (lines 720–734), Section 4.2 (lines 760–766), and Appendix A.1 (lines 1023–1038).

## Formalization Notes

None.
-/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Analyticity of `Real.sqrt` and Entrywise Matrix Analyticity -/

/-- Real square root `Real.sqrt` is real-analytic at every strictly positive real number. -/
theorem Real.analyticAt_sqrt {x₀ : ℝ} (hx₀ : 0 < x₀) : AnalyticAt ℝ Real.sqrt x₀ := by
  have h1 : AnalyticAt ℝ (fun x : ℝ ↦ Real.sqrt x₀ * TauCeti.sqrtNearOne ℝ (x / x₀)) x₀ := by
    refine analyticAt_const.mul ?_
    have hdiv : AnalyticAt ℝ (fun x : ℝ ↦ x / x₀) x₀ := by
      have hid : AnalyticAt ℝ (fun x : ℝ ↦ x * x₀⁻¹) x₀ :=
        (analyticAt_id (𝕜 := ℝ)).mul analyticAt_const
      simpa only [div_eq_mul_inv] using hid
    exact (TauCeti.analyticAt_sqrtNearOne (A := ℝ)).comp_of_eq hdiv (div_self hx₀.ne')
  have heq : ∀ᶠ x in 𝓝 x₀, Real.sqrt x = Real.sqrt x₀ * TauCeti.sqrtNearOne ℝ (x / x₀) := by
    have hpos : ∀ᶠ x in 𝓝 x₀, 0 < x := eventually_gt_nhds hx₀
    have htend : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt (x / x₀)) (𝓝 x₀) (𝓝 1) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ Real.sqrt (x / x₀)) x₀ :=
        (continuousAt_id.div continuousAt_const hx₀.ne').sqrt
      simpa [div_self hx₀.ne'] using hcont.tendsto
    have hsq : ∀ᶠ x in 𝓝 x₀, Real.sqrt (x / x₀) * Real.sqrt (x / x₀) = x / x₀ := by
      filter_upwards [hpos] with x hx
      exact Real.mul_self_sqrt (div_nonneg hx.le hx₀.le)
    have hnear := TauCeti.eventually_sqrtNearOne_eq_of_tendsto (A := ℝ) htend hsq
    filter_upwards [hpos, hnear] with x hx hnx
    rw [hnx, ← Real.sqrt_mul hx₀.le, mul_div_cancel₀ _ hx₀.ne']
  exact h1.congr (heq.mono fun _ h ↦ h.symm)

private def entryCLM {m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) 𝕜 →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j

private def matrixOfCLM {m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] :
    (Fin m → Fin n → 𝕜) →L[ℝ] Matrix (Fin m) (Fin n) 𝕜 :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (m * n : ℝ)) fun f ↦ by
      change ‖Matrix.of f‖ ≤ Real.sqrt (m * n : ℝ) * ‖f‖
      rw [Matrix.frobenius_norm_def]
      have hsum : (∑ i : Fin m, ∑ j : Fin n, ‖Matrix.of f i j‖ ^ (2 : ℝ)) ≤
          ((m * n : ℝ) * ‖f‖ ^ (2 : ℝ)) := by
        have hentry : ∀ (i : Fin m) (j : Fin n),
            ‖Matrix.of f i j‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) := by
          intro i j
          have hle : ‖f i j‖ ≤ ‖f‖ := (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)
          simpa [Real.rpow_two] using
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        calc (∑ i : Fin m, ∑ j : Fin n, ‖Matrix.of f i j‖ ^ (2 : ℝ))
            ≤ ∑ _i : Fin m, ∑ _j : Fin n, ‖f‖ ^ (2 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
          _ = (m * n : ℝ) * ‖f‖ ^ (2 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hrpow : (∑ i : Fin m, ∑ j : Fin n, ‖Matrix.of f i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          ((m * n : ℝ) * ‖f‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _)
          hsum (by norm_num)
      refine hrpow.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _)]
      norm_num

private theorem analyticAt_matrix_iff {m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [NormedSpace ℝ 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin m) (Fin n) 𝕜} {x₀ : E} :
    AnalyticAt ℝ M x₀ ↔ ∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀ := by
  constructor
  · intro hM i j
    change AnalyticAt ℝ (fun x ↦ entryCLM i j (M x)) x₀
    exact AnalyticAt.comp (g := ⇑(entryCLM i j)) (f := M)
      ((entryCLM i j).analyticAt (M x₀)) hM
  · intro hE
    have hpi : AnalyticAt ℝ (fun x i j ↦ M x i j) x₀ :=
      analyticAt_pi_iff.mpr fun i ↦ analyticAt_pi_iff.mpr fun j ↦ hE i j
    change AnalyticAt ℝ (fun x ↦ matrixOfCLM (fun i j ↦ M x i j)) x₀
    exact AnalyticAt.comp (g := ⇑(matrixOfCLM (m := m) (n := n) (𝕜 := 𝕜)))
      (f := fun x i j ↦ M x i j)
      ((matrixOfCLM (m := m) (n := n) (𝕜 := 𝕜)).analyticAt (fun i j ↦ M x₀ i j)) hpi

private theorem analyticAt_finset_sum {α E F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → F} {x₀ : E} (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x₀) :
    AnalyticAt ℝ (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
          fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem analyticAt_finset_prod {α E 𝕜 : Type*} [NormedCommRing 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → 𝕜} {x₀ : E} (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x₀) :
    AnalyticAt ℝ (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
      have hprod : (fun x ↦ ∏ i ∈ insert a s, f i x) =
          fun x ↦ f a x * ∏ i ∈ s, f i x := by
        ext x; exact Finset.prod_insert ha
      rw [hprod]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem analyticAt_matrix_det {ι E 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix ι ι 𝕜} {x₀ : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀) :
    AnalyticAt ℝ (fun x ↦ (M x).det) x₀ := by
  have hdet : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, M x (σ i) i := by
    ext x
    rw [Matrix.det_apply']
  rw [hdet]
  exact analyticAt_finset_sum (Finset.univ : Finset (Equiv.Perm ι))
    (f := fun σ x ↦ ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, M x (σ i) i) fun σ _ ↦
      analyticAt_const.mul (analyticAt_finset_prod Finset.univ fun i _ ↦ hM (σ i) i)

private theorem analyticAt_matrix_adjugate_entry {ι E 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix ι ι 𝕜} {x₀ : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀) (i j : ι) :
    AnalyticAt ℝ (fun x ↦ (M x).adjugate i j) x₀ := by
  simp only [Matrix.adjugate_apply]
  refine analyticAt_matrix_det fun a b ↦ ?_
  by_cases haj : a = j
  · subst haj; simp only [Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne haj]; exact hM a b

/-! ### 2. Bordered Minor Identities and Eigenvector Reconstruction -/

private def equivNeSumUnit {m : ℕ} (k₀ : Fin m) :
    { k : Fin m // k ≠ k₀ } ⊕ Unit ≃ Fin m where
  toFun s := match s with
    | Sum.inl i => i.1
    | Sum.inr _ => k₀
  invFun k := if h : k = k₀ then Sum.inr () else Sum.inl ⟨k, h⟩
  left_inv s := by
    rcases s with i | ⟨⟩
    · simp [i.2]
    · simp
  right_inv k := by by_cases h : k = k₀ <;> simp [h]

private def minorMat {m : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin m) R) (k₀ : Fin m) :
    Matrix { k : Fin m // k ≠ k₀ } { k : Fin m // k ≠ k₀ } R :=
  M.submatrix Subtype.val Subtype.val

private theorem det_eq_minor_mul_sub {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (k₀ : Fin m) [Invertible (minorMat M k₀)] :
    M.det = (minorMat M k₀).det *
      (M k₀ k₀ - (fun j : { k : Fin m // k ≠ k₀ } ↦ M k₀ j.1) ⬝ᵥ
        (⅟(minorMat M k₀) *ᵥ fun i : { k : Fin m // k ≠ k₀ } ↦ M i.1 k₀)) := by
  let e := equivNeSumUnit k₀
  have hsub : M.submatrix e e =
      Matrix.fromBlocks (minorMat M k₀)
        (Matrix.replicateCol Unit fun i : { k : Fin m // k ≠ k₀ } ↦ M i.1 k₀)
        (Matrix.replicateRow Unit fun j : { k : Fin m // k ≠ k₀ } ↦ M k₀ j.1)
        (Matrix.of fun (_ _ : Unit) ↦ M k₀ k₀) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e M, hsub, Matrix.det_fromBlocks₁₁]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Matrix.mulVec, dotProduct]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _

private theorem mulVec_ker_vector_of_det_zero {m : ℕ} {𝕜 : Type*} [Field 𝕜]
    (M : Matrix (Fin m) (Fin m) 𝕜) (k₀ : Fin m)
    (hdet : M.det = 0) (hminor : (minorMat M k₀).det ≠ 0) :
    let N := minorMat M k₀
    let u : { k : Fin m // k ≠ k₀ } → 𝕜 := fun i ↦ M i.1 k₀
    let w : Fin m → 𝕜 := fun k ↦
      if h : k = k₀ then 1 else -((N.det)⁻¹ * (N.adjugate *ᵥ u) ⟨k, h⟩)
    M *ᵥ w = 0 := by
  intro N u w
  let _invN : Invertible N := Matrix.invertibleOfIsUnitDet N (isUnit_iff_ne_zero.mpr hminor)
  have hinv : ⅟N = (N.det)⁻¹ • N.adjugate := by
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.nonsing_inv_apply N (isUnit_iff_ne_zero.mpr hminor)]
    simp [Units.val_inv_eq_inv_val]
  ext i
  by_cases hi : i = k₀
  · subst hi
    have hdet' := det_eq_minor_mul_sub M i
    rw [hdet, hinv] at hdet'
    have hmul0 : M i i - (fun j : { k : Fin m // k ≠ i } ↦ M i j.1) ⬝ᵥ
        (((N.det)⁻¹ • N.adjugate) *ᵥ u) = 0 :=
      (mul_eq_zero.mp hdet'.symm).resolve_left hminor
    have hw_sum : (M *ᵥ w) i = M i i +
        ∑ j : { k : Fin m // k ≠ i }, M i j.1 *
          (-((N.det)⁻¹ * (N.adjugate *ᵥ u) j)) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← (equivNeSumUnit i).sum_comp, Fintype.sum_sum_type,
        Fintype.sum_unique (ι := Unit), add_comm]
      congr 1
      · simp [equivNeSumUnit, w]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [equivNeSumUnit, w, j.2, N, u, minorMat, Matrix.mulVec, dotProduct]
    rw [hw_sum]
    change M i i + ∑ j, M i j.1 * -((N.det)⁻¹ * (N.adjugate *ᵥ u) j) = 0
    rw [← hmul0]
    simp [dotProduct, Matrix.smul_mulVec, smul_eq_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  · let i' : { k : Fin m // k ≠ k₀ } := ⟨i, hi⟩
    have hN : (N *ᵥ (⅟N *ᵥ u)) i' = u i' := by
      rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
    rw [hinv, Matrix.smul_mulVec] at hN
    have hw_sum : (M *ᵥ w) i = M i k₀ +
        ∑ j : { k : Fin m // k ≠ k₀ }, N i' j * (-((N.det)⁻¹ * (N.adjugate *ᵥ u) j)) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← (equivNeSumUnit k₀).sum_comp, Fintype.sum_sum_type,
        Fintype.sum_unique (ι := Unit), add_comm]
      congr 1
      · simp [equivNeSumUnit, w]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [equivNeSumUnit, w, j.2, N, u, minorMat, i', Matrix.mulVec, dotProduct]
    rw [hw_sum]
    have hN' : ∑ j : { k : Fin m // k ≠ k₀ }, N i' j * ((N.det)⁻¹ * (N.adjugate *ᵥ u) j) =
        M i k₀ := by
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u, i'] using hN
    simp only [mul_neg, Finset.sum_neg_distrib, hN', add_neg_cancel, Pi.zero_apply]

private theorem analyticAt_ker_vector {m : ℕ} {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {B : ℝ → Matrix (Fin m) (Fin m) 𝕜} (k₀ : Fin m)
    (hB : ∀ i j, AnalyticAt ℝ (fun η ↦ B η i j) 0) (hminor0 : (minorMat (B 0) k₀).det ≠ 0) :
    AnalyticAt ℝ (fun η k ↦ if h : k = k₀ then (1 : 𝕜) else
      -((minorMat (B η) k₀).det⁻¹ *
        ((minorMat (B η) k₀).adjugate *ᵥ fun i : { k : Fin m // k ≠ k₀ } ↦ B η i.1 k₀) ⟨k, h⟩))
      0 := by
  have hminor_ana : AnalyticAt ℝ (fun η ↦ (minorMat (B η) k₀).det) 0 :=
    analyticAt_matrix_det fun i j ↦ hB i.1 j.1
  have hminor_inv_ana : AnalyticAt ℝ (fun η ↦ (minorMat (B η) k₀).det⁻¹) 0 :=
    hminor_ana.inv hminor0
  refine analyticAt_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k = k₀
  · simp only [hk, ↓reduceDIte]; exact analyticAt_const
  · simp only [hk, ↓reduceDIte, Matrix.mulVec, dotProduct]
    have hsum : AnalyticAt ℝ (fun η ↦ ∑ j : { k : Fin m // k ≠ k₀ },
        (minorMat (B η) k₀).adjugate ⟨k, hk⟩ j * B η j.1 k₀) 0 :=
      analyticAt_finset_sum (Finset.univ : Finset { k : Fin m // k ≠ k₀ })
        (f := fun j η ↦ (minorMat (B η) k₀).adjugate ⟨k, hk⟩ j * B η j.1 k₀) fun j _ ↦
          (analyticAt_matrix_adjugate_entry
            (M := fun η ↦ minorMat (B η) k₀) (fun a b ↦ hB a.1 b.1) ⟨k, hk⟩ j).fun_mul
            (hB j.1 k₀)
    exact (hminor_inv_ana.fun_mul hsum).neg

/-! ### 3. Hellmann–Feynman First Derivative Identity -/

private theorem hasDerivAt_matrix_iff {m : ℕ} {𝕜 : Type*}
    [AddCommGroup 𝕜] [Module ℝ 𝕜] [TopologicalSpace 𝕜] [ContinuousSMul ℝ 𝕜]
    {H : ℝ → Matrix (Fin m) (Fin m) 𝕜} {H' : Matrix (Fin m) (Fin m) 𝕜} {x : ℝ} :
    HasDerivAt H H' x ↔ ∀ i j : Fin m, HasDerivAt (fun η ↦ H η i j) (H' i j) x := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  have step₁ : ((fun p : ℝ × ℝ ↦ H p.1 - H p.2 - (p.1 - p.2) • H') =o[ℝ; 𝓝 x ×ˢ pure x]
        fun p ↦ p.1 - p.2) ↔
      ∀ i : Fin m, (fun p : ℝ × ℝ ↦ H p.1 i - H p.2 i - (p.1 - p.2) • H' i)
        =o[ℝ; 𝓝 x ×ˢ pure x] fun p ↦ p.1 - p.2 :=
    Asymptotics.isLittleOTVS_pi (E := fun _ : Fin m ↦ Fin m → 𝕜)
  have step₂ : ∀ i : Fin m,
      ((fun p : ℝ × ℝ ↦ H p.1 i - H p.2 i - (p.1 - p.2) • H' i) =o[ℝ; 𝓝 x ×ˢ pure x]
          fun p ↦ p.1 - p.2) ↔
        ∀ j : Fin m, (fun p : ℝ × ℝ ↦ H p.1 i j - H p.2 i j - (p.1 - p.2) • H' i j)
          =o[ℝ; 𝓝 x ×ˢ pure x] fun p ↦ p.1 - p.2 := fun i ↦
    Asymptotics.isLittleOTVS_pi (E := fun _ : Fin m ↦ 𝕜)
  exact step₁.trans (forall_congr' step₂)

private theorem toEuclideanLin_mul_apply {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_apply {m : ℕ} (x : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℂ) x = x := by
  ext i
  change ((1 : Matrix (Fin m) (Fin m) ℂ) *ᵥ x.ofLp) i = x.ofLp i
  rw [Matrix.one_mulVec]

private theorem hasDerivAt_mul_const_left_right {m : ℕ} {𝕜 : Type*}
    [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] (L : Matrix (Fin m) (Fin m) 𝕜)
    {H : ℝ → Matrix (Fin m) (Fin m) 𝕜} {H' : Matrix (Fin m) (Fin m) 𝕜}
    (hH : HasDerivAt H H' 0) (R : Matrix (Fin m) (Fin m) 𝕜) :
    HasDerivAt (fun η ↦ L * H η * R) (L * H' * R) 0 := by
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  have hH_ij : ∀ a b : Fin m, HasDerivAt (fun η ↦ H η a b) (H' a b) 0 :=
    hasDerivAt_matrix_iff.mp hH
  have hexpand : ∀ M : Matrix (Fin m) (Fin m) 𝕜,
      (L * M * R) i j = ∑ a : Fin m, ∑ b : Fin m, L i a * (M a b * R b j) := by
    intro M
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
  have hsum : HasDerivAt (fun η ↦ ∑ a : Fin m, ∑ b : Fin m, L i a * (H η a b * R b j))
      (∑ a : Fin m, ∑ b : Fin m, L i a * (H' a b * R b j)) 0 :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      ((hH_ij a b).mul_const (R b j)).const_mul (L i a)
  simpa only [hexpand] using hsum

private theorem hasDerivAt_eigenvalue_of_eigenvector {m : ℕ}
    {H : ℝ → Matrix (Fin m) (Fin m) ℂ} {H' : Matrix (Fin m) (Fin m) ℂ}
    (hH_deriv : HasDerivAt H H' 0) (hH_herm : ∀ η, (H η).IsHermitian)
    {E : ℝ → ℝ}
    {v : ℝ → EuclideanSpace ℂ (Fin m)} (hv_diff : DifferentiableAt ℝ v 0)
    (hv_norm : ∀ᶠ η in 𝓝 (0 : ℝ), ‖v η‖ = 1)
    (hv_eig : ∀ᶠ η in 𝓝 (0 : ℝ), Matrix.toEuclideanLin (H η) (v η) = (E η : ℂ) • v η) :
    HasDerivAt E (⟪v 0, Matrix.toEuclideanLin H' (v 0)⟫_ℂ).re 0 := by
  let fromEuc : EuclideanSpace ℂ (Fin m) →L[ℝ] (Fin m → ℂ) :=
    ((EuclideanSpace.equiv (Fin m) ℂ).toContinuousLinearMap).restrictScalars ℝ
  let toEuc : (Fin m → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
    ((EuclideanSpace.equiv (Fin m) ℂ).symm.toContinuousLinearMap).restrictScalars ℝ
  let innerBilin : EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ LinearMap.toContinuousLinearMap
          { toFun := fun y ↦ ⟪x, y⟫_ℂ
            map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
            map_smul' := fun r y ↦ by
              rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r y, inner_smul_right]; rfl }
        map_add' := fun x₁ x₂ ↦ by ext y; simp [inner_add_left]
        map_smul' := fun r x ↦ by
          ext y
          change ⟪r • x, y⟫_ℂ = r • ⟪x, y⟫_ℂ
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r x, inner_smul_left]
          simp [Complex.real_smul] }
  have hH_ij : ∀ i j : Fin m, HasDerivAt (fun η ↦ H η i j) (H' i j) 0 :=
    hasDerivAt_matrix_iff.mp hH_deriv
  have hv_j : ∀ j : Fin m, HasDerivAt (fun η ↦ (v η).ofLp j) ((deriv v 0).ofLp j) 0 := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp fromEuc).hasFDerivAt.comp_hasDerivAt 0
      hv_diff.hasDerivAt
  have hHv_fn := (hasDerivAt_pi (φ := fun η ↦ H η *ᵥ (v η).ofLp)
    (φ' := H' *ᵥ (v 0).ofLp + H 0 *ᵥ (deriv v 0).ofLp) (x := (0 : ℝ))).mpr fun i ↦ by
      have hsum : HasDerivAt (fun η ↦ ∑ j : Fin m, H η i j * (v η).ofLp j)
          (∑ j : Fin m, (H' i j * (v 0).ofLp j + H 0 i j * (deriv v 0).ofLp j)) 0 :=
        HasDerivAt.fun_sum fun j _ ↦ (hH_ij i j).fun_mul (hv_j j)
      simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using hsum
  have hHv := toEuc.hasFDerivAt.comp_hasDerivAt 0 hHv_fn
  have hHv_fun : (⇑toEuc ∘ fun η ↦ H η *ᵥ (v η).ofLp) =
      fun η ↦ Matrix.toEuclideanLin (H η) (v η) := by
    ext η i; rfl
  have hHv_val : toEuc (H' *ᵥ (v 0).ofLp + H 0 *ᵥ (deriv v 0).ofLp) =
      Matrix.toEuclideanLin H' (v 0) + Matrix.toEuclideanLin (H 0) (deriv v 0) := by
    ext i; rfl
  rw [hHv_fun, hHv_val] at hHv
  have hinner_const : HasDerivAt (fun η ↦ (⟪v η, v η⟫_ℂ : ℂ)) 0 0 := by
    have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ⟪v η, v η⟫_ℂ = (1 : ℂ) := by
      filter_upwards [hv_norm] with η hη
      rw [inner_self_eq_norm_sq_to_K, hη]
      norm_num
    exact (hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq hev
  have hinner_v : HasDerivAt (fun η ↦ ⟪v η, v η⟫_ℂ)
      (⟪deriv v 0, v 0⟫_ℂ + ⟪v 0, deriv v 0⟫_ℂ) 0 := by
    have h1 : HasDerivAt (fun η ↦ innerBilin (v η)) (innerBilin (deriv v 0)) 0 :=
      innerBilin.hasFDerivAt.comp_hasDerivAt 0 hv_diff.hasDerivAt
    simpa [innerBilin] using h1.clm_apply hv_diff.hasDerivAt
  have hdv_zero : ⟪deriv v 0, v 0⟫_ℂ + ⟪v 0, deriv v 0⟫_ℂ = 0 :=
    hinner_v.unique hinner_const
  have hinner_H : HasDerivAt (fun η ↦ ⟪v η, Matrix.toEuclideanLin (H η) (v η)⟫_ℂ)
      (⟪deriv v 0, Matrix.toEuclideanLin (H 0) (v 0)⟫_ℂ +
        ⟪v 0, Matrix.toEuclideanLin H' (v 0) + Matrix.toEuclideanLin (H 0) (deriv v 0)⟫_ℂ) 0 := by
    have h1 : HasDerivAt (fun η ↦ innerBilin (v η)) (innerBilin (deriv v 0)) 0 :=
      innerBilin.hasFDerivAt.comp_hasDerivAt 0 hv_diff.hasDerivAt
    simpa [innerBilin] using h1.clm_apply hHv
  have heig0 : Matrix.toEuclideanLin (H 0) (v 0) = (E 0 : ℂ) • v 0 := hv_eig.self_of_nhds
  have hsym0 : ⟪v 0, Matrix.toEuclideanLin (H 0) (deriv v 0)⟫_ℂ =
      ⟪Matrix.toEuclideanLin (H 0) (v 0), deriv v 0⟫_ℂ :=
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (hH_herm 0)) (v 0) (deriv v 0)).symm
  have hderiv_simp : ⟪deriv v 0, Matrix.toEuclideanLin (H 0) (v 0)⟫_ℂ +
      ⟪v 0, Matrix.toEuclideanLin H' (v 0) + Matrix.toEuclideanLin (H 0) (deriv v 0)⟫_ℂ =
      ⟪v 0, Matrix.toEuclideanLin H' (v 0)⟫_ℂ := by
    rw [inner_add_right, hsym0, heig0, inner_smul_right, inner_smul_left]
    have hconj : starRingEnd ℂ (E 0 : ℂ) = (E 0 : ℂ) := Complex.conj_ofReal (E 0)
    rw [hconj]
    calc (E 0 : ℂ) * ⟪deriv v 0, v 0⟫_ℂ +
          (⟪v 0, Matrix.toEuclideanLin H' (v 0)⟫_ℂ + (E 0 : ℂ) * ⟪v 0, deriv v 0⟫_ℂ)
        = (E 0 : ℂ) * (⟪deriv v 0, v 0⟫_ℂ + ⟪v 0, deriv v 0⟫_ℂ) +
            ⟪v 0, Matrix.toEuclideanLin H' (v 0)⟫_ℂ := by ring
      _ = ⟪v 0, Matrix.toEuclideanLin H' (v 0)⟫_ℂ := by rw [hdv_zero, mul_zero, zero_add]
  rw [hderiv_simp] at hinner_H
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hinner_H
  have hevE : E =ᶠ[𝓝 (0 : ℝ)] fun η ↦
      Complex.reCLM (⟪v η, Matrix.toEuclideanLin (H η) (v η)⟫_ℂ) := by
    filter_upwards [hv_norm, hv_eig] with η hη hvη
    rw [Complex.reCLM_apply, hvη, inner_smul_right, inner_self_eq_norm_sq_to_K, hη]
    simp
  exact hre.congr_of_eventuallyEq hevE

/-! ### 4. Simple Analytic Eigenpairs for Hermitian Matrices -/

private theorem prod_sub_hasDerivAt {m : ℕ} (lam₀ : Fin m → ℝ) (k₀ : Fin m) :
    HasDerivAt (fun z : ℝ ↦ ∏ k : Fin m, (z - lam₀ k))
      (∏ k ∈ Finset.univ.erase k₀, (lam₀ k₀ - lam₀ k)) (lam₀ k₀) := by
  let P : ℝ → ℝ := fun z ↦ ∏ k ∈ Finset.univ.erase k₀, (z - lam₀ k)
  have hP : DifferentiableAt ℝ P (lam₀ k₀) := by
    have hind : ∀ s : Finset (Fin m),
        DifferentiableAt ℝ (fun z : ℝ ↦ ∏ k ∈ s, (z - lam₀ k)) (lam₀ k₀) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact differentiableAt_const (1 : ℝ)
      | insert a s ha ih =>
          have hfn : (fun z : ℝ ↦ ∏ k ∈ insert a s, (z - lam₀ k)) =
              fun z ↦ (z - lam₀ a) * ∏ k ∈ s, (z - lam₀ k) := by
            ext z; exact Finset.prod_insert ha
          rw [hfn]
          exact (differentiableAt_id.sub_const (lam₀ a)).mul ih
    exact hind (Finset.univ.erase k₀)
  have hmul : (fun z : ℝ ↦ ∏ k : Fin m, (z - lam₀ k)) = fun z ↦ (z - lam₀ k₀) * P z := by
    ext z
    exact (Finset.mul_prod_erase Finset.univ (fun k ↦ z - lam₀ k) (Finset.mem_univ k₀)).symm
  rw [hmul]
  have h1 : HasDerivAt (fun z : ℝ ↦ z - lam₀ k₀) 1 (lam₀ k₀) :=
    (hasDerivAt_id (lam₀ k₀)).sub_const (lam₀ k₀)
  have hm := h1.fun_mul hP.hasDerivAt
  simpa [P] using hm

/-- Real-analytic perturbation of a simple eigenpair `(lam₀ k₀, e_{k₀})` for a Hermitian matrix
family `H : ℝ → Matrix (Fin m) (Fin m) ℂ` diagonal at `η = 0`, together with the
Hellmann–Feynman first derivative formula. -/
theorem exists_analytic_simple_eigenpair {m : ℕ}
    (H : ℝ → Matrix (Fin m) (Fin m) ℂ) (hH_ana : AnalyticAt ℝ H 0)
    (hH_herm : ∀ η, (H η).IsHermitian) (lam₀ : Fin m → ℝ)
    (hH0 : H 0 = Matrix.diagonal (fun k ↦ (lam₀ k : ℂ))) (k₀ : Fin m)
    (hk₀ : ∀ k ≠ k₀, lam₀ k ≠ lam₀ k₀) :
    ∃ δ > 0, ∃ E : ℝ → ℝ, ∃ v : ℝ → EuclideanSpace ℂ (Fin m),
      AnalyticOnNhd ℝ E (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ v (Metric.ball 0 δ) ∧
      E 0 = lam₀ k₀ ∧ v 0 = EuclideanSpace.single k₀ 1 ∧
      (∀ η ∈ Metric.ball 0 δ,
        ‖v η‖ = 1 ∧ Matrix.toEuclideanLin (H η) (v η) = (E η : ℂ) • v η) ∧
      (∀ H' : Matrix (Fin m) (Fin m) ℂ, HasDerivAt H H' 0 →
        HasDerivAt E ((H' k₀ k₀).re) 0) := by
  let M : ℝ × ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun p ↦ (p.2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - H p.1
  let f : ℝ × ℝ → ℝ := fun p ↦ (M p).det.re
  have hM_entry : ∀ i j, AnalyticAt ℝ (fun p ↦ M p i j) (0, lam₀ k₀) := by
    intro i j
    have h1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) (0, lam₀ k₀) :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).analyticAt (0, lam₀ k₀)
    have h2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ H p.1 i j) (0, lam₀ k₀) :=
      AnalyticAt.comp_of_eq (analyticAt_matrix_iff.mp hH_ana i j)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (0, lam₀ k₀)) rfl
    by_cases hij : i = j
    · subst hij
      simpa only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] using h1.fun_sub h2
    · have hzero : AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (0, lam₀ k₀) := analyticAt_const
      simpa only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        smul_zero] using hzero.fun_sub h2
  have hf_ana : AnalyticAt ℝ f (0, lam₀ k₀) :=
    AnalyticAt.comp (f := fun p ↦ (M p).det)
      (Complex.reCLM.analyticAt (M (0, lam₀ k₀)).det) (analyticAt_matrix_det hM_entry)
  have hf_zero_line : ∀ z : ℝ, f (0, z) = ∏ k : Fin m, (z - lam₀ k) := by
    intro z
    have hM0 : M (0, z) = Matrix.diagonal (fun k ↦ ((z - lam₀ k : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [M, hH0]
      · simp [M, hH0, hij]
    simp only [f, hM0, Matrix.det_diagonal]
    have hprod : (∏ k : Fin m, ((z - lam₀ k : ℝ) : ℂ)) =
        ((∏ k : Fin m, (z - lam₀ k) : ℝ) : ℂ) := by simp
    rw [hprod, Complex.ofReal_re]
  have hf0 : f (0, lam₀ k₀) = 0 := by
    rw [hf_zero_line]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (sub_self _)
  have hderiv_ne : deriv (fun z ↦ f (0, z)) (lam₀ k₀) ≠ 0 := by
    have hfun : (fun z ↦ f (0, z)) = fun z ↦ ∏ k : Fin m, (z - lam₀ k) := funext hf_zero_line
    rw [hfun, (prod_sub_hasDerivAt lam₀ k₀).deriv, Finset.prod_ne_zero_iff]
    intro k hk
    exact sub_ne_zero.mpr (hk₀ k (Finset.mem_erase.mp hk).1).symm
  obtain ⟨E, hE_ana, hE0, hE_ev, _⟩ :=
    hf_ana.exists_analyticAt_eventually_eq_zero_iff hf0 hderiv_ne
  let B : ℝ → Matrix (Fin m) (Fin m) ℂ := fun η ↦ M (η, E η)
  have hB_entry : ∀ i j, AnalyticAt ℝ (fun η ↦ B η i j) 0 := by
    intro i j
    have hE' : AnalyticAt ℝ (fun η ↦ (E η : ℂ)) 0 :=
      AnalyticAt.comp (f := E) (Complex.ofRealCLM.analyticAt (E 0)) hE_ana
    have hH' := analyticAt_matrix_iff.mp hH_ana i j
    by_cases hij : i = j
    · subst hij
      simpa only [B, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] using hE'.fun_sub hH'
    · simpa only [B, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        smul_zero] using (analyticAt_const (v := (0 : ℂ))).fun_sub hH'
  have hminor0 : (minorMat (B 0) k₀).det ≠ 0 := by
    have hmin0 : minorMat (B 0) k₀ =
        Matrix.diagonal (fun i : { k : Fin m // k ≠ k₀ } ↦ ((lam₀ k₀ - lam₀ i.1 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [minorMat, B, M, hE0, hH0]
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp [minorMat, B, M, hE0, hH0, hval, hij]
    rw [hmin0, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hk₀ i.1 i.2).symm)
  have hminor_ana : AnalyticAt ℝ (fun η ↦ (minorMat (B η) k₀).det) 0 :=
    analyticAt_matrix_det fun i j ↦ hB_entry i.1 j.1
  let w : ℝ → Fin m → ℂ := fun η k ↦
    if h : k = k₀ then 1 else -(((minorMat (B η) k₀).det)⁻¹ *
      ((minorMat (B η) k₀).adjugate *ᵥ fun i : { k : Fin m // k ≠ k₀ } ↦ B η i.1 k₀) ⟨k, h⟩)
  have hw_ana : AnalyticAt ℝ w 0 := analyticAt_ker_vector k₀ hB_entry hminor0
  have hw0 : w 0 = Pi.single k₀ 1 := by
    ext k
    by_cases hk : k = k₀
    · simp [w, hk]
    · have hcol0 : (fun i : { k : Fin m // k ≠ k₀ } ↦ B 0 i.1 k₀) = 0 := by
        ext i; simp [B, M, hH0, i.2]
      simp [w, hk, hcol0]
  let nrmSq : ℝ → ℝ := fun η ↦ (star (w η) ⬝ᵥ w η).re
  have hnrmSq_ana : AnalyticAt ℝ nrmSq 0 := by
    have hsum : AnalyticAt ℝ (fun η ↦ ∑ k : Fin m, (star (w η k) * w η k).re) 0 :=
      analyticAt_finset_sum (Finset.univ : Finset (Fin m))
        (f := fun k η ↦ (star (w η k) * w η k).re) fun k _ ↦ by
          have hwk := (analyticAt_pi_iff.mp hw_ana) k
          have hstar : AnalyticAt ℝ (fun η ↦ star (w η k)) 0 :=
            AnalyticAt.comp (f := fun η ↦ w η k)
              (Complex.conjCLE.toContinuousLinearMap.analyticAt (w 0 k)) hwk
          exact AnalyticAt.comp (f := fun η ↦ star (w η k) * w η k)
            (Complex.reCLM.analyticAt (star (w 0 k) * w 0 k)) (hstar.fun_mul hwk)
    simpa [nrmSq, dotProduct] using hsum
  have hnrmSq0 : nrmSq 0 = 1 := by simp [nrmSq, hw0]
  have hinvNorm_ana : AnalyticAt ℝ (fun η ↦ (Real.sqrt (nrmSq η))⁻¹) 0 := by
    have hsq : AnalyticAt ℝ (fun η ↦ Real.sqrt (nrmSq η)) 0 :=
      AnalyticAt.comp (f := nrmSq)
        (Real.analyticAt_sqrt (by rw [hnrmSq0]; exact one_pos)) hnrmSq_ana
    exact hsq.inv (by simp [hnrmSq0])
  let toEuc : (Fin m → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
    ((EuclideanSpace.equiv (Fin m) ℂ).symm.toContinuousLinearMap).restrictScalars ℝ
  let v : ℝ → EuclideanSpace ℂ (Fin m) := fun η ↦ (Real.sqrt (nrmSq η))⁻¹ • toEuc (w η)
  have hv_ana : AnalyticAt ℝ v 0 :=
    hinvNorm_ana.fun_smul (AnalyticAt.comp (f := w) (toEuc.analyticAt (w 0)) hw_ana)
  have hv0 : v 0 = EuclideanSpace.single k₀ 1 := by
    ext k
    simp [v, hnrmSq0, toEuc, hw0, PiLp.single_apply]
  have hnrmSq_eq : ∀ η, nrmSq η = ∑ k : Fin m, Complex.normSq (w η k) := by
    intro η
    simp only [nrmSq, dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.re_sum, Complex.normSq_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hnrmSq_pos : ∀ η, 1 ≤ nrmSq η := by
    intro η
    have hnonneg : ∀ k : Fin m, 0 ≤ Complex.normSq (w η k) := fun k ↦ Complex.normSq_nonneg _
    rw [hnrmSq_eq η]
    calc (1 : ℝ) = Complex.normSq (w η k₀) := by simp [w]
      _ ≤ ∑ k : Fin m, Complex.normSq (w η k) :=
          Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ k₀)
  have hv_norm : ∀ η, ‖v η‖ = 1 := by
    intro η
    have hpos : 0 < nrmSq η := lt_of_lt_of_le one_pos (hnrmSq_pos η)
    have htoEuc : ‖toEuc (w η)‖ = Real.sqrt (nrmSq η) := by
      have hsq : ‖toEuc (w η)‖ ^ 2 = nrmSq η := by
        rw [EuclideanSpace.norm_sq_eq, hnrmSq_eq η]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change ‖w η k‖ ^ 2 = Complex.normSq (w η k)
        exact Complex.sq_norm (w η k) ▸ rfl
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), htoEuc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)]
  have hminor_ne_ev : ∀ᶠ η in 𝓝 (0 : ℝ), (minorMat (B η) k₀).det ≠ 0 :=
    hminor_ana.continuousAt.eventually_ne hminor0
  obtain ⟨δE, hδE, hE_ball⟩ := hE_ana.exists_ball_analyticOnNhd
  obtain ⟨δv, hδv, hv_ball⟩ := hv_ana.exists_ball_analyticOnNhd
  obtain ⟨δev, hδev, hev_ball⟩ := Metric.mem_nhds_iff.mp (hE_ev.and hminor_ne_ev)
  let δ := min δE (min δv δev)
  have hδ : 0 < δ := lt_min hδE (lt_min hδv hδev)
  have hEig_ball : ∀ η ∈ Metric.ball 0 δ,
      ‖v η‖ = 1 ∧ Matrix.toEuclideanLin (H η) (v η) = (E η : ℂ) • v η := by
    intro η hη
    refine ⟨hv_norm η, ?_⟩
    have hη' : η ∈ Metric.ball 0 δev :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hη
    obtain ⟨hf_eta, hmin_eta⟩ := hev_ball hη'
    have hBherm : (B η).IsHermitian := by
      have h1 : ((E η : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          RCLike.star_def, Complex.conj_ofReal]
      exact h1.sub (hH_herm η)
    have him : (B η).det.im = 0 := Complex.conj_eq_iff_im.mp (by
      rw [← Complex.star_def, ← Matrix.det_conjTranspose, hBherm.eq])
    have hdet0 : (B η).det = 0 := Complex.ext hf_eta him
    have hw_ker : B η *ᵥ w η = 0 := mulVec_ker_vector_of_det_zero (B η) k₀ hdet0 hmin_eta
    have hHw : H η *ᵥ w η = (E η : ℂ) • w η := by
      have hsub : (E η : ℂ) • w η - H η *ᵥ w η = 0 := by
        simpa [B, M, Matrix.sub_mulVec, Matrix.smul_mulVec] using hw_ker
      exact (sub_eq_zero.mp hsub).symm
    ext k
    have hwk := congrFun hHw k
    change (H η *ᵥ (v η).ofLp) k = ((E η : ℂ) • (v η).ofLp) k
    have hv_lp : (v η).ofLp = ((Real.sqrt (nrmSq η))⁻¹ : ℂ) • w η := by
      ext j
      dsimp [v, toEuc]
      rw [Complex.ofReal_inv]
      rfl
    rw [hv_lp, Matrix.mulVec_smul, Pi.smul_apply, hwk]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨δ, hδ, E, v, hE_ball.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hv_ball.mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))),
    hE0, hv0, hEig_ball, ?_⟩
  intro H' hH'
  have hv_diff : DifferentiableAt ℝ v 0 := hv_ana.differentiableAt
  have hv_ev_norm : ∀ᶠ η in 𝓝 (0 : ℝ), ‖v η‖ = 1 := Filter.Eventually.of_forall hv_norm
  have hv_ev_eig : ∀ᶠ η in 𝓝 (0 : ℝ),
      Matrix.toEuclideanLin (H η) (v η) = (E η : ℂ) • v η :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun η hη ↦ (hEig_ball η hη).2
  have hHF := hasDerivAt_eigenvalue_of_eigenvector hH' hH_herm hv_diff hv_ev_norm hv_ev_eig
  have hinner0 : (⟪v 0, Matrix.toEuclideanLin H' (v 0)⟫_ℂ).re = (H' k₀ k₀).re := by
    rw [hv0, EuclideanSpace.inner_single_left, map_one, one_mul]
    change ((H' *ᵥ (EuclideanSpace.single k₀ (1 : ℂ)).ofLp) k₀).re = (H' k₀ k₀).re
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro j _ hj; simp [hj]
    · exact fun h ↦ False.elim (h (Finset.mem_univ k₀))
  rwa [hinner0] at hHF

/-- Unitary-basis version of `exists_analytic_simple_eigenpair`: if `U₀` is unitary and
diagonalizes `H 0` with simple eigenvalue `lam₀ k₀`, there exists a real-analytic eigenpair
`(E, v)` near `0` with `v 0` equal to the `k₀`-th column of `U₀` and Hellmann–Feynman derivative
`((v 0)^* H' (v 0)).re`. -/
theorem exists_analytic_simple_eigenpair_of_basis {m : ℕ}
    (H : ℝ → Matrix (Fin m) (Fin m) ℂ) (hH_ana : AnalyticAt ℝ H 0)
    (hH_herm : ∀ η, (H η).IsHermitian)
    (U₀ : Matrix (Fin m) (Fin m) ℂ) (hU₀ : star U₀ * U₀ = 1)
    (lam₀ : Fin m → ℝ)
    (hH0 : star U₀ * H 0 * U₀ = Matrix.diagonal (fun k ↦ (lam₀ k : ℂ)))
    (k₀ : Fin m) (hk₀ : ∀ k ≠ k₀, lam₀ k ≠ lam₀ k₀) :
    ∃ δ > 0, ∃ E : ℝ → ℝ, ∃ v : ℝ → EuclideanSpace ℂ (Fin m),
      AnalyticOnNhd ℝ E (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ v (Metric.ball 0 δ) ∧
      E 0 = lam₀ k₀ ∧ v 0 = WithLp.toLp 2 (fun i ↦ U₀ i k₀) ∧
      (∀ η ∈ Metric.ball 0 δ,
        ‖v η‖ = 1 ∧ Matrix.toEuclideanLin (H η) (v η) = (E η : ℂ) • v η) ∧
      (∀ H' : Matrix (Fin m) (Fin m) ℂ, HasDerivAt H H' 0 →
        HasDerivAt E (star (v 0).ofLp ⬝ᵥ (H' *ᵥ (v 0).ofLp)).re 0) := by
  let conjCLM : Matrix (Fin m) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ star U₀ * M * U₀
        map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r A ↦ by simp }
  let Hconj : ℝ → Matrix (Fin m) (Fin m) ℂ := fun η ↦ star U₀ * H η * U₀
  have hHconj_ana : AnalyticAt ℝ Hconj 0 :=
    AnalyticAt.comp (f := H) (conjCLM.analyticAt (H 0)) hH_ana
  have hHconj_herm : ∀ η, (Hconj η).IsHermitian := fun η ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose U₀, Matrix.conjTranspose_conjTranspose, (hH_herm η).eq,
      ← Matrix.star_eq_conjTranspose U₀, ← Matrix.mul_assoc]
  obtain ⟨δ, hδ, E, vconj, hE_ana, hvconj_ana, hE0, hvconj0, hEig, hDeriv⟩ :=
    exists_analytic_simple_eigenpair Hconj hHconj_ana hHconj_herm lam₀ hH0 k₀ hk₀
  let uLin : EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) U₀).restrictScalars ℝ
  let v : ℝ → EuclideanSpace ℂ (Fin m) := fun η ↦ Matrix.toEuclideanLin U₀ (vconj η)
  have hv_ana : AnalyticOnNhd ℝ v (Metric.ball 0 δ) := fun η hη ↦
    AnalyticAt.comp (f := vconj) (uLin.analyticAt (vconj η)) (hvconj_ana η hη)
  have hv0 : v 0 = WithLp.toLp 2 (fun i ↦ U₀ i k₀) := by
    ext i
    change (U₀ *ᵥ (vconj 0).ofLp) i = U₀ i k₀
    rw [hvconj0]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro j _ hj; simp [hj]
    · exact fun h ↦ False.elim (h (Finset.mem_univ k₀))
  have hU₀_mul : U₀ * star U₀ = 1 := mul_eq_one_comm.mp hU₀
  have hv_norm : ∀ x : EuclideanSpace ℂ (Fin m),
      ‖Matrix.toEuclideanLin U₀ x‖ = ‖x‖ := by
    intro x
    have hsq : ‖Matrix.toEuclideanLin U₀ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      congr 1
      calc ⟪Matrix.toEuclideanLin U₀ x, Matrix.toEuclideanLin U₀ x⟫_ℂ
          = ⟪x, Matrix.toEuclideanLin (star U₀) (Matrix.toEuclideanLin U₀ x)⟫_ℂ := by
              rw [Matrix.star_eq_conjTranspose, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
              exact (LinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪x, x⟫_ℂ := by
              rw [← toEuclideanLin_mul_apply, hU₀, toEuclideanLin_one_apply]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin U₀ x), norm_nonneg x]
  refine ⟨δ, hδ, E, v, hE_ana, hv_ana, hE0, hv0, ?_, ?_⟩
  · intro η hη
    obtain ⟨hn, he⟩ := hEig η hη
    refine ⟨(hv_norm (vconj η)).trans hn, ?_⟩
    have hcomm : H η * U₀ = U₀ * Hconj η := by
      calc H η * U₀ = (U₀ * star U₀) * H η * U₀ := by rw [hU₀_mul, Matrix.one_mul]
        _ = U₀ * Hconj η := by simp only [Hconj, Matrix.mul_assoc]
    calc Matrix.toEuclideanLin (H η) (v η)
        = Matrix.toEuclideanLin (H η * U₀) (vconj η) := by
            rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin (U₀ * Hconj η) (vconj η) := by rw [hcomm]
      _ = Matrix.toEuclideanLin U₀ (Matrix.toEuclideanLin (Hconj η) (vconj η)) := by
            rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin U₀ ((E η : ℂ) • vconj η) := by rw [he]
      _ = (E η : ℂ) • v η := map_smul _ _ _
  · intro H' hH'
    have hHconj' : HasDerivAt Hconj (star U₀ * H' * U₀) 0 :=
      hasDerivAt_mul_const_left_right (star U₀) hH' U₀
    have hDE := hDeriv (star U₀ * H' * U₀) hHconj'
    have hentry : (star U₀ * H' * U₀) k₀ k₀ = star (v 0).ofLp ⬝ᵥ (H' *ᵥ (v 0).ofLp) := by
      rw [hv0]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.star_apply,
        RCLike.star_def, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rwa [← hentry]

/-! ### 5. Real-Symmetric Eigenbasis Perturbation and Commuting Projectors -/

private theorem matrix_map_ofReal_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private theorem matrix_map_ofReal_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem matrix_map_ofReal_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun k ↦ (d k : ℂ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private theorem exists_analytic_realSymm_eigenpair {Nb : ℕ}
    (H : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ) (hH_ana : AnalyticAt ℝ H 0)
    (hH_symm : ∀ η, (H η)ᵀ = H η) (ε₀ : Fin Nb → ℝ)
    (hH0 : H 0 = Matrix.diagonal ε₀) (p : Fin Nb)
    (hp : ∀ q ≠ p, ε₀ q ≠ ε₀ p) :
    ∃ δ > 0, ∃ ε : ℝ → ℝ, ∃ u : ℝ → (Fin Nb → ℝ),
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ u (Metric.ball 0 δ) ∧
      ε 0 = ε₀ p ∧ u 0 = Pi.single p 1 ∧
      (∀ η ∈ Metric.ball 0 δ, u η ⬝ᵥ u η = 1 ∧ H η *ᵥ u η = ε η • u η) ∧
      (∀ H' : Matrix (Fin Nb) (Fin Nb) ℝ, HasDerivAt H H' 0 → HasDerivAt ε (H' p p) 0) := by
  let HC : ℝ → Matrix (Fin Nb) (Fin Nb) ℂ := fun η ↦ (H η).map Complex.ofReal
  let ofRealMat : Matrix (Fin Nb) (Fin Nb) ℝ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A.map Complex.ofReal
        map_add' := fun A B ↦ by ext i j; simp
        map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
  have hHC_ana : AnalyticAt ℝ HC 0 :=
    AnalyticAt.comp (f := H) (ofRealMat.analyticAt (H 0)) hH_ana
  have hHC_herm : ∀ η, (HC η).IsHermitian := fun η ↦ by
    ext i j
    simp [HC, Matrix.conjTranspose_apply, ← congrFun (congrFun (hH_symm η) i) j]
  have hHC0 : HC 0 = Matrix.diagonal (fun k ↦ (ε₀ k : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [HC, hH0]
    · simp [HC, hH0, hij]
  obtain ⟨δ, hδ, E, v, hE_ana, _, hE0, _, hEig, hDeriv⟩ :=
    exists_analytic_simple_eigenpair HC hHC_ana hHC_herm ε₀ hHC0 p hp
  let B : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ :=
    fun η ↦ E η • (1 : Matrix (Fin Nb) (Fin Nb) ℝ) - H η
  have hB_entry : ∀ i j, AnalyticAt ℝ (fun η ↦ B η i j) 0 := by
    intro i j
    have hE_at : AnalyticAt ℝ E 0 := hE_ana 0 (Metric.mem_ball_self hδ)
    have hH_at := analyticAt_matrix_iff.mp hH_ana i j
    by_cases hij : i = j
    · subst hij
      simpa only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] using hE_at.fun_sub hH_at
    · simpa only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        smul_zero] using (analyticAt_const (v := (0 : ℝ))).fun_sub hH_at
  have hminor0 : (minorMat (B 0) p).det ≠ 0 := by
    have hmin0 : minorMat (B 0) p =
        Matrix.diagonal (fun i : { k : Fin Nb // k ≠ p } ↦ ε₀ p - ε₀ i.1) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [minorMat, B, hE0, hH0]
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp [minorMat, B, hE0, hH0, hval, hij]
    rw [hmin0, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _
    exact sub_ne_zero.mpr (hp i.1 i.2).symm
  have hminor_ana : AnalyticAt ℝ (fun η ↦ (minorMat (B η) p).det) 0 :=
    analyticAt_matrix_det fun i j ↦ hB_entry i.1 j.1
  let w : ℝ → Fin Nb → ℝ := fun η k ↦
    if h : k = p then 1 else -(((minorMat (B η) p).det)⁻¹ *
      ((minorMat (B η) p).adjugate *ᵥ fun i : { k : Fin Nb // k ≠ p } ↦ B η i.1 p) ⟨k, h⟩)
  have hw_ana : AnalyticAt ℝ w 0 := analyticAt_ker_vector p hB_entry hminor0
  have hw0 : w 0 = Pi.single p 1 := by
    ext k
    by_cases hk : k = p
    · simp [w, hk]
    · have hcol0 : (fun i : { k : Fin Nb // k ≠ p } ↦ B 0 i.1 p) = 0 := by
        ext i; simp [B, hE0, hH0, i.2]
      simp [w, hk, hcol0]
  let nrmSq : ℝ → ℝ := fun η ↦ w η ⬝ᵥ w η
  have hnrmSq_ana : AnalyticAt ℝ nrmSq 0 := by
    have hsum : AnalyticAt ℝ (fun η ↦ ∑ k : Fin Nb, w η k * w η k) 0 :=
      analyticAt_finset_sum (Finset.univ : Finset (Fin Nb))
        (f := fun k η ↦ w η k * w η k) fun k _ ↦
          ((analyticAt_pi_iff.mp hw_ana) k).fun_mul ((analyticAt_pi_iff.mp hw_ana) k)
    simpa [nrmSq, dotProduct] using hsum
  have hnrmSq0 : nrmSq 0 = 1 := by simp [nrmSq, hw0]
  have hinvNorm_ana : AnalyticAt ℝ (fun η ↦ (Real.sqrt (nrmSq η))⁻¹) 0 :=
    (AnalyticAt.comp (f := nrmSq)
      (Real.analyticAt_sqrt (by rw [hnrmSq0]; exact one_pos)) hnrmSq_ana).inv
      (by simp [hnrmSq0])
  let u : ℝ → (Fin Nb → ℝ) := fun η ↦ (Real.sqrt (nrmSq η))⁻¹ • w η
  have hu_ana : AnalyticAt ℝ u 0 := hinvNorm_ana.fun_smul hw_ana
  have hu0 : u 0 = Pi.single p 1 := by simp [u, hnrmSq0, hw0]
  have hnrmSq_pos : ∀ η, 1 ≤ nrmSq η := fun η ↦ by
    have hle : w η p * w η p ≤ ∑ k : Fin Nb, w η k * w η k :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (w η k)) (Finset.mem_univ p)
    have hp1 : w η p * w η p = 1 := by simp [w]
    simpa [nrmSq, dotProduct, hp1] using hle
  have hu_norm : ∀ η, u η ⬝ᵥ u η = 1 := fun η ↦ by
    have hpos : 0 < nrmSq η := lt_of_lt_of_le one_pos (hnrmSq_pos η)
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    change (Real.sqrt (nrmSq η))⁻¹ * ((Real.sqrt (nrmSq η))⁻¹ * nrmSq η) = 1
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨δu, hδu, hu_ball⟩ := hu_ana.exists_ball_analyticOnNhd
  obtain ⟨δmin, hδmin, hmin_ball⟩ :=
    Metric.mem_nhds_iff.mp (hminor_ana.continuousAt.eventually_ne hminor0)
  let δ' := min δ (min δu δmin)
  have hδ' : 0 < δ' := lt_min hδ (lt_min hδu hδmin)
  refine ⟨δ', hδ', E, u, hE_ana.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hu_ball.mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))),
    hE0, hu0, ?_, ?_⟩
  · intro η hη
    refine ⟨hu_norm η, ?_⟩
    have hηδ : η ∈ Metric.ball 0 δ := Metric.ball_subset_ball (min_le_left _ _) hη
    have hηmin : η ∈ Metric.ball 0 δmin :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hη
    have hmin_ne : (minorMat (B η) p).det ≠ 0 := hmin_ball hηmin
    obtain ⟨hnv, heig⟩ := hEig η hηδ
    have hsing : (Matrix.toEuclideanLin ((E η : ℂ) • 1 - HC η)) (v η) = 0 := by
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
        heig, sub_self]
    have hv_ne : v η ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hnv; exact one_ne_zero hnv.symm
    have hdetC : ((E η : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ) - HC η).det = 0 := by
      by_contra hne
      have hunit : IsUnit ((E η : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ) - HC η).det :=
        isUnit_iff_ne_zero.mpr hne
      have hinv := Matrix.nonsing_inv_mul _ hunit
      have hmul := congrArg (Matrix.toEuclideanLin ((E η : ℂ) • 1 - HC η)⁻¹) hsing
      rw [← toEuclideanLin_mul_apply, hinv, toEuclideanLin_one_apply, map_zero] at hmul
      exact hv_ne hmul
    have hBmap : (B η).map Complex.ofReal =
        (E η : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ) - HC η := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [B, HC]
      · simp [B, HC, hij]
    have hdetR : (B η).det = 0 := by
      apply Complex.ofReal_injective
      change Complex.ofRealHom (B η).det = 0
      rw [RingHom.map_det, show Complex.ofRealHom.mapMatrix (B η) =
        (B η).map Complex.ofReal from rfl, hBmap, hdetC]
    have hw_ker : B η *ᵥ w η = 0 := mulVec_ker_vector_of_det_zero (B η) p hdetR hmin_ne
    have hHw : H η *ᵥ w η = E η • w η := by
      have hsub : E η • w η - H η *ᵥ w η = 0 := by
        simpa [B, Matrix.sub_mulVec, Matrix.smul_mulVec] using hw_ker
      exact (sub_eq_zero.mp hsub).symm
    dsimp only [u]
    rw [Matrix.mulVec_smul, hHw, smul_comm]
  · intro H' hH'
    have hHC' : HasDerivAt HC (H'.map Complex.ofReal) 0 := by
      refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_matrix_iff.mp hH' i j)
    simpa using hDeriv (H'.map Complex.ofReal) hHC'

/-- Real-analytic perturbation of a complete orthonormal eigenbasis `Φ(η)` and strictly
increasing eigenvalues `ε(η)` for a real-symmetric matrix family `H(η)`. -/
theorem exists_analytic_realSymm_eigenbasis {Nb : ℕ}
    (H : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ) (hH_ana : AnalyticAt ℝ H 0)
    (hH_symm : ∀ η, (H η)ᵀ = H η)
    (Φ₀ : Matrix (Fin Nb) (Fin Nb) ℝ) (hΦ₀ : Φ₀ * Φ₀ᵀ = 1)
    (ε₀ : Fin Nb → ℝ) (hH0 : Φ₀ᵀ * H 0 * Φ₀ = Matrix.diagonal ε₀)
    (hε₀ : StrictMono ε₀) :
    ∃ δ > 0, ∃ ε : ℝ → Fin Nb → ℝ, ∃ Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ,
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      ε 0 = ε₀ ∧ Φ 0 = Φ₀ ∧
      (∀ η ∈ Metric.ball 0 δ, Φ η * (Φ η)ᵀ = 1 ∧
        (Φ η)ᵀ * H η * Φ η = Matrix.diagonal (ε η) ∧ StrictMono (ε η)) ∧
      (∀ p : Fin Nb, ∀ H' : Matrix (Fin Nb) (Fin Nb) ℝ, HasDerivAt H H' 0 →
        HasDerivAt (fun η ↦ ε η p) ((Φ₀ᵀ * H' * Φ₀) p p) 0) := by
  rcases Nat.eq_zero_or_pos Nb with rfl | hNb
  · refine ⟨1, one_pos, fun _ ↦ ε₀, fun _ ↦ Φ₀,
      fun _ _ ↦ analyticAt_const, fun _ _ ↦ analyticAt_const, rfl, rfl,
      fun _ _ ↦ ⟨hΦ₀, ?_, hε₀⟩, fun p _ _ ↦ Fin.elim0 p⟩
    ext i; exact Fin.elim0 i
  · have : Nonempty (Fin Nb) := ⟨⟨0, hNb⟩⟩
    let conjMat : Matrix (Fin Nb) (Fin Nb) ℝ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ Φ₀ᵀ * M * Φ₀
          map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun r A ↦ by simp }
    let Hconj : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ := fun η ↦ Φ₀ᵀ * H η * Φ₀
    have hHconj_ana : AnalyticAt ℝ Hconj 0 :=
      AnalyticAt.comp (f := H) (conjMat.analyticAt (H 0)) hH_ana
    have hHconj_symm : ∀ η, (Hconj η)ᵀ = Hconj η := fun η ↦ by
      simp [Hconj, Matrix.transpose_mul, hH_symm η, Matrix.mul_assoc]
    have hpair : ∀ p : Fin Nb, ∃ δp : ℝ, 0 < δp ∧ ∃ εp : ℝ → ℝ, ∃ up : ℝ → (Fin Nb → ℝ),
        AnalyticOnNhd ℝ εp (Metric.ball 0 δp) ∧ AnalyticOnNhd ℝ up (Metric.ball 0 δp) ∧
        εp 0 = ε₀ p ∧ up 0 = Pi.single p 1 ∧
        (∀ η ∈ Metric.ball 0 δp, up η ⬝ᵥ up η = 1 ∧ Hconj η *ᵥ up η = εp η • up η) ∧
        (∀ H' : Matrix (Fin Nb) (Fin Nb) ℝ, HasDerivAt Hconj H' 0 →
          HasDerivAt εp (H' p p) 0) := fun p ↦
      exists_analytic_realSymm_eigenpair Hconj hHconj_ana hHconj_symm ε₀ hH0 p
        (fun q hq ↦ hε₀.injective.ne hq)
    choose δp hδp_pos εp up hεp_ana hup_ana hεp0 hup0 hEigp hDerivp using hpair
    have hord_ev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ p q : Fin Nb, p < q → εp p η < εp q η := by
      rw [Filter.eventually_all]
      intro p
      rw [Filter.eventually_all]
      intro q
      by_cases hpq : p < q
      · have hc : ContinuousAt (fun η ↦ εp q η - εp p η) 0 :=
          ((hεp_ana q 0 (Metric.mem_ball_self (hδp_pos q))).continuousAt).sub
            ((hεp_ana p 0 (Metric.mem_ball_self (hδp_pos p))).continuousAt)
        have hpos : 0 < εp q 0 - εp p 0 := by rw [hεp0 q, hεp0 p]; exact sub_pos.mpr (hε₀ hpq)
        filter_upwards [hc.eventually (eventually_gt_nhds hpos)] with η hη _
        linarith
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hpq
    obtain ⟨δ_ord, hδ_ord, hord_ball⟩ := Metric.mem_nhds_iff.mp hord_ev
    let δ_inf : ℝ := Finset.univ.inf' Finset.univ_nonempty δp
    have hδ_inf : 0 < δ_inf := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hδp_pos p
    let δ := min δ_ord δ_inf
    have hδ : 0 < δ := lt_min hδ_ord hδ_inf
    let ε : ℝ → Fin Nb → ℝ := fun η p ↦ εp p η
    let U : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ := fun η ↦ Matrix.of fun i j ↦ up j η i
    let leftΦ₀ : Matrix (Fin Nb) (Fin Nb) ℝ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ Φ₀ * M
          map_add' := Matrix.mul_add Φ₀
          map_smul' := fun r A ↦ Matrix.mul_smul Φ₀ r A }
    let Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ := fun η ↦ Φ₀ * U η
    have hδ_sub : ∀ p : Fin Nb, Metric.ball (0 : ℝ) δ ⊆ Metric.ball 0 (δp p) := fun p ↦
      Metric.ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le δp (Finset.mem_univ p)))
    have hε_ana : AnalyticOnNhd ℝ ε (Metric.ball 0 δ) := fun η hη ↦
      analyticAt_pi_iff.mpr fun p ↦ hεp_ana p η (hδ_sub p hη)
    have hU_ana : AnalyticOnNhd ℝ U (Metric.ball 0 δ) := fun η hη ↦
      analyticAt_matrix_iff.mpr fun i j ↦
        (analyticAt_pi_iff.mp (hup_ana j η (hδ_sub j hη))) i
    have hΦ_ana : AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) := fun η hη ↦
      AnalyticAt.comp (f := U) (leftΦ₀.analyticAt (U η)) (hU_ana η hη)
    have hε0 : ε 0 = ε₀ := funext hεp0
    have hΦ0 : Φ 0 = Φ₀ := by
      have hU0 : U 0 = 1 := by
        ext i j
        simp only [U, Matrix.of_apply, hup0 j, Pi.single_apply, Matrix.one_apply]
      simp [Φ, hU0]
    refine ⟨δ, hδ, ε, Φ, hε_ana, hΦ_ana, hε0, hΦ0, ?_, ?_⟩
    · intro η hη
      have hmono : StrictMono (ε η) := fun p q hpq ↦
        hord_ball (Metric.ball_subset_ball (min_le_left _ _) hη) p q hpq
      have hdot : ∀ p q : Fin Nb, up p η ⬝ᵥ up q η = if p = q then 1 else 0 := by
        intro p q
        by_cases hpq : p = q
        · subst hpq; simp [(hEigp p η (hδ_sub p hη)).1]
        · have hne : ε η p ≠ ε η q := hmono.injective.ne hpq
          have hp_eig := (hEigp p η (hδ_sub p hη)).2
          have hq_eig := (hEigp q η (hδ_sub q hη)).2
          have h1 : ε η p * (up p η ⬝ᵥ up q η) = (Hconj η *ᵥ up p η) ⬝ᵥ up q η := by
            rw [hp_eig, smul_dotProduct, smul_eq_mul]
          have h2 : (Hconj η *ᵥ up p η) ⬝ᵥ up q η = ε η q * (up p η ⬝ᵥ up q η) := by
            calc (Hconj η *ᵥ up p η) ⬝ᵥ up q η
                = up q η ⬝ᵥ (Hconj η *ᵥ up p η) := dotProduct_comm _ _
              _ = (up q η ᵥ* Hconj η) ⬝ᵥ up p η := Matrix.dotProduct_mulVec _ _ _
              _ = ((Hconj η)ᵀ *ᵥ up q η) ⬝ᵥ up p η := by rw [← Matrix.mulVec_transpose]
              _ = (Hconj η *ᵥ up q η) ⬝ᵥ up p η := by rw [hHconj_symm η]
              _ = (ε η q • up q η) ⬝ᵥ up p η := by rw [hq_eig]
              _ = ε η q * (up p η ⬝ᵥ up q η) := by
                    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
          have hzero : (ε η p - ε η q) * (up p η ⬝ᵥ up q η) = 0 := by linarith
          simp only [hpq, ↓reduceIte]
          exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
      have hU_orth : (U η)ᵀ * U η = 1 := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
        exact hdot p q
      have hU_orth' : U η * (U η)ᵀ = 1 := mul_eq_one_comm.mp hU_orth
      have hΦ_orth : Φ η * (Φ η)ᵀ = 1 := by
        calc Φ η * (Φ η)ᵀ = (Φ₀ * U η) * ((U η)ᵀ * Φ₀ᵀ) := by simp [Φ, Matrix.transpose_mul]
          _ = Φ₀ * (U η * (U η)ᵀ) * Φ₀ᵀ := by simp only [Matrix.mul_assoc]
          _ = Φ₀ * Φ₀ᵀ := by rw [hU_orth', Matrix.mul_one]
          _ = 1 := hΦ₀
      have hΦ_diag : (Φ η)ᵀ * H η * Φ η = Matrix.diagonal (ε η) := by
        have hstep : (Φ η)ᵀ * H η * Φ η = (U η)ᵀ * Hconj η * U η := by
          simp only [Φ, Hconj, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hstep]
        ext p q
        have hmulVec : Hconj η *ᵥ up q η = ε η q • up q η := (hEigp q η (hδ_sub q hη)).2
        have hentry : ((U η)ᵀ * Hconj η * U η) p q = up p η ⬝ᵥ (Hconj η *ᵥ up q η) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
            U, Matrix.of_apply, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          ring
        rw [hentry, hmulVec, dotProduct_smul, smul_eq_mul, hdot p q]
        by_cases hpq : p = q
        · subst hpq; simp
        · simp [hpq]
      exact ⟨hΦ_orth, hΦ_diag, hmono⟩
    · intro p H' hH'
      have hHconj' : HasDerivAt Hconj (Φ₀ᵀ * H' * Φ₀) 0 :=
        hasDerivAt_mul_const_left_right Φ₀ᵀ hH' Φ₀
      exact hDerivp p (Φ₀ᵀ * H' * Φ₀) hHconj'

private theorem continuousAt_finset_sum' {α : Type*} (s : Finset α) (g : α → ℝ → ℂ)
    (hg : ∀ a ∈ s, ContinuousAt (g a) 0) :
    ContinuousAt (fun η ↦ ∑ a ∈ s, g a η) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert a s ha ih =>
      have hfn : (fun η ↦ ∑ b ∈ insert a s, g b η) = fun η ↦ g a η + ∑ b ∈ s, g b η := by
        ext η; exact Finset.sum_insert ha
      rw [hfn]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- Local identification of a continuous idempotent projector `γ(η)` commuting with `(H η).map
Complex.ofReal`: if `γ 0` equals `(Φ₀.map ofReal) * blockProj Np m hdim * (Φ₀ᵀ.map ofReal)`
where `Φ(η)` diagonalizes `H(η)` with strictly increasing eigenvalues near `0`, then
eventually `γ η = ((Φ η).map ofReal) * blockProj Np m hdim * ((Φ η)ᵀ.map ofReal)`. -/
theorem commute_projector_eq_diag_of_near {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (H : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ)
    (Φ₀ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (ε : ℝ → Fin Nb → ℝ) (Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ)
    (hΦ_cont : ContinuousAt Φ 0) (hΦ0 : Φ 0 = Φ₀)
    (hΦ_orth : ∀ᶠ η in 𝓝 0, Φ η * (Φ η)ᵀ = 1)
    (hΦ_diag : ∀ᶠ η in 𝓝 0, (Φ η)ᵀ * H η * Φ η = Matrix.diagonal (ε η))
    (hε_mono : ∀ᶠ η in 𝓝 0, StrictMono (ε η))
    (γ : ℝ → Matrix (Fin Nb) (Fin Nb) ℂ)
    (hγ_cont : ContinuousAt γ 0)
    (hγ_idem : ∀ᶠ η in 𝓝 0, γ η * γ η = γ η)
    (hγ_comm : ∀ᶠ η in 𝓝 0, (H η).map Complex.ofReal * γ η = γ η * (H η).map Complex.ofReal)
    (hγ0 : γ 0 = (Φ₀.map Complex.ofReal) * blockProj Np m hdim * (Φ₀ᵀ.map Complex.ofReal)) :
    ∀ᶠ η in 𝓝 0,
      γ η = ((Φ η).map Complex.ofReal) * blockProj Np m hdim * ((Φ η)ᵀ.map Complex.ofReal) := by
  let U : ℝ → Matrix (Fin Nb) (Fin Nb) ℂ := fun η ↦ (Φ η).map Complex.ofReal
  let UT : ℝ → Matrix (Fin Nb) (Fin Nb) ℂ := fun η ↦ ((Φ η)ᵀ).map Complex.ofReal
  let Γ : ℝ → Matrix (Fin Nb) (Fin Nb) ℂ := fun η ↦ UT η * γ η * U η
  have hΦ₀_orth : Φ₀ᵀ * Φ₀ = 1 := by
    rw [← hΦ0]
    exact mul_eq_one_comm.mp hΦ_orth.self_of_nhds
  have hU₀_orth : UT 0 * U 0 = 1 := by
    dsimp [U, UT]
    rw [hΦ0, ← matrix_map_ofReal_mul, hΦ₀_orth, matrix_map_ofReal_one]
  have hΓ0 : Γ 0 = blockProj Np m hdim := by
    calc Γ 0 = UT 0 * ((Φ₀.map Complex.ofReal) * blockProj Np m hdim *
            (Φ₀ᵀ.map Complex.ofReal)) * U 0 := by simp [Γ, hγ0]
      _ = (UT 0 * U 0) * blockProj Np m hdim * (UT 0 * U 0) := by
            simp only [U, UT, hΦ0, Matrix.mul_assoc]
      _ = blockProj Np m hdim := by rw [hU₀_orth, Matrix.one_mul, Matrix.mul_one]
  have hclose : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i : Fin Nb, ‖Γ η i i - Γ 0 i i‖ < 1 / 2 := by
    rw [Filter.eventually_all]
    intro i
    have hU_cont : ∀ j k : Fin Nb, ContinuousAt (fun η ↦ U η j k) 0 := fun j k ↦
      Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_pi.mp (continuousAt_pi.mp hΦ_cont j) k)
    have hUT_cont : ∀ j k : Fin Nb, ContinuousAt (fun η ↦ UT η j k) 0 := fun j k ↦
      Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_pi.mp (continuousAt_pi.mp hΦ_cont k) j)
    have hγ_jk : ∀ j k : Fin Nb, ContinuousAt (fun η ↦ γ η j k) 0 := fun j k ↦
      continuousAt_pi.mp (continuousAt_pi.mp hγ_cont j) k
    have hΓ_expand : ∀ η, Γ η i i = ∑ k : Fin Nb, ∑ j : Fin Nb,
        UT η i j * γ η j k * U η k i := fun η ↦ by
      simp [Γ, Matrix.mul_apply, Finset.sum_mul]
    have hΓ_ii : ContinuousAt (fun η ↦ Γ η i i) 0 := by
      simp_rw [hΓ_expand]
      refine continuousAt_finset_sum' Finset.univ
        (fun k η ↦ ∑ j : Fin Nb, UT η i j * γ η j k * U η k i) fun k _ ↦
        continuousAt_finset_sum' Finset.univ
          (fun j η ↦ UT η i j * γ η j k * U η k i) fun j _ ↦ ?_
      exact ((hUT_cont i j).mul (hγ_jk j k)).mul (hU_cont k i)
    have hball := hΓ_ii.eventually (Metric.ball_mem_nhds (Γ 0 i i) (by norm_num : (0 : ℝ) < 1 / 2))
    simpa only [Metric.mem_ball, Complex.dist_eq] using hball
  filter_upwards [hΦ_orth, hΦ_diag, hε_mono, hγ_idem, hγ_comm, hclose] with
    η hΦη hdiagη hmonoη hidemη hcommη hdistη
  have hΦη' : (Φ η)ᵀ * Φ η = 1 := mul_eq_one_comm.mp hΦη
  have hUη : U η * UT η = 1 := by
    dsimp [U, UT]
    rw [← matrix_map_ofReal_mul, hΦη, matrix_map_ofReal_one]
  have hdiagC : UT η * (H η).map Complex.ofReal * U η = Matrix.diagonal (fun k ↦ (ε η k : ℂ)) := by
    dsimp [U, UT]
    rw [← matrix_map_ofReal_mul, ← matrix_map_ofReal_mul, hdiagη, matrix_map_ofReal_diagonal]
  have hΓ_comm : Matrix.diagonal (fun k ↦ (ε η k : ℂ)) * Γ η =
      Γ η * Matrix.diagonal (fun k ↦ (ε η k : ℂ)) := by
    calc Matrix.diagonal (fun k ↦ (ε η k : ℂ)) * Γ η
        = (UT η * (H η).map Complex.ofReal * U η) * (UT η * γ η * U η) := by rw [hdiagC]
      _ = UT η * (H η).map Complex.ofReal * (U η * UT η) * γ η * U η := by
            simp only [Matrix.mul_assoc]
      _ = UT η * ((H η).map Complex.ofReal * γ η) * U η := by
            rw [hUη, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UT η * (γ η * (H η).map Complex.ofReal) * U η := by rw [hcommη]
      _ = (UT η * γ η * U η) * (UT η * (H η).map Complex.ofReal * U η) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (U η) (UT η), hUη, Matrix.one_mul]
      _ = Γ η * Matrix.diagonal (fun k ↦ (ε η k : ℂ)) := by rw [hdiagC]
  have hΓ_offdiag : ∀ i j : Fin Nb, i ≠ j → Γ η i j = 0 := by
    intro i j hij
    have he := congrFun (congrFun hΓ_comm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hne : (ε η i : ℂ) - (ε η j : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hmonoη.injective.ne hij))
    have hmul0 : ((ε η i : ℂ) - (ε η j : ℂ)) * Γ η i j = 0 := by
      calc ((ε η i : ℂ) - (ε η j : ℂ)) * Γ η i j
          = (ε η i : ℂ) * Γ η i j - Γ η i j * (ε η j : ℂ) := by ring
        _ = 0 := sub_eq_zero.mpr he
    exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hΓ_idem : Γ η * Γ η = Γ η := by
    calc Γ η * Γ η = UT η * γ η * (U η * UT η) * γ η * U η := by
          simp only [Γ, Matrix.mul_assoc]
      _ = UT η * (γ η * γ η) * U η := by
          rw [hUη, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Γ η := by rw [hidemη]
  have hΓ_diag_idem : ∀ i : Fin Nb, Γ η i i = 0 ∨ Γ η i i = 1 := by
    intro i
    have hsq := congrFun (congrFun hΓ_idem i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hsq
    · have h01 : Γ η i i * (Γ η i i - 1) = 0 := by rw [mul_sub, mul_one, hsq, sub_self]
      rcases mul_eq_zero.mp h01 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · intro k _ hki
      rw [hΓ_offdiag i k hki.symm, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  have hbp_01 : ∀ i : Fin Nb, blockProj Np m hdim i i = 0 ∨ blockProj Np m hdim i i = 1 := by
    intro i
    simp only [blockProj_def, blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (blockSumEquiv hdim).symm i with a | b
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)
  have hΓ_eq : Γ η = blockProj Np m hdim := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hnorm : ‖Γ η i i - blockProj Np m hdim i i‖ < 1 / 2 := by
        rw [← hΓ0]
        exact hdistη i
      rcases hΓ_diag_idem i with h0 | h1 <;> rcases hbp_01 i with b0 | b1
      · rw [h0, b0]
      · rw [h0, b1] at hnorm; norm_num at hnorm
      · rw [h1, b0] at hnorm; norm_num at hnorm
      · rw [h1, b1]
    · rw [hΓ_offdiag i j hij]
      have hbp_off : blockProj Np m hdim i j = 0 := by
        simp only [blockProj_def, blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
        have hne : (blockSumEquiv hdim).symm i ≠ (blockSumEquiv hdim).symm j :=
          (blockSumEquiv hdim).symm.injective.ne hij
        rcases hsi : (blockSumEquiv hdim).symm i with a | b <;>
          rcases hsj : (blockSumEquiv hdim).symm j with a' | b'
        · have ha : a ≠ a' := fun h ↦ hne (by rw [hsi, hsj, h])
          simp [Matrix.fromBlocks_apply₁₁, ha]
        · simp [Matrix.fromBlocks_apply₁₂]
        · simp [Matrix.fromBlocks_apply₂₁]
        · simp [Matrix.fromBlocks_apply₂₂]
      rw [hbp_off]
  calc γ η = (U η * UT η) * γ η * (U η * UT η) := by rw [hUη, Matrix.one_mul, Matrix.mul_one]
    _ = U η * Γ η * UT η := by simp only [Γ, Matrix.mul_assoc]
    _ = U η * blockProj Np m hdim * UT η := by rw [hΓ_eq]

end Papers.arxiv_2506_16420
