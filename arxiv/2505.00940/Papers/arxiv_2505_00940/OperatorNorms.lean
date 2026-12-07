module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2505_00940.Fantope
public import Papers.arxiv_2505_00940.UncertaintyClass
public import TauCeti.Analysis.Matrix.SampleSecondMoment

/-!
# StablePCA Minimax Objective, Spectral-Norm Duality, and Empirical Covariances

This module formalizes the StablePCA convex-concave minimax objective, spectral-norm and
trace-norm duality, empirical second-moment matrices, and projection certificate from Sections 3.1,
3.2, 4, and 5 of Wang, Liu, Lei, Bach, and Guo (`arXiv:2505.00940v3`):

1. **StablePCA minimax saddle objective**: `stablePcaMinimaxObj`.
2. **Spectral-norm and trace-norm duality**: quadratic-form and eigenvalue bounds for
   `Matrix.spectralNorm` (`abs_dotProduct_mulVec_le_spectralNorm`,
   `abs_orthogonal_conj_diag_le_spectralNorm`,
   `abs_eigenvalue_le_spectralNorm_of_isSortedEigenDecomp`), nuclear-operator Hölder duality
   (`abs_traceInner_le_spectralNorm_mul_traceNorm` using `Matrix.traceNorm`,
   `abs_traceInner_le_spectralNorm_mul_of_mem_fantope`), `maxSourceOpNorm`, and
   `abs_worstCaseExplainedVar_sub_le`.
3. **Empirical second-moment matrices and projection certificate**: `empiricalCov` defined via
   `TauCeti.sampleSecondMoment`, `empiricalSourceCov`, and `projCertificate`.

## Main declarations

- `Papers.arxiv_2505_00940.stablePcaMinimaxObj`: convex-concave saddle objective
  $f(M, \omega) = -\langle \Sigma(\omega), M \rangle$.
- `Papers.arxiv_2505_00940.abs_dotProduct_mulVec_le_spectralNorm`,
  `Papers.arxiv_2505_00940.abs_orthogonal_conj_diag_le_spectralNorm`,
  `Papers.arxiv_2505_00940.abs_eigenvalue_le_spectralNorm_of_isSortedEigenDecomp`,
  `Papers.arxiv_2505_00940.abs_traceInner_le_spectralNorm_mul_traceNorm`,
  `Papers.arxiv_2505_00940.maxSourceOpNorm`,
  `Papers.arxiv_2505_00940.abs_worstCaseExplainedVar_sub_le`: `Matrix.spectralNorm` quadratic-form
  bounds, nuclear-operator Hölder duality, and source scale bound.
- `Papers.arxiv_2505_00940.empiricalCov`, `Papers.arxiv_2505_00940.empiricalSourceCov`,
  `Papers.arxiv_2505_00940.projCertificate`: empirical second-moment matrices via
  `TauCeti.sampleSecondMoment` and data-dependent projection certificate $\tau$.

## Source correspondence

- `main.tex`:
  - Section 3.1 (empirical original and relaxed StablePCA): `empiricalCov`, `empiricalSourceCov`.
  - Section 3.2 (finite-sample minimax objective and certificate $\tau$), Section 4
    (theoretical justification): `stablePcaMinimaxObj`, `maxSourceOpNorm`, `projCertificate`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_00940

open scoped BigOperators InnerProductSpace Matrix

/-! ### Minimax Objective, Spectral-Norm Duality, Empirical Covariances, and Certificate -/

section MinimaxOpNormAndEmpirical

/-- The StablePCA convex-concave minimax saddle objective (`\label{eq: finite sample}`):
$f(M, \omega) = -\langle \Sigma(\omega), M \rangle$. -/
@[expose] noncomputable def stablePcaMinimaxObj {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) : ℝ :=
  -traceInner (weightedCov Sigma ω) M

/-- Definitional equation for `stablePcaMinimaxObj`. -/
theorem stablePcaMinimaxObj_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) :
    stablePcaMinimaxObj Sigma M ω = -traceInner (weightedCov Sigma ω) M :=
  rfl

/-- Expansion of `stablePcaMinimaxObj` as a weighted sum over sources. -/
theorem stablePcaMinimaxObj_eq_neg_sum {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) :
    stablePcaMinimaxObj Sigma M ω = -∑ l : Fin L, ω l * traceInner (Sigma l) M := by
  rw [stablePcaMinimaxObj_def, traceInner_weightedCov_left]

/-- For any `A : Matrix (Fin d) (Fin d) ℝ` and any vector `v : Fin d → ℝ`,
`|dotProduct v (A *ᵥ v)| ≤ Matrix.spectralNorm A * dotProduct v v`. -/
theorem abs_dotProduct_mulVec_le_spectralNorm_mul_dotProduct {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    |dotProduct v (A *ᵥ v)| ≤ Matrix.spectralNorm A * dotProduct v v := by
  let vE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hvE_sq : ‖vE‖ ^ 2 = dotProduct v v := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [vE, Real.norm_eq_abs, sq, dotProduct]
  have hinner : dotProduct v (A *ᵥ v) = ⟪vE, A.toEuclideanLin vE⟫_ℝ := by
    simp only [vE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change v i * (A *ᵥ v) i = (A.toEuclideanLin vE).ofLp i * v i
      have hcoord : (A.toEuclideanLin vE).ofLp i = (A *ᵥ v) i := rfl
      rw [hcoord, mul_comm]
  rw [hinner, ← Real.norm_eq_abs, ← hvE_sq]
  calc ‖⟪vE, A.toEuclideanLin vE⟫_ℝ‖
    _ ≤ ‖vE‖ * ‖A.toEuclideanLin vE‖ := norm_inner_le_norm _ _
    _ ≤ ‖vE‖ * (Matrix.spectralNorm A * ‖vE‖) :=
      mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm A vE) (norm_nonneg vE)
    _ = Matrix.spectralNorm A * ‖vE‖ ^ 2 := by ring

/-- For any vector `v : Fin d → ℝ` with `dotProduct v v ≤ 1`,
`|dotProduct v (A *ᵥ v)| ≤ Matrix.spectralNorm A`. -/
theorem abs_dotProduct_mulVec_le_spectralNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {v : Fin d → ℝ} (hv : dotProduct v v ≤ 1) :
    |dotProduct v (A *ᵥ v)| ≤ Matrix.spectralNorm A :=
  (abs_dotProduct_mulVec_le_spectralNorm_mul_dotProduct A v).trans <| by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hv (Matrix.spectralNorm_nonneg A)

/-- For any orthogonal matrix `V ∈ Matrix.orthogonalGroup (Fin d) ℝ` and column index `i : Fin d`,
the `i`-th diagonal entry of `Vᵀ * A * V` satisfies
`|(Vᵀ * A * V) i i| ≤ Matrix.spectralNorm A`. -/
theorem abs_orthogonal_conj_diag_le_spectralNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) :
    |(Vᵀ * A * V) i i| ≤ Matrix.spectralNorm A := by
  let v : Fin d → ℝ := fun k ↦ V k i
  have hVtV : Vᵀ * V = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hV
  have hv_norm : dotProduct v v ≤ 1 := by
    have hdiag := congrArg (fun M ↦ M i i) hVtV
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hdiag
    exact hdiag.le
  have hquad : (Vᵀ * A * V) i i = dotProduct v (A *ᵥ v) := by
    rw [Matrix.mul_assoc]
    rfl
  rw [hquad]
  exact abs_dotProduct_mulVec_le_spectralNorm A hv_norm

/-- Every eigenvalue `lam i` in a sorted eigendecomposition `Matrix.IsSortedEigenDecomp A lam U`
satisfies `|lam i| ≤ Matrix.spectralNorm A`. -/
theorem abs_eigenvalue_le_spectralNorm_of_isSortedEigenDecomp {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (i : Fin d) :
    |lam i| ≤ Matrix.spectralNorm A := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hdiag : (Uᵀ * A * U) i i = lam i := by
    rw [transpose_mul_mul_eq_diagonal_of_isSortedEigenDecomp heig, Matrix.diagonal_apply_eq]
  rw [← hdiag]
  exact abs_orthogonal_conj_diag_le_spectralNorm A hU i

/-- **Operator-norm / trace-norm duality for symmetric matrices**: for any
`A : Matrix (Fin d) (Fin d) ℝ` and any symmetric matrix `B : Matrix (Fin d) (Fin d) ℝ`,
`|traceInner A B| ≤ Matrix.spectralNorm A * B.traceNorm`. -/
theorem abs_traceInner_le_spectralNorm_mul_traceNorm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) :
    |traceInner A B| ≤ Matrix.spectralNorm A * B.traceNorm := by
  obtain ⟨mu, V, heigB⟩ := (Matrix.isHermitian_iff_isSymm.mpr hB).exists_isSortedEigenDecomp
  have hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heigB).1
  rw [traceInner_comm A B, traceInner_eq_sum_eigenvalues_mul_diag_of_isSortedEigenDecomp heigB,
    traceNorm_eq_sum_abs_eigenvalues_of_isSortedEigenDecomp heigB, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm (Matrix.spectralNorm A) |mu i|]
  exact mul_le_mul_of_nonneg_left (abs_orthogonal_conj_diag_le_spectralNorm A hV i)
    (abs_nonneg (mu i))

/-- For any `A : Matrix (Fin d) (Fin d) ℝ` and any `M ∈ fantope d k`,
`|traceInner A M| ≤ Matrix.spectralNorm A * (k : ℝ)`. -/
theorem abs_traceInner_le_spectralNorm_mul_of_mem_fantope {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    |traceInner A M| ≤ Matrix.spectralNorm A * (k : ℝ) := by
  rw [← traceNorm_of_mem_fantope hM]
  exact abs_traceInner_le_spectralNorm_mul_traceNorm A (isSymm_of_mem_fantope hM)

/-- The maximum source operator norm
$\rho_{\max} = \max_{1 \le l \le L} \|\Sigma^{(l)}\|_{\mathrm{op}}$ (Section 4). -/
@[expose] noncomputable def maxSourceOpNorm {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⨆ l : Fin L, Matrix.spectralNorm (Sigma l)

/-- Definitional equation for `maxSourceOpNorm`. -/
theorem maxSourceOpNorm_def {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    maxSourceOpNorm Sigma = ⨆ l : Fin L, Matrix.spectralNorm (Sigma l) :=
  rfl

/-- Every source operator norm `Matrix.spectralNorm (Sigma l)` is bounded by
`maxSourceOpNorm Sigma`. -/
theorem spectralNorm_le_maxSourceOpNorm {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (l : Fin L) :
    Matrix.spectralNorm (Sigma l) ≤ maxSourceOpNorm Sigma := by
  rw [maxSourceOpNorm_def]
  exact le_ciSup (Set.finite_range (fun r : Fin L ↦ Matrix.spectralNorm (Sigma r))).bddAbove l

/-- Nonnegativity of `maxSourceOpNorm Sigma` when `0 < L`. -/
theorem maxSourceOpNorm_nonneg {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ maxSourceOpNorm Sigma :=
  (Matrix.spectralNorm_nonneg (Sigma ⟨0, hL⟩)).trans (spectralNorm_le_maxSourceOpNorm Sigma ⟨0, hL⟩)

/-- For any mixture weight `ω ∈ probSimplex L` and symmetric `B`,
`|traceInner (weightedCov Sigma ω) B| ≤ maxSourceOpNorm Sigma * B.traceNorm`. -/
theorem abs_traceInner_weightedCov_le_maxSourceOpNorm_mul_traceNorm {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) {ω : Fin L → ℝ} (hω : ω ∈ probSimplex L)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) :
    |traceInner (weightedCov Sigma ω) B| ≤ maxSourceOpNorm Sigma * B.traceNorm := by
  have hω_c := mem_probSimplex_iff_coords.mp hω
  rw [traceInner_weightedCov_left]
  calc |∑ l : Fin L, ω l * traceInner (Sigma l) B|
    _ ≤ ∑ l : Fin L, |ω l * traceInner (Sigma l) B| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin L, ω l * |traceInner (Sigma l) B| := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hω_c.1 l)]
    _ ≤ ∑ l : Fin L, ω l * (maxSourceOpNorm Sigma * B.traceNorm) := by
      refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (hω_c.1 l)
      exact (abs_traceInner_le_spectralNorm_mul_traceNorm (Sigma l) hB).trans
        (mul_le_mul_of_nonneg_right (spectralNorm_le_maxSourceOpNorm Sigma l) B.traceNorm_nonneg)
    _ = (∑ l : Fin L, ω l) * (maxSourceOpNorm Sigma * B.traceNorm) :=
      (Finset.sum_mul _ _ _).symm
    _ = maxSourceOpNorm Sigma * B.traceNorm := by rw [hω_c.2, one_mul]

/-- Uniform perturbation bound for `worstCaseExplainedVar`: for `0 < L`, if
`|traceInner (Sigma₁ l) M - traceInner (Sigma₂ l) M| ≤ ε` for every source `l`, then
`|worstCaseExplainedVar Sigma₁ M - worstCaseExplainedVar Sigma₂ M| ≤ ε`. -/
theorem abs_worstCaseExplainedVar_sub_le {L d : ℕ} (hL : 0 < L)
    (Sigma₁ Sigma₂ : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    {ε : ℝ} (hε : ∀ l : Fin L, |traceInner (Sigma₁ l) M - traceInner (Sigma₂ l) M| ≤ ε) :
    |worstCaseExplainedVar Sigma₁ M - worstCaseExplainedVar Sigma₂ M| ≤ ε := by
  have hne : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    have hle : ∀ l : Fin L, worstCaseExplainedVar Sigma₁ M - ε ≤ traceInner (Sigma₂ l) M := by
      intro l
      have h1 := worstCaseExplainedVar_le Sigma₁ M l
      have h2 := (abs_sub_le_iff.mp (hε l)).1
      linarith
    have hci : worstCaseExplainedVar Sigma₁ M - ε ≤ ⨅ l : Fin L, traceInner (Sigma₂ l) M :=
      le_ciInf hle
    rw [← worstCaseExplainedVar_def] at hci
    linarith
  · rw [sub_le_iff_le_add]
    have hle : ∀ l : Fin L, worstCaseExplainedVar Sigma₂ M - ε ≤ traceInner (Sigma₁ l) M := by
      intro l
      have h1 := worstCaseExplainedVar_le Sigma₂ M l
      have h2 := (abs_sub_le_iff.mp (hε l)).2
      linarith
    have hci : worstCaseExplainedVar Sigma₂ M - ε ≤ ⨅ l : Fin L, traceInner (Sigma₁ l) M :=
      le_ciInf hle
    rw [← worstCaseExplainedVar_def] at hci
    linarith

/-- The empirical second-moment matrix
$\widehat{\Sigma}(\omega) = \frac{1}{n} \sum_{i=1}^n X_i(\omega) X_i(\omega)^T$
of $n$ $d$-dimensional sample vectors (`\label{eq: empirical original stablepca}`), defined via the
canonical `TauCeti.sampleSecondMoment`. -/
@[expose] noncomputable def empiricalCov {Ω : Type*} {n d : ℕ}
    (X : Fin n → Ω → Fin d → ℝ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.sampleSecondMoment (fun i ↦ X i ω)

/-- Definitional equation for `empiricalCov`. -/
theorem empiricalCov_def {Ω : Type*} {n d : ℕ} (X : Fin n → Ω → Fin d → ℝ) (ω : Ω) :
    empiricalCov X ω = TauCeti.sampleSecondMoment (fun i ↦ X i ω) :=
  rfl

@[simp, grind =]
theorem empiricalCov_apply {Ω : Type*} {n d : ℕ} (X : Fin n → Ω → Fin d → ℝ) (ω : Ω)
    (a b : Fin d) :
    empiricalCov X ω a b = (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω a * X i ω b := by
  rw [empiricalCov_def, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
    Fintype.card_fin, smul_eq_mul]
  rfl

/-- The empirical second-moment matrix `empiricalCov X ω` is Hermitian. -/
theorem isHermitian_empiricalCov {Ω : Type*} {n d : ℕ} (X : Fin n → Ω → Fin d → ℝ) (ω : Ω) :
    (empiricalCov X ω).IsHermitian :=
  TauCeti.isHermitian_sampleSecondMoment (fun i ↦ X i ω)

/-- The empirical second-moment matrix `empiricalCov X ω` is symmetric. -/
theorem isSymm_empiricalCov {Ω : Type*} {n d : ℕ} (X : Fin n → Ω → Fin d → ℝ) (ω : Ω) :
    (empiricalCov X ω).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_empiricalCov X ω)

/-- The empirical second-moment matrix `empiricalCov X ω` is positive semidefinite. -/
theorem posSemidef_empiricalCov {Ω : Type*} {n d : ℕ} (X : Fin n → Ω → Fin d → ℝ) (ω : Ω) :
    (empiricalCov X ω).PosSemidef :=
  TauCeti.posSemidef_sampleSecondMoment (fun i ↦ X i ω)

/-- Bilinear form identity for `empiricalCov`:
$u^T \widehat{\Sigma}(\omega) v = \frac{1}{n} \sum_{i=1}^n \langle X_i(\omega), u \rangle
\langle X_i(\omega), v \rangle$. -/
theorem dotProduct_empiricalCov_mulVec {Ω : Type*} {n d : ℕ} (X : Fin n → Ω → Fin d → ℝ)
    (ω : Ω) (u v : Fin d → ℝ) :
    dotProduct u (empiricalCov X ω *ᵥ v) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, dotProduct (X i ω) u * dotProduct (X i ω) v := by
  simp only [dotProduct, Matrix.mulVec, empiricalCov_apply]
  have hlhs : (∑ a : Fin d, u a * ∑ b : Fin d,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω a * X i ω b) * v b) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ * (X i ω a * u a) * (X i ω b * v b) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs]
  calc ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ * (X i ω a * u a) * (X i ω b * v b)
    _ = ∑ a : Fin d, ∑ i : Fin n, ∑ b : Fin d, (n : ℝ)⁻¹ * (X i ω a * u a) * (X i ω b * v b) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d, (n : ℝ)⁻¹ * (X i ω a * u a) * (X i ω b * v b) :=
      Finset.sum_comm
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ a : Fin d, X i ω a * u a) * (∑ b : Fin d, X i ω b * v b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Multi-source empirical second-moment matrix family
$\{\widehat{\Sigma}^{(l)}(\omega)\}_{l=1}^L$ (`\label{eq: empirical original stablepca}`). -/
@[expose] noncomputable def empiricalSourceCov {Ω : Type*} {L d : ℕ} {n : Fin L → ℕ}
    (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ) (ω : Ω) (l : Fin L) :
    Matrix (Fin d) (Fin d) ℝ :=
  empiricalCov (X l) ω

/-- Definitional equation for `empiricalSourceCov`. -/
theorem empiricalSourceCov_def {Ω : Type*} {L d : ℕ} {n : Fin L → ℕ}
    (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ) (ω : Ω) (l : Fin L) :
    empiricalSourceCov X ω l = empiricalCov (X l) ω :=
  rfl

@[simp, grind =]
theorem empiricalSourceCov_apply {Ω : Type*} {L d : ℕ} {n : Fin L → ℕ}
    (X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ) (ω : Ω) (l : Fin L) (a b : Fin d) :
    empiricalSourceCov X ω l a b =
      (n l : ℝ)⁻¹ * ∑ i : Fin (n l), X l i ω a * X l i ω b :=
  empiricalCov_apply (X l) ω a b

/-- Data-dependent projection certificate
$\tau = \min_{1 \le l \le L} \langle \widehat{\Sigma}^{(l)}, \widehat{M}_T \rangle -
\min_{1 \le l \le L} \langle \widehat{\Sigma}^{(l)}, \widehat{P}_T \rangle$
(`\label{eq: certificate}`, Section 3.2). -/
@[expose] noncomputable def projCertificate {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  worstCaseExplainedVar Sigma M - worstCaseExplainedVar Sigma P

/-- Definitional equation for `projCertificate`. -/
theorem projCertificate_def {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M P : Matrix (Fin d) (Fin d) ℝ) :
    projCertificate Sigma M P =
      worstCaseExplainedVar Sigma M - worstCaseExplainedVar Sigma P :=
  rfl

end MinimaxOpNormAndEmpirical

end Papers.arxiv_2505_00940
