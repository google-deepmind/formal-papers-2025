module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Sone, Akram Touil, Kenji Maeda, Paola
   Cappellaro, Sebastian Deffner, "No-go theorem for environment-assisted invariance in
   non-unitary dynamics", arXiv:2503.10400 (v3), https://arxiv.org/abs/2503.10400, DOI:
   https://doi.org/10.1088/1367-2630/ade46f. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Data.Matrix.Block

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Core Definitions for Environment-Assisted Invariance in Non-Unitary Dynamics

Shared definitions, canonical carrier bridges, bipartite and multipartite channel constructors,
envariance conditions, subspace-unitarity and decoherence-free subspace (DFS) Kraus predicates,
and quantum discord / POVM primitives for `arXiv:2503.10400v3`.

## Main declarations

- `Papers.«arxiv-2503.10400».IsUnitVec`, `Papers.«arxiv-2503.10400».bipartiteMatrix`,
  `Papers.«arxiv-2503.10400».schmidtRank`, `Papers.«arxiv-2503.10400».IsSchmidtDecomp`.
- `Papers.«arxiv-2503.10400».unitaryQuantumChannel`,
  `Papers.«arxiv-2503.10400».schrodingerKrausQuantumChannel`,
  `Papers.«arxiv-2503.10400».reducedLeft`, `Papers.«arxiv-2503.10400».reducedRight`,
  `Papers.«arxiv-2503.10400».IsEnvariancePair`,
  `Papers.«arxiv-2503.10400».intermediateLeft`, `Papers.«arxiv-2503.10400».intermediateRight`.
- `Papers.«arxiv-2503.10400».IsOrthonormalCols`, `Papers.«arxiv-2503.10400».subspaceProj`,
  `Papers.«arxiv-2503.10400».compProj`, `Papers.«arxiv-2503.10400».ActsUnitarilyOnSubspace`,
  `Papers.«arxiv-2503.10400».IsDirectSumDFSKraus`,
  `Papers.«arxiv-2503.10400».IsLiteralDFSOperation`,
  `Papers.«arxiv-2503.10400».IsBlockUpperTriangularKraus`.
- `Papers.«arxiv-2503.10400».multipartiteChannel`,
  `Papers.«arxiv-2503.10400».IsMultipartiteEnvariance`,
  `Papers.«arxiv-2503.10400».multipartiteMutualInfo`.
- `Papers.«arxiv-2503.10400».povmOutcomeProb`, `Papers.«arxiv-2503.10400».postMeasurementState`,
  `Papers.«arxiv-2503.10400».classicalCorrelation`, `Papers.«arxiv-2503.10400».quantumDiscord`,
  `Papers.«arxiv-2503.10400».swapMatrix`, `Papers.«arxiv-2503.10400».povmOutcomeProbRight`,
  `Papers.«arxiv-2503.10400».postMeasurementStateRight`,
  `Papers.«arxiv-2503.10400».classicalCorrelationRight`,
  `Papers.«arxiv-2503.10400».quantumDiscordRight`.

## Source correspondence

Corresponds to `outputFinal.tex` (`arXiv:2503.10400v3`):
Sections 2.1–2.3, 3.1–3.2, and Appendix A (`\label{eq:envariance_condition_2body}`,
`\label{eq:reduced}`, `\label{eq:fixedpoint}`, `\label{eq:DFS_S}`, `\label{app:discord}`).

## Formalization notes

See `README.md#formalization-notes`. Here `postMeasurementState` includes the partial trace over
the measured subsystem (omitted in Eq. (773) of Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10400

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

open QuantumInformation

/-! ### Section 1: Pure States, Reduced States, and Channel Constructors -/

section PureAndReduced

/-- A vector `ψ : n → ℂ` is normalized (unit `ℓ²`-norm) if `∑ i, ‖ψ i‖ ^ 2 = 1`. -/
def IsUnitVec {n : Type*} [Fintype n] (ψ : n → ℂ) : Prop :=
  ∑ i : n, ‖ψ i‖ ^ 2 = 1

/-- Definitional unfolding of `IsUnitVec`. -/
theorem isUnitVec_def {n : Type*} [Fintype n] (ψ : n → ℂ) :
    IsUnitVec ψ = (∑ i : n, ‖ψ i‖ ^ 2 = 1) := by rfl

/-- Characterization of `IsUnitVec`. -/
@[simp, grind =]
theorem isUnitVec_iff {n : Type*} [Fintype n] {ψ : n → ℂ} :
    IsUnitVec ψ ↔ ∑ i : n, ‖ψ i‖ ^ 2 = 1 := by rfl

/-- A unit vector `ψ : n → ℂ` satisfies `∑ i, ψ i * star (ψ i) = 1`. -/
theorem IsUnitVec.sum_mul_star {n : Type*} [Fintype n] {ψ : n → ℂ} (hψ : IsUnitVec ψ) :
    ∑ i : n, ψ i * star (ψ i) = 1 := by
  have hterm (i : n) : ψ i * star (ψ i) = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Complex.ofReal_sum, isUnitVec_iff.mp hψ, Complex.ofReal_one]

/-- A unit vector `ψ : n → ℂ` defines a density matrix `CStarMatrix.pureState ψ`. -/
theorem IsUnitVec.isDensityMatrix_pureState {n : Type*} [Fintype n] {ψ : n → ℂ}
    (hψ : IsUnitVec ψ) : CStarMatrix.IsDensityMatrix (CStarMatrix.pureState ψ) :=
  CStarMatrix.isDensityMatrix_pureState hψ.sum_mul_star

/-- A unit vector `ψ : n → ℂ` defines a matrix density state `Matrix.pureVecDensity ψ`. -/
theorem IsUnitVec.isDensityMatrix_pureVecDensity {n : Type*} [Fintype n] {ψ : n → ℂ}
    (hψ : IsUnitVec ψ) : Matrix.IsDensityMatrix (Matrix.pureVecDensity ψ) :=
  Matrix.isDensityMatrix_pureVecDensity (isUnitVec_iff.mp hψ)

/-- Coefficient matrix `Ψ_{ij} = ψ(i, j)` of a bipartite vector `ψ : s × e → ℂ`. -/
def bipartiteMatrix {s e : Type*} (ψ : s × e → ℂ) : Matrix s e ℂ :=
  Matrix.unflattenBipartite ψ

/-- Definitional unfolding of `bipartiteMatrix`. -/
theorem bipartiteMatrix_def {s e : Type*} (ψ : s × e → ℂ) :
    bipartiteMatrix ψ = Matrix.unflattenBipartite ψ := by rfl

/-- Entrywise evaluation of `bipartiteMatrix`. -/
@[simp, grind =]
theorem bipartiteMatrix_apply {s e : Type*} (ψ : s × e → ℂ) (i : s) (j : e) :
    bipartiteMatrix ψ i j = ψ (i, j) := by rfl

/-- The underlying `Matrix` of `CStarMatrix.pureState ψ` equals `Matrix.pureVecDensity ψ`. -/
@[simp, grind =]
theorem ofMatrix_symm_pureState {n : Type*} (ψ : n → ℂ) :
    CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ) = Matrix.pureVecDensity ψ := by
  ext i j; rfl

/-- Rank-one matrix `|u⟩⟨v|` with `(i, j)`-entry `u i * star (v j)`. -/
def ketbra {m n : Type*} (u : m → ℂ) (v : n → ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ u i * star (v j)

/-- Definitional unfolding of `ketbra`. -/
theorem ketbra_def {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    ketbra u v = Matrix.of fun i j ↦ u i * star (v j) := by rfl

/-- Entrywise evaluation of `ketbra`. -/
@[simp, grind =]
theorem ketbra_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (i : m) (j : n) :
    ketbra u v i j = u i * star (v j) := by rfl

/-- Self-outer product `ketbra v v` equals `Matrix.pureVecDensity v`. -/
@[simp]
theorem ketbra_self_eq_pureVecDensity {n : Type*} (v : n → ℂ) :
    ketbra v v = Matrix.pureVecDensity v := by
  ext i j; simp [ketbra_apply]

/-- Matrix-vector action of `A ⊗ₖ B` on a bipartite state vector `ψ : s × e → ℂ` has coefficient
matrix `A * bipartiteMatrix ψ * Bᵀ`. -/
theorem bipartiteMatrix_kronecker_mulVec {s₁ s₂ e₁ e₂ : Type*} [Fintype s₂] [Fintype e₂]
    (A : Matrix s₁ s₂ ℂ) (B : Matrix e₁ e₂ ℂ) (ψ : s₂ × e₂ → ℂ) :
    bipartiteMatrix ((A ⊗ₖ B) *ᵥ ψ) = A * bipartiteMatrix ψ * Bᵀ := by
  ext i j
  simp only [bipartiteMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ a : s₂, ∑ b : e₂, A i a * B j b * ψ (a, b)
      = ∑ a : s₂, ∑ b : e₂, A i a * ψ (a, b) * B j b := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ b : e₂, (∑ a : s₂, A i a * ψ (a, b)) * B j b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]

/-- The Schmidt rank of a bipartite vector `ψ : s × e → ℂ`, defined as the rank of its
coefficient matrix `bipartiteMatrix ψ`. -/
def schmidtRank {s e : Type*} [Fintype e] (ψ : s × e → ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.range (bipartiteMatrix ψ).mulVecLin)

/-- Definitional unfolding of `schmidtRank`. -/
theorem schmidtRank_def {s e : Type*} [Fintype e] (ψ : s × e → ℂ) :
    schmidtRank ψ = Module.finrank ℂ (LinearMap.range (bipartiteMatrix ψ).mulVecLin) := by rfl

/-- Reduced density state `ρ_S = Tr_E[ρ]` on the first subsystem. -/
def reducedLeft {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) : CStarMatrix s s ℂ :=
  CStarMatrix.partialTraceRightCP s e ρ

/-- Definitional unfolding of `reducedLeft`. -/
theorem reducedLeft_def {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) :
    reducedLeft ρ = CStarMatrix.partialTraceRightCP s e ρ := by rfl

/-- Entrywise evaluation of `reducedLeft`. -/
@[simp, grind =]
theorem reducedLeft_apply {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (i j : s) :
    reducedLeft ρ i j = ∑ k : e, ρ (i, k) (j, k) := by
  rw [reducedLeft_def, CStarMatrix.partialTraceRightCP_apply]

/-- Reduced density state `ρ_E = Tr_S[ρ]` on the second subsystem. -/
def reducedRight {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) : CStarMatrix e e ℂ :=
  CStarMatrix.partialTraceLeftCP s e ρ

/-- Definitional unfolding of `reducedRight`. -/
theorem reducedRight_def {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) :
    reducedRight ρ = CStarMatrix.partialTraceLeftCP s e ρ := by rfl

/-- Entrywise evaluation of `reducedRight`. -/
@[simp, grind =]
theorem reducedRight_apply {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (i j : e) :
    reducedRight ρ i j = ∑ k : s, ρ (k, i) (k, j) := by
  rw [reducedRight_def, CStarMatrix.partialTraceLeftCP_apply]

/-- `reducedLeft` maps density matrices to density matrices. -/
theorem IsDensityMatrix.reducedLeft {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (reducedLeft ρ) := by
  have hρ' : (CStarMatrix.ofMatrix.symm ρ).IsDensityMatrix :=
    (CStarMatrix.isDensityMatrix_def ρ).mp hρ
  rw [CStarMatrix.isDensityMatrix_def, reducedLeft_def, CStarMatrix.partialTraceRightCP_def]
  simpa using Matrix.IsDensityMatrix.partialTraceRight hρ'

/-- `reducedRight` maps density matrices to density matrices. -/
theorem IsDensityMatrix.reducedRight {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (reducedRight ρ) := by
  have hρ' : (CStarMatrix.ofMatrix.symm ρ).IsDensityMatrix :=
    (CStarMatrix.isDensityMatrix_def ρ).mp hρ
  rw [CStarMatrix.isDensityMatrix_def, reducedRight_def, CStarMatrix.partialTraceLeftCP_def]
  simpa using Matrix.IsDensityMatrix.partialTraceLeft hρ'

private lemma ofMatrix_symm_sum {ι m n : Type*} (s : Finset ι) (F : ι → CStarMatrix m n ℂ) :
    CStarMatrix.ofMatrix.symm (∑ i ∈ s, F i) = ∑ i ∈ s, CStarMatrix.ofMatrix.symm (F i) := by
  ext a b; simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]

private lemma ofMatrix_symm_mul_rect {l m n : Type*} [Fintype m]
    (M : CStarMatrix l m ℂ) (N : CStarMatrix m n ℂ) :
    CStarMatrix.ofMatrix.symm (M * N) =
      CStarMatrix.ofMatrix.symm M * CStarMatrix.ofMatrix.symm N := by
  ext a b; simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, Matrix.mul_apply]

private lemma ofMatrix_symm_conjTranspose {m n : Type*} (M : CStarMatrix m n ℂ) :
    CStarMatrix.ofMatrix.symm M.conjTranspose = (CStarMatrix.ofMatrix.symm M)ᴴ := by
  ext a b; rfl

private lemma ofMatrix_symm_one {n : Type*} [DecidableEq n] :
    CStarMatrix.ofMatrix.symm (1 : CStarMatrix n n ℂ) = 1 := by
  ext a b; rfl

/-- A Schrödinger-picture Kraus family `{K μ}` of matrices satisfying `∑ μ, (K μ)ᴴ * K μ = 1`
induces a trace-preserving completely positive map. -/
theorem isTracePreserving_schrodingerKraus_ofMatrix {ι n m : Type*} [Fintype ι] [Fintype n]
    [Fintype m] [DecidableEq n] (K : ι → Matrix m n ℂ) (hK : ∑ μ, (K μ)ᴴ * K μ = 1) :
    IsTracePreserving
      (CStarMatrix.schrodingerKrausMap fun μ ↦ CStarMatrix.ofMatrix (K μ)).toLinearMap := by
  rw [isTracePreserving_schrodingerKrausMap_iff]
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [ofMatrix_symm_sum, ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose,
    Equiv.symm_apply_apply, ofMatrix_symm_one]
  exact hK

/-- Construct a `QuantumChannel` from a unitary matrix `U ∈ Matrix.unitaryGroup n ℂ`. -/
def unitaryQuantumChannel {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : QuantumChannel n n :=
  QuantumChannel.mk
    (CStarMatrix.schrodingerKrausMap fun _ : Unit ↦ CStarMatrix.ofMatrix (U : Matrix n n ℂ))
    (isTracePreserving_schrodingerKraus_ofMatrix _ <| by
      rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        ← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp U.2)

/-- Underlying completely positive map of `unitaryQuantumChannel`. -/
@[simp]
theorem unitaryQuantumChannel_toCP {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (unitaryQuantumChannel U).toCP =
      CStarMatrix.schrodingerKrausMap fun _ : Unit ↦ CStarMatrix.ofMatrix (U : Matrix n n ℂ) := by
  rfl

/-- Evaluation of `unitaryQuantumChannel U` on `X`. -/
@[simp, grind =]
theorem unitaryQuantumChannel_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (X : CStarMatrix n n ℂ) :
    unitaryQuantumChannel U X =
      CStarMatrix.ofMatrix ((U : Matrix n n ℂ) * CStarMatrix.ofMatrix.symm X *
        (U : Matrix n n ℂ)ᴴ) := by
  rw [← QuantumChannel.toCP_apply, unitaryQuantumChannel_toCP,
    CStarMatrix.schrodingerKrausMap_apply, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton]
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul,
    ofMatrix_symm_conjTranspose, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Construct a `QuantumChannel` from a Schrödinger-picture Kraus family satisfying
`∑ μ, (K μ)ᴴ * K μ = 1`. -/
def schrodingerKrausQuantumChannel {ι n m : Type*} [Fintype ι] [Fintype n] [Fintype m]
    [DecidableEq n] (K : ι → Matrix m n ℂ) (hK : ∑ μ, (K μ)ᴴ * K μ = 1) :
    QuantumChannel n m :=
  QuantumChannel.mk
    (CStarMatrix.schrodingerKrausMap fun μ ↦ CStarMatrix.ofMatrix (K μ))
    (isTracePreserving_schrodingerKraus_ofMatrix K hK)

/-- Underlying completely positive map of `schrodingerKrausQuantumChannel`. -/
@[simp]
theorem schrodingerKrausQuantumChannel_toCP {ι n m : Type*} [Fintype ι] [Fintype n] [Fintype m]
    [DecidableEq n] (K : ι → Matrix m n ℂ) (hK : ∑ μ, (K μ)ᴴ * K μ = 1) :
    (schrodingerKrausQuantumChannel K hK).toCP =
      CStarMatrix.schrodingerKrausMap fun μ ↦ CStarMatrix.ofMatrix (K μ) := by rfl

/-- Evaluation of `schrodingerKrausQuantumChannel K hK` on `X`. -/
@[simp, grind =]
theorem schrodingerKrausQuantumChannel_apply {ι n m : Type*} [Fintype ι] [Fintype n] [Fintype m]
    [DecidableEq n] (K : ι → Matrix m n ℂ) (hK : ∑ μ, (K μ)ᴴ * K μ = 1)
    (X : CStarMatrix n n ℂ) :
    schrodingerKrausQuantumChannel K hK X =
      CStarMatrix.ofMatrix (∑ μ, K μ * CStarMatrix.ofMatrix.symm X * (K μ)ᴴ) := by
  rw [← QuantumChannel.toCP_apply, schrodingerKrausQuantumChannel_toCP,
    CStarMatrix.schrodingerKrausMap_apply]
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [ofMatrix_symm_sum, ofMatrix_symm_mul_rect, ofMatrix_symm_conjTranspose,
    Equiv.symm_apply_apply]

end PureAndReduced

/-! ### Section 2: Envariance, Orthonormal Subspaces, and DFS / Block-Triangular Forms -/

section EnvarianceAndDFS

/-- A pair of local quantum channels `(Φ_S, Φ_E)` is an **envariance pair** (envariance operations)
for a bipartite state `ρ` if `(Φ_S ⊗ Φ_E)(ρ) = ρ`. -/
def IsEnvariancePair {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_S : QuantumChannel s s)
    (Φ_E : QuantumChannel e e) : Prop :=
  (Φ_S.kronecker Φ_E) ρ = ρ

/-- Definitional unfolding of `IsEnvariancePair`. -/
theorem isEnvariancePair_def {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e) :
    IsEnvariancePair ρ Φ_S Φ_E = ((Φ_S.kronecker Φ_E) ρ = ρ) := by rfl

/-- Characterization of `IsEnvariancePair`. -/
@[simp, grind =]
theorem isEnvariancePair_iff {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e} :
    IsEnvariancePair ρ Φ_S Φ_E ↔ (Φ_S.kronecker Φ_E) ρ = ρ := by rfl

/-- Sequential formulation of envariance: `(Φ_S ⊗ I) ∘ (I ⊗ Φ_E) = Φ_S ⊗ Φ_E`. -/
theorem kronecker_comp_id_left_right {s e : Type*} [Fintype s] [Fintype e]
    (Φ_S : QuantumChannel s s) (Φ_E : QuantumChannel e e) :
    (Φ_S.kronecker (QuantumChannel.id e)).comp ((QuantumChannel.id s).kronecker Φ_E) =
      Φ_S.kronecker Φ_E := by
  refine QuantumChannel.ext fun X ↦ ?_
  change ((Φ_S.toCP.kronecker (CompletelyPositiveMap.id (CStarMatrix e e ℂ))).comp
      ((CompletelyPositiveMap.id (CStarMatrix s s ℂ)).kronecker Φ_E.toCP)) X =
    (Φ_S.toCP.kronecker Φ_E.toCP) X
  rw [← CompletelyPositiveMap.kronecker_comp]
  have hL : Φ_S.toCP.comp (CompletelyPositiveMap.id (CStarMatrix s s ℂ)) = Φ_S.toCP :=
    CompletelyPositiveMap.ext fun _ ↦ rfl
  have hR : (CompletelyPositiveMap.id (CStarMatrix e e ℂ)).comp Φ_E.toCP = Φ_E.toCP :=
    CompletelyPositiveMap.ext fun _ ↦ rfl
  rw [hL, hR]

/-- Characterization of `IsEnvariancePair` via sequential application
`((Φ_S ⊗ I) ∘ (I ⊗ Φ_E))(ρ) = ρ`. -/
theorem isEnvariancePair_iff_comp {s e : Type*} [Fintype s] [Fintype e]
    {ρ : CStarMatrix (s × e) (s × e) ℂ} {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e} :
    IsEnvariancePair ρ Φ_S Φ_E ↔
      ((Φ_S.kronecker (QuantumChannel.id e)).comp ((QuantumChannel.id s).kronecker Φ_E)) ρ = ρ :=
  by rw [isEnvariancePair_iff, kronecker_comp_id_left_right]

/-- Intermediate state `σ = (Φ_S ⊗ I_E)(ρ)`. -/
def intermediateLeft {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_S : QuantumChannel s s) :
    CStarMatrix (s × e) (s × e) ℂ :=
  (Φ_S.kronecker (QuantumChannel.id e)) ρ

/-- Definitional unfolding of `intermediateLeft`. -/
theorem intermediateLeft_def {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_S : QuantumChannel s s) :
    intermediateLeft ρ Φ_S = (Φ_S.kronecker (QuantumChannel.id e)) ρ := by rfl

/-- Intermediate state `ω = (I_S ⊗ Φ_E)(ρ)`. -/
def intermediateRight {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_E : QuantumChannel e e) :
    CStarMatrix (s × e) (s × e) ℂ :=
  ((QuantumChannel.id s).kronecker Φ_E) ρ

/-- Definitional unfolding of `intermediateRight`. -/
theorem intermediateRight_def {s e : Type*} [Fintype s] [Fintype e]
    (ρ : CStarMatrix (s × e) (s × e) ℂ) (Φ_E : QuantumChannel e e) :
    intermediateRight ρ Φ_E = ((QuantumChannel.id s).kronecker Φ_E) ρ := by rfl

/-- An `n × d` complex matrix `V` has **orthonormal columns** if `Vᴴ * V = 1` (`d`-dimensional
isometric embedding into `ℂ^n`). -/
def IsOrthonormalCols {n : Type*} {d : ℕ} [Fintype n] (V : Matrix n (Fin d) ℂ) : Prop :=
  Vᴴ * V = 1

/-- Definitional unfolding of `IsOrthonormalCols`. -/
theorem isOrthonormalCols_def {n : Type*} {d : ℕ} [Fintype n] (V : Matrix n (Fin d) ℂ) :
    IsOrthonormalCols V = (Vᴴ * V = 1) := by rfl

/-- Characterization of `IsOrthonormalCols`. -/
@[simp, grind =]
theorem isOrthonormalCols_iff {n : Type*} {d : ℕ} [Fintype n] {V : Matrix n (Fin d) ℂ} :
    IsOrthonormalCols V ↔ Vᴴ * V = 1 := by rfl

/-- Orthogonal projection `P = V * Vᴴ` onto the column subspace `S_d = range V`. -/
def subspaceProj {n : Type*} {d : ℕ} (V : Matrix n (Fin d) ℂ) : Matrix n n ℂ :=
  V * Vᴴ

/-- Definitional unfolding of `subspaceProj`. -/
theorem subspaceProj_def {n : Type*} {d : ℕ} (V : Matrix n (Fin d) ℂ) :
    subspaceProj V = V * Vᴴ := by rfl

/-- Orthogonal projection `Q = 1 - V * Vᴴ` onto the complementary subspace `S_d^⊥`. -/
def compProj {n : Type*} {d : ℕ} [DecidableEq n] (V : Matrix n (Fin d) ℂ) : Matrix n n ℂ :=
  1 - subspaceProj V

/-- Definitional unfolding of `compProj`. -/
theorem compProj_def {n : Type*} {d : ℕ} [DecidableEq n] (V : Matrix n (Fin d) ℂ) :
    compProj V = 1 - subspaceProj V := by rfl

/-- Projector idempotence for orthonormal columns `V`. -/
theorem subspaceProj_mul_self {n : Type*} {d : ℕ} [Fintype n] {V : Matrix n (Fin d) ℂ}
    (hV : IsOrthonormalCols V) :
    subspaceProj V * subspaceProj V = subspaceProj V := by
  calc subspaceProj V * subspaceProj V
      = V * (Vᴴ * V) * Vᴴ := by simp only [subspaceProj_def, Matrix.mul_assoc]
    _ = V * (1 : Matrix (Fin d) (Fin d) ℂ) * Vᴴ := by rw [isOrthonormalCols_iff.mp hV]
    _ = subspaceProj V := by simp [subspaceProj_def]

/-- `compProj V * subspaceProj V = 0`. -/
theorem compProj_mul_subspaceProj {n : Type*} {d : ℕ} [Fintype n] [DecidableEq n]
    {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V) :
    compProj V * subspaceProj V = 0 := by
  rw [compProj_def, Matrix.sub_mul, Matrix.one_mul, subspaceProj_mul_self hV, sub_self]

/-- `subspaceProj V * compProj V = 0`. -/
theorem subspaceProj_mul_compProj {n : Type*} {d : ℕ} [Fintype n] [DecidableEq n]
    {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V) :
    subspaceProj V * compProj V = 0 := by
  rw [compProj_def, Matrix.mul_sub, Matrix.mul_one, subspaceProj_mul_self hV, sub_self]

/-- `compProj V * compProj V = compProj V`. -/
theorem compProj_mul_self {n : Type*} {d : ℕ} [Fintype n] [DecidableEq n]
    {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V) :
    compProj V * compProj V = compProj V := by
  rw [compProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    subspaceProj_mul_self hV, sub_self, sub_zero]

/-- `subspaceProj V` is Hermitian. -/
theorem isHermitian_subspaceProj {n : Type*} {d : ℕ} (V : Matrix n (Fin d) ℂ) :
    (subspaceProj V).IsHermitian := by
  rw [Matrix.IsHermitian, subspaceProj_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- `compProj V` is Hermitian. -/
theorem isHermitian_compProj {n : Type*} {d : ℕ} [DecidableEq n] (V : Matrix n (Fin d) ℂ) :
    (compProj V).IsHermitian := by
  rw [Matrix.IsHermitian, compProj_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (isHermitian_subspaceProj V).eq]

/-- A bipartite Schmidt decomposition of `ψ : s × e → ℂ` of rank `d` with orthonormal bases
`V_S : Matrix s (Fin d) ℂ` of `S_d` and `V_E : Matrix e (Fin d) ℂ` of `E_d` and nonzero
coefficients `c : Fin d → ℂ`. -/
def IsSchmidtDecomp {s e : Type*} [Fintype s] [Fintype e] {d : ℕ}
    (ψ : s × e → ℂ) (c : Fin d → ℂ) (V_S : Matrix s (Fin d) ℂ) (V_E : Matrix e (Fin d) ℂ) :
    Prop :=
  IsOrthonormalCols V_S ∧ IsOrthonormalCols V_E ∧ (∀ k : Fin d, c k ≠ 0) ∧
    bipartiteMatrix ψ = V_S * Matrix.diagonal c * V_Eᵀ

/-- Definitional unfolding of `IsSchmidtDecomp`. -/
theorem isSchmidtDecomp_def {s e : Type*} [Fintype s] [Fintype e] {d : ℕ}
    (ψ : s × e → ℂ) (c : Fin d → ℂ) (V_S : Matrix s (Fin d) ℂ) (V_E : Matrix e (Fin d) ℂ) :
    IsSchmidtDecomp ψ c V_S V_E =
      (IsOrthonormalCols V_S ∧ IsOrthonormalCols V_E ∧ (∀ k : Fin d, c k ≠ 0) ∧
        bipartiteMatrix ψ = V_S * Matrix.diagonal c * V_Eᵀ) := by rfl

/-- Characterization of `IsSchmidtDecomp`. -/
@[simp, grind =]
theorem isSchmidtDecomp_iff {s e : Type*} [Fintype s] [Fintype e] {d : ℕ}
    {ψ : s × e → ℂ} {c : Fin d → ℂ} {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ} :
    IsSchmidtDecomp ψ c V_S V_E ↔
      IsOrthonormalCols V_S ∧ IsOrthonormalCols V_E ∧ (∀ k : Fin d, c k ≠ 0) ∧
        bipartiteMatrix ψ = V_S * Matrix.diagonal c * V_Eᵀ := by rfl

/-- A quantum channel `Φ` **acts unitarily on the subspace** spanned by `V` if there exists a
`d × d` unitary `U_d` such that `Φ(V A Vᴴ) = V (U_d A U_dᴴ) Vᴴ` for every `A : Matrix (Fin d)
(Fin d) ℂ`. -/
def ActsUnitarilyOnSubspace {n : Type*} {d : ℕ} [Fintype n]
    (Φ : QuantumChannel n n) (V : Matrix n (Fin d) ℂ) : Prop :=
  ∃ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ A : Matrix (Fin d) (Fin d) ℂ,
    Φ (CStarMatrix.ofMatrix (V * A * Vᴴ)) =
      CStarMatrix.ofMatrix (V * ((U : Matrix (Fin d) (Fin d) ℂ) * A *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) * Vᴴ)

/-- Definitional unfolding of `ActsUnitarilyOnSubspace`. -/
theorem actsUnitarilyOnSubspace_def {n : Type*} {d : ℕ} [Fintype n]
    (Φ : QuantumChannel n n) (V : Matrix n (Fin d) ℂ) :
    ActsUnitarilyOnSubspace Φ V =
      ∃ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ A : Matrix (Fin d) (Fin d) ℂ,
        Φ (CStarMatrix.ofMatrix (V * A * Vᴴ)) =
          CStarMatrix.ofMatrix (V * ((U : Matrix (Fin d) (Fin d) ℂ) * A *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) * Vᴴ) := by rfl

/-- The paper's literal direct-sum DFS Kraus representation (Eq. `(409)`–`(415)`): a Kraus
family `{Γ_μ}` of `Φ` takes the block-diagonal form `Γ_μ = (√(p_μ) U_d) ⊕ γ_μ` with respect to
`S_d ⊕ S_d^⊥`, where `p_μ ∈ (0, 1]`, `∑ p_μ = 1`, `U_d` is unitary on `S_d`, and
`∑ γ_μᴴ γ_μ = Q_d` on `S_d^⊥`. -/
def IsDirectSumDFSKraus {n ι : Type*} {d : ℕ} [Fintype n] [DecidableEq n] [Fintype ι]
    (V : Matrix n (Fin d) ℂ) (Γ : ι → Matrix n n ℂ) : Prop :=
  ∃ (U : Matrix.unitaryGroup (Fin d) ℂ) (p : ι → ℝ),
    (∀ μ, 0 < p μ ∧ p μ ≤ 1) ∧ (∑ μ, p μ = 1) ∧
    (∀ μ,
      subspaceProj V * Γ μ * compProj V = 0 ∧
      compProj V * Γ μ * subspaceProj V = 0 ∧
      Vᴴ * Γ μ * V = (Real.sqrt (p μ) : ℂ) • (U : Matrix (Fin d) (Fin d) ℂ)) ∧
    ∑ μ, (compProj V * Γ μ * compProj V)ᴴ * (compProj V * Γ μ * compProj V) = compProj V

/-- Definitional unfolding of `IsDirectSumDFSKraus`. -/
theorem isDirectSumDFSKraus_def {n ι : Type*} {d : ℕ} [Fintype n] [DecidableEq n] [Fintype ι]
    (V : Matrix n (Fin d) ℂ) (Γ : ι → Matrix n n ℂ) :
    IsDirectSumDFSKraus V Γ =
      ∃ (U : Matrix.unitaryGroup (Fin d) ℂ) (p : ι → ℝ),
        (∀ μ, 0 < p μ ∧ p μ ≤ 1) ∧ (∑ μ, p μ = 1) ∧
        (∀ μ,
          subspaceProj V * Γ μ * compProj V = 0 ∧
          compProj V * Γ μ * subspaceProj V = 0 ∧
          Vᴴ * Γ μ * V = (Real.sqrt (p μ) : ℂ) • (U : Matrix (Fin d) (Fin d) ℂ)) ∧
        ∑ μ, (compProj V * Γ μ * compProj V)ᴴ * (compProj V * Γ μ * compProj V) = compProj V :=
  by rfl

/-- A channel `Φ` is a literal **DFS operation** (as defined in Section 3.1 of the paper) if it
admits a finite Kraus representation `{Γ_μ}` satisfying `IsDirectSumDFSKraus V Γ`. -/
def IsLiteralDFSOperation {n : Type*} {d : ℕ} [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel n n) (V : Matrix n (Fin d) ℂ) : Prop :=
  ∃ (M : ℕ) (Γ : Fin M → Matrix n n ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1),
    Φ = schrodingerKrausQuantumChannel Γ hΓ ∧ IsDirectSumDFSKraus V Γ

/-- Definitional unfolding of `IsLiteralDFSOperation`. -/
theorem isLiteralDFSOperation_def {n : Type*} {d : ℕ} [Fintype n] [DecidableEq n]
    (Φ : QuantumChannel n n) (V : Matrix n (Fin d) ℂ) :
    IsLiteralDFSOperation Φ V =
      ∃ (M : ℕ) (Γ : Fin M → Matrix n n ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1),
        Φ = schrodingerKrausQuantumChannel Γ hΓ ∧ IsDirectSumDFSKraus V Γ := by rfl

/-- The exact **block upper-triangular Kraus condition** for a channel acting unitarily on `S_d`
(allowing relaxation from `S_d^⊥` into `S_d` while prohibiting leakage out of `S_d`):
`compProj V * Γ_μ * subspaceProj V = 0`, `Vᴴ * Γ_μ * V = c_μ • U_d`, `∑ ‖c_μ‖^2 = 1`,
`∑ star (c_μ) • (Vᴴ * Γ_μ * compProj V) = 0`, and
`∑ (B_μᴴ B_μ + γ_μᴴ γ_μ) = compProj V`. -/
def IsBlockUpperTriangularKraus {n ι : Type*} {d : ℕ} [Fintype n] [DecidableEq n] [Fintype ι]
    (V : Matrix n (Fin d) ℂ) (Γ : ι → Matrix n n ℂ) : Prop :=
  ∃ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : ι → ℂ),
    (∑ μ, ‖c μ‖ ^ 2 = 1) ∧
    (∀ μ, compProj V * Γ μ * subspaceProj V = 0 ∧
      Vᴴ * Γ μ * V = c μ • (U : Matrix (Fin d) (Fin d) ℂ)) ∧
    (∑ μ, star (c μ) • (Vᴴ * Γ μ * compProj V) = 0) ∧
    (∑ μ, (compProj V * (Γ μ)ᴴ * Γ μ * compProj V) = compProj V)

/-- Definitional unfolding of `IsBlockUpperTriangularKraus`. -/
theorem isBlockUpperTriangularKraus_def {n ι : Type*} {d : ℕ} [Fintype n] [DecidableEq n]
    [Fintype ι] (V : Matrix n (Fin d) ℂ) (Γ : ι → Matrix n n ℂ) :
    IsBlockUpperTriangularKraus V Γ =
      ∃ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : ι → ℂ),
        (∑ μ, ‖c μ‖ ^ 2 = 1) ∧
        (∀ μ, compProj V * Γ μ * subspaceProj V = 0 ∧
          Vᴴ * Γ μ * V = c μ • (U : Matrix (Fin d) (Fin d) ℂ)) ∧
        (∑ μ, star (c μ) • (Vᴴ * Γ μ * compProj V) = 0) ∧
        (∑ μ, (compProj V * (Γ μ)ᴴ * Γ μ * compProj V) = compProj V) := by rfl

end EnvarianceAndDFS

/-! ### Section 3: Multipartite Tensor Product Channels and Mutual Information -/

section Multipartite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]

omit [DecidableEq ι] [∀ j, Fintype (α j)] in
private lemma stdBasis_pi_eq_piKronecker (σ τ : ∀ j, α j) :
    Matrix.single σ τ (1 : ℂ) =
      Matrix.piKronecker fun j ↦ Matrix.single (σ j) (τ j) (1 : ℂ) := by
  classical
  ext σ' τ'
  simp only [Matrix.single_apply, Matrix.piKronecker_apply]
  by_cases h : σ = σ' ∧ τ = τ'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h'))]
    have hex : ∃ j, ¬ (σ j = σ' j ∧ τ j = τ' j) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    obtain ⟨j, hj⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm

/-- The `ℂ`-linear map corresponding to the multipartite tensor product `⨂ j, Φ j` of local
quantum channels. -/
def multipartiteLinearMap (Φ : ∀ j, QuantumChannel (α j) (α j)) :
    CStarMatrix (∀ j, α j) (∀ j, α j) ℂ →ₗ[ℂ] CStarMatrix (∀ j, α j) (∀ j, α j) ℂ where
  toFun X := CStarMatrix.ofMatrix (Matrix.of fun σ' τ' ↦
    ∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
      X σ τ * ∏ j, Φ j (CStarMatrix.stdBasis (σ j) (τ j)) (σ' j) (τ' j))
  map_add' X Y := by
    ext σ' τ'
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c X := by
    ext σ' τ'
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- Definitional unfolding of `multipartiteLinearMap`. -/
theorem multipartiteLinearMap_def (Φ : ∀ j, QuantumChannel (α j) (α j))
    (X : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) :
    multipartiteLinearMap Φ X = CStarMatrix.ofMatrix (Matrix.of fun σ' τ' ↦
      ∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
        X σ τ * ∏ j, Φ j (CStarMatrix.stdBasis (σ j) (τ j)) (σ' j) (τ' j)) := by rfl

/-- Action of `multipartiteLinearMap Φ` on a Kronecker product `piKronecker M`. -/
theorem multipartiteLinearMap_piKronecker (Φ : ∀ j, QuantumChannel (α j) (α j))
    (M : ∀ j, Matrix (α j) (α j) ℂ) :
    multipartiteLinearMap Φ (CStarMatrix.ofMatrix (Matrix.piKronecker M)) =
      CStarMatrix.ofMatrix (Matrix.piKronecker fun j ↦
        CStarMatrix.ofMatrix.symm (Φ j (CStarMatrix.ofMatrix (M j)))) := by
  have hM (j : ι) : CStarMatrix.ofMatrix (M j) =
      ∑ a : α j, ∑ b : α j, M j a b • CStarMatrix.stdBasis a b := by
    simpa using CStarMatrix.matrix_eq_sum_stdBasis (CStarMatrix.ofMatrix (M j))
  ext σ' τ'
  simp only [multipartiteLinearMap_def, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    Matrix.piKronecker_apply, CStarMatrix.ofMatrix_symm_apply]
  have hrhs (j : ι) :
      Φ j (CStarMatrix.ofMatrix (M j)) (σ' j) (τ' j) =
        ∑ p : α j × α j, M j p.1 p.2 * Φ j (CStarMatrix.stdBasis p.1 p.2) (σ' j) (τ' j) := by
    conv_lhs => rw [hM j]
    simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
  simp_rw [hrhs]
  rw [Fintype.prod_sum]
  let e : (∀ j, α j × α j) ≃ (∀ j, α j) × (∀ j, α j) :=
    { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      invFun := fun p j ↦ (p.1 j, p.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  symm
  calc ∑ f : ∀ j, α j × α j, ∏ j : ι,
        M j (f j).1 (f j).2 * Φ j (CStarMatrix.stdBasis (f j).1 (f j).2) (σ' j) (τ' j)
      = ∑ p : (∀ j, α j) × (∀ j, α j),
          (∏ j : ι, M j (p.1 j) (p.2 j)) *
            ∏ j : ι, Φ j (CStarMatrix.stdBasis (p.1 j) (p.2 j)) (σ' j) (τ' j) :=
        Fintype.sum_equiv e _ _ fun f ↦ Finset.prod_mul_distrib
    _ = ∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
          (∏ j : ι, M j (σ j) (τ j)) *
            ∏ j : ι, Φ j (CStarMatrix.stdBasis (σ j) (τ j)) (σ' j) (τ' j) :=
        Fintype.sum_prod_type _

private lemma multipartiteLinearMap_eq_schrodingerKraus (Φ : ∀ j, QuantumChannel (α j) (α j)) :
    ∃ K : (∀ j, α j × α j) → CStarMatrix (∀ j, α j) (∀ j, α j) ℂ,
      (∑ k, (K k).conjTranspose * K k = 1) ∧
      ∀ X, multipartiteLinearMap Φ X = CStarMatrix.schrodingerKrausMap K X := by
  have hK (j : ι) : ∃ K_j : (α j × α j) → CStarMatrix (α j) (α j) ℂ,
      ∀ A, (Φ j).toCP A = ∑ s, K_j s * A * (K_j s).conjTranspose :=
    (Φ j).toCP.exists_schrodingerKraus
  choose K_j hK_j using hK
  let K : (∀ j, α j × α j) → CStarMatrix (∀ j, α j) (∀ j, α j) ℂ := fun k ↦
    CStarMatrix.ofMatrix (Matrix.piKronecker fun j ↦ CStarMatrix.ofMatrix.symm (K_j j (k j)))
  refine ⟨K, ?_, fun X ↦ ?_⟩
  · apply CStarMatrix.ofMatrix.symm.injective
    simp only [ofMatrix_symm_sum, CStarMatrix.ofMatrix_symm_mul, ofMatrix_symm_conjTranspose,
      ofMatrix_symm_one, K, Equiv.symm_apply_apply, Matrix.piKronecker_conjTranspose,
      Matrix.piKronecker_mul]
    have hprod_sum :
        ∑ k : ∀ j, α j × α j, Matrix.piKronecker (fun j ↦
          (CStarMatrix.ofMatrix.symm (K_j j (k j)))ᴴ * CStarMatrix.ofMatrix.symm (K_j j (k j))) =
          Matrix.piKronecker (fun j ↦ ∑ s : α j × α j,
            (CStarMatrix.ofMatrix.symm (K_j j s))ᴴ * CStarMatrix.ofMatrix.symm (K_j j s)) := by
      ext σ τ
      simp only [Matrix.sum_apply, Matrix.piKronecker_apply]
      exact (Fintype.prod_sum fun j s ↦
        ((CStarMatrix.ofMatrix.symm (K_j j s))ᴴ * CStarMatrix.ofMatrix.symm (K_j j s)) (σ j)
          (τ j)).symm
    rw [hprod_sum]
    have hones (j : ι) :
        ∑ s : α j × α j,
            (CStarMatrix.ofMatrix.symm (K_j j s))ᴴ * CStarMatrix.ofMatrix.symm (K_j j s) = 1 := by
      have htp := (isTracePreserving_schrodingerKrausMap_iff (K_j j)).mp <| by
        have htp' : (CStarMatrix.schrodingerKrausMap (K_j j)).toLinearMap =
            (Φ j).toCP.toLinearMap :=
          LinearMap.ext fun A ↦ (hK_j j A).symm
        rw [htp']
        exact (Φ j).isTracePreserving
      have htp' := congrArg CStarMatrix.ofMatrix.symm htp
      simpa only [ofMatrix_symm_sum, CStarMatrix.ofMatrix_symm_mul, ofMatrix_symm_conjTranspose,
        ofMatrix_symm_one] using htp'
    simp_rw [hones, Matrix.piKronecker_one]
  · have hstd (σ τ : ∀ j, α j) :
        multipartiteLinearMap Φ (CStarMatrix.stdBasis σ τ) =
          CStarMatrix.schrodingerKrausMap K (CStarMatrix.stdBasis σ τ) := by
      have hbasis : CStarMatrix.stdBasis σ τ =
          CStarMatrix.ofMatrix (Matrix.piKronecker fun j ↦
            CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis (σ j) (τ j))) := by
        rw [CStarMatrix.stdBasis_def, stdBasis_pi_eq_piKronecker]
        rfl
      rw [hbasis, multipartiteLinearMap_piKronecker]
      ext σ' τ'
      simp only [CStarMatrix.ofMatrix_apply, Matrix.piKronecker_apply,
        CStarMatrix.ofMatrix_symm_apply, CStarMatrix.schrodingerKrausMap_apply,
        CStarMatrix.sum_apply, Equiv.apply_symm_apply]
      have hterm (k : ∀ j, α j × α j) :
          (K k * CStarMatrix.ofMatrix (Matrix.piKronecker fun j ↦
              CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis (σ j) (τ j))) *
            (K k).conjTranspose) σ' τ' =
            ∏ j : ι, (K_j j (k j) * CStarMatrix.stdBasis (σ j) (τ j) *
              (K_j j (k j)).conjTranspose) (σ' j) (τ' j) := by
        have hmat :
            CStarMatrix.ofMatrix.symm (K k * CStarMatrix.ofMatrix (Matrix.piKronecker fun j ↦
              CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis (σ j) (τ j))) *
              (K k).conjTranspose) =
            Matrix.piKronecker fun j ↦ CStarMatrix.ofMatrix.symm
              (K_j j (k j) * CStarMatrix.stdBasis (σ j) (τ j) *
                (K_j j (k j)).conjTranspose) := by
          simp only [CStarMatrix.ofMatrix_symm_mul, ofMatrix_symm_conjTranspose, K,
            Equiv.symm_apply_apply, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
        have hmat' := congrArg (fun M : Matrix (∀ j, α j) (∀ j, α j) ℂ ↦ M σ' τ') hmat
        simpa only [CStarMatrix.ofMatrix_symm_apply, Matrix.piKronecker_apply] using hmat'
      simp_rw [hterm]
      have hprod :
          (∑ k : ∀ j, α j × α j, ∏ j : ι,
            (K_j j (k j) * CStarMatrix.stdBasis (σ j) (τ j) *
              (K_j j (k j)).conjTranspose) (σ' j) (τ' j)) =
            ∏ j : ι, ∑ s : α j × α j,
              (K_j j s * CStarMatrix.stdBasis (σ j) (τ j) *
                (K_j j s).conjTranspose) (σ' j) (τ' j) :=
        (Fintype.prod_sum fun j s ↦
          (K_j j s * CStarMatrix.stdBasis (σ j) (τ j) *
            (K_j j s).conjTranspose) (σ' j) (τ' j)).symm
      rw [hprod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj := congrArg (fun Z : CStarMatrix (α j) (α j) ℂ ↦ Z (σ' j) (τ' j))
        (hK_j j (CStarMatrix.stdBasis (σ j) (τ j)))
      simpa only [QuantumChannel.toCP_apply, CStarMatrix.sum_apply] using hj
    rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_smul, map_smul, hstd σ τ]

/-- Multipartite tensor product channel `⨂ j, Φ j` as a `QuantumChannel`. -/
def multipartiteChannel (Φ : ∀ j, QuantumChannel (α j) (α j)) :
    QuantumChannel (∀ j, α j) (∀ j, α j) :=
  ⟨{ toLinearMap := multipartiteLinearMap Φ
     map_cstarMatrix_nonneg' := fun l M hM ↦ by
       obtain ⟨K, _, hK⟩ := multipartiteLinearMap_eq_schrodingerKraus Φ
       have hmap : M.map (multipartiteLinearMap Φ) = M.map (CStarMatrix.schrodingerKrausMap K) := by
         ext p q i j
         exact congrArg (fun Z : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ ↦ Z i j) (hK (M p q))
       exact hmap ▸ (CStarMatrix.schrodingerKrausMap K).map_cstarMatrix_nonneg' l M hM },
   fun X ↦ by
     obtain ⟨K, htp, hK⟩ := multipartiteLinearMap_eq_schrodingerKraus Φ
     change CStarMatrix.trace (multipartiteLinearMap Φ X) = CStarMatrix.trace X
     rw [hK X]
     exact (isTracePreserving_schrodingerKrausMap_iff K).mpr htp X⟩

/-- Definitional expansion of `multipartiteChannel` on any matrix `X`. -/
theorem multipartiteChannel_apply (Φ : ∀ j, QuantumChannel (α j) (α j))
    (X : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) :
    multipartiteChannel Φ X = multipartiteLinearMap Φ X := by rfl

/-- Action of `multipartiteChannel Φ` on a Kronecker product `piKronecker M`. -/
@[simp]
theorem multipartiteChannel_piKronecker (Φ : ∀ j, QuantumChannel (α j) (α j))
    (M : ∀ j, Matrix (α j) (α j) ℂ) :
    multipartiteChannel Φ (CStarMatrix.ofMatrix (Matrix.piKronecker M)) =
      CStarMatrix.ofMatrix (Matrix.piKronecker fun j ↦
        CStarMatrix.ofMatrix.symm (Φ j (CStarMatrix.ofMatrix (M j)))) := by
  rw [multipartiteChannel_apply]
  exact multipartiteLinearMap_piKronecker Φ M

/-- Multipartite envariance condition: `(⨂ j, Φ j)(ρ) = ρ`. -/
def IsMultipartiteEnvariance (ρ : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ)
    (Φ : ∀ j, QuantumChannel (α j) (α j)) : Prop :=
  multipartiteChannel Φ ρ = ρ

/-- Definitional unfolding of `IsMultipartiteEnvariance`. -/
theorem isMultipartiteEnvariance_def (ρ : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ)
    (Φ : ∀ j, QuantumChannel (α j) (α j)) :
    IsMultipartiteEnvariance ρ Φ = (multipartiteChannel Φ ρ = ρ) := by rfl

/-- Characterization of `IsMultipartiteEnvariance`. -/
@[simp, grind =]
theorem isMultipartiteEnvariance_iff {ρ : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ}
    {Φ : ∀ j, QuantumChannel (α j) (α j)} :
    IsMultipartiteEnvariance ρ Φ ↔ multipartiteChannel Φ ρ = ρ := by rfl

/-- Multipartite quantum mutual information `I(ρ) = ∑ j, S(marginal j ρ) - S(ρ)` (Eq. `(469)`). -/
def multipartiteMutualInfo (ρ : Matrix (∀ j, α j) (∀ j, α j) ℂ) : ℝ :=
  (∑ j : ι, (Matrix.marginal j ρ).vonNeumannEntropy) - ρ.vonNeumannEntropy

/-- Definitional unfolding of `multipartiteMutualInfo`. -/
theorem multipartiteMutualInfo_def (ρ : Matrix (∀ j, α j) (∀ j, α j) ℂ) :
    multipartiteMutualInfo ρ =
      (∑ j : ι, (Matrix.marginal j ρ).vonNeumannEntropy) - ρ.vonNeumannEntropy := by rfl

end Multipartite

/-! ### Section 4: POVMs, Classical Correlations, and Quantum Discord (Appendix A) -/

section Discord

/-- Measurement outcome probability `p_a = Tr[(A_a† A_a ⊗ I_E) ρ]` (Eq. `(769)`). -/
def povmOutcomeProb {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) (A : Matrix s s ℂ) : ℝ :=
  Complex.re (((Aᴴ * A) ⊗ₖ (1 : Matrix e e ℂ)) * ρ).trace

/-- Definitional unfolding of `povmOutcomeProb`. -/
theorem povmOutcomeProb_def {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) (A : Matrix s s ℂ) :
    povmOutcomeProb ρ A =
      Complex.re (((Aᴴ * A) ⊗ₖ (1 : Matrix e e ℂ)) * ρ).trace := by rfl

/-- Post-measurement conditional state on subsystem `E`:
`ρ_{E | A} = Tr_S[(A ⊗ I_E) ρ (A† ⊗ I_E)] / p_a` (with partial trace over `S`, repairing Eq.
`(773)`). -/
def postMeasurementState {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) (A : Matrix s s ℂ) : Matrix e e ℂ :=
  (povmOutcomeProb ρ A : ℂ)⁻¹ •
    Matrix.partialTraceLeft
      ((A ⊗ₖ (1 : Matrix e e ℂ)) * ρ * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ)))

/-- Definitional unfolding of `postMeasurementState`. -/
theorem postMeasurementState_def {s e : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) (A : Matrix s s ℂ) :
    postMeasurementState ρ A =
      (povmOutcomeProb ρ A : ℂ)⁻¹ •
        Matrix.partialTraceLeft
          ((A ⊗ₖ (1 : Matrix e e ℂ)) * ρ * (Aᴴ ⊗ₖ (1 : Matrix e e ℂ))) := by rfl

/-- Conditional entropy of `E` given a finite POVM `{A_a}` on `S`:
`∑ a, p_a * S(ρ_{E | A_a})`. -/
def povmConditionalEntropy {s e ι : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    [Fintype ι] (ρ : Matrix (s × e) (s × e) ℂ) (A : ι → Matrix s s ℂ) : ℝ :=
  ∑ a : ι, povmOutcomeProb ρ (A a) * (postMeasurementState ρ (A a)).vonNeumannEntropy

/-- Definitional unfolding of `povmConditionalEntropy`. -/
theorem povmConditionalEntropy_def {s e ι : Type*} [Fintype s] [Fintype e] [DecidableEq e]
    [Fintype ι] (ρ : Matrix (s × e) (s × e) ℂ) (A : ι → Matrix s s ℂ) :
    povmConditionalEntropy ρ A =
      ∑ a : ι, povmOutcomeProb ρ (A a) * (postMeasurementState ρ (A a)).vonNeumannEntropy := by rfl

/-- Classical correlations `J_{S → E}(ρ) = S(ρ_E) - inf_{{A_a}} ∑ a, p_a S(ρ_{E | A_a})`
over complete POVMs `{A_a}` on `S` (Eq. `(765)`). -/
def classicalCorrelation {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) : ℝ :=
  ρ.partialTraceLeft.vonNeumannEntropy -
    sInf { x : ℝ | ∃ (m : ℕ) (A : Fin m → Matrix s s ℂ),
      (∑ a, (A a)ᴴ * A a = 1) ∧ x = povmConditionalEntropy ρ A }

/-- Definitional unfolding of `classicalCorrelation`. -/
theorem classicalCorrelation_def {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    [DecidableEq e] (ρ : Matrix (s × e) (s × e) ℂ) :
    classicalCorrelation ρ =
      ρ.partialTraceLeft.vonNeumannEntropy -
        sInf { x : ℝ | ∃ (m : ℕ) (A : Fin m → Matrix s s ℂ),
          (∑ a, (A a)ᴴ * A a = 1) ∧ x = povmConditionalEntropy ρ A } := by rfl

/-- Quantum discord `D_{S → E}(ρ) = I(ρ) - J_{S → E}(ρ)` (Eq. `(761)`). -/
def quantumDiscord {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) : ℝ :=
  Matrix.quantumMutualInfo ρ - classicalCorrelation ρ

/-- Definitional unfolding of `quantumDiscord`. -/
theorem quantumDiscord_def {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) :
    quantumDiscord ρ = Matrix.quantumMutualInfo ρ - classicalCorrelation ρ := by rfl

/-- Bipartite subsystem swap `ρ ↦ ρ.submatrix (Equiv.prodComm e s) (Equiv.prodComm e s)` mapping
matrices on `s × e` to `e × s`. -/
def swapMatrix {s e : Type*} (ρ : Matrix (s × e) (s × e) ℂ) : Matrix (e × s) (e × s) ℂ :=
  ρ.submatrix (Equiv.prodComm e s) (Equiv.prodComm e s)

/-- Definitional unfolding of `swapMatrix`. -/
theorem swapMatrix_def {s e : Type*} (ρ : Matrix (s × e) (s × e) ℂ) :
    swapMatrix ρ = ρ.submatrix (Equiv.prodComm e s) (Equiv.prodComm e s) := by rfl

/-- Entrywise evaluation of `swapMatrix`. -/
@[simp, grind =]
theorem swapMatrix_apply {s e : Type*} (ρ : Matrix (s × e) (s × e) ℂ) (a b : e × s) :
    swapMatrix ρ a b = ρ (a.2, a.1) (b.2, b.1) := by rfl

/-- Applying `swapMatrix` twice is the identity. -/
@[simp]
theorem swapMatrix_swapMatrix {s e : Type*} (ρ : Matrix (s × e) (s × e) ℂ) :
    swapMatrix (swapMatrix ρ) = ρ := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

/-- Left partial trace of `swapMatrix ρ` equals `ρ.partialTraceRight`. -/
@[simp]
theorem partialTraceLeft_swapMatrix {s e : Type*} [Fintype e]
    (ρ : Matrix (s × e) (s × e) ℂ) :
    (swapMatrix ρ).partialTraceLeft = ρ.partialTraceRight := by
  ext i j; simp [Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply]

/-- Right partial trace of `swapMatrix ρ` equals `ρ.partialTraceLeft`. -/
@[simp]
theorem partialTraceRight_swapMatrix {s e : Type*} [Fintype s]
    (ρ : Matrix (s × e) (s × e) ℂ) :
    (swapMatrix ρ).partialTraceRight = ρ.partialTraceLeft := by
  ext i j; simp [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]

/-- Quantum mutual information is invariant under `swapMatrix`. -/
@[simp]
theorem quantumMutualInfo_swapMatrix {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (ρ : Matrix (s × e) (s × e) ℂ) :
    (swapMatrix ρ).quantumMutualInfo = ρ.quantumMutualInfo := by
  rw [Matrix.quantumMutualInfo_def, Matrix.quantumMutualInfo_def, partialTraceRight_swapMatrix,
    partialTraceLeft_swapMatrix, swapMatrix_def, Matrix.vonNeumannEntropy_submatrix_equiv]
  ring

/-- Right-to-left measurement outcome probability `p_b = Tr[(I_S ⊗ B_b† B_b) ρ]` for POVM
element `B` on subsystem `E` (`outputFinal.tex:778`). -/
def povmOutcomeProbRight {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    (ρ : Matrix (s × e) (s × e) ℂ) (B : Matrix e e ℂ) : ℝ :=
  Complex.re (((1 : Matrix s s ℂ) ⊗ₖ (Bᴴ * B)) * ρ).trace

/-- Definitional unfolding of `povmOutcomeProbRight`. -/
theorem povmOutcomeProbRight_def {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    (ρ : Matrix (s × e) (s × e) ℂ) (B : Matrix e e ℂ) :
    povmOutcomeProbRight ρ B =
      Complex.re (((1 : Matrix s s ℂ) ⊗ₖ (Bᴴ * B)) * ρ).trace := by rfl

/-- Right-to-left post-measurement conditional state on subsystem `S`:
`ρ_{S | B_b} = Tr_E[(I_S ⊗ B_b) ρ (I_S ⊗ B_b†)] / p_b` (`outputFinal.tex:778`). -/
def postMeasurementStateRight {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    (ρ : Matrix (s × e) (s × e) ℂ) (B : Matrix e e ℂ) : Matrix s s ℂ :=
  (povmOutcomeProbRight ρ B : ℂ)⁻¹ •
    Matrix.partialTraceRight
      (((1 : Matrix s s ℂ) ⊗ₖ B) * ρ * ((1 : Matrix s s ℂ) ⊗ₖ Bᴴ))

/-- Definitional unfolding of `postMeasurementStateRight`. -/
theorem postMeasurementStateRight_def {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    (ρ : Matrix (s × e) (s × e) ℂ) (B : Matrix e e ℂ) :
    postMeasurementStateRight ρ B =
      (povmOutcomeProbRight ρ B : ℂ)⁻¹ •
        Matrix.partialTraceRight
          (((1 : Matrix s s ℂ) ⊗ₖ B) * ρ * ((1 : Matrix s s ℂ) ⊗ₖ Bᴴ)) := by rfl

/-- Conditional entropy of `S` given a finite POVM `{B_b}` on `E`:
`∑ b, p_b * S(ρ_{S | B_b})`. -/
def povmConditionalEntropyRight {s e ι : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    [Fintype ι] (ρ : Matrix (s × e) (s × e) ℂ) (B : ι → Matrix e e ℂ) : ℝ :=
  ∑ b : ι, povmOutcomeProbRight ρ (B b) * (postMeasurementStateRight ρ (B b)).vonNeumannEntropy

/-- Definitional unfolding of `povmConditionalEntropyRight`. -/
theorem povmConditionalEntropyRight_def {s e ι : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    [Fintype ι] (ρ : Matrix (s × e) (s × e) ℂ) (B : ι → Matrix e e ℂ) :
    povmConditionalEntropyRight ρ B =
      ∑ b : ι, povmOutcomeProbRight ρ (B b) *
        (postMeasurementStateRight ρ (B b)).vonNeumannEntropy := by rfl

/-- Right-to-left classical correlations
`J_{E → S}(ρ) = S(ρ_S) - inf_{{B_b}} ∑ b, p_b S(ρ_{S | B_b})` over complete POVMs `{B_b}` on `E`
(`outputFinal.tex:778`). -/
def classicalCorrelationRight {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (ρ : Matrix (s × e) (s × e) ℂ) : ℝ :=
  ρ.partialTraceRight.vonNeumannEntropy -
    sInf { x : ℝ | ∃ (m : ℕ) (B : Fin m → Matrix e e ℂ),
      (∑ b, (B b)ᴴ * B b = 1) ∧ x = povmConditionalEntropyRight ρ B }

/-- Definitional unfolding of `classicalCorrelationRight`. -/
theorem classicalCorrelationRight_def {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (ρ : Matrix (s × e) (s × e) ℂ) :
    classicalCorrelationRight ρ =
      ρ.partialTraceRight.vonNeumannEntropy -
        sInf { x : ℝ | ∃ (m : ℕ) (B : Fin m → Matrix e e ℂ),
          (∑ b, (B b)ᴴ * B b = 1) ∧ x = povmConditionalEntropyRight ρ B } := by rfl

/-- Right-to-left quantum discord `D_{E → S}(ρ) = I(ρ) - J_{E → S}(ρ)` (`outputFinal.tex:778`). -/
def quantumDiscordRight {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) : ℝ :=
  Matrix.quantumMutualInfo ρ - classicalCorrelationRight ρ

/-- Definitional unfolding of `quantumDiscordRight`. -/
theorem quantumDiscordRight_def {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (ρ : Matrix (s × e) (s × e) ℂ) :
    quantumDiscordRight ρ = Matrix.quantumMutualInfo ρ - classicalCorrelationRight ρ := by rfl

private lemma swapMatrix_mul {s e : Type*} [Fintype s] [Fintype e]
    (M N : Matrix (s × e) (s × e) ℂ) :
    swapMatrix (M * N) = swapMatrix M * swapMatrix N := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp only [swapMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma swapMatrix_kronecker {s e : Type*} (A : Matrix s s ℂ) (B : Matrix e e ℂ) :
    swapMatrix (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp [swapMatrix_apply, Matrix.kroneckerMap_apply, mul_comm]

private lemma trace_swapMatrix {s e : Type*} [Fintype s] [Fintype e]
    (M : Matrix (s × e) (s × e) ℂ) :
    (swapMatrix M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, swapMatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- `povmOutcomeProbRight ρ B` equals `povmOutcomeProb (swapMatrix ρ) B`. -/
theorem povmOutcomeProbRight_eq_swapMatrix {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    (ρ : Matrix (s × e) (s × e) ℂ) (B : Matrix e e ℂ) :
    povmOutcomeProbRight ρ B = povmOutcomeProb (swapMatrix ρ) B := by
  rw [povmOutcomeProbRight_def, povmOutcomeProb_def,
    ← trace_swapMatrix (((1 : Matrix s s ℂ) ⊗ₖ (Bᴴ * B)) * ρ), swapMatrix_mul,
    swapMatrix_kronecker]

/-- `postMeasurementStateRight ρ B` equals `postMeasurementState (swapMatrix ρ) B`. -/
theorem postMeasurementStateRight_eq_swapMatrix {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] (ρ : Matrix (s × e) (s × e) ℂ) (B : Matrix e e ℂ) :
    postMeasurementStateRight ρ B = postMeasurementState (swapMatrix ρ) B := by
  rw [postMeasurementStateRight_def, postMeasurementState_def, povmOutcomeProbRight_eq_swapMatrix,
    ← partialTraceLeft_swapMatrix (((1 : Matrix s s ℂ) ⊗ₖ B) * ρ * ((1 : Matrix s s ℂ) ⊗ₖ Bᴴ)),
    swapMatrix_mul, swapMatrix_mul, swapMatrix_kronecker, swapMatrix_kronecker]

/-- `povmConditionalEntropyRight ρ B` equals `povmConditionalEntropy (swapMatrix ρ) B`. -/
theorem povmConditionalEntropyRight_eq_swapMatrix {s e ι : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [Fintype ι] (ρ : Matrix (s × e) (s × e) ℂ) (B : ι → Matrix e e ℂ) :
    povmConditionalEntropyRight ρ B = povmConditionalEntropy (swapMatrix ρ) B := by
  simp only [povmConditionalEntropyRight_def, povmConditionalEntropy_def,
    povmOutcomeProbRight_eq_swapMatrix, postMeasurementStateRight_eq_swapMatrix]

/-- `classicalCorrelationRight ρ` equals `classicalCorrelation (swapMatrix ρ)`. -/
theorem classicalCorrelationRight_eq_classicalCorrelation_swapMatrix {s e : Type*} [Fintype s]
    [Fintype e] [DecidableEq s] [DecidableEq e] (ρ : Matrix (s × e) (s × e) ℂ) :
    classicalCorrelationRight ρ = classicalCorrelation (swapMatrix ρ) := by
  simp only [classicalCorrelationRight_def, classicalCorrelation_def, partialTraceLeft_swapMatrix,
    povmConditionalEntropyRight_eq_swapMatrix]

/-- `quantumDiscordRight ρ` equals `quantumDiscord (swapMatrix ρ)`. -/
theorem quantumDiscordRight_eq_quantumDiscord_swapMatrix {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (ρ : Matrix (s × e) (s × e) ℂ) :
    quantumDiscordRight ρ = quantumDiscord (swapMatrix ρ) := by
  rw [quantumDiscordRight_def, quantumDiscord_def, quantumMutualInfo_swapMatrix,
    classicalCorrelationRight_eq_classicalCorrelation_swapMatrix]

end Discord

end Papers.arxiv_2503_10400
