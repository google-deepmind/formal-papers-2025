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
public import PaperLib.Topology.Grassmannian.GapMetric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normal

/-!
# Complex Grassmann Projectors and Unitary Block Diagonalization (Section 3.1a)

Formalization under standard Lean axioms of the complex Grassmann manifold
`\mathrm{Gr}_{\mathbb{C}}(r, n)` as rank-`r` Hermitian idempotent matrices, its canonical
identification with `TauCeti.finiteGrassmannian ℂ r n`, its tangent space `T_γ \mathcal{M}`,
simultaneous unitary block diagonalization of commuting Hermitian matrices, and the
block-off-diagonal parametrization `T_γ \mathcal{M} ≃ₗ[ℝ] \mathbb{C}^{r × m}`
(`arXiv:2506.16420v2`, Section 3.1 & Eq. `eq:diag_H*`).

## Main declarations

* `GrassmannProjector`, `finiteGrassmannianEquivProjector`, `grassmannTangentSpace`.
* `blockProj`, `blockMatrix`, `exists_unitary_block_diag`, `exists_unitary_simul_diag_of_commute`.
* `mem_grassmannTangentSpace_iff_block`, `grassmannTangentBlockEquiv`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.1
  (`\label{subsec:geo_Grassmann}`, lines 408–445) and Eq. (`\label{eq:diag_H*}`, lines 518–521).

## Formalization Notes

None.
-/
@[expose] public section
namespace Papers.arxiv_2506_16420
open Complex Matrix
open scoped Matrix.Norms.Frobenius
section GrassmannManifold

/-- Complex Grassmann manifold $\mathrm{Gr}_{\mathbb{C}}(r, n)$ realized as Hermitian idempotent
$n \times n$ complex matrices of trace $r$. -/
abbrev GrassmannProjector (r n : ℕ) : Type :=
  { γ : Matrix (Fin n) (Fin n) ℂ // γ.IsHermitian ∧ γ * γ = γ ∧ γ.trace = (r : ℂ) }

namespace GrassmannProjector
variable {r n : ℕ}
theorem ext {γ₁ γ₂ : GrassmannProjector r n} (h : γ₁.1 = γ₂.1) : γ₁ = γ₂ := Subtype.ext h
@[simp] theorem isHermitian (γ : GrassmannProjector r n) : γ.1.IsHermitian := γ.2.1
@[simp] theorem star_eq (γ : GrassmannProjector r n) : star γ.1 = γ.1 := γ.2.1
@[simp] theorem conjTranspose_eq (γ : GrassmannProjector r n) : γ.1ᴴ = γ.1 := γ.2.1
@[simp] theorem mul_self (γ : GrassmannProjector r n) : γ.1 * γ.1 = γ.1 := γ.2.2.1
@[simp] theorem trace (γ : GrassmannProjector r n) : γ.1.trace = (r : ℂ) := γ.2.2.2
theorem one_sub_isHermitian (γ : GrassmannProjector r n) :
    (1 - γ.1).IsHermitian := by simp [Matrix.IsHermitian]
@[simp] theorem one_sub_mul_self (γ : GrassmannProjector r n) :
    (1 - γ.1) * (1 - γ.1) = 1 - γ.1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, γ.mul_self]; abel
@[simp] theorem mul_one_sub (γ : GrassmannProjector r n) :
    γ.1 * (1 - γ.1) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, γ.mul_self, sub_self]
@[simp] theorem one_sub_mul (γ : GrassmannProjector r n) :
    (1 - γ.1) * γ.1 = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, γ.mul_self, sub_self]
end GrassmannProjector

private theorem trace_toEuclideanCLM_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).toLinearMap = A.trace := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.trace_toLin_eq _ _

private theorem mem_projectorLocus_toEuclideanCLM_iff {r n : ℕ} (γ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) γ ∈
        TauCeti.finiteGrassmannian.projectorLocus ℂ r n ↔
      γ.IsHermitian ∧ γ * γ = γ ∧ γ.trace = (r : ℂ) := by
  rw [TauCeti.finiteGrassmannian.mem_projectorLocus_iff]
  set P := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) γ
  have hidem : IsIdempotentElem P ↔ γ * γ = γ := by
    simp only [IsIdempotentElem]; rw [← map_mul]
    exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective.eq_iff
  have hsa : IsSelfAdjoint P ↔ γ.IsHermitian := by
    rw [IsSelfAdjoint, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star]
    exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective.eq_iff
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have h1' := hidem.1 h1; refine ⟨hsa.1 h2, h1', ?_⟩
    have hproj := (LinearMap.IsIdempotentElem.isProj_range _
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap h1)).trace
    rwa [trace_toEuclideanCLM_eq, h3] at hproj
  · have h1' := hidem.2 h2; refine ⟨h1', hsa.2 h1, ?_⟩
    have hproj := (LinearMap.IsIdempotentElem.isProj_range _
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap h1')).trace
    rw [trace_toEuclideanCLM_eq, h3] at hproj; exact Nat.cast_injective hproj.symm

/-- Canonical equivalence between `TauCeti.finiteGrassmannian ℂ r n` and `GrassmannProjector r n`.
-/
noncomputable def finiteGrassmannianEquivProjector (r n : ℕ) :
    TauCeti.finiteGrassmannian ℂ r n ≃ GrassmannProjector r n :=
  TauCeti.finiteGrassmannian.projectorLocusHomeomorph.toEquiv.trans
    { toFun := fun P ↦ ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm P.1,
        by exact (mem_projectorLocus_toEuclideanCLM_iff _).1 (by simp)⟩
      invFun := fun γ ↦ ⟨Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) γ.1,
        by exact (mem_projectorLocus_toEuclideanCLM_iff γ.1).2 γ.2⟩
      left_inv := fun P ↦ by ext1; simp
      right_inv := fun γ ↦ by ext1; simp }

@[simp] theorem toEuclideanCLM_finiteGrassmannianEquivProjector {r n : ℕ}
    (V : TauCeti.finiteGrassmannian ℂ r n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (finiteGrassmannianEquivProjector r n V).1 =
      TauCeti.finiteGrassmannian.starProjectionMap V := by simp [finiteGrassmannianEquivProjector]

@[simp] theorem starProjectionMap_finiteGrassmannianEquivProjector_symm {r n : ℕ}
    (γ : GrassmannProjector r n) : TauCeti.finiteGrassmannian.starProjectionMap
      ((finiteGrassmannianEquivProjector r n).symm γ) =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) γ.1 := by
  have h := congrArg (fun γ' ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) γ'.1)
    ((finiteGrassmannianEquivProjector r n).apply_symm_apply γ)
  simpa only [toEuclideanCLM_finiteGrassmannianEquivProjector] using h

/-- Unitary equivariance of `finiteGrassmannianEquivProjector`: `U • V` maps to `U γ U^*`. -/
theorem finiteGrassmannianEquivProjector_unitary_smul {r n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (V : TauCeti.finiteGrassmannian ℂ r n) :
    (finiteGrassmannianEquivProjector r n (U • V)).1 =
      U.1 * (finiteGrassmannianEquivProjector r n V).1 * star U.1 := by
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) _ =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) _
  rw [toEuclideanCLM_finiteGrassmannianEquivProjector,
    ← TauCeti.finiteGrassmannian.mapLinearIsometryEquiv_unitary,
    TauCeti.finiteGrassmannian.starProjectionMap_mapLinearIsometryEquiv_unitary,
    map_mul, map_mul, toEuclideanCLM_finiteGrassmannianEquivProjector]; rfl

/-- Orthogonal complement duality under `finiteGrassmannianEquivProjector`. -/
theorem finiteGrassmannianEquivProjector_orthogonal {r n : ℕ}
    (V : TauCeti.finiteGrassmannian ℂ r n) :
    (finiteGrassmannianEquivProjector (n - r) n V.orthogonal).1 =
      1 - (finiteGrassmannianEquivProjector r n V).1 := by
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) _ =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) _
  rw [toEuclideanCLM_finiteGrassmannianEquivProjector,
    TauCeti.finiteGrassmannian.starProjectionMap_orthogonal, map_sub, map_one,
    toEuclideanCLM_finiteGrassmannianEquivProjector]

theorem GrassmannProjector.rank_le {r n : ℕ} (γ : GrassmannProjector r n) : r ≤ n :=
  TauCeti.finiteGrassmannian.nonempty_iff_le.1 ⟨(finiteGrassmannianEquivProjector r n).symm γ⟩

/-- Tangent space $T_\gamma \mathcal{M} = \{ Q \in \mathbb{C}^{n \times n}_{\mathrm{herm}} \mid
\gamma Q + Q \gamma = Q \}$ to the complex Grassmann manifold at $\gamma$. -/
def grassmannTangentSpace {r n : ℕ} (γ : GrassmannProjector r n) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := { Q : Matrix (Fin n) (Fin n) ℂ | Q.IsHermitian ∧ γ.1 * Q + Q * γ.1 = Q }
  zero_mem' := by exact ⟨Matrix.isHermitian_zero, by simp⟩
  add_mem' {Q₁ Q₂} h₁ h₂ := by
    refine ⟨h₁.1.add h₂.1, ?_⟩; rw [Matrix.mul_add, Matrix.add_mul]
    calc γ.1 * Q₁ + γ.1 * Q₂ + (Q₁ * γ.1 + Q₂ * γ.1)
        = (γ.1 * Q₁ + Q₁ * γ.1) + (γ.1 * Q₂ + Q₂ * γ.1) := by abel
      _ = Q₁ + Q₂ := by rw [h₁.2, h₂.2]
  smul_mem' c {Q} h := by
    refine ⟨by simpa [Matrix.IsHermitian] using congrArg ((c : ℂ) • ·) h.1, ?_⟩
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c Q, Matrix.mul_smul, Matrix.smul_mul,
      ← smul_add, h.2]

@[simp] theorem mem_grassmannTangentSpace_iff {r n : ℕ} {γ : GrassmannProjector r n}
    {Q : Matrix (Fin n) (Fin n) ℂ} :
    Q ∈ grassmannTangentSpace γ ↔ Q.IsHermitian ∧ γ.1 * Q + Q * γ.1 = Q := Iff.rfl
theorem mem_grassmannTangentSpace_iff_mul_one_sub {r n : ℕ} {γ : GrassmannProjector r n}
    {Q : Matrix (Fin n) (Fin n) ℂ} :
    Q ∈ grassmannTangentSpace γ ↔ Q.IsHermitian ∧ γ.1 * Q = Q * (1 - γ.1) :=
  and_congr_right fun _ ↦ by rw [Matrix.mul_sub, Matrix.mul_one, eq_sub_iff_add_eq]
theorem mem_grassmannTangentSpace_iff_one_sub_mul {r n : ℕ} {γ : GrassmannProjector r n}
    {Q : Matrix (Fin n) (Fin n) ℂ} :
    Q ∈ grassmannTangentSpace γ ↔ Q.IsHermitian ∧ (1 - γ.1) * Q = Q * γ.1 :=
  and_congr_right fun _ ↦ by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add, add_comm, eq_comm]

namespace grassmannTangentSpace
variable {r n : ℕ} {γ : GrassmannProjector r n}
@[simp] theorem isHermitian (Q : grassmannTangentSpace γ) : Q.1.IsHermitian := Q.2.1
@[simp] theorem star_eq (Q : grassmannTangentSpace γ) : star Q.1 = Q.1 := Q.2.1
@[simp] theorem conjTranspose_eq (Q : grassmannTangentSpace γ) : Q.1ᴴ = Q.1 := Q.2.1
theorem proj_mul_add_mul_proj (Q : grassmannTangentSpace γ) : γ.1 * Q.1 + Q.1 * γ.1 = Q.1 := Q.2.2
theorem proj_mul_eq (Q : grassmannTangentSpace γ) : γ.1 * Q.1 = Q.1 * (1 - γ.1) :=
  (mem_grassmannTangentSpace_iff_mul_one_sub.1 Q.2).2
theorem one_sub_mul_eq (Q : grassmannTangentSpace γ) : (1 - γ.1) * Q.1 = Q.1 * γ.1 :=
  (mem_grassmannTangentSpace_iff_one_sub_mul.1 Q.2).2
@[simp] theorem proj_mul_proj (Q : grassmannTangentSpace γ) : γ.1 * Q.1 * γ.1 = 0 := by
  rw [proj_mul_eq Q, Matrix.mul_assoc, γ.one_sub_mul, Matrix.mul_zero]
@[simp] theorem one_sub_mul_one_sub (Q : grassmannTangentSpace γ) :
    (1 - γ.1) * Q.1 * (1 - γ.1) = 0 := by
  rw [one_sub_mul_eq Q, Matrix.mul_assoc, γ.mul_one_sub, Matrix.mul_zero]
end grassmannTangentSpace

end GrassmannManifold

/-! ### 2. Unitary Block Diagonalization and Tangent Space Parametrization -/

section BlockDiagonalization

/-- Index equivalence `Fin r ⊕ Fin m ≃ Fin n` when `r + m = n`. -/
def blockSumEquiv {r m n : ℕ} (h : r + m = n) : Fin r ⊕ Fin m ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- $n \times n$ block matrix constructed from blocks of sizes $r$ and $m$ with $r + m = n$. -/
def blockMatrix {r m n : ℕ} (h : r + m = n) (A : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin m) ℂ) (C : Matrix (Fin m) (Fin r) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex (blockSumEquiv h) (blockSumEquiv h) (Matrix.fromBlocks A B C D)

theorem blockMatrix_def {r m n : ℕ} (h : r + m = n) (A : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin m) ℂ) (C : Matrix (Fin m) (Fin r) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) :
    blockMatrix h A B C D =
      Matrix.reindex (blockSumEquiv h) (blockSumEquiv h) (Matrix.fromBlocks A B C D) := rfl

/-- Standard rank-$r$ diagonal projector $\mathrm{blockDiag}(I_r, 0_m)$. -/
def blockProj (r m : ℕ) {n : ℕ} (h : r + m = n) : Matrix (Fin n) (Fin n) ℂ :=
  blockMatrix h (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 (0 : Matrix (Fin m) (Fin m) ℂ)

theorem blockProj_def (r m : ℕ) {n : ℕ} (h : r + m = n) :
    blockProj r m h =
      blockMatrix h (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 (0 : Matrix (Fin m) (Fin m) ℂ) := rfl

@[simp] theorem blockMatrix_mul {r m n : ℕ} (h : r + m = n)
    (A₁ A₂ : Matrix (Fin r) (Fin r) ℂ) (B₁ B₂ : Matrix (Fin r) (Fin m) ℂ)
    (C₁ C₂ : Matrix (Fin m) (Fin r) ℂ) (D₁ D₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockMatrix h A₁ B₁ C₁ D₁ * blockMatrix h A₂ B₂ C₂ D₂ = blockMatrix h (A₁ * A₂ + B₁ * C₂)
      (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  simp only [blockMatrix, Matrix.reindex_apply]; rw [← Matrix.fromBlocks_multiply]
  exact Matrix.submatrix_mul_equiv (Matrix.fromBlocks A₁ B₁ C₁ D₁)
    (Matrix.fromBlocks A₂ B₂ C₂ D₂) (blockSumEquiv h).symm (blockSumEquiv h).symm
    (blockSumEquiv h).symm
@[simp] theorem blockMatrix_add {r m n : ℕ} (h : r + m = n)
    (A₁ A₂ : Matrix (Fin r) (Fin r) ℂ) (B₁ B₂ : Matrix (Fin r) (Fin m) ℂ)
    (C₁ C₂ : Matrix (Fin m) (Fin r) ℂ) (D₁ D₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockMatrix h A₁ B₁ C₁ D₁ + blockMatrix h A₂ B₂ C₂ D₂ =
      blockMatrix h (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext a b; obtain ⟨sa, rfl⟩ := (blockSumEquiv h).surjective a
  obtain ⟨sb, rfl⟩ := (blockSumEquiv h).surjective b; rcases sa <;> rcases sb <;> simp [blockMatrix]
@[simp] theorem blockMatrix_sub {r m n : ℕ} (h : r + m = n)
    (A₁ A₂ : Matrix (Fin r) (Fin r) ℂ) (B₁ B₂ : Matrix (Fin r) (Fin m) ℂ)
    (C₁ C₂ : Matrix (Fin m) (Fin r) ℂ) (D₁ D₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockMatrix h A₁ B₁ C₁ D₁ - blockMatrix h A₂ B₂ C₂ D₂ =
      blockMatrix h (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext a b; obtain ⟨sa, rfl⟩ := (blockSumEquiv h).surjective a
  obtain ⟨sb, rfl⟩ := (blockSumEquiv h).surjective b; rcases sa <;> rcases sb <;> simp [blockMatrix]
@[simp] theorem blockMatrix_smul {r m n : ℕ} (h : r + m = n) (c : ℂ)
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin r) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) :
    c • blockMatrix h A B C D = blockMatrix h (c • A) (c • B) (c • C) (c • D) := by
  ext a b; obtain ⟨sa, rfl⟩ := (blockSumEquiv h).surjective a
  obtain ⟨sb, rfl⟩ := (blockSumEquiv h).surjective b; rcases sa <;> rcases sb <;> simp [blockMatrix]
@[simp] theorem conjTranspose_blockMatrix {r m n : ℕ} (h : r + m = n)
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin r) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) :
    (blockMatrix h A B C D)ᴴ = blockMatrix h Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext a b; obtain ⟨sa, rfl⟩ := (blockSumEquiv h).surjective a
  obtain ⟨sb, rfl⟩ := (blockSumEquiv h).surjective b; rcases sa <;> rcases sb <;> simp [blockMatrix]
@[simp] theorem trace_blockMatrix {r m n : ℕ} (h : r + m = n)
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin r) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) :
    (blockMatrix h A B C D).trace = A.trace + D.trace := by
  simp only [blockMatrix, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp (blockSumEquiv h).symm (fun x ↦ Matrix.fromBlocks A B C D x x),
    Fintype.sum_sum_type]; simp

/-- Non-vacuity: $\mathrm{Gr}_{\mathbb{C}}(r, n)$ is inhabited iff $r \le n$ (in particular for
all $1 \le r \le n - 1$). -/
theorem grassmannProjector_nonempty_iff_le {r n : ℕ} :
    Nonempty (GrassmannProjector r n) ↔ r ≤ n := by
  refine ⟨fun ⟨γ⟩ ↦ γ.rank_le, fun h ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨⟨blockProj r m rfl, by rw [Matrix.IsHermitian, blockProj, conjTranspose_blockMatrix]; simp,
    by simp [blockProj], by simp [blockProj]⟩⟩

private theorem star_mul_unitary_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : star U.1 * (U.1 * M * star U.1) * U.1 = M := by
  have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  simp only [Matrix.mul_assoc]; rw [hU2, Matrix.mul_one, ← Matrix.mul_assoc (star U.1) U.1, hU2,
    Matrix.one_mul]
private theorem unitary_conj_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (U.1 * A * star U.1) * (U.1 * B * star U.1) = U.1 * (A * B) * star U.1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U.1) U.1, Matrix.mem_unitaryGroup_iff'.1 U.2, Matrix.one_mul]
private theorem unitary_conj_add {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) : U.1 * A * star U.1 + U.1 * B * star U.1 =
      U.1 * (A + B) * star U.1 := by rw [← Matrix.add_mul, ← Matrix.mul_add]
private theorem unitary_conj_sub {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) : U.1 * A * star U.1 - U.1 * B * star U.1 =
      U.1 * (A - B) * star U.1 := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
private theorem unitary_conj_smul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    c • (U.1 * A * star U.1) = U.1 * (c • A) * star U.1 := by simp

private theorem diagonal_eq_blockMatrix {r m n : ℕ} (h : r + m = n) (f : Fin n → ℂ) :
    Matrix.diagonal f = blockMatrix h (Matrix.diagonal fun i ↦ f (blockSumEquiv h (Sum.inl i)))
      0 0 (Matrix.diagonal fun j ↦ f (blockSumEquiv h (Sum.inr j))) := by
  ext a b; obtain ⟨sa, rfl⟩ := (blockSumEquiv h).surjective a
  obtain ⟨sb, rfl⟩ := (blockSumEquiv h).surjective b
  simp only [blockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases sa with i | j <;> rcases sb with i' | j'
  · by_cases hii : i = i'
    · subst hii; simp
    · simp [hii, (blockSumEquiv h).injective.ne (by simp [hii] : Sum.inl i ≠ Sum.inl i')]
  · simp [(blockSumEquiv h).injective.ne (by simp : Sum.inl i ≠ Sum.inr j')]
  · simp [(blockSumEquiv h).injective.ne (by simp : Sum.inr j ≠ Sum.inl i')]
  · by_cases hjj : j = j'
    · subst hjj; simp
    · simp [hjj, (blockSumEquiv h).injective.ne (by simp [hjj] : Sum.inr j ≠ Sum.inr j')]

private theorem eq_blockMatrix_of_reindex {r m n : ℕ} (h : r + m = n)
    (M : Matrix (Fin n) (Fin n) ℂ) : ∃ (A : Matrix (Fin r) (Fin r) ℂ)
      (B : Matrix (Fin r) (Fin m) ℂ) (C : Matrix (Fin m) (Fin r) ℂ)
      (D : Matrix (Fin m) (Fin m) ℂ), M = blockMatrix h A B C D := by
  set M' := Matrix.reindex (blockSumEquiv h).symm (blockSumEquiv h).symm M
  refine ⟨M'.toBlocks₁₁, M'.toBlocks₁₂, M'.toBlocks₂₁, M'.toBlocks₂₂, ?_⟩
  simp [blockMatrix, M', Matrix.fromBlocks_toBlocks]

private noncomputable def permUnitary {n : ℕ} (τ : Fin n ≃ Fin n) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of (fun i j ↦ if τ j = i then (1 : ℂ) else 0), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, RCLike.star_def,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (τ.symm j)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : τ (τ.symm j) ≠ i := by rw [τ.apply_symm_apply]; exact Ne.symm hij
        rw [ite_eq_right_iff.2 fun h ↦ False.elim (hij h),
          ite_eq_right_iff.2 fun h ↦ False.elim (hne h), zero_mul]
    · intro k _ hk
      have hne : τ k ≠ j := fun h ↦ hk (τ.symm_apply_eq.2 (Eq.symm h)).symm; simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))⟩

private theorem star_permUnitary_mul_diagonal_mul {n : ℕ} (τ : Fin n ≃ Fin n) (f : Fin n → ℂ) :
    star (permUnitary τ).1 * Matrix.diagonal f * (permUnitary τ).1 =
      Matrix.diagonal (fun k ↦ f (τ k)) := by
  ext i j
  simp only [permUnitary, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
    Matrix.of_apply, RCLike.star_def]
  rw [Finset.sum_eq_single (τ i)]
  · rw [Finset.sum_eq_single (τ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : τ j ≠ τ i := fun h ↦ hij (τ.injective h).symm
        rw [ite_eq_right_iff.2 fun h ↦ False.elim (hij h),
          ite_eq_right_iff.2 fun h ↦ False.elim (hne h), mul_zero]
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro x _ hx; simp [hx.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Simultaneous unitary block-diagonalization of a Grassmann projector $\gamma$ and any Hermitian
matrix $H$ commuting with $\gamma$ (Eq. `eq:diag_H*`). -/
theorem exists_unitary_simul_diag_of_commute {r m n : ℕ}
    (γ : GrassmannProjector r n) (h : r + m = n) (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (hcomm : H * γ.1 - γ.1 * H = 0) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (e_r : Fin r → ℝ) (e_m : Fin m → ℝ),
      γ.1 = U.1 * blockProj r m h * star U.1 ∧
      H = U.1 * blockMatrix h (Matrix.diagonal fun i ↦ (e_r i : ℂ)) 0 0
        (Matrix.diagonal fun j ↦ (e_m j : ℂ)) * star U.1 := by
  have hnormγ : IsStarNormal γ.1 := ⟨by rw [Matrix.star_eq_conjTranspose, γ.conjTranspose_eq]⟩
  have hnormH : IsStarNormal H := ⟨by rw [Matrix.star_eq_conjTranspose, hH]⟩
  have hPair : Pairwise (fun b₁ b₂ : Bool ↦
      Commute (if b₁ then γ.1 else H) (if b₂ then γ.1 else H)) := by
    intro b₁ b₂ hb; have hEq : H * γ.1 = γ.1 * H := sub_eq_zero.1 hcomm
    cases b₁ <;> cases b₂
    · exact False.elim (hb rfl)
    · change H * γ.1 = γ.1 * H; exact hEq
    · change γ.1 * H = H * γ.1; exact hEq.symm
    · exact False.elim (hb rfl)
  obtain ⟨U₀, hU₀, d, hd⟩ := TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal
    (fun b : Bool ↦ if b then γ.1 else H) (fun b ↦ Bool.rec hnormH hnormγ b) hPair
  set dγ : Fin n → ℂ := d true; set dH : Fin n → ℂ := d false
  have hdγ : star U₀ * γ.1 * U₀ = Matrix.diagonal dγ := hd true
  have hdH : star U₀ * H * U₀ = Matrix.diagonal dH := hd false
  have hU₀_mul : U₀ * star U₀ = 1 := Matrix.mem_unitaryGroup_iff.1 hU₀
  have hdH_real : ∀ i, star (dH i) = dH i := by
    have hdiagH : (Matrix.diagonal dH).IsHermitian := by
      rw [← hdH, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.star_eq_conjTranspose U₀, Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
    intro i; simpa [Matrix.IsHermitian] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hdiagH
  have hdγ_idem : ∀ i, dγ i = 0 ∨ dγ i = 1 := by
    have hsq : Matrix.diagonal dγ * Matrix.diagonal dγ = Matrix.diagonal dγ := by
      rw [← hdγ]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₀ (star U₀), hU₀_mul, Matrix.one_mul, ← Matrix.mul_assoc γ.1 γ.1,
        γ.mul_self]
    intro i; have hi : dγ i * dγ i = dγ i := by
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hsq
    have hsub : dγ i * (dγ i - 1) = 0 := by rw [mul_sub, mul_one, hi, sub_self]
    rcases mul_eq_zero.1 hsub with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  have hcard1 : (Finset.univ.filter (fun i : Fin n ↦ dγ i = 1)).card = r := by
    have htr : (Matrix.diagonal dγ).trace = (r : ℂ) := by
      calc (Matrix.diagonal dγ).trace = (star U₀ * γ.1 * U₀).trace := by rw [hdγ]
        _ = (U₀ * (star U₀ * γ.1)).trace := Matrix.trace_mul_comm _ _
        _ = (U₀ * star U₀ * γ.1).trace := by rw [Matrix.mul_assoc]
        _ = (r : ℂ) := by rw [hU₀_mul, Matrix.one_mul, γ.trace]
    have hsum : (∑ i : Fin n, dγ i) =
        ((Finset.univ.filter (fun i : Fin n ↦ dγ i = 1)).card : ℂ) := by
      rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hdγ_idem i with hi | hi <;> simp [hi]
    rw [Matrix.trace_diagonal] at htr; exact Nat.cast_injective (hsum.symm.trans htr)
  have hcard0 : (Finset.univ.filter (fun i : Fin n ↦ ¬ dγ i = 1)).card = m := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin n ↦ dγ i = 1)
    rw [Finset.card_univ, Fintype.card_fin, hcard1] at hadd; omega
  have hcard1' : Fintype.card { i : Fin n // dγ i = 1 } = r := by
    rw [Fintype.card_subtype]; exact hcard1
  have hcard0' : Fintype.card { i : Fin n // ¬ dγ i = 1 } = m := by
    rw [Fintype.card_subtype]; exact hcard0
  let e1 : Fin r ≃ { i : Fin n // dγ i = 1 } := (Fintype.equivFinOfCardEq hcard1').symm
  let e2 : Fin m ≃ { i : Fin n // ¬ dγ i = 1 } := (Fintype.equivFinOfCardEq hcard0').symm
  let τ : Fin n ≃ Fin n :=
    (blockSumEquiv h).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl _))
  let P := permUnitary τ; let U : Matrix.unitaryGroup (Fin n) ℂ := ⟨U₀, hU₀⟩ * P
  have hτ_inl (i : Fin r) : dγ (τ (blockSumEquiv h (Sum.inl i))) = 1 := by simp [τ, (e1 i).2]
  have hτ_inr (j : Fin m) : dγ (τ (blockSumEquiv h (Sum.inr j))) = 0 := by
    have hne : ¬ dγ (τ (blockSumEquiv h (Sum.inr j))) = 1 := by simpa [τ] using (e2 j).2
    rcases hdγ_idem (τ (blockSumEquiv h (Sum.inr j))) with h0 | h1 <;>
      [exact h0; exact False.elim (hne h1)]
  have hconj (M : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℂ)
      (hM : star U₀ * M * U₀ = Matrix.diagonal f) :
      M = U.1 * Matrix.diagonal (fun k ↦ f (τ k)) * star U.1 := by
    have hM' : M = U₀ * Matrix.diagonal f * star U₀ := by
      calc M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (U₀ * star U₀) * M * (U₀ * star U₀) := by rw [hU₀_mul]
        _ = U₀ * (star U₀ * M * U₀) * star U₀ := by simp only [Matrix.mul_assoc]
        _ = U₀ * Matrix.diagonal f * star U₀ := by rw [hM]
    have hP1 : P.1 * star P.1 = 1 := Matrix.mem_unitaryGroup_iff.1 P.2
    have hPdiag := star_permUnitary_mul_diagonal_mul τ f
    have hstarU : star U.1 = star P.1 * star U₀ := by simp [U, star_mul]
    rw [← hPdiag, hstarU]
    change M = (U₀ * P.1) * (star P.1 * Matrix.diagonal f * P.1) * (star P.1 * star U₀)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.1 (star P.1), hP1, Matrix.one_mul, ← Matrix.mul_assoc P.1 (star P.1),
      hP1, Matrix.one_mul, ← Matrix.mul_assoc U₀ (Matrix.diagonal f) (star U₀), ← hM']
  refine ⟨U, fun i ↦ (dH (τ (blockSumEquiv h (Sum.inl i)))).re,
    fun j ↦ (dH (τ (blockSumEquiv h (Sum.inr j)))).re, ?_, ?_⟩
  · rw [hconj γ.1 dγ hdγ, diagonal_eq_blockMatrix h]; simp [blockProj, hτ_inl, hτ_inr]
  · rw [hconj H dH hdH, diagonal_eq_blockMatrix h]
    have hre (k : Fin n) : ((dH k).re : ℂ) = dH k := by
      have him : (dH k).im = 0 := by
        have hconj_eq := congrArg Complex.im (hdH_real k)
        simp only [Complex.star_def, Complex.conj_im] at hconj_eq; linarith
      exact Complex.ext rfl him.symm
    simp [hre]

theorem exists_unitary_block_diag {r m n : ℕ} (γ : GrassmannProjector r n) (h : r + m = n) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, γ.1 = U.1 * blockProj r m h * star U.1 := by
  obtain ⟨U, _, _, hγ, _⟩ :=
    exists_unitary_simul_diag_of_commute γ h 0 Matrix.isHermitian_zero (by simp)
  exact ⟨U, hγ⟩

theorem mem_grassmannTangentSpace_iff_block {r m n : ℕ} {γ : GrassmannProjector r n} (h : r + m = n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : γ.1 = U.1 * blockProj r m h * star U.1)
    (Q : Matrix (Fin n) (Fin n) ℂ) : Q ∈ grassmannTangentSpace γ ↔
      ∃ X : Matrix (Fin r) (Fin m) ℂ, Q = U.1 * blockMatrix h 0 X Xᴴ 0 * star U.1 := by
  have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  constructor
  · intro hQ; obtain ⟨A, B, C, D, hM⟩ := eq_blockMatrix_of_reindex h (star U.1 * Q * U.1)
    have hQeq : Q = U.1 * blockMatrix h A B C D * star U.1 := by
      calc Q = 1 * Q * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (U.1 * star U.1) * Q * (U.1 * star U.1) := by rw [hU1]
        _ = U.1 * (star U.1 * Q * U.1) * star U.1 := by simp only [Matrix.mul_assoc]
        _ = U.1 * blockMatrix h A B C D * star U.1 := by rw [hM]
    have hH : (blockMatrix h A B C D)ᴴ = blockMatrix h A B C D := by
      have hstarU : (star U.1)ᴴ = U.1 := by rw [← Matrix.star_eq_conjTranspose, star_star]
      rw [← hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstarU,
        ← Matrix.star_eq_conjTranspose U.1, hQ.1, Matrix.mul_assoc]
    rw [conjTranspose_blockMatrix] at hH
    have hC : C = Bᴴ := Eq.symm <| by
      simpa [blockMatrix] using congrArg (fun M ↦
        (Matrix.reindex (blockSumEquiv h).symm (blockSumEquiv h).symm M).toBlocks₂₁) hH
    have hanti : blockProj r m h * blockMatrix h A B C D +
        blockMatrix h A B C D * blockProj r m h = blockMatrix h A B C D := by
      have h1 : U.1 * (blockProj r m h * blockMatrix h A B C D +
          blockMatrix h A B C D * blockProj r m h) * star U.1 =
          U.1 * blockMatrix h A B C D * star U.1 := by
        rw [← unitary_conj_add, ← unitary_conj_mul, ← unitary_conj_mul, ← hU, ← hQeq, hQ.2]
      calc blockProj r m h * blockMatrix h A B C D + blockMatrix h A B C D * blockProj r m h
          = star U.1 * (U.1 * (blockProj r m h * blockMatrix h A B C D +
              blockMatrix h A B C D * blockProj r m h) * star U.1) * U.1 :=
              (star_mul_unitary_conj U _).symm
        _ = blockMatrix h A B C D := by rw [h1, star_mul_unitary_conj]
    simp only [blockProj, blockMatrix_mul, blockMatrix_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hanti
    have hA_eq : A + A = A := by
      simpa [blockMatrix] using congrArg (fun M ↦
        (Matrix.reindex (blockSumEquiv h).symm (blockSumEquiv h).symm M).toBlocks₁₁) hanti
    have hA : A = 0 := add_eq_left.1 hA_eq
    have hD : D = 0 := Eq.symm <| by
      simpa [blockMatrix] using congrArg (fun M ↦
        (Matrix.reindex (blockSumEquiv h).symm (blockSumEquiv h).symm M).toBlocks₂₂) hanti
    exact ⟨B, by rw [hQeq, hA, hC, hD]⟩
  · rintro ⟨X, rfl⟩; refine ⟨?_, ?_⟩
    · have hstarU : (star U.1)ᴴ = U.1 := by rw [← Matrix.star_eq_conjTranspose, star_star]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        conjTranspose_blockMatrix, Matrix.conjTranspose_conjTranspose, hstarU,
        ← Matrix.star_eq_conjTranspose U.1, Matrix.mul_assoc]; simp only [Matrix.conjTranspose_zero]
    · rw [hU, unitary_conj_mul, unitary_conj_mul, unitary_conj_add]; simp [blockProj]

/-- Real-linear isomorphism $T_\gamma\mathcal{M} \cong \mathbb{C}^{r \times m}$ from a
unitary block diagonalization $\gamma = U \mathrm{blockDiag}(I_r, 0_m) U^*$. -/
def grassmannTangentBlockEquiv {r m n : ℕ} {γ : GrassmannProjector r n} (h : r + m = n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : γ.1 = U.1 * blockProj r m h * star U.1) :
    Matrix (Fin r) (Fin m) ℂ ≃ₗ[ℝ] grassmannTangentSpace γ where
  toFun X := ⟨U.1 * blockMatrix h 0 X Xᴴ 0 * star U.1,
    by exact (mem_grassmannTangentSpace_iff_block h U hU _).2 ⟨X, rfl⟩⟩
  invFun Q :=
    (Matrix.reindex (blockSumEquiv h).symm (blockSumEquiv h).symm (star U.1 * Q.1 * U.1)).toBlocks₁₂
  map_add' X Y := by
    ext1; change U.1 * blockMatrix h 0 (X + Y) (X + Y)ᴴ 0 * star U.1 =
      U.1 * blockMatrix h 0 X Xᴴ 0 * star U.1 + U.1 * blockMatrix h 0 Y Yᴴ 0 * star U.1
    rw [unitary_conj_add, blockMatrix_add, Matrix.conjTranspose_add]; simp only [add_zero]
  map_smul' c X := by
    ext1; have hconj : starRingEnd ℂ (algebraMap ℝ ℂ c) = algebraMap ℝ ℂ c :=
      Complex.ext rfl (by simp)
    change U.1 * blockMatrix h 0 (c • X) (c • X)ᴴ 0 * star U.1 =
      c • (U.1 * blockMatrix h 0 X Xᴴ 0 * star U.1)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c (U.1 * blockMatrix h 0 X Xᴴ 0 * star U.1),
      unitary_conj_smul, blockMatrix_smul, RCLike.real_smul_eq_coe_smul (K := ℂ) c X,
      Matrix.conjTranspose_smul, RCLike.star_def, hconj]
    simp only [RCLike.ofReal_eq_complex_ofReal, smul_zero]
  left_inv X := by dsimp only; rw [star_mul_unitary_conj]; simp [blockMatrix]
  right_inv Q := by
    ext1; dsimp only; obtain ⟨X, hX⟩ := (mem_grassmannTangentSpace_iff_block h U hU Q.1).1 Q.2
    rw [hX, star_mul_unitary_conj]; simp [blockMatrix]

@[simp] theorem coe_grassmannTangentBlockEquiv_apply {r m n : ℕ} {γ : GrassmannProjector r n}
    (h : r + m = n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hU : γ.1 = U.1 * blockProj r m h * star U.1) (X : Matrix (Fin r) (Fin m) ℂ) :
    (grassmannTangentBlockEquiv h U hU X : Matrix (Fin n) (Fin n) ℂ) =
      U.1 * blockMatrix h 0 X Xᴴ 0 * star U.1 := rfl

end BlockDiagonalization
end Papers.arxiv_2506_16420
