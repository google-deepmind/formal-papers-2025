module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Morphism
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Classical Lie Superalgebras: $\mathfrak{gl}(m|n)$, $\mathfrak{sl}(m|n)$, and $\mathfrak{osp}(m|n)$

Formalization of Section 2.1 of Junseo Ko, *Odd nilpotent element and
$\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*, `arXiv:2510.21477v2`.

## Main declarations

- `Papers.arxiv_2510_21477.glEven_center_ne_bot`,
  `Papers.arxiv_2510_21477.glEven_center_ne_bot_of_one_le_left`,
  `Papers.arxiv_2510_21477.glEven_center_ne_bot_of_one_le_right`,
  `Papers.arxiv_2510_21477.glEven_center_ne_bot_complex`: nontrivial center of
  $\mathfrak{gl}(m|n)_{\bar{0}}$ (`1 ≤ m ∨ 1 ≤ n`).
- `Papers.arxiv_2510_21477.matrixSupertrace_fin_fromBlocks`,
  `Papers.arxiv_2510_21477.mem_slMatrixSubalgebra_fromBlocks_iff`: supertrace and block-matrix
  characterization of $\mathfrak{sl}(m|n)$.
- `Papers.arxiv_2510_21477.ospEvenEvenGram`, `Papers.arxiv_2510_21477.ospOddEvenGram`,
  `Papers.arxiv_2510_21477.ospSympGram`, `Papers.arxiv_2510_21477.ospEvenEvenForm`,
  `Papers.arxiv_2510_21477.ospOddEvenForm`, `Papers.arxiv_2510_21477.ospSympForm`,
  `Papers.arxiv_2510_21477.ospOddBilin`, `Papers.arxiv_2510_21477.ospEvenBilin`,
  `Papers.arxiv_2510_21477.mem_ospSubalgebra_odd_iff`,
  `Papers.arxiv_2510_21477.mem_ospSubalgebra_even_iff`: block-matrix characterizations of
  $\mathfrak{osp}(2l+1|2r)$ and $\mathfrak{osp}(2l|2r)$.

## Source correspondence

- `main.tex` (Section 2.1, lines 72–177).

## Formalization notes

- For `m ≥ 1` or `n ≥ 1`, $\mathfrak{gl}(m|n)_{\bar{0}} \cong \mathfrak{gl}_m \times
  \mathfrak{gl}_n$ has nontrivial center (`glEven_center_ne_bot`), so $G_{\bar{0}} = \mathrm{GL}_m
  \times \mathrm{GL}_n$ is reductive rather than semisimple.
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra Matrix

/-! ### Section 2.1: General Linear, Special Linear, and Ortho-Symplectic Lie Superalgebras -/

section GeneralAndSpecialLinear

variable (K : Type*) [CommRing K]

/-- For `1 ≤ m` over a nontrivial commutative ring `K`, the even part
$\mathfrak{gl}(m|n)_{\bar{0}}$ has nontrivial center (witnessed by `diag(I_m, 0)`). -/
theorem glEven_center_ne_bot_of_one_le_left [Nontrivial K] {m n : ℕ} (hm : 1 ≤ m) :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading K (Fin m) (Fin n))
    let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading K (Fin m) (Fin n))
    LieAlgebra.center K ↥(blockMatrixGrading K (Fin m) (Fin n) 0) ≠ ⊥ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact evenBlockMatrix_center_ne_bot K (Fin m) (Fin n)

/-- For `1 ≤ n` over a nontrivial commutative ring `K`, the even part
$\mathfrak{gl}(m|n)_{\bar{0}}$ has nontrivial center (witnessed by `diag(0, I_n)`). -/
theorem glEven_center_ne_bot_of_one_le_right [Nontrivial K] {m n : ℕ} (hn : 1 ≤ n) :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading K (Fin m) (Fin n))
    let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading K (Fin m) (Fin n))
    LieAlgebra.center K ↥(blockMatrixGrading K (Fin m) (Fin n) 0) ≠ ⊥ := by
  let _ := gradedAlgebraEvenLieRing (blockMatrixGrading K (Fin m) (Fin n))
  let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading K (Fin m) (Fin n))
  let _ := LieRing.ofAssociativeRing (A := Matrix (Fin m) (Fin m) K)
  let _ := LieRing.ofAssociativeRing (A := Matrix (Fin n) (Fin n) K)
  dsimp only; intro hbot
  let z : ↥(blockMatrixGrading K (Fin m) (Fin n) 0) :=
    (evenLieEquivProd K (Fin m) (Fin n)).symm (0, 1)
  have hz_mem : z ∈ LieAlgebra.center K ↥(blockMatrixGrading K (Fin m) (Fin n) 0) := by
    rw [LieModule.mem_maxTrivSubmodule]; intro x
    apply (evenLieEquivProd K (Fin m) (Fin n)).injective
    change (evenLieEquivProd K (Fin m) (Fin n)) ⁅x, z⁆ =
      (evenLieEquivProd K (Fin m) (Fin n)) 0
    rw [LieEquiv.map_lie, map_zero,
      show evenLieEquivProd K (Fin m) (Fin n) z = (0, 1) from
        (evenLieEquivProd K (Fin m) (Fin n)).apply_symm_apply (0, 1),
      LieAlgebra.Prod.bracket_apply]
    ext i j <;> simp [LieRing.of_associative_ring_bracket]
  rw [hbot, LieSubmodule.mem_bot] at hz_mem
  have h1 := congrArg (fun M : ↥(blockMatrixGrading K (Fin m) (Fin n) 0) ↦
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) (Sum.inr ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩)) hz_mem
  dsimp only [z] at h1
  rw [evenLieEquivProd_symm_apply] at h1
  simp at h1

/-- For `1 ≤ m ∨ 1 ≤ n` over a nontrivial commutative ring `K`, the even part
$\mathfrak{gl}(m|n)_{\bar{0}}$ has nontrivial center. -/
theorem glEven_center_ne_bot [Nontrivial K] {m n : ℕ} (hmn : 1 ≤ m ∨ 1 ≤ n) :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading K (Fin m) (Fin n))
    let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading K (Fin m) (Fin n))
    LieAlgebra.center K ↥(blockMatrixGrading K (Fin m) (Fin n) 0) ≠ ⊥ :=
  hmn.elim (glEven_center_ne_bot_of_one_le_left K) (glEven_center_ne_bot_of_one_le_right K)

/-- Complex specialization of `glEven_center_ne_bot`. -/
theorem glEven_center_ne_bot_complex {m n : ℕ} (hmn : 1 ≤ m ∨ 1 ≤ n) :
    let _ := gradedAlgebraEvenLieRing (blockMatrixGrading ℂ (Fin m) (Fin n))
    let _ := gradedAlgebraEvenLieAlgebra (blockMatrixGrading ℂ (Fin m) (Fin n))
    LieAlgebra.center ℂ ↥(blockMatrixGrading ℂ (Fin m) (Fin n) 0) ≠ ⊥ :=
  glEven_center_ne_bot ℂ hmn

/-- Supertrace of a block matrix in $\mathfrak{gl}(m|n)$ equals `a.trace - d.trace`. -/
theorem matrixSupertrace_fin_fromBlocks {m n : ℕ} (a : Matrix (Fin m) (Fin m) K)
    (b : Matrix (Fin m) (Fin n) K) (c : Matrix (Fin n) (Fin m) K)
    (d : Matrix (Fin n) (Fin n) K) :
    matrixSupertrace K (Fin m) (Fin n) (Matrix.fromBlocks a b c d) = a.trace - d.trace :=
  matrixSupertrace_fromBlocks K (Fin m) (Fin n) a b c d

/-- Membership of a block matrix in $\mathfrak{sl}(m|n)$ holds iff `a.trace = d.trace`. -/
theorem mem_slMatrixSubalgebra_fromBlocks_iff {m n : ℕ} (a : Matrix (Fin m) (Fin m) K)
    (b : Matrix (Fin m) (Fin n) K) (c : Matrix (Fin n) (Fin m) K)
    (d : Matrix (Fin n) (Fin n) K) :
    Matrix.fromBlocks a b c d ∈ slMatrixSubalgebra K (Fin m) (Fin n) ↔ a.trace = d.trace := by
  rw [mem_slMatrixSubalgebra_iff, matrixSupertrace_fin_fromBlocks, sub_eq_zero]

end GeneralAndSpecialLinear

section OrthosymplecticForms

variable (K : Type*) [CommRing K]

/-- Gram matrix of the standard symmetric bilinear form on `K^{2l}`, defined via Mathlib's
`LieAlgebra.Orthogonal.JD`. -/
public abbrev ospEvenEvenGram (l : ℕ) : Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) K :=
  LieAlgebra.Orthogonal.JD (Fin l) K

/-- Definitional equation for `ospEvenEvenGram K l`. -/
theorem ospEvenEvenGram_def (l : ℕ) :
    ospEvenEvenGram K l = LieAlgebra.Orthogonal.JD (Fin l) K :=
  rfl

/-- Block-matrix form `Matrix.fromBlocks 0 1 1 0` of `ospEvenEvenGram K l`. -/
theorem ospEvenEvenGram_eq_fromBlocks (l : ℕ) :
    ospEvenEvenGram K l = Matrix.fromBlocks 0 1 1 0 :=
  rfl

/-- Gram matrix of the standard symmetric bilinear form on `K^{2l+1}`. -/
@[expose] def ospOddEvenGram (l : ℕ) :
    Matrix ((Fin l ⊕ Fin l) ⊕ Fin 1) ((Fin l ⊕ Fin l) ⊕ Fin 1) K :=
  Matrix.fromBlocks (ospEvenEvenGram K l) 0 0 1

/-- Definitional equation for `ospOddEvenGram K l`. -/
theorem ospOddEvenGram_def (l : ℕ) :
    ospOddEvenGram K l = Matrix.fromBlocks (ospEvenEvenGram K l) 0 0 1 :=
  rfl

/-- Gram matrix of the standard symplectic bilinear form on `K^{2r}`, defined via Mathlib's
`Matrix.J`. -/
public abbrev ospSympGram (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K :=
  Matrix.J (Fin r) K

/-- Definitional equation for `ospSympGram K r`. -/
theorem ospSympGram_def (r : ℕ) :
    ospSympGram K r = Matrix.J (Fin r) K :=
  rfl

/-- Block-matrix form `Matrix.fromBlocks 0 (-1) 1 0` of `ospSympGram K r`. -/
theorem ospSympGram_eq_fromBlocks (r : ℕ) :
    ospSympGram K r = Matrix.fromBlocks 0 (-1) 1 0 :=
  rfl

/-- Standard symmetric bilinear form on `(Fin l ⊕ Fin l) → K`. -/
@[expose] def ospEvenEvenForm (l : ℕ) : LinearMap.BilinForm K ((Fin l ⊕ Fin l) → K) :=
  Matrix.toBilin' (ospEvenEvenGram K l)

/-- Definitional equation for `ospEvenEvenForm K l`. -/
theorem ospEvenEvenForm_def (l : ℕ) :
    ospEvenEvenForm K l = Matrix.toBilin' (ospEvenEvenGram K l) :=
  rfl

/-- Coordinate evaluation of `ospEvenEvenForm K l`. -/
@[simp] theorem ospEvenEvenForm_apply (l : ℕ) (u v : (Fin l ⊕ Fin l) → K) :
    ospEvenEvenForm K l u v = u ⬝ᵥ ospEvenEvenGram K l *ᵥ v :=
  Matrix.toBilin'_apply' _ u v

/-- Standard symmetric bilinear form on `((Fin l ⊕ Fin l) ⊕ Fin 1) → K`. -/
@[expose] def ospOddEvenForm (l : ℕ) :
    LinearMap.BilinForm K (((Fin l ⊕ Fin l) ⊕ Fin 1) → K) :=
  Matrix.toBilin' (ospOddEvenGram K l)

/-- Definitional equation for `ospOddEvenForm K l`. -/
theorem ospOddEvenForm_def (l : ℕ) :
    ospOddEvenForm K l = Matrix.toBilin' (ospOddEvenGram K l) :=
  rfl

/-- Coordinate evaluation of `ospOddEvenForm K l`. -/
@[simp] theorem ospOddEvenForm_apply (l : ℕ) (u v : ((Fin l ⊕ Fin l) ⊕ Fin 1) → K) :
    ospOddEvenForm K l u v = u ⬝ᵥ ospOddEvenGram K l *ᵥ v :=
  Matrix.toBilin'_apply' _ u v

/-- Standard symplectic bilinear form on `(Fin r ⊕ Fin r) → K`. -/
@[expose] def ospSympForm (r : ℕ) : LinearMap.BilinForm K ((Fin r ⊕ Fin r) → K) :=
  Matrix.toBilin' (ospSympGram K r)

/-- Definitional equation for `ospSympForm K r`. -/
theorem ospSympForm_def (r : ℕ) :
    ospSympForm K r = Matrix.toBilin' (ospSympGram K r) :=
  rfl

/-- Coordinate evaluation of `ospSympForm K r`. -/
@[simp] theorem ospSympForm_apply (r : ℕ) (u v : (Fin r ⊕ Fin r) → K) :
    ospSympForm K r u v = u ⬝ᵥ ospSympGram K r *ᵥ v :=
  Matrix.toBilin'_apply' _ u v

/-- Standard even supersymmetric bilinear form on `K^{2l+1|2r}` for $\mathfrak{osp}(2l+1|2r)$. -/
@[expose] def ospOddBilin (l r : ℕ) :
    LinearMap.BilinForm K ((((Fin l ⊕ Fin l) ⊕ Fin 1) → K) × ((Fin r ⊕ Fin r) → K)) :=
  orthosymplecticBilin (ospOddEvenForm K l) (ospSympForm K r)

/-- Definitional equation for `ospOddBilin K l r`. -/
theorem ospOddBilin_def (l r : ℕ) :
    ospOddBilin K l r = orthosymplecticBilin (ospOddEvenForm K l) (ospSympForm K r) :=
  rfl

/-- Evaluation of `ospOddBilin K l r` on graded coordinate vectors. -/
@[simp] theorem ospOddBilin_apply (l r : ℕ)
    (x y : (((Fin l ⊕ Fin l) ⊕ Fin 1) → K) × ((Fin r ⊕ Fin r) → K)) :
    ospOddBilin K l r x y = ospOddEvenForm K l x.1 y.1 + ospSympForm K r x.2 y.2 :=
  rfl

/-- Standard even supersymmetric bilinear form on `K^{2l|2r}` for $\mathfrak{osp}(2l|2r)$. -/
@[expose] def ospEvenBilin (l r : ℕ) :
    LinearMap.BilinForm K (((Fin l ⊕ Fin l) → K) × ((Fin r ⊕ Fin r) → K)) :=
  orthosymplecticBilin (ospEvenEvenForm K l) (ospSympForm K r)

/-- Definitional equation for `ospEvenBilin K l r`. -/
theorem ospEvenBilin_def (l r : ℕ) :
    ospEvenBilin K l r = orthosymplecticBilin (ospEvenEvenForm K l) (ospSympForm K r) :=
  rfl

/-- Evaluation of `ospEvenBilin K l r` on graded coordinate vectors. -/
@[simp] theorem ospEvenBilin_apply (l r : ℕ)
    (x y : ((Fin l ⊕ Fin l) → K) × ((Fin r ⊕ Fin r) → K)) :
    ospEvenBilin K l r x y = ospEvenEvenForm K l x.1 y.1 + ospSympForm K r x.2 y.2 :=
  rfl

private lemma toBilin'_symm_of_transpose_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι K} (hG : Gᵀ = G) : (Matrix.toBilin' G).IsSymm :=
  ⟨fun u v ↦ by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec]
    conv_lhs => rw [← hG, vecMul_transpose, dotProduct_comm]⟩

private lemma toBilin'_skew_of_transpose_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι K} (hG : Gᵀ = -G) (u v : ι → K) :
    Matrix.toBilin' G u v = -Matrix.toBilin' G v u := by
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec]
  conv_lhs =>
    rw [show G = -Gᵀ by rw [hG, neg_neg], vecMul_neg, vecMul_transpose, neg_dotProduct,
      dotProduct_comm]

private lemma toBilin'_nondegenerate_of_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Matrix ι ι K} (hGH : G * H = 1) (hHG : H * G = 1) :
    (Matrix.toBilin' G).Nondegenerate := by
  refine ⟨fun x hx ↦ funext fun i ↦ ?_, fun y hy ↦ funext fun i ↦ ?_⟩
  · have h0 : x ᵥ* G = 0 := funext fun j ↦ by
      have h1 := hx (Pi.single j 1)
      rwa [Matrix.toBilin'_apply', dotProduct_mulVec, dotProduct_single, mul_one] at h1
    rw [show x = (x ᵥ* G) ᵥ* H by rw [Matrix.vecMul_vecMul, hGH, Matrix.vecMul_one],
      h0, Matrix.zero_vecMul, Pi.zero_apply]
  · have h0 : G *ᵥ y = 0 := funext fun j ↦ by
      have h1 := hy (Pi.single j 1)
      rwa [Matrix.toBilin'_apply', single_dotProduct, one_mul] at h1
    rw [show y = H *ᵥ (G *ᵥ y) by rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec],
      h0, Matrix.mulVec_zero, Pi.zero_apply]

private lemma nondegenerate_orthosymplecticBilin {M₀ M₁ : Type*} [AddCommGroup M₀]
    [_root_.Module K M₀] [AddCommGroup M₁] [_root_.Module K M₁] {F₀ : LinearMap.BilinForm K M₀}
    {F₁ : LinearMap.BilinForm K M₁} (h₀ : F₀.Nondegenerate) (h₁ : F₁.Nondegenerate) :
    (orthosymplecticBilin F₀ F₁).Nondegenerate :=
  ⟨fun x hx ↦ Prod.ext (h₀.1 x.1 fun u ↦ by simpa using hx (u, 0))
      (h₁.1 x.2 fun v ↦ by simpa using hx (0, v)),
   fun y hy ↦ Prod.ext (h₀.2 y.1 fun u ↦ by simpa using hy (u, 0))
      (h₁.2 y.2 fun v ↦ by simpa using hy (0, v))⟩

/-- `ospOddBilin K l r` is an even supersymmetric bilinear form on `K^{2l+1|2r}`. -/
instance instIsEvenSupersymmetricBilinOspOdd (l r : ℕ) :
    IsEvenSupersymmetricBilin
      (prodGrading K (((Fin l ⊕ Fin l) ⊕ Fin 1) → K) ((Fin r ⊕ Fin r) → K))
      (ospOddBilin K l r) := by
  refine isEvenSupersymmetricBilin_orthosymplecticBilin ?_ ?_
  · change (Matrix.toBilin' (ospOddEvenGram K l)).IsSymm
    exact toBilin'_symm_of_transpose_eq K
      (by simp [ospOddEvenGram, ospEvenEvenGram_eq_fromBlocks, Matrix.fromBlocks_transpose])
  · change ∀ u v, Matrix.toBilin' (ospSympGram K r) u v = -Matrix.toBilin' (ospSympGram K r) v u
    exact toBilin'_skew_of_transpose_eq_neg K (Matrix.J_transpose (Fin r) K)

/-- `ospEvenBilin K l r` is an even supersymmetric bilinear form on `K^{2l|2r}`. -/
instance instIsEvenSupersymmetricBilinOspEven (l r : ℕ) :
    IsEvenSupersymmetricBilin
      (prodGrading K ((Fin l ⊕ Fin l) → K) ((Fin r ⊕ Fin r) → K))
      (ospEvenBilin K l r) := by
  refine isEvenSupersymmetricBilin_orthosymplecticBilin ?_ ?_
  · change (Matrix.toBilin' (ospEvenEvenGram K l)).IsSymm
    exact toBilin'_symm_of_transpose_eq K
      (by simp [ospEvenEvenGram_eq_fromBlocks, Matrix.fromBlocks_transpose])
  · change ∀ u v, Matrix.toBilin' (ospSympGram K r) u v = -Matrix.toBilin' (ospSympGram K r) v u
    exact toBilin'_skew_of_transpose_eq_neg K (Matrix.J_transpose (Fin r) K)

/-- `ospOddBilin K l r` is nondegenerate over any commutative ring `K`. -/
theorem nondegenerate_ospOddBilin (l r : ℕ) : (ospOddBilin K l r).Nondegenerate :=
  nondegenerate_orthosymplecticBilin K
    (toBilin'_nondegenerate_of_inv K (H := ospOddEvenGram K l)
      (by simp [ospOddEvenGram, ospEvenEvenGram_eq_fromBlocks, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_one])
      (by simp [ospOddEvenGram, ospEvenEvenGram_eq_fromBlocks, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_one]))
    (toBilin'_nondegenerate_of_inv K (H := -ospSympGram K r)
      (by rw [ospSympGram_def, Matrix.mul_neg, Matrix.J_squared, neg_neg])
      (by rw [ospSympGram_def, Matrix.neg_mul, Matrix.J_squared, neg_neg]))

/-- `ospEvenBilin K l r` is nondegenerate over any commutative ring `K`. -/
theorem nondegenerate_ospEvenBilin (l r : ℕ) : (ospEvenBilin K l r).Nondegenerate :=
  nondegenerate_orthosymplecticBilin K
    (toBilin'_nondegenerate_of_inv K (H := ospEvenEvenGram K l)
      (by simp [ospEvenEvenGram_eq_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one])
      (by simp [ospEvenEvenGram_eq_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]))
    (toBilin'_nondegenerate_of_inv K (H := -ospSympGram K r)
      (by rw [ospSympGram_def, Matrix.mul_neg, Matrix.J_squared, neg_neg])
      (by rw [ospSympGram_def, Matrix.neg_mul, Matrix.J_squared, neg_neg]))

end OrthosymplecticForms

section OrthosymplecticBlockCharacterization

variable (K : Type*) [CommRing K]

private lemma toBilin'_eq_zero_iff_matrix {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ K) :
    (∀ (x : ι₁ → K) (y : ι₂ → K), x ⬝ᵥ M *ᵥ y = 0) ↔ M = 0 := by
  classical
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ by
    simpa [single_dotProduct, Matrix.mulVec_single_one] using h (Pi.single i 1) (Pi.single j 1),
   fun h _ _ ↦ by rw [h, Matrix.zero_mulVec, dotProduct_zero]⟩

private lemma bilin_quad_add_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₂ K) (B : Matrix ι₂ ι₁ K) (G₀ : Matrix ι₁ ι₁ K) (G₁ : Matrix ι₂ ι₂ K)
    (u : ι₁ → K) (v : ι₂ → K) :
    (B *ᵥ u) ⬝ᵥ G₁ *ᵥ v + u ⬝ᵥ G₀ *ᵥ (A *ᵥ v) = u ⬝ᵥ (Bᵀ * G₁ + G₀ * A) *ᵥ v := by
  have h1 : (B *ᵥ u) ⬝ᵥ G₁ *ᵥ v = u ⬝ᵥ (Bᵀ * G₁) *ᵥ v := by
    rw [← Matrix.vecMul_transpose B u, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 : u ⬝ᵥ G₀ *ᵥ (A *ᵥ v) = u ⬝ᵥ (G₀ * A) *ᵥ v := by rw [Matrix.mulVec_mulVec]
  rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec]

private lemma bilin_quad_sub_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₂ K) (B : Matrix ι₂ ι₁ K) (G₀ : Matrix ι₁ ι₁ K) (G₁ : Matrix ι₂ ι₂ K)
    (u : ι₂ → K) (v : ι₁ → K) :
    (A *ᵥ u) ⬝ᵥ G₀ *ᵥ v - u ⬝ᵥ G₁ *ᵥ (B *ᵥ v) = u ⬝ᵥ (Aᵀ * G₀ - G₁ * B) *ᵥ v := by
  have h1 : (A *ᵥ u) ⬝ᵥ G₀ *ᵥ v = u ⬝ᵥ (Aᵀ * G₀) *ᵥ v := by
    rw [← Matrix.vecMul_transpose A u, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 : u ⬝ᵥ G₁ *ᵥ (B *ᵥ v) = u ⬝ᵥ (G₁ * B) *ᵥ v := by rw [Matrix.mulVec_mulVec]
  rw [h1, h2, ← dotProduct_sub, ← Matrix.sub_mulVec]

private lemma mem_ospSubalgebra_glMatrixEquivEnd_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G₀ : Matrix m m K) (G₁ : Matrix n n K)
    (M : Matrix (m ⊕ n) (m ⊕ n) K) :
    glMatrixEquivEnd K m n M ∈
        ospSubalgebra (prodGrading K (m → K) (n → K))
          (orthosymplecticBilin (Matrix.toBilin' G₀) (Matrix.toBilin' G₁)) ↔
      M.toBlocks₁₁ᵀ * G₀ + G₀ * M.toBlocks₁₁ = 0 ∧
      M.toBlocks₂₂ᵀ * G₁ + G₁ * M.toBlocks₂₂ = 0 ∧
      M.toBlocks₂₁ᵀ * G₁ + G₀ * M.toBlocks₁₂ = 0 ∧
      M.toBlocks₁₂ᵀ * G₀ - G₁ * M.toBlocks₂₁ = 0 := by
  have hact0 : ∀ (v : m → K) (w : n → K),
      homogeneousPart (prodGrading K (m → K) (n → K)) (prodGrading K (m → K) (n → K)) 0
        (glMatrixEquivEnd K m n M) (v, w) = (M.toBlocks₁₁ *ᵥ v, M.toBlocks₂₂ *ᵥ w) := fun v w ↦ by
    have hp : homogeneousPart (prodGrading K (m → K) (n → K)) (prodGrading K (m → K) (n → K)) 0
        (glMatrixEquivEnd K m n M) =
        glMatrixEquivEnd K m n (Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂) := by
      rw [← proj_homogeneousSubmodule_apply, ← proj_blockMatrixGrading_zero]
      exact ((glMatrixEquivEnd K m n).map_proj 0 M).symm
    rw [hp, glMatrixEquivEnd_apply_apply]
    ext i <;> simp [Matrix.fromBlocks_mulVec, add_zero, zero_add]
  have hact1 : ∀ (v : m → K) (w : n → K),
      homogeneousPart (prodGrading K (m → K) (n → K)) (prodGrading K (m → K) (n → K)) 1
        (glMatrixEquivEnd K m n M) (v, w) = (M.toBlocks₁₂ *ᵥ w, M.toBlocks₂₁ *ᵥ v) := fun v w ↦ by
    have hp : homogeneousPart (prodGrading K (m → K) (n → K)) (prodGrading K (m → K) (n → K)) 1
        (glMatrixEquivEnd K m n M) =
        glMatrixEquivEnd K m n (Matrix.fromBlocks 0 M.toBlocks₁₂ M.toBlocks₂₁ 0) := by
      rw [← proj_homogeneousSubmodule_apply, ← proj_blockMatrixGrading_one]
      exact ((glMatrixEquivEnd K m n).map_proj 1 M).symm
    rw [hp, glMatrixEquivEnd_apply_apply]
    ext i <;> simp [Matrix.fromBlocks_mulVec, add_zero, zero_add]
  rw [mem_ospSubalgebra_iff]
  constructor
  · intro h
    refine ⟨(toBilin'_eq_zero_iff_matrix K _).mp fun u v ↦ ?_,
      (toBilin'_eq_zero_iff_matrix K _).mp fun u v ↦ ?_,
      (toBilin'_eq_zero_iff_matrix K _).mp fun u v ↦ ?_,
      (toBilin'_eq_zero_iff_matrix K _).mp fun u v ↦ ?_⟩
    · have h1 := h 0 0 (u, 0) (v, 0) (by rw [mem_prodGrading_zero_iff])
      simp only [hact0, orthosymplecticBilin_apply, koszulSign_zero_left, one_smul, map_zero,
        LinearMap.zero_apply, add_zero, Matrix.toBilin'_apply'] at h1; rwa [← bilin_quad_add_eq]
    · have h1 := h 0 1 (0, u) (0, v) (by rw [mem_prodGrading_one_iff])
      simp only [hact0, orthosymplecticBilin_apply, koszulSign_zero_left, one_smul, map_zero,
        LinearMap.zero_apply, zero_add, Matrix.toBilin'_apply'] at h1; rwa [← bilin_quad_add_eq]
    · have h1 := h 1 0 (u, 0) (0, v) (by rw [mem_prodGrading_zero_iff])
      simp only [hact1, orthosymplecticBilin_apply, koszulSign_zero_right, one_smul, map_zero,
        LinearMap.zero_apply, add_zero, zero_add, Matrix.toBilin'_apply'] at h1
      rwa [← bilin_quad_add_eq]
    · have h1 := h 1 1 (0, u) (v, 0) (by rw [mem_prodGrading_one_iff])
      simp only [hact1, orthosymplecticBilin_apply, koszulSign_one_one, Units.neg_smul, one_smul,
        map_zero, LinearMap.zero_apply, add_zero, zero_add, Matrix.toBilin'_apply'] at h1
      rw [← bilin_quad_sub_eq, sub_eq_add_neg]; exact h1
  · rintro ⟨h00, h01, h10, h11⟩ s i x y hx
    rcases eq_zero_or_eq_one s with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_prodGrading_zero_iff] at hx; rw [show x = (x.1, 0) from Prod.ext rfl hx]
      simp only [hact0, orthosymplecticBilin_apply, koszulSign_zero_left, one_smul,
        Matrix.mulVec_zero, map_zero, LinearMap.zero_apply, add_zero, Matrix.toBilin'_apply']
      rw [bilin_quad_add_eq, h00, Matrix.zero_mulVec, dotProduct_zero]
    · rw [mem_prodGrading_one_iff] at hx; rw [show x = (0, x.2) from Prod.ext hx rfl]
      simp only [hact0, orthosymplecticBilin_apply, koszulSign_zero_left, one_smul,
        Matrix.mulVec_zero, map_zero, LinearMap.zero_apply, zero_add, Matrix.toBilin'_apply']
      rw [bilin_quad_add_eq, h01, Matrix.zero_mulVec, dotProduct_zero]
    · rw [mem_prodGrading_zero_iff] at hx; rw [show x = (x.1, 0) from Prod.ext rfl hx]
      simp only [hact1, orthosymplecticBilin_apply, koszulSign_zero_right, one_smul,
        Matrix.mulVec_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add,
        Matrix.toBilin'_apply']
      rw [bilin_quad_add_eq, h10, Matrix.zero_mulVec, dotProduct_zero]
    · rw [mem_prodGrading_one_iff] at hx; rw [show x = (0, x.2) from Prod.ext hx rfl]
      simp only [hact1, orthosymplecticBilin_apply, koszulSign_one_one, Units.neg_smul, one_smul,
        Matrix.mulVec_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add,
        Matrix.toBilin'_apply']
      rw [← sub_eq_add_neg, bilin_quad_sub_eq, h11, Matrix.zero_mulVec, dotProduct_zero]

private lemma symp_block_iff {r : ℕ} (M11 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) :
    M11ᵀ * ospSympGram K r + ospSympGram K r * M11 = 0 ↔
      M11.toBlocks₂₂ = -M11.toBlocks₁₁ᵀ ∧ M11.toBlocks₁₂ᵀ = M11.toBlocks₁₂ ∧
      M11.toBlocks₂₁ᵀ = M11.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M11]
  simp only [ospSympGram_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_one, Matrix.one_mul, zero_add, add_zero]
  rw [← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  refine ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨eq_neg_of_add_eq_zero_right <| by
      have := congrArg Neg.neg h12; simpa [neg_add_rev, add_comm] using this,
    neg_add_eq_zero.mp h22, (add_eq_zero_iff_eq_neg.mp h11).trans (neg_neg _)⟩,
    fun ⟨h22, h12, h21⟩ ↦ ⟨by rw [h21, add_neg_cancel], by rw [h22, neg_neg, neg_add_cancel],
      by rw [h22, Matrix.transpose_neg, Matrix.transpose_transpose, neg_add_cancel],
      by rw [h12, neg_add_cancel]⟩⟩

private lemma evenOrth_block_iff {l : ℕ} (M00 : Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) K) :
    M00ᵀ * ospEvenEvenGram K l + ospEvenEvenGram K l * M00 = 0 ↔
      M00.toBlocks₂₂ = -M00.toBlocks₁₁ᵀ ∧ M00.toBlocks₁₂ᵀ = -M00.toBlocks₁₂ ∧
      M00.toBlocks₂₁ᵀ = -M00.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M00]
  simp only [ospEvenEvenGram_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    zero_add, add_zero]
  rw [← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  refine ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨eq_neg_of_add_eq_zero_right h12, eq_neg_of_add_eq_zero_left h22,
    eq_neg_of_add_eq_zero_left h11⟩, fun ⟨h22, h12, h21⟩ ↦ ⟨by rw [h21, neg_add_cancel],
    by rw [h22, add_neg_cancel],
    by rw [h22, Matrix.transpose_neg, Matrix.transpose_transpose, neg_add_cancel],
    by rw [h12, neg_add_cancel]⟩⟩

private lemma osp_skew_symp_symm {m n : Type*} [Fintype m] [Fintype n]
    (G₀ : Matrix m m K) (G₁ : Matrix n n K) (hG₀ : G₀ᵀ = G₀) (hG₁ : G₁ᵀ = -G₁)
    (B : Matrix m n K) (C : Matrix n m K) :
    (Cᵀ * G₁ + G₀ * B = 0 ∧ Bᵀ * G₀ - G₁ * C = 0) ↔ Cᵀ * G₁ + G₀ * B = 0 := by
  have hT : (Bᵀ * G₀ - G₁ * C)ᵀ = G₀ * B + Cᵀ * G₁ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hG₀, hG₁, Matrix.mul_neg, sub_neg_eq_add]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, Matrix.transpose_injective ?_⟩⟩
  rw [hT, Matrix.transpose_zero, add_comm, h]

/-- Block-matrix characterization of $\mathfrak{osp}(2l+1|2r)$ inside $\mathfrak{gl}(2l+1|2r)$
when `2` is invertible. -/
theorem mem_ospSubalgebra_odd_iff [Invertible (2 : K)] (l r : ℕ)
    (M : Matrix (((Fin l ⊕ Fin l) ⊕ Fin 1) ⊕ (Fin r ⊕ Fin r))
      (((Fin l ⊕ Fin l) ⊕ Fin 1) ⊕ (Fin r ⊕ Fin r)) K) :
    glMatrixEquivEnd K ((Fin l ⊕ Fin l) ⊕ Fin 1) (Fin r ⊕ Fin r) M ∈
        ospSubalgebra
          (prodGrading K (((Fin l ⊕ Fin l) ⊕ Fin 1) → K) ((Fin r ⊕ Fin r) → K))
          (ospOddBilin K l r) ↔
      M.toBlocks₁₁.toBlocks₁₁.toBlocks₂₂ = -M.toBlocks₁₁.toBlocks₁₁.toBlocks₁₁ᵀ ∧
      M.toBlocks₁₁.toBlocks₁₁.toBlocks₁₂ᵀ = -M.toBlocks₁₁.toBlocks₁₁.toBlocks₁₂ ∧
      M.toBlocks₁₁.toBlocks₁₁.toBlocks₂₁ᵀ = -M.toBlocks₁₁.toBlocks₁₁.toBlocks₂₁ ∧
      M.toBlocks₁₁.toBlocks₂₁.submatrix id Sum.inl =
        -(M.toBlocks₁₁.toBlocks₁₂.submatrix Sum.inr id)ᵀ ∧
      M.toBlocks₁₁.toBlocks₂₁.submatrix id Sum.inr =
        -(M.toBlocks₁₁.toBlocks₁₂.submatrix Sum.inl id)ᵀ ∧
      M.toBlocks₁₁.toBlocks₂₂ = 0 ∧
      M.toBlocks₂₂.toBlocks₂₂ = -M.toBlocks₂₂.toBlocks₁₁ᵀ ∧
      M.toBlocks₂₂.toBlocks₁₂ᵀ = M.toBlocks₂₂.toBlocks₁₂ ∧
      M.toBlocks₂₂.toBlocks₂₁ᵀ = M.toBlocks₂₂.toBlocks₂₁ ∧
      M.toBlocks₂₁.toBlocks₁₁.submatrix id Sum.inl =
        (M.toBlocks₁₂.toBlocks₁₂.submatrix Sum.inr id)ᵀ ∧
      M.toBlocks₂₁.toBlocks₁₁.submatrix id Sum.inr =
        (M.toBlocks₁₂.toBlocks₁₂.submatrix Sum.inl id)ᵀ ∧
      M.toBlocks₂₁.toBlocks₁₂ = M.toBlocks₁₂.toBlocks₂₂ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₁.submatrix id Sum.inl =
        -(M.toBlocks₁₂.toBlocks₁₁.submatrix Sum.inr id)ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₁.submatrix id Sum.inr =
        -(M.toBlocks₁₂.toBlocks₁₁.submatrix Sum.inl id)ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₂ = -M.toBlocks₁₂.toBlocks₂₁ᵀ := by
  rw [ospOddBilin, ospOddEvenForm, ospSympForm, mem_ospSubalgebra_glMatrixEquivEnd_iff]
  rw [osp_skew_symp_symm K _ _
    (by simp [ospOddEvenGram, ospEvenEvenGram_eq_fromBlocks, Matrix.fromBlocks_transpose])
    (Matrix.J_transpose (Fin r) K)]
  have hM00 : M.toBlocks₁₁ᵀ * ospOddEvenGram K l + ospOddEvenGram K l * M.toBlocks₁₁ = 0 ↔
      M.toBlocks₁₁.toBlocks₁₁.toBlocks₂₂ = -M.toBlocks₁₁.toBlocks₁₁.toBlocks₁₁ᵀ ∧
      M.toBlocks₁₁.toBlocks₁₁.toBlocks₁₂ᵀ = -M.toBlocks₁₁.toBlocks₁₁.toBlocks₁₂ ∧
      M.toBlocks₁₁.toBlocks₁₁.toBlocks₂₁ᵀ = -M.toBlocks₁₁.toBlocks₁₁.toBlocks₂₁ ∧
      M.toBlocks₁₁.toBlocks₂₁.submatrix id Sum.inl =
        -(M.toBlocks₁₁.toBlocks₁₂.submatrix Sum.inr id)ᵀ ∧
      M.toBlocks₁₁.toBlocks₂₁.submatrix id Sum.inr =
        -(M.toBlocks₁₁.toBlocks₁₂.submatrix Sum.inl id)ᵀ ∧
      M.toBlocks₁₁.toBlocks₂₂ = 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M.toBlocks₁₁]
    simp only [ospOddEvenGram, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      zero_add, add_zero]
    rw [← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
    constructor
    · rintro ⟨h11, _, h21, h22⟩
      obtain ⟨ha, hb, hc⟩ := (evenOrth_block_iff K _).mp h11
      have h22z : M.toBlocks₁₁.toBlocks₂₂ = 0 := by
        ext i j
        have hij := congrArg (fun A : Matrix (Fin 1) (Fin 1) K ↦ A 0 0) h22
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
        have h2 : (2 : K) * M.toBlocks₁₁.toBlocks₂₂ 0 0 = 0 := by rw [two_mul]; exact hij
        simpa [Fin.eq_zero i, Fin.eq_zero j, ← mul_assoc, invOf_mul_self] using
          congrArg (⅟(2 : K) * ·) h2
      have hw : M.toBlocks₁₁.toBlocks₂₁ = -(M.toBlocks₁₁.toBlocks₁₂ᵀ * ospEvenEvenGram K l) :=
        eq_neg_of_add_eq_zero_right h21
      refine ⟨ha, hb, hc, ?_, ?_, h22z⟩
      · ext i j; simpa [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.one_apply]
          using congrArg (fun A : Matrix (Fin 1) (Fin l ⊕ Fin l) K ↦ A i (Sum.inl j)) hw
      · ext i j; simpa [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.one_apply]
          using congrArg (fun A : Matrix (Fin 1) (Fin l ⊕ Fin l) K ↦ A i (Sum.inr j)) hw
    · rintro ⟨ha, hb, hc, hwu, hwv, h22z⟩
      refine ⟨(evenOrth_block_iff K _).mpr ⟨ha, hb, hc⟩, ?_, ?_, ?_⟩
      · ext (j | j) i
        · have h := congrArg (fun A : Matrix (Fin 1) (Fin l) K ↦ A i j) hwu; dsimp at h
          simp [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, h]
        · have h := congrArg (fun A : Matrix (Fin 1) (Fin l) K ↦ A i j) hwv; dsimp at h
          simp [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, h]
      · ext i (j | j)
        · have h := congrArg (fun A : Matrix (Fin 1) (Fin l) K ↦ A i j) hwu; dsimp at h
          simp [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, h]
        · have h := congrArg (fun A : Matrix (Fin 1) (Fin l) K ↦ A i j) hwv; dsimp at h
          simp [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, h]
      · rw [h22z, Matrix.transpose_zero, add_zero]
  have hodd : M.toBlocks₂₁ᵀ * ospSympGram K r + ospOddEvenGram K l * M.toBlocks₁₂ = 0 ↔
      M.toBlocks₂₁.toBlocks₁₁.submatrix id Sum.inl =
        (M.toBlocks₁₂.toBlocks₁₂.submatrix Sum.inr id)ᵀ ∧
      M.toBlocks₂₁.toBlocks₁₁.submatrix id Sum.inr =
        (M.toBlocks₁₂.toBlocks₁₂.submatrix Sum.inl id)ᵀ ∧
      M.toBlocks₂₁.toBlocks₁₂ = M.toBlocks₁₂.toBlocks₂₂ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₁.submatrix id Sum.inl =
        -(M.toBlocks₁₂.toBlocks₁₁.submatrix Sum.inr id)ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₁.submatrix id Sum.inr =
        -(M.toBlocks₁₂.toBlocks₁₁.submatrix Sum.inl id)ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₂ = -M.toBlocks₁₂.toBlocks₂₁ᵀ := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks M.toBlocks₂₁, ← Matrix.fromBlocks_toBlocks M.toBlocks₁₂]
    simp only [ospSympGram_eq_fromBlocks, ospOddEvenGram, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero]
    rw [← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
    constructor
    · rintro ⟨h11, h12, h21, h22⟩
      refine ⟨?_, ?_, (congrArg Matrix.transpose (neg_add_eq_zero.mp h22)).trans
          (Matrix.transpose_transpose _), ?_, ?_,
        (congrArg Matrix.transpose (add_eq_zero_iff_eq_neg.mp h21)).trans
          (by rw [Matrix.transpose_neg])⟩
      · ext a b; simpa [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.one_apply, neg_add_eq_zero] using
          congrArg (fun A : Matrix (Fin l ⊕ Fin l) (Fin r) K ↦ A (Sum.inl b) a) h12
      · ext a b; simpa [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.one_apply, neg_add_eq_zero] using
          congrArg (fun A : Matrix (Fin l ⊕ Fin l) (Fin r) K ↦ A (Sum.inr b) a) h12
      · ext a b; simpa [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.one_apply, add_eq_zero_iff_eq_neg] using
          congrArg (fun A : Matrix (Fin l ⊕ Fin l) (Fin r) K ↦ A (Sum.inl b) a) h11
      · ext a b; simpa [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.one_apply, add_eq_zero_iff_eq_neg] using
          congrArg (fun A : Matrix (Fin l ⊕ Fin l) (Fin r) K ↦ A (Sum.inr b) a) h11
    · rintro ⟨hy1, hx1, hz1, hy, hx, hz⟩
      refine ⟨?_, ?_, by rw [hz, Matrix.transpose_neg, Matrix.transpose_transpose, neg_add_cancel],
        by rw [hz1, Matrix.transpose_transpose, neg_add_cancel]⟩
      · ext (b | b) a
        · have h := congrArg (fun A : Matrix (Fin r) (Fin l) K ↦ A a b) hy; dsimp at h
          simp [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, h]
        · have h := congrArg (fun A : Matrix (Fin r) (Fin l) K ↦ A a b) hx; dsimp at h
          simp [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, h]
      · ext (b | b) a
        · have h := congrArg (fun A : Matrix (Fin r) (Fin l) K ↦ A a b) hy1; dsimp at h
          simp [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, h]
        · have h := congrArg (fun A : Matrix (Fin r) (Fin l) K ↦ A a b) hx1; dsimp at h
          simp [ospEvenEvenGram_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, h]
  rw [hM00, symp_block_iff, hodd]; tauto

/-- Block-matrix characterization of $\mathfrak{osp}(2l|2r)$ inside $\mathfrak{gl}(2l|2r)$. -/
theorem mem_ospSubalgebra_even_iff (l r : ℕ)
    (M : Matrix ((Fin l ⊕ Fin l) ⊕ (Fin r ⊕ Fin r))
      ((Fin l ⊕ Fin l) ⊕ (Fin r ⊕ Fin r)) K) :
    glMatrixEquivEnd K (Fin l ⊕ Fin l) (Fin r ⊕ Fin r) M ∈
        ospSubalgebra
          (prodGrading K ((Fin l ⊕ Fin l) → K) ((Fin r ⊕ Fin r) → K))
          (ospEvenBilin K l r) ↔
      M.toBlocks₁₁.toBlocks₂₂ = -M.toBlocks₁₁.toBlocks₁₁ᵀ ∧
      M.toBlocks₁₁.toBlocks₁₂ᵀ = -M.toBlocks₁₁.toBlocks₁₂ ∧
      M.toBlocks₁₁.toBlocks₂₁ᵀ = -M.toBlocks₁₁.toBlocks₂₁ ∧
      M.toBlocks₂₂.toBlocks₂₂ = -M.toBlocks₂₂.toBlocks₁₁ᵀ ∧
      M.toBlocks₂₂.toBlocks₁₂ᵀ = M.toBlocks₂₂.toBlocks₁₂ ∧
      M.toBlocks₂₂.toBlocks₂₁ᵀ = M.toBlocks₂₂.toBlocks₂₁ ∧
      M.toBlocks₂₁.toBlocks₁₁ = M.toBlocks₁₂.toBlocks₂₂ᵀ ∧
      M.toBlocks₂₁.toBlocks₁₂ = M.toBlocks₁₂.toBlocks₁₂ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₁ = -M.toBlocks₁₂.toBlocks₂₁ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₂ = -M.toBlocks₁₂.toBlocks₁₁ᵀ := by
  rw [ospEvenBilin, ospEvenEvenForm, ospSympForm, mem_ospSubalgebra_glMatrixEquivEnd_iff,
    evenOrth_block_iff, symp_block_iff]
  rw [osp_skew_symp_symm K _ _
    (by simp [ospEvenEvenGram_eq_fromBlocks, Matrix.fromBlocks_transpose])
    (Matrix.J_transpose (Fin r) K)]
  have hodd : M.toBlocks₂₁ᵀ * ospSympGram K r + ospEvenEvenGram K l * M.toBlocks₁₂ = 0 ↔
      M.toBlocks₂₁.toBlocks₁₁ = M.toBlocks₁₂.toBlocks₂₂ᵀ ∧
      M.toBlocks₂₁.toBlocks₁₂ = M.toBlocks₁₂.toBlocks₁₂ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₁ = -M.toBlocks₁₂.toBlocks₂₁ᵀ ∧
      M.toBlocks₂₁.toBlocks₂₂ = -M.toBlocks₁₂.toBlocks₁₁ᵀ := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks M.toBlocks₂₁, ← Matrix.fromBlocks_toBlocks M.toBlocks₁₂]
    simp only [ospSympGram_eq_fromBlocks, ospEvenEvenGram_eq_fromBlocks,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul,
      zero_add, add_zero]
    rw [← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
    refine ⟨fun ⟨h11, h12, h21, h22⟩ ↦
      ⟨(congrArg Matrix.transpose (neg_add_eq_zero.mp h12)).trans (Matrix.transpose_transpose _),
       (congrArg Matrix.transpose (neg_add_eq_zero.mp h22)).trans (Matrix.transpose_transpose _),
       (congrArg Matrix.transpose (add_eq_zero_iff_eq_neg.mp h11)).trans
          (by rw [Matrix.transpose_neg]),
       (congrArg Matrix.transpose (add_eq_zero_iff_eq_neg.mp h21)).trans
          (by rw [Matrix.transpose_neg])⟩,
      fun ⟨h11, h12, h21, h22⟩ ↦
        ⟨by rw [h21, Matrix.transpose_neg, Matrix.transpose_transpose, neg_add_cancel],
         by rw [h11, Matrix.transpose_transpose, neg_add_cancel],
         by rw [h22, Matrix.transpose_neg, Matrix.transpose_transpose, neg_add_cancel],
         by rw [h12, Matrix.transpose_transpose, neg_add_cancel]⟩⟩
  rw [hodd]; tauto

end OrthosymplecticBlockCharacterization

end Papers.arxiv_2510_21477
