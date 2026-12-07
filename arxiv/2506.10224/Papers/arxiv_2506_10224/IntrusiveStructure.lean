module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro N Diaz, Shane A McQuarrie, John T
   Tencer, Patrick J Blonigan, "Interpretable and flexible non-intrusive reduced-order models
   using reproducing kernel Hilbert spaces", arXiv:2506.10224 (v2),
   https://arxiv.org/abs/2506.10224, DOI: https://doi.org/10.1016/j.cma.2026.118734. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10224.Defs
public import Papers.arxiv_2506_10224.ModelReduction

/-!
# Intrusive Polynomial Structure and Affine-Scaled Quartic ROMs (Section 3.3 & Appendix A)

This module formalizes the polynomial structure preservation derivations for intrusive projection-
based reduced-order models of linear-quadratic full-order models from Section 3.3 and Appendix A
of Diaz, McQuarrie, Tencer, and Blonigan (`arXiv:2506.10224v2`) under standard Lean axioms:

- Full-order model vector field `linQuadFomRhs` ($f(q) = A q + H [q \otimes q]$) and symmetry
  predicate `IsSymmQuadOperator`.
- Exact degree-0 through degree-4 operator definitions (`intrusiveQuarticConst`,
  `intrusiveQuarticLin`, `intrusiveQuarticQuad`, `intrusiveQuarticCub`, `intrusiveQuarticQuart`)
  and master expansion `qmIntrusiveRomRhs_linQuadFomRhs` (Appendix A, Equation (A.1)).
- Specializations to centered QM (`qmIntrusiveRomRhs_zero_linQuadFomRhs`), centered POD
  (`qmIntrusiveRomRhs_zero_zero_linQuadFomRhs`), and linear full-order models
  (`qmIntrusiveRomRhs_zero_linearFom`, `qmIntrusiveRomRhs_pod_linearFom`,
  `qmIntrusiveRomRhs_qm_linearFom`).
- The 16-term quartic ROM operator transformation under affine input normalization
  $\tilde{q} = \Sigma \hat{q} + \bar{x}$ (`scaledQuarticConst`, `scaledQuarticLin`,
  `scaledQuarticQuad`, `scaledQuarticCub`, `scaledQuarticQuart`, `scaledQuarticRom_expansion`).

## Main declarations

- `Papers.arxiv_2506_10224.linQuadFomRhs`, `Papers.arxiv_2506_10224.IsSymmQuadOperator`,
  `Papers.arxiv_2506_10224.intrusiveQuarticConst`,
  `Papers.arxiv_2506_10224.intrusiveQuarticLin`,
  `Papers.arxiv_2506_10224.intrusiveQuarticQuad`,
  `Papers.arxiv_2506_10224.intrusiveQuarticCub`,
  `Papers.arxiv_2506_10224.intrusiveQuarticQuart`,
  `Papers.arxiv_2506_10224.qmIntrusiveRomRhs_linQuadFomRhs`,
  `Papers.arxiv_2506_10224.qmIntrusiveRomRhs_zero_linQuadFomRhs`,
  `Papers.arxiv_2506_10224.qmIntrusiveRomRhs_zero_zero_linQuadFomRhs`,
  `Papers.arxiv_2506_10224.scaledQuarticRom_expansion`

## Source correspondence

- `main.tex`: Section 3.3, Appendix A, and Section 6.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_10224

open Matrix BigOperators
open scoped Kronecker

/-! ### 1. Intrusive Reduced-Order Models for Linear-Quadratic Systems (Section 3.3 & Appendix A) -/

/-- Full-order model vector field `f(q) = A *ᵥ q + H *ᵥ (q ⊗ q)` with linear-quadratic
structure. -/
def linQuadFomRhs {n_q : Type*} [Fintype n_q]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ) (q : n_q → ℝ) : n_q → ℝ :=
  A *ᵥ q + H *ᵥ vecKronecker q q

/-- Symmetry predicate `H (q ⊗ p) = H (p ⊗ q)` for a quadratic FOM operator `H`. -/
def IsSymmQuadOperator {n_q : Type*} [Fintype n_q] (H : Matrix n_q (n_q × n_q) ℝ) : Prop :=
  ∀ q p : n_q → ℝ, H *ᵥ vecKronecker q p = H *ᵥ vecKronecker p q

/-- Constant term `c̃ = Vᵀ (A q̄ + H [q̄ ⊗ q̄])` of the uncentered intrusive QM quartic ROM. -/
def intrusiveQuarticConst {n_q r : Type*} [Fintype n_q]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ)
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) : r → ℝ :=
  Vᵀ *ᵥ (A *ᵥ q_bar + H *ᵥ vecKronecker q_bar q_bar)

/-- Linear operator `Ã = Vᵀ A V + Vᵀ H (q̄ ⊗ V + V ⊗ q̄)` of the uncentered intrusive QM quartic
ROM. -/
def intrusiveQuarticLin {n_q r : Type*} [Fintype n_q]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ)
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) : Matrix r r ℝ :=
  Vᵀ * A * V + Vᵀ * H * (vecMatKronecker q_bar V + matVecKronecker V q_bar)

/-- Quadratic operator `H̃₂ = Vᵀ A W + Vᵀ H (q̄ ⊗ W + V ⊗ V + W ⊗ q̄)` of the uncentered intrusive
QM quartic ROM. -/
def intrusiveQuarticQuad {n_q r : Type*} [Fintype n_q]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ)
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) :
    Matrix r (r × r) ℝ :=
  Vᵀ * A * W + Vᵀ * H * (vecMatKronecker q_bar W + (V ⊗ₖ V) + matVecKronecker W q_bar)

/-- Cubic operator `H̃₃ = Vᵀ H (V ⊗ W + W ⊗ V)` of the intrusive QM quartic ROM. -/
def intrusiveQuarticCub {n_q r : Type*} [Fintype n_q]
    (H : Matrix n_q (n_q × n_q) ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) :
    Matrix r ((r × r) × r) ℝ :=
  Vᵀ * H * (matKroneckerAssocLeft V W + (W ⊗ₖ V))

/-- Quartic operator `H̃₄ = Vᵀ H (W ⊗ W)` of the intrusive QM quartic ROM. -/
def intrusiveQuarticQuart {n_q r : Type*} [Fintype n_q]
    (H : Matrix n_q (n_q × n_q) ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) :
    Matrix r (((r × r) × r) × r) ℝ :=
  Vᵀ * H * matKroneckerQuad W W

/-- Kronecker square expansion of the quadratic manifold decoder `g(q̃) ⊗ g(q̃)` into nine terms
grouped by polynomial degree `0, 1, 2, 3, 4` in `q̃`. -/
theorem vecKronecker_qmDecoder {n_q r : Type*} [Fintype r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde : r → ℝ) :
    vecKronecker (qmDecoder q_bar V W q_tilde) (qmDecoder q_bar V W q_tilde) =
      vecKronecker q_bar q_bar +
        (vecMatKronecker q_bar V + matVecKronecker V q_bar) *ᵥ q_tilde +
        (vecMatKronecker q_bar W + (V ⊗ₖ V) + matVecKronecker W q_bar) *ᵥ
          vecKronecker q_tilde q_tilde +
        (matKroneckerAssocLeft V W + (W ⊗ₖ V)) *ᵥ
          vecKronecker3 q_tilde q_tilde q_tilde +
        matKroneckerQuad W W *ᵥ vecKronecker4 q_tilde q_tilde q_tilde q_tilde := by
  have hW_V :
      (W ⊗ₖ V) *ᵥ vecKronecker3 q_tilde q_tilde q_tilde =
        vecKronecker (W *ᵥ vecKronecker q_tilde q_tilde) (V *ᵥ q_tilde) := by
    rw [vecKronecker3_def]
    exact kronecker_mulVec_vecKronecker W V (vecKronecker q_tilde q_tilde) q_tilde
  simp only [qmDecoder_def, add_mulVec, vecMatKronecker_mulVec, matVecKronecker_mulVec,
    kronecker_mulVec_vecKronecker, matKroneckerAssocLeft_mulVec_vecKronecker3,
    matKroneckerQuad_mulVec_vecKronecker4, hW_V, vecKronecker_add_left, vecKronecker_add_right]
  ext p; simp only [Pi.add_apply]; ring

/-- Master quartic polynomial structure theorem for the general uncentered intrusive quadratic
manifold ROM of a linear-quadratic full-order model. -/
theorem qmIntrusiveRomRhs_linQuadFomRhs {n_q r : Type*} [Fintype n_q] [Fintype r]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ)
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde : r → ℝ) :
    qmIntrusiveRomRhs q_bar V W (linQuadFomRhs A H) q_tilde =
      intrusiveQuarticConst A H q_bar V +
        intrusiveQuarticLin A H q_bar V *ᵥ q_tilde +
        intrusiveQuarticQuad A H q_bar V W *ᵥ vecKronecker q_tilde q_tilde +
        intrusiveQuarticCub H V W *ᵥ vecKronecker3 q_tilde q_tilde q_tilde +
        intrusiveQuarticQuart H V W *ᵥ vecKronecker4 q_tilde q_tilde q_tilde q_tilde := by
  rw [qmIntrusiveRomRhs_def]
  unfold linQuadFomRhs intrusiveQuarticConst intrusiveQuarticLin
    intrusiveQuarticQuad intrusiveQuarticCub intrusiveQuarticQuart
  rw [vecKronecker_qmDecoder]
  simp only [qmDecoder_def, mulVec_add, add_mulVec, ← mulVec_mulVec]
  ext i; simp only [Pi.add_apply]; ring

@[simp]
theorem intrusiveQuarticConst_zero {n_q r : Type*} [Fintype n_q]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ) (V : Matrix n_q r ℝ) :
    intrusiveQuarticConst A H 0 V = 0 := by
  simp [intrusiveQuarticConst]

@[simp]
theorem intrusiveQuarticLin_zero {n_q r : Type*} [Fintype n_q]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ) (V : Matrix n_q r ℝ) :
    intrusiveQuarticLin A H 0 V = Vᵀ * A * V := by
  have h1 : vecMatKronecker (0 : n_q → ℝ) V = 0 := by ext; simp
  have h2 : matVecKronecker V (0 : n_q → ℝ) = 0 := by ext; simp
  simp [intrusiveQuarticLin, h1, h2]

@[simp]
theorem intrusiveQuarticQuad_zero {n_q r : Type*} [Fintype n_q]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ)
    (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) :
    intrusiveQuarticQuad A H 0 V W = Vᵀ * A * W + Vᵀ * H * (V ⊗ₖ V) := by
  have h1 : vecMatKronecker (0 : n_q → ℝ) W = 0 := by ext; simp
  have h2 : matVecKronecker W (0 : n_q → ℝ) = 0 := by ext; simp
  simp [intrusiveQuarticQuad, h1, h2]

/-- Centered (`q_bar = 0`) intrusive QM quartic ROM for a linear-quadratic full-order model. -/
theorem qmIntrusiveRomRhs_zero_linQuadFomRhs {n_q r : Type*} [Fintype n_q] [Fintype r]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ)
    (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde : r → ℝ) :
    qmIntrusiveRomRhs 0 V W (linQuadFomRhs A H) q_tilde =
      (Vᵀ * A * V) *ᵥ q_tilde +
        (Vᵀ * A * W + Vᵀ * H * (V ⊗ₖ V)) *ᵥ vecKronecker q_tilde q_tilde +
        intrusiveQuarticCub H V W *ᵥ vecKronecker3 q_tilde q_tilde q_tilde +
        intrusiveQuarticQuart H V W *ᵥ vecKronecker4 q_tilde q_tilde q_tilde q_tilde := by
  rw [qmIntrusiveRomRhs_linQuadFomRhs, intrusiveQuarticConst_zero, intrusiveQuarticLin_zero,
    intrusiveQuarticQuad_zero, zero_add]

/-- Centered POD (`q_bar = 0`, `W = 0`) intrusive quadratic ROM for a linear-quadratic FOM. -/
theorem qmIntrusiveRomRhs_zero_zero_linQuadFomRhs {n_q r : Type*} [Fintype n_q] [Fintype r]
    (A : Matrix n_q n_q ℝ) (H : Matrix n_q (n_q × n_q) ℝ)
    (V : Matrix n_q r ℝ) (q_tilde : r → ℝ) :
    qmIntrusiveRomRhs 0 V 0 (linQuadFomRhs A H) q_tilde =
      (Vᵀ * A * V) *ᵥ q_tilde +
        (Vᵀ * H * (V ⊗ₖ V)) *ᵥ vecKronecker q_tilde q_tilde := by
  have hcub : intrusiveQuarticCub H V (0 : Matrix n_q (r × r) ℝ) = 0 := by
    have h1 : matKroneckerAssocLeft V (0 : Matrix n_q (r × r) ℝ) = 0 := by ext; simp
    have h2 : (0 : Matrix n_q (r × r) ℝ) ⊗ₖ V = 0 := by ext; simp
    simp [intrusiveQuarticCub, h1, h2]
  have hquart : intrusiveQuarticQuart H V (0 : Matrix n_q (r × r) ℝ) = 0 := by
    have h1 : matKroneckerQuad (0 : Matrix n_q (r × r) ℝ) (0 : Matrix n_q (r × r) ℝ) = 0 := by
      ext; simp
    simp [intrusiveQuarticQuart, h1]
  rw [qmIntrusiveRomRhs_zero_linQuadFomRhs, hcub, hquart]
  simp

/-- Centered QM (`q_bar = 0`) intrusive ROM for a purely linear FOM (`H = 0`), reducing to the
linear-quadratic form `(Vᵀ A V) q̃ + (Vᵀ A W) (q̃ ⊗ q̃)`. -/
theorem qmIntrusiveRomRhs_zero_linearFom {n_q r : Type*} [Fintype n_q] [Fintype r]
    (A : Matrix n_q n_q ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde : r → ℝ) :
    qmIntrusiveRomRhs 0 V W (linQuadFomRhs A 0) q_tilde =
      (Vᵀ * A * V) *ᵥ q_tilde + (Vᵀ * A * W) *ᵥ vecKronecker q_tilde q_tilde := by
  rw [qmIntrusiveRomRhs_zero_linQuadFomRhs]
  simp [intrusiveQuarticCub, intrusiveQuarticQuart]

/-- Uncentered POD (`W = 0`) intrusive affine ROM for a linear FOM (`H = 0`):
`Vᵀ (A q̄) + (Vᵀ A V) q̃`. -/
theorem qmIntrusiveRomRhs_pod_linearFom {n_q r : Type*} [Fintype n_q] [Fintype r]
    (A : Matrix n_q n_q ℝ) (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (q_tilde : r → ℝ) :
    qmIntrusiveRomRhs q_bar V 0 (linQuadFomRhs A 0) q_tilde =
      Vᵀ *ᵥ (A *ᵥ q_bar) + (Vᵀ * A * V) *ᵥ q_tilde := by
  rw [qmIntrusiveRomRhs_linQuadFomRhs]
  simp [intrusiveQuarticConst, intrusiveQuarticLin, intrusiveQuarticQuad, intrusiveQuarticCub,
    intrusiveQuarticQuart]

/-- Uncentered QM intrusive quadratic ROM for a linear FOM (`H = 0`):
`Vᵀ (A q̄) + (Vᵀ A V) q̃ + (Vᵀ A W) (q̃ ⊗ q̃)`. -/
theorem qmIntrusiveRomRhs_qm_linearFom {n_q r : Type*} [Fintype n_q] [Fintype r]
    (A : Matrix n_q n_q ℝ) (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ)
    (q_tilde : r → ℝ) :
    qmIntrusiveRomRhs q_bar V W (linQuadFomRhs A 0) q_tilde =
      Vᵀ *ᵥ (A *ᵥ q_bar) + (Vᵀ * A * V) *ᵥ q_tilde +
        (Vᵀ * A * W) *ᵥ vecKronecker q_tilde q_tilde := by
  rw [qmIntrusiveRomRhs_linQuadFomRhs]
  simp [intrusiveQuarticConst, intrusiveQuarticLin, intrusiveQuarticQuad, intrusiveQuarticCub,
    intrusiveQuarticQuart]

/-! ### 2. Affine Input-Scaled Quartic ROM Transformation -/

/-- Constant vector `ĉ` of the input-normalized quartic ROM under the affine state transformation
`q̃ = Σ q̂ + x̄`. -/
def scaledQuarticConst {r : Type*} [Fintype r]
    (Sigma_inv A_tilde : Matrix r r ℝ) (H2_tilde : Matrix r (r × r) ℝ)
    (H3_tilde : Matrix r ((r × r) × r) ℝ) (H4_tilde : Matrix r (((r × r) × r) × r) ℝ)
    (x_bar : r → ℝ) : r → ℝ :=
  Sigma_inv *ᵥ
    (A_tilde *ᵥ x_bar +
      H2_tilde *ᵥ vecKronecker x_bar x_bar +
      H3_tilde *ᵥ vecKronecker3 x_bar x_bar x_bar +
      H4_tilde *ᵥ vecKronecker4 x_bar x_bar x_bar x_bar)

/-- Linear matrix `Â` of the input-normalized quartic ROM under `q̃ = Σ q̂ + x̄`. -/
def scaledQuarticLin {r : Type*} [Fintype r]
    (Sigma_inv Sigma_mat A_tilde : Matrix r r ℝ) (H2_tilde : Matrix r (r × r) ℝ)
    (H3_tilde : Matrix r ((r × r) × r) ℝ) (H4_tilde : Matrix r (((r × r) × r) × r) ℝ)
    (x_bar : r → ℝ) : Matrix r r ℝ :=
  Sigma_inv *
    (A_tilde * Sigma_mat +
      H2_tilde * (matVecKronecker Sigma_mat x_bar + vecMatKronecker x_bar Sigma_mat) +
      H3_tilde *
        (matVecKronecker (matVecKronecker Sigma_mat x_bar) x_bar +
          matVecKronecker (vecMatKronecker x_bar Sigma_mat) x_bar +
          vecMatKronecker (vecKronecker x_bar x_bar) Sigma_mat) +
      H4_tilde *
        (matVecKronecker (matVecKronecker (matVecKronecker Sigma_mat x_bar) x_bar) x_bar +
          matVecKronecker (matVecKronecker (vecMatKronecker x_bar Sigma_mat) x_bar) x_bar +
          matVecKronecker (vecMatKronecker (vecKronecker x_bar x_bar) Sigma_mat) x_bar +
          vecMatKronecker (vecKronecker3 x_bar x_bar x_bar) Sigma_mat))

/-- Quadratic operator `Ĥ₂` of the input-normalized quartic ROM under `q̃ = Σ q̂ + x̄`. -/
def scaledQuarticQuad {r : Type*} [Fintype r]
    (Sigma_inv Sigma_mat : Matrix r r ℝ) (H2_tilde : Matrix r (r × r) ℝ)
    (H3_tilde : Matrix r ((r × r) × r) ℝ) (H4_tilde : Matrix r (((r × r) × r) × r) ℝ)
    (x_bar : r → ℝ) : Matrix r (r × r) ℝ :=
  Sigma_inv *
    (H2_tilde * (Sigma_mat ⊗ₖ Sigma_mat) +
      H3_tilde *
        (matVecKronecker (Sigma_mat ⊗ₖ Sigma_mat) x_bar +
          (matVecKronecker Sigma_mat x_bar ⊗ₖ Sigma_mat) +
          (vecMatKronecker x_bar Sigma_mat ⊗ₖ Sigma_mat)) +
      H4_tilde *
        (matVecKronecker (matVecKronecker (Sigma_mat ⊗ₖ Sigma_mat) x_bar) x_bar +
          matVecKronecker (matVecKronecker Sigma_mat x_bar ⊗ₖ Sigma_mat) x_bar +
          (matVecKronecker (matVecKronecker Sigma_mat x_bar) x_bar ⊗ₖ Sigma_mat) +
          matVecKronecker (vecMatKronecker x_bar Sigma_mat ⊗ₖ Sigma_mat) x_bar +
          (matVecKronecker (vecMatKronecker x_bar Sigma_mat) x_bar ⊗ₖ Sigma_mat) +
          (vecMatKronecker (vecKronecker x_bar x_bar) Sigma_mat ⊗ₖ Sigma_mat)))

/-- Cubic operator `Ĥ₃` of the input-normalized quartic ROM under `q̃ = Σ q̂ + x̄`. -/
def scaledQuarticCub {r : Type*} [Fintype r]
    (Sigma_inv Sigma_mat : Matrix r r ℝ)
    (H3_tilde : Matrix r ((r × r) × r) ℝ) (H4_tilde : Matrix r (((r × r) × r) × r) ℝ)
    (x_bar : r → ℝ) : Matrix r ((r × r) × r) ℝ :=
  Sigma_inv *
    (H3_tilde * ((Sigma_mat ⊗ₖ Sigma_mat) ⊗ₖ Sigma_mat) +
      H4_tilde *
        (matVecKronecker ((Sigma_mat ⊗ₖ Sigma_mat) ⊗ₖ Sigma_mat) x_bar +
          (matVecKronecker (Sigma_mat ⊗ₖ Sigma_mat) x_bar ⊗ₖ Sigma_mat) +
          ((matVecKronecker Sigma_mat x_bar ⊗ₖ Sigma_mat) ⊗ₖ Sigma_mat) +
          ((vecMatKronecker x_bar Sigma_mat ⊗ₖ Sigma_mat) ⊗ₖ Sigma_mat)))

/-- Quartic operator `Ĥ₄ = Σ⁻¹ H̃₄ (Σ ⊗ Σ ⊗ Σ ⊗ Σ)` of the input-normalized quartic ROM under
`q̃ = Σ q̂ + x̄`. -/
def scaledQuarticQuart {r : Type*} [Fintype r]
    (Sigma_inv Sigma_mat : Matrix r r ℝ) (H4_tilde : Matrix r (((r × r) × r) × r) ℝ) :
    Matrix r (((r × r) × r) × r) ℝ :=
  Sigma_inv * H4_tilde * (((Sigma_mat ⊗ₖ Sigma_mat) ⊗ₖ Sigma_mat) ⊗ₖ Sigma_mat)

/-- Complete 16-term quartic expansion under the affine input-normalization state transformation
`q̃ = Σ q̂ + x̄`. -/
theorem scaledQuarticRom_expansion {r : Type*} [Fintype r]
    (Sigma_inv Sigma_mat A_tilde : Matrix r r ℝ) (H2_tilde : Matrix r (r × r) ℝ)
    (H3_tilde : Matrix r ((r × r) × r) ℝ) (H4_tilde : Matrix r (((r × r) × r) × r) ℝ)
    (x_bar q_hat : r → ℝ) :
    Sigma_inv *ᵥ
      (A_tilde *ᵥ (Sigma_mat *ᵥ q_hat + x_bar) +
        H2_tilde *ᵥ vecKronecker (Sigma_mat *ᵥ q_hat + x_bar) (Sigma_mat *ᵥ q_hat + x_bar) +
        H3_tilde *ᵥ
          vecKronecker3 (Sigma_mat *ᵥ q_hat + x_bar) (Sigma_mat *ᵥ q_hat + x_bar)
            (Sigma_mat *ᵥ q_hat + x_bar) +
        H4_tilde *ᵥ
          vecKronecker4 (Sigma_mat *ᵥ q_hat + x_bar) (Sigma_mat *ᵥ q_hat + x_bar)
            (Sigma_mat *ᵥ q_hat + x_bar) (Sigma_mat *ᵥ q_hat + x_bar)) =
      scaledQuarticConst Sigma_inv A_tilde H2_tilde H3_tilde H4_tilde x_bar +
        scaledQuarticLin Sigma_inv Sigma_mat A_tilde H2_tilde H3_tilde H4_tilde x_bar *ᵥ q_hat +
        scaledQuarticQuad Sigma_inv Sigma_mat H2_tilde H3_tilde H4_tilde x_bar *ᵥ
          vecKronecker q_hat q_hat +
        scaledQuarticCub Sigma_inv Sigma_mat H3_tilde H4_tilde x_bar *ᵥ
          vecKronecker3 q_hat q_hat q_hat +
        scaledQuarticQuart Sigma_inv Sigma_mat H4_tilde *ᵥ
          vecKronecker4 q_hat q_hat q_hat q_hat := by
  unfold scaledQuarticConst scaledQuarticLin scaledQuarticQuad scaledQuarticCub scaledQuarticQuart
  simp only [add_mulVec, mulVec_add, ← mulVec_mulVec, vecKronecker4_def, vecKronecker3_def,
    kronecker_mulVec_vecKronecker, vecMatKronecker_mulVec, matVecKronecker_mulVec,
    vecKronecker_add_left, vecKronecker_add_right]
  ext i; simp only [Pi.add_apply]; ring

end Papers.arxiv_2506_10224
