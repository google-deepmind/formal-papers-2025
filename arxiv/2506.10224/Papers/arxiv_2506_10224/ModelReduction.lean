module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro N Diaz, Shane A McQuarrie, John T
   Tencer, Patrick J Blonigan, "Interpretable and flexible non-intrusive reduced-order models
   using reproducing kernel Hilbert spaces", arXiv:2506.10224 (v1),
   https://arxiv.org/abs/2506.10224, DOI: https://doi.org/10.1016/j.cma.2026.118734. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Papers.arxiv_2506_10224.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Projection-Based ROMs, Quadratic Manifolds, Operator Inference, and Euler Lifting

This module formalizes Sections 3.1–3.2, 4.1–4.3, and the algebraic/geometric results of Sections
6.1 and 6.3 of Diaz, McQuarrie, Tencer, and Blonigan (`arXiv:2506.10224v1`) under standard Lean
axioms:

1. **Khatri–Rao and compressed Kronecker products (Remark 3.1)**: bridges canonical
   `Matrix.khatriRao` to `UpperTriIdx` (with `card_upperTriIdx : Fintype.card (UpperTriIdx r) =
   r * (r + 1) / 2`), `compressedKronecker`, `compressQuadMatrix`,
   `mulVec_vecKronecker_eq_compressQuadMatrix`, and unregularized redundant non-uniqueness
   (`qmRegObjective_zero_nonunique`).
2. **Projection-based ROMs and quadratic manifolds (Sections 3.1–3.2)**: `romProjector`,
   `genericIntrusiveRomRhs`, `qmDecoder`, `qmEncoder`, `qmEncoder_qmDecoder`,
   `qmProjector_idempotent`, `qmDecoderJacobian`, genuine Fréchet derivative theorems
   (`hasFDerivAt_qmEncoder`, `hasDerivAt_qmEncoder_comp`, `hasFDerivAt_qmDecoder`,
   `hasDerivAt_qmDecoder_comp`), `transpose_mul_qmDecoderJacobian`, `qmIntrusiveRomRhs`,
   `frobNormSq`, `qmRegObjective`, `qmOptMatrix`, `qmOptMatrix_isUniqueMin`, and
   `transpose_mul_qmOptMatrix`.
3. **Non-intrusive Kernel ROMs and Operator Inference (Sections 4.1–4.3)**: `opInfObjective`,
   columnwise least-squares equivalence (`opInfObjective_eq_sum_columns`), completion of squares
   (`opInfObjective_sub_eq_frobNormSq`, `opInfObjective_le_of_normal_eq`), and push-through duality
   equivalence (`kernelRomFeatureOperator_eq_opInfOperator`).
4. **POD projection optimality and 2D Euler specific-volume lifting (Sections 6.1 & 6.3)**:
   `podProjection_pythagoras`, `podProjection_error_le`, `relLinfL2Error`,
   `podProjection_relLinfL2Error_le`, `eulerPressure`, `toSpecificVolumeState`,
   `ofSpecificVolumeState`, and their bijectivity on physical states.

Intrusive polynomial structure preservation (Section 3.3 and Appendix A) is formalized in
`Papers.arxiv_2506_10224.IntrusiveStructure`.

## Main declarations

- `Papers.arxiv_2506_10224.transpose_khatriRao_col`, `Papers.arxiv_2506_10224.UpperTriIdx`,
  `Papers.arxiv_2506_10224.card_upperTriIdx`, `Papers.arxiv_2506_10224.compressedKronecker`,
  `Papers.arxiv_2506_10224.compressQuadMatrix`,
  `Papers.arxiv_2506_10224.mulVec_vecKronecker_eq_compressQuadMatrix`,
  `Papers.arxiv_2506_10224.qmRegObjective_zero_nonunique`
- `Papers.arxiv_2506_10224.romProjector`, `Papers.arxiv_2506_10224.genericIntrusiveRomRhs`,
  `Papers.arxiv_2506_10224.qmDecoder`, `Papers.arxiv_2506_10224.qmEncoder`,
  `Papers.arxiv_2506_10224.qmEncoder_qmDecoder`,
  `Papers.arxiv_2506_10224.qmProjector_idempotent`,
  `Papers.arxiv_2506_10224.qmDecoderJacobian`, `Papers.arxiv_2506_10224.hasFDerivAt_qmEncoder`,
  `Papers.arxiv_2506_10224.hasDerivAt_qmEncoder_comp`,
  `Papers.arxiv_2506_10224.hasFDerivAt_qmDecoder`,
  `Papers.arxiv_2506_10224.hasDerivAt_qmDecoder_comp`,
  `Papers.arxiv_2506_10224.qmIntrusiveRomRhs`, `Papers.arxiv_2506_10224.qmRegObjective`,
  `Papers.arxiv_2506_10224.qmOptMatrix`, `Papers.arxiv_2506_10224.qmOptMatrix_isUniqueMin`,
  `Papers.arxiv_2506_10224.transpose_mul_qmOptMatrix`
- `Papers.arxiv_2506_10224.opInfObjective`,
  `Papers.arxiv_2506_10224.opInfObjective_eq_sum_columns`,
  `Papers.arxiv_2506_10224.opInfObjective_le_of_normal_eq`,
  `Papers.arxiv_2506_10224.kernelRomFeatureOperator`,
  `Papers.arxiv_2506_10224.opInfOperator`,
  `Papers.arxiv_2506_10224.kernelRomFeatureOperator_eq_opInfOperator`
- `Papers.arxiv_2506_10224.podProjection_pythagoras`,
  `Papers.arxiv_2506_10224.podProjection_error_le`, `Papers.arxiv_2506_10224.relLinfL2Error`,
  `Papers.arxiv_2506_10224.podProjection_relLinfL2Error_le`,
  `Papers.arxiv_2506_10224.eulerPressure`, `Papers.arxiv_2506_10224.toSpecificVolumeState`,
  `Papers.arxiv_2506_10224.ofSpecificVolumeState`

## Source correspondence

- `main.tex`:
  - Section 3.1.
  - Section 3.2 (`\label{eq:quadratic_decoder}`, Remark 3.1 `\label{remark:compressed-kronecker}`).
  - Section 4.1–4.3 (`\label{sec:nonintrusive_rom}`, Remark 4.1).
  - Section 6.1 & 6.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_10224

open Matrix BigOperators

/-! ### 1. Khatri–Rao and Compressed Kronecker Products (Remark 3.1) -/

/-- Each column of the Khatri–Rao product `A.khatriRao B` is the vector Kronecker product of the
corresponding columns of `A` and `B`. -/
theorem transpose_khatriRao_col {m n k : Type*} (A : Matrix m k ℝ) (B : Matrix n k ℝ) (j : k) :
    (Matrix.khatriRao A B)ᵀ j = vecKronecker (Aᵀ j) (Bᵀ j) := by
  ext p; simp [Matrix.khatriRao_apply, vecKronecker_apply]

/-- Upper-triangular index pairs `(i, j) ∈ Fin r × Fin r` with `i ≤ j`, of cardinality
`r (r + 1) / 2`. -/
abbrev UpperTriIdx (r : ℕ) : Type :=
  {p : Fin r × Fin r // p.1 ≤ p.2}

/-- Cardinality of the compressed quadratic index set `UpperTriIdx r` is `r * (r + 1) / 2`
(Remark 3.1). -/
theorem card_upperTriIdx (r : ℕ) : Fintype.card (UpperTriIdx r) = r * (r + 1) / 2 := by
  let S₁ : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let S₂ : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hcard : Fintype.card (UpperTriIdx r) = S₁.card := Fintype.card_subtype _
  have hswap : S₁.card = S₂.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext p; simp [S₁, S₂, le_total]
  have hinter : S₁ ∩ S₂ = Finset.univ.image fun i : Fin r ↦ (i, i) := by
    ext ⟨a, b⟩
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨a, rfl, le_antisymm h1 h2⟩, fun ⟨i, ha, hb⟩ ↦ by subst ha hb; simp⟩
  have hiu := Finset.card_union_add_card_inter S₁ S₂
  rw [hunion, hinter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ,
    Fintype.card_fin, ← hswap] at hiu
  rw [hcard]
  have hmul : 2 * S₁.card = r * (r + 1) := by linarith
  omega

/-- Compressed Kronecker product `q ⊗̃ q` retaining only upper-triangular products `q i * q j` with
`i ≤ j`. -/
def compressedKronecker {r : ℕ} (q : Fin r → ℝ) : UpperTriIdx r → ℝ :=
  fun p ↦ q p.1.1 * q p.1.2

@[simp, grind =]
theorem compressedKronecker_apply {r : ℕ} (q : Fin r → ℝ) (p : UpperTriIdx r) :
    compressedKronecker q p = q p.1.1 * q p.1.2 := by rfl

/-- Column-compressed quadratic coefficient matrix `W̃ : Matrix n_q (UpperTriIdx r) ℝ` associated to
`W : Matrix n_q (Fin r × Fin r) ℝ`, summing off-diagonal column pairs `(i, j)` and `(j, i)` when
`i < j` and keeping diagonal columns `(i, i)`. -/
def compressQuadMatrix {n_q : Type*} {r : ℕ} (W : Matrix n_q (Fin r × Fin r) ℝ) :
    Matrix n_q (UpperTriIdx r) ℝ :=
  Matrix.of fun i p ↦
    if p.1.1 = p.1.2 then W i p.1 else W i (p.1.1, p.1.2) + W i (p.1.2, p.1.1)

@[simp, grind =]
theorem compressQuadMatrix_apply {n_q : Type*} {r : ℕ} (W : Matrix n_q (Fin r × Fin r) ℝ)
    (i : n_q) (p : UpperTriIdx r) :
    compressQuadMatrix W i p =
      if p.1.1 = p.1.2 then W i p.1 else W i (p.1.1, p.1.2) + W i (p.1.2, p.1.1) := by rfl

/-- For every quadratic matrix `W` and vector `q : Fin r → ℝ`, the redundant Kronecker product
action `W *ᵥ (q ⊗ q)` coincides with the compressed Kronecker product action
`compressQuadMatrix W *ᵥ compressedKronecker q`. -/
theorem mulVec_vecKronecker_eq_compressQuadMatrix {n_q : Type*} {r : ℕ}
    (W : Matrix n_q (Fin r × Fin r) ℝ) (q : Fin r → ℝ) :
    W *ᵥ vecKronecker q q = compressQuadMatrix W *ᵥ compressedKronecker q := by
  ext i
  simp only [mulVec, dotProduct, vecKronecker_apply, compressQuadMatrix_apply,
    compressedKronecker_apply]
  have hsub :
      ∑ u : UpperTriIdx r,
          (if u.1.1 = u.1.2 then W i u.1 else W i (u.1.1, u.1.2) + W i (u.1.2, u.1.1)) *
            (q u.1.1 * q u.1.2) =
        ∑ p : Fin r × Fin r,
          if p.1 ≤ p.2 then
            (if p.1 = p.2 then W i p else W i (p.1, p.2) + W i (p.2, p.1)) * (q p.1 * q p.2)
          else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≤ p.2)
      (fun _ ↦ Finset.mem_filter_univ _)
      (fun p : Fin r × Fin r ↦
        (if p.1 = p.2 then W i p else W i (p.1, p.2) + W i (p.2, p.1)) * (q p.1 * q p.2))).symm
  rw [hsub]
  have hsplit :
      ∑ p : Fin r × Fin r, W i p * (q p.1 * q p.2) =
        (∑ p : Fin r × Fin r, if p.1 ≤ p.2 then W i p * (q p.1 * q p.2) else 0) +
          ∑ p : Fin r × Fin r, if ¬p.1 ≤ p.2 then W i p * (q p.1 * q p.2) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p.1 ≤ p.2 <;> simp [h]
  rw [hsplit]
  have hswap :
      (∑ p : Fin r × Fin r, if ¬p.1 ≤ p.2 then W i p * (q p.1 * q p.2) else 0) =
        ∑ p : Fin r × Fin r, if ¬p.2 ≤ p.1 then W i (p.2, p.1) * (q p.2 * q p.1) else 0 :=
    ((Equiv.prodComm (Fin r) (Fin r)).sum_comp
      (fun p : Fin r × Fin r ↦ if ¬p.1 ≤ p.2 then W i p * (q p.1 * q p.2) else 0)).symm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hab : a ≤ b := le_of_lt hlt
    have hba : ¬b ≤ a := not_le_of_gt hlt
    have hne : a ≠ b := ne_of_lt hlt
    simp only [hab, ↓reduceIte, hba, not_false_eq_true, hne]
    ring
  · simp
  · have hab : ¬a ≤ b := not_le_of_gt hgt
    have hba : b ≤ a := le_of_lt hgt
    simp [hab, hba]

/-- Column-wise compressed Khatri–Rao product `A ⊙̃ A` retaining upper-triangular row pairs
`(i, j)` with `i ≤ j`. -/
def compressedKhatriRao {r : ℕ} {k : Type*} (A : Matrix (Fin r) k ℝ) :
    Matrix (UpperTriIdx r) k ℝ :=
  Matrix.of fun p j ↦ A p.1.1 j * A p.1.2 j

@[simp, grind =]
theorem compressedKhatriRao_apply {r : ℕ} {k : Type*} (A : Matrix (Fin r) k ℝ)
    (p : UpperTriIdx r) (j : k) :
    compressedKhatriRao A p j = A p.1.1 j * A p.1.2 j := by rfl

/-- Each column of `compressedKhatriRao A` is the compressed Kronecker product of the corresponding
column of `A`. -/
@[simp]
theorem transpose_compressedKhatriRao_col {r : ℕ} {k : Type*} (A : Matrix (Fin r) k ℝ) (j : k) :
    (compressedKhatriRao A)ᵀ j = compressedKronecker (Aᵀ j) := by rfl

/-- Matrix-product compression identity `W * (A ⊙ A) = compressQuadMatrix W * compressedKhatriRao A`
for all `W : Matrix n_q (Fin r × Fin r) ℝ` and `A : Matrix (Fin r) k ℝ`. -/
theorem mul_khatriRao_self_eq_compressQuadMatrix {n_q k : Type*} {r : ℕ}
    (W : Matrix n_q (Fin r × Fin r) ℝ) (A : Matrix (Fin r) k ℝ) :
    W * Matrix.khatriRao A A = compressQuadMatrix W * compressedKhatriRao A := by
  ext i j
  have h := congr_fun (mulVec_vecKronecker_eq_compressQuadMatrix W (Aᵀ j)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.khatriRao_apply, vecKronecker_apply,
    compressedKronecker_apply] using h

/-! ### 2. Generic Projection-Based ROMs and Quadratic Manifold Reduction -/

/-- State-space reconstruction operator `P = g ∘ h` formed by a decompression map
`g : (r → ℝ) → (n_q → ℝ)` and a compression map `h : (n_q → ℝ) → (r → ℝ)`. -/
def romProjector {n_q r : Type*} (g : (r → ℝ) → (n_q → ℝ)) (h : (n_q → ℝ) → (r → ℝ)) :
    (n_q → ℝ) → (n_q → ℝ) :=
  g ∘ h

@[simp, grind =]
theorem romProjector_apply {n_q r : Type*} (g : (r → ℝ) → (n_q → ℝ))
    (h : (n_q → ℝ) → (r → ℝ)) (q : n_q → ℝ) :
    romProjector g h q = g (h q) := by rfl

/-- When the compression map `h` is a left inverse of the decompression map `g` (`h ∘ g = id`),
the reconstruction operator `P = g ∘ h` is an idempotent projection (`P ∘ P = P`). -/
theorem romProjector_idempotent {n_q r : Type*} {g : (r → ℝ) → (n_q → ℝ)}
    {h : (n_q → ℝ) → (r → ℝ)} (hinv : Function.LeftInverse h g) (q : n_q → ℝ) :
    romProjector g h (romProjector g h q) = romProjector g h q := by
  simp [romProjector, hinv (h q)]

/-- Composition form of `romProjector_idempotent`: `(g ∘ h) ∘ (g ∘ h) = g ∘ h`. -/
theorem romProjector_comp_self {n_q r : Type*} {g : (r → ℝ) → (n_q → ℝ)}
    {h : (n_q → ℝ) → (r → ℝ)} (hinv : Function.LeftInverse h g) :
    romProjector g h ∘ romProjector g h = romProjector g h := by
  ext q i
  exact congr_fun (romProjector_idempotent hinv q) i

/-- Right-hand side `h'(g(q̃)) f(g(q̃))` of a generic intrusive projection-based reduced-order
model associated with decompression `g`, compression Jacobian `h'`, and FOM vector field `f`. -/
def genericIntrusiveRomRhs {n_q r : Type*} [Fintype n_q]
    (h' : (n_q → ℝ) → Matrix r n_q ℝ) (g : (r → ℝ) → (n_q → ℝ))
    (f : (n_q → ℝ) → (n_q → ℝ)) (q_tilde : r → ℝ) : r → ℝ :=
  h' (g q_tilde) *ᵥ f (g q_tilde)

/-- Initial condition `q̃(0) = h(q₀)` of a generic projection-based reduced-order model. -/
def genericIntrusiveRomInit {n_q r : Type*} (h : (n_q → ℝ) → (r → ℝ)) (q₀ : n_q → ℝ) : r → ℝ :=
  h q₀

/-- Quadratic manifold decompression map
`g(q̃) = q̄ + V *ᵥ q̃ + W *ᵥ (q̃ ⊗ q̃)`. -/
def qmDecoder {n_q r : Type*} [Fintype r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde : r → ℝ) :
    n_q → ℝ :=
  q_bar + V *ᵥ q_tilde + W *ᵥ vecKronecker q_tilde q_tilde

/-- Unfolded definition of `qmDecoder`. -/
theorem qmDecoder_def {n_q r : Type*} [Fintype r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde : r → ℝ) :
    qmDecoder q_bar V W q_tilde = q_bar + V *ᵥ q_tilde + W *ᵥ vecKronecker q_tilde q_tilde := by
  rfl

@[simp, grind =]
theorem qmDecoder_apply {n_q r : Type*} [Fintype r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ)
    (q_tilde : r → ℝ) (i : n_q) :
    qmDecoder q_bar V W q_tilde i =
      q_bar i + (V *ᵥ q_tilde) i + (W *ᵥ vecKronecker q_tilde q_tilde) i := by rfl

/-- Affine compression map `h(q) = Vᵀ *ᵥ (q - q̄)` paired with the quadratic manifold decoder. -/
def qmEncoder {n_q r : Type*} [Fintype n_q]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (q : n_q → ℝ) : r → ℝ :=
  Vᵀ *ᵥ (q - q_bar)

@[simp, grind =]
theorem qmEncoder_apply {n_q r : Type*} [Fintype n_q]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (q : n_q → ℝ) (j : r) :
    qmEncoder q_bar V q j = (Vᵀ *ᵥ (q - q_bar)) j := by rfl

/-- When `V` has orthonormal columns (`Vᵀ * V = 1`) and `Vᵀ` annihilates `W` (`Vᵀ * W = 0`),
the affine encoder `qmEncoder q_bar V` is a left inverse of `qmDecoder q_bar V W`. -/
theorem qmEncoder_qmDecoder {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq r]
    (q_bar : n_q → ℝ) {V : Matrix n_q r ℝ} {W : Matrix n_q (r × r) ℝ}
    (hV : Vᵀ * V = 1) (hW : Vᵀ * W = 0) (q_tilde : r → ℝ) :
    qmEncoder q_bar V (qmDecoder q_bar V W q_tilde) = q_tilde := by
  unfold qmEncoder qmDecoder
  have hsub : q_bar + V *ᵥ q_tilde + W *ᵥ vecKronecker q_tilde q_tilde - q_bar =
      V *ᵥ q_tilde + W *ᵥ vecKronecker q_tilde q_tilde := by
    ext i; simp; ring
  rw [hsub, mulVec_add, mulVec_mulVec, mulVec_mulVec, hV, hW, one_mulVec, zero_mulVec, add_zero]

/-- `Function.LeftInverse` packaging of `qmEncoder_qmDecoder`. -/
theorem qmEncoder_leftInverse_qmDecoder {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq r]
    (q_bar : n_q → ℝ) {V : Matrix n_q r ℝ} {W : Matrix n_q (r × r) ℝ}
    (hV : Vᵀ * V = 1) (hW : Vᵀ * W = 0) :
    Function.LeftInverse (qmEncoder q_bar V) (qmDecoder q_bar V W) :=
  qmEncoder_qmDecoder q_bar hV hW

/-- Idempotence of the quadratic manifold reconstruction projector
`qmDecoder q_bar V W ∘ qmEncoder q_bar V` when `Vᵀ * V = 1` and `Vᵀ * W = 0`. -/
theorem qmProjector_idempotent {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq r]
    (q_bar : n_q → ℝ) {V : Matrix n_q r ℝ} {W : Matrix n_q (r × r) ℝ}
    (hV : Vᵀ * V = 1) (hW : Vᵀ * W = 0) (q : n_q → ℝ) :
    romProjector (qmDecoder q_bar V W) (qmEncoder q_bar V)
      (romProjector (qmDecoder q_bar V W) (qmEncoder q_bar V) q) =
      romProjector (qmDecoder q_bar V W) (qmEncoder q_bar V) q :=
  romProjector_idempotent (qmEncoder_leftInverse_qmDecoder q_bar hV hW) q

/-- Jacobian matrix `g'(q̃) = V + W (q̃ ⊗ I + I ⊗ q̃)` of the quadratic manifold decompression map
`qmDecoder q_bar V W` at `q_tilde : r → ℝ`. -/
def qmDecoderJacobian {n_q r : Type*} [Fintype r] [DecidableEq r]
    (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde : r → ℝ) : Matrix n_q r ℝ :=
  V + W * (vecMatKronecker q_tilde 1 + matVecKronecker 1 q_tilde)

/-- Action of `qmDecoderJacobian V W q_tilde` on a tangent direction `v : r → ℝ`. -/
@[simp]
theorem qmDecoderJacobian_mulVec {n_q r : Type*} [Fintype r] [DecidableEq r]
    (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde v : r → ℝ) :
    qmDecoderJacobian V W q_tilde *ᵥ v =
      V *ᵥ v + W *ᵥ (vecKronecker q_tilde v + vecKronecker v q_tilde) := by
  simp [qmDecoderJacobian, add_mulVec, ← mulVec_mulVec]

/-- Exact second-order Taylor expansion of `qmDecoder`:
`g(q̃ + v) = g(q̃) + g'(q̃) v + W (v ⊗ v)`. -/
theorem qmDecoder_add {n_q r : Type*} [Fintype r] [DecidableEq r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde v : r → ℝ) :
    qmDecoder q_bar V W (q_tilde + v) =
      qmDecoder q_bar V W q_tilde + qmDecoderJacobian V W q_tilde *ᵥ v +
        W *ᵥ vecKronecker v v := by
  simp only [qmDecoder, qmDecoderJacobian_mulVec, vecKronecker_add_left, vecKronecker_add_right,
    mulVec_add]
  ext i; simp only [Pi.add_apply]; ring

/-- Genuine Fréchet derivative of the affine encoder `qmEncoder q_bar V`: its derivative at every
full state `q` is the linear map `Vᵀ`. -/
theorem hasFDerivAt_qmEncoder {n_q r : Type*} [Fintype n_q] [Finite r] [DecidableEq n_q]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (q : n_q → ℝ) :
    HasFDerivAt (qmEncoder q_bar V) Vᵀ.toLin'.toContinuousLinearMap q := by
  let : Fintype r := Fintype.ofFinite r
  have heq : qmEncoder q_bar V =
      fun x ↦ Vᵀ.toLin'.toContinuousLinearMap x - Vᵀ *ᵥ q_bar := by
    ext x j
    simp [qmEncoder, mulVec_sub]
  rw [heq]
  simpa only [sub_zero] using
    Vᵀ.toLin'.toContinuousLinearMap.hasFDerivAt.fun_sub (hasFDerivAt_const (Vᵀ *ᵥ q_bar) q)

/-- **Remark 4.1 (Encoder chain rule)**: differentiating the encoded trajectory
`t ↦ qmEncoder q_bar V (q t)` along a differentiable full-order trajectory `q` with velocity `q'`
yields `Vᵀ *ᵥ q'`, justifying reduced time-derivative snapshots `Vᵀ *ᵥ q̇(t_j)`. -/
theorem hasDerivAt_qmEncoder_comp {n_q r : Type*} [Fintype n_q] [Finite r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) {q : ℝ → n_q → ℝ} {q' : n_q → ℝ} {t : ℝ}
    (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ qmEncoder q_bar V (q s)) (Vᵀ *ᵥ q') t := by
  classical
  let : Fintype r := Fintype.ofFinite r
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    using (hasFDerivAt_qmEncoder q_bar V (q t)).comp_hasDerivAt t hq

/-- Genuine Fréchet derivative of the quadratic manifold decoder `qmDecoder q_bar V W`: its
Fréchet derivative at `q_tilde` is the linear map defined by `qmDecoderJacobian V W q_tilde`. -/
theorem hasFDerivAt_qmDecoder {n_q r : Type*} [Finite n_q] [Fintype r] [DecidableEq r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ) (q_tilde : r → ℝ) :
    HasFDerivAt (qmDecoder q_bar V W)
      (qmDecoderJacobian V W q_tilde).toLin'.toContinuousLinearMap q_tilde := by
  let : Fintype n_q := Fintype.ofFinite n_q
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h ↦ qmDecoder q_bar V W (q_tilde + h) - qmDecoder q_bar V W q_tilde -
      (qmDecoderJacobian V W q_tilde).toLin'.toContinuousLinearMap h) =
      fun h ↦ W *ᵥ vecKronecker h h := by
    ext h i
    have hadd := congr_fun (qmDecoder_add q_bar V W q_tilde h) i
    simp only [Pi.sub_apply, Pi.add_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply] at hadd ⊢
    linarith
  rw [hrem, Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := ∑ i : n_q, ∑ p : r × r, |W i p|
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hδ : 0 < c / (C + 1) := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : r → ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hbound : ‖W *ᵥ vecKronecker h h‖ ≤ C * ‖h‖ ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (sq_nonneg _))]
    intro i
    calc
      ‖(W *ᵥ vecKronecker h h) i‖ = |∑ p : r × r, W i p * (h p.1 * h p.2)| := by
        simp [Real.norm_eq_abs, Matrix.mulVec, dotProduct, vecKronecker_apply]
      _ ≤ ∑ p : r × r, |W i p * (h p.1 * h p.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : r × r, |W i p| * ‖h‖ ^ 2 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_le_pi_norm h p.1) (norm_le_pi_norm h p.2) (abs_nonneg _)
            (norm_nonneg _))
          (abs_nonneg _)
      _ = (∑ p : r × r, |W i p|) * ‖h‖ ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ C * ‖h‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact Finset.single_le_sum (f := fun j : n_q ↦ ∑ p : r × r, |W j p|)
          (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hC1 : C * ‖h‖ ≤ c := by
    have hlt : C * ‖h‖ ≤ (C + 1) * (c / (C + 1)) := by
      have h1 : C * ‖h‖ ≤ (C + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      have h2 : (C + 1) * ‖h‖ ≤ (C + 1) * (c / (C + 1)) :=
        mul_le_mul_of_nonneg_left hh.le (by linarith)
      exact h1.trans h2
    rwa [mul_div_cancel₀ c (by linarith)] at hlt
  calc
    ‖W *ᵥ vecKronecker h h‖ ≤ C * ‖h‖ ^ 2 := hbound
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hC1 (norm_nonneg h)

/-- Chain rule for a trajectory lifted through `qmDecoder q_bar V W`: if `q_hat` has time
derivative `v` at `s`, then `τ ↦ qmDecoder q_bar V W (q_hat τ)` has time derivative
`qmDecoderJacobian V W (q_hat s) *ᵥ v` at `s`. -/
theorem hasDerivAt_qmDecoder_comp {n_q r : Type*} [Finite n_q] [Fintype r] [DecidableEq r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ)
    {q_hat : ℝ → r → ℝ} {v : r → ℝ} {s : ℝ} (hq : HasDerivAt q_hat v s) :
    HasDerivAt (fun τ ↦ qmDecoder q_bar V W (q_hat τ))
      (qmDecoderJacobian V W (q_hat s) *ᵥ v) s := by
  let : Fintype n_q := Fintype.ofFinite n_q
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using
    (hasFDerivAt_qmDecoder q_bar V W (q_hat s)).comp_hasDerivAt s hq

/-- When `Vᵀ * V = 1` and `Vᵀ * W = 0`, `Vᵀ` is a left inverse of the decoder Jacobian
`qmDecoderJacobian V W q_tilde` at every reduced state `q_tilde`. -/
theorem transpose_mul_qmDecoderJacobian {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq r]
    {V : Matrix n_q r ℝ} {W : Matrix n_q (r × r) ℝ}
    (hV : Vᵀ * V = 1) (hW : Vᵀ * W = 0) (q_tilde : r → ℝ) :
    Vᵀ * qmDecoderJacobian V W q_tilde = 1 := by
  unfold qmDecoderJacobian
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hV, hW, Matrix.zero_mul, add_zero]

/-- Right-hand side `f̃(q̃) = Vᵀ f(q̄ + V q̃ + W [q̃ ⊗ q̃])` of the intrusive quadratic manifold
reduced-order model. -/
def qmIntrusiveRomRhs {n_q r : Type*} [Fintype n_q] [Fintype r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ)
    (f : (n_q → ℝ) → (n_q → ℝ)) (q_tilde : r → ℝ) : r → ℝ :=
  Vᵀ *ᵥ f (qmDecoder q_bar V W q_tilde)

/-- Unfolded definition of `qmIntrusiveRomRhs`. -/
theorem qmIntrusiveRomRhs_def {n_q r : Type*} [Fintype n_q] [Fintype r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ)
    (f : (n_q → ℝ) → (n_q → ℝ)) (q_tilde : r → ℝ) :
    qmIntrusiveRomRhs q_bar V W f q_tilde = Vᵀ *ᵥ f (qmDecoder q_bar V W q_tilde) := by rfl

/-- `qmIntrusiveRomRhs` is the specialization of `genericIntrusiveRomRhs` to `qmDecoder` and
the constant compression Jacobian `h'(q) = Vᵀ`. -/
theorem qmIntrusiveRomRhs_eq_genericIntrusiveRomRhs {n_q r : Type*} [Fintype n_q] [Fintype r]
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ)
    (f : (n_q → ℝ) → (n_q → ℝ)) (q_tilde : r → ℝ) :
    qmIntrusiveRomRhs q_bar V W f q_tilde =
      genericIntrusiveRomRhs (fun _ ↦ Vᵀ) (qmDecoder q_bar V W) f q_tilde := by rfl

/-- Average training snapshot `q̄ = (1 / |idx|) ∑_{k ∈ idx} q_k`. -/
noncomputable def averageSnapshot {idx n_q : Type*} [Fintype idx]
    (snapshots : idx → n_q → ℝ) : n_q → ℝ :=
  ((Fintype.card idx : ℝ)⁻¹) • ∑ k : idx, snapshots k

/-- Shifted snapshot matrix `Q` whose `k`-th column is `snapshots k - q_bar`. -/
def shiftedSnapshotMatrix {idx n_q : Type*} (snapshots : idx → n_q → ℝ) (q_bar : n_q → ℝ) :
    Matrix n_q idx ℝ :=
  Matrix.of fun i k ↦ snapshots k i - q_bar i

@[simp, grind =]
theorem shiftedSnapshotMatrix_apply {idx n_q : Type*} (snapshots : idx → n_q → ℝ)
    (q_bar : n_q → ℝ) (i : n_q) (k : idx) :
    shiftedSnapshotMatrix snapshots q_bar i k = snapshots k i - q_bar i := by rfl

/-- Shifting a nonempty family of snapshots by `averageSnapshot snapshots` centers every row of the
snapshot matrix so its column sum is zero. -/
theorem sum_shiftedSnapshotMatrix_averageSnapshot {idx n_q : Type*} [Fintype idx] [Nonempty idx]
    (snapshots : idx → n_q → ℝ) (i : n_q) :
    ∑ k : idx, shiftedSnapshotMatrix snapshots (averageSnapshot snapshots) i k = 0 := by
  simp only [shiftedSnapshotMatrix_apply, averageSnapshot, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]

/-! ### 3. Regularized Least-Squares Learning for Quadratic Manifolds -/

/-- Squared Frobenius norm `‖A‖_F^2 = trace (Aᵀ * A)` of a real matrix `A : Matrix m n ℝ`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Matrix.trace (Aᵀ * A)

/-- Explicit entrywise sum representation `‖A‖_F^2 = ∑ᵢ ∑ⱼ (A i j)^2`. -/
theorem frobNormSq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  simp only [frobNormSq, trace, diag, Matrix.mul_apply, transpose_apply, sq]
  rw [Finset.sum_comm]

/-- Entrywise expansion of `trace (Xᵀ * Y)`. -/
theorem trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    Matrix.trace (Xᵀ * Y) = ∑ i : m, ∑ j : n, X i j * Y i j := by
  simp only [trace, diag, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)

@[simp]
theorem frobNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  have hi : ∑ k : n, A i k ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ sq_nonneg (A i' j'))).mp h i (Finset.mem_univ i)
  have hij : A i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg (A i j'))).mp hi j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hij

@[simp]
theorem frobNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNormSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobNormSq]

@[simp]
theorem frobNormSq_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  unfold frobNormSq
  rw [transpose_transpose, Matrix.trace_mul_comm]

theorem frobNormSq_add {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobNormSq (X + Y) = frobNormSq X + frobNormSq Y + 2 * Matrix.trace (Xᵀ * Y) := by
  simp only [frobNormSq_eq_sum, trace_transpose_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp; ring

theorem frobNormSq_sub {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobNormSq (X - Y) = frobNormSq X + frobNormSq Y - 2 * Matrix.trace (Xᵀ * Y) := by
  simp only [frobNormSq_eq_sum, trace_transpose_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp; ring

/-- Regularized Frobenius least-squares objective
`‖(I - V Vᵀ) Q - W Φ‖_F^2 + ρ ‖W‖_F^2` for quadratic manifold coefficient matrix `W`. -/
def qmRegObjective {n_q r m idx : Type*} [Fintype n_q] [Fintype r] [Fintype m] [Fintype idx]
    [DecidableEq n_q]
    (V : Matrix n_q r ℝ) (Q : Matrix n_q m ℝ) (ρ : ℝ)
    (W : Matrix n_q idx ℝ) (Phi : Matrix idx m ℝ) : ℝ :=
  frobNormSq ((1 - V * Vᵀ) * Q - W * Phi) + ρ * frobNormSq W

/-- **Remark 3.1 non-uniqueness without regularization**: when `r ≥ 2` and `n_q` is nonempty, the
unregularized (`ρ = 0`) quadratic manifold objective using the redundant Khatri–Rao product
`Matrix.khatriRao A A` is invariant under skew-symmetric off-diagonal perturbations `W ↦ W + Δ`, so
its minimizer is never unique. -/
theorem qmRegObjective_zero_nonunique {n_q m : Type*} [Fintype n_q] [Nonempty n_q]
    [DecidableEq n_q] [Fintype m] {r : ℕ} (hr : 2 ≤ r)
    (V : Matrix n_q (Fin r) ℝ) (Q : Matrix n_q m ℝ) (A : Matrix (Fin r) m ℝ)
    (W : Matrix n_q (Fin r × Fin r) ℝ) :
    ∃ W' : Matrix n_q (Fin r × Fin r) ℝ, W' ≠ W ∧
      qmRegObjective V Q 0 W' (Matrix.khatriRao A A) =
        qmRegObjective V Q 0 W (Matrix.khatriRao A A) := by
  obtain ⟨i₀⟩ := ‹Nonempty n_q›
  let p₁ : Fin r × Fin r := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p₂ : Fin r × Fin r := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hp : p₁ ≠ p₂ := by
    intro h; have h0 := congrArg (fun p : Fin r × Fin r ↦ p.1.val) h; simp [p₁, p₂] at h0
  let Δ : Matrix n_q (Fin r × Fin r) ℝ :=
    Matrix.of fun i p ↦ if i = i₀ then (if p = p₁ then 1 else if p = p₂ then -1 else 0) else 0
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun M : Matrix n_q (Fin r × Fin r) ℝ ↦ M i₀ p₁) h0
    simp [Δ] at h1
  have hΔ_mul : Δ * Matrix.khatriRao A A = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Δ, Matrix.of_apply, Matrix.khatriRao_apply, Matrix.zero_apply]
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, ite_mul, one_mul, neg_mul, zero_mul]
      have hsum :
          (∑ p : Fin r × Fin r,
              if p = p₁ then A p.1 j * A p.2 j
              else if p = p₂ then -(A p.1 j * A p.2 j) else 0) =
            (A p₁.1 j * A p₁.2 j) + (-(A p₂.1 j * A p₂.2 j)) := by
        rw [Finset.sum_eq_add p₁ p₂ hp]
        · simp [hp.symm]
        · intro p _ ⟨hp₁, hp₂⟩; simp [hp₁, hp₂]
        · exact fun h ↦ absurd (Finset.mem_univ p₁) h
        · exact fun h ↦ absurd (Finset.mem_univ p₂) h
      rw [hsum]; dsimp [p₁, p₂]; ring
    · simp [hi]
  refine ⟨W + Δ, fun h ↦ hΔ_ne (add_left_cancel (a := W) (by simpa using h)), ?_⟩
  simp only [qmRegObjective, Matrix.add_mul, hΔ_mul, add_zero, zero_mul]

/-- For any solution `W₀` of the QM normal equations
`W₀ * (Phi * Phiᵀ + ρ • 1) = (1 - V * Vᵀ) * Q * Phiᵀ`, the objective difference
`qmRegObjective V Q ρ W Phi - qmRegObjective V Q ρ W₀ Phi` completes the square to
`‖(W - W₀) Φ‖_F^2 + ρ ‖W - W₀‖_F^2`. -/
theorem qmRegObjective_sub_eq_frobNormSq {n_q r m idx : Type*}
    [Fintype n_q] [Fintype r] [Fintype m] [Fintype idx] [DecidableEq n_q] [DecidableEq idx]
    (V : Matrix n_q r ℝ) (Q : Matrix n_q m ℝ) (ρ : ℝ) (Phi : Matrix idx m ℝ)
    (W W₀ : Matrix n_q idx ℝ)
    (hW₀ : W₀ * (Phi * Phiᵀ + ρ • 1) = (1 - V * Vᵀ) * Q * Phiᵀ) :
    qmRegObjective V Q ρ W Phi - qmRegObjective V Q ρ W₀ Phi =
      frobNormSq ((W - W₀) * Phi) + ρ * frobNormSq (W - W₀) := by
  unfold qmRegObjective
  have hdecomp1 :
      (1 - V * Vᵀ) * Q - W * Phi =
        ((1 - V * Vᵀ) * Q - W₀ * Phi) - (W - W₀) * Phi := by
    rw [Matrix.sub_mul W W₀ Phi]
    abel
  have hdecomp2 : W = W₀ + (W - W₀) := by abel
  rw [hdecomp1, frobNormSq_sub]
  conv_lhs =>
    arg 1
    arg 2
    rw [hdecomp2, frobNormSq_add]
  have htrace :
      Matrix.trace (((1 - V * Vᵀ) * Q - W₀ * Phi)ᵀ * ((W - W₀) * Phi)) =
        ρ * Matrix.trace (W₀ᵀ * (W - W₀)) := by
    have hcycle :
        Matrix.trace (((1 - V * Vᵀ) * Q - W₀ * Phi)ᵀ * ((W - W₀) * Phi)) =
          Matrix.trace ((((1 - V * Vᵀ) * Q - W₀ * Phi) * Phiᵀ)ᵀ * (W - W₀)) := by
      rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (((1 - V * Vᵀ) * Q - W₀ * Phi)ᵀ * (W - W₀)) Phi,
        ← Matrix.mul_assoc]
    rw [hcycle]
    have hnorm : ((1 - V * Vᵀ) * Q - W₀ * Phi) * Phiᵀ = ρ • W₀ := by
      have h1 : W₀ * (Phi * Phiᵀ) + ρ • W₀ = (1 - V * Vᵀ) * Q * Phiᵀ := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hW₀
        exact hW₀
      rw [Matrix.sub_mul ((1 - V * Vᵀ) * Q) (W₀ * Phi) Phiᵀ,
        Matrix.mul_assoc W₀ Phi Phiᵀ, ← h1, add_sub_cancel_left]
    rw [hnorm, transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  linarith

private theorem dotProduct_self_nonneg_real {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private theorem dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg_real x) fun hzero ↦ hx ?_
  ext i
  have hi : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (x j))).mp hzero.symm
      i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

/-- Positive definiteness of the regularized Gram matrix `Phi * Phiᵀ + ρ • 1` for `0 < ρ`. -/
theorem posDef_mul_transpose_add_smul_one {idx m : Type*} [Finite idx] [Fintype m]
    [DecidableEq idx] (Phi : Matrix idx m ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Matrix.PosDef (Phi * Phiᵀ + ρ • (1 : Matrix idx idx ℝ)) := by
  cases nonempty_fintype idx
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simp [Matrix.mul_apply, mul_comm, Matrix.one_apply, eq_comm]
  · change 0 < dotProduct x ((Phi * Phiᵀ + ρ • 1) *ᵥ x)
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact add_pos_of_nonneg_of_pos (dotProduct_self_nonneg_real (Phiᵀ *ᵥ x))
      (mul_pos hρ (dotProduct_self_pos_of_ne_zero hx))

/-- Invertibility (`IsUnit`) of `Phi * Phiᵀ + ρ • 1` for `0 < ρ`. -/
theorem isUnit_mul_transpose_add_smul_one {idx m : Type*} [Fintype idx] [Fintype m]
    [DecidableEq idx] (Phi : Matrix idx m ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsUnit (Phi * Phiᵀ + ρ • (1 : Matrix idx idx ℝ)) :=
  (posDef_mul_transpose_add_smul_one Phi hρ).isUnit

/-- Closed-form regularized least-squares quadratic manifold operator
`W_opt = (1 - V * Vᵀ) * Q * Phiᵀ * (Phi * Phiᵀ + ρ • 1)⁻¹`. -/
noncomputable def qmOptMatrix {n_q r m idx : Type*}
    [Fintype n_q] [Fintype r] [Fintype m] [Fintype idx] [DecidableEq n_q] [DecidableEq idx]
    (V : Matrix n_q r ℝ) (Q : Matrix n_q m ℝ) (ρ : ℝ) (Phi : Matrix idx m ℝ) :
    Matrix n_q idx ℝ :=
  (1 - V * Vᵀ) * Q * Phiᵀ * (Phi * Phiᵀ + ρ • 1)⁻¹

/-- For `0 < ρ`, `qmOptMatrix V Q ρ Phi` satisfies the QM normal equations. -/
theorem qmOptMatrix_normal_eq {n_q r m idx : Type*}
    [Fintype n_q] [Fintype r] [Fintype m] [Fintype idx] [DecidableEq n_q] [DecidableEq idx]
    (V : Matrix n_q r ℝ) (Q : Matrix n_q m ℝ) {ρ : ℝ} (hρ : 0 < ρ) (Phi : Matrix idx m ℝ) :
    qmOptMatrix V Q ρ Phi * (Phi * Phiᵀ + ρ • 1) = (1 - V * Vᵀ) * Q * Phiᵀ := by
  unfold qmOptMatrix
  have hU : IsUnit (Phi * Phiᵀ + ρ • (1 : Matrix idx idx ℝ)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_add_smul_one Phi hρ)
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]

/-- For `0 < ρ`, `qmOptMatrix V Q ρ Phi` is a global minimizer of `qmRegObjective V Q ρ · Phi`. -/
theorem qmRegObjective_qmOptMatrix_le {n_q r m idx : Type*}
    [Fintype n_q] [Fintype r] [Fintype m] [Fintype idx] [DecidableEq n_q] [DecidableEq idx]
    (V : Matrix n_q r ℝ) (Q : Matrix n_q m ℝ) {ρ : ℝ} (hρ : 0 < ρ) (Phi : Matrix idx m ℝ)
    (W : Matrix n_q idx ℝ) :
    qmRegObjective V Q ρ (qmOptMatrix V Q ρ Phi) Phi ≤ qmRegObjective V Q ρ W Phi := by
  have hdiff := qmRegObjective_sub_eq_frobNormSq V Q ρ Phi W (qmOptMatrix V Q ρ Phi)
    (qmOptMatrix_normal_eq V Q hρ Phi)
  have h1 : 0 ≤ frobNormSq ((W - qmOptMatrix V Q ρ Phi) * Phi) := frobNormSq_nonneg _
  have h2 : 0 ≤ ρ * frobNormSq (W - qmOptMatrix V Q ρ Phi) :=
    mul_nonneg (le_of_lt hρ) (frobNormSq_nonneg _)
  linarith

/-- For `0 < ρ`, `qmOptMatrix V Q ρ Phi` is the unique global minimizer of
`qmRegObjective V Q ρ · Phi`. -/
theorem qmOptMatrix_isUniqueMin {n_q r m idx : Type*}
    [Fintype n_q] [Fintype r] [Fintype m] [Fintype idx] [DecidableEq n_q] [DecidableEq idx]
    (V : Matrix n_q r ℝ) (Q : Matrix n_q m ℝ) {ρ : ℝ} (hρ : 0 < ρ) (Phi : Matrix idx m ℝ)
    (W : Matrix n_q idx ℝ) :
    qmRegObjective V Q ρ W Phi = qmRegObjective V Q ρ (qmOptMatrix V Q ρ Phi) Phi ↔
      W = qmOptMatrix V Q ρ Phi := by
  refine ⟨fun heq ↦ ?_, fun hW ↦ by rw [hW]⟩
  have hdiff := qmRegObjective_sub_eq_frobNormSq V Q ρ Phi W (qmOptMatrix V Q ρ Phi)
    (qmOptMatrix_normal_eq V Q hρ Phi)
  have h1 : 0 ≤ frobNormSq ((W - qmOptMatrix V Q ρ Phi) * Phi) := frobNormSq_nonneg _
  have h2 : 0 ≤ frobNormSq (W - qmOptMatrix V Q ρ Phi) := frobNormSq_nonneg _
  have hzero : frobNormSq (W - qmOptMatrix V Q ρ Phi) = 0 := by nlinarith
  exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hzero)

/-- Whenever `V` has orthonormal columns (`Vᵀ * V = 1`), the optimal quadratic manifold matrix
`qmOptMatrix V Q ρ Phi` automatically satisfies the orthogonality constraint `Vᵀ * W_opt = 0`. -/
theorem transpose_mul_qmOptMatrix {n_q r m idx : Type*}
    [Fintype n_q] [Fintype r] [Fintype m] [Fintype idx] [DecidableEq n_q] [DecidableEq r]
    [DecidableEq idx]
    {V : Matrix n_q r ℝ} (hV : Vᵀ * V = 1)
    (Q : Matrix n_q m ℝ) (ρ : ℝ) (Phi : Matrix idx m ℝ) :
    Vᵀ * qmOptMatrix V Q ρ Phi = 0 := by
  unfold qmOptMatrix
  have hproj : Vᵀ * (1 - V * Vᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV, Matrix.one_mul, sub_self]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hproj, Matrix.zero_mul,
    Matrix.zero_mul, Matrix.zero_mul]

/-! ### 4. Operator Inference Regression and Push-Through Equivalence (Section 4.3) -/

/-- Operator Inference (OpInf) Tikhonov-regularized least-squares objective
`‖Ẑᵀ - D Ôᵀ‖_F^2 + ‖Γ Ôᵀ‖_F^2`, where `D = Φ(Q̂)ᵀ : Matrix m n_φ ℝ` is the data matrix and
`Ẑ : Matrix r m ℝ` is the reduced time-derivative matrix. -/
def opInfObjective {m n_φ r : Type*} [Fintype m] [Fintype n_φ] [Fintype r]
    (D : Matrix m n_φ ℝ) (Z_hat : Matrix r m ℝ) (Γ : Matrix n_φ n_φ ℝ)
    (O_hat : Matrix r n_φ ℝ) : ℝ :=
  frobNormSq (Z_hatᵀ - D * O_hatᵀ) + frobNormSq (Γ * O_hatᵀ)

/-- Equivalence between the matrix Frobenius form `opInfObjective Φ_Qᵀ Z_hat Γ O_hat` and the
columnwise sum-of-squares form `∑ j, ‖Z_hat[:, j] - O_hat *ᵥ Φ_Q[:, j]‖_2^2 + ‖Γ O_hatᵀ‖_F^2`
(Equation (4.10b)). -/
theorem opInfObjective_eq_sum_columns {m n_φ r : Type*} [Fintype m] [Fintype n_φ] [Fintype r]
    (Φ_Q : Matrix n_φ m ℝ) (Z_hat : Matrix r m ℝ) (Γ : Matrix n_φ n_φ ℝ)
    (O_hat : Matrix r n_φ ℝ) :
    opInfObjective Φ_Qᵀ Z_hat Γ O_hat =
      (∑ j : m, dotProduct (Z_hatᵀ j - O_hat *ᵥ Φ_Qᵀ j) (Z_hatᵀ j - O_hat *ᵥ Φ_Qᵀ j)) +
        frobNormSq (Γ * O_hatᵀ) := by
  unfold opInfObjective
  congr 1
  rw [frobNormSq_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dotProduct, Pi.sub_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.mulVec, sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (∑ k : n_φ, Φ_Q k j * O_hat i k) = ∑ k : n_φ, O_hat i k * Φ_Q k j :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hmul]

/-- Quadratic completion of squares for the Operator Inference objective around any solution `O₀`
of the OpInf normal equations `(Dᵀ * D + Γᵀ * Γ) * O₀ᵀ = Dᵀ * Z_hatᵀ`. -/
theorem opInfObjective_sub_eq_frobNormSq {m n_φ r : Type*} [Fintype m] [Fintype n_φ] [Fintype r]
    (D : Matrix m n_φ ℝ) (Z_hat : Matrix r m ℝ) (Γ : Matrix n_φ n_φ ℝ)
    (O O₀ : Matrix r n_φ ℝ)
    (hO₀ : (Dᵀ * D + Γᵀ * Γ) * O₀ᵀ = Dᵀ * Z_hatᵀ) :
    opInfObjective D Z_hat Γ O - opInfObjective D Z_hat Γ O₀ =
      frobNormSq (D * (O - O₀)ᵀ) + frobNormSq (Γ * (O - O₀)ᵀ) := by
  unfold opInfObjective
  have hdecomp1 :
      Z_hatᵀ - D * Oᵀ = (Z_hatᵀ - D * O₀ᵀ) - D * (O - O₀)ᵀ := by
    rw [transpose_sub, Matrix.mul_sub]
    abel
  have hdecomp2 :
      Γ * Oᵀ = Γ * O₀ᵀ + Γ * (O - O₀)ᵀ := by
    rw [transpose_sub, Matrix.mul_sub]
    abel
  rw [hdecomp1, hdecomp2, frobNormSq_sub, frobNormSq_add]
  have htrace :
      Matrix.trace ((Z_hatᵀ - D * O₀ᵀ)ᵀ * (D * (O - O₀)ᵀ)) =
        Matrix.trace ((Γ * O₀ᵀ)ᵀ * (Γ * (O - O₀)ᵀ)) := by
    have h1 :
        (Z_hatᵀ - D * O₀ᵀ)ᵀ * (D * (O - O₀)ᵀ) =
          (Dᵀ * (Z_hatᵀ - D * O₀ᵀ))ᵀ * (O - O₀)ᵀ := by
      rw [transpose_mul Dᵀ (Z_hatᵀ - D * O₀ᵀ), transpose_transpose, Matrix.mul_assoc]
    have h2 :
        (Γ * O₀ᵀ)ᵀ * (Γ * (O - O₀)ᵀ) =
          (Γᵀ * (Γ * O₀ᵀ))ᵀ * (O - O₀)ᵀ := by
      rw [transpose_mul Γᵀ (Γ * O₀ᵀ), transpose_transpose, Matrix.mul_assoc]
    have hnorm : Dᵀ * (Z_hatᵀ - D * O₀ᵀ) = Γᵀ * (Γ * O₀ᵀ) := by
      rw [Matrix.mul_sub, ← hO₀, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        add_sub_cancel_left]
    rw [h1, h2, hnorm]
  linarith

/-- Trace-form quadratic completion of squares for the Operator Inference objective around a
solution `O₀` of `(Dᵀ * D + Γᵀ * Γ) * O₀ᵀ = Dᵀ * Z_hatᵀ`. -/
theorem opInfObjective_sub_eq_trace {m n_φ r : Type*} [Fintype m] [Fintype n_φ] [Fintype r]
    (D : Matrix m n_φ ℝ) (Z_hat : Matrix r m ℝ) (Γ : Matrix n_φ n_φ ℝ)
    (O O₀ : Matrix r n_φ ℝ)
    (hO₀ : (Dᵀ * D + Γᵀ * Γ) * O₀ᵀ = Dᵀ * Z_hatᵀ) :
    opInfObjective D Z_hat Γ O - opInfObjective D Z_hat Γ O₀ =
      Matrix.trace ((Oᵀ - O₀ᵀ)ᵀ * (Dᵀ * D + Γᵀ * Γ) * (Oᵀ - O₀ᵀ)) := by
  rw [opInfObjective_sub_eq_frobNormSq D Z_hat Γ O O₀ hO₀]
  unfold frobNormSq
  rw [← trace_add]
  congr 1
  rw [transpose_sub, transpose_mul, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc ((Oᵀ - O₀ᵀ)ᵀ) (Dᵀ) D, Matrix.mul_assoc ((Oᵀ - O₀ᵀ)ᵀ) (Γᵀ) Γ,
    ← Matrix.add_mul, ← Matrix.mul_add]

/-- Any solution `O₀` of the OpInf normal equations `(Dᵀ * D + Γᵀ * Γ) * O₀ᵀ = Dᵀ * Z_hatᵀ` is a
global minimizer of `opInfObjective D Z_hat Γ`. -/
theorem opInfObjective_le_of_normal_eq {m n_φ r : Type*} [Fintype m] [Fintype n_φ] [Fintype r]
    (D : Matrix m n_φ ℝ) (Z_hat : Matrix r m ℝ) (Γ : Matrix n_φ n_φ ℝ)
    (O O₀ : Matrix r n_φ ℝ)
    (hO₀ : (Dᵀ * D + Γᵀ * Γ) * O₀ᵀ = Dᵀ * Z_hatᵀ) :
    opInfObjective D Z_hat Γ O₀ ≤ opInfObjective D Z_hat Γ O := by
  have hdiff := opInfObjective_sub_eq_frobNormSq D Z_hat Γ O O₀ hO₀
  have h1 : 0 ≤ frobNormSq (D * (O - O₀)ᵀ) := frobNormSq_nonneg _
  have h2 : 0 ≤ frobNormSq (Γ * (O - O₀)ᵀ) := frobNormSq_nonneg _
  linarith

/-- Closed-form feature-map Kernel ROM coefficient matrix
`C = Ẑ (Φ_Qᵀ G Φ_Q + γ I)⁻¹ Φ_Qᵀ G`. -/
noncomputable def kernelRomFeatureOperator {r n_φ m : Type*}
    [Fintype m] [Fintype n_φ] [DecidableEq m]
    (Z_hat : Matrix r m ℝ) (Φ_Q : Matrix n_φ m ℝ) (G : Matrix n_φ n_φ ℝ) (γ : ℝ) :
    Matrix r n_φ ℝ :=
  Z_hat * (Φ_Qᵀ * G * Φ_Q + γ • 1)⁻¹ * Φ_Qᵀ * G

/-- Closed-form Operator Inference coefficient matrix
`Ô = Ẑ Φ_Qᵀ (Φ_Q Φ_Qᵀ + Γᵀ Γ)⁻¹`. -/
noncomputable def opInfOperator {r n_φ m : Type*}
    [Fintype m] [Fintype n_φ] [DecidableEq n_φ]
    (Z_hat : Matrix r m ℝ) (Φ_Q : Matrix n_φ m ℝ) (Γ : Matrix n_φ n_φ ℝ) :
    Matrix r n_φ ℝ :=
  Z_hat * Φ_Qᵀ * (Φ_Q * Φ_Qᵀ + Γᵀ * Γ)⁻¹

/-- Push-through algebraic intertwining identity relating the `m × m` feature-map Kernel ROM
Gram matrix `Φ_Qᵀ G Φ_Q + γ I` and the `n_φ × n_φ` OpInf normal matrix `Φ_Q Φ_Qᵀ + Γᵀ Γ` whenever
`G * (Γᵀ * Γ) = γ • 1`. -/
theorem kernelRom_opInf_intertwining {n_φ m : Type*} [Fintype m] [Fintype n_φ]
    [DecidableEq m] [DecidableEq n_φ]
    (Φ_Q : Matrix n_φ m ℝ) (G Γ : Matrix n_φ n_φ ℝ) (γ : ℝ)
    (hGΓ : G * (Γᵀ * Γ) = γ • 1) :
    (Φ_Qᵀ * G * Φ_Q + γ • 1) * Φ_Qᵀ = Φ_Qᵀ * G * (Φ_Q * Φ_Qᵀ + Γᵀ * Γ) := by
  calc
    (Φ_Qᵀ * G * Φ_Q + γ • 1) * Φ_Qᵀ
        = (Φ_Qᵀ * G) * (Φ_Q * Φ_Qᵀ) + Φ_Qᵀ * (γ • (1 : Matrix n_φ n_φ ℝ)) := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_assoc]
    _ = (Φ_Qᵀ * G) * (Φ_Q * Φ_Qᵀ) + Φ_Qᵀ * (G * (Γᵀ * Γ)) := by
      rw [hGΓ]
    _ = Φ_Qᵀ * G * (Φ_Q * Φ_Qᵀ + Γᵀ * Γ) := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]

/-- Push-through duality theorem: when `G * (Γᵀ * Γ) = γ • 1` (i.e. `Γᵀ Γ = γ G⁻¹`) and both
regularized systems are nonsingular, the feature-map Kernel ROM coefficient matrix `C` and the
OpInf operator matrix `Ô` coincide identically. -/
theorem kernelRomFeatureOperator_eq_opInfOperator {r n_φ m : Type*}
    [Fintype m] [Fintype n_φ] [DecidableEq m] [DecidableEq n_φ]
    (Z_hat : Matrix r m ℝ) (Φ_Q : Matrix n_φ m ℝ) (G Γ : Matrix n_φ n_φ ℝ) (γ : ℝ)
    (hGΓ : G * (Γᵀ * Γ) = γ • 1)
    (hK : IsUnit (Φ_Qᵀ * G * Φ_Q + γ • 1))
    (hO : IsUnit (Φ_Q * Φ_Qᵀ + Γᵀ * Γ)) :
    kernelRomFeatureOperator Z_hat Φ_Q G γ = opInfOperator Z_hat Φ_Q Γ := by
  unfold kernelRomFeatureOperator opInfOperator
  have hKdet : IsUnit (Φ_Qᵀ * G * Φ_Q + γ • 1).det := (isUnit_iff_isUnit_det _).mp hK
  have hOdet : IsUnit (Φ_Q * Φ_Qᵀ + Γᵀ * Γ).det := (isUnit_iff_isUnit_det _).mp hO
  have hstep1 :
      (Φ_Qᵀ * G * Φ_Q + γ • 1) * (Φ_Qᵀ * (Φ_Q * Φ_Qᵀ + Γᵀ * Γ)⁻¹) = Φ_Qᵀ * G := by
    rw [← Matrix.mul_assoc, kernelRom_opInf_intertwining Φ_Q G Γ γ hGΓ,
      Matrix.mul_assoc (Φ_Qᵀ * G), Matrix.mul_nonsing_inv _ hOdet, Matrix.mul_one]
  have hstep2 :
      Φ_Qᵀ * (Φ_Q * Φ_Qᵀ + Γᵀ * Γ)⁻¹ = (Φ_Qᵀ * G * Φ_Q + γ • 1)⁻¹ * (Φ_Qᵀ * G) := by
    calc
      Φ_Qᵀ * (Φ_Q * Φ_Qᵀ + Γᵀ * Γ)⁻¹
          = (Φ_Qᵀ * G * Φ_Q + γ • 1)⁻¹ *
              ((Φ_Qᵀ * G * Φ_Q + γ • 1) * (Φ_Qᵀ * (Φ_Q * Φ_Qᵀ + Γᵀ * Γ)⁻¹)) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hKdet, Matrix.one_mul]
      _ = (Φ_Qᵀ * G * Φ_Q + γ • 1)⁻¹ * (Φ_Qᵀ * G) := by
        rw [hstep1]
  rw [Matrix.mul_assoc Z_hat Φ_Qᵀ, hstep2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-! ### 5. Orthogonal POD Projection Lower Bound and 2D Euler Lifting (Sections 6.1 & 6.3) -/

/-- When `V` has orthonormal columns (`Vᵀ * V = 1`), the POD projection residual
`q - qmDecoder q_bar V 0 (qmEncoder q_bar V q)` is orthogonal to `V *ᵥ w` for every reduced vector
`w : r → ℝ`. -/
theorem dotProduct_podResidual_mulVec_zero {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq r]
    (q_bar : n_q → ℝ) {V : Matrix n_q r ℝ} (hV : Vᵀ * V = 1) (q : n_q → ℝ) (w : r → ℝ) :
    dotProduct (q - qmDecoder q_bar V 0 (qmEncoder q_bar V q)) (V *ᵥ w) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
  have hres : Vᵀ *ᵥ (q - qmDecoder q_bar V 0 (qmEncoder q_bar V q)) = 0 := by
    have h1 := qmEncoder_qmDecoder q_bar hV (W := (0 : Matrix n_q (r × r) ℝ))
      (by simp) (qmEncoder q_bar V q)
    change Vᵀ *ᵥ (qmDecoder q_bar V 0 (qmEncoder q_bar V q) - q_bar) =
      Vᵀ *ᵥ (q - q_bar) at h1
    have hdiff :
        q - qmDecoder q_bar V 0 (qmEncoder q_bar V q) =
          (q - q_bar) - (qmDecoder q_bar V 0 (qmEncoder q_bar V q) - q_bar) := by
      abel
    rw [hdiff, mulVec_sub, h1, sub_self]
  rw [hres, zero_dotProduct]

/-- Pythagorean decomposition of the POD state reconstruction error: for any orthonormal basis
matrix `V` (`Vᵀ * V = 1`), full state `q : n_q → ℝ`, and reduced state `q_hat : r → ℝ`,
`‖q - (q̄ + V q̂)‖_2^2 = ‖q - (q̄ + V Vᵀ (q - q̄))‖_2^2 + ‖Vᵀ (q - q̄) - q̂‖_2^2`. -/
theorem podProjection_pythagoras {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq r]
    (q_bar : n_q → ℝ) {V : Matrix n_q r ℝ} (hV : Vᵀ * V = 1) (q : n_q → ℝ) (q_hat : r → ℝ) :
    dotProduct (q - qmDecoder q_bar V 0 q_hat) (q - qmDecoder q_bar V 0 q_hat) =
      dotProduct (q - qmDecoder q_bar V 0 (qmEncoder q_bar V q))
          (q - qmDecoder q_bar V 0 (qmEncoder q_bar V q)) +
        dotProduct (qmEncoder q_bar V q - q_hat) (qmEncoder q_bar V q - q_hat) := by
  set e_proj := q - qmDecoder q_bar V 0 (qmEncoder q_bar V q)
  set δ := qmEncoder q_bar V q - q_hat
  have hsplit : q - qmDecoder q_bar V 0 q_hat = e_proj + V *ᵥ δ := by
    dsimp [e_proj, δ, qmDecoder]
    rw [mulVec_sub]
    ext i; simp; ring
  have horth1 : dotProduct e_proj (V *ᵥ δ) = 0 :=
    dotProduct_podResidual_mulVec_zero q_bar hV q δ
  have horth2 : dotProduct (V *ᵥ δ) e_proj = 0 := by
    rw [dotProduct_comm, horth1]
  have hiso : dotProduct (V *ᵥ δ) (V *ᵥ δ) = dotProduct δ δ := by
    rw [dotProduct_mulVec, vecMul_mulVec, ← mulVec_transpose, hV, transpose_one, one_mulVec]
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2, hiso]
  ring

/-- The affine POD reconstruction error `‖q - g(q̂)‖_2^2` is bounded below by the orthogonal
projection error `‖q - g(h(q))‖_2^2` for every reduced state `q_hat : r → ℝ`. -/
theorem podProjection_error_le {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq r]
    (q_bar : n_q → ℝ) {V : Matrix n_q r ℝ} (hV : Vᵀ * V = 1) (q : n_q → ℝ) (q_hat : r → ℝ) :
    dotProduct (q - qmDecoder q_bar V 0 (qmEncoder q_bar V q))
        (q - qmDecoder q_bar V 0 (qmEncoder q_bar V q)) ≤
      dotProduct (q - qmDecoder q_bar V 0 q_hat) (q - qmDecoder q_bar V 0 q_hat) := by
  rw [podProjection_pythagoras q_bar hV q q_hat]
  have hnonneg : 0 ≤ dotProduct (qmEncoder q_bar V q - q_hat) (qmEncoder q_bar V q - q_hat) :=
    dotProduct_self_nonneg_real _
  linarith

/-- Discrete relative $L^\infty$-$L^2$ trajectory error
`max_k ‖q(t_k) - q_approx(t_k)‖_2 / max_k ‖q(t_k)‖_2` (Section 6.1, Equation (6.3)). -/
noncomputable def relLinfL2Error {idx n_q : Type*} [Fintype idx] [Nonempty idx] [Fintype n_q]
    (q q_approx : idx → n_q → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖WithLp.toLp 2 (q k - q_approx k)‖) /
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖WithLp.toLp 2 (q k)‖)

/-- The relative $L^\infty$-$L^2$ error of any affine POD reduced trajectory `q_hat` is bounded
below by the orthogonal POD projection error (Equation (6.3)). -/
theorem podProjection_relLinfL2Error_le {idx n_q r : Type*} [Fintype idx] [Nonempty idx]
    [Fintype n_q] [Fintype r] [DecidableEq r] (q_bar : n_q → ℝ) {V : Matrix n_q r ℝ}
    (hV : Vᵀ * V = 1) (q : idx → n_q → ℝ) (q_hat : idx → r → ℝ) :
    relLinfL2Error q (fun k ↦ qmDecoder q_bar V 0 (qmEncoder q_bar V (q k))) ≤
      relLinfL2Error q (fun k ↦ qmDecoder q_bar V 0 (q_hat k)) := by
  unfold relLinfL2Error
  have hdenom : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖WithLp.toLp 2 (q k)‖ :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun k ↦ ‖WithLp.toLp 2 (q k)‖)
      (Finset.mem_univ (Classical.arbitrary idx)))
  refine div_le_div_of_nonneg_right ?_ hdenom
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup'
    (fun j ↦ ‖WithLp.toLp 2 (q j - qmDecoder q_bar V 0 (q_hat j))‖) (Finset.mem_univ k))
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq : ∀ v : n_q → ℝ, ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hsq, hsq]
  exact podProjection_error_le q_bar hV (q k) (q_hat k)

/-- Ideal-gas equation of state `p = (γ - 1) (ρ E - (1 / 2) ρ (u^2 + v^2))` closing the 2D
compressible Euler equations. -/
noncomputable def eulerPressure (γ ρ u v E : ℝ) : ℝ :=
  (γ - 1) * (ρ * E - (1 / 2) * ρ * (u ^ 2 + v ^ 2))

/-- Specific-volume lifting transformation `(ρ, ρu, ρv, ρE) ↦ (u, v, p, ζ)` rendering the
compressible Euler equations purely quadratic. -/
noncomputable def toSpecificVolumeState (γ : ℝ) (s : EulerConservativeState) :
    EulerSpecificVolumeState where
  u := s.ρu / s.ρ
  v := s.ρv / s.ρ
  p := eulerPressure γ s.ρ (s.ρu / s.ρ) (s.ρv / s.ρ) (s.ρE / s.ρ)
  ζ := 1 / s.ρ

/-- Inverse transformation `(u, v, p, ζ) ↦ (ρ, ρu, ρv, ρE)` from specific-volume variables back to
conservative Euler variables. -/
noncomputable def ofSpecificVolumeState (γ : ℝ) (w : EulerSpecificVolumeState) :
    EulerConservativeState where
  ρ := 1 / w.ζ
  ρu := w.u / w.ζ
  ρv := w.v / w.ζ
  ρE := w.p / (γ - 1) + (1 / 2) * (w.u ^ 2 + w.v ^ 2) / w.ζ

/-- On physical states with nonzero density (`s.ρ ≠ 0`) and adiabatic index `γ ≠ 1`, the specific
volume transformation `toSpecificVolumeState γ` is left-invertible by
`ofSpecificVolumeState γ`. -/
theorem ofSpecificVolumeState_toSpecificVolumeState {γ : ℝ} (hγ : γ ≠ 1)
    (s : EulerConservativeState) (hρ : s.ρ ≠ 0) :
    ofSpecificVolumeState γ (toSpecificVolumeState γ s) = s := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  cases s with
  | mk ρ ρu ρv ρE =>
    dsimp [toSpecificVolumeState, ofSpecificVolumeState, eulerPressure] at hρ ⊢
    congr 1
    · field_simp
    · field_simp
    · field_simp
    · field_simp; ring

/-- On physical lifted states with nonzero specific volume (`w.ζ ≠ 0`) and adiabatic index
`γ ≠ 1`, `toSpecificVolumeState γ` is a right inverse of `ofSpecificVolumeState γ`. -/
theorem toSpecificVolumeState_ofSpecificVolumeState {γ : ℝ} (hγ : γ ≠ 1)
    (w : EulerSpecificVolumeState) (hζ : w.ζ ≠ 0) :
    toSpecificVolumeState γ (ofSpecificVolumeState γ w) = w := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  cases w with
  | mk u v p ζ =>
    dsimp [toSpecificVolumeState, ofSpecificVolumeState, eulerPressure] at hζ ⊢
    congr 1
    · field_simp
    · field_simp
    · field_simp; ring
    · field_simp

end Papers.arxiv_2506_10224
