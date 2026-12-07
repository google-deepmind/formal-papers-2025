module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Perminov, "Fast Matrix Multiplication
   via Ternary Meta Flip Graphs", arXiv:2511.20317, https://arxiv.org/abs/2511.20317. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20317.Algorithms
public import Papers.arxiv_2511_20317.Invariants
public import Papers.arxiv_2511_20317.PackedTernary
public import Mathlib.Data.Rat.Init

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Paper Examples, Exact Invariants, and Non-Vacuity Witnesses

This module kernel-verifies both explicit ternary matrix multiplication schemes published in
A. I. Perminov, *"Fast Matrix Multiplication via Ternary Meta Flip Graphs"* (`arXiv:2511.20317`),
along with exact polynomial invariants and non-degenerate joint witnesses for every operator and
algorithmic kernel in the formalization.

## Main definitions

* `Papers.arxiv_2511_20317.example223`: the explicit `(2, 2, 3 : 11)` ternary scheme from
  Section 3.1.1 (`main.tex`, lines 185–250).
* `Papers.arxiv_2511_20317.exampleSignRaw` and `exampleSignNorm`: the explicit `(2, 2, 2 : 7)`
  unnormalized/normalized pair from Section 3.6 (`main.tex`, lines 487–561).

## Main results

* `example223_satisfiesBrent`, `example223_isTernary`, `example223_rank_mm`, `example223_m1`,
  `example223_c11`, `example223_totalNnz`, `example223_naiveAddCost`: full verification of
  Section 3.1.1 (`main.tex:189–248`), including `Cslib.Tensor.Rank 11 (Cslib.Tensor.mm 2 2 3)`
  over every commutative ring `R`.
* `signNormalize_exampleSignRaw`, `exampleSignRaw_satisfiesBrent`,
  `exampleSignNorm_satisfiesBrent`, `exampleSignNorm_isSignNormalized`,
  `exampleSignNorm_w_not_signNormalized`: exact 1:1 verification of Section 3.6
  (`main.tex:489–563`).
* `typeInvariant_exampleSignNorm`, `rankSumPolynomial_exampleSignNorm`,
  `typeInvariant_standard222`, `rankSumPolynomial_standard222`,
  `typeInvariant_exampleSignNorm_ne_standard222`: exact computation over `ℚ` demonstrating that
  `typeInvariant` separates `(2, 2, 2 : 7)` Strassen from schoolbook `(2, 2, 2 : 8)` even though
  both share `rankSumPolynomial = 3 * ω ^ 8`.
* Non-degenerate witnesses: `strassen444_witness` (`(4, 4, 4 : 49)` ternary scheme via Strassen
  block composition), `example223_ternaryFlip_witness`, `packed64_flip_witness`,
  `randomWalk_witness`, and `resize_witness`.
-/

public section

namespace Papers.arxiv_2511_20317

section MatrixBuilders

/-- Build a `2 × 2` integer matrix from its four row-major entries `(a₁₁, a₁₂, a₂₁, a₂₂)`. -/
@[expose]
def mat2x2 (a00 a01 a10 a11 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => a00
    | 0, 1 => a01
    | 1, 0 => a10
    | _, _ => a11

/-- Build a `2 × 3` integer matrix from its six row-major entries
`(b₁₁, b₁₂, b₁₃, b₂₁, b₂₂, b₂₃)`. -/
@[expose]
def mat2x3 (b00 b01 b02 b10 b11 b12 : ℤ) : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => b00
    | 0, 1 => b01
    | 0, 2 => b02
    | 1, 0 => b10
    | 1, 1 => b11
    | _, _ => b12

/-- Build a `3 × 2` integer matrix from its six row-major entries
`(c₁₁, c₂₁, c₁₂, c₂₂, c₁₃, c₂₃)` (`Cᵀ` layout, `main.tex:237`). -/
@[expose]
def mat3x2 (w00 w01 w10 w11 w20 w21 : ℤ) : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => w00
    | 0, 1 => w01
    | 1, 0 => w10
    | 1, 1 => w11
    | 2, 0 => w20
    | _, _ => w21

/-- Computable boolean verifier for the symmetric Brent equations on finite integer schemes. -/
@[expose]
def satisfiesBrentBool {m n p r : ℕ} (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) : Bool :=
  (List.finRange m).all fun i₁ ↦
    (List.finRange n).all fun i₂ ↦
      (List.finRange n).all fun j₁ ↦
        (List.finRange p).all fun j₂ ↦
          (List.finRange p).all fun k₁ ↦
            (List.finRange m).all fun k₂ ↦
              ((List.finRange r).foldl
                (fun acc l ↦ acc + S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂) 0) ==
              (if i₂ == j₁ && j₂ == k₁ && k₂ == i₁ then 1 else 0)

private lemma foldl_add_eq_sum {r : ℕ} (f : Fin r → ℤ) :
    (List.finRange r).foldl (fun acc l ↦ acc + f l) 0 = ∑ l : Fin r, f l := by
  have hgen : ∀ (L : List (Fin r)) (init : ℤ),
      L.foldl (fun acc l ↦ acc + f l) init = init + (L.map f).sum := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + f a), add_assoc]
  rw [hgen, zero_add]
  have hfin : (Finset.univ : Finset (Fin r)) = (List.finRange r).toFinset := by
    ext x; simp
  rw [hfin, List.sum_toFinset _ (List.nodup_finRange r)]

/-- Soundness of the computable Brent-equation checker `satisfiesBrentBool`. -/
theorem satisfiesBrent_of_bool {m n p r : ℕ} {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r}
    (h : satisfiesBrentBool S = true) : S.SatisfiesBrent := by
  rw [Scheme.satisfiesBrent_iff]
  simp only [satisfiesBrentBool, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  intro i₁ i₂ j₁ j₂ k₁ k₂
  have hpt := h i₁ i₂ j₁ j₂ k₁ k₂
  rw [foldl_add_eq_sum] at hpt
  rw [Scheme.tensorEntry_eq_sum, hpt, Scheme.brentDelta_eq_ite]
  by_cases h1 : i₂ = j₁ <;> by_cases h2 : j₂ = k₁ <;> by_cases h3 : k₂ = i₁ <;>
    simp [h1, h2, h3]

/-- Computable boolean verifier for `Scheme.IsTernary` on finite integer schemes. -/
@[expose]
def isTernaryBool {m n p r : ℕ} (S : Scheme ℤ (Fin m) (Fin n) (Fin p) r) : Bool :=
  (List.finRange r).all fun l ↦
    isTernaryMatBool (S.U l) && isTernaryMatBool (S.V l) && isTernaryMatBool (S.W l)

/-- Soundness of `isTernaryBool`. -/
theorem isTernary_of_bool {m n p r : ℕ} {S : Scheme ℤ (Fin m) (Fin n) (Fin p) r}
    (h : isTernaryBool S = true) : S.IsTernary := by
  rw [Scheme.isTernary_iff]
  simp only [isTernaryBool, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    isTernaryMatBool_eq_true_iff] at h
  exact ⟨fun l ↦ (h l).1.1, fun l ↦ (h l).1.2, fun l ↦ (h l).2⟩

end MatrixBuilders

section Example223

/-- Left factor matrices `U` for the `(2, 2, 3 : 11)` example (`main.tex:189–201`). -/
@[expose]
def example223U : Fin 11 → Matrix (Fin 2) (Fin 2) ℤ
  | 0  => mat2x2   1  0  0   1
  | 1  => mat2x2   1  0  0   0
  | 2  => mat2x2   0  0  0   1
  | 3  => mat2x2 (-1) 1  0   0
  | 4  => mat2x2   0  1  0   1
  | 5  => mat2x2   1  0  1   0
  | 6  => mat2x2   0  0  1 (-1)
  | 7  => mat2x2   1  0  0   0
  | 8  => mat2x2   0  1  0   0
  | 9  => mat2x2   0  0  1   0
  | 10 => mat2x2   0  0  0   1

/-- Right factor matrices `V` for the `(2, 2, 3 : 11)` example (`main.tex:203–215`). -/
@[expose]
def example223V : Fin 11 → Matrix (Fin 2) (Fin 3) ℤ
  | 0  => mat2x3   1  0  0  0   1  0
  | 1  => mat2x3   0  1  0  0   1  0
  | 2  => mat2x3   1  0  0  1   0  0
  | 3  => mat2x3   0  0  0  0   1  0
  | 4  => mat2x3   0  0  0  1 (-1) 0
  | 5  => mat2x3 (-1) 1  0  0   0  0
  | 6  => mat2x3   1  0  0  0   0  0
  | 7  => mat2x3   0  0  1  0   0  0
  | 8  => mat2x3   0  0  0  0   0  1
  | 9  => mat2x3   0  0  1  0   0  0
  | 10 => mat2x3   0  0  0  0   0  1

/-- Output recombination matrices `W` (`Cᵀ` layout) for the `(2, 2, 3 : 11)` example
(`main.tex:217–230`). -/
@[expose]
def example223W : Fin 11 → Matrix (Fin 3) (Fin 2) ℤ
  | 0  => mat3x2   1  0  0   1  0  0
  | 1  => mat3x2   0  0  1 (-1) 0  0
  | 2  => mat3x2 (-1) 1  0   0  0  0
  | 3  => mat3x2   1  0  1   0  0  0
  | 4  => mat3x2   1  0  0   0  0  0
  | 5  => mat3x2   0  0  0   1  0  0
  | 6  => mat3x2   0  1  0   1  0  0
  | 7  => mat3x2   0  0  0   0  1  0
  | 8  => mat3x2   0  0  0   0  1  0
  | 9  => mat3x2   0  0  0   0  0  1
  | 10 => mat3x2   0  0  0   0  0  1

/-- Explicit `(2, 2, 3 : 11)` ternary matrix multiplication scheme from Section 3.1.1
(`main.tex:185–250`). -/
@[expose]
def example223 : Scheme ℤ (Fin 2) (Fin 2) (Fin 3) 11 where
  U := example223U
  V := example223V
  W := example223W

/-- Section 3.1.1's `(2, 2, 3 : 11)` scheme satisfies the symmetric Brent equations. -/
theorem example223_satisfiesBrent : example223.SatisfiesBrent :=
  satisfiesBrent_of_bool (by decide)

/-- Section 3.1.1's `(2, 2, 3 : 11)` scheme is exact over every commutative ring `R`. -/
theorem example223_isExact (R : Type*) [CommRing R] :
    (example223.map (Int.castRingHom R)).IsExact :=
  Scheme.isExact_of_satisfiesBrent (Scheme.satisfiesBrent_intCast example223_satisfiesBrent R)

/-- Section 3.1.1's `(2, 2, 3 : 11)` scheme certifies `Cslib.Tensor.Rank 11 (mm 2 2 3)` over every
commutative ring `R`. -/
theorem example223_rank_mm (R : Type*) [CommRing R] :
    Cslib.Tensor.Rank 11 (Cslib.Tensor.mm 2 2 3 : Cslib.Tensor R _ _ _) :=
  Scheme.rank_mm_of_satisfiesBrent (Scheme.satisfiesBrent_intCast example223_satisfiesBrent R)

/-- Section 3.1.1's `(2, 2, 3 : 11)` scheme uses only ternary coefficients `{-1, 0, 1}`. -/
theorem example223_isTernary : example223.IsTernary :=
  isTernary_of_bool (by decide)

/-- Verification of `main.tex:242`: `m₁ = (a₁₁ + a₂₂) · (b₁₁ + b₂₂)`. -/
theorem example223_m1 (A : Matrix (Fin 2) (Fin 2) ℤ) (B : Matrix (Fin 2) (Fin 3) ℤ) :
    example223.midProd A B 0 = (A 0 0 + A 1 1) * (B 0 0 + B 1 1) := by
  simp only [Scheme.midProd_eq_mul, Scheme.evalLeft_eq_sum, Scheme.evalRight_eq_sum,
    Fin.sum_univ_two, Fin.sum_univ_three]
  change (1 * A 0 0 + 0 * A 0 1 + (0 * A 1 0 + 1 * A 1 1)) *
      (1 * B 0 0 + 0 * B 0 1 + 0 * B 0 2 + (0 * B 1 0 + 1 * B 1 1 + 0 * B 1 2)) =
    (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
  ring

/-- Verification of `main.tex:247`: `c₁₁ = m₁ - m₃ + m₄ + m₅`. -/
theorem example223_c11 (A : Matrix (Fin 2) (Fin 2) ℤ) (B : Matrix (Fin 2) (Fin 3) ℤ) :
    example223.eval A B 0 0 =
      example223.midProd A B 0 - example223.midProd A B 2 +
        example223.midProd A B 3 + example223.midProd A B 4 := by
  simp only [Scheme.eval_apply_midProd, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 1 * example223.midProd A B 0 +
    (0 * example223.midProd A B 1 +
    ((-1) * example223.midProd A B 2 +
    (1 * example223.midProd A B 3 +
    (1 * example223.midProd A B 4 +
    (0 * example223.midProd A B 5 +
    (0 * example223.midProd A B 6 +
    (0 * example223.midProd A B 7 +
    (0 * example223.midProd A B 8 +
    (0 * example223.midProd A B 9 +
    (0 * example223.midProd A B 10 + 0)))))))))) = _
  ring

/-- `example223` has `48` total non-zero coefficients. -/
theorem example223_totalNnz : example223.totalNnz = 48 := by decide

/-- `example223` has naive additive complexity `20` (`= 48 - 2 * 11 - 2 * 3`). -/
theorem example223_naiveAddCost : example223.naiveAddCost = 20 := by decide

end Example223

section ExampleSignSymmetry

/-- Unnormalized `U` matrix from Section 3.6 (`main.tex:490–498`). -/
@[expose]
def exampleSignRawU : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2x2   1   0  0  1
  | 1 => mat2x2   0 (-1) 0  1
  | 2 => mat2x2 (-1)  0  1  0
  | 3 => mat2x2   1   1  0  0
  | 4 => mat2x2   1   0  0  0
  | 5 => mat2x2   0   0  0  1
  | 6 => mat2x2   0   0  1  1

/-- Unnormalized `V` matrix from Section 3.6 (`main.tex:500–508`). -/
@[expose]
def exampleSignRawV : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2x2   1   0   0   1
  | 1 => mat2x2   0   0 (-1) (-1)
  | 2 => mat2x2 (-1) (-1) 0   0
  | 3 => mat2x2   0   0   0 (-1)
  | 4 => mat2x2   0   1   0 (-1)
  | 5 => mat2x2 (-1)  0   1   0
  | 6 => mat2x2   1   0   0   0

/-- Unnormalized `W` matrix from Section 3.6 (`main.tex:510–518`). -/
@[expose]
def exampleSignRawW : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2x2 1 0   0   1
  | 1 => mat2x2 1 0   0   0
  | 2 => mat2x2 0 0   0 (-1)
  | 3 => mat2x2 1 0 (-1)  0
  | 4 => mat2x2 0 0   1   1
  | 5 => mat2x2 1 1   0   0
  | 6 => mat2x2 0 1   0 (-1)

/-- Original `(2, 2, 2 : 7)` scheme before sign normalization (`main.tex:489–519`). -/
@[expose]
def exampleSignRaw : Scheme ℤ (Fin 2) (Fin 2) (Fin 2) 7 where
  U := exampleSignRawU
  V := exampleSignRawV
  W := exampleSignRawW

/-- Normalized `U'` matrix from Section 3.6 (`main.tex:524–532`). -/
@[expose]
def exampleSignNormU : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2x2 1 0   0   1
  | 1 => mat2x2 0 1   0 (-1)
  | 2 => mat2x2 1 0 (-1)  0
  | 3 => mat2x2 1 1   0   0
  | 4 => mat2x2 1 0   0   0
  | 5 => mat2x2 0 0   0   1
  | 6 => mat2x2 0 0   1   1

/-- Normalized `V'` matrix from Section 3.6 (`main.tex:534–542`). -/
@[expose]
def exampleSignNormV : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2x2 1 0   0   1
  | 1 => mat2x2 0 0   1   1
  | 2 => mat2x2 1 1   0   0
  | 3 => mat2x2 0 0   0   1
  | 4 => mat2x2 0 1   0 (-1)
  | 5 => mat2x2 1 0 (-1)  0
  | 6 => mat2x2 1 0   0   0

/-- Normalized `W'` matrix from Section 3.6 (`main.tex:544–552`). -/
@[expose]
def exampleSignNormW : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2x2   1   0  0   1
  | 1 => mat2x2   1   0  0   0
  | 2 => mat2x2   0   0  0 (-1)
  | 3 => mat2x2 (-1)  0  1   0
  | 4 => mat2x2   0   0  1   1
  | 5 => mat2x2 (-1) (-1) 0  0
  | 6 => mat2x2   0   1  0 (-1)

/-- Normalized `(2, 2, 2 : 7)` scheme `(U', V', W')` from Section 3.6 (`main.tex:523–553`). -/
@[expose]
def exampleSignNorm : Scheme ℤ (Fin 2) (Fin 2) (Fin 2) 7 where
  U := exampleSignNormU
  V := exampleSignNormV
  W := exampleSignNormW

/-- Exact 1:1 verification of Section 3.6 (`main.tex:489–561`): applying `signNormalize` to
`exampleSignRaw` produces `exampleSignNorm` entry for entry. -/
theorem signNormalize_exampleSignRaw : exampleSignRaw.signNormalize = exampleSignNorm := by
  ext l i j <;> fin_cases l <;> fin_cases i <;> fin_cases j <;> decide

/-- `exampleSignRaw` satisfies the symmetric Brent equations. -/
theorem exampleSignRaw_satisfiesBrent : exampleSignRaw.SatisfiesBrent :=
  satisfiesBrent_of_bool (by decide)

/-- `exampleSignRaw` is ternary. -/
theorem exampleSignRaw_isTernary : exampleSignRaw.IsTernary :=
  isTernary_of_bool (by decide)

/-- `exampleSignRaw` is not yet sign-normalized (row `1` of `U` starts with `0, -1`). -/
theorem exampleSignRaw_not_isSignNormalized : ¬exampleSignRaw.IsSignNormalized := by
  rw [Scheme.isSignNormalized_iff]
  intro ⟨hU, _⟩
  have h1 := (isSignNormalizedMat_iff_firstNonzeroSign _).mp (hU 1)
  have hval : firstNonzeroSign (flattenMat (exampleSignRaw.U 1)) = -1 := by decide
  rw [hval] at h1
  omega

/-- `exampleSignNorm` satisfies the symmetric Brent equations. -/
theorem exampleSignNorm_satisfiesBrent : exampleSignNorm.SatisfiesBrent := by
  rw [← signNormalize_exampleSignRaw, Scheme.signNormalize_satisfiesBrent_iff]
  exact exampleSignRaw_satisfiesBrent

/-- `exampleSignNorm` is ternary. -/
theorem exampleSignNorm_isTernary : exampleSignNorm.IsTernary := by
  rw [← signNormalize_exampleSignRaw, Scheme.signNormalize_isTernary_iff]
  exact exampleSignRaw_isTernary

/-- `exampleSignNorm` satisfies the sign-symmetry-breaking convention. -/
theorem exampleSignNorm_isSignNormalized : exampleSignNorm.IsSignNormalized := by
  rw [← signNormalize_exampleSignRaw]
  exact Scheme.signNormalize_isSignNormalized exampleSignRaw

/-- `exampleSignNorm` has naive additive complexity `18`. -/
theorem exampleSignNorm_naiveAddCost : exampleSignNorm.naiveAddCost = 18 := by decide

/-- Witness for `main.tex:563`: `W'` is not sign-normalized after normalizing `U` and `V` (for
instance, row `3` of `W'` has leading entry `-1`). -/
theorem exampleSignNorm_w_not_signNormalized :
    ¬IsSignNormalizedMat (exampleSignNorm.W 3) := by
  rw [isSignNormalizedMat_iff_firstNonzeroSign]
  have hval : firstNonzeroSign (flattenMat (exampleSignNorm.W 3)) = -1 := by decide
  rw [hval]
  omega

end ExampleSignSymmetry

section ConcreteInvariants

private lemma rank_mat2x2_of_det_ne_zero (M : Matrix (Fin 2) (Fin 2) ℚ) (hdet : M.det ≠ 0) :
    M.rank = 2 := by
  simpa using Matrix.rank_of_det_ne_zero hdet

private lemma rank_mat2x2_of_ne_zero_of_det_zero (M : Matrix (Fin 2) (Fin 2) ℚ)
    (hne : M ≠ 0) (hdet : M.det = 0) : M.rank = 1 := by
  have hle : M.rank ≤ 2 := Matrix.rank_le_width M
  have hne0 : M.rank ≠ 0 := mt Matrix.rank_eq_zero_iff.mp hne
  have hne2 : M.rank ≠ 2 := by
    intro h2
    have hcard : M.rank = Fintype.card (Fin 2) := by simpa using h2
    obtain ⟨B, hB⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hcard
    have hd := congrArg Matrix.det hB
    rw [Matrix.det_mul, Matrix.det_one, hdet, zero_mul] at hd
    exact zero_ne_one hd
  omega

private lemma det_fin2 (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

private lemma rank_intCast_mat2x2_eq_one (M : Matrix (Fin 2) (Fin 2) ℤ)
    (i j : Fin 2) (hij : M i j ≠ 0) (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0) :
    (M.map (Int.castRingHom ℚ)).rank = 1 := by
  refine rank_mat2x2_of_ne_zero_of_det_zero _ ?_ ?_
  · intro h0
    have hpt := congrFun (congrFun h0 i) j
    simp only [Matrix.map_apply, Matrix.zero_apply, Int.coe_castRingHom, Int.cast_eq_zero] at hpt
    exact hij hpt
  · rw [det_fin2]
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    exact_mod_cast hdet

private lemma rank_intCast_mat2x2_eq_two (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) :
    (M.map (Int.castRingHom ℚ)).rank = 2 := by
  refine rank_mat2x2_of_det_ne_zero _ ?_
  rw [det_fin2]
  simp only [Matrix.map_apply, Int.coe_castRingHom]
  exact_mod_cast hdet

private lemma exampleSignNorm_ranks :
    (((exampleSignNorm.map (Int.castRingHom ℚ)).U 0).rank = 2 ∧
     ((exampleSignNorm.map (Int.castRingHom ℚ)).V 0).rank = 2 ∧
     ((exampleSignNorm.map (Int.castRingHom ℚ)).W 0).rank = 2) ∧
    (∀ l : Fin 7, l ≠ 0 →
      ((exampleSignNorm.map (Int.castRingHom ℚ)).U l).rank = 1 ∧
      ((exampleSignNorm.map (Int.castRingHom ℚ)).V l).rank = 1 ∧
      ((exampleSignNorm.map (Int.castRingHom ℚ)).W l).rank = 1) := by
  refine ⟨⟨rank_intCast_mat2x2_eq_two _ (by decide),
      rank_intCast_mat2x2_eq_two _ (by decide),
      rank_intCast_mat2x2_eq_two _ (by decide)⟩, fun l hl ↦ ?_⟩
  fin_cases l
  · exact absurd rfl hl
  · exact ⟨rank_intCast_mat2x2_eq_one _ 0 1 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 1 0 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 0 0 (by decide) (by decide)⟩
  · exact ⟨rank_intCast_mat2x2_eq_one _ 0 0 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 0 0 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 1 1 (by decide) (by decide)⟩
  · exact ⟨rank_intCast_mat2x2_eq_one _ 0 0 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 1 1 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 0 0 (by decide) (by decide)⟩
  · exact ⟨rank_intCast_mat2x2_eq_one _ 0 0 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 0 1 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 1 0 (by decide) (by decide)⟩
  · exact ⟨rank_intCast_mat2x2_eq_one _ 1 1 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 0 0 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 0 0 (by decide) (by decide)⟩
  · exact ⟨rank_intCast_mat2x2_eq_one _ 1 0 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 0 0 (by decide) (by decide),
      rank_intCast_mat2x2_eq_one _ 0 1 (by decide) (by decide)⟩

/-- Exact type invariant over `ℚ` of Section 3.6's `(2, 2, 2 : 7)` scheme:
`6·X·Y·Z + X²·Y²·Z²` (`main.tex:572`). -/
theorem typeInvariant_exampleSignNorm :
    (exampleSignNorm.map (Int.castRingHom ℚ)).typeInvariant =
      6 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 := by
  obtain ⟨⟨hU0, hV0, hW0⟩, hrest⟩ := exampleSignNorm_ranks
  rw [Scheme.typeInvariant_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))]
  have hsum :
      (∑ i ∈ Finset.univ.erase (0 : Fin 7),
        MvPolynomial.X 0 ^ ((exampleSignNorm.map (Int.castRingHom ℚ)).U i).rank *
          MvPolynomial.X 1 ^ ((exampleSignNorm.map (Int.castRingHom ℚ)).V i).rank *
          MvPolynomial.X 2 ^ ((exampleSignNorm.map (Int.castRingHom ℚ)).W i).rank) =
      ∑ _i ∈ Finset.univ.erase (0 : Fin 7),
        (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hU, hV, hW⟩ := hrest i (Finset.mem_erase.mp hi).1
    rw [hU, hV, hW, pow_one, pow_one, pow_one]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, hU0, hV0, hW0]
  simp only [nsmul_eq_mul]
  ring

/-- Exact rank-sum polynomial over `ℚ` of Section 3.6's `(2, 2, 2 : 7)` scheme:
`3 · ω ^ 8` (`main.tex:580`). -/
theorem rankSumPolynomial_exampleSignNorm :
    (exampleSignNorm.map (Int.castRingHom ℚ)).rankSumPolynomial = 3 * Polynomial.X ^ 8 := by
  obtain ⟨⟨hU0, hV0, hW0⟩, hrest⟩ := exampleSignNorm_ranks
  have hsumU : (∑ i : Fin 7, ((exampleSignNorm.map (Int.castRingHom ℚ)).U i).rank) = 8 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7)), hU0]
    have h1 : (∑ i ∈ Finset.univ.erase (0 : Fin 7),
        ((exampleSignNorm.map (Int.castRingHom ℚ)).U i).rank) =
        ∑ _i ∈ Finset.univ.erase (0 : Fin 7), 1 :=
      Finset.sum_congr rfl fun i hi ↦ (hrest i (Finset.mem_erase.mp hi).1).1
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    decide
  have hsumV : (∑ i : Fin 7, ((exampleSignNorm.map (Int.castRingHom ℚ)).V i).rank) = 8 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7)), hV0]
    have h1 : (∑ i ∈ Finset.univ.erase (0 : Fin 7),
        ((exampleSignNorm.map (Int.castRingHom ℚ)).V i).rank) =
        ∑ _i ∈ Finset.univ.erase (0 : Fin 7), 1 :=
      Finset.sum_congr rfl fun i hi ↦ (hrest i (Finset.mem_erase.mp hi).1).2.1
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    decide
  have hsumW : (∑ i : Fin 7, ((exampleSignNorm.map (Int.castRingHom ℚ)).W i).rank) = 8 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7)), hW0]
    have h1 : (∑ i ∈ Finset.univ.erase (0 : Fin 7),
        ((exampleSignNorm.map (Int.castRingHom ℚ)).W i).rank) =
        ∑ _i ∈ Finset.univ.erase (0 : Fin 7), 1 :=
      Finset.sum_congr rfl fun i hi ↦ (hrest i (Finset.mem_erase.mp hi).1).2.2
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    decide
  rw [Scheme.rankSumPolynomial_eq, hsumU, hsumV, hsumW]
  ring

/-- `exampleSignRaw` and `exampleSignNorm` have identical type invariants over `ℚ`. -/
theorem typeInvariant_exampleSignRaw_eq_norm :
    (exampleSignRaw.map (Int.castRingHom ℚ)).typeInvariant =
      (exampleSignNorm.map (Int.castRingHom ℚ)).typeInvariant := by
  rw [← signNormalize_exampleSignRaw]
  symm
  have hmap :
      exampleSignRaw.signNormalize.map (Int.castRingHom ℚ) =
        (exampleSignRaw.map (Int.castRingHom ℚ)).rescale
          (fun l ↦ (firstNonzeroSign (flattenMat (exampleSignRaw.U l)) : ℚ))
          (fun l ↦ (firstNonzeroSign (flattenMat (exampleSignRaw.V l)) : ℚ))
          (fun l ↦ ((firstNonzeroSign (flattenMat (exampleSignRaw.U l)) *
            firstNonzeroSign (flattenMat (exampleSignRaw.V l)) : ℤ) : ℚ)) := by
    ext l i j <;>
      simp only [Scheme.map_U, Scheme.map_V, Scheme.map_W,
        Scheme.signNormalize_U, Scheme.signNormalize_V, Scheme.signNormalize_W,
        Scheme.rescale_U, Scheme.rescale_V, Scheme.rescale_W,
        Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul]
  rw [hmap]
  refine Scheme.typeInvariant_rescale _ _ _ _ fun l ↦ ?_
  have h1 :
      firstNonzeroSign (flattenMat (exampleSignRaw.U l)) *
        firstNonzeroSign (flattenMat (exampleSignRaw.V l)) *
        (firstNonzeroSign (flattenMat (exampleSignRaw.U l)) *
          firstNonzeroSign (flattenMat (exampleSignRaw.V l))) = 1 := by
    have ha := firstNonzeroSign_mul_self (flattenMat (exampleSignRaw.U l))
    have hb := firstNonzeroSign_mul_self (flattenMat (exampleSignRaw.V l))
    calc
      _ = (firstNonzeroSign (flattenMat (exampleSignRaw.U l)) *
            firstNonzeroSign (flattenMat (exampleSignRaw.U l))) *
          (firstNonzeroSign (flattenMat (exampleSignRaw.V l)) *
            firstNonzeroSign (flattenMat (exampleSignRaw.V l))) := by ring
      _ = 1 := by rw [ha, hb, mul_one]
  have h2 :
      ((firstNonzeroSign (flattenMat (exampleSignRaw.U l)) : ℚ) *
        (firstNonzeroSign (flattenMat (exampleSignRaw.V l)) : ℚ) *
        ((firstNonzeroSign (flattenMat (exampleSignRaw.U l)) *
          firstNonzeroSign (flattenMat (exampleSignRaw.V l)) : ℤ) : ℚ)) =
      ((firstNonzeroSign (flattenMat (exampleSignRaw.U l)) *
        firstNonzeroSign (flattenMat (exampleSignRaw.V l)) *
        (firstNonzeroSign (flattenMat (exampleSignRaw.U l)) *
          firstNonzeroSign (flattenMat (exampleSignRaw.V l))) : ℤ) : ℚ) := by
    push_cast
    rfl
  rw [h2, h1, Int.cast_one]

private lemma standard222_ranks (l : Fin (2 * 2 * 2)) :
    (((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).U l).rank = 1 ∧
    (((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).V l).rank = 1 ∧
    (((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).W l).rank = 1 := by
  have helem : ∀ (a b : Fin 2),
      ((Matrix.BilinearMulScheme.elemMatrix a b).map (Int.castRingHom ℚ)).rank = 1 := by
    intro a b
    refine rank_intCast_mat2x2_eq_one (Matrix.BilinearMulScheme.elemMatrix a b) a b
      (by change (if a = a ∧ b = b then (1 : ℤ) else 0) ≠ 0; simp) ?_
    fin_cases a <;> fin_cases b <;> decide
  refine ⟨helem _ _, helem _ _, ?_⟩
  let idx := Matrix.BilinearMulScheme.finProdEquiv 2 2 2 l
  have hW :
      ((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).W l =
        ((Matrix.BilinearMulScheme.elemMatrix idx.1.1 idx.2).map
          (Int.castRingHom ℚ)).transpose := rfl
  rw [hW, Matrix.rank_transpose]
  exact helem idx.1.1 idx.2

/-- Exact type invariant over `ℚ` of the schoolbook `(2, 2, 2 : 8)` scheme: `8·X·Y·Z`. -/
theorem typeInvariant_standard222 :
    ((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).typeInvariant =
      8 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  rw [Scheme.typeInvariant_eq_sum]
  have hsum :
      (∑ i : Fin (2 * 2 * 2),
        MvPolynomial.X 0 ^ (((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).U i).rank *
          MvPolynomial.X 1 ^ (((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).V i).rank *
          MvPolynomial.X 2 ^ (((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).W i).rank) =
      ∑ _i : Fin (2 * 2 * 2),
        (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨h1, h2, h3⟩ := standard222_ranks i
    rw [h1, h2, h3, pow_one, pow_one, pow_one]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  ring

/-- Exact rank-sum polynomial over `ℚ` of the schoolbook `(2, 2, 2 : 8)` scheme: `3 · ω ^ 8`,
coinciding with `exampleSignNorm` even though `typeInvariant` distinguishes them. -/
theorem rankSumPolynomial_standard222 :
    ((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).rankSumPolynomial =
      3 * Polynomial.X ^ 8 := by
  have hU : (∑ i : Fin (2 * 2 * 2),
      (((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).U i).rank) = 8 := by
    rw [Finset.sum_congr rfl fun i _ ↦ (standard222_ranks i).1]
    simp
  have hV : (∑ i : Fin (2 * 2 * 2),
      (((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).V i).rank) = 8 := by
    rw [Finset.sum_congr rfl fun i _ ↦ (standard222_ranks i).2.1]
    simp
  have hW : (∑ i : Fin (2 * 2 * 2),
      (((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).W i).rank) = 8 := by
    rw [Finset.sum_congr rfl fun i _ ↦ (standard222_ranks i).2.2]
    simp
  rw [Scheme.rankSumPolynomial_eq, hU, hV, hW]
  ring

/-- Non-triviality witness for Section 3.7: the type invariant strictly distinguishes the
`(2, 2, 2 : 7)` Strassen scheme from the schoolbook `(2, 2, 2 : 8)` scheme. -/
theorem typeInvariant_exampleSignNorm_ne_standard222 :
    (exampleSignNorm.map (Int.castRingHom ℚ)).typeInvariant ≠
      ((Scheme.standard 2 2 2).map (Int.castRingHom ℚ)).typeInvariant := by
  rw [typeInvariant_exampleSignNorm, typeInvariant_standard222]
  intro hEq
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (1 : ℤ))) hEq
  simp at hev

end ConcreteInvariants

section NonVacuityWitnesses

/-- Strassen block composition of Strassen with itself produces a valid ternary `(4, 4, 4 : 49)`
scheme (matching Table 5 row `(4, 4, 4)` in `Z_T`, `main.tex:755`). -/
theorem strassen444_witness :
    let S := Scheme.strassenBlockCompose Scheme.strassen
    S.SatisfiesBrent ∧ S.IsTernary ∧
      ∀ (R : Type*) [CommRing R],
        Cslib.Tensor.Rank 49 (Cslib.Tensor.mm 4 4 4 : Cslib.Tensor R _ _ _) := by
  refine ⟨Scheme.satisfiesBrent_strassenBlockCompose Scheme.satisfiesBrent_strassen,
    Scheme.isTernary_strassenBlockCompose Scheme.isTernary_strassen, fun R _ ↦ ?_⟩
  exact Scheme.rank_mm_of_satisfiesBrent
    (Scheme.satisfiesBrent_intCast
      (Scheme.satisfiesBrent_strassenBlockCompose Scheme.satisfiesBrent_strassen) R)

/-- Non-degenerate ternary flip witness on Section 3.1.1's `(2, 2, 3 : 11)` scheme: rows `1` and
`7` share `U 1 = U 7` and admit a ternary-safe `U`-flip preserving the Brent equations. -/
theorem example223_ternaryFlip_witness :
    Scheme.TernaryFlipStep example223 (example223.flipU 1 7) ∧
      (example223.flipU 1 7).SatisfiesBrent := by
  have hU : example223.U 1 = example223.U 7 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hne : (1 : Fin 11) ≠ 7 := by decide
  have hV : Scheme.IsTernaryMat (example223.V 1 + example223.V 7) :=
    (isTernaryMatBool_eq_true_iff _).mp (by decide)
  have hW : Scheme.IsTernaryMat (example223.W 7 - example223.W 1) :=
    (isTernaryMatBool_eq_true_iff _).mp (by decide)
  exact ⟨(Scheme.ternaryFlipStep_iff _ _).mpr
      ⟨Scheme.FlipStep.flipU example223 1 7 hne hU,
        Scheme.isTernary_flipU example223_isTernary hV hW⟩,
    Scheme.satisfiesBrent_flipU hne hU example223_satisfiesBrent⟩

/-- Non-degenerate 64-bit (`uint64_t`) packed-ternary arithmetic witness on `example223`:
`V 1 + V 7` and `W 7 - W 1` pass overflow detection (`valid = true`) and decode accurately, while
`V 0 + V 1` overflows (`1 + 1 = 2`, `valid = false`). -/
theorem packed64_flip_witness :
    let pV0 : PackedTernary64 := PackedTernary.encodeMatrix (example223.V 0)
    let pV1 : PackedTernary64 := PackedTernary.encodeMatrix (example223.V 1)
    let pV7 : PackedTernary64 := PackedTernary.encodeMatrix (example223.V 7)
    let pW1 : PackedTernary64 := PackedTernary.encodeMatrix (example223.W 1)
    let pW7 : PackedTernary64 := PackedTernary.encodeMatrix (example223.W 7)
    (PackedTernary.add pV1 pV7).2 = true ∧
    PackedTernary.decodeMatrix (by decide) (PackedTernary.add pV1 pV7).1 =
      example223.V 1 + example223.V 7 ∧
    (PackedTernary.sub pW7 pW1).2 = true ∧
    PackedTernary.decodeMatrix (by decide) (PackedTernary.sub pW7 pW1).1 =
      example223.W 7 - example223.W 1 ∧
    (PackedTernary.add pV0 pV1).2 = false := by
  have hT := (Scheme.isTernary_iff example223).mp example223_isTernary
  have hvAdd : (PackedTernary.add (PackedTernary.encodeMatrix (w := 64) (example223.V 1))
      (PackedTernary.encodeMatrix (w := 64) (example223.V 7))).2 = true :=
    (PackedTernary.add_encodeMatrix_valid_iff (by decide) (hT.2.1 1) (hT.2.1 7)).mpr
      ((isTernaryMatBool_eq_true_iff _).mp (by decide))
  have hvSub : (PackedTernary.sub (PackedTernary.encodeMatrix (w := 64) (example223.W 7))
      (PackedTernary.encodeMatrix (w := 64) (example223.W 1))).2 = true :=
    (PackedTernary.sub_encodeMatrix_valid_iff (by decide) (hT.2.2 7) (hT.2.2 1)).mpr
      ((isTernaryMatBool_eq_true_iff _).mp (by decide))
  have hvOv : (PackedTernary.add (PackedTernary.encodeMatrix (w := 64) (example223.V 0))
      (PackedTernary.encodeMatrix (w := 64) (example223.V 1))).2 = false := by
    rw [Bool.eq_false_iff, ne_eq,
      PackedTernary.add_encodeMatrix_valid_iff (by decide) (hT.2.1 0) (hT.2.1 1)]
    intro hmat
    have h11 := hmat 1 1
    simp [example223, example223V, mat2x3, Scheme.isTernaryVal_iff] at h11
  exact ⟨hvAdd,
    PackedTernary.decodeMatrix_add_encodeMatrix (by decide) (hT.2.1 1) (hT.2.1 7) hvAdd,
    hvSub,
    PackedTernary.decodeMatrix_sub_encodeMatrix (by decide) (hT.2.2 7) (hT.2.2 1) hvSub,
    hvOv⟩

/-- Non-degenerate execution witness for Algorithm 1 (`RandomWalk`, `main.tex:356–381`) starting
from `example223.signNormalize` and executing a genuine ternary flip at `(1, 7)`. -/
theorem randomWalk_witness :
    let init : RandomWalkState 2 2 3 :=
      ⟨⟨11, example223.signNormalize⟩, ⟨11, example223.signNormalize⟩⟩
    let step : RandomWalkStepChoice :=
      ⟨⟨.U, 1, 7⟩, ⟨false, .U, 0, 1⟩, true, false, ⟨.UV, 0, 1⟩, false, ⟨false, .U, 0, 1⟩⟩
    let res := randomWalk init [step]
    res.current.2.SatisfiesBrent ∧ res.current.2.IsTernary ∧
      res.current.2.IsSignNormalized ∧ res.best.1 ≤ 11 := by
  have hB := (Scheme.signNormalize_satisfiesBrent_iff example223).mpr example223_satisfiesBrent
  have hT := (Scheme.signNormalize_isTernary_iff example223).mpr example223_isTernary
  have hN := Scheme.signNormalize_isSignNormalized example223
  have h := randomWalk_sound
    ⟨⟨11, example223.signNormalize⟩, ⟨11, example223.signNormalize⟩⟩
    [⟨⟨.U, 1, 7⟩, ⟨false, .U, 0, 1⟩, true, false, ⟨.UV, 0, 1⟩, false, ⟨false, .U, 0, 1⟩⟩]
    hB hT hN hB hT hN
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩

/-- Non-degenerate execution witness for dual-direction flip (`FlipAxis.U'`) on `example223`:
since `U 1 = U 7` and `W 1 + W 7`, `V 7 - V 1` remain ternary, `tryTernaryFlip` succeeds along
`.U'`. -/
theorem randomWalk_flipU'_witness :
    ∃ D' : Scheme.DynScheme ℤ (Fin 2) (Fin 2) (Fin 3),
      tryTernaryFlip ⟨11, example223.signNormalize⟩ ⟨.U', 1, 7⟩ = some D' ∧
      D'.2.SatisfiesBrent ∧ D'.2.IsTernary ∧ D'.2.IsSignNormalized := by
  have htry : (tryTernaryFlip ⟨11, example223.signNormalize⟩ ⟨.U', 1, 7⟩).isSome = true := by
    decide
  cases h : tryTernaryFlip ⟨11, example223.signNormalize⟩ ⟨.U', 1, 7⟩ with
  | none => simp [h] at htry
  | some D' =>
    have hB := (Scheme.signNormalize_satisfiesBrent_iff example223).mpr example223_satisfiesBrent
    have hT := (Scheme.signNormalize_isTernary_iff example223).mpr example223_isTernary
    have hsound := tryTernaryFlip_sound h hB hT
    exact ⟨D', rfl, hsound.1, hsound.2.1, hsound.2.2⟩

/-- Non-degenerate execution witness for Algorithm 2 (`Resize`, `main.tex:396–425`) merging
`exampleSignNorm` `(2, 2, 2 : 7)` with `standard 2 2 1` `(2, 2, 1 : 4)` to obtain a valid ternary
`(2, 2, 3 : 11)` scheme. -/
theorem resize_witness :
    let pool : List AnyScheme := [⟨2, 2, 1, 4, Scheme.standard 2 2 1⟩]
    let start : AnyScheme := ⟨2, 2, 2, 7, exampleSignNorm⟩
    let ch : ResizeStepChoice := ⟨false, 0, false, .double⟩
    let res := resizeStep pool start ch
    res.m = 2 ∧ res.n = 2 ∧ res.p = 3 ∧ res.r = 11 ∧
      res.scheme.SatisfiesBrent ∧ res.scheme.IsTernary ∧ res.scheme.IsSignNormalized := by
  have hpool : ∀ C ∈ ([⟨2, 2, 1, 4, Scheme.standard 2 2 1⟩] : List AnyScheme),
      C.scheme.SatisfiesBrent ∧ C.scheme.IsTernary := by
    intro C hC
    simp only [List.mem_singleton] at hC
    subst hC
    exact ⟨Scheme.satisfiesBrent_standard 2 2 1, Scheme.isTernary_standard 2 2 1⟩
  have hsound := resizeStep_sound (S := ⟨2, 2, 2, 7, exampleSignNorm⟩)
    ⟨false, 0, false, .double⟩
    exampleSignNorm_satisfiesBrent exampleSignNorm_isTernary hpool
  exact ⟨rfl, rfl, rfl, rfl, hsound.1, hsound.2.1, hsound.2.2⟩

/-- Non-degenerate witness for `applyResizeOp .project` (`main.tex:301`): projecting out the third
column (`col = 2`) of `example223.signNormalize` `(2, 2, 3 : 11)` excludes that dimension and
prunes all four resulting zero rank-one summands, reducing rank from `11` to `7`. -/
theorem resizeProject_prunes_zeros_witness :
    let start : AnyScheme := ⟨2, 2, 3, 11, example223.signNormalize⟩
    let res := applyResizeOp [] start (.project 2)
    res.m = 2 ∧ res.n = 2 ∧ res.p = 2 ∧ res.r = 7 ∧
      res.scheme.SatisfiesBrent ∧ res.scheme.IsTernary ∧ res.scheme.IsSignNormalized := by
  have hB := (Scheme.signNormalize_satisfiesBrent_iff example223).mpr example223_satisfiesBrent
  have hT := (Scheme.signNormalize_isTernary_iff example223).mpr example223_isTernary
  have hN := Scheme.signNormalize_isSignNormalized example223
  have hsound := applyResizeOp_sound (bestPool := [])
    (S₁ := ⟨2, 2, 3, 11, example223.signNormalize⟩) (.project 2) hB hT hN (by simp)
  have hr : (applyResizeOp [] ⟨2, 2, 3, 11, example223.signNormalize⟩ (.project 2)).r = 7 := by
    decide
  exact ⟨rfl, rfl, rfl, hr, hsound.1, hsound.2.1, hsound.2.2⟩

end NonVacuityWitnesses

end Papers.arxiv_2511_20317
