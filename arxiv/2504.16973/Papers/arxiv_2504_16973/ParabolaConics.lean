module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.FinCases

/-!
# Two-Parabola Geometry, Projective Conics, and Secant Incidence

This module formalizes the affine and projective geometry of the two parabolas
$V_1 = \{(x, x^2) : x \in F\}$ and $V_2 = \{(y, y^2 + 1) : y \in F\}$ in $AG(2, F)$ from
Section 2 of József Solymosi, *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*
(`arXiv:2504.16973v3`):

1. **Two parabolas and projective conic representation**: `parabolaPt`, `shiftedParabolaPt`,
   `twoParabolaPt`, `twoParabolaPt_injective`, homogeneous embedding `toProj`, and symmetric
   nonsingular conic matrices `parabolaConicMatrix` and `shiftedParabolaConicMatrix`.
2. **Collinearity and Vandermonde non-collinearity**: determinant characterization of `Collinear`
   in `F × F` (`collinear_iff_det_toProj_eq_zero`), Vandermonde factorization on both parabolas,
   and absence of collinear triples on $V_1$ and $V_2$.
3. **Secant-parabola intersection criterion**: quadratic equation `x^2 - (a + b)x + (ab + 1) = 0`,
   discriminant `(a - b)^2 - 4`, and uniqueness of secant pairs meeting two distinct points
   of $V_2$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- `parabolaPt`, `shiftedParabolaPt`, `twoParabolaPt`, `twoParabolaPt_injective`, `toProj`,
  `parabolaConicMatrix`, `shiftedParabolaConicMatrix`, `isOnConic_parabolaConicMatrix`,
  `isOnConic_shiftedParabolaConicMatrix`
- `det_toProj`, `collinear_iff_det_toProj_eq_zero`, `det_toProj_shiftedParabola`,
  `det_toProj_parabolaPt`, `det_toProj_shiftedParabolaPt`, `not_collinear_parabolaPt`,
  `not_collinear_shiftedParabolaPt`
- `det_toProj_parabolaPt_shiftedParabolaPt`, `collinear_parabolaPt_iff`,
  `collinear_parabolaPt_shiftedParabolaPt_iff`, `secant_quadratic_iff_sq_eq`,
  `exists_collinear_parabolaPt_shiftedParabolaPt_iff`,
  `ne_of_collinear_parabolaPt_shiftedParabolaPt`, `eq_of_collinear_parabolaPt_shiftedParabolaPt`,
  `pair_eq_of_collinear_two_shiftedParabolaPt`, `parabolaConics_zmod_seven_witness`

## Source correspondence

- `main.tex` (Section 2, lines 113--129):
  - Two parabolas $V_1, V_2$ and non-collinearity of triples on $V_2$: `parabolaPt`,
    `shiftedParabolaPt`, `twoParabolaPt`, `not_collinear_parabolaPt`,
    `not_collinear_shiftedParabolaPt`.
  - Secant equation $y = (a+b)x - ab$ and discriminant $(a-b)^2 - 4$:
    `collinear_parabolaPt_iff`, `collinear_parabolaPt_shiftedParabolaPt_iff`,
    `secant_quadratic_iff_sq_eq`, `exists_collinear_parabolaPt_shiftedParabolaPt_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_16973

open Finset Matrix
open scoped Matrix

/-! ### Two parabolas, projective embedding, and conic matrices -/

section ParabolaConics

variable {F : Type*} [CommRing F]

/-- Point `(x, x^2)` on the standard parabola $V_1 \subset AG(2, F)$. -/
def parabolaPt (x : F) : F × F := (x, x ^ 2)

/-- Definitional unfolding of `parabolaPt`. -/
lemma parabolaPt_def (x : F) : parabolaPt x = (x, x ^ 2) := by rfl

/-- First coordinate of `parabolaPt x`. -/
@[simp, grind =] theorem parabolaPt_fst (x : F) : (parabolaPt x).1 = x := by rfl

/-- Second coordinate of `parabolaPt x`. -/
@[simp, grind =] theorem parabolaPt_snd (x : F) : (parabolaPt x).2 = x ^ 2 := by rfl

/-- The parametrization `parabolaPt : F → F × F` is injective. -/
theorem parabolaPt_injective : Function.Injective (parabolaPt (F := F)) := fun _ _ h ↦
  congrArg Prod.fst h

/-- Point `(y, y^2 + 1)` on the vertically shifted parabola $V_2 \subset AG(2, F)$. -/
def shiftedParabolaPt (y : F) : F × F := (y, y ^ 2 + 1)

/-- Definitional unfolding of `shiftedParabolaPt`. -/
lemma shiftedParabolaPt_def (y : F) : shiftedParabolaPt y = (y, y ^ 2 + 1) := by rfl

/-- First coordinate of `shiftedParabolaPt y`. -/
@[simp, grind =] theorem shiftedParabolaPt_fst (y : F) : (shiftedParabolaPt y).1 = y := by rfl

/-- Second coordinate of `shiftedParabolaPt y`. -/
@[simp, grind =] theorem shiftedParabolaPt_snd (y : F) :
    (shiftedParabolaPt y).2 = y ^ 2 + 1 := by rfl

/-- The parametrization `shiftedParabolaPt : F → F × F` is injective. -/
theorem shiftedParabolaPt_injective : Function.Injective (shiftedParabolaPt (F := F)) :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- Vertex embedding `F ⊕ F → F × F` mapping `Sum.inl x` to `V_1` and `Sum.inr y` to `V_2`. -/
def twoParabolaPt : F ⊕ F → F × F
  | Sum.inl x => parabolaPt x
  | Sum.inr y => shiftedParabolaPt y

/-- Definitional unfolding of `twoParabolaPt`. -/
lemma twoParabolaPt_def (v : F ⊕ F) :
    twoParabolaPt v = Sum.elim parabolaPt shiftedParabolaPt v := by
  cases v <;> rfl

/-- Evaluation of `twoParabolaPt` on `Sum.inl x`. -/
@[simp, grind =] theorem twoParabolaPt_inl (x : F) :
    twoParabolaPt (Sum.inl x) = parabolaPt x := by rfl

/-- Evaluation of `twoParabolaPt` on `Sum.inr y`. -/
@[simp, grind =] theorem twoParabolaPt_inr (y : F) :
    twoParabolaPt (Sum.inr y) = shiftedParabolaPt y := by rfl

/-- Over any nontrivial commutative ring, `V_1` and `V_2` are disjoint, so `twoParabolaPt` is
injective. -/
theorem twoParabolaPt_injective [Nontrivial F] :
    Function.Injective (twoParabolaPt (F := F)) := by
  rintro (x₁ | y₁) (x₂ | y₂) hEq
  · exact congrArg Sum.inl (parabolaPt_injective hEq)
  · have hfst : x₁ = y₂ := congrArg Prod.fst hEq
    have hsnd : x₁ ^ 2 = y₂ ^ 2 + 1 := congrArg Prod.snd hEq
    rw [hfst] at hsnd
    exact absurd (add_eq_left.mp hsnd.symm) one_ne_zero
  · have hfst : y₁ = x₂ := congrArg Prod.fst hEq
    have hsnd : y₁ ^ 2 + 1 = x₂ ^ 2 := congrArg Prod.snd hEq
    rw [hfst] at hsnd
    exact absurd (add_eq_left.mp hsnd) one_ne_zero
  · exact congrArg Sum.inr (shiftedParabolaPt_injective hEq)

/-- Homogeneous projective embedding `(x, y) ↦ (x, y, 1)` from `F × F` to `Fin 3 → F`. -/
def toProj (p : F × F) : Fin 3 → F := ![p.1, p.2, 1]

/-- Definitional unfolding of `toProj`. -/
lemma toProj_def (p : F × F) : toProj p = ![p.1, p.2, 1] := by rfl

/-- First coordinate of `toProj p`. -/
@[simp, grind =] theorem toProj_zero (p : F × F) : toProj p 0 = p.1 := by rfl

/-- Second coordinate of `toProj p`. -/
@[simp, grind =] theorem toProj_one (p : F × F) : toProj p 1 = p.2 := by rfl

/-- Third homogeneous coordinate of `toProj p`. -/
@[simp, grind =] theorem toProj_two (p : F × F) : toProj p 2 = 1 := by rfl

/-- The affine-to-projective map `toProj : F × F → (Fin 3 → F)` is injective. -/
theorem toProj_injective : Function.Injective (toProj (F := F)) := fun _ _ h ↦
  Prod.ext (congrFun h 0) (congrFun h 1)

/-- Every affine point embeds as a nonzero homogeneous vector under `toProj`. -/
theorem toProj_ne_zero [Nontrivial F] (p : F × F) : toProj p ≠ 0 := fun h ↦ by
  have h2 : toProj p 2 = (0 : Fin 3 → F) 2 := congrFun h 2
  rw [toProj_two, Pi.zero_apply] at h2
  exact one_ne_zero h2

/-- Symmetric projective conic matrix for $V_1$: $2 x^2 - 2 y z = 0$. -/
def parabolaConicMatrix : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![2, 0, 0], ![0, 0, -1], ![0, -1, 0]]

/-- Definitional unfolding of `parabolaConicMatrix`. -/
lemma parabolaConicMatrix_def :
    (parabolaConicMatrix : Matrix (Fin 3) (Fin 3) F) =
      Matrix.of ![![2, 0, 0], ![0, 0, -1], ![0, -1, 0]] := by rfl

/-- `parabolaConicMatrix` is symmetric. -/
theorem parabolaConicMatrix_isSymm :
    (parabolaConicMatrix : Matrix (Fin 3) (Fin 3) F).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `parabolaConicMatrix`: `-2`. -/
theorem parabolaConicMatrix_det :
    (parabolaConicMatrix : Matrix (Fin 3) (Fin 3) F).det = -2 := by
  rw [parabolaConicMatrix_def, det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Every point `parabolaPt x` lies on the projective conic `parabolaConicMatrix`. -/
theorem isOnConic_parabolaConicMatrix (x : F) :
    EuclideanGeometry.IsOnConic (parabolaConicMatrix : Matrix (Fin 3) (Fin 3) F)
      (toProj (parabolaPt x)) := by
  simp only [EuclideanGeometry.isOnConic_iff, parabolaConicMatrix_def, toProj_def, parabolaPt_def,
    mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  ring

/-- Symmetric projective conic matrix for $V_2$: $2 x^2 - 2 y z + 2 z^2 = 0$. -/
def shiftedParabolaConicMatrix : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![2, 0, 0], ![0, 0, -1], ![0, -1, 2]]

/-- Definitional unfolding of `shiftedParabolaConicMatrix`. -/
lemma shiftedParabolaConicMatrix_def :
    (shiftedParabolaConicMatrix : Matrix (Fin 3) (Fin 3) F) =
      Matrix.of ![![2, 0, 0], ![0, 0, -1], ![0, -1, 2]] := by rfl

/-- `shiftedParabolaConicMatrix` is symmetric. -/
theorem shiftedParabolaConicMatrix_isSymm :
    (shiftedParabolaConicMatrix : Matrix (Fin 3) (Fin 3) F).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `shiftedParabolaConicMatrix`: `-2`. -/
theorem shiftedParabolaConicMatrix_det :
    (shiftedParabolaConicMatrix : Matrix (Fin 3) (Fin 3) F).det = -2 := by
  rw [shiftedParabolaConicMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Every point `shiftedParabolaPt y` lies on `shiftedParabolaConicMatrix`. -/
theorem isOnConic_shiftedParabolaConicMatrix (y : F) :
    EuclideanGeometry.IsOnConic (shiftedParabolaConicMatrix : Matrix (Fin 3) (Fin 3) F)
      (toProj (shiftedParabolaPt y)) := by
  simp only [EuclideanGeometry.isOnConic_iff, shiftedParabolaConicMatrix_def, toProj_def,
    shiftedParabolaPt_def, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val]
  ring

end ParabolaConics

/-! ### Affine collinearity, parabola non-collinearity, and secant incidence -/

section FieldGeometry

variable {F : Type*} [Field F]

/-- Explicit expansion of the $3 \times 3$ determinant with row vectors `u`, `v`, `w`. -/
theorem det_vec3 (u v w : Fin 3 → F) :
    Matrix.det ![u, v, w] =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  change (Matrix.of ![u, v, w]).det = _
  rw [det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Explicit $2 \times 2$ determinant formula for three affine points in `F × F`. -/
theorem det_toProj (p q r : F × F) :
    Matrix.det ![toProj p, toProj q, toProj r] =
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := by
  rw [det_vec3]; simp only [toProj_zero, toProj_one, toProj_two]; ring

/-- Three points in $AG(2, F) = F \times F$ are collinear if and only if their homogeneous
$3 \times 3$ determinant vanishes. -/
theorem collinear_iff_det_toProj_eq_zero (p q r : F × F) :
    Collinear F ({p, q, r} : Set (F × F)) ↔ Matrix.det ![toProj p, toProj q, toProj r] = 0 := by
  rw [det_toProj, collinear_iff_of_mem (Set.mem_insert p {q, r})]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨tq, htq⟩ := hv q (Set.mem_insert_of_mem p (Set.mem_insert q {r}))
    obtain ⟨tr, htr⟩ := hv r (Set.mem_insert_of_mem p (Set.mem_insert_of_mem q rfl))
    have hc : ∀ {x : F × F} {t : F}, x = t • v +ᵥ p →
        x.1 - p.1 = t * v.1 ∧ x.2 - p.2 = t * v.2 := fun hx ↦ by
      have h1 := congrArg Prod.fst hx
      have h2 := congrArg Prod.snd hx
      simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at h1 h2
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    rw [(hc htq).1, (hc htq).2, (hc htr).1, (hc htr).2]; ring
  · intro hdet
    by_cases hpq : q = p
    · refine ⟨r - p, fun x hx ↦ ?_⟩
      rcases hx with rfl | rfl | rfl
      exacts [⟨0, by simp⟩, ⟨0, by simp [hpq]⟩, ⟨1, by simp⟩]
    · refine ⟨q - p, fun x hx ↦ ?_⟩
      rcases hx with rfl | rfl | hx
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rw [Set.mem_singleton_iff.mp hx]
        by_cases hx1 : q.1 - p.1 ≠ 0
        · refine ⟨(r.1 - p.1) / (q.1 - p.1), Prod.ext ?_ ?_⟩
          · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
            field_simp; ring
          · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            field_simp; linear_combination hdet
        · push Not at hx1
          have hx2 : q.2 - p.2 ≠ 0 := fun h2 ↦ hpq <| Prod.ext
            (sub_eq_zero.mp hx1) (sub_eq_zero.mp h2)
          have hr1 : r.1 - p.1 = 0 := (mul_eq_zero.mp
            (by linear_combination -hdet + (r.2 - p.2) * hx1)).resolve_left hx2
          refine ⟨(r.2 - p.2) / (q.2 - p.2), Prod.ext ?_ ?_⟩
          · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, hx1,
              mul_zero, zero_add]
            exact sub_eq_zero.mp hr1
          · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            field_simp; ring

/-- Vandermonde determinant identity for three points on a vertically shifted parabola
`x ↦ (x, x^2 + c)`. -/
theorem det_toProj_shiftedParabola (c a₁ a₂ a₃ : F) :
    Matrix.det ![toProj (a₁, a₁ ^ 2 + c), toProj (a₂, a₂ ^ 2 + c), toProj (a₃, a₃ ^ 2 + c)] =
      (a₂ - a₁) * (a₃ - a₁) * (a₃ - a₂) := by
  rw [det_toProj]; ring

/-- Vandermonde factorization of the determinant of three points on $V_1$. -/
theorem det_toProj_parabolaPt (a b c : F) :
    Matrix.det ![toProj (parabolaPt a), toProj (parabolaPt b), toProj (parabolaPt c)] =
      (b - a) * (c - a) * (c - b) := by
  simpa [parabolaPt_def] using det_toProj_shiftedParabola 0 a b c

/-- Vandermonde factorization of the determinant of three points on $V_2$. -/
theorem det_toProj_shiftedParabolaPt (a b c : F) :
    Matrix.det ![toProj (shiftedParabolaPt a), toProj (shiftedParabolaPt b),
        toProj (shiftedParabolaPt c)] = (b - a) * (c - a) * (c - b) := by
  simpa [shiftedParabolaPt_def] using det_toProj_shiftedParabola 1 a b c

/-- No three distinct points on the parabola $V_1$ are collinear. -/
theorem not_collinear_parabolaPt {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear F ({parabolaPt a, parabolaPt b, parabolaPt c} : Set (F × F)) := by
  rw [collinear_iff_det_toProj_eq_zero, det_toProj_parabolaPt]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)

/-- No three distinct points on the shifted parabola $V_2$ are collinear. -/
theorem not_collinear_shiftedParabolaPt {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear F ({shiftedParabolaPt a, shiftedParabolaPt b, shiftedParabolaPt c} :
      Set (F × F)) := by
  rw [collinear_iff_det_toProj_eq_zero, det_toProj_shiftedParabolaPt]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)

/-- Determinant of two points `(a, a^2), (b, b^2) ∈ V_1` and a point `(x, x^2 + 1) ∈ V_2`. -/
theorem det_toProj_parabolaPt_shiftedParabolaPt (a b x : F) :
    Matrix.det ![toProj (parabolaPt a), toProj (parabolaPt b), toProj (shiftedParabolaPt x)] =
      (b - a) * (x ^ 2 - (a + b) * x + (a * b + 1)) := by
  rw [det_toProj]
  simp only [parabolaPt_fst, parabolaPt_snd, shiftedParabolaPt_fst, shiftedParabolaPt_snd]; ring

/-- For distinct `a ≠ b`, the secant through `(a, a^2)` and `(b, b^2)` meets `(x, x^2 + 1) ∈ V_2`
iff `x^2 - (a + b) * x + (a * b + 1) = 0`. -/
theorem collinear_parabolaPt_shiftedParabolaPt_iff {a b : F} (hab : a ≠ b) (x : F) :
    Collinear F ({parabolaPt a, parabolaPt b, shiftedParabolaPt x} : Set (F × F)) ↔
      x ^ 2 - (a + b) * x + (a * b + 1) = 0 := by
  rw [collinear_iff_det_toProj_eq_zero, det_toProj_parabolaPt_shiftedParabolaPt, mul_eq_zero]
  exact or_iff_right (sub_ne_zero.mpr hab.symm)

/-- Equation of the secant line through two distinct points `(a, a^2)` and `(b, b^2)` on $V_1$:
`y = (a + b) * x - a * b` (`main.tex`, line 120). -/
theorem collinear_parabolaPt_iff {a b : F} (hab : a ≠ b) (p : F × F) :
    Collinear F ({parabolaPt a, parabolaPt b, p} : Set (F × F)) ↔
      p.2 = (a + b) * p.1 - a * b := by
  rw [collinear_iff_det_toProj_eq_zero, det_toProj]
  simp only [parabolaPt_fst, parabolaPt_snd]
  have hid : (b - a) * (p.2 - a ^ 2) - (b ^ 2 - a ^ 2) * (p.1 - a) =
      (b - a) * (p.2 - ((a + b) * p.1 - a * b)) := by ring
  rw [hid, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hab.symm), sub_eq_zero]

/-- Completing the square: over a field with `(2 : F) ≠ 0`, `x^2 - (a + b) * x + (a * b + 1) = 0`
iff `(2 * x - (a + b))^2 = (a - b)^2 - 4`. -/
theorem secant_quadratic_iff_sq_eq (h2 : (2 : F) ≠ 0) (a b x : F) :
    x ^ 2 - (a + b) * x + (a * b + 1) = 0 ↔ (2 * x - (a + b)) ^ 2 = (a - b) ^ 2 - 4 := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hid : 4 * (x ^ 2 - (a + b) * x + (a * b + 1)) =
      (2 * x - (a + b)) ^ 2 - ((a - b) ^ 2 - 4) := by ring
  exact ⟨fun h ↦ by linear_combination 4 * h,
    fun h ↦ (mul_eq_zero.mp (by rw [hid, h, sub_self])).resolve_left h4⟩

/-- In characteristic $\ne 2$, the secant through distinct points `(a, a^2)` and `(b, b^2)` meets
$V_2$ iff `(a - b)^2 - 4` is a square in `F`. -/
theorem exists_collinear_parabolaPt_shiftedParabolaPt_iff (h2 : (2 : F) ≠ 0) {a b : F}
    (hab : a ≠ b) :
    (∃ x : F, Collinear F ({parabolaPt a, parabolaPt b, shiftedParabolaPt x} : Set (F × F))) ↔
      IsSquare ((a - b) ^ 2 - 4) := by
  simp_rw [collinear_parabolaPt_shiftedParabolaPt_iff hab, secant_quadratic_iff_sq_eq h2]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨2 * x - (a + b), by linear_combination -hx⟩, fun ⟨r, hr⟩ ↦
    ⟨(r + (a + b)) / 2, ?_⟩⟩
  have hr' : (2 * ((r + (a + b)) / 2) - (a + b)) ^ 2 = r * r := by field_simp; ring
  rw [hr', ← hr]

/-- If `(a, a^2), (b, b^2), (c, c^2 + 1)` are collinear with `a ≠ b`, then `c ≠ a` and `c ≠ b`. -/
theorem ne_of_collinear_parabolaPt_shiftedParabolaPt {a b c : F} (hab : a ≠ b)
    (hcol : Collinear F ({parabolaPt a, parabolaPt b, shiftedParabolaPt c} : Set (F × F))) :
    c ≠ a ∧ c ≠ b := by
  have hq := (collinear_parabolaPt_shiftedParabolaPt_iff hab c).mp hcol
  exact ⟨fun h ↦ one_ne_zero (by rw [h] at hq; linear_combination hq : (1 : F) = 0),
    fun h ↦ one_ne_zero (by rw [h] at hq; linear_combination hq : (1 : F) = 0)⟩

/-- Any secant through `(a, a^2) ∈ V_1` and `(c, c^2 + 1) ∈ V_2` meets $V_1$ in at most one
other point `b ≠ a`. -/
theorem eq_of_collinear_parabolaPt_shiftedParabolaPt {a b₁ b₂ c : F} (hab₁ : a ≠ b₁)
    (hab₂ : a ≠ b₂)
    (h₁ : Collinear F ({parabolaPt a, parabolaPt b₁, shiftedParabolaPt c} : Set (F × F)))
    (h₂ : Collinear F ({parabolaPt a, parabolaPt b₂, shiftedParabolaPt c} : Set (F × F))) :
    b₁ = b₂ := by
  have hca : c ≠ a := (ne_of_collinear_parabolaPt_shiftedParabolaPt hab₁ h₁).1
  have hq₁ := (collinear_parabolaPt_shiftedParabolaPt_iff hab₁ c).mp h₁
  have hq₂ := (collinear_parabolaPt_shiftedParabolaPt_iff hab₂ c).mp h₂
  have hprod : (b₁ - b₂) * (a - c) = 0 := by linear_combination hq₁ - hq₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hca.symm))

/-- Two distinct points `(c₁, c₁^2 + 1)` and `(c₂, c₂^2 + 1)` on $V_2$ determine at most one
unordered secant pair `{a, b}` on $V_1$. -/
theorem pair_eq_of_collinear_two_shiftedParabolaPt {a₁ b₁ a₂ b₂ c₁ c₂ : F}
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (hc : c₁ ≠ c₂)
    (h₁₁ : Collinear F ({parabolaPt a₁, parabolaPt b₁, shiftedParabolaPt c₁} : Set (F × F)))
    (h₁₂ : Collinear F ({parabolaPt a₁, parabolaPt b₁, shiftedParabolaPt c₂} : Set (F × F)))
    (h₂₁ : Collinear F ({parabolaPt a₂, parabolaPt b₂, shiftedParabolaPt c₁} : Set (F × F)))
    (h₂₂ : Collinear F ({parabolaPt a₂, parabolaPt b₂, shiftedParabolaPt c₂} : Set (F × F))) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  have vieta : ∀ {u v : F}, u ≠ v →
      Collinear F ({parabolaPt u, parabolaPt v, shiftedParabolaPt c₁} : Set (F × F)) →
      Collinear F ({parabolaPt u, parabolaPt v, shiftedParabolaPt c₂} : Set (F × F)) →
      c₁ + c₂ = u + v ∧ c₁ * c₂ = u * v + 1 := fun {u v} huv h1 h2 ↦ by
    have hq1 := (collinear_parabolaPt_shiftedParabolaPt_iff huv c₁).mp h1
    have hq2 := (collinear_parabolaPt_shiftedParabolaPt_iff huv c₂).mp h2
    have hsum : c₁ + c₂ = u + v := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hq1 - hq2 : (c₁ - c₂) * ((c₁ + c₂) - (u + v)) = 0)).resolve_left
      (sub_ne_zero.mpr hc))
    exact ⟨hsum, by linear_combination c₁ * hsum - hq1⟩
  obtain ⟨hs₁, hp₁⟩ := vieta hab₁ h₁₁ h₁₂
  obtain ⟨hs₂, hp₂⟩ := vieta hab₂ h₂₁ h₂₂
  have hroot₁ : (a₁ - a₂) * (a₁ - b₂) = 0 := by
    linear_combination -a₁ * hs₁ + a₁ * hs₂ + hp₁ - hp₂
  have hroot₂ : (b₁ - a₂) * (b₁ - b₂) = 0 := by
    linear_combination -b₁ * hs₁ + b₁ * hs₂ + hp₁ - hp₂
  rcases mul_eq_zero.mp hroot₁ with ha | ha <;> rcases mul_eq_zero.mp hroot₂ with hb | hb
  · exact absurd ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb).symm) hab₁
  · exact Or.inl ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
  · exact Or.inr ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
  · exact absurd ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb).symm) hab₁

/-- Concrete joint non-vacuity witness over `ZMod 7` satisfying all two-parabola, projective
conic, non-collinearity, and secant-incidence hypotheses simultaneously. -/
theorem parabolaConics_zmod_seven_witness :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    Function.Injective (twoParabolaPt (F := ZMod 7)) ∧
      (2 : ZMod 7) ≠ 0 ∧
      ((parabolaConicMatrix : Matrix (Fin 3) (Fin 3) (ZMod 7)).IsSymm ∧
        (parabolaConicMatrix : Matrix (Fin 3) (Fin 3) (ZMod 7)).det ≠ 0 ∧
        EuclideanGeometry.IsOnConic (parabolaConicMatrix : Matrix (Fin 3) (Fin 3) (ZMod 7))
          (toProj (parabolaPt (0 : ZMod 7)))) ∧
      ((shiftedParabolaConicMatrix : Matrix (Fin 3) (Fin 3) (ZMod 7)).IsSymm ∧
        (shiftedParabolaConicMatrix : Matrix (Fin 3) (Fin 3) (ZMod 7)).det ≠ 0 ∧
        EuclideanGeometry.IsOnConic
          (shiftedParabolaConicMatrix : Matrix (Fin 3) (Fin 3) (ZMod 7))
          (toProj (shiftedParabolaPt (3 : ZMod 7)))) ∧
      ¬ Collinear (ZMod 7) ({parabolaPt (0 : ZMod 7), parabolaPt 1, parabolaPt 2} :
        Set (ZMod 7 × ZMod 7)) ∧
      ¬ Collinear (ZMod 7) ({shiftedParabolaPt (0 : ZMod 7), shiftedParabolaPt 1,
        shiftedParabolaPt 2} : Set (ZMod 7 × ZMod 7)) ∧
      (Collinear (ZMod 7) ({parabolaPt (0 : ZMod 7), parabolaPt 1, shiftedParabolaPt 3} :
        Set (ZMod 7 × ZMod 7)) ∧
        Collinear (ZMod 7) ({parabolaPt (0 : ZMod 7), parabolaPt 1, shiftedParabolaPt 5} :
          Set (ZMod 7 × ZMod 7)) ∧
        (3 : ZMod 7) ≠ 5) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨twoParabolaPt_injective, by decide +revert,
    ⟨parabolaConicMatrix_isSymm, ?_, isOnConic_parabolaConicMatrix (0 : ZMod 7)⟩,
    ⟨shiftedParabolaConicMatrix_isSymm, ?_, isOnConic_shiftedParabolaConicMatrix (3 : ZMod 7)⟩,
    not_collinear_parabolaPt (a := (0 : ZMod 7)) (b := 1) (c := 2)
      (by decide +revert) (by decide +revert) (by decide +revert),
    not_collinear_shiftedParabolaPt (a := (0 : ZMod 7)) (b := 1) (c := 2)
      (by decide +revert) (by decide +revert) (by decide +revert),
    ⟨(collinear_parabolaPt_shiftedParabolaPt_iff (a := (0 : ZMod 7)) (b := 1)
        (by decide +revert) 3).mpr (by decide +revert),
      (collinear_parabolaPt_shiftedParabolaPt_iff (a := (0 : ZMod 7)) (b := 1)
        (by decide +revert) 5).mpr (by decide +revert),
      by decide +revert⟩⟩
  · rw [parabolaConicMatrix_det]; decide +revert
  · rw [shiftedParabolaConicMatrix_det]; decide +revert

end FieldGeometry

end Papers.arxiv_2504_16973
