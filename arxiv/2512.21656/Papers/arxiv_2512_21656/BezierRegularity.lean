module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li,
   Ye Ji, Chungang Zhu, "Regularity analysis and verification of Coons volume mappings",
   arXiv:2512.21656v1, https://arxiv.org/abs/2512.21656. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BezierBlossom.SubdivisionConvergence
public import Papers.arxiv_2512_21656.BezierVolume

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity Criteria for Bézier-Form Coons Volumes (Theorems 4 and 5)

Formalizes Section 2.3 (Theorems 4 and 5, Eqs. (44)–(58)) of `arXiv:2512.21656v1`:
1. **Theorem 4** (Eqs. (44)–(50)): Exact Bernstein–Bézier coefficient
   formula `jacobianBezierCoeff` (and arbitrary mixed-degree `jacobianBezierCoeffMixed`) for the
   Jacobian determinant of a Bézier volume (`jacobianDet_evalBezierVol_eq_evalVol`,
   `jacobianDet_evalBezierVolMixed_eq_evalVol`), strict positivity of the Jacobian determinant on
   `[0, 1]^3` when all coefficients are strictly positive
   (`jacobianDet_evalBezierVol_pos_of_coeff_pos`,
   `jacobianDet_evalBezierVolMixed_pos_of_coeff_pos`, and Coons specialization
   `coonsMap_bezier_jacobianDet_pos_of_coeff_pos`), and `eq31_denominator_typo_counterexample`
   witnessing the denominator index typo in printed Eq. (44).
2. **Theorem 5** (Eqs. (51)–(58)): Necessary condition via uniform
   subdivision and trivariate blossoming: if a degree-`(n + 1, n + 1, n + 1)` Bézier (or Coons)
   volume is regular on `[0, 1]^3`, then for all sufficiently large uniform subdivision levels `σ`,
   all subdivided Jacobian coefficients `subdivJacobianCoeff` on every sub-block
   `[i/σ, (i+1)/σ] × [j/σ, (j+1)/σ] × [k/σ, (k+1)/σ]` are strictly positive and share the same
   sign (`exists_subdivJacobianCoeff_pos_of_regular` and
   `exists_coonsMap_bezier_subdivJacobianCoeff_pos_of_regular`).
3. Intended-domain joint non-vacuity witness (`unitCube_bezier_regular_witness`).

## Main declarations

- `Papers.arxiv_2512_21656.detDiff`, `Papers.arxiv_2512_21656.jacobianBezierCoeff`,
  `Papers.arxiv_2512_21656.detDiffMixed`, `Papers.arxiv_2512_21656.jacobianBezierCoeffMixed`
- `Papers.arxiv_2512_21656.jacobianDet_evalBezierVol_eq_evalVol`,
  `Papers.arxiv_2512_21656.jacobianDet_evalBezierVol_pos_of_coeff_pos`,
  `Papers.arxiv_2512_21656.jacobianDet_evalBezierVolMixed_eq_evalVol`,
  `Papers.arxiv_2512_21656.jacobianDet_evalBezierVolMixed_pos_of_coeff_pos`,
  `Papers.arxiv_2512_21656.coonsMap_bezier_jacobianDet_pos_of_coeff_pos` (Theorem 4),
  `Papers.arxiv_2512_21656.eq31_denominator_typo_counterexample`
- `Papers.arxiv_2512_21656.subdivJacobianCoeff`,
  `Papers.arxiv_2512_21656.evalVol_subdivJacobianCoeff`,
  `Papers.arxiv_2512_21656.exists_subdivJacobianCoeff_pos_of_regular`,
  `Papers.arxiv_2512_21656.exists_coonsMap_bezier_subdivJacobianCoeff_pos_of_regular` (Theorem 5),
  `Papers.arxiv_2512_21656.unitCube_bezier_regular_witness`

## Source correspondence

From `manuscript_elsevier.tex` (`arXiv:2512.21656v1`):
- Section 2.3:
  Theorem 4 (Eqs. (44)–(50)), Theorem 5 (Eqs. (51)–(58)).

## Formalization Notes

See `README.md#formalization-notes` for the denominator index typo in printed Eq. (44)
(`C(3n-1, i₁+j₁+k₁) C(3n-1, i₂+j₂+k₂) C(3n-1, i₃+j₃+k₃)` instead of
`C(3n-1, p) C(3n-1, q) C(3n-1, r)`), witnessed by `eq31_denominator_typo_counterexample`.
-/

public section

namespace Papers.arxiv_2512_21656

open Bezier

/-- Directional-difference determinant `D(i₁, j₁, k₁, i₂, j₂, k₂, i₃, j₃, k₃)` of Eq. (45) for a
degree-`(n + 1, n + 1, n + 1)` Bézier control net `P`. -/
def detDiff (n : ℕ) (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (i₁ : Fin (n + 1)) (j₁ k₁ : Fin (n + 2))
    (i₂ : Fin (n + 2)) (j₂ : Fin (n + 1)) (k₂ : Fin (n + 2))
    (i₃ j₃ : Fin (n + 2)) (k₃ : Fin (n + 1)) : ℝ :=
  (((n + 1 : ℕ) : ℝ) ^ 3) *
    det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
         (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
         (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc)

/-- Definitional formula for `detDiff`. -/
theorem detDiff_def (n : ℕ) (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (i₁ : Fin (n + 1)) (j₁ k₁ : Fin (n + 2))
    (i₂ : Fin (n + 2)) (j₂ : Fin (n + 1)) (k₂ : Fin (n + 2))
    (i₃ j₃ : Fin (n + 2)) (k₃ : Fin (n + 1)) :
    detDiff n P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ =
      (((n + 1 : ℕ) : ℝ) ^ 3) *
        det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
             (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
             (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc) := by rfl

private noncomputable def coeffTerm (n : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (p q r : Fin (3 * n + 3))
    (i₁ : Fin (n + 1)) (i₂ i₃ : Fin (n + 2))
    (j₁ : Fin (n + 2)) (j₂ : Fin (n + 1)) (j₃ : Fin (n + 2))
    (k₁ k₂ : Fin (n + 2)) (k₃ : Fin (n + 1)) : ℝ :=
  if (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (p : ℕ) ∧
     (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = (q : ℕ) ∧
     (k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ) = (r : ℕ)
  then
    detDiff n P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
      ((((n.choose i₁ * (n + 1).choose i₂ * (n + 1).choose i₃ : ℕ) : ℝ) /
          (((3 * n + 2).choose p : ℕ) : ℝ)) *
       ((((n + 1).choose j₁ * n.choose j₂ * (n + 1).choose j₃ : ℕ) : ℝ) /
          (((3 * n + 2).choose q : ℕ) : ℝ)) *
       ((((n + 1).choose k₁ * (n + 1).choose k₂ * n.choose k₃ : ℕ) : ℝ) /
          (((3 * n + 2).choose r : ℕ) : ℝ)))
  else 0

/-- Explicit Bernstein–Bézier coefficient `J_{pqr}` (degree `3(n + 1) - 1 = 3n + 2` in each
variable) of the Jacobian determinant of a degree-`(n + 1, n + 1, n + 1)` Bézier volume
(repaired Eq. (44), with denominator `C(3n+2, p) C(3n+2, q) C(3n+2, r)`). -/
noncomputable def jacobianBezierCoeff (n : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (p q r : Fin (3 * n + 3)) : ℝ :=
  ∑ i₁ : Fin (n + 1), ∑ i₂ : Fin (n + 2), ∑ i₃ : Fin (n + 2),
  ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), ∑ j₃ : Fin (n + 2),
  ∑ k₁ : Fin (n + 2), ∑ k₂ : Fin (n + 2), ∑ k₃ : Fin (n + 1),
    coeffTerm n P p q r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃

/-- Definitional formula for `jacobianBezierCoeff`. -/
theorem jacobianBezierCoeff_def (n : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (p q r : Fin (3 * n + 3)) :
    jacobianBezierCoeff n P p q r =
      ∑ i₁ : Fin (n + 1), ∑ i₂ : Fin (n + 2), ∑ i₃ : Fin (n + 2),
      ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), ∑ j₃ : Fin (n + 2),
      ∑ k₁ : Fin (n + 2), ∑ k₂ : Fin (n + 2), ∑ k₃ : Fin (n + 1),
        (if (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (p : ℕ) ∧
            (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = (q : ℕ) ∧
            (k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ) = (r : ℕ)
         then
           detDiff n P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
             ((((n.choose i₁ * (n + 1).choose i₂ * (n + 1).choose i₃ : ℕ) : ℝ) /
                 (((3 * n + 2).choose p : ℕ) : ℝ)) *
              ((((n + 1).choose j₁ * n.choose j₂ * (n + 1).choose j₃ : ℕ) : ℝ) /
                 (((3 * n + 2).choose q : ℕ) : ℝ)) *
              ((((n + 1).choose k₁ * (n + 1).choose k₂ * n.choose k₃ : ℕ) : ℝ) /
                 (((3 * n + 2).choose r : ℕ) : ℝ)))
         else 0) := by rfl

private lemma bernsteinEval_mul_three (a b c i j k : ℕ) (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c)
    (t : ℝ) :
    bernsteinEval a i t * bernsteinEval b j t * bernsteinEval c k t =
      (((a.choose i * b.choose j * c.choose k : ℕ) : ℝ) /
          (((a + b + c).choose (i + j + k) : ℕ) : ℝ)) *
        bernsteinEval (a + b + c) (i + j + k) t := by
  have hne : (((a + b + c).choose (i + j + k) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  simp only [bernsteinEval_def]
  have hp1 : t ^ i * t ^ j * t ^ k = t ^ (i + j + k) := by rw [← pow_add, ← pow_add]
  have hp2 : (1 - t) ^ (a - i) * (1 - t) ^ (b - j) * (1 - t) ^ (c - k) =
      (1 - t) ^ (a + b + c - (i + j + k)) := by
    rw [← pow_add, ← pow_add, show a - i + (b - j) + (c - k) = a + b + c - (i + j + k) by omega]
  calc
    (a.choose i : ℝ) * t ^ i * (1 - t) ^ (a - i) *
      ((b.choose j : ℝ) * t ^ j * (1 - t) ^ (b - j)) *
      ((c.choose k : ℝ) * t ^ k * (1 - t) ^ (c - k))
        = (a.choose i : ℝ) * (b.choose j : ℝ) * (c.choose k : ℝ) *
            (t ^ i * t ^ j * t ^ k) *
            ((1 - t) ^ (a - i) * (1 - t) ^ (b - j) * (1 - t) ^ (c - k)) := by ring
    _ = (a.choose i : ℝ) * (b.choose j : ℝ) * (c.choose k : ℝ) *
          t ^ (i + j + k) * (1 - t) ^ (a + b + c - (i + j + k)) := by rw [hp1, hp2]
    _ = (((a.choose i * b.choose j * c.choose k : ℕ) : ℝ) /
          (((a + b + c).choose (i + j + k) : ℕ) : ℝ)) *
        (((a + b + c).choose (i + j + k) : ℕ) : ℝ) *
          t ^ (i + j + k) * (1 - t) ^ (a + b + c - (i + j + k)) := by
        field_simp [hne]; push_cast; ring
    _ = (((a.choose i * b.choose j * c.choose k : ℕ) : ℝ) /
          (((a + b + c).choose (i + j + k) : ℕ) : ℝ)) *
        ((((a + b + c).choose (i + j + k) : ℕ) : ℝ) *
          t ^ (i + j + k) * (1 - t) ^ (a + b + c - (i + j + k))) := by ring

private lemma det3_sum_left {ι : Type*} (s : Finset ι) (f : ι → Vec3) (b c : Vec3) :
    det3 (∑ x ∈ s, f x) b c = ∑ x ∈ s, det3 (f x) b c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, det3_add_left, ih, Finset.sum_insert hx]

private lemma det3_sum_mid {ι : Type*} (s : Finset ι) (a : Vec3) (f : ι → Vec3) (c : Vec3) :
    det3 a (∑ x ∈ s, f x) c = ∑ x ∈ s, det3 a (f x) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, det3_add_mid, ih, Finset.sum_insert hx]

private lemma det3_sum_right {ι : Type*} (s : Finset ι) (a b : Vec3) (f : ι → Vec3) :
    det3 a b (∑ x ∈ s, f x) = ∑ x ∈ s, det3 a b (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, det3_add_right, ih, Finset.sum_insert hx]

private lemma sum_prod3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (g : (α × β) × γ → ℝ) :
    (∑ x : (α × β) × γ, g x) = ∑ a : α, ∑ b : β, ∑ c : γ, g ((a, b), c) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun ab : α × β ↦ ∑ c : γ, g (ab, c))]

private lemma sum12_perm (n : ℕ)
    (Φ : Fin (n + 1) → Fin (n + 2) → Fin (n + 2) →
         Fin (n + 2) → Fin (n + 1) → Fin (n + 2) →
         Fin (n + 2) → Fin (n + 2) → Fin (n + 1) →
         Fin (3 * n + 3) → Fin (3 * n + 3) → Fin (3 * n + 3) → ℝ) :
    (∑ i₁, ∑ j₁, ∑ k₁, ∑ i₂, ∑ j₂, ∑ k₂, ∑ i₃, ∑ j₃, ∑ k₃, ∑ p, ∑ q, ∑ r,
      Φ i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r) =
    (∑ p, ∑ q, ∑ r, ∑ i₁, ∑ i₂, ∑ i₃, ∑ j₁, ∑ j₂, ∑ j₃, ∑ k₁, ∑ k₂, ∑ k₃,
      Φ i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r) := by
  let I₁ := (Fin (n + 1) × Fin (n + 2)) × Fin (n + 2)
  let I₂ := (Fin (n + 2) × Fin (n + 1)) × Fin (n + 2)
  let I₃ := (Fin (n + 2) × Fin (n + 2)) × Fin (n + 1)
  let I := (I₁ × I₂) × I₃
  let J := (Fin (3 * n + 3) × Fin (3 * n + 3)) × Fin (3 * n + 3)
  let G : I → J → ℝ := fun x y ↦
    Φ x.1.1.1.1 x.1.1.1.2 x.1.1.2
      x.1.2.1.1 x.1.2.1.2 x.1.2.2
      x.2.1.1 x.2.1.2 x.2.2
      y.1.1 y.1.2 y.2
  have hL : (∑ x : I, ∑ y : J, G x y) =
      ∑ i₁, ∑ j₁, ∑ k₁, ∑ i₂, ∑ j₂, ∑ k₂, ∑ i₃, ∑ j₃, ∑ k₃, ∑ p, ∑ q, ∑ r,
        Φ i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r := by
    rw [sum_prod3 (α := I₁) (β := I₂) (γ := I₃) (g := fun x : I ↦ ∑ y : J, G x y)]
    rw [sum_prod3 (α := Fin (n + 1)) (β := Fin (n + 2)) (γ := Fin (n + 2))
      (g := fun a : I₁ ↦ ∑ b : I₂, ∑ c : I₃, ∑ y : J, G ((a, b), c) y)]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
      Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [sum_prod3 (α := Fin (n + 2)) (β := Fin (n + 1)) (γ := Fin (n + 2))
      (g := fun b : I₂ ↦ ∑ c : I₃, ∑ y : J, G ((((i₁, j₁), k₁), b), c) y)]
    refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [sum_prod3 (α := Fin (n + 2)) (β := Fin (n + 2)) (γ := Fin (n + 1))
      (g := fun c : I₃ ↦ ∑ y : J, G ((((i₁, j₁), k₁), ((i₂, j₂), k₂)), c) y)]
    refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ ?_
    exact sum_prod3 (α := Fin (3 * n + 3)) (β := Fin (3 * n + 3)) (γ := Fin (3 * n + 3))
      (fun y : J ↦ G ((((i₁, j₁), k₁), ((i₂, j₂), k₂)), ((i₃, j₃), k₃)) y)
  have hR : (∑ y : J, ∑ x : I, G x y) =
      ∑ p, ∑ q, ∑ r, ∑ i₁, ∑ i₂, ∑ i₃, ∑ j₁, ∑ j₂, ∑ j₃, ∑ k₁, ∑ k₂, ∑ k₃,
        Φ i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r := by
    let K := (I₁ × I₂) × I₃
    let e : K ≃ I :=
      { toFun := fun z ↦
          ((((z.1.1.1.1, z.1.2.1.1), z.2.1.1),
            ((z.1.1.1.2, z.1.2.1.2), z.2.1.2)),
           ((z.1.1.2, z.1.2.2), z.2.2))
        invFun := fun x ↦
          ((((x.1.1.1.1, x.1.2.1.1), x.2.1.1),
            ((x.1.1.1.2, x.1.2.1.2), x.2.1.2)),
           ((x.1.1.2, x.1.2.2), x.2.2))
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
    rw [sum_prod3 (α := Fin (3 * n + 3)) (β := Fin (3 * n + 3)) (γ := Fin (3 * n + 3))
      (g := fun y : J ↦ ∑ x : I, G x y)]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Fintype.sum_equiv e (fun z ↦ G (e z) ((p, q), r)) (fun x ↦ G x ((p, q), r))
      fun _ ↦ rfl]
    rw [sum_prod3 (α := I₁) (β := I₂) (γ := I₃) (g := fun z : K ↦ G (e z) ((p, q), r))]
    rw [sum_prod3 (α := Fin (n + 1)) (β := Fin (n + 2)) (γ := Fin (n + 2))
      (g := fun a : I₁ ↦ ∑ b : I₂, ∑ c : I₃, G (e ((a, b), c)) ((p, q), r))]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [sum_prod3 (α := Fin (n + 2)) (β := Fin (n + 1)) (γ := Fin (n + 2))
      (g := fun b : I₂ ↦ ∑ c : I₃, G (e ((((i₁, i₂), i₃), b), c)) ((p, q), r))]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ ?_
    exact sum_prod3 (α := Fin (n + 2)) (β := Fin (n + 2)) (γ := Fin (n + 1))
      (fun c : I₃ ↦ G (e ((((i₁, i₂), i₃), ((j₁, j₂), j₃)), c)) ((p, q), r))
  rw [← hL, ← hR, Finset.sum_comm]

/-- Exact Bernstein–Bézier representation of the Jacobian determinant of a degree-`(n + 1)`
trivariate Bézier volume (Eq. (50)). -/
theorem jacobianDet_evalBezierVol_eq_evalVol (n : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3) (u v w : ℝ) :
    jacobianDet (evalBezierVol (n + 1) P) u v w =
      evalVol (3 * n + 2) (3 * n + 2) (3 * n + 2) (jacobianBezierCoeff n P) u v w := by
  rw [jacobianDet_def,
    (hasDerivAt_evalBezierVol_u n P u v w).deriv,
    (hasDerivAt_evalBezierVol_v n P u v w).deriv,
    (hasDerivAt_evalBezierVol_w n P u v w).deriv]
  simp_rw [det3_sum_left, det3_sum_mid, det3_sum_right, det3_smul_left, det3_smul_mid,
    det3_smul_right]
  have hterm : ∀ (i₁ : Fin (n + 1)) (j₁ k₁ : Fin (n + 2))
      (i₂ : Fin (n + 2)) (j₂ : Fin (n + 1)) (k₂ : Fin (n + 2))
      (i₃ j₃ : Fin (n + 2)) (k₃ : Fin (n + 1)),
      bernsteinEval n i₁ u * bernsteinEval (n + 1) j₁ v * bernsteinEval (n + 1) k₁ w *
        ((n + 1 : ℕ) : ℝ) *
      (bernsteinEval (n + 1) i₂ u * bernsteinEval n j₂ v * bernsteinEval (n + 1) k₂ w *
        ((n + 1 : ℕ) : ℝ) *
      (bernsteinEval (n + 1) i₃ u * bernsteinEval (n + 1) j₃ v * bernsteinEval n k₃ w *
        ((n + 1 : ℕ) : ℝ) *
        det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
             (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
             (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc))) =
      detDiff n P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
        ((((n.choose i₁ * (n + 1).choose i₂ * (n + 1).choose i₃ : ℕ) : ℝ) /
            (((3 * n + 2).choose ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) : ℕ) : ℝ)) *
         ((((n + 1).choose j₁ * n.choose j₂ * (n + 1).choose j₃ : ℕ) : ℝ) /
            (((3 * n + 2).choose ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) : ℕ) : ℝ)) *
         ((((n + 1).choose k₁ * (n + 1).choose k₂ * n.choose k₃ : ℕ) : ℝ) /
            (((3 * n + 2).choose ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) : ℕ) : ℝ))) *
        bernsteinEval (3 * n + 2) ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) u *
        bernsteinEval (3 * n + 2) ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) v *
        bernsteinEval (3 * n + 2) ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) w := by
    intro i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃
    have hu := bernsteinEval_mul_three n (n + 1) (n + 1) i₁ i₂ i₃
      (Nat.lt_succ_iff.mp i₁.isLt) (Nat.lt_succ_iff.mp i₂.isLt) (Nat.lt_succ_iff.mp i₃.isLt) u
    have hv := bernsteinEval_mul_three (n + 1) n (n + 1) j₁ j₂ j₃
      (Nat.lt_succ_iff.mp j₁.isLt) (Nat.lt_succ_iff.mp j₂.isLt) (Nat.lt_succ_iff.mp j₃.isLt) v
    have hw := bernsteinEval_mul_three (n + 1) (n + 1) n k₁ k₂ k₃
      (Nat.lt_succ_iff.mp k₁.isLt) (Nat.lt_succ_iff.mp k₂.isLt) (Nat.lt_succ_iff.mp k₃.isLt) w
    have hd1 : n + (n + 1) + (n + 1) = 3 * n + 2 := by omega
    have hd2 : (n + 1) + n + (n + 1) = 3 * n + 2 := by omega
    have hd3 : (n + 1) + (n + 1) + n = 3 * n + 2 := by omega
    rw [hd1] at hu; rw [hd2] at hv; rw [hd3] at hw
    rw [detDiff]
    calc
      bernsteinEval n i₁ u * bernsteinEval (n + 1) j₁ v * bernsteinEval (n + 1) k₁ w *
        ((n + 1 : ℕ) : ℝ) *
      (bernsteinEval (n + 1) i₂ u * bernsteinEval n j₂ v * bernsteinEval (n + 1) k₂ w *
        ((n + 1 : ℕ) : ℝ) *
      (bernsteinEval (n + 1) i₃ u * bernsteinEval (n + 1) j₃ v * bernsteinEval n k₃ w *
        ((n + 1 : ℕ) : ℝ) *
        det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
             (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
             (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc)))
          = (((n + 1 : ℕ) : ℝ) ^ 3 *
              det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
                   (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
                   (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc)) *
            (bernsteinEval n i₁ u * bernsteinEval (n + 1) i₂ u * bernsteinEval (n + 1) i₃ u) *
            (bernsteinEval (n + 1) j₁ v * bernsteinEval n j₂ v * bernsteinEval (n + 1) j₃ v) *
            (bernsteinEval (n + 1) k₁ w * bernsteinEval (n + 1) k₂ w * bernsteinEval n k₃ w) := by
            ring
      _ = _ := by rw [hu, hv, hw]; ring
  simp_rw [hterm]
  rw [evalVol_def]
  simp_rw [jacobianBezierCoeff]
  have hRHS_mul :
      (∑ i : Fin (3 * n + 3), ∑ j : Fin (3 * n + 3), ∑ k : Fin (3 * n + 3),
        (∑ i₁ : Fin (n + 1), ∑ i₂ : Fin (n + 2), ∑ i₃ : Fin (n + 2),
         ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), ∑ j₃ : Fin (n + 2),
         ∑ k₁ : Fin (n + 2), ∑ k₂ : Fin (n + 2), ∑ k₃ : Fin (n + 1),
           coeffTerm n P i j k i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃) *
          bernsteinEval (3 * n + 2) i u * bernsteinEval (3 * n + 2) j v *
          bernsteinEval (3 * n + 2) k w) =
      ∑ i : Fin (3 * n + 3), ∑ j : Fin (3 * n + 3), ∑ k : Fin (3 * n + 3),
        ∑ i₁ : Fin (n + 1), ∑ i₂ : Fin (n + 2), ∑ i₃ : Fin (n + 2),
        ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), ∑ j₃ : Fin (n + 2),
        ∑ k₁ : Fin (n + 2), ∑ k₂ : Fin (n + 2), ∑ k₃ : Fin (n + 1),
          coeffTerm n P i j k i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ *
            bernsteinEval (3 * n + 2) i u * bernsteinEval (3 * n + 2) j v *
            bernsteinEval (3 * n + 2) k w :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ by simp only [Finset.sum_mul]
  rw [hRHS_mul]
  let F : Fin (n + 1) → Fin (n + 2) → Fin (n + 2) →
          Fin (n + 2) → Fin (n + 1) → Fin (n + 2) →
          Fin (n + 2) → Fin (n + 2) → Fin (n + 1) →
          Fin (3 * n + 3) → Fin (3 * n + 3) → Fin (3 * n + 3) → ℝ :=
    fun i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r ↦
      coeffTerm n P p q r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ *
        bernsteinEval (3 * n + 2) p u * bernsteinEval (3 * n + 2) q v *
        bernsteinEval (3 * n + 2) r w
  have hcollapse : ∀ i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃,
      ∑ p : Fin (3 * n + 3), ∑ q : Fin (3 * n + 3), ∑ r : Fin (3 * n + 3),
        F i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r =
      detDiff n P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
        ((((n.choose i₁ * (n + 1).choose i₂ * (n + 1).choose i₃ : ℕ) : ℝ) /
            (((3 * n + 2).choose ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) : ℕ) : ℝ)) *
         ((((n + 1).choose j₁ * n.choose j₂ * (n + 1).choose j₃ : ℕ) : ℝ) /
            (((3 * n + 2).choose ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) : ℕ) : ℝ)) *
         ((((n + 1).choose k₁ * (n + 1).choose k₂ * n.choose k₃ : ℕ) : ℝ) /
            (((3 * n + 2).choose ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) : ℕ) : ℝ))) *
        bernsteinEval (3 * n + 2) ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) u *
        bernsteinEval (3 * n + 2) ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) v *
        bernsteinEval (3 * n + 2) ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) w := by
    intro i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃
    let p₀ : Fin (3 * n + 3) := ⟨(i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ), by omega⟩
    let q₀ : Fin (3 * n + 3) := ⟨(j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ), by omega⟩
    let r₀ : Fin (3 * n + 3) := ⟨(k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ), by omega⟩
    have hF_pos : F i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p₀ q₀ r₀ =
        detDiff n P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
          ((((n.choose i₁ * (n + 1).choose i₂ * (n + 1).choose i₃ : ℕ) : ℝ) /
              (((3 * n + 2).choose ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) : ℕ) : ℝ)) *
           ((((n + 1).choose j₁ * n.choose j₂ * (n + 1).choose j₃ : ℕ) : ℝ) /
              (((3 * n + 2).choose ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) : ℕ) : ℝ)) *
           ((((n + 1).choose k₁ * (n + 1).choose k₂ * n.choose k₃ : ℕ) : ℝ) /
              (((3 * n + 2).choose ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) : ℕ) : ℝ))) *
          bernsteinEval (3 * n + 2) ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) u *
          bernsteinEval (3 * n + 2) ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) v *
          bernsteinEval (3 * n + 2) ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) w := by
      simp only [F, coeffTerm, p₀, q₀, r₀, and_self, ↓reduceIte]
    have hF_neg : ∀ (p q r : Fin (3 * n + 3)),
        ¬((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (p : ℕ) ∧
          (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = (q : ℕ) ∧
          (k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ) = (r : ℕ)) →
        F i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r = 0 := fun p q r hne ↦ by
      dsimp only [F, coeffTerm]
      simp only [hne, ↓reduceIte, zero_mul]
    rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single q₀]
      · rw [Finset.sum_eq_single r₀]
        · exact hF_pos
        · intro r _ hr
          exact hF_neg p₀ q₀ r fun h ↦ hr (Fin.ext h.2.2.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q _ hq
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        exact hF_neg p₀ q r fun h ↦ hq (Fin.ext h.2.1.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      exact hF_neg p q r fun h ↦ hp (Fin.ext h.1.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLHS_collapse :
      (∑ i₁ : Fin (n + 1), ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
       ∑ i₂ : Fin (n + 2), ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 2),
       ∑ i₃ : Fin (n + 2), ∑ j₃ : Fin (n + 2), ∑ k₃ : Fin (n + 1),
         detDiff n P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
           ((((n.choose i₁ * (n + 1).choose i₂ * (n + 1).choose i₃ : ℕ) : ℝ) /
               (((3 * n + 2).choose ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) : ℕ) : ℝ)) *
            ((((n + 1).choose j₁ * n.choose j₂ * (n + 1).choose j₃ : ℕ) : ℝ) /
               (((3 * n + 2).choose ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) : ℕ) : ℝ)) *
            ((((n + 1).choose k₁ * (n + 1).choose k₂ * n.choose k₃ : ℕ) : ℝ) /
               (((3 * n + 2).choose ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) : ℕ) : ℝ))) *
           bernsteinEval (3 * n + 2) ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) u *
           bernsteinEval (3 * n + 2) ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) v *
           bernsteinEval (3 * n + 2) ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) w) =
      ∑ i₁ : Fin (n + 1), ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
      ∑ i₂ : Fin (n + 2), ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 2),
      ∑ i₃ : Fin (n + 2), ∑ j₃ : Fin (n + 2), ∑ k₃ : Fin (n + 1),
      ∑ p : Fin (3 * n + 3), ∑ q : Fin (3 * n + 3), ∑ r : Fin (3 * n + 3),
        F i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r :=
    Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
      Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ (hcollapse i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃).symm
  rw [hLHS_collapse]
  exact sum12_perm n F

/-- **Theorem 4**: Sufficient condition for the regularity of a
degree-`(n + 1)` trivariate Bézier volume. If all Bézier coefficients
`jacobianBezierCoeff n P p q r` of the Jacobian determinant are strictly positive, then
`jacobianDet (evalBezierVol (n + 1) P) u v w > 0` for all `(u, v, w) ∈ [0, 1]^3`. -/
theorem jacobianDet_evalBezierVol_pos_of_coeff_pos (n : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (hpos : ∀ p q r : Fin (3 * n + 3), 0 < jacobianBezierCoeff n P p q r)
    {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < jacobianDet (evalBezierVol (n + 1) P) u v w := by
  rw [jacobianDet_evalBezierVol_eq_evalVol]
  exact evalVol_pos_of_forall_pos hpos ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ ⟨hw0, hw1⟩

/-- **Theorem 4 (Coons-volume specialization)**: For a Bézier-form Coons
volume with degree-`(n + 1, n + 1)` boundary faces and degree-`(n + 1)` Bézier blending
coefficients `α`, if all Jacobian Bernstein coefficients
`jacobianBezierCoeff n (coonsBezierControl (n + 1) P α) p q r` are strictly positive, then
`jacobianDet (coonsMap B (bezierBoundarySurfaces (n + 1) P)) u v w > 0` for all
`(u, v, w) ∈ [0, 1]^3`. -/
theorem coonsMap_bezier_jacobianDet_pos_of_coeff_pos (n : ℕ) (B : BlendingPair)
    (α : Fin (n + 2) → ℝ)
    (hF1 : ∀ t, B.F₁ t = ∑ i : Fin (n + 2), α i * bernsteinEval (n + 1) i t)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (hpos : ∀ p q r : Fin (3 * n + 3),
      0 < jacobianBezierCoeff n (coonsBezierControl (n + 1) P α) p q r)
    {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < jacobianDet (coonsMap B (bezierBoundarySurfaces (n + 1) P)) u v w := by
  have hfun : coonsMap B (bezierBoundarySurfaces (n + 1) P) =
      evalBezierVol (n + 1) (coonsBezierControl (n + 1) P α) := by
    funext x y z
    exact coonsMap_bezier_eq_evalBezierVol (n + 1) B α hF1 P x y z
  rw [hfun]
  exact jacobianDet_evalBezierVol_pos_of_coeff_pos n (coonsBezierControl (n + 1) P α)
    hpos hu0 hu1 hv0 hv1 hw0 hw1

private lemma unitCube_jacobianBezierCoeff_eq_one (p q r : Fin 3) :
    jacobianBezierCoeff 0 (fun i j k : Fin 2 ↦ mkVec3 (i : ℝ) (j : ℝ) (k : ℝ)) p q r = 1 := by
  let P : Fin 2 → Fin 2 → Fin 2 → Vec3 := fun i j k ↦ mkVec3 (i : ℝ) (j : ℝ) (k : ℝ)
  have hD : ∀ (i₁ : Fin 1) (j₁ k₁ : Fin 2) (i₂ : Fin 2) (j₂ : Fin 1) (k₂ : Fin 2)
      (i₃ j₃ : Fin 2) (k₃ : Fin 1), detDiff 0 P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ = 1 := by
    intro i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃
    fin_cases i₁; fin_cases j₂; fin_cases k₃
    fin_cases j₁ <;> fin_cases k₁ <;> fin_cases i₂ <;> fin_cases k₂ <;>
      fin_cases i₃ <;> fin_cases j₃ <;>
      norm_num [detDiff, det3_eq, P, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
  have hsum1 : ∀ f : Fin (0 + 1) → ℝ, (∑ i : Fin (0 + 1), f i) = f 0 := fun f ↦ by
    simp
  have h1d : ∀ s : Fin 3,
      (∑ a : Fin 2, ∑ b : Fin 2,
        if (a : ℕ) + (b : ℕ) = (s : ℕ) then
          (((1).choose a * (1).choose b : ℕ) : ℝ) / (((2).choose s : ℕ) : ℝ)
        else 0) = 1 := fun s ↦ by
    fin_cases s <;> norm_num [Fin.sum_univ_two, Nat.choose]
  have hsplit : jacobianBezierCoeff 0 P p q r =
      (∑ i₂ : Fin 2, ∑ i₃ : Fin 2,
        if (i₂ : ℕ) + (i₃ : ℕ) = (p : ℕ) then
          (((1).choose i₂ * (1).choose i₃ : ℕ) : ℝ) / (((2).choose p : ℕ) : ℝ)
        else 0) *
      ((∑ j₁ : Fin 2, ∑ j₃ : Fin 2,
        if (j₁ : ℕ) + (j₃ : ℕ) = (q : ℕ) then
          (((1).choose j₁ * (1).choose j₃ : ℕ) : ℝ) / (((2).choose q : ℕ) : ℝ)
        else 0) *
       (∑ k₁ : Fin 2, ∑ k₂ : Fin 2,
        if (k₁ : ℕ) + (k₂ : ℕ) = (r : ℕ) then
          (((1).choose k₁ * (1).choose k₂ : ℕ) : ℝ) / (((2).choose r : ℕ) : ℝ)
        else 0)) := by
    simp_rw [jacobianBezierCoeff, hsum1]
    simp only [coeffTerm, hD, Fin.val_zero, zero_add, Nat.choose_zero_right, one_mul, mul_one,
      Nat.add_zero]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦
      Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    split_ifs with h1 h2 h2 <;> simp_all; ring
  rw [hsplit, h1d p, h1d q, h1d r, one_mul, one_mul]

/-- Counterexample witnessing the denominator index typo in Eq. (44) of `arXiv:2512.21656v1`:
for the identity unit cube (`n = 1`, `P_{ijk} = (i, j, k)`), `jacobianBezierCoeff 0 P 1 1 1 = 1`,
whereas the printed denominator `C(2, i₁+j₁+k₁) C(2, i₂+j₂+k₂) C(2, i₃+j₃+k₃)` evaluates to
`13/4 ≠ 1` at `(p, q, r) = (1, 1, 1)`. -/
theorem eq31_denominator_typo_counterexample :
    let P : Fin 2 → Fin 2 → Fin 2 → Vec3 :=
      fun i j k ↦ mkVec3 (i : ℝ) (j : ℝ) (k : ℝ)
    let printedJpqr (p q r : Fin 3) : ℝ :=
      ∑ i₁ : Fin 1, ∑ i₂ : Fin 2, ∑ i₃ : Fin 2,
      ∑ j₁ : Fin 2, ∑ j₂ : Fin 1, ∑ j₃ : Fin 2,
      ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 1,
        if (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (p : ℕ) ∧
           (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = (q : ℕ) ∧
           (k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ) = (r : ℕ)
        then
          detDiff 0 P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
            (((Nat.choose 0 i₁ * Nat.choose 1 i₂ * Nat.choose 1 i₃ *
               Nat.choose 1 j₁ * Nat.choose 0 j₂ * Nat.choose 1 j₃ *
               Nat.choose 1 k₁ * Nat.choose 1 k₂ * Nat.choose 0 k₃ : ℕ) : ℝ) /
              ((Nat.choose 2 ((i₁ : ℕ) + (j₁ : ℕ) + (k₁ : ℕ)) *
                Nat.choose 2 ((i₂ : ℕ) + (j₂ : ℕ) + (k₂ : ℕ)) *
                Nat.choose 2 ((i₃ : ℕ) + (j₃ : ℕ) + (k₃ : ℕ)) : ℕ) : ℝ))
        else 0
    jacobianBezierCoeff 0 P 1 1 1 = 1 ∧ printedJpqr 1 1 1 ≠ 1 := by
  intro P printedJpqr
  have hD : ∀ (i₁ : Fin 1) (j₁ k₁ : Fin 2) (i₂ : Fin 2) (j₂ : Fin 1) (k₂ : Fin 2)
      (i₃ j₃ : Fin 2) (k₃ : Fin 1), detDiff 0 P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ = 1 := by
    intro i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃
    fin_cases i₁; fin_cases j₂; fin_cases k₃
    fin_cases j₁ <;> fin_cases k₁ <;> fin_cases i₂ <;> fin_cases k₂ <;>
      fin_cases i₃ <;> fin_cases j₃ <;>
      norm_num [detDiff, det3_eq, P, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
  refine ⟨unitCube_jacobianBezierCoeff_eq_one 1 1 1, ?_⟩
  have hv : printedJpqr 1 1 1 = 13 / 4 := by
    dsimp only [printedJpqr]
    simp only [hD, one_mul, Fin.sum_univ_one]
    have hsum2 : ∀ g : Fin 2 → Fin 2 → ℝ, (∑ a : Fin 2, ∑ b : Fin 2, g a b) =
        g 0 0 + g 0 1 + g 1 0 + g 1 1 := fun g ↦ by
      simp [Fin.sum_univ_two, add_assoc]
    simp_rw [hsum2]
    simp only [Fin.val_zero, Fin.val_one]
    norm_num
  rw [hv]; norm_num

/-- Bézier coefficients of the Jacobian determinant on the `(i, j, k)`-th uniform subdivision
sub-block `[i/σ, (i+1)/σ] × [j/σ, (j+1)/σ] × [k/σ, (k+1)/σ]` obtained by trivariate blossoming. -/
noncomputable def subdivJacobianCoeff (n σ : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (i j k : Fin σ) (p q r : Fin (3 * n + 3)) : ℝ :=
  subdivideVolControl (3 * n + 2) (3 * n + 2) (3 * n + 2) (jacobianBezierCoeff n P)
    ((i : ℝ) / (σ : ℝ)) (((i : ℝ) + 1) / (σ : ℝ))
    ((j : ℝ) / (σ : ℝ)) (((j : ℝ) + 1) / (σ : ℝ))
    ((k : ℝ) / (σ : ℝ)) (((k : ℝ) + 1) / (σ : ℝ)) p q r

/-- Definitional formula for `subdivJacobianCoeff`. -/
theorem subdivJacobianCoeff_def (n σ : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (i j k : Fin σ) (p q r : Fin (3 * n + 3)) :
    subdivJacobianCoeff n σ P i j k p q r =
      subdivideVolControl (3 * n + 2) (3 * n + 2) (3 * n + 2) (jacobianBezierCoeff n P)
        ((i : ℝ) / (σ : ℝ)) (((i : ℝ) + 1) / (σ : ℝ))
        ((j : ℝ) / (σ : ℝ)) (((j : ℝ) + 1) / (σ : ℝ))
        ((k : ℝ) / (σ : ℝ)) (((k : ℝ) + 1) / (σ : ℝ)) p q r := by rfl

/-- Exact reproduction of the Jacobian determinant on each uniform sub-block `[i/σ, (i+1)/σ] × ...`
by the subdivided Bézier control net `subdivJacobianCoeff`. -/
theorem evalVol_subdivJacobianCoeff (n σ : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (i j k : Fin σ) (s₁ s₂ s₃ : ℝ) :
    evalVol (3 * n + 2) (3 * n + 2) (3 * n + 2) (subdivJacobianCoeff n σ P i j k) s₁ s₂ s₃ =
      jacobianDet (evalBezierVol (n + 1) P)
        ((1 - s₁) * ((i : ℝ) / (σ : ℝ)) + s₁ * (((i : ℝ) + 1) / (σ : ℝ)))
        ((1 - s₂) * ((j : ℝ) / (σ : ℝ)) + s₂ * (((j : ℝ) + 1) / (σ : ℝ)))
        ((1 - s₃) * ((k : ℝ) / (σ : ℝ)) + s₃ * (((k : ℝ) + 1) / (σ : ℝ))) := by
  have hnet : subdivJacobianCoeff n σ P i j k =
      subdivideVolControl (3 * n + 2) (3 * n + 2) (3 * n + 2) (jacobianBezierCoeff n P)
        ((i : ℝ) / (σ : ℝ)) (((i : ℝ) + 1) / (σ : ℝ))
        ((j : ℝ) / (σ : ℝ)) (((j : ℝ) + 1) / (σ : ℝ))
        ((k : ℝ) / (σ : ℝ)) (((k : ℝ) + 1) / (σ : ℝ)) := by
    funext p q r; exact subdivJacobianCoeff_def n σ P i j k p q r
  rw [hnet, evalVol_subdivideVolControl, ← jacobianDet_evalBezierVol_eq_evalVol]

/-- **Theorem 5**: Necessary condition for regularity via uniform subdivision
and blossoming. If a degree-`(n + 1, n + 1, n + 1)` Bézier volume mapping is regular everywhere on
`[0, 1]^3` (`jacobianDet > 0`), then there exists `σ₀ ≥ 1` such that for every uniform subdivision
level `σ ≥ σ₀`, all Bézier coefficients `subdivJacobianCoeff n σ P i j k p q r` of the Jacobian
determinant on every sub-block `i, j, k : Fin σ` are strictly positive (and in particular share
the same sign). -/
theorem exists_subdivJacobianCoeff_pos_of_regular (n : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (hreg : ∀ u v w : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      0 < jacobianDet (evalBezierVol (n + 1) P) u v w) :
    ∃ σ₀ : ℕ, 0 < σ₀ ∧ ∀ (σ : ℕ), σ₀ ≤ σ →
      ∀ (i j k : Fin σ) (p q r : Fin (3 * n + 3)),
        0 < subdivJacobianCoeff n σ P i j k p q r := by
  have hpos : ∀ u v w : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      0 < evalVol (3 * n + 2) (3 * n + 2) (3 * n + 2) (jacobianBezierCoeff n P) u v w := by
    intro u v w hu0 hu1 hv0 hv1 hw0 hw1
    rw [← jacobianDet_evalBezierVol_eq_evalVol]
    exact hreg u v w hu0 hu1 hv0 hv1 hw0 hw1
  exact exists_subdivideVolControl_pos_of_pos (by omega) (by omega) (by omega) hpos

/-- **Theorem 5 (Coons-volume specialization)**: If a Bézier-form Coons
volume `coonsMap B (bezierBoundarySurfaces (n + 1) P)` with Bézier blending function
`F₁(t) = ∑ α_i B_i^{n+1}(t)` is regular everywhere on `[0, 1]^3`, then for all sufficiently
large uniform subdivision levels `σ`, all subdivided Jacobian Bézier coefficients on every
sub-block are strictly positive (and hence share the same sign). -/
theorem exists_coonsMap_bezier_subdivJacobianCoeff_pos_of_regular (n : ℕ) (B : BlendingPair)
    (α : Fin (n + 2) → ℝ)
    (hF1 : ∀ t, B.F₁ t = ∑ i : Fin (n + 2), α i * bernsteinEval (n + 1) i t)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3)
    (hreg : ∀ u v w : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      0 < jacobianDet (coonsMap B (bezierBoundarySurfaces (n + 1) P)) u v w) :
    ∃ σ₀ : ℕ, 0 < σ₀ ∧ ∀ (σ : ℕ), σ₀ ≤ σ →
      ∀ (i j k : Fin σ) (p q r : Fin (3 * n + 3)),
        0 < subdivJacobianCoeff n σ (coonsBezierControl (n + 1) P α) i j k p q r := by
  have hfun : coonsMap B (bezierBoundarySurfaces (n + 1) P) =
      evalBezierVol (n + 1) (coonsBezierControl (n + 1) P α) := by
    funext x y z
    exact coonsMap_bezier_eq_evalBezierVol (n + 1) B α hF1 P x y z
  rw [hfun] at hreg
  exact exists_subdivJacobianCoeff_pos_of_regular n (coonsBezierControl (n + 1) P α) hreg

/-- Intended-domain joint non-vacuity witness: the unit cube trivariate Bézier volume of degree
`(1, 1, 1)` (with `P_{ijk} = (i, j, k)`) has every Jacobian Bézier coefficient equal to `1 > 0`,
is regular on `[0, 1]^3` by Theorem 4, and has strictly positive subdivided Jacobian coefficients
at every subdivision level `σ ≥ 1` (witnessing Theorem 5). -/
theorem unitCube_bezier_regular_witness :
    let P : Fin 2 → Fin 2 → Fin 2 → Vec3 := fun i j k ↦ mkVec3 (i : ℝ) (j : ℝ) (k : ℝ)
    (∀ p q r : Fin 3, 0 < jacobianBezierCoeff 0 P p q r) ∧
    (∀ u v w : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      0 < jacobianDet (evalBezierVol 1 P) u v w) ∧
    (∃ σ₀ : ℕ, 0 < σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ (i j k : Fin σ) (p q r : Fin 3),
      0 < subdivJacobianCoeff 0 σ P i j k p q r) := by
  intro P
  have hcoeff : ∀ p q r : Fin 3, 0 < jacobianBezierCoeff 0 P p q r := fun p q r ↦ by
    rw [unitCube_jacobianBezierCoeff_eq_one p q r]
    exact zero_lt_one
  have hreg : ∀ u v w : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      0 < jacobianDet (evalBezierVol 1 P) u v w :=
    fun _ _ _ hu0 hu1 hv0 hv1 hw0 hw1 ↦
      jacobianDet_evalBezierVol_pos_of_coeff_pos 0 P hcoeff hu0 hu1 hv0 hv1 hw0 hw1
  exact ⟨hcoeff, hreg, exists_subdivJacobianCoeff_pos_of_regular 0 P hreg⟩

/-! ### Mixed-Degree `(n₁ + 1, n₂ + 1, n₃ + 1)` Bézier Jacobian Coefficients and Regularity -/

/-- Mixed-degree directional-difference determinant for a degree-`(n₁ + 1, n₂ + 1, n₃ + 1)`
Bézier control net `P`. -/
def detDiffMixed (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3)
    (i₁ : Fin (n₁ + 1)) (j₁ : Fin (n₂ + 2)) (k₁ : Fin (n₃ + 2))
    (i₂ : Fin (n₁ + 2)) (j₂ : Fin (n₂ + 1)) (k₂ : Fin (n₃ + 2))
    (i₃ : Fin (n₁ + 2)) (j₃ : Fin (n₂ + 2)) (k₃ : Fin (n₃ + 1)) : ℝ :=
  (((n₁ + 1 : ℕ) : ℝ) * ((n₂ + 1 : ℕ) : ℝ) * ((n₃ + 1 : ℕ) : ℝ)) *
    det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
         (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
         (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc)

/-- Definitional formula for `detDiffMixed`. -/
theorem detDiffMixed_def (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3)
    (i₁ : Fin (n₁ + 1)) (j₁ : Fin (n₂ + 2)) (k₁ : Fin (n₃ + 2))
    (i₂ : Fin (n₁ + 2)) (j₂ : Fin (n₂ + 1)) (k₂ : Fin (n₃ + 2))
    (i₃ : Fin (n₁ + 2)) (j₃ : Fin (n₂ + 2)) (k₃ : Fin (n₃ + 1)) :
    detDiffMixed n₁ n₂ n₃ P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ =
      (((n₁ + 1 : ℕ) : ℝ) * ((n₂ + 1 : ℕ) : ℝ) * ((n₃ + 1 : ℕ) : ℝ)) *
        det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
             (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
             (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc) := by
  unfold detDiffMixed; rfl

private noncomputable def coeffTermMixed (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3)
    (p : Fin (3 * n₁ + 3)) (q : Fin (3 * n₂ + 3)) (r : Fin (3 * n₃ + 3))
    (i₁ : Fin (n₁ + 1)) (i₂ i₃ : Fin (n₁ + 2))
    (j₁ : Fin (n₂ + 2)) (j₂ : Fin (n₂ + 1)) (j₃ : Fin (n₂ + 2))
    (k₁ k₂ : Fin (n₃ + 2)) (k₃ : Fin (n₃ + 1)) : ℝ :=
  if (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (p : ℕ) ∧
     (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = (q : ℕ) ∧
     (k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ) = (r : ℕ)
  then
    detDiffMixed n₁ n₂ n₃ P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
      ((((n₁.choose i₁ * (n₁ + 1).choose i₂ * (n₁ + 1).choose i₃ : ℕ) : ℝ) /
          (((3 * n₁ + 2).choose p : ℕ) : ℝ)) *
       ((((n₂ + 1).choose j₁ * n₂.choose j₂ * (n₂ + 1).choose j₃ : ℕ) : ℝ) /
          (((3 * n₂ + 2).choose q : ℕ) : ℝ)) *
       ((((n₃ + 1).choose k₁ * (n₃ + 1).choose k₂ * n₃.choose k₃ : ℕ) : ℝ) /
          (((3 * n₃ + 2).choose r : ℕ) : ℝ)))
  else 0

/-- Explicit Bernstein–Bézier coefficient `J_{pqr}` (degree `(3n₁+2, 3n₂+2, 3n₃+2)`) of the
Jacobian determinant of a mixed-degree `(n₁ + 1, n₂ + 1, n₃ + 1)` Bézier volume. -/
noncomputable def jacobianBezierCoeffMixed (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3)
    (p : Fin (3 * n₁ + 3)) (q : Fin (3 * n₂ + 3)) (r : Fin (3 * n₃ + 3)) : ℝ :=
  ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₁ + 2), ∑ i₃ : Fin (n₁ + 2),
  ∑ j₁ : Fin (n₂ + 2), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₂ + 2),
  ∑ k₁ : Fin (n₃ + 2), ∑ k₂ : Fin (n₃ + 2), ∑ k₃ : Fin (n₃ + 1),
    coeffTermMixed n₁ n₂ n₃ P p q r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃

/-- Definitional formula for `jacobianBezierCoeffMixed`. -/
theorem jacobianBezierCoeffMixed_def (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3)
    (p : Fin (3 * n₁ + 3)) (q : Fin (3 * n₂ + 3)) (r : Fin (3 * n₃ + 3)) :
    jacobianBezierCoeffMixed n₁ n₂ n₃ P p q r =
      ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₁ + 2), ∑ i₃ : Fin (n₁ + 2),
      ∑ j₁ : Fin (n₂ + 2), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₂ + 2),
      ∑ k₁ : Fin (n₃ + 2), ∑ k₂ : Fin (n₃ + 2), ∑ k₃ : Fin (n₃ + 1),
        (if (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (p : ℕ) ∧
            (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = (q : ℕ) ∧
            (k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ) = (r : ℕ)
         then
           detDiffMixed n₁ n₂ n₃ P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
             ((((n₁.choose i₁ * (n₁ + 1).choose i₂ * (n₁ + 1).choose i₃ : ℕ) : ℝ) /
                 (((3 * n₁ + 2).choose p : ℕ) : ℝ)) *
              ((((n₂ + 1).choose j₁ * n₂.choose j₂ * (n₂ + 1).choose j₃ : ℕ) : ℝ) /
                 (((3 * n₂ + 2).choose q : ℕ) : ℝ)) *
              ((((n₃ + 1).choose k₁ * (n₃ + 1).choose k₂ * n₃.choose k₃ : ℕ) : ℝ) /
                 (((3 * n₃ + 2).choose r : ℕ) : ℝ)))
         else 0) := by rfl

private lemma sum12_permMixed (n₁ n₂ n₃ : ℕ)
    (Φ : Fin (n₁ + 1) → Fin (n₂ + 2) → Fin (n₃ + 2) →
         Fin (n₁ + 2) → Fin (n₂ + 1) → Fin (n₃ + 2) →
         Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 1) →
         Fin (3 * n₁ + 3) → Fin (3 * n₂ + 3) → Fin (3 * n₃ + 3) → ℝ) :
    (∑ i₁, ∑ j₁, ∑ k₁, ∑ i₂, ∑ j₂, ∑ k₂, ∑ i₃, ∑ j₃, ∑ k₃, ∑ p, ∑ q, ∑ r,
      Φ i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r) =
    (∑ p, ∑ q, ∑ r, ∑ i₁, ∑ i₂, ∑ i₃, ∑ j₁, ∑ j₂, ∑ j₃, ∑ k₁, ∑ k₂, ∑ k₃,
      Φ i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r) := by
  let I₁ := (Fin (n₁ + 1) × Fin (n₂ + 2)) × Fin (n₃ + 2)
  let I₂ := (Fin (n₁ + 2) × Fin (n₂ + 1)) × Fin (n₃ + 2)
  let I₃ := (Fin (n₁ + 2) × Fin (n₂ + 2)) × Fin (n₃ + 1)
  let I := (I₁ × I₂) × I₃
  let K₁ := (Fin (n₁ + 1) × Fin (n₁ + 2)) × Fin (n₁ + 2)
  let K₂ := (Fin (n₂ + 2) × Fin (n₂ + 1)) × Fin (n₂ + 2)
  let K₃ := (Fin (n₃ + 2) × Fin (n₃ + 2)) × Fin (n₃ + 1)
  let K := (K₁ × K₂) × K₃
  let J := (Fin (3 * n₁ + 3) × Fin (3 * n₂ + 3)) × Fin (3 * n₃ + 3)
  let G : I → J → ℝ := fun x y ↦
    Φ x.1.1.1.1 x.1.1.1.2 x.1.1.2
      x.1.2.1.1 x.1.2.1.2 x.1.2.2
      x.2.1.1 x.2.1.2 x.2.2
      y.1.1 y.1.2 y.2
  have hL : (∑ x : I, ∑ y : J, G x y) =
      ∑ i₁, ∑ j₁, ∑ k₁, ∑ i₂, ∑ j₂, ∑ k₂, ∑ i₃, ∑ j₃, ∑ k₃, ∑ p, ∑ q, ∑ r,
        Φ i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r := by
    rw [sum_prod3 (α := I₁) (β := I₂) (γ := I₃) (g := fun x : I ↦ ∑ y : J, G x y)]
    rw [sum_prod3 (α := Fin (n₁ + 1)) (β := Fin (n₂ + 2)) (γ := Fin (n₃ + 2))
      (g := fun a : I₁ ↦ ∑ b : I₂, ∑ c : I₃, ∑ y : J, G ((a, b), c) y)]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
      Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [sum_prod3 (α := Fin (n₁ + 2)) (β := Fin (n₂ + 1)) (γ := Fin (n₃ + 2))
      (g := fun b : I₂ ↦ ∑ c : I₃, ∑ y : J, G ((((i₁, j₁), k₁), b), c) y)]
    refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [sum_prod3 (α := Fin (n₁ + 2)) (β := Fin (n₂ + 2)) (γ := Fin (n₃ + 1))
      (g := fun c : I₃ ↦ ∑ y : J, G ((((i₁, j₁), k₁), ((i₂, j₂), k₂)), c) y)]
    refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ ?_
    exact sum_prod3 (α := Fin (3 * n₁ + 3)) (β := Fin (3 * n₂ + 3)) (γ := Fin (3 * n₃ + 3))
      (fun y : J ↦ G ((((i₁, j₁), k₁), ((i₂, j₂), k₂)), ((i₃, j₃), k₃)) y)
  have hR : (∑ y : J, ∑ x : I, G x y) =
      ∑ p, ∑ q, ∑ r, ∑ i₁, ∑ i₂, ∑ i₃, ∑ j₁, ∑ j₂, ∑ j₃, ∑ k₁, ∑ k₂, ∑ k₃,
        Φ i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r := by
    let e : K ≃ I :=
      { toFun := fun z ↦
          ((((z.1.1.1.1, z.1.2.1.1), z.2.1.1),
            ((z.1.1.1.2, z.1.2.1.2), z.2.1.2)),
           ((z.1.1.2, z.1.2.2), z.2.2))
        invFun := fun x ↦
          ((((x.1.1.1.1, x.1.2.1.1), x.2.1.1),
            ((x.1.1.1.2, x.1.2.1.2), x.2.1.2)),
           ((x.1.1.2, x.1.2.2), x.2.2))
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
    rw [sum_prod3 (α := Fin (3 * n₁ + 3)) (β := Fin (3 * n₂ + 3)) (γ := Fin (3 * n₃ + 3))
      (g := fun y : J ↦ ∑ x : I, G x y)]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Fintype.sum_equiv e (fun z ↦ G (e z) ((p, q), r)) (fun x ↦ G x ((p, q), r))
      fun _ ↦ rfl]
    rw [sum_prod3 (α := K₁) (β := K₂) (γ := K₃) (g := fun z : K ↦ G (e z) ((p, q), r))]
    rw [sum_prod3 (α := Fin (n₁ + 1)) (β := Fin (n₁ + 2)) (γ := Fin (n₁ + 2))
      (g := fun a : K₁ ↦ ∑ b : K₂, ∑ c : K₃, G (e ((a, b), c)) ((p, q), r))]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [sum_prod3 (α := Fin (n₂ + 2)) (β := Fin (n₂ + 1)) (γ := Fin (n₂ + 2))
      (g := fun b : K₂ ↦ ∑ c : K₃, G (e ((((i₁, i₂), i₃), b), c)) ((p, q), r))]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ ?_
    exact sum_prod3 (α := Fin (n₃ + 2)) (β := Fin (n₃ + 2)) (γ := Fin (n₃ + 1))
      (fun c : K₃ ↦ G (e ((((i₁, i₂), i₃), ((j₁, j₂), j₃)), c)) ((p, q), r))
  rw [← hL, ← hR, Finset.sum_comm]

private lemma coeffTermMixed_eq_of_eq (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3)
    (p : Fin (3 * n₁ + 3)) (q : Fin (3 * n₂ + 3)) (r : Fin (3 * n₃ + 3))
    (i₁ : Fin (n₁ + 1)) (i₂ i₃ : Fin (n₁ + 2))
    (j₁ : Fin (n₂ + 2)) (j₂ : Fin (n₂ + 1)) (j₃ : Fin (n₂ + 2))
    (k₁ k₂ : Fin (n₃ + 2)) (k₃ : Fin (n₃ + 1))
    (hp : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (p : ℕ))
    (hq : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = (q : ℕ))
    (hr : (k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ) = (r : ℕ)) :
    coeffTermMixed n₁ n₂ n₃ P p q r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ =
      detDiffMixed n₁ n₂ n₃ P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
        ((((n₁.choose i₁ * (n₁ + 1).choose i₂ * (n₁ + 1).choose i₃ : ℕ) : ℝ) /
            (((3 * n₁ + 2).choose p : ℕ) : ℝ)) *
         ((((n₂ + 1).choose j₁ * n₂.choose j₂ * (n₂ + 1).choose j₃ : ℕ) : ℝ) /
            (((3 * n₂ + 2).choose q : ℕ) : ℝ)) *
         ((((n₃ + 1).choose k₁ * (n₃ + 1).choose k₂ * n₃.choose k₃ : ℕ) : ℝ) /
            (((3 * n₃ + 2).choose r : ℕ) : ℝ))) := by
  unfold coeffTermMixed
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, hq, hr⟩)

private lemma coeffTermMixed_eq_zero (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3)
    (p : Fin (3 * n₁ + 3)) (q : Fin (3 * n₂ + 3)) (r : Fin (3 * n₃ + 3))
    (i₁ : Fin (n₁ + 1)) (i₂ i₃ : Fin (n₁ + 2))
    (j₁ : Fin (n₂ + 2)) (j₂ : Fin (n₂ + 1)) (j₃ : Fin (n₂ + 2))
    (k₁ k₂ : Fin (n₃ + 2)) (k₃ : Fin (n₃ + 1))
    (hne : ¬((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (p : ℕ) ∧
      (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = (q : ℕ) ∧
      (k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ) = (r : ℕ))) :
    coeffTermMixed n₁ n₂ n₃ P p q r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ = 0 := by
  unfold coeffTermMixed
  exact ite_eq_right_of_eq_false _ _ (eq_false hne)

private lemma collapseMixed (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3) (u v w : ℝ)
    (i₁ : Fin (n₁ + 1)) (j₁ : Fin (n₂ + 2)) (k₁ : Fin (n₃ + 2))
    (i₂ : Fin (n₁ + 2)) (j₂ : Fin (n₂ + 1)) (k₂ : Fin (n₃ + 2))
    (i₃ : Fin (n₁ + 2)) (j₃ : Fin (n₂ + 2)) (k₃ : Fin (n₃ + 1)) :
    (∑ p : Fin (3 * n₁ + 3), ∑ q : Fin (3 * n₂ + 3), ∑ r : Fin (3 * n₃ + 3),
      coeffTermMixed n₁ n₂ n₃ P p q r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ *
        bernsteinEval (3 * n₁ + 2) p u * bernsteinEval (3 * n₂ + 2) q v *
        bernsteinEval (3 * n₃ + 2) r w) =
    detDiffMixed n₁ n₂ n₃ P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
      ((((n₁.choose i₁ * (n₁ + 1).choose i₂ * (n₁ + 1).choose i₃ : ℕ) : ℝ) /
          (((3 * n₁ + 2).choose ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) : ℕ) : ℝ)) *
       ((((n₂ + 1).choose j₁ * n₂.choose j₂ * (n₂ + 1).choose j₃ : ℕ) : ℝ) /
          (((3 * n₂ + 2).choose ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) : ℕ) : ℝ)) *
       ((((n₃ + 1).choose k₁ * (n₃ + 1).choose k₂ * n₃.choose k₃ : ℕ) : ℝ) /
          (((3 * n₃ + 2).choose ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) : ℕ) : ℝ))) *
      bernsteinEval (3 * n₁ + 2) ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) u *
      bernsteinEval (3 * n₂ + 2) ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) v *
      bernsteinEval (3 * n₃ + 2) ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) w := by
  let p₀ : Fin (3 * n₁ + 3) := ⟨(i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ), by omega⟩
  let q₀ : Fin (3 * n₂ + 3) := ⟨(j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ), by omega⟩
  let r₀ : Fin (3 * n₃ + 3) := ⟨(k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ), by omega⟩
  rw [Finset.sum_eq_single p₀]
  · rw [Finset.sum_eq_single q₀]
    · rw [Finset.sum_eq_single r₀]
      · exact (congrArg (fun x ↦ x * _ * _ * _)
          (coeffTermMixed_eq_of_eq n₁ n₂ n₃ P p₀ q₀ r₀ i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ rfl rfl rfl))
      · intro r _ hr
        rw [coeffTermMixed_eq_zero n₁ n₂ n₃ P p₀ q₀ r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃
          fun h ↦ hr (Fin.ext h.2.2.symm), zero_mul, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q _ hq
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [coeffTermMixed_eq_zero n₁ n₂ n₃ P p₀ q r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃
        fun h ↦ hq (Fin.ext h.2.1.symm), zero_mul, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    rw [coeffTermMixed_eq_zero n₁ n₂ n₃ P p q r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃
      fun h ↦ hp (Fin.ext h.1.symm), zero_mul, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact Bernstein–Bézier representation of the Jacobian determinant of a mixed-degree
`(n₁ + 1, n₂ + 1, n₃ + 1)` trivariate Bézier volume. -/
theorem jacobianDet_evalBezierVolMixed_eq_evalVol (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3) (u v w : ℝ) :
    jacobianDet (evalBezierVolMixed (n₁ + 1) (n₂ + 1) (n₃ + 1) P) u v w =
      evalVol (3 * n₁ + 2) (3 * n₂ + 2) (3 * n₃ + 2)
        (jacobianBezierCoeffMixed n₁ n₂ n₃ P) u v w := by
  rw [jacobianDet_def,
    (hasDerivAt_evalBezierVolMixed_u n₁ (n₂ + 1) (n₃ + 1) P u v w).deriv,
    (hasDerivAt_evalBezierVolMixed_v (n₁ + 1) n₂ (n₃ + 1) P u v w).deriv,
    (hasDerivAt_evalBezierVolMixed_w (n₁ + 1) (n₂ + 1) n₃ P u v w).deriv]
  simp_rw [det3_sum_left, det3_sum_mid, det3_sum_right, det3_smul_left, det3_smul_mid,
    det3_smul_right]
  have hterm : ∀ (i₁ : Fin (n₁ + 1)) (j₁ : Fin (n₂ + 2)) (k₁ : Fin (n₃ + 2))
      (i₂ : Fin (n₁ + 2)) (j₂ : Fin (n₂ + 1)) (k₂ : Fin (n₃ + 2))
      (i₃ : Fin (n₁ + 2)) (j₃ : Fin (n₂ + 2)) (k₃ : Fin (n₃ + 1)),
      bernsteinEval n₁ i₁ u * bernsteinEval (n₂ + 1) j₁ v * bernsteinEval (n₃ + 1) k₁ w *
        ((n₁ + 1 : ℕ) : ℝ) *
      (bernsteinEval (n₁ + 1) i₂ u * bernsteinEval n₂ j₂ v * bernsteinEval (n₃ + 1) k₂ w *
        ((n₂ + 1 : ℕ) : ℝ) *
      (bernsteinEval (n₁ + 1) i₃ u * bernsteinEval (n₂ + 1) j₃ v * bernsteinEval n₃ k₃ w *
        ((n₃ + 1 : ℕ) : ℝ) *
        det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
             (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
             (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc))) =
      detDiffMixed n₁ n₂ n₃ P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ *
        ((((n₁.choose i₁ * (n₁ + 1).choose i₂ * (n₁ + 1).choose i₃ : ℕ) : ℝ) /
            (((3 * n₁ + 2).choose ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) : ℕ) : ℝ)) *
         ((((n₂ + 1).choose j₁ * n₂.choose j₂ * (n₂ + 1).choose j₃ : ℕ) : ℝ) /
            (((3 * n₂ + 2).choose ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) : ℕ) : ℝ)) *
         ((((n₃ + 1).choose k₁ * (n₃ + 1).choose k₂ * n₃.choose k₃ : ℕ) : ℝ) /
            (((3 * n₃ + 2).choose ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) : ℕ) : ℝ))) *
        bernsteinEval (3 * n₁ + 2) ((i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ)) u *
        bernsteinEval (3 * n₂ + 2) ((j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) v *
        bernsteinEval (3 * n₃ + 2) ((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) w := by
    intro i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃
    have hu := bernsteinEval_mul_three n₁ (n₁ + 1) (n₁ + 1) i₁ i₂ i₃
      (Nat.lt_succ_iff.mp i₁.isLt) (Nat.lt_succ_iff.mp i₂.isLt) (Nat.lt_succ_iff.mp i₃.isLt) u
    have hv := bernsteinEval_mul_three (n₂ + 1) n₂ (n₂ + 1) j₁ j₂ j₃
      (Nat.lt_succ_iff.mp j₁.isLt) (Nat.lt_succ_iff.mp j₂.isLt) (Nat.lt_succ_iff.mp j₃.isLt) v
    have hw := bernsteinEval_mul_three (n₃ + 1) (n₃ + 1) n₃ k₁ k₂ k₃
      (Nat.lt_succ_iff.mp k₁.isLt) (Nat.lt_succ_iff.mp k₂.isLt) (Nat.lt_succ_iff.mp k₃.isLt) w
    have hd1 : n₁ + (n₁ + 1) + (n₁ + 1) = 3 * n₁ + 2 := by omega
    have hd2 : (n₂ + 1) + n₂ + (n₂ + 1) = 3 * n₂ + 2 := by omega
    have hd3 : (n₃ + 1) + (n₃ + 1) + n₃ = 3 * n₃ + 2 := by omega
    rw [hd1] at hu; rw [hd2] at hv; rw [hd3] at hw
    rw [detDiffMixed]
    calc
      bernsteinEval n₁ i₁ u * bernsteinEval (n₂ + 1) j₁ v * bernsteinEval (n₃ + 1) k₁ w *
        ((n₁ + 1 : ℕ) : ℝ) *
      (bernsteinEval (n₁ + 1) i₂ u * bernsteinEval n₂ j₂ v * bernsteinEval (n₃ + 1) k₂ w *
        ((n₂ + 1 : ℕ) : ℝ) *
      (bernsteinEval (n₁ + 1) i₃ u * bernsteinEval (n₂ + 1) j₃ v * bernsteinEval n₃ k₃ w *
        ((n₃ + 1 : ℕ) : ℝ) *
        det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
             (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
             (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc)))
          = (((n₁ + 1 : ℕ) : ℝ) * ((n₂ + 1 : ℕ) : ℝ) * ((n₃ + 1 : ℕ) : ℝ) *
              det3 (P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁)
                   (P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂)
                   (P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc)) *
            (bernsteinEval n₁ i₁ u * bernsteinEval (n₁ + 1) i₂ u *
              bernsteinEval (n₁ + 1) i₃ u) *
            (bernsteinEval (n₂ + 1) j₁ v * bernsteinEval n₂ j₂ v *
              bernsteinEval (n₂ + 1) j₃ v) *
            (bernsteinEval (n₃ + 1) k₁ w * bernsteinEval (n₃ + 1) k₂ w *
              bernsteinEval n₃ k₃ w) := by
            ring
      _ = _ := by rw [hu, hv, hw]; ring
  simp_rw [hterm]
  rw [evalVol_def]
  simp_rw [jacobianBezierCoeffMixed]
  have hRHS_mul :
      (∑ i : Fin (3 * n₁ + 3), ∑ j : Fin (3 * n₂ + 3), ∑ k : Fin (3 * n₃ + 3),
        (∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₁ + 2), ∑ i₃ : Fin (n₁ + 2),
         ∑ j₁ : Fin (n₂ + 2), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₂ + 2),
         ∑ k₁ : Fin (n₃ + 2), ∑ k₂ : Fin (n₃ + 2), ∑ k₃ : Fin (n₃ + 1),
           coeffTermMixed n₁ n₂ n₃ P i j k i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃) *
          bernsteinEval (3 * n₁ + 2) i u * bernsteinEval (3 * n₂ + 2) j v *
          bernsteinEval (3 * n₃ + 2) k w) =
      ∑ i : Fin (3 * n₁ + 3), ∑ j : Fin (3 * n₂ + 3), ∑ k : Fin (3 * n₃ + 3),
        ∑ i₁ : Fin (n₁ + 1), ∑ i₂ : Fin (n₁ + 2), ∑ i₃ : Fin (n₁ + 2),
        ∑ j₁ : Fin (n₂ + 2), ∑ j₂ : Fin (n₂ + 1), ∑ j₃ : Fin (n₂ + 2),
        ∑ k₁ : Fin (n₃ + 2), ∑ k₂ : Fin (n₃ + 2), ∑ k₃ : Fin (n₃ + 1),
          coeffTermMixed n₁ n₂ n₃ P i j k i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ *
            bernsteinEval (3 * n₁ + 2) i u * bernsteinEval (3 * n₂ + 2) j v *
            bernsteinEval (3 * n₃ + 2) k w :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ by simp only [Finset.sum_mul]
  rw [hRHS_mul]
  refine Eq.trans ?_ (sum12_permMixed n₁ n₂ n₃
    (fun i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃ p q r ↦
      coeffTermMixed n₁ n₂ n₃ P p q r i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ *
        bernsteinEval (3 * n₁ + 2) p u * bernsteinEval (3 * n₂ + 2) q v *
        bernsteinEval (3 * n₃ + 2) r w))
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
    Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦
    Finset.sum_congr rfl fun k₃ _ ↦
      (collapseMixed n₁ n₂ n₃ P u v w i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃).symm

/-- **Regularity criterion for mixed-degree Bézier volumes**: if all Bézier coefficients
`jacobianBezierCoeffMixed n₁ n₂ n₃ P p q r` of the Jacobian determinant are strictly positive,
then `jacobianDet (evalBezierVolMixed (n₁ + 1) (n₂ + 1) (n₃ + 1) P) u v w > 0` for all
`(u, v, w) ∈ [0, 1]^3`. -/
theorem jacobianDet_evalBezierVolMixed_pos_of_coeff_pos (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3)
    (hpos : ∀ (p : Fin (3 * n₁ + 3)) (q : Fin (3 * n₂ + 3)) (r : Fin (3 * n₃ + 3)),
      0 < jacobianBezierCoeffMixed n₁ n₂ n₃ P p q r)
    {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < jacobianDet (evalBezierVolMixed (n₁ + 1) (n₂ + 1) (n₃ + 1) P) u v w := by
  rw [jacobianDet_evalBezierVolMixed_eq_evalVol]
  exact evalVol_pos_of_forall_pos hpos ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ ⟨hw0, hw1⟩

/-- If every mixed-degree directional-difference determinant `detDiffMixed` is strictly positive,
then every Bernstein–Bézier coefficient `jacobianBezierCoeffMixed` is strictly positive. -/
theorem jacobianBezierCoeffMixed_pos_of_detDiffMixed_pos (n₁ n₂ n₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (n₂ + 2) → Fin (n₃ + 2) → Vec3)
    (hdet : ∀ (i₁ : Fin (n₁ + 1)) (j₁ : Fin (n₂ + 2)) (k₁ : Fin (n₃ + 2))
      (i₂ : Fin (n₁ + 2)) (j₂ : Fin (n₂ + 1)) (k₂ : Fin (n₃ + 2))
      (i₃ : Fin (n₁ + 2)) (j₃ : Fin (n₂ + 2)) (k₃ : Fin (n₃ + 1)),
      0 < detDiffMixed n₁ n₂ n₃ P i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃)
    (p' : Fin (3 * n₁ + 3)) (q' : Fin (3 * n₂ + 3)) (r' : Fin (3 * n₃ + 3)) :
    0 < jacobianBezierCoeffMixed n₁ n₂ n₃ P p' q' r' := by
  have hnonneg : ∀ i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃,
      0 ≤ coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ := by
    intro i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃
    unfold coeffTermMixed
    split_ifs
    · have hd := (hdet i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃).le
      positivity
    · exact le_rfl
  let split3 : ∀ (m : ℕ) (x : Fin (3 * m + 3)),
      Σ' (a : Fin (m + 1)) (b : Fin (m + 2)) (c : Fin (m + 2)),
        (a : ℕ) + (b : ℕ) + (c : ℕ) = (x : ℕ) := by
    intro m x
    have hx := x.isLt
    by_cases h1 : x.val ≤ m
    · exact ⟨⟨x.val, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, by simp⟩
    · by_cases h2 : x.val - m ≤ m + 1
      · exact ⟨⟨m, by omega⟩, ⟨x.val - m, by omega⟩, ⟨0, by omega⟩, by dsimp; omega⟩
      · exact ⟨⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨x.val - m - (m + 1), by omega⟩, by dsimp; omega⟩
  obtain ⟨i₁, i₂, i₃, hi⟩ := split3 n₁ p'
  obtain ⟨j₂, j₁, j₃, hj⟩ := split3 n₂ q'
  obtain ⟨k₃, k₁, k₂, hk⟩ := split3 n₃ r'
  have hj' : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = (q' : ℕ) := by omega
  have hk' : (k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ) = (r' : ℕ) := by omega
  have hterm_pos :
      0 < coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ := by
    rw [coeffTermMixed_eq_of_eq n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ hi hj' hk']
    have hd := hdet i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃
    have hc1 : 0 < n₁.choose i₁ := Nat.choose_pos (by omega)
    have hc2 : 0 < (n₁ + 1).choose i₂ := Nat.choose_pos (by omega)
    have hc3 : 0 < (n₁ + 1).choose i₃ := Nat.choose_pos (by omega)
    have hc4 : 0 < (n₂ + 1).choose j₁ := Nat.choose_pos (by omega)
    have hc5 : 0 < n₂.choose j₂ := Nat.choose_pos (by omega)
    have hc6 : 0 < (n₂ + 1).choose j₃ := Nat.choose_pos (by omega)
    have hc7 : 0 < (n₃ + 1).choose k₁ := Nat.choose_pos (by omega)
    have hc8 : 0 < (n₃ + 1).choose k₂ := Nat.choose_pos (by omega)
    have hc9 : 0 < n₃.choose k₃ := Nat.choose_pos (by omega)
    have hd1 : 0 < (3 * n₁ + 2).choose p' := Nat.choose_pos (by omega)
    have hd2 : 0 < (3 * n₂ + 2).choose q' := Nat.choose_pos (by omega)
    have hd3 : 0 < (3 * n₃ + 2).choose r' := Nat.choose_pos (by omega)
    positivity
  rw [jacobianBezierCoeffMixed]
  have s9 : coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ ≤
      ∑ c₃, coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ c₃ :=
    Finset.single_le_sum (f := fun c₃ ↦
      coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ c₃)
      (fun c₃ _ ↦ hnonneg i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ c₃) (Finset.mem_univ k₃)
  have s8 : (∑ c₃, coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ c₃) ≤
      ∑ c₂, ∑ c₃, coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ c₂ c₃ :=
    Finset.single_le_sum (f := fun c₂ ↦
      ∑ c₃, coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ c₂ c₃)
      (fun c₂ _ ↦ Finset.sum_nonneg fun c₃ _ ↦ hnonneg i₁ i₂ i₃ j₁ j₂ j₃ k₁ c₂ c₃)
      (Finset.mem_univ k₂)
  have s7 : (∑ c₂, ∑ c₃, coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ k₁ c₂ c₃) ≤
      ∑ c₁, ∑ c₂, ∑ c₃, coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ c₁ c₂ c₃ :=
    Finset.single_le_sum (f := fun c₁ ↦
      ∑ c₂, ∑ c₃, coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ c₁ c₂ c₃)
      (fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦
        Finset.sum_nonneg fun c₃ _ ↦ hnonneg i₁ i₂ i₃ j₁ j₂ j₃ c₁ c₂ c₃) (Finset.mem_univ k₁)
  have s6 : (∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ j₃ c₁ c₂ c₃) ≤
      ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ b₃ c₁ c₂ c₃ :=
    Finset.single_le_sum (f := fun b₃ ↦
      ∑ c₁, ∑ c₂, ∑ c₃, coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ b₃ c₁ c₂ c₃)
      (fun b₃ _ ↦ Finset.sum_nonneg fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦
        Finset.sum_nonneg fun c₃ _ ↦ hnonneg i₁ i₂ i₃ j₁ j₂ b₃ c₁ c₂ c₃) (Finset.mem_univ j₃)
  have s5 : (∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ j₂ b₃ c₁ c₂ c₃) ≤
      ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ b₂ b₃ c₁ c₂ c₃ :=
    Finset.single_le_sum (f := fun b₂ ↦
      ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃, coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ b₂ b₃ c₁ c₂ c₃)
      (fun b₂ _ ↦ Finset.sum_nonneg fun b₃ _ ↦ Finset.sum_nonneg fun c₁ _ ↦
        Finset.sum_nonneg fun c₂ _ ↦ Finset.sum_nonneg fun c₃ _ ↦
          hnonneg i₁ i₂ i₃ j₁ b₂ b₃ c₁ c₂ c₃)
      (Finset.mem_univ j₂)
  have s4 : (∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ j₁ b₂ b₃ c₁ c₂ c₃) ≤
      ∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ b₁ b₂ b₃ c₁ c₂ c₃ :=
    Finset.single_le_sum (f := fun b₁ ↦
      ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ b₁ b₂ b₃ c₁ c₂ c₃)
      (fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦ Finset.sum_nonneg fun b₃ _ ↦
        Finset.sum_nonneg fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦ Finset.sum_nonneg fun c₃ _ ↦
          hnonneg i₁ i₂ i₃ b₁ b₂ b₃ c₁ c₂ c₃) (Finset.mem_univ j₁)
  have s3 : (∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ i₃ b₁ b₂ b₃ c₁ c₂ c₃) ≤
      ∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ :=
    Finset.single_le_sum (f := fun a₃ ↦
      ∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃)
      (fun a₃ _ ↦ Finset.sum_nonneg fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦
        Finset.sum_nonneg fun b₃ _ ↦ Finset.sum_nonneg fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦
          Finset.sum_nonneg fun c₃ _ ↦ hnonneg i₁ i₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃) (Finset.mem_univ i₃)
  have s2 : (∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ i₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃) ≤
      ∑ a₂, ∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ :=
    Finset.single_le_sum (f := fun a₂ ↦
      ∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃)
      (fun a₂ _ ↦ Finset.sum_nonneg fun a₃ _ ↦ Finset.sum_nonneg fun b₁ _ ↦
        Finset.sum_nonneg fun b₂ _ ↦ Finset.sum_nonneg fun b₃ _ ↦ Finset.sum_nonneg fun c₁ _ ↦
          Finset.sum_nonneg fun c₂ _ ↦ Finset.sum_nonneg fun c₃ _ ↦
            hnonneg i₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃)
      (Finset.mem_univ i₂)
  have s1 : (∑ a₂, ∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' i₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃) ≤
      ∑ a₁, ∑ a₂, ∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ :=
    Finset.single_le_sum (f := fun a₁ ↦
      ∑ a₂, ∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, ∑ c₁, ∑ c₂, ∑ c₃,
        coeffTermMixed n₁ n₂ n₃ P p' q' r' a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃)
      (fun a₁ _ ↦ Finset.sum_nonneg fun a₂ _ ↦ Finset.sum_nonneg fun a₃ _ ↦
        Finset.sum_nonneg fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦ Finset.sum_nonneg fun b₃ _ ↦
          Finset.sum_nonneg fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦
            Finset.sum_nonneg fun c₃ _ ↦ hnonneg a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃)
      (Finset.mem_univ i₁)
  exact lt_of_lt_of_le hterm_pos
    (s9.trans (s8.trans (s7.trans (s6.trans (s5.trans (s4.trans (s3.trans (s2.trans s1))))))))

end Papers.arxiv_2512_21656
