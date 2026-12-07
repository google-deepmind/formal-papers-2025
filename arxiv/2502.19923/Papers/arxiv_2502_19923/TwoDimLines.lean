module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2502_19923.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Substochastic Product Families, Projective Angles, and Kernel Lines

Definitions and foundational lemmas for two-dimensional rational action row vectors, product
families of $2 \times 2$ rational substochastic matrices, their maximum and minimum PFR operators
$F_{\max}$ and $F_{\min}$, the total projective angle preorder on non-zero nonnegative action
rows in $[\pi/2, \pi]$, quadrant invariance properties on $Q_2$ and $Q_4$, extremal action rows,
and kernel line directions of singular matrices.

## Main declarations

- `Papers.arxiv_2502_19923.RowVec2`, `Papers.arxiv_2502_19923.IsSubstochasticRow2`,
  `Papers.arxiv_2502_19923.IsNonZeroRow2`, `Papers.arxiv_2502_19923.IsNonnegNonZero2`,
  `Papers.arxiv_2502_19923.evalRow2`, `Papers.arxiv_2502_19923.evalRow2Rat`:
  two-dimensional rational action row vectors, substochasticity, and homogeneous evaluations.
- `Papers.arxiv_2502_19923.ProductFamily2`, `Papers.arxiv_2502_19923.mkMat2`,
  `Papers.arxiv_2502_19923.pfrMax2`, `Papers.arxiv_2502_19923.pfrMin2`: product families of
  $2 \times 2$ substochastic matrices, duality, monotonicity, and kernel criteria.
- `Papers.arxiv_2502_19923.angleLe2`, `Papers.arxiv_2502_19923.angleLt2`,
  `Papers.arxiv_2502_19923.InQ2`, `Papers.arxiv_2502_19923.InQ4`,
  `Papers.arxiv_2502_19923.swap2`, `Papers.arxiv_2502_19923.swapRow2`: exact projective angle
  preorder on $[\pi/2, \pi]$, second and fourth quadrant predicates, and sign propagation lemmas.
- `Papers.arxiv_2502_19923.exists_max_angleLe2`, `Papers.arxiv_2502_19923.exists_min_angleLe2`,
  `Papers.arxiv_2502_19923.IsKernelLineDir`,
  `Papers.arxiv_2502_19923.ProductFamily2.kernelLineDirs`:
  extremal actions, kernel line directions of singular matrices, and sign bounds on $Q_2$ and $Q_4$.

## Source correspondence

Corresponds to `2d-case.tex`:
- `2d-case.tex:9-32` (Actions in $d = 2$, angles in $[\pi/2, \pi]$, extremal actions):
  `RowVec2`, `IsSubstochasticRow2`, `evalRow2`, `angleLe2`, `angleLt2`, `exists_max_angleLe2`,
  `exists_min_angleLe2`.
- `2d-case.tex:33-70` (Product family, kernels, kernel lines, quadrants):
  `ProductFamily2`, `mkMat2`, `pfrMax2`, `pfrMin2`, `IsKernelLineDir`, `InQ2`, `InQ4`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_19923

/-! ### Two-Dimensional Action Rows and Product Families -/

/-- A two-dimensional rational action row vector `(p₁, p₂) ∈ ℚ × ℚ`. -/
abbrev RowVec2 : Type := ℚ × ℚ

/-- A two-dimensional rational row vector `(p₁, p₂)` is substochastic if `p₁ ≥ 0`, `p₂ ≥ 0`, and
`p₁ + p₂ ≤ 1`. -/
def IsSubstochasticRow2 (r : RowVec2) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 + r.2 ≤ 1

/-- Characterization of `IsSubstochasticRow2`. -/
lemma isSubstochasticRow2_iff (r : RowVec2) :
    IsSubstochasticRow2 r ↔ 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 + r.2 ≤ 1 := Iff.rfl

/-- A two-dimensional row vector is non-zero if it is not `(0, 0)`. -/
def IsNonZeroRow2 (r : RowVec2) : Prop :=
  r ≠ (0, 0)

instance instDecidableIsNonZeroRow2 (r : RowVec2) : Decidable (IsNonZeroRow2 r) :=
  inferInstanceAs (Decidable (r ≠ (0, 0)))

/-- A two-dimensional row vector is nonnegative and non-zero. -/
def IsNonnegNonZero2 (r : RowVec2) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r ≠ (0, 0)

/-- Every non-zero substochastic row vector is nonnegative and non-zero. -/
lemma IsSubstochasticRow2.isNonnegNonZero2 {r : RowVec2} (hs : IsSubstochasticRow2 r)
    (hnz : IsNonZeroRow2 r) : IsNonnegNonZero2 r :=
  ⟨hs.1, hs.2.1, hnz⟩

/-- A nonnegative non-zero row vector has at least one strictly positive coordinate. -/
lemma IsNonnegNonZero2.pos_or_pos {r : RowVec2} (hr : IsNonnegNonZero2 r) :
    0 < r.1 ∨ 0 < r.2 := by
  by_contra h
  push Not at h
  have h1 : r.1 = 0 := le_antisymm h.1 hr.1
  have h2 : r.2 = 0 := le_antisymm h.2 hr.2.1
  exact hr.2.2 (Prod.ext h1 h2)

/-- Homogeneous linear evaluation `r.1 * v 0 + r.2 * v 1` of a rational row vector on `ℝ²`. -/
def evalRow2 (r : RowVec2) (v : Fin 2 → ℝ) : ℝ :=
  (r.1 : ℝ) * v 0 + (r.2 : ℝ) * v 1

/-- Componentwise unfolding of `evalRow2`. -/
@[grind =]
lemma evalRow2_apply (r : RowVec2) (v : Fin 2 → ℝ) :
    evalRow2 r v = (r.1 : ℝ) * v 0 + (r.2 : ℝ) * v 1 := (rfl)

/-- Rational homogeneous linear evaluation `r.1 * v 0 + r.2 * v 1` on `ℚ²`. -/
def evalRow2Rat (r : RowVec2) (v : Fin 2 → ℚ) : ℚ :=
  r.1 * v 0 + r.2 * v 1

/-- `evalRow2` commutes with `toRealVec`. -/
@[simp, grind =]
lemma evalRow2_toRealVec (r : RowVec2) (v : Fin 2 → ℚ) :
    evalRow2 r (toRealVec v) = (evalRow2Rat r v : ℝ) := by
  simp [evalRow2, evalRow2Rat]

/-- Evaluation at `0` vanishes. -/
@[simp, grind =]
lemma evalRow2_zero (r : RowVec2) : evalRow2 r 0 = 0 := by
  simp [evalRow2]

/-- Evaluation of the zero row vector vanishes. -/
@[simp, grind =]
lemma evalRow2_zero_row (v : Fin 2 → ℝ) : evalRow2 (0, 0) v = 0 := by
  simp [evalRow2]

/-- `evalRow2 r` is odd (`evalRow2 r (-v) = - evalRow2 r v`). -/
@[simp, grind =]
lemma evalRow2_neg (r : RowVec2) (v : Fin 2 → ℝ) : evalRow2 r (-v) = - evalRow2 r v := by
  simp only [evalRow2_apply, Pi.neg_apply]
  ring

/-- `evalRow2 r` is monotone for nonnegative row vectors. -/
lemma evalRow2_mono {r : RowVec2} (hr1 : 0 ≤ r.1) (hr2 : 0 ≤ r.2) {u v : Fin 2 → ℝ}
    (huv : u ≤ v) : evalRow2 r u ≤ evalRow2 r v := by
  simp only [evalRow2_apply]
  have h1 : (0 : ℝ) ≤ (r.1 : ℝ) := Rat.cast_nonneg.mpr hr1
  have h2 : (0 : ℝ) ≤ (r.2 : ℝ) := Rat.cast_nonneg.mpr hr2
  nlinarith [huv 0, huv 1]

/-- A product family `{M_{i,j}}` of $2 \times 2$ rational substochastic matrices specified by
nonempty finite sets of substochastic row vectors `rows1` and `rows2`. -/
structure ProductFamily2 where
  /-- Nonempty finite set of substochastic action row vectors for the first state. -/
  rows1 : Finset RowVec2
  /-- Nonempty finite set of substochastic action row vectors for the second state. -/
  rows2 : Finset RowVec2
  /-- `rows1` is nonempty. -/
  rows1_nonempty : rows1.Nonempty
  /-- `rows2` is nonempty. -/
  rows2_nonempty : rows2.Nonempty
  /-- Every row vector in `rows1` is substochastic. -/
  rows1_substoch : ∀ r ∈ rows1, IsSubstochasticRow2 r
  /-- Every row vector in `rows2` is substochastic. -/
  rows2_substoch : ∀ r ∈ rows2, IsSubstochasticRow2 r

/-- Assemble a $2 \times 2$ rational matrix from two row vectors `r₁` and `r₂`. -/
def mkMat2 (r₁ r₂ : RowVec2) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => r₁.1
    | 0, 1 => r₁.2
    | 1, 0 => r₂.1
    | 1, 1 => r₂.2

/-- Matrix-vector multiplication by `mkMat2 r₁ r₂` over `ℝ` evaluates `r₁` and `r₂`. -/
lemma mkMat2_mulVec (r₁ r₂ : RowVec2) (v : Fin 2 → ℝ) :
    ((mkMat2 r₁ r₂).map (Rat.cast : ℚ → ℝ) *ᵥ v) = ![evalRow2 r₁ v, evalRow2 r₂ v] := by
  ext i
  fin_cases i <;> simp [mkMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, evalRow2]

/-- Determinant of `mkMat2 r₁ r₂`. -/
lemma mkMat2_det (r₁ r₂ : RowVec2) :
    Matrix.det (mkMat2 r₁ r₂) = r₁.1 * r₂.2 - r₂.1 * r₁.2 := by
  rw [mkMat2, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

/-- Non-vanishing determinant implies trivial kernel over `ℝ`. -/
lemma eq_zero_of_det_ne_zero {r₁ r₂ : RowVec2} (hdet : r₁.1 * r₂.2 ≠ r₂.1 * r₁.2)
    {v : Fin 2 → ℝ} (hv1 : evalRow2 r₁ v = 0) (hv2 : evalRow2 r₂ v = 0) : v = 0 := by
  have hd : ((r₁.1 : ℝ) * (r₂.2 : ℝ) - (r₂.1 : ℝ) * (r₁.2 : ℝ)) ≠ 0 := by
    intro h
    apply hdet
    exact_mod_cast sub_eq_zero.mp h
  have hv1' : (r₁.1 : ℝ) * v 0 + (r₁.2 : ℝ) * v 1 = 0 := hv1
  have hv2' : (r₂.1 : ℝ) * v 0 + (r₂.2 : ℝ) * v 1 = 0 := hv2
  have h0 : ((r₁.1 : ℝ) * (r₂.2 : ℝ) - (r₂.1 : ℝ) * (r₁.2 : ℝ)) * v 0 = 0 := by
    calc
      ((r₁.1 : ℝ) * (r₂.2 : ℝ) - (r₂.1 : ℝ) * (r₁.2 : ℝ)) * v 0
        = (r₂.2 : ℝ) * ((r₁.1 : ℝ) * v 0 + (r₁.2 : ℝ) * v 1) -
            (r₁.2 : ℝ) * ((r₂.1 : ℝ) * v 0 + (r₂.2 : ℝ) * v 1) := by ring
      _ = (r₂.2 : ℝ) * 0 - (r₁.2 : ℝ) * 0 := by rw [hv1', hv2']
      _ = 0 := by ring
  have h1 : ((r₁.1 : ℝ) * (r₂.2 : ℝ) - (r₂.1 : ℝ) * (r₁.2 : ℝ)) * v 1 = 0 := by
    calc
      ((r₁.1 : ℝ) * (r₂.2 : ℝ) - (r₂.1 : ℝ) * (r₁.2 : ℝ)) * v 1
        = -(r₂.1 : ℝ) * ((r₁.1 : ℝ) * v 0 + (r₁.2 : ℝ) * v 1) +
            (r₁.1 : ℝ) * ((r₂.1 : ℝ) * v 0 + (r₂.2 : ℝ) * v 1) := by ring
      _ = -(r₂.1 : ℝ) * 0 + (r₁.1 : ℝ) * 0 := by rw [hv1', hv2']
      _ = 0 := by ring
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_left hd
  · exact (mul_eq_zero.mp h1).resolve_left hd

/-- Maximum PFR operator `F_max(v)_i = max_{r ∈ rows_i} r · v` for a product family `F`. -/
def pfrMax2 (F : ProductFamily2) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![F.rows1.sup' F.rows1_nonempty (fun r ↦ evalRow2 r v),
    F.rows2.sup' F.rows2_nonempty (fun r ↦ evalRow2 r v)]

@[simp, grind =]
lemma pfrMax2_apply_zero (F : ProductFamily2) (v : Fin 2 → ℝ) :
    pfrMax2 F v 0 = F.rows1.sup' F.rows1_nonempty (fun r ↦ evalRow2 r v) := by
  simp [pfrMax2]

@[simp, grind =]
lemma pfrMax2_apply_one (F : ProductFamily2) (v : Fin 2 → ℝ) :
    pfrMax2 F v 1 = F.rows2.sup' F.rows2_nonempty (fun r ↦ evalRow2 r v) := by
  simp [pfrMax2]

/-- Minimum PFR operator `F_min(v)_i = min_{r ∈ rows_i} r · v` for a product family `F`. -/
def pfrMin2 (F : ProductFamily2) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![F.rows1.inf' F.rows1_nonempty (fun r ↦ evalRow2 r v),
    F.rows2.inf' F.rows2_nonempty (fun r ↦ evalRow2 r v)]

@[simp, grind =]
lemma pfrMin2_apply_zero (F : ProductFamily2) (v : Fin 2 → ℝ) :
    pfrMin2 F v 0 = F.rows1.inf' F.rows1_nonempty (fun r ↦ evalRow2 r v) := by
  simp [pfrMin2]

@[simp, grind =]
lemma pfrMin2_apply_one (F : ProductFamily2) (v : Fin 2 → ℝ) :
    pfrMin2 F v 1 = F.rows2.inf' F.rows2_nonempty (fun r ↦ evalRow2 r v) := by
  simp [pfrMin2]

/-- Componentwise maximum characterization of `pfrMax2` over `rows1 ×ˢ rows2`. -/
lemma pfrMax2_eq_sup'_product (F : ProductFamily2) (v : Fin 2 → ℝ) (i : Fin 2) :
    pfrMax2 F v i =
      (F.rows1 ×ˢ F.rows2).sup' (F.rows1_nonempty.product F.rows2_nonempty)
        (fun p ↦ ((mkMat2 p.1 p.2).map (Rat.cast : ℚ → ℝ) *ᵥ v) i) := by
  fin_cases i
  · simp only [Fin.zero_eta, pfrMax2_apply_zero]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le F.rows1_nonempty _ fun r₁ hr₁ ↦ ?_
      obtain ⟨r₂, hr₂⟩ := F.rows2_nonempty
      have hmem : (r₁, r₂) ∈ F.rows1 ×ˢ F.rows2 := Finset.mem_product.mpr ⟨hr₁, hr₂⟩
      have heq : evalRow2 r₁ v = ((mkMat2 r₁ r₂).map (Rat.cast : ℚ → ℝ) *ᵥ v) 0 := by
        simp [mkMat2_mulVec]
      rw [heq]
      exact Finset.le_sup' (fun p : RowVec2 × RowVec2 ↦
        ((mkMat2 p.1 p.2).map (Rat.cast : ℚ → ℝ) *ᵥ v) 0) hmem
    · refine Finset.sup'_le (F.rows1_nonempty.product F.rows2_nonempty) _ fun p hp ↦ ?_
      rw [mkMat2_mulVec]
      exact Finset.le_sup' (fun r ↦ evalRow2 r v) (Finset.mem_product.mp hp).1
  · simp only [Fin.mk_one, pfrMax2_apply_one]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le F.rows2_nonempty _ fun r₂ hr₂ ↦ ?_
      obtain ⟨r₁, hr₁⟩ := F.rows1_nonempty
      have hmem : (r₁, r₂) ∈ F.rows1 ×ˢ F.rows2 := Finset.mem_product.mpr ⟨hr₁, hr₂⟩
      have heq : evalRow2 r₂ v = ((mkMat2 r₁ r₂).map (Rat.cast : ℚ → ℝ) *ᵥ v) 1 := by
        simp [mkMat2_mulVec]
      rw [heq]
      exact Finset.le_sup' (fun p : RowVec2 × RowVec2 ↦
        ((mkMat2 p.1 p.2).map (Rat.cast : ℚ → ℝ) *ᵥ v) 1) hmem
    · refine Finset.sup'_le (F.rows1_nonempty.product F.rows2_nonempty) _ fun p hp ↦ ?_
      rw [mkMat2_mulVec]
      exact Finset.le_sup' (fun r ↦ evalRow2 r v) (Finset.mem_product.mp hp).2

/-- Componentwise minimum characterization of `pfrMin2` over `rows1 ×ˢ rows2`. -/
lemma pfrMin2_eq_inf'_product (F : ProductFamily2) (v : Fin 2 → ℝ) (i : Fin 2) :
    pfrMin2 F v i =
      (F.rows1 ×ˢ F.rows2).inf' (F.rows1_nonempty.product F.rows2_nonempty)
        (fun p ↦ ((mkMat2 p.1 p.2).map (Rat.cast : ℚ → ℝ) *ᵥ v) i) := by
  fin_cases i
  · simp only [Fin.zero_eta, pfrMin2_apply_zero]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' (F.rows1_nonempty.product F.rows2_nonempty) _ fun p hp ↦ ?_
      rw [mkMat2_mulVec]
      exact Finset.inf'_le (fun r ↦ evalRow2 r v) (Finset.mem_product.mp hp).1
    · refine Finset.le_inf' F.rows1_nonempty _ fun r₁ hr₁ ↦ ?_
      obtain ⟨r₂, hr₂⟩ := F.rows2_nonempty
      have hmem : (r₁, r₂) ∈ F.rows1 ×ˢ F.rows2 := Finset.mem_product.mpr ⟨hr₁, hr₂⟩
      have heq : evalRow2 r₁ v = ((mkMat2 r₁ r₂).map (Rat.cast : ℚ → ℝ) *ᵥ v) 0 := by
        simp [mkMat2_mulVec]
      rw [heq]
      exact Finset.inf'_le (fun p : RowVec2 × RowVec2 ↦
        ((mkMat2 p.1 p.2).map (Rat.cast : ℚ → ℝ) *ᵥ v) 0) hmem
  · simp only [Fin.mk_one, pfrMin2_apply_one]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' (F.rows1_nonempty.product F.rows2_nonempty) _ fun p hp ↦ ?_
      rw [mkMat2_mulVec]
      exact Finset.inf'_le (fun r ↦ evalRow2 r v) (Finset.mem_product.mp hp).2
    · refine Finset.le_inf' F.rows2_nonempty _ fun r₂ hr₂ ↦ ?_
      obtain ⟨r₁, hr₁⟩ := F.rows1_nonempty
      have hmem : (r₁, r₂) ∈ F.rows1 ×ˢ F.rows2 := Finset.mem_product.mpr ⟨hr₁, hr₂⟩
      have heq : evalRow2 r₂ v = ((mkMat2 r₁ r₂).map (Rat.cast : ℚ → ℝ) *ᵥ v) 1 := by
        simp [mkMat2_mulVec]
      rw [heq]
      exact Finset.inf'_le (fun p : RowVec2 × RowVec2 ↦
        ((mkMat2 p.1 p.2).map (Rat.cast : ℚ → ℝ) *ᵥ v) 1) hmem

/-- `pfrMax2 F 0 = 0`. -/
@[simp, grind =]
lemma pfrMax2_zero (F : ProductFamily2) : pfrMax2 F 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- `pfrMin2 F 0 = 0`. -/
@[simp, grind =]
lemma pfrMin2_zero (F : ProductFamily2) : pfrMin2 F 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- `pfrMax2 F` is monotone. -/
lemma pfrMax2_mono (F : ProductFamily2) : Monotone (pfrMax2 F) := by
  intro u v huv i
  fin_cases i
  · simp only [Fin.zero_eta, pfrMax2_apply_zero]
    refine Finset.sup'_le F.rows1_nonempty _ fun r hr ↦ ?_
    exact (evalRow2_mono (F.rows1_substoch r hr).1 (F.rows1_substoch r hr).2.1 huv).trans
      (Finset.le_sup' (fun s ↦ evalRow2 s v) hr)
  · simp only [Fin.mk_one, pfrMax2_apply_one]
    refine Finset.sup'_le F.rows2_nonempty _ fun r hr ↦ ?_
    exact (evalRow2_mono (F.rows2_substoch r hr).1 (F.rows2_substoch r hr).2.1 huv).trans
      (Finset.le_sup' (fun s ↦ evalRow2 s v) hr)

/-- Every iterate `(pfrMax2 F)^[n]` fixes `0`. -/
lemma iterate_pfrMax2_zero (F : ProductFamily2) (n : ℕ) : ((pfrMax2 F)^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Every iterate `(pfrMax2 F)^[n]` is monotone. -/
lemma iterate_pfrMax2_mono (F : ProductFamily2) (n : ℕ) : Monotone ((pfrMax2 F)^[n]) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (pfrMax2_mono F).comp ih

/-- Duality between `pfrMin2` and `pfrMax2`: `pfrMin2 F v = - pfrMax2 F (-v)`. -/
lemma pfrMin2_eq_neg_pfrMax2_neg (F : ProductFamily2) (v : Fin 2 → ℝ) :
    pfrMin2 F v = - pfrMax2 F (-v) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pfrMin2_apply_zero, Pi.neg_apply, pfrMax2_apply_zero]
    refine le_antisymm ?_ ?_
    · obtain ⟨r, hr, hmax⟩ :=
        Finset.exists_mem_eq_sup' F.rows1_nonempty (fun s ↦ evalRow2 s (-v))
      rw [hmax, evalRow2_neg, neg_neg]
      exact Finset.inf'_le (fun s ↦ evalRow2 s v) hr
    · refine Finset.le_inf' F.rows1_nonempty _ fun r hr ↦ ?_
      have hle : - evalRow2 r v ≤ F.rows1.sup' F.rows1_nonempty (fun s ↦ evalRow2 s (-v)) := by
        rw [← evalRow2_neg]
        exact Finset.le_sup' (fun s ↦ evalRow2 s (-v)) hr
      linarith
  · simp only [Fin.mk_one, pfrMin2_apply_one, Pi.neg_apply, pfrMax2_apply_one]
    refine le_antisymm ?_ ?_
    · obtain ⟨r, hr, hmax⟩ :=
        Finset.exists_mem_eq_sup' F.rows2_nonempty (fun s ↦ evalRow2 s (-v))
      rw [hmax, evalRow2_neg, neg_neg]
      exact Finset.inf'_le (fun s ↦ evalRow2 s v) hr
    · refine Finset.le_inf' F.rows2_nonempty _ fun r hr ↦ ?_
      have hle : - evalRow2 r v ≤ F.rows2.sup' F.rows2_nonempty (fun s ↦ evalRow2 s (-v)) := by
        rw [← evalRow2_neg]
        exact Finset.le_sup' (fun s ↦ evalRow2 s (-v)) hr
      linarith

/-- Iterated duality: `((pfrMin2 F)^[n]) v = - ((pfrMax2 F)^[n]) (-v)`. -/
lemma iterate_pfrMin2_eq_neg_iterate_pfrMax2_neg (F : ProductFamily2) (n : ℕ) (v : Fin 2 → ℝ) :
    ((pfrMin2 F)^[n]) v = - ((pfrMax2 F)^[n]) (-v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      pfrMin2_eq_neg_pfrMax2_neg, ih, neg_neg]

/-- If `pfrMax2 F v = 0`, then `v` belongs to the kernel of `mkMat2 r₁ r₂` for some
`r₁ ∈ F.rows1` and `r₂ ∈ F.rows2`. -/
lemma pfrMax2_eq_zero_imp_exists_ker (F : ProductFamily2) {v : Fin 2 → ℝ}
    (hv : pfrMax2 F v = 0) :
    ∃ r₁ ∈ F.rows1, ∃ r₂ ∈ F.rows2, evalRow2 r₁ v = 0 ∧ evalRow2 r₂ v = 0 := by
  have hv0 : F.rows1.sup' F.rows1_nonempty (fun r ↦ evalRow2 r v) = 0 := by
    simpa [pfrMax2_apply_zero] using congrFun hv 0
  have hv1 : F.rows2.sup' F.rows2_nonempty (fun r ↦ evalRow2 r v) = 0 := by
    simpa [pfrMax2_apply_one] using congrFun hv 1
  obtain ⟨r₁, hr₁, h1⟩ := Finset.exists_mem_eq_sup' F.rows1_nonempty (fun r ↦ evalRow2 r v)
  obtain ⟨r₂, hr₂, h2⟩ := Finset.exists_mem_eq_sup' F.rows2_nonempty (fun r ↦ evalRow2 r v)
  exact ⟨r₁, hr₁, r₂, hr₂, h1.symm.trans hv0, h2.symm.trans hv1⟩

/-! ### Projective Angle Preorder on $[\pi/2, \pi]$ and Quadrant Geometry -/

/-- Exact rational projective angle preorder `measuredangle r ≤ measuredangle r'` on nonnegative
non-zero row vectors: `r'.1 * r.2 ≤ r.1 * r'.2`, corresponding to `r.2 / r.1 ≤ r'.2 / r'.1` in
`[π/2, π]`. -/
def angleLe2 (r r' : RowVec2) : Prop :=
  r'.1 * r.2 ≤ r.1 * r'.2

/-- Strict rational projective angle order `measuredangle r < measuredangle r'`:
`r'.1 * r.2 < r.1 * r'.2`. -/
def angleLt2 (r r' : RowVec2) : Prop :=
  r'.1 * r.2 < r.1 * r'.2

/-- `angleLe2` is reflexive. -/
lemma angleLe2_refl (r : RowVec2) : angleLe2 r r :=
  le_rfl

/-- `angleLe2` is total. -/
lemma angleLe2_total (r r' : RowVec2) : angleLe2 r r' ∨ angleLe2 r' r :=
  le_total (r'.1 * r.2) (r.1 * r'.2)

/-- `angleLt2` is equivalent to `¬ angleLe2 r' r`. -/
lemma angleLt2_iff_not_angleLe2 (r r' : RowVec2) : angleLt2 r r' ↔ ¬ angleLe2 r' r :=
  lt_iff_not_ge

/-- `angleLe2` implies `¬ angleLt2 r' r`. -/
lemma angleLe2.not_angleLt2 {r r' : RowVec2} (h : angleLe2 r r') : ¬ angleLt2 r' r :=
  not_lt.mpr h

/-- `angleLt2` implies `angleLe2`. -/
lemma angleLt2.angleLe2 {r r' : RowVec2} (h : angleLt2 r r') : angleLe2 r r' :=
  le_of_lt h

/-- `angleLe2` is transitive on nonnegative non-zero row vectors. -/
lemma angleLe2_trans {r₁ r₂ r₃ : RowVec2}
    (h₁ : IsNonnegNonZero2 r₁) (h₂ : IsNonnegNonZero2 r₂) (h₃ : IsNonnegNonZero2 r₃)
    (h12 : angleLe2 r₁ r₂) (h23 : angleLe2 r₂ r₃) : angleLe2 r₁ r₃ := by
  dsimp only [angleLe2] at h12 h23 ⊢
  rw [← sub_nonpos]
  have h1x : 0 ≤ r₁.1 := h₁.1
  have h1y : 0 ≤ r₁.2 := h₁.2.1
  have h3x : 0 ≤ r₃.1 := h₃.1
  have h3y : 0 ≤ r₃.2 := h₃.2.1
  rcases h₂.pos_or_pos with h2x | h2y
  · refine nonpos_of_mul_nonpos_right ?_ h2x
    have hmul1 : r₃.1 * (r₂.1 * r₁.2) ≤ r₃.1 * (r₁.1 * r₂.2) := by
      nlinarith
    have hmul2 : r₁.1 * (r₃.1 * r₂.2) ≤ r₁.1 * (r₂.1 * r₃.2) := by
      nlinarith
    linarith [show r₃.1 * (r₁.1 * r₂.2) = r₁.1 * (r₃.1 * r₂.2) by ring,
      show (r₃.1 * r₁.2 - r₁.1 * r₃.2) * r₂.1 =
        r₃.1 * (r₂.1 * r₁.2) - r₁.1 * (r₂.1 * r₃.2) by ring]
  · refine nonpos_of_mul_nonpos_right ?_ h2y
    have hmul1 : r₁.2 * (r₃.1 * r₂.2) ≤ r₁.2 * (r₂.1 * r₃.2) := by
      nlinarith
    have hmul2 : r₃.2 * (r₂.1 * r₁.2) ≤ r₃.2 * (r₁.1 * r₂.2) := by
      nlinarith
    linarith [show r₁.2 * (r₂.1 * r₃.2) = r₃.2 * (r₂.1 * r₁.2) by ring,
      show (r₃.1 * r₁.2 - r₁.1 * r₃.2) * r₂.2 =
        r₁.2 * (r₃.1 * r₂.2) - r₃.2 * (r₁.1 * r₂.2) by ring]

/-- Strict-weak transitivity `angleLt2 r₁ r₂ → angleLe2 r₂ r₃ → angleLt2 r₁ r₃` for nonnegative
non-zero row vectors. -/
lemma angleLt2_of_angleLt2_of_angleLe2 {r₁ r₂ r₃ : RowVec2}
    (h₁ : IsNonnegNonZero2 r₁) (h₂ : IsNonnegNonZero2 r₂) (h₃ : IsNonnegNonZero2 r₃)
    (h12 : angleLt2 r₁ r₂) (h23 : angleLe2 r₂ r₃) : angleLt2 r₁ r₃ := by
  rw [angleLt2_iff_not_angleLe2] at h12 ⊢
  intro h31
  exact h12 (angleLe2_trans h₂ h₃ h₁ h23 h31)

/-- Weak-strict transitivity `angleLe2 r₁ r₂ → angleLt2 r₂ r₃ → angleLt2 r₁ r₃` for nonnegative
non-zero row vectors. -/
lemma angleLt2_of_angleLe2_of_angleLt2 {r₁ r₂ r₃ : RowVec2}
    (h₁ : IsNonnegNonZero2 r₁) (h₂ : IsNonnegNonZero2 r₂) (h₃ : IsNonnegNonZero2 r₃)
    (h12 : angleLe2 r₁ r₂) (h23 : angleLt2 r₂ r₃) : angleLt2 r₁ r₃ := by
  rw [angleLt2_iff_not_angleLe2] at h23 ⊢
  intro h31
  exact h23 (angleLe2_trans h₃ h₁ h₂ h31 h12)

/-- Closed second quadrant `Q₂ = {v : Fin 2 → ℝ | v 0 ≤ 0 ∧ 0 ≤ v 1}`. -/
def InQ2 (v : Fin 2 → ℝ) : Prop :=
  v 0 ≤ 0 ∧ 0 ≤ v 1

/-- Closed fourth quadrant `Q₄ = {v : Fin 2 → ℝ | 0 ≤ v 0 ∧ v 1 ≤ 0}`. -/
def InQ4 (v : Fin 2 → ℝ) : Prop :=
  0 ≤ v 0 ∧ v 1 ≤ 0

/-- Coordinate swap `(v 0, v 1) ↦ (v 1, v 0)` on `ℝ²`. -/
def swap2 (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 1, v 0]

/-- Coordinate swap `(p₁, p₂) ↦ (p₂, p₁)` on `RowVec2`. -/
def swapRow2 (r : RowVec2) : RowVec2 :=
  (r.2, r.1)

@[simp, grind =]
lemma swap2_apply_zero (v : Fin 2 → ℝ) : swap2 v 0 = v 1 := by
  simp [swap2]

@[simp, grind =]
lemma swap2_apply_one (v : Fin 2 → ℝ) : swap2 v 1 = v 0 := by
  simp [swap2]

@[simp, grind =]
lemma swap2_swap2 (v : Fin 2 → ℝ) : swap2 (swap2 v) = v := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
lemma swap2_eq_zero_iff (v : Fin 2 → ℝ) : swap2 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [← swap2_swap2 v, h]
    ext i
    fin_cases i <;> simp
  · rintro rfl
    ext i
    fin_cases i <;> simp

@[simp, grind =]
lemma swapRow2_swapRow2 (r : RowVec2) : swapRow2 (swapRow2 r) = r := by
  ext <;> rfl

lemma IsNonnegNonZero2.swap {r : RowVec2} (hr : IsNonnegNonZero2 r) :
    IsNonnegNonZero2 (swapRow2 r) := by
  refine ⟨hr.2.1, hr.1, fun h ↦ hr.2.2 ?_⟩
  ext
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h

lemma IsSubstochasticRow2.swap {r : RowVec2} (hr : IsSubstochasticRow2 r) :
    IsSubstochasticRow2 (swapRow2 r) := by
  refine ⟨hr.2.1, hr.1, ?_⟩
  dsimp only [swapRow2]
  linarith [hr.2.2]

@[simp, grind =]
lemma evalRow2_swap (r : RowVec2) (v : Fin 2 → ℝ) :
    evalRow2 (swapRow2 r) (swap2 v) = evalRow2 r v := by
  simp only [evalRow2_apply, swapRow2, swap2_apply_zero, swap2_apply_one]
  ring

@[simp, grind =]
lemma angleLe2_swap_iff (r r' : RowVec2) :
    angleLe2 (swapRow2 r') (swapRow2 r) ↔ angleLe2 r r' := by
  simp only [angleLe2, swapRow2]
  constructor <;> intro h <;> linarith

@[simp, grind =]
lemma angleLt2_swap_iff (r r' : RowVec2) :
    angleLt2 (swapRow2 r') (swapRow2 r) ↔ angleLt2 r r' := by
  simp only [angleLt2, swapRow2]
  constructor <;> intro h <;> linarith

@[simp, grind =]
lemma inQ2_swap2_iff (v : Fin 2 → ℝ) : InQ2 (swap2 v) ↔ InQ4 v := by
  simp only [InQ2, InQ4, swap2_apply_zero, swap2_apply_one]
  exact and_comm

/-- If `r` is nonnegative non-zero and `evalRow2 r v = 0`, then `v ∈ Q₂ ∪ Q₄`. -/
lemma mem_Q2_or_Q4_of_evalRow2_eq_zero {r : RowVec2} (hr : IsNonnegNonZero2 r)
    {v : Fin 2 → ℝ} (hv : evalRow2 r v = 0) : InQ2 v ∨ InQ4 v := by
  have hr1 : (0 : ℝ) ≤ (r.1 : ℝ) := Rat.cast_nonneg.mpr hr.1
  have hr2 : (0 : ℝ) ≤ (r.2 : ℝ) := Rat.cast_nonneg.mpr hr.2.1
  have hv' : (r.1 : ℝ) * v 0 + (r.2 : ℝ) * v 1 = 0 := hv
  rcases hr.pos_or_pos with h1 | h2
  · have h1' : (0 : ℝ) < (r.1 : ℝ) := Rat.cast_pos.mpr h1
    by_cases hv1 : 0 ≤ v 1
    · left
      exact ⟨by nlinarith, hv1⟩
    · right
      push Not at hv1
      exact ⟨by nlinarith, le_of_lt hv1⟩
  · have h2' : (0 : ℝ) < (r.2 : ℝ) := Rat.cast_pos.mpr h2
    by_cases hv0 : v 0 ≤ 0
    · left
      exact ⟨hv0, by nlinarith⟩
    · right
      push Not at hv0
      exact ⟨le_of_lt hv0, by nlinarith⟩

/-- On `Q₂`, `angleLe2 r r'` propagates `0 ≤ evalRow2 r v` to `0 ≤ evalRow2 r' v`. -/
lemma evalRow2_nonneg_of_angleLe2 {r r' : RowVec2}
    (hr : IsNonnegNonZero2 r) (hr' : IsNonnegNonZero2 r')
    (hang : angleLe2 r r') {v : Fin 2 → ℝ} (hv : InQ2 v)
    (hnonneg : 0 ≤ evalRow2 r v) : 0 ≤ evalRow2 r' v := by
  have hangR : (r'.1 : ℝ) * (r.2 : ℝ) ≤ (r.1 : ℝ) * (r'.2 : ℝ) := by
    exact_mod_cast hang
  have hr1 : (0 : ℝ) ≤ (r.1 : ℝ) := Rat.cast_nonneg.mpr hr.1
  have hr2 : (0 : ℝ) ≤ (r.2 : ℝ) := Rat.cast_nonneg.mpr hr.2.1
  have hr'1 : (0 : ℝ) ≤ (r'.1 : ℝ) := Rat.cast_nonneg.mpr hr'.1
  have hr'2 : (0 : ℝ) ≤ (r'.2 : ℝ) := Rat.cast_nonneg.mpr hr'.2.1
  rcases eq_or_lt_of_le hr.2.1 with h2zero | h2pos
  · have h1pos : (0 : ℝ) < (r.1 : ℝ) := by
      rcases hr.pos_or_pos with h1 | h2
      · exact Rat.cast_pos.mpr h1
      · linarith
    have hr2R : (r.2 : ℝ) = 0 := by exact_mod_cast h2zero.symm
    have hv0_ge : 0 ≤ v 0 := by
      have : 0 ≤ (r.1 : ℝ) * v 0 := by
        simpa [evalRow2, hr2R] using hnonneg
      exact nonneg_of_mul_nonneg_right this h1pos
    have hv0_eq : v 0 = 0 := le_antisymm hv.1 hv0_ge
    simp only [evalRow2_apply, hv0_eq, mul_zero, zero_add]
    exact mul_nonneg hr'2 hv.2
  · have hr2pos : (0 : ℝ) < (r.2 : ℝ) := Rat.cast_pos.mpr h2pos
    refine nonneg_of_mul_nonneg_right ?_ hr2pos
    have hid :
        (r.2 : ℝ) * evalRow2 r' v =
          ((r'.1 : ℝ) * (r.2 : ℝ) - (r.1 : ℝ) * (r'.2 : ℝ)) * v 0 +
            (r'.2 : ℝ) * evalRow2 r v := by
      simp only [evalRow2_apply]
      ring
    rw [hid]
    have ht1 : 0 ≤ ((r'.1 : ℝ) * (r.2 : ℝ) - (r.1 : ℝ) * (r'.2 : ℝ)) * v 0 :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hangR) hv.1
    have ht2 : 0 ≤ (r'.2 : ℝ) * evalRow2 r v := mul_nonneg hr'2 hnonneg
    linarith

/-- On `Q₂`, `angleLe2 r r'` propagates `evalRow2 r' v < 0` to `evalRow2 r v < 0`. -/
lemma evalRow2_neg_of_angleLe2 {r r' : RowVec2}
    (hr : IsNonnegNonZero2 r) (hr' : IsNonnegNonZero2 r')
    (hang : angleLe2 r r') {v : Fin 2 → ℝ} (hv : InQ2 v)
    (hneg : evalRow2 r' v < 0) : evalRow2 r v < 0 := by
  by_contra h
  push Not at h
  exact not_le_of_gt hneg (evalRow2_nonneg_of_angleLe2 hr hr' hang hv h)

/-- On `Q₂`, `angleLe2 r r'` propagates `evalRow2 r' v ≤ 0` to `evalRow2 r v ≤ 0`. -/
lemma evalRow2_nonpos_of_angleLe2 {r r' : RowVec2}
    (hr : IsNonnegNonZero2 r) (hr' : IsNonnegNonZero2 r')
    (hang : angleLe2 r r') {v : Fin 2 → ℝ} (hv : InQ2 v)
    (hnonpos : evalRow2 r' v ≤ 0) : evalRow2 r v ≤ 0 := by
  have hangR : (r'.1 : ℝ) * (r.2 : ℝ) ≤ (r.1 : ℝ) * (r'.2 : ℝ) := by
    exact_mod_cast hang
  have hr1 : (0 : ℝ) ≤ (r.1 : ℝ) := Rat.cast_nonneg.mpr hr.1
  have hr2 : (0 : ℝ) ≤ (r.2 : ℝ) := Rat.cast_nonneg.mpr hr.2.1
  rcases eq_or_lt_of_le hr'.2.1 with h'2zero | h'2pos
  · have h'1pos : 0 < r'.1 := by
      rcases hr'.pos_or_pos with h1 | h2
      · exact h1
      · linarith
    have hr2_zero : r.2 = 0 := by
      have hmul : r'.1 * r.2 ≤ 0 := by
        have h : r'.1 * r.2 ≤ r.1 * r'.2 := hang
        rw [← h'2zero, mul_zero] at h
        exact h
      exact le_antisymm (nonpos_of_mul_nonpos_right hmul h'1pos) hr.2.1
    have hr2R : (r.2 : ℝ) = 0 := by exact_mod_cast hr2_zero
    simp only [evalRow2_apply, hr2R, zero_mul, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hr1 hv.1
  · have hr'2pos : (0 : ℝ) < (r'.2 : ℝ) := Rat.cast_pos.mpr h'2pos
    refine nonpos_of_mul_nonpos_right ?_ hr'2pos
    have hid :
        (r'.2 : ℝ) * evalRow2 r v =
          ((r.1 : ℝ) * (r'.2 : ℝ) - (r'.1 : ℝ) * (r.2 : ℝ)) * v 0 +
            (r.2 : ℝ) * evalRow2 r' v := by
      simp only [evalRow2_apply]
      ring
    rw [hid]
    have ht1 : ((r.1 : ℝ) * (r'.2 : ℝ) - (r'.1 : ℝ) * (r.2 : ℝ)) * v 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hangR) hv.1
    have ht2 : (r.2 : ℝ) * evalRow2 r' v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr2 hnonpos
    linarith

/-- On `Q₂ \ {0}`, `angleLt2 r r'` propagates `0 ≤ evalRow2 r v` to `0 < evalRow2 r' v`. -/
lemma evalRow2_pos_of_angleLt2 {r r' : RowVec2}
    (hr : IsNonnegNonZero2 r) (hr' : IsNonnegNonZero2 r')
    (hang : angleLt2 r r') {v : Fin 2 → ℝ} (hv : InQ2 v) (hvne : v ≠ 0)
    (hnonneg : 0 ≤ evalRow2 r v) : 0 < evalRow2 r' v := by
  have hangR : (r'.1 : ℝ) * (r.2 : ℝ) < (r.1 : ℝ) * (r'.2 : ℝ) := by
    exact_mod_cast hang
  have hr1 : (0 : ℝ) ≤ (r.1 : ℝ) := Rat.cast_nonneg.mpr hr.1
  have hr'1 : (0 : ℝ) ≤ (r'.1 : ℝ) := Rat.cast_nonneg.mpr hr'.1
  have hr'2 : (0 : ℝ) ≤ (r'.2 : ℝ) := Rat.cast_nonneg.mpr hr'.2.1
  have hprod_pos : (0 : ℝ) < (r.1 : ℝ) * (r'.2 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (r'.1 : ℝ) * (r.2 : ℝ) :=
      mul_nonneg hr'1 (Rat.cast_nonneg.mpr hr.2.1)
    linarith
  have hr1pos : (0 : ℝ) < (r.1 : ℝ) := by
    by_contra h
    push Not at h
    have : (r.1 : ℝ) = 0 := le_antisymm h hr1
    simp [this] at hprod_pos
  have hr'2pos : (0 : ℝ) < (r'.2 : ℝ) := by
    by_contra h
    push Not at h
    have : (r'.2 : ℝ) = 0 := le_antisymm h hr'2
    simp [this] at hprod_pos
  by_cases hv0_lt : v 0 < 0
  · rcases eq_or_lt_of_le hr.2.1 with h2zero | h2pos
    · have hr2R : (r.2 : ℝ) = 0 := by exact_mod_cast h2zero.symm
      have : 0 ≤ (r.1 : ℝ) * v 0 := by simpa [evalRow2, hr2R] using hnonneg
      linarith [mul_neg_of_pos_of_neg hr1pos hv0_lt]
    · have hr2pos : (0 : ℝ) < (r.2 : ℝ) := Rat.cast_pos.mpr h2pos
      refine pos_of_mul_pos_right ?_ (le_of_lt hr2pos)
      have hid :
          (r.2 : ℝ) * evalRow2 r' v =
            ((r'.1 : ℝ) * (r.2 : ℝ) - (r.1 : ℝ) * (r'.2 : ℝ)) * v 0 +
              (r'.2 : ℝ) * evalRow2 r v := by
        simp only [evalRow2_apply]
        ring
      rw [hid]
      have ht1 : 0 < ((r'.1 : ℝ) * (r.2 : ℝ) - (r.1 : ℝ) * (r'.2 : ℝ)) * v 0 :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hangR) hv0_lt
      have ht2 : 0 ≤ (r'.2 : ℝ) * evalRow2 r v := mul_nonneg hr'2 hnonneg
      linarith
  · have hv0_eq : v 0 = 0 := le_antisymm hv.1 (le_of_not_gt hv0_lt)
    have hv1_pos : 0 < v 1 := by
      rcases eq_or_lt_of_le hv.2 with h1zero | h1pos
      · exfalso
        apply hvne
        ext i
        fin_cases i
        · exact hv0_eq
        · exact h1zero.symm
      · exact h1pos
    simp only [evalRow2_apply, hv0_eq, mul_zero, zero_add]
    exact mul_pos hr'2pos hv1_pos

/-- On `Q₄`, `angleLe2 r r'` propagates `0 ≤ evalRow2 r' v` to `0 ≤ evalRow2 r v`. -/
lemma evalRow2_nonneg_of_angleLe2_Q4 {r r' : RowVec2}
    (hr : IsNonnegNonZero2 r) (hr' : IsNonnegNonZero2 r')
    (hang : angleLe2 r r') {v : Fin 2 → ℝ} (hv : InQ4 v)
    (hnonneg : 0 ≤ evalRow2 r' v) : 0 ≤ evalRow2 r v := by
  rw [← evalRow2_swap]
  have hsw : 0 ≤ evalRow2 (swapRow2 r') (swap2 v) := by
    rw [evalRow2_swap]
    exact hnonneg
  exact evalRow2_nonneg_of_angleLe2 hr'.swap hr.swap
    ((angleLe2_swap_iff r r').mpr hang) ((inQ2_swap2_iff v).mpr hv) hsw

/-- On `Q₄`, `angleLe2 r r'` propagates `evalRow2 r v < 0` to `evalRow2 r' v < 0`. -/
lemma evalRow2_neg_of_angleLe2_Q4 {r r' : RowVec2}
    (hr : IsNonnegNonZero2 r) (hr' : IsNonnegNonZero2 r')
    (hang : angleLe2 r r') {v : Fin 2 → ℝ} (hv : InQ4 v)
    (hneg : evalRow2 r v < 0) : evalRow2 r' v < 0 := by
  by_contra h
  push Not at h
  exact not_le_of_gt hneg (evalRow2_nonneg_of_angleLe2_Q4 hr hr' hang hv h)

/-- On `Q₄ \ {0}`, `angleLt2 r r'` propagates `0 ≤ evalRow2 r' v` to `0 < evalRow2 r v`. -/
lemma evalRow2_pos_of_angleLt2_Q4 {r r' : RowVec2}
    (hr : IsNonnegNonZero2 r) (hr' : IsNonnegNonZero2 r')
    (hang : angleLt2 r r') {v : Fin 2 → ℝ} (hv : InQ4 v) (hvne : v ≠ 0)
    (hnonneg : 0 ≤ evalRow2 r' v) : 0 < evalRow2 r v := by
  rw [← evalRow2_swap]
  have hsw : 0 ≤ evalRow2 (swapRow2 r') (swap2 v) := by
    rw [evalRow2_swap]
    exact hnonneg
  exact evalRow2_pos_of_angleLt2 hr'.swap hr.swap
    ((angleLt2_swap_iff r r').mpr hang) ((inQ2_swap2_iff v).mpr hv)
    (mt (swap2_eq_zero_iff v).mp hvne) hsw

/-! ### Extremal Actions and Kernel Line Directions -/

/-- Existence of an element of maximal angle in a nonempty finite set of nonnegative non-zero
row vectors. -/
lemma exists_max_angleLe2 {S : Finset RowVec2} (hS : S.Nonempty)
    (hnn : ∀ r ∈ S, IsNonnegNonZero2 r) :
    ∃ r_max ∈ S, ∀ r ∈ S, angleLe2 r r_max := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hmS, hm⟩ := ih hs (fun r hr ↦ hnn r (Finset.mem_insert_of_mem hr))
      rcases angleLe2_total a m with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with hreq | hrs
        · rw [hreq]
          exact ham
        · exact hm r hrs
      · refine ⟨a, Finset.mem_insert_self a s, fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with hreq | hrs
        · rw [hreq]
          exact angleLe2_refl a
        · exact angleLe2_trans (hnn r hr) (hnn m (Finset.mem_insert_of_mem hmS))
            (hnn a (Finset.mem_insert_self a s)) (hm r hrs) hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨a, Finset.mem_insert_self a s, fun r hr ↦ ?_⟩
      rw [hs] at hr
      rcases Finset.mem_insert.mp hr with hreq | hmem
      · rw [hreq]
        exact angleLe2_refl a
      · exact absurd hmem (Finset.notMem_empty r)

/-- Existence of an element of minimal angle in a nonempty finite set of nonnegative non-zero
row vectors. -/
lemma exists_min_angleLe2 {S : Finset RowVec2} (hS : S.Nonempty)
    (hnn : ∀ r ∈ S, IsNonnegNonZero2 r) :
    ∃ r_min ∈ S, ∀ r ∈ S, angleLe2 r_min r := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hmS, hm⟩ := ih hs (fun r hr ↦ hnn r (Finset.mem_insert_of_mem hr))
      rcases angleLe2_total a m with ham | hma
      · refine ⟨a, Finset.mem_insert_self a s, fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with hreq | hrs
        · rw [hreq]
          exact angleLe2_refl a
        · exact angleLe2_trans (hnn a (Finset.mem_insert_self a s))
            (hnn m (Finset.mem_insert_of_mem hmS)) (hnn r hr) ham (hm r hrs)
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hr with hreq | hrs
        · rw [hreq]
          exact hma
        · exact hm r hrs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨a, Finset.mem_insert_self a s, fun r hr ↦ ?_⟩
      rw [hs] at hr
      rcases Finset.mem_insert.mp hr with hreq | hmem
      · rw [hreq]
        exact angleLe2_refl a
      · exact absurd hmem (Finset.notMem_empty r)

/-- Non-zero action row vectors in the first state of `F`. -/
def ProductFamily2.nonZeroRows1 (F : ProductFamily2) : Finset RowVec2 :=
  F.rows1.filter IsNonZeroRow2

/-- Non-zero action row vectors in the second state of `F`. -/
def ProductFamily2.nonZeroRows2 (F : ProductFamily2) : Finset RowVec2 :=
  F.rows2.filter IsNonZeroRow2

/-- All non-zero action row vectors across both states of `F`. -/
def ProductFamily2.allNonZeroRows (F : ProductFamily2) : Finset RowVec2 :=
  F.nonZeroRows1 ∪ F.nonZeroRows2

lemma ProductFamily2.nonZeroRows1_isNonnegNonZero2 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ F.nonZeroRows1) : IsNonnegNonZero2 r := by
  rw [ProductFamily2.nonZeroRows1, Finset.mem_filter] at hr
  exact (F.rows1_substoch r hr.1).isNonnegNonZero2 hr.2

lemma ProductFamily2.nonZeroRows2_isNonnegNonZero2 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ F.nonZeroRows2) : IsNonnegNonZero2 r := by
  rw [ProductFamily2.nonZeroRows2, Finset.mem_filter] at hr
  exact (F.rows2_substoch r hr.1).isNonnegNonZero2 hr.2

lemma ProductFamily2.allNonZeroRows_isNonnegNonZero2 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ F.allNonZeroRows) : IsNonnegNonZero2 r := by
  rcases Finset.mem_union.mp hr with h1 | h2
  · exact F.nonZeroRows1_isNonnegNonZero2 h1
  · exact F.nonZeroRows2_isNonnegNonZero2 h2

/-- A non-zero row vector `r` is a kernel line direction of `F` if `r` spans the kernel of some
singular matrix `mkMat2 r₁ r₂` in the product family `F`. -/
def IsKernelLineDir (F : ProductFamily2) (r : RowVec2) : Prop :=
  IsNonZeroRow2 r ∧
    ((r ∈ F.rows1 ∧ (0, 0) ∈ F.rows2) ∨
     ((0, 0) ∈ F.rows1 ∧ r ∈ F.rows2) ∨
     (r ∈ F.rows1 ∧ ∃ r₂ ∈ F.rows2, IsNonZeroRow2 r₂ ∧ r.1 * r₂.2 = r₂.1 * r.2))

instance instDecidableIsKernelLineDir (F : ProductFamily2) (r : RowVec2) :
    Decidable (IsKernelLineDir F r) :=
  inferInstanceAs (Decidable (r ≠ (0, 0) ∧
    ((r ∈ F.rows1 ∧ (0, 0) ∈ F.rows2) ∨
     ((0, 0) ∈ F.rows1 ∧ r ∈ F.rows2) ∨
     (r ∈ F.rows1 ∧ ∃ r₂ ∈ F.rows2, r₂ ≠ (0, 0) ∧ r.1 * r₂.2 = r₂.1 * r.2))))

/-- Finite set of kernel line directions of `F`. -/
def ProductFamily2.kernelLineDirs (F : ProductFamily2) : Finset RowVec2 :=
  F.allNonZeroRows.filter (IsKernelLineDir F)

lemma ProductFamily2.mem_kernelLineDirs_iff (F : ProductFamily2) (r : RowVec2) :
    r ∈ F.kernelLineDirs ↔ IsKernelLineDir F r := by
  rw [ProductFamily2.kernelLineDirs, Finset.mem_filter, ProductFamily2.allNonZeroRows,
    Finset.mem_union, ProductFamily2.nonZeroRows1, Finset.mem_filter,
    ProductFamily2.nonZeroRows2, Finset.mem_filter]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h.2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨h1, h.1⟩
    · exact Or.inr ⟨h2, h.1⟩
    · exact Or.inl ⟨h1, h.1⟩

lemma ProductFamily2.kernelLineDirs_isNonnegNonZero2 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ F.kernelLineDirs) : IsNonnegNonZero2 r := by
  rw [ProductFamily2.kernelLineDirs, Finset.mem_filter] at hr
  exact F.allNonZeroRows_isNonnegNonZero2 hr.1

/-- Every singular pair `(r₁, r₂) ∈ F.rows1 ×ˢ F.rows2` (when `(0, 0)` is not in both row sets)
yields a kernel line direction `r ∈ F.kernelLineDirs` annihilating any common kernel vector. -/
lemma exists_kernelLineDir_of_singular (F : ProductFamily2)
    (hnotboth : ¬ ((0, 0) ∈ F.rows1 ∧ (0, 0) ∈ F.rows2))
    {r₁ r₂ : RowVec2} (hr₁ : r₁ ∈ F.rows1) (hr₂ : r₂ ∈ F.rows2)
    (hsing : r₁.1 * r₂.2 = r₂.1 * r₁.2) :
    ∃ r ∈ F.kernelLineDirs, ∀ v : Fin 2 → ℝ,
      evalRow2 r₁ v = 0 → evalRow2 r₂ v = 0 → evalRow2 r v = 0 := by
  by_cases h1z : r₁ = (0, 0)
  · subst h1z
    have h2nz : IsNonZeroRow2 r₂ := fun h2z ↦ hnotboth ⟨hr₁, h2z ▸ hr₂⟩
    refine ⟨r₂, (F.mem_kernelLineDirs_iff r₂).mpr ⟨h2nz, Or.inr (Or.inl ⟨hr₁, hr₂⟩)⟩, ?_⟩
    exact fun _ _ hv2 ↦ hv2
  · by_cases h2z : r₂ = (0, 0)
    · subst h2z
      refine ⟨r₁, (F.mem_kernelLineDirs_iff r₁).mpr ⟨h1z, Or.inl ⟨hr₁, hr₂⟩⟩, ?_⟩
      exact fun _ hv1 _ ↦ hv1
    · refine ⟨r₁, (F.mem_kernelLineDirs_iff r₁).mpr
        ⟨h1z, Or.inr (Or.inr ⟨hr₁, r₂, hr₂, h2z, hsing⟩)⟩, ?_⟩
      exact fun _ hv1 _ ↦ hv1

/-- If `r ∈ F.kernelLineDirs` and `0 ≤ evalRow2 r v` on `Q₂`, then `0 ≤ pfrMax2 F v`. -/
lemma pfrMax2_nonneg_of_kernelLineDir_Q2 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ F.kernelLineDirs) {v : Fin 2 → ℝ} (hv : InQ2 v) (hnonneg : 0 ≤ evalRow2 r v) :
    0 ≤ pfrMax2 F v := by
  have hkd := (F.mem_kernelLineDirs_iff r).mp hr
  have hrnn := F.kernelLineDirs_isNonnegNonZero2 hr
  rcases hkd.2 with ⟨hr1, h02⟩ | ⟨h01, hr2⟩ | ⟨hr1, r₂, hr2, hr2nz, heq⟩
  · intro i
    fin_cases i
    · exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr1)
    · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
      rw [← evalRow2_zero_row v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) h02
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
      rw [← evalRow2_zero_row v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) h01
    · exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr2)
  · have hr2nn : IsNonnegNonZero2 r₂ := (F.rows2_substoch r₂ hr2).isNonnegNonZero2 hr2nz
    have hang : angleLe2 r r₂ := le_of_eq heq.symm
    have h2nonneg : 0 ≤ evalRow2 r₂ v := evalRow2_nonneg_of_angleLe2 hrnn hr2nn hang hv hnonneg
    intro i
    fin_cases i
    · exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr1)
    · exact h2nonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr2)

/-- If `r ∈ F.kernelLineDirs` and `0 ≤ evalRow2 r v` on `Q₄`, then `0 ≤ pfrMax2 F v`. -/
lemma pfrMax2_nonneg_of_kernelLineDir_Q4 (F : ProductFamily2) {r : RowVec2}
    (hr : r ∈ F.kernelLineDirs) {v : Fin 2 → ℝ} (hv : InQ4 v) (hnonneg : 0 ≤ evalRow2 r v) :
    0 ≤ pfrMax2 F v := by
  have hkd := (F.mem_kernelLineDirs_iff r).mp hr
  have hrnn := F.kernelLineDirs_isNonnegNonZero2 hr
  rcases hkd.2 with ⟨hr1, h02⟩ | ⟨h01, hr2⟩ | ⟨hr1, r₂, hr2, hr2nz, heq⟩
  · intro i
    fin_cases i
    · exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr1)
    · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
      rw [← evalRow2_zero_row v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) h02
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
      rw [← evalRow2_zero_row v]
      exact Finset.le_sup' (fun s ↦ evalRow2 s v) h01
    · exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr2)
  · have hr2nn : IsNonnegNonZero2 r₂ := (F.rows2_substoch r₂ hr2).isNonnegNonZero2 hr2nz
    have hang : angleLe2 r₂ r := le_of_eq heq
    have h2nonneg : 0 ≤ evalRow2 r₂ v :=
      evalRow2_nonneg_of_angleLe2_Q4 hr2nn hrnn hang hv hnonneg
    intro i
    fin_cases i
    · exact hnonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr1)
    · exact h2nonneg.trans (Finset.le_sup' (fun s ↦ evalRow2 s v) hr2)

/-- If every `γ ∈ F.allNonZeroRows` satisfies `evalRow2 γ v < 0`, then `pfrMax2 F v ≤ 0`. -/
lemma pfrMax2_nonpos_of_allNonZeroRows_neg (F : ProductFamily2) {v : Fin 2 → ℝ}
    (hall : ∀ γ ∈ F.allNonZeroRows, evalRow2 γ v < 0) : pfrMax2 F v ≤ 0 := by
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, pfrMax2_apply_zero, Pi.zero_apply]
    refine Finset.sup'_le F.rows1_nonempty _ fun r hr ↦ ?_
    by_cases hrz : r = (0, 0)
    · subst hrz; simp
    · have hmem : r ∈ F.allNonZeroRows :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hrz⟩)
      exact le_of_lt (hall r hmem)
  · simp only [Fin.mk_one, pfrMax2_apply_one, Pi.zero_apply]
    refine Finset.sup'_le F.rows2_nonempty _ fun r hr ↦ ?_
    by_cases hrz : r = (0, 0)
    · subst hrz; simp
    · have hmem : r ∈ F.allNonZeroRows :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, hrz⟩)
      exact le_of_lt (hall r hmem)

end Papers.arxiv_2502_19923
