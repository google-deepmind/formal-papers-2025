module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lunji Song, Zilan Cheng, Juan Diego
   Toscano, Li-Lian Wang, "Explicit Construction of Approximate Kolmogorov Superpositions with
   C2 Smoothness", arXiv:2508.04392, https://arxiv.org/abs/2508.04392. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04392.ShapeFunctions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise `C²` Generating Function `φ` (Lemma 2.1)

Formalization of the piecewise `C²` strictly increasing generating function `phi` from Section 2 of
*Explicit Construction of Approximate Kolmogorov Superpositions with C2 Smoothness*
(`arXiv:2508.04392v2`), glued from `shapeS` on gaps `G^j` and `shapeP` on intervals `I^j`.

## Main declarations

* `phi`, `phiDeriv`, `phiDeriv2`: the piecewise generating function and its explicit first and
  second derivatives.
* `phi_contDiff`, `phi_strictMono`, `phi_image_blockSet`: `C²` smoothness, strict monotonicity,
  and block surjectivity (Lemma 2.1(i)).
* `phi_gridT`, `phi_gridTDelta`, `deriv_phi_gridT`, `deriv_phi_gridTDelta`,
  `iteratedDeriv_two_phi_gridT`, `iteratedDeriv_two_phi_gridTDelta`: exact knot values and
  vanishing first and second derivatives at `t_j` and `t_j^δ` (Eq. (2.9)).
* `phi_le_on_gap`, `abs_deriv_phi_le_on_gap`, `abs_iteratedDeriv_two_phi_le_on_gap`,
  `phi_le_on_interval`, `abs_deriv_phi_le_on_interval`, `abs_iteratedDeriv_two_phi_le_on_interval`:
  piecewise bounds on `G^j` and `I^j` (Lemma 2.1(ii), Eqs. (2.10)–(2.11)).

## Source correspondence

* Eq. (2.8): `phi`, `phi_eq_gap`, `phi_eq_interval`.
* Lemma 2.1 (`Shape-Lemma0`): `phi_contDiff`, `phi_strictMono`, `phi_image_blockSet`,
  `phi_gridT`, `phi_gridTDelta`, `deriv_phi_gridT`, `deriv_phi_gridTDelta`,
  `iteratedDeriv_two_phi_gridT`, `iteratedDeriv_two_phi_gridTDelta`, and the bounds above.

## Formalization Notes

None for Lemma 2.1.
-/

public section

namespace Papers.arxiv_2508_04392

open Set Filter
open scoped ContDiff Topology

/-- Piecewise `C²` generating function `φ` constructed from `shapeS` on gaps and `shapeP` on
intervals. -/
@[nolint defsWithUnderscore]
noncomputable def phi (N : ℕ) (ν t : ℝ) : ℝ :=
  let j : ℤ := ⌊t * (N : ℝ)⌋
  if t - gridT N j ≤ gridGap N then
    gridT N j + ν * shapeS ((t - gridT N j) / gridGap N)
  else
    gridT N j + ν + (gridStep N - ν) *
      shapeP ((t - gridTDelta N j) / (gridStep N - gridGap N))

theorem phi_def :
    phi = fun (N : ℕ) ν t ↦
      let j : ℤ := ⌊t * (N : ℝ)⌋
      if t - gridT N j ≤ gridGap N then
        gridT N j + ν * shapeS ((t - gridT N j) / gridGap N)
      else
        gridT N j + ν + (gridStep N - ν) *
          shapeP ((t - gridTDelta N j) / (gridStep N - gridGap N)) := by rfl

theorem phi_apply (N : ℕ) (ν t : ℝ) :
    phi N ν t =
      if t - gridT N ⌊t * (N : ℝ)⌋ ≤ gridGap N then
        gridT N ⌊t * (N : ℝ)⌋ + ν * shapeS ((t - gridT N ⌊t * (N : ℝ)⌋) / gridGap N)
      else
        gridT N ⌊t * (N : ℝ)⌋ + ν + (gridStep N - ν) *
          shapeP ((t - gridTDelta N ⌊t * (N : ℝ)⌋) / (gridStep N - gridGap N)) := by rfl

/-- Explicit first derivative of `phi`. -/
@[nolint defsWithUnderscore]
noncomputable def phiDeriv (N : ℕ) (ν t : ℝ) : ℝ :=
  let j : ℤ := ⌊t * (N : ℝ)⌋
  if t - gridT N j ≤ gridGap N then
    (ν / gridGap N) * (1 - Real.cos (2 * Real.pi * ((t - gridT N j) / gridGap N)))
  else
    ((gridStep N - ν) / (gridStep N - gridGap N)) *
      (30 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) ^ 2 *
        (1 - (t - gridTDelta N j) / (gridStep N - gridGap N)) ^ 2)

theorem phiDeriv_def :
    phiDeriv = fun (N : ℕ) ν t ↦
      let j : ℤ := ⌊t * (N : ℝ)⌋
      if t - gridT N j ≤ gridGap N then
        (ν / gridGap N) * (1 - Real.cos (2 * Real.pi * ((t - gridT N j) / gridGap N)))
      else
        ((gridStep N - ν) / (gridStep N - gridGap N)) *
          (30 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) ^ 2 *
            (1 - (t - gridTDelta N j) / (gridStep N - gridGap N)) ^ 2) := by rfl

theorem phiDeriv_apply (N : ℕ) (ν t : ℝ) :
    phiDeriv N ν t =
      if t - gridT N ⌊t * (N : ℝ)⌋ ≤ gridGap N then
        (ν / gridGap N) *
          (1 - Real.cos (2 * Real.pi * ((t - gridT N ⌊t * (N : ℝ)⌋) / gridGap N)))
      else
        ((gridStep N - ν) / (gridStep N - gridGap N)) *
          (30 * ((t - gridTDelta N ⌊t * (N : ℝ)⌋) / (gridStep N - gridGap N)) ^ 2 *
            (1 - (t - gridTDelta N ⌊t * (N : ℝ)⌋) / (gridStep N - gridGap N)) ^ 2) := by rfl

/-- Explicit second derivative of `phi`. -/
@[nolint defsWithUnderscore]
noncomputable def phiDeriv2 (N : ℕ) (ν t : ℝ) : ℝ :=
  let j : ℤ := ⌊t * (N : ℝ)⌋
  if t - gridT N j ≤ gridGap N then
    (2 * Real.pi * ν / gridGap N ^ 2) *
      Real.sin (2 * Real.pi * ((t - gridT N j) / gridGap N))
  else
    ((gridStep N - ν) / (gridStep N - gridGap N) ^ 2) *
      (60 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) *
        ((t - gridTDelta N j) / (gridStep N - gridGap N) - 1) *
        (2 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) - 1))

theorem phiDeriv2_def :
    phiDeriv2 = fun (N : ℕ) ν t ↦
      let j : ℤ := ⌊t * (N : ℝ)⌋
      if t - gridT N j ≤ gridGap N then
        (2 * Real.pi * ν / gridGap N ^ 2) *
          Real.sin (2 * Real.pi * ((t - gridT N j) / gridGap N))
      else
        ((gridStep N - ν) / (gridStep N - gridGap N) ^ 2) *
          (60 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) *
            ((t - gridTDelta N j) / (gridStep N - gridGap N) - 1) *
            (2 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) - 1)) := by rfl

theorem phiDeriv2_apply (N : ℕ) (ν t : ℝ) :
    phiDeriv2 N ν t =
      if t - gridT N ⌊t * (N : ℝ)⌋ ≤ gridGap N then
        (2 * Real.pi * ν / gridGap N ^ 2) *
          Real.sin (2 * Real.pi * ((t - gridT N ⌊t * (N : ℝ)⌋) / gridGap N))
      else
        ((gridStep N - ν) / (gridStep N - gridGap N) ^ 2) *
          (60 * ((t - gridTDelta N ⌊t * (N : ℝ)⌋) / (gridStep N - gridGap N)) *
            ((t - gridTDelta N ⌊t * (N : ℝ)⌋) / (gridStep N - gridGap N) - 1) *
            (2 * ((t - gridTDelta N ⌊t * (N : ℝ)⌋) / (gridStep N - gridGap N)) - 1)) := by rfl

private noncomputable def gapBranch (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  gridT N j + ν * shapeS ((t - gridT N j) / gridGap N)

private noncomputable def gapBranchD1 (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  (ν / gridGap N) * (1 - Real.cos (2 * Real.pi * ((t - gridT N j) / gridGap N)))

private noncomputable def gapBranchD2 (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  (2 * Real.pi * ν / gridGap N ^ 2) * Real.sin (2 * Real.pi * ((t - gridT N j) / gridGap N))

private noncomputable def intBranch (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  gridT N j + ν + (gridStep N - ν) *
    shapeP ((t - gridTDelta N j) / (gridStep N - gridGap N))

private noncomputable def intBranchD1 (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  ((gridStep N - ν) / (gridStep N - gridGap N)) *
    (30 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) ^ 2 *
      (1 - (t - gridTDelta N j) / (gridStep N - gridGap N)) ^ 2)

private noncomputable def intBranchD2 (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  ((gridStep N - ν) / (gridStep N - gridGap N) ^ 2) *
    (60 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) *
      ((t - gridTDelta N j) / (gridStep N - gridGap N) - 1) *
      (2 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) - 1))

private lemma gap_floor_and_sub_le {N : ℕ} (hN : 2 ≤ N) {j : ℤ} {t : ℝ}
    (ht : t ∈ gapSet N j) :
    ⌊t * (N : ℝ)⌋ = j ∧ t - gridT N j ≤ gridGap N := by
  rw [gapSet_apply] at ht
  exact ⟨floor_mul_eq_of_Ico (by omega) ht.1 (ht.2.trans_lt (gridTDelta_lt_gridT_succ hN j)),
    by linarith [ht.2, gridTDelta_apply N j]⟩

private lemma phi_eq_gapBranch_of_gap {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) {j : ℤ} {t : ℝ}
    (ht : t ∈ gapSet N j) : phi N ν t = gapBranch N ν j t := by
  rcases gap_floor_and_sub_le hN ht with ⟨hfl, hcond⟩
  simp only [phi_apply, hfl, hcond, ↓reduceIte, gapBranch]

private lemma phiDeriv_eq_gapBranchD1_of_gap {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) {j : ℤ} {t : ℝ}
    (ht : t ∈ gapSet N j) : phiDeriv N ν t = gapBranchD1 N ν j t := by
  rcases gap_floor_and_sub_le hN ht with ⟨hfl, hcond⟩
  simp only [phiDeriv_apply, hfl, hcond, ↓reduceIte, gapBranchD1]

private lemma phiDeriv2_eq_gapBranchD2_of_gap {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) {j : ℤ} {t : ℝ}
    (ht : t ∈ gapSet N j) : phiDeriv2 N ν t = gapBranchD2 N ν j t := by
  rcases gap_floor_and_sub_le hN ht with ⟨hfl, hcond⟩
  simp only [phiDeriv2_apply, hfl, hcond, ↓reduceIte, gapBranchD2]

private lemma gridT_succ_sub_gridTDelta_div {N : ℕ} (hN : 2 ≤ N) (j : ℤ) :
    (gridT N (j + 1) - gridTDelta N j) / (gridStep N - gridGap N) = 1 := by
  have hhδ : gridStep N - gridGap N ≠ 0 := (sub_pos.mpr (gridGap_lt_gridStep hN)).ne'
  rw [gridTDelta_apply, gridT_add_one,
    show gridT N j + gridStep N - (gridT N j + gridGap N) = gridStep N - gridGap N by ring,
    div_self hhδ]

private lemma interval_open_floor_and_not_le {N : ℕ} (hN : 1 ≤ N) {j : ℤ} {t : ℝ}
    (ht1 : gridTDelta N j < t) (ht2 : t < gridT N (j + 1)) :
    ⌊t * (N : ℝ)⌋ = j ∧ ¬ t - gridT N j ≤ gridGap N :=
  ⟨floor_mul_eq_of_Ico hN ((gridT_lt_gridTDelta hN j).le.trans ht1.le) ht2,
    by linarith [ht1, gridTDelta_apply N j]⟩

private lemma phi_eq_intBranch_of_interval {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) {j : ℤ} {t : ℝ}
    (ht : t ∈ intervalSet N j) : phi N ν t = intBranch N ν j t := by
  rw [intervalSet_apply] at ht
  have hδne : gridGap N ≠ 0 := (gridGap_pos (by omega : 1 ≤ N)).ne'
  rcases eq_or_lt_of_le ht.1 with rfl | ht1
  · rw [phi_eq_gapBranch_of_gap hN ν ⟨(gridT_lt_gridTDelta (by omega : 1 ≤ N) j).le, le_rfl⟩]
    dsimp only [gapBranch, intBranch]
    rw [gridTDelta_apply, add_sub_cancel_left, div_self hδne, shapeS_one,
      sub_self, zero_div, shapeP_zero]
    ring
  rcases eq_or_lt_of_le ht.2 with rfl | ht2
  · rw [phi_eq_gapBranch_of_gap hN ν
      ⟨le_rfl, (gridT_lt_gridTDelta (by omega : 1 ≤ N) (j + 1)).le⟩]
    dsimp only [gapBranch, intBranch]
    rw [sub_self, zero_div, shapeS_zero, gridT_succ_sub_gridTDelta_div hN j, shapeP_one,
      gridT_add_one]
    ring
  rcases interval_open_floor_and_not_le (by omega : 1 ≤ N) ht1 ht2 with ⟨hfl, hnot⟩
  simp only [phi_apply, hfl, hnot, ↓reduceIte, intBranch]

private lemma phiDeriv_eq_intBranchD1_of_interval {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) {j : ℤ} {t : ℝ}
    (ht : t ∈ intervalSet N j) : phiDeriv N ν t = intBranchD1 N ν j t := by
  rw [intervalSet_apply] at ht
  have hδne : gridGap N ≠ 0 := (gridGap_pos (by omega : 1 ≤ N)).ne'
  rcases eq_or_lt_of_le ht.1 with rfl | ht1
  · rw [phiDeriv_eq_gapBranchD1_of_gap hN ν
      ⟨(gridT_lt_gridTDelta (by omega : 1 ≤ N) j).le, le_rfl⟩]
    dsimp only [gapBranchD1, intBranchD1]
    rw [gridTDelta_apply, add_sub_cancel_left, div_self hδne, sub_self, zero_div]
    simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht2
  · rw [phiDeriv_eq_gapBranchD1_of_gap hN ν
      ⟨le_rfl, (gridT_lt_gridTDelta (by omega : 1 ≤ N) (j + 1)).le⟩]
    dsimp only [gapBranchD1, intBranchD1]
    rw [sub_self, zero_div, gridT_succ_sub_gridTDelta_div hN j]
    simp
  rcases interval_open_floor_and_not_le (by omega : 1 ≤ N) ht1 ht2 with ⟨hfl, hnot⟩
  simp only [phiDeriv_apply, hfl, hnot, ↓reduceIte, intBranchD1]

private lemma phiDeriv2_eq_intBranchD2_of_interval {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) {j : ℤ} {t : ℝ}
    (ht : t ∈ intervalSet N j) : phiDeriv2 N ν t = intBranchD2 N ν j t := by
  rw [intervalSet_apply] at ht
  have hδne : gridGap N ≠ 0 := (gridGap_pos (by omega : 1 ≤ N)).ne'
  rcases eq_or_lt_of_le ht.1 with rfl | ht1
  · rw [phiDeriv2_eq_gapBranchD2_of_gap hN ν
      ⟨(gridT_lt_gridTDelta (by omega : 1 ≤ N) j).le, le_rfl⟩]
    dsimp only [gapBranchD2, intBranchD2]
    rw [gridTDelta_apply, add_sub_cancel_left, div_self hδne, sub_self, zero_div]
    simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht2
  · rw [phiDeriv2_eq_gapBranchD2_of_gap hN ν
      ⟨le_rfl, (gridT_lt_gridTDelta (by omega : 1 ≤ N) (j + 1)).le⟩]
    dsimp only [gapBranchD2, intBranchD2]
    rw [sub_self, zero_div, gridT_succ_sub_gridTDelta_div hN j]
    simp
  rcases interval_open_floor_and_not_le (by omega : 1 ≤ N) ht1 ht2 with ⟨hfl, hnot⟩
  simp only [phiDeriv2_apply, hfl, hnot, ↓reduceIte, intBranchD2]

private lemma hasDerivAt_gapBranch (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) :
    HasDerivAt (gapBranch N ν j) (gapBranchD1 N ν j t) t := by
  unfold gapBranch gapBranchD1
  have hlin : HasDerivAt (fun w : ℝ ↦ (w - gridT N j) / gridGap N) (1 / gridGap N) t :=
    ((hasDerivAt_id' t).sub_const (gridT N j)).div_const (gridGap N)
  have hS := (hasDerivAt_shapeS ((t - gridT N j) / gridGap N)).comp t hlin
  exact ((hS.const_mul ν).const_add (gridT N j)).congr_deriv (by ring)

private lemma hasDerivAt_gapBranchD1 (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) :
    HasDerivAt (gapBranchD1 N ν j) (gapBranchD2 N ν j t) t := by
  unfold gapBranchD1 gapBranchD2
  have hlin : HasDerivAt (fun w : ℝ ↦ 2 * Real.pi * ((w - gridT N j) / gridGap N))
      (2 * Real.pi * (1 / gridGap N)) t :=
    (((hasDerivAt_id' t).sub_const (gridT N j)).div_const (gridGap N)).const_mul (2 * Real.pi)
  have hcos := (hasDerivAt_const t (1 : ℝ)).sub hlin.cos
  exact (hcos.const_mul (ν / gridGap N)).congr_deriv (by ring)

private lemma hasDerivAt_intBranch (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) :
    HasDerivAt (intBranch N ν j) (intBranchD1 N ν j t) t := by
  unfold intBranch intBranchD1
  have hlin : HasDerivAt (fun w : ℝ ↦ (w - gridTDelta N j) / (gridStep N - gridGap N))
      (1 / (gridStep N - gridGap N)) t :=
    ((hasDerivAt_id' t).sub_const (gridTDelta N j)).div_const (gridStep N - gridGap N)
  have hP := (hasDerivAt_shapeP ((t - gridTDelta N j) / (gridStep N - gridGap N))).comp t hlin
  exact ((hP.const_mul (gridStep N - ν)).const_add (gridT N j + ν)).congr_deriv (by ring)

private lemma hasDerivAt_intBranchD1 (N : ℕ) (ν : ℝ) (j : ℤ) (t : ℝ) :
    HasDerivAt (intBranchD1 N ν j) (intBranchD2 N ν j t) t := by
  set c : ℝ := gridStep N - gridGap N
  have hfn : intBranchD1 N ν j =
      fun w ↦ ((gridStep N - ν) / c) * (deriv shapeP ∘ fun u ↦ (u - gridTDelta N j) / c) w := by
    ext w
    simp [intBranchD1, deriv_shapeP, c]
  rw [hfn]
  have hlin : HasDerivAt (fun w : ℝ ↦ (w - gridTDelta N j) / c) (1 / c) t :=
    ((hasDerivAt_id' t).sub_const (gridTDelta N j)).div_const c
  have hP2 := (hasDerivAt_deriv_shapeP ((t - gridTDelta N j) / c)).comp t hlin
  refine (hP2.const_mul ((gridStep N - ν) / c)).congr_deriv ?_
  simp only [intBranchD2, c, div_eq_mul_inv, ← inv_pow]
  ring

private lemma hasDerivAt_of_piecewise {N : ℕ} {F F' : ℝ → ℝ}
    {g g' i i' : ℤ → ℝ → ℝ} (hN : 2 ≤ N)
    (hg_eq : ∀ j, EqOn F (g j) (gapSet N j))
    (hi_eq : ∀ j, EqOn F (i j) (intervalSet N j))
    (hg'_eq : ∀ j, EqOn F' (g' j) (gapSet N j))
    (hi'_eq : ∀ j, EqOn F' (i' j) (intervalSet N j))
    (hg : ∀ j t, HasDerivAt (g j) (g' j t) t)
    (hi : ∀ j t, HasDerivAt (i j) (i' j t) t)
    (t : ℝ) : HasDerivAt F (F' t) t := by
  rcases gridT_floor_bounds (by omega : 1 ≤ N) t with ⟨ht_ge, ht_lt⟩
  generalize ⌊t * (N : ℝ)⌋ = j at ht_ge ht_lt
  have hδ : gridT N j < gridTDelta N j := gridT_lt_gridTDelta (by omega : 1 ≤ N) j
  have hδsucc : gridTDelta N j < gridT N (j + 1) := gridTDelta_lt_gridT_succ hN j
  have hδpred : gridTDelta N (j - 1) < gridT N j := by
    simpa using gridTDelta_lt_gridT_succ hN (j - 1)
  rcases eq_or_lt_of_le ht_ge with rfl | ht_gt
  · have hleft : HasDerivWithinAt F (F' (gridT N j)) (Iic (gridT N j)) (gridT N j) := by
      have hmem : gridT N j ∈ intervalSet N (j - 1) := ⟨hδpred.le, by rw [sub_add_cancel]⟩
      rw [hi'_eq (j - 1) hmem]
      refine (hi (j - 1) (gridT N j)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hi_eq (j - 1) hmem)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hδpred), self_mem_nhdsWithin] with x hx1 hx2
      exact hi_eq (j - 1) ⟨le_of_lt hx1, by simpa [sub_add_cancel] using hx2⟩
    have hright : HasDerivWithinAt F (F' (gridT N j)) (Ici (gridT N j)) (gridT N j) := by
      have hmem : gridT N j ∈ gapSet N j := ⟨le_rfl, hδ.le⟩
      rw [hg'_eq j hmem]
      refine (hg j (gridT N j)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hg_eq j hmem)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ), self_mem_nhdsWithin] with x hx1 hx2
      exact hg_eq j ⟨hx2, le_of_lt hx1⟩
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  rcases lt_trichotomy t (gridTDelta N j) with ht_gap | rfl | ht_int
  · have hmem : t ∈ gapSet N j := ⟨ht_gt.le, ht_gap.le⟩
    rw [hg'_eq j hmem]
    refine (hg j t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_gt ht_gap] with x hx
    exact hg_eq j ⟨hx.1.le, hx.2.le⟩
  · have hleft : HasDerivWithinAt F (F' (gridTDelta N j))
        (Iic (gridTDelta N j)) (gridTDelta N j) := by
      have hmem : gridTDelta N j ∈ gapSet N j := ⟨hδ.le, le_rfl⟩
      rw [hg'_eq j hmem]
      refine (hg j (gridTDelta N j)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hg_eq j hmem)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hδ), self_mem_nhdsWithin] with x hx1 hx2
      exact hg_eq j ⟨le_of_lt hx1, hx2⟩
    have hright : HasDerivWithinAt F (F' (gridTDelta N j))
        (Ici (gridTDelta N j)) (gridTDelta N j) := by
      have hmem : gridTDelta N j ∈ intervalSet N j := ⟨le_rfl, hδsucc.le⟩
      rw [hi'_eq j hmem]
      refine (hi j (gridTDelta N j)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hi_eq j hmem)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδsucc), self_mem_nhdsWithin] with x hx1 hx2
      exact hi_eq j ⟨hx2, le_of_lt hx1⟩
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · have hmem : t ∈ intervalSet N j := ⟨ht_int.le, ht_lt.le⟩
    rw [hi'_eq j hmem]
    refine (hi j t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_int ht_lt] with x hx
    exact hi_eq j ⟨hx.1.le, hx.2.le⟩

private lemma continuous_of_piecewise {N : ℕ} {F : ℝ → ℝ} {g i : ℤ → ℝ → ℝ} (hN : 2 ≤ N)
    (hg_eq : ∀ j, EqOn F (g j) (gapSet N j))
    (hi_eq : ∀ j, EqOn F (i j) (intervalSet N j))
    (hg : ∀ j, Continuous (g j))
    (hi : ∀ j, Continuous (i j)) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases gridT_floor_bounds (by omega : 1 ≤ N) t with ⟨ht_ge, ht_lt⟩
  generalize ⌊t * (N : ℝ)⌋ = j at ht_ge ht_lt
  have hδ : gridT N j < gridTDelta N j := gridT_lt_gridTDelta (by omega : 1 ≤ N) j
  have hδsucc : gridTDelta N j < gridT N (j + 1) := gridTDelta_lt_gridT_succ hN j
  have hδpred : gridTDelta N (j - 1) < gridT N j := by
    simpa using gridTDelta_lt_gridT_succ hN (j - 1)
  rcases eq_or_lt_of_le ht_ge with rfl | ht_gt
  · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · have hmem : gridT N j ∈ intervalSet N (j - 1) := ⟨hδpred.le, by rw [sub_add_cancel]⟩
      refine (hi (j - 1)).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
        (hi_eq (j - 1) hmem)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hδpred), self_mem_nhdsWithin] with x hx1 hx2
      exact hi_eq (j - 1) ⟨le_of_lt hx1, by simpa [sub_add_cancel] using hx2⟩
    · have hmem : gridT N j ∈ gapSet N j := ⟨le_rfl, hδ.le⟩
      refine (hg j).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hg_eq j hmem)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ), self_mem_nhdsWithin] with x hx1 hx2
      exact hg_eq j ⟨hx2, le_of_lt hx1⟩
  rcases lt_trichotomy t (gridTDelta N j) with ht_gap | rfl | ht_int
  · refine (hg j).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_gt ht_gap] with x hx
    exact hg_eq j ⟨hx.1.le, hx.2.le⟩
  · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · have hmem : gridTDelta N j ∈ gapSet N j := ⟨hδ.le, le_rfl⟩
      refine (hg j).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hg_eq j hmem)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hδ), self_mem_nhdsWithin] with x hx1 hx2
      exact hg_eq j ⟨le_of_lt hx1, hx2⟩
    · have hmem : gridTDelta N j ∈ intervalSet N j := ⟨le_rfl, hδsucc.le⟩
      refine (hi j).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hi_eq j hmem)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδsucc), self_mem_nhdsWithin] with x hx1 hx2
      exact hi_eq j ⟨hx2, le_of_lt hx1⟩
  · refine (hi j).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_int ht_lt] with x hx
    exact hi_eq j ⟨hx.1.le, hx.2.le⟩

/-- Formula for `phi` on the gap `G^j = [t_j, t_j^δ]`. -/
theorem phi_eq_gap {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) {j : ℤ} {t : ℝ} (ht : t ∈ gapSet N j) :
    phi N ν t = gridT N j + ν * shapeS ((t - gridT N j) / gridGap N) :=
  phi_eq_gapBranch_of_gap hN ν ht

/-- Formula for `phi` on the interval `I^j = [t_j^δ, t_{j+1}]`. -/
theorem phi_eq_interval {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) {j : ℤ} {t : ℝ}
    (ht : t ∈ intervalSet N j) :
    phi N ν t = gridT N j + ν + (gridStep N - ν) *
      shapeP ((t - gridTDelta N j) / (gridStep N - gridGap N)) :=
  phi_eq_intBranch_of_interval hN ν ht

/-- Translation of `phi` by one grid step `h`. -/
theorem phi_add_gridStep (N : ℕ) (ν t : ℝ) :
    phi N ν (t + gridStep N) = phi N ν t + gridStep N := by
  by_cases hN : N = 0
  · subst hN
    simp [gridStep_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hmul : (t + gridStep N) * (N : ℝ) = t * (N : ℝ) + 1 := by
    rw [gridStep_apply]
    field_simp [hNpos.ne']
  have hfl : ⌊(t + gridStep N) * (N : ℝ)⌋ = ⌊t * (N : ℝ)⌋ + 1 := by
    rw [hmul, Int.floor_add_one]
  have hdiff : t + gridStep N - gridT N (⌊t * (N : ℝ)⌋ + 1) = t - gridT N ⌊t * (N : ℝ)⌋ := by
    rw [gridT_add_one]; ring
  have hdiffD : t + gridStep N - gridTDelta N (⌊t * (N : ℝ)⌋ + 1) =
      t - gridTDelta N ⌊t * (N : ℝ)⌋ := by
    rw [gridTDelta_apply, gridTDelta_apply, gridT_add_one]; ring
  rw [phi_apply, phi_apply, hfl, hdiff, hdiffD]
  split_ifs <;> rw [gridT_add_one] <;> ring

private theorem phi_add_nat_mul_gridStep (N : ℕ) (ν t : ℝ) (k : ℕ) :
    phi N ν (t + (k : ℝ) * gridStep N) = phi N ν t + (k : ℝ) * gridStep N := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : t + ((k + 1 : ℕ) : ℝ) * gridStep N = (t + (k : ℝ) * gridStep N) + gridStep N := by
      push_cast; ring
    rw [h1, phi_add_gridStep, ih]
    push_cast; ring

/-- Periodicity with linear drift `φ(t + 1) = φ(t) + 1` for `1 ≤ N`. -/
theorem phi_add_one {N : ℕ} {ν : ℝ} (hN : 1 ≤ N) (t : ℝ) :
    phi N ν (t + 1) = phi N ν t + 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : (N : ℝ) * gridStep N = 1 := by
    rw [gridStep_apply]
    exact mul_one_div_cancel hN0
  have h := phi_add_nat_mul_gridStep N ν t N
  simpa [h1] using h

/-- Exact first derivative relation `HasDerivAt (phi N ν) (phiDeriv N ν t) t`. -/
theorem hasDerivAt_phi {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (t : ℝ) :
    HasDerivAt (phi N ν) (phiDeriv N ν t) t :=
  hasDerivAt_of_piecewise hN (fun _ _ ht ↦ phi_eq_gapBranch_of_gap hN ν ht)
    (fun _ _ ht ↦ phi_eq_intBranch_of_interval hN ν ht)
    (fun _ _ ht ↦ phiDeriv_eq_gapBranchD1_of_gap hN ν ht)
    (fun _ _ ht ↦ phiDeriv_eq_intBranchD1_of_interval hN ν ht)
    (hasDerivAt_gapBranch N ν) (hasDerivAt_intBranch N ν) t

/-- Pointwise formula `deriv (phi N ν) t = phiDeriv N ν t`. -/
theorem deriv_phi_eq {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (t : ℝ) :
    deriv (phi N ν) t = phiDeriv N ν t :=
  (hasDerivAt_phi hN t).deriv

/-- Exact second derivative relation `HasDerivAt (phiDeriv N ν) (phiDeriv2 N ν t) t`. -/
theorem hasDerivAt_phiDeriv {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (t : ℝ) :
    HasDerivAt (phiDeriv N ν) (phiDeriv2 N ν t) t :=
  hasDerivAt_of_piecewise hN (fun _ _ ht ↦ phiDeriv_eq_gapBranchD1_of_gap hN ν ht)
    (fun _ _ ht ↦ phiDeriv_eq_intBranchD1_of_interval hN ν ht)
    (fun _ _ ht ↦ phiDeriv2_eq_gapBranchD2_of_gap hN ν ht)
    (fun _ _ ht ↦ phiDeriv2_eq_intBranchD2_of_interval hN ν ht)
    (hasDerivAt_gapBranchD1 N ν) (hasDerivAt_intBranchD1 N ν) t

/-- Pointwise formula `iteratedDeriv 2 (phi N ν) t = phiDeriv2 N ν t`. -/
theorem iteratedDeriv_two_phi_eq {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (t : ℝ) :
    iteratedDeriv 2 (phi N ν) t = phiDeriv2 N ν t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (phi N ν) = phiDeriv N ν := funext (deriv_phi_eq hN)
  rw [hfn]
  exact (hasDerivAt_phiDeriv hN t).deriv

/-- Continuity of the piecewise second derivative `phiDeriv2 N ν`. -/
theorem continuous_phiDeriv2 {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) : Continuous (phiDeriv2 N ν) :=
  continuous_of_piecewise hN (fun _ _ ht ↦ phiDeriv2_eq_gapBranchD2_of_gap hN ν ht)
    (fun _ _ ht ↦ phiDeriv2_eq_intBranchD2_of_interval hN ν ht)
    (fun j ↦ by unfold gapBranchD2; fun_prop)
    (fun j ↦ by unfold intBranchD2; fun_prop)

/-- `phi N ν` is `C²`-smooth on `ℝ` for `2 ≤ N`. -/
theorem phi_contDiff {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) : ContDiff ℝ 2 (phi N ν) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_phi hN t).differentiableAt, by simp, ?_⟩
  have hfn : deriv (phi N ν) = phiDeriv N ν := funext (deriv_phi_eq hN)
  rw [hfn, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_phiDeriv hN t).differentiableAt, ?_⟩
  have hfn2 : deriv (phiDeriv N ν) = phiDeriv2 N ν :=
    funext fun t ↦ (hasDerivAt_phiDeriv hN t).deriv
  rw [hfn2]
  exact continuous_phiDeriv2 hN

/-- Monotonicity of `phi N ν` when `2 ≤ N` and `0 ≤ ν ≤ gridStep N`. -/
theorem phi_monotone {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν) (hνh : ν ≤ gridStep N) :
    Monotone (phi N ν) := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_phi hN t).differentiableAt) fun t ↦ ?_
  rw [deriv_phi_eq hN]
  have hδpos : 0 < gridGap N := gridGap_pos (by omega)
  have hhδ : 0 < gridStep N - gridGap N := sub_pos.mpr (gridGap_lt_gridStep hN)
  rw [phiDeriv_apply]
  split_ifs
  · have hcos : 0 ≤ 1 - Real.cos (2 * Real.pi * ((t - gridT N ⌊t * (N : ℝ)⌋) / gridGap N)) :=
      sub_nonneg.mpr (Real.cos_le_one _)
    positivity
  · have hsub : 0 ≤ gridStep N - ν := sub_nonneg.mpr hνh
    positivity

private lemma phi_strictMonoOn_block {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 < ν)
    (hνh : ν < gridStep N) (j : ℤ) : StrictMonoOn (phi N ν) (blockSet N j) := by
  have hδpos : 0 < gridGap N := gridGap_pos (by omega)
  have hhδ : 0 < gridStep N - gridGap N := sub_pos.mpr (gridGap_lt_gridStep hN)
  have hgap : StrictMonoOn (phi N ν) (gapSet N j) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (phi_contDiff hN).continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [deriv_phi_eq hN, phiDeriv_eq_gapBranchD1_of_gap hN ν ⟨ht.1.le, ht.2.le⟩, gapBranchD1]
    have hcos : Real.cos (2 * Real.pi * ((t - gridT N j) / gridGap N)) < 1 := by
      refine (Real.cos_le_one _).lt_of_ne ?_
      have hlo : 0 < 2 * Real.pi * ((t - gridT N j) / gridGap N) := by
        have : 0 < (t - gridT N j) / gridGap N := div_pos (sub_pos.mpr ht.1) hδpos
        positivity
      have hhi : 2 * Real.pi * ((t - gridT N j) / gridGap N) < 2 * Real.pi := by
        have hlt : (t - gridT N j) / gridGap N < 1 := by
          rw [div_lt_one hδpos]
          linarith [ht.2, gridTDelta_apply N j]
        nlinarith [Real.two_pi_pos]
      exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) hhi).not.mpr fun h ↦
        hlo.ne' h
    exact mul_pos (div_pos hν₀ hδpos) (sub_pos.mpr hcos)
  have hint : StrictMonoOn (phi N ν) (intervalSet N j) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (phi_contDiff hN).continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [deriv_phi_eq hN, phiDeriv_eq_intBranchD1_of_interval hN ν ⟨ht.1.le, ht.2.le⟩, intBranchD1]
    have hz0 : 0 < (t - gridTDelta N j) / (gridStep N - gridGap N) :=
      div_pos (sub_pos.mpr ht.1) hhδ
    have hz1 : 0 < 1 - (t - gridTDelta N j) / (gridStep N - gridGap N) := by
      have h2 : t < gridT N j + gridStep N := by simpa only [gridT_add_one] using ht.2
      rw [sub_pos, div_lt_one hhδ, gridTDelta_apply]
      linarith
    have hcoeff : 0 < (gridStep N - ν) / (gridStep N - gridGap N) :=
      div_pos (sub_pos.mpr hνh) hhδ
    positivity
  intro a ha b hb hab
  rw [blockSet_apply] at ha hb
  rcases le_total a (gridTDelta N j) with ha_le | ha_ge <;>
    rcases le_total b (gridTDelta N j) with hb_le | hb_ge
  · exact hgap ⟨ha.1, ha_le⟩ ⟨hb.1, hb_le⟩ hab
  · rcases eq_or_lt_of_le ha_le with rfl | ha_lt
    · exact hint ⟨le_rfl, (gridTDelta_lt_gridT_succ hN j).le⟩ ⟨hb_ge, hb.2⟩ hab
    · exact (hgap ⟨ha.1, ha_le⟩ ⟨(gridT_lt_gridTDelta (by omega : 1 ≤ N) j).le, le_rfl⟩
        ha_lt).trans_le
        (hint.monotoneOn ⟨le_rfl, (gridTDelta_lt_gridT_succ hN j).le⟩ ⟨hb_ge, hb.2⟩ hb_ge)
  · linarith
  · exact hint ⟨ha_ge, ha.2⟩ ⟨hb_ge, hb.2⟩ hab

/-- Strict monotonicity of `phi N ν` on `ℝ` for `2 ≤ N` and `0 < ν < gridStep N`. -/
theorem phi_strictMono {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 < ν) (hνh : ν < gridStep N) :
    StrictMono (phi N ν) := by
  intro a b hab
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  rcases gridT_floor_bounds (by omega : 1 ≤ N) a with ⟨ha1, ha2⟩
  rcases gridT_floor_bounds (by omega : 1 ≤ N) b with ⟨hb1, hb2⟩
  let j₁ : ℤ := ⌊a * (N : ℝ)⌋
  let j₂ : ℤ := ⌊b * (N : ℝ)⌋
  have hj : j₁ ≤ j₂ := Int.floor_mono (mul_le_mul_of_nonneg_right hab.le hN'.le)
  rcases eq_or_lt_of_le hj with hEq | hlt
  · exact phi_strictMonoOn_block hN hν₀ hνh j₁ ⟨ha1, ha2.le⟩
      ⟨hEq ▸ hb1, hEq ▸ hb2.le⟩ hab
  · have hlt' : j₁ + 1 ≤ j₂ := Int.add_one_le_iff.mpr hlt
    have h1 : phi N ν a < phi N ν (gridT N (j₁ + 1)) :=
      phi_strictMonoOn_block hN hν₀ hνh j₁ ⟨ha1, ha2.le⟩
        ⟨(by rw [gridT_add_one]; linarith [gridStep_pos (by omega : 1 ≤ N)]), le_rfl⟩ ha2
    have h2 : gridT N (j₁ + 1) ≤ gridT N j₂ := by
      rw [gridT_apply, gridT_apply]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt')
        (gridStep_pos (by omega : 1 ≤ N)).le
    have h3 : phi N ν (gridT N (j₁ + 1)) ≤ phi N ν (gridT N j₂) :=
      (phi_monotone hN hν₀.le hνh.le) h2
    have h4 : phi N ν (gridT N j₂) ≤ phi N ν b :=
      (phi_monotone hN hν₀.le hνh.le) hb1
    linarith

/-- Interpolation value `φ(t_j) = t_j` for `1 ≤ N`. -/
theorem phi_gridT {N : ℕ} {ν : ℝ} (hN : 1 ≤ N) (j : ℤ) :
    phi N ν (gridT N j) = gridT N j := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfl : ⌊gridT N j * (N : ℝ)⌋ = j := by
    have : gridT N j * (N : ℝ) = (j : ℝ) := by
      rw [gridT_apply, gridStep_apply]
      field_simp [hNpos.ne']
    rw [this, Int.floor_intCast]
  have hδ : 0 ≤ gridGap N := (gridGap_pos hN).le
  simp only [phi_apply, hfl, sub_self, hδ, ↓reduceIte, zero_div, shapeS_zero, mul_zero, add_zero]

/-- Interpolation value `φ(t_j^δ) = t_j + ν` for `2 ≤ N`. -/
theorem phi_gridTDelta {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (j : ℤ) :
    phi N ν (gridTDelta N j) = gridT N j + ν := by
  have hδne : gridGap N ≠ 0 := (gridGap_pos (by omega : 1 ≤ N)).ne'
  have hmem : gridTDelta N j ∈ gapSet N j :=
    ⟨(gridT_lt_gridTDelta (by omega : 1 ≤ N) j).le, le_rfl⟩
  rw [phi_eq_gap hN hmem, gridTDelta_apply, add_sub_cancel_left, div_self hδne, shapeS_one,
    mul_one]

/-- `phi N ν` maps every block `B^j` surjectively onto `B^j`. -/
theorem phi_image_blockSet {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν) (hνh : ν ≤ gridStep N)
    (j : ℤ) : phi N ν '' blockSet N j = blockSet N j := by
  have hle : gridT N j ≤ gridT N (j + 1) := by
    rw [gridT_add_one]
    linarith [gridStep_pos (by omega : 1 ≤ N)]
  rw [blockSet_apply]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨phi_gridT (by omega : 1 ≤ N) j ▸ (phi_monotone hN hν₀ hνh) ht.1,
      phi_gridT (by omega : 1 ≤ N) (j + 1) ▸ (phi_monotone hN hν₀ hνh) ht.2⟩
  · have hiv := intermediate_value_Icc hle (phi_contDiff (ν := ν) hN).continuous.continuousOn
    simpa only [phi_gridT (by omega : 1 ≤ N) j, phi_gridT (by omega : 1 ≤ N) (j + 1)] using hiv

/-- First derivative vanishes at grid nodes `t_j`. -/
theorem deriv_phi_gridT {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (j : ℤ) :
    deriv (phi N ν) (gridT N j) = 0 := by
  have hmem : gridT N j ∈ gapSet N j := ⟨le_rfl, (gridT_lt_gridTDelta (by omega : 1 ≤ N) j).le⟩
  rw [deriv_phi_eq hN, phiDeriv_eq_gapBranchD1_of_gap hN ν hmem]
  simp [gapBranchD1]

/-- First derivative vanishes at gap endpoints `t_j^δ`. -/
theorem deriv_phi_gridTDelta {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (j : ℤ) :
    deriv (phi N ν) (gridTDelta N j) = 0 := by
  have hδne : gridGap N ≠ 0 := (gridGap_pos (by omega : 1 ≤ N)).ne'
  have hmem : gridTDelta N j ∈ gapSet N j :=
    ⟨(gridT_lt_gridTDelta (by omega : 1 ≤ N) j).le, le_rfl⟩
  rw [deriv_phi_eq hN, phiDeriv_eq_gapBranchD1_of_gap hN ν hmem]
  simp [gapBranchD1, gridTDelta_apply, div_self hδne]

/-- Second derivative vanishes at grid nodes `t_j`. -/
theorem iteratedDeriv_two_phi_gridT {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (j : ℤ) :
    iteratedDeriv 2 (phi N ν) (gridT N j) = 0 := by
  have hmem : gridT N j ∈ gapSet N j := ⟨le_rfl, (gridT_lt_gridTDelta (by omega : 1 ≤ N) j).le⟩
  rw [iteratedDeriv_two_phi_eq hN, phiDeriv2_eq_gapBranchD2_of_gap hN ν hmem]
  simp [gapBranchD2]

/-- Second derivative vanishes at gap endpoints `t_j^δ`. -/
theorem iteratedDeriv_two_phi_gridTDelta {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (j : ℤ) :
    iteratedDeriv 2 (phi N ν) (gridTDelta N j) = 0 := by
  have hδne : gridGap N ≠ 0 := (gridGap_pos (by omega : 1 ≤ N)).ne'
  have hmem : gridTDelta N j ∈ gapSet N j :=
    ⟨(gridT_lt_gridTDelta (by omega : 1 ≤ N) j).le, le_rfl⟩
  rw [iteratedDeriv_two_phi_eq hN, phiDeriv2_eq_gapBranchD2_of_gap hN ν hmem]
  simp [gapBranchD2, gridTDelta_apply, div_self hδne]

private lemma gap_param_mem_Icc {N : ℕ} (hN : 2 ≤ N) {j : ℤ} {t : ℝ} (ht : t ∈ gapSet N j) :
    (t - gridT N j) / gridGap N ∈ Icc 0 1 := by
  rw [gapSet_apply] at ht
  have hδpos : 0 < gridGap N := gridGap_pos (by omega : 1 ≤ N)
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hδpos.le,
    (div_le_one hδpos).mpr (by linarith [ht.2, gridTDelta_apply N j])⟩

private lemma interval_param_mem_Icc {N : ℕ} (hN : 2 ≤ N) {j : ℤ} {t : ℝ}
    (ht : t ∈ intervalSet N j) : (t - gridTDelta N j) / (gridStep N - gridGap N) ∈ Icc 0 1 := by
  rw [intervalSet_apply] at ht
  have hhδ : 0 < gridStep N - gridGap N := sub_pos.mpr (gridGap_lt_gridStep hN)
  have h2 : t ≤ gridT N j + gridStep N := by simpa only [gridT_add_one] using ht.2
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hhδ.le,
    (div_le_one hhδ).mpr (by rw [gridTDelta_apply]; linarith)⟩

/-- Upper bound for `phi` on a gap `G^j`. -/
theorem phi_le_on_gap {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν) {j : ℤ} {t : ℝ}
    (ht : t ∈ gapSet N j) : phi N ν t ≤ gridT N j + ν := by
  rw [phi_eq_gap hN ht]
  have hs := (shapeS_mem_Icc (gap_param_mem_Icc hN ht)).2
  nlinarith

/-- Derivative bound for `phi` on a gap `G^j`. -/
theorem abs_deriv_phi_le_on_gap {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν) {j : ℤ} {t : ℝ}
    (ht : t ∈ gapSet N j) : |deriv (phi N ν) t| ≤ 2 * (ν / gridGap N) := by
  rw [deriv_phi_eq hN, phiDeriv_eq_gapBranchD1_of_gap hN ν ht, gapBranchD1]
  have hδpos : 0 < gridGap N := gridGap_pos (by omega : 1 ≤ N)
  have hcoeff : 0 ≤ ν / gridGap N := div_nonneg hν₀ hδpos.le
  have h1 : 0 ≤ 1 - Real.cos (2 * Real.pi * ((t - gridT N j) / gridGap N)) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have h2 : 1 - Real.cos (2 * Real.pi * ((t - gridT N j) / gridGap N)) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * ((t - gridT N j) / gridGap N))]
  rw [abs_of_nonneg (mul_nonneg hcoeff h1)]
  nlinarith

/-- Second derivative bound for `phi` on a gap `G^j`. -/
theorem abs_iteratedDeriv_two_phi_le_on_gap {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν)
    {j : ℤ} {t : ℝ} (ht : t ∈ gapSet N j) :
    |iteratedDeriv 2 (phi N ν) t| ≤ 2 * Real.pi * (ν / gridGap N ^ 2) := by
  rw [iteratedDeriv_two_phi_eq hN, phiDeriv2_eq_gapBranchD2_of_gap hN ν ht, gapBranchD2, abs_mul]
  have hδpos : 0 < gridGap N := gridGap_pos (by omega : 1 ≤ N)
  have hcoeff : 0 ≤ 2 * Real.pi * ν / gridGap N ^ 2 := by positivity
  rw [abs_of_nonneg hcoeff]
  calc
    2 * Real.pi * ν / gridGap N ^ 2 *
        |Real.sin (2 * Real.pi * ((t - gridT N j) / gridGap N))|
      ≤ 2 * Real.pi * ν / gridGap N ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hcoeff
    _ = 2 * Real.pi * (ν / gridGap N ^ 2) := by ring

/-- Upper bound for `phi` on an interval `I^j`. -/
theorem phi_le_on_interval {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hνh : ν ≤ gridStep N) {j : ℤ} {t : ℝ}
    (ht : t ∈ intervalSet N j) : phi N ν t ≤ gridT N (j + 1) := by
  rw [phi_eq_interval hN ht, gridT_add_one]
  have hp := (shapeP_mem_Icc (interval_param_mem_Icc hN ht)).2
  have hsub : 0 ≤ gridStep N - ν := sub_nonneg.mpr hνh
  nlinarith

/-- Derivative bound for `phi` on an interval `I^j`. -/
theorem abs_deriv_phi_le_on_interval {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hνh : ν ≤ gridStep N)
    {j : ℤ} {t : ℝ} (ht : t ∈ intervalSet N j) :
    |deriv (phi N ν) t| ≤ (15 / 8) * ((gridStep N - ν) / (gridStep N - gridGap N)) := by
  rw [deriv_phi_eq hN, phiDeriv_eq_intBranchD1_of_interval hN ν ht, intBranchD1]
  have hhδ : 0 < gridStep N - gridGap N := sub_pos.mpr (gridGap_lt_gridStep hN)
  have hcoeff : 0 ≤ (gridStep N - ν) / (gridStep N - gridGap N) :=
    div_nonneg (sub_nonneg.mpr hνh) hhδ.le
  have hz : (t - gridTDelta N j) / (gridStep N - gridGap N) ∈ Icc 0 1 :=
    interval_param_mem_Icc hN ht
  have hp := shapeP_deriv_le hz
  rw [deriv_shapeP] at hp
  have hnonneg : 0 ≤ 30 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) ^ 2 *
      (1 - (t - gridTDelta N j) / (gridStep N - gridGap N)) ^ 2 := by positivity
  rw [abs_of_nonneg (mul_nonneg hcoeff hnonneg)]
  nlinarith

/-- Second derivative bound for `phi` on an interval `I^j`. -/
theorem abs_iteratedDeriv_two_phi_le_on_interval {N : ℕ} {ν : ℝ} (hN : 2 ≤ N)
    (hνh : ν ≤ gridStep N) {j : ℤ} {t : ℝ} (ht : t ∈ intervalSet N j) :
    |iteratedDeriv 2 (phi N ν) t| ≤
      (10 / Real.sqrt 3) * ((gridStep N - ν) / (gridStep N - gridGap N) ^ 2) := by
  rw [iteratedDeriv_two_phi_eq hN, phiDeriv2_eq_intBranchD2_of_interval hN ν ht, intBranchD2,
    abs_mul]
  have hhδ : 0 < gridStep N - gridGap N := sub_pos.mpr (gridGap_lt_gridStep hN)
  have hcoeff : 0 ≤ (gridStep N - ν) / (gridStep N - gridGap N) ^ 2 :=
    div_nonneg (sub_nonneg.mpr hνh) (sq_nonneg _)
  have hz : (t - gridTDelta N j) / (gridStep N - gridGap N) ∈ Icc 0 1 :=
    interval_param_mem_Icc hN ht
  have hp := abs_shapeP_deriv2_le hz
  rw [iteratedDeriv_two_shapeP] at hp
  rw [abs_of_nonneg hcoeff]
  calc
    (gridStep N - ν) / (gridStep N - gridGap N) ^ 2 *
        |60 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) *
          ((t - gridTDelta N j) / (gridStep N - gridGap N) - 1) *
          (2 * ((t - gridTDelta N j) / (gridStep N - gridGap N)) - 1)|
      ≤ (gridStep N - ν) / (gridStep N - gridGap N) ^ 2 * (10 / Real.sqrt 3) :=
        mul_le_mul_of_nonneg_left hp hcoeff
    _ = (10 / Real.sqrt 3) * ((gridStep N - ν) / (gridStep N - gridGap N) ^ 2) := by ring

/-- Every real `t` belongs either to the gap `G^{⌊t N⌋}` or to the interval `I^{⌊t N⌋}`. -/
theorem mem_gapSet_or_intervalSet {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    t ∈ gapSet N ⌊t * (N : ℝ)⌋ ∨ t ∈ intervalSet N ⌊t * (N : ℝ)⌋ := by
  rcases gridT_floor_bounds hN t with ⟨hge, hlt⟩
  rcases le_total t (gridTDelta N ⌊t * (N : ℝ)⌋) with hle | hge2
  · exact Or.inl ⟨hge, hle⟩
  · exact Or.inr ⟨hge2, hlt.le⟩

end Papers.arxiv_2508_04392

end
