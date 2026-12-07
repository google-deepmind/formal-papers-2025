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

public import Papers.arxiv_2508_04392.InnerFunctions

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Dimensional Hypercube Geometry and Multi-Level Covering

Formalization of the geometric setup in Section 3.1 and the basic mapped-hypercube inequalities in
Section 3.2 of *Explicit Construction of Approximate Kolmogorov Superpositions with C2 Smoothness*
(`arXiv:2508.04392v2`) under standard Lean axioms.

## Main declarations

* `unitCube`, `interiorCube`, `exactInteriorCube`, `stripCube`: canonical cube domains in
  `EuclideanSpace ℝ (Fin d)`.
* `lowerCornerCoord`, `upperCornerCoord`, `centerCoord`, `lowerCorner`, `upperCorner`,
  `hypercubeCenter`, `hypercubeSet`: relocated 1D and `d`-dimensional hypercube corners, centers,
  and closed cells.
* `mappedLowerCorner`, `mappedUpperCorner`, `mappedCenter`: Kolmogorov images `e_q^j`, `ẽ_q^j`,
  and `a_q^j`, together with hypercube image enclosure and strict interior bracketing.
* `exists_covering_levels`: every `x ∈ unitCube d` is covered by an active hypercube at all but at
  most `d` levels `q ∈ {1, …, N}` (hence at least `N - d` levels).

## Source correspondence

* Eqs. (3.1)–(3.4) and Section 3.1 boundary relocation: `lowerCornerCoord`,
  `upperCornerCoord`, `centerCoord`, `lowerCorner`, `upperCorner`, `hypercubeCenter`,
  `hypercubeSet`, `Icc_lowerCornerCoord_upperCornerCoord`.
* Eq. (3.5), Eqs. (3.8)–(3.9): `mappedLowerCorner`,
  `mappedUpperCorner`, `mappedCenter`, `kolmogorovMap_mem_Icc_mappedCorners`,
  `mappedLowerCorner_lt_mappedCenter_lt_mappedUpperCorner`.
* Section 4.1 multi-level covering: `exists_covering_levels`.

## Formalization Notes

See `README.md#formalization-notes` for boundary center-distance notes (Eq. (4.4) and
Eq. (4.6)) reflected in `abs_sub_centerCoord_le_interior` vs. `abs_sub_centerCoord_le` and
`centerCoord_succ_sub_bounds`.
-/

public section

namespace Papers.arxiv_2508_04392

open Set

/-! ### Cube domains in `EuclideanSpace ℝ (Fin d)` -/

/-- Closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ p : Fin d, x p ∈ Icc (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) :
    unitCube d = {x | ∀ p : Fin d, x p ∈ Icc (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ p : Fin d, x p ∈ Icc (0 : ℝ) 1 := by exact Iff.rfl

/-- Interior cube `[h, 1 - h]^d` excluding the width-`h` boundary layer in every coordinate. -/
@[nolint defsWithUnderscore]
noncomputable def interiorCube (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ p : Fin d, x p ∈ Icc (gridStep N) (1 - gridStep N)}

theorem interiorCube_def (d N : ℕ) :
    interiorCube d N = {x | ∀ p : Fin d, x p ∈ Icc (gridStep N) (1 - gridStep N)} := by rfl

@[simp]
theorem mem_interiorCube_iff {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interiorCube d N ↔ ∀ p : Fin d, x p ∈ Icc (gridStep N) (1 - gridStep N) := by
  exact Iff.rfl

/-- Inner core `[2h, 1 - 2h] × [h, 1 - h]^{d - 1}` where all covered cells and their row-major
neighbors are strictly interior. -/
@[nolint defsWithUnderscore]
noncomputable def exactInteriorCube (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ p : Fin d,
    if p.1 = 0 then x p ∈ Icc (2 * gridStep N) (1 - 2 * gridStep N)
    else x p ∈ Icc (gridStep N) (1 - gridStep N)}

theorem exactInteriorCube_def (d N : ℕ) :
    exactInteriorCube d N = {x | ∀ p : Fin d,
      if p.1 = 0 then x p ∈ Icc (2 * gridStep N) (1 - 2 * gridStep N)
      else x p ∈ Icc (gridStep N) (1 - gridStep N)} := by rfl

@[simp]
theorem mem_exactInteriorCube_iff {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ exactInteriorCube d N ↔ ∀ p : Fin d,
      if p.1 = 0 then x p ∈ Icc (2 * gridStep N) (1 - 2 * gridStep N)
      else x p ∈ Icc (gridStep N) (1 - gridStep N) := by exact Iff.rfl

/-- Strip cube `[h, 1 - h] × [0, 1]^{d - 1}` excluding only the first-coordinate row-wrap strips. -/
@[nolint defsWithUnderscore]
noncomputable def stripCube (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ p : Fin d,
    if p.1 = 0 then x p ∈ Icc (gridStep N) (1 - gridStep N)
    else x p ∈ Icc (0 : ℝ) 1}

theorem stripCube_def (d N : ℕ) :
    stripCube d N = {x | ∀ p : Fin d,
      if p.1 = 0 then x p ∈ Icc (gridStep N) (1 - gridStep N)
      else x p ∈ Icc (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_stripCube_iff {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stripCube d N ↔ ∀ p : Fin d,
      if p.1 = 0 then x p ∈ Icc (gridStep N) (1 - gridStep N)
      else x p ∈ Icc (0 : ℝ) 1 := by exact Iff.rfl

/-- Inclusion `exactInteriorCube d N ⊆ interiorCube d N` for `1 ≤ N`. -/
theorem exactInteriorCube_subset_interiorCube {d N : ℕ} (hN : 1 ≤ N) :
    exactInteriorCube d N ⊆ interiorCube d N := by
  intro x hx p
  have hp := hx p
  have hh : 0 < gridStep N := gridStep_pos hN
  by_cases hp0 : p.1 = 0
  · simp only [hp0, ↓reduceIte] at hp
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · simpa [hp0] using hp

/-- Inclusion `interiorCube d N ⊆ stripCube d N` for `1 ≤ N`. -/
theorem interiorCube_subset_stripCube {d N : ℕ} (hN : 1 ≤ N) :
    interiorCube d N ⊆ stripCube d N := by
  intro x hx p
  have hp := hx p
  have hh : 0 < gridStep N := gridStep_pos hN
  split_ifs
  · exact hp
  · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- Inclusion `stripCube d N ⊆ unitCube d` for `1 ≤ N`. -/
theorem stripCube_subset_unitCube {d N : ℕ} (hN : 1 ≤ N) :
    stripCube d N ⊆ unitCube d := by
  intro x hx p
  have hp := hx p
  have hh : 0 < gridStep N := gridStep_pos hN
  by_cases hp0 : p.1 = 0
  · simp only [hp0, ↓reduceIte] at hp
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · simpa [hp0] using hp

/-- Inclusion `interiorCube d N ⊆ unitCube d` for `1 ≤ N`. -/
theorem interiorCube_subset_unitCube {d N : ℕ} (hN : 1 ≤ N) :
    interiorCube d N ⊆ unitCube d :=
  (interiorCube_subset_stripCube hN).trans (stripCube_subset_unitCube hN)

/-- The midpoint `(1/2, …, 1/2)` belongs to `exactInteriorCube d N` whenever `4 ≤ N`. -/
theorem exactInteriorCube_nonempty {d N : ℕ} (hN : 4 ≤ N) :
    (exactInteriorCube d N).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)), fun p ↦ ?_⟩
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hh_le : gridStep N ≤ 1 / 4 := by
    rw [gridStep_apply]
    exact one_div_le_one_div_of_le (by norm_num) hN4
  have hh_pos : 0 < gridStep N := gridStep_pos (by omega)
  split_ifs <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩

/-- `interiorCube d N` is nonempty whenever `2 ≤ N`. -/
theorem interiorCube_nonempty {d N : ℕ} (hN : 2 ≤ N) :
    (interiorCube d N).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)), fun _ ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hh_le : gridStep N ≤ 1 / 2 := by
    rw [gridStep_apply]
    exact one_div_le_one_div_of_le (by norm_num) hN2
  exact ⟨by dsimp; linarith, by dsimp; linarith⟩

/-! ### Relocated 1D and `d`-dimensional hypercube corners and centers -/

/-- Relocated 1D lower-corner coordinate `v_q^j` (`0` at `j = -1`, `j h + q δ` otherwise). -/
@[nolint defsWithUnderscore]
noncomputable def lowerCornerCoord (N q : ℕ) (j : ℤ) : ℝ :=
  if j = -1 then 0 else gridTDelta N j + ((q : ℝ) - 1) * gridGap N

theorem lowerCornerCoord_def :
    lowerCornerCoord = fun (N q : ℕ) (j : ℤ) ↦
      if j = -1 then 0 else gridTDelta N j + ((q : ℝ) - 1) * gridGap N := by rfl

@[simp]
theorem lowerCornerCoord_apply (N q : ℕ) (j : ℤ) :
    lowerCornerCoord N q j =
      if j = -1 then 0 else gridTDelta N j + ((q : ℝ) - 1) * gridGap N := by rfl

/-- Relocated 1D upper-corner coordinate `ṽ_q^j` (`1` at `j = N - 1`, `(j + 1) h + (q - 1) δ`
otherwise). -/
@[nolint defsWithUnderscore]
noncomputable def upperCornerCoord (N q : ℕ) (j : ℤ) : ℝ :=
  if j = (N : ℤ) - 1 then 1 else gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N

theorem upperCornerCoord_def :
    upperCornerCoord = fun (N q : ℕ) (j : ℤ) ↦
      if j = (N : ℤ) - 1 then 1 else gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N := by rfl

@[simp]
theorem upperCornerCoord_apply (N q : ℕ) (j : ℤ) :
    upperCornerCoord N q j =
      if j = (N : ℤ) - 1 then 1 else gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N := by rfl

/-- Relocated 1D center coordinate `c_q^j` (`0` at `j = -1`, `1` at `j = N - 1`, midpoint
`(v_q^j + ṽ_q^j) / 2` for interior `0 ≤ j ≤ N - 2`). -/
@[nolint defsWithUnderscore]
noncomputable def centerCoord (N q : ℕ) (j : ℤ) : ℝ :=
  if j = -1 then 0
  else if j = (N : ℤ) - 1 then 1
  else (lowerCornerCoord N q j + upperCornerCoord N q j) / 2

theorem centerCoord_def :
    centerCoord = fun (N q : ℕ) (j : ℤ) ↦
      if j = -1 then 0
      else if j = (N : ℤ) - 1 then 1
      else (lowerCornerCoord N q j + upperCornerCoord N q j) / 2 := by rfl

@[simp]
theorem centerCoord_apply (N q : ℕ) (j : ℤ) :
    centerCoord N q j =
      if j = -1 then 0
      else if j = (N : ℤ) - 1 then 1
      else (lowerCornerCoord N q j + upperCornerCoord N q j) / 2 := by rfl

private lemma n_mul_gridGap {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) * gridGap N = gridStep N := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [gridGap_apply, gridStep_apply]
  field_simp [hNne]

private lemma n_mul_gridStep {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) * gridStep N = 1 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [gridStep_apply]
  exact mul_one_div_cancel hNne

private lemma level_shift_bounds {N q : ℕ} (hN : 1 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    0 < gridGap N ∧ 0 < gridStep N ∧ (N : ℝ) * gridGap N = gridStep N ∧
      (N : ℝ) * gridStep N = 1 ∧ (q : ℝ) * gridGap N ≤ gridStep N ∧
      0 ≤ ((q : ℝ) - 1) * gridGap N := by
  have hδpos : 0 < gridGap N := gridGap_pos hN
  have hhpos : 0 < gridStep N := gridStep_pos hN
  have hNδ := n_mul_gridGap hN
  have hNh := n_mul_gridStep hN
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
  refine ⟨hδpos, hhpos, hNδ, hNh, ?_, mul_nonneg (by linarith) hδpos.le⟩
  rw [← hNδ]
  exact mul_le_mul_of_nonneg_right hqN' hδpos.le

/-- For `2 ≤ N`, `1 ≤ q ≤ N`, and `j ∈ [-1, N - 1]`, the relocated interval
`[v_q^j, ṽ_q^j]` equals `I_q^j ∩ [0, 1]`. -/
theorem Icc_lowerCornerCoord_upperCornerCoord {N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : ℤ} (hj : j ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) :
    Icc (lowerCornerCoord N q j) (upperCornerCoord N q j) =
      shiftedIntervalSet N q j ∩ Icc (0 : ℝ) 1 := by
  rcases level_shift_bounds (by omega : 1 ≤ N) hq1 hqN with
    ⟨hδpos, hhpos, _, hNh, hqδ_le, hqm1_nn⟩
  ext x
  rw [mem_Icc, mem_inter_iff, shiftedIntervalSet_apply, mem_Icc, mem_Icc,
    lowerCornerCoord_apply, upperCornerCoord_apply]
  by_cases hj1 : j = -1
  · subst hj1
    have hnot : (-1 : ℤ) ≠ (N : ℤ) - 1 := by omega
    simp only [↓reduceIte, hnot, neg_add_cancel, gridT_apply, Int.cast_zero, zero_mul, zero_add,
      gridTDelta_apply, Int.cast_neg, Int.cast_one, neg_one_mul]
    have hlo : -gridStep N + gridGap N + ((q : ℝ) - 1) * gridGap N ≤ 0 := by linarith
    have hhi : ((q : ℝ) - 1) * gridGap N ≤ 1 := by
      have : gridStep N ≤ 1 := by
        rw [← hNh]
        exact le_mul_of_one_le_left hhpos.le (by exact_mod_cast (by omega : 1 ≤ N))
      linarith
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, ⟨h1, by linarith⟩⟩,
      fun ⟨⟨_, h2⟩, ⟨h1, _⟩⟩ ↦ ⟨h1, h2⟩⟩
  · by_cases hj2 : j = (N : ℤ) - 1
    · subst hj2
      simp only [hj1, ↓reduceIte, sub_add_cancel]
      have h1 : gridT N (N : ℤ) = 1 := by
        rw [gridT_apply, Int.cast_natCast, hNh]
      have hlo_nn : 0 ≤ gridTDelta N ((N : ℤ) - 1) + ((q : ℝ) - 1) * gridGap N := by
        rw [gridTDelta_apply, gridT_apply]
        have hj_nn : (0 : ℝ) ≤ ((N : ℤ) - 1 : ℤ) := by exact_mod_cast (by omega : 0 ≤ (N : ℤ) - 1)
        exact add_nonneg (add_nonneg (mul_nonneg hj_nn hhpos.le) hδpos.le) hqm1_nn
      rw [h1]
      exact ⟨fun ⟨h_l, h_u⟩ ↦ ⟨⟨h_l, by linarith⟩, ⟨by linarith, h_u⟩⟩,
        fun ⟨⟨h_l, _⟩, ⟨_, h_u⟩⟩ ↦ ⟨h_l, h_u⟩⟩
    · simp only [hj1, hj2, ↓reduceIte]
      rcases hj with ⟨hj_lo, hj_hi⟩
      have hlo_nn : 0 ≤ gridTDelta N j + ((q : ℝ) - 1) * gridGap N := by
        rw [gridTDelta_apply, gridT_apply]
        have : (0 : ℝ) ≤ j := by exact_mod_cast (by omega : 0 ≤ j)
        positivity
      have hhi_le : gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N ≤ 1 := by
        rw [gridT_apply]
        have hj1_le : ((j + 1 : ℤ) : ℝ) ≤ (N : ℝ) - 1 := by
          exact_mod_cast (by omega : j + 1 ≤ (N : ℤ) - 1)
        nlinarith [mul_le_mul_of_nonneg_right hj1_le hhpos.le, hNh]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩, fun ⟨h, _⟩ ↦ h⟩

/-- Ordering `v_q^j ≤ c_q^j ≤ ṽ_q^j` and `[0, 1]`-containment for `j ∈ [-1, N - 1]`. -/
theorem corner_and_center_bounds {N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : ℤ} (hj : j ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) :
    0 ≤ lowerCornerCoord N q j ∧
      lowerCornerCoord N q j ≤ centerCoord N q j ∧
      centerCoord N q j ≤ upperCornerCoord N q j ∧
      upperCornerCoord N q j ≤ 1 := by
  rcases level_shift_bounds (by omega : 1 ≤ N) hq1 hqN with
    ⟨hδpos, hhpos, _, hNh, hqδ_le, hqm1_nn⟩
  rcases hj with ⟨hj_lo, hj_hi⟩
  by_cases hj1 : j = -1
  · subst hj1
    have hnot : (-1 : ℤ) ≠ (N : ℤ) - 1 := by omega
    simp only [lowerCornerCoord_apply, centerCoord_apply, upperCornerCoord_apply, ↓reduceIte, hnot,
      neg_add_cancel, gridT_apply, Int.cast_zero, zero_mul, zero_add]
    have hstep_le : gridStep N ≤ 1 := by
      rw [← hNh]
      exact le_mul_of_one_le_left hhpos.le (by exact_mod_cast (by omega : 1 ≤ N))
    exact ⟨le_rfl, le_rfl, hqm1_nn, by linarith⟩
  · by_cases hj2 : j = (N : ℤ) - 1
    · subst hj2
      simp only [lowerCornerCoord_apply, centerCoord_apply, upperCornerCoord_apply, hj1, ↓reduceIte]
      rw [gridTDelta_apply, gridT_apply]
      have hj_nn : (0 : ℝ) ≤ ((N : ℤ) - 1 : ℤ) := by exact_mod_cast (by omega : 0 ≤ (N : ℤ) - 1)
      have h1 : (((N : ℤ) - 1 : ℤ) : ℝ) * gridStep N = 1 - gridStep N := by
        push_cast; linarith
      exact ⟨by positivity, by linarith, le_rfl, le_rfl⟩
    · have hlo : lowerCornerCoord N q j = gridTDelta N j + ((q : ℝ) - 1) * gridGap N := by
        simp [hj1]
      have hhi : upperCornerCoord N q j = gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N := by
        simp [hj2]
      have hcen : centerCoord N q j = (lowerCornerCoord N q j + upperCornerCoord N q j) / 2 := by
        simp [hj1, hj2]
      have hlt : lowerCornerCoord N q j < upperCornerCoord N q j := by
        rw [hlo, hhi]; linarith [gridTDelta_lt_gridT_succ hN j]
      have hlo_nn : 0 ≤ lowerCornerCoord N q j := by
        rw [hlo, gridTDelta_apply, gridT_apply]
        have : (0 : ℝ) ≤ j := by exact_mod_cast (by omega : 0 ≤ j)
        positivity
      have hhi_le : upperCornerCoord N q j ≤ 1 := by
        rw [hhi, gridT_apply]
        have hj1_le : ((j + 1 : ℤ) : ℝ) ≤ (N : ℝ) - 1 := by
          exact_mod_cast (by omega : j + 1 ≤ (N : ℤ) - 1)
        nlinarith [mul_le_mul_of_nonneg_right hj1_le hhpos.le, hNh]
      exact ⟨hlo_nn, by linarith, by linarith, hhi_le⟩

/-- Strict corner inequality `v_q^j < ṽ_q^j` for every active 1D index `j ∈ activeIndexSet N q`. -/
theorem lowerCornerCoord_lt_upperCornerCoord {N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : ℤ} (hj : j ∈ activeIndexSet N q) :
    lowerCornerCoord N q j < upperCornerCoord N q j := by
  have hδpos : 0 < gridGap N := gridGap_pos (by omega)
  have hhpos : 0 < gridStep N := gridStep_pos (by omega)
  have hNδ := n_mul_gridGap (by omega : 1 ≤ N)
  have hNh := n_mul_gridStep (by omega : 1 ≤ N)
  by_cases hj1 : j = -1
  · subst hj1
    have hq_ne1 : q ≠ 1 := by
      intro hq_eq
      simp only [activeIndexSet_apply, hq_eq, ↓reduceIte, mem_Icc] at hj
      omega
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    have hnot : (-1 : ℤ) ≠ (N : ℤ) - 1 := by omega
    simp only [lowerCornerCoord_apply, upperCornerCoord_apply, ↓reduceIte, hnot, neg_add_cancel,
      gridT_apply, Int.cast_zero, zero_mul, zero_add]
    exact mul_pos (by linarith) hδpos
  · by_cases hj2 : j = (N : ℤ) - 1
    · subst hj2
      have hq_neN : q ≠ N := by
        intro hq_eq
        have hN_ne1 : N ≠ 1 := by omega
        simp only [activeIndexSet_apply, hq_eq, hN_ne1, ↓reduceIte, mem_Icc] at hj
        omega
      have hq_lt : (q : ℝ) ≤ (N : ℝ) - 1 := by
        have hq1_le : q + 1 ≤ N := by omega
        have hcast : (q : ℝ) + 1 ≤ N := by exact_mod_cast hq1_le
        linarith
      simp only [lowerCornerCoord_apply, upperCornerCoord_apply, hj1, ↓reduceIte]
      rw [gridTDelta_apply, gridT_apply]
      have h1 : (((N : ℤ) - 1 : ℤ) : ℝ) * gridStep N = 1 - gridStep N := by
        push_cast; linarith
      have hle : (q : ℝ) * gridGap N ≤ gridStep N - gridGap N := by
        have := mul_le_mul_of_nonneg_right hq_lt hδpos.le
        linarith
      linarith
    · simp only [lowerCornerCoord_apply, upperCornerCoord_apply, hj1, hj2, ↓reduceIte]
      linarith [gridTDelta_lt_gridT_succ hN j]

/-- Strict interior inequalities `v_q^j < c_q^j < ṽ_q^j` for `0 ≤ j ≤ N - 2`. -/
theorem interior_corner_lt_center_lt_upper {N q : ℕ} (hN : 2 ≤ N) {j : ℤ}
    (hj0 : 0 ≤ j) (hjN2 : j ≤ (N : ℤ) - 2) :
    lowerCornerCoord N q j < centerCoord N q j ∧ centerCoord N q j < upperCornerCoord N q j := by
  have hj1 : j ≠ -1 := by omega
  have hj2 : j ≠ (N : ℤ) - 1 := by omega
  have hlt : lowerCornerCoord N q j < upperCornerCoord N q j := by
    simp only [lowerCornerCoord_apply, upperCornerCoord_apply, hj1, hj2, ↓reduceIte]
    linarith [gridTDelta_lt_gridT_succ hN j]
  have hcen : centerCoord N q j = (lowerCornerCoord N q j + upperCornerCoord N q j) / 2 := by
    simp [hj1, hj2]
  exact ⟨by linarith, by linarith⟩

/-- Explicit formula `c_q^j = j h + (h + δ) / 2 + (q - 1) δ` on interior indices `0 ≤ j ≤ N - 2`. -/
theorem centerCoord_eq_interior {N q : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hjN2 : j ≤ (N : ℤ) - 2) :
    centerCoord N q j =
      (j : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 + ((q : ℝ) - 1) * gridGap N := by
  have hj1 : j ≠ -1 := by omega
  have hj2 : j ≠ (N : ℤ) - 1 := by omega
  simp only [centerCoord_apply, lowerCornerCoord_apply, upperCornerCoord_apply, hj1, hj2,
    ↓reduceIte, gridTDelta_apply, gridT_apply]
  push_cast
  ring

/-- Interior half-width bound `|x - c_q^j| ≤ (N - 1) δ / 2` for `0 ≤ j ≤ N - 2`. -/
theorem abs_sub_centerCoord_le_interior {N q : ℕ} (hN : 2 ≤ N) {j : ℤ}
    (hj0 : 0 ≤ j) (hjN2 : j ≤ (N : ℤ) - 2) {x : ℝ}
    (hx : x ∈ Icc (lowerCornerCoord N q j) (upperCornerCoord N q j)) :
    |x - centerCoord N q j| ≤ ((N : ℝ) - 1) * gridGap N / 2 := by
  have hj1 : j ≠ -1 := by omega
  have hj2 : j ≠ (N : ℤ) - 1 := by omega
  have hNδ := n_mul_gridGap (by omega : 1 ≤ N)
  have hcen : centerCoord N q j = (lowerCornerCoord N q j + upperCornerCoord N q j) / 2 := by
    simp [hj1, hj2]
  have hlen : upperCornerCoord N q j - lowerCornerCoord N q j = ((N : ℝ) - 1) * gridGap N := by
    simp only [lowerCornerCoord_apply, upperCornerCoord_apply, hj1, hj2, ↓reduceIte,
      gridTDelta_apply, gridT_add_one]
    linarith
  rw [hcen, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- General relocated center distance bound `|x - c_q^j| ≤ (N - 1) δ` across all `j ∈ [-1, N - 1]`
(including boundary cells `j = -1` and `j = N - 1`). -/
theorem abs_sub_centerCoord_le {N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : ℤ} (hj : j ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) {x : ℝ}
    (hx : x ∈ Icc (lowerCornerCoord N q j) (upperCornerCoord N q j)) :
    |x - centerCoord N q j| ≤ ((N : ℝ) - 1) * gridGap N := by
  have hδpos : 0 < gridGap N := gridGap_pos (by omega)
  have hNδ := n_mul_gridGap (by omega : 1 ≤ N)
  have hNh := n_mul_gridStep (by omega : 1 ≤ N)
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hb := corner_and_center_bounds hN hq1 hqN hj
  have hlen : upperCornerCoord N q j - lowerCornerCoord N q j ≤ ((N : ℝ) - 1) * gridGap N := by
    by_cases hj1 : j = -1
    · subst hj1
      have hnot : (-1 : ℤ) ≠ (N : ℤ) - 1 := by omega
      simp only [lowerCornerCoord_apply, upperCornerCoord_apply, ↓reduceIte, hnot, neg_add_cancel,
        gridT_apply, Int.cast_zero, zero_mul, zero_add]
      nlinarith
    · by_cases hj2 : j = (N : ℤ) - 1
      · subst hj2
        simp only [lowerCornerCoord_apply, upperCornerCoord_apply, hj1, ↓reduceIte,
          gridTDelta_apply, gridT_apply]
        have h1 : (((N : ℤ) - 1 : ℤ) : ℝ) * gridStep N = 1 - gridStep N := by
          push_cast; linarith
        nlinarith
      · simp only [lowerCornerCoord_apply, upperCornerCoord_apply, hj1, hj2, ↓reduceIte,
          gridTDelta_apply, gridT_add_one]
        linarith
  rw [abs_le]
  exact ⟨by linarith [hx.1, hb.2.2.1], by linarith [hx.2, hb.2.1]⟩

/-- Interior center spacing `c_q^{j + 1} - c_q^j = h` for `0 ≤ j ≤ N - 3`. -/
theorem centerCoord_succ_sub_interior {N q : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hjN3 : j ≤ (N : ℤ) - 3) :
    centerCoord N q (j + 1) - centerCoord N q j = gridStep N := by
  rw [centerCoord_eq_interior (by omega) (by omega), centerCoord_eq_interior hj0 (by omega)]
  push_cast
  ring

/-- Sharp step bound `0 < c_q^{j + 1} - c_q^j ≤ (3 / 2) h` across all `-1 ≤ j ≤ N - 2`. -/
theorem centerCoord_succ_sub_bounds {N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : ℤ} (hj1 : -1 ≤ j) (hj2 : j ≤ (N : ℤ) - 2) :
    0 < centerCoord N q (j + 1) - centerCoord N q j ∧
      centerCoord N q (j + 1) - centerCoord N q j ≤ (3 / 2) * gridStep N := by
  rcases level_shift_bounds (by omega : 1 ≤ N) hq1 hqN with
    ⟨hδpos, hhpos, _, hNh, hqδ_le, hqm1_nn⟩
  have hqm1_le : ((q : ℝ) - 1) * gridGap N ≤ gridStep N - gridGap N := by linarith
  by_cases h_left : j = -1
  · subst h_left
    have h0_int := centerCoord_eq_interior (N := N) (q := q) (j := 0) le_rfl (by omega)
    have hneg1 : centerCoord N q (-1) = 0 := by simp
    rw [neg_add_cancel, h0_int, hneg1]
    simp only [Int.cast_zero, zero_mul, zero_add, sub_zero]
    exact ⟨by linarith, by linarith⟩
  · by_cases h_right : j = (N : ℤ) - 2
    · subst h_right
      have hlast : (N : ℤ) - 2 + 1 = (N : ℤ) - 1 := by omega
      have hnot : (N : ℤ) - 1 ≠ -1 := by omega
      have htop : centerCoord N q ((N : ℤ) - 1) = 1 := by simp [hnot]
      rw [hlast, htop, centerCoord_eq_interior (by omega) le_rfl]
      have hcast : (((N : ℤ) - 2 : ℤ) : ℝ) * gridStep N = 1 - 2 * gridStep N := by
        push_cast; linarith
      rw [hcast]
      exact ⟨by linarith, by linarith⟩
    · rw [centerCoord_succ_sub_interior (by omega) (by omega)]
      exact ⟨hhpos, by linarith⟩

/-- Points in `[h, 1 - h]` covered at level `q` can only belong to interior indices
`0 ≤ j ≤ N - 2`. -/
theorem index_mem_interior_of_mem_Icc_gridStep {N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : ℤ} (hj : j ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) {x : ℝ}
    (hx_cell : x ∈ Icc (lowerCornerCoord N q j) (upperCornerCoord N q j))
    (hx_int : x ∈ Icc (gridStep N) (1 - gridStep N)) :
    0 ≤ j ∧ j ≤ (N : ℤ) - 2 := by
  rcases level_shift_bounds (by omega : 1 ≤ N) hq1 hqN with
    ⟨hδpos, _, _, hNh, hqδ_le, hqm1_nn⟩
  rcases hj with ⟨hj_lo, hj_hi⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hj_eq : j = -1 := by omega
    subst hj_eq
    have hnot : (-1 : ℤ) ≠ (N : ℤ) - 1 := by omega
    have hhi : upperCornerCoord N q (-1) < gridStep N := by
      simp only [upperCornerCoord_apply, hnot, ↓reduceIte, neg_add_cancel, gridT_apply,
        Int.cast_zero, zero_mul, zero_add]
      linarith
    linarith [hx_cell.2, hx_int.1]
  · by_contra hgt
    have hj_eq : j = (N : ℤ) - 1 := by omega
    subst hj_eq
    have hnot : (N : ℤ) - 1 ≠ -1 := by omega
    have hlo : 1 - gridStep N < lowerCornerCoord N q ((N : ℤ) - 1) := by
      simp only [lowerCornerCoord_apply, hnot, ↓reduceIte, gridTDelta_apply, gridT_apply]
      have h1 : (((N : ℤ) - 1 : ℤ) : ℝ) * gridStep N = 1 - gridStep N := by
        push_cast; linarith
      linarith
    linarith [hx_cell.1, hx_int.2]

/-- Points in `[2h, 1 - 2h]` covered at level `q` satisfy `1 ≤ j ≤ N - 3` (so `j - 1, j, j + 1`
are all interior). -/
theorem index_mem_strict_interior_of_mem_Icc_two_gridStep {N q : ℕ} (hN : 4 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) {j : ℤ} (hj : j ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) {x : ℝ}
    (hx_cell : x ∈ Icc (lowerCornerCoord N q j) (upperCornerCoord N q j))
    (hx_int : x ∈ Icc (2 * gridStep N) (1 - 2 * gridStep N)) :
    1 ≤ j ∧ j ≤ (N : ℤ) - 3 := by
  rcases level_shift_bounds (by omega : 1 ≤ N) hq1 hqN with
    ⟨hδpos, _, _, hNh, hqδ_le, hqm1_nn⟩
  rcases index_mem_interior_of_mem_Icc_gridStep (by omega) hq1 hqN hj hx_cell
    ⟨by linarith [hx_int.1], by linarith [hx_int.2]⟩ with ⟨hj0, hjN2⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hj_eq : j = 0 := by omega
    subst hj_eq
    have hnot : (0 : ℤ) ≠ (N : ℤ) - 1 := by omega
    have hhi : upperCornerCoord N q 0 < 2 * gridStep N := by
      simp only [upperCornerCoord_apply, hnot, ↓reduceIte, zero_add, gridT_apply, Int.cast_one,
        one_mul]
      linarith
    linarith [hx_cell.2, hx_int.1]
  · by_contra hgt
    have hj_eq : j = (N : ℤ) - 2 := by omega
    subst hj_eq
    have hnot : (N : ℤ) - 2 ≠ -1 := by omega
    have hlo : 1 - 2 * gridStep N < lowerCornerCoord N q ((N : ℤ) - 2) := by
      simp only [lowerCornerCoord_apply, hnot, ↓reduceIte, gridTDelta_apply, gridT_apply]
      have h1 : (((N : ℤ) - 2 : ℤ) : ℝ) * gridStep N = 1 - 2 * gridStep N := by
        push_cast; linarith
      linarith
    linarith [hx_cell.1, hx_int.2]

/-! ### `d`-dimensional hypercubes, mapped corners/centers, and multi-level covering -/

/-- Relocated lower corner `v_q^j` in `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def lowerCorner {d : ℕ} (N q : ℕ) (j : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun p ↦ lowerCornerCoord N q (j p)

theorem lowerCorner_def {d : ℕ} :
    lowerCorner (d := d) = fun N q j ↦ WithLp.toLp 2 fun p ↦ lowerCornerCoord N q (j p) := by rfl

@[simp]
theorem lowerCorner_apply {d : ℕ} (N q : ℕ) (j : Fin d → ℤ) (p : Fin d) :
    lowerCorner N q j p = lowerCornerCoord N q (j p) := by rfl

/-- Relocated upper corner `ṽ_q^j` in `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def upperCorner {d : ℕ} (N q : ℕ) (j : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun p ↦ upperCornerCoord N q (j p)

theorem upperCorner_def {d : ℕ} :
    upperCorner (d := d) = fun N q j ↦ WithLp.toLp 2 fun p ↦ upperCornerCoord N q (j p) := by rfl

@[simp]
theorem upperCorner_apply {d : ℕ} (N q : ℕ) (j : Fin d → ℤ) (p : Fin d) :
    upperCorner N q j p = upperCornerCoord N q (j p) := by rfl

/-- Relocated hypercube center `c_q^j` in `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def hypercubeCenter {d : ℕ} (N q : ℕ) (j : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun p ↦ centerCoord N q (j p)

theorem hypercubeCenter_def {d : ℕ} :
    hypercubeCenter (d := d) = fun N q j ↦ WithLp.toLp 2 fun p ↦ centerCoord N q (j p) := by rfl

@[simp]
theorem hypercubeCenter_apply {d : ℕ} (N q : ℕ) (j : Fin d → ℤ) (p : Fin d) :
    hypercubeCenter N q j p = centerCoord N q (j p) := by rfl

/-- Relocated closed hypercube `C_q^j ∩ [0, 1]^d = ∏_p [v_q^{j_p}, ṽ_q^{j_p}]`. -/
@[nolint defsWithUnderscore]
noncomputable def hypercubeSet {d : ℕ} (N q : ℕ) (j : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ p : Fin d, x p ∈ Icc (lowerCornerCoord N q (j p)) (upperCornerCoord N q (j p))}

theorem hypercubeSet_def {d : ℕ} :
    hypercubeSet (d := d) = fun N q j ↦
      {x | ∀ p : Fin d,
        x p ∈ Icc (lowerCornerCoord N q (j p)) (upperCornerCoord N q (j p))} := by rfl

@[simp]
theorem mem_hypercubeSet_iff {d N q : ℕ} {j : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hypercubeSet N q j ↔
      ∀ p : Fin d, x p ∈ Icc (lowerCornerCoord N q (j p)) (upperCornerCoord N q (j p)) := by
  exact Iff.rfl

/-- Every relocated hypercube with `j p ∈ [-1, N - 1]` is contained in `unitCube d`, and its
center belongs to `hypercubeSet N q j`. -/
theorem hypercubeCenter_mem_unitCube {d N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : Fin d → ℤ} (hj : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) :
    hypercubeCenter N q j ∈ hypercubeSet N q j ∧ hypercubeSet N q j ⊆ unitCube d := by
  refine ⟨fun p ↦ ?_, fun x hx p ↦ ?_⟩
  · have hb := corner_and_center_bounds hN hq1 hqN (hj p)
    exact ⟨hb.2.1, hb.2.2.1⟩
  · have hb := corner_and_center_bounds hN hq1 hqN (hj p)
    exact ⟨hb.1.trans (hx p).1, (hx p).2.trans hb.2.2.2⟩

/-- Mapped lower corner `e_q^j = Ψ_q(v_q^j; λ)`. -/
@[nolint defsWithUnderscore]
noncomputable def mappedLowerCorner {d : ℕ} (N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (j : Fin d → ℤ) : ℝ :=
  kolmogorovMap N ν lam q (lowerCorner N q j)

theorem mappedLowerCorner_def {d : ℕ} :
    mappedLowerCorner (d := d) = fun N ν lam q j ↦
      kolmogorovMap N ν lam q (lowerCorner N q j) := by rfl

@[simp]
theorem mappedLowerCorner_apply {d : ℕ} (N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (j : Fin d → ℤ) :
    mappedLowerCorner N ν lam q j =
      ∑ p : Fin d, lam p * innerFun N ν q (lowerCornerCoord N q (j p)) := by
  simp [mappedLowerCorner_def]

/-- Mapped upper corner `ẽ_q^j = Ψ_q(ṽ_q^j; λ)`. -/
@[nolint defsWithUnderscore]
noncomputable def mappedUpperCorner {d : ℕ} (N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (j : Fin d → ℤ) : ℝ :=
  kolmogorovMap N ν lam q (upperCorner N q j)

theorem mappedUpperCorner_def {d : ℕ} :
    mappedUpperCorner (d := d) = fun N ν lam q j ↦
      kolmogorovMap N ν lam q (upperCorner N q j) := by rfl

@[simp]
theorem mappedUpperCorner_apply {d : ℕ} (N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (j : Fin d → ℤ) :
    mappedUpperCorner N ν lam q j =
      ∑ p : Fin d, lam p * innerFun N ν q (upperCornerCoord N q (j p)) := by
  simp [mappedUpperCorner_def]

/-- Mapped hypercube center `a_q^j = Ψ_q(c_q^j; λ)`. -/
@[nolint defsWithUnderscore]
noncomputable def mappedCenter {d : ℕ} (N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (j : Fin d → ℤ) : ℝ :=
  kolmogorovMap N ν lam q (hypercubeCenter N q j)

theorem mappedCenter_def {d : ℕ} :
    mappedCenter (d := d) = fun N ν lam q j ↦
      kolmogorovMap N ν lam q (hypercubeCenter N q j) := by rfl

@[simp]
theorem mappedCenter_apply {d : ℕ} (N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (j : Fin d → ℤ) :
    mappedCenter N ν lam q j =
      ∑ p : Fin d, lam p * innerFun N ν q (centerCoord N q (j p)) := by
  simp [mappedCenter_def]

/-- Hypercube image enclosure `e_q^j ≤ Ψ_q(x; λ) ≤ ẽ_q^j` for all `x ∈ hypercubeSet N q j`. -/
theorem kolmogorovMap_mem_Icc_mappedCorners {d N q : ℕ} {ν : ℝ} (hN : 2 ≤ N)
    (hν₀ : 0 ≤ ν) (hνh : ν ≤ gridStep N) {lam : Fin d → ℝ} (hlam : ∀ p, 0 ≤ lam p)
    {j : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ hypercubeSet N q j) :
    kolmogorovMap N ν lam q x ∈
      Icc (mappedLowerCorner N ν lam q j) (mappedUpperCorner N ν lam q j) := by
  have hmono : Monotone (innerFun N ν q) := by
    intro a b hab
    rw [innerFun_eq_sub (by omega), innerFun_eq_sub (by omega)]
    exact sub_le_sub_right (phi_monotone hN hν₀ hνh (by linarith)) _
  rw [mem_Icc, mappedLowerCorner_apply, mappedUpperCorner_apply, kolmogorovMap_apply]
  rw [mem_hypercubeSet_iff] at hx
  exact ⟨Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hmono (hx p).1) (hlam p),
    Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hmono (hx p).2) (hlam p)⟩

/-- Non-strict bracketing `e_q^j ≤ a_q^j ≤ ẽ_q^j` across all `j ∈ [-1, N - 1]^d`. -/
theorem mappedLowerCorner_le_mappedCenter_le_mappedUpperCorner {d N q : ℕ} {ν : ℝ} (hN : 2 ≤ N)
    (hν₀ : 0 ≤ ν) (hνh : ν ≤ gridStep N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {lam : Fin d → ℝ} (hlam : ∀ p, 0 ≤ lam p) {j : Fin d → ℤ}
    (hj : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) :
    mappedLowerCorner N ν lam q j ≤ mappedCenter N ν lam q j ∧
      mappedCenter N ν lam q j ≤ mappedUpperCorner N ν lam q j := by
  have hc := (hypercubeCenter_mem_unitCube hN hq1 hqN hj).1
  have hmem := kolmogorovMap_mem_Icc_mappedCorners hN hν₀ hνh hlam hc
  simpa [mappedCenter_def] using hmem

/-- Strict corner inequality `e_q^j < ẽ_q^j` for every active hypercube
(`j p ∈ activeIndexSet`). -/
theorem mappedLowerCorner_lt_mappedUpperCorner {d N q : ℕ} (hd : 0 < d) {ν : ℝ} (hN : 2 ≤ N)
    (hν₀ : 0 < ν) (hνh : ν < gridStep N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {lam : Fin d → ℝ} (hlam : ∀ p, 0 < lam p) {j : Fin d → ℤ}
    (hj : ∀ p, j p ∈ activeIndexSet N q) :
    mappedLowerCorner N ν lam q j < mappedUpperCorner N ν lam q j := by
  rw [mappedLowerCorner_apply, mappedUpperCorner_apply]
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun p _ ↦ ?_
  exact mul_lt_mul_of_pos_left
    (innerFun_strictMono hN hν₀ hνh q (lowerCornerCoord_lt_upperCornerCoord hN hq1 hqN (hj p)))
    (hlam p)

/-- Strict interior inequalities `e_q^j < a_q^j < ẽ_q^j` when `0 ≤ j p ≤ N - 2` for all `p`. -/
theorem mappedLowerCorner_lt_mappedCenter_lt_mappedUpperCorner {d N q : ℕ} (hd : 0 < d) {ν : ℝ}
    (hN : 2 ≤ N) (hν₀ : 0 < ν) (hνh : ν < gridStep N)
    {lam : Fin d → ℝ} (hlam : ∀ p, 0 < lam p) {j : Fin d → ℤ}
    (hj : ∀ p, 0 ≤ j p ∧ j p ≤ (N : ℤ) - 2) :
    mappedLowerCorner N ν lam q j < mappedCenter N ν lam q j ∧
      mappedCenter N ν lam q j < mappedUpperCorner N ν lam q j := by
  have hs := innerFun_strictMono hN hν₀ hνh q
  rw [mappedLowerCorner_apply, mappedCenter_apply, mappedUpperCorner_apply]
  refine ⟨Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun p _ ↦ ?_,
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun p _ ↦ ?_⟩
  · exact mul_lt_mul_of_pos_left
      (hs (interior_corner_lt_center_lt_upper hN (hj p).1 (hj p).2).1) (hlam p)
  · exact mul_lt_mul_of_pos_left
      (hs (interior_corner_lt_center_lt_upper hN (hj p).1 (hj p).2).2) (hlam p)

/-- Multi-level covering of `[0, 1]^d`: for every `x ∈ unitCube d` and `2 ≤ N`, there is a subset
`Q ⊆ Finset.Icc 1 N` with `(Finset.Icc 1 N \ Q).card ≤ d` (hence `N - d ≤ Q.card`) such that for
every `q ∈ Q`, `x` belongs to an active hypercube `hypercubeSet N q j`. -/
theorem exists_covering_levels {d N : ℕ} (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) :
    ∃ Q : Finset ℕ,
      Q ⊆ Finset.Icc 1 N ∧
        (Finset.Icc 1 N \ Q).card ≤ d ∧
        N - d ≤ Q.card ∧
        ∀ q ∈ Q, ∃ j : Fin d → ℤ, (∀ p, j p ∈ activeIndexSet N q) ∧ x ∈ hypercubeSet N q j := by
  classical
  rw [mem_unitCube_iff] at hx
  have hex : ∀ p : Fin d, ∃ r : ℕ, ∀ q ∈ Finset.Icc 1 N, q ≠ r →
      ∃ j ∈ activeIndexSet N q, x p ∈ shiftedIntervalSet N q j ∧ x p ∈ Icc (0 : ℝ) 1 :=
    fun p ↦ exists_unique_uncovered_level_bound hN (hx p)
  choose r hr using hex
  let bad : Finset ℕ := Finset.univ.image r
  let Q : Finset ℕ := Finset.Icc 1 N \ bad
  have hQ_sub : Q ⊆ Finset.Icc 1 N := Finset.sdiff_subset
  have hsdiff_sub : Finset.Icc 1 N \ Q ⊆ bad := by
    intro q hq
    rw [Finset.mem_sdiff] at hq
    by_contra hnbad
    exact hq.2 (Finset.mem_sdiff.mpr ⟨hq.1, hnbad⟩)
  have hbad_card : (Finset.Icc 1 N \ Q).card ≤ d :=
    (Finset.card_le_card hsdiff_sub).trans (Finset.card_image_le.trans (by simp))
  have htot : (Finset.Icc 1 N).card = N := by simp
  have hpart : (Finset.Icc 1 N \ Q).card + Q.card = N := by
    rw [Finset.card_sdiff_add_card_eq_card hQ_sub, htot]
  refine ⟨Q, hQ_sub, hbad_card, by omega, fun q hq ↦ ?_⟩
  rcases Finset.mem_sdiff.mp hq with ⟨hq_icc, hq_nbad⟩
  rcases Finset.mem_Icc.mp hq_icc with ⟨hq1, hqN⟩
  have hcov : ∀ p : Fin d, ∃ jp ∈ activeIndexSet N q,
      x p ∈ Icc (lowerCornerCoord N q jp) (upperCornerCoord N q jp) := by
    intro p
    have hne : q ≠ r p := fun heq ↦
      hq_nbad (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, heq.symm⟩)
    rcases hr p q hq_icc hne with ⟨jp, hjp, hx_sh, hx_01⟩
    refine ⟨jp, hjp, ?_⟩
    rw [Icc_lowerCornerCoord_upperCornerCoord hN hq1 hqN (activeIndexSet_subset_Icc N q hjp)]
    exact ⟨hx_sh, hx_01⟩
  choose j hj_act hj_mem using hcov
  exact ⟨j, hj_act, mem_hypercubeSet_iff.mpr hj_mem⟩

end Papers.arxiv_2508_04392

end
