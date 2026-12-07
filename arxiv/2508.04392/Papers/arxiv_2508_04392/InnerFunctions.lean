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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_04392.PiecewiseGenerator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Multi-Level Partitions, Inner Functions, and Kolmogorov Maps

Formalization of the `δ`-shifted 1D multi-level partitions `B_q^j`, `G_q^j`, `I_q^j`, `L_q`, the
normalized inner functions `innerFun` (Definition 2.1), and the Kolmogorov maps `kolmogorovMap`
(Definition 2.2 and Remark 2.2) from Section 2 of *Explicit Construction of Approximate Kolmogorov
Superpositions with C2 Smoothness* (`arXiv:2508.04392v2`).

## Main declarations

* `shiftedBlockSet`, `shiftedGapSet`, `shiftedIntervalSet`, `levelCoverSet`, `activeIndexSet`:
  `δ`-shifted 1D partitions (Eqs. (2.12)–(2.14)) and active interval indices.
* `exists_unique_uncovered_level_bound`, `card_uncovered_levels_le_one`: every `x ∈ [0, 1]` fails
  to be covered by an active shifted interval at most once across `q ∈ {1, …, N}`.
* `innerFun`: normalized `δ`-shifted inner function `ψ_q` (Definition 2.1) together with `C²`
  smoothness, strict monotonicity, `[0, 1]` surjectivity, and global derivative bounds.
* `kolmogorovMap`: superposition `Ψ_q(x) = ∑ p, λ_p * ψ_q(x_p)` on `EuclideanSpace ℝ (Fin d)`
  (Definition 2.2) and single-generator shift representation (Remark 2.2).

## Source correspondence

* Eqs. (2.12)–(2.14): `shiftedBlockSet`, `shiftedGapSet`, `shiftedIntervalSet`,
  `levelCoverSet`.
* Definition 2.1 (`Inner-fun`), Eqs. (2.17)–(2.20): `innerFun` and its
  closed-form shift, range, `C²` regularity, strict monotonicity, and derivative bounds.
* Definition 2.2 (`DefnIK`), Remark 2.2 (`singlephi`): `kolmogorovMap`, `kolmogorovMap_mem_Icc`,
  `kolmogorovMap_contDiff`, `kolmogorovMap_eq_shift`.

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2508_04392

open Set
open scoped ContDiff

/-! ### `δ`-shifted 1D multi-level partitions (Eqs. (2.12)–(2.14)) -/

/-- Shifted block `B_q^j = B^j + (q - 1) δ`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedBlockSet (N q : ℕ) (j : ℤ) : Set ℝ :=
  Icc (gridT N j + ((q : ℝ) - 1) * gridGap N) (gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N)

theorem shiftedBlockSet_def :
    shiftedBlockSet = fun (N q : ℕ) (j : ℤ) ↦
      Icc (gridT N j + ((q : ℝ) - 1) * gridGap N)
        (gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N) := by rfl

@[simp]
theorem shiftedBlockSet_apply (N q : ℕ) (j : ℤ) :
    shiftedBlockSet N q j =
      Icc (gridT N j + ((q : ℝ) - 1) * gridGap N)
        (gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N) := by rfl

/-- Shifted gap `G_q^j = G^j + (q - 1) δ`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedGapSet (N q : ℕ) (j : ℤ) : Set ℝ :=
  Icc (gridT N j + ((q : ℝ) - 1) * gridGap N) (gridTDelta N j + ((q : ℝ) - 1) * gridGap N)

theorem shiftedGapSet_def :
    shiftedGapSet = fun (N q : ℕ) (j : ℤ) ↦
      Icc (gridT N j + ((q : ℝ) - 1) * gridGap N)
        (gridTDelta N j + ((q : ℝ) - 1) * gridGap N) := by rfl

@[simp]
theorem shiftedGapSet_apply (N q : ℕ) (j : ℤ) :
    shiftedGapSet N q j =
      Icc (gridT N j + ((q : ℝ) - 1) * gridGap N)
        (gridTDelta N j + ((q : ℝ) - 1) * gridGap N) := by rfl

/-- Shifted interval `I_q^j = I^j + (q - 1) δ`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedIntervalSet (N q : ℕ) (j : ℤ) : Set ℝ :=
  Icc (gridTDelta N j + ((q : ℝ) - 1) * gridGap N) (gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N)

theorem shiftedIntervalSet_def :
    shiftedIntervalSet = fun (N q : ℕ) (j : ℤ) ↦
      Icc (gridTDelta N j + ((q : ℝ) - 1) * gridGap N)
        (gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N) := by rfl

@[simp]
theorem shiftedIntervalSet_apply (N q : ℕ) (j : ℤ) :
    shiftedIntervalSet N q j =
      Icc (gridTDelta N j + ((q : ℝ) - 1) * gridGap N)
        (gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N) := by rfl

/-- Level-`q` covering union `L_q = (⋃ j ∈ {-1, …, N - 1}, I_q^j) ∩ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def levelCoverSet (N q : ℕ) : Set ℝ :=
  (⋃ j ∈ Icc (-1 : ℤ) ((N : ℤ) - 1), shiftedIntervalSet N q j) ∩ Icc 0 1

theorem levelCoverSet_def :
    levelCoverSet = fun (N q : ℕ) ↦
      (⋃ j ∈ Icc (-1 : ℤ) ((N : ℤ) - 1), shiftedIntervalSet N q j) ∩ Icc 0 1 := by rfl

@[simp]
theorem levelCoverSet_apply (N q : ℕ) :
    levelCoverSet N q =
      (⋃ j ∈ Icc (-1 : ℤ) ((N : ℤ) - 1), shiftedIntervalSet N q j) ∩ Icc 0 1 := by rfl

/-- Active non-degenerate 1D interval index set `J_q` (`{0, …, N - 1}` for `q = 1`,
`{-1, …, N - 2}` for `q = N`, and `{-1, …, N - 1}` for `2 ≤ q ≤ N - 1`). -/
@[nolint defsWithUnderscore]
def activeIndexSet (N q : ℕ) : Set ℤ :=
  if q = 1 then Icc 0 ((N : ℤ) - 1)
  else if q = N then Icc (-1) ((N : ℤ) - 2)
  else Icc (-1) ((N : ℤ) - 1)

theorem activeIndexSet_def :
    activeIndexSet = fun (N q : ℕ) ↦
      if q = 1 then Icc 0 ((N : ℤ) - 1)
      else if q = N then Icc (-1) ((N : ℤ) - 2)
      else Icc (-1) ((N : ℤ) - 1) := by rfl

@[simp]
theorem activeIndexSet_apply (N q : ℕ) :
    activeIndexSet N q =
      if q = 1 then Icc 0 ((N : ℤ) - 1)
      else if q = N then Icc (-1) ((N : ℤ) - 2)
      else Icc (-1) ((N : ℤ) - 1) := by rfl

/-- Every active index lies in `[-1, N - 1]`. -/
theorem activeIndexSet_subset_Icc (N q : ℕ) :
    activeIndexSet N q ⊆ Icc (-1 : ℤ) ((N : ℤ) - 1) := by
  intro j hj
  rw [activeIndexSet_apply] at hj
  split_ifs at hj <;> exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- For any `x ∈ [0, 1]` and `2 ≤ N`, there is at most one level `r` such that any `q ∈ [1, N]`
different from `r` covers `x` with an active shifted interval `I_q^j` (`j ∈ activeIndexSet N q`). -/
theorem exists_unique_uncovered_level_bound {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ r : ℕ, ∀ q ∈ Finset.Icc 1 N, q ≠ r →
      ∃ j ∈ activeIndexSet N q, x ∈ shiftedIntervalSet N q j ∧ x ∈ Icc 0 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hδpos : 0 < gridGap N := gridGap_pos (by omega)
  have hNδ : (N : ℝ) * gridGap N = gridStep N := by
    rw [gridGap_apply, gridStep_apply]
    field_simp [hNne]
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · refine ⟨N, fun q hq hqN ↦ ?_⟩
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hq_le⟩
    have hq_lt : q ≤ N - 1 := by omega
    refine ⟨(N : ℤ) - 1, ?_, ?_, hx⟩
    · rw [activeIndexSet_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hqN)]
      split_ifs <;> exact ⟨by omega, le_rfl⟩
    · rw [shiftedIntervalSet_apply, gridTDelta_apply, gridT_apply, gridT_apply]
      have h1 : (((N : ℤ) - 1 + 1 : ℤ) : ℝ) * gridStep N = 1 := by
        rw [sub_add_cancel, Int.cast_natCast, gridStep_apply]
        exact mul_one_div_cancel hNne
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hq_le
      refine ⟨?_, ?_⟩
      · have hle : (q : ℝ) * gridGap N ≤ gridStep N := by
          rw [← hNδ]
          exact mul_le_mul_of_nonneg_right hqN' hδpos.le
        have h2 : (((N : ℤ) - 1 : ℤ) : ℝ) * gridStep N + gridStep N = 1 := by
          rw [← h1, sub_add_cancel]
          push_cast
          ring
        linarith
      · have : 0 ≤ ((q : ℝ) - 1) * gridGap N :=
          mul_nonneg (by linarith) hδpos.le
        linarith [h1]
  · let m : ℤ := ⌊x * (N : ℝ)⌋
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr (mul_nonneg hx.1 hNpos.le)
    have hm_lt : m < (N : ℤ) := by
      rw [Int.floor_lt, Int.cast_natCast]
      nlinarith [hx_lt]
    rcases gridT_floor_bounds (by omega : 1 ≤ N) x with ⟨hxm, hx_m1⟩
    change gridT N m ≤ x at hxm
    change x < gridT N (m + 1) at hx_m1
    let k : ℤ := ⌊(x - gridT N m) * ((N : ℝ) ^ 2)⌋
    have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hxm) (by positivity))
    have hk_lt : k < (N : ℤ) := by
      rw [Int.floor_lt, Int.cast_natCast]
      have hsub : x - gridT N m < gridStep N := by
        rw [gridT_add_one] at hx_m1
        linarith
      have hmul := mul_lt_mul_of_pos_right hsub (pow_pos hNpos 2)
      rw [gridStep_apply] at hmul
      field_simp [hNne] at hmul
      nlinarith
    have hk_le : gridT N m + (k : ℝ) * gridGap N ≤ x := by
      have hfl := div_le_div_of_nonneg_right (Int.floor_le ((x - gridT N m) * ((N : ℝ) ^ 2)))
        (sq_nonneg (N : ℝ))
      rw [gridGap_apply]
      field_simp [hNne] at hfl ⊢
      linarith
    have hk_gt : x < gridT N m + ((k : ℝ) + 1) * gridGap N := by
      have hfl := div_lt_div_of_pos_right
        (Int.lt_floor_add_one ((x - gridT N m) * ((N : ℝ) ^ 2))) (pow_pos hNpos 2)
      rw [gridGap_apply]
      field_simp [hNne] at hfl ⊢
      linarith
    refine ⟨k.toNat + 1, fun q hq hqr ↦ ?_⟩
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hqN⟩
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
    have hr_int : ((k.toNat + 1 : ℕ) : ℤ) = k + 1 := by omega
    rcases lt_or_gt_of_ne hqr with hq_lt | hq_gt
    · have hqk : (q : ℤ) ≤ k := by omega
      have hqk' : (q : ℝ) ≤ k := by exact_mod_cast hqk
      have hq_ne_N : q ≠ N := by omega
      refine ⟨m, ?_, ?_, hx⟩
      · rw [activeIndexSet_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_ne_N)]
        split_ifs <;> exact ⟨by omega, by omega⟩
      · rw [shiftedIntervalSet_apply, gridTDelta_apply]
        refine ⟨?_, ?_⟩
        · have : gridT N m + gridGap N + ((q : ℝ) - 1) * gridGap N =
              gridT N m + (q : ℝ) * gridGap N := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_right hqk' hδpos.le]
        · have : 0 ≤ ((q : ℝ) - 1) * gridGap N := mul_nonneg (by linarith) hδpos.le
          linarith
    · have hkq : k + 2 ≤ (q : ℤ) := by omega
      have hkq' : (k : ℝ) + 1 ≤ (q : ℝ) - 1 := by
        have : (k : ℝ) + 2 ≤ q := by exact_mod_cast hkq
        linarith
      have hq_ne_1 : q ≠ 1 := by omega
      refine ⟨m - 1, ?_, ?_, hx⟩
      · rw [activeIndexSet_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_ne_1)]
        split_ifs <;> exact ⟨by omega, by omega⟩
      · rw [shiftedIntervalSet_apply, gridTDelta_apply, sub_add_cancel]
        have hm1 : gridT N (m - 1) = gridT N m - gridStep N := by
          have := gridT_add_one N (m - 1)
          rw [sub_add_cancel] at this
          linarith
        refine ⟨?_, ?_⟩
        · rw [hm1]
          have hle : (q : ℝ) * gridGap N ≤ gridStep N := by
            rw [← hNδ]
            exact mul_le_mul_of_nonneg_right hqN' hδpos.le
          linarith
        · linarith [mul_le_mul_of_nonneg_right hkq' hδpos.le]

/-- Any finite subset of levels in `{1, …, N}` failing to cover `x ∈ [0, 1]` in `levelCoverSet N q`
has cardinality at most `1`. -/
theorem card_uncovered_levels_le_one {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) (huncov : ∀ q ∈ S, x ∉ levelCoverSet N q) :
    S.card ≤ 1 := by
  rcases exists_unique_uncovered_level_bound hN hx with ⟨r, hr⟩
  have hsub : S ⊆ {r} := by
    intro q hq
    rw [Finset.mem_singleton]
    by_contra hne
    rcases hr q (hS hq) hne with ⟨j, hj, hxj, _⟩
    exact huncov q hq ⟨mem_iUnion₂.mpr ⟨j, activeIndexSet_subset_Icc N q hj, hxj⟩, hx⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton r).le

/-! ### Inner functions `ψ_q` (Definition 2.1) -/

/-- Normalized `δ`-shifted inner function `ψ_q` at level `q`. -/
@[nolint defsWithUnderscore]
noncomputable def innerFun (N : ℕ) (ν : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  (phi N ν (x + (1 - (q : ℝ)) * gridGap N) - phi N ν ((1 - (q : ℝ)) * gridGap N)) /
    (phi N ν (1 + (1 - (q : ℝ)) * gridGap N) - phi N ν ((1 - (q : ℝ)) * gridGap N))

theorem innerFun_def :
    innerFun = fun (N : ℕ) ν (q : ℕ) x ↦
      (phi N ν (x + (1 - (q : ℝ)) * gridGap N) - phi N ν ((1 - (q : ℝ)) * gridGap N)) /
        (phi N ν (1 + (1 - (q : ℝ)) * gridGap N) - phi N ν ((1 - (q : ℝ)) * gridGap N)) := by rfl

theorem innerFun_apply (N : ℕ) (ν : ℝ) (q : ℕ) (x : ℝ) :
    innerFun N ν q x =
      (phi N ν (x + (1 - (q : ℝ)) * gridGap N) - phi N ν ((1 - (q : ℝ)) * gridGap N)) /
        (phi N ν (1 + (1 - (q : ℝ)) * gridGap N) - phi N ν ((1 - (q : ℝ)) * gridGap N)) := by rfl

/-- Closed-form evaluation of `φ((1 - q) δ)` on `I⁻¹`. -/
theorem phi_negShift_eq {N q : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    phi N ν ((1 - (q : ℝ)) * gridGap N) =
      (gridStep N - ν) * (shapeP (((N : ℝ) - q) / (N - 1)) - 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hmem : (1 - (q : ℝ)) * gridGap N ∈ intervalSet N (-1) := by
    rw [intervalSet_apply, gridTDelta_apply, gridT_apply, gridT_apply]
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
    have hδ0 : 0 ≤ gridGap N := (gridGap_pos (by omega : 1 ≤ N)).le
    refine ⟨?_, ?_⟩
    · rw [gridStep_apply, gridGap_apply]
      have hsub : 1 - (N : ℝ) ≤ 1 - q := by linarith
      have hmul : (1 - (N : ℝ)) * (1 / (N : ℝ) ^ 2) ≤ (1 - q) * (1 / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hsub (by positivity)
      have hid : (((-1 : ℤ) : ℝ) * (1 / (N : ℝ)) + 1 / (N : ℝ) ^ 2) =
          (1 - (N : ℝ)) * (1 / (N : ℝ) ^ 2) := by
        field_simp [hNpos.ne']
        ring
      linarith
    · have : (1 - (q : ℝ)) * gridGap N ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hδ0
      simpa using this
  rw [phi_eq_interval hN hmem]
  have harg : ((1 - (q : ℝ)) * gridGap N - gridTDelta N (-1)) / (gridStep N - gridGap N) =
      ((N : ℝ) - q) / (N - 1) := by
    rw [gridTDelta_apply, gridT_apply, gridStep_apply, gridGap_apply]
    field_simp [hNpos.ne', hN1pos.ne']
    ring
  have ht1 : gridT N (-1) = -gridStep N := by
    rw [gridT_apply]
    simp
  rw [harg, ht1]
  ring

/-- Normalization denominator `φ(1 + (1 - q) δ) - φ((1 - q) δ) = 1`. -/
theorem phi_one_add_sub_eq_one {N : ℕ} {ν : ℝ} (hN : 1 ≤ N) (q : ℕ) :
    phi N ν (1 + (1 - (q : ℝ)) * gridGap N) - phi N ν ((1 - (q : ℝ)) * gridGap N) = 1 := by
  rw [add_comm 1 ((1 - (q : ℝ)) * gridGap N), phi_add_one hN]
  ring

/-- Simplified translation-subtraction formula for `innerFun`. -/
theorem innerFun_eq_sub {N : ℕ} {ν : ℝ} (hN : 1 ≤ N) (q : ℕ) (x : ℝ) :
    innerFun N ν q x =
      phi N ν (x + (1 - (q : ℝ)) * gridGap N) - phi N ν ((1 - (q : ℝ)) * gridGap N) := by
  rw [innerFun_apply, phi_one_add_sub_eq_one hN, div_one]

/-- Range bound `ν - h ≤ φ((1 - q) δ) ≤ 0` for `1 ≤ q ≤ N`. -/
theorem phi_negShift_mem_Icc {N q : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hνh : ν ≤ gridStep N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    phi N ν ((1 - (q : ℝ)) * gridGap N) ∈ Icc (ν - gridStep N) 0 := by
  rw [phi_negShift_eq hN hq1 hqN]
  have hN1pos : 0 < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have harg : ((N : ℝ) - q) / (N - 1) ∈ Icc 0 1 :=
    ⟨div_nonneg (by linarith) hN1pos.le, (div_le_one hN1pos).mpr (by linarith)⟩
  have hp := shapeP_mem_Icc harg
  have hsub : 0 ≤ gridStep N - ν := sub_nonneg.mpr hνh
  exact ⟨by nlinarith [hp.1], mul_nonpos_of_nonneg_of_nonpos hsub (by linarith [hp.2])⟩

/-- `innerFun` vanishes at `0`. -/
theorem innerFun_zero (N : ℕ) (ν : ℝ) (q : ℕ) : innerFun N ν q 0 = 0 := by
  simp [innerFun_apply]

/-- `innerFun` equals `1` at `1` for `1 ≤ N`. -/
theorem innerFun_one {N : ℕ} {ν : ℝ} (hN : 1 ≤ N) (q : ℕ) : innerFun N ν q 1 = 1 := by
  rw [innerFun_eq_sub hN, add_comm 1 _, phi_add_one hN]
  ring

/-- `innerFun` maps `[0, 1]` into `[0, 1]`. -/
theorem innerFun_mem_Icc {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν) (hνh : ν ≤ gridStep N)
    (q : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) : innerFun N ν q x ∈ Icc 0 1 := by
  have hN1 : 1 ≤ N := by omega
  have hmono : Monotone (innerFun N ν q) := by
    intro a b hab
    rw [innerFun_eq_sub hN1, innerFun_eq_sub hN1]
    exact sub_le_sub_right (phi_monotone hN hν₀ hνh (by linarith)) _
  exact ⟨innerFun_zero N ν q ▸ hmono hx.1, innerFun_one hN1 q ▸ hmono hx.2⟩

/-- `innerFun N ν q` is `C²`-smooth on `ℝ` for `2 ≤ N`. -/
theorem innerFun_contDiff {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (q : ℕ) :
    ContDiff ℝ 2 (innerFun N ν q) := by
  have hN1 : 1 ≤ N := by omega
  have hfn : innerFun N ν q = fun x ↦
      phi N ν (x + (1 - (q : ℝ)) * gridGap N) - phi N ν ((1 - (q : ℝ)) * gridGap N) :=
    funext (innerFun_eq_sub hN1 q)
  rw [hfn]
  exact ((phi_contDiff hN).comp (contDiff_id.add contDiff_const)).sub contDiff_const

/-- `innerFun N ν q` maps `[0, 1]` surjectively onto `[0, 1]`. -/
theorem innerFun_image_Icc {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν) (hνh : ν ≤ gridStep N)
    (q : ℕ) : innerFun N ν q '' Icc 0 1 = Icc 0 1 := by
  have hN1 : 1 ≤ N := by omega
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact innerFun_mem_Icc hN hν₀ hνh q hx
  · have hiv := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      (innerFun_contDiff (ν := ν) hN q).continuous.continuousOn
    simpa only [innerFun_zero, innerFun_one hN1] using hiv

/-- `innerFun N ν q` is strictly increasing on `ℝ`. -/
theorem innerFun_strictMono {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 < ν) (hνh : ν < gridStep N)
    (q : ℕ) : StrictMono (innerFun N ν q) := by
  have hN1 : 1 ≤ N := by omega
  intro a b hab
  rw [innerFun_eq_sub hN1, innerFun_eq_sub hN1]
  exact sub_lt_sub_right (phi_strictMono hN hν₀ hνh (by linarith)) _

private lemma deriv_innerFun_eq {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (q : ℕ) (x : ℝ) :
    deriv (innerFun N ν q) x = deriv (phi N ν) (x + (1 - (q : ℝ)) * gridGap N) := by
  have hN1 : 1 ≤ N := by omega
  let c : ℝ := (1 - (q : ℝ)) * gridGap N
  have hfn : innerFun N ν q = fun y ↦ phi N ν (y + c) - phi N ν c :=
    funext (innerFun_eq_sub hN1 q)
  have hd : HasDerivAt (fun y ↦ phi N ν (y + c) - phi N ν c) (phiDeriv N ν (x + c)) x := by
    have hadd : HasDerivAt (fun y : ℝ ↦ y + c) 1 x := (hasDerivAt_id' x).add_const c
    exact (((hasDerivAt_phi hN (x + c)).comp x hadd).sub_const (phi N ν c)).congr_deriv (mul_one _)
  rw [hfn, hd.deriv, deriv_phi_eq hN]

private lemma iteratedDeriv_two_innerFun_eq {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (q : ℕ) (x : ℝ) :
    iteratedDeriv 2 (innerFun N ν q) x =
      iteratedDeriv 2 (phi N ν) (x + (1 - (q : ℝ)) * gridGap N) := by
  let c : ℝ := (1 - (q : ℝ)) * gridGap N
  have hfn1 : deriv (innerFun N ν q) = (phiDeriv N ν ∘ fun y ↦ y + c) := by
    ext y
    simp [deriv_innerFun_eq hN q y, deriv_phi_eq hN, c]
  have hadd : HasDerivAt (fun y : ℝ ↦ y + c) 1 x := (hasDerivAt_id' x).add_const c
  have hd2 := ((hasDerivAt_phiDeriv (ν := ν) hN (x + c)).comp x hadd).congr_deriv (mul_one _)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfn1, hd2.deriv, iteratedDeriv_two_phi_eq hN]

/-- Nonnegativity of `deriv (innerFun N ν q)`. -/
theorem innerFun_deriv_nonneg {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν) (hνh : ν ≤ gridStep N)
    (q : ℕ) (x : ℝ) : 0 ≤ deriv (innerFun N ν q) x := by
  rw [deriv_innerFun_eq hN]
  exact (phi_monotone hN hν₀ hνh).deriv_nonneg

/-- Global upper bound on `deriv (innerFun N ν q)`. -/
theorem innerFun_deriv_le {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν) (hνh : ν ≤ gridStep N)
    (q : ℕ) (x : ℝ) :
    deriv (innerFun N ν q) x ≤
      max (2 * (ν / gridGap N)) ((15 / 8) * ((gridStep N - ν) / (gridStep N - gridGap N))) := by
  rw [deriv_innerFun_eq hN]
  let t : ℝ := x + (1 - (q : ℝ)) * gridGap N
  rcases mem_gapSet_or_intervalSet (by omega : 1 ≤ N) t with ht | ht
  · exact ((le_abs_self _).trans (abs_deriv_phi_le_on_gap hN hν₀ ht)).trans (le_max_left _ _)
  · exact ((le_abs_self _).trans (abs_deriv_phi_le_on_interval hN hνh ht)).trans
      (le_max_right _ _)

/-- Global bound on `|iteratedDeriv 2 (innerFun N ν q)|`. -/
theorem abs_innerFun_deriv2_le {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν)
    (hνh : ν ≤ gridStep N) (q : ℕ) (x : ℝ) :
    |iteratedDeriv 2 (innerFun N ν q) x| ≤
      max (2 * Real.pi * (ν / gridGap N ^ 2))
        ((10 / Real.sqrt 3) * ((gridStep N - ν) / (gridStep N - gridGap N) ^ 2)) := by
  rw [iteratedDeriv_two_innerFun_eq hN]
  let t : ℝ := x + (1 - (q : ℝ)) * gridGap N
  rcases mem_gapSet_or_intervalSet (by omega : 1 ≤ N) t with ht | ht
  · exact (abs_iteratedDeriv_two_phi_le_on_gap hN hν₀ ht).trans (le_max_left _ _)
  · exact (abs_iteratedDeriv_two_phi_le_on_interval hN hνh ht).trans (le_max_right _ _)

/-! ### Kolmogorov maps `Ψ_q` (Definition 2.2 and Remark 2.2) -/

/-- Kolmogorov map `Ψ_q(x) = ∑ p, λ_p * ψ_q(x_p)` on `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def kolmogorovMap {d : ℕ} (N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p : Fin d, lam p * innerFun N ν q (x p)

theorem kolmogorovMap_def {d : ℕ} :
    kolmogorovMap (d := d) =
      fun (N : ℕ) ν (lam : Fin d → ℝ) (q : ℕ) (x : EuclideanSpace ℝ (Fin d)) ↦
        ∑ p : Fin d, lam p * innerFun N ν q (x p) := by rfl

@[simp]
theorem kolmogorovMap_apply {d : ℕ} (N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kolmogorovMap N ν lam q x = ∑ p : Fin d, lam p * innerFun N ν q (x p) := by rfl

/-- `kolmogorovMap` maps `[0, 1]^d` into `[0, ∑ p, lam p]` for nonnegative weights. -/
theorem kolmogorovMap_mem_Icc {d N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hν₀ : 0 ≤ ν)
    (hνh : ν ≤ gridStep N) {lam : Fin d → ℝ} (hlam : ∀ p, 0 ≤ lam p) (q : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ p, x p ∈ Icc 0 1) :
    kolmogorovMap N ν lam q x ∈ Icc 0 (∑ p : Fin d, lam p) := by
  rw [kolmogorovMap_apply]
  refine ⟨Finset.sum_nonneg fun p _ ↦ ?_, Finset.sum_le_sum fun p _ ↦ ?_⟩
  · exact mul_nonneg (hlam p) (innerFun_mem_Icc hN hν₀ hνh q (hx p)).1
  · exact mul_le_of_le_one_right (hlam p) (innerFun_mem_Icc hN hν₀ hνh q (hx p)).2

/-- `kolmogorovMap N ν lam q` is `C²`-smooth on `EuclideanSpace ℝ (Fin d)`. -/
theorem kolmogorovMap_contDiff {d N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (lam : Fin d → ℝ) (q : ℕ) :
    ContDiff ℝ 2 (kolmogorovMap (d := d) N ν lam q) := by
  have hfn : kolmogorovMap (d := d) N ν lam q =
      fun x ↦ ∑ p : Fin d, lam p * innerFun N ν q (EuclideanSpace.proj p x) := by
    ext x
    simp [kolmogorovMap_apply]
  rw [hfn]
  refine ContDiff.sum fun p _ ↦ ?_
  exact contDiff_const.mul ((innerFun_contDiff hN q).comp
    (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff)

/-- Shift-and-offset form of `kolmogorovMap` at level `l + 1` via the single generator `phi`. -/
theorem kolmogorovMap_eq_shift {d N : ℕ} {ν : ℝ} (hN : 1 ≤ N) (lam : Fin d → ℝ) (l : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kolmogorovMap N ν lam (l + 1) x =
      ∑ p : Fin d, lam p *
        (phi N ν (x p + (-gridGap N) * (l : ℝ)) + (-phi N ν ((-gridGap N) * (l : ℝ)))) := by
  rw [kolmogorovMap_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [innerFun_eq_sub hN]
  have hshift : (1 - ((l + 1 : ℕ) : ℝ)) * gridGap N = (-gridGap N) * (l : ℝ) := by
    push_cast
    ring
  rw [hshift, sub_eq_add_neg]

end Papers.arxiv_2508_04392

end
