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

public import Papers.arxiv_2508_04392.ParameterChoices
public import Papers.arxiv_2508_04392.RowMajorIndexing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube Separation and Abscissa Monotonicity (Lemma 3.1 & Theorem 3.1)

Formalization of the 1D inner-function increments, the corner and center image sequences `E_q` and
`A_q`, hypercube separation under admissible weights (Lemma 3.1 and Theorem 3.1), and the relaxed
center-monotonicity criterion (Remark 3.1) from Section 3.2 of *Explicit Construction of
Approximate Kolmogorov Superpositions with C2 Smoothness* (`arXiv:2508.04392v2`) under standard
Lean axioms.

## Main declarations

* `innerFun_lower_sub_upper_ge`, `innerFun_lower_succ_sub_upper`,
  `innerFun_center_succ_sub_interior`, `innerFun_center_succ_sub_ge`,
  `mappedCenter_update_succ_sub`: 1D and row-wise spacing identities.
* `cornerSeq`, `fullCornerSeq`, `abscissaSeq`: ordered corner sequences `E_q` (active and full
  grid) and mapped-center abscissa sequence `A_q`.
* `cornerSeq_strictMono`, `abscissaSeq_strictMono`, `fullCornerSeq_strictMono_interior`: Lemma 3.1
  (`lmm:Hypercube-Sep`).
* `cornerSeq_strictMono_star`, `abscissaSeq_strictMono_star`: Theorem 3.1 (`Hypercube-Sep`).
* `abscissaSeq_strictMono_of_relaxed`: Remark 3.1 (`Cond-lambda`).

## Source correspondence

* Eqs. (3.10)–(3.12): `mappedCenter_update_succ_sub`, `abscissaSeq`,
  `cornerSeq`, `fullCornerSeq`.
* Lemma 3.1 (`lmm:Hypercube-Sep`, Eq. (3.13)): `cornerSeq_strictMono`,
  `abscissaSeq_strictMono`, `fullCornerSeq_strictMono_interior`.
* Theorem 3.1 (`Hypercube-Sep`), Remark 3.1 (`Cond-lambda`), Section 4.1(iii):
  `cornerSeq_strictMono_star`, `abscissaSeq_strictMono_star`, `abscissaSeq_strictMono_of_relaxed`,
  `mappedCorners_eq_of_nu_eq_gridStep`.

## Formalization Notes

At `q = 1` and `q = N`, the full `(N + 1)^d` corner sequence `fullCornerSeq` has coinciding
endpoint corners (`e_1^{(-1,…,-1)} = ẽ_1^{(-1,…,-1)} = 0` and
`e_N^{(N-1,…,N-1)} = ẽ_N^{(N-1,…,N-1)} = ∑ λ_p`), whereas restricting to the active non-degenerate
hypercubes `activeIndexSet N q` (Section 3.1 and Lemma 3.1 proof) makes `cornerSeq` strictly
increasing at all levels `1 ≤ q ≤ N`, while `abscissaSeq` is strictly increasing on the full
`(N + 1)^d` grid at all levels `1 ≤ q ≤ N`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_04392

open Set

/-! ### 1D inner-function increments and row-wise spacing -/

private lemma n_mul_gridStep_local {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) * gridStep N = 1 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [gridStep_apply]
  exact mul_one_div_cancel hNne

/-- Lower-to-upper jump `ψ_q(v_q^j) - ψ_q(ṽ_q^j) ≥ ν - h` across every `j ∈ [-1, N - 1]`. -/
theorem innerFun_lower_sub_upper_ge {N q : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hνh : ν ≤ gridStep N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) {j : ℤ} (hj : j ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) :
    ν - gridStep N ≤
      innerFun N ν q (lowerCornerCoord N q j) - innerFun N ν q (upperCornerCoord N q j) := by
  have hN1 : 1 ≤ N := by omega
  have hshift_mem := phi_negShift_mem_Icc hN hνh hq1 hqN
  rcases hj with ⟨_, _⟩
  by_cases hj1 : j = -1
  · subst hj1
    have hnot : (-1 : ℤ) ≠ (N : ℤ) - 1 := by omega
    have hlo : lowerCornerCoord N q (-1) = 0 := by simp
    have hhi : upperCornerCoord N q (-1) = gridT N 0 + ((q : ℝ) - 1) * gridGap N := by simp [hnot]
    rw [hlo, innerFun_zero, hhi, innerFun_eq_sub hN1]
    have harg : gridT N 0 + ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N = gridT N 0 := by
      ring
    rw [harg, phi_gridT hN1, gridT_apply]
    simp only [Int.cast_zero, zero_mul]
    linarith [hshift_mem.1]
  · by_cases hj2 : j = (N : ℤ) - 1
    · subst hj2
      have hhi : upperCornerCoord N q ((N : ℤ) - 1) = 1 := by simp
      have hlo : lowerCornerCoord N q ((N : ℤ) - 1) =
          gridTDelta N ((N : ℤ) - 1) + ((q : ℝ) - 1) * gridGap N := by simp [hj1]
      rw [hhi, innerFun_one hN1, hlo, innerFun_eq_sub hN1]
      have harg : gridTDelta N ((N : ℤ) - 1) + ((q : ℝ) - 1) * gridGap N +
          (1 - (q : ℝ)) * gridGap N = gridTDelta N ((N : ℤ) - 1) := by ring
      have ht : gridT N ((N : ℤ) - 1) = 1 - gridStep N := by
        rw [gridT_apply]
        have hNh := n_mul_gridStep_local hN1
        push_cast; linarith
      rw [harg, phi_gridTDelta hN, ht]
      linarith [hshift_mem.2]
    · have hlo : lowerCornerCoord N q j = gridTDelta N j + ((q : ℝ) - 1) * gridGap N := by
        simp [hj1]
      have hhi : upperCornerCoord N q j = gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N := by
        simp [hj2]
      rw [hlo, hhi, innerFun_eq_sub hN1, innerFun_eq_sub hN1]
      have h1 : gridTDelta N j + ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N =
          gridTDelta N j := by ring
      have h2 : gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N =
          gridT N (j + 1) := by ring
      rw [h1, h2, phi_gridTDelta hN, phi_gridT hN1, gridT_add_one]
      linarith

/-- Gap jump `ψ_q(v_q^{j + 1}) - ψ_q(ṽ_q^j) = ν` across every adjacent pair `-1 ≤ j ≤ N - 2`. -/
theorem innerFun_lower_succ_sub_upper {N q : ℕ} {ν : ℝ} (hN : 2 ≤ N) {j : ℤ}
    (hj1 : -1 ≤ j) (hj2 : j ≤ (N : ℤ) - 2) :
    innerFun N ν q (lowerCornerCoord N q (j + 1)) -
      innerFun N ν q (upperCornerCoord N q j) = ν := by
  have hN1 : 1 ≤ N := by omega
  have hnot_lo : j + 1 ≠ -1 := by omega
  have hnot_hi : j ≠ (N : ℤ) - 1 := by omega
  have hlo : lowerCornerCoord N q (j + 1) =
      gridTDelta N (j + 1) + ((q : ℝ) - 1) * gridGap N := by simp [hnot_lo]
  have hhi : upperCornerCoord N q j = gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N := by
    simp [hnot_hi]
  rw [hlo, hhi, innerFun_eq_sub hN1, innerFun_eq_sub hN1]
  have h1 : gridTDelta N (j + 1) + ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N =
      gridTDelta N (j + 1) := by ring
  have h2 : gridT N (j + 1) + ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N =
      gridT N (j + 1) := by ring
  rw [h1, h2, phi_gridTDelta hN, phi_gridT hN1]
  ring

private lemma phi_interior_center_shift {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (j : ℤ) :
    phi N ν ((j : ℝ) * gridStep N + (gridStep N + gridGap N) / 2) =
      gridT N j + (gridStep N + ν) / 2 := by
  have hhδ : gridStep N - gridGap N ≠ 0 := (sub_pos.mpr (gridGap_lt_gridStep hN)).ne'
  have hmem : (j : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 ∈ intervalSet N j := by
    rw [intervalSet_apply, gridTDelta_apply, gridT_add_one, gridT_apply]
    have hlt := gridGap_lt_gridStep hN
    exact ⟨by linarith, by linarith⟩
  rw [phi_eq_interval hN hmem]
  have harg : ((j : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 - gridTDelta N j) /
      (gridStep N - gridGap N) = 1 / 2 := by
    rw [gridTDelta_apply, gridT_apply]
    field_simp [hhδ]
    ring
  rw [harg, shapeP_half]
  ring

/-- Exact interior center increment `ψ_q(c_q^{j + 1}) - ψ_q(c_q^j) = h` for `0 ≤ j ≤ N - 3`. -/
theorem innerFun_center_succ_sub_interior {N q : ℕ} {ν : ℝ} (hN : 2 ≤ N) {j : ℤ}
    (hj0 : 0 ≤ j) (hjN3 : j ≤ (N : ℤ) - 3) :
    innerFun N ν q (centerCoord N q (j + 1)) - innerFun N ν q (centerCoord N q j) = gridStep N := by
  have hN1 : 1 ≤ N := by omega
  rw [centerCoord_eq_interior (by omega) (by omega), centerCoord_eq_interior hj0 (by omega),
    innerFun_eq_sub hN1, innerFun_eq_sub hN1]
  have h1 : ((j + 1 : ℤ) : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 +
      ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N =
      ((j + 1 : ℤ) : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 := by ring
  have h2 : (j : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 +
      ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N =
      (j : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 := by ring
  rw [h1, h2, phi_interior_center_shift hN (j + 1), phi_interior_center_shift hN j, gridT_add_one]
  ring

/-- Uniform lower bound `ψ_q(c_q^{j + 1}) - ψ_q(c_q^j) ≥ (h + ν) / 2` for `-1 ≤ j ≤ N - 2`. -/
theorem innerFun_center_succ_sub_ge {N q : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hνh : ν ≤ gridStep N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) {j : ℤ} (hj1 : -1 ≤ j) (hj2 : j ≤ (N : ℤ) - 2) :
    (gridStep N + ν) / 2 ≤
      innerFun N ν q (centerCoord N q (j + 1)) - innerFun N ν q (centerCoord N q j) := by
  have hN1 : 1 ≤ N := by omega
  have hshift := phi_negShift_mem_Icc hN hνh hq1 hqN
  by_cases h_left : j = -1
  · subst h_left
    have hneg1 : centerCoord N q (-1) = 0 := by simp
    rw [neg_add_cancel, hneg1, innerFun_zero, sub_zero,
      centerCoord_eq_interior le_rfl (by omega), innerFun_eq_sub hN1]
    have h1 : ((0 : ℤ) : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 +
        ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N =
        ((0 : ℤ) : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 := by ring
    rw [h1, phi_interior_center_shift hN 0, gridT_apply]
    simp only [Int.cast_zero, zero_mul, zero_add]
    linarith [hshift.2]
  · by_cases h_right : j = (N : ℤ) - 2
    · subst h_right
      have hlast : (N : ℤ) - 2 + 1 = (N : ℤ) - 1 := by omega
      have hnot : (N : ℤ) - 1 ≠ -1 := by omega
      have htop : centerCoord N q ((N : ℤ) - 1) = 1 := by simp [hnot]
      rw [hlast, htop, innerFun_one hN1, centerCoord_eq_interior (by omega) le_rfl,
        innerFun_eq_sub hN1]
      have h1 : (((N : ℤ) - 2 : ℤ) : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 +
          ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N =
          (((N : ℤ) - 2 : ℤ) : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 := by ring
      have ht : gridT N ((N : ℤ) - 2) = 1 - 2 * gridStep N := by
        rw [gridT_apply]
        have hNh := n_mul_gridStep_local hN1
        push_cast; linarith
      rw [h1, phi_interior_center_shift hN ((N : ℤ) - 2), ht]
      linarith [hshift.1]
    · rw [innerFun_center_succ_sub_interior hN (by omega) (by omega)]
      linarith

/-- Row-wise interior center spacing `a_{q, k + 1}^{j, p} - a_{q, k}^{j, p} = λ_p * h` for
`0 ≤ k ≤ N - 3`. -/
theorem mappedCenter_update_succ_sub {d N q : ℕ} {ν : ℝ} (hN : 2 ≤ N) (lam : Fin d → ℝ)
    (j : Fin d → ℤ) (p : Fin d) {k : ℤ} (hk0 : 0 ≤ k) (hkN3 : k ≤ (N : ℤ) - 3) :
    mappedCenter N ν lam q (Function.update j p (k + 1)) -
      mappedCenter N ν lam q (Function.update j p k) = lam p * gridStep N := by
  classical
  rw [mappedCenter_apply, mappedCenter_apply, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ l : Fin d, (lam l * innerFun N ν q (centerCoord N q (Function.update j p (k + 1) l)) -
        lam l * innerFun N ν q (centerCoord N q (Function.update j p k l)))) =
        lam p *
          (innerFun N ν q (centerCoord N q (k + 1)) - innerFun N ν q (centerCoord N q k)) := by
    rw [Finset.sum_eq_single p]
    · simp [mul_sub]
    · intro l _ hlp
      simp [Function.update_of_ne hlp]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  rw [hsum, innerFun_center_succ_sub_interior hN hk0 hkN3]

/-- In the degenerate constant-on-intervals case `ν = h`, every hypercube with
`j p ∈ [-1, N - 1]` collapses to a single image value `e_q^j = a_q^j = ẽ_q^j`. -/
theorem mappedCorners_eq_of_nu_eq_gridStep {d N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (lam : Fin d → ℝ) {j : Fin d → ℤ} (hj : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) :
    mappedLowerCorner N (gridStep N) lam q j = mappedCenter N (gridStep N) lam q j ∧
      mappedCenter N (gridStep N) lam q j = mappedUpperCorner N (gridStep N) lam q j := by
  have hN1 : 1 ≤ N := by omega
  have hmono : Monotone (innerFun N (gridStep N) q) := by
    intro a b hab
    rw [innerFun_eq_sub hN1, innerFun_eq_sub hN1]
    exact sub_le_sub_right (phi_monotone hN (gridStep_pos hN1).le le_rfl (by linarith)) _
  have h1d : ∀ k ∈ Icc (-1 : ℤ) ((N : ℤ) - 1),
      innerFun N (gridStep N) q (lowerCornerCoord N q k) =
        innerFun N (gridStep N) q (upperCornerCoord N q k) ∧
      innerFun N (gridStep N) q (centerCoord N q k) =
        innerFun N (gridStep N) q (upperCornerCoord N q k) := by
    intro k hk
    have hge := innerFun_lower_sub_upper_ge hN le_rfl hq1 hqN hk
    have hb := corner_and_center_bounds hN hq1 hqN hk
    have hle1 := hmono hb.2.1
    have hle2 := hmono hb.2.2.1
    exact ⟨by linarith, by linarith⟩
  rw [mappedLowerCorner_apply, mappedCenter_apply, mappedUpperCorner_apply]
  exact ⟨Finset.sum_congr rfl fun p _ ↦ by rw [(h1d (j p) (hj p)).1, (h1d (j p) (hj p)).2],
    Finset.sum_congr rfl fun p _ ↦ by rw [(h1d (j p) (hj p)).2]⟩

/-! ### Ordered corner and center sequences `E_q` and `A_q` -/

/-- Row-major mapped-center abscissa sequence `A_q` on `Fin ((N + 1) ^ d)`. -/
@[nolint defsWithUnderscore]
noncomputable def abscissaSeq (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (k : Fin ((N + 1) ^ d)) : ℝ :=
  mappedCenter N ν lam q (rowMajorTuple d N k)

theorem abscissaSeq_def (d N : ℕ) :
    abscissaSeq d N = fun ν lam q k ↦ mappedCenter N ν lam q (rowMajorTuple d N k) := by rfl

@[simp]
theorem abscissaSeq_apply (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (k : Fin ((N + 1) ^ d)) :
    abscissaSeq d N ν lam q k = mappedCenter N ν lam q (rowMajorTuple d N k) := by rfl

/-- Active-grid mapped-corner sequence `E_q` of length `2 * (activeGridBase N q) ^ d`. -/
@[nolint defsWithUnderscore]
noncomputable def cornerSeq (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (m : Fin (2 * (activeGridBase N q) ^ d)) : ℝ :=
  let k : Fin ((activeGridBase N q) ^ d) := ⟨m.1 / 2, by omega⟩
  if m.1 % 2 = 0 then mappedLowerCorner N ν lam q (activeRowMajorTuple d N q k)
  else mappedUpperCorner N ν lam q (activeRowMajorTuple d N q k)

theorem cornerSeq_def (d N : ℕ) :
    cornerSeq d N = fun ν lam q m ↦
      let k : Fin ((activeGridBase N q) ^ d) := ⟨m.1 / 2, by omega⟩
      if m.1 % 2 = 0 then mappedLowerCorner N ν lam q (activeRowMajorTuple d N q k)
      else mappedUpperCorner N ν lam q (activeRowMajorTuple d N q k) := by rfl

@[simp]
theorem cornerSeq_apply (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (m : Fin (2 * (activeGridBase N q) ^ d)) :
    cornerSeq d N ν lam q m =
      if m.1 % 2 = 0 then
        mappedLowerCorner N ν lam q (activeRowMajorTuple d N q ⟨m.1 / 2, by omega⟩)
      else mappedUpperCorner N ν lam q (activeRowMajorTuple d N q ⟨m.1 / 2, by omega⟩) := by rfl

/-- Full-grid mapped-corner sequence `E_q` of length `2 * (N + 1) ^ d` over `[-1, N - 1]^d`. -/
@[nolint defsWithUnderscore]
noncomputable def fullCornerSeq (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (m : Fin (2 * (N + 1) ^ d)) : ℝ :=
  let k : Fin ((N + 1) ^ d) := ⟨m.1 / 2, by omega⟩
  if m.1 % 2 = 0 then mappedLowerCorner N ν lam q (rowMajorTuple d N k)
  else mappedUpperCorner N ν lam q (rowMajorTuple d N k)

theorem fullCornerSeq_def (d N : ℕ) :
    fullCornerSeq d N = fun ν lam q m ↦
      let k : Fin ((N + 1) ^ d) := ⟨m.1 / 2, by omega⟩
      if m.1 % 2 = 0 then mappedLowerCorner N ν lam q (rowMajorTuple d N k)
      else mappedUpperCorner N ν lam q (rowMajorTuple d N k) := by rfl

@[simp]
theorem fullCornerSeq_apply (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ) (q : ℕ)
    (m : Fin (2 * (N + 1) ^ d)) :
    fullCornerSeq d N ν lam q m =
      if m.1 % 2 = 0 then mappedLowerCorner N ν lam q (rowMajorTuple d N ⟨m.1 / 2, by omega⟩)
      else mappedUpperCorner N ν lam q (rowMajorTuple d N ⟨m.1 / 2, by omega⟩) := by rfl

/-! ### Lemma 3.1, Theorem 3.1, and Remark 3.1 -/

private lemma sum_split_at_coord {d : ℕ} (p : Fin d) (f : Fin d → ℝ) :
    (∑ r : Fin d, f r) =
      (∑ m ∈ Finset.univ.filter (· < p), f m) + f p +
        (∑ l ∈ Finset.univ.filter (p < ·), f l) := by
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d)) (· < p) f
  have hnot : Finset.univ.filter (fun r : Fin d ↦ ¬ r < p) =
      insert p (Finset.univ.filter (p < ·)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_insert]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  have hp_nmem : p ∉ Finset.univ.filter (p < ·) := by simp
  rw [hnot, Finset.sum_insert hp_nmem] at h1
  linarith

private lemma adjacent_corner_lt_of_carry {d N q : ℕ} {ν : ℝ} (hN : 2 ≤ N)
    (hν₀ : 0 < ν) (hνh : ν < gridStep N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {lam : Fin d → ℝ} (hsep : IsSepCondition d (gridStep N) ν lam)
    {j j' : Fin d → ℤ}
    (hj : ∀ r, j r ∈ Icc (-1 : ℤ) ((N : ℤ) - 1))
    (hj' : ∀ r, j' r ∈ Icc (-1 : ℤ) ((N : ℤ) - 1))
    (p : Fin d) (hjp_lo : -1 ≤ j p) (hjp_hi : j p ≤ (N : ℤ) - 2)
    (hjp_eq : j' p = j p + 1)
    (hhi : ∀ l : Fin d, p < l → j' l = j l) :
    mappedUpperCorner N ν lam q j < mappedLowerCorner N ν lam q j' := by
  rcases (isSepCondition_iff d (gridStep N) ν lam).mp hsep with ⟨hlam_pos, hsep_ineq⟩
  have hmono : Monotone (innerFun N ν q) := by
    intro a b hab
    rw [innerFun_eq_sub (by omega), innerFun_eq_sub (by omega)]
    exact sub_le_sub_right (phi_monotone hN hν₀.le hνh.le (by linarith)) _
  suffices hdiff : 0 < mappedLowerCorner N ν lam q j' - mappedUpperCorner N ν lam q j by linarith
  rw [mappedLowerCorner_apply, mappedUpperCorner_apply, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  let term : Fin d → ℝ := fun r ↦
    lam r * (innerFun N ν q (lowerCornerCoord N q (j' r)) -
      innerFun N ν q (upperCornerCoord N q (j r)))
  change 0 < ∑ r : Fin d, term r
  rw [sum_split_at_coord p term]
  have hlow : -(∑ m ∈ Finset.univ.filter (· < p), lam m) ≤
      ∑ m ∈ Finset.univ.filter (· < p), term m := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hb1 := corner_and_center_bounds hN hq1 hqN (hj' m)
    have hb2 := corner_and_center_bounds hN hq1 hqN (hj m)
    have h0 : 0 ≤ innerFun N ν q (lowerCornerCoord N q (j' m)) := by
      rw [← innerFun_zero N ν q]; exact hmono hb1.1
    have h1 : innerFun N ν q (upperCornerCoord N q (j m)) ≤ 1 := by
      rw [← innerFun_one (N := N) (ν := ν) (by omega) q]; exact hmono hb2.2.2.2
    dsimp [term]
    nlinarith [hlam_pos m]
  have hmid : term p = lam p * ν := by
    dsimp [term]
    rw [hjp_eq, innerFun_lower_succ_sub_upper hN hjp_lo hjp_hi]
  have htail : (ν - gridStep N) * (∑ l ∈ Finset.univ.filter (p < ·), lam l) ≤
      ∑ l ∈ Finset.univ.filter (p < ·), term l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [Finset.mem_filter] at hl
    dsimp [term]
    rw [hhi l hl.2]
    have hge := innerFun_lower_sub_upper_ge hN hνh.le hq1 hqN (hj l)
    nlinarith [hlam_pos l]
  have hcond := hsep_ineq p
  linarith

/-- Consecutive hypercubes in row-major order on `[-1, N - 1]^d` satisfy `ẽ_q^j < e_q^{j'}` at
every level `1 ≤ q ≤ N`. -/
theorem mappedUpperCorner_lt_mappedLowerCorner_succ {d N q : ℕ} {ν : ℝ} (hN : 2 ≤ N)
    (hν₀ : 0 < ν) (hνh : ν < gridStep N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {lam : Fin d → ℝ} (hsep : IsSepCondition d (gridStep N) ν lam)
    {k : ℕ} (hk : k + 1 < (N + 1) ^ d) :
    mappedUpperCorner N ν lam q (rowMajorTuple d N ⟨k, by omega⟩) <
      mappedLowerCorner N ν lam q (rowMajorTuple d N ⟨k + 1, hk⟩) := by
  rcases exists_rowMajor_carry (d := d) hk with ⟨p, hp_hi_bound, _, hp_eq, hp_hi⟩
  exact adjacent_corner_lt_of_carry hN hν₀ hνh hq1 hqN hsep
    (rowMajorTuple_mem_Icc d N ⟨k, by omega⟩) (rowMajorTuple_mem_Icc d N ⟨k + 1, hk⟩) p
    (rowMajorTuple_mem_Icc d N ⟨k, by omega⟩ p).1 hp_hi_bound hp_eq hp_hi

private lemma strictMono_fin_of_succ {M : ℕ} {f : Fin M → ℝ}
    (hsucc : ∀ k : ℕ, ∀ hk : k + 1 < M, f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩) :
    StrictMono f := by
  intro a b hab
  have hind : ∀ n : ℕ, ∀ hk : a.1 + n + 1 < M, f a < f ⟨a.1 + n + 1, hk⟩ := by
    intro n
    induction n with
    | zero =>
      intro hk
      simpa using hsucc a.1 hk
    | succ n ih =>
      intro hk
      exact (ih (by omega)).trans (hsucc (a.1 + n + 1) hk)
  have hb_eq : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hb_eq]
  exact hind (b.1 - a.1 - 1) (by omega)

/-- **Lemma 3.1 (`lmm:Hypercube-Sep`, active corner sequence `E_q`)**: under `IsSepCondition`,
`cornerSeq d N ν lam q` is strictly increasing at every level `1 ≤ q ≤ N`. -/
theorem cornerSeq_strictMono {d N q : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hN : 2 ≤ N)
    (hν₀ : 0 < ν) (hνh : ν < gridStep N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {lam : Fin d → ℝ} (hsep : IsSepCondition d (gridStep N) ν lam) :
    StrictMono (cornerSeq d N ν lam q) := by
  have hlam_pos := ((isSepCondition_iff d (gridStep N) ν lam).mp hsep).1
  refine strictMono_fin_of_succ fun m hm ↦ ?_
  by_cases hpar : m % 2 = 0
  · have hdiv : (m + 1) / 2 = m / 2 := by omega
    have hpar1 : (m + 1) % 2 ≠ 0 := by omega
    simp only [cornerSeq_apply, hpar, hpar1, ↓reduceIte]
    have hfin_eq : (⟨(m + 1) / 2, by omega⟩ : Fin ((activeGridBase N q) ^ d)) =
        ⟨m / 2, by omega⟩ := Fin.ext hdiv
    rw [hfin_eq]
    exact mappedLowerCorner_lt_mappedUpperCorner (by omega) hN hν₀ hνh hq1 hqN hlam_pos
      (activeRowMajorTuple_mem hN _)
  · have hpar1 : (m + 1) % 2 = 0 := by omega
    let k : ℕ := m / 2
    have hk_succ : (m + 1) / 2 = k + 1 := by omega
    have hk_lt : k + 1 < (activeGridBase N q) ^ d := by omega
    simp only [cornerSeq_apply, hpar, hpar1, ↓reduceIte]
    have hfin1 : (⟨m / 2, by omega⟩ : Fin ((activeGridBase N q) ^ d)) = ⟨k, by omega⟩ := rfl
    have hfin2 : (⟨(m + 1) / 2, by omega⟩ : Fin ((activeGridBase N q) ^ d)) =
        ⟨k + 1, hk_lt⟩ := Fin.ext hk_succ
    rw [hfin1, hfin2]
    rcases exists_activeRowMajor_carry (d := d) hN hk_lt with ⟨p, hp_hi_bound, hp_eq, hp_hi⟩
    have hj_act := activeRowMajorTuple_mem (d := d) (N := N) (q := q) hN ⟨k, by omega⟩
    have hj'_act := activeRowMajorTuple_mem (d := d) (N := N) (q := q) hN ⟨k + 1, hk_lt⟩
    exact adjacent_corner_lt_of_carry hN hν₀ hνh hq1 hqN hsep
      (fun r ↦ activeIndexSet_subset_Icc N q (hj_act r))
      (fun r ↦ activeIndexSet_subset_Icc N q (hj'_act r)) p
      (activeIndexSet_subset_Icc N q (hj_act p)).1 hp_hi_bound hp_eq hp_hi

/-- For interior levels `2 ≤ q ≤ N - 1`, `fullCornerSeq` on the full `(N + 1)^d` grid is strictly
increasing. -/
theorem fullCornerSeq_strictMono_interior {d N q : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hN : 2 ≤ N)
    (hν₀ : 0 < ν) (hνh : ν < gridStep N) (hq2 : 2 ≤ q) (hqN1 : q ≤ N - 1)
    {lam : Fin d → ℝ} (hsep : IsSepCondition d (gridStep N) ν lam) :
    StrictMono (fullCornerSeq d N ν lam q) := by
  have hq_ne1 : q ≠ 1 := by omega
  have hq_neN : q ≠ N := by omega
  have hbase : activeGridBase N q = N + 1 := by
    rw [activeGridBase_apply]; split_ifs with h <;> omega
  have hoff : activeGridOffset q = -1 := by
    rw [activeGridOffset_apply]; split_ifs with h <;> omega
  have hs := cornerSeq_strictMono (q := q) hd hN hν₀ hνh (by omega) (by omega) hsep
  intro a b hab
  let a' : Fin (2 * (activeGridBase N q) ^ d) := ⟨a.1, by rw [hbase]; exact a.isLt⟩
  let b' : Fin (2 * (activeGridBase N q) ^ d) := ⟨b.1, by rw [hbase]; exact b.isLt⟩
  have hlt := hs (show a' < b' from hab)
  have heq_seq : ∀ x : Fin (2 * (N + 1) ^ d),
      cornerSeq d N ν lam q ⟨x.1, by rw [hbase]; exact x.isLt⟩ = fullCornerSeq d N ν lam q x := by
    intro x
    have htuple : activeRowMajorTuple d N q ⟨x.1 / 2, by rw [hbase]; omega⟩ =
        rowMajorTuple d N ⟨x.1 / 2, by omega⟩ := by
      ext p
      rw [activeRowMajorTuple_apply, rowMajorTuple_apply]
      dsimp only
      rw [hbase, hoff, sub_eq_add_neg]
    simp only [cornerSeq_apply, fullCornerSeq_apply, htuple]
  rw [← heq_seq a, ← heq_seq b]
  exact hlt

/-- **Lemma 3.1 (`lmm:Hypercube-Sep`, center abscissas `A_q`)**: under `IsSepCondition`,
`abscissaSeq d N ν lam q` is strictly increasing on `Fin ((N + 1) ^ d)` at every level
`1 ≤ q ≤ N`. -/
theorem abscissaSeq_strictMono {d N q : ℕ} {ν : ℝ} (hN : 2 ≤ N)
    (hν₀ : 0 < ν) (hνh : ν < gridStep N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {lam : Fin d → ℝ} (hsep : IsSepCondition d (gridStep N) ν lam) :
    StrictMono (abscissaSeq d N ν lam q) := by
  have hlam_nn : ∀ p, 0 ≤ lam p := fun p ↦
    (((isSepCondition_iff d (gridStep N) ν lam).mp hsep).1 p).le
  refine strictMono_fin_of_succ fun k hk ↦ ?_
  have hbr1 := mappedLowerCorner_le_mappedCenter_le_mappedUpperCorner hN hν₀.le hνh.le hq1 hqN
    hlam_nn (rowMajorTuple_mem_Icc d N ⟨k, by omega⟩)
  have hbr2 := mappedLowerCorner_le_mappedCenter_le_mappedUpperCorner hN hν₀.le hνh.le hq1 hqN
    hlam_nn (rowMajorTuple_mem_Icc d N ⟨k + 1, hk⟩)
  have hstep := mappedUpperCorner_lt_mappedLowerCorner_succ hN hν₀ hνh hq1 hqN hsep hk
  rw [abscissaSeq_apply, abscissaSeq_apply]
  linarith [hbr1.2, hbr2.1]

/-- First abscissa `A_q[0] = 0`. -/
theorem abscissaSeq_zero {d N q : ℕ} (ν : ℝ) (lam : Fin d → ℝ) :
    abscissaSeq d N ν lam q ⟨0, pow_pos (Nat.succ_pos N) d⟩ = 0 := by
  simp [abscissaSeq_apply, mappedCenter_apply, innerFun_zero]

/-- Last abscissa `A_q[(N + 1)^d - 1] = ∑ p, lam p` for `1 ≤ N`. -/
theorem abscissaSeq_last {d N q : ℕ} (hN : 1 ≤ N) (ν : ℝ) (lam : Fin d → ℝ) :
    abscissaSeq d N ν lam q
      ⟨(N + 1) ^ d - 1, Nat.sub_lt (pow_pos (Nat.succ_pos N) d) Nat.one_pos⟩ =
      ∑ p : Fin d, lam p := by
  have hnot : (N : ℤ) - 1 ≠ -1 := by omega
  rw [abscissaSeq_apply, mappedCenter_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [rowMajorTuple_last, centerCoord_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), innerFun_one hN, mul_one]

private lemma gridStep_lt_one_local {N : ℕ} (hN : 2 ≤ N) : gridStep N < 1 := by
  rw [gridStep_apply, div_lt_one (by exact_mod_cast (by omega : 0 < N))]
  exact_mod_cast (by omega : 1 < N)

/-- **Theorem 3.1 (`Hypercube-Sep`, active corner sequence `E_q`)**: under `ν*` and `λ*`,
`cornerSeq` is strictly increasing at every level `1 ≤ q ≤ N`. -/
theorem cornerSeq_strictMono_star {d N q : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    StrictMono (cornerSeq d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q) := by
  have hh0 : 0 < gridStep N := gridStep_pos (by omega)
  have hh1 : gridStep N < 1 := gridStep_lt_one_local hN
  have hsep := ((mem_admissibleLambdaSet_iff d (gridStep N) (nuStar d (gridStep N))
    (lambdaStar d (gridStep N))).mp (lambdaStar_mem_admissibleLambdaSet hd hh0 hh1)).1
  exact cornerSeq_strictMono hd hN (nuStar_pos hd hh0 hh1) (nuStar_lt_h hd hh0 hh1) hq1 hqN hsep

/-- **Theorem 3.1 (`Hypercube-Sep`, center abscissas `A_q`)**: under `ν*` and `λ*`, `abscissaSeq`
is strictly increasing on `Fin ((N + 1) ^ d)` at every level `1 ≤ q ≤ N`. -/
theorem abscissaSeq_strictMono_star {d N q : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    StrictMono (abscissaSeq d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q) := by
  have hh0 : 0 < gridStep N := gridStep_pos (by omega)
  have hh1 : gridStep N < 1 := gridStep_lt_one_local hN
  have hsep := ((mem_admissibleLambdaSet_iff d (gridStep N) (nuStar d (gridStep N))
    (lambdaStar d (gridStep N))).mp (lambdaStar_mem_admissibleLambdaSet hd hh0 hh1)).1
  exact abscissaSeq_strictMono hN (nuStar_pos hd hh0 hh1) (nuStar_lt_h hd hh0 hh1) hq1 hqN hsep

/-- **Remark 3.1 (`Cond-lambda`)**: if one only requires `A_q` to be strictly increasing, the
`(h - ν)` tail term in `IsSepCondition` can be omitted altogether—positivity of `λ_p` together with
`(∑ k < p, λ_k) < λ_p * ((h + ν) / 2)` already suffices whenever `ν ≤ h`. -/
theorem abscissaSeq_strictMono_of_relaxed {d N q : ℕ} {ν : ℝ} (hN : 2 ≤ N)
    (hνh : ν ≤ gridStep N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {lam : Fin d → ℝ} (hlam_pos : ∀ p, 0 < lam p)
    (hrel : ∀ p : Fin d,
      (∑ m ∈ Finset.univ.filter (· < p), lam m) < lam p * ((gridStep N + ν) / 2)) :
    StrictMono (abscissaSeq d N ν lam q) := by
  refine strictMono_fin_of_succ fun k hk ↦ ?_
  rcases exists_rowMajor_carry (d := d) hk with ⟨p, hp_hi_bound, hp_low, hp_eq, hp_hi⟩
  let j := rowMajorTuple d N ⟨k, by omega⟩
  let j' := rowMajorTuple d N ⟨k + 1, hk⟩
  suffices hdiff : 0 < mappedCenter N ν lam q j' - mappedCenter N ν lam q j by
    rw [abscissaSeq_apply, abscissaSeq_apply]; linarith
  rw [mappedCenter_apply, mappedCenter_apply, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  let term : Fin d → ℝ := fun r ↦
    lam r * (innerFun N ν q (centerCoord N q (j' r)) - innerFun N ν q (centerCoord N q (j r)))
  change 0 < ∑ r : Fin d, term r
  rw [sum_split_at_coord p term]
  have hlow : -(∑ m ∈ Finset.univ.filter (· < p), lam m) =
      ∑ m ∈ Finset.univ.filter (· < p), term m := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    rcases hp_low m hm.2 with ⟨hjm, hj'm⟩
    have hnot : (N : ℤ) - 1 ≠ -1 := by omega
    have hc1 : centerCoord N q (-1) = 0 := by simp
    have hc2 : centerCoord N q ((N : ℤ) - 1) = 1 := by simp [hnot]
    dsimp [term, j, j']
    rw [hj'm, hjm, hc1, hc2, innerFun_zero, innerFun_one (by omega)]
    ring
  have hmid : lam p * ((gridStep N + ν) / 2) ≤ term p := by
    have hjp_lo : -1 ≤ j p := (rowMajorTuple_mem_Icc d N ⟨k, by omega⟩ p).1
    dsimp [term, j, j']
    rw [hp_eq]
    exact mul_le_mul_of_nonneg_left
      (innerFun_center_succ_sub_ge hN hνh hq1 hqN hjp_lo hp_hi_bound) (hlam_pos p).le
  have htail : (∑ l ∈ Finset.univ.filter (p < ·), term l) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_filter] at hl
    dsimp [term, j, j']
    rw [hp_hi l hl.2, sub_self, mul_zero]
  linarith [hrel p]

end Papers.arxiv_2508_04392

end
