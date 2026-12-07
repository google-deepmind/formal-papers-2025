module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franciszek Kobus, "Certain Representation
   of the Rationals With Bounded Partial Quotients", arXiv:2504.07970 (v4),
   https://arxiv.org/abs/2504.07970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07970.TriangleStructure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density of `{1, 2}` Collatz Representations in `(-∞, -1] ∪ [1, ∞)` and Hypothesis 3

This module formalizes the second half of Section 3 and the Abstract/Introduction headline
density claim of *Collatz Representations With Bounded Partial Quotients* (`arXiv:2504.07970v4`):
the constructive one-step `1/3`-contraction argument, Theorem 3.8 (density of
`{C⁻¹[A, (1)] | A ∈ {1, 2}*}` in `(-∞, -1]`), density of `{C⁻¹[A, (B)] | A, B ∈ {1, 2}*, B ≠ []}`
in `[1, ∞)` and on all of `ℝ \ (-1, 1) = (-∞, -1] ∪ [1, ∞)`, the strict-inequality boundary
witness at `z = -13 / 9`, and the sharp repaired Hypothesis 3 characterizing the diagonal
intersection of `closure (⋃ n, pictureSet n)` and `closure (⋃ n, triangleSet n)` as
`{y = x ∧ x ≤ -1}` (with counterexamples at `(0, 0)` and `(1, 1)` to `{x ≤ 1}`).

## Main declarations

- `Papers.«arxiv-2504.07970».approxStepWord`, `Papers.«arxiv-2504.07970».approxStepWord_spec`:
  constructive one-step extension achieving exact equality or `(1 / 3)`-contraction.
- `Papers.«arxiv-2504.07970».approxPrefixFrom`, `Papers.«arxiv-2504.07970».approxSeqFrom`:
  iterated constructive `{1, 2}` prefixes from an arbitrary starting word `B₀` and the resulting
  infinite `{1, 2}` sequence whose finite truncations converge to `z`.
- `Papers.«arxiv-2504.07970».dense_evPeriodicRat_oneTwo_le_neg_one`: Theorem 3.8 (`z ≤ -1`).
- `Papers.«arxiv-2504.07970».dense_evPeriodicRat_oneTwo_ge_one`,
  `Papers.«arxiv-2504.07970».dense_oneTwo_compl_Ioo`: density on `[1, ∞)` and on
  `(-∞, -1] ∪ [1, ∞)` (`main.tex:64, 69`).
- `Papers.«arxiv-2504.07970».strict_ineq_counterexample_neg_thirteen_div_nine`: witness showing
  equality `(3 / 2) * y = w` and `C⁻¹[B₁, 2, (1)] - z = (1 / 3) * w` at `z = -13 / 9`.
- `Papers.«arxiv-2504.07970».closure_pictureSet_inter_diag`,
  `Papers.«arxiv-2504.07970».closure_triangleSet_inter_diag`: sharp repaired Hypothesis 3.
- `Papers.«arxiv-2504.07970».zero_zero_not_in_closure_triangleSet`,
  `Papers.«arxiv-2504.07970».one_one_not_in_closure_triangleSet`: counterexamples to `{x ≤ 1}` in
  line 206 of the source.

## Source correspondence

- `main.tex`:
  - Abstract & Section 1 (lines 64, 69): `dense_evPeriodicRat_oneTwo_ge_one`,
    `dense_oneTwo_compl_Ioo`.
  - Section 3, Hypothesis 3 (line 206): `closure_pictureSet_inter_diag`,
    `closure_triangleSet_inter_diag`.
  - Section 3, Theorem (line 235) & Constructive Proof (lines 292–357): `approxStepWord`,
    `approxStepWord_spec`, `approxPrefixFrom`, `approxSeqFrom`,
    `dense_evPeriodicRat_oneTwo_le_neg_one`.

## Formalization notes

- Hypothesis 3 (line 206) states `closure (L₁ ∩ lim Pₙ) = L₁ ∩ {x ≤ 1}`; since every `P_n` lies
  in `{y ≤ -1}`, the true diagonal limit set is `{y = x ∧ x ≤ -1}` (counterexamples `(0, 0)` and
  `(1, 1)`).
- Proof lines 318, 330, 345 write strict inequalities `(3 / 2) * y > w` and
  `C⁻¹[B₁, 2, (1)] - z < (1 / 3) * w`; equality holds at `z = -13 / 9` with `B = []` and
  `B₁ = [1, 1]` (`strict_ineq_counterexample_neg_thirteen_div_nine`).
-/

public section

namespace Papers.arxiv_2504_07970

private lemma isOneTwoList_take {A : List ℕ+} (hA : IsOneTwoList A) (j : ℕ) :
    IsOneTwoList (A.take j) := by
  rw [isOneTwoList_def]
  exact fun c hc ↦ (isOneTwoList_def A).mp hA c (List.take_subset j A hc)

private lemma isOneTwoList_drop {A : List ℕ+} (hA : IsOneTwoList A) (j : ℕ) :
    IsOneTwoList (A.drop j) := by
  rw [isOneTwoList_def]
  exact fun c hc ↦ (isOneTwoList_def A).mp hA c (List.drop_subset j A hc)

/-- Appending any block of `1`s preserves `pointRelatedY`. -/
@[simp]
theorem pointRelatedY_append_replicate_one (B : List ℕ+) (r : ℕ) :
    pointRelatedY (B ++ List.replicate r 1) = pointRelatedY B := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ', ← List.append_assoc, pointRelatedY_append_one, ih]

/-- Monotonicity of `pointRelatedY` under appending `[2]`:
`pointRelatedY (B ++ [2]) < pointRelatedY B`. -/
theorem pointRelatedY_append_two_lt (B : List ℕ+) :
    pointRelatedY (B ++ [2]) < pointRelatedY B := by
  have hdiff : pointRelatedY B - pointRelatedY (B ++ [2]) =
      ((2 : ℚ) ^ wordSum B / (3 : ℚ) ^ B.length) * (2 / 3 : ℚ) := by
    rw [pointRelatedY_def, pointRelatedY_def, evPeriodicRat_def, evPeriodicRat_def,
      invWord_append, invWord_sub_invWord]
    congr 1
    simp only [invWord_cons, invWord_nil, periodicRat_singleton_one, invStep_def]
    norm_num
  have hpos : 0 < ((2 : ℚ) ^ wordSum B / (3 : ℚ) ^ B.length) * (2 / 3 : ℚ) := by positivity
  linarith

/-- Monotonicity of `pointRelatedY` along any `{1, 2}` extension: if `IsOneTwoList ext`, then
`pointRelatedY (B ++ ext) ≤ pointRelatedY B`. -/
theorem pointRelatedY_append_le {B ext : List ℕ+} (hext : IsOneTwoList ext) :
    pointRelatedY (B ++ ext) ≤ pointRelatedY B := by
  induction ext using List.reverseRecOn with
  | nil => simp
  | append_singleton ext c ih =>
    rw [isOneTwoList_append] at hext
    have ih' := ih hext.1
    have hc := (isOneTwo_iff c).mp (isOneTwoList_cons.mp hext.2).1
    rw [← List.append_assoc]
    rcases hc with rfl | rfl
    · rw [pointRelatedY_append_one]; exact ih'
    · exact (pointRelatedY_append_two_lt (B ++ ext)).le.trans ih'

/-- Exact scaling identity for the horizontal difference along `1`-extensions:
`C⁻¹[B, 1ʳ, (2)] - C⁻¹[B, 1ʳ⁺¹, (2)] = (C⁻¹[B, (2)] - C⁻¹[B, 1, (2)]) * (2 / 3) ^ r`. -/
theorem pointRelatedX_append_replicate_one_sub (B : List ℕ+) (r : ℕ) :
    pointRelatedX (B ++ List.replicate r 1) - pointRelatedX (B ++ List.replicate r 1 ++ [1]) =
      (pointRelatedX B - pointRelatedX (B ++ [1])) * (2 / 3 : ℚ) ^ r := by
  rw [pointRelatedX_def, pointRelatedX_def, pointRelatedX_def, pointRelatedX_def,
    evPeriodicRat_def, evPeriodicRat_def, evPeriodicRat_def, evPeriodicRat_def,
    List.append_assoc, invWord_append, invWord_append, invWord_append, invWord_append]
  have h1 : invWord [1] (periodicRat [2]) = 1 / 3 := by
    simp [invStep_def, periodicRat_singleton_two]
    norm_num
  rw [h1, invWord_sub_invWord, invWord_sub_invWord, invWord_sub_invWord, wordSum_replicate,
    List.length_replicate, periodicRat_singleton_two]
  simp only [PNat.val_ofNat, mul_one, div_pow]
  field_simp

private lemma exists_two_step_threshold {z : ℝ} (B₀ : List ℕ+) (hz : z < (pointRelatedY B₀ : ℝ)) :
    ∃ k : ℕ, z ≤ (pointRelatedY (B₀ ++ List.replicate k 2) : ℝ) ∧
      (pointRelatedY (B₀ ++ List.replicate k 2 ++ [2]) : ℝ) < z := by
  have hbot : Filter.Tendsto (fun n : ℕ ↦ (pointRelatedY (B₀ ++ List.replicate n 2) : ℝ))
      Filter.atTop Filter.atBot := by
    simpa [pointRelatedY_def] using tendsto_evPeriodicRat_append_replicate_two_atBot B₀
  have hex : ∃ n : ℕ, (pointRelatedY (B₀ ++ List.replicate n 2) : ℝ) < z :=
    (hbot.eventually (Filter.eventually_lt_atBot z)).exists
  classical
  let m := Nat.find hex
  have hm_lt : (pointRelatedY (B₀ ++ List.replicate m 2) : ℝ) < z := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, List.replicate_zero, List.append_nil] at hm_lt
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot : ¬ (pointRelatedY (B₀ ++ List.replicate (m - 1) 2) : ℝ) < z :=
      Nat.find_min hex (by omega)
    exact le_of_not_gt hnot
  · have hrep : B₀ ++ List.replicate (m - 1) 2 ++ [2] = B₀ ++ List.replicate m 2 := by
      rw [List.append_assoc, ← List.replicate_succ', show m - 1 + 1 = m by omega]
    rwa [hrep]

private lemma exists_one_step_threshold (B : List ℕ+) {z : ℝ}
    (hgt : z < (pointRelatedY B : ℝ)) (hlt : (pointRelatedY (B ++ [2]) : ℝ) < z) :
    ∃ r : ℕ, 1 ≤ r ∧
      z < (pointRelatedY (B ++ List.replicate r 1 ++ [2]) : ℝ) ∧
      (pointRelatedY (B ++ List.replicate r 1 ++ [2]) : ℝ) - z ≤
        (1 / 3 : ℝ) * ((pointRelatedY B : ℝ) - z) := by
  let w : ℝ := (pointRelatedY B : ℝ) - z
  let x : ℝ := (pointRelatedX B : ℝ) - (pointRelatedX (B ++ [1]) : ℝ)
  have hw_pos : 0 < w := sub_pos.mpr hgt
  have hx_pos : 0 < x := by
    have hq : pointRelatedX B - pointRelatedX (B ++ [1]) =
        (2 / 3 : ℚ) * ((2 : ℚ) ^ wordSum B / (3 : ℚ) ^ B.length) := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      have hvec := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (pointRelated_sub_append_one B)
      simpa using hvec
    have hq_pos : 0 < pointRelatedX B - pointRelatedX (B ++ [1]) := by rw [hq]; positivity
    have hx_rat := (Rat.cast_pos (K := ℝ)).mpr hq_pos
    push_cast at hx_rat
    exact hx_rat
  have hw_lt_x : w < x := by
    have hlem : (pointRelatedY B : ℝ) - (pointRelatedY (B ++ [2]) : ℝ) = x := by
      have hq := congrArg (fun q : ℚ ↦ (q : ℝ)) (lemma_statements_one B)
      push_cast at hq
      simpa only [pointRelatedY_def, pointRelatedX_def, x] using hq
    linarith
  have htend : Filter.Tendsto (fun r : ℕ ↦ x * (2 / 3 : ℝ) ^ r) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := x)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hex : ∃ r : ℕ, x * (2 / 3 : ℝ) ^ r < w :=
    (htend.eventually (gt_mem_nhds hw_pos)).exists
  classical
  let r := Nat.find hex
  have hr_lt : x * (2 / 3 : ℝ) ^ r < w := Nat.find_spec hex
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_zero : r = 0 := by omega
    rw [hr_zero, pow_zero, mul_one] at hr_lt
    linarith
  have hr_prev : w ≤ x * (2 / 3 : ℝ) ^ (r - 1) := by
    have hnot : ¬ x * (2 / 3 : ℝ) ^ (r - 1) < w := Nat.find_min hex (by omega)
    exact le_of_not_gt hnot
  let B₁ : List ℕ+ := B ++ List.replicate r 1
  have hy_eq : (pointRelatedY B : ℝ) - (pointRelatedY (B₁ ++ [2]) : ℝ) = x * (2 / 3 : ℝ) ^ r := by
    have hlem1 := congrArg (fun q : ℚ ↦ (q : ℝ)) (lemma_statements_one B₁)
    have hscale := congrArg (fun q : ℚ ↦ (q : ℝ)) (pointRelatedX_append_replicate_one_sub B r)
    push_cast at hlem1 hscale
    rw [← pointRelatedY_def, ← pointRelatedY_def, ← pointRelatedX_def, ← pointRelatedX_def]
      at hlem1
    have hB1Y : (pointRelatedY B₁ : ℝ) = (pointRelatedY B : ℝ) :=
      congrArg Rat.cast (pointRelatedY_append_replicate_one B r)
    rw [hB1Y] at hlem1
    simpa only [B₁, x] using hlem1.trans hscale
  have hr_pow : x * (2 / 3 : ℝ) ^ (r - 1) = (3 / 2 : ℝ) * (x * (2 / 3 : ℝ) ^ r) := by
    have hreq : r = (r - 1) + 1 := by omega
    conv_rhs => rw [hreq, pow_succ]
    ring
  refine ⟨r, hr_pos, ?_, ?_⟩
  · change z < (pointRelatedY (B₁ ++ [2]) : ℝ)
    linarith
  · change (pointRelatedY (B₁ ++ [2]) : ℝ) - z ≤ (1 / 3 : ℝ) * ((pointRelatedY B : ℝ) - z)
    linarith

/-- One-step constructive extension word `approxStepWord z B₀` used to approximate `z ≤ -1`. -/
noncomputable def approxStepWord (z : ℝ) (B₀ : List ℕ+) : List ℕ+ := by
  classical
  exact if hz : z < (pointRelatedY B₀ : ℝ) then
    let k := (exists_two_step_threshold B₀ hz).choose
    let B := B₀ ++ List.replicate k 2
    if hgt : z < (pointRelatedY B : ℝ) then
      let r := (exists_one_step_threshold B hgt
        (exists_two_step_threshold B₀ hz).choose_spec.2).choose
      List.replicate k 2 ++ List.replicate r 1 ++ [2]
    else
      List.replicate k 2 ++ [1]
  else [1]

/-- Key invariant of `approxStepWord z B₀`: nonemptiness, `{1, 2}` membership, intermediate prefix
bounds, and the `1 / 3`-contraction / exact-hit bound. -/
theorem approxStepWord_spec (z : ℝ) (B₀ : List ℕ+) :
    approxStepWord z B₀ ≠ [] ∧
      IsOneTwoList (approxStepWord z B₀) ∧
      (z ≤ (pointRelatedY B₀ : ℝ) →
        z ≤ (pointRelatedY (B₀ ++ approxStepWord z B₀) : ℝ) ∧
        (pointRelatedY (B₀ ++ approxStepWord z B₀) : ℝ) ≤ (pointRelatedY B₀ : ℝ) ∧
        ((pointRelatedY (B₀ ++ approxStepWord z B₀) : ℝ) - z ≤
          (1 / 3 : ℝ) * ((pointRelatedY B₀ : ℝ) - z)) ∧
        ∀ j : ℕ, z ≤ (pointRelatedY (B₀ ++ (approxStepWord z B₀).take j) : ℝ) ∧
          (pointRelatedY (B₀ ++ (approxStepWord z B₀).take j) : ℝ) ≤ (pointRelatedY B₀ : ℝ)) := by
  classical
  by_cases hz : z < (pointRelatedY B₀ : ℝ)
  · set htwo := exists_two_step_threshold B₀ hz
    set k := htwo.choose
    set B := B₀ ++ List.replicate k 2
    have hk_le : z ≤ (pointRelatedY B : ℝ) := htwo.choose_spec.1
    have hk_lt : (pointRelatedY (B ++ [2]) : ℝ) < z := htwo.choose_spec.2
    have hB_le_B0 : pointRelatedY B ≤ pointRelatedY B₀ :=
      pointRelatedY_append_le (isOneTwoList_replicate isOneTwo_two)
    by_cases hgt : z < (pointRelatedY B : ℝ)
    · set hone := exists_one_step_threshold B hgt hk_lt
      set r := hone.choose
      let ext : List ℕ+ := List.replicate k 2 ++ List.replicate r 1 ++ [2]
      have hstep : approxStepWord z B₀ = ext := by
        simp only [approxStepWord, ext]
        split_ifs
        rfl
      rw [hstep]
      have h12 : IsOneTwoList ext :=
        isOneTwoList_append.mpr ⟨isOneTwoList_append.mpr
          ⟨isOneTwoList_replicate isOneTwo_two, isOneTwoList_replicate isOneTwo_one⟩,
          isOneTwoList_cons.mpr ⟨isOneTwo_two, isOneTwoList_nil⟩⟩
      refine ⟨by simp [ext], h12, fun _ ↦ ?_⟩
      have hnext_gt : z < (pointRelatedY (B ++ List.replicate r 1 ++ [2]) : ℝ) :=
        hone.choose_spec.2.1
      have hnext_contr : (pointRelatedY (B ++ List.replicate r 1 ++ [2]) : ℝ) - z ≤
          (1 / 3 : ℝ) * ((pointRelatedY B : ℝ) - z) := hone.choose_spec.2.2
      have hB_eq : B₀ ++ ext = B ++ List.replicate r 1 ++ [2] := by simp [ext, B, List.append_assoc]
      have hB_le_real : (pointRelatedY B : ℝ) ≤ (pointRelatedY B₀ : ℝ) := by exact_mod_cast hB_le_B0
      have hnext_le : (pointRelatedY (B ++ List.replicate r 1 ++ [2]) : ℝ) ≤
          (pointRelatedY B₀ : ℝ) := by
        have hq : pointRelatedY (B₀ ++ ext) ≤ pointRelatedY B₀ := pointRelatedY_append_le h12
        rw [hB_eq] at hq
        exact_mod_cast hq
      refine ⟨?_, ?_, ?_, fun j ↦ ?_⟩
      · rw [hB_eq]; exact hnext_gt.le
      · rw [hB_eq]; exact hnext_le
      · rw [hB_eq]; linarith
      · have hup : (pointRelatedY (B₀ ++ ext.take j) : ℝ) ≤ (pointRelatedY B₀ : ℝ) := by
          exact_mod_cast pointRelatedY_append_le (isOneTwoList_take h12 j)
        have hdrop : z ≤ (pointRelatedY (B₀ ++ ext.take j) : ℝ) := by
          by_cases hj1 : j ≤ k
          · have htk : ext.take j = List.replicate j 2 := by
              dsimp only [ext]
              rw [List.append_assoc, List.take_append_of_le_length (by simp [hj1]),
                List.take_replicate, Nat.min_eq_left hj1]
            rw [htk]
            have hrem : B = B₀ ++ List.replicate j 2 ++ List.replicate (k - j) 2 := by
              rw [List.append_assoc, ← List.replicate_add, show j + (k - j) = k by omega]
            have hmono : pointRelatedY B ≤ pointRelatedY (B₀ ++ List.replicate j 2) := by
              rw [hrem]
              exact pointRelatedY_append_le (isOneTwoList_replicate isOneTwo_two)
            exact hk_le.trans (by exact_mod_cast hmono)
          · by_cases hj2 : j ≤ k + r
            · have htk : ext.take j = List.replicate k 2 ++ List.replicate (j - k) 1 := by
                dsimp only [ext]
                rw [List.take_append_of_le_length (by simp; omega),
                  List.take_append, List.take_replicate, Nat.min_eq_right (by omega),
                  List.length_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
              rw [htk, ← List.append_assoc]
              change z ≤ (pointRelatedY (B ++ List.replicate (j - k) 1) : ℝ)
              rw [pointRelatedY_append_replicate_one]
              exact hk_le
            · have htk : ext.take j = ext :=
                List.take_of_length_le (by simp [ext]; omega)
              rw [htk, hB_eq]
              exact hnext_gt.le
        exact ⟨hdrop, hup⟩
    · have heq : (pointRelatedY B : ℝ) = z := le_antisymm (le_of_not_gt hgt) hk_le
      let ext : List ℕ+ := List.replicate k 2 ++ [1]
      have hstep : approxStepWord z B₀ = ext := by
        simp only [approxStepWord, ext]
        split_ifs
        rfl
      rw [hstep]
      have h12 : IsOneTwoList ext :=
        isOneTwoList_append.mpr ⟨isOneTwoList_replicate isOneTwo_two,
          isOneTwoList_cons.mpr ⟨isOneTwo_one, isOneTwoList_nil⟩⟩
      have hB_eq : B₀ ++ ext = B ++ [1] := by simp [ext, B, List.append_assoc]
      have hY_eq : (pointRelatedY (B₀ ++ ext) : ℝ) = z := by
        rw [hB_eq, pointRelatedY_append_one, heq]
      refine ⟨by simp [ext], h12, fun _ ↦ ⟨hY_eq.ge, ?_, ?_, fun j ↦ ?_⟩⟩
      · rw [hY_eq]; exact hz.le
      · rw [hY_eq, sub_self]
        have : 0 ≤ (pointRelatedY B₀ : ℝ) - z := by linarith
        linarith
      · have hup : (pointRelatedY (B₀ ++ ext.take j) : ℝ) ≤ (pointRelatedY B₀ : ℝ) := by
          exact_mod_cast pointRelatedY_append_le (isOneTwoList_take h12 j)
        by_cases hj1 : j ≤ k
        · have htk : ext.take j = List.replicate j 2 := by
            dsimp only [ext]
            rw [List.take_append_of_le_length (by simp [hj1]),
              List.take_replicate, Nat.min_eq_left hj1]
          rw [htk] at hup ⊢
          have hrem : B = B₀ ++ List.replicate j 2 ++ List.replicate (k - j) 2 := by
            rw [List.append_assoc, ← List.replicate_add, show j + (k - j) = k by omega]
          have hmono : pointRelatedY B ≤ pointRelatedY (B₀ ++ List.replicate j 2) := by
            rw [hrem]
            exact pointRelatedY_append_le (isOneTwoList_replicate isOneTwo_two)
          exact ⟨heq.symm.le.trans (by exact_mod_cast hmono), hup⟩
        · have htk : ext.take j = ext := List.take_of_length_le (by simp [ext]; omega)
          rw [htk, hY_eq] at hup ⊢
          exact ⟨le_rfl, hup⟩
  · have hstep : approxStepWord z B₀ = [1] := by
      simp only [approxStepWord]
      split_ifs
      rfl
    rw [hstep]
    have h12 : IsOneTwoList ([1] : List ℕ+) :=
      isOneTwoList_cons.mpr ⟨isOneTwo_one, isOneTwoList_nil⟩
    refine ⟨by simp, h12, fun hle ↦ ?_⟩
    have heq : (pointRelatedY B₀ : ℝ) = z := le_antisymm (le_of_not_gt hz) hle
    have hY_eq : (pointRelatedY (B₀ ++ [1]) : ℝ) = z := by
      rw [pointRelatedY_append_one, heq]
    refine ⟨hY_eq.ge, by rw [hY_eq, heq], by rw [hY_eq, heq, sub_self]; ring_nf; rfl, fun j ↦ ?_⟩
    cases j with
    | zero => simp [heq]
    | succ j =>
      have htk : ([1] : List ℕ+).take (j + 1) = [1] := List.take_of_length_le (by simp)
      rw [htk, hY_eq, heq]
      exact ⟨le_rfl, le_rfl⟩

/-- Iterated constructive prefixes `approxPrefixFrom B₀ z n` extending a base word `B₀` toward
`z`. -/
noncomputable def approxPrefixFrom (B₀ : List ℕ+) (z : ℝ) : ℕ → List ℕ+
  | 0 => B₀
  | n + 1 => approxPrefixFrom B₀ z n ++ approxStepWord z (approxPrefixFrom B₀ z n)

@[simp]
theorem approxPrefixFrom_zero (B₀ : List ℕ+) (z : ℝ) : approxPrefixFrom B₀ z 0 = B₀ := by
  rfl

theorem approxPrefixFrom_succ (B₀ : List ℕ+) (z : ℝ) (n : ℕ) :
    approxPrefixFrom B₀ z (n + 1) =
      approxPrefixFrom B₀ z n ++ approxStepWord z (approxPrefixFrom B₀ z n) := by
  rfl

/-- Unconditional strict length growth `B₀.length + n ≤ (approxPrefixFrom B₀ z n).length`. -/
theorem approxPrefixFrom_length_ge (B₀ : List ℕ+) (z : ℝ) (n : ℕ) :
    B₀.length + n ≤ (approxPrefixFrom B₀ z n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [approxPrefixFrom_succ, List.length_append]
    have hpos : 1 ≤ (approxStepWord z (approxPrefixFrom B₀ z n)).length :=
      List.length_pos_of_ne_nil (approxStepWord_spec z (approxPrefixFrom B₀ z n)).1
    omega

/-- Prefix monotonicity: for `n ≤ m`, `approxPrefixFrom B₀ z n` is a prefix of
`approxPrefixFrom B₀ z m`. -/
theorem approxPrefixFrom_prefix_of_le (B₀ : List ℕ+) (z : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    approxPrefixFrom B₀ z n <+: approxPrefixFrom B₀ z m := by
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    exact List.prefix_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact List.prefix_rfl
    · exact (ih (by omega)).trans ⟨approxStepWord z (approxPrefixFrom B₀ z m), rfl⟩

/-- Error bound and monotonicity for `approxPrefixFrom B₀ z n`. -/
theorem approxPrefixFrom_spec {B₀ : List ℕ+} (hB₀ : IsOneTwoList B₀) {z : ℝ}
    (hz : z ≤ (pointRelatedY B₀ : ℝ)) (n : ℕ) :
    IsOneTwoList (approxPrefixFrom B₀ z n) ∧
      z ≤ (pointRelatedY (approxPrefixFrom B₀ z n) : ℝ) ∧
      (pointRelatedY (approxPrefixFrom B₀ z n) : ℝ) ≤ (pointRelatedY B₀ : ℝ) ∧
      (pointRelatedY (approxPrefixFrom B₀ z n) : ℝ) - z ≤
        (1 / 3 : ℝ) ^ n * ((pointRelatedY B₀ : ℝ) - z) := by
  induction n with
  | zero => simp [hB₀, hz]
  | succ n ih =>
    obtain ⟨h12, hge, hle, herr⟩ := ih
    have hsp := approxStepWord_spec z (approxPrefixFrom B₀ z n)
    have hinv := hsp.2.2 hge
    rw [approxPrefixFrom_succ]
    refine ⟨isOneTwoList_append.mpr ⟨h12, hsp.2.1⟩, hinv.1, hinv.2.1.trans hle, ?_⟩
    calc (pointRelatedY (approxPrefixFrom B₀ z n ++
          approxStepWord z (approxPrefixFrom B₀ z n)) : ℝ) - z
        ≤ (1 / 3 : ℝ) * ((pointRelatedY (approxPrefixFrom B₀ z n) : ℝ) - z) := hinv.2.2.1
      _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ n * ((pointRelatedY B₀ : ℝ) - z)) := by gcongr
      _ = (1 / 3 : ℝ) ^ (n + 1) * ((pointRelatedY B₀ : ℝ) - z) := by rw [pow_succ]; ring

/-- Infinite `{1, 2}` sequence `approxSeqFrom B₀ z` extending `B₀` to approximate `z`. -/
noncomputable def approxSeqFrom (B₀ : List ℕ+) (z : ℝ) (k : ℕ) : ℕ+ :=
  (approxPrefixFrom B₀ z (k + 1))[k]'(by
    have := approxPrefixFrom_length_ge B₀ z (k + 1)
    omega)

/-- Every finite prefix of `approxSeqFrom B₀ z` of length `m` agrees with `approxPrefixFrom B₀ z m`
taken to `m`. -/
theorem take_approxSeqFrom_eq_take_prefix (B₀ : List ℕ+) (z : ℝ) (m : ℕ) :
    (List.ofFn fun i : Fin m ↦ approxSeqFrom B₀ z i) =
      (approxPrefixFrom B₀ z m).take m := by
  have hm : m ≤ (approxPrefixFrom B₀ z m).length := by
    have := approxPrefixFrom_length_ge B₀ z m; omega
  refine List.ext_getElem (by simp [Nat.min_eq_left hm]) fun i hi _ ↦ ?_
  have him : i < m := by simpa using hi
  have hpref : approxPrefixFrom B₀ z (i + 1) <+: approxPrefixFrom B₀ z m :=
    approxPrefixFrom_prefix_of_le B₀ z him
  have hlt1 : i < (approxPrefixFrom B₀ z (i + 1)).length := by
    have := approxPrefixFrom_length_ge B₀ z (i + 1); omega
  simp only [List.getElem_ofFn, approxSeqFrom, List.getElem_take]
  exact hpref.getElem hlt1

/-- Convergence of finite truncations `C⁻¹[(approxSeqFrom B₀ z)_{<m}, (1)]` to `z` whenever
`IsOneTwoList B₀` and `z ≤ pointRelatedY B₀`. -/
theorem tendsto_approxSeqFrom {B₀ : List ℕ+} (hB₀ : IsOneTwoList B₀) {z : ℝ}
    (hz : z ≤ (pointRelatedY B₀ : ℝ)) :
    Filter.Tendsto (fun m : ℕ ↦
        (evPeriodicRat (List.ofFn fun i : Fin m ↦ approxSeqFrom B₀ z i) [1] : ℝ))
      Filter.atTop (nhds z) := by
  have hbd : ∀ n m : ℕ, (approxPrefixFrom B₀ z n).length ≤ m →
      z ≤ (pointRelatedY (List.ofFn fun i : Fin m ↦ approxSeqFrom B₀ z i) : ℝ) ∧
      (pointRelatedY (List.ofFn fun i : Fin m ↦ approxSeqFrom B₀ z i) : ℝ) ≤
        (pointRelatedY (approxPrefixFrom B₀ z n) : ℝ) := by
    intro n m hmn
    have hm_ge_n : n ≤ m := by
      have hlen : n ≤ (approxPrefixFrom B₀ z n).length := by
        have := approxPrefixFrom_length_ge B₀ z n; omega
      omega
    obtain ⟨ext, hext⟩ := approxPrefixFrom_prefix_of_le B₀ z hm_ge_n
    have hm_12 : IsOneTwoList (approxPrefixFrom B₀ z m) :=
      (approxPrefixFrom_spec hB₀ hz m).1
    have hext_12 : IsOneTwoList ext := (isOneTwoList_append.mp (hext ▸ hm_12)).2
    have htake : (approxPrefixFrom B₀ z m).take m =
        approxPrefixFrom B₀ z n ++ ext.take (m - (approxPrefixFrom B₀ z n).length) := by
      rw [← hext, List.take_append, List.take_of_length_le hmn]
    rw [take_approxSeqFrom_eq_take_prefix, htake]
    have hup : (pointRelatedY (approxPrefixFrom B₀ z n ++
        ext.take (m - (approxPrefixFrom B₀ z n).length)) : ℝ) ≤
        (pointRelatedY (approxPrefixFrom B₀ z n) : ℝ) := by
      exact_mod_cast pointRelatedY_append_le
        (isOneTwoList_take hext_12 (m - (approxPrefixFrom B₀ z n).length))
    have hge_m : z ≤ (pointRelatedY (approxPrefixFrom B₀ z m) : ℝ) :=
      (approxPrefixFrom_spec hB₀ hz m).2.1
    have hdrop_ext : (approxPrefixFrom B₀ z m).drop m =
        ext.drop (m - (approxPrefixFrom B₀ z n).length) := by
      rw [← hext, List.drop_append, List.drop_eq_nil_of_le hmn, List.nil_append]
    have hm_split : approxPrefixFrom B₀ z m =
        (approxPrefixFrom B₀ z n ++ ext.take (m - (approxPrefixFrom B₀ z n).length)) ++
          ext.drop (m - (approxPrefixFrom B₀ z n).length) := by
      rw [← htake, ← hdrop_ext, List.take_append_drop]
    have hmono : pointRelatedY (approxPrefixFrom B₀ z m) ≤
        pointRelatedY (approxPrefixFrom B₀ z n ++
          ext.take (m - (approxPrefixFrom B₀ z n).length)) := by
      rw [hm_split]
      exact pointRelatedY_append_le
        (isOneTwoList_drop hext_12 (m - (approxPrefixFrom B₀ z n).length))
    exact ⟨hge_m.trans (by exact_mod_cast hmono), hup⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * ((pointRelatedY B₀ : ℝ) - z))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
      (by norm_num)).mul (tendsto_const_nhds (x := (pointRelatedY B₀ : ℝ) - z))
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine Filter.eventually_atTop.mpr ⟨(approxPrefixFrom B₀ z n).length, fun m hm ↦ ?_⟩
  obtain ⟨hge, hle⟩ := hbd n m hm
  have herr := (approxPrefixFrom_spec hB₀ hz n).2.2.2
  rw [Real.dist_eq, ← pointRelatedY_def]
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-- Theorem 3.8: for every `z ≤ -1` and `ε > 0`, there exists a finite `{1, 2}` sequence `A`
such that `|z - C⁻¹[A, (1)]| < ε`. -/
theorem dense_evPeriodicRat_oneTwo_le_neg_one {z : ℝ} (hz : z ≤ -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : List ℕ+, IsOneTwoList A ∧ |z - (evPeriodicRat A [1] : ℝ)| < ε := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * (-1 - z)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
      (by norm_num)).mul (tendsto_const_nhds (x := -1 - z))
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have hsp := approxPrefixFrom_spec isOneTwoList_nil (by simpa using hz) n
  refine ⟨approxPrefixFrom [] z n, hsp.1, ?_⟩
  rw [← pointRelatedY_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsp.2.1)]
  have herr := hsp.2.2.2
  simp only [pointRelatedY_nil, Rat.cast_neg, Rat.cast_one] at herr
  linarith

private lemma invOffset_replicate_two (m : ℕ) :
    (invOffset (List.replicate m 2) : ℚ) = (4 : ℚ) ^ m - (3 : ℚ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, invOffset_cons, List.length_replicate, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ih]
    simp only [PNat.val_ofNat]
    norm_num
    rw [pow_succ', pow_succ']
    ring

private lemma exists_oneTwoWord_pow_div_between {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ W : List ℕ+, IsOneTwoList W ∧ W ≠ [] ∧
      1 < ((2 : ℝ) ^ wordSum W / (3 : ℝ) ^ W.length) ∧
      ((2 : ℝ) ^ wordSum W / (3 : ℝ) ^ W.length) < 1 + δ := by
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (4 : ℝ) (2 / δ))
  have hM4 : 4 ≤ M := by
    have h4 : (4 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    exact_mod_cast h4.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2M_lt : (2 : ℝ) / (M : ℝ) < δ := by
    have hdiv : (2 : ℝ) / δ < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
    rw [div_lt_iff₀ hM_pos]
    rw [div_lt_iff₀ hδ] at hdiv
    linarith
  let p : ℕ → ℕ := fun j ↦ Nat.log 2 (3 ^ j)
  let x : ℕ → ℝ := fun j ↦ (3 : ℝ) ^ j / (2 : ℝ) ^ p j
  have hx_bounds : ∀ j : ℕ, 1 ≤ x j ∧ x j < 2 := by
    intro j
    have hle_nat : 2 ^ p j ≤ 3 ^ j := Nat.pow_log_le_self 2 (by positivity)
    have hlt_nat : 3 ^ j < 2 ^ (p j + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (3 ^ j)
    have hle_r : (2 : ℝ) ^ p j ≤ (3 : ℝ) ^ j := by exact_mod_cast hle_nat
    have hlt_r : (3 : ℝ) ^ j < (2 : ℝ) ^ (p j + 1) := by exact_mod_cast hlt_nat
    refine ⟨(one_le_div (by positivity)).mpr hle_r, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [pow_succ'] at hlt_r
    linarith
  let bin : Fin (M + 1) → Fin M := fun j ↦
    ⟨Nat.floor ((M : ℝ) * (x j.1 - 1)),
      (Nat.floor_lt (mul_nonneg hM_pos.le (sub_nonneg.mpr (hx_bounds j.1).1))).mpr
        (by nlinarith [(hx_bounds j.1).1, (hx_bounds j.1).2])⟩
  obtain ⟨j₁, j₂, hjne, hbin⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt bin
      (by simp : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)))
  have hfloor : Nat.floor ((M : ℝ) * (x j₁.1 - 1)) = Nat.floor ((M : ℝ) * (x j₂.1 - 1)) :=
    congrArg Fin.val hbin
  have hxdiff : |x j₂.1 - x j₁.1| < 1 / (M : ℝ) := by
    have hf1_le := Nat.floor_le (mul_nonneg hM_pos.le (sub_nonneg.mpr (hx_bounds j₁.1).1))
    have hf1_lt := Nat.lt_floor_add_one ((M : ℝ) * (x j₁.1 - 1))
    have hf2_le := Nat.floor_le (mul_nonneg hM_pos.le (sub_nonneg.mpr (hx_bounds j₂.1).1))
    have hf2_lt := Nat.lt_floor_add_one ((M : ℝ) * (x j₂.1 - 1))
    rw [hfloor] at hf1_le hf1_lt
    have habs_mul : |(M : ℝ) * (x j₂.1 - 1) - (M : ℝ) * (x j₁.1 - 1)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hfac : |(M : ℝ) * (x j₂.1 - 1) - (M : ℝ) * (x j₁.1 - 1)| =
        (M : ℝ) * |x j₂.1 - x j₁.1| := by
      rw [show (M : ℝ) * (x j₂.1 - 1) - (M : ℝ) * (x j₁.1 - 1) =
        (M : ℝ) * (x j₂.1 - x j₁.1) by ring, abs_mul, abs_of_pos hM_pos]
    rw [hfac] at habs_mul
    rw [lt_div_iff₀ hM_pos]
    linarith
  suffices hexPQ : ∃ P Q : ℕ, 1 ≤ Q ∧
      1 < ((2 : ℝ) ^ P / (3 : ℝ) ^ Q) ∧ ((2 : ℝ) ^ P / (3 : ℝ) ^ Q) < 1 + δ by
    obtain ⟨P, Q, hQ1, hgt1, hlt_d⟩ := hexPQ
    have hlt2 : ((2 : ℝ) ^ P / (3 : ℝ) ^ Q) < 2 := by linarith
    have h3_lt_2 : 3 ^ Q < 2 ^ P := by
      have : (3 : ℝ) ^ Q < (2 : ℝ) ^ P := (one_lt_div (by positivity)).mp hgt1
      exact_mod_cast this
    have h2_lt_23 : 2 ^ P < 2 * 3 ^ Q := by
      have : (2 : ℝ) ^ P < 2 * (3 : ℝ) ^ Q := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ Q)).mp hlt2
        linarith
      exact_mod_cast this
    have hQP : Q ≤ P := by
      have h23 : 2 ^ Q ≤ 3 ^ Q := Nat.pow_le_pow_left (by omega) Q
      have hlt : 2 ^ Q < 2 ^ P := lt_of_le_of_lt h23 h3_lt_2
      exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt)
    have hP2Q : P ≤ 2 * Q := by
      have h34 : 3 ^ Q ≤ 4 ^ Q := Nat.pow_le_pow_left (by omega) Q
      have h42 : 2 * 4 ^ Q = 2 ^ (2 * Q + 1) := by
        rw [show 4 = 2 ^ 2 by rfl, ← pow_mul, mul_comm 2 Q, pow_succ']
      have hlt : 2 ^ P < 2 ^ (2 * Q + 1) := by omega
      have hlt' : P < 2 * Q + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
      omega
    let W : List ℕ+ := List.replicate (2 * Q - P) 1 ++ List.replicate (P - Q) 2
    have hW_len : W.length = Q := by
      simp [W]
      omega
    have hW_sum : wordSum W = P := by
      simp [W]
      omega
    refine ⟨W, isOneTwoList_append.mpr ⟨isOneTwoList_replicate isOneTwo_one,
      isOneTwoList_replicate isOneTwo_two⟩, List.ne_nil_of_length_pos (by omega), ?_, ?_⟩
    · rwa [hW_len, hW_sum]
    · rwa [hW_len, hW_sum]
  have hpair : ∀ a b : ℕ, a < b → |x b - x a| < 1 / (M : ℝ) →
      ∃ P Q : ℕ, 1 ≤ Q ∧
        1 < ((2 : ℝ) ^ P / (3 : ℝ) ^ Q) ∧ ((2 : ℝ) ^ P / (3 : ℝ) ^ Q) < 1 + δ := by
    intro a b hab hdiff_ab
    have hp_le : p a ≤ p b := by
      have h2a : 2 ^ p a ≤ 3 ^ a := Nat.pow_log_le_self 2 (by positivity)
      have h3ab : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) hab.le
      have h3b : 3 ^ b < 2 ^ (p b + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (3 ^ b)
      have hlt : p a < p b + 1 :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt (le_trans h2a h3ab) h3b)
      omega
    let q := b - a
    let p₀ := p b - p a
    have hq1 : 1 ≤ q := by omega
    have hratio : (3 : ℝ) ^ q / (2 : ℝ) ^ p₀ = x b / x a := by
      dsimp only [x]
      have hb_eq : b = a + q := by omega
      have hpb_eq : p b = p a + p₀ := by omega
      rw [hpb_eq, hb_eq, pow_add, pow_add]
      have h2a : (2 : ℝ) ^ p a ≠ 0 := by positivity
      have h2p₀ : (2 : ℝ) ^ p₀ ≠ 0 := by positivity
      have h3a : (3 : ℝ) ^ a ≠ 0 := by positivity
      field_simp [h2a, h2p₀, h3a]
    have hclose : |(3 : ℝ) ^ q / (2 : ℝ) ^ p₀ - 1| < 1 / (M : ℝ) := by
      rw [hratio]
      have hxa1 : 1 ≤ x a := (hx_bounds a).1
      have hxa_pos : 0 < x a := by linarith
      have heq : |x b / x a - 1| = |x b - x a| / x a := by
        rw [show x b / x a - 1 = (x b - x a) / x a by field_simp [hxa_pos.ne'],
          abs_div, abs_of_pos hxa_pos]
      rw [heq]
      calc |x b - x a| / x a ≤ |x b - x a| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hxa1
        _ = |x b - x a| := div_one _
        _ < 1 / (M : ℝ) := hdiff_ab
    have hne1 : (3 : ℝ) ^ q / (2 : ℝ) ^ p₀ ≠ 1 := by
      intro heq
      have h32 : (3 : ℝ) ^ q = (2 : ℝ) ^ p₀ := (div_eq_one_iff_eq (by positivity)).mp heq
      have hnat : 3 ^ q = 2 ^ p₀ := by exact_mod_cast h32
      have hp₀1 : 1 ≤ p₀ := by
        by_contra hp0
        have hp0' : p₀ = 0 := by omega
        rw [hp0', pow_zero] at hnat
        have h3q : 3 ≤ 3 ^ q := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 3) hq1
        omega
      have hodd : Odd (3 ^ q) := Odd.pow (by decide)
      have heven : Even (2 ^ p₀) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      rw [hnat] at hodd
      exact (Nat.not_odd_iff_even.mpr heven) hodd
    have hinv_bound : ∀ y : ℝ, 1 - 1 / (M : ℝ) < y → y < 1 →
        1 < y⁻¹ ∧ y⁻¹ < 1 + δ := by
      intro y hy_low hy_lt1
      have h1M_pos : 0 < 1 - 1 / (M : ℝ) := by
        have : 1 / (M : ℝ) ≤ 1 / 4 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hM4)
        linarith
      have hy_pos : 0 < y := lt_trans h1M_pos hy_low
      refine ⟨(one_lt_inv₀ hy_pos).mpr hy_lt1, ?_⟩
      have hprod : 1 < (1 - 1 / (M : ℝ)) * (1 + 2 / (M : ℝ)) := by
        have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
        have : 0 < (M : ℝ) - 2 := by linarith
        have hcalc : (1 - 1 / (M : ℝ)) * (1 + 2 / (M : ℝ)) - 1 =
            ((M : ℝ) - 2) / (M : ℝ) ^ 2 := by
          field_simp [hM_pos.ne']
          ring
        linarith [div_pos this (sq_pos_of_pos hM_pos)]
      have hy_prod : 1 < y * (1 + 2 / (M : ℝ)) :=
        lt_trans hprod (mul_lt_mul_of_pos_right hy_low (by positivity))
      have hinv_le : y⁻¹ < 1 + 2 / (M : ℝ) := by
        have hmul : y⁻¹ * y < (1 + 2 / (M : ℝ)) * y := by
          rw [inv_mul_cancel₀ hy_pos.ne']
          linarith
        exact lt_of_mul_lt_mul_right hmul hy_pos.le
      linarith
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hlow : 1 - 1 / (M : ℝ) < (3 : ℝ) ^ q / (2 : ℝ) ^ p₀ := by
        linarith [(abs_lt.mp hclose).1]
      have hinv := hinv_bound ((3 : ℝ) ^ q / (2 : ℝ) ^ p₀) hlow hlt1
      rw [inv_div] at hinv
      exact ⟨p₀, q, hq1, hinv.1, hinv.2⟩
    · let r : ℝ := (2 : ℝ) ^ p₀ / (3 : ℝ) ^ q
      have hr_pos : 0 < r := by positivity
      have hr_lt1 : r < 1 := by
        dsimp only [r]
        rw [div_lt_one (by positivity)]
        exact (one_lt_div (by positivity)).mp hgt1
      have hr_low : 1 - 1 / (M : ℝ) < r := by
        have hhigh : (3 : ℝ) ^ q / (2 : ℝ) ^ p₀ < 1 + 1 / (M : ℝ) := by
          linarith [(abs_lt.mp hclose).2]
        have hr_mul : ((3 : ℝ) ^ q / (2 : ℝ) ^ p₀) * r = 1 := by
          dsimp only [r]
          field_simp
        have h1M_pos : 0 < 1 - 1 / (M : ℝ) := by
          have : 1 / (M : ℝ) ≤ 1 / 4 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hM4)
          linarith
        have h1M2 : (1 - 1 / (M : ℝ)) * (1 + 1 / (M : ℝ)) < 1 := by
          have hsq : 0 < (1 / (M : ℝ)) ^ 2 := by positivity
          nlinarith
        have h1 : (1 - 1 / (M : ℝ)) * ((3 : ℝ) ^ q / (2 : ℝ) ^ p₀) <
            (1 - 1 / (M : ℝ)) * (1 + 1 / (M : ℝ)) :=
          mul_lt_mul_of_pos_left hhigh h1M_pos
        have h2 : (1 - 1 / (M : ℝ)) * ((3 : ℝ) ^ q / (2 : ℝ) ^ p₀) < 1 := lt_trans h1 h1M2
        have h3 : ((1 - 1 / (M : ℝ)) * ((3 : ℝ) ^ q / (2 : ℝ) ^ p₀)) * r < 1 * r :=
          mul_lt_mul_of_pos_right h2 hr_pos
        rw [mul_assoc, hr_mul, mul_one, one_mul] at h3
        exact h3
      have htend_r : Filter.Tendsto (fun k : ℕ ↦ 2 * r ^ k) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1)
      have hex_k : ∃ k : ℕ, 2 * r ^ k ≤ 1 :=
        ((htend_r.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists.imp
          fun _ h ↦ h.le)
      classical
      let k := Nat.find hex_k
      have hk_le : 2 * r ^ k ≤ 1 := Nat.find_spec hex_k
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', pow_zero, mul_one] at hk_le
        linarith
      have hkm1_gt : 1 < 2 * r ^ (k - 1) := by
        have hnot := Nat.find_min hex_k (by omega : k - 1 < k)
        linarith
      have hkm1_ge1 : 1 ≤ k - 1 := by
        by_contra hkm0
        have hkm0' : k - 1 = 0 := by omega
        have hk_eq1 : k = 1 := by omega
        rw [hk_eq1, pow_one] at hk_le
        have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
        have : 1 / (M : ℝ) ≤ 1 / 4 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hM_ge4
        linarith
      have hkm1_le_inv : 2 * r ^ (k - 1) ≤ r⁻¹ := by
        have hpow : r ^ k = r ^ (k - 1) * r := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        have hmul : (2 * r ^ (k - 1)) * r ≤ r⁻¹ * r := by
          rw [inv_mul_cancel₀ hr_pos.ne']
          linarith
        exact le_of_mul_le_mul_right hmul hr_pos
      have hinv := hinv_bound r hr_low hr_lt1
      have hpow_eq : 2 * r ^ (k - 1) =
          (2 : ℝ) ^ ((k - 1) * p₀ + 1) / (3 : ℝ) ^ ((k - 1) * q) := by
        dsimp only [r]
        rw [div_pow, ← pow_mul, ← pow_mul, pow_succ']
        ring
      refine ⟨(k - 1) * p₀ + 1, (k - 1) * q, Nat.mul_pos hkm1_ge1 hq1, ?_, ?_⟩
      · rw [← hpow_eq]; exact hkm1_gt
      · rw [← hpow_eq]; exact lt_of_le_of_lt hkm1_le_inv hinv.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
  · exact hpair j₁.1 j₂.1 hlt hxdiff
  · exact hpair j₂.1 j₁.1 hgt (by rw [abs_sub_comm]; exact hxdiff)

private lemma invOffset_replicate_one (a : ℕ) :
    (invOffset (List.replicate a 1) : ℚ) = (3 : ℚ) ^ a - (2 : ℚ) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, invOffset_cons, List.length_replicate, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ih]
    simp only [PNat.val_ofNat]
    norm_num
    rw [pow_succ', pow_succ']
    ring

private lemma invOffset_append_nat (X Y : List ℕ+) :
    invOffset (X ++ Y) = 3 ^ Y.length * invOffset X + 2 ^ wordSum X * invOffset Y := by
  induction X with
  | nil => simp
  | cons c X ih =>
    simp only [List.cons_append, invOffset_cons, List.length_append, wordSum_cons, ih]
    rw [pow_add, pow_add]
    ring

private lemma periodicRat_replicate_one_append_replicate_two_sub_one (a b : ℕ)
    (hden : (2 / 3 : ℝ) ^ a * (4 / 3 : ℝ) ^ b ≠ 1) :
    (periodicRat (List.replicate a 1 ++ List.replicate b 2) : ℝ) - 1 =
      (2 * (1 - (2 / 3 : ℝ) ^ a)) / ((2 / 3 : ℝ) ^ a * (4 / 3 : ℝ) ^ b - 1) := by
  have hdenQ : (2 : ℚ) ^ (a + 2 * b) - (3 : ℚ) ^ (a + b) ≠ 0 := by
    intro h0
    apply hden
    have h0R : (2 : ℝ) ^ (a + 2 * b) = (3 : ℝ) ^ (a + b) := by
      have h0' : (2 : ℝ) ^ (a + 2 * b) - (3 : ℝ) ^ (a + b) = 0 := by exact_mod_cast h0
      linarith
    have h4b : (4 : ℝ) ^ b = (2 : ℝ) ^ (2 * b) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hpow_eq : (2 / 3 : ℝ) ^ a * (4 / 3 : ℝ) ^ b =
        (2 : ℝ) ^ (a + 2 * b) / (3 : ℝ) ^ (a + b) := by
      rw [div_pow, div_pow, h4b, div_mul_div_comm, ← pow_add, ← pow_add]
    rw [hpow_eq, div_eq_one_iff_eq (by positivity)]
    exact h0R
  have hq : periodicRat (List.replicate a 1 ++ List.replicate b 2) - 1 =
      ((invOffset (List.replicate a 1 ++ List.replicate b 2) : ℚ) -
        ((2 : ℚ) ^ (a + 2 * b) - (3 : ℚ) ^ (a + b))) /
        ((2 : ℚ) ^ (a + 2 * b) - (3 : ℚ) ^ (a + b)) := by
    rw [periodicRat_def]
    simp only [wordSum_append, wordSum_replicate, List.length_append, List.length_replicate,
      PNat.val_ofNat, mul_one, mul_comm b 2]
    field_simp [hdenQ]
  have hqR := congrArg (fun x : ℚ ↦ (x : ℝ)) hq
  push_cast at hqR
  rw [hqR]
  have hoff : (invOffset (List.replicate a 1 ++ List.replicate b 2) : ℝ) =
      (3 : ℝ) ^ b * ((3 : ℝ) ^ a - (2 : ℝ) ^ a) +
        (2 : ℝ) ^ a * ((4 : ℝ) ^ b - (3 : ℝ) ^ b) := by
    have hoffQ : (invOffset (List.replicate a 1 ++ List.replicate b 2) : ℚ) =
        (3 : ℚ) ^ b * ((3 : ℚ) ^ a - (2 : ℚ) ^ a) +
          (2 : ℚ) ^ a * ((4 : ℚ) ^ b - (3 : ℚ) ^ b) := by
      rw [invOffset_append_nat]
      simp only [List.length_replicate, wordSum_replicate, PNat.val_ofNat, mul_one,
        Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, invOffset_replicate_one,
        invOffset_replicate_two]
    exact_mod_cast hoffQ
  rw [hoff]
  have h3ab : (3 : ℝ) ^ (a + b) ≠ 0 := by positivity
  have h4b : (4 : ℝ) ^ b = (2 : ℝ) ^ (2 * b) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h2a2b : (2 : ℝ) ^ (a + 2 * b) = (2 : ℝ) ^ a * (4 : ℝ) ^ b := by
    rw [pow_add, h4b]
  have h3a3b : (3 : ℝ) ^ (a + b) = (3 : ℝ) ^ a * (3 : ℝ) ^ b := pow_add _ a b
  rw [div_pow, div_pow, h2a2b, h3a3b]
  have h3a : (3 : ℝ) ^ a ≠ 0 := by positivity
  have h3b : (3 : ℝ) ^ b ≠ 0 := by positivity
  field_simp [h3a, h3b, hden]
  ring

private lemma one_add_mul_ge_pow_of_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∀ n : ℕ, 2 * (n : ℝ) * δ ≤ 1 → (1 + δ) ^ n ≤ 1 + 2 * (n : ℝ) * δ := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hn' : 2 * (n : ℝ) * δ ≤ 1 := by
      have : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    have ih' := ih hn'
    rw [pow_succ]
    have hstep : (1 + 2 * (n : ℝ) * δ) * (1 + δ) ≤ 1 + 2 * ((n + 1 : ℕ) : ℝ) * δ := by
      push_cast
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right ih' (by linarith)) hstep

/-- Density on `[1, ∞)` (`main.tex:64, 69`): for every `x ≥ 1` and `ε > 0`, there
exist finite `{1, 2}` sequences `A` and `B` (`B ≠ []`) such that `|x - C⁻¹[A, (B)]| < ε`. -/
theorem dense_evPeriodicRat_oneTwo_ge_one {x : ℝ} (hx : 1 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : List ℕ+, B ≠ [] ∧ IsOneTwoList A ∧ IsOneTwoList B ∧
      |x - (evPeriodicRat A B : ℝ)| < ε := by
  rcases eq_or_lt_of_le hx with rfl | hx1
  · refine ⟨[], [2], by simp, isOneTwoList_nil,
      isOneTwoList_cons.mpr ⟨isOneTwo_two, isOneTwoList_nil⟩, ?_⟩
    rw [evPeriodicRat_nil_left, periodicRat_singleton_two]
    simpa using hε
  · have hd_pos : 0 < x - 1 := by linarith
    let δ₁ : ℝ := min (1 / 2) (ε / (2 * (x - 1)))
    have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
    have hδ₁_le_half : δ₁ ≤ 1 / 2 := min_le_left _ _
    have hδ₁_mul : δ₁ * (x - 1) ≤ ε / 2 := by
      have hle : δ₁ ≤ ε / (2 * (x - 1)) := min_le_right _ _
      calc δ₁ * (x - 1) ≤ (ε / (2 * (x - 1))) * (x - 1) :=
            mul_le_mul_of_nonneg_right hle hd_pos.le
        _ = ε / 2 := by field_simp [hd_pos.ne']
    have htend23 : Filter.Tendsto (fun n : ℕ ↦ 2 * (2 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    obtain ⟨N₀', hN₀'⟩ := (htend23.eventually (gt_mem_nhds hδ₁_pos)).exists
    let N₀ : ℕ := max N₀' 2
    have hN₀_ge2 : 2 ≤ N₀ := le_max_right _ _
    have hN₀_ge1 : 1 ≤ N₀ := le_trans (by decide : 1 ≤ 2) hN₀_ge2
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
    have hN₀_bound : 2 * (2 / 3 : ℝ) ^ N₀ < δ₁ := by
      have hpow : (2 / 3 : ℝ) ^ N₀ ≤ (2 / 3 : ℝ) ^ N₀' :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left _ _)
      linarith
    let δ : ℝ := min (1 / (2 * (N₀ : ℝ) * (x - 1)))
      (min (1 / (2 * (N₀ : ℝ))) (ε / (16 * ((x - 1) + (x - 1) ^ 2))))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hδ_le_quarter : δ ≤ 1 / 4 := by
      have hle : δ ≤ 1 / (2 * (N₀ : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hN2 : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge2
      have hdiv : 1 / (2 * (N₀ : ℝ)) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have hδ_le_half : δ ≤ 1 / 2 := by linarith
    obtain ⟨W, _, hW_ne, hρ_gt1, hρ_lt⟩ := exists_oneTwoWord_pow_div_between hδ_pos hδ_le_half
    let P := wordSum W
    let Q := W.length
    have hQ1 : 1 ≤ Q := List.length_pos_of_ne_nil hW_ne
    let ρ : ℝ := (2 : ℝ) ^ P / (3 : ℝ) ^ Q
    have hρ_pos : 0 < ρ := by positivity
    have hδ_le1 : 2 * (N₀ : ℝ) * δ ≤ 1 := by
      have hle : δ ≤ 1 / (2 * (N₀ : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
      calc 2 * (N₀ : ℝ) * δ ≤ 2 * (N₀ : ℝ) * (1 / (2 * (N₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := by field_simp [hN₀_pos.ne']
    have hδ_le_inv : 2 * (N₀ : ℝ) * δ ≤ 1 / (x - 1) := by
      have hle : δ ≤ 1 / (2 * (N₀ : ℝ) * (x - 1)) := min_le_left _ _
      calc 2 * (N₀ : ℝ) * δ ≤ 2 * (N₀ : ℝ) * (1 / (2 * (N₀ : ℝ) * (x - 1))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / (x - 1) := by field_simp [hN₀_pos.ne', hd_pos.ne']
    have hρ_lt2 : ρ < 2 := by linarith
    have h3_lt_2 : 3 ^ Q < 2 ^ P := by
      have : (3 : ℝ) ^ Q < (2 : ℝ) ^ P := (one_lt_div (by positivity)).mp hρ_gt1
      exact_mod_cast this
    have hQP : Q ≤ P := by
      have h23 : 2 ^ Q ≤ 3 ^ Q := Nat.pow_le_pow_left (by omega) Q
      exact Nat.le_of_lt
        ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt h23 h3_lt_2))
    have hP_lt_2Q : P < 2 * Q := by
      have hρ_lt_43 : ρ < 4 / 3 := by linarith
      have h32_lt_43 : 3 * 2 ^ P < 4 * 3 ^ Q := by
        have hR : 3 * (2 : ℝ) ^ P < 4 * (3 : ℝ) ^ Q := by
          have := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ Q)
            (by norm_num : (0 : ℝ) < 3)).mp hρ_lt_43
          linarith
        exact_mod_cast hR
      have h43_le_34 : 4 * 3 ^ Q ≤ 3 * 4 ^ Q := by
        have hgen : ∀ m : ℕ, 1 ≤ m → 4 * 3 ^ m ≤ 3 * 4 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            rw [pow_succ', pow_succ']
            omega
        exact hgen Q hQ1
      have h2P_lt_4Q : 2 ^ P < 4 ^ Q := by omega
      have h42 : 4 ^ Q = 2 ^ (2 * Q) := by
        rw [show 4 = 2 ^ 2 by rfl, ← pow_mul, mul_comm 2 Q]
      rw [h42] at h2P_lt_4Q
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2P_lt_4Q
    let V : ℕ → List ℕ+ := fun n ↦
      List.replicate (n * (2 * Q - P)) 1 ++ List.replicate (n * (P - Q)) 2
    have hV_ot : ∀ n : ℕ, IsOneTwoList (V n) := fun _ ↦
      isOneTwoList_append.mpr ⟨isOneTwoList_replicate isOneTwo_one,
        isOneTwoList_replicate isOneTwo_two⟩
    have hV_ne : ∀ n : ℕ, 1 ≤ n → V n ≠ [] := by
      intro n hn
      apply List.ne_nil_of_length_pos
      simp only [V, List.length_append, List.length_replicate]
      have : 1 ≤ n * (2 * Q - P) := Nat.mul_pos hn (by omega)
      omega
    have hρn_gt1 : ∀ n : ℕ, 1 ≤ n → 1 < ρ ^ n := fun _ hn ↦ one_lt_pow₀ hρ_gt1 (by omega)
    have hV_val : ∀ n : ℕ, 1 ≤ n →
        (periodicRat (V n) : ℝ) - 1 =
          (2 * (1 - (2 / 3 : ℝ) ^ (n * (2 * Q - P)))) / (ρ ^ n - 1) := by
      intro n hn
      have hpow_eq : (2 / 3 : ℝ) ^ (n * (2 * Q - P)) * (4 / 3 : ℝ) ^ (n * (P - Q)) = ρ ^ n := by
        dsimp only [ρ]
        rw [div_pow, div_pow, div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          div_mul_div_comm, ← pow_add, ← pow_add, ← pow_mul, ← pow_mul]
        congr 2
        · rw [Nat.mul_left_comm 2 n (P - Q), ← Nat.mul_add,
            show 2 * Q - P + 2 * (P - Q) = P by omega, Nat.mul_comm]
        · rw [← Nat.mul_add, show 2 * Q - P + (P - Q) = Q by omega, Nat.mul_comm]
      have hden : (2 / 3 : ℝ) ^ (n * (2 * Q - P)) * (4 / 3 : ℝ) ^ (n * (P - Q)) ≠ 1 := by
        rw [hpow_eq]
        exact ne_of_gt (hρn_gt1 n hn)
      have hv := periodicRat_replicate_one_append_replicate_two_sub_one
        (n * (2 * Q - P)) (n * (P - Q)) hden
      rw [hpow_eq] at hv
      exact hv
    have hnum_bounds : ∀ n : ℕ, N₀ ≤ n →
        2 - δ₁ < 2 * (1 - (2 / 3 : ℝ) ^ (n * (2 * Q - P))) ∧
          2 * (1 - (2 / 3 : ℝ) ^ (n * (2 * Q - P))) ≤ 2 := by
      intro n hn
      have hle_exp : N₀ ≤ n * (2 * Q - P) := by
        have h1 : 1 ≤ 2 * Q - P := by omega
        calc N₀ = N₀ * 1 := (Nat.mul_one N₀).symm
          _ ≤ n * (2 * Q - P) := Nat.mul_le_mul hn h1
      have hpow_le : (2 / 3 : ℝ) ^ (n * (2 * Q - P)) ≤ (2 / 3 : ℝ) ^ N₀ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hle_exp
      refine ⟨by linarith, ?_⟩
      have hpow_nonneg : 0 ≤ (2 / 3 : ℝ) ^ (n * (2 * Q - P)) := by positivity
      linarith
    have hV_N₀_gt : x - 1 < (periodicRat (V N₀) : ℝ) - 1 := by
      rw [hV_val N₀ hN₀_ge1]
      have hρN₀_lt : ρ ^ N₀ < (1 + δ) ^ N₀ := pow_lt_pow_left₀ hρ_lt (by positivity) (by omega)
      have hbern := one_add_mul_ge_pow_of_nonneg hδ_pos.le N₀ hδ_le1
      have hden_pos : 0 < ρ ^ N₀ - 1 := sub_pos.mpr (hρn_gt1 N₀ hN₀_ge1)
      have hden_lt : ρ ^ N₀ - 1 < 1 / (x - 1) := by linarith
      have hnum_gt : 3 / 2 < 2 * (1 - (2 / 3 : ℝ) ^ (N₀ * (2 * Q - P))) := by
        linarith [(hnum_bounds N₀ (le_refl N₀)).1]
      have hdiv_gt : (3 / 2 : ℝ) / (1 / (x - 1)) <
          (2 * (1 - (2 / 3 : ℝ) ^ (N₀ * (2 * Q - P)))) / (ρ ^ N₀ - 1) := by
        calc (3 / 2 : ℝ) / (1 / (x - 1))
            < (2 * (1 - (2 / 3 : ℝ) ^ (N₀ * (2 * Q - P)))) / (1 / (x - 1)) :=
              div_lt_div_of_pos_right hnum_gt (by positivity)
          _ < (2 * (1 - (2 / 3 : ℝ) ^ (N₀ * (2 * Q - P)))) / (ρ ^ N₀ - 1) :=
              div_lt_div_of_pos_left (by linarith) hden_pos hden_lt
      have hsimp : (3 / 2 : ℝ) / (1 / (x - 1)) = (3 / 2) * (x - 1) := by
        field_simp [hd_pos.ne']
      linarith
    have htend_V : Filter.Tendsto (fun n : ℕ ↦ (periodicRat (V (N₀ + n)) : ℝ) - 1)
        Filter.atTop (nhds 0) := by
      have hgrow : Filter.Tendsto (fun n : ℕ ↦ ρ ^ (N₀ + n) - 1) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_add
          ((tendsto_pow_atTop_atTop_of_one_lt hρ_gt1).comp
            ((Filter.tendsto_add_atTop_nat N₀).congr fun a ↦ Nat.add_comm a N₀))
          tendsto_const_nhds
      have hupper : Filter.Tendsto (fun n : ℕ ↦ 2 / (ρ ^ (N₀ + n) - 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hgrow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
        (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
      · rw [hV_val (N₀ + n) (by omega)]
        exact div_nonneg (by linarith [(hnum_bounds (N₀ + n) (by omega)).1])
          (sub_nonneg.mpr (hρn_gt1 (N₀ + n) (by omega)).le)
      · rw [hV_val (N₀ + n) (by omega)]
        exact div_le_div_of_nonneg_right (hnum_bounds (N₀ + n) (by omega)).2
          (sub_nonneg.mpr (hρn_gt1 (N₀ + n) (by omega)).le)
    have hex_k : ∃ k : ℕ, (periodicRat (V (N₀ + k)) : ℝ) - 1 ≤ x - 1 :=
      ((htend_V.eventually (gt_mem_nhds hd_pos)).exists.imp fun _ h ↦ h.le)
    classical
    let k := Nat.find hex_k
    have hk_le : (periodicRat (V (N₀ + k)) : ℝ) - 1 ≤ x - 1 := Nat.find_spec hex_k
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', Nat.add_zero] at hk_le
      linarith
    have hkm1_gt : x - 1 < (periodicRat (V (N₀ + (k - 1))) : ℝ) - 1 := by
      have hnot := Nat.find_min hex_k (by omega : k - 1 < k)
      linarith
    let n := N₀ + k
    have hn_ge : N₀ + 1 ≤ n := by omega
    have hnm1_eq : N₀ + (k - 1) = n - 1 := by omega
    rw [hnm1_eq] at hkm1_gt
    have hdn_pos : 0 < ρ ^ n - 1 := sub_pos.mpr (hρn_gt1 n (by omega))
    have hdnm1_pos : 0 < ρ ^ (n - 1) - 1 := sub_pos.mpr (hρn_gt1 (n - 1) (by omega))
    have hinv_dn : 1 / (ρ ^ n - 1) ≤ x - 1 := by
      have hv := hk_le
      rw [hV_val n (by omega)] at hv
      have hnum_ge1 : 1 ≤ 2 * (1 - (2 / 3 : ℝ) ^ (n * (2 * Q - P))) := by
        linarith [(hnum_bounds n (by omega)).1]
      have hle1 : 1 / (ρ ^ n - 1) ≤
          (2 * (1 - (2 / 3 : ℝ) ^ (n * (2 * Q - P)))) / (ρ ^ n - 1) :=
        div_le_div_of_nonneg_right hnum_ge1 hdn_pos.le
      linarith
    have hdn_le_3dnm1 : ρ ^ n - 1 ≤ 3 * (ρ ^ (n - 1) - 1) := by
      by_contra hgt3
      push Not at hgt3
      have hstep : ρ ^ n - 1 = ρ * (ρ ^ (n - 1) - 1) + (ρ - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      have hdn_lt_2δ : ρ ^ n - 1 < 2 * δ := by nlinarith
      have hprod1 : 1 ≤ (x - 1) * (ρ ^ n - 1) := by
        have := mul_le_mul_of_nonneg_left hinv_dn hdn_pos.le
        rw [mul_one_div_cancel hdn_pos.ne'] at this
        linarith
      have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
      have h2δ_le : 2 * δ ≤ 2 * (N₀ : ℝ) * δ := by nlinarith
      have hprod2 : (x - 1) * (2 * δ) ≤ 1 := by
        calc (x - 1) * (2 * δ) ≤ (x - 1) * (2 * (N₀ : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left h2δ_le hd_pos.le
          _ ≤ (x - 1) * (1 / (x - 1)) :=
              mul_le_mul_of_nonneg_left hδ_le_inv hd_pos.le
          _ = 1 := mul_one_div_cancel hd_pos.ne'
      have hprod3 : (x - 1) * (ρ ^ n - 1) < (x - 1) * (2 * δ) :=
        mul_lt_mul_of_pos_left hdn_lt_2δ hd_pos
      linarith
    have hinv_dnm1 : 1 / (ρ ^ (n - 1) - 1) ≤ 3 * (x - 1) := by
      calc 1 / (ρ ^ (n - 1) - 1) = 3 / (3 * (ρ ^ (n - 1) - 1)) := by
            field_simp [hdnm1_pos.ne']
        _ ≤ 3 / (ρ ^ n - 1) := div_le_div_of_nonneg_left (by norm_num) hdn_pos hdn_le_3dnm1
        _ = 3 * (1 / (ρ ^ n - 1)) := by ring
        _ ≤ 3 * (x - 1) := by linarith
    have hstep_diff :
        ((periodicRat (V (n - 1)) : ℝ) - 1) - ((periodicRat (V n) : ℝ) - 1) < ε := by
      rw [hV_val (n - 1) (by omega), hV_val n (by omega)]
      have h1 : (2 * (1 - (2 / 3 : ℝ) ^ ((n - 1) * (2 * Q - P)))) / (ρ ^ (n - 1) - 1) ≤
          2 / (ρ ^ (n - 1) - 1) :=
        div_le_div_of_nonneg_right (hnum_bounds (n - 1) (by omega)).2 hdnm1_pos.le
      have h2 : (2 - δ₁) / (ρ ^ n - 1) <
          (2 * (1 - (2 / 3 : ℝ) ^ (n * (2 * Q - P)))) / (ρ ^ n - 1) :=
        div_lt_div_of_pos_right (hnum_bounds n (by omega)).1 hdn_pos
      have hsplit : 2 / (ρ ^ (n - 1) - 1) - (2 - δ₁) / (ρ ^ n - 1) =
          2 * (ρ - 1) * (1 / (ρ ^ n - 1)) +
            2 * (ρ - 1) * (1 / (ρ ^ (n - 1) - 1)) * (1 / (ρ ^ n - 1)) +
            δ₁ * (1 / (ρ ^ n - 1)) := by
        have hpow : ρ ^ n = ρ ^ (n - 1) * ρ := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        field_simp [hdnm1_pos.ne', hdn_pos.ne']
        rw [hpow]
        ring
      have hρm1 : 0 < ρ - 1 ∧ ρ - 1 < δ := ⟨by linarith, by linarith⟩
      have hδ_quad : δ * ((x - 1) + (x - 1) ^ 2) ≤ ε / 16 := by
        have hle : δ ≤ ε / (16 * ((x - 1) + (x - 1) ^ 2)) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        calc δ * ((x - 1) + (x - 1) ^ 2)
            ≤ (ε / (16 * ((x - 1) + (x - 1) ^ 2))) * ((x - 1) + (x - 1) ^ 2) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ε / 16 := by field_simp [show (x - 1) + (x - 1) ^ 2 ≠ 0 by positivity]
      have hinv_dn_nonneg : 0 ≤ 1 / (ρ ^ n - 1) := by positivity
      have hinv_dnm1_nonneg : 0 ≤ 1 / (ρ ^ (n - 1) - 1) := by positivity
      have ht1 : 2 * (ρ - 1) * (1 / (ρ ^ n - 1)) ≤ 2 * δ * (x - 1) :=
        mul_le_mul (by linarith) hinv_dn hinv_dn_nonneg (by positivity)
      have ht2a : 2 * (ρ - 1) * (1 / (ρ ^ (n - 1) - 1)) ≤ 6 * δ * (x - 1) := by
        have h := mul_le_mul (by linarith : 2 * (ρ - 1) ≤ 2 * δ) hinv_dnm1
          hinv_dnm1_nonneg (by positivity)
        linarith
      have ht2 : 2 * (ρ - 1) * (1 / (ρ ^ (n - 1) - 1)) * (1 / (ρ ^ n - 1)) ≤
          6 * δ * (x - 1) ^ 2 := by
        have h := mul_le_mul ht2a hinv_dn hinv_dn_nonneg (by positivity)
        linarith [show 6 * δ * (x - 1) * (x - 1) = 6 * δ * (x - 1) ^ 2 by ring]
      have ht3 : δ₁ * (1 / (ρ ^ n - 1)) ≤ δ₁ * (x - 1) :=
        mul_le_mul_of_nonneg_left hinv_dn hδ₁_pos.le
      have hδ_exp : 2 * δ * (x - 1) + 6 * δ * (x - 1) ^ 2 ≤ 6 * (δ * ((x - 1) + (x - 1) ^ 2)) := by
        have hnonneg : 0 ≤ δ * (x - 1) := by positivity
        linarith [show δ * ((x - 1) + (x - 1) ^ 2) = δ * (x - 1) + δ * (x - 1) ^ 2 by ring]
      linarith
    refine ⟨[], V n, hV_ne n (by omega), isOneTwoList_nil, hV_ot n, ?_⟩
    rw [evPeriodicRat_nil_left, abs_of_nonneg (by linarith)]
    linarith

/-- Combined density on `ℝ \ (-1, 1) = (-∞, -1] ∪ [1, ∞)` (`main.tex:64, 69`): every
real number `x ∉ (-1, 1)` can be approximated arbitrarily closely by an eventually periodic
admissible rational `q : ℚ` whose Collatz representation consists solely of `1`'s and `2`'s. -/
theorem dense_oneTwo_compl_Ioo {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, IsEvPeriodicRat q ∧ IsOneTwoSeq (collatzRep q) ∧ |x - (q : ℝ)| < ε := by
  rcases hx with hx_le | hx_ge
  · obtain ⟨A, hA, hdist⟩ := dense_evPeriodicRat_oneTwo_le_neg_one hx_le hε
    have h1 : ([1] : List ℕ+) ≠ [] := by simp
    refine ⟨evPeriodicRat A [1], isEvPeriodicRat_evPeriodicRat A [1] h1, ?_, hdist⟩
    rw [collatzRep_evPeriodicRat A [1] h1, isOneTwoSeq_def]
    intro k
    by_cases hk : k < A.length
    · rw [evPeriodicSeq_lt A [1] h1 hk]
      exact (isOneTwoList_def A).mp hA _ (List.getElem_mem hk)
    · rw [evPeriodicSeq_ge A [1] h1 (by omega)]
      simp [isOneTwo_one]
  · obtain ⟨A, B, hB, hA, hB12, hdist⟩ := dense_evPeriodicRat_oneTwo_ge_one hx_ge hε
    refine ⟨evPeriodicRat A B, isEvPeriodicRat_evPeriodicRat A B hB, ?_, hdist⟩
    rw [collatzRep_evPeriodicRat A B hB, isOneTwoSeq_def]
    intro k
    by_cases hk : k < A.length
    · rw [evPeriodicSeq_lt A B hB hk]
      exact (isOneTwoList_def A).mp hA _ (List.getElem_mem hk)
    · rw [evPeriodicSeq_ge A B hB (by omega)]
      exact (isOneTwoList_def B).mp hB12 _
        (List.getElem_mem (Nat.mod_lt _ (List.length_pos_of_ne_nil hB)))

/-- Counterexample to the strict inequalities `(3 / 2) * y > w` and
`C⁻¹[B₁, 2, (1)] - z < (1 / 3) * w` in the source proof of Theorem 3.8 (lines 318, 330, 345):
at `z = -13 / 9` with `B = []` and `B₁ = [1, 1]`, equality holds in both places. -/
theorem strict_ineq_counterexample_neg_thirteen_div_nine :
    let z : ℚ := -13 / 9
    let w : ℚ := evPeriodicRat [] [1] - z
    let y : ℚ := evPeriodicRat [1, 1] [2] - evPeriodicRat [1, 1, 1] [2]
    y < w ∧ (3 / 2 : ℚ) * y = w ∧ evPeriodicRat [1, 1, 2] [1] - z = (1 / 3 : ℚ) * w := by
  dsimp only
  simp only [evPeriodicRat_def, invWord_nil, invWord_cons, periodicRat_singleton_one,
    periodicRat_singleton_two, invStep_def]
  norm_num

/-- Sharp repaired Hypothesis 3 (for `pictureSet`):
`closure (⋃ n, pictureSet n) ∩ {p | p 1 = p 0} = {p | p 1 = p 0 ∧ p 0 ≤ -1}`. -/
theorem closure_pictureSet_inter_diag :
    closure (⋃ n : ℕ, pictureSet n) ∩ {p : EuclideanSpace ℝ (Fin 2) | p 1 = p 0} =
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = p 0 ∧ p 0 ≤ -1} := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hdiag⟩
    refine ⟨hdiag, ?_⟩
    have hclosed : IsClosed {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ -1} :=
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
    have hsub : (⋃ n : ℕ, pictureSet n) ⊆ {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ -1} := by
      intro q hq
      simp only [Set.mem_iUnion] at hq
      obtain ⟨n, hqn⟩ := hq
      exact (pictureSet_bounds hqn).2.1
    have hmem : p ∈ {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ -1} :=
      hclosed.closure_subset_iff.mpr hsub hp
    change p 1 ≤ -1 at hmem
    linarith
  · rintro ⟨hdiag, hle⟩
    refine ⟨?_, hdiag⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨A, hA, hdistA⟩ := dense_evPeriodicRat_oneTwo_le_neg_one (z := p 0) hle hε4
    have htend := tendsto_pointRelated_append_replicate_one A
    have hlt := Metric.tendsto_nhds.mp htend (ε / 4) hε4
    obtain ⟨m, hm⟩ := hlt.exists
    refine ⟨pointRelated (A ++ List.replicate m 1), Set.mem_iUnion.mpr
      ⟨(A ++ List.replicate m 1).length + 1,
        pointRelated_mem_pictureSet (isOneTwoList_append.mpr
          ⟨hA, isOneTwoList_replicate isOneTwo_one⟩)⟩, ?_⟩
    have hdiag_dist : dist p !₂[(evPeriodicRat A [1] : ℝ), (evPeriodicRat A [1] : ℝ)] < ε / 2 := by
      have hvec : p - !₂[(evPeriodicRat A [1] : ℝ), (evPeriodicRat A [1] : ℝ)] =
          !₂[p 0 - (evPeriodicRat A [1] : ℝ), p 0 - (evPeriodicRat A [1] : ℝ)] := by
        ext i; fin_cases i
        · rfl
        · change p 1 - (evPeriodicRat A [1] : ℝ) = p 0 - (evPeriodicRat A [1] : ℝ)
          rw [hdiag]
      rw [dist_eq_norm, hvec]
      have hsq : ‖!₂[p 0 - (evPeriodicRat A [1] : ℝ), p 0 - (evPeriodicRat A [1] : ℝ)]‖ ^ 2 =
          2 * |p 0 - (evPeriodicRat A [1] : ℝ)| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [sq_abs]; ring
      have hle_norm : ‖!₂[p 0 - (evPeriodicRat A [1] : ℝ), p 0 - (evPeriodicRat A [1] : ℝ)]‖ ≤
          2 * |p 0 - (evPeriodicRat A [1] : ℝ)| := by
        have hsq_le : ‖!₂[p 0 - (evPeriodicRat A [1] : ℝ), p 0 - (evPeriodicRat A [1] : ℝ)]‖ ^ 2 ≤
            (2 * |p 0 - (evPeriodicRat A [1] : ℝ)|) ^ 2 := by
          rw [hsq]
          nlinarith [sq_nonneg (p 0 - (evPeriodicRat A [1] : ℝ))]
        exact le_of_sq_le_sq hsq_le (by positivity)
      linarith
    have htri := dist_triangle p !₂[(evPeriodicRat A [1] : ℝ), (evPeriodicRat A [1] : ℝ)]
      (pointRelated (A ++ List.replicate m 1))
    rw [dist_comm (pointRelated (A ++ List.replicate m 1))] at hm
    linarith

/-- Sharp repaired Hypothesis 3 (for `triangleSet`):
`closure (⋃ n, triangleSet n) ∩ {p | p 1 = p 0} = {p | p 1 = p 0 ∧ p 0 ≤ -1}`. -/
theorem closure_triangleSet_inter_diag :
    closure (⋃ n : ℕ, triangleSet n) ∩ {p : EuclideanSpace ℝ (Fin 2) | p 1 = p 0} =
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = p 0 ∧ p 0 ≤ -1} := by
  apply subset_antisymm
  · rintro p ⟨hp, hdiag⟩
    simp only [Set.mem_ofPred_eq] at hdiag ⊢
    refine ⟨hdiag, ?_⟩
    have hclosed : IsClosed {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ -1} :=
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
    have hsub : (⋃ n : ℕ, triangleSet n) ⊆ {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ -1} := by
      intro q hq
      simp only [Set.mem_iUnion] at hq
      obtain ⟨n, hqn⟩ := hq
      exact (triangleSet_bounds hqn).2.1
    have hmem : p ∈ {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ -1} :=
      hclosed.closure_subset_iff.mpr hsub hp
    change p 1 ≤ -1 at hmem
    linarith
  · intro p hp
    have hp_pic : p ∈ closure (⋃ n : ℕ, pictureSet n) ∩
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = p 0} := by
      rwa [closure_pictureSet_inter_diag]
    refine ⟨closure_mono ?_ hp_pic.1, hp_pic.2⟩
    intro q hq
    simp only [Set.mem_iUnion] at hq ⊢
    obtain ⟨n, hn⟩ := hq
    exact ⟨n, pictureSet_subset_triangleSet n hn⟩

/-- Counterexample to Hypothesis 3 (`{x ≤ 1}` in line 206 of the source): `(0, 0)` lies on
`y = x` with `x ≤ 1`, yet `(0, 0) ∉ closure (⋃ n, triangleSet n)`. -/
theorem zero_zero_not_in_closure_triangleSet :
    let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
    p₀ 1 = p₀ 0 ∧ p₀ 0 ≤ 1 ∧ p₀ ∉ closure (⋃ n : ℕ, triangleSet n) := by
  intro p₀
  refine ⟨rfl, by simp [p₀], fun hmem ↦ ?_⟩
  have hdiag : p₀ ∈ {q : EuclideanSpace ℝ (Fin 2) | q 1 = q 0 ∧ q 0 ≤ -1} := by
    rw [← closure_triangleSet_inter_diag]
    exact ⟨hmem, rfl⟩
  have hle : (0 : ℝ) ≤ -1 := by simpa [p₀] using hdiag.2
  norm_num at hle

/-- Second counterexample to Hypothesis 3 (`{x ≤ 1}` in line 206 of the source): `(1, 1)` lies on
`y = x` with `x ≤ 1`, yet `(1, 1) ∉ closure (⋃ n, triangleSet n)`. -/
theorem one_one_not_in_closure_triangleSet :
    let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    p₁ 1 = p₁ 0 ∧ p₁ 0 ≤ 1 ∧ p₁ ∉ closure (⋃ n : ℕ, triangleSet n) := by
  intro p₁
  refine ⟨rfl, by simp [p₁], fun hmem ↦ ?_⟩
  have hdiag : p₁ ∈ {q : EuclideanSpace ℝ (Fin 2) | q 1 = q 0 ∧ q 0 ≤ -1} := by
    rw [← closure_triangleSet_inter_diag]
    exact ⟨hmem, rfl⟩
  have hle : (1 : ℝ) ≤ -1 := by simpa [p₁] using hdiag.2
  norm_num at hle

end Papers.arxiv_2504_07970
