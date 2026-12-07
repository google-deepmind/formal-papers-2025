module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akif Çördük, Piotr Sielski,
   Alice Boucher, and Kumar Aatish, "GPU-Accelerated Primal Heuristics for Mixed
   Integer Programming", arXiv:2510.20499 (v2), https://arxiv.org/abs/2510.20499v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2510_20499.BoundPropagation
public import Papers.arxiv_2510_20499.LocalSearch

/-!
# Propagation-Guided Bulk Rounding, Repair, and Dynamic Slack Prioritization

Formalizes `PROPAGATION-ROUND`, probing-cache prioritization, single-variable bound-shift repair,
and dynamic implied-slack sorting from Sections 2.2, 2.3, and Appendix Algorithm 1 of
`arXiv:2510.20499v2`.

## Main declarations

- `Optimization.varIntervalClass`, `Optimization.intFractDist`, `Optimization.initialSortKey`.
- `Optimization.upperActivitySlack`, `Optimization.lowerActivitySlack`,
  `Optimization.unitSlackConsumption`, `Optimization.impliedSlackScore`,
  `Optimization.impliedSlackScore_eq_sum_colSupport`,
  `Optimization.unitSlackConsumption_neg_matrix`, `Optimization.impliedSlackScore_rowScale`,
  `Optimization.mergeSort_impliedSlackScore_stable_sublist`,
  `Optimization.mergeSort_impliedSlackScore_preserves_initialSortKey`.
- `Optimization.minActiveUnitSlack`, `Optimization.probingPriorityKey`,
  `Optimization.probingHigherPriority`,
  `Optimization.probingHigherPriority_of_pos_flipMaxViolation`,
  `Optimization.probingHigherPriority_of_ne_zero_of_forall_eq_zero`.
- `Optimization.repairBoundShift`, `Optimization.applyRepairShift`,
  `Optimization.exists_repaired_activity_feasible_but_boundProp_infeasible`,
  `Optimization.fixedBoxLower`, `Optimization.fixedBoxUpper`,
  `Optimization.mem_Icc_iterate_boundPropStep_fixedBox`,
  `Optimization.exists_modifiedUnfixed_too_tight`,
  `Optimization.exists_modifiedUnfixed_too_relaxed`.
- `Optimization.roundingBulkSize`, `Optimization.infeasBoundCount`,
  `Optimization.roundingStepFlags`, `Optimization.roundingPostRepairFlags`,
  `Optimization.selectProbeBox`, `Optimization.selectProbeBox_intBoundPropStep_sound`,
  `Optimization.isMILPFeasible_of_fixedIntBox_and_lpPolish`.
- `Optimization.benchmarkMILP_varIntervalClass_zero`,
  `Optimization.benchmarkMILP_varIntervalClass_one`,
  `Optimization.benchmarkMILP_varIntervalClass_two`,
  `Optimization.benchmarkMILP_mergeSort_impliedSlackScore`,
  `Optimization.benchmarkMILP_probingHigherPriority_inl0_inl2`,
  `Optimization.benchmarkMILP_twoProbe_and_lpPolish_witness`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2510.20499v2`):
- Section 2.2, lines 169–170: `Optimization.minActiveUnitSlack`,
  `Optimization.probingPriorityKey`, `Optimization.probingHigherPriority`,
  `Optimization.probingHigherPriority_of_pos_flipMaxViolation`,
  `Optimization.probingHigherPriority_of_ne_zero_of_forall_eq_zero`,
  `Optimization.benchmarkMILP_probingHigherPriority_inl0_inl2`.
- Section 2.3, lines 173–184: `Optimization.repairBoundShift`,
  `Optimization.applyRepairShift`,
  `Optimization.exists_repaired_activity_feasible_but_boundProp_infeasible`,
  `Optimization.fixedBoxLower`, `Optimization.fixedBoxUpper`,
  `Optimization.mem_Icc_iterate_boundPropStep_fixedBox`,
  `Optimization.exists_modifiedUnfixed_too_tight`,
  `Optimization.exists_modifiedUnfixed_too_relaxed`, `Optimization.roundingBulkSize`,
  `Optimization.isMILPFeasible_of_fixedIntBox_and_lpPolish`, `Optimization.varIntervalClass`,
  `Optimization.intFractDist`, `Optimization.initialSortKey`, `Optimization.upperActivitySlack`,
  `Optimization.lowerActivitySlack`, `Optimization.unitSlackConsumption`,
  `Optimization.impliedSlackScore`, `Optimization.unitSlackConsumption_neg_matrix`,
  `Optimization.mergeSort_impliedSlackScore_stable_sublist`,
  `Optimization.mergeSort_impliedSlackScore_preserves_initialSortKey`.
- Appendix Algorithm 1, lines 274–324: `Optimization.infeasBoundCount`,
  `Optimization.roundingStepFlags`, `Optimization.roundingPostRepairFlags`,
  `Optimization.selectProbeBox`, `Optimization.selectProbeBox_intBoundPropStep_sound`,
  `Optimization.isMILPFeasible_of_fixedIntBox_and_lpPolish`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Optimization

open scoped Matrix List

/-! ### 1. Initial interval-width classification and fractionality tie-breaking -/

section InitialSorting

variable {ι : Type*}

/-- Interval-width class: `0` binary (`≤ 1`), `1` ternary (`(1, 2]`), `2` general (`> 2`). -/
noncomputable def varIntervalClass (l u : ι → ℝ) (i : ι) : Fin 3 :=
  if u i - l i ≤ 1 then 0 else if u i - l i ≤ 2 then 1 else 2
/-- Definitional equality for `varIntervalClass`. -/
lemma varIntervalClass_def (l u : ι → ℝ) :
    varIntervalClass l u =
      fun i ↦ if u i - l i ≤ 1 then 0 else if u i - l i ≤ 2 then 1 else 2 := rfl
/-- Evaluation of `varIntervalClass l u` at `i`. -/
@[simp, grind =]
lemma varIntervalClass_apply (l u : ι → ℝ) (i : ι) :
    varIntervalClass l u i =
      if u i - l i ≤ 1 then 0 else if u i - l i ≤ 2 then 1 else 2 := rfl

/-- Real interval width `≤ 1` yields class `0`. -/
lemma varIntervalClass_eq_zero_of_le {l u : ι → ℝ} {i : ι} (h : u i - l i ≤ 1) :
    varIntervalClass l u i = 0 := by simp [h]

/-- Real interval width in `(1, 2]` yields class `1`. -/
lemma varIntervalClass_eq_one_of_lt_le {l u : ι → ℝ} {i : ι}
    (hlt : 1 < u i - l i) (hle : u i - l i ≤ 2) : varIntervalClass l u i = 1 := by
  simp [not_le_of_gt hlt, hle]

/-- Real interval width `> 2` yields class `2`. -/
lemma varIntervalClass_eq_two_of_lt {l u : ι → ℝ} {i : ι} (hlt : 2 < u i - l i) :
    varIntervalClass l u i = 2 := by
  have h1 : ¬ u i - l i ≤ 1 := by linarith
  simp [h1, not_le_of_gt hlt]

/-- On integer bounds `l u : ι → ℤ` with `u i - l i = 1`, `varIntervalClass` equals `0`. -/
theorem varIntervalClass_int_of_sub_eq_one {l u : ι → ℤ} {i : ι} (h : u i - l i = 1) :
    varIntervalClass (fun j ↦ (l j : ℝ)) (fun j ↦ (u j : ℝ)) i = 0 :=
  varIntervalClass_eq_zero_of_le (by exact_mod_cast (by omega : u i - l i ≤ 1))

/-- On integer bounds with `l i < u i`, class `0` holds iff `u i - l i = 1`. -/
theorem varIntervalClass_int_eq_zero_iff {l u : ι → ℤ} {i : ι} (hlu : l i < u i) :
    varIntervalClass (fun j ↦ (l j : ℝ)) (fun j ↦ (u j : ℝ)) i = 0 ↔ u i - l i = 1 := by
  by_cases h1 : (u i : ℝ) - l i ≤ 1
  · have : u i - l i ≤ 1 := by exact_mod_cast h1
    simp only [varIntervalClass_apply, h1, ↓reduceIte, true_iff]; omega
  · have : 1 < u i - l i := by exact_mod_cast not_le.mp h1
    rw [varIntervalClass_apply]
    split_ifs <;> exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h (by omega)⟩

/-- On integer bounds `l u : ι → ℤ`, class `1` holds iff `u i - l i = 2`. -/
theorem varIntervalClass_int_eq_one_iff {l u : ι → ℤ} {i : ι} :
    varIntervalClass (fun j ↦ (l j : ℝ)) (fun j ↦ (u j : ℝ)) i = 1 ↔ u i - l i = 2 := by
  rw [varIntervalClass_apply]; split_ifs with h1 h2
  · have : u i - l i ≤ 1 := by exact_mod_cast h1
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h (by omega)⟩
  · have : 1 < u i - l i := by exact_mod_cast not_le.mp h1
    have : u i - l i ≤ 2 := by exact_mod_cast h2
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · have : 2 < u i - l i := by exact_mod_cast not_le.mp h2
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h (by omega)⟩

/-- On integer bounds `l u : ι → ℤ` with `u i - l i = 2`, `varIntervalClass` equals `1`. -/
theorem varIntervalClass_int_of_sub_eq_two {l u : ι → ℤ} {i : ι} (h : u i - l i = 2) :
    varIntervalClass (fun j ↦ (l j : ℝ)) (fun j ↦ (u j : ℝ)) i = 1 :=
  varIntervalClass_int_eq_one_iff.mpr h

/-- On integer bounds `l u : ι → ℤ`, class `2` holds iff `3 ≤ u i - l i`. -/
theorem varIntervalClass_int_eq_two_iff {l u : ι → ℤ} {i : ι} :
    varIntervalClass (fun j ↦ (l j : ℝ)) (fun j ↦ (u j : ℝ)) i = 2 ↔ 3 ≤ u i - l i := by
  rw [varIntervalClass_apply]; split_ifs with h1 h2
  · have : u i - l i ≤ 1 := by exact_mod_cast h1
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h (by omega)⟩
  · have : u i - l i ≤ 2 := by exact_mod_cast h2
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h (by omega)⟩
  · have : 2 < u i - l i := by exact_mod_cast not_le.mp h2
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

/-- On integer bounds `l u : ι → ℤ` with `3 ≤ u i - l i`, `varIntervalClass` equals `2`. -/
theorem varIntervalClass_int_of_three_le_sub {l u : ι → ℤ} {i : ι} (h : 3 ≤ u i - l i) :
    varIntervalClass (fun j ↦ (l j : ℝ)) (fun j ↦ (u j : ℝ)) i = 2 :=
  varIntervalClass_int_eq_two_iff.mpr h

/-- Distance from `r : ℝ` to the nearest integer, `min (Int.fract r) (1 - Int.fract r)`. -/
noncomputable def intFractDist (r : ℝ) : ℝ := min (Int.fract r) (1 - Int.fract r)
/-- Definitional equality for `intFractDist`. -/
lemma intFractDist_def : intFractDist = fun r ↦ min (Int.fract r) (1 - Int.fract r) := rfl
/-- Evaluation of `intFractDist` at `r : ℝ`. -/
@[simp, grind =]
lemma intFractDist_apply (r : ℝ) : intFractDist r = min (Int.fract r) (1 - Int.fract r) := rfl

/-- Fractional distance `intFractDist r` is nonnegative. -/
theorem intFractDist_nonneg (r : ℝ) : 0 ≤ intFractDist r :=
  le_min (Int.fract_nonneg r) (sub_nonneg.mpr (Int.fract_lt_one r).le)

/-- Fractional distance `intFractDist r` never exceeds `1 / 2`. -/
theorem intFractDist_le_half (r : ℝ) : intFractDist r ≤ 1 / 2 := by
  rw [intFractDist_apply]; rcases le_or_gt (Int.fract r) (1 / 2) with h | h
  exacts [(min_le_left _ _).trans h, (min_le_right _ _).trans (by linarith)]

/-- Every integer has fractional distance `0`. -/
theorem intFractDist_intCast (z : ℤ) : intFractDist (z : ℝ) = 0 := by
  rw [intFractDist_apply, Int.fract_intCast]; norm_num

/-- Every half-integer `(z : ℝ) + 1 / 2` attains fractional distance `1 / 2`. -/
theorem intFractDist_intCast_add_half (z : ℤ) : intFractDist ((z : ℝ) + 1 / 2) = 1 / 2 := by
  have hfract : Int.fract ((z : ℝ) + 1 / 2) = 1 / 2 := by
    rw [Int.fract_intCast_add, Int.fract_eq_self.mpr (by norm_num)]
  rw [intFractDist_apply, hfract]; norm_num

/-- `intFractDist r = 0` holds if and only if `r` is an integer. -/
theorem intFractDist_eq_zero_iff {r : ℝ} : intFractDist r = 0 ↔ ∃ z : ℤ, (z : ℝ) = r := by
  rw [intFractDist_apply, min_eq_iff]
  have hpos : 0 < 1 - Int.fract r := sub_pos.mpr (Int.fract_lt_one r)
  refine ⟨?_, fun ⟨z, hz⟩ ↦ Or.inl ⟨hz ▸ Int.fract_intCast z, by
    rw [← hz, Int.fract_intCast]; norm_num⟩⟩
  rintro (⟨hf, _⟩ | ⟨hsub, _⟩); exacts [Int.fract_eq_zero_iff.mp hf, False.elim (hpos.ne' hsub)]

/-- Negating `r` preserves `intFractDist`. -/
theorem intFractDist_neg (r : ℝ) : intFractDist (-r) = intFractDist r := by
  by_cases hf : Int.fract r = 0
  · obtain ⟨z, rfl⟩ := Int.fract_eq_zero_iff.mp hf
    have hneg : ((-z : ℤ) : ℝ) = -(z : ℝ) := by push_cast; rfl
    rw [← hneg, intFractDist_intCast, intFractDist_intCast]
  · rw [intFractDist_apply, intFractDist_apply, Int.fract_neg hf, sub_sub_cancel, min_comm]

/-- `intFractDist r` lower-bounds `|r - z|` for every integer `z : ℤ`. -/
theorem intFractDist_le_abs_sub_intCast (r : ℝ) (z : ℤ) : intFractDist r ≤ |r - (z : ℝ)| := by
  rw [intFractDist_apply]; have hsub := Int.fract_add_floor r
  rcases le_or_gt z ⌊r⌋ with hle | hgt
  · have : (z : ℝ) ≤ (⌊r⌋ : ℝ) := Int.cast_le.mpr hle
    exact (min_le_left _ _).trans ((by linarith : Int.fract r ≤ r - z).trans (le_abs_self _))
  · have : ((⌊r⌋ : ℝ) + 1) ≤ (z : ℝ) := by exact_mod_cast (hgt : (⌊r⌋ + 1 : ℤ) ≤ z)
    exact (min_le_right _ _).trans ((by linarith [neg_le_abs (r - z)] : 1 - Int.fract r ≤ |r - z|))

/-- Initial tie-breaking sort key `(varIntervalClass l u i, intFractDist (z i))`. -/
noncomputable def initialSortKey (l u z : ι → ℝ) (i : ι) : Fin 3 × ℝ :=
  (varIntervalClass l u i, intFractDist (z i))
/-- Definitional equality for `initialSortKey`. -/
lemma initialSortKey_def (l u z : ι → ℝ) :
    initialSortKey l u z = fun i ↦ (varIntervalClass l u i, intFractDist (z i)) := rfl
/-- Evaluation of `initialSortKey l u z` at `i`. -/
@[simp, grind =]
lemma initialSortKey_apply (l u z : ι → ℝ) (i : ι) :
    initialSortKey l u z i = (varIntervalClass l u i, intFractDist (z i)) := rfl

/-- Strict interval-class precedence implies strict precedence in `toLex (initialSortKey ...)`. -/
theorem toLex_initialSortKey_lt_of_varIntervalClass_lt {l u z : ι → ℝ} {i j : ι}
    (hlt : varIntervalClass l u i < varIntervalClass l u j) :
    toLex (initialSortKey l u z i) < toLex (initialSortKey l u z j) :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)

/-- Within one interval class, `toLex (initialSortKey ...)` compares `intFractDist`. -/
theorem toLex_initialSortKey_le_iff_of_varIntervalClass_eq {l u z : ι → ℝ} {i j : ι}
    (heq : varIntervalClass l u i = varIntervalClass l u j) :
    toLex (initialSortKey l u z i) ≤ toLex (initialSortKey l u z j) ↔
      intFractDist (z i) ≤ intFractDist (z j) := by
  rw [Prod.Lex.toLex_le_toLex, initialSortKey_apply, initialSortKey_apply, heq]; simp

end InitialSorting

/-! ### 2. Implied slack consumption, dynamic sort stability, and probing priority -/

section ImpliedSlack

variable {κ ι : Type*}

/-- Constraint upper-bound activity slack `g k - minActivity M l u k` on row `k`. -/
noncomputable def upperActivitySlack [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (l u : ι → ℝ) (k : κ) : ℝ := g k - minActivity M l u k
/-- Definitional equality for `upperActivitySlack`. -/
lemma upperActivitySlack_def [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    upperActivitySlack M g l u = fun k ↦ g k - minActivity M l u k := rfl
/-- Evaluation of `upperActivitySlack M g l u` at `k`. -/
@[simp, grind =]
lemma upperActivitySlack_apply [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (k : κ) : upperActivitySlack M g l u k = g k - minActivity M l u k := rfl

/-- Constraint lower-bound activity slack `h k - maxActivity M l u k` on row `k`. -/
noncomputable def lowerActivitySlack [Fintype ι] (M : Matrix κ ι ℝ) (h : κ → ℝ)
    (l u : ι → ℝ) (k : κ) : ℝ := h k - maxActivity M l u k
/-- Definitional equality for `lowerActivitySlack`. -/
lemma lowerActivitySlack_def [Fintype ι] (M : Matrix κ ι ℝ) (h : κ → ℝ) (l u : ι → ℝ) :
    lowerActivitySlack M h l u = fun k ↦ h k - maxActivity M l u k := rfl
/-- Evaluation of `lowerActivitySlack M h l u` at `k`. -/
@[simp, grind =]
lemma lowerActivitySlack_apply [Fintype ι] (M : Matrix κ ι ℝ) (h : κ → ℝ) (l u : ι → ℝ)
    (k : κ) : lowerActivitySlack M h l u k = h k - maxActivity M l u k := rfl

/-- Unit slack consumption `a / act` for matrix coefficient `a` and activity slack `act`. -/
noncomputable def unitSlackConsumption (a act : ℝ) : ℝ := a / act
/-- Definitional equality for `unitSlackConsumption`. -/
lemma unitSlackConsumption_def : unitSlackConsumption = fun a act ↦ a / act := rfl
/-- Evaluation of `unitSlackConsumption` at `(a, act)`. -/
@[simp, grind =]
lemma unitSlackConsumption_apply (a act : ℝ) : unitSlackConsumption a act = a / act := rfl

/-- Squared implied slack consumption `S_i = ∑ k, (M k i / upperActivitySlack M g l u k) ^ 2`. -/
noncomputable def impliedSlackScore [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (l u : ι → ℝ) (i : ι) : ℝ :=
  ∑ k, (unitSlackConsumption (M k i) (upperActivitySlack M g l u k)) ^ 2
/-- Definitional equality for `impliedSlackScore`. -/
lemma impliedSlackScore_def [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    impliedSlackScore M g l u =
      fun i ↦ ∑ k, (unitSlackConsumption (M k i) (upperActivitySlack M g l u k)) ^ 2 := rfl
/-- Evaluation of `impliedSlackScore M g l u` at `i`. -/
@[simp, grind =]
lemma impliedSlackScore_apply [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (l u : ι → ℝ) (i : ι) :
    impliedSlackScore M g l u i =
      ∑ k, (unitSlackConsumption (M k i) (upperActivitySlack M g l u k)) ^ 2 := rfl

/-- Restricting `impliedSlackScore` to `M.colSupport i` yields the same sum. -/
theorem impliedSlackScore_eq_sum_colSupport [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι)
    [DecidablePred (· ∈ M.colSupport i)] :
    impliedSlackScore M g l u i =
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ∈ M.colSupport i),
        (unitSlackConsumption (M k i) (upperActivitySlack M g l u k)) ^ 2 := by
  rw [impliedSlackScore_apply]; symm
  refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun k _ hk ↦ ?_
  have hzero : M k i = 0 := by simpa [Finset.mem_filter, Matrix.mem_colSupport_iff] using hk
  simp [hzero]

/-- `impliedSlackScore` is always nonnegative. -/
theorem impliedSlackScore_nonneg [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    0 ≤ impliedSlackScore M g l u i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma impliedSlackScore_eq_zero_iff [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    impliedSlackScore M g l u i = 0 ↔ ∀ k, M k i = 0 ∨ upperActivitySlack M g l u k = 0 := by
  rw [impliedSlackScore_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [div_eq_zero_iff]

/-- Under strictly positive slacks, `impliedSlackScore M g l u i = 0` iff `∀ k, M k i = 0`. -/
theorem impliedSlackScore_eq_zero_iff_forall_eq_zero [Fintype κ] [Fintype ι]
    {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ}
    (hpos : ∀ k, 0 < upperActivitySlack M g l u k) (i : ι) :
    impliedSlackScore M g l u i = 0 ↔ ∀ k, M k i = 0 := by
  rw [impliedSlackScore_eq_zero_iff]
  exact forall_congr' fun k ↦ ⟨fun h ↦ h.resolve_right (hpos k).ne', fun h ↦ Or.inl h⟩

/-- **Lower-to-upper slack duality.** `upperActivitySlack (-M) (-h) l u k =
-lowerActivitySlack M h l u k`. -/
theorem upperActivitySlack_neg_matrix [Fintype ι] (M : Matrix κ ι ℝ) (h : κ → ℝ)
    (l u : ι → ℝ) (k : κ) :
    upperActivitySlack (-M) (-h) l u k = -lowerActivitySlack M h l u k := by
  rw [upperActivitySlack_apply, lowerActivitySlack_apply, Pi.neg_apply, minActivity_neg_matrix]
  ring

/-- **Lower-to-upper unit slack consumption invariance.** Negating `(M, h)` yields the identical
`unitSlackConsumption` on every row `k`. -/
theorem unitSlackConsumption_neg_matrix [Fintype ι] (M : Matrix κ ι ℝ) (h : κ → ℝ)
    (l u : ι → ℝ) (k : κ) (i : ι) :
    unitSlackConsumption ((-M) k i) (upperActivitySlack (-M) (-h) l u k) =
      unitSlackConsumption (M k i) (lowerActivitySlack M h l u k) := by
  rw [unitSlackConsumption_apply, unitSlackConsumption_apply, Matrix.neg_apply,
    upperActivitySlack_neg_matrix, neg_div_neg_eq]

/-- **Lower-to-upper `impliedSlackScore` duality.** -/
theorem impliedSlackScore_neg_matrix [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (h : κ → ℝ)
    (l u : ι → ℝ) (i : ι) :
    impliedSlackScore (-M) (-h) l u i =
      ∑ k, (unitSlackConsumption (M k i) (lowerActivitySlack M h l u k)) ^ 2 := by
  simp only [impliedSlackScore_apply, unitSlackConsumption_neg_matrix]

/-- Positive row scaling by `c > 0` scales `minActivity` of row `k` by `c`. -/
theorem minActivity_rowScale [Fintype ι] {M M' : Matrix κ ι ℝ} {c : ℝ} (hc : 0 < c)
    {k : κ} (hrow : ∀ j, M' k j = c * M k j) (l u : ι → ℝ) :
    minActivity M' l u k = c * minActivity M l u k := by
  simp only [minActivity_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hrow j]
  rcases lt_trichotomy (M k j) 0 with hneg | hzero | hpos
  · have hneg' : c * M k j < 0 := mul_neg_of_pos_of_neg hc hneg
    simp only [not_lt_of_gt hneg', ↓reduceIte, hneg', not_lt_of_gt hneg, hneg]; ring
  · simp [hzero]
  · have hpos' : 0 < c * M k j := mul_pos hc hpos
    simp only [hpos', ↓reduceIte, hpos]; ring

/-- Positive row scaling by `c > 0` scales `upperActivitySlack` of row `k` by `c`. -/
theorem upperActivitySlack_rowScale [Fintype ι] {M M' : Matrix κ ι ℝ} {g g' : κ → ℝ}
    {c : ℝ} (hc : 0 < c) {k : κ} (hrow : ∀ j, M' k j = c * M k j) (hg : g' k = c * g k)
    (l u : ι → ℝ) :
    upperActivitySlack M' g' l u k = c * upperActivitySlack M g l u k := by
  rw [upperActivitySlack_apply, upperActivitySlack_apply, hg, minActivity_rowScale hc hrow l u]
  ring

/-- **Positive row-scaling invariance of unit slack consumption.** -/
theorem unitSlackConsumption_rowScale [Fintype ι] {M M' : Matrix κ ι ℝ} {g g' : κ → ℝ}
    {c : ℝ} (hc : 0 < c) {k : κ} (hrow : ∀ j, M' k j = c * M k j) (hg : g' k = c * g k)
    (l u : ι → ℝ) (i : ι) :
    unitSlackConsumption (M' k i) (upperActivitySlack M' g' l u k) =
      unitSlackConsumption (M k i) (upperActivitySlack M g l u k) := by
  rw [unitSlackConsumption_apply, unitSlackConsumption_apply, hrow i,
    upperActivitySlack_rowScale hc hrow hg l u, mul_div_mul_left _ _ hc.ne']

/-- **Positive row-scaling invariance of `impliedSlackScore`.** -/
theorem impliedSlackScore_rowScale [Fintype κ] [Fintype ι] {M M' : Matrix κ ι ℝ}
    {g g' c : κ → ℝ} (hc : ∀ k, 0 < c k) (hM : ∀ k j, M' k j = c k * M k j)
    (hg : ∀ k, g' k = c k * g k) (l u : ι → ℝ) (i : ι) :
    impliedSlackScore M' g' l u i = impliedSlackScore M g l u i :=
  Finset.sum_congr rfl fun k _ ↦ by rw [unitSlackConsumption_rowScale (hc k) (hM k) (hg k)]

section StableSort

private lemma impliedSlackCmp_trans [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (a b c : ι) :
    decide (impliedSlackScore M g l u b ≤ impliedSlackScore M g l u a) →
      decide (impliedSlackScore M g l u c ≤ impliedSlackScore M g l u b) →
      decide (impliedSlackScore M g l u c ≤ impliedSlackScore M g l u a) := by
  simp only [decide_eq_true_eq]; exact fun h1 h2 ↦ h2.trans h1

private lemma impliedSlackCmp_total [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (a b : ι) :
    decide (impliedSlackScore M g l u b ≤ impliedSlackScore M g l u a) ||
      decide (impliedSlackScore M g l u a ≤ impliedSlackScore M g l u b) := by
  simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _

private lemma pair_sublist_or_swap_of_mem {α : Type*} {a b : α} (hne : a ≠ b) :
    ∀ {xs : List α}, a ∈ xs → b ∈ xs → [a, b] <+ xs ∨ [b, a] <+ xs
  | [], ha, _ => by simp at ha
  | x :: xs, ha, hb => by
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact False.elim (hne rfl)
    · exact Or.inl (List.Sublist.cons_cons _ (List.singleton_sublist.mpr hb))
    · exact Or.inr (List.Sublist.cons_cons _ (List.singleton_sublist.mpr ha))
    · exact (pair_sublist_or_swap_of_mem hne ha hb).imp (·.cons x) (·.cons x)

private lemma not_pair_sublist_and_swap_of_nodup {α : Type*} {a b : α} (hne : a ≠ b) :
    ∀ {xs : List α}, xs.Nodup → [a, b] <+ xs → [b, a] <+ xs → False
  | [], _, hab, _ => by cases hab
  | _ :: _, hnd, hab, hba => by
    rw [List.nodup_cons] at hnd
    cases hab with
    | cons _ hab' => cases hba with
      | cons _ hba' => exact not_pair_sublist_and_swap_of_nodup hne hnd.2 hab' hba'
      | cons_cons _ _ => exact hnd.1 (hab'.subset (by simp))
    | cons_cons _ _ => cases hba with
      | cons _ hba' => exact hnd.1 (hba'.subset (by simp))
      | cons_cons _ _ => exact hne rfl

/-- Dynamic implied-slack `List.mergeSort` returns a permutation of `vars`. -/
theorem mergeSort_impliedSlackScore_perm [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (vars : List ι) :
    (vars.mergeSort (fun i j ↦
      decide (impliedSlackScore M g l u j ≤ impliedSlackScore M g l u i))).Perm vars :=
  List.mergeSort_perm vars _

/-- Dynamic implied-slack `List.mergeSort` orders elements by non-increasing
`impliedSlackScore`. -/
theorem mergeSort_impliedSlackScore_pairwise [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (vars : List ι) :
    (vars.mergeSort
      (fun i j ↦ decide (impliedSlackScore M g l u j ≤ impliedSlackScore M g l u i))).Pairwise
      (fun i j ↦ impliedSlackScore M g l u j ≤ impliedSlackScore M g l u i) :=
  (List.pairwise_mergeSort (impliedSlackCmp_trans M g l u) (impliedSlackCmp_total M g l u) vars).imp
    fun h ↦ decide_eq_true_eq.mp h

/-- **Stability on equal-score pairs.** If `[i, j] <+ vars` and `i`, `j` have equal
`impliedSlackScore`, then `[i, j] <+ mergeSort vars ...`. -/
theorem mergeSort_impliedSlackScore_stable_sublist [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) {vars : List ι} {i j : ι}
    (heq : impliedSlackScore M g l u i = impliedSlackScore M g l u j) (hsub : [i, j] <+ vars) :
    [i, j] <+ vars.mergeSort
      (fun a b ↦ decide (impliedSlackScore M g l u b ≤ impliedSlackScore M g l u a)) :=
  List.pair_sublist_mergeSort (impliedSlackCmp_trans M g l u) (impliedSlackCmp_total M g l u)
    (by rw [decide_eq_true_eq, heq]) hsub

/-- **Exact equal-score order preservation on a duplicate-free list.** -/
theorem mergeSort_impliedSlackScore_sublist_iff [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) {vars : List ι} (hnd : vars.Nodup) {i j : ι}
    (hne : i ≠ j) (heq : impliedSlackScore M g l u i = impliedSlackScore M g l u j) :
    [i, j] <+ vars.mergeSort
      (fun a b ↦ decide (impliedSlackScore M g l u b ≤ impliedSlackScore M g l u a)) ↔
      [i, j] <+ vars := by
  let sorted := vars.mergeSort
    (fun a b ↦ decide (impliedSlackScore M g l u b ≤ impliedSlackScore M g l u a))
  refine ⟨fun hsorted ↦ ?_, mergeSort_impliedSlackScore_stable_sublist M g l u heq⟩
  have hperm : sorted.Perm vars := mergeSort_impliedSlackScore_perm M g l u vars
  rcases pair_sublist_or_swap_of_mem hne (hperm.mem_iff.mp (hsorted.subset (by simp)))
      (hperm.mem_iff.mp (hsorted.subset (by simp))) with hij | hji
  exacts [hij, False.elim (not_pair_sublist_and_swap_of_nodup hne (hnd.perm hperm.symm) hsorted
    (mergeSort_impliedSlackScore_stable_sublist M g l u heq.symm hji))]

/-- **Initial-sort tie-breaking invariance.** Preserves relative `initialSortKey` order across
equal-`impliedSlackScore` elements of a pre-sorted list `vars`. -/
theorem mergeSort_impliedSlackScore_preserves_initialSortKey [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u z : ι → ℝ) {vars : List ι}
    (hinit : vars.Pairwise
      (fun a b ↦ toLex (initialSortKey l u z a) ≤ toLex (initialSortKey l u z b)))
    {i j : ι} (hi : i ∈ vars) (hj : j ∈ vars)
    (heq : impliedSlackScore M g l u i = impliedSlackScore M g l u j)
    (hlt : toLex (initialSortKey l u z i) < toLex (initialSortKey l u z j)) :
    [i, j] <+ vars.mergeSort
      (fun a b ↦ decide (impliedSlackScore M g l u b ≤ impliedSlackScore M g l u a)) := by
  have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
  refine mergeSort_impliedSlackScore_stable_sublist M g l u heq ?_
  rcases pair_sublist_or_swap_of_mem hne hi hj with hij | hji
  · exact hij
  · cases hinit.sublist hji with | cons hrel _ => exact absurd (hrel i (by simp)) (not_le_of_gt hlt)

end StableSort

/-- When `0 < M k i`, `upperActivitySlack / |M k i| = impliedUpperCand - l i`. -/
theorem upperActivitySlack_div_abs_eq_impliedUpperCand_sub [Fintype ι] (M : Matrix κ ι ℝ)
    (g : κ → ℝ) (l u : ι → ℝ) {k : κ} {i : ι} (hpos : 0 < M k i) :
    upperActivitySlack M g l u k / |M k i| = impliedUpperCand M g l u k i - l i := by
  rw [upperActivitySlack_apply, impliedUpperCand_apply, abs_of_pos hpos]
  field_simp [hpos.ne']; ring

/-- When `M k i < 0`, `upperActivitySlack / |M k i| = u i - impliedLowerCand`. -/
theorem upperActivitySlack_div_abs_eq_sub_impliedLowerCand [Fintype ι] (M : Matrix κ ι ℝ)
    (g : κ → ℝ) (l u : ι → ℝ) {k : κ} {i : ι} (hneg : M k i < 0) :
    upperActivitySlack M g l u k / |M k i| = u i - impliedLowerCand M g l u k i := by
  rw [upperActivitySlack_apply, impliedLowerCand_apply, abs_of_neg hneg]; field_simp [hneg.ne]; ring

section ProbingPriority

variable [Fintype κ] [Fintype ι]

/-- Extended-real minimum unit slack `min {upperActivitySlack M g l u k / |M k i| | M k i ≠ 0}`
across active rows (`⊤` when `i` has empty column support). -/
noncomputable def minActiveUnitSlack (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) : EReal :=
  (Finset.univ.filter (fun k ↦ M k i ≠ 0)).inf fun k ↦
    ((upperActivitySlack M g l u k / |M k i| : ℝ) : EReal)
/-- Definitional equality for `minActiveUnitSlack`. -/
lemma minActiveUnitSlack_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    minActiveUnitSlack M g l u = fun i ↦
      (Finset.univ.filter (fun k ↦ M k i ≠ 0)).inf fun k ↦
        ((upperActivitySlack M g l u k / |M k i| : ℝ) : EReal) := rfl
/-- Evaluation of `minActiveUnitSlack M g l u` at `i`. -/
@[simp, grind =]
lemma minActiveUnitSlack_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    minActiveUnitSlack M g l u i =
      (Finset.univ.filter (fun k ↦ M k i ≠ 0)).inf fun k ↦
        ((upperActivitySlack M g l u k / |M k i| : ℝ) : EReal) := rfl

/-- When column `i` has empty support (`∀ k, M k i = 0`), `minActiveUnitSlack` equals `⊤`. -/
theorem minActiveUnitSlack_eq_top_of_forall_eq_zero {M : Matrix κ ι ℝ} (g : κ → ℝ) (l u : ι → ℝ)
    {i : ι} (h : ∀ k, M k i = 0) : minActiveUnitSlack M g l u i = ⊤ := by
  simp [minActiveUnitSlack_apply, h]

/-- When column `i` has nonempty support, `minActiveUnitSlack` equals the coerced `Finset.inf'`. -/
theorem minActiveUnitSlack_eq_coe_inf' {M : Matrix κ ι ℝ} (g : κ → ℝ) (l u : ι → ℝ) {i : ι}
    (h : (Finset.univ.filter (fun k ↦ M k i ≠ 0)).Nonempty) :
    minActiveUnitSlack M g l u i =
      (((Finset.univ.filter (fun k ↦ M k i ≠ 0)).inf' h
        (fun k ↦ upperActivitySlack M g l u k / |M k i|) : ℝ) : EReal) := by
  rw [minActiveUnitSlack_apply, ← Finset.inf'_eq_inf h]
  exact (Finset.apply_inf'_eq_inf'_comp h Real.toEReal
    (fun x y ↦ EReal.coe_strictMono.monotone.map_inf x y)).symm

/-- When all activity slacks are nonnegative, `minActiveUnitSlack` is nonnegative. -/
theorem minActiveUnitSlack_nonneg {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ}
    (hslack : ∀ k, 0 ≤ upperActivitySlack M g l u k) (i : ι) :
    0 ≤ minActiveUnitSlack M g l u i := by
  rw [minActiveUnitSlack_apply, Finset.le_inf_iff]
  exact fun k _ ↦ EReal.coe_nonneg.mpr (div_nonneg (hslack k) (abs_nonneg _))

/-- Every active row `M k i ≠ 0` upper-bounds `minActiveUnitSlack` by
`((upperActivitySlack M g l u k / |M k i| : ℝ) : EReal)`. -/
theorem minActiveUnitSlack_le_of_ne_zero (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    {k : κ} {i : ι} (hk : M k i ≠ 0) :
    minActiveUnitSlack M g l u i ≤ ((upperActivitySlack M g l u k / |M k i| : ℝ) : EReal) :=
  Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- On an active row with `0 < upperActivitySlack M g l u k`, `minActiveUnitSlack` is at most
`((|unitSlackConsumption (M k i) (upperActivitySlack M g l u k)|⁻¹ : ℝ) : EReal)`. -/
theorem minActiveUnitSlack_le_inv_abs_unitSlackConsumption {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} {k : κ} {i : ι} (hk : M k i ≠ 0) (hs : 0 < upperActivitySlack M g l u k) :
    minActiveUnitSlack M g l u i ≤
      ((|unitSlackConsumption (M k i) (upperActivitySlack M g l u k)|⁻¹ : ℝ) : EReal) := by
  have heq : |unitSlackConsumption (M k i) (upperActivitySlack M g l u k)|⁻¹ =
      upperActivitySlack M g l u k / |M k i| := by
    rw [unitSlackConsumption_apply, abs_div, abs_of_pos hs, inv_div]
  exact heq ▸ minActiveUnitSlack_le_of_ne_zero M g l u hk

/-- Three-criteria probing-cache priority key gating `flipViolatedCount` and `flipMaxViolation` on
`HasNegatedSigns M i`, with tie-breaker `minActiveUnitSlack M g l u i`. -/
noncomputable def probingPriorityKey (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (i : ι) : ℕ × ℝ × EReal :=
  let _ := Classical.propDecidable
  (if HasNegatedSigns M i then flipViolatedCount M g l u i else 0,
    if HasNegatedSigns M i then flipMaxViolation M g l u i else 0, minActiveUnitSlack M g l u i)
/-- Definitional equality for `probingPriorityKey`. -/
lemma probingPriorityKey_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) :
    probingPriorityKey M g l u = fun i ↦
      let _ := Classical.propDecidable
      (if HasNegatedSigns M i then flipViolatedCount M g l u i else 0,
        if HasNegatedSigns M i then flipMaxViolation M g l u i else 0,
        minActiveUnitSlack M g l u i) := rfl
/-- Evaluation of `probingPriorityKey M g l u` at `i`. -/
@[simp, grind =]
lemma probingPriorityKey_apply (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    probingPriorityKey M g l u i =
      let _ := Classical.propDecidable
      (if HasNegatedSigns M i then flipViolatedCount M g l u i else 0,
        if HasNegatedSigns M i then flipMaxViolation M g l u i else 0,
        minActiveUnitSlack M g l u i) := rfl

/-- Lexicographic probing priority: `i` has priority `≥ j` iff `i` has more gated flipped
violations, or ties with larger gated `flipMaxViolation`, or ties on both with smaller
`minActiveUnitSlack`. -/
def probingHigherPriority (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i j : ι) : Prop :=
  let ki := probingPriorityKey M g l u i; let kj := probingPriorityKey M g l u j
  kj.1 < ki.1 ∨ (kj.1 = ki.1 ∧ (kj.2.1 < ki.2.1 ∨ (kj.2.1 = ki.2.1 ∧ ki.2.2 ≤ kj.2.2)))
/-- Definitional equality for `probingHigherPriority`. -/
lemma probingHigherPriority_def (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i j : ι) :
    probingHigherPriority M g l u i j =
      (let ki := probingPriorityKey M g l u i; let kj := probingPriorityKey M g l u j
      kj.1 < ki.1 ∨ (kj.1 = ki.1 ∧ (kj.2.1 < ki.2.1 ∨ (kj.2.1 = ki.2.1 ∧ ki.2.2 ≤ kj.2.2)))) := rfl
/-- Unfolding characterization of `probingHigherPriority`. -/
@[simp, grind =]
lemma probingHigherPriority_iff {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ} {i j : ι} :
    probingHigherPriority M g l u i j ↔
      let ki := probingPriorityKey M g l u i; let kj := probingPriorityKey M g l u j
      kj.1 < ki.1 ∨ (kj.1 = ki.1 ∧ (kj.2.1 < ki.2.1 ∨ (kj.2.1 = ki.2.1 ∧ ki.2.2 ≤ kj.2.2))) :=
  Iff.rfl

/-- Equivalence between `probingHigherPriority` and `Lex` order on `probingPriorityKey` with
`OrderDual` on `minActiveUnitSlack`. -/
theorem probingHigherPriority_iff_toLex (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i j : ι) :
    probingHigherPriority M g l u i j ↔
      let ki := probingPriorityKey M g l u i; let kj := probingPriorityKey M g l u j
      toLex (kj.1, toLex (kj.2.1, OrderDual.toDual kj.2.2)) ≤
        toLex (ki.1, toLex (ki.2.1, OrderDual.toDual ki.2.2)) := by
  simp only [probingHigherPriority_iff, Prod.Lex.toLex_le_toLex, OrderDual.toDual_le_toDual]

/-- Reflexivity of `probingHigherPriority`. -/
theorem probingHigherPriority_refl (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i : ι) :
    probingHigherPriority M g l u i i := (probingHigherPriority_iff_toLex M g l u i i).mpr le_rfl

/-- Transitivity of `probingHigherPriority`. -/
theorem probingHigherPriority_trans {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ} {i j k : ι}
    (hij : probingHigherPriority M g l u i j) (hjk : probingHigherPriority M g l u j k) :
    probingHigherPriority M g l u i k :=
  (probingHigherPriority_iff_toLex M g l u i k).mpr
    (((probingHigherPriority_iff_toLex M g l u j k).mp hjk).trans
      ((probingHigherPriority_iff_toLex M g l u i j).mp hij))

/-- Totality of `probingHigherPriority`. -/
theorem probingHigherPriority_total (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ) (i j : ι) :
    probingHigherPriority M g l u i j ∨ probingHigherPriority M g l u j i := by
  let key (s : ι) := toLex ((probingPriorityKey M g l u s).1,
    toLex ((probingPriorityKey M g l u s).2.1, OrderDual.toDual (probingPriorityKey M g l u s).2.2))
  simpa only [probingHigherPriority_iff_toLex] using le_total (key j) (key i)

/-- A variable `i` with `HasNegatedSigns M i` and `0 < flipMaxViolation M g l u i` strictly
outranks any `j` with `¬ HasNegatedSigns M j` or `flipMaxViolation M g l u j = 0`. -/
theorem probingHigherPriority_of_pos_flipMaxViolation {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} {i j : ι} (hi_neg : HasNegatedSigns M i) (hi : 0 < flipMaxViolation M g l u i)
    (hj : ¬ HasNegatedSigns M j ∨ flipMaxViolation M g l u j = 0) :
    probingHigherPriority M g l u i j ∧ ¬ probingHigherPriority M g l u j i := by
  have hci : 0 < (probingPriorityKey M g l u i).1 := by
    simp only [probingPriorityKey_apply, hi_neg, ↓reduceIte]
    exact (flipMaxViolation_pos_iff M g l u i).mp hi
  have hcj : (probingPriorityKey M g l u j).1 = 0 := by
    rcases hj with hj_neg | hj0
    · simp only [probingPriorityKey_apply, hj_neg, ↓reduceIte]
    · simp only [probingPriorityKey_apply, (flipViolatedCount_eq_zero_iff M g l u j).mpr
        ((flipMaxViolation_eq_zero_iff M g l u j).mp hj0), ite_self]
  rw [probingHigherPriority_def, probingHigherPriority_def]
  refine ⟨Or.inl (hcj ▸ hci), ?_⟩
  rintro (h | ⟨h, _⟩); exacts [Nat.not_lt_zero _ (hcj ▸ h), hci.ne' (h.trans hcj)]

/-- Any variable `i` with nonempty column support (`∃ k, M k i ≠ 0`) strictly outranks an unused
zero-column variable `j` (`∀ k, M k j = 0`). -/
theorem probingHigherPriority_of_ne_zero_of_forall_eq_zero {M : Matrix κ ι ℝ} {g : κ → ℝ}
    {l u : ι → ℝ} {i j : ι} (hi : ∃ k, M k i ≠ 0) (hj : ∀ k, M k j = 0) :
    probingHigherPriority M g l u i j ∧ ¬ probingHigherPriority M g l u j i := by
  obtain ⟨k₀, hk₀⟩ := hi
  have hj_neg : ¬ HasNegatedSigns M j := fun ⟨⟨k, hk⟩, _⟩ ↦ by simp [hj k] at hk
  have hkj : probingPriorityKey M g l u j = (0, 0, ⊤) := by
    simp only [probingPriorityKey_apply, hj_neg, ↓reduceIte,
      minActiveUnitSlack_eq_top_of_forall_eq_zero g l u hj]
  have hsl : (probingPriorityKey M g l u i).2.2 < ⊤ :=
    (minActiveUnitSlack_le_of_ne_zero M g l u hk₀).trans_lt (EReal.coe_lt_top _)
  have h2_nonneg : 0 ≤ (probingPriorityKey M g l u i).2.1 := by
    simp only [probingPriorityKey_apply]
    split_ifs <;> [exact flipMaxViolation_nonneg M g l u i; exact le_rfl]
  rw [probingHigherPriority_iff_toLex, probingHigherPriority_iff_toLex, ← lt_iff_le_not_ge]
  simp only [hkj, Prod.Lex.toLex_lt_toLex]
  rcases eq_or_lt_of_le (Nat.zero_le (probingPriorityKey M g l u i).1) with h1 | h1
  · refine Or.inr ⟨h1, ?_⟩
    rcases eq_or_lt_of_le h2_nonneg with h2 | h2
    exacts [Or.inr ⟨h2, OrderDual.toDual_lt_toDual.mpr hsl⟩, Or.inl h2]
  · exact Or.inl h1

end ProbingPriority

end ImpliedSlack

/-! ### 3. Single-variable bound-shift repair and ground-truth propagation separation -/

section RepairProcedure

variable {κ ι : Type*}

/-- Bound shift `(g k - minActivity M l u k) / M k i` restoring row `k`'s `minActivity` to
`g k` when `M k i ≠ 0`. -/
noncomputable def repairBoundShift [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (k : κ) (i : ι) : ℝ := (g k - minActivity M l u k) / M k i
/-- Definitional equality for `repairBoundShift`. -/
lemma repairBoundShift_def [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (k : κ) (i : ι) : repairBoundShift M g l u k i = (g k - minActivity M l u k) / M k i := rfl
/-- Evaluation of `repairBoundShift`. -/
@[simp, grind =]
lemma repairBoundShift_apply [Fintype ι] (M : Matrix κ ι ℝ) (g : κ → ℝ) (l u : ι → ℝ)
    (k : κ) (i : ι) : repairBoundShift M g l u k i = (g k - minActivity M l u k) / M k i := rfl

/-- Apply repair shift `δ` to coordinate `i` for constraint `k`: shifts `l i` when `0 < M k i`,
`u i` when `M k i < 0`, and leaves `(l, u)` unchanged when `M k i = 0`. -/
noncomputable def applyRepairShift (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) (i : ι)
    (δ : ℝ) : (ι → ℝ) × (ι → ℝ) :=
  if 0 < M k i then (coordUpdate l i (l i + δ), u)
  else if M k i < 0 then (l, coordUpdate u i (u i + δ)) else (l, u)
/-- Definitional equality for `applyRepairShift`. -/
lemma applyRepairShift_def (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) (i : ι) (δ : ℝ) :
    applyRepairShift M l u k i δ =
      if 0 < M k i then (coordUpdate l i (l i + δ), u)
      else if M k i < 0 then (l, coordUpdate u i (u i + δ)) else (l, u) := rfl
/-- Unfolding evaluation of `applyRepairShift`. -/
@[simp, grind =]
lemma applyRepairShift_apply (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) (i : ι) (δ : ℝ) :
    applyRepairShift M l u k i δ =
      if 0 < M k i then (coordUpdate l i (l i + δ), u)
      else if M k i < 0 then (l, coordUpdate u i (u i + δ)) else (l, u) := rfl

section RepairLemmas

variable [Fintype ι]

/-- When `0 < M k i`, `applyRepairShift M l u k i δ` changes row `k`'s `minActivity` by
`M k i * δ`. -/
theorem minActivity_applyRepairShift_of_pos (M : Matrix κ ι ℝ) (l u : ι → ℝ) {k : κ} {i : ι}
    (hpos : 0 < M k i) (δ : ℝ) :
    minActivity M (applyRepairShift M l u k i δ).1 (applyRepairShift M l u k i δ).2 k =
      minActivity M l u k + M k i * δ := by
  classical
  simp only [applyRepairShift_apply, hpos, ↓reduceIte]
  have hsingle : (∑ j : ι, if j = i then M k i * δ else 0) = M k i * δ := by simp
  rw [minActivity_apply, minActivity_apply, ← hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [coordUpdate_same, hpos, ↓reduceIte]; ring
  · simp [hj]

/-- When `0 < M k i`, the repaired box is activity-feasible on row `k` iff
`δ ≤ repairBoundShift M g l u k i`. -/
theorem minActivity_applyRepairShift_le_iff_of_pos (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (l u : ι → ℝ) {k : κ} {i : ι} (hpos : 0 < M k i) (δ : ℝ) :
    minActivity M (applyRepairShift M l u k i δ).1 (applyRepairShift M l u k i δ).2 k ≤ g k ↔
      δ ≤ repairBoundShift M g l u k i := by
  rw [minActivity_applyRepairShift_of_pos M l u hpos, repairBoundShift_apply, le_div_iff₀ hpos,
    mul_comm]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At `δ = repairBoundShift M g l u k i` with `0 < M k i`, row `k` attains `minActivity = g k`. -/
theorem minActivity_applyRepairShift_repairBoundShift_of_pos (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (l u : ι → ℝ) {k : κ} {i : ι} (hpos : 0 < M k i) :
    let δ := repairBoundShift M g l u k i
    minActivity M (applyRepairShift M l u k i δ).1 (applyRepairShift M l u k i δ).2 k = g k := by
  dsimp only; rw [minActivity_applyRepairShift_of_pos M l u hpos, repairBoundShift_apply,
    mul_div_cancel₀ _ hpos.ne']; ring

/-- When `M k i < 0`, `applyRepairShift M l u k i δ` changes row `k`'s `minActivity` by
`M k i * δ`. -/
theorem minActivity_applyRepairShift_of_neg (M : Matrix κ ι ℝ) (l u : ι → ℝ) {k : κ} {i : ι}
    (hneg : M k i < 0) (δ : ℝ) :
    minActivity M (applyRepairShift M l u k i δ).1 (applyRepairShift M l u k i δ).2 k =
      minActivity M l u k + M k i * δ := by
  classical
  simp only [applyRepairShift_apply, not_lt_of_gt hneg, ↓reduceIte, hneg]
  have hsingle : (∑ j : ι, if j = i then M k i * δ else 0) = M k i * δ := by simp
  rw [minActivity_apply, minActivity_apply, ← hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [coordUpdate_same, not_lt_of_gt hneg, ↓reduceIte, hneg]; ring
  · simp [hj]

/-- When `M k i < 0`, the repaired box is activity-feasible on row `k` iff
`repairBoundShift M g l u k i ≤ δ`. -/
theorem minActivity_applyRepairShift_le_iff_of_neg (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (l u : ι → ℝ) {k : κ} {i : ι} (hneg : M k i < 0) (δ : ℝ) :
    minActivity M (applyRepairShift M l u k i δ).1 (applyRepairShift M l u k i δ).2 k ≤ g k ↔
      repairBoundShift M g l u k i ≤ δ := by
  rw [minActivity_applyRepairShift_of_neg M l u hneg, repairBoundShift_apply,
    div_le_iff_of_neg hneg, mul_comm]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At `δ = repairBoundShift M g l u k i` with `M k i < 0`, row `k` attains `minActivity = g k`. -/
theorem minActivity_applyRepairShift_repairBoundShift_of_neg (M : Matrix κ ι ℝ) (g : κ → ℝ)
    (l u : ι → ℝ) {k : κ} {i : ι} (hneg : M k i < 0) :
    let δ := repairBoundShift M g l u k i
    minActivity M (applyRepairShift M l u k i δ).1 (applyRepairShift M l u k i δ).2 k = g k := by
  dsimp only; rw [minActivity_applyRepairShift_of_neg M l u hneg, repairBoundShift_apply,
    mul_div_cancel₀ _ hneg.ne]; ring

end RepairLemmas

/-- **Post-repair bound-propagation infeasibility witness.** Even after `applyRepairShift` turns an
activity-violated box `(l₀, u₀)` into `l ≤ u` with `∀ k, minActivity M l u k ≤ g k`, one round of
Savelsbergh propagation can still produce `tightenUpper M g l u i < tightenLower M g l u i`. -/
theorem exists_repaired_activity_feasible_but_boundProp_infeasible :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (l₀ u₀ : Fin 2 → ℝ) (k₀ i₀ : Fin 2),
      l₀ ≤ u₀ ∧ g k₀ < minActivity M l₀ u₀ k₀ ∧
      let lu := applyRepairShift M l₀ u₀ k₀ i₀ (repairBoundShift M g l₀ u₀ k₀ i₀)
      lu.1 ≤ lu.2 ∧ (∀ k, minActivity M lu.1 lu.2 k ≤ g k) ∧
        ∃ i, tightenUpper M g lu.1 lu.2 i < tightenLower M g lu.1 lu.2 i := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![-1, 1]]
  let g : Fin 2 → ℝ := ![1, -1]; let l₀ : Fin 2 → ℝ := ![1, 0]; let u₀ : Fin 2 → ℝ := ![2, 2]
  refine ⟨M, g, l₀, u₀, 0, 0, fun j ↦ by fin_cases j <;> norm_num [l₀, u₀], ?_, ?_⟩
  · simp only [minActivity_apply, Fin.sum_univ_two, M, g, l₀, u₀, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · dsimp only
    have hshift : repairBoundShift M g l₀ u₀ 0 0 = -1 / 2 := by
      simp only [repairBoundShift_apply, minActivity_apply, Fin.sum_univ_two, M, g, l₀, u₀,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hpos : 0 < M 0 0 := by norm_num [M]
    have hlu : applyRepairShift M l₀ u₀ 0 0 (repairBoundShift M g l₀ u₀ 0 0) =
        (![1 / 2, 0], u₀) := by
      rw [hshift, applyRepairShift_apply]; simp only [hpos, ↓reduceIte]
      ext j <;> [fin_cases j <;> norm_num [l₀]; rfl]
    rw [hlu]; refine ⟨fun j ↦ by fin_cases j <;> norm_num [u₀], fun k ↦ ?_, 0, ?_⟩
    · fin_cases k <;> simp only [minActivity_apply, Fin.sum_univ_two, M, g, u₀, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · have hmin0 : minActivity M ![1 / 2, 0] u₀ 0 = 1 := by
        simp only [minActivity_apply, Fin.sum_univ_two, M, u₀, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      have hmin1 : minActivity M ![1 / 2, 0] u₀ 1 = -2 := by
        simp only [minActivity_apply, Fin.sum_univ_two, M, u₀, Matrix.of_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      have hup := (tightenUpper_le_impliedUpperCand M g ![1 / 2, 0] u₀ (k := 0) hpos).trans
        (by rw [impliedUpperCand_apply, hmin0]; norm_num [M, g] : _ ≤ (1 / 2 : ℝ))
      have hlo : 1 ≤ tightenLower M g ![1 / 2, 0] u₀ 0 :=
        le_trans (by rw [impliedLowerCand_apply, hmin1]; norm_num [M, g, u₀])
          (impliedLowerCand_le_tightenLower M g ![1 / 2, 0] u₀ (k := 1) (by norm_num [M]))
      linarith

/-- Lower bound vector fixing `i ∈ F` to `val i` and keeping `i ∉ F` at `l₀ i`. -/
noncomputable def fixedBoxLower (l₀ : ι → ℝ) (F : Set ι) (val : ι → ℝ) (i : ι) : ℝ := by
  classical exact if i ∈ F then val i else l₀ i
/-- Definitional equality for `fixedBoxLower`. -/
lemma fixedBoxLower_def (l₀ : ι → ℝ) (F : Set ι) (val : ι → ℝ) :
    fixedBoxLower l₀ F val =
      fun i ↦ let _ := Classical.propDecidable; if i ∈ F then val i else l₀ i := rfl
/-- Evaluation of `fixedBoxLower l₀ F val` at `i`. -/
@[simp, grind =]
lemma fixedBoxLower_apply (l₀ : ι → ℝ) (F : Set ι) (val : ι → ℝ) (i : ι) :
    fixedBoxLower l₀ F val i =
      let _ := Classical.propDecidable; if i ∈ F then val i else l₀ i := rfl

/-- Upper bound vector fixing `i ∈ F` to `val i` and keeping `i ∉ F` at `u₀ i`. -/
noncomputable def fixedBoxUpper (u₀ : ι → ℝ) (F : Set ι) (val : ι → ℝ) (i : ι) : ℝ := by
  classical exact if i ∈ F then val i else u₀ i
/-- Definitional equality for `fixedBoxUpper`. -/
lemma fixedBoxUpper_def (u₀ : ι → ℝ) (F : Set ι) (val : ι → ℝ) :
    fixedBoxUpper u₀ F val =
      fun i ↦ let _ := Classical.propDecidable; if i ∈ F then val i else u₀ i := rfl
/-- Evaluation of `fixedBoxUpper u₀ F val` at `i`. -/
@[simp, grind =]
lemma fixedBoxUpper_apply (u₀ : ι → ℝ) (F : Set ι) (val : ι → ℝ) (i : ι) :
    fixedBoxUpper u₀ F val i =
      let _ := Classical.propDecidable; if i ∈ F then val i else u₀ i := rfl

/-- Membership in `Set.Icc (fixedBoxLower l₀ F val) (fixedBoxUpper u₀ F val)`. -/
theorem mem_Icc_fixedBox_iff {l₀ u₀ : ι → ℝ} {F : Set ι} {val z : ι → ℝ} :
    z ∈ Set.Icc (fixedBoxLower l₀ F val) (fixedBoxUpper u₀ F val) ↔
      (∀ i ∈ F, z i = val i) ∧ ∀ i ∉ F, l₀ i ≤ z i ∧ z i ≤ u₀ i := by
  classical
  simp only [Set.mem_Icc, Pi.le_def, fixedBoxLower_apply, fixedBoxUpper_apply]
  refine ⟨fun ⟨hl, hu⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hF, hN⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hli := hl i; have hui := hu i; simp only [hi, ↓reduceIte] at hli hui; linarith
  · have hli := hl i; have hui := hu i; simp only [hi, ↓reduceIte] at hli hui; exact ⟨hli, hui⟩
  · by_cases hi : i ∈ F <;> simp [hi, hF, hN]
  · by_cases hi : i ∈ F <;> simp [hi, hF, hN]

/-- **Ground-truth propagation soundness.** Every `z ∈ Set.Icc l₀ u₀` with `M *ᵥ z ≤ g` and
`∀ i ∈ F, z i = val i` lies in `(boundPropStep M g)^[t] (fixedBoxLower ..., fixedBoxUpper ...)`.
-/
theorem mem_Icc_iterate_boundPropStep_fixedBox [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) {l₀ u₀ : ι → ℝ} {F : Set ι} {val z : ι → ℝ}
    (hz : z ∈ Set.Icc l₀ u₀) (hMz : M *ᵥ z ≤ g) (hfix : ∀ i ∈ F, z i = val i) (t : ℕ) :
    z ∈ Set.Icc
      ((boundPropStep M g)^[t] (fixedBoxLower l₀ F val, fixedBoxUpper u₀ F val)).1
      ((boundPropStep M g)^[t] (fixedBoxLower l₀ F val, fixedBoxUpper u₀ F val)).2 := by
  have hmem : z ∈ {w ∈ Set.Icc (fixedBoxLower l₀ F val) (fixedBoxUpper u₀ F val) | M *ᵥ w ≤ g} :=
    ⟨mem_Icc_fixedBox_iff.mpr ⟨hfix, fun i _ ↦ ⟨hz.1 i, hz.2 i⟩⟩, hMz⟩
  rw [← feasibleSet_iterate_boundPropStep M g (fixedBoxLower l₀ F val) (fixedBoxUpper u₀ F val) t]
    at hmem; exact hmem.1

/-- **Mixed-integer ground-truth propagation soundness.** -/
theorem mem_Icc_iterate_intBoundPropStep_fixedBox [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) {l₀ u₀ : ι → ℝ} {F : Set ι} {val z : ι → ℝ}
    (hzI : z ∈ mixedIntPoints I) (hz : z ∈ Set.Icc l₀ u₀) (hMz : M *ᵥ z ≤ g)
    (hfix : ∀ i ∈ F, z i = val i) (t : ℕ) :
    z ∈ Set.Icc
      ((intBoundPropStep M g I)^[t] (fixedBoxLower l₀ F val, fixedBoxUpper u₀ F val)).1
      ((intBoundPropStep M g I)^[t] (fixedBoxLower l₀ F val, fixedBoxUpper u₀ F val)).2 := by
  have hmem : z ∈ {w ∈ mixedIntPoints I ∩ Set.Icc (fixedBoxLower l₀ F val)
      (fixedBoxUpper u₀ F val) | M *ᵥ w ≤ g} :=
    ⟨⟨hzI, mem_Icc_fixedBox_iff.mpr ⟨hfix, fun i _ ↦ ⟨hz.1 i, hz.2 i⟩⟩⟩, hMz⟩
  rw [← feasibleSet_iterate_intBoundPropStep M g I
    (fixedBoxLower l₀ F val) (fixedBoxUpper u₀ F val) t] at hmem; exact hmem.1.2

private lemma repairSeparation_core :
    let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]; let g : Fin 1 → ℝ := ![2]
    let l₀ : Fin 2 → ℝ := ![0, 0]; let u₀ : Fin 2 → ℝ := ![2, 2]
    let l' : Fin 2 → ℝ := ![1, 1]; let u' : Fin 2 → ℝ := ![1, 2]
    l₀ ≤ u₀ ∧ l₀ ≤ l' ∧ l' ≤ u' ∧ u' ≤ u₀ ∧
      (∀ i ∈ ({0} : Set (Fin 2)), l' i = (![1, 0] : Fin 2 → ℝ) i ∧ u' i = ![1, 0] i) ∧
      (∀ k, minActivity M l' u' k ≤ g k) ∧
      (∃ lw uw k₀ i₀, l₀ ≤ lw ∧ lw ≤ uw ∧ uw ≤ u₀ ∧ g k₀ < minActivity M lw uw k₀ ∧
        (l', u') = applyRepairShift M lw uw k₀ i₀ (repairBoundShift M g lw uw k₀ i₀)) := by
  dsimp only; let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]; let g : Fin 1 → ℝ := ![2]
  have hshift : repairBoundShift M g ![1, 2] ![1, 2] 0 1 = -1 := by
    simp only [repairBoundShift_apply, minActivity_apply, Fin.sum_univ_two, M, g,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hrep : applyRepairShift M ![1, 2] ![1, 2] 0 1
      (repairBoundShift M g ![1, 2] ![1, 2] 0 1) = (![1, 1], ![1, 2]) := by
    rw [hshift, applyRepairShift_apply]
    simp only [show (0 : ℝ) < M 0 1 by norm_num [M], ↓reduceIte]
    ext j <;> [fin_cases j <;> norm_num; rfl]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i hi ↦ by rw [Set.mem_singleton_iff] at hi; subst hi; norm_num, fun k ↦ ?_,
    ![1, 2], ![1, 2], 0, 1, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num, ?_, hrep.symm⟩
  · fin_cases k; simp only [minActivity_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [minActivity_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- **Ad-hoc repaired unfixed bounds can be too tight.** An ad-hoc repaired sub-box
`(l', u') ⊆ [l₀, u₀]` agreeing with `val` on `F` can exclude a feasible completion of `val|_F`. -/
theorem exists_modifiedUnfixed_too_tight :
    ∃ (M : Matrix (Fin 1) (Fin 2) ℝ) (g : Fin 1 → ℝ) (l₀ u₀ : Fin 2 → ℝ) (F : Set (Fin 2))
      (val l' u' z : Fin 2 → ℝ),
      l₀ ≤ u₀ ∧ l₀ ≤ l' ∧ l' ≤ u' ∧ u' ≤ u₀ ∧
      (∀ i ∈ F, l' i = val i ∧ u' i = val i) ∧ (∀ k, minActivity M l' u' k ≤ g k) ∧
      (∃ lw uw k₀ i₀, l₀ ≤ lw ∧ lw ≤ uw ∧ uw ≤ u₀ ∧ g k₀ < minActivity M lw uw k₀ ∧
        (l', u') = applyRepairShift M lw uw k₀ i₀ (repairBoundShift M g lw uw k₀ i₀)) ∧
      z ∈ Set.Icc l₀ u₀ ∧ M *ᵥ z ≤ g ∧ (∀ i ∈ F, z i = val i) ∧ z ∉ Set.Icc l' u' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := repairSeparation_core
  refine ⟨Matrix.of ![![1, 1]], ![2], ![0, 0], ![2, 2], {0}, ![1, 0], ![1, 1], ![1, 2], ![1, 0],
    h0, h1, h2, h3, h4, h5, h6,
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
    fun k ↦ by fin_cases k; simp [Matrix.mulVec, dotProduct], fun _ _ ↦ rfl,
    fun hz ↦ by have := hz.1 1; norm_num at this⟩

/-- **Ad-hoc repaired unfixed bounds can be too relaxed.** An ad-hoc repaired sub-box
`(l', u') ⊆ [l₀, u₀]` agreeing with `val` on `F` can admit points outside ground-truth propagation
`boundPropStep M g (fixedBoxLower l₀ F val, fixedBoxUpper u₀ F val)`. -/
theorem exists_modifiedUnfixed_too_relaxed :
    ∃ (M : Matrix (Fin 1) (Fin 2) ℝ) (g : Fin 1 → ℝ) (l₀ u₀ : Fin 2 → ℝ) (F : Set (Fin 2))
      (val l' u' z : Fin 2 → ℝ),
      l₀ ≤ u₀ ∧ l₀ ≤ l' ∧ l' ≤ u' ∧ u' ≤ u₀ ∧
      (∀ i ∈ F, l' i = val i ∧ u' i = val i) ∧ (∀ k, minActivity M l' u' k ≤ g k) ∧
      (∃ lw uw k₀ i₀, l₀ ≤ lw ∧ lw ≤ uw ∧ uw ≤ u₀ ∧ g k₀ < minActivity M lw uw k₀ ∧
        (l', u') = applyRepairShift M lw uw k₀ i₀ (repairBoundShift M g lw uw k₀ i₀)) ∧
      z ∈ Set.Icc l' u' ∧
      z ∉ Set.Icc
        (boundPropStep M g (fixedBoxLower l₀ F val, fixedBoxUpper u₀ F val)).1
        (boundPropStep M g (fixedBoxLower l₀ F val, fixedBoxUpper u₀ F val)).2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := repairSeparation_core
  refine ⟨Matrix.of ![![1, 1]], ![2], ![0, 0], ![2, 2], {0}, ![1, 0], ![1, 1], ![1, 2], ![1, 2],
    h0, h1, h2, h3, h4, h5, h6,
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩, fun hz ↦ ?_⟩
  rw [boundPropStep_apply] at hz
  have hup := (hz.2 1).trans (tightenUpper_le_impliedUpperCand (Matrix.of ![![1, 1]]) ![2]
    (fixedBoxLower ![0, 0] {0} ![1, 0]) (fixedBoxUpper ![2, 2] {0} ![1, 0]) (k := 0) (by norm_num))
  have hmin0 : minActivity (Matrix.of ![![1, 1]])
      (fixedBoxLower ![0, 0] {0} ![1, 0]) (fixedBoxUpper ![2, 2] {0} ![1, 0]) 0 = 1 := by
    simp only [minActivity_apply, Fin.sum_univ_two, fixedBoxLower_apply, fixedBoxUpper_apply,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hlo1 : fixedBoxLower ![0, 0] {0} ![1, 0] 1 = 0 := by simp [fixedBoxLower_apply]
  rw [impliedUpperCand_apply, hmin0, hlo1] at hup; norm_num at hup

end RepairProcedure

/-! ### 4. Bulk sizing, parallel two-probe selection, and Algorithm 1 soundness -/

section BulkRoundingAlgorithm

variable {κ ι : Type*}

/-- Bulk size schedule for `PROPAGATION-ROUND`: `0` when `remaining = 0`, `1` in recovery mode or
when `remaining ≤ 36`, and `max 1 (scale * Nat.sqrt remaining)` otherwise. -/
def roundingBulkSize (recoveryMode : Bool) (scale remaining : ℕ) : ℕ :=
  if remaining = 0 then 0 else if recoveryMode ∨ remaining ≤ 36 then 1
  else max 1 (scale * Nat.sqrt remaining)
/-- Definitional equality for `roundingBulkSize`. -/
lemma roundingBulkSize_def (recoveryMode : Bool) (scale remaining : ℕ) :
    roundingBulkSize recoveryMode scale remaining =
      if remaining = 0 then 0 else if recoveryMode ∨ remaining ≤ 36 then 1
      else max 1 (scale * Nat.sqrt remaining) := rfl
/-- Evaluation of `roundingBulkSize`. -/
@[simp, grind =]
lemma roundingBulkSize_apply (recoveryMode : Bool) (scale remaining : ℕ) :
    roundingBulkSize recoveryMode scale remaining =
      if remaining = 0 then 0 else if recoveryMode ∨ remaining ≤ 36 then 1
      else max 1 (scale * Nat.sqrt remaining) := rfl

/-- When `remaining = 0`, `roundingBulkSize` returns `0`. -/
lemma roundingBulkSize_zero (recoveryMode : Bool) (scale : ℕ) :
    roundingBulkSize recoveryMode scale 0 = 0 := by simp

/-- Whenever `0 < remaining`, `1 ≤ roundingBulkSize recoveryMode scale remaining`. -/
theorem one_le_roundingBulkSize {recoveryMode : Bool} {scale remaining : ℕ}
    (hrem : 0 < remaining) : 1 ≤ roundingBulkSize recoveryMode scale remaining := by
  rw [roundingBulkSize_apply]; simp only [hrem.ne', ↓reduceIte]
  split_ifs <;> [exact le_rfl; exact le_max_left 1 _]

/-- In recovery mode, `roundingBulkSize true scale remaining ≤ 1`. -/
theorem roundingBulkSize_true_le_one (scale remaining : ℕ) :
    roundingBulkSize true scale remaining ≤ 1 := by
  rw [roundingBulkSize_apply]; split_ifs with h1 h2
  exacts [Nat.zero_le 1, le_rfl, False.elim (h2 (Or.inl rfl))]

/-- When `remaining ≤ 36`, `roundingBulkSize recoveryMode scale remaining ≤ 1`. -/
theorem roundingBulkSize_le_one_of_le_36 {recoveryMode : Bool} {scale remaining : ℕ}
    (h36 : remaining ≤ 36) : roundingBulkSize recoveryMode scale remaining ≤ 1 := by
  rw [roundingBulkSize_apply]; split_ifs with h1 h2
  exacts [Nat.zero_le 1, le_rfl, False.elim (h2 (Or.inr h36))]

/-- When `1 ≤ remaining ≤ 36`, `roundingBulkSize` equals `1`. -/
theorem roundingBulkSize_eq_one_of_pos_of_le_36 {recoveryMode : Bool} {scale remaining : ℕ}
    (hpos : 0 < remaining) (h36 : remaining ≤ 36) :
    roundingBulkSize recoveryMode scale remaining = 1 :=
  le_antisymm (roundingBulkSize_le_one_of_le_36 h36) (one_le_roundingBulkSize hpos)

/-- Count of coordinates with inverted bounds (`u i < l i`). -/
noncomputable def infeasBoundCount [Fintype ι] (l u : ι → ℝ) : ℕ :=
  (Finset.univ.filter (fun i ↦ u i < l i)).card
/-- Definitional equality for `infeasBoundCount`. -/
lemma infeasBoundCount_def [Fintype ι] (l u : ι → ℝ) :
    infeasBoundCount l u = (Finset.univ.filter (fun i ↦ u i < l i)).card := rfl
/-- Evaluation of `infeasBoundCount`. -/
@[simp, grind =]
lemma infeasBoundCount_apply [Fintype ι] (l u : ι → ℝ) :
    infeasBoundCount l u = (Finset.univ.filter (fun i ↦ u i < l i)).card := rfl

/-- `infeasBoundCount l u = 0 ↔ l ≤ u`. -/
theorem infeasBoundCount_eq_zero_iff [Fintype ι] {l u : ι → ℝ} :
    infeasBoundCount l u = 0 ↔ l ≤ u := by
  rw [infeasBoundCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp [Pi.le_def]

/-- `0 < infeasBoundCount l u ↔ ∃ i, u i < l i`. -/
theorem infeasBoundCount_pos_iff [Fintype ι] {l u : ι → ℝ} :
    0 < infeasBoundCount l u ↔ ∃ i, u i < l i := by
  rw [infeasBoundCount_apply, Finset.card_pos, Finset.Nonempty]; simp

/-- Positive `infeasBoundCount` after continuous Savelsbergh propagation certifies emptiness. -/
theorem feasibleSet_eq_empty_of_infeasBoundCount_pos [Fintype κ] [Fintype ι]
    {M : Matrix κ ι ℝ} {g : κ → ℝ} {l u : ι → ℝ}
    (hpos : 0 < infeasBoundCount (tightenLower M g l u) (tightenUpper M g l u)) :
    {z ∈ Set.Icc l u | M *ᵥ z ≤ g} = ∅ :=
  feasibleSet_eq_empty_of_tightenUpper_lt_tightenLower (infeasBoundCount_pos_iff.mp hpos)

/-- Positive `infeasBoundCount` after mixed-integer Savelsbergh propagation certifies emptiness. -/
theorem feasibleSet_int_eq_empty_of_infeasBoundCount_pos [Fintype κ] [Fintype ι]
    {M : Matrix κ ι ℝ} {g : κ → ℝ} {I : Set ι} {l u : ι → ℝ}
    (hpos : 0 < infeasBoundCount (tightenIntLower M g I l u) (tightenIntUpper M g I l u)) :
    {z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g} = ∅ :=
  feasibleSet_eq_empty_of_tightenIntUpper_lt_tightenIntLower (infeasBoundCount_pos_iff.mp hpos)

/-- Control-flag transition `(recoveryMode, roundingInfeasible) ↦ (nextRecovery, nextInfeasible)`
in `PROPAGATION-ROUND`. -/
def roundingStepFlags (recoveryMode roundingInfeasible : Bool)
    (infeasCount0 infeasCount1 : ℕ) : Bool × Bool :=
  if infeasCount0 = 0 ∨ infeasCount1 = 0 then (false, roundingInfeasible)
  else if !recoveryMode ∧ !roundingInfeasible then (true, false) else (recoveryMode, true)
/-- Definitional equality for `roundingStepFlags`. -/
lemma roundingStepFlags_def (recMode infFlag : Bool) (c0 c1 : ℕ) :
    roundingStepFlags recMode infFlag c0 c1 =
      if c0 = 0 ∨ c1 = 0 then (false, infFlag)
      else if !recMode ∧ !infFlag then (true, false) else (recMode, true) := rfl
/-- Evaluation of `roundingStepFlags`. -/
@[simp, grind =]
lemma roundingStepFlags_apply (recMode infFlag : Bool) (c0 c1 : ℕ) :
    roundingStepFlags recMode infFlag c0 c1 =
      if c0 = 0 ∨ c1 = 0 then (false, infFlag)
      else if !recMode ∧ !infFlag then (true, false) else (recMode, true) := rfl

/-- If either probe succeeds, `recoveryMode` resets to `false`. -/
lemma roundingStepFlags_of_zero (recoveryMode roundingInfeasible : Bool)
    {infeasCount0 infeasCount1 : ℕ} (h : infeasCount0 = 0 ∨ infeasCount1 = 0) :
    roundingStepFlags recoveryMode roundingInfeasible infeasCount0 infeasCount1 =
      (false, roundingInfeasible) := by simp [h]

/-- If both probes fail from `(false, false)`, the step enters recovery mode `(true, false)`. -/
lemma roundingStepFlags_enter_recovery {infeasCount0 infeasCount1 : ℕ}
    (h0 : infeasCount0 ≠ 0) (h1 : infeasCount1 ≠ 0) :
    roundingStepFlags false false infeasCount0 infeasCount1 = (true, false) := by simp [h0, h1]

/-- If both probes fail while `recoveryMode` or `roundingInfeasible` holds, `roundingInfeasible`
becomes `true`. -/
lemma roundingStepFlags_mark_infeasible {recoveryMode roundingInfeasible : Bool}
    (hflag : recoveryMode = true ∨ roundingInfeasible = true)
    {infeasCount0 infeasCount1 : ℕ} (h0 : infeasCount0 ≠ 0) (h1 : infeasCount1 ≠ 0) :
    (roundingStepFlags recoveryMode roundingInfeasible infeasCount0 infeasCount1).2 = true := by
  rw [roundingStepFlags_apply]; rcases hflag with rfl | rfl <;> simp [h0, h1]

/-- Post-repair flag update: clears `roundingInfeasible` when repair succeeds. -/
def roundingPostRepairFlags (flags : Bool × Bool) (repaired : Bool) : Bool × Bool :=
  (flags.1, if flags.2 ∧ repaired then false else flags.2)
/-- Definitional equality for `roundingPostRepairFlags`. -/
lemma roundingPostRepairFlags_def (flags : Bool × Bool) (repaired : Bool) :
    roundingPostRepairFlags flags repaired =
      (flags.1, if flags.2 ∧ repaired then false else flags.2) := rfl
/-- Evaluation of `roundingPostRepairFlags`. -/
@[simp, grind =]
lemma roundingPostRepairFlags_apply (flags : Bool × Bool) (repaired : Bool) :
    roundingPostRepairFlags flags repaired =
      (flags.1, if flags.2 ∧ repaired then false else flags.2) := rfl

/-- `roundingPostRepairFlags` preserves `recoveryMode` and clears `roundingInfeasible` iff it was
already `false` or repair succeeded (`repaired = true`). -/
theorem roundingPostRepairFlags_snd_eq_false_iff (flags : Bool × Bool) (repaired : Bool) :
    (roundingPostRepairFlags flags repaired).1 = flags.1 ∧
      ((roundingPostRepairFlags flags repaired).2 = false ↔ flags.2 = false ∨ repaired = true) := by
  rcases flags with ⟨_, infFlag⟩; cases infFlag <;> cases repaired <;> simp

/-- Parallel two-probe box selection: accepts `(l₀, u₀)` if feasible, else `(l₁, u₁)` if
feasible, else backtracks to `(l, u)`. -/
noncomputable def selectProbeBox [Fintype ι] (l u l₀ u₀ l₁ u₁ : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  if infeasBoundCount l₀ u₀ = 0 then (l₀, u₀)
  else if infeasBoundCount l₁ u₁ = 0 then (l₁, u₁) else (l, u)
/-- Definitional equality for `selectProbeBox`. -/
lemma selectProbeBox_def [Fintype ι] (l u l₀ u₀ l₁ u₁ : ι → ℝ) :
    selectProbeBox l u l₀ u₀ l₁ u₁ =
      if infeasBoundCount l₀ u₀ = 0 then (l₀, u₀)
      else if infeasBoundCount l₁ u₁ = 0 then (l₁, u₁) else (l, u) := rfl
/-- Evaluation of `selectProbeBox`. -/
@[simp, grind =]
lemma selectProbeBox_apply [Fintype ι] (l u l₀ u₀ l₁ u₁ : ι → ℝ) :
    selectProbeBox l u l₀ u₀ l₁ u₁ =
      if infeasBoundCount l₀ u₀ = 0 then (l₀, u₀)
      else if infeasBoundCount l₁ u₁ = 0 then (l₁, u₁) else (l, u) := rfl

/-- Whenever `l ≤ u`, `selectProbeBox` returns a valid box `res.1 ≤ res.2`. -/
theorem selectProbeBox_le_of_le [Fintype ι] {l u : ι → ℝ} (hlu : l ≤ u) (l₀ u₀ l₁ u₁ : ι → ℝ) :
    (selectProbeBox l u l₀ u₀ l₁ u₁).1 ≤ (selectProbeBox l u l₀ u₀ l₁ u₁).2 := by
  rw [selectProbeBox_apply]; split_ifs with h0 h1
  exacts [infeasBoundCount_eq_zero_iff.mp h0, infeasBoundCount_eq_zero_iff.mp h1, hlu]

/-- **Soundness of parallel two-probe mixed-integer propagation.** Either at least one probe
succeeds (returning a valid sub-box preserving all mixed-integer feasible completions of that probe
and resetting `recoveryMode = false`), or both probes fail (certifying emptiness of both probe
branches and backtracking to `(l, u)`). -/
theorem selectProbeBox_intBoundPropStep_sound [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (g : κ → ℝ) (I : Set ι) {l u : ι → ℝ} (hlu : l ≤ u) (F : Set ι)
    {p₀ p₁ : ι → ℝ} (hp₀ : ∀ i ∈ F, p₀ i ∈ Set.Icc (l i) (u i))
    (hp₁ : ∀ i ∈ F, p₁ i ∈ Set.Icc (l i) (u i)) (t : ℕ) (recoveryMode roundingInfeasible : Bool) :
    let b₀ := (intBoundPropStep M g I)^[t] (fixedBoxLower l F p₀, fixedBoxUpper u F p₀)
    let b₁ := (intBoundPropStep M g I)^[t] (fixedBoxLower l F p₁, fixedBoxUpper u F p₁)
    let sel := selectProbeBox l u b₀.1 b₀.2 b₁.1 b₁.2
    let flags := roundingStepFlags recoveryMode roundingInfeasible
      (infeasBoundCount b₀.1 b₀.2) (infeasBoundCount b₁.1 b₁.2)
    sel.1 ≤ sel.2 ∧ l ≤ sel.1 ∧ sel.2 ≤ u ∧
      (if infeasBoundCount b₀.1 b₀.2 = 0 ∨ infeasBoundCount b₁.1 b₁.2 = 0 then
        flags.1 = false ∧
          ((infeasBoundCount b₀.1 b₀.2 = 0 ∧ sel = b₀ ∧
            {z ∈ mixedIntPoints I ∩ Set.Icc sel.1 sel.2 | M *ᵥ z ≤ g} =
              {z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g ∧ ∀ i ∈ F, z i = p₀ i}) ∨
          (infeasBoundCount b₀.1 b₀.2 ≠ 0 ∧ infeasBoundCount b₁.1 b₁.2 = 0 ∧ sel = b₁ ∧
            {z ∈ mixedIntPoints I ∩ Set.Icc sel.1 sel.2 | M *ᵥ z ≤ g} =
              {z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g ∧ ∀ i ∈ F, z i = p₁ i}))
      else
        sel = (l, u) ∧
          {z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g ∧ ∀ i ∈ F, z i = p₀ i} = ∅ ∧
          {z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g ∧ ∀ i ∈ F, z i = p₁ i} = ∅) := by
  classical
  dsimp only; set b₀ := (intBoundPropStep M g I)^[t] (fixedBoxLower l F p₀, fixedBoxUpper u F p₀)
  set b₁ := (intBoundPropStep M g I)^[t] (fixedBoxLower l F p₁, fixedBoxUpper u F p₁)
  set sel := selectProbeBox l u b₀.1 b₀.2 b₁.1 b₁.2
  have hsub_box (p : ι → ℝ) (hp : ∀ i ∈ F, p i ∈ Set.Icc (l i) (u i)) :
      l ≤ ((intBoundPropStep M g I)^[t] (fixedBoxLower l F p, fixedBoxUpper u F p)).1 ∧
        ((intBoundPropStep M g I)^[t] (fixedBoxLower l F p, fixedBoxUpper u F p)).2 ≤ u := by
    have hc := iterate_intBoundPropStep_contraction M g I
      (fixedBoxLower l F p) (fixedBoxUpper u F p) t
    have hl : l ≤ fixedBoxLower l F p := fun i ↦ by
      rw [fixedBoxLower_apply]; split_ifs with hi <;> [exact (hp i hi).1; exact le_rfl]
    have hu : fixedBoxUpper u F p ≤ u := fun i ↦ by
      rw [fixedBoxUpper_apply]; split_ifs with hi <;> [exact (hp i hi).2; exact le_rfl]
    exact ⟨hl.trans hc.1, hc.2.trans hu⟩
  have hfeas_eq (p : ι → ℝ) (hp : ∀ i ∈ F, p i ∈ Set.Icc (l i) (u i)) :
      let b := (intBoundPropStep M g I)^[t] (fixedBoxLower l F p, fixedBoxUpper u F p)
      {z ∈ mixedIntPoints I ∩ Set.Icc b.1 b.2 | M *ᵥ z ≤ g} =
        {z ∈ mixedIntPoints I ∩ Set.Icc l u | M *ᵥ z ≤ g ∧ ∀ i ∈ F, z i = p i} := by
    dsimp only; rw [feasibleSet_iterate_intBoundPropStep]; ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_Icc_fixedBox_iff]
    refine ⟨fun ⟨⟨hzI, hF, hN⟩, hMz⟩ ↦ ⟨⟨hzI, fun i ↦ ?_, fun i ↦ ?_⟩, hMz, hF⟩,
      fun ⟨⟨hzI, hzl, hzu⟩, hMz, hF⟩ ↦ ⟨⟨hzI, hF, fun i _ ↦ ⟨hzl i, hzu i⟩⟩, hMz⟩⟩
    · by_cases hi : i ∈ F <;> [exact (hF i hi) ▸ (hp i hi).1; exact (hN i hi).1]
    · by_cases hi : i ∈ F <;> [exact (hF i hi) ▸ (hp i hi).2; exact (hN i hi).2]
  have hsub_sel : l ≤ sel.1 ∧ sel.2 ≤ u := by
    dsimp only [sel]; rw [selectProbeBox_apply]
    split_ifs <;> [exact hsub_box p₀ hp₀; exact hsub_box p₁ hp₁; exact ⟨le_rfl, le_rfl⟩]
  refine ⟨selectProbeBox_le_of_le hlu b₀.1 b₀.2 b₁.1 b₁.2, hsub_sel.1, hsub_sel.2, ?_⟩
  split_ifs with hsucc
  · refine ⟨by rw [roundingStepFlags_of_zero _ _ hsucc], ?_⟩
    by_cases h0 : infeasBoundCount b₀.1 b₀.2 = 0
    · have hsel : sel = b₀ := by simp only [sel, selectProbeBox_apply, h0, ↓reduceIte]
      exact Or.inl ⟨h0, hsel, by rw [hsel]; exact hfeas_eq p₀ hp₀⟩
    · have h1 : infeasBoundCount b₁.1 b₁.2 = 0 := hsucc.resolve_left h0
      have hsel : sel = b₁ := by simp only [sel, selectProbeBox_apply, h0, h1, ↓reduceIte]
      exact Or.inr ⟨h0, h1, hsel, by rw [hsel]; exact hfeas_eq p₁ hp₁⟩
  · push Not at hsucc
    refine ⟨by simp only [sel, selectProbeBox_apply, hsucc.1, hsucc.2, ↓reduceIte], ?_, ?_⟩
    · rw [← hfeas_eq p₀ hp₀, Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨_, hz⟩, _⟩
      obtain ⟨i, hi⟩ := infeasBoundCount_pos_iff.mp (Nat.pos_of_ne_zero hsucc.1)
      exact not_lt_of_ge ((hz.1 i).trans (hz.2 i)) hi
    · rw [← hfeas_eq p₁ hp₁, Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨_, hz⟩, _⟩
      obtain ⟨i, hi⟩ := infeasBoundCount_pos_iff.mp (Nat.pos_of_ne_zero hsucc.2)
      exact not_lt_of_ge ((hz.1 i).trans (hz.2 i)) hi

end BulkRoundingAlgorithm

/-- **Polishing LP completion.** If propagation rounding yields a feasible sub-box `(l, u)`
(`infeasBoundCount l u = 0`, `P.lInt ≤ l`, `u ≤ P.uInt`) with integral lower endpoints
`∀ i, intFractDist (l i) = 0`, and LP polishing yields `y ∈ Set.Icc P.lCont P.uCont` satisfying
`P.B *ᵥ y ≤ P.g - P.A *ᵥ l`, then `P.IsMILPFeasible l y`. -/
theorem isMILPFeasible_of_fixedIntBox_and_lpPolish {κ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P : MixedIntegerLinearProgram κ ι₁ ι₂) {l u : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hl : P.lInt ≤ l) (hu : u ≤ P.uInt) (hfeas : infeasBoundCount l u = 0)
    (hxInt : ∀ i, intFractDist (l i) = 0)
    (hyBox : y ∈ Set.Icc P.lCont P.uCont) (hyLP : P.B *ᵥ y ≤ P.g - P.A *ᵥ l) :
    P.IsMILPFeasible l y :=
  P.isMILPFeasible_of_lpPolish
    (mem_intPoints_iff.mpr fun i ↦ intFractDist_eq_zero_iff.mp (hxInt i))
    ⟨hl, (infeasBoundCount_eq_zero_iff.mp hfeas).trans hu⟩ hyBox hyLP

/-! ### 5. Concrete verification on `benchmarkMILP` -/

section BenchmarkVerification

private lemma bm_g : benchmarkMILP.g = ![5, 5, 2] := rfl
private lemma bm_A (k i : Fin 3) :
    benchmarkMILP.A k i = (![![2, 2, 1], ![-2, 1, 2], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) k i := rfl
private lemma bm_B (k : Fin 3) (j : Fin 2) :
    benchmarkMILP.B k j = (![![-1, 0], ![0, 0], ![0, 1]] : Fin 3 → Fin 2 → ℝ) k j := rfl
private lemma bm_lInt (i : Fin 3) : benchmarkMILP.lInt i = 0 := by fin_cases i <;> rfl
private lemma bm_uInt : benchmarkMILP.uInt = ![1, 2, 4] := rfl
private lemma bm_lCont (j : Fin 2) : benchmarkMILP.lCont j = 0 := by fin_cases j <;> rfl
private lemma bm_uCont (j : Fin 2) : benchmarkMILP.uCont j = 3 := by fin_cases j <;> rfl

private lemma bm_minActivity (k : Fin 3) :
    minActivity benchmarkMILP.combinedMatrix benchmarkMILP.combinedLower
      benchmarkMILP.combinedUpper k = (![-3, -2, 0] : Fin 3 → ℝ) k := by
  fin_cases k <;> simp only [minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
    Fin.sum_univ_two, MixedIntegerLinearProgram.combinedMatrix_inl,
    MixedIntegerLinearProgram.combinedMatrix_inr, MixedIntegerLinearProgram.combinedLower_inl,
    MixedIntegerLinearProgram.combinedLower_inr, MixedIntegerLinearProgram.combinedUpper_inl,
    MixedIntegerLinearProgram.combinedUpper_inr, bm_A, bm_B, bm_lInt, bm_uInt, bm_lCont, bm_uCont,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

/-- On `benchmarkMILP`, integer variable `0` (`x₀ ∈ [0, 1]`) has interval class `0` (binary). -/
theorem benchmarkMILP_varIntervalClass_zero :
    varIntervalClass benchmarkMILP.lInt benchmarkMILP.uInt 0 = 0 := by
  refine varIntervalClass_eq_zero_of_le ?_; rw [bm_lInt, bm_uInt]; norm_num

/-- On `benchmarkMILP`, integer variable `1` (`x₁ ∈ [0, 2]`) has interval class `1` (ternary). -/
theorem benchmarkMILP_varIntervalClass_one :
    varIntervalClass benchmarkMILP.lInt benchmarkMILP.uInt 1 = 1 := by
  refine varIntervalClass_eq_one_of_lt_le ?_ ?_ <;> rw [bm_lInt, bm_uInt] <;> norm_num

/-- On `benchmarkMILP`, integer variable `2` (`x₂ ∈ [0, 4]`) has interval class `2` (general). -/
theorem benchmarkMILP_varIntervalClass_two :
    varIntervalClass benchmarkMILP.lInt benchmarkMILP.uInt 2 = 2 := by
  refine varIntervalClass_eq_two_of_lt ?_; rw [bm_lInt, bm_uInt]; norm_num

/-- At the initial bounds of `benchmarkMILP`, the upper activity slacks are `![8, 7, 2]`. -/
theorem benchmarkMILP_upperActivitySlack (k : Fin 3) :
    upperActivitySlack benchmarkMILP.combinedMatrix benchmarkMILP.g
      benchmarkMILP.combinedLower benchmarkMILP.combinedUpper k = (![8, 7, 2] : Fin 3 → ℝ) k := by
  rw [upperActivitySlack_apply, bm_g, bm_minActivity]; fin_cases k <;> norm_num

private lemma bm_impliedSlackScore_eval (i : Fin 3) :
    impliedSlackScore benchmarkMILP.combinedMatrix benchmarkMILP.g
      benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl i) =
      (benchmarkMILP.A 0 i / 8) ^ 2 + (benchmarkMILP.A 1 i / 7) ^ 2 +
        (benchmarkMILP.A 2 i / 2) ^ 2 := by
  rw [impliedSlackScore_apply, Fin.sum_univ_three]; simp only [unitSlackConsumption_apply,
    benchmarkMILP_upperActivitySlack, MixedIntegerLinearProgram.combinedMatrix_inl, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- On `benchmarkMILP`, the initial implied slack score of `x₀` (`Sum.inl 0`) is `113 / 784`. -/
theorem benchmarkMILP_impliedSlackScore_inl_zero :
    impliedSlackScore benchmarkMILP.combinedMatrix benchmarkMILP.g
      benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl 0) = 113 / 784 := by
  rw [bm_impliedSlackScore_eval, bm_A, bm_A, bm_A]; norm_num

/-- On `benchmarkMILP`, the initial implied slack score of `x₁` (`Sum.inl 1`) is `65 / 784`. -/
theorem benchmarkMILP_impliedSlackScore_inl_one :
    impliedSlackScore benchmarkMILP.combinedMatrix benchmarkMILP.g
      benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl 1) = 65 / 784 := by
  rw [bm_impliedSlackScore_eval, bm_A, bm_A, bm_A]; norm_num

/-- On `benchmarkMILP`, the initial implied slack score of `x₂` (`Sum.inl 2`) is `305 / 3136`. -/
theorem benchmarkMILP_impliedSlackScore_inl_two :
    impliedSlackScore benchmarkMILP.combinedMatrix benchmarkMILP.g
      benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl 2) = 305 / 3136 := by
  rw [bm_impliedSlackScore_eval, bm_A, bm_A, bm_A]; norm_num

/-- Sorting `[0, 1, 2]` on `benchmarkMILP` by non-increasing `impliedSlackScore` yields
`[0, 2, 1]`. -/
theorem benchmarkMILP_mergeSort_impliedSlackScore :
    ([0, 1, 2] : List (Fin 3)).mergeSort
      (fun i j ↦ decide
        (impliedSlackScore benchmarkMILP.combinedMatrix benchmarkMILP.g
          benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl j) ≤
        impliedSlackScore benchmarkMILP.combinedMatrix benchmarkMILP.g
          benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl i))) = [0, 2, 1] := by
  let S : Fin 3 → ℝ := fun i ↦ impliedSlackScore benchmarkMILP.combinedMatrix benchmarkMILP.g
    benchmarkMILP.combinedLower benchmarkMILP.combinedUpper (Sum.inl i)
  have h12 : S 1 < S 2 := by
    dsimp only [S]; rw [benchmarkMILP_impliedSlackScore_inl_one,
      benchmarkMILP_impliedSlackScore_inl_two]; norm_num
  have h20 : S 2 < S 0 := by
    dsimp only [S]; rw [benchmarkMILP_impliedSlackScore_inl_two,
      benchmarkMILP_impliedSlackScore_inl_zero]; norm_num
  let le : Fin 3 → Fin 3 → Bool := fun i j ↦ decide (S j ≤ S i)
  have h01 : le 0 1 = true := decide_eq_true (h12.trans h20).le
  have h02 : le 0 2 = true := decide_eq_true h20.le
  have h12b : le 1 2 = false := decide_eq_false (not_le_of_gt h12)
  change (([0, 1] : List (Fin 3)) ++ [2]).mergeSort le = [0, 2, 1]
  rw [List.mergeSort_append _ _ (by simp) (by simp), List.mergeSort_pair, List.mergeSort_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd h01 h), List.cons_merge_cons_pos _ _ _ (by simp [h02]),
    List.cons_merge_cons_neg _ _ _ (by simp [h12b])]; simp

private lemma bm_not_hasNegatedSigns_inl_two :
    ¬ HasNegatedSigns benchmarkMILP.combinedMatrix (Sum.inl 2) := by
  rw [hasNegatedSigns_iff]; rintro ⟨_, k, hk⟩
  fin_cases k <;> rw [MixedIntegerLinearProgram.combinedMatrix_inl, bm_A] at hk <;> norm_num at hk

/-- On `benchmarkMILP`, `Sum.inl 0` (`HasNegatedSigns`) strictly outranks `Sum.inl 2`
(`¬ HasNegatedSigns`) in `probingHigherPriority` on the sub-box `l = Sum.elim ![0, 2, 2] ![0, 0]`,
`u = benchmarkMILP.combinedUpper`, while at the initial bounds both have `probingPriorityKey` equal
to `(0, 0, ((7 / 2 : ℝ) : EReal))` so `Sum.inl 2` does not strictly outrank `Sum.inl 0`. -/
theorem benchmarkMILP_probingHigherPriority_inl0_inl2 :
    let M := benchmarkMILP.combinedMatrix; let g := benchmarkMILP.g
    let l := Sum.elim (![0, 2, 2] : Fin 3 → ℝ) ![0, 0]; let u := benchmarkMILP.combinedUpper
    let l₀ := benchmarkMILP.combinedLower
    (probingHigherPriority M g l u (Sum.inl 0) (Sum.inl 2) ∧
      ¬ probingHigherPriority M g l u (Sum.inl 2) (Sum.inl 0)) ∧
    probingPriorityKey M g l₀ u (Sum.inl 0) = (0, 0, ((7 / 2 : ℝ) : EReal)) ∧
    probingPriorityKey M g l₀ u (Sum.inl 2) = (0, 0, ((7 / 2 : ℝ) : EReal)) ∧
    ¬ (probingHigherPriority M g l₀ u (Sum.inl 2) (Sum.inl 0) ∧
      ¬ probingHigherPriority M g l₀ u (Sum.inl 0) (Sum.inl 2)) := by
  dsimp only; let M := benchmarkMILP.combinedMatrix; let g := benchmarkMILP.g
  let l : Fin 3 ⊕ Fin 2 → ℝ := Sum.elim ![0, 2, 2] ![0, 0]
  let u := benchmarkMILP.combinedUpper; let l₀ := benchmarkMILP.combinedLower
  have hsub : probingHigherPriority M g l u (Sum.inl 0) (Sum.inl 2) ∧
      ¬ probingHigherPriority M g l u (Sum.inl 2) (Sum.inl 0) := by
    refine probingHigherPriority_of_pos_flipMaxViolation benchmarkMILP_hasNegatedSigns_inl_zero
      ((?_ : 0 < flippedMinActivity M l u (Sum.inl 0) 1 - g 1).trans_le
        (sub_le_flipMaxViolation M g l u (Sum.inl 0) 1)) (Or.inl bm_not_hasNegatedSigns_inl_two)
    rw [flippedMinActivity_eq_minActivity_add]
    simp only [M, g, l, u, minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_two, MixedIntegerLinearProgram.combinedMatrix_inl,
      MixedIntegerLinearProgram.combinedMatrix_inr, MixedIntegerLinearProgram.combinedUpper_inl,
      MixedIntegerLinearProgram.combinedUpper_inr, bm_A, bm_B, bm_g, bm_uInt, bm_uCont, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Sum.elim_inl, Sum.elim_inr]
    norm_num
  have hno0 : ∀ k, flippedMinActivity M l₀ u (Sum.inl 0) k ≤ g k := fun k ↦ by
    dsimp only [M, g, l₀, u]
    rw [flippedMinActivity_eq_minActivity_add, bm_minActivity, bm_g,
      MixedIntegerLinearProgram.combinedMatrix_inl, MixedIntegerLinearProgram.combinedUpper_inl,
      MixedIntegerLinearProgram.combinedLower_inl, bm_A, bm_uInt, bm_lInt]; fin_cases k <;> norm_num
  have hsl (i : Fin 3) (hi : i = 0 ∨ i = 2) :
      minActiveUnitSlack M g l₀ u (Sum.inl i) = ((7 / 2 : ℝ) : EReal) := by
    refine le_antisymm ((minActiveUnitSlack_le_of_ne_zero M g l₀ u (k := 1) ?_).trans
      (EReal.coe_le_coe_iff.mpr ?_)) ?_
    · rcases hi with rfl | rfl <;>
        (dsimp only [M]; rw [MixedIntegerLinearProgram.combinedMatrix_inl, bm_A]; norm_num)
    · rcases hi with rfl | rfl <;>
        (dsimp only [M, g, l₀, u]; rw [benchmarkMILP_upperActivitySlack,
          MixedIntegerLinearProgram.combinedMatrix_inl, bm_A]; norm_num)
    · rw [minActiveUnitSlack_apply, Finset.le_inf_iff]; intro k hk
      rw [Finset.mem_filter] at hk; rw [EReal.coe_le_coe_iff]; dsimp only [M, g, l₀, u] at hk ⊢
      rcases hi with rfl | rfl <;>
        (fin_cases k <;> simp only [benchmarkMILP_upperActivitySlack,
          MixedIntegerLinearProgram.combinedMatrix_inl, bm_A, Fin.isValue, ne_eq] at hk ⊢ <;>
          [norm_num; norm_num; norm_num at hk])
  have hk0 : probingPriorityKey M g l₀ u (Sum.inl 0) = (0, 0, ((7 / 2 : ℝ) : EReal)) := by
    simp only [probingPriorityKey_apply, (flipViolatedCount_eq_zero_iff M g l₀ u _).mpr hno0,
      (flipMaxViolation_eq_zero_iff M g l₀ u _).mpr hno0, ite_self, hsl 0 (Or.inl rfl)]
  have hk2 : probingPriorityKey M g l₀ u (Sum.inl 2) = (0, 0, ((7 / 2 : ℝ) : EReal)) := by
    have h2 : ¬ HasNegatedSigns M (Sum.inl 2) := bm_not_hasNegatedSigns_inl_two
    simp only [probingPriorityKey_apply, h2, ↓reduceIte, hsl 2 (Or.inr rfl)]
  refine ⟨hsub, hk0, hk2, fun h ↦ h.2 ?_⟩
  rw [probingHigherPriority_def, hk0, hk2]; exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩

private lemma bm_probe0_infeas :
    let F : Set (Fin 3 ⊕ Fin 2) := Set.range Sum.inl
    let p₀ : Fin 3 ⊕ Fin 2 → ℝ := Sum.elim ![0, 2, 2] ![0, 0]
    let b₀ := intBoundPropStep benchmarkMILP.combinedMatrix benchmarkMILP.g F
      (fixedBoxLower benchmarkMILP.combinedLower F p₀,
        fixedBoxUpper benchmarkMILP.combinedUpper F p₀)
    0 < infeasBoundCount b₀.1 b₀.2 := by
  classical
  dsimp only; let F : Set (Fin 3 ⊕ Fin 2) := Set.range Sum.inl
  let p₀ : Fin 3 ⊕ Fin 2 → ℝ := Sum.elim ![0, 2, 2] ![0, 0]
  set l := fixedBoxLower benchmarkMILP.combinedLower F p₀
  set u := fixedBoxUpper benchmarkMILP.combinedUpper F p₀
  rw [intBoundPropStep_apply, infeasBoundCount_pos_iff]; refine ⟨Sum.inl 0, ?_⟩
  have hfu : u (Sum.inl 0) = 0 := by simp [u, fixedBoxUpper_apply, F, p₀]
  have hupper := (tightenIntUpper_le benchmarkMILP.combinedMatrix benchmarkMILP.g F l u
    (Sum.inl 0)).trans_eq hfu
  have hneg : benchmarkMILP.combinedMatrix 1 (Sum.inl 0) < 0 := by
    rw [MixedIntegerLinearProgram.combinedMatrix_inl, bm_A]; norm_num
  have hmin1 : minActivity benchmarkMILP.combinedMatrix l u 1 = 6 := by
    simp only [l, u, minActivity_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
      MixedIntegerLinearProgram.combinedMatrix_inl, MixedIntegerLinearProgram.combinedMatrix_inr,
      fixedBoxLower_apply, fixedBoxUpper_apply, F, p₀,
      MixedIntegerLinearProgram.combinedLower_inr, MixedIntegerLinearProgram.combinedUpper_inr,
      bm_A, bm_B, bm_lCont, bm_uCont, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_range_self, ↓reduceIte, Sum.elim_inl]; norm_num
  have hcand : 1 / 2 ≤ impliedLowerCand benchmarkMILP.combinedMatrix benchmarkMILP.g l u 1
      (Sum.inl 0) := by
    rw [impliedLowerCand_apply, bm_g, hmin1, MixedIntegerLinearProgram.combinedMatrix_inl,
      bm_A, hfu]; norm_num
  have htl := hcand.trans (impliedLowerCand_le_tightenLower _ _ _ _ hneg)
  have hceil : (1 : ℝ) ≤ tightenIntLower benchmarkMILP.combinedMatrix benchmarkMILP.g F l u
      (Sum.inl 0) := by
    rw [tightenIntLower_apply]; split_ifs with hmem0
    · have hpos : (0 : ℤ) < ⌈tightenLower benchmarkMILP.combinedMatrix benchmarkMILP.g l u
          (Sum.inl 0)⌉ := Int.lt_ceil.mpr (by rw [Int.cast_zero]; linarith)
      exact_mod_cast (by omega : (1 : ℤ) ≤ _)
    · exact False.elim (hmem0 (Set.mem_range_self 0))
  linarith

private lemma bm_probe1_feas :
    let F : Set (Fin 3 ⊕ Fin 2) := Set.range Sum.inl
    let p₁ : Fin 3 ⊕ Fin 2 → ℝ := Sum.elim ![0, 2, 1] ![0, 0]
    let b₁ := intBoundPropStep benchmarkMILP.combinedMatrix benchmarkMILP.g F
      (fixedBoxLower benchmarkMILP.combinedLower F p₁,
        fixedBoxUpper benchmarkMILP.combinedUpper F p₁)
    infeasBoundCount b₁.1 b₁.2 = 0 := by
  dsimp only; let F : Set (Fin 3 ⊕ Fin 2) := Set.range Sum.inl
  let p₁ : Fin 3 ⊕ Fin 2 → ℝ := Sum.elim ![0, 2, 1] ![0, 0]
  set l := fixedBoxLower benchmarkMILP.combinedLower F p₁
  set u := fixedBoxUpper benchmarkMILP.combinedUpper F p₁
  have hz_mem : Sum.elim (![0, 2, 1] : Fin 3 → ℝ) ![0, 0] ∈
      {z ∈ mixedIntPoints F ∩ Set.Icc l u |
        benchmarkMILP.combinedMatrix *ᵥ z ≤ benchmarkMILP.g} := by
    refine ⟨⟨?_, mem_Icc_fixedBox_iff.mpr ⟨fun s ⟨i, hi⟩ ↦ by subst hi; simp [p₁], ?_⟩⟩, ?_⟩
    · rw [mem_mixedIntPoints_iff]; rintro s ⟨i, rfl⟩
      fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨2, by simp⟩; exact ⟨1, by simp⟩]
    · intro s hs; rcases s with i | j
      · exact False.elim (hs (Set.mem_range_self i))
      · fin_cases j <;> simp [MixedIntegerLinearProgram.combinedLower_inr,
          MixedIntegerLinearProgram.combinedUpper_inr, bm_lCont, bm_uCont]
    · rw [MixedIntegerLinearProgram.combinedMatrix_mulVec_elim]; intro k; fin_cases k <;>
        simp only [MixedIntegerLinearProgram.constraintLHS_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_two, bm_A, bm_B, bm_g, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
  rw [intBoundPropStep_apply, infeasBoundCount_eq_zero_iff]; intro s
  have hmem := (feasibleSet_intBoundPropStep benchmarkMILP.combinedMatrix benchmarkMILP.g F l u) ▸
    hz_mem
  exact (hmem.1.2.1 s).trans (hmem.1.2.2 s)

/-- Concrete propagation-rounding + LP polish witness on `benchmarkMILP`: probe 0 fails while
probe 1 (`x = ![0, 2, 1]`) succeeds, resetting `recoveryMode := false`; LP polishing with
`y = ![0, 0]` certifies `benchmarkMILP.IsMILPFeasible ![0, 2, 1] ![0, 0]` with objective `-9`. -/
theorem benchmarkMILP_twoProbe_and_lpPolish_witness :
    let F : Set (Fin 3 ⊕ Fin 2) := Set.range Sum.inl
    let p₀ : Fin 3 ⊕ Fin 2 → ℝ := Sum.elim ![0, 2, 2] ![0, 0]
    let p₁ : Fin 3 ⊕ Fin 2 → ℝ := Sum.elim ![0, 2, 1] ![0, 0]
    let b₀ := intBoundPropStep benchmarkMILP.combinedMatrix benchmarkMILP.g F
      (fixedBoxLower benchmarkMILP.combinedLower F p₀,
        fixedBoxUpper benchmarkMILP.combinedUpper F p₀)
    let b₁ := intBoundPropStep benchmarkMILP.combinedMatrix benchmarkMILP.g F
      (fixedBoxLower benchmarkMILP.combinedLower F p₁,
        fixedBoxUpper benchmarkMILP.combinedUpper F p₁)
    0 < infeasBoundCount b₀.1 b₀.2 ∧ infeasBoundCount b₁.1 b₁.2 = 0 ∧
      selectProbeBox benchmarkMILP.combinedLower benchmarkMILP.combinedUpper
        b₀.1 b₀.2 b₁.1 b₁.2 = b₁ ∧
      roundingStepFlags true false
        (infeasBoundCount b₀.1 b₀.2) (infeasBoundCount b₁.1 b₁.2) = (false, false) ∧
      benchmarkMILP.IsMILPFeasible ![0, 2, 1] ![0, 0] ∧
      benchmarkMILP.obj ![0, 2, 1] ![0, 0] = -9 := by
  have hb₀ := bm_probe0_infeas; have hb₁ := bm_probe1_feas
  have hpolish : benchmarkMILP.IsMILPFeasible ![0, 2, 1] ![0, 0] := by
    refine isMILPFeasible_of_fixedIntBox_and_lpPolish benchmarkMILP (l := ![0, 2, 1])
      (u := ![0, 2, 1]) (fun i ↦ by fin_cases i <;> norm_num [bm_lInt])
      (fun i ↦ by fin_cases i <;> norm_num [bm_uInt]) (infeasBoundCount_eq_zero_iff.mpr le_rfl)
      (fun i ↦ by fin_cases i <;> simp)
      ⟨fun j ↦ by fin_cases j <;> norm_num [bm_lCont],
        fun j ↦ by fin_cases j <;> norm_num [bm_uCont]⟩ fun k ↦ ?_
    fin_cases k <;> simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two, bm_A, bm_B, bm_g, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> norm_num
  refine ⟨hb₀, hb₁, ?_, roundingStepFlags_of_zero true false (Or.inr hb₁),
    hpolish, benchmarkMILP_obj_opt⟩
  simp only [selectProbeBox_apply, hb₀.ne', hb₁, ↓reduceIte]

end BenchmarkVerification

end Optimization
