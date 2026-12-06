module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Leib, Till Heller, Raphael Kühn,
   "Computing an optimal single machine schedule with sequence dependent setup times using
   shortest path computations", arXiv:2507.20611 (v1), https://arxiv.org/abs/2507.20611v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20611.Blocks

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Color Outlook and Three-Color Counterexample

Formalization of Section 5 (`outlook.tex`) from Leib, Heller, and Kühn
(`arXiv:2507.20611v1`).

In the multi-color generalization (`α` with `[DecidableEq α]`), the total number of color changes
`C(p₁, ..., pₙ)` is measured nominally as the number of adjacent positions whose colors differ.
For three colors (`α = Fin 3`), the paper exhibits an explicit 10-job instance with budget
`kHat = 4` whose unique optimal schedule (up to sequence reversal) achieves minimum total process
temperature change `T(S) = 7` and decomposes into five maximal monochromatic blocks in which the
two inner blocks of color `0` have opposite internal temperature orderings (one decreasing and one
increasing). Consequently, the uniform inner-block orientation theorem of the two-color case
(Theorem 3.1) does not directly extend to three or more colors.

## Main declarations

- `totalColorChange_eq_nominal_count`, `totalColorChange_eq_card_filter_range`: nominal color-change
  formula `C(p₁, ..., pₙ) = |{i ∈ {0, ..., n - 2} | c(pᵢ) ≠ c(pᵢ₊₁)}|` for arbitrary color types.
- `threeColorCounterexampleList`, `threeColorCounterexampleJobs`,
  `threeColorCounterexampleSchedule`: the 10-job three-color instance (`α = Fin 3`, `kHat = 4`)
  and optimal schedule `S` from Section 5 (`outlook.tex`, lines 6–12).
- `threeColorCounterexample_isFeasible`, `threeColorCounterexample_isOptimal`,
  `threeColorCounterexample_unique_up_to_reverse`: feasibility (`C(S) = 4`, `T(S) = 7`), optimality,
  and uniqueness up to reversal verified via exact `ℤ`-valued branch-and-bound enumeration.
- `threeColorCounterexample_no_uniform_inner_order`: every optimal schedule has five maximal
  blocks whose two inner color-`0` blocks have opposite internal temperature orderings.

## Source correspondence

- `outlook.tex` (Section 5, lines 1–4): `totalColorChange_eq_nominal_count`,
  `totalColorChange_eq_card_filter_range`.
- `outlook.tex` (Section 5, lines 5–22):
  `threeColorCounterexampleList`, `threeColorCounterexampleJobs`,
  `threeColorCounterexampleSchedule`, `threeColorCounterexample_isFeasible`,
  `threeColorCounterexample_isOptimal`, `threeColorCounterexample_unique_up_to_reverse`,
  `threeColorCounterexample_no_uniform_inner_order`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List

/-! ### Nominal Color-Change Formula for Arbitrary Color Types -/

/-- Nominal color-change formula (`outlook.tex`, line 3): for any color type `α` with decidable
equality, `totalColorChange S` equals the count of adjacent index pairs
`i ∈ List.range (S.length - 1)` where `S[i]?.map Job.color ≠ S[i + 1]?.map Job.color`. -/
theorem totalColorChange_eq_nominal_count {α : Type*} [DecidableEq α] :
    ∀ (S : List (Job α)),
      totalColorChange S =
        (List.range (S.length - 1)).countP
          (fun i ↦ decide (S[i]?.map Job.color ≠ S[i + 1]?.map Job.color))
  | [] => by simp
  | [_] => by simp
  | p :: q :: rest => by
    have ih := totalColorChange_eq_nominal_count (q :: rest)
    have hlen : (p :: q :: rest).length - 1 = rest.length + 1 := by simp
    have hlen_tail : (q :: rest).length - 1 = rest.length := by simp
    rw [totalColorChange_cons_cons, ih, hlen, hlen_tail, List.range_succ_eq_map,
      List.countP_cons, List.countP_map]
    simp only [Function.comp_def]
    have h0 : decide ((p :: q :: rest)[0]?.map Job.color ≠ (p :: q :: rest)[1]?.map Job.color) =
        decide (p.color ≠ q.color) := by
      simp [job_color_apply]
    have hstep : (if p.color = q.color then 0 else 1) =
        if decide (p.color ≠ q.color) then 1 else 0 := by
      split_ifs with h1 h2 h3 <;> simp_all
    have hrest :
        (fun i ↦ decide ((p :: q :: rest)[i + 1]?.map Job.color ≠
          (p :: q :: rest)[i + 2]?.map Job.color)) =
        (fun i ↦ decide ((q :: rest)[i]?.map Job.color ≠
          (q :: rest)[i + 1]?.map Job.color)) := by
      funext i
      rfl
    rw [h0, hrest, hstep]
    omega

/-- `Finset` cardinality form of the nominal color-change formula (`outlook.tex`, line 3):
`C(S) = |{i ∈ Finset.range (S.length - 1) | c(S[i]) ≠ c(S[i + 1])}|`. -/
theorem totalColorChange_eq_card_filter_range {α : Type*} [DecidableEq α] (S : List (Job α)) :
    totalColorChange S =
      ((Finset.range (S.length - 1)).filter
        (fun i ↦ S[i]?.map Job.color ≠ S[i + 1]?.map Job.color)).card := by
  rw [totalColorChange_eq_nominal_count, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup]
  · congr 1
    ext i
    simp
  · exact List.Nodup.filter _ List.nodup_range

/-! ### Three-Color Counterexample Instance (`α = Fin 3`, `kHat = 4`) -/

/-- Job list of the 10-job three-color counterexample (`outlook.tex`, line 7). -/
def threeColorCounterexampleList : List (Job (Fin 3)) :=
  [(1, 0), (2, 0), (3, 0), (4, 0), (1, 1), (3, 1), (0, 2), (2, 2), (4, 2), (5, 2)]

/-- Job set `P` of the 10-job three-color counterexample (`outlook.tex`, line 7). -/
noncomputable def threeColorCounterexampleJobs : Finset (Job (Fin 3)) :=
  threeColorCounterexampleList.toFinset

/-- Optimal schedule `S` for the three-color counterexample (`outlook.tex`, line 11). -/
def threeColorCounterexampleSchedule : List (Job (Fin 3)) :=
  [(0, 2), (2, 2), (2, 0), (1, 0), (1, 1), (3, 1), (3, 0), (4, 0), (4, 2), (5, 2)]

/-! ### Exact `ℤ`-Valued Branch-and-Bound Enumeration -/

private abbrev IntJob := ℤ × Fin 3

private def toRealJob (j : IntJob) : Job (Fin 3) :=
  ((j.1 : ℝ), j.2)

private lemma toRealJob_injective : Function.Injective toRealJob := by
  intro a b h
  have h1 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg (Prod.fst : Job (Fin 3) → ℝ) h
  have h2 : a.2 = b.2 := congrArg (Prod.snd : Job (Fin 3) → Fin 3) h
  exact Prod.ext (Int.cast_injective h1) h2

private def ceIntJobs : List IntJob :=
  [(1, 0), (2, 0), (3, 0), (4, 0), (1, 1), (3, 1), (0, 2), (2, 2), (4, 2), (5, 2)]

private def ceIntSched : List IntJob :=
  [(0, 2), (2, 2), (2, 0), (1, 0), (1, 1), (3, 1), (3, 0), (4, 0), (4, 2), (5, 2)]

private lemma threeColorCounterexampleList_eq_map :
    threeColorCounterexampleList = ceIntJobs.map toRealJob := by
  simp only [threeColorCounterexampleList, ceIntJobs, toRealJob, List.map_cons, List.map_nil]
  norm_num

private lemma threeColorCounterexampleSchedule_eq_map :
    threeColorCounterexampleSchedule = ceIntSched.map toRealJob := by
  simp only [threeColorCounterexampleSchedule, ceIntSched, toRealJob, List.map_cons, List.map_nil]
  norm_num

private def stepColorCost (last : Option IntJob) (j : IntJob) : ℕ :=
  match last with
  | none => 0
  | some p => if p.2 = j.2 then 0 else 1

private def stepTempCost (last : Option IntJob) (j : IntJob) : ℕ :=
  match last with
  | none => 0
  | some p => Int.natAbs (j.1 - p.1)

private def intColorChangeFrom : Option IntJob → List IntJob → ℕ
  | _, [] => 0
  | last, j :: rest => stepColorCost last j + intColorChangeFrom (some j) rest

private def intTempChangeFrom : Option IntJob → List IntJob → ℕ
  | _, [] => 0
  | last, j :: rest => stepTempCost last j + intTempChangeFrom (some j) rest

private lemma totalColorChange_map_toRealJob_some (p : IntJob) :
    ∀ (L : List IntJob),
      totalColorChange (toRealJob p :: L.map toRealJob) = intColorChangeFrom (some p) L
  | [] => by simp [intColorChangeFrom]
  | j :: rest => by
    have ih := totalColorChange_map_toRealJob_some j rest
    rw [List.map_cons, totalColorChange_cons_cons, ih]
    simp [intColorChangeFrom, stepColorCost, job_color_apply, toRealJob]

private lemma totalColorChange_map_toRealJob :
    ∀ (L : List IntJob), totalColorChange (L.map toRealJob) = intColorChangeFrom none L
  | [] => by simp [intColorChangeFrom]
  | j :: rest => by
    simp only [List.map_cons, intColorChangeFrom, stepColorCost, zero_add]
    exact totalColorChange_map_toRealJob_some j rest

private lemma natAbs_sub_cast_real (a b : ℤ) :
    ((Int.natAbs (b - a) : ℕ) : ℝ) = |(b : ℝ) - (a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]

private lemma totalTempChange_map_toRealJob_some (p : IntJob) :
    ∀ (L : List IntJob),
      totalTempChange (toRealJob p :: L.map toRealJob) = (intTempChangeFrom (some p) L : ℝ)
  | [] => by simp [intTempChangeFrom]
  | j :: rest => by
    have ih := totalTempChange_map_toRealJob_some j rest
    rw [List.map_cons, totalTempChange_cons_cons, ih]
    simp only [intTempChangeFrom, stepTempCost, job_temp_apply, toRealJob, Nat.cast_add]
    rw [natAbs_sub_cast_real]

private lemma totalTempChange_map_toRealJob :
    ∀ (L : List IntJob), totalTempChange (L.map toRealJob) = (intTempChangeFrom none L : ℝ)
  | [] => by simp [intTempChangeFrom]
  | j :: rest => by
    simp only [List.map_cons, intTempChangeFrom, stepTempCost, zero_add]
    exact totalTempChange_map_toRealJob_some j rest

private lemma natAbs_sub_le_intTempChangeFrom_some :
    ∀ (L : List IntJob) (p q₁ q₂ : IntJob),
      q₁ ∈ p :: L → q₂ ∈ p :: L →
      Int.natAbs (q₂.1 - q₁.1) ≤ intTempChangeFrom (some p) L
  | [], p, q₁, q₂, h₁, h₂ => by
    simp only [List.mem_singleton] at h₁ h₂
    subst h₁; subst h₂
    simp [intTempChangeFrom]
  | x :: rest, p, q₁, q₂, h₁, h₂ => by
    simp only [intTempChangeFrom, stepTempCost]
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with hq | h₂'
    · subst hq
      simp
    · have ih := natAbs_sub_le_intTempChangeFrom_some rest x x q₂ List.mem_cons_self h₂'
      omega
    · subst hq
      have ih := natAbs_sub_le_intTempChangeFrom_some rest x q₁ x h₁' List.mem_cons_self
      omega
    · have ih := natAbs_sub_le_intTempChangeFrom_some rest x q₁ q₂ h₁' h₂'
      omega

private def tempRange (lo hi : ℤ) : List IntJob → ℤ × ℤ
  | [] => (lo, hi)
  | j :: rest => tempRange (min lo j.1) (max hi j.1) rest

private lemma tempRange_mem (S : List IntJob) :
    ∀ (lo hi : ℤ) (L : List IntJob),
      (∃ a ∈ S, a.1 = lo) → (∃ b ∈ S, b.1 = hi) →
      (∀ x ∈ L, x ∈ S) →
      (∃ a ∈ S, a.1 = (tempRange lo hi L).1) ∧ (∃ b ∈ S, b.1 = (tempRange lo hi L).2)
  | lo, hi, [], hlo, hhi, _ => ⟨hlo, hhi⟩
  | lo, hi, j :: rest, ⟨a, haS, ha⟩, ⟨b, hbS, hb⟩, hsub => by
    simp only [tempRange]
    have hjS : j ∈ S := hsub j List.mem_cons_self
    have hlo' : ∃ a' ∈ S, a'.1 = min lo j.1 := by
      rcases le_total lo j.1 with hle | hle
      · exact ⟨a, haS, by rw [min_eq_left hle, ha]⟩
      · exact ⟨j, hjS, (min_eq_right hle).symm⟩
    have hhi' : ∃ b' ∈ S, b'.1 = max hi j.1 := by
      rcases le_total hi j.1 with hle | hle
      · exact ⟨j, hjS, (max_eq_right hle).symm⟩
      · exact ⟨b, hbS, by rw [max_eq_left hle, hb]⟩
    exact tempRange_mem S (min lo j.1) (max hi j.1) rest hlo' hhi'
      (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))

private def spanLowerBound (p : IntJob) (rem : List IntJob) : ℕ :=
  let r := tempRange p.1 p.1 rem
  Int.natAbs (r.2 - r.1)

private lemma spanLowerBound_le_of_perm {p : IntJob} {rem L : List IntJob} (hperm : L.Perm rem) :
    spanLowerBound p rem ≤ intTempChangeFrom (some p) L := by
  have ⟨⟨a, ha_mem, ha_eq⟩, ⟨b, hb_mem, hb_eq⟩⟩ :=
    tempRange_mem (p :: L) p.1 p.1 rem ⟨p, List.mem_cons_self, rfl⟩
      ⟨p, List.mem_cons_self, rfl⟩
      (fun x hx ↦ @List.mem_cons_of_mem _ p x L (hperm.mem_iff.mpr hx))
  dsimp only [spanLowerBound]
  rw [← ha_eq, ← hb_eq]
  exact natAbs_sub_le_intTempChangeFrom_some L p a b ha_mem hb_mem

private def bnbStep
    (go : Option IntJob → ℕ → ℕ → List IntJob → List IntJob → List (List IntJob))
    (last : Option IntJob) (remT remC : ℕ) (acc : List IntJob) :
    List IntJob → List IntJob → List (List IntJob)
  | _, [] => []
  | pre, j :: post =>
    let dc := stepColorCost last j
    let dt := stepTempCost last j
    let found :=
      if dc ≤ remC ∧ dt ≤ remT then
        go (some j) (remT - dt) (remC - dc) (j :: acc) (pre.reverseAux post)
      else
        []
    found ++ bnbStep go last remT remC acc (j :: pre) post

private def bnbSearch : ℕ → Option IntJob → ℕ → ℕ → List IntJob → List IntJob → List (List IntJob)
  | 0, _, _, _, acc, _ => [acc.reverse]
  | fuel + 1, last, remT, remC, acc, rem =>
    match rem with
    | [] => [acc.reverse]
    | _ :: _ =>
      let ok := match last with
        | none => true
        | some p => decide (spanLowerBound p rem ≤ remT)
      if ok then
        bnbStep (bnbSearch fuel) last remT remC acc [] rem
      else
        []

private lemma mem_bnbStep_of_mem
    (go : Option IntJob → ℕ → ℕ → List IntJob → List IntJob → List (List IntJob))
    (last : Option IntJob) (remT remC : ℕ) (acc : List IntJob) {j : IntJob} {sol : List IntJob}
    (rem₀ : List IntJob) (hj_rem₀ : j ∈ rem₀)
    (hdc : stepColorCost last j ≤ remC) (hdt : stepTempCost last j ≤ remT)
    (hgo : ∀ rem', rem'.Perm (rem₀.erase j) →
      sol ∈ go (some j) (remT - stepTempCost last j)
        (remC - stepColorCost last j) (j :: acc) rem') :
    ∀ (pre post : List IntJob),
      pre.reverseAux post = rem₀ →
      j ∈ post →
      sol ∈ bnbStep go last remT remC acc pre post
  | _, [], _, hj => by simp at hj
  | pre, y :: post, heq, hj => by
    simp only [bnbStep, List.mem_append]
    by_cases hjy : j = y
    · subst hjy
      left
      split_ifs with hcond
      · apply hgo
        have hperm1 : (pre.reverseAux (j :: post)).Perm (j :: pre.reverseAux post) := by
          simp only [List.reverseAux_eq]
          exact List.perm_middle
        rw [heq] at hperm1
        have hperm2 : (j :: rem₀.erase j).Perm rem₀ := (List.perm_cons_erase hj_rem₀).symm
        exact ((List.perm_cons j).mp (hperm2.trans hperm1)).symm
      · exact absurd ⟨hdc, hdt⟩ hcond
    · right
      have hj' : j ∈ post := (List.mem_cons.mp hj).resolve_left hjy
      exact mem_bnbStep_of_mem go last remT remC acc rem₀ hj_rem₀ hdc hdt hgo
        (y :: pre) post heq hj'

private lemma mem_bnbSearch_of_perm :
    ∀ (fuel : ℕ) (last : Option IntJob) (remT remC : ℕ) (acc rem L : List IntJob),
      rem.length ≤ fuel →
      L.Perm rem →
      intTempChangeFrom last L ≤ remT →
      intColorChangeFrom last L ≤ remC →
      acc.reverse ++ L ∈ bnbSearch fuel last remT remC acc rem
  | 0, last, remT, remC, acc, rem, L, hfuel, hperm, _, _ => by
    have hrem : rem = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hfuel)
    subst hrem
    have hL : L = [] := hperm.symm.nil_eq.symm
    subst hL
    simp [bnbSearch]
  | fuel + 1, last, remT, remC, acc, [], L, _, hperm, _, _ => by
    have hL : L = [] := hperm.symm.nil_eq.symm
    subst hL
    simp [bnbSearch]
  | fuel + 1, last, remT, remC, acc, x :: xs, [], _, hperm, _, _ => by
    exfalso
    exact List.cons_ne_nil x xs hperm.nil_eq.symm
  | fuel + 1, last, remT, remC, acc, x :: xs, j :: rest, hfuel, hperm, hT, hC => by
    simp only [bnbSearch.eq_def]
    split_ifs with hok
    · simp only [intTempChangeFrom] at hT
      simp only [intColorChangeFrom] at hC
      have hdt : stepTempCost last j ≤ remT := by omega
      have hdc : stepColorCost last j ≤ remC := by omega
      have hj_mem : j ∈ x :: xs := hperm.mem_iff.mp List.mem_cons_self
      have hgoal : acc.reverse ++ (j :: rest) = (j :: acc).reverse ++ rest := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hgoal]
      refine mem_bnbStep_of_mem (bnbSearch fuel) last remT remC acc (x :: xs) hj_mem hdc hdt ?_
        [] (x :: xs) rfl hj_mem
      intro rem' hrem'
      have hrest_perm : rest.Perm ((x :: xs).erase j) := by
        have hp : (j :: rest).Perm (j :: (x :: xs).erase j) :=
          hperm.trans (List.perm_cons_erase hj_mem)
        exact (List.perm_cons j).mp hp
      have hlen_rem' : rem'.length ≤ fuel := by
        have h1 : rem'.length = ((x :: xs).erase j).length := hrem'.length_eq
        have h2 : ((x :: xs).erase j).length + 1 = (x :: xs).length :=
          List.length_erase_add_one hj_mem
        omega
      exact mem_bnbSearch_of_perm fuel (some j) (remT - stepTempCost last j)
        (remC - stepColorCost last j) (j :: acc) rem' rest hlen_rem'
        (hrest_perm.trans hrem'.symm) (by omega) (by omega)
    · exfalso
      cases last with
      | none => simp at hok
      | some p =>
        simp only [decide_eq_true_eq, not_le] at hok
        exact Nat.not_lt_of_le ((spanLowerBound_le_of_perm hperm).trans hT) hok

private theorem bnbSearch_ceIntJobs_eq :
    bnbSearch 10 none 7 4 [] ceIntJobs = [ceIntSched, ceIntSched.reverse] := by
  decide

private theorem ceIntSched_unique_of_bounds {L : List IntJob}
    (hperm : L.Perm ceIntJobs) (hC : intColorChangeFrom none L ≤ 4)
    (hT : intTempChangeFrom none L ≤ 7) :
    L = ceIntSched ∨ L = ceIntSched.reverse := by
  have hmem := mem_bnbSearch_of_perm 10 none 7 4 [] ceIntJobs L (by decide) hperm hT hC
  rw [bnbSearch_ceIntJobs_eq, List.reverse_nil, List.nil_append, List.mem_cons,
    List.mem_singleton] at hmem
  exact hmem

/-! ### Feasibility, Optimality, Uniqueness, and Non-Uniform Inner Order -/

private lemma threeColorCounterexampleList_nodup :
    threeColorCounterexampleList.Nodup := by
  rw [threeColorCounterexampleList_eq_map]
  exact (by decide : ceIntJobs.Nodup).map toRealJob_injective

private lemma threeColorCounterexampleJobs_toList_perm :
    threeColorCounterexampleJobs.toList.Perm threeColorCounterexampleList := by
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    threeColorCounterexampleList_nodup).mpr (fun x ↦ ?_)
  simp [threeColorCounterexampleJobs]

/-- Cardinality of the counterexample job set (`|P| = 10`). -/
theorem threeColorCounterexampleJobs_card :
    threeColorCounterexampleJobs.card = 10 := by
  rw [← Finset.length_toList, threeColorCounterexampleJobs_toList_perm.length_eq]
  rfl

/-- The counterexample schedule `S` incurs `C(S) = 4` color changes. -/
theorem threeColorCounterexampleSchedule_totalColorChange :
    totalColorChange threeColorCounterexampleSchedule = 4 := by
  rw [threeColorCounterexampleSchedule_eq_map, totalColorChange_map_toRealJob]
  decide

/-- The counterexample schedule `S` incurs `T(S) = 7` total process temperature change. -/
theorem threeColorCounterexampleSchedule_totalTempChange :
    totalTempChange threeColorCounterexampleSchedule = 7 := by
  rw [threeColorCounterexampleSchedule_eq_map, totalTempChange_map_toRealJob]
  have h : intTempChangeFrom none ceIntSched = 7 := by decide
  rw [h]
  norm_num

private lemma length_le_totalColorChange_pairs {α : Type*} [DecidableEq α] :
    ∀ (pairs : List (Job α × Job α)),
      pairs.IsChain (fun u v ↦ u.2.color ≠ v.1.color) →
      pairs.length ≤ totalColorChange (pairs.map (fun xy ↦ [xy.1, xy.2])).flatten + 1
  | [], _ => by simp
  | [_], _ => by simp
  | (x₁, y₁) :: (x₂, y₂) :: rest, hchain => by
    have hchain' : ((x₂, y₂) :: rest).IsChain (fun u v ↦ u.2.color ≠ v.1.color) := by
      cases hchain with
      | cons_cons _ h => exact h
    have hne : y₁.color ≠ x₂.color := by
      cases hchain with
      | cons_cons h _ => exact h
    have ih := length_le_totalColorChange_pairs ((x₂, y₂) :: rest) hchain'
    have herase := totalColorChange_eraseIdx_le
      (x₁ :: y₁ :: x₂ :: y₂ :: (rest.map (fun xy ↦ [xy.1, xy.2])).flatten) 0
    simp only [List.eraseIdx_zero, List.tail_cons, totalColorChange_cons_cons,
      hne, ↓reduceIte, List.flatten_cons, List.map_cons, List.cons_append, List.nil_append,
      List.length_cons] at herase ih ⊢
    omega

private lemma blocks_of_runs_of_two {α : Type*} :
    ∀ (pairs : List (Job α × Job α)) (Bs : List (List (Job α))),
      Bs.length = pairs.length →
      (∀ B ∈ Bs, B ≠ [] ∧ ∃ c, ∀ p ∈ B, p.color = c) →
      Bs.flatten = (pairs.map (fun xy ↦ [xy.1, xy.2])).flatten →
      pairs.IsChain (fun u v ↦ u.2.color ≠ v.1.color) →
      Bs = pairs.map (fun xy ↦ [xy.1, xy.2])
  | [], [], _, _, _, _ => rfl
  | [(x, y)], [B₁], _, _, hflat, _ => by
    simpa using hflat
  | (x₁, y₁) :: (x₂, y₂) :: rest, B₁ :: B₂ :: Bs', hlen, hspec, hflat, hchain => by
    classical
    obtain ⟨hB₁_ne, c₁, hc₁⟩ := hspec B₁ List.mem_cons_self
    have hne12 : y₁.color ≠ x₂.color := by
      cases hchain with
      | cons_cons h _ => exact h
    have hchain' : ((x₂, y₂) :: rest).IsChain (fun u v ↦ u.2.color ≠ v.1.color) := by
      cases hchain with
      | cons_cons _ h => exact h
    have hB₁_eq : B₁ = [x₁, y₁] := by
      cases B₁ with
      | nil => exact absurd rfl hB₁_ne
      | cons a₁ t₁ =>
        cases t₁ with
        | nil =>
          exfalso
          simp only [List.flatten_cons, List.map_cons, List.cons_append, List.nil_append,
            List.cons.injEq] at hflat
          obtain ⟨rfl, hflat'⟩ := hflat
          have hbound := totalColorChange_flatten_le (B₂ :: Bs')
            (fun B hB ↦ hspec B (List.mem_cons_of_mem _ hB))
          rw [List.flatten_cons, hflat', totalColorChange_cons_cons] at hbound
          have htail := length_le_totalColorChange_pairs ((x₂, y₂) :: rest) hchain'
          simp only [List.flatten_cons, List.map_cons, List.cons_append, List.nil_append,
            List.length_cons] at htail hlen hbound
          simp only [hne12, ↓reduceIte] at hbound
          omega
        | cons b₁ t₁' =>
          cases t₁' with
          | nil =>
            simp only [List.flatten_cons, List.map_cons, List.cons_append, List.nil_append,
              List.cons.injEq] at hflat
            obtain ⟨rfl, rfl, _⟩ := hflat
            rfl
          | cons d₁ t₁'' =>
            exfalso
            simp only [List.flatten_cons, List.map_cons, List.cons_append, List.nil_append,
              List.cons.injEq] at hflat
            have hb1 : b₁ = y₁ := hflat.2.1
            have hd1 : d₁ = x₂ := hflat.2.2.1
            rw [← hb1, ← hd1] at hne12
            have hy1 := hc₁ b₁ (by simp)
            have hx2 := hc₁ d₁ (by simp)
            exact hne12 (hy1.trans hx2.symm)
    subst hB₁_eq
    simp only [List.flatten_cons, List.map_cons, List.cons_append, List.nil_append,
      List.cons.injEq] at hflat
    obtain ⟨_, _, hflat'⟩ := hflat
    congr 1
    exact blocks_of_runs_of_two ((x₂, y₂) :: rest) (B₂ :: Bs')
      (by simpa using hlen)
      (fun B hB ↦ hspec B (List.mem_cons_of_mem _ hB))
      hflat' hchain'

private lemma blocks_of_five_monochromatic_pairs {α : Type*} [DecidableEq α]
    {p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ : Job α}
    (hc01 : p₀.color = p₁.color) (hc12 : p₁.color ≠ p₂.color)
    (hc23 : p₂.color = p₃.color) (hc34 : p₃.color ≠ p₄.color)
    (hc45 : p₄.color = p₅.color) (hc56 : p₅.color ≠ p₆.color)
    (hc67 : p₆.color = p₇.color) (hc78 : p₇.color ≠ p₈.color)
    (hc89 : p₈.color = p₉.color) :
    blocks [p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉] =
      [[p₀, p₁], [p₂, p₃], [p₄, p₅], [p₆, p₇], [p₈, p₉]] := by
  let S := [p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉]
  have hC : totalColorChange S = 4 := by
    simp only [S, totalColorChange_cons_cons, totalColorChange_singleton]
    split_ifs; simp_all
  have hlen : (blocks S).length = 5 := by
    rw [blocks_length_eq_succ_totalColorChange (List.cons_ne_nil _ _), hC]
  let pairs : List (Job α × Job α) := [(p₀, p₁), (p₂, p₃), (p₄, p₅), (p₆, p₇), (p₈, p₉)]
  have hchain : pairs.IsChain (fun u v ↦ u.2.color ≠ v.1.color) :=
    List.IsChain.cons_cons hc12 (List.IsChain.cons_cons hc34
      (List.IsChain.cons_cons hc56 (List.IsChain.cons_cons hc78 (List.IsChain.singleton _))))
  exact blocks_of_runs_of_two pairs (blocks S) (by simpa [pairs] using hlen)
    (fun B hB ↦ ⟨blocks_mem_ne_nil hB, blocks_mem_monochromatic hB⟩)
    (by simp [pairs, S]) hchain

/-- Explicit decomposition of `threeColorCounterexampleSchedule` into five maximal monochromatic
blocks `B₁, ..., B₅` (`outlook.tex`, line 11). -/
theorem threeColorCounterexampleSchedule_blocks :
    blocks threeColorCounterexampleSchedule =
      [[(0, 2), (2, 2)], [(2, 0), (1, 0)], [(1, 1), (3, 1)],
        [(3, 0), (4, 0)], [(4, 2), (5, 2)]] :=
  blocks_of_five_monochromatic_pairs
    (by simp [job_color_apply]) (by simp [job_color_apply])
    (by simp [job_color_apply]) (by simp [job_color_apply])
    (by simp [job_color_apply]) (by simp [job_color_apply])
    (by simp [job_color_apply]) (by simp [job_color_apply])
    (by simp [job_color_apply])

/-- Feasibility of `threeColorCounterexampleSchedule` for `(P, kHat = 4)`
(`outlook.tex`, line 9). -/
theorem threeColorCounterexample_isFeasible :
    IsFeasibleSchedule threeColorCounterexampleJobs 4 threeColorCounterexampleSchedule := by
  rw [isFeasibleSchedule_iff]
  refine ⟨?_, ?_⟩
  · rw [isSchedule_def, threeColorCounterexampleSchedule_eq_map]
    refine List.Perm.trans ?_ threeColorCounterexampleJobs_toList_perm.symm
    rw [threeColorCounterexampleList_eq_map]
    exact (by decide : ceIntSched.Perm ceIntJobs).map toRealJob
  · rw [threeColorCounterexampleSchedule_totalColorChange]

private lemma exists_map_toRealJob_of_subset :
    ∀ (M : List (Job (Fin 3))),
      (∀ p ∈ M, p ∈ ceIntJobs.map toRealJob) → ∃ L : List IntJob, M = L.map toRealJob
  | [], _ => ⟨[], rfl⟩
  | p :: rest, hall => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hall p List.mem_cons_self)
    obtain ⟨L, rfl⟩ := exists_map_toRealJob_of_subset rest
      (fun q hq ↦ hall q (List.mem_cons_of_mem _ hq))
    exact ⟨j :: L, rfl⟩

private lemma exists_int_list_of_isSchedule {S' : List (Job (Fin 3))}
    (hS' : IsSchedule threeColorCounterexampleJobs S') :
    ∃ L : List IntJob, S' = L.map toRealJob ∧ L.Perm ceIntJobs := by
  rw [isSchedule_def] at hS'
  have hperm : S'.Perm (ceIntJobs.map toRealJob) := by
    rw [← threeColorCounterexampleList_eq_map]
    exact hS'.trans threeColorCounterexampleJobs_toList_perm
  obtain ⟨L, rfl⟩ := exists_map_toRealJob_of_subset S' (fun p hp ↦ hperm.mem_iff.mp hp)
  have hnd_ce : (ceIntJobs.map toRealJob).Nodup :=
    (List.nodup_map_iff toRealJob_injective).mpr (by decide : ceIntJobs.Nodup)
  have hnd_L : L.Nodup :=
    (List.nodup_map_iff toRealJob_injective).mp (hperm.nodup_iff.mpr hnd_ce)
  have hpermL : L.Perm ceIntJobs := by
    refine (List.perm_ext_iff_of_nodup hnd_L (by decide : ceIntJobs.Nodup)).mpr (fun j ↦ ?_)
    constructor
    · intro hj
      have hmem : toRealJob j ∈ ceIntJobs.map toRealJob :=
        hperm.mem_iff.mp (List.mem_map_of_mem hj)
      obtain ⟨y, hy, hyj⟩ := List.mem_map.mp hmem
      rwa [toRealJob_injective hyj.symm]
    · intro hj
      have hmem : toRealJob j ∈ L.map toRealJob :=
        hperm.mem_iff.mpr (List.mem_map_of_mem hj)
      obtain ⟨x, hx, hxj⟩ := List.mem_map.mp hmem
      rwa [toRealJob_injective hxj.symm]
  exact ⟨L, rfl, hpermL⟩

private lemma threeColorCounterexample_feasible_bound_classification {S' : List (Job (Fin 3))}
    (hfeas : IsFeasibleSchedule threeColorCounterexampleJobs 4 S')
    (hT : totalTempChange S' ≤ 7) :
    S' = threeColorCounterexampleSchedule ∨ S' = threeColorCounterexampleSchedule.reverse := by
  rw [isFeasibleSchedule_iff] at hfeas
  obtain ⟨L, rfl, hperm⟩ := exists_int_list_of_isSchedule hfeas.1
  have hC : intColorChangeFrom none L ≤ 4 := by
    rw [← totalColorChange_map_toRealJob]
    exact hfeas.2
  have hT_nat : intTempChangeFrom none L ≤ 7 := by
    have hreal : ((intTempChangeFrom none L : ℕ) : ℝ) ≤ (7 : ℕ) := by
      rw [← totalTempChange_map_toRealJob]
      simpa using hT
    exact Nat.cast_le.mp hreal
  rcases ceIntSched_unique_of_bounds hperm hC hT_nat with rfl | rfl
  · exact Or.inl threeColorCounterexampleSchedule_eq_map.symm
  · right
    rw [threeColorCounterexampleSchedule_eq_map, List.map_reverse]

/-- Optimality of `threeColorCounterexampleSchedule` for `(P, kHat = 4)` with minimum total
process temperature change `T(S) = 7` (`outlook.tex`, line 13). -/
theorem threeColorCounterexample_isOptimal :
    IsOptimalSchedule threeColorCounterexampleJobs 4 threeColorCounterexampleSchedule := by
  rw [isOptimalSchedule_iff]
  refine ⟨threeColorCounterexample_isFeasible, fun S' hS' ↦ ?_⟩
  by_contra! hlt
  rw [threeColorCounterexampleSchedule_totalTempChange] at hlt
  rcases threeColorCounterexample_feasible_bound_classification hS' hlt.le with rfl | rfl
  · rw [threeColorCounterexampleSchedule_totalTempChange] at hlt
    exact lt_irrefl 7 hlt
  · rw [totalTempChange_reverse, threeColorCounterexampleSchedule_totalTempChange] at hlt
    exact lt_irrefl 7 hlt

/-- Uniqueness up to reversal (`outlook.tex`, line 13): every optimal schedule `S'` of the
three-color counterexample equals either `threeColorCounterexampleSchedule` or its reversal. -/
theorem threeColorCounterexample_unique_up_to_reverse :
    ∀ S', IsOptimalSchedule threeColorCounterexampleJobs 4 S' →
      S' = threeColorCounterexampleSchedule ∨ S' = threeColorCounterexampleSchedule.reverse := by
  intro S' hopt
  rw [isOptimalSchedule_iff] at hopt
  have hle : totalTempChange S' ≤ 7 := by
    have h := hopt.2 threeColorCounterexampleSchedule threeColorCounterexample_isFeasible
    rwa [threeColorCounterexampleSchedule_totalTempChange] at h
  exact threeColorCounterexample_feasible_bound_classification hopt.1 hle

private lemma blocks_threeColorCounterexampleSchedule_reverse :
    blocks threeColorCounterexampleSchedule.reverse =
      [[(5, 2), (4, 2)], [(4, 0), (3, 0)], [(3, 1), (1, 1)],
        [(1, 0), (2, 0)], [(2, 2), (0, 2)]] := by
  have hrev : threeColorCounterexampleSchedule.reverse =
      [(5, 2), (4, 2), (4, 0), (3, 0), (3, 1), (1, 1), (1, 0), (2, 0), (2, 2), (0, 2)] := by
    simp [threeColorCounterexampleSchedule]
  rw [hrev]
  exact blocks_of_five_monochromatic_pairs
    (by simp [job_color_apply]) (by simp [job_color_apply])
    (by simp [job_color_apply]) (by simp [job_color_apply])
    (by simp [job_color_apply]) (by simp [job_color_apply])
    (by simp [job_color_apply]) (by simp [job_color_apply])
    (by simp [job_color_apply])

private lemma not_isInternallySortedInc_pair {p q : Job (Fin 3)} (h : q.temp < p.temp) :
    ¬ IsInternallySortedInc [p, q] := by
  intro hinc
  have hhead := hinc.head_temp_eq (List.cons_ne_nil p [q])
  simp only [List.head_cons, blockMinTemp_cons_cons, blockMinTemp_singleton] at hhead
  have hmin : min p.temp q.temp = q.temp := min_eq_right h.le
  linarith

private lemma not_isInternallySortedDec_pair {p q : Job (Fin 3)} (h : p.temp < q.temp) :
    ¬ IsInternallySortedDec [p, q] := by
  intro hdec
  have hhead := hdec.head_temp_eq (List.cons_ne_nil p [q])
  simp only [List.head_cons, blockMaxTemp_cons_cons, blockMaxTemp_singleton] at hhead
  have hmax : max p.temp q.temp = q.temp := max_eq_right h.le
  linarith

private lemma isInternallySortedInc_pair {p q : Job (Fin 3)} (h : p.temp < q.temp) :
    IsInternallySortedInc [p, q] := by
  have hne : p ≠ q := fun hpq ↦ by subst hpq; exact lt_irrefl _ h
  have hdist : ([p, q] : List (Job (Fin 3))).Pairwise (fun a b ↦ a.temp ≠ b.temp) :=
    List.pairwise_cons.mpr ⟨fun x hx ↦ by
      simp only [List.mem_singleton] at hx
      subst hx
      exact ne_of_lt h,
      List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩⟩
  have hsort : IsInternallySortedInc (sortBlockAsc [p, q]) :=
    isInternallySortedInc_sortBlockAsc hdist
  have hperm : (sortBlockAsc [p, q]).Perm [p, q] := sortBlockAsc_perm [p, q]
  have hcases : sortBlockAsc [p, q] = [p, q] ∨ sortBlockAsc [p, q] = [q, p] := by
    rcases hs : sortBlockAsc [p, q] with _ | ⟨a, _ | ⟨b, _ | rest⟩⟩
    all_goals rw [hs] at hperm
    · exfalso; exact List.cons_ne_nil p [q] hperm.nil_eq.symm
    · exfalso; have hl := hperm.length_eq; simp at hl
    · have ha : a ∈ [p, q] := hperm.mem_iff.mp (by simp)
      have hb : b ∈ [p, q] := hperm.mem_iff.mp (by simp)
      have hnd : [a, b].Nodup :=
        hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton _⟩)
      rw [List.nodup_cons, List.mem_singleton] at hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hnd.1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hnd.1
    · exfalso; have hl := hperm.length_eq; simp at hl
  rcases hcases with heq | heq
  · rwa [heq] at hsort
  · exfalso
    rw [heq] at hsort
    exact not_isInternallySortedInc_pair h hsort

private lemma isInternallySortedDec_pair {p q : Job (Fin 3)} (h : q.temp < p.temp) :
    IsInternallySortedDec [p, q] :=
  (isInternallySortedInc_pair h).reverse

/-- Failure of uniform inner-block orientation for three colors (`outlook.tex`, lines 13–21):
every optimal schedule `S'` of `(P, kHat = 4)` has five maximal
blocks, and its two inner blocks of color `0` (`(blocks S')[1]` and `(blocks S')[3]`) have
opposite internal temperature orderings (one strictly decreasing and one strictly increasing). -/
theorem threeColorCounterexample_no_uniform_inner_order :
    ∀ S', IsOptimalSchedule threeColorCounterexampleJobs 4 S' →
      ∃ hlen : (blocks S').length = 5,
        (∀ p ∈ (blocks S')[1], p.color = 0) ∧
        (∀ p ∈ (blocks S')[3], p.color = 0) ∧
        ((IsInternallySortedInc (blocks S')[1] ∧ IsInternallySortedDec (blocks S')[3]) ∨
          (IsInternallySortedDec (blocks S')[1] ∧ IsInternallySortedInc (blocks S')[3])) ∧
        ¬ (IsInternallySortedInc (blocks S')[1] ∧ IsInternallySortedInc (blocks S')[3]) ∧
        ¬ (IsInternallySortedDec (blocks S')[1] ∧ IsInternallySortedDec (blocks S')[3]) := by
  intro S' hopt
  rcases threeColorCounterexample_unique_up_to_reverse S' hopt with rfl | rfl
  · refine ⟨by simp [threeColorCounterexampleSchedule_blocks], ?_⟩
    simp only [threeColorCounterexampleSchedule_blocks,
      List.getElem_cons_succ, List.getElem_cons_zero]
    have hdec1 : IsInternallySortedDec ([(2, 0), (1, 0)] : List (Job (Fin 3))) :=
      isInternallySortedDec_pair (by norm_num [job_temp_apply])
    have hinc3 : IsInternallySortedInc ([(3, 0), (4, 0)] : List (Job (Fin 3))) :=
      isInternallySortedInc_pair (by norm_num [job_temp_apply])
    have hninc1 : ¬ IsInternallySortedInc ([(2, 0), (1, 0)] : List (Job (Fin 3))) :=
      not_isInternallySortedInc_pair (by norm_num [job_temp_apply])
    have hndec3 : ¬ IsInternallySortedDec ([(3, 0), (4, 0)] : List (Job (Fin 3))) :=
      not_isInternallySortedDec_pair (by norm_num [job_temp_apply])
    refine ⟨?_, ?_, Or.inr ⟨hdec1, hinc3⟩, fun h ↦ hninc1 h.1, fun h ↦ hndec3 h.2⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [job_color_apply]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [job_color_apply]
  · refine ⟨by simp [blocks_threeColorCounterexampleSchedule_reverse], ?_⟩
    simp only [blocks_threeColorCounterexampleSchedule_reverse, List.getElem_cons_succ,
      List.getElem_cons_zero]
    have hdec1 : IsInternallySortedDec ([(4, 0), (3, 0)] : List (Job (Fin 3))) :=
      isInternallySortedDec_pair (by norm_num [job_temp_apply])
    have hinc3 : IsInternallySortedInc ([(1, 0), (2, 0)] : List (Job (Fin 3))) :=
      isInternallySortedInc_pair (by norm_num [job_temp_apply])
    have hninc1 : ¬ IsInternallySortedInc ([(4, 0), (3, 0)] : List (Job (Fin 3))) :=
      not_isInternallySortedInc_pair (by norm_num [job_temp_apply])
    have hndec3 : ¬ IsInternallySortedDec ([(1, 0), (2, 0)] : List (Job (Fin 3))) :=
      not_isInternallySortedDec_pair (by norm_num [job_temp_apply])
    refine ⟨?_, ?_, Or.inr ⟨hdec1, hinc3⟩, fun h ↦ hninc1 h.1, fun h ↦ hndec3 h.2⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [job_color_apply]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [job_color_apply]

attribute [nolint defsWithUnderscore]
  threeColorCounterexampleList
  threeColorCounterexampleJobs
  threeColorCounterexampleSchedule

end Papers.arxiv_2507_20611
