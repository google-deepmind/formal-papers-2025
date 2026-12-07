module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05539.BoundaryArcSum

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Leaf Probability Theorem and Antiderivative Interval Reduction

Formalization of Theorem 2 and the open-interval Fubini reduction from
Section 3.1.2 (`prior.tex`) of Mahncke, Ott, Reining, and Wallis, *"Ideal Observer for
Segmentation of Dead Leaves Images"* (`arXiv:2512.05539v3`), proved under standard Lean axioms.

## Main declarations

* `sortedCriticalRadii_length_ge_two`, `sortedCriticalRadii_head`, `sortedCriticalRadii_last`,
  `intervalIntegral_sum_sortedCriticalRadii`: partition of `[rMin, rMax]` by
  `sortedCriticalRadii a rMin rMax`.
* `volume_possiblePos_eq_wrap_add_sum_arcAreaAntideriv`,
  `volume_nonEmptyPos_eq_wrap_add_sum_arcAreaAntideriv`: exact evaluation of `volume.real` on any
  open critical-radius subinterval `(r_l, r_r)` via `arcAreaAntideriv` and integer branch-wrap
  counts `possiblePosWrapCount` / `nonEmptyPosWrapCount`.
* `arcAreaAntideriv_continuousOn`, `intervalIntegrable_mul_volume_possiblePos_on_Ioo`,
  `intervalIntegrable_mul_volume_nonEmptyPos_on_Ioo`: continuity and interval integrability on
  each open subinterval `(r_l, r_r)`.
* `inclusionProb_eq_sum_sortedCriticalRadii_arcIntegrals`,
  `prob_leafHitNonempty_eq_sum_sortedCriticalRadii_arcIntegrals`: Theorem 2 for
  exact leaves `L_a = v` and non-empty leaves `L_a ≠ ∅`.
* `inclusionProb_powerLaw_eq_sum_antideriv_integrals`,
  `prob_leafHitNonempty_powerLaw_eq_sum_antideriv_integrals`: power-law radius reduction to
  elementary `2 * r ^ (-3 : ℤ) * arcAreaAntideriv` interval integrals.

## Source correspondence

* Section 3.1.2 (`prior.tex`): Theorem 2 (`prior.tex:818-835`, `887-891`),
  repaired Proposition 1 intermediate steps (`prior.tex:1058-1071`).
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set
open scoped EuclideanGeometry InnerProductSpace

/-! ### Critical-radius interval partitioning of `[rMin, rMax]` -/

section CriticalRadiusPartition

/-- For `rMin < rMax`, `sortedCriticalRadii a rMin rMax` has at least two elements. -/
theorem sortedCriticalRadii_length_ge_two (a : Finset (EuclideanSpace ℝ (Fin 2)))
    {rMin rMax : ℝ} (hlt : rMin < rMax) :
    2 ≤ (sortedCriticalRadii a rMin rMax).length := by
  rw [sortedCriticalRadii_def, Finset.length_sort]
  exact Finset.one_lt_card.mpr ⟨rMin, left_mem_criticalRadiusSet a rMin rMax,
    rMax, right_mem_criticalRadiusSet a rMin rMax, hlt.ne⟩

/-- When `rMin ≤ rMax`, the initial entry of `sortedCriticalRadii a rMin rMax` is `rMin`. -/
theorem sortedCriticalRadii_head (a : Finset (EuclideanSpace ℝ (Fin 2)))
    {rMin rMax : ℝ} (hle : rMin ≤ rMax) :
    ∃ h : 0 < (sortedCriticalRadii a rMin rMax).length,
      (sortedCriticalRadii a rMin rMax)[0]'h = rMin := by
  let L := sortedCriticalRadii a rMin rMax
  have hmem : rMin ∈ L := mem_sortedCriticalRadii_iff.mpr (left_mem_criticalRadiusSet a rMin rMax)
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hLk⟩
  have h0 : 0 < L.length := lt_of_le_of_lt (Nat.zero_le k) hk
  refine ⟨h0, le_antisymm ?_ ?_⟩
  · calc L[0]'h0 ≤ L[k]'hk :=
        (sortedLT_sortedCriticalRadii a rMin rMax).sortedLE.getElem_le_getElem_of_le
          (Nat.zero_le k)
      _ = rMin := hLk
  · exact (mem_criticalRadiusSet_mem_Icc hle
      (mem_sortedCriticalRadii_iff.mp (List.getElem_mem h0))).1

/-- When `rMin ≤ rMax`, the final entry of `sortedCriticalRadii a rMin rMax` is `rMax`. -/
theorem sortedCriticalRadii_last (a : Finset (EuclideanSpace ℝ (Fin 2)))
    {rMin rMax : ℝ} (hle : rMin ≤ rMax) :
    ∃ h : 0 < (sortedCriticalRadii a rMin rMax).length,
      (sortedCriticalRadii a rMin rMax)[(sortedCriticalRadii a rMin rMax).length - 1]'
        (Nat.sub_lt h Nat.zero_lt_one) = rMax := by
  let L := sortedCriticalRadii a rMin rMax
  have hmem : rMax ∈ L := mem_sortedCriticalRadii_iff.mpr (right_mem_criticalRadiusSet a rMin rMax)
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hLk⟩
  have h0 : 0 < L.length := lt_of_le_of_lt (Nat.zero_le k) hk
  have hlast : L.length - 1 < L.length := Nat.sub_lt h0 Nat.zero_lt_one
  refine ⟨h0, le_antisymm ?_ ?_⟩
  · exact (mem_criticalRadiusSet_mem_Icc hle
      (mem_sortedCriticalRadii_iff.mp (List.getElem_mem hlast))).2
  · calc rMax = L[k]'hk := hLk.symm
      _ ≤ L[L.length - 1]'hlast :=
        (sortedLT_sortedCriticalRadii a rMin rMax).sortedLE.getElem_le_getElem_of_le
          (Nat.le_sub_one_of_lt hk)

/-- Splitting an interval integral over `rMin..rMax` across adjacent entries of
`sortedCriticalRadii a rMin rMax`. -/
theorem intervalIntegral_sum_sortedCriticalRadii (a : Finset (EuclideanSpace ℝ (Fin 2)))
    {rMin rMax : ℝ} (hlt : rMin < rMax) {g : ℝ → ℝ}
    (hg : ∀ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
      IntervalIntegrable g MeasureTheory.volume
        ((sortedCriticalRadii a rMin rMax)[l.1]'(by
          have h2 := sortedCriticalRadii_length_ge_two a hlt; omega))
        ((sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
          have h2 := sortedCriticalRadii_length_ge_two a hlt; omega))) :
    ∫ r in rMin..rMax, g r =
      ∑ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
        ∫ r in ((sortedCriticalRadii a rMin rMax)[l.1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hlt; omega))..
          ((sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hlt; omega)),
          g r := by
  let L := sortedCriticalRadii a rMin rMax
  have h2 : 2 ≤ L.length := sortedCriticalRadii_length_ge_two a hlt
  obtain ⟨_, h0⟩ := sortedCriticalRadii_head a hlt.le
  obtain ⟨_, hlast⟩ := sortedCriticalRadii_last a hlt.le
  let seq : ℕ → ℝ := fun k ↦ if hk : k < L.length then L[k]'hk else rMax
  have hseq0 : seq 0 = rMin := by
    dsimp only [seq]; rw [dite_eq_left (by omega)]; exact h0
  have hseqlast : seq (L.length - 1) = rMax := by
    dsimp only [seq]; rw [dite_eq_left (by omega)]; exact hlast
  have hint_seq : ∀ k < L.length - 1,
      IntervalIntegrable g MeasureTheory.volume (seq k) (seq (k + 1)) := fun k hk_lt ↦ by
    dsimp only [seq]
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    exact hg ⟨k, hk_lt⟩
  calc ∫ r in rMin..rMax, g r
      = ∫ r in seq 0..seq (L.length - 1), g r := by rw [hseq0, hseqlast]
    _ = ∑ k ∈ Finset.range (L.length - 1), ∫ r in seq k..seq (k + 1), g r :=
        (intervalIntegral.sum_integral_adjacent_intervals hint_seq).symm
    _ = ∑ l : Fin (L.length - 1), ∫ r in seq l.1..seq (l.1 + 1), g r := by
        rw [← Finset.sum_range (fun k : ℕ ↦ ∫ r in seq k..seq (k + 1), g r)]
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [seq]
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]

end CriticalRadiusPartition

/-! ### Antiderivative and branch-wrap evaluation on open critical-radius intervals -/

section ArcAreaAntiderivReduction

private lemma outwardNormalSign_eq_intCast (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    outwardNormalSign v x = ((if x ∈ v then (1 : ℤ) else -1 : ℤ) : ℝ) := by
  by_cases hx : x ∈ v
  · rw [outwardNormalSign_of_mem hx, ite_eq_left hx]; norm_num
  · rw [outwardNormalSign_of_notMem hx, ite_eq_right hx]; norm_num

private lemma circle_arcIntegrals_possiblePos_eq
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    (by
        classical
        exact if h : (circleInterLabels a x r).Nonempty then
          let l₀ := Classical.choose h
          ∑ k ∈ activeElementaryArcIndices a v x l₀ r,
            ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
              (interAngle x l₀ r + arcEndAngle a x l₀ r k),
            arcAreaIntegrand (outwardNormalSign v x) x r t
        else if IsRelevantPoint a v r (arcPoint x r 0) then
          ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand (outwardNormalSign v x) x r t
        else 0) =
      ((by
          classical
          exact (if x ∈ v then (1 : ℤ) else -1) *
            if h : (circleInterLabels a x r).Nonempty then
              let l₀ := Classical.choose h
              let L := orderedInterLabels a x l₀ r
              ∑ k ∈ activeElementaryArcIndices a v x l₀ r,
                (arcEndWrapShift x l₀ L r k - arcStartWrapShift x l₀ L r k)
            else if IsRelevantPoint a v r (arcPoint x r 0) then 1 else 0 : ℤ) : ℝ) *
          Real.pi * r ^ 2 +
        ∑ y ∈ a, ∑ isPos : Bool,
          relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
            arcAreaAntideriv x y isPos r := by
  classical
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  by_cases hne : (circleInterLabels a x r).Nonempty
  · rw [dite_eq_left hne, dite_eq_left hne]
    let l₀ := Classical.choose hne
    have hl₀ : l₀ ∈ circleInterLabels a x r := Classical.choose_spec hne
    let L := orderedInterLabels a x l₀ r
    let act := activeElementaryArcIndices a v x l₀ r
    let c := outwardNormalSign v x
    let θ₀ := interAngle x l₀ r
    have hinj := relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀
    have hlen2 : 2 ≤ L.length := orderedInterLabels_length_ge_two hrMin hlo hhi hdisj hx hr hl₀
    have hsort : (L.map (fun l ↦ relInterAngle x l₀ l r)).SortedLT := by
      dsimp only [L]; rw [map_relInterAngle_orderedInterLabels]; exact Finset.sortedLT_sort _
    have hnd : L.Nodup := List.Nodup.of_map _ hsort.nodup
    let nextFin : Fin L.length → Fin L.length :=
      fun j ↦ ⟨if j.1 + 1 < L.length then j.1 + 1 else 0, by split_ifs <;> omega⟩
    let prevFin : Fin L.length → Fin L.length :=
      fun j ↦ ⟨if j.1 = 0 then L.length - 1 else j.1 - 1, by split_ifs <;> omega⟩
    have h_dist_le : ∀ j : Fin L.length, dist x (L[j.1]).1 ≤ 2 * r := fun j ↦ by
      have hm := orderedInterLabels_mem_set (List.getElem_mem j.2)
      exact (mem_activePartners_iff.mp (mem_circleInterLabels_iff.mp hm)).2.2.le
    have hstart_ev : ∀ k : ℕ, (hk : k < L.length) →
        arcSymmetricAntideriv x r (θ₀ + arcStartAngle a x l₀ r k) =
          arcAreaAntideriv x (L[k]'hk).1 (L[k]'hk).2 r +
            (arcStartWrapShift x l₀ L r k : ℝ) * Real.pi * r ^ 2 := fun k hk ↦ by
      have hθ : θ₀ + arcStartAngle a x l₀ r k =
          interAngle x (L[k]'hk) r + (arcStartWrapShift x l₀ L r k : ℝ) * (2 * Real.pi) := by
        have hk' : k < (orderedInterLabels a x l₀ r).length := hk
        rw [arcStartAngle_def, dite_eq_left hk', arcStartWrapShift_def, dite_eq_left hk',
          relInterAngle_def, wrapAngleZeroTwoPi_def]
        dsimp only [θ₀, L]; push_cast; ring
      rw [hθ, arcSymmetricAntideriv_add_two_pi_mul_int,
        arcSymmetricAntideriv_interAngle_eq_arcAreaAntideriv hrpos (h_dist_le ⟨k, hk⟩)]
    have hend_ev : ∀ k : ℕ, (hk : k < L.length) →
        arcSymmetricAntideriv x r (θ₀ + arcEndAngle a x l₀ r k) =
          arcAreaAntideriv x (L[(nextFin ⟨k, hk⟩).1]).1 (L[(nextFin ⟨k, hk⟩).1]).2 r +
            (arcEndWrapShift x l₀ L r k : ℝ) * Real.pi * r ^ 2 := fun k hk ↦ by
      by_cases hk1 : k + 1 < L.length
      · have hk1' : k + 1 < (orderedInterLabels a x l₀ r).length := hk1
        have hθ : θ₀ + arcEndAngle a x l₀ r k =
            interAngle x (L[k + 1]'hk1) r + (arcEndWrapShift x l₀ L r k : ℝ) * (2 * Real.pi) := by
          rw [arcEndAngle_def, dite_eq_left hk1', arcEndWrapShift_def, dite_eq_left hk1',
            relInterAngle_def, wrapAngleZeroTwoPi_def]
          dsimp only [θ₀, L]; push_cast; ring
        have hnext : nextFin ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := Fin.ext (ite_eq_left hk1)
        rw [hθ, arcSymmetricAntideriv_add_two_pi_mul_int, hnext]
        exact congrArg (· + _)
          (arcSymmetricAntideriv_interAngle_eq_arcAreaAntideriv hrpos
            (h_dist_le ⟨k + 1, hk1⟩) (L[k + 1]'hk1).2)
      · have hk1' : ¬ k + 1 < (orderedInterLabels a x l₀ r).length := hk1
        obtain ⟨_, _, hL0⟩ := relInterAngle_getElem_zero hl₀ hinj
        have hnext : (nextFin ⟨k, hk⟩).1 = 0 := ite_eq_right hk1
        have hθ : θ₀ + arcEndAngle a x l₀ r k =
            interAngle x (L[(nextFin ⟨k, hk⟩).1]) r +
              (arcEndWrapShift x l₀ L r k : ℝ) * (2 * Real.pi) := by
          rw [arcEndAngle_def, dite_eq_right hk1', arcEndWrapShift_def, dite_eq_right hk1']
          dsimp only [θ₀]; simp_rw [hnext]; dsimp only [L]; rw [hL0]; push_cast; ring
        rw [hθ, arcSymmetricAntideriv_add_two_pi_mul_int]
        exact congrArg (· + _)
          (arcSymmetricAntideriv_interAngle_eq_arcAreaAntideriv hrpos
            (h_dist_le (nextFin ⟨k, hk⟩)) (L[(nextFin ⟨k, hk⟩).1]).2)
    have hterm : ∀ k (hk : k ∈ act),
        (∫ t in (θ₀ + arcStartAngle a x l₀ r k)..(θ₀ + arcEndAngle a x l₀ r k),
          arcAreaIntegrand c x r t) =
        c * ((arcEndWrapShift x l₀ L r k - arcStartWrapShift x l₀ L r k : ℤ) : ℝ) *
            Real.pi * r ^ 2 +
          if hk_len : k < L.length then
            c * (arcAreaAntideriv x (L[if k + 1 < L.length then k + 1 else 0]'(by
                split_ifs <;> omega)).1
              (L[if k + 1 < L.length then k + 1 else 0]'(by split_ifs <;> omega)).2 r -
              arcAreaAntideriv x (L[k]'hk_len).1 (L[k]'hk_len).2 r)
          else 0 := fun k hk ↦ by
      have hk_len : k < L.length := (mem_activeElementaryArcIndices_iff.mp hk).1
      rw [dite_eq_left hk_len, integral_arcAreaIntegrand_eq_sub, hend_ev k hk_len,
        hstart_ev k hk_len]
      dsimp only [nextFin]
      push_cast
      ring
    have hsum_eq :
        (∑ k ∈ act, ∫ t in (θ₀ + arcStartAngle a x l₀ r k)..(θ₀ + arcEndAngle a x l₀ r k),
          arcAreaIntegrand c x r t) =
        (∑ k ∈ act, c * ((arcEndWrapShift x l₀ L r k - arcStartWrapShift x l₀ L r k : ℤ) : ℝ) *
          Real.pi * r ^ 2) +
        (∑ k ∈ act, if hk_len : k < L.length then
          c * (arcAreaAntideriv x (L[if k + 1 < L.length then k + 1 else 0]'(by
              split_ifs <;> omega)).1
            (L[if k + 1 < L.length then k + 1 else 0]'(by split_ifs <;> omega)).2 r -
            arcAreaAntideriv x (L[k]'hk_len).1 (L[k]'hk_len).2 r) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ hterm k hk
    change (∑ k ∈ act, ∫ t in (θ₀ + arcStartAngle a x l₀ r k)..(θ₀ + arcEndAngle a x l₀ r k),
      arcAreaIntegrand c x r t) = _
    rw [hsum_eq]
    congr 1
    · have hc_int : c = ((if x ∈ v then (1 : ℤ) else -1 : ℤ) : ℝ) :=
        outwardNormalSign_eq_intCast v x
      conv_lhs => simp only [mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hc_int]
      push_cast
      ring
    · let G : EuclideanSpace ℝ (Fin 2) × Bool → ℝ := fun l ↦ arcAreaAntideriv x l.1 l.2 r
      have hact_eq : (Finset.range L.length).filter (· ∈ act) = act := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨And.right, fun h ↦ ⟨(mem_activeElementaryArcIndices_iff.mp h).1, h⟩⟩
      have hnext_prev : ∀ k < L.length,
          (let n := if k + 1 < L.length then k + 1 else 0
           if n = 0 then L.length - 1 else n - 1) = k := fun k hk ↦ by
        dsimp only; by_cases hk1 : k + 1 < L.length
        · simp [hk1]
        · rw [ite_eq_right hk1]; simp; omega
      have hprev_next : ∀ k < L.length,
          (let p := if k = 0 then L.length - 1 else k - 1
           if p + 1 < L.length then p + 1 else 0) = k := fun k hk ↦ by
        dsimp only; split_ifs <;> omega
      let nextEquiv : Fin L.length ≃ Fin L.length :=
        { toFun := nextFin
          invFun := prevFin
          left_inv := fun k ↦ Fin.ext (hnext_prev k.1 k.2)
          right_inv := fun k ↦ Fin.ext (hprev_next k.1 k.2) }
      have hreidx : (∑ k : Fin L.length,
          (if k.1 ∈ act then c * G (L[(nextFin k).1]) else 0)) =
          ∑ j : Fin L.length,
            (if (prevFin j).1 ∈ act then c * G (L[j.1]) else 0) := by
        refine Fintype.sum_equiv nextEquiv _ _ fun k ↦ ?_
        change (if k.1 ∈ act then c * G (L[(nextEquiv k).1]) else 0) =
          if (nextEquiv.symm (nextEquiv k)).1 ∈ act then c * G (L[(nextEquiv k).1]) else 0
        rw [nextEquiv.symm_apply_apply]
      have hsum_range : (∑ k ∈ act, if hk_len : k < L.length then
          c * (arcAreaAntideriv x (L[if k + 1 < L.length then k + 1 else 0]'(by
              split_ifs <;> omega)).1
            (L[if k + 1 < L.length then k + 1 else 0]'(by split_ifs <;> omega)).2 r -
            arcAreaAntideriv x (L[k]'hk_len).1 (L[k]'hk_len).2 r) else 0) =
          (∑ k : Fin L.length, (if k.1 ∈ act then c * G (L[(nextFin k).1]) else 0)) -
          (∑ j : Fin L.length, (if j.1 ∈ act then c * G (L[j.1]) else 0)) := by
        conv_rhs => rw [← Finset.sum_sub_distrib, Finset.sum_fin_eq_sum_range]
        rw [← hact_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_len : j < L.length := Finset.mem_range.mp hj
        have hj_f : j ∈ (Finset.range L.length).filter (· ∈ act) ↔ j ∈ act := by simp [hj_len]
        simp only [hj_f]
        by_cases hact : j ∈ act
        · simp only [hact, ↓reduceIte, dite_eq_left hj_len]
          dsimp only [nextFin, G]; ring
        · simp [hact]
      have hfin : (∑ k ∈ act, if hk_len : k < L.length then
          c * (arcAreaAntideriv x (L[if k + 1 < L.length then k + 1 else 0]'(by
              split_ifs <;> omega)).1
            (L[if k + 1 < L.length then k + 1 else 0]'(by split_ifs <;> omega)).2 r -
            arcAreaAntideriv x (L[k]'hk_len).1 (L[k]'hk_len).2 r) else 0) =
          ∑ j : Fin L.length,
            relevantIPBool a v r (interPoint x (L[j.1]) r) *
              boundaryOrientSign v x (L[j.1]).1 (L[j.1]).2 * G (L[j.1]) := by
        rw [hsum_range, hreidx, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_coeff := activeArc_vertex_coeff hva hrMin hlo hhi hdisj hx hr hl₀ j.2
        have hlhs : (if (prevFin j).1 ∈ act then c * G (L[j.1]) else 0) -
            (if j.1 ∈ act then c * G (L[j.1]) else 0) =
            (c * ((if (prevFin j).1 ∈ act then (1 : ℝ) else 0) -
              (if j.1 ∈ act then 1 else 0))) * G (L[j.1]) := by
          dsimp only [prevFin]; split_ifs <;> ring
        rw [hlhs, hj_coeff]
      rw [hfin]
      have hsum_list : (∑ j : Fin L.length,
            relevantIPBool a v r (interPoint x (L[j.1]) r) *
              boundaryOrientSign v x (L[j.1]).1 (L[j.1]).2 * G (L[j.1])) =
          ∑ l ∈ circleInterLabels a x r,
            relevantIPBool a v r (interPoint x l r) * boundaryOrientSign v x l.1 l.2 * G l := by
        have hlist : (∑ j : Fin L.length,
            relevantIPBool a v r (interPoint x (L[j.1]) r) *
              boundaryOrientSign v x (L[j.1]).1 (L[j.1]).2 * G (L[j.1])) =
            (L.map fun l ↦ relevantIPBool a v r (interPoint x l r) *
              boundaryOrientSign v x l.1 l.2 * G l).sum := by
          rw [← List.sum_ofFn]
          congr 1; exact List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
        rw [hlist, ← List.sum_toFinset _ hnd]
        congr 1; ext l; exact List.mem_toFinset.trans (mem_orderedInterLabels_iff hinj)
      rw [hsum_list, circleInterLabels_def, Finset.sum_product, activePartners_def]
      have hinner_bool : ∀ y ∈ a.filter (fun y ↦ y ≠ x ∧ dist x y < 2 * r),
          (∑ isPos ∈ ({true, false} : Finset Bool),
            relevantIPBool a v r (interPoint x (y, isPos) r) *
              boundaryOrientSign v x y isPos * G (y, isPos)) =
          ∑ isPos : Bool, relevantCircleInterBool a v r x y isPos *
            boundaryOrientSign v x y isPos * arcAreaAntideriv x y isPos r := fun y hy ↦ by
        rcases Finset.mem_filter.mp hy with ⟨hya, hyx, hlt⟩
        rw [Finset.sum_pair (by decide), Fintype.sum_bool]
        have hrel_b : ∀ isPos : Bool,
            relevantIPBool a v r (interPoint x (y, isPos) r) =
              relevantCircleInterBool a v r x y isPos := fun isPos ↦ by
          rw [relevantIPBool_def, relevantCircleInterBool_def, interPoint_eq_signed]
          by_cases hrel : IsRelevantPoint a v r (circleInterPointSigned x y r isPos)
          · rw [ite_eq_left hrel, ite_eq_left ⟨hx, hya, hyx.symm, hrpos, hlt, hrel⟩]
          · rw [ite_eq_right hrel, ite_eq_right (fun h ↦ hrel h.2.2.2.2.2)]
        rw [hrel_b true, hrel_b false]
      rw [Finset.sum_congr rfl hinner_bool]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hy_not ↦ ?_
      refine Fintype.sum_eq_zero _ fun isPos ↦ ?_
      have h0 : relevantCircleInterBool a v r x y isPos = 0 := by
        rw [relevantCircleInterBool_def, ite_eq_right_iff]
        rintro ⟨_, _, hxy, _, hlt, _⟩
        exact False.elim (hy_not (Finset.mem_filter.mpr ⟨hy, hxy.symm, hlt⟩))
      simp [h0]
  · rw [dite_eq_right hne, dite_eq_right hne]
    have hsum0 : (∑ y ∈ a, ∑ isPos : Bool,
        relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
          arcAreaAntideriv x y isPos r) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ Fintype.sum_eq_zero _ fun isPos ↦ ?_
      have h0 : relevantCircleInterBool a v r x y isPos = 0 := by
        rw [relevantCircleInterBool_def, ite_eq_right_iff]
        rintro ⟨_, _, hxy, _, hlt, _⟩
        exact False.elim (hne ⟨(y, isPos), mem_circleInterLabels_iff.mpr
          (mem_activePartners_iff.mpr ⟨hy, hxy.symm, hlt⟩)⟩)
      simp [h0]
    rw [hsum0, add_zero]
    by_cases h0 : IsRelevantPoint a v r (arcPoint x r 0)
    · rw [ite_eq_left h0, ite_eq_left h0, integral_arcAreaIntegrand_two_pi, mul_one,
        outwardNormalSign_eq_intCast]
    · rw [ite_eq_right h0, ite_eq_right h0, mul_zero, Int.cast_zero, zero_mul, zero_mul]

/-- Exact evaluation of `volume.real (possiblePos a v r)` on any open critical-radius subinterval
`(r_l, r_r)` via `possiblePosWrapCount` and `arcAreaAntideriv`. -/
theorem volume_possiblePos_eq_wrap_add_sum_arcAreaAntideriv
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    MeasureTheory.volume.real (possiblePos a v r) =
      (possiblePosWrapCount a v r : ℝ) * Real.pi * r ^ 2 +
        ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
          relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
            arcAreaAntideriv x y isPos r := by
  classical
  rw [volume_possiblePos_eq_sum_arcIntegrals hv hva hrMin hlo hhi hdisj hr]
  have hcircle : ∀ x ∈ a,
      (if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        ∑ k ∈ activeElementaryArcIndices a v x l₀ r,
          ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
            (interAngle x l₀ r + arcEndAngle a x l₀ r k),
          arcAreaIntegrand (outwardNormalSign v x) x r t
      else if IsRelevantPoint a v r (arcPoint x r 0) then
        ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand (outwardNormalSign v x) x r t
      else 0) =
      ((if x ∈ v then (1 : ℤ) else -1) *
        if h : (circleInterLabels a x r).Nonempty then
          let l₀ := Classical.choose h
          let L := orderedInterLabels a x l₀ r
          ∑ k ∈ activeElementaryArcIndices a v x l₀ r,
            (arcEndWrapShift x l₀ L r k - arcStartWrapShift x l₀ L r k)
        else if IsRelevantPoint a v r (arcPoint x r 0) then 1 else 0 : ℤ) *
        Real.pi * r ^ 2 +
      ∑ y ∈ a, ∑ isPos : Bool,
        relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
          arcAreaAntideriv x y isPos r := fun x hx ↦
    circle_arcIntegrals_possiblePos_eq hva hrMin hlo hhi hdisj hx hr
  rw [Finset.sum_congr rfl hcircle, Finset.sum_add_distrib]
  congr 1
  rw [possiblePosWrapCount_def, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  by_cases hne : (circleInterLabels a x r).Nonempty
  · rw [dite_eq_left hne, dite_eq_left hne]
  · rw [dite_eq_right hne, dite_eq_right hne]
    by_cases h0 : IsRelevantPoint a v r (arcPoint x r 0)
    · rw [ite_eq_left h0, ite_eq_left h0, mul_one]
    · rw [ite_eq_right h0, ite_eq_right h0, mul_zero]

/-- Exact evaluation of `volume.real (nonEmptyPos a r)` on any open critical-radius subinterval
`(r_l, r_r)` via `nonEmptyPosWrapCount` and `arcAreaAntideriv`. -/
theorem volume_nonEmptyPos_eq_wrap_add_sum_arcAreaAntideriv
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    MeasureTheory.volume.real (nonEmptyPos a r) =
      (nonEmptyPosWrapCount a r : ℝ) * Real.pi * r ^ 2 +
        ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
          nonEmptyRelevantCircleInterBool a r x y isPos * nonEmptyBoundaryOrientSign isPos *
            arcAreaAntideriv x y isPos r := by
  classical
  rw [volume_nonEmptyPos_eq_sum_arcIntegrals hrMin hlo hhi hdisj hr]
  have hrel_iff : ∀ p, IsRelevantPoint a ∅ r p ↔ IsNonEmptyRelevantPoint a r p := fun p ↦ by
    simp [isRelevantPoint_iff, isNonEmptyRelevantPoint_iff]
  have hact_eq : ∀ x l₀, nonEmptyActiveElementaryArcIndices a x l₀ r =
      activeElementaryArcIndices a ∅ x l₀ r := fun x l₀ ↦ by
    ext k
    simp only [mem_nonEmptyActiveElementaryArcIndices_iff,
      mem_activeElementaryArcIndices_iff, hrel_iff]
  have harc_neg : ∀ x,
      (if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        ∑ k ∈ nonEmptyActiveElementaryArcIndices a x l₀ r,
          ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
            (interAngle x l₀ r + arcEndAngle a x l₀ r k),
          arcAreaIntegrand 1 x r t
      else if IsNonEmptyRelevantPoint a r (arcPoint x r 0) then
        ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand 1 x r t
      else 0) =
      -(if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        ∑ k ∈ activeElementaryArcIndices a ∅ x l₀ r,
          ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
            (interAngle x l₀ r + arcEndAngle a x l₀ r k),
          arcAreaIntegrand (outwardNormalSign ∅ x) x r t
      else if IsRelevantPoint a ∅ r (arcPoint x r 0) then
        ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand (outwardNormalSign ∅ x) x r t
      else 0) := fun x ↦ by
    have hsgn : outwardNormalSign ∅ x = -1 := outwardNormalSign_of_notMem (Finset.notMem_empty x)
    simp_rw [hact_eq x]
    by_cases hne : (circleInterLabels a x r).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [arcAreaIntegrand_eq_trig, arcAreaIntegrand_eq_trig, hsgn]; ring
    · rw [dite_eq_right hne, dite_eq_right hne]
      by_cases h0 : IsNonEmptyRelevantPoint a r (arcPoint x r 0)
      · rw [ite_eq_left h0, ite_eq_left ((hrel_iff _).mpr h0), ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [arcAreaIntegrand_eq_trig, arcAreaIntegrand_eq_trig, hsgn]; ring
      · rw [ite_eq_right h0, ite_eq_right (by rwa [hrel_iff]), neg_zero]
  have hsum_neg : (∑ x ∈ a,
      if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        ∑ k ∈ nonEmptyActiveElementaryArcIndices a x l₀ r,
          ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
            (interAngle x l₀ r + arcEndAngle a x l₀ r k),
          arcAreaIntegrand 1 x r t
      else if IsNonEmptyRelevantPoint a r (arcPoint x r 0) then
        ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand 1 x r t
      else 0) =
      -((possiblePosWrapCount a ∅ r : ℝ) * Real.pi * r ^ 2 +
        ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
          relevantCircleInterBool a ∅ r x y isPos * boundaryOrientSign ∅ x y isPos *
            arcAreaAntideriv x y isPos r) := by
    rw [Finset.sum_congr rfl fun x _ ↦ harc_neg x, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_congr rfl fun x hx ↦
      circle_arcIntegrals_possiblePos_eq (Finset.empty_subset a) hrMin hlo hhi hdisj hx hr,
      Finset.sum_add_distrib]
    congr 1
    rw [possiblePosWrapCount_def, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    by_cases hne : (circleInterLabels a x r).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne]
    · rw [dite_eq_right hne, dite_eq_right hne]
      by_cases h0 : IsRelevantPoint a ∅ r (arcPoint x r 0)
      · rw [ite_eq_left h0, ite_eq_left h0, mul_one]
      · rw [ite_eq_right h0, ite_eq_right h0, mul_zero]
  rw [hsum_neg, nonEmptyPosWrapCount_def, Int.cast_neg, neg_add, ← neg_mul, ← neg_mul,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun isPos _ ↦ ?_
  have hrel_b : relevantCircleInterBool a ∅ r x y isPos =
      nonEmptyRelevantCircleInterBool a r x y isPos := by
    rw [relevantCircleInterBool_def, nonEmptyRelevantCircleInterBool_def]
    by_cases h : x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ 0 < r ∧ dist x y < 2 * r ∧
        IsNonEmptyRelevantPoint a r (circleInterPointSigned x y r isPos)
    · rw [ite_eq_left h, ite_eq_left (by rwa [hrel_iff])]
    · rw [ite_eq_right h, ite_eq_right (by rwa [hrel_iff])]
  rw [hrel_b, boundaryOrientSign_empty]; ring

/-- Any non-zero `relevantCircleInterBool a v r_m x y isPos` on `(r_l, r_r)` forces `x ∈ a`, `y ∈
a`, `x ≠ y`, `dist x y ≤ 2 * r_l`, and `dist x y < 2 * r` on all of `(r_l, r_r)`. -/
lemma dist_le_two_mul_left_of_relevantCircleInterBool_ne_zero
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} {rMin rMax r_l r_r : ℝ}
    (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r_m : ℝ} (hrm : r_m ∈ Set.Ioo r_l r_r) {x y : EuclideanSpace ℝ (Fin 2)} {isPos : Bool}
    (hne0 : relevantCircleInterBool a v r_m x y isPos ≠ 0) :
    x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ dist x y ≤ 2 * r_l ∧
      ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r := by
  have hcond : x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ 0 < r_m ∧ dist x y < 2 * r_m ∧
      IsRelevantPoint a v r_m (circleInterPointSigned x y r_m isPos) := by
    by_contra hnot
    apply hne0; rw [relevantCircleInterBool_def, ite_eq_right hnot]
  rcases hcond with ⟨hx, hy, hxy, _, hlt, _⟩
  refine ⟨hx, hy, hxy, ?_, fun r hr ↦
    (dist_lt_two_mul_const_on_Ioo hlo hhi hdisj hx hy hxy hr hrm).mpr hlt⟩
  by_contra hgt; push Not at hgt
  have hmem : pairCriticalRadius x y ∈ Set.Ioo r_l r_r :=
    ⟨by rw [pairCriticalRadius_def]; linarith,
     by rw [pairCriticalRadius_def]; linarith [hrm.2]⟩
  exact Set.disjoint_left.mp hdisj hmem (pairCriticalRadius_mem_criticalRadiusSet hx hy hxy
    ⟨hlo.trans hmem.1.le, hmem.2.le.trans hhi⟩)

/-- Any non-zero `nonEmptyRelevantCircleInterBool a r_m x y isPos` on `(r_l, r_r)` forces `x ∈ a`,
`y ∈ a`, `x ≠ y`, `dist x y ≤ 2 * r_l`, and `dist x y < 2 * r` on all of `(r_l, r_r)`. -/
lemma dist_le_two_mul_left_of_nonEmptyRelevantCircleInterBool_ne_zero
    {a : Finset (EuclideanSpace ℝ (Fin 2))} {rMin rMax r_l r_r : ℝ}
    (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r_m : ℝ} (hrm : r_m ∈ Set.Ioo r_l r_r) {x y : EuclideanSpace ℝ (Fin 2)} {isPos : Bool}
    (hne0 : nonEmptyRelevantCircleInterBool a r_m x y isPos ≠ 0) :
    x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ dist x y ≤ 2 * r_l ∧
      ∀ r ∈ Set.Ioo r_l r_r, dist x y < 2 * r := by
  have heq : relevantCircleInterBool a ∅ r_m x y isPos =
      nonEmptyRelevantCircleInterBool a r_m x y isPos := by
    rw [relevantCircleInterBool_def, nonEmptyRelevantCircleInterBool_def]
    have hiff : ∀ p, IsRelevantPoint a ∅ r_m p ↔ IsNonEmptyRelevantPoint a r_m p := fun p ↦ by
      simp [isRelevantPoint_iff, isNonEmptyRelevantPoint_iff]
    by_cases h : x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ 0 < r_m ∧ dist x y < 2 * r_m ∧
        IsNonEmptyRelevantPoint a r_m (circleInterPointSigned x y r_m isPos)
    · rw [ite_eq_left (by rwa [hiff]), ite_eq_left h]
    · rw [ite_eq_right (by rwa [hiff]), ite_eq_right h]
  exact dist_le_two_mul_left_of_relevantCircleInterBool_ne_zero hlo hhi hdisj hrm (heq ▸ hne0)

/-- Continuity of `arcAreaAntideriv x y isPos` on `(0, ∞)`. -/
lemma arcAreaAntideriv_continuousOn (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) :
    ContinuousOn (fun r ↦ arcAreaAntideriv x y isPos r) (Set.Ioi 0) := by
  have hfun : (fun r ↦ arcAreaAntideriv x y isPos r) =
      fun r ↦ (r ^ 2 / 2) * paperAngle x y +
        (if isPos then (1 : ℝ) else -1) * ((r ^ 2 / 2) * halfChordAngle x y r) +
        (dist x y / 4) * ⟪x, EuclideanGeometry.unitDir (paperAngle x y - Real.pi / 2)⟫_ℝ +
        (if isPos then (1 : ℝ) else -1) *
          ((r / 2) * Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) *
            ⟪x, EuclideanGeometry.unitDir (paperAngle x y)⟫_ℝ) := by
    ext r; exact arcAreaAntideriv_def x y isPos r
  rw [hfun]
  have hdiv : ContinuousOn (fun r : ℝ ↦ dist x y / (2 * r)) (Set.Ioi 0) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun _ hr ↦ (mul_pos two_pos hr).ne'
  have hsqrt : ContinuousOn (fun r : ℝ ↦ Real.sqrt (1 - (dist x y / (2 * r)) ^ 2)) (Set.Ioi 0) :=
    (continuousOn_const.sub (hdiv.pow 2)).sqrt
  exact (((((continuousOn_id.pow 2).div_const 2).mul continuousOn_const).add
    (continuousOn_const.mul (((continuousOn_id.pow 2).div_const 2).mul
      (continuousOn_halfChordAngle x y)))).add continuousOn_const).add
    (continuousOn_const.mul (((continuousOn_id.div_const 2).mul hsqrt).mul continuousOn_const))

/-- Constant-coefficient formula for `volume.real (possiblePos a v r)` on `(r_l, r_r)` using the
midpoint `r_m = (r_l + r_r) / 2`. -/
theorem volume_possiblePos_eq_const_on_Ioo
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    (hlt : r_l < r_r) {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    let r_m := (r_l + r_r) / 2
    MeasureTheory.volume.real (possiblePos a v r) =
      (possiblePosWrapCount a v r_m : ℝ) * Real.pi * r ^ 2 +
        ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
          relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos *
            arcAreaAntideriv x y isPos r := by
  intro r_m
  have hrm : r_m ∈ Set.Ioo r_l r_r := ⟨by dsimp [r_m]; linarith, by dsimp [r_m]; linarith⟩
  rw [volume_possiblePos_eq_wrap_add_sum_arcAreaAntideriv hv hva hrMin hlo hhi hdisj hr,
    possiblePosWrapCount_const_on_Ioo hva hrMin hlo hhi hdisj hr hrm]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Fintype.sum_congr _ _ fun isPos ↦ ?_
  rw [relevantCircleInterBool_const_on_Ioo hva hrMin hlo hhi hdisj x y isPos hr hrm]

/-- Constant-coefficient formula for `volume.real (nonEmptyPos a r)` on `(r_l, r_r)` using the
midpoint `r_m = (r_l + r_r) / 2`. -/
theorem volume_nonEmptyPos_eq_const_on_Ioo
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    (hlt : r_l < r_r) {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    let r_m := (r_l + r_r) / 2
    MeasureTheory.volume.real (nonEmptyPos a r) =
      (nonEmptyPosWrapCount a r_m : ℝ) * Real.pi * r ^ 2 +
        ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
          nonEmptyRelevantCircleInterBool a r_m x y isPos * nonEmptyBoundaryOrientSign isPos *
            arcAreaAntideriv x y isPos r := by
  intro r_m
  have hrm : r_m ∈ Set.Ioo r_l r_r := ⟨by dsimp [r_m]; linarith, by dsimp [r_m]; linarith⟩
  rw [volume_nonEmptyPos_eq_wrap_add_sum_arcAreaAntideriv hrMin hlo hhi hdisj hr,
    nonEmptyPosWrapCount_const_on_Ioo a hrMin hlo hhi hdisj hr hrm]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Fintype.sum_congr _ _ fun isPos ↦ ?_
  rw [nonEmptyRelevantCircleInterBool_const_on_Ioo hrMin hlo hhi hdisj x y isPos hr hrm]

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun r ↦ ∑ i ∈ s, f i r) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have hfun : (fun r ↦ ∑ i ∈ insert a s, f i r) = fun r ↦ f a r + ∑ i ∈ s, f i r := by
      ext r; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_of_integrableOn_Ioc_aux {g : ℝ → ℝ} {r_l r_r : ℝ}
    (hle : r_l ≤ r_r) (hg : IntegrableOn g (Set.Ioc r_l r_r) MeasureTheory.volume) :
    IntervalIntegrable g MeasureTheory.volume r_l r_r := by
  rw [intervalIntegrable_iff]
  simp [Set.uIoc_of_le hle, hg]

private lemma isBounded_biUnion_finset_aux {ι E : Type*} [PseudoMetricSpace E]
    (s : Finset ι) {f : ι → Set E} (hf : ∀ i ∈ s, Bornology.IsBounded (f i)) :
    Bornology.IsBounded (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hun : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hun]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_bdd_of_eqOn_continuousOn {fX φ G : ℝ → ℝ} {r_l r_r C : ℝ}
    (hle : r_l ≤ r_r) (hfX : MeasureTheory.Integrable fX)
    (hG : ContinuousOn G (Set.Ioo r_l r_r))
    (heq : ∀ r ∈ Set.Ioo r_l r_r, φ r = G r)
    (hbd : ∀ r ∈ Set.Ioc r_l r_r, ‖φ r‖ ≤ C) :
    IntervalIntegrable (fun r ↦ fX r * φ r) MeasureTheory.volume r_l r_r := by
  refine intervalIntegrable_of_integrableOn_Ioc_aux hle ?_
  have hae_Ioo : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ioc r_l r_r)),
      r ∈ Set.Ioo r_l r_r := by
    have hne : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ioc r_l r_r)), r ≠ r_r :=
      ae_restrict_of_ae (mem_ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with r hr hrne
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hrne⟩
  have hm_vol : AEStronglyMeasurable ((Set.Ioo r_l r_r).indicator G) MeasureTheory.volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (hG.aestronglyMeasurable measurableSet_Ioo)
  have hm_G : AEStronglyMeasurable G (MeasureTheory.volume.restrict (Set.Ioc r_l r_r)) :=
    (hm_vol.mono_measure MeasureTheory.Measure.restrict_le_self).congr
      (hae_Ioo.mono fun r hr ↦ Set.indicator_of_mem hr G)
  have hm_φ : AEStronglyMeasurable φ (MeasureTheory.volume.restrict (Set.Ioc r_l r_r)) :=
    hm_G.congr (hae_Ioo.mono fun r hr ↦ (heq r hr).symm)
  have hmul : MeasureTheory.Integrable (fun x ↦ φ x * fX x)
      (MeasureTheory.volume.restrict (Set.Ioc r_l r_r)) :=
    (hfX.integrableOn (s := Set.Ioc r_l r_r)).bdd_mul hm_φ
      ((ae_restrict_mem measurableSet_Ioc).mono hbd)
  exact hmul.congr (Filter.Eventually.of_forall fun r ↦ mul_comm _ _)

/-- Interval integrability of `fX r * volume.real (possiblePos a v r)` on any open critical-radius
subinterval `(r_l, r_r)` with `0 < rMin`. -/
lemma intervalIntegrable_mul_volume_possiblePos_on_Ioo
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 < rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    (hlt : r_l < r_r) {fX : ℝ → ℝ} (hfX : MeasureTheory.Integrable fX) :
    IntervalIntegrable (fun r ↦ fX r * MeasureTheory.volume.real (possiblePos a v r))
      MeasureTheory.volume r_l r_r := by
  let r_m := (r_l + r_r) / 2
  let G : ℝ → ℝ := fun r ↦
    (possiblePosWrapCount a v r_m : ℝ) * Real.pi * r ^ 2 +
      ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
        relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos *
          arcAreaAntideriv x y isPos r
  have hIoo_pos : Set.Ioo r_l r_r ⊆ Set.Ioi 0 := fun r hr ↦
    Set.mem_Ioi.mpr (by linarith [hr.1, hrMin, hlo])
  have hG_cont : ContinuousOn G (Set.Ioo r_l r_r) := by
    dsimp only [G]
    refine ((continuousOn_const.mul (continuousOn_id.pow 2)).add ?_)
    exact continuousOn_finset_sum_aux a fun x _ ↦
      continuousOn_finset_sum_aux a fun y _ ↦
        continuousOn_finset_sum_aux Finset.univ fun isPos _ ↦
          continuousOn_const.mul ((arcAreaAntideriv_continuousOn x y isPos).mono hIoo_pos)
  rcases hv with ⟨x₀, hx₀⟩
  let C := MeasureTheory.volume.real (Metric.closedBall x₀ rMax)
  have hbd : ∀ r ∈ Set.Ioc r_l r_r, ‖MeasureTheory.volume.real (possiblePos a v r)‖ ≤ C :=
    fun r hr ↦ by
      rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
      have hsub : possiblePos a v r ⊆ Metric.closedBall x₀ rMax := fun p hp ↦
        Metric.mem_closedBall.mpr (((mem_possiblePos_iff.mp hp).1 x₀ hx₀).trans
          (hr.2.trans hhi))
      exact MeasureTheory.measureReal_mono hsub Metric.isBounded_closedBall.measure_lt_top.ne
  exact integrableOn_bdd_of_eqOn_continuousOn hlt.le hfX hG_cont
    (fun r hr ↦ volume_possiblePos_eq_const_on_Ioo ⟨x₀, hx₀⟩ hva hrMin.le hlo hhi hdisj hlt hr)
    hbd

/-- Interval integrability of `fX r * volume.real (nonEmptyPos a r)` on any open critical-radius
subinterval `(r_l, r_r)` with `0 < rMin`. -/
lemma intervalIntegrable_mul_volume_nonEmptyPos_on_Ioo
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 < rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    (hlt : r_l < r_r) {fX : ℝ → ℝ} (hfX : MeasureTheory.Integrable fX) :
    IntervalIntegrable (fun r ↦ fX r * MeasureTheory.volume.real (nonEmptyPos a r))
      MeasureTheory.volume r_l r_r := by
  let r_m := (r_l + r_r) / 2
  let G : ℝ → ℝ := fun r ↦
    (nonEmptyPosWrapCount a r_m : ℝ) * Real.pi * r ^ 2 +
      ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
        nonEmptyRelevantCircleInterBool a r_m x y isPos * nonEmptyBoundaryOrientSign isPos *
          arcAreaAntideriv x y isPos r
  have hIoo_pos : Set.Ioo r_l r_r ⊆ Set.Ioi 0 := fun r hr ↦
    Set.mem_Ioi.mpr (by linarith [hr.1, hrMin, hlo])
  have hG_cont : ContinuousOn G (Set.Ioo r_l r_r) := by
    dsimp only [G]
    refine ((continuousOn_const.mul (continuousOn_id.pow 2)).add ?_)
    exact continuousOn_finset_sum_aux a fun x _ ↦
      continuousOn_finset_sum_aux a fun y _ ↦
        continuousOn_finset_sum_aux Finset.univ fun isPos _ ↦
          continuousOn_const.mul ((arcAreaAntideriv_continuousOn x y isPos).mono hIoo_pos)
  let Bmax : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ x ∈ a, Metric.closedBall x rMax
  have hB_bdd : Bornology.IsBounded Bmax :=
    isBounded_biUnion_finset_aux a fun _ _ ↦ Metric.isBounded_closedBall
  let C := MeasureTheory.volume.real Bmax
  have hbd : ∀ r ∈ Set.Ioc r_l r_r, ‖MeasureTheory.volume.real (nonEmptyPos a r)‖ ≤ C :=
    fun r hr ↦ by
      rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
      have hsub : nonEmptyPos a r ⊆ Bmax := fun p hp ↦ by
        rcases mem_nonEmptyPos_iff.mp hp with ⟨x, hxa, hdx⟩
        exact Set.mem_iUnion₂.mpr ⟨x, hxa, Metric.mem_closedBall.mpr (hdx.trans (hr.2.trans hhi))⟩
      exact MeasureTheory.measureReal_mono hsub hB_bdd.measure_lt_top.ne
  exact integrableOn_bdd_of_eqOn_continuousOn hlt.le hfX hG_cont
    (fun r hr ↦ volume_nonEmptyPos_eq_const_on_Ioo hrMin.le hlo hhi hdisj hlt hr) hbd

end ArcAreaAntiderivReduction

/-! ### Theorem 2 (`thm:leaf prob`) and power-law antiderivative reduction -/

section LeafProbabilityTheorem

private lemma adj_sortedCriticalRadii_mem_Icc {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax : ℝ} (hlt : rMin < rMax) {l : ℕ}
    (hl : l + 1 < (sortedCriticalRadii a rMin rMax).length) :
    (sortedCriticalRadii a rMin rMax)[l] ∈ Set.Icc rMin rMax ∧
      (sortedCriticalRadii a rMin rMax)[l + 1] ∈ Set.Icc rMin rMax :=
  ⟨mem_criticalRadiusSet_mem_Icc hlt.le (mem_sortedCriticalRadii_iff.mp (List.getElem_mem _)),
   mem_criticalRadiusSet_mem_Icc hlt.le (mem_sortedCriticalRadii_iff.mp (List.getElem_mem _))⟩

/-- Theorem 2, exact leaf `L_a = v`: splitting `inclusionProb env 0 a v`
across critical-radius intervals `(r_l, r_{l+1})` into integrals of smooth circular boundary
arc integrals (`prior.tex:824`). -/
theorem inclusionProb_eq_sum_sortedCriticalRadii_arcIntegrals
    {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {rad : Ω → ℝ} {fX : ℝ → ℝ} {rMin rMax : ℝ}
    (hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (fX r))
      env.measure)
    (hfX_int : Integrable fX) (hfX_nonneg : ∀ r, 0 ≤ fX r)
    (hfX_supp : ∀ r, r ∉ Set.Icc rMin rMax → fX r = 0)
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (hva : v ⊆ a)
    (hsub : ∀ r ∈ Set.Icc rMin rMax, possiblePos a v r ⊆ env.boundSet) :
    inclusionProb env 0 a v =
      (MeasureTheory.volume.real env.boundSet)⁻¹ *
        ∑ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
          let r_l := (sortedCriticalRadii a rMin rMax)[l.1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
          let r_r := (sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
          ∫ r in r_l..r_r, fX r *
            ∑ x ∈ a, by
              classical
              exact if h : (circleInterLabels a x r).Nonempty then
                let l₀ := Classical.choose h
                ∑ k ∈ activeElementaryArcIndices a v x l₀ r,
                  ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
                    (interAngle x l₀ r + arcEndAngle a x l₀ r k),
                  arcAreaIntegrand (outwardNormalSign v x) x r t
              else if IsRelevantPoint a v r (arcPoint x r 0) then
                ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand (outwardNormalSign v x) x r t
              else 0 := by
  classical
  rw [inclusionProb_eq_integral_volume_possiblePos env hrMin hrlt hshape hrad hfX_int hfX_nonneg
    hfX_supp hv hva hsub]
  congr 1
  rw [intervalIntegral_sum_sortedCriticalRadii a hrlt]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : l.1 + 1 < (sortedCriticalRadii a rMin rMax).length := by
      have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega
    obtain ⟨hmem_l, hmem_r⟩ := adj_sortedCriticalRadii_mem_Icc hrlt hl
    obtain ⟨hadj_lt, hdisj⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
    rw [intervalIntegral.integral_of_le hadj_lt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ r in Set.Ioo (sortedCriticalRadii a rMin rMax)[l.1]
          (sortedCriticalRadii a rMin rMax)[l.1 + 1],
          fX r * MeasureTheory.volume.real (possiblePos a v r) =
        ∫ r in Set.Ioo (sortedCriticalRadii a rMin rMax)[l.1]
          (sortedCriticalRadii a rMin rMax)[l.1 + 1],
          fX r * ∑ x ∈ a,
            (if h : (circleInterLabels a x r).Nonempty then
              let l₀ := Classical.choose h
              ∑ k ∈ activeElementaryArcIndices a v x l₀ r,
                ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
                  (interAngle x l₀ r + arcEndAngle a x l₀ r k),
                arcAreaIntegrand (outwardNormalSign v x) x r t
            else if IsRelevantPoint a v r (arcPoint x r 0) then
              ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand (outwardNormalSign v x) x r t
            else 0) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [volume_possiblePos_eq_sum_arcIntegrals hv hva hrMin.le hmem_l.1 hmem_r.2 hdisj hr]
    rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hadj_lt.le]
  · intro l
    have hl : l.1 + 1 < (sortedCriticalRadii a rMin rMax).length := by
      have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega
    obtain ⟨hmem_l, hmem_r⟩ := adj_sortedCriticalRadii_mem_Icc hrlt hl
    obtain ⟨hadj_lt, hdisj⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
    exact intervalIntegrable_mul_volume_possiblePos_on_Ioo hv hva hrMin hmem_l.1 hmem_r.2 hdisj
      hadj_lt hfX_int

/-- Theorem 2, non-empty leaf `L_a ≠ ∅`: splitting
`P(L_{a, 0} ≠ ∅)` across critical-radius intervals `(r_l, r_{l+1})` into integrals of smooth
circular boundary arc integrals (`prior.tex:832`). -/
theorem prob_leafHitNonempty_eq_sum_sortedCriticalRadii_arcIntegrals
    {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {rad : Ω → ℝ} {fX : ℝ → ℝ} {rMin rMax : ℝ}
    (hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (fX r))
      env.measure)
    (hfX_int : Integrable fX) (hfX_nonneg : ∀ r, 0 ≤ fX r)
    (hfX_supp : ∀ r, r ∉ Set.Icc rMin rMax → fX r = 0)
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ r ∈ Set.Icc rMin rMax, nonEmptyPos a r ⊆ env.boundSet) :
    (env.measure (leafHitNonempty env.leaf 0 a)).toReal =
      (MeasureTheory.volume.real env.boundSet)⁻¹ *
        ∑ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
          let r_l := (sortedCriticalRadii a rMin rMax)[l.1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
          let r_r := (sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
          ∫ r in r_l..r_r, fX r *
            ∑ x ∈ a, by
              classical
              exact if h : (circleInterLabels a x r).Nonempty then
                let l₀ := Classical.choose h
                ∑ k ∈ nonEmptyActiveElementaryArcIndices a x l₀ r,
                  ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
                    (interAngle x l₀ r + arcEndAngle a x l₀ r k),
                  arcAreaIntegrand 1 x r t
              else if IsNonEmptyRelevantPoint a r (arcPoint x r 0) then
                ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand 1 x r t
              else 0 := by
  classical
  rw [prob_leafHitNonempty_eq_integral_volume_nonEmptyPos env hrMin hrlt hshape hrad hfX_int
    hfX_nonneg hfX_supp hsub]
  congr 1
  rw [intervalIntegral_sum_sortedCriticalRadii a hrlt]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : l.1 + 1 < (sortedCriticalRadii a rMin rMax).length := by
      have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega
    obtain ⟨hmem_l, hmem_r⟩ := adj_sortedCriticalRadii_mem_Icc hrlt hl
    obtain ⟨hadj_lt, hdisj⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
    rw [intervalIntegral.integral_of_le hadj_lt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ r in Set.Ioo (sortedCriticalRadii a rMin rMax)[l.1]
          (sortedCriticalRadii a rMin rMax)[l.1 + 1],
          fX r * MeasureTheory.volume.real (nonEmptyPos a r) =
        ∫ r in Set.Ioo (sortedCriticalRadii a rMin rMax)[l.1]
          (sortedCriticalRadii a rMin rMax)[l.1 + 1],
          fX r * ∑ x ∈ a,
            (if h : (circleInterLabels a x r).Nonempty then
              let l₀ := Classical.choose h
              ∑ k ∈ nonEmptyActiveElementaryArcIndices a x l₀ r,
                ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
                  (interAngle x l₀ r + arcEndAngle a x l₀ r k),
                arcAreaIntegrand 1 x r t
            else if IsNonEmptyRelevantPoint a r (arcPoint x r 0) then
              ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand 1 x r t
            else 0) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [volume_nonEmptyPos_eq_sum_arcIntegrals hrMin.le hmem_l.1 hmem_r.2 hdisj hr]
    rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hadj_lt.le]
  · intro l
    have hl : l.1 + 1 < (sortedCriticalRadii a rMin rMax).length := by
      have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega
    obtain ⟨hmem_l, hmem_r⟩ := adj_sortedCriticalRadii_mem_Icc hrlt hl
    obtain ⟨hadj_lt, hdisj⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
    exact intervalIntegrable_mul_volume_nonEmptyPos_on_Ioo hrMin hmem_l.1 hmem_r.2 hdisj
      hadj_lt hfX_int

private lemma intervalIntegrable_two_zpow_neg_one {r_l r_r : ℝ} (hl : 0 < r_l) (hle : r_l ≤ r_r) :
    IntervalIntegrable (fun r : ℝ ↦ (2 * r ^ (-3 : ℤ)) * r ^ 2) MeasureTheory.volume r_l r_r := by
  have hcont : ContinuousOn (fun r : ℝ ↦ (2 * r ^ (-3 : ℤ)) * r ^ 2) (Set.Icc r_l r_r) :=
    (continuousOn_const.mul ((continuousOn_zpow₀ (-3)).mono fun r hr ↦
      Set.mem_compl_singleton_iff.mpr (hl.trans_le (Set.mem_Icc.mp hr).1).ne')).mul
      (continuousOn_id.pow 2)
  exact hcont.intervalIntegrable_of_Icc hle

private lemma integral_two_zpow_neg_three_mul_sq {r_l r_r : ℝ} (hl : 0 < r_l) (hle : r_l ≤ r_r) :
    ∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * r ^ 2 = 2 * Real.log (r_r / r_l) := by
  have hr : 0 < r_r := hl.trans_le hle
  have hderiv : ∀ r ∈ Set.uIcc r_l r_r,
      HasDerivAt (fun t : ℝ ↦ 2 * Real.log t) ((2 * r ^ (-3 : ℤ)) * r ^ 2) r := fun r hm ↦ by
    rw [Set.uIcc_of_le hle] at hm
    have hrpos : 0 < r := hl.trans_le hm.1
    refine ((Real.hasDerivAt_log hrpos.ne').const_mul 2).congr_deriv ?_
    rw [zpow_neg]; norm_cast; field_simp [hrpos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_two_zpow_neg_one hl hle), ← mul_sub, Real.log_div hr.ne' hl.ne']

private lemma intervalIntegrable_two_zpow_neg_three_mul_arcAreaAntideriv
    {r_l r_r : ℝ} (hl : 0 < r_l) (hle : r_l ≤ r_r)
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) :
    IntervalIntegrable (fun r : ℝ ↦ (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r)
      MeasureTheory.volume r_l r_r := by
  have hsub : Set.Icc r_l r_r ⊆ Set.Ioi 0 := fun r hr ↦ Set.mem_Ioi.mpr (hl.trans_le hr.1)
  have hcont : ContinuousOn (fun r : ℝ ↦ (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r)
      (Set.Icc r_l r_r) :=
    (continuousOn_const.mul ((continuousOn_zpow₀ (-3)).mono fun r hr ↦
      Set.mem_compl_singleton_iff.mpr (hl.trans_le (Set.mem_Icc.mp hr).1).ne')).mul
      ((arcAreaAntideriv_continuousOn x y isPos).mono hsub)
  exact hcont.intervalIntegrable_of_Icc hle

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun r ↦ ∑ i ∈ s, f i r) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert x s hx ih =>
    have hfun : (fun r ↦ ∑ i ∈ insert x s, f i r) = fun r ↦ f x r + ∑ i ∈ s, f i r := by
      ext r; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ r in a..b, ∑ i ∈ s, f i r) = ∑ i ∈ s, ∫ r in a..b, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun r ↦ ∑ i ∈ insert x s, f i r) = fun r ↦ f x r + ∑ i ∈ s, f i r := by
      ext r; exact Finset.sum_insert hx
    rw [hfun, Finset.sum_insert hx,
      intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
        (intervalIntegrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Power-law Fubini reduction on `(rMin, rMax)`: transforms `inclusionProb env 0 a v` into a
sum over adjacent critical-radius intervals `(r_l, r_{l+1})` of branch-wrap logarithms and
radius integrals `∫ r in r_l..r_{l+1}, 2 * r ^ (-3 : ℤ) * arcAreaAntideriv x y isPos r`
(`prior.tex:1059-1071`). -/
theorem inclusionProb_powerLaw_eq_sum_antideriv_integrals
    {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {rad : Ω → ℝ} {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad
      (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (powerLawDensity rMin rMax r))
      env.measure)
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (hva : v ⊆ a)
    (hsub : ∀ r ∈ Set.Icc rMin rMax, possiblePos a v r ⊆ env.boundSet) :
    inclusionProb env 0 a v =
      (MeasureTheory.volume.real env.boundSet * (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2))⁻¹ *
        ∑ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
          let r_l := (sortedCriticalRadii a rMin rMax)[l.1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
          let r_r := (sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
          let r_m := (r_l + r_r) / 2
          2 * Real.pi * (possiblePosWrapCount a v r_m : ℝ) * Real.log (r_r / r_l) +
            ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
              relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos *
                ∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r := by
  obtain ⟨hfX_int, _⟩ := integral_powerLawDensity_eq_one hrMin hrlt
  rw [inclusionProb_eq_integral_volume_possiblePos env hrMin hrlt hshape hrad hfX_int
    (powerLawDensity_nonneg hrMin hrlt) (fun _ h ↦ powerLawDensity_of_notMem h) hv hva hsub]
  rw [intervalIntegral_sum_sortedCriticalRadii a hrlt]
  · have hterm : ∀ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
        (∫ r in ((sortedCriticalRadii a rMin rMax)[l.1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega))..
          ((sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)),
          powerLawDensity rMin rMax r * MeasureTheory.volume.real (possiblePos a v r)) =
        (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)⁻¹ *
          (let r_l := (sortedCriticalRadii a rMin rMax)[l.1]'(by
              have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
            let r_r := (sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
              have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
            let r_m := (r_l + r_r) / 2
            2 * Real.pi * (possiblePosWrapCount a v r_m : ℝ) * Real.log (r_r / r_l) +
              ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
                relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos *
                  ∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r) := by
      intro l
      have hl : l.1 + 1 < (sortedCriticalRadii a rMin rMax).length := by
        have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega
      obtain ⟨hmem_l, hmem_r⟩ := adj_sortedCriticalRadii_mem_Icc hrlt hl
      obtain ⟨hadj_lt, hdisj⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
      set r_l := (sortedCriticalRadii a rMin rMax)[l.1]
      set r_r := (sortedCriticalRadii a rMin rMax)[l.1 + 1]
      set r_m := (r_l + r_r) / 2
      have hr_l_pos : 0 < r_l := hrMin.trans_le hmem_l.1
      rw [intervalIntegral.integral_of_le hadj_lt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ r in Set.Ioo r_l r_r,
            powerLawDensity rMin rMax r * MeasureTheory.volume.real (possiblePos a v r) =
          ∫ r in Set.Ioo r_l r_r,
            (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)⁻¹ *
              (((possiblePosWrapCount a v r_m : ℝ) * Real.pi) * ((2 * r ^ (-3 : ℤ)) * r ^ 2) +
                ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
                  (relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos) *
                    ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hr_icc : r ∈ Set.Icc rMin rMax :=
          ⟨hmem_l.1.trans hr.1.le, hr.2.le.trans hmem_r.2⟩
        rw [powerLawDensity_of_mem hr_icc,
          volume_possiblePos_eq_const_on_Ioo hv hva hrMin.le hmem_l.1 hmem_r.2 hdisj hadj_lt hr,
          mul_add, mul_add]
        congr 1
        · ring
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun isPos _ ↦ by ring
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hadj_lt.le, intervalIntegral.integral_const_mul]
      congr 1
      have h1 : IntervalIntegrable (fun r : ℝ ↦
          ((possiblePosWrapCount a v r_m : ℝ) * Real.pi) * ((2 * r ^ (-3 : ℤ)) * r ^ 2))
          MeasureTheory.volume r_l r_r :=
        (intervalIntegrable_two_zpow_neg_one hr_l_pos hadj_lt.le).const_mul _
      have hint_term : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool),
          IntervalIntegrable (fun r : ℝ ↦
            (relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos) *
              ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r))
            MeasureTheory.volume r_l r_r := fun x y isPos ↦
        (intervalIntegrable_two_zpow_neg_three_mul_arcAreaAntideriv
          hr_l_pos hadj_lt.le x y isPos).const_mul _
      have h2 : IntervalIntegrable (fun r : ℝ ↦
          ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
            (relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos) *
              ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r))
          MeasureTheory.volume r_l r_r :=
        intervalIntegrable_finset_sum_aux a fun x _ ↦
          intervalIntegrable_finset_sum_aux a fun y _ ↦
            intervalIntegrable_finset_sum_aux Finset.univ fun isPos _ ↦ hint_term x y isPos
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        integral_two_zpow_neg_three_mul_sq hr_l_pos hadj_lt.le]
      congr 1
      · ring
      · rw [intervalIntegral_finset_sum_aux a fun x _ ↦
          intervalIntegrable_finset_sum_aux a fun y _ ↦
            intervalIntegrable_finset_sum_aux Finset.univ fun isPos _ ↦ hint_term x y isPos]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [intervalIntegral_finset_sum_aux a fun y _ ↦
          intervalIntegrable_finset_sum_aux Finset.univ fun isPos _ ↦ hint_term x y isPos]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [intervalIntegral_finset_sum_aux Finset.univ fun isPos _ ↦ hint_term x y isPos]
        refine Finset.sum_congr rfl fun isPos _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum, ← mul_assoc, mul_inv_rev,
      mul_comm (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)⁻¹]
  · intro l
    have hl : l.1 + 1 < (sortedCriticalRadii a rMin rMax).length := by
      have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega
    obtain ⟨hmem_l, hmem_r⟩ := adj_sortedCriticalRadii_mem_Icc hrlt hl
    obtain ⟨hadj_lt, hdisj⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
    exact intervalIntegrable_mul_volume_possiblePos_on_Ioo hv hva hrMin hmem_l.1 hmem_r.2 hdisj
      hadj_lt hfX_int

/-- Non-empty power-law Fubini reduction on `(rMin, rMax)`: transforms `(env.measure
(leafHitNonempty env.leaf 0 a)).toReal` into a sum over adjacent critical-radius intervals
`(r_l, r_{l+1})` of branch-wrap logarithms and radius integrals of `arcAreaAntideriv`. -/
theorem prob_leafHitNonempty_powerLaw_eq_sum_antideriv_integrals
    {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {rad : Ω → ℝ} {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad
      (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (powerLawDensity rMin rMax r))
      env.measure)
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ r ∈ Set.Icc rMin rMax, nonEmptyPos a r ⊆ env.boundSet) :
    (env.measure (leafHitNonempty env.leaf 0 a)).toReal =
      (MeasureTheory.volume.real env.boundSet * (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2))⁻¹ *
        ∑ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
          let r_l := (sortedCriticalRadii a rMin rMax)[l.1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
          let r_r := (sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
          let r_m := (r_l + r_r) / 2
          2 * Real.pi * (nonEmptyPosWrapCount a r_m : ℝ) * Real.log (r_r / r_l) +
            ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
              nonEmptyRelevantCircleInterBool a r_m x y isPos * nonEmptyBoundaryOrientSign isPos *
                ∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r := by
  obtain ⟨hfX_int, _⟩ := integral_powerLawDensity_eq_one hrMin hrlt
  rw [prob_leafHitNonempty_eq_integral_volume_nonEmptyPos env hrMin hrlt hshape hrad hfX_int
    (powerLawDensity_nonneg hrMin hrlt) (fun _ h ↦ powerLawDensity_of_notMem h) hsub]
  rw [intervalIntegral_sum_sortedCriticalRadii a hrlt]
  · have hterm : ∀ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
        (∫ r in ((sortedCriticalRadii a rMin rMax)[l.1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega))..
          ((sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
            have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)),
          powerLawDensity rMin rMax r * MeasureTheory.volume.real (nonEmptyPos a r)) =
        (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)⁻¹ *
          (let r_l := (sortedCriticalRadii a rMin rMax)[l.1]'(by
              have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
            let r_r := (sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
              have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)
            let r_m := (r_l + r_r) / 2
            2 * Real.pi * (nonEmptyPosWrapCount a r_m : ℝ) * Real.log (r_r / r_l) +
              ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
                nonEmptyRelevantCircleInterBool a r_m x y isPos * nonEmptyBoundaryOrientSign isPos *
                  ∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r) := by
      intro l
      have hl : l.1 + 1 < (sortedCriticalRadii a rMin rMax).length := by
        have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega
      obtain ⟨hmem_l, hmem_r⟩ := adj_sortedCriticalRadii_mem_Icc hrlt hl
      obtain ⟨hadj_lt, hdisj⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
      set r_l := (sortedCriticalRadii a rMin rMax)[l.1]
      set r_r := (sortedCriticalRadii a rMin rMax)[l.1 + 1]
      set r_m := (r_l + r_r) / 2
      have hr_l_pos : 0 < r_l := hrMin.trans_le hmem_l.1
      rw [intervalIntegral.integral_of_le hadj_lt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ r in Set.Ioo r_l r_r,
            powerLawDensity rMin rMax r * MeasureTheory.volume.real (nonEmptyPos a r) =
          ∫ r in Set.Ioo r_l r_r,
            (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)⁻¹ *
              (((nonEmptyPosWrapCount a r_m : ℝ) * Real.pi) * ((2 * r ^ (-3 : ℤ)) * r ^ 2) +
                ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
                  (nonEmptyRelevantCircleInterBool a r_m x y isPos *
                    nonEmptyBoundaryOrientSign isPos) *
                    ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hr_icc : r ∈ Set.Icc rMin rMax :=
          ⟨hmem_l.1.trans hr.1.le, hr.2.le.trans hmem_r.2⟩
        rw [powerLawDensity_of_mem hr_icc,
          volume_nonEmptyPos_eq_const_on_Ioo hrMin.le hmem_l.1 hmem_r.2 hdisj hadj_lt hr,
          mul_add, mul_add]
        congr 1
        · ring
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun isPos _ ↦ by ring
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hadj_lt.le, intervalIntegral.integral_const_mul]
      congr 1
      have h1 : IntervalIntegrable (fun r : ℝ ↦
          ((nonEmptyPosWrapCount a r_m : ℝ) * Real.pi) * ((2 * r ^ (-3 : ℤ)) * r ^ 2))
          MeasureTheory.volume r_l r_r :=
        (intervalIntegrable_two_zpow_neg_one hr_l_pos hadj_lt.le).const_mul _
      have hint_term : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool),
          IntervalIntegrable (fun r : ℝ ↦
            (nonEmptyRelevantCircleInterBool a r_m x y isPos *
              nonEmptyBoundaryOrientSign isPos) *
              ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r))
            MeasureTheory.volume r_l r_r := fun x y isPos ↦
        (intervalIntegrable_two_zpow_neg_three_mul_arcAreaAntideriv
          hr_l_pos hadj_lt.le x y isPos).const_mul _
      have h2 : IntervalIntegrable (fun r : ℝ ↦
          ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
            (nonEmptyRelevantCircleInterBool a r_m x y isPos *
              nonEmptyBoundaryOrientSign isPos) *
              ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r))
          MeasureTheory.volume r_l r_r :=
        intervalIntegrable_finset_sum_aux a fun x _ ↦
          intervalIntegrable_finset_sum_aux a fun y _ ↦
            intervalIntegrable_finset_sum_aux Finset.univ fun isPos _ ↦ hint_term x y isPos
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        integral_two_zpow_neg_three_mul_sq hr_l_pos hadj_lt.le]
      congr 1
      · ring
      · rw [intervalIntegral_finset_sum_aux a fun x _ ↦
          intervalIntegrable_finset_sum_aux a fun y _ ↦
            intervalIntegrable_finset_sum_aux Finset.univ fun isPos _ ↦ hint_term x y isPos]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [intervalIntegral_finset_sum_aux a fun y _ ↦
          intervalIntegrable_finset_sum_aux Finset.univ fun isPos _ ↦ hint_term x y isPos]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [intervalIntegral_finset_sum_aux Finset.univ fun isPos _ ↦ hint_term x y isPos]
        refine Finset.sum_congr rfl fun isPos _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum, ← mul_assoc, mul_inv_rev,
      mul_comm (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)⁻¹]
  · intro l
    have hl : l.1 + 1 < (sortedCriticalRadii a rMin rMax).length := by
      have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega
    obtain ⟨hmem_l, hmem_r⟩ := adj_sortedCriticalRadii_mem_Icc hrlt hl
    obtain ⟨hadj_lt, hdisj⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
    exact intervalIntegrable_mul_volume_nonEmptyPos_on_Ioo hrMin hmem_l.1 hmem_r.2 hdisj
      hadj_lt hfX_int

end LeafProbabilityTheorem

end Papers.arxiv_2512_05539
