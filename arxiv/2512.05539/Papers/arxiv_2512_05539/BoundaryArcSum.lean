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

public import Papers.arxiv_2512_05539.BoundaryArcDecomposition

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Boundary Arc Sum Decomposition and Vertex Cancellation

Formalization of the reduction of the horizontal-slice boundary integral on each critical-radius
interval `(r_l, r_{l+1})` into a sum over smooth active elementary circular boundary arcs for
`possiblePos a v r` and `nonEmptyPos a r` (Theorem 2), proving that all endpoint
slice-correction terms `(1/2) p₀ p₁` cancel pairwise across intersecting circles via
`circleInterPointSigned_swap` and `boundaryOrientSign_swap`.

## Main declarations

* `relInterAngle_getElem_zero`, `orderedInterLabels_length_ge_two`,
  `arcPoint_isRelevantPoint_iff_arcMidpoint`: local arc relevance equivalence and non-degeneracy of
  the cyclic intersection list.
* `volume_possiblePos_eq_sum_arcIntegrals`, `volume_nonEmptyPos_eq_sum_arcIntegrals`: exact area
  of `possiblePos a v r` and `nonEmptyPos a r` as sums of `arcAreaIntegrand` integrals over
  active elementary circular subcurves on `(r_l, r_{l+1})`.

## Source correspondence

* Section 3.1.2 (`prior.tex`): Theorem 2 (`prior.tex:818-835`, `887-891`),
  Proposition 1 endpoint cancellation (`prior.tex:972-976`, `1051-1065`).
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace

/-! ### Elementary arc adjacency, vertex signs, and pairwise cancellation -/

section BoundaryArcSum

private lemma hasDerivAt_half_prod_arcPoint (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (c / 2) * ((arcPoint x r u) 0 * (arcPoint x r u) 1))
      (c * (arcPoint x r t) 0 * (r * Real.cos t) - arcAreaIntegrand c x r t) t := by
  have hfun : (fun u : ℝ ↦ (c / 2) * ((arcPoint x r u) 0 * (arcPoint x r u) 1)) =
      fun u ↦ (c / 2) * ((x 0 + r * Real.cos u) * (x 1 + r * Real.sin u)) := by
    ext u
    simp only [arcPoint_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one]
  have hd0 : HasDerivAt (fun u : ℝ ↦ x 0 + r * Real.cos u) (-(r * Real.sin t)) t :=
    (((Real.hasDerivAt_cos t).const_mul r).const_add (x 0)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun u : ℝ ↦ x 1 + r * Real.sin u) (r * Real.cos t) t :=
    ((Real.hasDerivAt_sin t).const_mul r).const_add (x 1)
  have hprod : HasDerivAt (fun u : ℝ ↦ (c / 2) * ((x 0 + r * Real.cos u) * (x 1 + r * Real.sin u)))
      ((c / 2) * (-(r * Real.sin t) * (x 1 + r * Real.sin t) +
        (x 0 + r * Real.cos t) * (r * Real.cos t))) t :=
    (hd0.mul hd1).const_mul (c / 2)
  rw [hfun]
  refine hprod.congr_deriv ?_
  rw [arcAreaIntegrand_eq_trig]
  simp only [arcPoint_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.unitDir_apply_zero]
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  linear_combination -(c / 2) * r ^ 2 * htrig

private lemma integral_slice_sub_arcAreaIntegrand (c : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (r a b : ℝ) :
    (∫ t in a..b, c * (arcPoint x r t) 0 * (r * Real.cos t)) -
        (∫ t in a..b, arcAreaIntegrand c x r t) =
      (c / 2) * ((arcPoint x r b) 0 * (arcPoint x r b) 1 -
        (arcPoint x r a) 0 * (arcPoint x r a) 1) := by
  have h0 : ∀ t : ℝ, (arcPoint x r t) 0 = x 0 + r * Real.cos t := fun t ↦ by
    simp [arcPoint_def, EuclideanGeometry.unitDir_apply_zero]
  have hint1 : IntervalIntegrable (fun t ↦ c * (arcPoint x r t) 0 * (r * Real.cos t)) volume a b :=
    Continuous.intervalIntegrable (by simp_rw [h0]; fun_prop) _ _
  have hint2 : IntervalIntegrable (fun t ↦ arcAreaIntegrand c x r t) volume a b := by
    have hfun : (fun t ↦ arcAreaIntegrand c x r t) =
        fun t ↦ (c / 2) * (r ^ 2 + r * (x 0 * Real.cos t + x 1 * Real.sin t)) := by
      ext t; rw [arcAreaIntegrand_eq_trig]
    exact Continuous.intervalIntegrable (by rw [hfun]; fun_prop) _ _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hint_diff : IntervalIntegrable
      (fun t ↦ c * (arcPoint x r t) 0 * (r * Real.cos t) - arcAreaIntegrand c x r t)
      volume a b := hint1.sub hint2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_half_prod_arcPoint c x r t) hint_diff]
  ring

lemma relInterAngle_getElem_zero {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {l₀ : EuclideanSpace ℝ (Fin 2) × Bool} {r : ℝ}
    (hl₀ : l₀ ∈ circleInterLabels a x r)
    (hinj : Set.InjOn (fun l ↦ relInterAngle x l₀ l r) (circleInterLabels a x r)) :
    0 < (orderedInterLabels a x l₀ r).length ∧
      ∃ hlen : 0 < (orderedInterLabels a x l₀ r).length,
        (orderedInterLabels a x l₀ r)[0]'hlen = l₀ := by
  let L := orderedInterLabels a x l₀ r
  have hmem0 : l₀ ∈ L := (mem_orderedInterLabels_iff hinj).mpr hl₀
  have hlen : 0 < L.length := List.length_pos_of_mem hmem0
  refine ⟨hlen, hlen, ?_⟩
  rcases List.mem_iff_getElem.mp hmem0 with ⟨j, hj, hjl⟩
  have hsort : (L.map (fun l ↦ relInterAngle x l₀ l r)).SortedLT := by
    dsimp only [L]; rw [map_relInterAngle_orderedInterLabels]; exact Finset.sortedLT_sort _
  have hle : relInterAngle x l₀ (L[0]'hlen) r ≤ relInterAngle x l₀ (L[j]'hj) r :=
    getElem_le_of_map_sortedLT hsort hlen hj (Nat.zero_le j)
  rw [hjl, relInterAngle_self, relInterAngle_def] at hle
  have hge := (wrapAngleZeroTwoPi_mem_Ico
    (interAngle x (L[0]'hlen) r - interAngle x l₀ r)).1
  have hzero : relInterAngle x l₀ (L[0]'hlen) r = relInterAngle x l₀ l₀ r := by
    rw [relInterAngle_self, relInterAngle_def]; exact le_antisymm hle hge
  exact hinj (orderedInterLabels_mem_set (List.getElem_mem hlen)) hl₀ hzero

lemma orderedInterLabels_length_ge_two {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ : EuclideanSpace ℝ (Fin 2) × Bool}
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) (hl₀ : l₀ ∈ circleInterLabels a x r) :
    2 ≤ (orderedInterLabels a x l₀ r).length := by
  let L := orderedInterLabels a x l₀ r
  have hinj := relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀
  have hsort : (L.map (fun l ↦ relInterAngle x l₀ l r)).SortedLT := by
    dsimp only [L]; rw [map_relInterAngle_orderedInterLabels]; exact Finset.sortedLT_sort _
  have hnd : L.Nodup := List.Nodup.of_map _ hsort.nodup
  have hlen_card : L.length = (circleInterLabels a x r).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext l
    exact (List.mem_toFinset).trans (mem_orderedInterLabels_iff hinj)
  have hpair : (l₀.1, !l₀.2) ∈ circleInterLabels a x r :=
    mem_circleInterLabels_iff.mpr (by simpa using mem_circleInterLabels_iff.mp hl₀)
  have hne : l₀ ≠ (l₀.1, !l₀.2) := by
    cases hb : l₀.2 <;> intro heq <;>
      have h2 := congrArg Prod.snd heq <;> simp [hb] at h2
  have hcard2 : 2 ≤ (circleInterLabels a x r).card :=
    Finset.one_lt_card.mpr ⟨l₀, hl₀, (l₀.1, !l₀.2), hpair, hne⟩
  dsimp only [L] at hlen_card
  omega

private lemma interPoint_dist_y_sign_near {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y)
    {r : ℝ} (hr : 0 < r) (hlt : dist x y < 2 * r) (isPos : Bool) :
    let α := paperAngle x y
    let β := halfChordAngle x y r
    let t₀ := if isPos then α + β else α - β
    (∀ ε ∈ Set.Ioo 0 (min β (Real.pi - β)),
      if isPos then r < dist (arcPoint x r (t₀ + ε)) y
      else dist (arcPoint x r (t₀ + ε)) y < r) ∧
    (∀ ε ∈ Set.Ioo 0 (min β (Real.pi - β)),
      if isPos then dist (arcPoint x r (t₀ - ε)) y < r
      else r < dist (arcPoint x r (t₀ - ε)) y) := by
  intro α β t₀
  have hβ : β ∈ Set.Ioo 0 (Real.pi / 2) := halfChordAngle_mem_Ioo hne hr hlt
  have hcos_β : Real.cos β = dist x y / (2 * r) := by
    have hnn : 0 ≤ dist x y / (2 * r) := div_nonneg dist_nonneg (by positivity)
    dsimp only [β]
    rw [halfChordAngle_def]
    exact Real.cos_arccos (by linarith) ((div_le_one (by linarith)).mpr hlt.le)
  have hcos_pos : 0 < Real.cos β := by
    rw [hcos_β]; exact div_pos (dist_pos.mpr hne) (by linarith)
  have hsq_id : ∀ t : ℝ, dist (arcPoint x r t) y ^ 2 =
      r ^ 2 + 4 * r ^ 2 * Real.cos β * (Real.cos β - Real.cos (t - α)) := fun t ↦ by
    have hyx : y - x = (2 * r * Real.cos β) • EuclideanGeometry.unitDir α := by
      rw [hcos_β, show 2 * r * (dist x y / (2 * r)) = dist x y by field_simp [hr.ne']]
      exact sub_eq_dist_smul_unitDir_paperAngle hne
    have hdiff : arcPoint x r t - y =
        r • EuclideanGeometry.unitDir t - (2 * r * Real.cos β) • EuclideanGeometry.unitDir α := by
      rw [arcPoint_def, ← hyx]; abel
    rw [dist_eq_norm, hdiff, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (mul_nonneg (by linarith) hcos_pos.le),
      EuclideanGeometry.norm_unitDir, EuclideanGeometry.norm_unitDir, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir]
    ring
  have hlt_of_gt : ∀ t : ℝ, Real.cos β < Real.cos (t - α) → dist (arcPoint x r t) y < r := by
    intro t ht
    rw [← sq_lt_sq₀ dist_nonneg hr.le, hsq_id]
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hr)) hcos_pos]
  have hgt_of_lt : ∀ t : ℝ, Real.cos (t - α) < Real.cos β → r < dist (arcPoint x r t) y := by
    intro t ht
    rw [← sq_lt_sq₀ hr.le dist_nonneg, hsq_id]
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hr)) hcos_pos]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hε_β : ε < β := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_pi : ε < Real.pi - β := lt_of_lt_of_le hε.2 (min_le_right _ _)
    cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte] at t₀ ⊢
      refine hlt_of_gt _ ?_
      rw [show t₀ + ε - α = -(β - ε) by dsimp [t₀]; ring, Real.cos_neg]
      exact Real.strictAntiOn_cos
        ⟨by linarith [hε_β], by linarith [hβ.2, hε.1, Real.pi_pos]⟩
        ⟨hβ.1.le, by linarith [hβ.2, Real.pi_pos]⟩ (by linarith [hε.1])
    · simp only [↓reduceIte] at t₀ ⊢
      refine hgt_of_lt _ ?_
      rw [show t₀ + ε - α = β + ε by dsimp [t₀]; ring]
      exact Real.strictAntiOn_cos
        ⟨hβ.1.le, by linarith [hβ.2, Real.pi_pos]⟩
        ⟨by linarith [hβ.1, hε.1], by linarith [hε_pi]⟩ (by linarith [hε.1])
  · have hε_β : ε < β := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_pi : ε < Real.pi - β := lt_of_lt_of_le hε.2 (min_le_right _ _)
    cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte] at t₀ ⊢
      refine hgt_of_lt _ ?_
      rw [show t₀ - ε - α = -(β + ε) by dsimp [t₀]; ring, Real.cos_neg]
      exact Real.strictAntiOn_cos
        ⟨hβ.1.le, by linarith [hβ.2, Real.pi_pos]⟩
        ⟨by linarith [hβ.1, hε.1], by linarith [hε_pi]⟩ (by linarith [hε.1])
    · simp only [↓reduceIte] at t₀ ⊢
      refine hlt_of_gt _ ?_
      rw [show t₀ - ε - α = β - ε by dsimp [t₀]; ring]
      exact Real.strictAntiOn_cos
        ⟨by linarith [hε_β], by linarith [hβ.2, hε.1, Real.pi_pos]⟩
        ⟨hβ.1.le, by linarith [hβ.2, Real.pi_pos]⟩ (by linarith [hε.1])

private lemma prevIdx_succ_eq_self (m k : ℕ) (hk : k < m) :
    (let p := if k = 0 then m - 1 else k - 1; if p + 1 < m then p + 1 else 0) = k := by
  dsimp only; split_ifs <;> omega

private lemma nextIdx_prev_eq_self (m k : ℕ) (hm : 2 ≤ m) (hk : k < m) :
    (let n := if k + 1 < m then k + 1 else 0; if n = 0 then m - 1 else n - 1) = k := by
  dsimp only
  by_cases hk1 : k + 1 < m
  · simp [hk1]
  · rw [ite_eq_right hk1]; simp; omega

lemma arcPoint_isRelevantPoint_iff_arcMidpoint {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (hva : v ⊆ a) {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ : EuclideanSpace ℝ (Fin 2) × Bool}
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) {k : ℕ}
    (hk : k < (orderedInterLabels a x l₀ r).length) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (arcStartAngle a x l₀ r k) (arcEndAngle a x l₀ r k)) :
    IsRelevantPoint a v r (arcPoint x r (interAngle x l₀ r + φ)) ↔
      IsRelevantPoint a v r (arcMidpoint a x l₀ r k) := by
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  have hinj := relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀
  constructor
  · intro hrel
    rw [isRelevantPoint_iff] at hrel
    have hfront : arcPoint x r (interAngle x l₀ r + φ) ∈ frontier (possiblePos a v r) :=
      arcPoint_mem_frontier_possiblePos hx hrpos
        (fun y hyv hyx ↦ lt_of_le_of_ne (hrel.1 y hyv)
          (arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr hinj hk hφ (hva hyv) hyx))
        (fun y hyav hyx ↦ lt_of_le_of_ne (hrel.2 y hyav)
          (arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr hinj hk hφ
            (Finset.mem_sdiff.mp hyav).1 hyx).symm)
    exact (arcPoint_mem_frontier_possiblePos_iff_arcMidpoint hva hrMin hlo hhi hdisj hx hr hk
      hφ).mp hfront
  · intro hmid
    have hfront := (arcPoint_mem_frontier_possiblePos_iff_arcMidpoint hva hrMin hlo hhi hdisj
      hx hr hk hφ).mpr hmid
    exact isRelevantPoint_of_mem_frontier_possiblePos hfront

lemma arcPoint_isNonEmptyRelevantPoint_iff_arcMidpoint
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ : EuclideanSpace ℝ (Fin 2) × Bool}
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) {k : ℕ}
    (hk : k < (orderedInterLabels a x l₀ r).length) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (arcStartAngle a x l₀ r k) (arcEndAngle a x l₀ r k)) :
    IsNonEmptyRelevantPoint a r (arcPoint x r (interAngle x l₀ r + φ)) ↔
      IsNonEmptyRelevantPoint a r (arcMidpoint a x l₀ r k) := by
  have heq := arcPoint_isRelevantPoint_iff_arcMidpoint (Finset.empty_subset a) hrMin hlo hhi hdisj
    hx hr hk hφ
  simpa [isRelevantPoint_iff, isNonEmptyRelevantPoint_iff] using heq

private lemma activeArc_adjacent_equiv {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ : EuclideanSpace ℝ (Fin 2) × Bool}
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) (hl₀ : l₀ ∈ circleInterLabels a x r)
    {j : ℕ} (hj : j < (orderedInterLabels a x l₀ r).length) :
    let L := orderedInterLabels a x l₀ r
    let l := L[j]'hj
    let p := interPoint x l r
    let jPrev := if j = 0 then L.length - 1 else j - 1
    (IsRelevantPoint a v r (arcMidpoint a x l₀ r j) ↔
      IsRelevantPoint a v r p ∧ ((l.2 = true ∧ l.1 ∉ v) ∨ (l.2 = false ∧ l.1 ∈ v))) ∧
    (IsRelevantPoint a v r (arcMidpoint a x l₀ r jPrev) ↔
      IsRelevantPoint a v r p ∧ ((l.2 = true ∧ l.1 ∈ v) ∨ (l.2 = false ∧ l.1 ∉ v))) := by
  intro L l p jPrev
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  have hinj := relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀
  have hlen2 : 2 ≤ L.length := orderedInterLabels_length_ge_two hrMin hlo hhi hdisj hx hr hl₀
  have hjPrev : jPrev < (orderedInterLabels a x l₀ r).length := by
    change (if j = 0 then L.length - 1 else j - 1) < L.length
    dsimp only [L] at *; split_ifs <;> omega
  have hl_mem := orderedInterLabels_mem_set (List.getElem_mem hj)
  rcases mem_activePartners_iff.mp (mem_circleInterLabels_iff.mp hl_mem) with ⟨hy, hyx, hlt⟩
  let θ₀ := interAngle x l₀ r
  let α := paperAngle x l.1
  let β := halfChordAngle x l.1 r
  have hβ : β ∈ Set.Ioo 0 (Real.pi / 2) :=
    halfChordAngle_mem_Ioo hyx.symm hrpos hlt
  have hbd_j := arcStartAngle_lt_arcEndAngle hj
  have hbd_prev := arcStartAngle_lt_arcEndAngle hjPrev
  have hgap_j_pos : 0 < arcEndAngle a x l₀ r j - arcStartAngle a x l₀ r j :=
    sub_pos.mpr hbd_j.2.1
  have hgap_prev_pos : 0 < arcEndAngle a x l₀ r jPrev - arcStartAngle a x l₀ r jPrev :=
    sub_pos.mpr hbd_prev.2.1
  let δ := min (min (arcEndAngle a x l₀ r j - arcStartAngle a x l₀ r j)
      (arcEndAngle a x l₀ r jPrev - arcStartAngle a x l₀ r jPrev))
    (min β (Real.pi - β)) / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact half_pos (lt_min (lt_min hgap_j_pos hgap_prev_pos)
      (lt_min hβ.1 (by linarith [hβ.2])))
  have hδ_β : δ ∈ Set.Ioo 0 (min β (Real.pi - β)) := ⟨hδ_pos, by
    have hm := min_le_right (min (arcEndAngle a x l₀ r j - arcStartAngle a x l₀ r j)
      (arcEndAngle a x l₀ r jPrev - arcStartAngle a x l₀ r jPrev)) (min β (Real.pi - β))
    dsimp [δ]; linarith [lt_min hβ.1 (by linarith [hβ.2] : 0 < Real.pi - β)]⟩
  have hδ_j : δ < arcEndAngle a x l₀ r j - arcStartAngle a x l₀ r j := by
    have h1 := min_le_left (arcEndAngle a x l₀ r j - arcStartAngle a x l₀ r j)
      (arcEndAngle a x l₀ r jPrev - arcStartAngle a x l₀ r jPrev)
    have h2 := min_le_left (min (arcEndAngle a x l₀ r j - arcStartAngle a x l₀ r j)
      (arcEndAngle a x l₀ r jPrev - arcStartAngle a x l₀ r jPrev)) (min β (Real.pi - β))
    dsimp [δ]; linarith
  have hδ_prev : δ < arcEndAngle a x l₀ r jPrev - arcStartAngle a x l₀ r jPrev := by
    have h1 := min_le_right (arcEndAngle a x l₀ r j - arcStartAngle a x l₀ r j)
      (arcEndAngle a x l₀ r jPrev - arcStartAngle a x l₀ r jPrev)
    have h2 := min_le_left (min (arcEndAngle a x l₀ r j - arcStartAngle a x l₀ r j)
      (arcEndAngle a x l₀ r jPrev - arcStartAngle a x l₀ r jPrev)) (min β (Real.pi - β))
    dsimp [δ]; linarith
  have hnear := interPoint_dist_y_sign_near hyx.symm hrpos hlt l.2
  have hp_x : dist p x = r := by
    rw [show p = circleInterPointSigned x l.1 r l.2 from interPoint_eq_signed x l r]
    exact dist_circleInterPointSigned_left l.2 hyx.symm hrpos hlt.le
  have hp_y : dist p l.1 = r := by
    rw [show p = circleInterPointSigned x l.1 r l.2 from interPoint_eq_signed x l r]
    exact dist_circleInterPointSigned_right l.2 hyx.symm hrpos hlt.le
  have hp_other : ∀ z ∈ a, z ≠ x → z ≠ l.1 → dist p z ≠ r := fun z hza hzx hzy hEq ↦
    no_three_cospherical_on_Ioo hlo hhi hdisj hx hy hza hyx.symm hzx.symm hzy.symm hr
      ⟨p, hp_x, hp_y, hEq⟩
  have hn_wrap_j :
      ∃ n : ℤ, θ₀ + arcStartAngle a x l₀ r j = interAngle x l r + n * (2 * Real.pi) := by
    refine ⟨-⌊(interAngle x l r - θ₀) / (2 * Real.pi)⌋, ?_⟩
    rw [arcStartAngle_def, dite_eq_left hj, relInterAngle_def, wrapAngleZeroTwoPi_def]
    dsimp only [l, θ₀]; push_cast; ring
  rcases hn_wrap_j with ⟨n_j, hn_j⟩
  have harc_j_shift : ∀ ε : ℝ,
      arcPoint x r (θ₀ + (arcStartAngle a x l₀ r j + ε)) =
        arcPoint x r (interAngle x l r + ε) := fun ε ↦ by
    rw [show θ₀ + (arcStartAngle a x l₀ r j + ε) =
        (interAngle x l r + ε) + (n_j : ℝ) * (2 * Real.pi) by linarith [hn_j]]
    simp only [arcPoint_def, EuclideanGeometry.unitDir_periodic.int_mul n_j _]
  have hnext_prev : arcEndAngle a x l₀ r jPrev =
      if j = 0 then 2 * Real.pi else arcStartAngle a x l₀ r j := by
    by_cases h0 : j = 0
    · subst h0
      have hjP_eq : jPrev = L.length - 1 := rfl
      have hnot : ¬ jPrev + 1 < (orderedInterLabels a x l₀ r).length := by
        rw [hjP_eq]; dsimp only [L]; omega
      rw [arcEndAngle_def, dite_eq_right hnot, ite_eq_left rfl]
    · have hjP_eq : jPrev = j - 1 := ite_eq_right h0
      have hjP1 : jPrev + 1 < (orderedInterLabels a x l₀ r).length := by
        rw [hjP_eq]; omega
      rw [arcEndAngle_def, dite_eq_left hjP1, arcStartAngle_def, dite_eq_left hj, ite_eq_right h0]
      congr 2; rw [hjP_eq]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
  have hwrap_prev :
      ∃ n : ℤ, θ₀ + arcEndAngle a x l₀ r jPrev = interAngle x l r + n * (2 * Real.pi) := by
    rw [hnext_prev]
    by_cases h0 : j = 0
    · subst h0
      obtain ⟨_, _, hL0⟩ := relInterAngle_getElem_zero hl₀ hinj
      have hl_eq : l = l₀ := by dsimp [l]; exact hL0
      refine ⟨1, ?_⟩
      simp [hl_eq, θ₀]
    · rw [ite_eq_right h0]
      exact ⟨n_j, by linarith [hn_j]⟩
  rcases hwrap_prev with ⟨n_prev, hn_prev⟩
  have harc_prev_shift : ∀ ε : ℝ,
      arcPoint x r (θ₀ + (arcEndAngle a x l₀ r jPrev - ε)) =
        arcPoint x r (interAngle x l r - ε) := fun ε ↦ by
    rw [show θ₀ + (arcEndAngle a x l₀ r jPrev - ε) =
        (interAngle x l r - ε) + (n_prev : ℝ) * (2 * Real.pi) by linarith [hn_prev]]
    simp only [arcPoint_def, EuclideanGeometry.unitDir_periodic.int_mul n_prev _]
  have hφ_j : arcStartAngle a x l₀ r j + δ ∈
      Set.Ioo (arcStartAngle a x l₀ r j) (arcEndAngle a x l₀ r j) :=
    ⟨by linarith, by linarith⟩
  have hφ_prev : arcEndAngle a x l₀ r jPrev - δ ∈
      Set.Ioo (arcStartAngle a x l₀ r jPrev) (arcEndAngle a x l₀ r jPrev) :=
    ⟨by linarith, by linarith⟩
  have hdist_j_y : if l.2 then r < dist (arcPoint x r (θ₀ + (arcStartAngle a x l₀ r j + δ))) l.1
      else dist (arcPoint x r (θ₀ + (arcStartAngle a x l₀ r j + δ))) l.1 < r := by
    rw [harc_j_shift]
    simpa [interAngle_def, circleInterAnglePos_def, circleInterAngleNeg_def] using hnear.1 δ hδ_β
  have hdist_prev_y :
      if l.2 then dist (arcPoint x r (θ₀ + (arcEndAngle a x l₀ r jPrev - δ))) l.1 < r
      else r < dist (arcPoint x r (θ₀ + (arcEndAngle a x l₀ r jPrev - δ))) l.1 := by
    rw [harc_prev_shift]
    simpa [interAngle_def, circleInterAnglePos_def, circleInterAngleNeg_def] using hnear.2 δ hδ_β
  have hsign_z_j : ∀ z ∈ a, z ≠ x → z ≠ l.1 →
      Real.sign (dist (arcPoint x r (θ₀ + (arcStartAngle a x l₀ r j + δ))) z - r) =
        Real.sign (dist p z - r) := fun z hza hzx hzy ↦ by
    have hcont : ContinuousOn (fun ε : ℝ ↦ dist (arcPoint x r (interAngle x l r + ε)) z - r)
        (Set.Icc 0 δ) :=
      ((continuous_id.dist continuous_const).comp_continuousOn (by
        simp_rw [arcPoint_def]
        exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ x) _).add
          ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ r) _).smul
            (continuous_unitDir.comp_continuousOn
              (continuousOn_const.add continuousOn_id))))).sub continuousOn_const
    have hne_icc : ∀ ε ∈ Set.Icc (0 : ℝ) δ,
        dist (arcPoint x r (interAngle x l r + ε)) z - r ≠ 0 := fun ε hε h0 ↦ by
      rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
      · rw [add_zero, ← interPoint_def] at h0; exact hp_other z hza hzx hzy (sub_eq_zero.mp h0)
      · rw [← harc_j_shift ε] at h0
        exact arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr hinj hj
          ⟨by linarith [hε_pos], by linarith [hε.2, hδ_j]⟩ hza hzx (sub_eq_zero.mp h0)
    have hconst : ∀ ε ∈ Set.Icc (0 : ℝ) δ,
        Real.sign (dist (arcPoint x r (interAngle x l r + ε)) z - r) =
          Real.sign (dist (arcPoint x r (interAngle x l r + 0)) z - r) := by
      intro ε hε
      rcases eq_or_lt_of_le hε.1 with rfl | hε_pos; · rfl
      by_contra hne_s
      have hsub : Set.Icc (0 : ℝ) ε ⊆ Set.Icc 0 δ := fun t ht ↦ ⟨ht.1, ht.2.trans hε.2⟩
      rcases lt_or_gt_of_ne (hne_icc 0 ⟨le_rfl, hδ_pos.le⟩) with h0n | h0p <;>
        rcases lt_or_gt_of_ne (hne_icc ε hε) with h1n | h1p
      · exact hne_s (by rw [Real.sign_of_neg h1n, Real.sign_of_neg h0n])
      · rcases intermediate_value_Icc hε_pos.le (hcont.mono hsub) ⟨h0n.le, h1p.le⟩ with
          ⟨c, hc, hfc⟩
        exact absurd hfc (hne_icc c (hsub hc))
      · rcases intermediate_value_Icc' hε_pos.le (hcont.mono hsub) ⟨h1n.le, h0p.le⟩ with
          ⟨c, hc, hfc⟩
        exact absurd hfc (hne_icc c (hsub hc))
      · exact hne_s (by rw [Real.sign_of_pos h1p, Real.sign_of_pos h0p])
    rw [harc_j_shift δ]
    dsimp only [p]; rw [interPoint_def]
    simpa only [add_zero] using hconst δ ⟨hδ_pos.le, le_rfl⟩
  have hsign_z_prev : ∀ z ∈ a, z ≠ x → z ≠ l.1 →
      Real.sign (dist (arcPoint x r (θ₀ + (arcEndAngle a x l₀ r jPrev - δ))) z - r) =
        Real.sign (dist p z - r) := fun z hza hzx hzy ↦ by
    have hcont : ContinuousOn (fun ε : ℝ ↦ dist (arcPoint x r (interAngle x l r - ε)) z - r)
        (Set.Icc 0 δ) :=
      ((continuous_id.dist continuous_const).comp_continuousOn (by
        simp_rw [arcPoint_def]
        exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ x) _).add
          ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ r) _).smul
            (continuous_unitDir.comp_continuousOn
              (continuousOn_const.sub continuousOn_id))))).sub continuousOn_const
    have hne_icc : ∀ ε ∈ Set.Icc (0 : ℝ) δ,
        dist (arcPoint x r (interAngle x l r - ε)) z - r ≠ 0 := fun ε hε h0 ↦ by
      rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
      · rw [sub_zero, ← interPoint_def] at h0; exact hp_other z hza hzx hzy (sub_eq_zero.mp h0)
      · rw [← harc_prev_shift ε] at h0
        exact arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr hinj hjPrev
          ⟨by linarith [hε.2, hδ_prev], by linarith [hε_pos]⟩ hza hzx (sub_eq_zero.mp h0)
    have hconst : ∀ ε ∈ Set.Icc (0 : ℝ) δ,
        Real.sign (dist (arcPoint x r (interAngle x l r - ε)) z - r) =
          Real.sign (dist (arcPoint x r (interAngle x l r - 0)) z - r) := by
      intro ε hε
      rcases eq_or_lt_of_le hε.1 with rfl | hε_pos; · rfl
      by_contra hne_s
      have hsub : Set.Icc (0 : ℝ) ε ⊆ Set.Icc 0 δ := fun t ht ↦ ⟨ht.1, ht.2.trans hε.2⟩
      rcases lt_or_gt_of_ne (hne_icc 0 ⟨le_rfl, hδ_pos.le⟩) with h0n | h0p <;>
        rcases lt_or_gt_of_ne (hne_icc ε hε) with h1n | h1p
      · exact hne_s (by rw [Real.sign_of_neg h1n, Real.sign_of_neg h0n])
      · rcases intermediate_value_Icc hε_pos.le (hcont.mono hsub) ⟨h0n.le, h1p.le⟩ with
          ⟨c, hc, hfc⟩
        exact absurd hfc (hne_icc c (hsub hc))
      · rcases intermediate_value_Icc' hε_pos.le (hcont.mono hsub) ⟨h1n.le, h0p.le⟩ with
          ⟨c, hc, hfc⟩
        exact absurd hfc (hne_icc c (hsub hc))
      · exact hne_s (by rw [Real.sign_of_pos h1p, Real.sign_of_pos h0p])
    rw [harc_prev_shift δ]
    dsimp only [p]; rw [interPoint_def]
    simpa only [sub_zero] using hconst δ ⟨hδ_pos.le, le_rfl⟩
  have hrel_step : ∀ (q : EuclideanSpace ℝ (Fin 2)),
      dist q x = r →
      (∀ z ∈ a, z ≠ x → z ≠ l.1 → Real.sign (dist q z - r) = Real.sign (dist p z - r)) →
      ((l.1 ∈ v → dist q l.1 < r) ∧ (l.1 ∉ v → r < dist q l.1)) →
      (IsRelevantPoint a v r q ↔ IsRelevantPoint a v r p) := fun q hqx hs hqy ↦ by
    simp only [isRelevantPoint_iff]
    refine ⟨fun hq ↦ ⟨fun z hzv ↦ ?_, fun z hzav ↦ ?_⟩,
      fun hp_rel ↦ ⟨fun z hzv ↦ ?_, fun z hzav ↦ ?_⟩⟩
    · rcases eq_or_ne z x with rfl | hzx; · exact hp_x.le
      rcases eq_or_ne z l.1 with rfl | hzy; · exact hp_y.le
      have hlt_q : dist q z < r := lt_of_le_of_ne (hq.1 z hzv) fun h1 ↦ by
        have hs0 := hs z (hva hzv) hzx hzy
        rw [h1, sub_self, Real.sign_zero] at hs0
        rcases lt_or_gt_of_ne (hp_other z (hva hzv) hzx hzy) with h | h
        · rw [Real.sign_of_neg (sub_neg.mpr h)] at hs0; norm_num at hs0
        · rw [Real.sign_of_pos (sub_pos.mpr h)] at hs0; norm_num at hs0
      linarith [neg_of_sign_eq_of_neg (hs z (hva hzv) hzx hzy) (sub_neg.mpr hlt_q)]
    · rcases eq_or_ne z x with rfl | hzx; · exact hp_x.ge
      rcases eq_or_ne z l.1 with rfl | hzy; · exact hp_y.ge
      have hza := (Finset.mem_sdiff.mp hzav).1
      have hgt_q : r < dist q z := lt_of_le_of_ne (hq.2 z hzav) fun h1 ↦ by
        have hs0 := hs z hza hzx hzy
        rw [← h1, sub_self, Real.sign_zero] at hs0
        rcases lt_or_gt_of_ne (hp_other z hza hzx hzy) with h | h
        · rw [Real.sign_of_neg (sub_neg.mpr h)] at hs0; norm_num at hs0
        · rw [Real.sign_of_pos (sub_pos.mpr h)] at hs0; norm_num at hs0
      linarith [pos_of_sign_eq_of_pos (hs z hza hzx hzy) (sub_pos.mpr hgt_q)]
    · rcases eq_or_ne z x with rfl | hzx; · exact hqx.le
      rcases eq_or_ne z l.1 with rfl | hzy; · exact (hqy.1 hzv).le
      have hlt_p := lt_of_le_of_ne (hp_rel.1 z hzv) (hp_other z (hva hzv) hzx hzy)
      linarith [neg_of_sign_eq_of_neg (hs z (hva hzv) hzx hzy).symm (sub_neg.mpr hlt_p)]
    · rcases eq_or_ne z x with rfl | hzx; · exact hqx.ge
      rcases eq_or_ne z l.1 with rfl | hzy; · exact (hqy.2 (Finset.mem_sdiff.mp hzav).2).le
      have hza := (Finset.mem_sdiff.mp hzav).1
      have hgt_p := lt_of_le_of_ne (hp_rel.2 z hzav) (hp_other z hza hzx hzy).symm
      linarith [pos_of_sign_eq_of_pos (hs z hza hzx hzy).symm (sub_pos.mpr hgt_p)]
  let qj := arcPoint x r (θ₀ + (arcStartAngle a x l₀ r j + δ))
  let qp := arcPoint x r (θ₀ + (arcEndAngle a x l₀ r jPrev - δ))
  have hqj_x : dist qj x = r := by rw [dist_arcPoint, abs_of_pos hrpos]
  have hqp_x : dist qp x = r := by rw [dist_arcPoint, abs_of_pos hrpos]
  rw [← arcPoint_isRelevantPoint_iff_arcMidpoint hva hrMin hlo hhi hdisj hx hr hj hφ_j,
    ← arcPoint_isRelevantPoint_iff_arcMidpoint hva hrMin hlo hhi hdisj hx hr hjPrev hφ_prev]
  constructor
  · constructor
    · intro hq
      rw [isRelevantPoint_iff] at hq
      have hside : (l.2 = true ∧ l.1 ∉ v) ∨ (l.2 = false ∧ l.1 ∈ v) := by
        cases hb : l.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdist_j_y
        · right; refine ⟨rfl, by_contra fun hn ↦ ?_⟩
          have hge := hq.2 l.1 (Finset.mem_sdiff.mpr ⟨hy, hn⟩); linarith
        · left; refine ⟨rfl, fun hmem ↦ ?_⟩
          have hle := hq.1 l.1 hmem; linarith
      refine ⟨?_, hside⟩
      refine (hrel_step qj hqj_x hsign_z_j ⟨fun hlv ↦ ?_, fun hlnv ↦ ?_⟩).mp
        (isRelevantPoint_iff.mpr hq)
      · cases hb : l.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdist_j_y
        · exact hdist_j_y
        · exfalso; exact (hside.resolve_right (by simp [hb])).2 hlv
      · cases hb : l.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdist_j_y
        · exfalso; exact hlnv (hside.resolve_left (by simp [hb])).2
        · exact hdist_j_y
    · rintro ⟨hp_rel, hside⟩
      refine (hrel_step qj hqj_x hsign_z_j ⟨fun hlv ↦ ?_, fun hlnv ↦ ?_⟩).mpr hp_rel
      · rcases hside with ⟨_, hnv⟩ | ⟨hf, _⟩
        · exact False.elim (hnv hlv)
        · simpa [hf] using hdist_j_y
      · rcases hside with ⟨ht, _⟩ | ⟨_, hv'⟩
        · simpa [ht] using hdist_j_y
        · exact False.elim (hlnv hv')
  · constructor
    · intro hq
      rw [isRelevantPoint_iff] at hq
      have hside : (l.2 = true ∧ l.1 ∈ v) ∨ (l.2 = false ∧ l.1 ∉ v) := by
        cases hb : l.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdist_prev_y
        · right; refine ⟨rfl, fun hmem ↦ ?_⟩
          have hle := hq.1 l.1 hmem; linarith
        · left; refine ⟨rfl, by_contra fun hn ↦ ?_⟩
          have hge := hq.2 l.1 (Finset.mem_sdiff.mpr ⟨hy, hn⟩); linarith
      refine ⟨?_, hside⟩
      refine (hrel_step qp hqp_x hsign_z_prev ⟨fun hlv ↦ ?_, fun hlnv ↦ ?_⟩).mp
        (isRelevantPoint_iff.mpr hq)
      · cases hb : l.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdist_prev_y
        · exfalso; exact (hside.resolve_left (by simp [hb])).2 hlv
        · exact hdist_prev_y
      · cases hb : l.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdist_prev_y
        · exact hdist_prev_y
        · exfalso; exact hlnv (hside.resolve_right (by simp [hb])).2
    · rintro ⟨hp_rel, hside⟩
      refine (hrel_step qp hqp_x hsign_z_prev ⟨fun hlv ↦ ?_, fun hlnv ↦ ?_⟩).mpr hp_rel
      · rcases hside with ⟨ht, _⟩ | ⟨_, hnv⟩
        · simpa [ht] using hdist_prev_y
        · exact False.elim (hnv hlv)
      · rcases hside with ⟨_, hv'⟩ | ⟨hf, _⟩
        · exact False.elim (hlnv hv')
        · simpa [hf] using hdist_prev_y

lemma activeArc_vertex_coeff {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ : EuclideanSpace ℝ (Fin 2) × Bool}
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) (hl₀ : l₀ ∈ circleInterLabels a x r)
    {j : ℕ} (hj : j < (orderedInterLabels a x l₀ r).length) :
    let L := orderedInterLabels a x l₀ r
    let l := L[j]'hj
    let act := activeElementaryArcIndices a v x l₀ r
    let jPrev := if j = 0 then L.length - 1 else j - 1
    outwardNormalSign v x *
        ((if jPrev ∈ act then (1 : ℝ) else 0) - (if j ∈ act then 1 else 0)) =
      relevantIPBool a v r (interPoint x l r) * boundaryOrientSign v x l.1 l.2 := by
  intro L l act jPrev
  have hlen2 : 2 ≤ L.length := orderedInterLabels_length_ge_two hrMin hlo hhi hdisj hx hr hl₀
  have hjPrev : jPrev < (orderedInterLabels a x l₀ r).length := by
    change (if j = 0 then L.length - 1 else j - 1) < L.length
    dsimp only [L] at *; split_ifs <;> omega
  obtain ⟨hj_iff, hjPrev_iff⟩ := activeArc_adjacent_equiv hva hrMin hlo hhi hdisj hx hr hl₀ hj
  have hmem_j : j ∈ act ↔ IsRelevantPoint a v r (arcMidpoint a x l₀ r j) :=
    ⟨fun hm ↦ (mem_activeElementaryArcIndices_iff.mp hm).2,
      fun hm ↦ mem_activeElementaryArcIndices_iff.mpr ⟨hj, hm⟩⟩
  have hmem_prev : jPrev ∈ act ↔ IsRelevantPoint a v r (arcMidpoint a x l₀ r jPrev) :=
    ⟨fun hm ↦ (mem_activeElementaryArcIndices_iff.mp hm).2,
      fun hm ↦ mem_activeElementaryArcIndices_iff.mpr ⟨hjPrev, hm⟩⟩
  by_cases hj_m : j ∈ act
  · rw [ite_eq_left hj_m]
    have hj_r := hmem_j.mp hj_m
    obtain ⟨hrel, hside⟩ := hj_iff.mp hj_r
    have hpm_not : jPrev ∉ act := fun hp_m ↦ by
      have hp_r := hmem_prev.mp hp_m
      obtain ⟨_, hside'⟩ := hjPrev_iff.mp hp_r
      rcases hside with ⟨ht, hnv⟩ | ⟨hf, hv⟩ <;> rcases hside' with ⟨ht', hv'⟩ | ⟨hf', hnv'⟩
      · exact hnv hv'
      · simp [ht] at hf'
      · simp [hf] at ht'
      · exact hnv' hv
    rw [ite_eq_right hpm_not, relevantIPBool_eq_one_iff.mpr hrel, one_mul, boundaryOrientSign_def]
    dsimp only [l, L] at hside ⊢
    rcases hside with ⟨ht, hnv⟩ | ⟨hf, hv⟩
    · by_cases hxv : x ∈ v <;>
        simp [ht, hnv, hxv, outwardNormalSign_of_mem, outwardNormalSign_of_notMem]
    · by_cases hxv : x ∈ v <;>
        simp [hf, hv, hxv, outwardNormalSign_of_mem, outwardNormalSign_of_notMem]
  · rw [ite_eq_right hj_m]
    by_cases hp_m : jPrev ∈ act
    · rw [ite_eq_left hp_m]
      have hp_r := hmem_prev.mp hp_m
      obtain ⟨hrel, hside⟩ := hjPrev_iff.mp hp_r
      rw [relevantIPBool_eq_one_iff.mpr hrel, one_mul, boundaryOrientSign_def]
      dsimp only [l, L] at hside ⊢
      rcases hside with ⟨ht, hv⟩ | ⟨hf, hnv⟩
      · by_cases hxv : x ∈ v <;>
          simp [ht, hv, hxv, outwardNormalSign_of_mem, outwardNormalSign_of_notMem]
      · by_cases hxv : x ∈ v <;>
          simp [hf, hnv, hxv, outwardNormalSign_of_mem, outwardNormalSign_of_notMem]
    · rw [ite_eq_right hp_m]
      by_cases hrel : IsRelevantPoint a v r (interPoint x l r)
      · exfalso
        dsimp only [l, L] at *
        by_cases hlv : (orderedInterLabels a x l₀ r)[j].1 ∈ v <;>
          cases hb : (orderedInterLabels a x l₀ r)[j].2
        · exact hj_m (hmem_j.mpr (hj_iff.mpr ⟨hrel, Or.inr ⟨hb, hlv⟩⟩))
        · exact hp_m (hmem_prev.mpr (hjPrev_iff.mpr ⟨hrel, Or.inl ⟨hb, hlv⟩⟩))
        · exact hp_m (hmem_prev.mpr (hjPrev_iff.mpr ⟨hrel, Or.inr ⟨hb, hlv⟩⟩))
        · exact hj_m (hmem_j.mpr (hj_iff.mpr ⟨hrel, Or.inl ⟨hb, hlv⟩⟩))
      · rw [relevantIPBool_eq_zero_iff.mpr hrel, zero_mul]; ring

private lemma sliceIntegral_possiblePos_circle_eq
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    let c := outwardNormalSign v x
    (∫ t in (0 : ℝ)..(2 * Real.pi), by
        classical
        exact if IsRelevantPoint a v r (arcPoint x r t) then
          c * (arcPoint x r t) 0 * (r * Real.cos t)
        else 0) = by
      classical
      exact if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        let L := orderedInterLabels a x l₀ r
        (∑ k ∈ activeElementaryArcIndices a v x l₀ r,
          ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
            (interAngle x l₀ r + arcEndAngle a x l₀ r k),
          arcAreaIntegrand c x r t) +
          ∑ j : Fin L.length,
            c * ((if (if j.1 = 0 then L.length - 1 else j.1 - 1) ∈
                activeElementaryArcIndices a v x l₀ r then (1 : ℝ) else 0) -
              (if j.1 ∈ activeElementaryArcIndices a v x l₀ r then 1 else 0)) *
              ((1 / 2 : ℝ) * (interPoint x (L[j.1]) r) 0 * (interPoint x (L[j.1]) r) 1)
      else if IsRelevantPoint a v r (arcPoint x r 0) then
        ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand c x r t
      else 0 := by
  classical
  intro c
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  let g_slice : ℝ → ℝ := fun t ↦
    if IsRelevantPoint a v r (arcPoint x r t) then
      c * (arcPoint x r t) 0 * (r * Real.cos t)
    else 0
  change (∫ t in (0 : ℝ)..(2 * Real.pi), g_slice t) = _
  by_cases hne : (circleInterLabels a x r).Nonempty
  · rw [dite_eq_left hne]
    let l₀ := Classical.choose hne
    have hl₀ : l₀ ∈ circleInterLabels a x r := Classical.choose_spec hne
    let L := orderedInterLabels a x l₀ r
    have hinj := relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀
    let θ₀ := interAngle x l₀ r
    have hper : Function.Periodic g_slice (2 * Real.pi) := fun t ↦ by
      have harc : arcPoint x r (t + 2 * Real.pi) = arcPoint x r t := by
        simp [arcPoint_def, EuclideanGeometry.unitDir_add_two_pi]
      simp [g_slice, harc, Real.cos_add_two_pi]
    have hshift : ∫ t in (0 : ℝ)..(2 * Real.pi), g_slice t =
        ∫ t in θ₀..(θ₀ + 2 * Real.pi), g_slice t := by
      simpa [zero_add] using hper.intervalIntegral_add_eq 0 θ₀
    let a_seq : ℕ → ℝ := fun k ↦
      if hk : k < L.length then θ₀ + relInterAngle x l₀ (L[k]'hk) r else θ₀ + 2 * Real.pi
    have ha0 : a_seq 0 = θ₀ := by
      obtain ⟨hlen, _, hL0⟩ := relInterAngle_getElem_zero hl₀ hinj
      have hlenL : 0 < L.length := hlen
      dsimp only [a_seq]
      rw [dite_eq_left hlenL, hL0, relInterAngle_self, add_zero]
    have ha_end : a_seq L.length = θ₀ + 2 * Real.pi := by simp [a_seq]
    have hm_arc : Measurable (fun t : ℝ ↦ arcPoint x r t) := by
      simp_rw [arcPoint_def]
      exact ((continuous_const : Continuous fun _ : ℝ ↦ x).add
        ((continuous_const : Continuous fun _ : ℝ ↦ r).smul continuous_unitDir)).measurable
    have hm_g : Measurable g_slice :=
      Measurable.ite ((measurableSet_isRelevantPoint a v r).preimage hm_arc)
        ((measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp
          hm_arc)).mul (measurable_const.mul Real.continuous_cos.measurable)) measurable_const
    have hg_bd : ∀ t : ℝ, ‖g_slice t‖ ≤ (|x 0| + r) * r := fun t ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [g_slice]
      split_ifs
      · have hrcos : |r * Real.cos t| ≤ r := by
          rw [abs_mul, abs_of_pos hrpos]
          exact mul_le_of_le_one_right hrpos.le (Real.abs_cos_le_one t)
        have harc : |(arcPoint x r t) 0| ≤ |x 0| + r := by
          rw [arcPoint_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            EuclideanGeometry.unitDir_apply_zero]
          exact (abs_add_le _ _).trans (add_le_add le_rfl hrcos)
        have hc : |c| = 1 := abs_outwardNormalSign v x
        rw [abs_mul, abs_mul, hc, one_mul]
        exact mul_le_mul harc hrcos (abs_nonneg _) (by positivity)
      · rw [abs_zero]; positivity
    have hg_int : ∀ u w : ℝ, IntervalIntegrable g_slice volume u w := fun u w ↦ by
      have hg_le : ∀ p q : ℝ, p ≤ q → IntervalIntegrable g_slice volume p q := fun p q hpq ↦ by
        have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc p q) :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        have hm := Integrable.bdd_mul (c := (|x 0| + r) * r) h1 hm_g.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t ↦ hg_bd t)
        have hm' : IntegrableOn g_slice (Set.Icc p q) := by
          simpa only [IntegrableOn, mul_one] using hm
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr hm'
      rcases le_total u w with h | h
      · exact hg_le u w h
      · exact (hg_le w u h).symm
    have hsum_adj : ∫ t in θ₀..(θ₀ + 2 * Real.pi), g_slice t =
        ∑ k ∈ Finset.range L.length,
          ∫ t in (θ₀ + arcStartAngle a x l₀ r k)..(θ₀ + arcEndAngle a x l₀ r k), g_slice t := by
      have hbounds : ∫ t in θ₀..(θ₀ + 2 * Real.pi), g_slice t =
          ∫ t in a_seq 0..a_seq L.length, g_slice t := by rw [ha0, ha_end]
      rw [hbounds, ← intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ ↦ hg_int (a_seq k) (a_seq (k + 1)))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_len : k < L.length := Finset.mem_range.mp hk
      have hs : a_seq k = θ₀ + arcStartAngle a x l₀ r k := by
        dsimp only [a_seq]; rw [arcStartAngle_def, dite_eq_left hk_len, dite_eq_left hk_len]
      have he : a_seq (k + 1) = θ₀ + arcEndAngle a x l₀ r k := by
        by_cases hk1 : k + 1 < L.length
        · dsimp only [a_seq]; rw [arcEndAngle_def, dite_eq_left hk1, dite_eq_left hk1]
        · dsimp only [a_seq]; rw [arcEndAngle_def, dite_eq_right hk1, dite_eq_right hk1]
      rw [hs, he]
    have hpiece : ∀ k ∈ Finset.range L.length,
        ∫ t in (θ₀ + arcStartAngle a x l₀ r k)..(θ₀ + arcEndAngle a x l₀ r k), g_slice t =
          if k ∈ activeElementaryArcIndices a v x l₀ r then
            ∫ t in (θ₀ + arcStartAngle a x l₀ r k)..(θ₀ + arcEndAngle a x l₀ r k),
              c * (arcPoint x r t) 0 * (r * Real.cos t)
          else 0 := fun k hk ↦ by
      have hk_len : k < L.length := Finset.mem_range.mp hk
      have hbd := arcStartAngle_lt_arcEndAngle hk_len
      have hle : θ₀ + arcStartAngle a x l₀ r k ≤ θ₀ + arcEndAngle a x l₀ r k := by
        linarith [hbd.2.1]
      rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      by_cases hact : k ∈ activeElementaryArcIndices a v x l₀ r
      · rw [ite_eq_left hact, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hmid : IsRelevantPoint a v r (arcMidpoint a x l₀ r k) :=
          (mem_activeElementaryArcIndices_iff.mp hact).2
        have hrel_t : IsRelevantPoint a v r (arcPoint x r t) := by
          have ht' : arcPoint x r t = arcPoint x r (θ₀ + (t - θ₀)) := by congr 1; ring
          rw [ht', arcPoint_isRelevantPoint_iff_arcMidpoint hva hrMin hlo hhi hdisj hx hr hk_len
            ⟨by linarith [ht.1], by linarith [ht.2]⟩]
          exact hmid
        dsimp only [g_slice]; rw [ite_eq_left hrel_t]
      · rw [ite_eq_right hact]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have hmid : ¬ IsRelevantPoint a v r (arcMidpoint a x l₀ r k) := fun hm ↦
          hact (mem_activeElementaryArcIndices_iff.mpr ⟨hk_len, hm⟩)
        have hrel_t : ¬ IsRelevantPoint a v r (arcPoint x r t) := by
          have ht' : arcPoint x r t = arcPoint x r (θ₀ + (t - θ₀)) := by congr 1; ring
          rw [ht', arcPoint_isRelevantPoint_iff_arcMidpoint hva hrMin hlo hhi hdisj hx hr hk_len
            ⟨by linarith [ht.1], by linarith [ht.2]⟩]
          exact hmid
        dsimp only [g_slice]; rw [ite_eq_right hrel_t]
    rw [hshift, hsum_adj, Finset.sum_congr rfl hpiece, ← Finset.sum_filter]
    have hact_eq : (Finset.range L.length).filter (· ∈ activeElementaryArcIndices a v x l₀ r) =
        activeElementaryArcIndices a v x l₀ r := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h ↦ ⟨(mem_activeElementaryArcIndices_iff.mp h).1, h⟩⟩
    rw [hact_eq]
    have hsplit_arc : ∀ k ∈ activeElementaryArcIndices a v x l₀ r,
        ∫ t in (θ₀ + arcStartAngle a x l₀ r k)..(θ₀ + arcEndAngle a x l₀ r k),
          c * (arcPoint x r t) 0 * (r * Real.cos t) =
          (∫ t in (θ₀ + arcStartAngle a x l₀ r k)..(θ₀ + arcEndAngle a x l₀ r k),
            arcAreaIntegrand c x r t) +
          c * ((1 / 2 : ℝ) * (arcPoint x r (θ₀ + arcEndAngle a x l₀ r k)) 0 *
              (arcPoint x r (θ₀ + arcEndAngle a x l₀ r k)) 1 -
            (1 / 2 : ℝ) * (arcPoint x r (θ₀ + arcStartAngle a x l₀ r k)) 0 *
              (arcPoint x r (θ₀ + arcStartAngle a x l₀ r k)) 1) := fun k _ ↦ by
      have hdiff := integral_slice_sub_arcAreaIntegrand c x r
        (θ₀ + arcStartAngle a x l₀ r k) (θ₀ + arcEndAngle a x l₀ r k)
      linarith
    rw [Finset.sum_congr rfl hsplit_arc, Finset.sum_add_distrib]
    congr 1
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (1 / 2 : ℝ) * p 0 * p 1
    have hpt_start : ∀ k : ℕ, (hk : k < L.length) →
        arcPoint x r (θ₀ + arcStartAngle a x l₀ r k) = interPoint x (L[k]'hk) r := fun k hk ↦ by
      have hn : ∃ n : ℤ, θ₀ + arcStartAngle a x l₀ r k =
          interAngle x (L[k]'hk) r + n * (2 * Real.pi) := by
        refine ⟨-⌊(interAngle x (L[k]'hk) r - θ₀) / (2 * Real.pi)⌋, ?_⟩
        have hk' : k < (orderedInterLabels a x l₀ r).length := hk
        rw [arcStartAngle_def, dite_eq_left hk', relInterAngle_def, wrapAngleZeroTwoPi_def]
        dsimp only [θ₀, L]; push_cast; ring
      rcases hn with ⟨n, hn⟩
      rw [hn, interPoint_def, arcPoint_def, arcPoint_def,
        EuclideanGeometry.unitDir_periodic.int_mul n _]
    have hpt_end : ∀ k : ℕ, (hk : k < L.length) →
        arcPoint x r (θ₀ + arcEndAngle a x l₀ r k) =
          interPoint x (L[if k + 1 < L.length then k + 1 else 0]'(by split_ifs <;> omega)) r :=
      fun k hk ↦ by
        by_cases hk1 : k + 1 < L.length
        · have hk1' : k + 1 < (orderedInterLabels a x l₀ r).length := hk1
          have hs : arcEndAngle a x l₀ r k = arcStartAngle a x l₀ r (k + 1) := by
            rw [arcEndAngle_def, dite_eq_left hk1', arcStartAngle_def, dite_eq_left hk1']
          rw [hs, hpt_start (k + 1) hk1]; simp only [hk1, ↓reduceIte]
        · have hk1' : ¬ k + 1 < (orderedInterLabels a x l₀ r).length := hk1
          have he : θ₀ + arcEndAngle a x l₀ r k = interAngle x l₀ r + (1 : ℤ) * (2 * Real.pi) := by
            rw [arcEndAngle_def, dite_eq_right hk1']; dsimp only [θ₀]; push_cast; ring
          obtain ⟨_, _, hL0⟩ := relInterAngle_getElem_zero hl₀ hinj
          rw [he, interPoint_def, arcPoint_def, arcPoint_def,
            EuclideanGeometry.unitDir_periodic.int_mul 1 _]
          simp only [hk1, ↓reduceIte]
          dsimp only [L]; rw [hL0]
    have hlen2 : 2 ≤ L.length := orderedInterLabels_length_ge_two hrMin hlo hhi hdisj hx hr hl₀
    let nextFin : Fin L.length → Fin L.length :=
      fun k ↦ ⟨if k.1 + 1 < L.length then k.1 + 1 else 0, by split_ifs <;> omega⟩
    let prevFin : Fin L.length → Fin L.length :=
      fun k ↦ ⟨if k.1 = 0 then L.length - 1 else k.1 - 1, by split_ifs <;> omega⟩
    let nextEquiv : Fin L.length ≃ Fin L.length :=
      { toFun := nextFin
        invFun := prevFin
        left_inv := fun k ↦ Fin.ext (nextIdx_prev_eq_self L.length k.1 hlen2 k.2)
        right_inv := fun k ↦ Fin.ext (prevIdx_succ_eq_self L.length k.1 k.2) }
    have hreidx : (∑ k : Fin L.length,
        (if k.1 ∈ activeElementaryArcIndices a v x l₀ r then
          c * F (interPoint x (L[(nextFin k).1]) r) else 0)) =
        ∑ j : Fin L.length,
          (if (prevFin j).1 ∈ activeElementaryArcIndices a v x l₀ r then
            c * F (interPoint x (L[j.1]) r) else 0) := by
      refine Fintype.sum_equiv nextEquiv _ _ fun k ↦ ?_
      change (if k.1 ∈ activeElementaryArcIndices a v x l₀ r then
        c * F (interPoint x (L[(nextEquiv k).1]) r) else 0) =
        if (nextEquiv.symm (nextEquiv k)).1 ∈ activeElementaryArcIndices a v x l₀ r then
          c * F (interPoint x (L[(nextEquiv k).1]) r) else 0
      rw [nextEquiv.symm_apply_apply]
    have hsum_range :
        (∑ k ∈ activeElementaryArcIndices a v x l₀ r,
          c * (F (arcPoint x r (θ₀ + arcEndAngle a x l₀ r k)) -
            F (arcPoint x r (θ₀ + arcStartAngle a x l₀ r k)))) =
        (∑ k : Fin L.length,
          (if k.1 ∈ activeElementaryArcIndices a v x l₀ r then
            c * F (interPoint x (L[(nextFin k).1]) r) else 0)) -
        (∑ j : Fin L.length,
          (if j.1 ∈ activeElementaryArcIndices a v x l₀ r then
            c * F (interPoint x (L[j.1]) r) else 0)) := by
      conv_rhs => rw [← Finset.sum_sub_distrib, Finset.sum_fin_eq_sum_range]
      rw [← hact_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_len : j < L.length := Finset.mem_range.mp hj
      have hj_f : j ∈ (Finset.range L.length).filter
          (· ∈ activeElementaryArcIndices a v x l₀ r) ↔
          j ∈ activeElementaryArcIndices a v x l₀ r := by
        simp [hj_len]
      simp only [hj_f]
      by_cases hact : j ∈ activeElementaryArcIndices a v x l₀ r
      · simp only [hact, ↓reduceIte, dite_eq_left hj_len, hpt_start j hj_len, hpt_end j hj_len]
        dsimp only [nextFin]
        by_cases hj1 : j + 1 < L.length <;> simp [hj1, mul_sub]
      · simp [hact]
    change (∑ k ∈ activeElementaryArcIndices a v x l₀ r,
      c * (F (arcPoint x r (θ₀ + arcEndAngle a x l₀ r k)) -
        F (arcPoint x r (θ₀ + arcStartAngle a x l₀ r k)))) = _
    rw [hsum_range, hreidx, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [prevFin, F]
    split_ifs <;> ring
  · rw [dite_eq_right hne]
    have hgt : ∀ y ∈ a, y ≠ x → 2 * r < dist x y := fun y hy hyx ↦ by
      have hnot : ¬ dist x y < 2 * r := fun hlt ↦ hne ⟨(y, true),
        mem_circleInterLabels_iff.mpr (mem_activePartners_iff.mpr ⟨hy, hyx, hlt⟩)⟩
      exact lt_of_le_of_ne (not_lt.mp hnot)
        (dist_ne_two_mul_on_Ioo hlo hhi hdisj hx hy hyx.symm hr).symm
    have hrel_const : ∀ t : ℝ,
        IsRelevantPoint a v r (arcPoint x r t) ↔ IsRelevantPoint a v r (arcPoint x r 0) := by
      have hchar : ∀ t : ℝ, IsRelevantPoint a v r (arcPoint x r t) ↔ ∀ y ∈ v, y = x := fun t ↦ by
        rw [isRelevantPoint_iff]
        refine ⟨fun hrel y hyv ↦ by_contra fun hyx ↦ ?_,
          fun hsub ↦ ⟨fun y hyv ↦ ?_, fun y hyav ↦ ?_⟩⟩
        · have h2r := hgt y (hva hyv) hyx
          have htri := dist_triangle x (arcPoint x r t) y
          rw [dist_comm x (arcPoint x r t), dist_arcPoint, abs_of_pos hrpos] at htri
          linarith [hrel.1 y hyv]
        · rw [hsub y hyv, dist_arcPoint, abs_of_pos hrpos]
        · rcases Finset.mem_sdiff.mp hyav with ⟨hya, _⟩
          rcases eq_or_ne y x with rfl | hyx
          · rw [dist_arcPoint, abs_of_pos hrpos]
          · have h2r := hgt y hya hyx; have htri := dist_triangle x (arcPoint x r t) y
            rw [dist_comm x (arcPoint x r t), dist_arcPoint, abs_of_pos hrpos] at htri; linarith
      exact fun t ↦ (hchar t).trans (hchar 0).symm
    dsimp only [g_slice]; simp_rw [hrel_const]
    by_cases h0 : IsRelevantPoint a v r (arcPoint x r 0)
    · rw [ite_eq_left h0]
      have hfull := integral_slice_sub_arcAreaIntegrand c x r 0 (2 * Real.pi)
      have hper_pt : arcPoint x r (2 * Real.pi) = arcPoint x r 0 := by
        simpa [arcPoint_def, zero_add] using
          congrArg (fun u ↦ x + r • u) (EuclideanGeometry.unitDir_add_two_pi 0)
      rw [hper_pt, sub_self, mul_zero] at hfull
      simpa only [h0, ↓reduceIte] using sub_eq_zero.mp hfull
    · rw [ite_eq_right h0]
      simp_rw [ite_eq_right h0]; simp

private lemma possiblePos_vertex_sum_eq_zero {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (hva : v ⊆ a) {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    (∑ x ∈ a, by
      classical
      exact (if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        let L := orderedInterLabels a x l₀ r
        ∑ j : Fin L.length,
          outwardNormalSign v x * ((if (if j.1 = 0 then L.length - 1 else j.1 - 1) ∈
              activeElementaryArcIndices a v x l₀ r then (1 : ℝ) else 0) -
            (if j.1 ∈ activeElementaryArcIndices a v x l₀ r then 1 else 0)) *
            ((1 / 2 : ℝ) * (interPoint x (L[j.1]) r) 0 * (interPoint x (L[j.1]) r) 1)
      else (0 : ℝ) : ℝ)) = (0 : ℝ) := by
  classical
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (1 / 2 : ℝ) * p 0 * p 1
  have hinner : ∀ x ∈ a,
      ((if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        let L := orderedInterLabels a x l₀ r
        ∑ j : Fin L.length,
          outwardNormalSign v x * ((if (if j.1 = 0 then L.length - 1 else j.1 - 1) ∈
              activeElementaryArcIndices a v x l₀ r then (1 : ℝ) else 0) -
            (if j.1 ∈ activeElementaryArcIndices a v x l₀ r then 1 else 0)) *
            F (interPoint x (L[j.1]) r)
      else 0) : ℝ) =
      ∑ y ∈ a, ∑ isPos : Bool,
        relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
          F (circleInterPointSigned x y r isPos) := fun x hx ↦ by
    by_cases hne : (circleInterLabels a x r).Nonempty
    · rw [dite_eq_left hne]
      let l₀ := Classical.choose hne
      have hl₀ : l₀ ∈ circleInterLabels a x r := Classical.choose_spec hne
      let L := orderedInterLabels a x l₀ r
      have hinj := relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀
      have hsort : (L.map (fun l ↦ relInterAngle x l₀ l r)).SortedLT := by
        dsimp only [L]; rw [map_relInterAngle_orderedInterLabels]; exact Finset.sortedLT_sort _
      have hnd : L.Nodup := List.Nodup.of_map _ hsort.nodup
      have hj_eq : ∀ j : Fin L.length,
          outwardNormalSign v x * ((if (if j.1 = 0 then L.length - 1 else j.1 - 1) ∈
              activeElementaryArcIndices a v x l₀ r then (1 : ℝ) else 0) -
            (if j.1 ∈ activeElementaryArcIndices a v x l₀ r then 1 else 0)) *
            F (interPoint x (L[j.1]) r) =
          relevantIPBool a v r (interPoint x (L[j.1]) r) *
            boundaryOrientSign v x (L[j.1]).1 (L[j.1]).2 * F (interPoint x (L[j.1]) r) :=
        fun j ↦ by rw [activeArc_vertex_coeff hva hrMin hlo hhi hdisj hx hr hl₀ j.2]
      rw [Finset.sum_congr rfl fun j _ ↦ hj_eq j]
      have hsum_list : (∑ j : Fin L.length,
            relevantIPBool a v r (interPoint x (L[j.1]) r) *
              boundaryOrientSign v x (L[j.1]).1 (L[j.1]).2 * F (interPoint x (L[j.1]) r)) =
          ∑ l ∈ circleInterLabels a x r,
            relevantIPBool a v r (interPoint x l r) *
              boundaryOrientSign v x l.1 l.2 * F (interPoint x l r) := by
        have hlist : (∑ j : Fin L.length,
            relevantIPBool a v r (interPoint x (L[j.1]) r) *
              boundaryOrientSign v x (L[j.1]).1 (L[j.1]).2 * F (interPoint x (L[j.1]) r)) =
            (L.map fun l ↦ relevantIPBool a v r (interPoint x l r) *
              boundaryOrientSign v x l.1 l.2 * F (interPoint x l r)).sum := by
          rw [← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
          simp
        rw [hlist, ← List.sum_toFinset _ hnd]
        congr 1; ext l
        exact List.mem_toFinset.trans (mem_orderedInterLabels_iff hinj)
      rw [hsum_list, circleInterLabels_def, Finset.sum_product, activePartners_def]
      have hinner_bool : ∀ y ∈ a.filter (fun y ↦ y ≠ x ∧ dist x y < 2 * r),
          (∑ isPos ∈ ({true, false} : Finset Bool),
            relevantIPBool a v r (interPoint x (y, isPos) r) *
              boundaryOrientSign v x y isPos * F (interPoint x (y, isPos) r)) =
          ∑ isPos : Bool,
            relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
              F (circleInterPointSigned x y r isPos) := fun y hy ↦ by
        rcases Finset.mem_filter.mp hy with ⟨hya, hyx, hlt⟩
        rw [Finset.sum_pair (by decide), Fintype.sum_bool]
        have hrel_b : ∀ isPos : Bool,
            relevantIPBool a v r (interPoint x (y, isPos) r) =
              relevantCircleInterBool a v r x y isPos := fun isPos ↦ by
          rw [relevantIPBool_def, relevantCircleInterBool_def, interPoint_eq_signed]
          by_cases hrel : IsRelevantPoint a v r (circleInterPointSigned x y r isPos)
          · rw [ite_eq_left hrel, ite_eq_left ⟨hx, hya, hyx.symm, hrpos, hlt, hrel⟩]
          · rw [ite_eq_right hrel, ite_eq_right (fun h ↦ hrel h.2.2.2.2.2)]
        rw [hrel_b true, hrel_b false, interPoint_eq_signed, interPoint_eq_signed]
      rw [Finset.sum_congr rfl hinner_bool]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hy_not ↦ ?_
      refine Fintype.sum_eq_zero _ fun isPos ↦ ?_
      have h0 : relevantCircleInterBool a v r x y isPos = 0 := by
        rw [relevantCircleInterBool_def, ite_eq_right_iff]
        rintro ⟨_, _, hxy, _, hlt, _⟩
        exact False.elim (hy_not (Finset.mem_filter.mpr ⟨hy, hxy.symm, hlt⟩))
      simp [h0]
    · rw [dite_eq_right hne]
      symm
      refine Finset.sum_eq_zero fun y hy ↦ Fintype.sum_eq_zero _ fun isPos ↦ ?_
      have h0 : relevantCircleInterBool a v r x y isPos = 0 := by
        rw [relevantCircleInterBool_def, ite_eq_right_iff]
        rintro ⟨_, _, hxy, _, hlt, _⟩
        exact False.elim (hne ⟨(y, isPos), mem_circleInterLabels_iff.mpr
          (mem_activePartners_iff.mpr ⟨hy, hxy.symm, hlt⟩)⟩)
      simp [h0]
  rw [Finset.sum_congr rfl hinner]
  have hpair : ∀ x ∈ a, ∀ y ∈ a, ∀ isPos : Bool,
      relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
          F (circleInterPointSigned x y r isPos) +
        relevantCircleInterBool a v r y x (!isPos) * boundaryOrientSign v y x (!isPos) *
          F (circleInterPointSigned y x r (!isPos)) = 0 := fun x hx y hy isPos ↦ by
    by_cases hcond : x ≠ y ∧ dist x y < 2 * r
    · rcases hcond with ⟨hxy, hlt⟩
      have hpt : circleInterPointSigned x y r isPos = circleInterPointSigned y x r (!isPos) :=
        circleInterPointSigned_swap hxy hrpos hlt.le isPos
      have hrel : relevantCircleInterBool a v r x y isPos =
          relevantCircleInterBool a v r y x (!isPos) := by
        rw [relevantCircleInterBool_def, relevantCircleInterBool_def, hpt]
        have hiff : (x ∈ a ∧ y ∈ a ∧ x ≠ y ∧ 0 < r ∧ dist x y < 2 * r ∧
            IsRelevantPoint a v r (circleInterPointSigned y x r (!isPos))) ↔
            (y ∈ a ∧ x ∈ a ∧ y ≠ x ∧ 0 < r ∧ dist y x < 2 * r ∧
            IsRelevantPoint a v r (circleInterPointSigned y x r (!isPos))) := by
          simp only [hx, hy, hxy, hxy.symm, hrpos, hlt, dist_comm, true_and, ne_eq,
            not_false_eq_true]
        simp only [hiff]
      rw [hpt, hrel]
      have hswap := boundaryOrientSign_swap v x y isPos
      linear_combination relevantCircleInterBool a v r y x (!isPos) *
        F (circleInterPointSigned y x r (!isPos)) * hswap
    · have h0a : relevantCircleInterBool a v r x y isPos = 0 := by
        rw [relevantCircleInterBool_def, ite_eq_right_iff]
        rintro ⟨_, _, hxy, _, hlt, _⟩; exact False.elim (hcond ⟨hxy, hlt⟩)
      have h0b : relevantCircleInterBool a v r y x (!isPos) = 0 := by
        rw [relevantCircleInterBool_def, ite_eq_right_iff]
        rintro ⟨_, _, hyx, _, hlt, _⟩
        exact False.elim (hcond ⟨hyx.symm, by rwa [dist_comm]⟩)
      simp [h0a, h0b]
  have hdouble : 2 * (∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
      relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
        F (circleInterPointSigned x y r isPos)) = 0 := by
    calc 2 * (∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
          relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
            F (circleInterPointSigned x y r isPos))
        = (∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
            relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
              F (circleInterPointSigned x y r isPos)) +
          (∑ y ∈ a, ∑ x ∈ a, ∑ isPos : Bool,
            relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
              F (circleInterPointSigned x y r isPos)) := by
          rw [two_mul]; congr 1; exact Finset.sum_comm
      _ = (∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
            relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
              F (circleInterPointSigned x y r isPos)) +
          (∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
            relevantCircleInterBool a v r y x (!isPos) * boundaryOrientSign v y x (!isPos) *
              F (circleInterPointSigned y x r (!isPos))) := by
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          exact Fintype.sum_equiv (Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not)
            _ _ (fun b ↦ by cases b <;> rfl)
      _ = ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
            (relevantCircleInterBool a v r x y isPos * boundaryOrientSign v x y isPos *
              F (circleInterPointSigned x y r isPos) +
             relevantCircleInterBool a v r y x (!isPos) * boundaryOrientSign v y x (!isPos) *
              F (circleInterPointSigned y x r (!isPos))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦
          Fintype.sum_eq_zero _ fun isPos ↦ hpair x hx y hy isPos
  linarith

/-- Exact area of `possiblePos a v r` as a sum over smooth elementary circular boundary arcs on
any open interval `(r_l, r_{l+1})` disjoint from `criticalRadiusSet` (Theorem 2). -/
theorem volume_possiblePos_eq_sum_arcIntegrals
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    MeasureTheory.volume.real (possiblePos a v r) =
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
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  rw [volume_possiblePos_eq_sliceIntegral hv hva hrpos]
  have hcircle : ∀ x ∈ a,
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        if IsRelevantPoint a v r (arcPoint x r t) then
          outwardNormalSign v x * (arcPoint x r t) 0 * (r * Real.cos t)
        else 0) =
      (if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        ∑ k ∈ activeElementaryArcIndices a v x l₀ r,
          ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
            (interAngle x l₀ r + arcEndAngle a x l₀ r k),
          arcAreaIntegrand (outwardNormalSign v x) x r t
      else if IsRelevantPoint a v r (arcPoint x r 0) then
        ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand (outwardNormalSign v x) x r t
      else 0) +
      (if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        let L := orderedInterLabels a x l₀ r
        ∑ j : Fin L.length,
          outwardNormalSign v x * ((if (if j.1 = 0 then L.length - 1 else j.1 - 1) ∈
              activeElementaryArcIndices a v x l₀ r then (1 : ℝ) else 0) -
            (if j.1 ∈ activeElementaryArcIndices a v x l₀ r then 1 else 0)) *
            ((1 / 2 : ℝ) * (interPoint x (L[j.1]) r) 0 * (interPoint x (L[j.1]) r) 1)
      else 0) := fun x hx ↦ by
    rw [sliceIntegral_possiblePos_circle_eq hva hrMin hlo hhi hdisj hx hr]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hcircle, Finset.sum_add_distrib,
    possiblePos_vertex_sum_eq_zero hva hrMin hlo hhi hdisj hr, add_zero]

/-- Exact area of `nonEmptyPos a r` as a sum over smooth elementary circular boundary arcs on
any open interval `(r_l, r_{l+1})` disjoint from `criticalRadiusSet` (Theorem 2). -/
theorem volume_nonEmptyPos_eq_sum_arcIntegrals
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    MeasureTheory.volume.real (nonEmptyPos a r) =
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
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  rw [volume_nonEmptyPos_eq_sliceIntegral a hrpos]
  have hcircle : ∀ x ∈ a,
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        if IsNonEmptyRelevantPoint a r (arcPoint x r t) then
          (1 : ℝ) * (arcPoint x r t) 0 * (r * Real.cos t)
        else 0) =
      (if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        ∑ k ∈ nonEmptyActiveElementaryArcIndices a x l₀ r,
          ∫ t in (interAngle x l₀ r + arcStartAngle a x l₀ r k)..
            (interAngle x l₀ r + arcEndAngle a x l₀ r k),
          arcAreaIntegrand 1 x r t
      else if IsNonEmptyRelevantPoint a r (arcPoint x r 0) then
        ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand 1 x r t
      else 0) -
      (if h : (circleInterLabels a x r).Nonempty then
        let l₀ := Classical.choose h
        let L := orderedInterLabels a x l₀ r
        ∑ j : Fin L.length,
          outwardNormalSign ∅ x * ((if (if j.1 = 0 then L.length - 1 else j.1 - 1) ∈
              activeElementaryArcIndices a ∅ x l₀ r then (1 : ℝ) else 0) -
            (if j.1 ∈ activeElementaryArcIndices a ∅ x l₀ r then 1 else 0)) *
            ((1 / 2 : ℝ) * (interPoint x (L[j.1]) r) 0 * (interPoint x (L[j.1]) r) 1)
      else 0) := fun x hx ↦ by
    have h0 := sliceIntegral_possiblePos_circle_eq (Finset.empty_subset a)
      hrMin hlo hhi hdisj hx hr
    have hrel_iff : ∀ p, IsRelevantPoint a ∅ r p ↔ IsNonEmptyRelevantPoint a r p := fun p ↦ by
      simp [isRelevantPoint_iff, isNonEmptyRelevantPoint_iff]
    have hsgn : outwardNormalSign ∅ x = -1 := outwardNormalSign_of_notMem (Finset.notMem_empty x)
    have hact_eq : ∀ l₀, nonEmptyActiveElementaryArcIndices a x l₀ r =
        activeElementaryArcIndices a ∅ x l₀ r := fun l₀ ↦ by
      ext k
      simp only [mem_nonEmptyActiveElementaryArcIndices_iff,
        mem_activeElementaryArcIndices_iff, hrel_iff]
    have hsl : (∫ t in (0 : ℝ)..(2 * Real.pi),
        if IsNonEmptyRelevantPoint a r (arcPoint x r t) then
          (1 : ℝ) * (arcPoint x r t) 0 * (r * Real.cos t) else 0) =
        -(∫ t in (0 : ℝ)..(2 * Real.pi),
          if IsRelevantPoint a ∅ r (arcPoint x r t) then
            outwardNormalSign ∅ x * (arcPoint x r t) 0 * (r * Real.cos t) else 0) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      by_cases hrel : IsNonEmptyRelevantPoint a r (arcPoint x r t)
      · rw [ite_eq_left hrel, ite_eq_left ((hrel_iff _).mpr hrel), hsgn]; ring
      · rw [ite_eq_right hrel, ite_eq_right (by rwa [hrel_iff]), neg_zero]
    rw [hsl, h0]
    simp_rw [hact_eq]
    by_cases hne : (circleInterLabels a x r).Nonempty
    · simp_rw [dite_eq_left hne]
      have harc : ∀ k, ∫ t in (interAngle x (Classical.choose hne) r +
            arcStartAngle a x (Classical.choose hne) r k)..
            (interAngle x (Classical.choose hne) r +
              arcEndAngle a x (Classical.choose hne) r k),
            arcAreaIntegrand (outwardNormalSign ∅ x) x r t =
          -∫ t in (interAngle x (Classical.choose hne) r +
            arcStartAngle a x (Classical.choose hne) r k)..
            (interAngle x (Classical.choose hne) r +
              arcEndAngle a x (Classical.choose hne) r k),
            arcAreaIntegrand 1 x r t := fun k ↦ by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [arcAreaIntegrand_eq_trig, arcAreaIntegrand_eq_trig, hsgn]; ring
      simp_rw [harc, Finset.sum_neg_distrib]; ring
    · simp_rw [dite_eq_right hne, hrel_iff]
      by_cases h0' : IsNonEmptyRelevantPoint a r (arcPoint x r 0)
      · rw [ite_eq_left h0', ite_eq_left h0']
        have heq : -(∫ t in (0 : ℝ)..(2 * Real.pi),
            arcAreaIntegrand (outwardNormalSign ∅ x) x r t) =
            ∫ t in (0 : ℝ)..(2 * Real.pi), arcAreaIntegrand 1 x r t := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [arcAreaIntegrand_eq_trig, arcAreaIntegrand_eq_trig, hsgn]; ring
        linarith
      · rw [ite_eq_right h0', ite_eq_right h0']; ring
  rw [Finset.sum_congr rfl hcircle, Finset.sum_sub_distrib,
    possiblePos_vertex_sum_eq_zero (Finset.empty_subset a) hrMin hlo hhi hdisj hr, sub_zero]

end BoundaryArcSum

end Papers.arxiv_2512_05539
