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

public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2512_05539.CriticalRadii

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary Subcurves and Cyclic Arc Constancy

Formalization of the cyclic elementary boundary subcurve decomposition and constancy between
critical radii (Lemma 5) from Section 3.1.2 (`prior.tex`) of
Mahncke, Ott, Reining, and Wallis, *"Ideal Observer for Segmentation of Dead Leaves Images"*
(`arXiv:2512.05539v3`), proved under standard Lean axioms.

## Main declarations

* `wrapAngleZeroTwoPi`, `activePartners`, `circleInterLabels`, `interAngle`, `interPoint`,
  `relInterAngle`: anchored cyclic coordinates for intersection points on `Metric.sphere x r`.
* `orderedInterLabels`, `arcStartAngle`, `arcEndAngle`, `arcMidpoint`: cyclic partition of each
  circle into elementary open arcs between consecutive intersection angles.
* `arcPoint_mem_frontier_possiblePos_iff_arcMidpoint`,
  `arcPoint_mem_frontier_nonEmptyPos_iff_arcMidpoint`: constancy of boundary membership across each
  open elementary arc.
* `activeElementaryArcIndices`, `nonEmptyActiveElementaryArcIndices`, `boundarySubcurveCount`,
  `nonEmptyBoundarySubcurveCount`, `orderedInterLabels_const_on_Ioo`,
  `activeElementaryArcIndices_const_on_Ioo`, `boundarySubcurveCount_const_on_Ioo`,
  `nonEmptyBoundarySubcurveCount_const_on_Ioo`: open-interval constancy of cyclic arc order, active
  indices, and total boundary subcurve counts on `(r_l, r_{l+1})`.

## Source correspondence

* Section 3.1.2 (`prior.tex`): Lemma 5 (`prior.tex:753-765`).
-/

public section

namespace Papers.arxiv_2512_05539

open Metric Set
open scoped EuclideanGeometry

/-! ### Cyclic intersection ordering and boundary subcurves (`lem:constant number of subcurves`) -/

section BoundarySubcurves

/-- Wrapping an angle into `[0, 2 * π)`. -/
noncomputable def wrapAngleZeroTwoPi (θ : ℝ) : ℝ :=
  θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)

lemma wrapAngleZeroTwoPi_def (θ : ℝ) :
    wrapAngleZeroTwoPi θ = θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by rfl

lemma wrapAngleZeroTwoPi_mem_Ico (θ : ℝ) : wrapAngleZeroTwoPi θ ∈ Set.Ico 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  refine ⟨?_, ?_⟩
  · have hle := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at hle
    rw [wrapAngleZeroTwoPi]; linarith
  · have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at hlt
    rw [wrapAngleZeroTwoPi]; linarith

lemma unitDir_wrapAngleZeroTwoPi (θ : ℝ) :
    EuclideanGeometry.unitDir (wrapAngleZeroTwoPi θ) = EuclideanGeometry.unitDir θ :=
  EuclideanGeometry.unitDir_periodic.sub_int_mul_eq _

lemma unitDir_injOn_Ico :
    Set.InjOn EuclideanGeometry.unitDir (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hcos : Real.cos (θ₁ - θ₂) = 1 := by
    rw [← EuclideanGeometry.inner_unitDir_unitDir, heq, real_inner_self_eq_norm_sq,
      EuclideanGeometry.norm_unitDir, one_pow]
  linarith [(Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h₁.1, h₂.2])
    (by linarith [h₁.2, h₂.1])).mp hcos]

lemma wrapAngleZeroTwoPi_eq_zero_iff {θ : ℝ} :
    wrapAngleZeroTwoPi θ = 0 ↔ ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi) := by
  refine ⟨fun h ↦ ⟨⌊θ / (2 * Real.pi)⌋, sub_eq_zero.mp h⟩, ?_⟩
  rintro ⟨k, rfl⟩
  have hfl : ⌊(k : ℝ) * (2 * Real.pi) / (2 * Real.pi)⌋ = k := by
    rw [mul_div_cancel_right₀ _ Real.two_pi_pos.ne', Int.floor_intCast]
  simp only [wrapAngleZeroTwoPi, hfl, sub_self]

/-- Active intersecting partner centers around `x ∈ a` at radius `r`. -/
noncomputable def activePartners (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact a.filter (fun y ↦ y ≠ x ∧ dist x y < 2 * r)

lemma activePartners_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    activePartners a x r =
      by classical exact a.filter (fun y ↦ y ≠ x ∧ dist x y < 2 * r) := by rfl

@[simp]
lemma mem_activePartners_iff {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    y ∈ activePartners a x r ↔ y ∈ a ∧ y ≠ x ∧ dist x y < 2 * r := by
  classical simp [activePartners]

lemma activePartners_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    activePartners a x r₁ = activePartners a x r₂ := by
  ext y; simp only [mem_activePartners_iff]
  exact and_congr_right fun hy ↦ and_congr_right fun hne ↦
    dist_lt_two_mul_const_on_Ioo hlo hhi hdisj hx hy hne.symm hr₁ hr₂

/-- Intersection labels `(y, isPos)` on `Metric.sphere x r`. -/
noncomputable def circleInterLabels (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 2) × Bool) :=
  activePartners a x r ×ˢ ({true, false} : Finset Bool)

lemma circleInterLabels_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleInterLabels a x r = activePartners a x r ×ˢ ({true, false} : Finset Bool) := by rfl

@[simp]
lemma mem_circleInterLabels_iff {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {l : EuclideanSpace ℝ (Fin 2) × Bool} :
    l ∈ circleInterLabels a x r ↔ l.1 ∈ activePartners a x r := by simp [circleInterLabels]

lemma circleInterLabels_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    circleInterLabels a x r₁ = circleInterLabels a x r₂ := by
  simp only [circleInterLabels, activePartners_const_on_Ioo hlo hhi hdisj hx hr₁ hr₂]

/-- Raw intersection angle `t_{xy±}(r)` around `x` labeled by `(y, isPos)`. -/
noncomputable def interAngle (x : EuclideanSpace ℝ (Fin 2))
    (l : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) : ℝ :=
  if l.2 then circleInterAnglePos x l.1 r else circleInterAngleNeg x l.1 r

lemma interAngle_def (x : EuclideanSpace ℝ (Fin 2))
    (l : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) :
    interAngle x l r =
      if l.2 then circleInterAnglePos x l.1 r else circleInterAngleNeg x l.1 r := by rfl

/-- Intersection point `x_{xy±}(r)` on `Metric.sphere x r` labeled by `(y, isPos)`. -/
noncomputable def interPoint (x : EuclideanSpace ℝ (Fin 2))
    (l : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  arcPoint x r (interAngle x l r)

lemma interPoint_def (x : EuclideanSpace ℝ (Fin 2))
    (l : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) :
    interPoint x l r = arcPoint x r (interAngle x l r) := by rfl

lemma continuousOn_interAngle (x : EuclideanSpace ℝ (Fin 2))
    (l : EuclideanSpace ℝ (Fin 2) × Bool) :
    ContinuousOn (fun r ↦ interAngle x l r) (Set.Ioi 0) := by
  cases hl : l.2 <;> simp only [interAngle, hl, Bool.false_eq_true, ↓reduceIte,
    circleInterAnglePos_def, circleInterAngleNeg_def]
  · exact continuousOn_const.sub (continuousOn_halfChordAngle x l.1)
  · exact continuousOn_const.add (continuousOn_halfChordAngle x l.1)

lemma interPoint_eq_signed (x : EuclideanSpace ℝ (Fin 2))
    (l : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) :
    interPoint x l r = circleInterPointSigned x l.1 r l.2 := by
  cases hl : l.2 <;> simp [interPoint_def, interAngle_def, circleInterPointSigned_def,
    circleInterPointPos_def, circleInterPointNeg_def, hl]

theorem interPoint_injOn_circleInterLabels {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r) :
    Set.InjOn (fun l ↦ interPoint x l r) (circleInterLabels a x r) := by
  intro l₁ hl₁ l₂ hl₂ heq; dsimp only at heq
  rcases mem_activePartners_iff.mp (mem_circleInterLabels_iff.mp hl₁) with ⟨hy₁, hyx₁, hlt₁⟩
  rcases mem_activePartners_iff.mp (mem_circleInterLabels_iff.mp hl₂) with ⟨hy₂, hyx₂, hlt₂⟩
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  by_cases hy12 : l₁.1 = l₂.1
  · by_cases hs12 : l₁.2 = l₂.2
    · exact Prod.ext hy12 hs12
    · exfalso
      have heq' : circleInterPointPos x l₁.1 r = circleInterPointNeg x l₁.1 r := by
        rw [interPoint_eq_signed, interPoint_eq_signed] at heq
        cases hs1 : l₁.2 <;> cases hs2 : l₂.2 <;> simp_all [circleInterPointSigned_def]
      simp only [circleInterPointPos_def, circleInterPointNeg_def, arcPoint_def,
        circleInterAnglePos_def, circleInterAngleNeg_def] at heq'
      have hud : EuclideanGeometry.unitDir (paperAngle x l₁.1 + halfChordAngle x l₁.1 r) =
          EuclideanGeometry.unitDir (paperAngle x l₁.1 - halfChordAngle x l₁.1 r) :=
        smul_right_injective _ hrpos.ne' (add_left_cancel heq')
      have hcos : Real.cos (2 * halfChordAngle x l₁.1 r) = 1 := by
        have h1 := EuclideanGeometry.inner_unitDir_unitDir
          (paperAngle x l₁.1 + halfChordAngle x l₁.1 r)
          (paperAngle x l₁.1 - halfChordAngle x l₁.1 r)
        rw [← hud, real_inner_self_eq_norm_sq, EuclideanGeometry.norm_unitDir, one_pow] at h1
        convert h1.symm using 2; ring
      have hβ := halfChordAngle_mem_Ioo hyx₁.symm hrpos hlt₁
      have hlt1 := Real.strictAntiOn_cos (a := 0) (b := 2 * halfChordAngle x l₁.1 r)
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith [hβ.1], by linarith [hβ.2]⟩ (by linarith [hβ.1])
      rw [hcos, Real.cos_zero] at hlt1; exact lt_irrefl _ hlt1
  · exfalso; rw [interPoint_eq_signed, interPoint_eq_signed] at heq
    refine no_three_cospherical_on_Ioo hlo hhi hdisj hx hy₁ hy₂ hyx₁.symm hyx₂.symm hy12 hr
      ⟨circleInterPointSigned x l₁.1 r l₁.2,
        dist_circleInterPointSigned_left l₁.2 hyx₁.symm hrpos hlt₁.le,
        dist_circleInterPointSigned_right l₁.2 hyx₁.symm hrpos hlt₁.le,
        heq ▸ dist_circleInterPointSigned_right l₂.2 hyx₂.symm hrpos hlt₂.le⟩

/-- Anchored intersection angle `wrapAngleZeroTwoPi (interAngle x l r - interAngle x l₀ r)`. -/
noncomputable def relInterAngle (x : EuclideanSpace ℝ (Fin 2))
    (l₀ l : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) : ℝ :=
  wrapAngleZeroTwoPi (interAngle x l r - interAngle x l₀ r)

lemma relInterAngle_def (x : EuclideanSpace ℝ (Fin 2))
    (l₀ l : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) :
    relInterAngle x l₀ l r =
      wrapAngleZeroTwoPi (interAngle x l r - interAngle x l₀ r) := by rfl

lemma relInterAngle_self (x : EuclideanSpace ℝ (Fin 2))
    (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) :
    relInterAngle x l₀ l₀ r = 0 := by simp [relInterAngle, wrapAngleZeroTwoPi]

lemma relInterAngle_injOn {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r)
    (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) :
    Set.InjOn (fun l ↦ relInterAngle x l₀ l r) (circleInterLabels a x r) := by
  intro l₁ hl₁ l₂ hl₂ heq
  have hud1 : EuclideanGeometry.unitDir (interAngle x l₁ r - interAngle x l₀ r) =
      EuclideanGeometry.unitDir (interAngle x l₂ r - interAngle x l₀ r) := by
    rw [← unitDir_wrapAngleZeroTwoPi, ← unitDir_wrapAngleZeroTwoPi (interAngle x l₂ r - _)]
    exact congrArg EuclideanGeometry.unitDir heq
  have hud2 := congrArg (EuclideanGeometry.planarRot (interAngle x l₀ r)) hud1
  simp only [EuclideanGeometry.planarRot_unitDir, add_sub_cancel] at hud2
  exact interPoint_injOn_circleInterLabels hrMin hlo hhi hdisj hx hr hl₁ hl₂
    (by simp only [interPoint, arcPoint_def, hud2])

lemma continuousOn_relInterAngle_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {r₁ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r)
    {l₀ l : EuclideanSpace ℝ (Fin 2) × Bool}
    (hl₀ : l₀ ∈ circleInterLabels a x r₁) (hl : l ∈ circleInterLabels a x r₁) :
    ContinuousOn (fun r ↦ relInterAngle x l₀ l r) (Set.Ioo r_l r_r) := by
  by_cases hll₀ : l = l₀
  · subst hll₀
    simpa [relInterAngle_self] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _)
  · have hIoo_pos : Set.Ioo r_l r_r ⊆ Set.Ioi 0 := fun r hr ↦
      Set.mem_Ioi.mpr (by linarith [hr.1, hrMin, hlo])
    let φ : ℝ → ℝ := fun r ↦ interAngle x l r - interAngle x l₀ r
    have hφ_cont : ContinuousOn φ (Set.Ioo r_l r_r) :=
      ((continuousOn_interAngle x l).sub (continuousOn_interAngle x l₀)).mono hIoo_pos
    have hne_wrap : ∀ r ∈ Set.Ioo r_l r_r, wrapAngleZeroTwoPi (φ r) ≠ 0 := fun r hr hzero ↦ by
      have hs := circleInterLabels_const_on_Ioo hlo hhi hdisj hx hr₁ hr
      exact hll₀ (relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀ (hs ▸ hl) (hs ▸ hl₀)
        (by dsimp only; rw [relInterAngle_self]; exact hzero))
    have hfloor_const : ∀ r ∈ Set.Ioo r_l r_r,
        ⌊φ r / (2 * Real.pi)⌋ = ⌊φ r₁ / (2 * Real.pi)⌋ := by
      have haux : ∀ u v : ℝ, u ∈ Set.Ioo r_l r_r → v ∈ Set.Ioo r_l r_r → u ≤ v →
          ⌊φ u / (2 * Real.pi)⌋ = ⌊φ v / (2 * Real.pi)⌋ := fun u v hu hv huv ↦ by
        have hsub : Set.Icc u v ⊆ Set.Ioo r_l r_r := fun t ht ↦
          ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hv.2⟩
        have hdc : ContinuousOn (fun t ↦ φ t / (2 * Real.pi)) (Set.Icc u v) :=
          (hφ_cont.mono hsub).div_const _
        rcases lt_trichotomy ⌊φ u / (2 * Real.pi)⌋ ⌊φ v / (2 * Real.pi)⌋ with hlt | heq | hgt
        · have h1 : φ u / (2 * Real.pi) < ((⌊φ u / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) := by
            push_cast; exact Int.lt_floor_add_one _
          have h2 : ((⌊φ u / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) ≤ (⌊φ v / (2 * Real.pi)⌋ : ℝ) := by
            exact_mod_cast Int.add_one_le_iff.mpr hlt
          rcases intermediate_value_Icc huv hdc ⟨h1.le, h2.trans (Int.floor_le _)⟩ with
            ⟨c, hc, hfc⟩
          exact absurd (wrapAngleZeroTwoPi_eq_zero_iff.mpr
            ⟨_, (div_eq_iff Real.two_pi_pos.ne').mp hfc⟩) (hne_wrap c (hsub hc))
        · exact heq
        · have h1 : φ v / (2 * Real.pi) < ((⌊φ v / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) := by
            push_cast; exact Int.lt_floor_add_one _
          have h2 : ((⌊φ v / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) ≤ (⌊φ u / (2 * Real.pi)⌋ : ℝ) := by
            exact_mod_cast Int.add_one_le_iff.mpr hgt
          rcases intermediate_value_Icc' huv hdc ⟨h1.le, h2.trans (Int.floor_le _)⟩ with
            ⟨c, hc, hfc⟩
          exact absurd (wrapAngleZeroTwoPi_eq_zero_iff.mpr
            ⟨_, (div_eq_iff Real.two_pi_pos.ne').mp hfc⟩) (hne_wrap c (hsub hc))
      intro r hr; rcases le_total r r₁ with h | h
      · exact haux r r₁ hr hr₁ h
      · exact (haux r₁ r hr₁ hr h).symm
    exact (hφ_cont.sub (continuousOn_const :
        ContinuousOn (fun _ : ℝ ↦ (⌊φ r₁ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) _)).congr
      fun r hr ↦ by
        have hfl := hfloor_const r hr; dsimp only [φ] at hfl ⊢
        simp [relInterAngle, wrapAngleZeroTwoPi, hfl]

theorem relInterAngle_lt_iff_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ l₁ l₂ : EuclideanSpace ℝ (Fin 2) × Bool}
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r)
    (hl₀ : l₀ ∈ circleInterLabels a x r₁) (hl₁ : l₁ ∈ circleInterLabels a x r₁)
    (hl₂ : l₂ ∈ circleInterLabels a x r₁) :
    relInterAngle x l₀ l₁ r₁ < relInterAngle x l₀ l₂ r₁ ↔
      relInterAngle x l₀ l₁ r₂ < relInterAngle x l₀ l₂ r₂ := by
  by_cases h12 : l₁ = l₂
  · subst h12; simp
  · have hcont := (continuousOn_relInterAngle_on_Ioo hrMin hlo hhi hdisj hx hr₁ hl₀ hl₁).sub
      (continuousOn_relInterAngle_on_Ioo hrMin hlo hhi hdisj hx hr₁ hl₀ hl₂)
    have hne : ∀ r ∈ Set.Ioo r_l r_r,
        relInterAngle x l₀ l₁ r - relInterAngle x l₀ l₂ r ≠ 0 := fun r hr hzero ↦ by
      have hs := circleInterLabels_const_on_Ioo hlo hhi hdisj hx hr₁ hr
      exact h12 (relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀
        (hs ▸ hl₁) (hs ▸ hl₂) (sub_eq_zero.mp hzero))
    have hsign := sign_const_on_Ioo_of_continuousOn_ne_zero hcont hne hr₁ hr₂
    exact ⟨fun h ↦ sub_neg.mp (neg_of_sign_eq_of_neg hsign (sub_neg.mpr h)),
      fun h ↦ sub_neg.mp (neg_of_sign_eq_of_neg hsign.symm (sub_neg.mpr h))⟩

/-- Cyclic list of intersection labels around `x` ordered by `relInterAngle x l₀ · r`. -/
noncomputable def orderedInterLabels (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) :
    List (EuclideanSpace ℝ (Fin 2) × Bool) := by
  classical
  let s := circleInterLabels a x r
  let angles := (s.image (fun l ↦ relInterAngle x l₀ l r)).sort (· ≤ ·)
  exact angles.map (fun θ ↦
    if h : ∃ l ∈ s, relInterAngle x l₀ l r = θ then Classical.choose h else l₀)

lemma orderedInterLabels_mem_set {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {l₀ l : EuclideanSpace ℝ (Fin 2) × Bool} {r : ℝ}
    (hl : l ∈ orderedInterLabels a x l₀ r) : l ∈ circleInterLabels a x r := by
  classical
  simp only [orderedInterLabels, List.mem_map, Finset.mem_sort, Finset.mem_image] at hl
  rcases hl with ⟨θ, ⟨l', hl', rfl⟩, rfl⟩
  have hex : ∃ l ∈ circleInterLabels a x r,
      relInterAngle x l₀ l r = relInterAngle x l₀ l' r := ⟨l', hl', rfl⟩
  rw [dite_eq_left hex]; exact (Classical.choose_spec hex).1

lemma map_relInterAngle_orderedInterLabels (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) :
    (orderedInterLabels a x l₀ r).map (fun l ↦ relInterAngle x l₀ l r) =
      ((circleInterLabels a x r).image (fun l ↦ relInterAngle x l₀ l r)).sort (· ≤ ·) := by
  classical
  dsimp only [orderedInterLabels]; rw [List.map_map]
  conv_rhs => rw [← List.map_id (((circleInterLabels a x r).image _).sort (· ≤ ·))]
  refine List.map_congr_left fun θ hθ ↦ ?_
  rcases Finset.mem_image.mp ((Finset.mem_sort _).mp hθ) with ⟨l, hl, rfl⟩
  have hex : ∃ l' ∈ circleInterLabels a x r,
      relInterAngle x l₀ l' r = relInterAngle x l₀ l r := ⟨l, hl, rfl⟩
  simp only [Function.comp_apply, id_eq]; rw [dite_eq_left hex]
  exact (Classical.choose_spec hex).2

lemma mem_orderedInterLabels_iff {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {l₀ l : EuclideanSpace ℝ (Fin 2) × Bool} {r : ℝ}
    (hinj : Set.InjOn (fun l' ↦ relInterAngle x l₀ l' r) (circleInterLabels a x r)) :
    l ∈ orderedInterLabels a x l₀ r ↔ l ∈ circleInterLabels a x r := by
  refine ⟨orderedInterLabels_mem_set, fun hl ↦ ?_⟩
  have hθ : relInterAngle x l₀ l r ∈
      (orderedInterLabels a x l₀ r).map (fun l' ↦ relInterAngle x l₀ l' r) := by
    rw [map_relInterAngle_orderedInterLabels, Finset.mem_sort]
    exact Finset.mem_image_of_mem _ hl
  rcases List.mem_map.mp hθ with ⟨l', hl', heq⟩
  rwa [← hinj (orderedInterLabels_mem_set hl') hl heq]

lemma getElem_lt_of_map_sortedLT {α : Type*} {f : α → ℝ} {L : List α}
    (hs : (L.map f).SortedLT) {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    f (L[i]'hi) < f (L[j]'hj) := by
  have h := List.sortedLT_iff_getElem_lt_getElem_of_lt.mp hs
    (hi := by simp [hi]) (hj := by simp [hj]) hij
  rwa [List.getElem_map, List.getElem_map] at h

lemma getElem_le_of_map_sortedLT {α : Type*} {f : α → ℝ} {L : List α}
    (hs : (L.map f).SortedLT) {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) :
    f (L[i]'hi) ≤ f (L[j]'hj) := by
  have h := hs.sortedLE.getElem_le_getElem_of_le (hi := by simp [hi]) (hj := by simp [hj]) hij
  rwa [List.getElem_map, List.getElem_map] at h

private lemma list_map_injOn {α β : Type*} {f : α → β} {s : Set α} (hinj : Set.InjOn f s) :
    ∀ {l₁ l₂ : List α}, (∀ x ∈ l₁, x ∈ s) → (∀ x ∈ l₂, x ∈ s) → l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: t₁, b :: t₂, hs₁, hs₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hinj (hs₁ a List.mem_cons_self) (hs₂ b List.mem_cons_self) h.1,
      list_map_injOn hinj (fun x hx ↦ hs₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hs₂ x (List.mem_cons_of_mem _ hx)) h.2]

theorem orderedInterLabels_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ : EuclideanSpace ℝ (Fin 2) × Bool}
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r)
    (hl₀ : l₀ ∈ circleInterLabels a x r₁) :
    orderedInterLabels a x l₀ r₁ = orderedInterLabels a x l₀ r₂ := by
  have hs_eq := circleInterLabels_const_on_Ioo hlo hhi hdisj hx hr₁ hr₂
  have hinj1 := relInterAngle_injOn hrMin hlo hhi hdisj hx hr₁ l₀
  have hinj2 := relInterAngle_injOn hrMin hlo hhi hdisj hx hr₂ l₀
  let L₁ := orderedInterLabels a x l₀ r₁; let L₂ := orderedInterLabels a x l₀ r₂
  let A₁ := L₁.map (fun l ↦ relInterAngle x l₀ l r₁)
  let A₂ := L₂.map (fun l ↦ relInterAngle x l₀ l r₁)
  have hA1_sort : A₁.SortedLT := by
    dsimp only [A₁, L₁]; rw [map_relInterAngle_orderedInterLabels]; exact Finset.sortedLT_sort _
  have hL2_sort : (L₂.map (fun l ↦ relInterAngle x l₀ l r₂)).SortedLT := by
    dsimp only [L₂]; rw [map_relInterAngle_orderedInterLabels]; exact Finset.sortedLT_sort _
  have hA2_sort : A₂.SortedLT := by
    rw [List.sortedLT_iff_getElem_lt_getElem_of_lt]; intro i j hi hj hij
    simp only [A₂, List.length_map] at hi hj; simp only [A₂, List.getElem_map]
    exact (relInterAngle_lt_iff_on_Ioo hrMin hlo hhi hdisj hx hr₁ hr₂ hl₀
      (hs_eq ▸ orderedInterLabels_mem_set (List.getElem_mem hi))
      (hs_eq ▸ orderedInterLabels_mem_set (List.getElem_mem hj))).mpr
      (getElem_lt_of_map_sortedLT hL2_sort hi hj hij)
  have hmem_iff : ∀ θ : ℝ, θ ∈ A₁ ↔ θ ∈ A₂ := fun θ ↦ by
    simp only [A₁, A₂, List.mem_map]; refine ⟨?_, ?_⟩ <;> rintro ⟨l, hl, rfl⟩
    · refine ⟨l, (mem_orderedInterLabels_iff hinj2).mpr ?_, rfl⟩
      exact hs_eq ▸ ((mem_orderedInterLabels_iff hinj1).mp hl)
    · refine ⟨l, (mem_orderedInterLabels_iff hinj1).mpr ?_, rfl⟩
      exact hs_eq ▸ ((mem_orderedInterLabels_iff hinj2).mp hl)
  exact list_map_injOn hinj1 (fun l hl ↦ orderedInterLabels_mem_set hl)
    (fun l hl ↦ hs_eq ▸ orderedInterLabels_mem_set hl)
    (List.Subset.antisymm_of_sortedLT (fun θ h ↦ (hmem_iff θ).mp h)
      (fun θ h ↦ (hmem_iff θ).mpr h) hA1_sort hA2_sort)

/-- Start angle in `[0, 2 * π)` of the `k`-th elementary arc around `x`. -/
noncomputable def arcStartAngle (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) (k : ℕ) : ℝ :=
  if hk : k < (orderedInterLabels a x l₀ r).length then
    relInterAngle x l₀ ((orderedInterLabels a x l₀ r)[k]'hk) r
  else 0

/-- End angle in `(0, 2 * π]` of the `k`-th elementary arc around `x`. -/
noncomputable def arcEndAngle (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) (k : ℕ) : ℝ :=
  if hk : k + 1 < (orderedInterLabels a x l₀ r).length then
    relInterAngle x l₀ ((orderedInterLabels a x l₀ r)[k + 1]'hk) r
  else 2 * Real.pi

/-- Midpoint of the `k`-th open elementary arc around `x`. -/
noncomputable def arcMidpoint (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ)
    (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  arcPoint x r (interAngle x l₀ r + (arcStartAngle a x l₀ r k + arcEndAngle a x l₀ r k) / 2)

lemma arcStartAngle_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) (k : ℕ) :
    arcStartAngle a x l₀ r k =
      if hk : k < (orderedInterLabels a x l₀ r).length then
        relInterAngle x l₀ ((orderedInterLabels a x l₀ r)[k]'hk) r
      else 0 := by rfl

lemma arcEndAngle_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) (k : ℕ) :
    arcEndAngle a x l₀ r k =
      if hk : k + 1 < (orderedInterLabels a x l₀ r).length then
        relInterAngle x l₀ ((orderedInterLabels a x l₀ r)[k + 1]'hk) r
      else 2 * Real.pi := by rfl

lemma arcMidpoint_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) (k : ℕ) :
    arcMidpoint a x l₀ r k =
      arcPoint x r
        (interAngle x l₀ r + (arcStartAngle a x l₀ r k + arcEndAngle a x l₀ r k) / 2) := by rfl

lemma arcStartAngle_lt_arcEndAngle {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {l₀ : EuclideanSpace ℝ (Fin 2) × Bool} {r : ℝ}
    {k : ℕ} (hk : k < (orderedInterLabels a x l₀ r).length) :
    0 ≤ arcStartAngle a x l₀ r k ∧
      arcStartAngle a x l₀ r k < arcEndAngle a x l₀ r k ∧
      arcEndAngle a x l₀ r k ≤ 2 * Real.pi := by
  have hsort : ((orderedInterLabels a x l₀ r).map (fun l ↦ relInterAngle x l₀ l r)).SortedLT := by
    rw [map_relInterAngle_orderedInterLabels]; exact Finset.sortedLT_sort _
  have hmem_k := wrapAngleZeroTwoPi_mem_Ico
    (interAngle x ((orderedInterLabels a x l₀ r)[k]'hk) r - interAngle x l₀ r)
  refine ⟨by simp [arcStartAngle, hk, relInterAngle, hmem_k.1], ?_, ?_⟩
  · by_cases hk1 : k + 1 < (orderedInterLabels a x l₀ r).length
    · simp only [arcStartAngle, arcEndAngle, hk, hk1, ↓reduceDIte]
      exact getElem_lt_of_map_sortedLT hsort hk hk1 (Nat.lt_succ_self k)
    · simp only [arcStartAngle, arcEndAngle, hk, hk1, ↓reduceDIte]; exact hmem_k.2
  · by_cases hk1 : k + 1 < (orderedInterLabels a x l₀ r).length
    · simp only [arcEndAngle, hk1, ↓reduceDIte]; exact (wrapAngleZeroTwoPi_mem_Ico _).2.le
    · simp [arcEndAngle, hk1]

theorem arcPoint_dist_ne_of_mem_openArc {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a)
    {l₀ : EuclideanSpace ℝ (Fin 2) × Bool} {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r)
    (hinj_rel : Set.InjOn (fun l ↦ relInterAngle x l₀ l r) (circleInterLabels a x r))
    {k : ℕ} (hk : k < (orderedInterLabels a x l₀ r).length)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo (arcStartAngle a x l₀ r k) (arcEndAngle a x l₀ r k))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ a) (hyx : y ≠ x) :
    dist (arcPoint x r (interAngle x l₀ r + φ)) y ≠ r := by
  intro heq
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  have hp_x : dist (arcPoint x r (interAngle x l₀ r + φ)) x = r := by
    rw [dist_arcPoint, abs_of_pos hrpos]
  have hle : dist x y ≤ 2 * r := by
    have htri := dist_triangle x (arcPoint x r (interAngle x l₀ r + φ)) y
    rw [dist_comm x (arcPoint x r (interAngle x l₀ r + φ)), hp_x, heq] at htri; linarith
  have hlt := lt_of_le_of_ne hle (dist_ne_two_mul_on_Ioo hlo hhi hdisj hx hy hyx.symm hr)
  obtain ⟨isPos, hp_eq⟩ : ∃ isPos : Bool,
      arcPoint x r (interAngle x l₀ r + φ) = interPoint x (y, isPos) r := by
    rcases (mem_sphere_inter_sphere_iff hyx.symm hrpos hle).mp
        ⟨Metric.mem_sphere.mpr hp_x, Metric.mem_sphere.mpr heq⟩ with h | h
    · exact ⟨true, by simpa [interPoint, interAngle, circleInterPointPos_def] using h⟩
    · exact ⟨false, by simpa [interPoint, interAngle, circleInterPointNeg_def] using h⟩
  let l : EuclideanSpace ℝ (Fin 2) × Bool := (y, isPos)
  have hl_mem : l ∈ circleInterLabels a x r :=
    mem_circleInterLabels_iff.mpr (mem_activePartners_iff.mpr ⟨hy, hyx, hlt⟩)
  have hud1 : EuclideanGeometry.unitDir (interAngle x l₀ r + φ) =
      EuclideanGeometry.unitDir (interAngle x l r) := by
    simp only [interPoint, arcPoint_def] at hp_eq
    exact smul_right_injective _ hrpos.ne' (add_left_cancel hp_eq)
  have hud2 := congrArg (EuclideanGeometry.planarRot (-interAngle x l₀ r)) hud1
  simp only [EuclideanGeometry.planarRot_unitDir, neg_add_cancel_left] at hud2
  rw [show -interAngle x l₀ r + interAngle x l r = interAngle x l r - interAngle x l₀ r by ring,
    ← unitDir_wrapAngleZeroTwoPi (interAngle x l r - interAngle x l₀ r)] at hud2
  have hbounds := arcStartAngle_lt_arcEndAngle hk
  have hφ_eq : φ = relInterAngle x l₀ l r := unitDir_injOn_Ico
    ⟨by linarith [hbounds.1, hφ.1], by linarith [hbounds.2.2, hφ.2]⟩
    (wrapAngleZeroTwoPi_mem_Ico _) hud2
  rcases List.mem_iff_getElem.mp ((mem_orderedInterLabels_iff hinj_rel).mpr hl_mem) with
    ⟨j, hj, hjl⟩
  have hsort : ((orderedInterLabels a x l₀ r).map (fun l' ↦ relInterAngle x l₀ l' r)).SortedLT := by
    rw [map_relInterAngle_orderedInterLabels]; exact Finset.sortedLT_sort _
  rcases le_or_gt j k with hjk | hkj
  · have hle_j : relInterAngle x l₀ ((orderedInterLabels a x l₀ r)[j]'hj) r ≤
        arcStartAngle a x l₀ r k := by
      simp only [arcStartAngle, hk, ↓reduceDIte]; exact getElem_le_of_map_sortedLT hsort hj hk hjk
    rw [hjl, ← hφ_eq] at hle_j; linarith [hφ.1]
  · have hk1 : k + 1 < (orderedInterLabels a x l₀ r).length := Nat.lt_of_le_of_lt hkj hj
    have hle_j : arcEndAngle a x l₀ r k ≤
        relInterAngle x l₀ ((orderedInterLabels a x l₀ r)[j]'hj) r := by
      simp only [arcEndAngle, hk1, ↓reduceDIte]
      exact getElem_le_of_map_sortedLT hsort hk1 hj (Nat.succ_le_of_lt hkj)
    rw [hjl, ← hφ_eq] at hle_j; linarith [hφ.2]

private lemma continuousOn_arcPoint_shift (x : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ)
    (s : Set ℝ) : ContinuousOn (fun t ↦ arcPoint x r (θ₀ + t)) s := by
  simp_rw [arcPoint_def]
  exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ x) s).add
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ r) s).smul
      (continuous_unitDir.comp_continuousOn
        (continuousOn_const.add continuousOn_id : ContinuousOn (fun t ↦ θ₀ + t) s)))

theorem arcPoint_mem_frontier_possiblePos_iff_arcMidpoint
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a)
    {l₀ : EuclideanSpace ℝ (Fin 2) × Bool} {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r)
    {k : ℕ} (hk : k < (orderedInterLabels a x l₀ r).length)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo (arcStartAngle a x l₀ r k) (arcEndAngle a x l₀ r k)) :
    arcPoint x r (interAngle x l₀ r + φ) ∈ frontier (possiblePos a v r) ↔
      IsRelevantPoint a v r (arcMidpoint a x l₀ r k) := by
  have hrpos : 0 < r := by linarith [hr.1, hrMin, hlo]
  have hinj := relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀
  have hbounds := arcStartAngle_lt_arcEndAngle hk
  let φ_m := (arcStartAngle a x l₀ r k + arcEndAngle a x l₀ r k) / 2
  have hφ_m : φ_m ∈ Set.Ioo (arcStartAngle a x l₀ r k) (arcEndAngle a x l₀ r k) :=
    ⟨by dsimp [φ_m]; linarith [hbounds.2.1], by dsimp [φ_m]; linarith [hbounds.2.1]⟩
  have hsign_eq : ∀ y ∈ a, y ≠ x →
      Real.sign (dist (arcPoint x r (interAngle x l₀ r + φ)) y - r) =
      Real.sign (dist (arcMidpoint a x l₀ r k) y - r) := fun y hy hyx ↦
    sign_const_on_Ioo_of_continuousOn_ne_zero
      (((continuous_id.dist continuous_const).comp_continuousOn
        (continuousOn_arcPoint_shift x r (interAngle x l₀ r) _)).sub continuousOn_const)
      (fun t ht heq ↦ arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr hinj hk ht hy hyx
        (sub_eq_zero.mp heq)) hφ hφ_m
  constructor
  · intro hp
    refine isRelevantPoint_mono_of_sign_eq hva (fun z hzv heq ↦ ?_) (fun z hzav heq ↦ ?_)
      (fun z hza heq ↦ ?_) (isRelevantPoint_of_mem_frontier_possiblePos hp)
    · rcases eq_or_ne z x with rfl | hzx
      · rw [arcMidpoint, dist_arcPoint, abs_of_pos hrpos]
      · exact absurd heq
          (arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr hinj hk hφ (hva hzv) hzx)
    · rcases eq_or_ne z x with rfl | hzx
      · rw [arcMidpoint, dist_arcPoint, abs_of_pos hrpos]
      · exact absurd heq (arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr hinj hk hφ
          (Finset.mem_sdiff.mp hzav).1 hzx)
    · by_cases hzx : z = x
      · subst hzx; exact absurd (by rw [dist_arcPoint, abs_of_pos hrpos]) heq
      · exact hsign_eq z hza hzx
  · intro hrel
    refine arcPoint_mem_frontier_possiblePos hx hrpos (fun y hyv hyx ↦ ?_) (fun y hyav hyx ↦ ?_)
    · have hne :=
        arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr hinj hk hφ_m (hva hyv) hyx
      have hsub : dist (arcMidpoint a x l₀ r k) y - r < 0 :=
        sub_neg.mpr (lt_of_le_of_ne ((isRelevantPoint_iff.mp hrel).1 y hyv) hne)
      linarith [neg_of_sign_eq_of_neg (hsign_eq y (hva hyv) hyx).symm hsub]
    · have hya := (Finset.mem_sdiff.mp hyav).1
      have hne := arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr hinj hk hφ_m hya hyx
      have hsub : 0 < dist (arcMidpoint a x l₀ r k) y - r :=
        sub_pos.mpr (lt_of_le_of_ne ((isRelevantPoint_iff.mp hrel).2 y hyav) hne.symm)
      linarith [pos_of_sign_eq_of_pos (hsign_eq y hya hyx).symm hsub]

theorem arcPoint_mem_frontier_nonEmptyPos_iff_arcMidpoint
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a)
    {l₀ : EuclideanSpace ℝ (Fin 2) × Bool} {r : ℝ} (hr : r ∈ Set.Ioo r_l r_r)
    {k : ℕ} (hk : k < (orderedInterLabels a x l₀ r).length)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo (arcStartAngle a x l₀ r k) (arcEndAngle a x l₀ r k)) :
    arcPoint x r (interAngle x l₀ r + φ) ∈ frontier (nonEmptyPos a r) ↔
      IsNonEmptyRelevantPoint a r (arcMidpoint a x l₀ r k) := by
  rw [← frontier_compl, ← possiblePos_empty_eq_compl_nonEmptyPos,
    arcPoint_mem_frontier_possiblePos_iff_arcMidpoint (Finset.empty_subset a) hrMin hlo hhi hdisj
      hx hr hk hφ]
  simp [isRelevantPoint_iff, isNonEmptyRelevantPoint_iff]

/-- Active elementary boundary arc indices around `x` for `possiblePos a v r`. -/
noncomputable def activeElementaryArcIndices (a v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) : Finset ℕ := by
  classical
  exact Finset.filter (fun k ↦ IsRelevantPoint a v r (arcMidpoint a x l₀ r k))
    (Finset.range (orderedInterLabels a x l₀ r).length)

/-- Active elementary boundary arc indices around `x` for `nonEmptyPos a r`. -/
noncomputable def nonEmptyActiveElementaryArcIndices (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) : Finset ℕ := by
  classical
  exact Finset.filter (fun k ↦ IsNonEmptyRelevantPoint a r (arcMidpoint a x l₀ r k))
    (Finset.range (orderedInterLabels a x l₀ r).length)

lemma activeElementaryArcIndices_def (a v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) :
    activeElementaryArcIndices a v x l₀ r = by
      classical
      exact Finset.filter (fun k ↦ IsRelevantPoint a v r (arcMidpoint a x l₀ r k))
        (Finset.range (orderedInterLabels a x l₀ r).length) := by rfl

lemma mem_activeElementaryArcIndices_iff {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {l₀ : EuclideanSpace ℝ (Fin 2) × Bool} {r : ℝ} {k : ℕ} :
    k ∈ activeElementaryArcIndices a v x l₀ r ↔
      k < (orderedInterLabels a x l₀ r).length ∧
        IsRelevantPoint a v r (arcMidpoint a x l₀ r k) := by
  classical
  simp [activeElementaryArcIndices]

lemma nonEmptyActiveElementaryArcIndices_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (l₀ : EuclideanSpace ℝ (Fin 2) × Bool) (r : ℝ) :
    nonEmptyActiveElementaryArcIndices a x l₀ r = by
      classical
      exact Finset.filter (fun k ↦ IsNonEmptyRelevantPoint a r (arcMidpoint a x l₀ r k))
        (Finset.range (orderedInterLabels a x l₀ r).length) := by rfl

lemma mem_nonEmptyActiveElementaryArcIndices_iff {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {l₀ : EuclideanSpace ℝ (Fin 2) × Bool} {r : ℝ} {k : ℕ} :
    k ∈ nonEmptyActiveElementaryArcIndices a x l₀ r ↔
      k < (orderedInterLabels a x l₀ r).length ∧
        IsNonEmptyRelevantPoint a r (arcMidpoint a x l₀ r k) := by
  classical
  simp [nonEmptyActiveElementaryArcIndices]

private lemma continuousOn_arcMidpoint_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a)
    {l₀ : EuclideanSpace ℝ (Fin 2) × Bool} {r₁ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r)
    (hl₀ : l₀ ∈ circleInterLabels a x r₁)
    {k : ℕ} (hk : k < (orderedInterLabels a x l₀ r₁).length) :
    ContinuousOn (fun r ↦ arcMidpoint a x l₀ r k) (Set.Ioo r_l r_r) := by
  have hIoo_pos : Set.Ioo r_l r_r ⊆ Set.Ioi 0 := fun r hr ↦
    Set.mem_Ioi.mpr (by linarith [hr.1, hrMin, hlo])
  have hs_eq : ∀ r ∈ Set.Ioo r_l r_r,
      orderedInterLabels a x l₀ r = orderedInterLabels a x l₀ r₁ := fun r hr ↦
    orderedInterLabels_const_on_Ioo hrMin hlo hhi hdisj hx hr hr₁
      ((circleInterLabels_const_on_Ioo hlo hhi hdisj hx hr₁ hr) ▸ hl₀)
  let L₁ := orderedInterLabels a x l₀ r₁
  have hstart : ContinuousOn (fun r ↦ arcStartAngle a x l₀ r k) (Set.Ioo r_l r_r) := by
    refine (continuousOn_relInterAngle_on_Ioo hrMin hlo hhi hdisj hx hr₁ hl₀
      (orderedInterLabels_mem_set (List.getElem_mem hk))).congr fun r hr ↦ ?_
    have hk' : k < (orderedInterLabels a x l₀ r).length := by rw [hs_eq r hr]; exact hk
    simp only [arcStartAngle, hk', ↓reduceDIte]; congr 1; simp only [hs_eq r hr]
  have hend : ContinuousOn (fun r ↦ arcEndAngle a x l₀ r k) (Set.Ioo r_l r_r) := by
    by_cases hk1 : k + 1 < L₁.length
    · refine (continuousOn_relInterAngle_on_Ioo hrMin hlo hhi hdisj hx hr₁ hl₀
        (orderedInterLabels_mem_set (List.getElem_mem hk1))).congr fun r hr ↦ ?_
      have hk1' : k + 1 < (orderedInterLabels a x l₀ r).length := by rw [hs_eq r hr]; exact hk1
      simp only [arcEndAngle, hk1', ↓reduceDIte]; congr 1; dsimp only [L₁]; simp only [hs_eq r hr]
    · refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ 2 * Real.pi) _).congr fun r hr ↦ ?_
      have hk1' : ¬ k + 1 < (orderedInterLabels a x l₀ r).length := by rw [hs_eq r hr]; exact hk1
      simp only [arcEndAngle, hk1', ↓reduceDIte]
  simp_rw [arcMidpoint, arcPoint_def]
  exact continuousOn_const.add (continuousOn_id.smul (continuous_unitDir.comp_continuousOn
    (((continuousOn_interAngle x l₀).mono hIoo_pos).add ((hstart.add hend).div_const 2))))

theorem activeElementaryArcIndices_const_on_Ioo
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ : EuclideanSpace ℝ (Fin 2) × Bool}
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r)
    (hl₀ : l₀ ∈ circleInterLabels a x r₁) :
    activeElementaryArcIndices a v x l₀ r₁ = activeElementaryArcIndices a v x l₀ r₂ := by
  classical
  have hL := orderedInterLabels_const_on_Ioo hrMin hlo hhi hdisj hx hr₁ hr₂ hl₀
  ext k; simp only [activeElementaryArcIndices, Finset.mem_filter, Finset.mem_range, ← hL]
  refine and_congr_right fun hk ↦ ?_
  have hmid_cont := continuousOn_arcMidpoint_on_Ioo hrMin hlo hhi hdisj hx hr₁ hl₀ hk
  have hne_at : ∀ r ∈ Set.Ioo r_l r_r, ∀ y ∈ a, y ≠ x →
      dist (arcMidpoint a x l₀ r k) y ≠ r := fun r hr y hy hyx ↦ by
    have hk_r : k < (orderedInterLabels a x l₀ r).length := by
      rw [← orderedInterLabels_const_on_Ioo hrMin hlo hhi hdisj hx hr₁ hr hl₀]; exact hk
    have hb := arcStartAngle_lt_arcEndAngle hk_r
    exact arcPoint_dist_ne_of_mem_openArc hrMin hlo hhi hdisj hx hr
      (relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀) hk_r
      ⟨by linarith [hb.2.1], by linarith [hb.2.1]⟩ hy hyx
  have hsign : ∀ y ∈ a, y ≠ x →
      Real.sign (dist (arcMidpoint a x l₀ r₁ k) y - r₁) =
      Real.sign (dist (arcMidpoint a x l₀ r₂ k) y - r₂) := fun y hy hyx ↦
    sign_const_on_Ioo_of_continuousOn_ne_zero
      (((continuous_id.dist continuous_const).comp_continuousOn hmid_cont).sub continuousOn_id)
      (fun r hr hzero ↦ hne_at r hr y hy hyx (sub_eq_zero.mp hzero)) hr₁ hr₂
  have haux : ∀ u w : ℝ, u ∈ Set.Ioo r_l r_r → w ∈ Set.Ioo r_l r_r →
      (∀ y ∈ a, y ≠ x → Real.sign (dist (arcMidpoint a x l₀ u k) y - u) =
        Real.sign (dist (arcMidpoint a x l₀ w k) y - w)) →
      IsRelevantPoint a v u (arcMidpoint a x l₀ u k) →
      IsRelevantPoint a v w (arcMidpoint a x l₀ w k) := fun u w hu hw hs ↦ by
    have hup : 0 < u := by linarith [hu.1, hrMin, hlo]
    have hwp : 0 < w := by linarith [hw.1, hrMin, hlo]
    refine isRelevantPoint_mono_of_sign_eq hva (fun z hzv heq ↦ ?_) (fun z hzav heq ↦ ?_)
      (fun z hza heq ↦ ?_)
    · rcases eq_or_ne z x with rfl | hzx
      · rw [arcMidpoint, dist_arcPoint, abs_of_pos hwp]
      · exact absurd heq (hne_at u hu z (hva hzv) hzx)
    · rcases eq_or_ne z x with rfl | hzx
      · rw [arcMidpoint, dist_arcPoint, abs_of_pos hwp]
      · exact absurd heq (hne_at u hu z (Finset.mem_sdiff.mp hzav).1 hzx)
    · by_cases hzx : z = x
      · subst hzx; exact absurd (by rw [arcMidpoint, dist_arcPoint, abs_of_pos hup]) heq
      · exact hs z hza hzx
  exact ⟨haux r₁ r₂ hr₁ hr₂ hsign, haux r₂ r₁ hr₂ hr₁ (fun y hy hyx ↦ (hsign y hy hyx).symm)⟩

theorem nonEmptyActiveElementaryArcIndices_const_on_Ioo
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ : EuclideanSpace ℝ (Fin 2) × Bool}
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r)
    (hl₀ : l₀ ∈ circleInterLabels a x r₁) :
    nonEmptyActiveElementaryArcIndices a x l₀ r₁ =
      nonEmptyActiveElementaryArcIndices a x l₀ r₂ := by
  classical
  have h := activeElementaryArcIndices_const_on_Ioo (Finset.empty_subset a)
    hrMin hlo hhi hdisj hx hr₁ hr₂ hl₀
  ext k
  simp only [nonEmptyActiveElementaryArcIndices, Finset.mem_filter, Finset.mem_range,
    isNonEmptyRelevantPoint_iff]
  have hk := Finset.ext_iff.mp h k
  simp only [activeElementaryArcIndices, Finset.mem_filter, Finset.mem_range,
    isRelevantPoint_iff, Finset.notMem_empty, false_implies,
    implies_true, Finset.sdiff_empty, true_and] at hk
  exact hk

/-- Total number of active elementary boundary subcurves of `possiblePos a v r`. -/
noncomputable def boundarySubcurveCount (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : ℕ := by
  classical
  exact ∑ x ∈ a, if h : (circleInterLabels a x r).Nonempty then
    (activeElementaryArcIndices a v x (Classical.choose h) r).card
  else if IsRelevantPoint a v r (arcPoint x r 0) then 1 else 0

/-- Total number of active elementary boundary subcurves of `nonEmptyPos a r`. -/
noncomputable def nonEmptyBoundarySubcurveCount (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (r : ℝ) : ℕ := by
  classical
  exact ∑ x ∈ a, if h : (circleInterLabels a x r).Nonempty then
    (nonEmptyActiveElementaryArcIndices a x (Classical.choose h) r).card
  else if IsNonEmptyRelevantPoint a r (arcPoint x r 0) then 1 else 0

private lemma choose_eq_of_eq {α : Type*} {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) : Classical.choose h₁ = Classical.choose h₂ := by
  subst hs; rfl

/-- On `(r_l, r_{l+1}) ⊆ [rMin, rMax]` disjoint from `criticalRadiusSet`,
`boundarySubcurveCount a v r` is constant (Lemma 5). -/
theorem boundarySubcurveCount_const_on_Ioo
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    boundarySubcurveCount a v r₁ = boundarySubcurveCount a v r₂ := by
  classical
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hs_eq := circleInterLabels_const_on_Ioo hlo hhi hdisj hx hr₁ hr₂
  by_cases h1 : (circleInterLabels a x r₁).Nonempty
  · have h2 : (circleInterLabels a x r₂).Nonempty := hs_eq ▸ h1
    rw [dite_eq_left h1, dite_eq_left h2, ← choose_eq_of_eq hs_eq h1 h2]
    exact congrArg Finset.card (activeElementaryArcIndices_const_on_Ioo hva hrMin hlo hhi hdisj
      hx hr₁ hr₂ (Classical.choose_spec h1))
  · have h2 : ¬ (circleInterLabels a x r₂).Nonempty := by rw [← hs_eq]; exact h1
    rw [dite_eq_right h1, dite_eq_right h2]
    have hgt : ∀ y ∈ a, y ≠ x → ∀ r ∈ Set.Ioo r_l r_r, 2 * r < dist x y := fun y hy hyx r hr ↦ by
      have hnot : ¬ dist x y < 2 * r₁ := fun hlt ↦ h1 ⟨(y, true),
        mem_circleInterLabels_iff.mpr (mem_activePartners_iff.mpr ⟨hy, hyx, hlt⟩)⟩
      have hnot_r : ¬ dist x y < 2 * r := fun hlt ↦
        hnot ((dist_lt_two_mul_const_on_Ioo hlo hhi hdisj hx hy hyx.symm hr hr₁).mp hlt)
      exact lt_of_le_of_ne (not_lt.mp hnot_r)
        (dist_ne_two_mul_on_Ioo hlo hhi hdisj hx hy hyx.symm hr).symm
    have hchar : ∀ r : ℝ, 0 < r → r ∈ Set.Ioo r_l r_r →
        (IsRelevantPoint a v r (arcPoint x r 0) ↔ ∀ y ∈ v, y = x) := fun r hrpos hrI ↦ by
      rw [isRelevantPoint_iff]
      refine ⟨fun hrel y hyv ↦ by_contra fun hyx ↦ ?_, fun hsub ↦ ⟨fun y hyv ↦ ?_, fun y hyav ↦ ?_⟩⟩
      · have h2r := hgt y (hva hyv) hyx r hrI
        have htri := dist_triangle x (arcPoint x r 0) y
        rw [dist_comm x (arcPoint x r 0), dist_arcPoint, abs_of_pos hrpos] at htri
        linarith [hrel.1 y hyv]
      · rw [hsub y hyv, dist_arcPoint, abs_of_pos hrpos]
      · rcases Finset.mem_sdiff.mp hyav with ⟨hya, _⟩
        rcases eq_or_ne y x with rfl | hyx
        · rw [dist_arcPoint, abs_of_pos hrpos]
        · have h2r := hgt y hya hyx r hrI; have htri := dist_triangle x (arcPoint x r 0) y
          rw [dist_comm x (arcPoint x r 0), dist_arcPoint, abs_of_pos hrpos] at htri; linarith
    have hrel_iff : IsRelevantPoint a v r₁ (arcPoint x r₁ 0) ↔
        IsRelevantPoint a v r₂ (arcPoint x r₂ 0) :=
      (hchar r₁ (by linarith [hr₁.1, hrMin, hlo]) hr₁).trans
        (hchar r₂ (by linarith [hr₂.1, hrMin, hlo]) hr₂).symm
    simp only [hrel_iff]

theorem nonEmptyBoundarySubcurveCount_const_on_Ioo
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    nonEmptyBoundarySubcurveCount a r₁ = nonEmptyBoundarySubcurveCount a r₂ := by
  have h := boundarySubcurveCount_const_on_Ioo (Finset.empty_subset a) hrMin hlo hhi hdisj hr₁ hr₂
  have heq : ∀ r : ℝ, nonEmptyBoundarySubcurveCount a r = boundarySubcurveCount a ∅ r := fun r ↦ by
    classical
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hne : (circleInterLabels a x r).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne]; congr 1; ext k
      simp [activeElementaryArcIndices, nonEmptyActiveElementaryArcIndices,
        isRelevantPoint_iff, isNonEmptyRelevantPoint_iff]
    · rw [dite_eq_right hne, dite_eq_right hne]
      simp [isRelevantPoint_iff, isNonEmptyRelevantPoint_iff]
  rw [heq r₁, heq r₂, h]

theorem boundarySubcurveCount_const_on_adj_sortedCriticalRadii
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax : ℝ} (hrMin : 0 ≤ rMin) (hMinMax : rMin ≤ rMax) {l : ℕ}
    (hl : l + 1 < (sortedCriticalRadii a rMin rMax).length)
    {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo (sortedCriticalRadii a rMin rMax)[l]
      (sortedCriticalRadii a rMin rMax)[l + 1])
    (hr₂ : r₂ ∈ Set.Ioo (sortedCriticalRadii a rMin rMax)[l]
      (sortedCriticalRadii a rMin rMax)[l + 1]) :
    boundarySubcurveCount a v r₁ = boundarySubcurveCount a v r₂ :=
  boundarySubcurveCount_const_on_Ioo hva hrMin
    (mem_criticalRadiusSet_mem_Icc hMinMax (mem_sortedCriticalRadii_iff.mp (List.getElem_mem _))).1
    (mem_criticalRadiusSet_mem_Icc hMinMax (mem_sortedCriticalRadii_iff.mp (List.getElem_mem _))).2
    (disjoint_Ioo_criticalRadiusSet_of_adj hl).2 hr₁ hr₂

theorem nonEmptyBoundarySubcurveCount_const_on_adj_sortedCriticalRadii
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax : ℝ} (hrMin : 0 ≤ rMin) (hMinMax : rMin ≤ rMax) {l : ℕ}
    (hl : l + 1 < (sortedCriticalRadii a rMin rMax).length)
    {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo (sortedCriticalRadii a rMin rMax)[l]
      (sortedCriticalRadii a rMin rMax)[l + 1])
    (hr₂ : r₂ ∈ Set.Ioo (sortedCriticalRadii a rMin rMax)[l]
      (sortedCriticalRadii a rMin rMax)[l + 1]) :
    nonEmptyBoundarySubcurveCount a r₁ = nonEmptyBoundarySubcurveCount a r₂ :=
  nonEmptyBoundarySubcurveCount_const_on_Ioo hrMin
    (mem_criticalRadiusSet_mem_Icc hMinMax (mem_sortedCriticalRadii_iff.mp (List.getElem_mem _))).1
    (mem_criticalRadiusSet_mem_Icc hMinMax (mem_sortedCriticalRadii_iff.mp (List.getElem_mem _))).2
    (disjoint_Ioo_criticalRadiusSet_of_adj hl).2 hr₁ hr₂

end BoundarySubcurves

end Papers.arxiv_2512_05539
