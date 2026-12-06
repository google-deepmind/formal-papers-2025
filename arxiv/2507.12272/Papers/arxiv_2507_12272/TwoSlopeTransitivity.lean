module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeison Amorocho, Javier Camargo, Sergio
   Macías, "Orbit sets, transitivity, and sensitivity with upper semicontinuous maps",
   arXiv:2507.12272, https://arxiv.org/abs/2507.12272. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12272.Defs
import Papers.arxiv_2507_12272.Semicontinuity
import Papers.arxiv_2507_12272.Sensitivity
import PaperLib.Dynamics.Interval.UnimodalMap
import Mathlib.Topology.Order.OrderClosed

/-!
# Two-Slope Interval Example: Transitivity Without Weak Dense Orbit

This module formalizes Example 5.4 (`\label{fig:enter-label}`) of `arXiv:2507.12272` under
standard Lean axioms, constructing an upper semicontinuous compact-valued map
$F : [0, 1] \to \mathcal{K}([0, 1])$ from a continuous two-slope piecewise-linear interval map $h$
that is set-transitive yet admits no point with a weak dense orbit.

## Main declarations

- `twoSlopeMap`, `twoSlopeMap_apply`, `continuous_twoSlopeMap`, `twoSlopeMap_oneSixth`,
  `twoSlopeMap_fiveSixth`, `exists_denseOrbit_twoSlopeMap_left_right`: the two-slope map on
  $[0, 1]$, its fixed points $1/6$ and $5/6$, and half-interval dense orbits via semiconjugacy
  with the tent map.
- `transNoWeakDenseF`, `coe_transNoWeakDenseF_oneSixth`, `coe_transNoWeakDenseF_fiveSixth`,
  `coe_transNoWeakDenseF_of_ne`, `upperHemicontinuous_transNoWeakDenseF`,
  `isSetTransitive_transNoWeakDenseF`, `not_hasSetWeakDenseOrbit_transNoWeakDenseF`,
  `exists_upperHemicontinuous_isSetTransitive_no_weakDenseOrbit`: upper semicontinuity,
  transitivity, and absence of weak dense orbits.

## Source correspondence

- `arXiv:2507.12272`, Section 5 (`\label{DensOrbTrans}`), Example 5.4 (`\label{fig:enter-label}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology

section Example54

private noncomputable def twoSlopeReal (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then -2 * x + 1 / 2
  else if x ≤ 3 / 4 then 2 * x - 1 / 2
  else -2 * x + 5 / 2

private lemma twoSlopeReal_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    twoSlopeReal x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [twoSlopeReal]
  split_ifs with h1 h2
  · exact ⟨by linarith, by linarith [hx.1]⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith [hx.2], by linarith⟩

/-- **Example 5.4 (`\label{fig:enter-label}`)**: The continuous piecewise-linear map
$h : [0, 1] \to [0, 1]$ with slopes $-2, 2, -2$ on $[0, 1/4]$, $[1/4, 3/4]$, $[3/4, 1]$. -/
noncomputable def twoSlopeMap (x : unitInterval) : unitInterval :=
  ⟨twoSlopeReal x, twoSlopeReal_mem_Icc x.2⟩

/-- **Example 5.4**: Formula for `twoSlopeMap x`. -/
theorem twoSlopeMap_apply (x : unitInterval) :
    (twoSlopeMap x : ℝ) =
      if (x : ℝ) ≤ 1 / 4 then -2 * (x : ℝ) + 1 / 2
      else if (x : ℝ) ≤ 3 / 4 then 2 * (x : ℝ) - 1 / 2
      else -2 * (x : ℝ) + 5 / 2 := by
  simp only [twoSlopeMap, twoSlopeReal]

private lemma continuous_twoSlopeReal : Continuous twoSlopeReal := by
  rw [show twoSlopeReal = fun x : ℝ ↦
      if x ≤ 1 / 4 then -2 * x + 1 / 2 else if x ≤ 3 / 4 then 2 * x - 1 / 2
      else -2 * x + 5 / 2 from rfl]
  refine Continuous.if_le ((continuous_const.mul continuous_id).add continuous_const)
    (Continuous.if_le ((continuous_const.mul continuous_id).sub continuous_const)
      ((continuous_const.mul continuous_id).add continuous_const) continuous_id continuous_const
      fun x hx ↦ by subst hx; norm_num)
    continuous_id continuous_const fun x hx ↦ by subst hx; norm_num

/-- **Example 5.4**: `twoSlopeMap` is continuous on `[0, 1]`. -/
theorem continuous_twoSlopeMap : Continuous twoSlopeMap :=
  (continuous_twoSlopeReal.comp continuous_subtype_val).subtype_mk _

private noncomputable def oneSixthUnit : unitInterval := ⟨1 / 6, by norm_num, by norm_num⟩
private noncomputable def fiveSixthUnit : unitInterval := ⟨5 / 6, by norm_num, by norm_num⟩

/-- **Example 5.4**: `1 / 6` is a fixed point of `twoSlopeMap`. -/
theorem twoSlopeMap_oneSixth :
    twoSlopeMap ⟨1 / 6, by norm_num, by norm_num⟩ = ⟨1 / 6, by norm_num, by norm_num⟩ := by
  apply Subtype.ext; rw [twoSlopeMap_apply]; norm_num

/-- **Example 5.4**: `5 / 6` is a fixed point of `twoSlopeMap`. -/
theorem twoSlopeMap_fiveSixth :
    twoSlopeMap ⟨5 / 6, by norm_num, by norm_num⟩ = ⟨5 / 6, by norm_num, by norm_num⟩ := by
  apply Subtype.ext; rw [twoSlopeMap_apply]; norm_num

private lemma twoSlopeMap_oneSixthUnit : twoSlopeMap oneSixthUnit = oneSixthUnit :=
  twoSlopeMap_oneSixth

private lemma twoSlopeMap_fiveSixthUnit : twoSlopeMap fiveSixthUnit = fiveSixthUnit :=
  twoSlopeMap_fiveSixth

private noncomputable def leftConjugacy (u : unitInterval) : unitInterval :=
  ⟨(1 - (u : ℝ)) / 2, by linarith [u.2.2], by linarith [u.2.1]⟩

private noncomputable def leftConjugacyInv (x : unitInterval) : unitInterval :=
  ⟨min 1 (max 0 (1 - 2 * (x : ℝ))), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma coe_leftConjugacy (u : unitInterval) :
    (leftConjugacy u : ℝ) = (1 - (u : ℝ)) / 2 := rfl

private lemma coe_leftConjugacyInv (x : unitInterval) :
    (leftConjugacyInv x : ℝ) = min 1 (max 0 (1 - 2 * (x : ℝ))) := rfl

private lemma continuous_leftConjugacy : Continuous leftConjugacy :=
  ((continuous_const.sub continuous_subtype_val).div_const 2).subtype_mk _

private lemma leftConjugacy_leftConjugacyInv {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) :
    leftConjugacy (leftConjugacyInv x) = x := by
  apply Subtype.ext
  rw [coe_leftConjugacy, coe_leftConjugacyInv,
    max_eq_right (by linarith), min_eq_right (by linarith [x.2.1])]
  ring

private lemma semiconj_leftConjugacy :
    Function.Semiconj leftConjugacy tentMap twoSlopeMap := by
  intro u
  apply Subtype.ext
  rw [twoSlopeMap_apply, coe_leftConjugacy, coe_leftConjugacy]
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · rw [tentMap_of_le_half hu]
    split_ifs <;> linarith [u.2.1, u.2.2]
  · push Not at hu
    rw [tentMap_of_half_le (le_of_lt hu)]
    split_ifs <;> linarith [u.2.1, u.2.2]

private noncomputable def rightConjugacy (u : unitInterval) : unitInterval :=
  ⟨(1 + (u : ℝ)) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩

private noncomputable def rightConjugacyInv (x : unitInterval) : unitInterval :=
  ⟨min 1 (max 0 (2 * (x : ℝ) - 1)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma coe_rightConjugacy (u : unitInterval) :
    (rightConjugacy u : ℝ) = (1 + (u : ℝ)) / 2 := rfl

private lemma coe_rightConjugacyInv (x : unitInterval) :
    (rightConjugacyInv x : ℝ) = min 1 (max 0 (2 * (x : ℝ) - 1)) := rfl

private lemma continuous_rightConjugacy : Continuous rightConjugacy :=
  ((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _

private lemma rightConjugacy_rightConjugacyInv {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) :
    rightConjugacy (rightConjugacyInv x) = x := by
  apply Subtype.ext
  rw [coe_rightConjugacy, coe_rightConjugacyInv,
    max_eq_right (by linarith), min_eq_right (by linarith [x.2.2])]
  ring

private lemma semiconj_rightConjugacy :
    Function.Semiconj rightConjugacy tentMap twoSlopeMap := by
  intro u
  apply Subtype.ext
  rw [twoSlopeMap_apply, coe_rightConjugacy, coe_rightConjugacy]
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · rw [tentMap_of_le_half hu]
    split_ifs <;> linarith [u.2.1, u.2.2]
  · push Not at hu
    rw [tentMap_of_half_le (le_of_lt hu)]
    split_ifs <;> linarith [u.2.1, u.2.2]

private lemma twoSlopeMap_iterate_le_half {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) (n : ℕ) :
    ((twoSlopeMap^[n] x : unitInterval) : ℝ) ≤ 1 / 2 := by
  rw [← leftConjugacy_leftConjugacyInv hx, ← semiconj_leftConjugacy.iterate_right n,
    coe_leftConjugacy]
  linarith [(tentMap^[n] (leftConjugacyInv x)).2.1]

private lemma twoSlopeMap_iterate_half_le {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) (n : ℕ) :
    1 / 2 ≤ ((twoSlopeMap^[n] x : unitInterval) : ℝ) := by
  rw [← rightConjugacy_rightConjugacyInv hx, ← semiconj_rightConjugacy.iterate_right n,
    coe_rightConjugacy]
  linarith [(tentMap^[n] (rightConjugacyInv x)).2.1]

/-- **Example 5.4**: Existence of `t ∈ [0, 1/2]` and `s ∈ [1/2, 1]` with dense forward orbits
under `twoSlopeMap` in `[0, 1/2]` and `[1/2, 1]`, respectively. -/
theorem exists_denseOrbit_twoSlopeMap_left_right :
    ∃ t s : unitInterval,
      (t : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (s : ℝ) ∧
      (∀ V : Set unitInterval, IsOpen V → (V ∩ {x : unitInterval | (x : ℝ) ≤ 1 / 2}).Nonempty →
        ∃ m : ℕ, twoSlopeMap^[m] t ∈ V) ∧
      (∀ V : Set unitInterval, IsOpen V → (V ∩ {x : unitInterval | 1 / 2 ≤ (x : ℝ)}).Nonempty →
        ∃ m : ℕ, twoSlopeMap^[m] s ∈ V) := by
  obtain ⟨t₀, ht₀⟩ := exists_hasSingleDenseOrbit_tentMap
  rw [hasSingleDenseOrbit_iff] at ht₀
  refine ⟨leftConjugacy t₀, rightConjugacy t₀, ?_, ?_, ?_, ?_⟩
  · rw [coe_leftConjugacy]; linarith [t₀.2.1]
  · rw [coe_rightConjugacy]; linarith [t₀.2.1]
  · intro V hV ⟨v, hvV, hv_le⟩
    have hv_pre : leftConjugacyInv v ∈ leftConjugacy ⁻¹' V := by
      rw [mem_preimage, leftConjugacy_leftConjugacyInv hv_le]; exact hvV
    obtain ⟨_, hm_pre, m, rfl⟩ := dense_iff_inter_open.mp ht₀ (leftConjugacy ⁻¹' V)
      (hV.preimage continuous_leftConjugacy) ⟨leftConjugacyInv v, hv_pre⟩
    exact ⟨m, by rw [← semiconj_leftConjugacy.iterate_right m]; exact hm_pre⟩
  · intro V hV ⟨v, hvV, hv_ge⟩
    have hv_pre : rightConjugacyInv v ∈ rightConjugacy ⁻¹' V := by
      rw [mem_preimage, rightConjugacy_rightConjugacyInv hv_ge]; exact hvV
    obtain ⟨_, hm_pre, m, rfl⟩ := dense_iff_inter_open.mp ht₀ (rightConjugacy ⁻¹' V)
      (hV.preimage continuous_rightConjugacy) ⟨rightConjugacyInv v, hv_pre⟩
    exact ⟨m, by rw [← semiconj_rightConjugacy.iterate_right m]; exact hm_pre⟩

/-- **Example 5.4**: The upper semicontinuous correspondence $F : [0, 1] \to 2^{[0, 1]}$
defined by $F(1/6) = \{1/6, s\}$, $F(5/6) = \{5/6, t\}$, and $F(x) = \{h(x)\}$ elsewhere. -/
noncomputable def transNoWeakDenseF (s t x : unitInterval) :
    TopologicalSpace.NonemptyCompacts unitInterval :=
  let _ := Classical.decEq unitInterval
  if x = oneSixthUnit then
    ⟨⟨{oneSixthUnit, s}, isCompact_singleton.union isCompact_singleton⟩,
      Set.insert_nonempty _ _⟩
  else if x = fiveSixthUnit then
    ⟨⟨{fiveSixthUnit, t}, isCompact_singleton.union isCompact_singleton⟩,
      Set.insert_nonempty _ _⟩
  else
    ⟨⟨{twoSlopeMap x}, isCompact_singleton⟩, Set.singleton_nonempty _⟩

theorem coe_transNoWeakDenseF_oneSixth (s t : unitInterval) :
    (transNoWeakDenseF s t ⟨1 / 6, by norm_num, by norm_num⟩ : Set unitInterval) =
      {⟨1 / 6, by norm_num, by norm_num⟩, s} := by
  change (transNoWeakDenseF s t oneSixthUnit : Set unitInterval) = {oneSixthUnit, s}
  rw [transNoWeakDenseF]
  split_ifs with h1 <;> [rfl; exact False.elim (h1 rfl); exact False.elim (h1 rfl)]

theorem coe_transNoWeakDenseF_fiveSixth (s t : unitInterval) :
    (transNoWeakDenseF s t ⟨5 / 6, by norm_num, by norm_num⟩ : Set unitInterval) =
      {⟨5 / 6, by norm_num, by norm_num⟩, t} := by
  change (transNoWeakDenseF s t fiveSixthUnit : Set unitInterval) = {fiveSixthUnit, t}
  have hne : fiveSixthUnit ≠ oneSixthUnit := by
    intro h; have : ((5 : ℝ) / 6) = 1 / 6 := congrArg Subtype.val h; norm_num at this
  rw [transNoWeakDenseF]
  split_ifs with h1 h5 <;>
    [exact False.elim (hne h1); rfl; exact False.elim (h5 rfl)]

theorem coe_transNoWeakDenseF_of_ne (s t : unitInterval) {x : unitInterval}
    (h1 : x ≠ ⟨1 / 6, by norm_num, by norm_num⟩)
    (h5 : x ≠ ⟨5 / 6, by norm_num, by norm_num⟩) :
    (transNoWeakDenseF s t x : Set unitInterval) = {twoSlopeMap x} := by
  rw [transNoWeakDenseF]
  split_ifs with h1' h5'
  · exact False.elim (h1 h1')
  · exact False.elim (h5 h5')
  · rfl

private lemma coe_transNoWeakDenseF_oneSixthUnit (s t : unitInterval) :
    (transNoWeakDenseF s t oneSixthUnit : Set unitInterval) = {oneSixthUnit, s} :=
  coe_transNoWeakDenseF_oneSixth s t

private lemma coe_transNoWeakDenseF_fiveSixthUnit (s t : unitInterval) :
    (transNoWeakDenseF s t fiveSixthUnit : Set unitInterval) = {fiveSixthUnit, t} :=
  coe_transNoWeakDenseF_fiveSixth s t

/-- **Example 5.4**: `transNoWeakDenseF s t` is upper semicontinuous on `[0, 1]`. -/
theorem upperHemicontinuous_transNoWeakDenseF (s t : unitInterval) :
    UpperHemicontinuous (fun x ↦ (transNoWeakDenseF s t x : Set unitInterval)) := by
  refine upperHemicontinuous_iff_forall_isOpen.mpr fun x u hu hsub ↦ ?_
  have hne15 : oneSixthUnit ≠ fiveSixthUnit := by
    intro h; have : ((1 : ℝ) / 6) = 5 / 6 := congrArg Subtype.val h; norm_num at this
  by_cases h1 : x = oneSixthUnit
  · subst h1
    rw [coe_transNoWeakDenseF_oneSixthUnit] at hsub
    have h1u : oneSixthUnit ∈ u := hsub (mem_insert _ _)
    have hsu : s ∈ u := hsub (mem_insert_of_mem _ (mem_singleton _))
    have hmem : oneSixthUnit ∈ {fiveSixthUnit}ᶜ ∩ twoSlopeMap ⁻¹' u :=
      ⟨hne15, by change twoSlopeMap oneSixthUnit ∈ u; rw [twoSlopeMap_oneSixthUnit]; exact h1u⟩
    refine Filter.mem_of_superset
      ((isClosed_singleton.isOpen_compl.inter (hu.preimage continuous_twoSlopeMap)).mem_nhds hmem)
      fun x' hx' ↦ ?_
    change (transNoWeakDenseF s t x' : Set unitInterval) ⊆ u
    by_cases hx'1 : x' = oneSixthUnit
    · subst hx'1; rw [coe_transNoWeakDenseF_oneSixthUnit]; intro z hz
      rcases mem_insert_iff.mp hz with rfl | hz
      · exact h1u
      · rw [mem_singleton_iff] at hz; subst hz; exact hsu
    · rw [coe_transNoWeakDenseF_of_ne s t hx'1 hx'.1, singleton_subset_iff]; exact hx'.2
  · by_cases h5 : x = fiveSixthUnit
    · subst h5
      rw [coe_transNoWeakDenseF_fiveSixthUnit] at hsub
      have h5u : fiveSixthUnit ∈ u := hsub (mem_insert _ _)
      have htu : t ∈ u := hsub (mem_insert_of_mem _ (mem_singleton _))
      have hmem : fiveSixthUnit ∈ {oneSixthUnit}ᶜ ∩ twoSlopeMap ⁻¹' u :=
        ⟨hne15.symm,
          by change twoSlopeMap fiveSixthUnit ∈ u; rw [twoSlopeMap_fiveSixthUnit]; exact h5u⟩
      refine Filter.mem_of_superset
        ((isClosed_singleton.isOpen_compl.inter (hu.preimage continuous_twoSlopeMap)).mem_nhds hmem)
        fun x' hx' ↦ ?_
      change (transNoWeakDenseF s t x' : Set unitInterval) ⊆ u
      by_cases hx'5 : x' = fiveSixthUnit
      · subst hx'5; rw [coe_transNoWeakDenseF_fiveSixthUnit]; intro z hz
        rcases mem_insert_iff.mp hz with rfl | hz
        · exact h5u
        · rw [mem_singleton_iff] at hz; subst hz; exact htu
      · rw [coe_transNoWeakDenseF_of_ne s t hx'.1 hx'5, singleton_subset_iff]; exact hx'.2
    · rw [coe_transNoWeakDenseF_of_ne s t h1 h5, singleton_subset_iff] at hsub
      have hopen : IsOpen (({oneSixthUnit, fiveSixthUnit} : Set unitInterval)ᶜ ∩
          twoSlopeMap ⁻¹' u) :=
        (isClosed_singleton.union isClosed_singleton).isOpen_compl.inter
          (hu.preimage continuous_twoSlopeMap)
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨by simp [h1, h5], hsub⟩) fun x' hx' ↦ ?_
      change (transNoWeakDenseF s t x' : Set unitInterval) ⊆ u
      rw [coe_transNoWeakDenseF_of_ne s t
        (fun h ↦ hx'.1 (mem_insert_iff.mpr (Or.inl h)))
        (fun h ↦ hx'.1 (mem_insert_of_mem _ (mem_singleton_iff.mpr h))), singleton_subset_iff]
      exact hx'.2

private lemma twoSlopeMap_mem_transNoWeakDenseF (s t x : unitInterval) :
    twoSlopeMap x ∈ (transNoWeakDenseF s t x : Set unitInterval) := by
  by_cases h1 : x = oneSixthUnit
  · subst h1
    rw [coe_transNoWeakDenseF_oneSixthUnit, twoSlopeMap_oneSixthUnit]
    exact mem_insert _ _
  · by_cases h5 : x = fiveSixthUnit
    · subst h5; rw [coe_transNoWeakDenseF_fiveSixthUnit, twoSlopeMap_fiveSixthUnit]
      exact mem_insert _ _
    · rw [coe_transNoWeakDenseF_of_ne s t h1 h5]; exact mem_singleton _

private lemma twoSlopeMap_iterate_mem_setMapIter (s t x : unitInterval) (n : ℕ) :
    twoSlopeMap^[n] x ∈ setMapIter (transNoWeakDenseF s t) n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [setMapIter_succ, mem_setImage_iff]
    exact ⟨twoSlopeMap^[n] x, ih,
      by rw [Function.iterate_succ_apply']; exact twoSlopeMap_mem_transNoWeakDenseF ..⟩

private lemma setMapIter_add (F : unitInterval → TopologicalSpace.NonemptyCompacts unitInterval)
    (m n : ℕ) (x : unitInterval) :
    setMapIter F (m + n) x = setImage (setMapIter F m) (setMapIter F n x) := by
  induction m generalizing n x with
  | zero => ext z; simp
  | succ m ih =>
    rw [Nat.succ_add, setMapIter_succ, ih]
    ext z
    simp only [setMapIter_succ, mem_setImage_iff]
    exact ⟨fun ⟨w, ⟨y, hy, hwy⟩, hzw⟩ ↦ ⟨y, hy, w, hwy, hzw⟩,
      fun ⟨y, hy, w, hwy, hzw⟩ ↦ ⟨w, ⟨y, hy, hwy⟩, hzw⟩⟩

private lemma exists_twoSlopeMap_iterate_surj_left {U : Set unitInterval}
    (hU : IsOpen U) (hUne : (U ∩ {x : unitInterval | (x : ℝ) ≤ 1 / 2}).Nonempty) :
    ∃ k : ℕ, 0 < k ∧
      ∀ y : unitInterval, (y : ℝ) ≤ 1 / 2 → ∃ a ∈ U, twoSlopeMap^[k] a = y := by
  obtain ⟨u, huU, hu_le⟩ := hUne
  have hpre_ne : (leftConjugacy ⁻¹' U).Nonempty :=
    ⟨leftConjugacyInv u, by rw [mem_preimage, leftConjugacy_leftConjugacyInv hu_le]; exact huU⟩
  obtain ⟨N, hN⟩ :=
    Dynamics.exists_tentMapIcc_iterate_image_eq_univ (hU.preimage continuous_leftConjugacy) hpre_ne
  refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right N 1), fun y hy_le ↦ ?_⟩
  have hy_mem : leftConjugacyInv y ∈ Dynamics.tentMapIcc^[max N 1] '' (leftConjugacy ⁻¹' U) := by
    rw [hN (max N 1) (le_max_left N 1)]; exact mem_univ _
  obtain ⟨w, hwU, hwk⟩ := hy_mem
  have hwk' : tentMap^[max N 1] w = leftConjugacyInv y :=
    Subtype.ext (congrArg Subtype.val hwk)
  exact ⟨leftConjugacy w, hwU, by
    rw [← semiconj_leftConjugacy.iterate_right, hwk', leftConjugacy_leftConjugacyInv hy_le]⟩

private lemma exists_twoSlopeMap_iterate_surj_right {U : Set unitInterval}
    (hU : IsOpen U) (hUne : (U ∩ {x : unitInterval | 1 / 2 ≤ (x : ℝ)}).Nonempty) :
    ∃ k : ℕ, 0 < k ∧
      ∀ y : unitInterval, 1 / 2 ≤ (y : ℝ) → ∃ a ∈ U, twoSlopeMap^[k] a = y := by
  obtain ⟨u, huU, hu_ge⟩ := hUne
  have hpre_ne : (rightConjugacy ⁻¹' U).Nonempty :=
    ⟨rightConjugacyInv u, by rw [mem_preimage, rightConjugacy_rightConjugacyInv hu_ge]; exact huU⟩
  obtain ⟨N, hN⟩ :=
    Dynamics.exists_tentMapIcc_iterate_image_eq_univ (hU.preimage continuous_rightConjugacy) hpre_ne
  refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right N 1), fun y hy_ge ↦ ?_⟩
  have hy_mem : rightConjugacyInv y ∈ Dynamics.tentMapIcc^[max N 1] '' (rightConjugacy ⁻¹' U) := by
    rw [hN (max N 1) (le_max_left N 1)]; exact mem_univ _
  obtain ⟨w, hwU, hwk⟩ := hy_mem
  have hwk' : tentMap^[max N 1] w = rightConjugacyInv y :=
    Subtype.ext (congrArg Subtype.val hwk)
  exact ⟨rightConjugacy w, hwU, by
    rw [← semiconj_rightConjugacy.iterate_right, hwk', rightConjugacy_rightConjugacyInv hy_ge]⟩

/-- **Example 5.4**: Whenever `t ∈ [0, 1/2]` and `s ∈ [1/2, 1]` have dense forward orbits under
`twoSlopeMap` in `[0, 1/2]` and `[1/2, 1]` respectively, `transNoWeakDenseF s t` is transitive. -/
theorem isSetTransitive_transNoWeakDenseF {s t : unitInterval}
    (ht_dense : ∀ V : Set unitInterval, IsOpen V →
      (V ∩ {x : unitInterval | (x : ℝ) ≤ 1 / 2}).Nonempty → ∃ m : ℕ, twoSlopeMap^[m] t ∈ V)
    (hs_dense : ∀ V : Set unitInterval, IsOpen V →
      (V ∩ {x : unitInterval | 1 / 2 ≤ (x : ℝ)}).Nonempty → ∃ m : ℕ, twoSlopeMap^[m] s ∈ V) :
    IsSetTransitive (transNoWeakDenseF s t) := by
  rw [isSetTransitive_iff]
  intro U V hU ⟨u, huU⟩ hV ⟨v, hvV⟩
  by_cases hu_half : (u : ℝ) ≤ 1 / 2
  · obtain ⟨k, hk_pos, hsurj⟩ := exists_twoSlopeMap_iterate_surj_left hU ⟨u, huU, hu_half⟩
    by_cases hv_half : (v : ℝ) ≤ 1 / 2
    · obtain ⟨a, haU, hak⟩ := hsurj v hv_half
      exact ⟨a, haU, k, hk_pos, ⟨v, hak ▸ twoSlopeMap_iterate_mem_setMapIter s t a k, hvV⟩⟩
    · push Not at hv_half
      obtain ⟨z, hzU, hzk⟩ := hsurj oneSixthUnit (by norm_num [oneSixthUnit])
      obtain ⟨m, hmV⟩ := hs_dense V hV ⟨v, hvV, le_of_lt hv_half⟩
      refine ⟨z, hzU, m + (k + 1), by omega, ⟨twoSlopeMap^[m] s, ?_, hmV⟩⟩
      rw [setMapIter_add, mem_setImage_iff]
      refine ⟨s, ?_, twoSlopeMap_iterate_mem_setMapIter s t s m⟩
      rw [setMapIter_succ, mem_setImage_iff]
      exact ⟨oneSixthUnit, hzk ▸ twoSlopeMap_iterate_mem_setMapIter s t z k,
        by rw [coe_transNoWeakDenseF_oneSixthUnit]; exact mem_insert_of_mem _ (mem_singleton _)⟩
  · push Not at hu_half
    obtain ⟨k, hk_pos, hsurj⟩ := exists_twoSlopeMap_iterate_surj_right hU ⟨u, huU, le_of_lt hu_half⟩
    by_cases hv_half : 1 / 2 ≤ (v : ℝ)
    · obtain ⟨a, haU, hak⟩ := hsurj v hv_half
      exact ⟨a, haU, k, hk_pos, ⟨v, hak ▸ twoSlopeMap_iterate_mem_setMapIter s t a k, hvV⟩⟩
    · push Not at hv_half
      obtain ⟨z, hzU, hzk⟩ := hsurj fiveSixthUnit (by norm_num [fiveSixthUnit])
      obtain ⟨m, hmV⟩ := ht_dense V hV ⟨v, hvV, le_of_lt hv_half⟩
      refine ⟨z, hzU, m + (k + 1), by omega, ⟨twoSlopeMap^[m] t, ?_, hmV⟩⟩
      rw [setMapIter_add, mem_setImage_iff]
      refine ⟨t, ?_, twoSlopeMap_iterate_mem_setMapIter s t t m⟩
      rw [setMapIter_succ, mem_setImage_iff]
      exact ⟨fiveSixthUnit, hzk ▸ twoSlopeMap_iterate_mem_setMapIter s t z k,
        by rw [coe_transNoWeakDenseF_fiveSixthUnit]; exact mem_insert_of_mem _ (mem_singleton _)⟩

private lemma seqInIoo_aux {a b : ℝ} (hab : a < b) (n : ℕ) :
    a + (b - a) / ((n : ℝ) + 2) ∈ Set.Ioo a b := by
  have h1 : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by positivity)
  have h2 : (b - a) / ((n : ℝ) + 2) ≤ (b - a) / 2 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨by linarith, by linarith⟩

private lemma exists_avoiding_finset_Ioo {a b : ℝ} (hab : a < b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (S : Finset unitInterval) :
    ∃ y : unitInterval, (y : ℝ) ∈ Set.Ioo a b ∧ y ∉ S := by
  classical
  let seq : ℕ → unitInterval := fun n ↦
    ⟨a + (b - a) / ((n : ℝ) + 2),
      by linarith [(seqInIoo_aux hab n).1], by linarith [(seqInIoo_aux hab n).2]⟩
  have hinj : Function.Injective seq := fun m n hmn ↦ by
    have hdiv : (b - a) / ((m : ℝ) + 2) = (b - a) / ((n : ℝ) + 2) :=
      add_left_cancel (congrArg Subtype.val hmn)
    have hinv : ((m : ℝ) + 2)⁻¹ = ((n : ℝ) + 2)⁻¹ :=
      mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') (by simpa [div_eq_mul_inv] using hdiv)
    exact Nat.cast_injective (add_right_cancel (inv_injective hinv))
  let T : Finset unitInterval := Finset.univ.image (fun i : Fin (S.card + 1) ↦ seq i.1)
  have hT : T.card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ fun i j hij ↦ Fin.ext (hinj hij), Finset.card_fin]
  obtain ⟨y, hyT, hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : S.card < T.card)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyT
  exact ⟨seq i.1, seqInIoo_aux hab i.1, hyS⟩

private lemma setMapIter_transNoWeakDenseF_of_never_hit {s t x : unitInterval}
    (hnever1 : ∀ j : ℕ, twoSlopeMap^[j] x ≠ oneSixthUnit)
    (hnever5 : ∀ j : ℕ, twoSlopeMap^[j] x ≠ fiveSixthUnit) (n : ℕ) :
    setMapIter (transNoWeakDenseF s t) n x = {twoSlopeMap^[n] x} := by
  induction n with
  | zero => exact setMapIter_zero _ _
  | succ n ih =>
    rw [setMapIter_succ, ih]
    ext z
    simp only [mem_setImage_iff, mem_singleton_iff, exists_eq_left,
      coe_transNoWeakDenseF_of_ne s t (hnever1 n) (hnever5 n), Function.iterate_succ_apply']

private lemma never_hit_fixed_of_dense_in_Ioo {q p : unitInterval} {a b : ℝ}
    (hab : a < b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hp_fix : twoSlopeMap p = p)
    (hq_dense : ∀ V : Set unitInterval, IsOpen V →
      (V ∩ Subtype.val ⁻¹' Set.Ioo a b).Nonempty → ∃ m : ℕ, twoSlopeMap^[m] q ∈ V) (k : ℕ) :
    twoSlopeMap^[k] q ≠ p := by
  classical
  intro hk
  let S : Finset unitInterval := Finset.univ.image (fun i : Fin (k + 1) ↦ twoSlopeMap^[i.1] q)
  obtain ⟨y, hyIoo, hyS⟩ := exists_avoiding_finset_Ioo hab ha0 hb1 S
  let V : Set unitInterval := (Subtype.val ⁻¹' Set.Ioo a b) \ (S : Set unitInterval)
  have hV : IsOpen V := (isOpen_Ioo.preimage continuous_subtype_val).sdiff S.finite_toSet.isClosed
  obtain ⟨m, hmV⟩ := hq_dense V hV ⟨y, ⟨hyIoo, hyS⟩, hyIoo⟩
  apply hmV.2
  simp only [S, Finset.mem_coe, Finset.mem_image]
  by_cases hmk : m ≤ k
  · exact ⟨⟨m, Nat.lt_succ_of_le hmk⟩, Finset.mem_univ _, rfl⟩
  · refine ⟨⟨k, Nat.lt_succ_self k⟩, Finset.mem_univ _, ?_⟩
    have hp_iter : ∀ j : ℕ, twoSlopeMap^[j] p = p := fun j ↦ by
      induction j with | zero => rfl | succ j ih => rw [Function.iterate_succ_apply', ih, hp_fix]
    rw [show m = (m - k) + k by omega, Function.iterate_add_apply, hk, hp_iter]

private lemma not_hasSetWeakDenseOrbit_of_invariant_side {s t q p0 p1 x : unitInterval}
    {Side OtherSide : Set unitInterval} {a b a' b' : ℝ}
    (hab : a < b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (ha'b' : a' < b') (ha'0 : 0 ≤ a') (hb'1 : b' ≤ 1)
    (hIoo_disj_other : ∀ y : unitInterval, (y : ℝ) ∈ Set.Ioo a b → y ∉ OtherSide)
    (hIoo'_disj_side : ∀ y : unitInterval, (y : ℝ) ∈ Set.Ioo a' b' → y ∉ Side)
    (hp0_mem : p0 ∈ Side) (hp0_not_other : p0 ∉ OtherSide) (hp1_not_side : p1 ∉ Side)
    (hp0_or : p0 = oneSixthUnit ∨ p0 = fiveSixthUnit)
    (hp1_or : p1 = oneSixthUnit ∨ p1 = fiveSixthUnit)
    (hp0_ne_p1 : p0 ≠ p1)
    (hF_p0 : (transNoWeakDenseF s t p0 : Set unitInterval) = {p0, q})
    (hq_other : q ∈ OtherSide)
    (hSide_inv : ∀ y ∈ Side, twoSlopeMap y ∈ Side)
    (hOther_inv : ∀ y ∈ OtherSide, twoSlopeMap y ∈ OtherSide)
    (hq_never_p1 : ∀ k : ℕ, twoSlopeMap^[k] q ≠ p1)
    (hx : x ∈ Side) :
    ¬ HasSetWeakDenseOrbit (transNoWeakDenseF s t) x := by
  classical
  have hSide_iter : ∀ y ∈ Side, ∀ n : ℕ, twoSlopeMap^[n] y ∈ Side := fun y hy n ↦ by
    induction n with
    | zero => exact hy
    | succ n ih => rw [Function.iterate_succ_apply']; exact hSide_inv _ ih
  have hOther_iter : ∀ y ∈ OtherSide, ∀ n : ℕ, twoSlopeMap^[n] y ∈ OtherSide := fun y hy n ↦ by
    induction n with
    | zero => exact hy
    | succ n ih => rw [Function.iterate_succ_apply']; exact hOther_inv _ ih
  have hne_both_of_ne : ∀ y : unitInterval, y ≠ p0 → y ≠ p1 →
      y ≠ oneSixthUnit ∧ y ≠ fiveSixthUnit := by
    intro y hyp0 hyp1
    rcases hp0_or with rfl | rfl <;> rcases hp1_or with rfl | rfl
    · exact False.elim (hp0_ne_p1 rfl)
    · exact ⟨hyp0, hyp1⟩
    · exact ⟨hyp1, hyp0⟩
    · exact False.elim (hp0_ne_p1 rfl)
  have hne_both_side : ∀ y ∈ Side, y ≠ p0 → y ≠ oneSixthUnit ∧ y ≠ fiveSixthUnit :=
    fun y hy hyp0 ↦ hne_both_of_ne y hyp0 fun h ↦ hp1_not_side (h ▸ hy)
  have hne_both_other : ∀ k : ℕ,
      twoSlopeMap^[k] q ≠ oneSixthUnit ∧ twoSlopeMap^[k] q ≠ fiveSixthUnit :=
    fun k ↦ hne_both_of_ne _ (fun h ↦ hp0_not_other (h ▸ hOther_iter q hq_other k))
      (hq_never_p1 k)
  intro hweak
  rw [hasSetWeakDenseOrbit_iff] at hweak
  by_cases hex : ∃ j : ℕ, twoSlopeMap^[j] x = p0
  · let m : ℕ := Nat.find hex
    have hm_eq : twoSlopeMap^[m] x = p0 := Nat.find_spec hex
    have hm_min : ∀ j < m, twoSlopeMap^[j] x ≠ p0 := fun j hj ↦ Nat.find_min hex hj
    let S : Finset unitInterval :=
      Finset.univ.image (fun j : Fin (m + 1) ↦ twoSlopeMap^[j.1] x)
    have hinv : ∀ n : ℕ, setMapIter (transNoWeakDenseF s t) n x ⊆
        (S : Set unitInterval) ∪ Set.range (fun k : ℕ ↦ twoSlopeMap^[k] q) := by
      intro n
      induction n with
      | zero =>
        intro z hz; rw [setMapIter_zero, mem_singleton_iff] at hz; subst hz
        exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _, rfl⟩))
      | succ n ih =>
        intro w hw
        rw [setMapIter_succ, mem_setImage_iff] at hw
        obtain ⟨y, hy, hwy⟩ := hw
        rcases ih hy with hyS | ⟨k, rfl⟩
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyS)
          by_cases hjm : j.1 < m
          · obtain ⟨hn1, hn5⟩ := hne_both_side _ (hSide_iter x hx j.1) (hm_min j.1 hjm)
            rw [coe_transNoWeakDenseF_of_ne s t hn1 hn5, mem_singleton_iff] at hwy
            refine Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨⟨j.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩))
            rw [Function.iterate_succ_apply', hwy]
          · have hj_eqp0 : twoSlopeMap^[j.1] x = p0 := by rw [show j.1 = m by omega, hm_eq]
            rw [hj_eqp0, hF_p0, mem_insert_iff, mem_singleton_iff] at hwy
            rcases hwy with rfl | rfl
            · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨⟨m, Nat.lt_succ_self m⟩, Finset.mem_univ _, hm_eq⟩))
            · exact Or.inr ⟨0, rfl⟩
        · obtain ⟨hn1, hn5⟩ := hne_both_other k
          rw [coe_transNoWeakDenseF_of_ne s t hn1 hn5, mem_singleton_iff] at hwy
          exact Or.inr ⟨k + 1,
            by change twoSlopeMap^[k + 1] q = w; rw [Function.iterate_succ_apply', hwy]⟩
    obtain ⟨y, hyIoo, hyS⟩ := exists_avoiding_finset_Ioo hab ha0 hb1 S
    let U : Set unitInterval := (Subtype.val ⁻¹' Set.Ioo a b) \ (S : Set unitInterval)
    have hU : IsOpen U := (isOpen_Ioo.preimage continuous_subtype_val).sdiff S.finite_toSet.isClosed
    obtain ⟨k, _, z, hz_iter, hzU⟩ := hweak U hU ⟨y, hyIoo, hyS⟩
    rcases hinv k hz_iter with hzS | ⟨r, rfl⟩
    · exact hzU.2 hzS
    · exact hIoo_disj_other _ hzU.1 (hOther_iter q hq_other r)
  · push Not at hex
    let U : Set unitInterval := Subtype.val ⁻¹' Set.Ioo a' b'
    obtain ⟨y, hyIoo, _⟩ := exists_avoiding_finset_Ioo ha'b' ha'0 hb'1 ∅
    obtain ⟨k, _, z, hz_iter, hzU⟩ :=
      hweak U (isOpen_Ioo.preimage continuous_subtype_val) ⟨y, hyIoo⟩
    have hnever : ∀ j : ℕ, twoSlopeMap^[j] x ≠ oneSixthUnit ∧ twoSlopeMap^[j] x ≠ fiveSixthUnit :=
      fun j ↦ hne_both_side _ (hSide_iter x hx j) (hex j)
    rw [setMapIter_transNoWeakDenseF_of_never_hit (fun j ↦ (hnever j).1) (fun j ↦ (hnever j).2) k,
      mem_singleton_iff] at hz_iter
    subst hz_iter
    exact hIoo'_disj_side _ hzU (hSide_iter x hx k)

/-- **Example 5.4**: When `t ∈ [0, 1/2]` and `s ∈ [1/2, 1]` have dense forward orbits under
`twoSlopeMap` in `[0, 1/2]` and `[1/2, 1]`, no point `x ∈ [0, 1]` has a weak dense orbit under
`transNoWeakDenseF s t`. -/
theorem not_hasSetWeakDenseOrbit_transNoWeakDenseF {s t : unitInterval}
    (ht_le : (t : ℝ) ≤ 1 / 2) (hs_ge : 1 / 2 ≤ (s : ℝ))
    (ht_dense : ∀ V : Set unitInterval, IsOpen V →
      (V ∩ {x : unitInterval | (x : ℝ) ≤ 1 / 2}).Nonempty → ∃ m : ℕ, twoSlopeMap^[m] t ∈ V)
    (hs_dense : ∀ V : Set unitInterval, IsOpen V →
      (V ∩ {x : unitInterval | 1 / 2 ≤ (x : ℝ)}).Nonempty → ∃ m : ℕ, twoSlopeMap^[m] s ∈ V)
    (x : unitInterval) :
    ¬ HasSetWeakDenseOrbit (transNoWeakDenseF s t) x := by
  let L : Set unitInterval := {y | (y : ℝ) ≤ 1 / 2}
  let R : Set unitInterval := {y | 1 / 2 ≤ (y : ℝ)}
  have hne15 : oneSixthUnit ≠ fiveSixthUnit := by
    intro h; have : ((1 : ℝ) / 6) = 5 / 6 := congrArg Subtype.val h; norm_num at this
  have ht_never1 : ∀ k : ℕ, twoSlopeMap^[k] t ≠ oneSixthUnit :=
    never_hit_fixed_of_dense_in_Ioo (a := 0) (b := 1 / 2) (by norm_num) le_rfl (by norm_num)
      twoSlopeMap_oneSixthUnit fun V hV ⟨y, hyV, hyIoo⟩ ↦
        ht_dense V hV ⟨y, hyV, le_of_lt hyIoo.2⟩
  have hs_never5 : ∀ k : ℕ, twoSlopeMap^[k] s ≠ fiveSixthUnit :=
    never_hit_fixed_of_dense_in_Ioo (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl
      twoSlopeMap_fiveSixthUnit fun V hV ⟨y, hyV, hyIoo⟩ ↦
        hs_dense V hV ⟨y, hyV, le_of_lt hyIoo.1⟩
  by_cases hxL : x ∈ L
  · exact not_hasSetWeakDenseOrbit_of_invariant_side (Side := L) (OtherSide := R)
      (a := 0) (b := 1 / 2) (by norm_num) le_rfl (by norm_num)
      (a' := 1 / 2) (b' := 1) (by norm_num) (by norm_num) le_rfl
      (fun y hy ↦ not_le.mpr hy.2) (fun y hy ↦ not_le.mpr hy.1)
      (by dsimp [L, oneSixthUnit]; norm_num) (by dsimp [R, oneSixthUnit]; norm_num)
      (by dsimp [L, fiveSixthUnit]; norm_num) (Or.inl rfl) (Or.inr rfl) hne15
      (coe_transNoWeakDenseF_oneSixthUnit s t) hs_ge
      (fun y hy ↦ twoSlopeMap_iterate_le_half hy 1)
      (fun y hy ↦ twoSlopeMap_iterate_half_le hy 1)
      hs_never5 hxL
  · have hxR : x ∈ R := le_of_lt (not_le.mp (show ¬ ((x : ℝ) ≤ 1 / 2) from hxL))
    exact not_hasSetWeakDenseOrbit_of_invariant_side (Side := R) (OtherSide := L)
      (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl
      (a' := 0) (b' := 1 / 2) (by norm_num) le_rfl (by norm_num)
      (fun y hy ↦ not_le.mpr hy.1) (fun y hy ↦ not_le.mpr hy.2)
      (by dsimp [R, fiveSixthUnit]; norm_num) (by dsimp [L, fiveSixthUnit]; norm_num)
      (by dsimp [R, oneSixthUnit]; norm_num) (Or.inr rfl) (Or.inl rfl) hne15.symm
      (coe_transNoWeakDenseF_fiveSixthUnit s t) ht_le
      (fun y hy ↦ twoSlopeMap_iterate_half_le hy 1)
      (fun y hy ↦ twoSlopeMap_iterate_le_half hy 1)
      ht_never1 hxR

/-- **Example 5.4**: There exists an upper semicontinuous map `F : [0, 1] → NonemptyCompacts [0, 1]`
that is transitive yet has no point with a weak dense orbit. -/
theorem exists_upperHemicontinuous_isSetTransitive_no_weakDenseOrbit :
    ∃ F : unitInterval → TopologicalSpace.NonemptyCompacts unitInterval,
      UpperHemicontinuous (fun x ↦ (F x : Set unitInterval)) ∧
      IsSetTransitive F ∧
      ∀ x : unitInterval, ¬ HasSetWeakDenseOrbit F x := by
  obtain ⟨t, s, ht_le, hs_ge, ht_dense, hs_dense⟩ := exists_denseOrbit_twoSlopeMap_left_right
  exact ⟨transNoWeakDenseF s t, upperHemicontinuous_transNoWeakDenseF s t,
    isSetTransitive_transNoWeakDenseF ht_dense hs_dense,
    not_hasSetWeakDenseOrbit_transNoWeakDenseF ht_le hs_ge ht_dense hs_dense⟩

end Example54

end Papers.arxiv_2507_12272
