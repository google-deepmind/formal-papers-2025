module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2510_17551.ProductGridDP
public import Papers.arxiv_2510_17551.ExponentialLabels

import Papers.arxiv_2510_17551.Model
import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Compartment Zero-Inert Menu Hardness

Section 5 (Subsection 5.4, Theorem `thm:compartment-hardness`) of Benjamin Marsh, *The
Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `BinaryDwellMenuSpec`, `BinaryDwellMenuSpec.stopDepthRat`, `BinaryDwellMenuSpec.toMenuInstance`:
  rational finite-menu specification with two dwell choices `{0, w_j / B}` at stops
  `z_j = 1/2 + (m - j + 1) / (2(m + 1))` and its realization over `expFrontierModel`.
* `encodeBinaryDwellMenuSpec`, `encodeBinaryDwellMenuSpec_injective`,
  `compartmentMenuDecisionLanguage`: canonical binary encoding and time/risk-capped finite-menu
  decision problem on `planDuration` and `planExactRisk`.
* `planSubset`, `subsetPlan`, `selectedWeightSum`, `toMenuInstance_runningRisk_zero`,
  `toMenuInstance_planDuration_eq`, `toMenuInstance_planExactRisk_eq`,
  `mem_compartmentMenuDecisionLanguage_iff_subsetSum`,
  `mem_compartmentMenuDecisionLanguage_eq_of_bounds`: exact zero running risk, closed-form
  exponential terminal risk, and equivalence with Subset Sum at bounds `D = 2`, `ρ = 1/4`.
* `posPartitionToDecompMenu`, `posPartitionToDecompMenu_mem_iff`,
  `computableInPolyTime_posPartitionToDecompMenu`,
  `polyTimeManyOneReducible_posPartition_compartmentMenu`,
  `compartmentMenuDecisionLanguage_isNPHard`, `compartmentMenu_witness_separation`:
  unconditional polynomial-time many-one reduction from `posPartitionLanguage`, unconditional
  $\mathrm{NP}$-hardness, and concrete YES/NO instance separation.

## Source correspondence

* `main.tex`: Section 5.4 (`thm:compartment-hardness`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Rational Menu Specification, Realization, and Binary Encoding -/

section MenuSpecification

/-- Rational finite-menu decompression specification on `expFrontierModel`: integer dwell
numerators `w_1, ..., w_m`, positive denominator `B`, and rational duration and risk caps
`(D, rho)`. -/
@[ext]
structure BinaryDwellMenuSpec where
  /-- Dwell numerators `w_j` for the two-point dwell menus `{0, w_j / B}` at stops
  `j = 1, ..., m`. -/
  w : List ℕ
  /-- Common positive denominator `B > 0` for the rational dwell menus. -/
  B : ℕ
  /-- Positivity proof for the denominator `B`. -/
  hB : 0 < B
  /-- Rational total duration cap `D`. -/
  D : ℚ
  /-- Rational total risk cap `rho`. -/
  rho : ℚ
  deriving DecidableEq

/-- Rational stop depth schedule `z_0 = 1`, `z_{k+1} = 1/2 + (m - k)/(2(m + 1))`,
`z_{m+1} = 0`. -/
def BinaryDwellMenuSpec.stopDepthRat (spec : BinaryDwellMenuSpec)
    (j : Fin (spec.w.length + 2)) : ℚ :=
  match j with
  | ⟨0, _⟩ => 1
  | ⟨k + 1, _⟩ =>
      if k < spec.w.length then
        1 / 2 + ((spec.w.length - k : ℕ) : ℚ) / (2 * ((spec.w.length + 1 : ℕ) : ℚ))
      else 0

/-- Definitional equality for `BinaryDwellMenuSpec.stopDepthRat`. -/
lemma BinaryDwellMenuSpec.stopDepthRat_def (spec : BinaryDwellMenuSpec)
    (j : Fin (spec.w.length + 2)) :
    spec.stopDepthRat j =
      match j with
      | ⟨0, _⟩ => 1
      | ⟨k + 1, _⟩ =>
          if k < spec.w.length then
            1 / 2 + ((spec.w.length - k : ℕ) : ℚ) / (2 * ((spec.w.length + 1 : ℕ) : ℚ))
          else 0 := by rfl

/-- The rational stop depths cast to `ℝ` coincide with `expStopDepth spec.w.length`. -/
theorem BinaryDwellMenuSpec.stopDepthRat_cast (spec : BinaryDwellMenuSpec)
    (j : Fin (spec.w.length + 2)) :
    (spec.stopDepthRat j : ℝ) = expStopDepth spec.w.length j := by
  rcases j with ⟨_ | k, hk⟩
  · rw [BinaryDwellMenuSpec.stopDepthRat_def]
    exact Rat.cast_one
  · rw [BinaryDwellMenuSpec.stopDepthRat_def]
    have hExp : expStopDepth spec.w.length ⟨k + 1, hk⟩ =
        if k < spec.w.length then
          1 / 2 + ((spec.w.length - k : ℕ) : ℝ) / (2 * ((spec.w.length + 1 : ℕ) : ℝ))
        else 0 := rfl
    rw [hExp]
    by_cases hklt : k < spec.w.length <;> simp [hklt]

/-- Realization of `spec : BinaryDwellMenuSpec` as a concrete `MenuInstance expFrontierModel` with
one compartment, pure oxygen (`F_I = 0`), monotone ascent through `expStopDepth spec.w.length`,
menu `{0}` at `z_0 = 1`, and two-point dwell menu `{0, w_j / B}` at each stop `j`. -/
noncomputable def BinaryDwellMenuSpec.toMenuInstance (spec : BinaryDwellMenuSpec) :
    MenuInstance expFrontierModel where
  mDepths := spec.w.length + 1
  z := expStopDepth spec.w.length
  hz_range := expStopDepth_range spec.w.length
  hz_anti := expStopDepth_anti spec.w.length
  hz_start := rfl
  hz_end := by
    have hEnd : expStopDepth spec.w.length ⟨spec.w.length + 1, Nat.lt_succ_self _⟩ =
        if spec.w.length < spec.w.length then
          1 / 2 + ((spec.w.length - spec.w.length : ℕ) : ℝ) /
            (2 * ((spec.w.length + 1 : ℕ) : ℝ))
        else 0 := rfl
    rw [hEnd]
    exact ite_eq_right_iff.mpr fun h => absurd h (lt_irrefl _)
  gCard _ := 1
  hgCard _ := zero_lt_one
  gasMenu _ _ := ()
  hgas_feas j _ :=
    (expFrontierModel.hfeasible_nonempty _
      (expStopDepth_range spec.w.length j.castSucc)).choose_spec
  mCard j := if j.1 = 0 then 1 else 2
  hmCard j := by split_ifs <;> decide
  dwellMenu j d :=
    if j.1 = 0 then 0
    else if d.1 = 0 then 0
    else (spec.w.getD (j.1 - 1) 0 : ℝ) / (spec.B : ℝ)
  hdwell_nonneg j d := by split_ifs <;> positivity
  transitGas _ := ()
  htransitGas_feas j t ht :=
    (expFrontierModel.hfeasible_nonempty t
      ⟨(expStopDepth_range spec.w.length j.succ).1.trans ht.1,
        ht.2.trans (expStopDepth_range spec.w.length j.castSucc).2⟩).choose_spec

/-- Layer count of `spec.toMenuInstance`. -/
theorem BinaryDwellMenuSpec.toMenuInstance_mDepths (spec : BinaryDwellMenuSpec) :
    spec.toMenuInstance.mDepths = spec.w.length + 1 := by rfl

/-- Depth grid of `spec.toMenuInstance`. -/
theorem BinaryDwellMenuSpec.toMenuInstance_z (spec : BinaryDwellMenuSpec)
    (j : Fin (spec.toMenuInstance.mDepths + 1)) :
    spec.toMenuInstance.z j =
      expStopDepth spec.w.length
        ⟨j.1, congrArg (· + 1) spec.toMenuInstance_mDepths ▸ j.2⟩ := by rfl

/-- Gas menu cardinality of `spec.toMenuInstance`. -/
theorem BinaryDwellMenuSpec.toMenuInstance_gCard (spec : BinaryDwellMenuSpec)
    (j : Fin spec.toMenuInstance.mDepths) :
    spec.toMenuInstance.gCard j = 1 := by rfl

/-- Dwell menu cardinality of `spec.toMenuInstance`. -/
theorem BinaryDwellMenuSpec.toMenuInstance_mCard (spec : BinaryDwellMenuSpec)
    (j : Fin spec.toMenuInstance.mDepths) :
    spec.toMenuInstance.mCard j = if j.1 = 0 then 1 else 2 := by rfl

/-- Dwell at `z_0 = 1` in `spec.toMenuInstance` is `0`. -/
theorem BinaryDwellMenuSpec.toMenuInstance_dwellMenu_zero (spec : BinaryDwellMenuSpec)
    (d : Fin (spec.toMenuInstance.mCard
      ⟨0, spec.toMenuInstance_mDepths ▸ Nat.zero_lt_succ _⟩)) :
    spec.toMenuInstance.dwellMenu
      ⟨0, spec.toMenuInstance_mDepths ▸ Nat.zero_lt_succ _⟩ d = 0 := by rfl

/-- Dwell choices at intermediate stop `k : Fin spec.w.length` are `{0, w_k / B}`. -/
theorem BinaryDwellMenuSpec.toMenuInstance_dwellMenu_succ (spec : BinaryDwellMenuSpec)
    (k : Fin spec.w.length)
    (d : Fin (spec.toMenuInstance.mCard
      ⟨k.1 + 1, spec.toMenuInstance_mDepths ▸ Nat.succ_lt_succ k.2⟩)) :
    spec.toMenuInstance.dwellMenu
      ⟨k.1 + 1, spec.toMenuInstance_mDepths ▸ Nat.succ_lt_succ k.2⟩ d =
      if d.1 = 0 then 0 else (spec.w[k] : ℝ) / (spec.B : ℝ) := by
  have hne : (⟨k.1 + 1, spec.toMenuInstance_mDepths ▸ Nat.succ_lt_succ k.2⟩ :
      Fin spec.toMenuInstance.mDepths).1 ≠ 0 := Nat.succ_ne_zero k.1
  change (if (k.1 + 1 : ℕ) = 0 then (0 : ℝ) else
    if d.1 = 0 then 0 else (spec.w.getD (k.1 + 1 - 1) 0 : ℝ) / (spec.B : ℝ)) = _
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
  split_ifs
  · rfl
  · rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2]; rfl

/-- Every intermediate stop depth `z_{k+1}` lies in `(1/2, 1)` and strictly above
`expFrontierModel.zExit = 1/4`. -/
theorem BinaryDwellMenuSpec.toMenuInstance_stops_mem_Ioo (spec : BinaryDwellMenuSpec)
    (k : Fin spec.w.length) :
    spec.toMenuInstance.z ⟨k.1 + 1, congrArg (· + 1) spec.toMenuInstance_mDepths ▸
        Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      expFrontierModel.zExit <
        spec.toMenuInstance.z ⟨k.1 + 1, congrArg (· + 1) spec.toMenuInstance_mDepths ▸
          Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩ := by
  have hz : spec.toMenuInstance.z ⟨k.1 + 1, congrArg (· + 1) spec.toMenuInstance_mDepths ▸
        Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩ =
      1 / 2 + ((spec.w.length - k.1 : ℕ) : ℝ) / (2 * ((spec.w.length + 1 : ℕ) : ℝ)) := by
    change (if k.1 < spec.w.length then
        1 / 2 + ((spec.w.length - k.1 : ℕ) : ℝ) / (2 * ((spec.w.length + 1 : ℕ) : ℝ))
      else 0) = _
    exact ite_eq_left_iff.mpr fun h => absurd k.2 h
  have hpos : (0 : ℝ) < ((spec.w.length - k.1 : ℕ) : ℝ) /
      (2 * ((spec.w.length + 1 : ℕ) : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.2)) (by positivity)
  have hlt : ((spec.w.length - k.1 : ℕ) : ℝ) / (2 * ((spec.w.length + 1 : ℕ) : ℝ)) <
      1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hle : ((spec.w.length - k.1 : ℕ) : ℝ) ≤ (spec.w.length : ℝ) := by
      exact_mod_cast Nat.sub_le spec.w.length k.1
    push_cast; linarith
  have hzExit : expFrontierModel.zExit = 1 / 4 := rfl
  rw [hz, hzExit]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Canonical natural-number triple encoding a rational `q : ℚ`:
`[signBit, |q.num|, q.den]`. -/
def ratToNatTriple (q : ℚ) : List ℕ :=
  [if 0 ≤ q.num then 0 else 1, q.num.natAbs, q.den]

/-- Definitional equality for `ratToNatTriple`. -/
lemma ratToNatTriple_def (q : ℚ) :
    ratToNatTriple q = [if 0 ≤ q.num then 0 else 1, q.num.natAbs, q.den] := by rfl

/-- `ratToNatTriple` is injective on `ℚ`. -/
theorem ratToNatTriple_injective : Function.Injective ratToNatTriple := by
  intro q₁ q₂ h
  simp only [ratToNatTriple_def, List.cons.injEq, and_true] at h
  obtain ⟨hsgn, hnum, hden⟩ := h
  have hnum' : q₁.num = q₂.num := by
    by_cases h1 : 0 ≤ q₁.num
    · have h2 : 0 ≤ q₂.num := by
        by_contra hn
        simp [h1, hn] at hsgn
      have ha : (q₁.num.natAbs : ℤ) = (q₂.num.natAbs : ℤ) := congrArg Int.ofNat hnum
      rwa [Int.natAbs_of_nonneg h1, Int.natAbs_of_nonneg h2] at ha
    · have h2 : ¬ 0 ≤ q₂.num := by
        intro h2p
        simp [h1, h2p] at hsgn
      have ha : (q₁.num.natAbs : ℤ) = (q₂.num.natAbs : ℤ) := congrArg Int.ofNat hnum
      rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h1),
        Int.ofNat_natAbs_of_nonpos (le_of_not_ge h2)] at ha
      linarith
  exact Rat.ext hnum' hden

/-- Canonical flattened natural-number list representation of `BinaryDwellMenuSpec`. -/
def BinaryDwellMenuSpec.flatList (spec : BinaryDwellMenuSpec) : List ℕ :=
  [spec.B] ++ ratToNatTriple spec.D ++ ratToNatTriple spec.rho ++ spec.w

/-- Definitional equality for `BinaryDwellMenuSpec.flatList`. -/
lemma BinaryDwellMenuSpec.flatList_def (spec : BinaryDwellMenuSpec) :
    spec.flatList =
      [spec.B] ++ ratToNatTriple spec.D ++ ratToNatTriple spec.rho ++ spec.w := by rfl

/-- `BinaryDwellMenuSpec.flatList` is injective. -/
theorem BinaryDwellMenuSpec.flatList_injective :
    Function.Injective BinaryDwellMenuSpec.flatList := by
  intro s₁ s₂ h
  rw [flatList_def, flatList_def, ratToNatTriple_def, ratToNatTriple_def,
    ratToNatTriple_def, ratToNatTriple_def] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hB, hsD, hnD, hdD, hsR, hnR, hdR, hw⟩ := h
  have hD : s₁.D = s₂.D := ratToNatTriple_injective (by
    simp only [ratToNatTriple_def, List.cons.injEq, and_true]; exact ⟨hsD, hnD, hdD⟩)
  have hR : s₁.rho = s₂.rho := ratToNatTriple_injective (by
    simp only [ratToNatTriple_def, List.cons.injEq, and_true]; exact ⟨hsR, hnR, hdR⟩)
  exact BinaryDwellMenuSpec.ext hw hB hD hR

/-- Canonical prefix-free LSB-first binary encoding of `BinaryDwellMenuSpec`. -/
def encodeBinaryDwellMenuSpec (spec : BinaryDwellMenuSpec) : List Bool :=
  Computability.encodeBinaryNatList spec.flatList

/-- Definitional equality for `encodeBinaryDwellMenuSpec`. -/
lemma encodeBinaryDwellMenuSpec_def (spec : BinaryDwellMenuSpec) :
    encodeBinaryDwellMenuSpec spec = Computability.encodeBinaryNatList spec.flatList := by rfl

/-- `encodeBinaryDwellMenuSpec` is injective on `BinaryDwellMenuSpec`. -/
theorem encodeBinaryDwellMenuSpec_injective : Function.Injective encodeBinaryDwellMenuSpec :=
  fun _ _ h => BinaryDwellMenuSpec.flatList_injective
    (Computability.encodeBinaryNatList_injective h)

/-- Single-compartment finite-menu time/risk-capped decision problem (`thm:compartment-hardness`):
does `spec.toMenuInstance` admit a discrete schedule `π` satisfying `planDuration π ≤ D` and
`planExactRisk π ≤ rho`? -/
def compartmentMenuDecisionLanguage : Set BinaryDwellMenuSpec :=
  {spec | ∃ π : MenuPlan spec.toMenuInstance,
    spec.toMenuInstance.planDuration π ≤ (spec.D : ℝ) ∧
    spec.toMenuInstance.planExactRisk π ≤ (spec.rho : ℝ)}

/-- Definitional equality for `compartmentMenuDecisionLanguage`. -/
lemma compartmentMenuDecisionLanguage_def :
    compartmentMenuDecisionLanguage =
      {spec : BinaryDwellMenuSpec | ∃ π : MenuPlan spec.toMenuInstance,
        spec.toMenuInstance.planDuration π ≤ (spec.D : ℝ) ∧
        spec.toMenuInstance.planExactRisk π ≤ (spec.rho : ℝ)} := by rfl

/-- Membership characterization for `compartmentMenuDecisionLanguage`. -/
@[simp, grind =]
lemma mem_compartmentMenuDecisionLanguage_iff (spec : BinaryDwellMenuSpec) :
    spec ∈ compartmentMenuDecisionLanguage ↔
      ∃ π : MenuPlan spec.toMenuInstance,
        spec.toMenuInstance.planDuration π ≤ (spec.D : ℝ) ∧
        spec.toMenuInstance.planExactRisk π ≤ (spec.rho : ℝ) := by rfl

end MenuSpecification

/-! ## Exact Zero-Inert Dynamics and Subset-Sum Characterization -/

section ExactDynamics

/-- Recover the selected stop subset `A : Finset (Fin spec.w.length)` from a menu plan
`π : MenuPlan spec.toMenuInstance`. -/
def planSubset (spec : BinaryDwellMenuSpec) (π : MenuPlan spec.toMenuInstance) :
    Finset (Fin spec.w.length) :=
  Finset.univ.filter fun k : Fin spec.w.length =>
    (π ⟨k.1 + 1, spec.toMenuInstance_mDepths ▸ Nat.succ_lt_succ k.2⟩).2.1 = 1

/-- Definitional equality for `planSubset`. -/
lemma planSubset_def (spec : BinaryDwellMenuSpec) (π : MenuPlan spec.toMenuInstance) :
    planSubset spec π = Finset.univ.filter fun k : Fin spec.w.length =>
      (π ⟨k.1 + 1, spec.toMenuInstance_mDepths ▸ Nat.succ_lt_succ k.2⟩).2.1 = 1 := by rfl

/-- Construct the canonical `MenuPlan spec.toMenuInstance` corresponding to stop subset
`A : Finset (Fin spec.w.length)`. -/
def subsetPlan (spec : BinaryDwellMenuSpec) (A : Finset (Fin spec.w.length)) :
    MenuPlan spec.toMenuInstance := fun j =>
  if hj : j.1 = 0 then
    (⟨0, spec.toMenuInstance_gCard j ▸ zero_lt_one⟩,
     ⟨0, by rw [spec.toMenuInstance_mCard j, hj]; decide⟩)
  else
    (⟨0, spec.toMenuInstance_gCard j ▸ zero_lt_one⟩,
     ⟨if (⟨j.1 - 1, by
          have hjlt : j.1 < spec.w.length + 1 := spec.toMenuInstance_mDepths ▸ j.2
          omega⟩ : Fin spec.w.length) ∈ A then 1 else 0, by
       rw [spec.toMenuInstance_mCard j, ite_eq_right_iff.mpr (fun h => absurd h hj)]
       split_ifs <;> decide⟩)

/-- Definitional equality for `subsetPlan`. -/
lemma subsetPlan_def (spec : BinaryDwellMenuSpec) (A : Finset (Fin spec.w.length))
    (j : Fin spec.toMenuInstance.mDepths) :
    subsetPlan spec A j =
      if hj : j.1 = 0 then
        (⟨0, spec.toMenuInstance_gCard j ▸ zero_lt_one⟩,
         ⟨0, by rw [spec.toMenuInstance_mCard j, hj]; decide⟩)
      else
        (⟨0, spec.toMenuInstance_gCard j ▸ zero_lt_one⟩,
         ⟨if (⟨j.1 - 1, by
              have hjlt : j.1 < spec.w.length + 1 := spec.toMenuInstance_mDepths ▸ j.2
              omega⟩ : Fin spec.w.length) ∈ A then 1 else 0, by
           rw [spec.toMenuInstance_mCard j, ite_eq_right_iff.mpr (fun h => absurd h hj)]
           split_ifs <;> decide⟩) := by rfl

/-- Total numerator sum `W_A = ∑ j ∈ A, w_j` selected by `A : Finset (Fin spec.w.length)`. -/
def selectedWeightSum (spec : BinaryDwellMenuSpec) (A : Finset (Fin spec.w.length)) : ℕ :=
  ∑ k ∈ A, spec.w[k]

/-- Definitional equality for `selectedWeightSum`. -/
lemma selectedWeightSum_def (spec : BinaryDwellMenuSpec) (A : Finset (Fin spec.w.length)) :
    selectedWeightSum spec A = ∑ k ∈ A, spec.w[k] := by rfl

/-- `planSubset` is a left inverse to `subsetPlan`. -/
theorem planSubset_subsetPlan (spec : BinaryDwellMenuSpec) (A : Finset (Fin spec.w.length)) :
    planSubset spec (subsetPlan spec A) = A := by
  ext k
  simp only [planSubset_def, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [subsetPlan_def, dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero k.1))]
  dsimp only
  simp only [Nat.add_sub_cancel, Fin.eta]
  split_ifs with hA <;> simp [hA]

private lemma expFrontierModel_q (z : ℝ) : expFrontierModel.inspiredInert () z = 0 := by
  have hf : expFrontierModel.fN2 () + expFrontierModel.fHe () = 0 := by norm_num
  change (expFrontierModel.fN2 () + expFrontierModel.fHe ()) *
    (expFrontierModel.ambientPressure z - expFrontierModel.w) = 0
  rw [hf, zero_mul]

private lemma expFrontierModel_ceil {z : ℝ} (hz : 0 ≤ z) :
    1 < expFrontierModel.ceiling 0 z := by
  have ha : expFrontierModel.a 0 = 1 := rfl
  have hb : expFrontierModel.b 0 = 1 := rfl
  have hp : expFrontierModel.pSurf = 1 := rfl
  have hg : expFrontierModel.gamma = 1 := rfl
  change expFrontierModel.a 0 + expFrontierModel.b 0 *
    (expFrontierModel.pSurf + expFrontierModel.gamma * z) > 1
  rw [ha, hb, hp, hg]; linarith

private lemma expFrontierModel_k : expFrontierModel.rateConst 0 = Real.log 2 := by
  have ht : expFrontierModel.tau 0 = 1 := rfl
  change Real.log 2 / expFrontierModel.tau 0 = Real.log 2
  rw [ht, div_one]

private lemma toMenuInstance_state_and_risk (spec : BinaryDwellMenuSpec)
    (π : MenuPlan spec.toMenuInstance) (k : ℕ) (hk : k ≤ spec.toMenuInstance.mDepths) :
    spec.toMenuInstance.planTissueSeq π k 0 = Real.exp (-(Real.log 2) *
      (∑ j : Fin spec.toMenuInstance.mDepths,
        if j.1 < k then spec.toMenuInstance.layerDuration j (π j) else 0)) ∧
    spec.toMenuInstance.planTissueSeq π k 0 ∈ Set.Icc 0 1 ∧
    (∀ j : Fin spec.toMenuInstance.mDepths, j.1 < k →
      spec.toMenuInstance.layerRunningRisk j (π j)
        (spec.toMenuInstance.planTissueSeq π j.1) = 0) := by
  have hzd (a b : ℝ) : expFrontierModel.transitDuration a b = a - b := by
    change (a - b) / 1 = a - b; ring
  induction k with
  | zero =>
    have h0 : spec.toMenuInstance.planTissueSeq π 0 0 = 1 := rfl
    refine ⟨by simp [h0], ⟨by linarith, by linarith⟩,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    have hk_lt : k < spec.toMenuInstance.mDepths := hk
    let j0 : Fin spec.toMenuInstance.mDepths := ⟨k, hk_lt⟩
    obtain ⟨ih_exp, ih_rng, ih_risk⟩ := ih hk_lt.le
    have hP0_eq : spec.toMenuInstance.planTissueSeq π (k + 1) 0 =
        spec.toMenuInstance.layerFlow j0 (π j0)
          (spec.toMenuInstance.planTissueSeq π k) 0 := by
      rw [MenuInstance.planTissueSeq_def, exactSeq_succ _ _ hk_lt]
    have hhold_eq (s : ℝ) : expFrontierModel.holdFlow (spec.toMenuInstance.z j0.castSucc)
        () s (spec.toMenuInstance.planTissueSeq π k) 0 =
        spec.toMenuInstance.planTissueSeq π k 0 * Real.exp (-Real.log 2 * s) := by
      rw [DecompressionModel.holdFlow_apply, expFrontierModel_q, zero_add, sub_zero,
        expFrontierModel_k]
    have hhold_rng (s : ℝ) (hs : 0 ≤ s) : expFrontierModel.holdFlow
        (spec.toMenuInstance.z j0.castSucc) () s
        (spec.toMenuInstance.planTissueSeq π k) 0 ∈ Set.Icc 0 1 := by
      rw [hhold_eq]
      exact ⟨mul_nonneg ih_rng.1 (Real.exp_pos _).le,
        (mul_le_of_le_one_right ih_rng.1 (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Real.log_pos one_lt_two).le) hs))).trans ih_rng.2⟩
    have hd0 := spec.toMenuInstance.hdwell_nonneg j0 (π j0).2
    have hdur : 0 ≤ expFrontierModel.transitDuration
        (spec.toMenuInstance.z j0.castSucc) (spec.toMenuInstance.z j0.succ) :=
      div_nonneg (sub_nonneg.mpr (spec.toMenuInstance.hz_anti _)) expFrontierModel.hzDotMax.le
    have hnext_exp : spec.toMenuInstance.planTissueSeq π (k + 1) 0 =
        Real.exp (-(Real.log 2) * (∑ j : Fin spec.toMenuInstance.mDepths,
          if j.1 < k + 1 then spec.toMenuInstance.layerDuration j (π j) else 0)) := by
      rw [hP0_eq, MenuInstance.layerFlow_def, DecompressionModel.transitFlow_def,
        DecompressionModel.continuationFlow_apply,
        show (fun u => expFrontierModel.inspiredInert () _) = fun _ => 0 from
          funext fun _ => expFrontierModel_q _,
        tissueCoord_const, zero_add, sub_zero, expFrontierModel_k, hhold_eq, ih_exp,
        sum_lt_succ _ hk_lt, MenuInstance.layerDuration_def, hzd, ← Real.exp_add,
        ← Real.exp_add]
      congr 1; ring
    have hrun_zero (z0 : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
        (hz0 : ∀ s ∈ Set.Icc 0 T, 0 ≤ z0 s)
        (hq : ∀ u, expFrontierModel.inspiredInert () (z0 u) = 0)
        (P : EuclideanSpace ℝ (Fin 1)) (hP0 : P 0 ∈ Set.Icc 0 1) :
        expFrontierModel.continuationRunningRisk z0
          (fun u => expFrontierModel.inspiredInert () (z0 u)) T P = 0 := by
      rw [DecompressionModel.continuationRunningRisk_def]
      suffices h : (∫ s in (0 : ℝ)..T, expFrontierModel.runningPenalty (z0 s)
          (expFrontierModel.continuationFlow (fun u => expFrontierModel.inspiredInert () (z0 u))
            s P)) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) from h.trans intervalIntegral.integral_zero
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hT] at hs
      have hceil := expFrontierModel_ceil (hz0 s hs)
      have hcf : expFrontierModel.continuationFlow
          (fun u => expFrontierModel.inspiredInert () (z0 u)) s P 0 ≤ 1 := by
        rw [DecompressionModel.continuationFlow_apply,
          show (fun u => expFrontierModel.inspiredInert () (z0 u)) = fun _ => 0 from
            funext hq,
          tissueCoord_const, zero_add, sub_zero, expFrontierModel_k]
        exact (mul_le_of_le_one_right hP0.1 (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
            (Real.log_pos one_lt_two).le) hs.1))).trans hP0.2
      let Qs := expFrontierModel.continuationFlow
        (fun u => expFrontierModel.inspiredInert () (z0 u)) s P
      have hno : expFrontierModel.normOversat 0 (z0 s) (Qs 0) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hrp : expFrontierModel.runningPenalty (z0 s) Qs =
          expFrontierModel.phi 0 (expFrontierModel.normOversat 0 (z0 s) (Qs 0)) :=
        Fin.sum_univ_one _
      rw [hrp, hno, expFrontierModel.hphi_zero 0]
    have hr1 : expFrontierModel.holdRunningRisk (spec.toMenuInstance.z j0.castSucc)
        (spec.toMenuInstance.gasMenu j0 (π j0).1) (spec.toMenuInstance.dwellMenu j0 (π j0).2)
        (spec.toMenuInstance.planTissueSeq π k) = 0 := by
      change expFrontierModel.continuationRunningRisk
        (fun _ => spec.toMenuInstance.z j0.castSucc)
        (fun u => expFrontierModel.inspiredInert () (spec.toMenuInstance.z j0.castSucc))
        (spec.toMenuInstance.dwellMenu j0 (π j0).2)
        (spec.toMenuInstance.planTissueSeq π k) = 0
      exact hrun_zero _ _ hd0 (fun _ _ => (spec.toMenuInstance.hz_range j0.castSucc).1)
        (fun _ => expFrontierModel_q _) _ ih_rng
    have hr2 : expFrontierModel.transitRunningRisk (spec.toMenuInstance.z j0.castSucc)
        (spec.toMenuInstance.z j0.succ) ()
        (expFrontierModel.holdFlow (spec.toMenuInstance.z j0.castSucc) ()
          (spec.toMenuInstance.dwellMenu j0 (π j0).2)
          (spec.toMenuInstance.planTissueSeq π k)) = 0 := by
      change expFrontierModel.continuationRunningRisk
        (fun s => spec.toMenuInstance.z j0.castSucc - expFrontierModel.zDotMax * s)
        (fun u => expFrontierModel.inspiredInert ()
          (spec.toMenuInstance.z j0.castSucc - expFrontierModel.zDotMax * u))
        (expFrontierModel.transitDuration (spec.toMenuInstance.z j0.castSucc)
          (spec.toMenuInstance.z j0.succ))
        (expFrontierModel.holdFlow (spec.toMenuInstance.z j0.castSucc) ()
          (spec.toMenuInstance.dwellMenu j0 (π j0).2)
          (spec.toMenuInstance.planTissueSeq π k)) = 0
      exact hrun_zero _ _ hdur (fun s hs => by
        have hzd1 : expFrontierModel.zDotMax = 1 := rfl
        have : s ≤ spec.toMenuInstance.z j0.castSucc - spec.toMenuInstance.z j0.succ := by
          simpa [DecompressionModel.transitDuration_def, hzd1] using hs.2
        linarith [(spec.toMenuInstance.hz_range j0.succ).1])
        (fun _ => expFrontierModel_q _) _ (hhold_rng _ hd0)
    have hrisk0 : spec.toMenuInstance.layerRunningRisk j0 (π j0)
        (spec.toMenuInstance.planTissueSeq π k) = 0 := by
      rw [MenuInstance.layerRunningRisk_def, hr1, hr2, add_zero]
    refine ⟨hnext_exp, ⟨by rw [hnext_exp]; exact (Real.exp_pos _).le, by
      rw [hnext_exp]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.log_pos one_lt_two).le) (Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact add_nonneg (spec.toMenuInstance.hdwell_nonneg _ _) (div_nonneg
              (sub_nonneg.mpr (spec.toMenuInstance.hz_anti _)) expFrontierModel.hzDotMax.le)
          · exact le_rfl))⟩, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · exact ih_risk j hjk
    · exact (Fin.ext rfl : j = j0) ▸ hrisk0

/-- Zero running oversaturation risk along every schedule `π` on `spec.toMenuInstance`. -/
theorem toMenuInstance_runningRisk_zero (spec : BinaryDwellMenuSpec)
    (π : MenuPlan spec.toMenuInstance) (j : Fin spec.toMenuInstance.mDepths) :
    spec.toMenuInstance.layerRunningRisk j (π j)
      (spec.toMenuInstance.planTissueSeq π j.1) = 0 :=
  (toMenuInstance_state_and_risk spec π spec.toMenuInstance.mDepths le_rfl).2.2 j j.2

/-- Exact schedule duration `T(π) = 1 + W_A / B` on `spec.toMenuInstance`. -/
theorem toMenuInstance_planDuration_eq (spec : BinaryDwellMenuSpec)
    (π : MenuPlan spec.toMenuInstance) :
    spec.toMenuInstance.planDuration π =
      1 + ((selectedWeightSum spec (planSubset spec π) : ℕ) : ℝ) / (spec.B : ℝ) := by
  have hmD : spec.toMenuInstance.mDepths = spec.w.length + 1 := spec.toMenuInstance_mDepths
  have htr : (∑ j : Fin spec.toMenuInstance.mDepths, expFrontierModel.transitDuration
      (spec.toMenuInstance.z j.castSucc) (spec.toMenuInstance.z j.succ)) = 1 := by
    have htel : ∀ (N : ℕ) (f : Fin (N + 1) → ℝ),
        ∑ j : Fin N, (f j.castSucc - f j.succ) = f 0 - f (Fin.last N) := by
      intro N f
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
        rw [ih (fun i => f i.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring
    have hzd : ∀ a b, expFrontierModel.transitDuration a b = a - b := fun a b => by
      change (a - b) / 1 = a - b; ring
    have hzstart : spec.toMenuInstance.z 0 = 1 := spec.toMenuInstance.hz_start
    have hzend : spec.toMenuInstance.z (Fin.last spec.toMenuInstance.mDepths) = 0 :=
      spec.toMenuInstance.hz_end
    simp_rw [hzd]
    rw [htel spec.toMenuInstance.mDepths spec.toMenuInstance.z, hzstart, hzend]; ring
  have hdw : (∑ j : Fin spec.toMenuInstance.mDepths,
      spec.toMenuInstance.dwellMenu j (π j).2) =
      ((selectedWeightSum spec (planSubset spec π) : ℕ) : ℝ) / (spec.B : ℝ) := by
    let e : Fin (spec.w.length + 1) ≃ Fin spec.toMenuInstance.mDepths := finCongr hmD.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    have he0 : e 0 = ⟨0, hmD ▸ Nat.zero_lt_succ _⟩ := Fin.ext rfl
    have h0 : spec.toMenuInstance.dwellMenu (e 0) (π (e 0)).2 = 0 := by
      rw [he0]; exact spec.toMenuInstance_dwellMenu_zero _
    rw [h0, zero_add, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin spec.w.length => k ∈ planSubset spec π)]
    have hes (k : Fin spec.w.length) :
        e k.succ = ⟨k.1 + 1, hmD ▸ Nat.succ_lt_succ k.2⟩ := Fin.ext rfl
    have hz2 : ∑ k ∈ Finset.univ.filter (fun k : Fin spec.w.length => k ∉ planSubset spec π),
        spec.toMenuInstance.dwellMenu (e k.succ) (π (e k.succ)).2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k.1 + 1 < spec.toMenuInstance.mDepths := hmD ▸ Nat.succ_lt_succ k.2
      have hne1 : (π ⟨k.1 + 1, hk_lt⟩).2.1 ≠ 1 := fun h =>
        (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      have hlt2 : (π ⟨k.1 + 1, hk_lt⟩).2.1 < 2 := by
        have h2 : (π ⟨k.1 + 1, hk_lt⟩).2.1 <
            spec.toMenuInstance.mCard ⟨k.1 + 1, hk_lt⟩ := (π ⟨k.1 + 1, hk_lt⟩).2.2
        have hm2 : spec.toMenuInstance.mCard ⟨k.1 + 1, hk_lt⟩ = 2 := by
          rw [spec.toMenuInstance_mCard]
          exact ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero _))
        omega
      have h0' : (π ⟨k.1 + 1, hk_lt⟩).2.1 = 0 := by omega
      rw [hes k, spec.toMenuInstance_dwellMenu_succ k, ite_eq_left_iff.mpr (fun h => absurd h0' h)]
    rw [hz2, add_zero, selectedWeightSum_def, Nat.cast_sum, Finset.sum_div]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k.1 + 1 < spec.toMenuInstance.mDepths := hmD ▸ Nat.succ_lt_succ k.2
    have hk' : k ∈ Finset.univ.filter (fun k : Fin spec.w.length =>
        (π ⟨k.1 + 1, spec.toMenuInstance_mDepths ▸ Nat.succ_lt_succ k.2⟩).2.1 = 1) := by
      rwa [← planSubset_def]
    have h1 : (π ⟨k.1 + 1, hk_lt⟩).2.1 = 1 := (Finset.mem_filter.mp hk').2
    rw [hes k, spec.toMenuInstance_dwellMenu_succ k,
      ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  rw [MenuInstance.planDuration_def]
  simp_rw [MenuInstance.layerDuration_def, Finset.sum_add_distrib, htr, hdw, add_comm]

/-- Exact total risk `R(π) = exp(-(log 2) * (1 + W_A / B)) = 2^(-(1 + W_A / B))` on
`spec.toMenuInstance`. -/
theorem toMenuInstance_planExactRisk_eq (spec : BinaryDwellMenuSpec)
    (π : MenuPlan spec.toMenuInstance) :
    spec.toMenuInstance.planExactRisk π =
      Real.exp (-(Real.log 2) *
        (1 + ((selectedWeightSum spec (planSubset spec π) : ℕ) : ℝ) / (spec.B : ℝ))) ∧
    spec.toMenuInstance.planExactRisk π =
      (2 : ℝ) ^ (-(1 + ((selectedWeightSum spec (planSubset spec π) : ℕ) : ℝ) /
        (spec.B : ℝ))) := by
  have hst := (toMenuInstance_state_and_risk spec π spec.toMenuInstance.mDepths le_rfl).1
  have hsum_all : (∑ j : Fin spec.toMenuInstance.mDepths,
      if j.1 < spec.toMenuInstance.mDepths then spec.toMenuInstance.layerDuration j (π j) else 0) =
      spec.toMenuInstance.planDuration π := by
    rw [MenuInstance.planDuration_def]
    exact Finset.sum_congr rfl fun j _ => ite_eq_left_iff.mpr (fun h => absurd j.2 h)
  have hrun_sum : (∑ j : Fin spec.toMenuInstance.mDepths,
      spec.toMenuInstance.layerRunningRisk j (π j)
        (spec.toMenuInstance.planTissueSeq π j.1)) = 0 :=
    Finset.sum_eq_zero fun j _ => toMenuInstance_runningRisk_zero spec π j
  have hexp : spec.toMenuInstance.planExactRisk π =
      Real.exp (-(Real.log 2) *
        (1 + ((selectedWeightSum spec (planSubset spec π) : ℕ) : ℝ) / (spec.B : ℝ))) := by
    rw [MenuInstance.planExactRisk_def, exactPathRisk_def, ← MenuInstance.planTissueSeq_def,
      hrun_sum, zero_add]
    change spec.toMenuInstance.planTissueSeq π spec.toMenuInstance.mDepths 0 = _
    rw [hst, hsum_all, toMenuInstance_planDuration_eq]
  refine ⟨hexp, ?_⟩
  rw [hexp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1; ring

/-- Exact Subset-Sum characterization of `compartmentMenuDecisionLanguage` for arbitrary rational
caps `(D, rho)`. -/
theorem mem_compartmentMenuDecisionLanguage_iff_subsetSum (spec : BinaryDwellMenuSpec) :
    spec ∈ compartmentMenuDecisionLanguage ↔
      ∃ A : Finset (Fin spec.w.length),
        1 + ((selectedWeightSum spec A : ℕ) : ℝ) / (spec.B : ℝ) ≤ (spec.D : ℝ) ∧
        (2 : ℝ) ^ (-(1 + ((selectedWeightSum spec A : ℕ) : ℝ) / (spec.B : ℝ))) ≤
          (spec.rho : ℝ) := by
  rw [mem_compartmentMenuDecisionLanguage_iff]
  constructor
  · rintro ⟨π, hD, hR⟩
    refine ⟨planSubset spec π, ?_, ?_⟩
    · rwa [← toMenuInstance_planDuration_eq]
    · rwa [← (toMenuInstance_planExactRisk_eq spec π).2]
  · rintro ⟨A, hD, hR⟩
    refine ⟨subsetPlan spec A, ?_, ?_⟩
    · rw [toMenuInstance_planDuration_eq, planSubset_subsetPlan]; exact hD
    · rw [(toMenuInstance_planExactRisk_eq spec (subsetPlan spec A)).2, planSubset_subsetPlan]
      exact hR

/-- At the hardness thresholds `D = 2` and `rho = 1 / 4`, feasibility in
`compartmentMenuDecisionLanguage` holds if and only if some subset `A` satisfies `W_A = B`. -/
theorem mem_compartmentMenuDecisionLanguage_eq_of_bounds (spec : BinaryDwellMenuSpec)
    (hD : spec.D = 2) (hrho : spec.rho = 1 / 4) :
    spec ∈ compartmentMenuDecisionLanguage ↔
      ∃ A : Finset (Fin spec.w.length), selectedWeightSum spec A = spec.B := by
  rw [mem_compartmentMenuDecisionLanguage_iff_subsetSum]
  have hBpos : (0 : ℝ) < (spec.B : ℝ) := Nat.cast_pos.mpr spec.hB
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hDcast : (spec.D : ℝ) = 2 := by rw [hD]; norm_num
  have hRcast : (spec.rho : ℝ) = 1 / 4 := by rw [hrho]; norm_num
  refine exists_congr fun A => ?_
  have h1 : 1 + ((selectedWeightSum spec A : ℕ) : ℝ) / (spec.B : ℝ) ≤ (spec.D : ℝ) ↔
      selectedWeightSum spec A ≤ spec.B := by
    rw [hDcast]
    constructor
    · intro h
      have hle : ((selectedWeightSum spec A : ℕ) : ℝ) / (spec.B : ℝ) ≤ 1 := by linarith
      exact Nat.cast_le.mp ((div_le_one hBpos).mp hle)
    · intro h
      have hle : ((selectedWeightSum spec A : ℕ) : ℝ) / (spec.B : ℝ) ≤ 1 :=
        (div_le_one hBpos).mpr (Nat.cast_le.mpr h)
      linarith
  have h2 : (2 : ℝ) ^ (-(1 + ((selectedWeightSum spec A : ℕ) : ℝ) / (spec.B : ℝ))) ≤
      (spec.rho : ℝ) ↔ spec.B ≤ selectedWeightSum spec A := by
    rw [hRcast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show (1 / 4 : ℝ) = Real.exp (Real.log 2 * (-2 : ℝ)) by
        rw [show Real.log 2 * (-2 : ℝ) = -2 * Real.log 2 by ring, ← Real.log_rpow two_pos]
        rw [Real.exp_log (by positivity)]; norm_num,
      Real.exp_le_exp]
    constructor
    · intro h
      have hge : 1 ≤ ((selectedWeightSum spec A : ℕ) : ℝ) / (spec.B : ℝ) := by nlinarith
      exact Nat.cast_le.mp ((one_le_div hBpos).mp hge)
    · intro h
      have hge : 1 ≤ ((selectedWeightSum spec A : ℕ) : ℝ) / (spec.B : ℝ) :=
        (one_le_div hBpos).mpr (Nat.cast_le.mpr h)
      nlinarith
  rw [h1, h2]
  exact ⟨fun ⟨hle, hge⟩ => Nat.le_antisymm hle hge, fun heq => ⟨heq.le, heq.ge⟩⟩

end ExactDynamics

/-! ## Karp Reduction from `posPartitionLanguage` and Unconditional NP-Hardness -/

section HardnessReduction

/-- Polynomial-time many-one reduction mapping `ds : List ℕ` (`posPartitionLanguage`) to a
single-compartment binary-menu specification `BinaryDwellMenuSpec`. Valid inputs with
`2 ≤ ds.length` and `∀ d ∈ ds, 1 ≤ d` map to `B = ds.sum`, `w = (ds.map (2 * ·)).filter (· ≤ B)`,
`D = 2`, `rho = 1/4`; malformed inputs map to a canonical unsatisfiable instance (`w = [2]`,
`B = 1`, `D = 2`, `rho = 1/4`). -/
def posPartitionToDecompMenu (ds : List ℕ) : BinaryDwellMenuSpec :=
  if h : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d then
    { w := (ds.map (2 * ·)).filter (· ≤ ds.sum)
      B := ds.sum
      hB := by
        cases ds with
        | nil => simp at h
        | cons d ds' =>
          have hd : 1 ≤ d := h.2 d List.mem_cons_self
          simp only [List.sum_cons]; omega
      D := 2
      rho := 1 / 4 }
  else
    { w := [2]
      B := 1
      hB := zero_lt_one
      D := 2
      rho := 1 / 4 }

/-- Definitional equality for `posPartitionToDecompMenu`. -/
lemma posPartitionToDecompMenu_def (ds : List ℕ) :
    posPartitionToDecompMenu ds =
      if h : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d then
        { w := (ds.map (2 * ·)).filter (· ≤ ds.sum)
          B := ds.sum
          hB := by
            cases ds with
            | nil => simp at h
            | cons d ds' =>
              have hd : 1 ≤ d := h.2 d List.mem_cons_self
              simp only [List.sum_cons]; omega
          D := 2
          rho := 1 / 4 }
      else
        { w := [2]
          B := 1
          hB := zero_lt_one
          D := 2
          rho := 1 / 4 } := by rfl

/-- Every instance produced by `posPartitionToDecompMenu` has a nonempty positive dwell numerator
list (`1 ≤ w.length` and `∀ x ∈ w, 1 ≤ x`) and satisfies `D = 2` and `rho = 1 / 4`. -/
theorem posPartitionToDecompMenu_props (ds : List ℕ) :
    1 ≤ (posPartitionToDecompMenu ds).w.length ∧
    (∀ x ∈ (posPartitionToDecompMenu ds).w, 1 ≤ x) ∧
    (posPartitionToDecompMenu ds).D = 2 ∧
    (posPartitionToDecompMenu ds).rho = 1 / 4 := by
  rw [posPartitionToDecompMenu_def]
  split_ifs with h
  · refine ⟨?_, fun x hx => ?_, rfl, rfl⟩
    · rcases ds with _ | ⟨d₀, _ | ⟨d₁, ds'⟩⟩
      · simp at h
      · simp at h
      · have hle : 2 * d₀ ≤ (d₀ :: d₁ :: ds').sum ∨ 2 * d₁ ≤ (d₀ :: d₁ :: ds').sum := by
          simp only [List.sum_cons]; omega
        rcases hle with h0 | h1
        · have hm : 2 * d₀ ∈ ((d₀ :: d₁ :: ds').map (2 * ·)).filter
              (· ≤ (d₀ :: d₁ :: ds').sum) :=
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d₀, List.mem_cons_self, rfl⟩, decide_eq_true h0⟩
          exact List.length_pos_of_ne_nil (List.ne_nil_of_mem hm)
        · have hm : 2 * d₁ ∈ ((d₀ :: d₁ :: ds').map (2 * ·)).filter
              (· ≤ (d₀ :: d₁ :: ds').sum) :=
            List.mem_filter.mpr ⟨List.mem_map.mpr
              ⟨d₁, List.mem_cons_of_mem d₀ List.mem_cons_self, rfl⟩, decide_eq_true h1⟩
          exact List.length_pos_of_ne_nil (List.ne_nil_of_mem hm)
    · obtain ⟨hmap, _⟩ := List.mem_filter.mp hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmap
      have := h.2 d hd; omega
  · exact ⟨by simp, fun x hx => by simp at hx; omega, rfl, rfl⟩

private lemma maskedSum_eq_sum_fin_true (w : List ℕ) (mask : List Bool)
    (hlen : mask.length = w.length) :
    Computability.maskedSum w mask true =
      ∑ k ∈ Finset.univ.filter (fun k : Fin w.length => mask.getD k.1 false = true), w[k] := by
  induction w generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = ds.length := by simpa using hlen
      rw [Computability.maskedSum_cons, ih bs hlen', Finset.sum_filter, Finset.sum_filter]
      have hsucc : (∑ k : Fin (d :: ds).length,
            if (b :: bs).getD k.1 false = true then (d :: ds)[k] else 0) =
          (if b = true then d else 0) +
            ∑ k : Fin ds.length, if bs.getD k.1 false = true then ds[k] else 0 :=
        Fin.sum_univ_succ (n := ds.length) (fun k : Fin (ds.length + 1) =>
          if (b :: bs).getD k.1 false = true then (d :: ds)[k] else 0)
      exact hsucc.symm

private lemma subset_sum_fin_iff_maskedSum (w : List ℕ) (S : ℕ) :
    (∃ A : Finset (Fin w.length), ∑ k ∈ A, w[k] = S) ↔
      ∃ mask : List Bool, mask.length = w.length ∧
        Computability.maskedSum w mask true = S := by
  constructor
  · rintro ⟨A, hA⟩
    let mask : List Bool := (List.finRange w.length).map fun k => decide (k ∈ A)
    have hlen : mask.length = w.length := by simp [mask]
    have hget : ∀ k : Fin w.length, mask.getD k.1 false = decide (k ∈ A) := fun k => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
    have hflt : Finset.univ.filter (fun k : Fin w.length => mask.getD k.1 false = true) = A := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget k, decide_eq_true_eq]
    refine ⟨mask, hlen, ?_⟩
    rw [maskedSum_eq_sum_fin_true w mask hlen, hflt, hA]
  · rintro ⟨mask, hlen, hS⟩
    refine ⟨Finset.univ.filter (fun k : Fin w.length => mask.getD k.1 false = true), ?_⟩
    rw [← maskedSum_eq_sum_fin_true w mask hlen, hS]

private lemma maskedSum_filter_to_list (L : List ℕ) (p : ℕ → Bool) (mask' : List Bool)
    (hlen : mask'.length = (L.filter p).length) :
    ∃ mask : List Bool, mask.length = L.length ∧
      Computability.maskedSum L mask true =
        Computability.maskedSum (L.filter p) mask' true := by
  induction L generalizing mask' with
  | nil =>
    cases mask' with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, ↓reduceIte] at hlen ⊢
      cases mask' with
      | nil => simp at hlen
      | cons b bs' =>
        obtain ⟨bs, hbs_len, hbs_sum⟩ := ih bs' (by simpa using hlen)
        refine ⟨b :: bs, by simp [hbs_len], ?_⟩
        simp only [Computability.maskedSum_cons, hbs_sum]
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
      obtain ⟨bs, hbs_len, hbs_sum⟩ := ih mask' hlen
      refine ⟨false :: bs, by simp [hbs_len], ?_⟩
      simp only [Computability.maskedSum_cons, Bool.false_eq_true, ↓reduceIte, zero_add, hbs_sum]

private lemma maskedSum_list_to_filter (L : List ℕ) (p : ℕ → Bool) (mask : List Bool)
    (hlen : mask.length = L.length)
    (hp : ∀ j : Fin L.length, mask.getD j.1 false = true → p L[j] = true) :
    ∃ mask' : List Bool, mask'.length = (L.filter p).length ∧
      Computability.maskedSum (L.filter p) mask' true =
        Computability.maskedSum L mask true := by
  induction L generalizing mask with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons x xs ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = xs.length := by simpa using hlen
      have hp' : ∀ j : Fin xs.length, bs.getD j.1 false = true → p xs[j] = true := fun j hj =>
        hp j.succ (by simpa using hj)
      obtain ⟨bs', hbs'_len, hbs'_sum⟩ := ih bs hlen' hp'
      by_cases hx : p x = true
      · refine ⟨b :: bs', by simp [hx, hbs'_len], ?_⟩
        simp only [List.filter_cons, hx, ↓reduceIte, Computability.maskedSum_cons, hbs'_sum]
      · have hb : b = false := by
          cases b
          · rfl
          · exact absurd (hp 0 rfl) hx
        subst hb
        refine ⟨bs', by simp [hx, hbs'_len], ?_⟩
        simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte,
          Computability.maskedSum_cons, Bool.false_eq_true, zero_add, hbs'_sum]

private lemma maskedSum_map_two_mul (ds : List ℕ) (mask : List Bool) :
    Computability.maskedSum (ds.map (2 * ·)) mask true =
      2 * Computability.maskedSum ds mask true := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp
    | cons b bs =>
      rw [List.map_cons, Computability.maskedSum_cons, Computability.maskedSum_cons, ih bs]
      cases b <;> simp
      omega

private lemma getElem_le_maskedSum_true (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) (j : ℕ) (hj : j < ds.length)
    (hmask : mask.getD j false = true) :
    ds[j] ≤ Computability.maskedSum ds mask true := by
  induction ds generalizing mask j with
  | nil => simp at hj
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      cases j with
      | zero =>
        simp only [List.getD_cons_zero] at hmask
        subst hmask
        simp [Computability.maskedSum_cons]
      | succ j' =>
        have h1 := ih bs (by simpa using hlen) j' (by simpa using hj) (by simpa using hmask)
        simp only [List.getElem_cons_succ, Computability.maskedSum_cons]
        omega

private lemma trivialUnsatSpec_not_mem :
    ({ w := [2], B := 1, hB := zero_lt_one, D := 2, rho := 1 / 4 } : BinaryDwellMenuSpec) ∉
      compartmentMenuDecisionLanguage := by
  rw [mem_compartmentMenuDecisionLanguage_eq_of_bounds _ rfl rfl]
  rintro ⟨A, hA⟩
  rw [selectedWeightSum_def] at hA
  have hfin1 : ∀ x : Fin ([2] : List ℕ).length, x = 0 := fun x =>
    Fin.ext (by have hx := x.2; simp only [List.length_singleton, Fin.val_zero] at hx ⊢; omega)
  have h0 : ∑ k ∈ A, ([2] : List ℕ)[k] = if (0 : Fin 1) ∈ A then 2 else 0 := by
    by_cases hmem : (0 : Fin 1) ∈ A
    · have hAe : A = {0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun x _ => hfin1 x⟩
      simp [hAe]
    · have hAe : A = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hmem (hfin1 x ▸ hx)
      simp [hAe]
  rw [h0] at hA
  split_ifs at hA; simp at hA

/-- Exact mathematical equivalence (`thm:compartment-hardness`): `ds ∈ posPartitionLanguage` if
and only if `posPartitionToDecompMenu ds ∈ compartmentMenuDecisionLanguage`. -/
theorem posPartitionToDecompMenu_mem_iff (ds : List ℕ) :
    ds ∈ Computability.posPartitionLanguage ↔
      posPartitionToDecompMenu ds ∈ compartmentMenuDecisionLanguage := by
  by_cases hvalid : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · have hspec : posPartitionToDecompMenu ds =
        { w := (ds.map (2 * ·)).filter (· ≤ ds.sum)
          B := ds.sum
          hB := by
            cases ds with
            | nil => simp at hvalid
            | cons d ds' =>
              have hd : 1 ≤ d := hvalid.2 d List.mem_cons_self
              simp only [List.sum_cons]; omega
          D := 2
          rho := 1 / 4 } := by
      rw [posPartitionToDecompMenu_def]
      split_ifs
      ext <;> rfl
    rw [hspec, mem_compartmentMenuDecisionLanguage_eq_of_bounds _ rfl rfl,
      Computability.mem_posPartitionLanguage_iff, Computability.mem_partitionLanguage_iff]
    simp_rw [selectedWeightSum_def]
    rw [subset_sum_fin_iff_maskedSum]
    constructor
    · rintro ⟨_, _, mask, hlen, heq⟩
      have htot := Computability.maskedSum_true_add_false ds mask hlen
      have hdouble : 2 * Computability.maskedSum ds mask true = ds.sum := by omega
      have hlen_map : mask.length = (ds.map (2 * ·)).length := by simpa using hlen
      have hp : ∀ j : Fin (ds.map (2 * ·)).length, mask.getD j.1 false = true →
          decide ((ds.map (2 * ·))[j] ≤ ds.sum) = true := fun j hj => by
        have hj' : j.1 < ds.length := by simpa using j.2
        have hle := getElem_le_maskedSum_true ds mask hlen j.1 hj' hj
        simp only [Fin.getElem_fin, List.getElem_map, decide_eq_true_eq]
        omega
      obtain ⟨mask', hlen', hsum'⟩ :=
        maskedSum_list_to_filter (ds.map (2 * ·)) (fun x => decide (x ≤ ds.sum)) mask hlen_map hp
      refine ⟨mask', hlen', ?_⟩
      rw [hsum', maskedSum_map_two_mul, hdouble]
    · rintro ⟨mask', hlen', hsum'⟩
      obtain ⟨mask, hlen_map, hsum⟩ :=
        maskedSum_filter_to_list (ds.map (2 * ·)) (fun x => decide (x ≤ ds.sum)) mask' hlen'
      have hlen : mask.length = ds.length := by simpa using hlen_map
      have htot := Computability.maskedSum_true_add_false ds mask hlen
      rw [hsum', maskedSum_map_two_mul] at hsum
      exact ⟨hvalid.1, hvalid.2, mask, hlen, by omega⟩
  · have hspec : posPartitionToDecompMenu ds =
        { w := [2], B := 1, hB := zero_lt_one, D := 2, rho := 1 / 4 } := by
      rw [posPartitionToDecompMenu_def]
      split_ifs
      rfl
    rw [hspec, Computability.mem_posPartitionLanguage_iff]
    exact ⟨fun ⟨h2, hpos, _⟩ => absurd ⟨h2, hpos⟩ hvalid,
      fun h => absurd h trivialUnsatSpec_not_mem⟩

section PolyTimeHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    Computability.ComputableInPolyTime (Computability.encodeProdList ea eb) ea Prod.fst :=
  Computability.computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    Computability.ComputableInPolyTime (Computability.encodeProdList ea eb) eb Prod.snd :=
  Computability.computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    Computability.ComputableInPolyTime ea eb (fun _ => b) :=
  Computability.computableInPolyTime_const ea eb b

private lemma paddBin {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.encodeBinaryNat f)
    (hg : Computability.ComputableInPolyTime ea Computability.encodeBinaryNat g) :
    Computability.ComputableInPolyTime ea Computability.encodeBinaryNat (fun x => f x + g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_add_binary

private lemma pble {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.encodeBinaryNat f)
    (hg : Computability.ComputableInPolyTime ea Computability.encodeBinaryNat g) :
    Computability.ComputableInPolyTime ea Computability.encodeBool
      (fun x => decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_le_binary

private lemma papp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : Computability.ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : Computability.ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    Computability.ComputableInPolyTime ea (id : List Bool → List Bool) (fun x => f x ++ g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_list_append

private lemma encBinListPoly :
    Computability.ComputableInPolyTime Computability.encodeBinaryNatList
      (id : List Bool → List Bool) Computability.encodeBinaryNatList :=
  (Computability.computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl

private lemma encodeBinaryNatList_append (L₁ L₂ : List ℕ) :
    Computability.encodeBinaryNatList (L₁ ++ L₂) =
      Computability.encodeBinaryNatList L₁ ++ Computability.encodeBinaryNatList L₂ := by
  simp only [Computability.encodeBinaryNatList_def, List.flatMap_append]

private lemma encodeBinaryNatList_flatMap {α : Type*} (xs : List α) (f : α → List ℕ) :
    Computability.encodeBinaryNatList (xs.flatMap f) =
      xs.flatMap (fun x => Computability.encodeBinaryNatList (f x)) := by
  induction xs with
  | nil => simp [Computability.encodeBinaryNatList_nil]
  | cons x xs ih =>
    rw [List.flatMap_cons, encodeBinaryNatList_append, ih, List.flatMap_cons]

private lemma filter_map_two_mul_eq_flatMap (ds : List ℕ) (B : ℕ) :
    (ds.map (2 * ·)).filter (· ≤ B) =
      (List.range ds.length).flatMap
        (fun i => if 2 * ds.getD i 0 ≤ B then [2 * ds.getD i 0] else []) := by
  have hrange : ∀ n : ℕ, List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      calc List.range (n + 2) = List.range (n + 1) ++ [n + 1] := List.range_succ
        _ = 0 :: (List.range n).map (· + 1) ++ [n + 1] := by rw [ih]
        _ = 0 :: (List.range (n + 1)).map (· + 1) := by simp [List.range_succ]
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.filter_cons, List.length_cons, hrange ds.length, List.flatMap_cons,
      List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq]
    rw [← ih]
    split_ifs <;> simp

end PolyTimeHelpers

/-- The reduction `posPartitionToDecompMenu` is computable in polynomial time from
`encodeBinaryNatList` to `encodeBinaryDwellMenuSpec`. -/
theorem computableInPolyTime_posPartitionToDecompMenu :
    Computability.ComputableInPolyTime Computability.encodeBinaryNatList
      encodeBinaryDwellMenuSpec posPartitionToDecompMenu := by
  let eid := (id : List Bool → List Bool)
  let hLen2 : Computability.ComputableInPolyTime Computability.encodeBinaryNatList
      Computability.encodeBool (fun ds => decide (2 ≤ ds.length)) :=
    ((pconst 2).prodMk Computability.computableInPolyTime_length_binaryNatList).comp
      Computability.computableInPolyTime_le_unary
  let hPos : Computability.ComputableInPolyTime Computability.encodeBinaryNatList
      Computability.encodeBool
      (fun ds => (List.range ds.length).all fun j => decide (1 ≤ ds.getD j 0)) :=
    Computability.computableInPolyTime_length_binaryNatList.forall_lt
      (((pconst 1).prodMk Computability.computableInPolyTime_getD_binaryNatList).comp
        Computability.computableInPolyTime_le_binary)
  let cond : List ℕ → Bool := fun ds =>
    decide (2 ≤ ds.length) &&
    ((List.range ds.length).all fun j => decide (1 ≤ ds.getD j 0))
  have hCond : Computability.ComputableInPolyTime Computability.encodeBinaryNatList
      Computability.encodeBool cond := hLen2.and hPos
  have hCondIff : ∀ ds, cond ds = true ↔ 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d := by
    intro ds
    simp only [cond, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine and_congr_right fun _ => ⟨fun h d hd => ?_, fun h j hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h j hj
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
        h (ds[j]'hj) (List.getElem_mem hj)
  have hSumSingleton : Computability.ComputableInPolyTime Computability.encodeBinaryNatList eid
      (fun ds : List ℕ => Computability.encodeBinaryNatList [ds.sum]) :=
    (((pconst 1).build_binaryNatList
      (pfst.comp Computability.computableInPolyTime_sum_binaryNatList)).of_eq fun ds => by
        simp).comp encBinListPoly
  let hdrCaps : List ℕ := [0, 2, 1, 0, 1, 4]
  have hHdrCaps : Computability.ComputableInPolyTime Computability.encodeBinaryNatList eid
      (fun _ : List ℕ => Computability.encodeBinaryNatList hdrCaps) :=
    pconst _
  let encPair := Computability.encodeProdList Computability.encodeBinaryNatList
    Computability.unaryUnit
  have hTwoElem : Computability.ComputableInPolyTime encPair Computability.encodeBinaryNat
      (fun q : List ℕ × ℕ => 2 * q.1.getD q.2 0) :=
    (paddBin Computability.computableInPolyTime_getD_binaryNatList
      Computability.computableInPolyTime_getD_binaryNatList).of_eq fun q => by omega
  have hElemLe : Computability.ComputableInPolyTime encPair Computability.encodeBool
      (fun q : List ℕ × ℕ => decide (2 * q.1.getD q.2 0 ≤ q.1.sum)) :=
    pble hTwoElem (pfst.comp Computability.computableInPolyTime_sum_binaryNatList)
  have hElemSingleton : Computability.ComputableInPolyTime encPair eid
      (fun q : List ℕ × ℕ => Computability.encodeBinaryNatList [2 * q.1.getD q.2 0]) :=
    (((pconst 1).build_binaryNatList (pfst.comp hTwoElem)).of_eq fun q => by
      simp).comp encBinListPoly
  have hChunk : Computability.ComputableInPolyTime encPair eid
      (fun q : List ℕ × ℕ =>
        if decide (2 * q.1.getD q.2 0 ≤ q.1.sum) then
          Computability.encodeBinaryNatList [2 * q.1.getD q.2 0]
        else []) :=
    Computability.ComputableInPolyTime.ite hElemLe hElemSingleton (pconst [])
  have hFilterW : Computability.ComputableInPolyTime Computability.encodeBinaryNatList eid
      (fun ds : List ℕ =>
        Computability.encodeBinaryNatList ((ds.map (2 * ·)).filter (· ≤ ds.sum))) := by
    refine (Computability.computableInPolyTime_length_binaryNatList.build_flatMap_bool
      hChunk).of_eq fun ds => ?_
    rw [filter_map_two_mul_eq_flatMap, encodeBinaryNatList_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    dsimp only
    by_cases h : 2 * ds.getD i 0 ≤ ds.sum
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
        Computability.encodeBinaryNatList_nil]
  have hThenCode : Computability.ComputableInPolyTime Computability.encodeBinaryNatList eid
      (fun ds : List ℕ =>
        Computability.encodeBinaryNatList
          ([ds.sum] ++ hdrCaps ++ (ds.map (2 * ·)).filter (· ≤ ds.sum))) :=
    (papp (papp hSumSingleton hHdrCaps) hFilterW).of_eq fun ds => by
      rw [encodeBinaryNatList_append, encodeBinaryNatList_append]
  have hElseCode : Computability.ComputableInPolyTime Computability.encodeBinaryNatList eid
      (fun _ : List ℕ =>
        Computability.encodeBinaryNatList
          (posPartitionToDecompMenu []).flatList) :=
    pconst _
  have hCode : Computability.ComputableInPolyTime Computability.encodeBinaryNatList eid
      (fun ds : List ℕ => encodeBinaryDwellMenuSpec (posPartitionToDecompMenu ds)) := by
    refine (Computability.ComputableInPolyTime.ite hCond hThenCode hElseCode).of_eq fun ds => ?_
    have h2n : (2 : ℚ).num = 2 := by norm_num
    have h2d : (2 : ℚ).den = 1 := by norm_num
    have h4n : (1 / 4 : ℚ).num = 1 := by norm_num
    have h4d : (1 / 4 : ℚ).den = 4 := by norm_num
    by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
    · have hc : cond ds = true := (hCondIff ds).mpr hv
      rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
      rw [encodeBinaryDwellMenuSpec_def, posPartitionToDecompMenu_def]
      split_ifs
      congr 1
      rw [BinaryDwellMenuSpec.flatList_def, ratToNatTriple_def, ratToNatTriple_def]
      rw [h2n, h2d, h4n, h4d]
      simp [hdrCaps]
    · have hnc : cond ds ≠ true := fun h => hv ((hCondIff ds).mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnc)]
      have h0 : posPartitionToDecompMenu [] =
          { w := [2], B := 1, hB := zero_lt_one, D := 2, rho := 1 / 4 } := by
        rw [posPartitionToDecompMenu_def]
        split_ifs with he
        · simp at he
        · rfl
      rw [h0, encodeBinaryDwellMenuSpec_def, posPartitionToDecompMenu_def]
      split_ifs
      rfl
  rcases Computability.computableInPolyTime_iff.mp hCode with ⟨M⟩
  exact Computability.computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun ds => M.outputsFun ds }⟩

/-- Polynomial-time many-one reduction from `posPartitionLanguage` to
`compartmentMenuDecisionLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_compartmentMenu :
    Computability.PolyTimeManyOneReducible Computability.encodeBinaryNatList
      encodeBinaryDwellMenuSpec Computability.posPartitionLanguage
      compartmentMenuDecisionLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨posPartitionToDecompMenu, computableInPolyTime_posPartitionToDecompMenu,
      posPartitionToDecompMenu_mem_iff⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`compartmentMenuDecisionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_compartmentMenu :
    Computability.PolyTimeManyOneReducible Computability.encodeThreeSAT
      encodeBinaryDwellMenuSpec Computability.threeSATLanguage
      compartmentMenuDecisionLanguage :=
  Computability.polyTimeManyOneReducible_threeSAT_posPartition.trans
    polyTimeManyOneReducible_posPartition_compartmentMenu

/-- **Single-compartment hardness (`thm:compartment-hardness`)**: the finite-menu decompression
decision problem `compartmentMenuDecisionLanguage` (on `expFrontierModel` with one compartment,
one zero-inert gas, zero running risk, fixed monotone ascent, and two-point dwell menus
`{0, w_j / B}`) is unconditionally $\mathrm{NP}$-hard under standard Lean axioms. -/
theorem compartmentMenuDecisionLanguage_isNPHard :
    Computability.IsNPHard encodeBinaryDwellMenuSpec compartmentMenuDecisionLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_compartmentMenu

end HardnessReduction

/-! ## Concrete Non-Vacuity and YES/NO Witness Separation -/

section Witnesses

/-- Concrete YES instance from `[5, 5, 2, 2]` (`B = 14`, `w = [10, 10, 4, 4]`, subset `{0, 2}`
gives `W_A = 14 = B`, exact `T = 2`, exact `R = 1/4`) and NO instances from `[4, 3, 3]`,
`[0, 1, 1]`, and `[5, 1]`. -/
theorem compartmentMenu_witness_separation :
    (posPartitionToDecompMenu [5, 5, 2, 2] ∈ compartmentMenuDecisionLanguage ∧
      ∃ π : MenuPlan (posPartitionToDecompMenu [5, 5, 2, 2]).toMenuInstance,
        (posPartitionToDecompMenu [5, 5, 2, 2]).toMenuInstance.planDuration π = 2 ∧
        (posPartitionToDecompMenu [5, 5, 2, 2]).toMenuInstance.planExactRisk π = 1 / 4) ∧
    posPartitionToDecompMenu [4, 3, 3] ∉ compartmentMenuDecisionLanguage ∧
    posPartitionToDecompMenu [0, 1, 1] ∉ compartmentMenuDecisionLanguage ∧
    posPartitionToDecompMenu [5, 1] ∉ compartmentMenuDecisionLanguage := by
  have h5522_mem : ([5, 5, 2, 2] : List ℕ) ∈ Computability.posPartitionLanguage :=
    Computability.partition_witness_5522.2.2.1
  have h5522_spec := (posPartitionToDecompMenu_mem_iff [5, 5, 2, 2]).mp h5522_mem
  have h5522_eq : posPartitionToDecompMenu [5, 5, 2, 2] =
      { w := [10, 10, 4, 4], B := 14, hB := by decide, D := 2, rho := 1 / 4 } := by
    rw [posPartitionToDecompMenu_def]
    have hc : 2 ≤ ([5, 5, 2, 2] : List ℕ).length ∧
        ∀ d ∈ ([5, 5, 2, 2] : List ℕ), 1 ≤ d := by
      refine ⟨by decide, fun d hd => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> decide
    split_ifs
    ext <;> simp
  let A5522 : Finset (Fin (posPartitionToDecompMenu [5, 5, 2, 2]).w.length) :=
    {⟨0, by rw [h5522_eq]; decide⟩, ⟨2, by rw [h5522_eq]; decide⟩}
  let π5522 : MenuPlan (posPartitionToDecompMenu [5, 5, 2, 2]).toMenuInstance :=
    subsetPlan (posPartitionToDecompMenu [5, 5, 2, 2]) A5522
  have hW5522 : selectedWeightSum (posPartitionToDecompMenu [5, 5, 2, 2]) A5522 = 14 := by
    simp only [selectedWeightSum_def, A5522]
    rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    simp only [Fin.getElem_fin]
    have h0 : (posPartitionToDecompMenu [5, 5, 2, 2]).w[0]'(by rw [h5522_eq]; decide) = 10 := by
      simp [h5522_eq]
    have h2 : (posPartitionToDecompMenu [5, 5, 2, 2]).w[2]'(by rw [h5522_eq]; decide) = 4 := by
      simp [h5522_eq]
    rw [h0, h2]
  have hB5522 : (posPartitionToDecompMenu [5, 5, 2, 2]).B = 14 := by rw [h5522_eq]
  have hDur5522 :
      (posPartitionToDecompMenu [5, 5, 2, 2]).toMenuInstance.planDuration π5522 = 2 := by
    rw [toMenuInstance_planDuration_eq, planSubset_subsetPlan, hW5522, hB5522]
    norm_num
  have hRisk5522 :
      (posPartitionToDecompMenu [5, 5, 2, 2]).toMenuInstance.planExactRisk π5522 = 1 / 4 := by
    rw [(toMenuInstance_planExactRisk_eq _ π5522).1, planSubset_subsetPlan, hW5522, hB5522]
    rw [show (1 : ℝ) + (14 : ℕ) / (14 : ℕ) = 2 by norm_num,
      show -(Real.log 2) * 2 = -Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num; ring,
      Real.exp_neg, Real.exp_log (by positivity)]
    norm_num
  have h433 : ([4, 3, 3] : List ℕ) ∉ Computability.posPartitionLanguage := fun h =>
    Computability.partition_witness_433.2.2.1
      ((Computability.mem_posPartitionLanguage_iff _).mp h).2.2
  have h011 : ([0, 1, 1] : List ℕ) ∉ Computability.posPartitionLanguage := by
    intro h
    have hp := ((Computability.mem_posPartitionLanguage_iff _).mp h).2.1 0 List.mem_cons_self
    omega
  have h51 : ([5, 1] : List ℕ) ∉ Computability.posPartitionLanguage := by
    intro h
    obtain ⟨mask, hlen, heq⟩ :=
      (Computability.mem_partitionLanguage_iff _).mp
        ((Computability.mem_posPartitionLanguage_iff _).mp h).2.2
    rcases mask with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · cases b0 <;> cases b1 <;> simp [Computability.maskedSum_cons] at heq
    · simp at hlen
  refine ⟨⟨h5522_spec, π5522, hDur5522, hRisk5522⟩, ?_, ?_, ?_⟩
  · exact fun h => h433 ((posPartitionToDecompMenu_mem_iff [4, 3, 3]).mpr h)
  · exact fun h => h011 ((posPartitionToDecompMenu_mem_iff [0, 1, 1]).mpr h)
  · exact fun h => h51 ((posPartitionToDecompMenu_mem_iff [5, 1]).mpr h)

end Witnesses

end Papers.arxiv_2510_17551
end
