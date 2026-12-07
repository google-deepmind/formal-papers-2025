module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550 (v3), https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2501_15550.SimpleCurveLengths

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact `D_6` Isometry Orbits of Simple Closed Geodesics

This module establishes the exact `ModularTorusIsom` (`D_6`) orbit decomposition of the set of
simple closed geodesics on the modular torus, proving orbit disjointness, existence and uniqueness
of the canonical representative `curveOfNecklace ω`, exact orbit cardinalities (`6`, `6`, and
`12`), and the explicit `4 + 2`, `2 + 4`, and `4 + 4 + 4` curve decompositions.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

public section
/-! ## 5. Exact `ModularTorusIsom` (`D_6`) Orbit Decomposition -/

/-- The `ModularTorusIsom` (`D_6`) orbit of a closed curve `c : ClosedCurve`. -/
def isomOrbit (c : ClosedCurve) : Set ClosedCurve :=
  {c' | ∃ d : ModularTorusIsom, isomActCurve d c = c'}

/-- Definitional equality for `isomOrbit`. -/
theorem isomOrbit_def (c : ClosedCurve) :
    isomOrbit c = {c' | ∃ d : ModularTorusIsom, isomActCurve d c = c'} := by
  rfl

/-- Membership characterization for `isomOrbit`. -/
@[simp]
theorem mem_isomOrbit_iff {c c' : ClosedCurve} :
    c' ∈ isomOrbit c ↔ ∃ d : ModularTorusIsom, isomActCurve d c = c' := by
  rfl

/-- Every `D_6` orbit of a closed curve is finite. -/
theorem isomOrbit_finite (c : ClosedCurve) : (isomOrbit c).Finite := by
  have h : isomOrbit c = Set.range (fun d : ModularTorusIsom ↦ isomActCurve d c) := rfl
  rw [h]
  exact Set.finite_range _

/-- Every curve in the `D_6` orbit of `c` has the same hyperbolic geodesic length as `c`. -/
theorem geodesicLength_eq_of_mem_isomOrbit {c c' : ClosedCurve} (h : c' ∈ isomOrbit c) :
    geodesicLength c' = geodesicLength c := by
  rcases mem_isomOrbit_iff.mp h with ⟨d, rfl⟩
  exact geodesicLength_isomActCurve d c

/-- Every curve in the `D_6` orbit of `curveOfNecklace ω` is a simple closed geodesic. -/
theorem isomOrbit_subset_simpleClosedGeodesic (ω : NecklaceN) :
    isomOrbit (curveOfNecklace ω) ⊆ {c | IsSimpleClosedGeodesic c} := by
  rintro c ⟨d, rfl⟩
  exact (isSimpleClosedGeodesic_isomActCurve d _).mpr (isSimpleClosedGeodesic_curveOfNecklace ω)

private lemma renAb_abs_cases (σ : GenRenaming) (p q : ℤ) :
    (renAb σ (p, q) = (p, q) ∧ σ letA = letA ∧ σ letB = letB) ∨
    (renAb σ (p, q) = (p, -q) ∧ σ letA = letA ∧ σ letB = letBInv) ∨
    (renAb σ (p, q) = (-p, q) ∧ σ letA = letAInv ∧ σ letB = letB) ∨
    (renAb σ (p, q) = (-p, -q) ∧ σ letA = letAInv ∧ σ letB = letBInv) ∨
    (renAb σ (p, q) = (q, p) ∧ σ letA = letB ∧ σ letB = letA) ∨
    (renAb σ (p, q) = (-q, p) ∧ σ letA = letB ∧ σ letB = letAInv) ∨
    (renAb σ (p, q) = (q, -p) ∧ σ letA = letBInv ∧ σ letB = letA) ∨
    (renAb σ (p, q) = (-q, -p) ∧ σ letA = letBInv ∧ σ letB = letAInv) := by
  have hA_ne_B : σ letA ≠ σ letB := fun h ↦ letA_ne_letB (σ.bijective.1 h)
  have hA_ne_BInv : σ letA ≠ letterInv (σ letB) := fun h ↦ by
    rw [← σ.map_inv] at h
    have h1 := σ.bijective.1 h
    rw [letterInv_letB] at h1
    exact letA_ne_letBInv h1
  rcases letter_cases (σ letA) with hA | hA | hA | hA <;>
  rcases letter_cases (σ letB) with hB | hB | hB | hB
  all_goals
    try exact absurd (hA.trans hB.symm) hA_ne_B
    try (exfalso; apply hA_ne_BInv; rw [hA, hB]
         simp only [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv]
         done)
  · left; exact ⟨by simp [renAb_def, hA, hB, letterAb_letA, letterAb_letB], hA, hB⟩
  · right; left; exact ⟨by simp [renAb_def, hA, hB, letterAb_letA, letterAb_letBInv], hA, hB⟩
  · right; right; left; exact ⟨by simp [renAb_def, hA, hB, letterAb_letAInv, letterAb_letB], hA, hB⟩
  · right; right; right; left
    exact ⟨by simp [renAb_def, hA, hB, letterAb_letAInv, letterAb_letBInv], hA, hB⟩
  · right; right; right; right; left
    exact ⟨by simp [renAb_def, hA, hB, letterAb_letB, letterAb_letA], hA, hB⟩
  · right; right; right; right; right; left
    exact ⟨by simp [renAb_def, hA, hB, letterAb_letB, letterAb_letAInv], hA, hB⟩
  · right; right; right; right; right; right; left
    exact ⟨by simp [renAb_def, hA, hB, letterAb_letBInv, letterAb_letA], hA, hB⟩
  · right; right; right; right; right; right; right
    exact ⟨by simp [renAb_def, hA, hB, letterAb_letBInv, letterAb_letAInv], hA, hB⟩

private lemma renAb_renId (p q : ℤ) : renAb renId (p, q) = (p, q) := by
  rw [renAb_def, renId_apply, renId_apply, letterAb_letA, letterAb_letB]
  simp

private lemma renAb_renSwapAB (p q : ℤ) : renAb renSwapAB (p, q) = (q, p) := by
  rw [renAb_def, renSwapAB_letA, renSwapAB_letB, letterAb_letB, letterAb_letA]
  simp

private lemma renAb_renFlipAll (p q : ℤ) : renAb renFlipAll (p, q) = (-p, -q) := by
  rw [renAb_def, renFlipAll_letA, renFlipAll_letB, letterAb_letAInv, letterAb_letBInv]
  simp

private lemma renAb_renFlipAll_swapAB (p q : ℤ) :
    renAb (renComp renFlipAll renSwapAB) (p, q) = (-q, -p) := by
  rw [renAb_def, renComp_apply, renComp_apply, renSwapAB_letA, renSwapAB_letB,
    renFlipAll_letB, renFlipAll_letA, letterAb_letBInv, letterAb_letAInv]
  simp

private lemma renAb_renFlipB (p q : ℤ) : renAb renFlipB (p, q) = (p, -q) := by
  rw [renAb_def, renFlipB_letA, renFlipB_letB, letterAb_letA, letterAb_letBInv]
  simp

private lemma renAb_renSwapAB_flipB (p q : ℤ) :
    renAb (renComp renSwapAB renFlipB) (p, q) = (-q, p) := by
  rw [renAb_def, renComp_apply, renComp_apply, renFlipB_letA, renFlipB_letB,
    renSwapAB_letA, renSwapAB_letBInv, letterAb_letB, letterAb_letAInv]
  simp

private lemma renAb_renFlipAll_flipB (p q : ℤ) :
    renAb (renComp renFlipAll renFlipB) (p, q) = (-p, q) := by
  rw [renAb_def, renComp_apply, renComp_apply, renFlipB_letA, renFlipB_letB,
    renFlipAll_letA, renFlipAll_letBInv, letterAb_letAInv, letterAb_letB]
  simp

private lemma renAb_renFlipAll_swapAB_flipB (p q : ℤ) :
    renAb (renComp renFlipAll (renComp renSwapAB renFlipB)) (p, q) = (q, -p) := by
  rw [renAb_def, renComp_apply, renComp_apply, renComp_apply, renComp_apply,
    renFlipB_letA, renFlipB_letB, renSwapAB_letA, renSwapAB_letBInv,
    renFlipAll_letB, renFlipAll_letAInv, letterAb_letBInv, letterAb_letA]
  simp

private def d6Vec : ModularTorusIsom → ℤ × ℤ → ℤ × ℤ
  | .r 0, (p, q)  => (p, q)
  | .r 1, (p, q)  => (q, q - p)
  | .r 2, (p, q)  => (q - p, -p)
  | .r 3, (p, q)  => (-p, -q)
  | .r 4, (p, q)  => (-q, p - q)
  | .r 5, (p, q)  => (p - q, p)
  | .sr 0, (p, q) => (q, p)
  | .sr 1, (p, q) => (q - p, q)
  | .sr 2, (p, q) => (-p, q - p)
  | .sr 3, (p, q) => (-q, -p)
  | .sr 4, (p, q) => (p - q, -q)
  | .sr 5, (p, q) => (p, p - q)

private lemma zmod6_cases (i : ZMod 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  match i with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; left; rfl
  | ⟨3, _⟩ => right; right; right; left; rfl
  | ⟨4, _⟩ => right; right; right; right; left; rfl
  | ⟨5, _⟩ => right; right; right; right; right; rfl

private lemma curveAb_isomActCurve (d : ModularTorusIsom) (c : ClosedCurve) :
    curveAb (isomActCurve d c) = d6Vec d (curveAb c) := by
  have hr : ∀ i : ZMod 6, curveAb (isomActCurve (.r i) c) = d6Vec (.r i) (curveAb c) := by
    intro i
    rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · change curveAb (isomActCurve 1 c) = _
      rw [isomActCurve_one]; rcases curveAb c with ⟨p, q⟩; rfl
    · rw [curveAb_isomActCurve_r_one]; rcases curveAb c with ⟨p, q⟩; rfl
    · have h : (.r 2 : ModularTorusIsom) = .r 1 * .r 1 := by decide
      rw [h, isomActCurve_mul, curveAb_isomActCurve_r_one, curveAb_isomActCurve_r_one]
      rcases curveAb c with ⟨p, q⟩
      change _ = (q - p, -p)
      exact Prod.ext (by ring) (by ring)
    · have h : (.r 3 : ModularTorusIsom) = .r 1 * (.r 1 * .r 1) := by decide
      rw [h, isomActCurve_mul, isomActCurve_mul, curveAb_isomActCurve_r_one,
        curveAb_isomActCurve_r_one, curveAb_isomActCurve_r_one]
      rcases curveAb c with ⟨p, q⟩
      change _ = (-p, -q)
      exact Prod.ext (by ring) (by ring)
    · have h : (.r 4 : ModularTorusIsom) = .r 1 * (.r 1 * (.r 1 * .r 1)) := by decide
      rw [h, isomActCurve_mul, isomActCurve_mul, isomActCurve_mul,
        curveAb_isomActCurve_r_one, curveAb_isomActCurve_r_one,
        curveAb_isomActCurve_r_one, curveAb_isomActCurve_r_one]
      rcases curveAb c with ⟨p, q⟩
      change _ = (-q, p - q)
      exact Prod.ext (by ring) (by ring)
    · have h : (.r 5 : ModularTorusIsom) = .r 1 * (.r 1 * (.r 1 * (.r 1 * .r 1))) := by decide
      rw [h, isomActCurve_mul, isomActCurve_mul, isomActCurve_mul, isomActCurve_mul,
        curveAb_isomActCurve_r_one, curveAb_isomActCurve_r_one, curveAb_isomActCurve_r_one,
        curveAb_isomActCurve_r_one, curveAb_isomActCurve_r_one]
      rcases curveAb c with ⟨p, q⟩
      change _ = (p - q, p)
      exact Prod.ext (by ring) (by ring)
  cases d with
  | r i => exact hr i
  | sr i =>
    have hsr : (.sr i : ModularTorusIsom) = .sr 0 * .r i := by simp
    rw [hsr, isomActCurve_mul, curveAb_isomActCurve_sr_zero, hr i]
    rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases curveAb c with ⟨p, q⟩ <;> rfl

private lemma curveAb_curveOfNecklace_zero :
    curveAb (curveOfNecklace ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩) = (1, 0) := by
  rw [curveOfNecklace_zero, curveAb_curveOfWord_eq_sum]; simp [letterAb_letA]

private lemma curveAb_curveOfNecklace_one :
    curveAb (curveOfNecklace ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩) = (1, -1) := by
  rw [curveOfNecklace_one, curveAb_curveOfWord_eq_sum]
  simp [letterAb_letA, letterAb_letBInv]

private lemma curveAb_curveOfNecklace_prime {ω : Cycle ℤ} (hω : ω ∈ NecklaceNPrime) :
    curveAb (curveOfNecklace ⟨ω, necklaceNPrime_subset_necklaceN hω⟩) =
      (((necklaceNPrimeEquivFareyOpen ⟨ω, hω⟩ : ℕ × ℕ).1 : ℤ),
       -(((necklaceNPrimeEquivFareyOpen ⟨ω, hω⟩ : ℕ × ℕ).2 : ℤ))) := by
  obtain ⟨ns, hns⟩ := exists_nat_list_of_mem_necklaceN (necklaceNPrime_subset_necklaceN hω)
  have hnp : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime := hns.symm ▸ hω
  have hfq := fareyOpen_of_pos_necklaceNPrime hnp
  have heq : (necklaceNPrimeEquivFareyOpen ⟨ω, hω⟩ : ℕ × ℕ) = (ns.length, ns.sum) := by
    have hsub : (⟨ω, hω⟩ : NecklaceNPrime) =
        ⟨((ns.map Int.ofNat : List ℤ) : Cycle ℤ), hnp⟩ := Subtype.ext hns.symm
    rw [hsub, hfq]
  rw [heq, curveOfNecklace_def]
  dsimp only
  rw [← hns, posCurve_ofList_nat, curveAb_curveOfWord_map, curveAb_posSmallVarWord, renAb_renFlipB]

private def vecMinMax (v : ℤ × ℤ) : ℤ × ℤ :=
  (min (min |v.1| |v.2|) |v.2 - v.1|, max (max |v.1| |v.2|) |v.2 - v.1|)

private lemma vecMinMax_d6Vec (d : ModularTorusIsom) (v : ℤ × ℤ) :
    vecMinMax (d6Vec d v) = vecMinMax v := by
  rcases v with ⟨p, q⟩
  have h_sub : |p - q| = |q - p| := abs_sub_comm p q
  cases d with
  | r i =>
    rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · simp only [d6Vec, vecMinMax, show q - p - q = -p by ring, abs_neg, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩
    · simp only [d6Vec, vecMinMax, show -p - (q - p) = -q by ring, abs_neg, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩
    · simp only [d6Vec, vecMinMax, show -q - -p = p - q by ring, abs_neg, h_sub]
    · simp only [d6Vec, vecMinMax, show p - q - -q = p by ring, abs_neg, h_sub, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩
    · simp only [d6Vec, vecMinMax, show p - (p - q) = q by ring, h_sub, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩
  | sr i =>
    rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [d6Vec, vecMinMax, h_sub, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩
    · simp only [d6Vec, vecMinMax, show q - (q - p) = p by ring, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩
    · simp only [d6Vec, vecMinMax, show q - p - -p = q by ring, abs_neg, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩
    · simp only [d6Vec, vecMinMax, show -p - -q = q - p by ring, abs_neg, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩
    · simp only [d6Vec, vecMinMax, show -q - (p - q) = -p by ring, abs_neg, h_sub, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩
    · simp only [d6Vec, vecMinMax, show p - q - p = -q by ring, abs_neg, h_sub, Prod.mk.injEq]
      exact ⟨by ac_rfl, by ac_rfl⟩

private lemma fareyUnit_eq_vecMinMax (ω : NecklaceN) :
    let mm := vecMinMax (curveAb (curveOfNecklace ω))
    ((necklaceNEquivFareyUnit ω : ℕ × ℕ).1 : ℤ) = mm.1 ∧
    ((necklaceNEquivFareyUnit ω : ℕ × ℕ).2 : ℤ) = mm.2 - mm.1 := by
  by_cases h0 : ω.1 = (([0] : List ℤ) : Cycle ℤ)
  · have hω : ω = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext h0
    subst hω
    rw [necklaceNEquivFareyUnit_zero, curveAb_curveOfNecklace_zero]
    simp [vecMinMax]
  · by_cases h1 : ω.1 = (([1] : List ℤ) : Cycle ℤ)
    · have hω : ω = ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ := Subtype.ext h1
      subst hω
      rw [necklaceNEquivFareyUnit_one, curveAb_curveOfNecklace_one]
      simp [vecMinMax]
    · have hnp : ω.1 ∈ NecklaceNPrime := mem_necklaceNPrime_iff.mpr ⟨ω.2, h0, h1⟩
      have hfq_eq : (necklaceNEquivFareyUnit ω : ℕ × ℕ) =
          (necklaceNPrimeEquivFareyOpen ⟨ω.1, hnp⟩ : ℕ × ℕ) := by
        set pq := necklaceNPrimeEquivFareyOpen ⟨ω.1, hnp⟩
        have hsymm : (necklaceNPrimeEquivFareyOpen.symm pq : Cycle ℤ) = ω.1 :=
          congrArg Subtype.val (necklaceNPrimeEquivFareyOpen.symm_apply_apply _)
        have hpos : pq.1.1 ≠ 0 := (mem_fareyOpen_iff.mp pq.2).1.ne'
        have hu : (necklaceNEquivFareyUnit.symm ⟨pq.1, fareyOpen_subset_fareyUnit pq.2⟩ :
            Cycle ℤ) = ω.1 := by
          rw [necklaceNEquivFareyUnit_symm_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hpos),
            ← necklaceNPrimeEquivFareyOpen_symm_apply, hsymm]
        have heq' : necklaceNEquivFareyUnit.symm ⟨pq.1, fareyOpen_subset_fareyUnit pq.2⟩ = ω :=
          Subtype.ext hu
        have := congrArg (fun x ↦ (necklaceNEquivFareyUnit x : ℕ × ℕ)) heq'.symm
        simpa using this
      have hpq := mem_fareyOpen_iff.mp (necklaceNPrimeEquivFareyOpen ⟨ω.1, hnp⟩).2
      rw [hfq_eq, curveAb_curveOfNecklace_prime hnp]
      set a : ℕ := (necklaceNPrimeEquivFareyOpen ⟨ω.1, hnp⟩ : ℕ × ℕ).1
      set b : ℕ := (necklaceNPrimeEquivFareyOpen ⟨ω.1, hnp⟩ : ℕ × ℕ).2
      have ha : |(a : ℤ)| = (a : ℤ) := abs_of_nonneg (Nat.cast_nonneg a)
      have hb : |-(b : ℤ)| = (b : ℤ) := by rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg b)
      have hab : |-(b : ℤ) - (a : ℤ)| = (b : ℤ) + (a : ℤ) := by
        rw [show -(b : ℤ) - (a : ℤ) = -((b : ℤ) + (a : ℤ)) by ring, abs_neg]
        exact abs_of_nonneg (by positivity)
      simp only [vecMinMax, ha, hb, hab]
      constructor <;> omega

/-- Distinct necklaces in `NecklaceN` generate disjoint `D_6` orbits of simple closed geodesics. -/
theorem isomOrbit_disjoint {ω₁ ω₂ : NecklaceN} (hne : ω₁ ≠ ω₂) :
    Disjoint (isomOrbit (curveOfNecklace ω₁)) (isomOrbit (curveOfNecklace ω₂)) := by
  rw [Set.disjoint_left]
  rintro c ⟨d₁, rfl⟩ ⟨d₂, h2⟩
  apply hne
  have h1 := fareyUnit_eq_vecMinMax ω₁
  have h2' := fareyUnit_eq_vecMinMax ω₂
  have hmm : vecMinMax (curveAb (curveOfNecklace ω₁)) =
      vecMinMax (curveAb (curveOfNecklace ω₂)) := by
    calc vecMinMax (curveAb (curveOfNecklace ω₁))
        = vecMinMax (d6Vec d₁ (curveAb (curveOfNecklace ω₁))) := (vecMinMax_d6Vec d₁ _).symm
      _ = vecMinMax (curveAb (isomActCurve d₁ (curveOfNecklace ω₁))) := by
            rw [curveAb_isomActCurve]
      _ = vecMinMax (curveAb (isomActCurve d₂ (curveOfNecklace ω₂))) := by rw [h2]
      _ = vecMinMax (d6Vec d₂ (curveAb (curveOfNecklace ω₂))) := by rw [curveAb_isomActCurve]
      _ = vecMinMax (curveAb (curveOfNecklace ω₂)) := vecMinMax_d6Vec d₂ _
  apply necklaceNEquivFareyUnit.injective
  apply Subtype.ext
  apply Prod.ext
  · exact Nat.cast_injective (R := ℤ) (by rw [h1.1, h2'.1, hmm])
  · exact Nat.cast_injective (R := ℤ) (by rw [h1.2, h2'.2, hmm])

private lemma exists_d6Vec_curveOfNecklace_of_isSimpleClosedGeodesic {c : ClosedCurve}
    (hc : IsSimpleClosedGeodesic c) :
    ∃ (ω : NecklaceN) (d : ModularTorusIsom),
      d6Vec d (curveAb (curveOfNecklace ω)) = curveAb c := by
  rcases simpleClosedGeodesic_cases hc with ⟨x, rfl⟩ | ⟨σ, rfl⟩ | ⟨ns, σ, hnp, rfl⟩
  · -- Type 1
    refine ⟨⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩, ?_⟩
    rw [curveAb_curveOfNecklace_zero, curveAb_curveOfWord_eq_sum]
    rcases letter_cases x with rfl | rfl | rfl | rfl
    · exact ⟨.r 0, by simp [d6Vec, letterAb_letA]⟩
    · exact ⟨.r 3, by simp [d6Vec, letterAb_letAInv]⟩
    · exact ⟨.r 4, by simp [d6Vec, letterAb_letB]⟩
    · exact ⟨.r 1, by simp [d6Vec, letterAb_letBInv]⟩
  · -- Exceptional [1]
    rw [curveAb_curveOfWord_map, curveAb_curveOfWord_eq_sum]
    have hsum : ([letA, letB].map letterAb).sum = (1, 1) := by
      simp [letterAb_letA, letterAb_letB]
    rw [hsum]
    rcases renAb_abs_cases σ 1 1 with ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ |
      ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ <;> rw [e]
    · exact ⟨⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩, .r 5, by
        rw [curveAb_curveOfNecklace_zero]; rfl⟩
    · exact ⟨⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩, .r 0, by
        rw [curveAb_curveOfNecklace_one]; rfl⟩
    · exact ⟨⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩, .r 3, by
        rw [curveAb_curveOfNecklace_one]; rfl⟩
    · exact ⟨⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩, .r 2, by
        rw [curveAb_curveOfNecklace_zero]; rfl⟩
    · exact ⟨⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩, .r 5, by
        rw [curveAb_curveOfNecklace_zero]; rfl⟩
    · exact ⟨⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩, .r 3, by
        rw [curveAb_curveOfNecklace_one]; rfl⟩
    · exact ⟨⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩, .r 0, by
        rw [curveAb_curveOfNecklace_one]; rfl⟩
    · exact ⟨⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩, .r 2, by
        rw [curveAb_curveOfNecklace_zero]; rfl⟩
  · -- Prime necklace
    set k := ns.length
    set S := ns.sum
    have hfq := fareyOpen_of_pos_necklaceNPrime hnp
    have hpq := mem_fareyOpen_iff.mp
      (necklaceNPrimeEquivFareyOpen ⟨((ns.map Int.ofNat : List ℤ) : Cycle ℤ), hnp⟩).2
    rw [hfq] at hpq
    dsimp only at hpq
    rw [curveAb_curveOfWord_map, curveAb_posSmallVarWord]
    have hsame : ∀ v : ℤ × ℤ,
        v = ((k : ℤ), (S : ℤ)) ∨ v = ((S : ℤ), (k : ℤ)) ∨
        v = (-(k : ℤ), -(S : ℤ)) ∨ v = (-(S : ℤ), -(k : ℤ)) →
        ∃ (ω : NecklaceN) (d : ModularTorusIsom),
          d6Vec d (curveAb (curveOfNecklace ω)) = v := by
      intro v hv
      by_cases hlt : k < S - k
      · have hfo : (k, S - k) ∈ FareyOpen := by
          rw [mem_fareyOpen_iff]
          refine ⟨hpq.1, hlt, ?_⟩
          have hcop : Nat.Coprime k ((S - k) + k) := by
            rw [Nat.sub_add_cancel (le_of_lt hpq.2.1)]
            exact hpq.2.2
          exact (Nat.coprime_add_self_right.mp hcop)
        set ω' := necklaceNPrimeEquivFareyOpen.symm ⟨(k, S - k), hfo⟩
        have hab' : curveAb (curveOfNecklace ⟨ω'.1, necklaceNPrime_subset_necklaceN ω'.2⟩) =
            ((k : ℤ), -((S - k : ℕ) : ℤ)) := by
          rw [curveAb_curveOfNecklace_prime ω'.2]
          have heq : (necklaceNPrimeEquivFareyOpen ⟨ω'.1, ω'.2⟩ : ℕ × ℕ) = (k, S - k) := by
            change (necklaceNPrimeEquivFareyOpen ω' : ℕ × ℕ) = (k, S - k)
            simp only [ω', Equiv.apply_symm_apply]
          rw [heq]
        have hcast : ((S - k : ℕ) : ℤ) = (S : ℤ) - (k : ℤ) := Nat.cast_sub (le_of_lt hpq.2.1)
        rw [hcast] at hab'
        refine ⟨⟨ω'.1, necklaceNPrime_subset_necklaceN ω'.2⟩, ?_⟩
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨.sr 5, by rw [hab']; ext <;> simp [d6Vec]⟩
        · exact ⟨.r 5, by rw [hab']; ext <;> simp [d6Vec]⟩
        · exact ⟨.sr 2, by rw [hab']; ext <;> simp [d6Vec]⟩
        · exact ⟨.r 2, by rw [hab']; ext <;> simp [d6Vec]⟩
      · by_cases hgt : S - k < k
        · have hfo : (S - k, k) ∈ FareyOpen := by
            rw [mem_fareyOpen_iff]
            refine ⟨by omega, hgt, ?_⟩
            have hcop : Nat.Coprime ((S - k) + k) k := by
              rw [Nat.sub_add_cancel (le_of_lt hpq.2.1)]
              exact hpq.2.2.symm
            exact Nat.coprime_add_self_left.mp hcop
          set ω' := necklaceNPrimeEquivFareyOpen.symm ⟨(S - k, k), hfo⟩
          have hab' : curveAb (curveOfNecklace ⟨ω'.1, necklaceNPrime_subset_necklaceN ω'.2⟩) =
              (((S - k : ℕ) : ℤ), -(k : ℤ)) := by
            rw [curveAb_curveOfNecklace_prime ω'.2]
            have heq : (necklaceNPrimeEquivFareyOpen ⟨ω'.1, ω'.2⟩ : ℕ × ℕ) = (S - k, k) := by
              change (necklaceNPrimeEquivFareyOpen ω' : ℕ × ℕ) = (S - k, k)
              simp only [ω', Equiv.apply_symm_apply]
            rw [heq]
          have hcast : ((S - k : ℕ) : ℤ) = (S : ℤ) - (k : ℤ) := Nat.cast_sub (le_of_lt hpq.2.1)
          rw [hcast] at hab'
          refine ⟨⟨ω'.1, necklaceNPrime_subset_necklaceN ω'.2⟩, ?_⟩
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨.r 4, by rw [hab']; ext <;> simp [d6Vec]⟩
          · exact ⟨.sr 4, by rw [hab']; ext <;> simp [d6Vec]⟩
          · exact ⟨.r 1, by rw [hab']; ext <;> simp [d6Vec]; ring⟩
          · exact ⟨.sr 1, by rw [hab']; ext <;> simp [d6Vec]; ring⟩
        · have heqk : S = 2 * k := by omega
          have hk1 : k = 1 := by
            have hdvd : k ∣ S := ⟨2, by omega⟩
            have := Nat.dvd_gcd dvd_rfl hdvd
            rw [hpq.2.2.gcd_eq_one] at this
            exact Nat.eq_one_of_dvd_one this
          have hS2 : S = 2 := by omega
          refine ⟨⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩, ?_⟩
          rw [curveAb_curveOfNecklace_one]
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨.r 4, by rw [hk1, hS2]; rfl⟩
          · exact ⟨.r 5, by rw [hk1, hS2]; rfl⟩
          · exact ⟨.r 1, by rw [hk1, hS2]; rfl⟩
          · exact ⟨.r 2, by rw [hk1, hS2]; rfl⟩
    have hab_self :
        curveAb (curveOfNecklace ⟨((ns.map Int.ofNat : List ℤ) : Cycle ℤ),
          necklaceNPrime_subset_necklaceN hnp⟩) = ((k : ℤ), -(S : ℤ)) := by
      rw [curveAb_curveOfNecklace_prime hnp, hfq]
    rcases renAb_abs_cases σ k S with ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ |
      ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ <;> rw [e]
    · exact hsame _ (Or.inl rfl)
    · exact ⟨⟨_, necklaceNPrime_subset_necklaceN hnp⟩, .r 0, by rw [hab_self]; rfl⟩
    · exact ⟨⟨_, necklaceNPrime_subset_necklaceN hnp⟩, .r 3, by
        rw [hab_self]; ext <;> simp [d6Vec]⟩
    · exact hsame _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact hsame _ (Or.inr (Or.inl rfl))
    · exact ⟨⟨_, necklaceNPrime_subset_necklaceN hnp⟩, .sr 0, by rw [hab_self]; rfl⟩
    · exact ⟨⟨_, necklaceNPrime_subset_necklaceN hnp⟩, .sr 3, by
        rw [hab_self]; ext <;> simp [d6Vec]⟩
    · exact hsame _ (Or.inr (Or.inr (Or.inr rfl)))

/-- Every simple closed geodesic lies in the `D_6` orbit of `curveOfNecklace ω` for a unique
necklace `ω : NecklaceN`. -/
theorem existsUnique_necklaceN_mem_isomOrbit {c : ClosedCurve} (hc : IsSimpleClosedGeodesic c) :
    ∃! ω : NecklaceN, c ∈ isomOrbit (curveOfNecklace ω) := by
  obtain ⟨ω, d, hd⟩ := exists_d6Vec_curveOfNecklace_of_isSimpleClosedGeodesic hc
  refine ⟨ω, ⟨d, ?_⟩, ?_⟩
  · apply curveAb_injOn_simpleClosedGeodesic
    · exact (isSimpleClosedGeodesic_isomActCurve d _).mpr (isSimpleClosedGeodesic_curveOfNecklace ω)
    · exact hc
    · rw [curveAb_isomActCurve, hd]
  · intro ω' hmem
    by_contra hne
    exact Set.disjoint_left.mp (isomOrbit_disjoint hne) hmem ⟨d, by
      apply curveAb_injOn_simpleClosedGeodesic
      · exact (isSimpleClosedGeodesic_isomActCurve d _).mpr
          (isSimpleClosedGeodesic_curveOfNecklace ω)
      · exact hc
      · rw [curveAb_isomActCurve, hd]⟩

private lemma ncard_isomOrbit_eq_ncard_range_d6Vec (ω : NecklaceN) :
    (isomOrbit (curveOfNecklace ω)).ncard =
      (Set.range (fun d : ModularTorusIsom ↦ d6Vec d (curveAb (curveOfNecklace ω)))).ncard := by
  have himg : curveAb '' isomOrbit (curveOfNecklace ω) =
      Set.range (fun d : ModularTorusIsom ↦ d6Vec d (curveAb (curveOfNecklace ω))) := by
    ext v
    simp only [Set.mem_image, mem_isomOrbit_iff, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d, (curveAb_isomActCurve d _).symm⟩
    · rintro ⟨d, rfl⟩; exact ⟨isomActCurve d (curveOfNecklace ω), ⟨d, rfl⟩,
      curveAb_isomActCurve d _⟩
  rw [← himg]
  exact ((curveAb_injOn_simpleClosedGeodesic.mono
    (isomOrbit_subset_simpleClosedGeodesic ω)).ncard_image).symm

/-- The `D_6` orbit of `curveOfNecklace [0]` has cardinality `6`. -/
theorem ncard_isomOrbit_zero :
    (isomOrbit (curveOfNecklace ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩)).ncard = 6 := by
  rw [ncard_isomOrbit_eq_ncard_range_d6Vec, curveAb_curveOfNecklace_zero]
  have hset : Set.range (fun d : ModularTorusIsom ↦ d6Vec d (1, 0)) =
      ({(1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) := by
    ext v
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp [d6Vec]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.r 0, rfl⟩
      · exact ⟨.r 1, rfl⟩
      · exact ⟨.r 2, rfl⟩
      · exact ⟨.r 3, rfl⟩
      · exact ⟨.r 4, rfl⟩
      · exact ⟨.r 5, rfl⟩
  rw [hset, Set.ncard_coe_finset]
  decide

/-- The `D_6` orbit of `curveOfNecklace [1]` has cardinality `6`. -/
theorem ncard_isomOrbit_one :
    (isomOrbit (curveOfNecklace ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩)).ncard = 6 := by
  rw [ncard_isomOrbit_eq_ncard_range_d6Vec, curveAb_curveOfNecklace_one]
  have hset : Set.range (fun d : ModularTorusIsom ↦ d6Vec d (1, -1)) =
      ({(1, -1), (-1, -2), (-2, -1), (-1, 1), (1, 2), (2, 1)} : Finset (ℤ × ℤ)) := by
    ext v
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp [d6Vec]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.r 0, rfl⟩
      · exact ⟨.r 1, rfl⟩
      · exact ⟨.r 2, rfl⟩
      · exact ⟨.r 3, rfl⟩
      · exact ⟨.r 4, rfl⟩
      · exact ⟨.r 5, rfl⟩
  rw [hset, Set.ncard_coe_finset]
  decide

/-- For every `ω ∈ NecklaceNPrime`, the `D_6` orbit of `curveOfNecklace ω` has cardinality `12`. -/
theorem ncard_isomOrbit_of_mem_necklaceNPrime {ω : Cycle ℤ} (hω : ω ∈ NecklaceNPrime) :
    (isomOrbit (curveOfNecklace ⟨ω, necklaceNPrime_subset_necklaceN hω⟩)).ncard = 12 := by
  rw [ncard_isomOrbit_eq_ncard_range_d6Vec, curveAb_curveOfNecklace_prime hω]
  have hpq := mem_fareyOpen_iff.mp (necklaceNPrimeEquivFareyOpen ⟨ω, hω⟩).2
  set k : ℕ := (necklaceNPrimeEquivFareyOpen ⟨ω, hω⟩ : ℕ × ℕ).1
  set S : ℕ := (necklaceNPrimeEquivFareyOpen ⟨ω, hω⟩ : ℕ × ℕ).2
  have hinj : Function.Injective (fun d : ModularTorusIsom ↦ d6Vec d ((k : ℤ), -(S : ℤ))) := by
    intro d₁ d₂ h
    fin_cases d₁ <;> fin_cases d₂ <;> first | rfl | (simp [d6Vec] at h; omega)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, card_modularTorusIsom]

/-- The 4 mixed-sign curves (`ab^{-nᵢ}, ba^{-nᵢ}, a⁻¹b^{nᵢ}, b⁻¹a^{nᵢ}`) associated to a
necklace `ω : Cycle ℤ`. -/
noncomputable def mixedSignCurves (ω : Cycle ℤ) : Set ClosedCurve :=
  {posCurve renFlipB ω,
   posCurve (renComp renSwapAB renFlipB) ω,
   posCurve (renComp renFlipAll renFlipB) ω,
   posCurve (renComp renFlipAll (renComp renSwapAB renFlipB)) ω}

/-- Definitional equality for `mixedSignCurves`. -/
theorem mixedSignCurves_def (ω : Cycle ℤ) :
    mixedSignCurves ω =
      {posCurve renFlipB ω,
       posCurve (renComp renSwapAB renFlipB) ω,
       posCurve (renComp renFlipAll renFlipB) ω,
       posCurve (renComp renFlipAll (renComp renSwapAB renFlipB)) ω} := by
  rfl

/-- The 4 same-sign curves (`ab^{nᵢ}, ba^{nᵢ}, a⁻¹b^{-nᵢ}, b⁻¹a^{-nᵢ}`) associated to a
necklace `ω : Cycle ℤ`. -/
noncomputable def sameSignCurves (ω : Cycle ℤ) : Set ClosedCurve :=
  {posCurve renId ω,
   posCurve renSwapAB ω,
   posCurve renFlipAll ω,
   posCurve (renComp renFlipAll renSwapAB) ω}

/-- Definitional equality for `sameSignCurves`. -/
theorem sameSignCurves_def (ω : Cycle ℤ) :
    sameSignCurves ω =
      {posCurve renId ω,
       posCurve renSwapAB ω,
       posCurve renFlipAll ω,
       posCurve (renComp renFlipAll renSwapAB) ω} := by
  rfl

private lemma eq_of_curveAb_image_eq {A B : Set ClosedCurve}
    (hA : A ⊆ {c | IsSimpleClosedGeodesic c}) (hB : B ⊆ {c | IsSimpleClosedGeodesic c})
    (himg : curveAb '' A = curveAb '' B) : A = B := by
  ext c
  constructor
  · intro hc
    have hmem : curveAb c ∈ curveAb '' B := himg ▸ Set.mem_image_of_mem curveAb hc
    rcases hmem with ⟨c', hc', heq⟩
    rwa [curveAb_injOn_simpleClosedGeodesic (hB hc') (hA hc) heq] at hc'
  · intro hc
    have hmem : curveAb c ∈ curveAb '' A := himg.symm ▸ Set.mem_image_of_mem curveAb hc
    rcases hmem with ⟨c', hc', heq⟩
    rwa [curveAb_injOn_simpleClosedGeodesic (hA hc') (hB hc) heq] at hc'

/-- Exact `4 + 2 = 6` decomposition of the `D_6` orbit of `curveOfNecklace [0]` into the four
Type-1 curves (`a, a⁻¹, b, b⁻¹`) and two `[1]` curves (`ab, a⁻¹b⁻¹`). -/
theorem isomOrbit_zero_eq :
    isomOrbit (curveOfNecklace ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩) =
      {curveOfWord [letA], curveOfWord [letAInv], curveOfWord [letB], curveOfWord [letBInv]} ∪
      {curveOfWord [letA, letB], curveOfWord [letAInv, letBInv]} := by
  apply eq_of_curveAb_image_eq (isomOrbit_subset_simpleClosedGeodesic _)
  · rintro c (h | h)
    · rcases h with rfl | rfl | rfl | rfl <;> exact isSimpleClosedGeodesic_type1 _
    · rcases h with rfl | rfl
      · have h1 := isSimpleClosedGeodesic_posCurve one_mem_necklaceN
          (by intro h; have := Cycle.coe_eq_coe.mp h; simp [List.IsRotated] at this)
          renId
        have h1' : posCurve renId (([1] : List ℤ) : Cycle ℤ) =
            curveOfWord [letA, letB] := by
          have hnat : (([1] : List ℤ) : Cycle ℤ) =
              ((([1] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) := rfl
          rw [hnat, posCurve_ofList_nat]
          simp [posSmallVarWord_def]
        exact h1' ▸ h1
      · have h1 := isSimpleClosedGeodesic_posCurve one_mem_necklaceN
          (by intro h; have := Cycle.coe_eq_coe.mp h; simp [List.IsRotated] at this)
          renFlipAll
        have h1' : posCurve renFlipAll (([1] : List ℤ) : Cycle ℤ) =
            curveOfWord [letAInv, letBInv] := by
          have hnat : (([1] : List ℤ) : Cycle ℤ) =
              ((([1] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) := rfl
          rw [hnat, posCurve_ofList_nat]
          simp [posSmallVarWord_def, letterInv_letA, letterInv_letB]
        exact h1' ▸ h1
  · ext v
    simp only [Set.mem_image, mem_isomOrbit_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      rw [curveAb_isomActCurve, curveAb_curveOfNecklace_zero]
      fin_cases d
      · exact ⟨curveOfWord [letA], Or.inl (Or.inl rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letA]⟩
      · exact ⟨curveOfWord [letBInv], Or.inl (Or.inr (Or.inr (Or.inr rfl))), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letBInv]⟩
      · exact ⟨curveOfWord [letAInv, letBInv], Or.inr (Or.inr rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letAInv, letterAb_letBInv]⟩
      · exact ⟨curveOfWord [letAInv], Or.inl (Or.inr (Or.inl rfl)), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letAInv]⟩
      · exact ⟨curveOfWord [letB], Or.inl (Or.inr (Or.inr (Or.inl rfl))), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letB]⟩
      · exact ⟨curveOfWord [letA, letB], Or.inr (Or.inl rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letA, letterAb_letB]⟩
      · exact ⟨curveOfWord [letB], Or.inl (Or.inr (Or.inr (Or.inl rfl))), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letB]⟩
      · exact ⟨curveOfWord [letAInv], Or.inl (Or.inr (Or.inl rfl)), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letAInv]⟩
      · exact ⟨curveOfWord [letAInv, letBInv], Or.inr (Or.inr rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letAInv, letterAb_letBInv]⟩
      · exact ⟨curveOfWord [letBInv], Or.inl (Or.inr (Or.inr (Or.inr rfl))), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letBInv]⟩
      · exact ⟨curveOfWord [letA], Or.inl (Or.inl rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letA]⟩
      · exact ⟨curveOfWord [letA, letB], Or.inr (Or.inl rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letA, letterAb_letB]⟩
    · rintro ⟨c, hc, rfl⟩
      rcases hc with (rfl | rfl | rfl | rfl) | (rfl | rfl)
      · exact ⟨_, ⟨.r 0, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_zero, curveAb_curveOfWord_eq_sum]
          simp [d6Vec, letterAb_letA]⟩
      · exact ⟨_, ⟨.r 3, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_zero, curveAb_curveOfWord_eq_sum]
          simp [d6Vec, letterAb_letAInv]⟩
      · exact ⟨_, ⟨.r 4, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_zero, curveAb_curveOfWord_eq_sum]
          simp [d6Vec, letterAb_letB]⟩
      · exact ⟨_, ⟨.r 1, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_zero, curveAb_curveOfWord_eq_sum]
          simp [d6Vec, letterAb_letBInv]⟩
      · exact ⟨_, ⟨.r 5, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_zero, curveAb_curveOfWord_eq_sum]
          simp [d6Vec, letterAb_letA, letterAb_letB]⟩
      · exact ⟨_, ⟨.r 2, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_zero, curveAb_curveOfWord_eq_sum]
          simp [d6Vec, letterAb_letAInv, letterAb_letBInv]⟩

/-- Exact `2 + 4 = 6` decomposition of the `D_6` orbit of `curveOfNecklace [1]` into the two
mixed-sign `[1]` curves (`ab⁻¹, a⁻¹b`) and the four same-sign `[2]` curves. -/
theorem isomOrbit_one_eq :
    isomOrbit (curveOfNecklace ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩) =
      {curveOfWord [letA, letBInv], curveOfWord [letAInv, letB]} ∪
      sameSignCurves (([2] : List ℤ) : Cycle ℤ) := by
  have h2mem : (([2] : List ℤ) : Cycle ℤ) ∈ NecklaceN :=
    necklaceNPrime_subset_necklaceN two_mem_necklaceNPrime
  have h2ne0 : (([2] : List ℤ) : Cycle ℤ) ≠ (([0] : List ℤ) : Cycle ℤ) :=
    (mem_necklaceNPrime_iff.mp two_mem_necklaceNPrime).2.1
  have h2nat : (([2] : List ℤ) : Cycle ℤ) =
      ((([2] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) := rfl
  have h1ne0 : (([1] : List ℤ) : Cycle ℤ) ≠ (([0] : List ℤ) : Cycle ℤ) := by
    intro h; have := Cycle.coe_eq_coe.mp h; simp [List.IsRotated] at this
  have h1nat : (([1] : List ℤ) : Cycle ℤ) =
      ((([1] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) := rfl
  apply eq_of_curveAb_image_eq (isomOrbit_subset_simpleClosedGeodesic _)
  · rintro c (h | h)
    · rcases h with rfl | rfl
      · have hsc := isSimpleClosedGeodesic_posCurve one_mem_necklaceN h1ne0 renFlipB
        rw [h1nat, posCurve_ofList_nat] at hsc
        have hw : (posSmallVarWord [1]).map renFlipB = [letA, letBInv] := by
          simp only [posSmallVarWord_def, List.flatMap_cons, List.flatMap_nil,
            List.replicate_succ, List.replicate_zero, List.append_nil, List.map_cons,
            List.map_nil, renFlipB_letA, renFlipB_letB]
        rwa [hw] at hsc
      · have hsc := isSimpleClosedGeodesic_posCurve one_mem_necklaceN h1ne0
          (renComp renFlipAll renFlipB)
        rw [h1nat, posCurve_ofList_nat] at hsc
        have hw : (posSmallVarWord [1]).map (renComp renFlipAll renFlipB) = [letAInv, letB] := by
          simp only [posSmallVarWord_def, List.flatMap_cons, List.flatMap_nil,
            List.replicate_succ, List.replicate_zero, List.append_nil, List.map_cons,
            List.map_nil, renComp_apply, renFlipB_letA, renFlipB_letB,
            renFlipAll_letA, renFlipAll_letBInv]
        rwa [hw] at hsc
    · rw [sameSignCurves_def] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact isSimpleClosedGeodesic_posCurve h2mem h2ne0 _
  · have hab_id : curveAb (posCurve renId (([2] : List ℤ) : Cycle ℤ)) = (1, 2) := by
      rw [h2nat, posCurve_ofList_nat, curveAb_curveOfWord_map, curveAb_posSmallVarWord,
        renAb_renId]
      rfl
    have hab_sw : curveAb (posCurve renSwapAB (([2] : List ℤ) : Cycle ℤ)) = (2, 1) := by
      rw [h2nat, posCurve_ofList_nat, curveAb_curveOfWord_map, curveAb_posSmallVarWord,
        renAb_renSwapAB]
      rfl
    have hab_fl : curveAb (posCurve renFlipAll (([2] : List ℤ) : Cycle ℤ)) = (-1, -2) := by
      rw [h2nat, posCurve_ofList_nat, curveAb_curveOfWord_map, curveAb_posSmallVarWord,
        renAb_renFlipAll]
      rfl
    have hab_fs :
        curveAb (posCurve (renComp renFlipAll renSwapAB) (([2] : List ℤ) : Cycle ℤ)) =
          (-2, -1) := by
      rw [h2nat, posCurve_ofList_nat, curveAb_curveOfWord_map, curveAb_posSmallVarWord,
        renAb_renFlipAll_swapAB]
      rfl
    ext v
    simp only [Set.mem_image, mem_isomOrbit_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, sameSignCurves_def]
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      rw [curveAb_isomActCurve, curveAb_curveOfNecklace_one]
      fin_cases d
      · exact ⟨_, Or.inl (Or.inl rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letA, letterAb_letBInv]⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [hab_fl]; rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [hab_fs]; rfl⟩
      · exact ⟨_, Or.inl (Or.inr rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letAInv, letterAb_letB]⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by rw [hab_id]; rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [hab_sw]; rfl⟩
      · exact ⟨_, Or.inl (Or.inr rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letAInv, letterAb_letB]⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [hab_fs]; rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [hab_fl]; rfl⟩
      · exact ⟨_, Or.inl (Or.inl rfl), by
          rw [curveAb_curveOfWord_eq_sum]; simp [d6Vec, letterAb_letA, letterAb_letBInv]⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [hab_sw]; rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by rw [hab_id]; rfl⟩
    · rintro ⟨c, hc, rfl⟩
      rcases hc with (rfl | rfl) | (rfl | rfl | rfl | rfl)
      · exact ⟨_, ⟨.r 0, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_one, curveAb_curveOfWord_eq_sum]
          simp [d6Vec, letterAb_letA, letterAb_letBInv]⟩
      · exact ⟨_, ⟨.r 3, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_one, curveAb_curveOfWord_eq_sum]
          simp [d6Vec, letterAb_letAInv, letterAb_letB]⟩
      · exact ⟨_, ⟨.r 4, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_one, hab_id]; rfl⟩
      · exact ⟨_, ⟨.r 5, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_one, hab_sw]; rfl⟩
      · exact ⟨_, ⟨.r 1, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_one, hab_fl]; rfl⟩
      · exact ⟨_, ⟨.r 2, rfl⟩, by
          rw [curveAb_isomActCurve, curveAb_curveOfNecklace_one, hab_fs]; rfl⟩

private lemma posCurve_curveAb_of_nat {ns : List ℕ} (σ : GenRenaming) :
    curveAb (posCurve σ ((ns.map Int.ofNat : List ℤ) : Cycle ℤ)) =
      renAb σ ((ns.length : ℤ), (ns.sum : ℤ)) := by
  rw [posCurve_ofList_nat, curveAb_curveOfWord_map, curveAb_posSmallVarWord]

private lemma length_sum_expandZeroOne {ns : List ℕ} (hpos : ∀ n ∈ ns, 1 ≤ n) :
    (expandZeroOne ns).length = ns.sum ∧ (expandZeroOne ns).sum = ns.length := by
  induction ns with
  | nil => simp [expandZeroOne_nil]
  | cons n ns ih =>
    have hn : 1 ≤ n := hpos n (by simp)
    have hns := ih (fun m hm ↦ hpos m (by simp [hm]))
    rw [expandZeroOne_cons]
    simp only [List.length_append, List.length_cons, List.length_replicate,
      List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_zero, zero_add,
      hns.1, hns.2]
    omega

/-- Exact `4 + 4 + 4 = 12` decomposition of the `D_6` orbit of `curveOfNecklace ω` for
`ω ∈ NecklaceNPrime` into `mixedSignCurves ω`, `sameSignCurves (mapAddCycle 1 ω)`, and
`sameSignCurves (mapAddCycle 1 (thetaMap ω))`. -/
theorem isomOrbit_of_mem_necklaceNPrime_eq {ω : Cycle ℤ} (hω : ω ∈ NecklaceNPrime) :
    isomOrbit (curveOfNecklace ⟨ω, necklaceNPrime_subset_necklaceN hω⟩) =
      mixedSignCurves ω ∪
      sameSignCurves (mapAddCycle 1 ω) ∪
      sameSignCurves (mapAddCycle 1 (thetaMap ω)) := by
  obtain ⟨ns, hns⟩ := exists_nat_list_of_mem_necklaceN (necklaceNPrime_subset_necklaceN hω)
  have hpos : ∀ n ∈ ns, 1 ≤ n := by
    intro n hn
    have hgt : (0 : ℤ) < (n : ℤ) := pos_of_mem_necklaceNPrime hω
      (by rw [← hns, Cycle.mem_coe_iff]; exact List.mem_map_of_mem hn)
    omega
  have h1np : mapAddCycle 1 ω ∈ NecklaceNPrime :=
    shift_add_one_mem_necklaceNPrime (Or.inl hω)
  have htnstar : thetaMap ω ∈ NecklaceNStar := thetaMap_mem_necklaceNStar hω
  have h1tnp : mapAddCycle 1 (thetaMap ω) ∈ NecklaceNPrime :=
    shift_add_one_mem_necklaceNPrime (Or.inr htnstar)
  have hns1 : mapAddCycle 1 ω = (((ns.map (· + 1)).map Int.ofNat : List ℤ) : Cycle ℤ) := by
    rw [← hns, mapAddCycle_ofList, List.map_map, List.map_map]
    exact congrArg (fun L : List ℤ ↦ (L : Cycle ℤ))
      (List.map_congr_left fun n _ ↦ by simp [Function.comp_apply])
  have hnst : mapAddCycle 1 (thetaMap ω) =
      ((((expandZeroOne ns).map (· + 1)).map Int.ofNat : List ℤ) : Cycle ℤ) := by
    rw [← hns, thetaMap_ofList_nat, thetaList_def, mapAddCycle_ofList, List.map_map, List.map_map]
    exact congrArg (fun L : List ℤ ↦ (L : Cycle ℤ))
      (List.map_congr_left fun n _ ↦ by simp [Function.comp_apply])
  set k : ℕ := ns.length
  set S : ℕ := ns.sum
  have hadd : ∀ L : List ℕ, (L.map (· + 1)).sum = L.sum + L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a as iha => simp only [List.map_cons, List.sum_cons, List.length_cons, iha]; omega
  have hsum1 : (ns.map (· + 1)).sum = S + k := hadd ns
  have hlen1 : (ns.map (· + 1)).length = k := List.length_map _
  have hls := length_sum_expandZeroOne hpos
  have hlent : ((expandZeroOne ns).map (· + 1)).length = S := by
    rw [List.length_map, hls.1]
  have hsumt : ((expandZeroOne ns).map (· + 1)).sum = S + k := by
    rw [hadd, hls.1, hls.2]; omega
  apply eq_of_curveAb_image_eq (isomOrbit_subset_simpleClosedGeodesic _)
  · rintro c ((h | h) | h)
    · rw [mixedSignCurves_def] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact isSimpleClosedGeodesic_posCurve (necklaceNPrime_subset_necklaceN hω)
          (mem_necklaceNPrime_iff.mp hω).2.1 _
    · rw [sameSignCurves_def] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact isSimpleClosedGeodesic_posCurve (necklaceNPrime_subset_necklaceN h1np)
          (mem_necklaceNPrime_iff.mp h1np).2.1 _
    · rw [sameSignCurves_def] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact isSimpleClosedGeodesic_posCurve (necklaceNPrime_subset_necklaceN h1tnp)
          (mem_necklaceNPrime_iff.mp h1tnp).2.1 _
  · have hab0 : curveAb (curveOfNecklace ⟨ω, necklaceNPrime_subset_necklaceN hω⟩) =
        ((k : ℤ), -(S : ℤ)) := by
      rw [curveOfNecklace_def]
      dsimp only
      rw [← hns, posCurve_curveAb_of_nat, renAb_renFlipB]
    -- Compute the 12 abelianizations explicitly
    have hm1 : curveAb (posCurve renFlipB ω) = ((k : ℤ), -(S : ℤ)) := by
      rw [← hns, posCurve_curveAb_of_nat, renAb_renFlipB]
    have hm2 : curveAb (posCurve (renComp renSwapAB renFlipB) ω) = (-(S : ℤ), (k : ℤ)) := by
      rw [← hns, posCurve_curveAb_of_nat, renAb_renSwapAB_flipB]
    have hm3 : curveAb (posCurve (renComp renFlipAll renFlipB) ω) = (-(k : ℤ), (S : ℤ)) := by
      rw [← hns, posCurve_curveAb_of_nat, renAb_renFlipAll_flipB]
    have hm4 : curveAb (posCurve (renComp renFlipAll (renComp renSwapAB renFlipB)) ω) =
        ((S : ℤ), -(k : ℤ)) := by
      rw [← hns, posCurve_curveAb_of_nat, renAb_renFlipAll_swapAB_flipB]
    have hs1 : curveAb (posCurve renId (mapAddCycle 1 ω)) = ((k : ℤ), (S : ℤ) + (k : ℤ)) := by
      rw [hns1, posCurve_curveAb_of_nat, hlen1, hsum1, renAb_renId, Nat.cast_add]
    have hs2 : curveAb (posCurve renSwapAB (mapAddCycle 1 ω)) =
        ((S : ℤ) + (k : ℤ), (k : ℤ)) := by
      rw [hns1, posCurve_curveAb_of_nat, hlen1, hsum1, renAb_renSwapAB, Nat.cast_add]
    have hs3 : curveAb (posCurve renFlipAll (mapAddCycle 1 ω)) =
        (-(k : ℤ), -((S : ℤ) + (k : ℤ))) := by
      rw [hns1, posCurve_curveAb_of_nat, hlen1, hsum1, renAb_renFlipAll, Nat.cast_add]
    have hs4 : curveAb (posCurve (renComp renFlipAll renSwapAB) (mapAddCycle 1 ω)) =
        (-((S : ℤ) + (k : ℤ)), -(k : ℤ)) := by
      rw [hns1, posCurve_curveAb_of_nat, hlen1, hsum1, renAb_renFlipAll_swapAB, Nat.cast_add]
    have ht1 : curveAb (posCurve renId (mapAddCycle 1 (thetaMap ω))) =
        ((S : ℤ), (S : ℤ) + (k : ℤ)) := by
      rw [hnst, posCurve_curveAb_of_nat, hlent, hsumt, renAb_renId, Nat.cast_add]
    have ht2 : curveAb (posCurve renSwapAB (mapAddCycle 1 (thetaMap ω))) =
        ((S : ℤ) + (k : ℤ), (S : ℤ)) := by
      rw [hnst, posCurve_curveAb_of_nat, hlent, hsumt, renAb_renSwapAB, Nat.cast_add]
    have ht3 : curveAb (posCurve renFlipAll (mapAddCycle 1 (thetaMap ω))) =
        (-(S : ℤ), -((S : ℤ) + (k : ℤ))) := by
      rw [hnst, posCurve_curveAb_of_nat, hlent, hsumt, renAb_renFlipAll, Nat.cast_add]
    have ht4 : curveAb (posCurve (renComp renFlipAll renSwapAB) (mapAddCycle 1 (thetaMap ω))) =
        (-((S : ℤ) + (k : ℤ)), -(S : ℤ)) := by
      rw [hnst, posCurve_curveAb_of_nat, hlent, hsumt, renAb_renFlipAll_swapAB, Nat.cast_add]
    ext v
    simp only [Set.mem_image, mem_isomOrbit_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, mixedSignCurves_def, sameSignCurves_def]
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      rw [curveAb_isomActCurve, hab0]
      fin_cases d
      · exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), by rw [hm1]; rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by
          rw [ht3]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by
          rw [hs4]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))), by
          rw [hm3]; ext <;> simp [d6Vec]⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by rw [ht1]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl))), by
          rw [hs2]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inl rfl))), by rw [hm2]; rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by
          rw [ht4]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by
          rw [hs3]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))), by
          rw [hm4]; ext <;> simp [d6Vec]⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [ht2]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, Or.inl (Or.inr (Or.inl rfl)), by rw [hs1]; ext <;> simp [d6Vec]; ring⟩
    · rintro ⟨c, hc, rfl⟩
      rcases hc with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl)
      · exact ⟨_, ⟨.r 0, rfl⟩, by rw [curveAb_isomActCurve, hab0, hm1]; rfl⟩
      · exact ⟨_, ⟨.sr 0, rfl⟩, by rw [curveAb_isomActCurve, hab0, hm2]; rfl⟩
      · exact ⟨_, ⟨.r 3, rfl⟩, by rw [curveAb_isomActCurve, hab0, hm3]; ext <;> simp [d6Vec]⟩
      · exact ⟨_, ⟨.sr 3, rfl⟩, by rw [curveAb_isomActCurve, hab0, hm4]; ext <;> simp [d6Vec]⟩
      · exact ⟨_, ⟨.sr 5, rfl⟩, by
          rw [curveAb_isomActCurve, hab0, hs1]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, ⟨.r 5, rfl⟩, by
          rw [curveAb_isomActCurve, hab0, hs2]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, ⟨.sr 2, rfl⟩, by
          rw [curveAb_isomActCurve, hab0, hs3]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, ⟨.r 2, rfl⟩, by
          rw [curveAb_isomActCurve, hab0, hs4]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, ⟨.r 4, rfl⟩, by
          rw [curveAb_isomActCurve, hab0, ht1]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, ⟨.sr 4, rfl⟩, by
          rw [curveAb_isomActCurve, hab0, ht2]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, ⟨.r 1, rfl⟩, by
          rw [curveAb_isomActCurve, hab0, ht3]; ext <;> simp [d6Vec]; ring⟩
      · exact ⟨_, ⟨.sr 1, rfl⟩, by
          rw [curveAb_isomActCurve, hab0, ht4]; ext <;> simp [d6Vec]; ring⟩

end

end Papers.arxiv_2501_15550
