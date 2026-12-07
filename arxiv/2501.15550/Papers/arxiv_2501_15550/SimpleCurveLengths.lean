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


public import Papers.arxiv_2501_15550.SimpleCurves

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homological Injectivity and Simple Geodesic Length Formulas

This module proves homological injectivity (`curveAb_injOn_simpleClosedGeodesic`) on simple
closed geodesics of the modular torus, defines `posCurve` and `curveOfNecklace`, and establishes
the explicit trace and hyperbolic length formulas for Type-1, exceptional `[1]`, and general
`NecklaceNPrime` simple closed geodesics.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

public section
/-! ## 3. Generator Renaming Helpers and Homological Injectivity -/

/-- Evaluation of `renSwapAB` on `letAInv`. -/
theorem renSwapAB_letAInv : renSwapAB letAInv = letBInv := by
  rw [← letterInv_letA, renSwapAB.map_inv, renSwapAB_letA, letterInv_letB]

/-- Evaluation of `renSwapAB` on `letBInv`. -/
theorem renSwapAB_letBInv : renSwapAB letBInv = letAInv := by
  rw [← letterInv_letB, renSwapAB.map_inv, renSwapAB_letB, letterInv_letA]

/-- Evaluation of `renSwapAB` on any letter. -/
@[simp]
theorem renSwapAB_apply (x : Letter) : renSwapAB x = (1 - x.1, x.2) := by
  rcases letter_cases x with rfl | rfl | rfl | rfl
  · rw [renSwapAB_letA, letA_def, letB_def]; rfl
  · rw [renSwapAB_letAInv, letAInv_def, letBInv_def]; rfl
  · rw [renSwapAB_letB, letA_def, letB_def]; rfl
  · rw [renSwapAB_letBInv, letAInv_def, letBInv_def]; rfl

/-- Generator renaming inverting `b ↔ b⁻¹` and fixing `a, a⁻¹`. -/
def renFlipB : GenRenaming where
  toFun x := if x.1 = 1 then letterInv x else x
  map_inv x := by
    rcases letter_cases x with rfl | rfl | rfl | rfl <;>
      simp [letA_def, letAInv_def, letB_def, letBInv_def, letterInv_def]
  bijective := by
    have hinv : Function.Involutive (fun x : Letter ↦ if x.1 = 1 then letterInv x else x) := by
      intro x
      rcases letter_cases x with rfl | rfl | rfl | rfl <;>
        simp [letA_def, letAInv_def, letB_def, letBInv_def, letterInv_def]
    exact hinv.bijective

/-- Evaluation of `renFlipB` on any letter. -/
@[simp]
theorem renFlipB_apply (x : Letter) :
    renFlipB x = if x.1 = 1 then letterInv x else x := by
  simp [renFlipB]

/-- `renFlipB` fixes `letA`. -/
theorem renFlipB_letA : renFlipB letA = letA := by
  rw [renFlipB_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [letA_def]; decide))]

/-- `renFlipB` fixes `letAInv`. -/
theorem renFlipB_letAInv : renFlipB letAInv = letAInv := by
  rw [renFlipB_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [letAInv_def]; decide))]

/-- `renFlipB` sends `letB` to `letBInv`. -/
theorem renFlipB_letB : renFlipB letB = letBInv := by
  rw [renFlipB_apply, ← letterInv_letB]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [letB_def]) h)

/-- `renFlipB` sends `letBInv` to `letB`. -/
theorem renFlipB_letBInv : renFlipB letBInv = letB := by
  rw [renFlipB_apply, ← letterInv_letBInv]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [letBInv_def]) h)

/-- Generator renaming inverting all letters (`a ↔ a⁻¹`, `b ↔ b⁻¹`). -/
def renFlipAll : GenRenaming where
  toFun := letterInv
  map_inv _ := rfl
  bijective := Function.Involutive.bijective letterInv_letterInv

/-- Evaluation of `renFlipAll` on any letter. -/
@[simp]
theorem renFlipAll_apply (x : Letter) : renFlipAll x = letterInv x := by
  simp [renFlipAll]

/-- `renFlipAll` sends `letA` to `letAInv`. -/
theorem renFlipAll_letA : renFlipAll letA = letAInv := by rw [renFlipAll_apply, letterInv_letA]

/-- `renFlipAll` sends `letAInv` to `letA`. -/
theorem renFlipAll_letAInv : renFlipAll letAInv = letA := by
  rw [renFlipAll_apply, letterInv_letAInv]

/-- `renFlipAll` sends `letB` to `letBInv`. -/
theorem renFlipAll_letB : renFlipAll letB = letBInv := by rw [renFlipAll_apply, letterInv_letB]

/-- `renFlipAll` sends `letBInv` to `letB`. -/
theorem renFlipAll_letBInv : renFlipAll letBInv = letB := by
  rw [renFlipAll_apply, letterInv_letBInv]

/-- Farey coordinates of a positive `NecklaceNPrime` element equal `(ns.length, ns.sum)`. -/
theorem fareyOpen_of_pos_necklaceNPrime {ns : List ℕ}
    (hmem : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime) :
    (necklaceNPrimeEquivFareyOpen ⟨((ns.map Int.ofNat : List ℤ) : Cycle ℤ), hmem⟩ : ℕ × ℕ) =
      (ns.length, ns.sum) := by
  set ω : NecklaceNPrime := ⟨((ns.map Int.ofNat : List ℤ) : Cycle ℤ), hmem⟩
  set pq : FareyOpen := necklaceNPrimeEquivFareyOpen ω
  have hsymm : (necklaceNPrimeEquivFareyOpen.symm pq : Cycle ℤ) = ω.1 :=
    congrArg Subtype.val (necklaceNPrimeEquivFareyOpen.symm_apply_apply ω)
  rw [necklaceNPrimeEquivFareyOpen_symm_apply] at hsymm
  set p := pq.1.1
  set q := pq.1.2
  have hpq : 0 < p ∧ p < q ∧ Nat.Coprime p q := mem_fareyOpen_iff.mp pq.2
  set x := p - q % p
  set y := q % p
  set m := q / p
  have hxy : x + y = p := by
    have hlt : q % p < p := Nat.mod_lt q hpq.1
    omega
  have hmsum : m * x + (m + 1) * y = q := by
    have hdiv : p * m + q % p = q := Nat.div_add_mod q p
    have hlt : q % p < p := Nat.mod_lt q hpq.1
    have hx : (x : ℤ) = (p : ℤ) - (q % p : ℤ) := by dsimp [x]; omega
    have hy : (y : ℤ) = (q % p : ℤ) := rfl
    zify at hdiv ⊢
    nlinarith
  have hrot : ns.map Int.ofNat ~r christoffelList x y (m : ℤ) := by
    rw [← Cycle.coe_eq_coe, ← christoffelNecklace_def]
    exact hsymm.symm
  have hlen : ns.length = p := by
    have h1 := hrot.perm.length_eq
    rw [List.length_map, length_christoffelList, hxy] at h1
    exact h1
  have hsum : ns.sum = q := by
    have hperm : (ns.map Int.ofNat).Perm (christoffelList x y (m : ℤ)) := hrot.perm
    have hs1 : (ns.map Int.ofNat).sum = (christoffelList x y (m : ℤ)).sum := hperm.sum_eq
    have hs2_gen : ∀ L : List ℕ, (L.map Int.ofNat).sum = (L.sum : ℤ) := by
      intro L
      induction L with
      | nil => simp
      | cons a as iha =>
        rw [List.map_cons, List.sum_cons, iha, List.sum_cons, Nat.cast_add]
        rfl
    have hs2 : (ns.map Int.ofNat).sum = (ns.sum : ℤ) := hs2_gen ns
    have hmem_c : ∀ a ∈ christoffelList x y (m : ℤ), a = (m : ℤ) ∨ a = (m : ℤ) + 1 := by
      intro a ha
      rcases mem_christoffelList_iff.mp ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsum_c : (christoffelList x y (m : ℤ)).sum =
        (x : ℤ) * (m : ℤ) + (y : ℤ) * ((m : ℤ) + 1) := by
      have hgeneral : ∀ (L : List ℤ), (∀ a ∈ L, a = (m : ℤ) ∨ a = (m : ℤ) + 1) →
          L.sum = (L.count (m : ℤ) : ℤ) * (m : ℤ) +
            (L.count ((m : ℤ) + 1) : ℤ) * ((m : ℤ) + 1) := by
        intro L hL
        induction L with
        | nil => simp
        | cons a as iha =>
          have ha := hL a (by simp)
          have has := iha (fun b hb ↦ hL b (by simp [hb]))
          rcases ha with rfl | rfl
          · rw [List.sum_cons, List.count_cons_self, List.count_cons_of_ne (by omega),
              Nat.cast_add, Nat.cast_one, has]
            ring
          · rw [List.sum_cons, List.count_cons_of_ne (by omega), List.count_cons_self,
              Nat.cast_add, Nat.cast_one, has]
            ring
      rw [hgeneral _ hmem_c, count_christoffelList_low, count_christoffelList_high]
    have hq : ((ns.sum : ℕ) : ℤ) = (q : ℤ) := by
      rw [← hs2, hs1, hsum_c]
      exact_mod_cast (by linarith : x * m + y * (m + 1) = q)
    exact Int.ofNat.inj hq
  exact Prod.ext hlen.symm hsum.symm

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

private lemma genRenaming_eq_of_eq_letA_letB {σ₁ σ₂ : GenRenaming}
    (hA : σ₁ letA = σ₂ letA) (hB : σ₁ letB = σ₂ letB) : σ₁ = σ₂ := by
  have hfun : (σ₁ : Letter → Letter) = (σ₂ : Letter → Letter) := by
    funext x
    rcases letter_cases x with rfl | rfl | rfl | rfl
    · exact hA
    · rw [← letterInv_letA, σ₁.map_inv, σ₂.map_inv, hA]
    · exact hB
    · rw [← letterInv_letB, σ₁.map_inv, σ₂.map_inv, hB]
  cases σ₁; cases σ₂; congr 1

private lemma renAb_eq_iff_of_lt {σ₁ σ₂ : GenRenaming} {k₁ S₁ k₂ S₂ : ℕ}
    (h1 : 0 < k₁) (hlt1 : k₁ < S₁) (h2 : 0 < k₂) (hlt2 : k₂ < S₂)
    (heq : renAb σ₁ (k₁, S₁) = renAb σ₂ (k₂, S₂)) :
    k₁ = k₂ ∧ S₁ = S₂ ∧ σ₁ = σ₂ := by
  have hc1 := renAb_abs_cases σ₁ k₁ S₁
  have hc2 := renAb_abs_cases σ₂ k₂ S₂
  rcases hc1 with ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ |
    ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ <;>
  rcases hc2 with ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ |
    ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ <;>
  (rw [e1, e2, Prod.mk.injEq] at heq; try omega)
  all_goals
    exact ⟨by omega, by omega, genRenaming_eq_of_eq_letA_letB (hA1.trans hA2.symm)
      (hB1.trans hB2.symm)⟩

/-- Three-case canonical form for every simple closed geodesic on the modular torus:
Type-1, exceptional `[1]`, or `NecklaceNPrime`. -/
theorem simpleClosedGeodesic_cases {c : ClosedCurve} (hc : IsSimpleClosedGeodesic c) :
    (∃ x : Letter, c = curveOfWord [x]) ∨
    (∃ σ : GenRenaming, c = curveOfWord ([letA, letB].map σ)) ∨
    (∃ (ns : List ℕ) (σ : GenRenaming),
      ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime ∧
      c = curveOfWord ((posSmallVarWord ns).map σ)) := by
  obtain ⟨w, σ, rfl, h1 | ⟨ns, hpos, hmem, hrot⟩⟩ := simpleClosedGeodesic_classification.mp hc
  · left
    have hrot' : w ~r [renSymm σ letA] := by
      simpa using map_renSymm_isRotated h1
    exact ⟨renSymm σ letA, by rw [← curveOfWord_def, curveOfWord_eq_of_isRotated hrot']⟩
  · by_cases h1 : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) = (([1] : List ℤ) : Cycle ℤ)
    · right; left
      have hns1 : ns = [1] := by
        have hrot1 : ns.map Int.ofNat ~r [1] := Cycle.coe_eq_coe.mp h1
        have hlen : ns.length = 1 := by simpa using hrot1.perm.length_eq
        rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
        have hmem1 : (a : ℤ) ∈ ([1] : List ℤ) := hrot1.perm.mem_iff.mp (by simp)
        simp only [List.mem_singleton] at hmem1
        have ha : a = 1 := Int.ofNat.inj hmem1
        rw [ha]
      subst hns1
      have hps : posSmallVarWord [1] = [letA, letB] := by simp [posSmallVarWord_def]
      rw [hps] at hrot
      exact ⟨renSymm σ, by
        rw [← curveOfWord_def, curveOfWord_eq_of_isRotated (map_renSymm_isRotated hrot)]⟩
    · right; right
      have h0 : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ≠ (([0] : List ℤ) : Cycle ℤ) := by
        intro h0
        have h0mem : (0 : ℤ) ∈ ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) := by rw [h0]; simp
        rw [Cycle.mem_coe_iff, List.mem_map] at h0mem
        rcases h0mem with ⟨n, hn, hnz⟩
        have := hpos n hn
        change (n : ℤ) = 0 at hnz
        omega
      have hnp : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime :=
        mem_necklaceNPrime_iff.mpr ⟨hmem, h0, h1⟩
      exact ⟨ns, renSymm σ, hnp, by
        rw [← curveOfWord_def, curveOfWord_eq_of_isRotated (map_renSymm_isRotated hrot)]⟩

private lemma curveAb_abs_type1 (x : Letter) :
    |(curveAb (curveOfWord [x])).1| + |(curveAb (curveOfWord [x])).2| = 1 := by
  rw [curveAb_curveOfWord_eq_sum]
  rcases letter_cases x with rfl | rfl | rfl | rfl <;>
    simp [letterAb_letA, letterAb_letAInv, letterAb_letB, letterAb_letBInv]

private lemma curveAb_abs_one (σ : GenRenaming) :
    |(curveAb (curveOfWord ([letA, letB].map σ))).1| = 1 ∧
    |(curveAb (curveOfWord ([letA, letB].map σ))).2| = 1 := by
  rw [curveAb_curveOfWord_map, curveAb_curveOfWord_eq_sum]
  have hsum : ([letA, letB].map letterAb).sum = (1, 1) := by
    simp [letterAb_letA, letterAb_letB]
  rw [hsum]
  rcases renAb_abs_cases σ 1 1 with ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ |
    ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ <;> rw [e] <;> simp

private lemma curveAb_abs_prime {ns : List ℕ} (σ : GenRenaming)
    (hnp : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime) :
    3 ≤ |(curveAb (curveOfWord ((posSmallVarWord ns).map σ))).1| +
        |(curveAb (curveOfWord ((posSmallVarWord ns).map σ))).2| := by
  have hfq := fareyOpen_of_pos_necklaceNPrime hnp
  have hpq := mem_fareyOpen_iff.mp
    (necklaceNPrimeEquivFareyOpen ⟨((ns.map Int.ofNat : List ℤ) : Cycle ℤ), hnp⟩).2
  rw [hfq] at hpq
  rw [curveAb_curveOfWord_map, curveAb_posSmallVarWord]
  rcases renAb_abs_cases σ ns.length ns.sum with ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ |
    ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩ <;>
    rw [e] <;>
    simp only [abs_of_nonneg (Int.natCast_nonneg _), abs_neg] <;>
    omega

/-- Homological injectivity: two simple closed geodesics on the modular torus with the same
homology class in `H₁(ℳ; ℤ) ≅ ℤ × ℤ` are equal. -/
theorem curveAb_injOn_simpleClosedGeodesic :
    Set.InjOn curveAb {c : ClosedCurve | IsSimpleClosedGeodesic c} := by
  intro c₁ hc₁ c₂ hc₂ hab
  rcases simpleClosedGeodesic_cases hc₁ with ⟨x₁, rfl⟩ | ⟨σ₁, rfl⟩ | ⟨ns₁, σ₁, hnp₁, rfl⟩ <;>
  rcases simpleClosedGeodesic_cases hc₂ with ⟨x₂, rfl⟩ | ⟨σ₂, rfl⟩ | ⟨ns₂, σ₂, hnp₂, rfl⟩
  · -- Type 1 vs Type 1
    rw [curveAb_curveOfWord_eq_sum, curveAb_curveOfWord_eq_sum] at hab
    rcases letter_cases x₁ with rfl | rfl | rfl | rfl <;>
    rcases letter_cases x₂ with rfl | rfl | rfl | rfl <;>
      simp [letterAb_letA, letterAb_letAInv, letterAb_letB, letterAb_letBInv] at hab ⊢
  · -- Type 1 vs [1]
    exfalso
    have h1 := curveAb_abs_type1 x₁
    have ⟨h2a, h2b⟩ := curveAb_abs_one σ₂
    rw [hab] at h1; omega
  · -- Type 1 vs Prime
    exfalso
    have h1 := curveAb_abs_type1 x₁
    have h2 := curveAb_abs_prime σ₂ hnp₂
    rw [hab] at h1; omega
  · -- [1] vs Type 1
    exfalso
    have ⟨h1a, h1b⟩ := curveAb_abs_one σ₁
    have h2 := curveAb_abs_type1 x₂
    rw [hab] at h1a h1b; omega
  · -- [1] vs [1]
    rw [curveAb_curveOfWord_map, curveAb_curveOfWord_map, curveAb_curveOfWord_eq_sum] at hab
    have hsum : ([letA, letB].map letterAb).sum = (1, 1) := by
      simp [letterAb_letA, letterAb_letB]
    rw [hsum] at hab
    have hswap : ∀ u v : Letter, [u, v] ~r [v, u] := fun u v ↦ ⟨1, rfl⟩
    rcases renAb_abs_cases σ₁ 1 1 with ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ |
      ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ | ⟨e1, hA1, hB1⟩ <;>
    rcases renAb_abs_cases σ₂ 1 1 with ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ |
      ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ | ⟨e2, hA2, hB2⟩ <;>
    (rw [e1, e2, Prod.mk.injEq] at hab; try omega)
    all_goals
      first
      | (simp only [List.map_cons, List.map_nil, hA1, hB1, hA2, hB2]; done)
      | (simp only [List.map_cons, List.map_nil, hA1, hB1, hA2, hB2]
         exact curveOfWord_eq_of_isRotated (hswap _ _))
  · -- [1] vs Prime
    exfalso
    have ⟨h1a, h1b⟩ := curveAb_abs_one σ₁
    have h2 := curveAb_abs_prime σ₂ hnp₂
    rw [hab] at h1a h1b; omega
  · -- Prime vs Type 1
    exfalso
    have h1 := curveAb_abs_prime σ₁ hnp₁
    have h2 := curveAb_abs_type1 x₂
    rw [hab] at h1; omega
  · -- Prime vs [1]
    exfalso
    have h1 := curveAb_abs_prime σ₁ hnp₁
    have ⟨h2a, h2b⟩ := curveAb_abs_one σ₂
    rw [hab] at h1; omega
  · -- Prime vs Prime
    rw [curveAb_curveOfWord_map, curveAb_curveOfWord_map,
      curveAb_posSmallVarWord, curveAb_posSmallVarWord] at hab
    have hfq1 := fareyOpen_of_pos_necklaceNPrime hnp₁
    have hfq2 := fareyOpen_of_pos_necklaceNPrime hnp₂
    have hpq1 := mem_fareyOpen_iff.mp
      (necklaceNPrimeEquivFareyOpen ⟨((ns₁.map Int.ofNat : List ℤ) : Cycle ℤ), hnp₁⟩).2
    have hpq2 := mem_fareyOpen_iff.mp
      (necklaceNPrimeEquivFareyOpen ⟨((ns₂.map Int.ofNat : List ℤ) : Cycle ℤ), hnp₂⟩).2
    rw [hfq1] at hpq1
    rw [hfq2] at hpq2
    obtain ⟨hk, hS, rfl⟩ := renAb_eq_iff_of_lt hpq1.1 hpq1.2.1 hpq2.1 hpq2.2.1 hab
    dsimp only at hk hS
    have hfeq : necklaceNPrimeEquivFareyOpen ⟨((ns₁.map Int.ofNat : List ℤ) : Cycle ℤ), hnp₁⟩ =
        necklaceNPrimeEquivFareyOpen ⟨((ns₂.map Int.ofNat : List ℤ) : Cycle ℤ), hnp₂⟩ := by
      apply Subtype.ext
      rw [hfq1, hfq2, hk, hS]
    have hcyc : ((ns₁.map Int.ofNat : List ℤ) : Cycle ℤ) =
        ((ns₂.map Int.ofNat : List ℤ) : Cycle ℤ) :=
      congrArg Subtype.val (necklaceNPrimeEquivFareyOpen.injective hfeq)
    have hrot_int : ns₁.map Int.ofNat ~r ns₂.map Int.ofNat := Cycle.coe_eq_coe.mp hcyc
    have hrot : ns₁ ~r ns₂ := by
      rcases hrot_int with ⟨k, hk'⟩
      refine ⟨k, ?_⟩
      rw [← List.map_rotate] at hk'
      exact List.map_injective_iff.mpr (fun _ _ h ↦ Int.ofNat.inj h) hk'
    exact curveOfWord_eq_of_isRotated ((posSmallVarWord_isRotated hrot).map σ₁)

/-! ## 4. Explicit Enumeration of Curves, Words, Traces, and Lengths -/

/-- The closed curve associated to a necklace `ω : Cycle ℤ` and a generator renaming
`σ : GenRenaming`, lifting `ns ↦ curveOfWord ((posSmallVarWord ns).map σ)` along `toNatCycle`. -/
noncomputable def posCurve (σ : GenRenaming) (ω : Cycle ℤ) : ClosedCurve :=
  Quotient.liftOn (toNatCycle ω)
    (fun ns ↦ curveOfWord ((posSmallVarWord ns).map σ))
    (fun _ _ h ↦ curveOfWord_eq_of_isRotated ((posSmallVarWord_isRotated h).map σ))

/-- Definitional equality for `posCurve`. -/
theorem posCurve_def (σ : GenRenaming) (ω : Cycle ℤ) :
    posCurve σ ω =
      Quotient.liftOn (toNatCycle ω)
        (fun ns ↦ curveOfWord ((posSmallVarWord ns).map σ))
        (fun _ _ h ↦ curveOfWord_eq_of_isRotated ((posSmallVarWord_isRotated h).map σ)) := by
  rfl

/-- Evaluation of `posCurve` on a list of natural numbers. -/
@[simp]
theorem posCurve_ofList_nat (σ : GenRenaming) (ns : List ℕ) :
    posCurve σ ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) =
      curveOfWord ((posSmallVarWord ns).map σ) := by
  rw [posCurve_def, toNatCycle_ofList, List.map_map]
  have hid : (Int.toNat ∘ Int.ofNat) = id := funext fun _ ↦ rfl
  rw [hid, List.map_id]
  rfl

/-- The canonical simple closed geodesic `curveOfNecklace ω` associated to a necklace
`ω : NecklaceN`, represented by `a` for `[0]`, `ab⁻¹` for `[1]`, and `ab^{-n₁}⋯ab^{-n_k}` for
`ω ∈ NecklaceNPrime`. -/
noncomputable def curveOfNecklace (ω : NecklaceN) : ClosedCurve :=
  posCurve renFlipB ω.1

/-- Definitional equality for `curveOfNecklace`. -/
theorem curveOfNecklace_def (ω : NecklaceN) :
    curveOfNecklace ω = posCurve renFlipB ω.1 := by
  rfl

/-- `curveOfNecklace` sends `[0]` to the curve `a`. -/
theorem curveOfNecklace_zero :
    curveOfNecklace ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ = curveOfWord [letA] := by
  have h : (([0] : List ℤ) : Cycle ℤ) = ((([0] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) := rfl
  rw [curveOfNecklace_def]
  change posCurve renFlipB (([0] : List ℤ) : Cycle ℤ) = curveOfWord [letA]
  rw [h, posCurve_ofList_nat]
  simp only [posSmallVarWord_def, List.flatMap_cons, List.flatMap_nil, List.replicate_zero,
    List.append_nil, List.map_cons, List.map_nil, renFlipB_letA]

/-- `curveOfNecklace` sends `[1]` to the curve `ab⁻¹`. -/
theorem curveOfNecklace_one :
    curveOfNecklace ⟨(([1] : List ℤ) : Cycle ℤ), one_mem_necklaceN⟩ =
      curveOfWord [letA, letBInv] := by
  have h : (([1] : List ℤ) : Cycle ℤ) = ((([1] : List ℕ).map Int.ofNat : List ℤ) : Cycle ℤ) := rfl
  rw [curveOfNecklace_def]
  change posCurve renFlipB (([1] : List ℤ) : Cycle ℤ) = curveOfWord [letA, letBInv]
  rw [h, posCurve_ofList_nat]
  simp only [posSmallVarWord_def, List.flatMap_cons, List.flatMap_nil, List.replicate_succ,
    List.replicate_zero, List.append_nil, List.map_cons, List.map_nil, renFlipB_letA, renFlipB_letB]

/-- For every necklace `ω ∈ NecklaceN`, `curveOfNecklace ω` is a simple closed geodesic. -/
theorem isSimpleClosedGeodesic_curveOfNecklace (ω : NecklaceN) :
    IsSimpleClosedGeodesic (curveOfNecklace ω) := by
  by_cases h0 : ω.1 = (([0] : List ℤ) : Cycle ℤ)
  · have hω : ω = ⟨(([0] : List ℤ) : Cycle ℤ), zero_mem_necklaceN⟩ := Subtype.ext h0
    rw [hω, curveOfNecklace_zero, curveOfWord_def, simpleClosedGeodesic_classification]
    exact ⟨[letA], renId, rfl, Or.inl (by simp)⟩
  · obtain ⟨ns, hns⟩ := exists_nat_list_of_mem_necklaceN ω.2
    have hpos : ∀ n ∈ ns, 1 ≤ n := by
      intro n hn
      have hx : (n : ℤ) ∈ ω.1 := by rw [← hns, Cycle.mem_coe_iff]; exact List.mem_map_of_mem hn
      rcases (mem_necklaceN_iff.mp ω.2).2.2 with hgt | h0'
      · have := hgt _ hx; omega
      · exact absurd h0' h0
    rw [curveOfNecklace_def, ← hns, posCurve_ofList_nat, curveOfWord_def,
      simpleClosedGeodesic_classification]
    refine ⟨(posSmallVarWord ns).map renFlipB, renFlipB, rfl,
      Or.inr ⟨ns, hpos, hns.symm ▸ ω.2, ?_⟩⟩
    rw [List.map_map]
    have hinv : ((renFlipB : Letter → Letter) ∘ (renFlipB : Letter → Letter)) = id := by
      funext x
      rcases letter_cases x with rfl | rfl | rfl | rfl
      · dsimp; rw [renFlipB_letA, renFlipB_letA]
      · dsimp; rw [renFlipB_letAInv, renFlipB_letAInv]
      · dsimp; rw [renFlipB_letB, renFlipB_letBInv]
      · dsimp; rw [renFlipB_letBInv, renFlipB_letB]
    rw [hinv, List.map_id]

/-- For every nonzero `ω ∈ NecklaceN` and renaming `σ`, `posCurve σ ω` is a simple closed
geodesic. -/
theorem isSimpleClosedGeodesic_posCurve {ω : Cycle ℤ} (hω : ω ∈ NecklaceN)
    (hne0 : ω ≠ (([0] : List ℤ) : Cycle ℤ)) (σ : GenRenaming) :
    IsSimpleClosedGeodesic (posCurve σ ω) := by
  obtain ⟨ns, hns⟩ := exists_nat_list_of_mem_necklaceN hω
  have hpos : ∀ n ∈ ns, 1 ≤ n := by
    intro n hn
    have hx : (n : ℤ) ∈ ω := by rw [← hns, Cycle.mem_coe_iff]; exact List.mem_map_of_mem hn
    rcases (mem_necklaceN_iff.mp hω).2.2 with hgt | h0'
    · have := hgt _ hx; omega
    · exact absurd h0' hne0
  rw [← hns, posCurve_ofList_nat, curveOfWord_def, simpleClosedGeodesic_classification]
  refine ⟨(posSmallVarWord ns).map σ, renSymm σ, rfl, Or.inr ⟨ns, hpos, hns.symm ▸ hω, ?_⟩⟩
  rw [List.map_map]
  have hid : ((renSymm σ : Letter → Letter) ∘ (σ : Letter → Letter)) = id :=
    funext fun x ↦ renSymm_apply_apply σ x
  rw [hid, List.map_id]

/-- Every Type-1 one-letter curve `curveOfWord [x]` is a simple closed geodesic. -/
theorem isSimpleClosedGeodesic_type1 (x : Letter) :
    IsSimpleClosedGeodesic (curveOfWord [x]) := by
  rw [curveOfWord_def, simpleClosedGeodesic_classification]
  rcases letter_cases x with rfl | rfl | rfl | rfl
  · exact ⟨[letA], renId, rfl, Or.inl (by simp)⟩
  · refine ⟨[letAInv], renFlipAll, rfl, Or.inl ?_⟩
    simp only [List.map_cons, List.map_nil, renFlipAll_letAInv]
    exact List.IsRotated.refl _
  · refine ⟨[letB], renSwapAB, rfl, Or.inl ?_⟩
    simp only [List.map_cons, List.map_nil, renSwapAB_letB]
    exact List.IsRotated.refl _
  · refine ⟨[letBInv], renComp renFlipAll renSwapAB, rfl, Or.inl ?_⟩
    simp only [List.map_cons, List.map_nil, renComp_apply, renSwapAB_letBInv, renFlipAll_letAInv]
    exact List.IsRotated.refl _

private lemma evalFreeWord_singleton_letA : evalFreeWord [letA] = FreeGroup.of 0 := by
  rw [evalFreeWord_def, letA_def]; rfl

private lemma evalFreeWord_singleton_letAInv : evalFreeWord [letAInv] = (FreeGroup.of 0)⁻¹ := by
  rw [evalFreeWord_def, letAInv_def]; rfl

private lemma evalFreeWord_singleton_letB : evalFreeWord [letB] = FreeGroup.of 1 := by
  rw [evalFreeWord_def, letB_def]; rfl

private lemma evalFreeWord_singleton_letBInv : evalFreeWord [letBInv] = (FreeGroup.of 1)⁻¹ := by
  rw [evalFreeWord_def, letBInv_def]; rfl

private lemma evalFreeWord_cons (x : Letter) (w : List Letter) :
    evalFreeWord (x :: w) = evalFreeWord [x] * evalFreeWord w := by
  simpa using evalFreeWord_append [x] w

private lemma wordSL_replicate (x : Letter) (n : ℕ) :
    wordSL (List.replicate n x) = letterSL x ^ n := by
  induction n with
  | zero => simp [wordSL_nil]
  | succ k ih => rw [List.replicate_succ, wordSL_cons, ih, pow_succ']

private lemma conj_wordSL_flipB_posSmallVarWord (ns : List ℕ) :
    matR⁻¹ * wordSL ((posSmallVarWord ns).map renFlipB) * matR = wordMatrixLR ns := by
  induction ns with
  | nil => simp [posSmallVarWord_def, wordSL_nil, wordMatrixLR_nil]
  | cons n ns ih =>
    have hstep : ((posSmallVarWord (n :: ns)).map renFlipB) =
        (letA :: List.replicate n letBInv) ++ ((posSmallVarWord ns).map renFlipB) := by
      simp only [posSmallVarWord_def, List.flatMap_cons, List.map_append, List.map_cons,
        List.map_replicate, renFlipB_letA, renFlipB_letB]
    rw [hstep, wordSL_append, wordSL_cons, wordSL_replicate, letterSL_letA, letterSL_letBInv,
      wordMatrixLR_cons, ← ih, ← matR_mul_genA_mul_genB_inv_pow_mul_matR_inv n]
    group

private lemma conj_wordSL_posSmallVarWord {ns : List ℕ} (hpos : ∀ n ∈ ns, 1 ≤ n) :
    (matL⁻¹ * matX) * wordSL (posSmallVarWord ns) * (matL⁻¹ * matX)⁻¹ =
      wordMatrixRL (ns.map (· - 1)) := by
  induction ns with
  | nil => simp [posSmallVarWord_def, wordSL_nil, wordMatrixRL_nil]
  | cons n ns ih =>
    have hn : 1 ≤ n := hpos n (by simp)
    have hns : ∀ m ∈ ns, 1 ≤ m := fun m hm ↦ hpos m (by simp [hm])
    have hstep : posSmallVarWord (n :: ns) =
        (letA :: List.replicate n letB) ++ posSmallVarWord ns := by
      simp [posSmallVarWord_def]
    have hblk : (matL⁻¹ * matX) * (genA * genB ^ n) * (matL⁻¹ * matX)⁻¹ = blockRL (n - 1) := by
      rw [blockRL_def]
      calc (matL⁻¹ * matX) * (genA * genB ^ n) * (matL⁻¹ * matX)⁻¹
          = matL⁻¹ * (matX * (genA * genB ^ n) * matX⁻¹) * matL := by group
        _ = matL⁻¹ * (matL * (matR * matRL ^ (n - 1))) * matL := by
              rw [matX_mul_genA_mul_genB_pow_mul_matX_inv hn]
        _ = matR * matRL ^ (n - 1) * matL := by group
    rw [hstep, wordSL_append, wordSL_cons, wordSL_replicate, letterSL_letA, letterSL_letB,
      List.map_cons, wordMatrixRL_cons, ← ih hns, ← hblk]
    group

private lemma trace_conj_sl2 (P A : SL(2, ℤ)) :
    ((P * A * P⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  have h1 := Matrix.SpecialLinearGroup.coe_mul (P * A) P⁻¹
  have h2 := Matrix.SpecialLinearGroup.coe_mul P A
  have h3 := Matrix.SpecialLinearGroup.coe_mul P⁻¹ P
  rw [h1, h2, Matrix.trace_mul_cycle, ← h3, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

private lemma trace_conj_inv_sl2 (P A : SL(2, ℤ)) :
    ((P⁻¹ * A * P : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  have h := trace_conj_sl2 P⁻¹ A
  rwa [inv_inv] at h

private lemma geodesicLength_curveOfWord_eq_theta {w : List Letter}
    (htr : 2 < ((wordSL w : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace) :
    geodesicLength (curveOfWord w) = theta (wordSL w) := by
  rw [curveOfWord_def]
  apply geodesicLength_eq_theta _ htr
  rw [psl2zToPSL2R_mk, sl2zToPSL2R_wordSL]

private lemma theta_eq_of_trace_eq {A B : SL(2, ℤ)}
    (h : ((A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
         ((B : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace) :
    theta A = theta B := by
  rw [theta_def, theta_def, h]

private lemma isomActCurve_sr_zero_curveOfWord (w : List Letter) :
    isomActCurve (.sr 0) (curveOfWord w) = curveOfWord (w.map renSwapAB) := by
  rw [curveOfWord_def, curveOfWord_def, isomActCurve_mk]
  congr 1
  induction w with
  | nil =>
    have hnil : evalFreeWord [] = 1 := by rw [evalFreeWord_def]; rfl
    simp [hnil]
  | cons x xs ih =>
    rw [List.map_cons, evalFreeWord_cons x xs, evalFreeWord_cons (renSwapAB x) (xs.map renSwapAB),
      map_mul, map_mul, map_mul, ih]
    congr 1
    rcases letter_cases x with rfl | rfl | rfl | rfl
    · rw [evalFreeWord_singleton_letA, isomConjGroup_sr_zero_genA]
      rw [renSwapAB_letA, evalFreeWord_singleton_letB]
    · rw [evalFreeWord_singleton_letAInv, map_inv, map_inv, isomConjGroup_sr_zero_genA]
      rw [renSwapAB_letAInv, evalFreeWord_singleton_letBInv, map_inv]
    · rw [evalFreeWord_singleton_letB, isomConjGroup_sr_zero_genB]
      rw [renSwapAB_letB, evalFreeWord_singleton_letA]
    · rw [evalFreeWord_singleton_letBInv, map_inv, map_inv, isomConjGroup_sr_zero_genB]
      rw [renSwapAB_letBInv, evalFreeWord_singleton_letAInv, map_inv]

/-- Hyperbolic length of `curveOfNecklace ω` expressed via the Markoff integer function `Phi ω`. -/
theorem geodesicLength_curveOfNecklace (ω : NecklaceN) :
    geodesicLength (curveOfNecklace ω) = 2 * Real.arcosh (3 * (Phi ω : ℝ) / 2) := by
  obtain ⟨ns, hns⟩ := exists_nat_list_of_mem_necklaceN ω.2
  have hmem_ns : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN := hns.symm ▸ ω.2
  have hne : ns ≠ [] := fun h0 ↦ ne_nil_of_mem_necklaceN hmem_ns (by simp [h0])
  have htr_eq : ((wordSL ((posSmallVarWord ns).map renFlipB) : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ).trace = wordTraceLR ns := by
    rw [wordTraceLR_def, ← conj_wordSL_flipB_posSmallVarWord ns]
    exact (trace_conj_inv_sl2 matR _).symm
  have h3le : 3 ≤ wordTraceLR ns := three_le_wordTraceLR hne
  have hlen : geodesicLength (curveOfNecklace ω) = theta (wordMatrixLR ns) := by
    rw [curveOfNecklace_def, ← hns, posCurve_ofList_nat]
    rw [geodesicLength_curveOfWord_eq_theta (w := (posSmallVarWord ns).map renFlipB) (by omega)]
    exact theta_eq_of_trace_eq (by rw [htr_eq, wordTraceLR_def])
  rw [hlen, theta_def, ← wordTraceLR_def, ← necklaceTrace_ofList_nat, hns, ← three_mul_Phi ω]
  push_cast
  rfl

/-- All four Type-1 simple closed curves (`a, a⁻¹, b, b⁻¹`) have trace `3` and geodesic length
`theta matLR`. -/
theorem geodesicLength_type1 (x : Letter) :
    geodesicLength (curveOfWord [x]) = theta matLR := by
  have htrA : ((wordSL [letA] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by
    simp [wordSL_def, letterSL_letA, coe_genA, Matrix.trace_fin_two]
  have htrLR : ((matLR : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by
    simp [coe_matLR, Matrix.trace_fin_two]
  have hA : geodesicLength (curveOfWord [letA]) = theta matLR := by
    rw [geodesicLength_curveOfWord_eq_theta (w := [letA]) (by omega)]
    exact theta_eq_of_trace_eq (by omega)
  have hInv : ∀ w : List Letter,
      geodesicLength (curveOfWord (wordInv w)) = geodesicLength (curveOfWord w) := fun w ↦ by
    rw [curveOfWord_def, curveOfWord_def, evalFreeWord_wordInv, map_inv, geodesicLength_mk,
      geodesicLength_mk, Subgroup.coe_inv]
    exact Matrix.ProjectiveSpecialLinearGroup.translationLength_inv _
  rcases letter_cases x with rfl | rfl | rfl | rfl
  · exact hA
  · have hwi : wordInv [letA] = [letAInv] := by simp [wordInv_def, letterInv_letA]
    rw [← hwi, hInv, hA]
  · have hs : [letA].map renSwapAB = [letB] := by
      simp only [List.map_cons, List.map_nil, renSwapAB_letA]
    rw [← hs, ← isomActCurve_sr_zero_curveOfWord, geodesicLength_isomActCurve, hA]
  · have hwi : wordInv [letB] = [letBInv] := by simp [wordInv_def, letterInv_letB]
    have hs : [letA].map renSwapAB = [letB] := by
      simp only [List.map_cons, List.map_nil, renSwapAB_letA]
    rw [← hwi, hInv, ← hs, ← isomActCurve_sr_zero_curveOfWord, geodesicLength_isomActCurve, hA]

/-- The two same-sign curves of the exceptional necklace `[1]` (`ab`, `a⁻¹b⁻¹`) have geodesic
length `theta matLR`. -/
theorem geodesicLength_one_sameSign :
    geodesicLength (curveOfWord [letA, letB]) = theta matLR ∧
    geodesicLength (curveOfWord [letAInv, letBInv]) = theta matLR := by
  have hword : wordSL [letA, letB] = genA * genB := by
    simp [wordSL_def, letterSL_letA, letterSL_letB]
  have htrAB : ((wordSL [letA, letB] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by
    rw [hword, coe_genA_mul_genB, Matrix.trace_fin_two]
    decide
  have htrLR : ((matLR : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by
    simp [coe_matLR, Matrix.trace_fin_two]
  have hAB : geodesicLength (curveOfWord [letA, letB]) = theta matLR := by
    rw [geodesicLength_curveOfWord_eq_theta (w := [letA, letB]) (by omega)]
    exact theta_eq_of_trace_eq (by omega)
  refine ⟨hAB, ?_⟩
  have hrot : wordInv [letA, letB] ~r [letAInv, letBInv] := by
    refine ⟨1, ?_⟩
    simp [wordInv_def, letterInv_letA, letterInv_letB]
  rw [← curveOfWord_eq_of_isRotated hrot, curveOfWord_def, evalFreeWord_wordInv, map_inv,
    geodesicLength_mk, Subgroup.coe_inv,
    Matrix.ProjectiveSpecialLinearGroup.translationLength_inv, ← geodesicLength_mk,
    ← curveOfWord_def, hAB]

/-- The two mixed-sign curves of the exceptional necklace `[1]` (`ab⁻¹`, `a⁻¹b`) have geodesic
length `theta (matL * matLR * matR)`. -/
theorem geodesicLength_one_mixedSign :
    geodesicLength (curveOfWord [letA, letBInv]) = theta (matL * matLR * matR) ∧
    geodesicLength (curveOfWord [letAInv, letB]) = theta (matL * matLR * matR) := by
  have hword : wordSL [letA, letBInv] = genA * genB⁻¹ := by
    simp [wordSL_def, letterSL_letA, letterSL_letBInv]
  have htr : ((wordSL [letA, letBInv] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 6 := by
    rw [hword, coe_genA_mul_genB_inv, Matrix.trace_fin_two]
    decide
  have htrB : ((matL * matLR * matR : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 6 := by
    have : matL * matLR * matR = blockLR 1 := by rw [blockLR_def, pow_one]
    rw [this]
    have h1 : wordTraceLR [1] = 6 := wordTraceLR_singleton_one
    simpa [wordTraceLR_def, wordMatrixLR_def] using h1
  have h1 : geodesicLength (curveOfWord [letA, letBInv]) = theta (matL * matLR * matR) := by
    rw [geodesicLength_curveOfWord_eq_theta (w := [letA, letBInv]) (by omega)]
    exact theta_eq_of_trace_eq (by omega)
  refine ⟨h1, ?_⟩
  have hrot : wordInv [letA, letBInv] ~r [letAInv, letB] := by
    refine ⟨1, ?_⟩
    simp [wordInv_def, letterInv_letA, letterInv_letBInv]
  rw [← curveOfWord_eq_of_isRotated hrot, curveOfWord_def, evalFreeWord_wordInv, map_inv,
    geodesicLength_mk, Subgroup.coe_inv,
    Matrix.ProjectiveSpecialLinearGroup.translationLength_inv, ← geodesicLength_mk,
    ← curveOfWord_def, h1]

private lemma isomActCurve_r_three_eq_flipAll_of_isSimpleClosedGeodesic {w : List Letter}
    (h1 : IsSimpleClosedGeodesic (curveOfWord w))
    (h2 : IsSimpleClosedGeodesic (curveOfWord (w.map renFlipAll))) :
    isomActCurve (.r 3) (curveOfWord w) = curveOfWord (w.map renFlipAll) := by
  apply curveAb_injOn_simpleClosedGeodesic
  · exact (isSimpleClosedGeodesic_isomActCurve (.r 3) _).mpr h1
  · exact h2
  · have hr3 : (.r 3 : ModularTorusIsom) = .r 1 * (.r 1 * .r 1) := by decide
    rw [hr3, isomActCurve_mul, isomActCurve_mul,
      curveAb_isomActCurve_r_one, curveAb_isomActCurve_r_one, curveAb_isomActCurve_r_one,
      curveAb_curveOfWord_map]
    rcases h : curveAb (curveOfWord w) with ⟨p, q⟩
    simp only [renAb_def, renFlipAll_letA, renFlipAll_letB,
      letterAb_letAInv, letterAb_letBInv, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    ext
    · simp
    · simp; ring

/-- Exact trace and geodesic length formulas for all four mixed-sign curves
(`ab^{-nᵢ}, ba^{-nᵢ}, a⁻¹b^{nᵢ}, b⁻¹a^{nᵢ}`) associated to a necklace `ω ∈ NecklaceNPrime`. -/
theorem geodesicLength_posCurve_mixedSign {ns : List ℕ}
    (hnp : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime) :
    let ω := ((ns.map Int.ofNat : List ℤ) : Cycle ℤ)
    geodesicLength (posCurve renFlipB ω) = theta (wordMatrixLR ns) ∧
    geodesicLength (posCurve (renComp renSwapAB renFlipB) ω) =
      theta (wordMatrixLR ns) ∧
    geodesicLength (posCurve (renComp renFlipAll renFlipB) ω) =
      theta (wordMatrixLR ns) ∧
    geodesicLength
        (posCurve (renComp renFlipAll (renComp renSwapAB renFlipB)) ω) =
      theta (wordMatrixLR ns) := by
  set ω := ((ns.map Int.ofNat : List ℤ) : Cycle ℤ)
  have hmem : ω ∈ NecklaceN := necklaceNPrime_subset_necklaceN hnp
  have hne0 : ω ≠ (([0] : List ℤ) : Cycle ℤ) := (mem_necklaceNPrime_iff.mp hnp).2.1
  have hne : ns ≠ [] := fun h0 ↦ ne_nil_of_mem_necklaceN hmem (by simp [h0])
  have h1 : geodesicLength (posCurve renFlipB ω) = theta (wordMatrixLR ns) := by
    have htr_eq : ((wordSL ((posSmallVarWord ns).map renFlipB) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ).trace = wordTraceLR ns := by
      rw [wordTraceLR_def, ← conj_wordSL_flipB_posSmallVarWord ns]
      exact (trace_conj_inv_sl2 matR _).symm
    have h3le : 3 ≤ wordTraceLR ns := three_le_wordTraceLR hne
    rw [posCurve_ofList_nat]
    rw [geodesicLength_curveOfWord_eq_theta (w := (posSmallVarWord ns).map renFlipB) (by omega)]
    exact theta_eq_of_trace_eq (by rw [htr_eq, wordTraceLR_def])
  have hcomp : ∀ (τ σ : GenRenaming),
      posCurve (renComp τ σ) ω = curveOfWord (((posSmallVarWord ns).map σ).map τ) := fun τ σ ↦ by
    rw [posCurve_ofList_nat, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    exact renComp_apply τ σ x
  have h2 : geodesicLength (posCurve (renComp renSwapAB renFlipB) ω) =
      theta (wordMatrixLR ns) := by
    rw [hcomp, ← isomActCurve_sr_zero_curveOfWord, geodesicLength_isomActCurve,
      ← posCurve_ofList_nat, h1]
  have h3 : geodesicLength (posCurve (renComp renFlipAll renFlipB) ω) =
      theta (wordMatrixLR ns) := by
    have hs1 := isSimpleClosedGeodesic_posCurve hmem hne0 renFlipB
    have hs3 := isSimpleClosedGeodesic_posCurve hmem hne0 (renComp renFlipAll renFlipB)
    rw [posCurve_ofList_nat] at hs1
    rw [hcomp] at hs3 ⊢
    rw [← isomActCurve_r_three_eq_flipAll_of_isSimpleClosedGeodesic hs1 hs3,
      geodesicLength_isomActCurve, ← posCurve_ofList_nat, h1]
  have h4 : geodesicLength
      (posCurve (renComp renFlipAll (renComp renSwapAB renFlipB)) ω) =
      theta (wordMatrixLR ns) := by
    have hs2 := isSimpleClosedGeodesic_posCurve hmem hne0 (renComp renSwapAB renFlipB)
    have hs4 := isSimpleClosedGeodesic_posCurve hmem hne0
      (renComp renFlipAll (renComp renSwapAB renFlipB))
    rw [posCurve_ofList_nat] at hs2
    rw [hcomp] at hs4 ⊢
    rw [← isomActCurve_r_three_eq_flipAll_of_isSimpleClosedGeodesic hs2 hs4,
      geodesicLength_isomActCurve, ← posCurve_ofList_nat, h2]
  exact ⟨h1, h2, h3, h4⟩

/-- Exact trace and geodesic length formulas for all four same-sign curves
(`ab^{nᵢ}, ba^{nᵢ}, a⁻¹b^{-nᵢ}, b⁻¹a^{-nᵢ}`) associated to a necklace `ω ∈ NecklaceNPrime`,
matching `wordMatrixLR (ns.map (· - 1))` and `necklaceTrace (mapAddCycle (-1) ω)`. -/
theorem geodesicLength_posCurve_sameSign {ns : List ℕ}
    (hnp : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceNPrime) :
    let ω := ((ns.map Int.ofNat : List ℤ) : Cycle ℤ)
    geodesicLength (posCurve renId ω) = theta (wordMatrixLR (ns.map (· - 1))) ∧
    geodesicLength (posCurve renSwapAB ω) = theta (wordMatrixLR (ns.map (· - 1))) ∧
    geodesicLength (posCurve renFlipAll ω) = theta (wordMatrixLR (ns.map (· - 1))) ∧
    geodesicLength (posCurve (renComp renFlipAll renSwapAB) ω) =
      theta (wordMatrixLR (ns.map (· - 1))) ∧
    wordTraceLR (ns.map (· - 1)) = necklaceTrace (mapAddCycle (-1) ω) := by
  set ω := ((ns.map Int.ofNat : List ℤ) : Cycle ℤ)
  have hmem : ω ∈ NecklaceN := necklaceNPrime_subset_necklaceN hnp
  have hne0 : ω ≠ (([0] : List ℤ) : Cycle ℤ) := (mem_necklaceNPrime_iff.mp hnp).2.1
  have hne : ns ≠ [] := fun h0 ↦ ne_nil_of_mem_necklaceN hmem (by simp [h0])
  have hpos : ∀ n ∈ ns, 1 ≤ n := by
    intro n hn
    have hlt := pos_of_mem_necklaceNPrime hnp (Cycle.mem_coe_iff.mpr (List.mem_map_of_mem hn))
    change (0 : ℤ) < (n : ℤ) at hlt
    omega
  have hshift : mapAddCycle (-1) ω = (((ns.map (· - 1)).map Int.ofNat : List ℤ) : Cycle ℤ) := by
    rw [mapAddCycle_ofList, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro n hn
    have := hpos n hn
    simp only [Function.comp_apply, Int.ofNat_eq_natCast]
    omega
  have htr_shift : wordTraceLR (ns.map (· - 1)) = necklaceTrace (mapAddCycle (-1) ω) := by
    rw [hshift, necklaceTrace_ofList_nat]
  have hid_map : (posSmallVarWord ns).map renId = posSmallVarWord ns := by
    rw [show (renId : Letter → Letter) = id from funext renId_apply, List.map_id]
  have h1 : geodesicLength (posCurve renId ω) = theta (wordMatrixLR (ns.map (· - 1))) := by
    have htr_eq : ((wordSL (posSmallVarWord ns) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ).trace = wordTraceLR (ns.map (· - 1)) := by
      rw [← wordTraceRL_eq_wordTraceLR, wordTraceRL_def, ← conj_wordSL_posSmallVarWord hpos]
      exact (trace_conj_sl2 (matL⁻¹ * matX) _).symm
    have h3le : 3 ≤ wordTraceLR (ns.map (· - 1)) := three_le_wordTraceLR (by simp [hne])
    rw [posCurve_ofList_nat, hid_map]
    rw [geodesicLength_curveOfWord_eq_theta (w := posSmallVarWord ns) (by omega)]
    exact theta_eq_of_trace_eq (by rw [htr_eq, wordTraceLR_def])
  have h2 : geodesicLength (posCurve renSwapAB ω) =
      theta (wordMatrixLR (ns.map (· - 1))) := by
    rw [posCurve_ofList_nat, ← isomActCurve_sr_zero_curveOfWord, geodesicLength_isomActCurve]
    have h1' := h1
    rw [posCurve_ofList_nat, hid_map] at h1'
    exact h1'
  have h3 : geodesicLength (posCurve renFlipAll ω) =
      theta (wordMatrixLR (ns.map (· - 1))) := by
    have hs1 := isSimpleClosedGeodesic_posCurve hmem hne0 renId
    have hs3 := isSimpleClosedGeodesic_posCurve hmem hne0 renFlipAll
    rw [posCurve_ofList_nat, hid_map] at hs1
    rw [posCurve_ofList_nat] at hs3 ⊢
    rw [← isomActCurve_r_three_eq_flipAll_of_isSimpleClosedGeodesic hs1 hs3,
      geodesicLength_isomActCurve]
    have h1' := h1
    rw [posCurve_ofList_nat, hid_map] at h1'
    exact h1'
  have h4 : geodesicLength (posCurve (renComp renFlipAll renSwapAB) ω) =
      theta (wordMatrixLR (ns.map (· - 1))) := by
    have hcomp : posCurve (renComp renFlipAll renSwapAB) ω =
        curveOfWord (((posSmallVarWord ns).map renSwapAB).map renFlipAll) := by
      rw [posCurve_ofList_nat, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      exact renComp_apply renFlipAll renSwapAB x
    have hs2 := isSimpleClosedGeodesic_posCurve hmem hne0 renSwapAB
    have hs4 := isSimpleClosedGeodesic_posCurve hmem hne0
      (renComp renFlipAll renSwapAB)
    rw [posCurve_ofList_nat] at hs2
    rw [hcomp] at hs4 ⊢
    rw [← isomActCurve_r_three_eq_flipAll_of_isSimpleClosedGeodesic hs2 hs4,
      geodesicLength_isomActCurve, ← posCurve_ofList_nat, h2]
  exact ⟨h1, h2, h3, h4, htr_shift⟩


end

end Papers.arxiv_2501_15550
