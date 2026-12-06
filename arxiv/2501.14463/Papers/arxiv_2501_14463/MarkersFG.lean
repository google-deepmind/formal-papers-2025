module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.Markers
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finitely Generated Marker Theorem, Binomial-Flip Counting, and Section 3 Repairs

This module formalizes the finitely generated marker theorem from Section 3
(Proposition 3.7 and Proposition 3.14, lines 720–921) of Barbieri, Carrasco-Vargas, and
Rivera-Burgos, *"The automorphism group of a strongly irreducible subshift on a group"*
(`arXiv:2501.14463`), together with explicit counterexamples and exact sharp repairs for all five
Section 3 proof discrepancies, under standard Lean axioms.

## Main declarations

* Right-stabilizer subgroup `rightFixSubgroup`, `fixSubgroup_le_rightFixSubgroup`,
  `rightFixSubgroup_subset_const`, `eq_fixSubgroup_of_forall_conj_mem_rightFixSubgroup`,
  `exists_conj_not_mem_rightFixSubgroup_wordBall`, `IsRightFixWitness`, and
  `exists_rightFixWitness_wordBall`.
* Explicit formal counterexamples: `not_long_range_disjoint_midpoint_freeGroup`,
  `not_mid_range_embed_int`, `not_mid_range_shift_non_overlapping_freeGroup`,
  `not_short_range_proof_perm3`, and `not_short_range_radius_eq`.
* Unified binomial-flip counting bound `ncard_isGOverlapping_wordRing_le` with `markerConst` and
  `markerDivisor` (used in `MarkersGeneral.lean` to derive the repaired range lemmas,
  `prop_non_overlapping_multiuso`, `thm_markers_for_G_fg`, and `thm_markers`).

## Formalization Notes

* `main.tex:788` (Lemma 3.11): in non-abelian groups `|g| > 2r` does not imply
  `g⁻¹ * f ∉ h • B(r)` for `f ∈ h • B(r)` (`not_long_range_disjoint_midpoint_freeGroup`).
* `main.tex:844` (Lemma 3.12): `|g₁| = 3r` puts points of `g₁ • B(2r)` on the sphere
  of radius `r`, outside the half-open annulus `B(r, 5r)` (`not_mid_range_embed_int`).
* `main.tex:844-846` (Lemma 3.12): left-translating a non-`g`-overlapping pattern by
  `g₁` yields non-`(g₁ * g * g₁⁻¹)`-overlapping rather than non-`g`-overlapping
  (`not_mid_range_shift_non_overlapping_freeGroup`).
* `main.tex:862-866` (Lemma 3.13): shifting `x` to place `x(g) ≠ x(1)` conjugates
  `g`; elements of `rightFixSubgroup X \ fixSubgroup X` can make every pattern in `L_{K^3}(X)`
  `g`-overlapping (`not_short_range_proof_perm3`).
* `main.tex:881` (Proposition 3.7): taking `|h| = 5r + k + 8k|K^3|` allows
  `h • B(8k|K^3|)` to touch sphere `5r + k` and `(h • B(8k|K^3|)) * K` to intersect `B(r, 5r)`
  (`not_short_range_radius_eq`).
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Right-stabilizer subgroup and word-ball conjugacy escape -/

section RightFix

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- Right-stabilizer subgroup `{t : G | ∀ x ∈ X, x t = x 1}` of a `G`-subshift `X`. -/
@[nolint defsWithUnderscore]
def rightFixSubgroup (X : MulSubshift A G) : Subgroup G where
  carrier := {t : G | ∀ x ∈ X, x t = x 1}
  mul_mem' {a b} ha hb x hx := by
    have hya : leftShift a⁻¹ x ∈ X := mem_mulSubshift_leftShift_iff.mpr hx
    have h1 := hb (leftShift a⁻¹ x) hya
    simp only [leftShift_apply, inv_inv, mul_one] at h1
    exact h1.trans (ha x hx)
  one_mem' _ _ := rfl
  inv_mem' {a} ha x hx := by
    have hya : leftShift a x ∈ X := mem_mulSubshift_leftShift_iff.mpr hx
    have h1 := ha (leftShift a x) hya
    simp only [leftShift_apply, inv_mul_cancel, mul_one] at h1
    exact h1.symm

/-- Membership characterization for `rightFixSubgroup X`. -/
@[simp]
theorem mem_rightFixSubgroup_iff {X : MulSubshift A G} {t : G} :
    t ∈ rightFixSubgroup X ↔ ∀ x ∈ X, x t = x 1 := Iff.rfl

/-- Every element of `fixSubgroup X` belongs to `rightFixSubgroup X`. -/
theorem fixSubgroup_le_rightFixSubgroup (X : MulSubshift A G) :
    fixSubgroup X ≤ rightFixSubgroup X := by
  intro t ht
  rw [mem_rightFixSubgroup_iff]
  intro x hx
  have hfix : leftShift t⁻¹ x = x := mem_fixSubgroup_iff.mp ((fixSubgroup X).inv_mem ht) x hx
  simpa using congrFun hfix 1

/-- For any non-trivial strongly irreducible subshift `X` with constant `K`,
`rightFixSubgroup X` is contained in `K`. -/
theorem rightFixSubgroup_subset_const {X : MulSubshift A G} {K : Finset G}
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K) :
    (rightFixSubgroup X : Set G) ⊆ (K : Set G) := by
  intro t ht
  by_contra htK
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := exists_ne_mem_lang_singleton_of_isNonTrivialSubshift hnt
  have hdisj : ∀ s ∈ ({1} : Finset G), ∀ k ∈ K, s * k ∉ ({t} : Finset G) := by
    intro s hs k hk hm
    rw [Finset.mem_singleton.mp hs, one_mul, Finset.mem_singleton] at hm
    exact htK (hm ▸ hk)
  let q₂ : ({t} : Finset G) → A := fun _ ↦ p₂ ⟨1, Finset.mem_singleton_self 1⟩
  have hq₂ : q₂ ∈ lang X {t} := by
    obtain ⟨y, hy, hyres⟩ := mem_lang_iff.mp hp₂
    refine mem_lang_iff.mpr ⟨leftShift t y, mem_mulSubshift_leftShift_iff.mpr hy, funext fun u ↦ ?_⟩
    obtain hu : u.1 = t := Finset.mem_singleton.mp u.2
    have hval := congrFun hyres ⟨1, Finset.mem_singleton_self 1⟩
    simp [q₂, hu, ← hval]
  obtain ⟨x, hxX, hx1, hxt⟩ :=
    isStronglyIrreducibleWith_iff.mp hSI {1} {t} hdisj p₁ hp₁ q₂ hq₂
  have hx1' : x 1 = p₁ ⟨1, Finset.mem_singleton_self 1⟩ := by
    simpa using congrFun hx1 ⟨1, by simp⟩
  have hxt' : x t = p₂ ⟨1, Finset.mem_singleton_self 1⟩ := by
    simpa [q₂] using congrFun hxt ⟨t, by simp⟩
  exact hne (hx1'.symm.trans ((mem_rightFixSubgroup_iff.mp ht x hxX).symm.trans hxt'))

/-- An element `a : G` lies in `fixSubgroup X` if and only if every conjugate `w⁻¹ * a * w`
lies in `rightFixSubgroup X`. -/
theorem mem_fixSubgroup_iff_forall_conj_mem_rightFixSubgroup {X : MulSubshift A G} {a : G} :
    a ∈ fixSubgroup X ↔ ∀ w : G, w⁻¹ * a * w ∈ rightFixSubgroup X := by
  constructor
  · intro ha w
    have hconj : w⁻¹ * a * w ∈ fixSubgroup X := by
      simpa [mul_assoc] using (fixSubgroup_normal X).conj_mem a ha w⁻¹
    exact fixSubgroup_le_rightFixSubgroup X hconj
  · intro hconj
    rw [mem_fixSubgroup_iff]
    intro x hx
    funext u
    have hy : leftShift (a⁻¹ * u)⁻¹ x ∈ X := mem_mulSubshift_leftShift_iff.mpr hx
    have hev := mem_rightFixSubgroup_iff.mp (hconj (a⁻¹ * u)) (leftShift (a⁻¹ * u)⁻¹ x) hy
    simp only [leftShift_apply, inv_inv, mul_one] at hev
    have harg : (a⁻¹ * u) * ((a⁻¹ * u)⁻¹ * a * (a⁻¹ * u)) = u := by group
    rw [harg] at hev
    rw [leftShift_apply]
    exact hev.symm

/-- `rightFixSubgroup X` coincides with `fixSubgroup X` whenever every conjugate of every element
of `rightFixSubgroup X` remains in `rightFixSubgroup X`. -/
theorem eq_fixSubgroup_of_forall_conj_mem_rightFixSubgroup {X : MulSubshift A G}
    (hconj : ∀ a ∈ rightFixSubgroup X, ∀ w : G, w⁻¹ * a * w ∈ rightFixSubgroup X) :
    rightFixSubgroup X = fixSubgroup X :=
  le_antisymm
    (fun a ha ↦ mem_fixSubgroup_iff_forall_conj_mem_rightFixSubgroup.mpr (hconj a ha))
    (fixSubgroup_le_rightFixSubgroup X)

/-- Conjugacy escape in a finitely generated strongly irreducible subshift: for every element
`a ∈ rightFixSubgroup X \ fixSubgroup X`, there exists `s ∈ Group.wordBall S (K.card - 1)` such
that `s⁻¹ * a * s ∉ rightFixSubgroup X`. -/
theorem exists_conj_not_mem_rightFixSubgroup_wordBall [DecidableEq G] {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {X : MulSubshift A G} {K : Finset G}
    (hSI : IsStronglyIrreducibleWith X K) {a : G} (ha_rf : a ∈ rightFixSubgroup X)
    (ha_nf : a ∉ fixSubgroup X) :
    ∃ s ∈ Group.wordBall S (K.card - 1), s⁻¹ * a * s ∉ rightFixSubgroup X := by
  classical
  have hnt : IsNonTrivialSubshift X := by
    rw [mem_fixSubgroup_iff] at ha_nf
    push Not at ha_nf
    obtain ⟨x, hx, hne⟩ := ha_nf
    exact isNonTrivialSubshift_iff.mpr ⟨leftShift a x, mem_mulSubshift_leftShift_iff.mpr hx,
      x, hx, hne⟩
  have hsubK : (rightFixSubgroup X : Set G) ⊆ (K : Set G) := rightFixSubgroup_subset_const hnt hSI
  have h1K : (1 : G) ∈ K := hsubK (rightFixSubgroup X).one_mem
  have haK : a ∈ K := hsubK ha_rf
  have ha1 : a ≠ 1 := fun h1 ↦ ha_nf (h1 ▸ (fixSubgroup X).one_mem)
  have hK2 : 2 ≤ K.card := Finset.one_lt_card.mpr ⟨1, h1K, a, haK, ha1.symm⟩
  by_contra hnot
  push Not at hnot
  let C : ℕ → Finset G := fun n ↦ (Group.wordBall S n).image (fun w ↦ w⁻¹ * a * w)
  have hC_rf : ∀ n ≤ K.card - 1, ∀ u ∈ C n, u ∈ rightFixSubgroup X := by
    intro n hn u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    exact hnot w (Group.wordBall_mono hn hw)
  have h1notC : ∀ n : ℕ, (1 : G) ∉ C n := by
    intro n h1C
    rcases Finset.mem_image.mp h1C with ⟨w, _, hw⟩
    have ha_eq : a = 1 := by
      calc a = w * (w⁻¹ * a * w) * w⁻¹ := by group
        _ = w * 1 * w⁻¹ := by rw [hw]
        _ = 1 := by simp
    exact ha1 ha_eq
  have hC_card_le : ∀ n ≤ K.card - 1, (C n).card ≤ K.card - 1 := by
    intro n hn
    have hsub_erase : C n ⊆ K.erase 1 := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun hu1 ↦ h1notC n (hu1 ▸ hu), hsubK (hC_rf n hn u hu)⟩
    simpa [Finset.card_erase_of_mem h1K] using Finset.card_le_card hsub_erase
  have hC_mono : ∀ {m n : ℕ}, m ≤ n → C m ⊆ C n := fun hmn ↦
    Finset.image_subset_image (Group.wordBall_mono hmn)
  have hC0 : (C 0).card = 1 := by
    simp [C, Group.wordBall_zero]
  have hex_eq : ∃ n < K.card - 1, C n = C (n + 1) := by
    by_contra hstrict
    push Not at hstrict
    have hlb : ∀ n ≤ K.card - 1, n + 1 ≤ (C n).card := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        have hlt : (C k).card < (C (k + 1)).card := by
          by_contra hle
          have hcard_eq : (C (k + 1)).card ≤ (C k).card := not_lt.mp hle
          exact hstrict k (by omega) (Finset.eq_of_subset_of_card_le (hC_mono (Nat.le_succ k))
            hcard_eq)
        have ih' := ih (by omega)
        omega
    have hbad := hlb (K.card - 1) le_rfl
    have htop := hC_card_le (K.card - 1) le_rfl
    omega
  obtain ⟨n, hn, hCeq⟩ := hex_eq
  have hstep : ∀ u ∈ C n, ∀ s ∈ Group.wordBall S 1, s⁻¹ * u * s ∈ C n := by
    intro u hu s hs
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    have hws : w * s ∈ Group.wordBall S (n + 1) := by
      rw [Group.wordBall_add]
      exact Finset.mul_mem_mul hw hs
    have hmem : (w * s)⁻¹ * a * (w * s) ∈ C (n + 1) :=
      Finset.mem_image.mpr ⟨w * s, hws, rfl⟩
    rw [← hCeq] at hmem
    simpa [mul_assoc] using hmem
  have hall_ball : ∀ m : ℕ, ∀ w ∈ Group.wordBall S m, w⁻¹ * a * w ∈ C n := by
    intro m
    induction m with
    | zero =>
      intro w hw
      rw [Group.wordBall_zero, Finset.mem_singleton] at hw
      subst hw
      have h0 : a ∈ C 0 := Finset.mem_image.mpr ⟨1, Group.one_mem_wordBall S 0, by simp⟩
      simpa using hC_mono (Nat.zero_le n) h0
    | succ m ih =>
      intro w hw
      rw [Group.wordBall_add] at hw
      rcases Finset.mem_mul.mp hw with ⟨w₁, hw₁, s, hs, rfl⟩
      have h1 : w₁⁻¹ * a * w₁ ∈ C n := ih w₁ hw₁
      simpa [mul_assoc] using hstep _ h1 s hs
  have hall_conj : ∀ w : G, w⁻¹ * a * w ∈ rightFixSubgroup X := fun w ↦ by
    have hw : w ∈ Group.wordBall S (Group.wordLength (S : Set G) w) :=
      Group.mem_wordBall_iff.mpr ⟨hS.closure_eq_top ▸ Subgroup.mem_top w, le_rfl⟩
    exact hC_rf n (by omega) _ (hall_ball _ w hw)
  exact ha_nf (mem_fixSubgroup_iff_forall_conj_mem_rightFixSubgroup.mpr hall_conj)

/-- Finite symmetric witness set `W` containing `1` that conjugates every element of
`(rightFixSubgroup X ∩ K) \ fixSubgroup X` out of `rightFixSubgroup X`. -/
@[nolint defsWithUnderscore]
def IsRightFixWitness (X : MulSubshift A G) (K W : Finset G) : Prop :=
  (1 : G) ∈ W ∧ (∀ w ∈ W, w⁻¹ ∈ W) ∧
    ∀ a ∈ rightFixSubgroup X, a ∈ K → a ∉ fixSubgroup X →
      ∃ s ∈ W, s⁻¹ * a * s ∉ rightFixSubgroup X

/-- Definitional expansion of `IsRightFixWitness`. -/
theorem isRightFixWitness_def (X : MulSubshift A G) (K W : Finset G) :
    IsRightFixWitness X K W = ((1 : G) ∈ W ∧ (∀ w ∈ W, w⁻¹ ∈ W) ∧
      ∀ a ∈ rightFixSubgroup X, a ∈ K → a ∉ fixSubgroup X →
        ∃ s ∈ W, s⁻¹ * a * s ∉ rightFixSubgroup X) := (rfl)

/-- Logical characterization of `IsRightFixWitness`. -/
@[simp]
theorem isRightFixWitness_iff {X : MulSubshift A G} {K W : Finset G} :
    IsRightFixWitness X K W ↔ (1 : G) ∈ W ∧ (∀ w ∈ W, w⁻¹ ∈ W) ∧
      ∀ a ∈ rightFixSubgroup X, a ∈ K → a ∉ fixSubgroup X →
        ∃ s ∈ W, s⁻¹ * a * s ∉ rightFixSubgroup X := Iff.rfl

/-- Every non-trivial strongly irreducible subshift `X` on a finitely generated group admits a
symmetric right-fix witness set `W ⊆ Group.wordBall S (K.card - 1)` of size `≤ 2 * K.card + 1`. -/
theorem exists_rightFixWitness_wordBall [DecidableEq G] {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {X : MulSubshift A G} {K : Finset G}
    (_ : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K) :
    ∃ W : Finset G,
      IsRightFixWitness X K W ∧ W ⊆ Group.wordBall S (K.card - 1) ∧ W.card ≤ 2 * K.card + 1 := by
  classical
  let bad := K.filter (fun a ↦ a ∈ rightFixSubgroup X ∧ a ∉ fixSubgroup X)
  have hex : ∀ a ∈ bad, ∃ s ∈ Group.wordBall S (K.card - 1), s⁻¹ * a * s ∉ rightFixSubgroup X := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    exact exists_conj_not_mem_rightFixSubgroup_wordBall hS hSI ha'.1 ha'.2
  let W₀ : Finset G := bad.attach.image (fun a ↦ (hex a.1 a.2).choose)
  let W : Finset G := insert 1 (W₀ ∪ W₀⁻¹)
  refine ⟨W, isRightFixWitness_iff.mpr ⟨Finset.mem_insert_self 1 _, ?_, ?_⟩, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · rw [inv_one]; exact Finset.mem_insert_self 1 _
    · rcases Finset.mem_union.mp hw' with hw₀ | hwinv
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_inv.mpr (by simpa using hw₀)))
      · rcases Finset.mem_inv.mp hwinv with ⟨u, hu, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa using hu))
  · intro a ha_rf haK ha_nf
    have ha_bad : a ∈ bad := Finset.mem_filter.mpr ⟨haK, ha_rf, ha_nf⟩
    refine ⟨(hex a ha_bad).choose, ?_, (hex a ha_bad).choose_spec.2⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨a, ha_bad⟩, Finset.mem_attach _ _, rfl⟩))
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact Group.one_mem_wordBall S (K.card - 1)
    · rcases Finset.mem_union.mp hw' with hw₀ | hwinv
      · rcases Finset.mem_image.mp hw₀ with ⟨⟨a, ha⟩, _, rfl⟩
        exact (hex a ha).choose_spec.1
      · rcases Finset.mem_inv.mp hwinv with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hu with ⟨⟨a, ha⟩, _, rfl⟩
        have hmem := (hex a ha).choose_spec.1
        rw [Group.mem_wordBall_iff] at hmem ⊢
        exact ⟨Subgroup.inv_mem _ hmem.1, by simpa [Group.wordLength_inv] using hmem.2⟩
  · have hW₀ : W₀.card ≤ K.card := by
      calc W₀.card ≤ bad.attach.card := Finset.card_image_le
        _ = bad.card := Finset.card_attach
        _ ≤ K.card := Finset.card_filter_le _ _
    calc W.card ≤ (W₀ ∪ W₀⁻¹).card + 1 := Finset.card_insert_le _ _
      _ ≤ (W₀.card + (W₀⁻¹).card) + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ = 2 * W₀.card + 1 := by rw [Finset.card_inv, two_mul]
      _ ≤ 2 * K.card + 1 := by omega

end RightFix

/-! ### 2. Formal counterexamples for Section 3 -/

section Section3Counterexamples

private abbrev intSymmFinset : Finset (Multiplicative ℤ) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}

private theorem isSymmetricGeneratingSet_intSymmFinset :
    Group.IsSymmetricGeneratingSet (intSymmFinset : Set (Multiplicative ℤ)) := by
  have heq : (intSymmFinset : Set (Multiplicative ℤ)) = Group.intSymmetricGenSet := by
    ext x
    simp [intSymmFinset, Group.mem_intSymmetricGenSet]
  rw [heq]
  exact Group.isSymmetricGeneratingSet_intSymmetricGenSet

private theorem wordLength_intSymmFinset (x : Multiplicative ℤ) :
    Group.wordLength (intSymmFinset : Set (Multiplicative ℤ)) x =
      (Multiplicative.toAdd x).natAbs := by
  have hgen := isSymmetricGeneratingSet_intSymmFinset.closure_eq_top
  have hmem1 : Multiplicative.ofAdd (1 : ℤ) ∈ Group.symmUnit (intSymmFinset : Set _) :=
    Group.subset_symmUnit _ (by simp [intSymmFinset])
  have hmemm1 : Multiplicative.ofAdd (-1 : ℤ) ∈ Group.symmUnit (intSymmFinset : Set _) :=
    Group.subset_symmUnit _ (by simp [intSymmFinset])
  have hle : Group.wordLength (intSymmFinset : Set (Multiplicative ℤ)) x ≤
      (Multiplicative.toAdd x).natAbs := by
    apply Group.wordLength_le_of_mem_symmUnit_pow
    have hpow : ∀ (a : Multiplicative ℤ) (n : ℕ),
        a ∈ Group.symmUnit (intSymmFinset : Set (Multiplicative ℤ)) →
        a ^ n ∈ Group.symmUnit (intSymmFinset : Set (Multiplicative ℤ)) ^ n := by
      intro a n ha
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact Set.mul_mem_mul ih ha
    rcases le_total 0 (Multiplicative.toAdd x) with hpos | hneg
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos
      have hnat : (Multiplicative.toAdd x).natAbs = n := by omega
      have hxeq : x = Multiplicative.ofAdd (1 : ℤ) ^ n := by
        apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd x = (n : ℕ) • (1 : ℤ)
        rw [nsmul_eq_mul, mul_one, hn]
      rw [hnat, hxeq]
      exact hpow _ n hmem1
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hneg)
      have hnat : (Multiplicative.toAdd x).natAbs = n := by omega
      have hxeq : x = Multiplicative.ofAdd (-1 : ℤ) ^ n := by
        apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd x = (n : ℕ) • (-1 : ℤ)
        rw [nsmul_eq_mul, mul_neg_one]
        omega
      rw [hnat, hxeq]
      exact hpow _ n hmemm1
  have hge : (Multiplicative.toAdd x).natAbs ≤
      Group.wordLength (intSymmFinset : Set (Multiplicative ℤ)) x := by
    have hpow_le : ∀ k : ℕ, ∀ y ∈ Group.symmUnit (intSymmFinset : Set (Multiplicative ℤ)) ^ k,
        (Multiplicative.toAdd y).natAbs ≤ k := by
      intro k
      induction k with
      | zero =>
        intro y hy
        rw [pow_zero, Set.mem_one] at hy
        subst hy
        simp
      | succ k ih =>
        intro y hy
        rw [pow_succ] at hy
        rcases Set.mem_mul.mp hy with ⟨u, hu, s, hs, rfl⟩
        have hu_le := ih u hu
        have hs_le : (Multiplicative.toAdd s).natAbs ≤ 1 := by
          rcases Group.mem_symmUnit_iff.mp hs with hsS | hsInv | rfl
          · simp only [Finset.mem_coe, intSymmFinset, Finset.mem_insert,
              Finset.mem_singleton] at hsS
            rcases hsS with rfl | rfl <;> decide
          · simp only [Finset.mem_coe, intSymmFinset, Finset.mem_insert,
              Finset.mem_singleton] at hsInv
            rcases hsInv with h1 | hm1
            · rw [inv_eq_iff_eq_inv.mp h1]; decide
            · rw [inv_eq_iff_eq_inv.mp hm1]; decide
          · simp
        rw [toAdd_mul]
        omega
    exact hpow_le _ x (Group.mem_symmUnit_pow_wordLength hgen x)
  exact le_antisymm hle hge

private abbrev f2SymmFinset : Finset (FreeGroup Bool) :=
  {FreeGroup.of false, (FreeGroup.of false)⁻¹, FreeGroup.of true, (FreeGroup.of true)⁻¹}

private theorem isSymmetricGeneratingSet_f2SymmFinset :
    Group.IsSymmetricGeneratingSet (f2SymmFinset : Set (FreeGroup Bool)) := by
  refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · ext x
    simp only [Set.mem_inv, Finset.mem_coe, f2SymmFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (h | h | h | h)
    · exact Or.inr (Or.inl (by rw [inv_eq_iff_eq_inv.mp h]))
    · exact Or.inl (by rw [inv_eq_iff_eq_inv.mp h, inv_inv])
    · exact Or.inr (Or.inr (Or.inr (by rw [inv_eq_iff_eq_inv.mp h])))
    · exact Or.inr (Or.inr (Or.inl (by rw [inv_eq_iff_eq_inv.mp h, inv_inv])))
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inl (by rw [h, inv_inv])
    · exact Or.inr (Or.inr (Or.inr (by rw [h])))
    · exact Or.inr (Or.inr (Or.inl (by rw [h, inv_inv])))
  · suffices hmem : ∀ y : FreeGroup Bool, y ∈ Subgroup.closure (f2SymmFinset : Set (FreeGroup Bool))
      from hmem x
    intro y
    induction y using FreeGroup.induction_on with
    | one => exact Subgroup.one_mem _
    | of b =>
      apply Subgroup.subset_closure
      cases b <;> simp [f2SymmFinset]
    | inv_of b ih => exact Subgroup.inv_mem _ ih
    | mul _ _ ih1 ih2 => exact Subgroup.mul_mem _ ih1 ih2

private theorem wordLength_f2SymmFinset (x : FreeGroup Bool) :
    Group.wordLength (f2SymmFinset : Set (FreeGroup Bool)) x = FreeGroup.norm x := by
  have hgen := isSymmetricGeneratingSet_f2SymmFinset.closure_eq_top
  have hge : FreeGroup.norm x ≤ Group.wordLength (f2SymmFinset : Set (FreeGroup Bool)) x := by
    have hpow_le : ∀ k : ℕ, ∀ y ∈ Group.symmUnit (f2SymmFinset : Set (FreeGroup Bool)) ^ k,
        FreeGroup.norm y ≤ k := by
      intro k
      induction k with
      | zero =>
        intro y hy
        rw [pow_zero, Set.mem_one] at hy
        subst hy
        simp
      | succ k ih =>
        intro y hy
        rw [pow_succ] at hy
        rcases Set.mem_mul.mp hy with ⟨u, hu, s, hs, rfl⟩
        have hs_le : FreeGroup.norm s ≤ 1 := by
          rcases Group.mem_symmUnit_iff.mp hs with hsS | hsInv | rfl
          · simp only [Finset.mem_coe, f2SymmFinset, Finset.mem_insert,
              Finset.mem_singleton] at hsS
            rcases hsS with rfl | rfl | rfl | rfl <;>
              simp [FreeGroup.norm_of, FreeGroup.norm_inv_eq]
          · simp only [Finset.mem_coe, f2SymmFinset, Finset.mem_insert,
              Finset.mem_singleton] at hsInv
            rcases hsInv with h1 | h2 | h3 | h4
            · rw [← FreeGroup.norm_inv_eq, h1, FreeGroup.norm_of]
            · rw [← FreeGroup.norm_inv_eq, h2, FreeGroup.norm_inv_eq, FreeGroup.norm_of]
            · rw [← FreeGroup.norm_inv_eq, h3, FreeGroup.norm_of]
            · rw [← FreeGroup.norm_inv_eq, h4, FreeGroup.norm_inv_eq, FreeGroup.norm_of]
          · simp
        exact (FreeGroup.norm_mul_le u s).trans (Nat.add_le_add (ih u hu) hs_le)
    exact hpow_le _ x (Group.mem_symmUnit_pow_wordLength hgen x)
  have hle : Group.wordLength (f2SymmFinset : Set (FreeGroup Bool)) x ≤ FreeGroup.norm x := by
    apply Group.wordLength_le_of_mem_symmUnit_pow
    let w : List (FreeGroup Bool) :=
      x.toWord.map (fun p ↦ if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹)
    refine Monoid.mem_pow_iff_exists_isWordOver.mpr
      ⟨w, ⟨fun s hs ↦ ?_, ?_⟩, by simp [w, FreeGroup.norm]⟩
    · rcases List.mem_map.mp hs with ⟨⟨b, sign⟩, _, rfl⟩
      apply Group.subset_symmUnit
      cases b <;> cases sign <;> simp [f2SymmFinset]
    · have hprod : ∀ l : List (Bool × Bool),
          (l.map fun p ↦ if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹).prod =
            FreeGroup.mk l := by
        intro l
        induction l with
        | nil => simp; rfl
        | cons p l ih =>
          rw [List.map_cons, List.prod_cons, ih]
          rcases p with ⟨b, _ | _⟩
          · change FreeGroup.mk [(b, false)] * FreeGroup.mk l = FreeGroup.mk ((b, false) :: l)
            rw [FreeGroup.mul_mk]; rfl
          · change FreeGroup.mk [(b, true)] * FreeGroup.mk l = FreeGroup.mk ((b, true) :: l)
            rw [FreeGroup.mul_mk]; rfl
      rw [hprod, FreeGroup.mk_toWord]
  exact le_antisymm hle hge

/-- Counterexample to `main.tex:788` (Lemma 3.11): on `FreeGroup Bool` with standard
generators `S`, `r = 4`, `g = a^60 * b * a^(-60)`, and `h = a^60 * b`, we have `g ∈ B(8, 152)`
and `h • B(4) ⊆ B(24, 148) ∩ g • B(24, 148)`, yet `h ∈ h • B(4)` and `g⁻¹ * h ∈ h • B(4)`. -/
theorem not_long_range_disjoint_midpoint_freeGroup :
    let S : Finset (FreeGroup Bool) :=
      {FreeGroup.of false, (FreeGroup.of false)⁻¹, FreeGroup.of true, (FreeGroup.of true)⁻¹}
    ∃ g h : FreeGroup Bool,
      Group.IsSymmetricGeneratingSet (S : Set (FreeGroup Bool)) ∧
      g ∈ wordRing S (2 * 4) (38 * 4) ∧
      (∀ x ∈ Group.wordBall S 4,
        h * x ∈ wordRing S (6 * 4) (37 * 4) ∧
        g⁻¹ * (h * x) ∈ wordRing S (6 * 4) (37 * 4)) ∧
      h ∈ h • Group.wordBall S 4 ∧
      g⁻¹ * h ∈ h • Group.wordBall S 4 := by
  let a : FreeGroup Bool := FreeGroup.of false
  let b : FreeGroup Bool := FreeGroup.of true
  let g : FreeGroup Bool := a ^ (60 : ℤ) * b * a ^ (-60 : ℤ)
  let h : FreeGroup Bool := a ^ (60 : ℤ) * b
  refine ⟨g, h, isSymmetricGeneratingSet_f2SymmFinset, ?_, ?_, ?_, ?_⟩
  · have hgnorm : FreeGroup.norm g = 121 := by decide
    rw [mem_wordRing_iff_of_closure_eq_top isSymmetricGeneratingSet_f2SymmFinset.closure_eq_top,
      wordLength_f2SymmFinset, hgnorm]
    omega
  · intro x hx
    rw [Group.mem_wordBall_iff, wordLength_f2SymmFinset] at hx
    have hx_le : FreeGroup.norm x ≤ 4 := hx.2
    have hnorm_h : FreeGroup.norm h = 61 := by decide
    have hginvh : g⁻¹ * h = a ^ (60 : ℤ) := by dsimp [g, h]; group
    have hnorm_gh : FreeGroup.norm (g⁻¹ * h) = 60 := by rw [hginvh]; decide
    have hgen := isSymmetricGeneratingSet_f2SymmFinset.closure_eq_top
    rw [mem_wordRing_iff_of_closure_eq_top hgen, mem_wordRing_iff_of_closure_eq_top hgen,
      ← mul_assoc, wordLength_f2SymmFinset, wordLength_f2SymmFinset]
    have h1 : FreeGroup.norm h ≤ FreeGroup.norm (h * x) + FreeGroup.norm x := by
      have := FreeGroup.norm_mul_le (h * x) x⁻¹
      simpa [FreeGroup.norm_inv_eq] using this
    have h2 : FreeGroup.norm (h * x) ≤ FreeGroup.norm h + FreeGroup.norm x :=
      FreeGroup.norm_mul_le h x
    have h3 : FreeGroup.norm (g⁻¹ * h) ≤ FreeGroup.norm (g⁻¹ * h * x) + FreeGroup.norm x := by
      have := FreeGroup.norm_mul_le (g⁻¹ * h * x) x⁻¹
      simpa [FreeGroup.norm_inv_eq] using this
    have h4 : FreeGroup.norm (g⁻¹ * h * x) ≤ FreeGroup.norm (g⁻¹ * h) + FreeGroup.norm x :=
      FreeGroup.norm_mul_le (g⁻¹ * h) x
    omega
  · refine Finset.mem_smul_finset.mpr ⟨1, Group.one_mem_wordBall _ _, by simp⟩
  · refine Finset.mem_smul_finset.mpr ⟨b⁻¹, ?_, ?_⟩
    · rw [Group.mem_wordBall_iff, wordLength_f2SymmFinset, FreeGroup.norm_inv_eq, FreeGroup.norm_of]
      exact ⟨isSymmetricGeneratingSet_f2SymmFinset.closure_eq_top ▸ Subgroup.mem_top _, by decide⟩
    · simp only [smul_eq_mul, g, h]
      group

/-- Counterexample to `main.tex:844` (Lemma 3.12): on `Multiplicative ℤ`, for every
`r ≥ 1` and every `g₁`, the translate `g₁ • B(2r)` is never contained in `B(r, 5r)`. -/
theorem not_mid_range_embed_int :
    let S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}
    Group.IsSymmetricGeneratingSet (S : Set (Multiplicative ℤ)) ∧
    ∀ r : ℕ, 1 ≤ r → ∀ g₁ : Multiplicative ℤ,
      ¬ (∀ u ∈ Group.wordBall S (2 * r), g₁ * u ∈ wordRing S r (5 * r)) := by
  refine ⟨isSymmetricGeneratingSet_intSymmFinset, fun r hr g₁ hall ↦ ?_⟩
  have hgen := isSymmetricGeneratingSet_intSymmFinset.closure_eq_top
  let a : ℤ := Multiplicative.toAdd g₁
  have hchk : ∀ u : ℤ, u.natAbs ≤ 2 * r →
      r < (a + u).natAbs ∧ (a + u).natAbs ≤ 5 * r := by
    intro u hu
    have h0 := hall (Multiplicative.ofAdd u) (by
      rw [Group.mem_wordBall_iff, wordLength_intSymmFinset]
      exact ⟨hgen ▸ Subgroup.mem_top _, by simpa⟩)
    rw [mem_wordRing_iff_of_closure_eq_top hgen, wordLength_intSymmFinset] at h0
    have hsum : Multiplicative.toAdd (g₁ * Multiplicative.ofAdd u) = a + u := rfl
    rwa [hsum] at h0
  rcases le_or_gt a.natAbs (2 * r) with hle2 | hgt2
  · have := hchk (-a) (by simpa using hle2); omega
  · rcases le_or_gt a.natAbs (3 * r) with hle3 | hgt3
    · have := hchk (if 0 ≤ a then -(2 * r : ℤ) else (2 * r : ℤ))
        (by split_ifs <;> omega)
      split_ifs at this <;> omega
    · have := hchk (if 0 ≤ a then (2 * r : ℤ) else -(2 * r : ℤ))
        (by split_ifs <;> omega)
      split_ifs at this <;> omega

/-- Counterexample to `main.tex:844-846` (Lemma 3.12): on `FreeGroup Bool`, shifting a
non-`a`-overlapping pattern `p₁` by `b^7` produces `shiftPat (b^7) p₁`, which is vacuously
`a`-overlapping because `(b^7) • B(4)` is disjoint from `a • ((b^7) • B(4))`. -/
theorem not_mid_range_shift_non_overlapping_freeGroup :
    let S : Finset (FreeGroup Bool) :=
      {FreeGroup.of false, (FreeGroup.of false)⁻¹, FreeGroup.of true, (FreeGroup.of true)⁻¹}
    let a : FreeGroup Bool := FreeGroup.of false
    let b : FreeGroup Bool := FreeGroup.of true
    ∃ p₁ ∈ lang (⊤ : MulSubshift Bool (FreeGroup Bool)) (Group.wordBall S 4),
      ¬ IsGOverlapping a p₁ ∧ IsGOverlapping a (shiftPat (b ^ 7) p₁) := by
  let a : FreeGroup Bool := FreeGroup.of false
  let b : FreeGroup Bool := FreeGroup.of true
  let F := Group.wordBall f2SymmFinset 4
  let x₀ : FreeGroup Bool → Bool := fun t ↦ decide (t = 1)
  let p₁ : F → Bool := res F x₀
  refine ⟨p₁, res_mem_lang (MulSubshift.mem_top x₀) F, ?_, ?_⟩
  · rw [isGOverlapping_iff]
    intro hover
    have haF : a ∈ F := by
      rw [Group.mem_wordBall_iff, wordLength_f2SymmFinset, FreeGroup.norm_of]
      exact ⟨isSymmetricGeneratingSet_f2SymmFinset.closure_eq_top ▸ Subgroup.mem_top _, by decide⟩
    have h1F : a⁻¹ * a ∈ F := by
      rw [inv_mul_cancel]
      exact Group.one_mem_wordBall f2SymmFinset 4
    have heq := hover a haF h1F
    have hne : a ≠ 1 := by decide
    have h1 : (FreeGroup.of false)⁻¹ * a = 1 := inv_mul_cancel a
    simp only [p₁, res_apply, x₀, h1, decide_true, decide_eq_true_eq] at heq
    exact hne heq
  · rw [isGOverlapping_iff]
    intro h hh hgh
    rcases Finset.mem_smul_finset.mp hh with ⟨u, hu, rfl⟩
    rcases Finset.mem_smul_finset.mp hgh with ⟨v, hv, hgv⟩
    simp only [smul_eq_mul] at hu hv hgv ⊢
    rw [Group.mem_wordBall_iff, wordLength_f2SymmFinset] at hu hv
    have hconj : (b ^ (7 : ℕ))⁻¹ * a⁻¹ * (b ^ (7 : ℕ)) = v * u⁻¹ := by
      calc (b ^ (7 : ℕ))⁻¹ * a⁻¹ * (b ^ (7 : ℕ))
          = (b ^ (7 : ℕ))⁻¹ * (a⁻¹ * (b ^ (7 : ℕ) * u)) * u⁻¹ := by group
        _ = (b ^ (7 : ℕ))⁻¹ * (b ^ (7 : ℕ) * v) * u⁻¹ := by rw [← hgv]
        _ = v * u⁻¹ := by group
    have hlhs : FreeGroup.norm ((b ^ (7 : ℕ))⁻¹ * a⁻¹ * (b ^ (7 : ℕ))) = 15 := by decide
    have hrhs : FreeGroup.norm (v * u⁻¹) ≤ 8 := by
      calc FreeGroup.norm (v * u⁻¹) ≤ FreeGroup.norm v + FreeGroup.norm u⁻¹ :=
            FreeGroup.norm_mul_le _ _
        _ = FreeGroup.norm v + FreeGroup.norm u := by rw [FreeGroup.norm_inv_eq]
        _ ≤ 4 + 4 := Nat.add_le_add hv.2 hu.2
        _ = 8 := rfl
    rw [hconj] at hlhs
    omega

/-- Counterexample to `main.tex:862-866` (Lemma 3.13): on
`G = Multiplicative ℤ × Equiv.Perm (Fin 3)`, taking `X` constant on left cosets of
`H = {1} × ⟨swap 0 1⟩` and `K = {1, (1, swap 0 1)}`, the element `g = (1, swap 0 1) ∈ K^3` lies
outside `fixSubgroup X`, yet `∀ x ∈ X, x g = x 1` and every `p ∈ lang X (K^3)` is `g`-overlapping.
-/
theorem not_short_range_proof_perm3 :
    ∃ (X : MulSubshift Bool (Multiplicative ℤ × Equiv.Perm (Fin 3)))
      (K : Finset (Multiplicative ℤ × Equiv.Perm (Fin 3)))
      (g : Multiplicative ℤ × Equiv.Perm (Fin 3)),
      IsNonTrivialSubshift X ∧ IsStronglyIrreducibleWith X K ∧
      g ∈ K ^ 3 ∧ g ∉ fixSubgroup X ∧
      (∀ x ∈ X, x g = x 1) ∧
      (∀ p ∈ lang X (K ^ 3), IsGOverlapping g p) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : Multiplicative ℤ × Equiv.Perm (Fin 3) := (1, τ)
  let H : Subgroup (Multiplicative ℤ × Equiv.Perm (Fin 3)) := Subgroup.prod ⊥ (Subgroup.zpowers τ)
  let K : Finset (Multiplicative ℤ × Equiv.Perm (Fin 3)) := {1, g}
  have hτ2 : τ * τ = 1 := Equiv.swap_mul_self 0 1
  have hH_mem : ∀ z : Multiplicative ℤ × Equiv.Perm (Fin 3), z ∈ H ↔ z = 1 ∨ z = g := by
    intro z
    constructor
    · rintro ⟨hz1, n, hn⟩
      have hpow : ∀ m : ℕ, τ ^ m = 1 ∨ τ ^ m = τ := fun m ↦ by
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rcases ih with hm | hm
          · exact Or.inr (by rw [pow_succ, hm, one_mul])
          · exact Or.inl (by rw [pow_succ, hm, hτ2])
      have hz1' : z.1 = 1 := Subgroup.mem_bot.mp hz1
      have hzm : τ ^ n = 1 ∨ τ ^ n = τ := by
        cases n with
        | ofNat m => exact hpow m
        | negSucc m =>
          rw [zpow_negSucc]
          rcases hpow (m + 1) with hm | hm
          · rw [hm, inv_one]; exact Or.inl rfl
          · rw [hm, inv_eq_of_mul_eq_one_right hτ2]; exact Or.inr rfl
      rcases hzm with hn1 | hnτ
      · exact Or.inl (Prod.ext hz1' (hn.symm.trans hn1))
      · exact Or.inr (Prod.ext hz1' (hn.symm.trans hnτ))
    · rintro (rfl | rfl)
      · exact H.one_mem
      · exact ⟨Subgroup.one_mem _, Subgroup.mem_zpowers τ⟩
  let X : MulSubshift Bool (Multiplicative ℤ × Equiv.Perm (Fin 3)) :=
    { carrier := {x | ∀ u, ∀ h ∈ H, x (u * h) = x u}
      isClosed := by
        have heq : {x : (Multiplicative ℤ × Equiv.Perm (Fin 3)) → Bool |
            ∀ u, ∀ h ∈ H, x (u * h) = x u} =
            ⋂ u, ⋂ h : H, {x | x (u * h.1) = x u} := by ext; simp
        exact heq ▸ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (continuous_apply _) (continuous_apply _)
      mapsTo s x hx u h hh := by
        simp only [Set.mem_ofPred_eq, mulShift_apply] at hx ⊢
        rw [← mul_assoc]
        exact hx (s * u) h hh }
  have hnt : IsNonTrivialSubshift X :=
    isNonTrivialSubshift_iff.mpr
      ⟨fun _ ↦ false, fun _ _ _ ↦ rfl, fun _ ↦ true, fun _ _ _ ↦ rfl,
        fun h ↦ Bool.false_ne_true (congrFun h 1)⟩
  have hKeq : ∀ z, z ∈ K ↔ z ∈ H := fun z ↦ by
    simp [K, hH_mem z]
  have hSI : IsStronglyIrreducibleWith X K := by
    rw [isStronglyIrreducibleWith_iff]
    intro S T hdisj p hp q hq
    obtain ⟨x₁, hx₁, rfl⟩ := mem_lang_iff.mp hp
    obtain ⟨x₂, hx₂, rfl⟩ := mem_lang_iff.mp hq
    classical
    let z : (Multiplicative ℤ × Equiv.Perm (Fin 3)) → Bool :=
      fun t ↦ if ∃ s ∈ S, s⁻¹ * t ∈ H then x₁ t else x₂ t
    have hzX : z ∈ X := by
      intro u h hh
      dsimp [z]
      have hiff : (∃ s ∈ S, s⁻¹ * (u * h) ∈ H) ↔ (∃ s ∈ S, s⁻¹ * u ∈ H) :=
        ⟨fun ⟨s, hs, hm⟩ ↦ ⟨s, hs, by simpa [mul_assoc] using H.mul_mem hm (H.inv_mem hh)⟩,
         fun ⟨s, hs, hm⟩ ↦ ⟨s, hs, by simpa [mul_assoc] using H.mul_mem hm hh⟩⟩
      by_cases hex : ∃ s ∈ S, s⁻¹ * u ∈ H
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (hiff.mpr hex))),
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hex))]
        exact hx₁ u h hh
      · rw [ite_eq_right_iff.mpr (fun hyes ↦ False.elim (hex (hiff.mp hyes))),
          ite_eq_right_iff.mpr (fun hyes ↦ False.elim (hex hyes))]
        exact hx₂ u h hh
    refine ⟨z, hzX, funext fun s ↦ ?_, funext fun t ↦ ?_⟩
    · simp only [res_apply, z]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨s.1, s.2, by simp [H.one_mem]⟩)
    · simp only [res_apply, z]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨s, hs, hmem⟩
      have hk : s⁻¹ * t.1 ∈ K := (hKeq _).mpr hmem
      exact False.elim (hdisj s hs (s⁻¹ * t.1) hk (by simp [t.2]))
  have hK3 : K ^ 3 = K := by
    have hK2 : K * K = K := by
      ext z
      rw [Finset.mem_mul]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact (hKeq _).mpr (H.mul_mem ((hKeq a).mp ha) ((hKeq b).mp hb))
      · intro hz
        exact ⟨1, Finset.mem_insert_self _ _, z, hz, one_mul z⟩
    calc K ^ 3 = K ^ 2 * K := pow_succ K 2
      _ = K ^ 1 * K * K := by rw [pow_succ K 1]
      _ = K * K * K := by rw [pow_one]
      _ = K := by rw [hK2, hK2]
  refine ⟨X, K, g, hnt, hSI, ?_, ?_, ?_, ?_⟩
  · rw [hK3]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self g)
  · intro hgfix
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let x₀ : (Multiplicative ℤ × Equiv.Perm (Fin 3)) → Bool := fun t ↦ decide (t.2 2 = 0)
    have hx₀ : x₀ ∈ X := by
      intro u h hh
      rcases (hH_mem h).mp hh with rfl | rfl
      · simp
      · have hτ2' : τ 2 = 2 := by decide
        change decide ((u.2 * τ) 2 = 0) = decide (u.2 2 = 0)
        simp [Equiv.Perm.mul_apply, hτ2']
    have hev := congrFun (mem_fixSubgroup_iff.mp hgfix x₀ hx₀) (1, σ)
    have hne : decide (((g⁻¹ * (1, σ)).2) 2 = 0) = decide (σ 2 = 0) := by
      simpa [leftShift_apply, x₀] using hev
    have heval : decide (((g⁻¹ * (1, σ)).2) 2 = 0) ≠ decide (σ 2 = 0) := by
      dsimp [g, τ, σ]
      decide
    exact heval hne
  · intro x hx
    simpa [one_mul] using
      hx 1 g ((hKeq g).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self g)))
  · intro p hp
    rw [isGOverlapping_iff]
    intro h hf hgf
    obtain ⟨x, hx, rfl⟩ := mem_lang_iff.mp hp
    simp only [res_apply]
    have hhH : h ∈ H := (hKeq h).mp (hK3 ▸ hf)
    have hgfH : g⁻¹ * h ∈ H := (hKeq _).mp (hK3 ▸ hgf)
    have h1 := hx 1 h hhH
    have h2 := hx 1 (g⁻¹ * h) hgfH
    rw [one_mul] at h1 h2
    exact h1.trans h2.symm

/-- Counterexample to `main.tex:881` (Proposition 3.7): on `Multiplicative ℤ` with
`K = {1, ofAdd 1, ofAdd (-1)}`, `k = 1`, `r = 200` (so `r > 16 * k * |K^3| + 2 * k`), taking
`|h| = 5 * r + k + 8 * k * |K^3| = 1057` gives `b ∈ B(8k|K^3|)` and `s ∈ K` with
`h * b ∉ B(5r + k, 6r - k)` and `h * b * s ∈ B(r, 5r)`. -/
theorem not_short_range_radius_eq :
    let S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}
    let K : Finset (Multiplicative ℤ) := {1, Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}
    let k : ℕ := 1
    let r : ℕ := 200
    let R : ℕ := 8 * k * (K ^ 3).card
    ∃ h b s : Multiplicative ℤ,
      K ⊆ Group.wordBall S k ∧
      16 * k * (K ^ 3).card + 2 * k < r ∧
      Group.wordLength (S : Set (Multiplicative ℤ)) h = 5 * r + k + R ∧
      b ∈ Group.wordBall S R ∧
      s ∈ K ∧
      h * b ∉ wordRing S (5 * r + k) (6 * r - k) ∧
      h * b * s ∈ wordRing S r (5 * r) := by
  let K : Finset (Multiplicative ℤ) := {1, Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}
  have hK3card : (K ^ 3).card = 7 := by decide
  let h : Multiplicative ℤ := Multiplicative.ofAdd 1057
  let b : Multiplicative ℤ := Multiplicative.ofAdd (-56)
  let s : Multiplicative ℤ := Multiplicative.ofAdd (-1)
  have hgen := isSymmetricGeneratingSet_intSymmFinset.closure_eq_top
  refine ⟨h, b, s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Group.mem_wordBall_iff, wordLength_intSymmFinset]
    refine ⟨hgen ▸ Subgroup.mem_top x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · rw [hK3card]; decide
  · rw [hK3card, wordLength_intSymmFinset]; decide
  · rw [hK3card, Group.mem_wordBall_iff, wordLength_intSymmFinset]
    exact ⟨hgen ▸ Subgroup.mem_top b, by decide⟩
  · simp [s]
  · rw [mem_wordRing_iff_of_closure_eq_top hgen, wordLength_intSymmFinset]
    have hhb : Multiplicative.toAdd (h * b) = 1001 := rfl
    rw [hhb]
    omega
  · rw [mem_wordRing_iff_of_closure_eq_top hgen, wordLength_intSymmFinset]
    have hhbs : Multiplicative.toAdd (h * b * s) = 1000 := rfl
    rw [hhbs]
    omega

end Section3Counterexamples

/-! ### 3. Unified binomial-flip counting bound -/

section BinomialCounting

/-- Local pattern-count base `(Nat.card A) ^ (M.card ^ 7)` for `M : Finset G`. -/
@[nolint defsWithUnderscore]
noncomputable def markerConst (A : Type*) {G : Type*} (M : Finset G) : ℕ :=
  (Nat.card A) ^ (M.card ^ 7)

/-- Definitional expansion of `markerConst`. -/
theorem markerConst_def (A : Type*) {G : Type*} (M : Finset G) :
    markerConst A M = (Nat.card A) ^ (M.card ^ 7) := (rfl)

/-- Independent-set packing divisor `2 * M.card ^ 16 * (M.card ^ 8 + 2)` for `M : Finset G`. -/
@[nolint defsWithUnderscore]
def markerDivisor {G : Type*} (M : Finset G) : ℕ :=
  2 * M.card ^ 16 * (M.card ^ 8 + 2)

/-- Definitional expansion of `markerDivisor`. -/
theorem markerDivisor_def {G : Type*} (M : Finset G) :
    markerDivisor M = 2 * M.card ^ 16 * (M.card ^ 8 + 2) := (rfl)

private theorem pow_subset_pow_of_one_mem {G : Type*} [Group G] [DecidableEq G]
    {M : Finset G} (h1 : (1 : G) ∈ M) {a b : ℕ} (hab : a ≤ b) : M ^ a ⊆ M ^ b := by
  induction hab with
  | refl => exact Subset.rfl
  | @step c _ ih =>
    intro x hx
    rw [pow_succ]
    simpa using Finset.mul_mem_mul (ih hx) h1

private theorem one_mem_pow_of_one_mem {G : Type*} [Group G] [DecidableEq G]
    {M : Finset G} (h1 : (1 : G) ∈ M) (a : ℕ) : (1 : G) ∈ M ^ a :=
  pow_subset_pow_of_one_mem h1 (Nat.zero_le a) (by simp)

private theorem inv_mem_pow_of_symm {G : Type*} [Group G] [DecidableEq G]
    {M : Finset G} (hMs : ∀ u ∈ M, u⁻¹ ∈ M) : ∀ {a : ℕ} {x : G}, x ∈ M ^ a → x⁻¹ ∈ M ^ a := by
  intro a
  induction a with
  | zero =>
    intro x hx
    rw [pow_zero, Finset.mem_one] at hx
    subst hx; simp
  | succ a ih =>
    intro x hx
    rw [pow_succ'] at hx
    rcases Finset.mem_mul.mp hx with ⟨u, hu, y, hy, rfl⟩
    rw [mul_inv_rev, pow_succ]
    exact Finset.mul_mem_mul (ih hy) (hMs u hu)

private theorem pow_subset_wordBall {G : Type*} [Group G] [DecidableEq G]
    {S M : Finset G} {k : ℕ} (hM : M ⊆ Group.wordBall S k) :
    ∀ a : ℕ, M ^ a ⊆ Group.wordBall S (a * k) := by
  intro a
  induction a with
  | zero =>
    intro x hx
    rw [pow_zero, Finset.mem_one] at hx
    subst hx
    exact Group.one_mem_wordBall _ _
  | succ a ih =>
    rw [pow_succ, Nat.succ_mul, Group.wordBall_add]
    exact Finset.mul_subset_mul ih hM

private theorem greedy_indep_of_deg_le_one {α : Type*}
    (R : α → α → Prop) : ∀ n : ℕ, ∀ U : Finset α, U.card ≤ n →
      (∀ u ∈ U, ∀ v₁ ∈ U, ∀ v₂ ∈ U, u ≠ v₁ → u ≠ v₂ → R u v₁ → R u v₂ → v₁ = v₂) →
      (∀ v ∈ U, ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ v → u₂ ≠ v → R u₁ v → R u₂ v → u₁ = u₂) →
      ∃ I ⊆ U, U.card ≤ 3 * I.card ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ R u v := by
  classical
  intro n
  induction n with
  | zero =>
    intro U hU _ _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hU0
    exact ⟨∅, Subset.rfl, by simp, by simp⟩
  | succ n ih =>
    intro U hU hout hin
    rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    · classical
      let U' := U.filter (fun v ↦ v ≠ u₀ ∧ ¬ R u₀ v ∧ ¬ R v u₀)
      have hU'U : U' ⊆ U := Finset.filter_subset _ _
      have hu₀U' : u₀ ∉ U' := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
      have hlt : U'.card < U.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hU'U, fun heq ↦ hu₀U' (heq ▸ hu₀)⟩)
      obtain ⟨I', hI'U', hcardI', hI'indep⟩ := ih U' (by omega)
        (fun u hu v₁ hv₁ v₂ hv₂ ↦ hout u (hU'U hu) v₁ (hU'U hv₁) v₂ (hU'U hv₂))
        (fun v hv u₁ hu₁ u₂ hu₂ ↦ hin v (hU'U hv) u₁ (hU'U hu₁) u₂ (hU'U hu₂))
      let Out : Finset α := U.filter (fun v ↦ v ≠ u₀ ∧ R u₀ v)
      let In : Finset α := U.filter (fun v ↦ v ≠ u₀ ∧ R v u₀)
      have hOut : Out.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
        rcases Finset.mem_filter.mp hv₁ with ⟨hv₁U, hne₁, hR₁⟩
        rcases Finset.mem_filter.mp hv₂ with ⟨hv₂U, hne₂, hR₂⟩
        exact hout u₀ hu₀ v₁ hv₁U v₂ hv₂U hne₁.symm hne₂.symm hR₁ hR₂
      have hIn : In.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
        rcases Finset.mem_filter.mp hv₁ with ⟨hv₁U, hne₁, hR₁⟩
        rcases Finset.mem_filter.mp hv₂ with ⟨hv₂U, hne₂, hR₂⟩
        exact hin u₀ hu₀ v₁ hv₁U v₂ hv₂U hne₁ hne₂ hR₁ hR₂
      have hcov : U ⊆ insert u₀ (Out ∪ In) ∪ U' := by
        intro v hv
        by_cases hvu : v = u₀
        · subst hvu; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · by_cases hou : R u₀ v
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hvu, hou⟩)))
          · by_cases hiu : R v u₀
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvu, hiu⟩)))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvu, hou, hiu⟩)
      have hU_le : U.card ≤ U'.card + 3 := by
        have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have h2 := (Finset.card_insert_le u₀ (Out ∪ In)).trans
          (Nat.add_le_add_right (Finset.card_union_le Out In) 1)
        omega
      refine ⟨insert u₀ I', Finset.insert_subset hu₀ (hI'U'.trans hU'U), ?_, ?_⟩
      · have hu₀I' : u₀ ∉ I' := fun h ↦ hu₀U' (hI'U' h)
        rw [Finset.card_insert_of_notMem hu₀I']
        omega
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp (hI'U' hy')).2.2.1
        · exact (Finset.mem_filter.mp (hI'U' hx')).2.2.2
        · exact hI'indep x hx' y hy' hxy

/-- Unified binomial-flip counting bound for `g`-overlapping patterns on `wordRing S (6r) (37r)`.
Valid for every `g ∈ Group.wordBall S (38 * r) \ fixSubgroup X`. -/
theorem ncard_isGOverlapping_wordRing_le {G A : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (K W_R : Finset G)
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K)
    (hKs : ∀ u ∈ K, u⁻¹ ∈ K) (hWR : IsRightFixWitness X K W_R)
    {k₀ : ℕ} (hMK : K ∪ W_R ⊆ Group.wordBall S k₀)
    {r : ℕ} (hr4 : 4 ≤ r) (hrk : 7 * k₀ ≤ r)
    (hdiam : ∃ z : G, 38 * r < Group.wordLength (S : Set G) z)
    {g : G} (hg : g ∈ Group.wordBall S (38 * r)) (hgfix : g ∉ fixSubgroup X) :
    (lang X (wordRing S (6 * r) (37 * r)) ∩ {p | IsGOverlapping g p}).ncard *
      (markerConst A (K ∪ W_R) + 1) ^
        ((Group.wordBall S (r - 7 * k₀)).card / markerDivisor (K ∪ W_R)) ≤
    (lang X (wordRing S (6 * r) (37 * r))).ncard *
      (markerConst A (K ∪ W_R)) ^
        ((Group.wordBall S (r - 7 * k₀)).card / markerDivisor (K ∪ W_R)) := by
  classical
  let M₀ : Finset G := K ∪ W_R
  let C₀ : ℕ := markerConst A M₀
  let F : Finset G := wordRing S (6 * r) (37 * r)
  let B₀ : Finset G := Group.wordBall S (r - 7 * k₀)
  let m : ℕ := B₀.card / markerDivisor M₀
  have h1K : (1 : G) ∈ K := one_mem_of_isStronglyIrreducibleWith hnt hSI
  have hKM₀ : K ⊆ M₀ := Finset.subset_union_left
  have hWM₀ : W_R ⊆ M₀ := Finset.subset_union_right
  have h1M₀ : (1 : G) ∈ M₀ := hKM₀ h1K
  have hM₀pos : 1 ≤ M₀.card := Finset.card_pos.mpr ⟨1, h1M₀⟩
  have hM₀s : ∀ u ∈ M₀, u⁻¹ ∈ M₀ := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with huK | huW
    · exact hKM₀ (hKs u huK)
    · exact hWM₀ ((isRightFixWitness_iff.mp hWR).2.1 u huW)
  have hsubK : (rightFixSubgroup X : Set G) ⊆ (K : Set G) :=
    rightFixSubgroup_subset_const hnt hSI
  have hApos : 0 < Nat.card A := by
    obtain ⟨x₀, _⟩ := hnt.nonempty
    have : Nonempty A := ⟨x₀ 1⟩
    exact Nat.card_pos
  have hC₀pos : 0 < C₀ := by
    dsimp [C₀, markerConst]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ hApos.ne')
  obtain ⟨h, hh⟩ := lem_most_very_ugliest hS hr4 hdiam hg
  let B : Finset G := h • B₀
  have hB_F : ∀ u ∈ B, ∀ y ∈ M₀ ^ 7, u * y ∈ F ∧ g⁻¹ * (u * y) ∈ F := by
    intro u hu y hy
    rcases Finset.mem_smul_finset.mp hu with ⟨b₀, hb₀, rfl⟩
    have hyB : y ∈ Group.wordBall S (7 * k₀) := pow_subset_wordBall hMK 7 hy
    have hby : b₀ * y ∈ Group.wordBall S r := by
      have hr_eq : (r - 7 * k₀) + 7 * k₀ = r := Nat.sub_add_cancel hrk
      rw [← hr_eq, Group.wordBall_add]
      exact Finset.mul_mem_mul hb₀ hyB
    simpa [F, smul_eq_mul, mul_assoc] using hh (b₀ * y) hby
  let c : G → G := fun u ↦ u⁻¹ * g⁻¹ * u
  let G₃ : Finset G := B.filter (fun u ↦ c u ∈ K ∨ c u ∉ M₀ ^ 4)
  let G₅ : Finset G := B.filter (fun u ↦ c u ∈ M₀ ^ 4 ∧ c u ∉ K)
  have hBG : B ⊆ G₃ ∪ G₅ := fun u hu ↦ by
    by_cases h4 : c u ∈ M₀ ^ 4 <;> by_cases hK : c u ∈ K
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, Or.inl hK⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h4, hK⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, Or.inl hK⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, Or.inr h4⟩)
  have hBcard : B₀.card = B.card := (Finset.card_smul_finset h B₀).symm
  have hBsum : B₀.card ≤ G₃.card + G₅.card :=
    hBcard ▸ (Finset.card_le_card hBG).trans (Finset.card_union_le _ _)
  have hmain : ∀ (j : ℕ) (Gj : Finset G), (j = 3 ∨ j = 5) → Gj ⊆ B → B₀.card ≤ 2 * Gj.card →
      (∀ u ∈ Gj, c u ∈ M₀ ^ (j + 1) → (c u ∈ M₀ ^ (j - 1) ∧ c u ∉ K) ∨ c u ∈ K) →
      (lang X F ∩ {p | IsGOverlapping g p}).ncard * (C₀ + 1) ^ m ≤ (lang X F).ncard * C₀ ^ m := by
    intro j Gj hj hGjB hB_le hGj_prop
    have hj_ge : 3 ≤ j := by rcases hj with rfl | rfl <;> omega
    have hj_le : j ≤ 5 := by rcases hj with rfl | rfl <;> omega
    let Ksep := M₀ ^ (2 * j + 2)
    have hKsep_symm : ∀ x ∈ Ksep, x⁻¹ ∈ Ksep := fun x hx ↦ inv_mem_pow_of_symm hM₀s hx
    have h1Ksep : (1 : G) ∈ Ksep := one_mem_pow_of_one_mem h1M₀ _
    obtain ⟨U, hUGj, hGj_le, hUdisj⟩ := lem_separated_subset (F := Gj) hKsep_symm h1Ksep
    rw [isKDisjoint_iff] at hUdisj
    let R : G → G → Prop := fun u v ↦ g⁻¹ * u ∈ v • M₀ ^ (j + 1)
    have hUout : ∀ u ∈ U, ∀ v₁ ∈ U, ∀ v₂ ∈ U, u ≠ v₁ → u ≠ v₂ → R u v₁ → R u v₂ → v₁ = v₂ := by
      intro u _ v₁ hv₁ v₂ hv₂ _ _ hr₁ hr₂
      rcases Finset.mem_smul_finset.mp hr₁ with ⟨m₁, hm₁, hm₁eq⟩
      rcases Finset.mem_smul_finset.mp hr₂ with ⟨m₂, hm₂, hm₂eq⟩
      simp only [smul_eq_mul] at hm₁eq hm₂eq
      have hstep : v₁ * (m₁ * m₂⁻¹) = v₂ := by
        calc v₁ * (m₁ * m₂⁻¹) = (v₁ * m₁) * m₂⁻¹ := by group
          _ = (v₂ * m₂) * m₂⁻¹ := by rw [hm₁eq, ← hm₂eq]
          _ = v₂ := by group
      have hmem : m₁ * m₂⁻¹ ∈ Ksep := by
        have h1 : (j + 1) + (j + 1) = 2 * j + 2 := by omega
        rw [show Ksep = M₀ ^ ((j + 1) + (j + 1)) by simp [Ksep, h1], pow_add]
        exact Finset.mul_mem_mul hm₁ (inv_mem_pow_of_symm hM₀s hm₂)
      by_contra hne
      exact hUdisj ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ (fun heq ↦ hne (congrArg Subtype.val heq))
        v₁ (Finset.mem_singleton_self _) (m₁ * m₂⁻¹) hmem (by simpa using hstep)
    have hUin : ∀ v ∈ U, ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ v → u₂ ≠ v → R u₁ v → R u₂ v → u₁ = u₂ := by
      intro v _ u₁ hu₁ u₂ hu₂ _ _ hr₁ hr₂
      rcases Finset.mem_smul_finset.mp hr₁ with ⟨m₁, hm₁, hm₁eq⟩
      rcases Finset.mem_smul_finset.mp hr₂ with ⟨m₂, hm₂, hm₂eq⟩
      simp only [smul_eq_mul] at hm₁eq hm₂eq
      have hstep : u₁ * (m₁⁻¹ * m₂) = u₂ := by
        calc u₁ * (m₁⁻¹ * m₂) = g * ((g⁻¹ * u₁) * m₁⁻¹ * m₂) := by group
          _ = g * ((v * m₁) * m₁⁻¹ * m₂) := by rw [← hm₁eq]
          _ = g * (g⁻¹ * u₂) := by simp [← hm₂eq, mul_assoc]
          _ = u₂ := by group
      have hmem : m₁⁻¹ * m₂ ∈ Ksep := by
        have h1 : (j + 1) + (j + 1) = 2 * j + 2 := by omega
        rw [show Ksep = M₀ ^ ((j + 1) + (j + 1)) by simp [Ksep, h1], pow_add]
        exact Finset.mul_mem_mul (inv_mem_pow_of_symm hM₀s hm₁) hm₂
      by_contra hne
      exact hUdisj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ (fun heq ↦ hne (congrArg Subtype.val heq))
        u₁ (Finset.mem_singleton_self _) (m₁⁻¹ * m₂) hmem (by simpa using hstep)
    obtain ⟨I, hIU, hU_le, hIindep⟩ :=
      greedy_indep_of_deg_le_one R U.card U le_rfl hUout hUin
    have hm_le_I : m ≤ I.card := by
      have hKsep_card : Ksep.card ≤ M₀.card ^ 16 :=
        Finset.card_pow_le.trans (Nat.pow_le_pow_right hM₀pos (by omega))
      have hdiv_le : 6 * M₀.card ^ 16 ≤ markerDivisor M₀ := by
        dsimp [markerDivisor]
        have h1 : 1 ≤ M₀.card ^ 8 := Nat.one_le_pow 8 _ hM₀pos
        calc 6 * M₀.card ^ 16 = 2 * M₀.card ^ 16 * 3 := by ring
          _ ≤ 2 * M₀.card ^ 16 * (M₀.card ^ 8 + 2) :=
            Nat.mul_le_mul_left _ (by omega)
      have hB_I : B₀.card ≤ markerDivisor M₀ * I.card := by
        calc B₀.card ≤ 2 * Gj.card := hB_le
          _ ≤ 2 * (U.card * Ksep.card) := Nat.mul_le_mul_left 2 hGj_le
          _ ≤ 2 * ((3 * I.card) * M₀.card ^ 16) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hU_le hKsep_card)
          _ = (6 * M₀.card ^ 16) * I.card := by ring
          _ ≤ markerDivisor M₀ * I.card := Nat.mul_le_mul_right _ hdiv_le
      exact Nat.div_le_of_le_mul hB_I
    let P : G → Finset G := fun u ↦ u • M₀ ^ j
    let Q : G → Finset G := fun u ↦ u • M₀ ^ (j - 1)
    have hP_sub_F : ∀ u ∈ I, P u ⊆ F := fun u hu x hx ↦ by
      rcases Finset.mem_smul_finset.mp hx with ⟨y, hy, rfl⟩
      exact (hB_F u (hGjB (hUGj (hIU hu))) y (pow_subset_pow_of_one_mem h1M₀ (by omega) hy)).1
    have hQ_sub_P : ∀ u, Q u ⊆ P u := fun u ↦
      Finset.smul_finset_subset_smul_finset (pow_subset_pow_of_one_mem h1M₀ (by omega))
    have hP_disj : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → Disjoint (P u) (P v) := by
      intro u hu v hv huv
      rw [Finset.disjoint_left]
      intro x hxu hxv
      rcases Finset.mem_smul_finset.mp hxu with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_smul_finset.mp hxv with ⟨m₂, hm₂, hm₂eq⟩
      simp only [smul_eq_mul] at hm₂eq
      have hstep : u * (m₁ * m₂⁻¹) = v := by
        calc u * (m₁ * m₂⁻¹) = (u * m₁) * m₂⁻¹ := by group
          _ = (v * m₂) * m₂⁻¹ := by rw [← hm₂eq]
          _ = v := by group
      have hmem : m₁ * m₂⁻¹ ∈ Ksep := by
        rw [show Ksep = M₀ ^ (2 * j + 2) from rfl]
        have hpow : m₁ * m₂⁻¹ ∈ M₀ ^ (j + j) := by
          rw [pow_add]
          exact Finset.mul_mem_mul hm₁ (inv_mem_pow_of_symm hM₀s hm₂)
        exact pow_subset_pow_of_one_mem h1M₀ (by omega) hpow
      exact hUdisj ⟨u, hIU hu⟩ ⟨v, hIU hv⟩ (fun heq ↦ huv (congrArg Subtype.val heq))
        u (Finset.mem_singleton_self _) (m₁ * m₂⁻¹) hmem (by simpa using hstep)
    have hconj_nf : ∀ u : G, c u ∉ fixSubgroup X := fun u hc ↦ by
      have hg_eq : g = (u * (c u)⁻¹ * u⁻¹) := by dsimp [c]; group
      rw [hg_eq] at hgfix
      exact hgfix ((fixSubgroup_normal X).conj_mem _ ((fixSubgroup X).inv_mem hc) u)
    have hs_ex : ∀ u ∈ I, ∃ s ∈ M₀, s⁻¹ * c u * s ∉ rightFixSubgroup X ∧
        (c u ∉ K → s = 1) := by
      intro u _
      by_cases hcK : c u ∈ K
      · by_cases hcrf : c u ∈ rightFixSubgroup X
        · obtain ⟨s, hsW, hsn⟩ := (isRightFixWitness_iff.mp hWR).2.2 (c u) hcrf hcK (hconj_nf u)
          exact ⟨s, hWM₀ hsW, hsn, fun h ↦ absurd hcK h⟩
        · exact ⟨1, h1M₀, by simpa using hcrf, fun h ↦ absurd hcK h⟩
      · exact ⟨1, h1M₀, by simpa using fun h ↦ hcK (hsubK h), fun _ ↦ rfl⟩
    choose s hsM hs_nrf hs_nK using hs_ex
    let w : ∀ u : G, u ∈ I → G := fun u hu ↦ u * s u hu
    have hw_Q : ∀ u (hu : u ∈ I), w u hu ∈ Q u := fun u hu ↦
      Finset.mem_smul_finset.mpr ⟨s u hu,
        pow_subset_pow_of_one_mem h1M₀ (a := 1) (b := j - 1) (by omega)
          (by simpa [pow_one] using hsM u hu), rfl⟩
    have hw_F : ∀ u (hu : u ∈ I), w u hu ∈ F := fun u hu ↦
      hP_sub_F u hu (hQ_sub_P u (hw_Q u hu))
    have hgw_F : ∀ u (hu : u ∈ I), g⁻¹ * w u hu ∈ F := fun u hu ↦
      (hB_F u (hGjB (hUGj (hIU hu))) (s u hu)
        (pow_subset_pow_of_one_mem h1M₀ (a := 1) (b := 7) (by omega)
          (by simpa [pow_one] using hsM u hu))).2
    have hflip_in : ∀ u (hu : u ∈ I), c u ∈ M₀ ^ (j + 1) →
        g⁻¹ * w u hu ∈ Q u ∧
        ∃ x₀ ∈ X, x₀ ((s u hu)⁻¹ * c u * s u hu) ≠ x₀ 1 := by
      intro u hu hcmem
      have hx₀ : ∃ x₀ ∈ X, x₀ ((s u hu)⁻¹ * c u * s u hu) ≠ x₀ 1 := by
        have hn := hs_nrf u hu
        rw [mem_rightFixSubgroup_iff] at hn
        push Not at hn
        exact hn
      refine ⟨?_, hx₀⟩
      rcases hGj_prop u (hUGj (hIU hu)) hcmem with ⟨hcj1, hcnK⟩ | hcK
      · have hs1 : s u hu = 1 := hs_nK u hu hcnK
        have hgw_eq : g⁻¹ * w u hu = u * c u := by dsimp [w, c]; rw [hs1]; group
        rw [hgw_eq]
        exact Finset.mem_smul_finset.mpr ⟨c u, hcj1, rfl⟩
      · have hgw_eq : g⁻¹ * w u hu = u * (c u * s u hu) := by dsimp [w, c]; group
        rw [hgw_eq]
        refine Finset.mem_smul_finset.mpr ⟨c u * s u hu, ?_, rfl⟩
        have h2 : c u * s u hu ∈ M₀ ^ 2 := by
          rw [pow_two]
          exact Finset.mul_mem_mul (hKM₀ hcK) (hsM u hu)
        exact pow_subset_pow_of_one_mem h1M₀ (by omega) h2
    have ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ : ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ 1 ≠ y₂ 1 := by
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := exists_ne_mem_lang_singleton_of_isNonTrivialSubshift hnt
      obtain ⟨y₁, hy₁, hr₁⟩ := mem_lang_iff.mp hp₁
      obtain ⟨y₂, hy₂, hr₂⟩ := mem_lang_iff.mp hp₂
      refine ⟨y₁, hy₁, y₂, hy₂, fun heq ↦ hne ?_⟩
      have h1 := congrFun hr₁ ⟨1, Finset.mem_singleton_self 1⟩
      have h2 := congrFun hr₂ ⟨1, Finset.mem_singleton_self 1⟩
      rw [res_apply] at h1 h2
      exact h1.symm.trans (heq.trans h2)
    have hgw_out : ∀ u (hu : u ∈ I), c u ∉ M₀ ^ (j + 1) →
        s u hu = 1 ∧ ∀ v ∈ I, g⁻¹ * w u hu ∉ P v := by
      intro u hu hcn
      have hcnK : c u ∉ K := fun hcK ↦ hcn (pow_subset_pow_of_one_mem h1M₀ (a := 1) (b := j + 1)
        (by omega) (by simpa [pow_one] using hKM₀ hcK))
      have hs1 : s u hu = 1 := hs_nK u hu hcnK
      refine ⟨hs1, fun v hv hmem ↦ ?_⟩
      have hgw_eq : g⁻¹ * w u hu = g⁻¹ * u := by dsimp [w]; rw [hs1, mul_one]
      rw [hgw_eq] at hmem
      by_cases huv : u = v
      · subst huv
        rcases Finset.mem_smul_finset.mp hmem with ⟨m', hm', hm'eq⟩
        simp only [smul_eq_mul] at hm'eq
        have hcu : c u = m' := by
          calc c u = u⁻¹ * (g⁻¹ * u) := by dsimp [c]; group
            _ = u⁻¹ * (u * m') := by rw [← hm'eq]
            _ = m' := by group
        exact hcn (hcu ▸ pow_subset_pow_of_one_mem h1M₀ (by omega) hm')
      · exact hIindep u hu v hv huv
          (Finset.smul_finset_subset_smul_finset (pow_subset_pow_of_one_mem h1M₀ (by omega)) hmem)
    let LF : Finset (F → A) := (finite_lang X F).toFinset
    let MG : Finset (F → A) := LF.filter (IsGOverlapping g)
    have hLF_card : (lang X F).ncard = LF.card := Set.ncard_eq_toFinset_card _ (finite_lang X F)
    have hMG_card : (lang X F ∩ {p | IsGOverlapping g p}).ncard = MG.card := by
      have heq : (MG : Set (F → A)) = lang X F ∩ {p | IsGOverlapping g p} := by
        ext p
        simp [MG, LF]
      rw [← heq, Set.ncard_coe_finset]
    let LT : Finset G → Finset (F → A) := fun T ↦
      LF.filter (fun q ↦ ∀ u (hu : u ∈ I),
        q ⟨w u hu, hw_F u hu⟩ ≠ q ⟨g⁻¹ * w u hu, hgw_F u hu⟩ ↔ u ∈ T)
    have hLT_disj : ∀ T₁ ∈ I.powerset, ∀ T₂ ∈ I.powerset, T₁ ≠ T₂ → Disjoint (LT T₁) (LT T₂) := by
      intro T₁ hT₁ T₂ hT₂ hne
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      apply hne
      ext u
      constructor <;> intro hu
      · have huI := (Finset.mem_powerset.mp hT₁) hu
        exact ((Finset.mem_filter.mp hq₂).2 u huI).mp
          (((Finset.mem_filter.mp hq₁).2 u huI).mpr hu)
      · have huI := (Finset.mem_powerset.mp hT₂) hu
        exact ((Finset.mem_filter.mp hq₁).2 u huI).mp
          (((Finset.mem_filter.mp hq₂).2 u huI).mpr hu)
    have hLT_sum : ∑ T ∈ I.powerset, (LT T).card ≤ LF.card := by
      rw [← Finset.card_biUnion (fun T₁ hT₁ T₂ hT₂ hne ↦ hLT_disj T₁ hT₁ T₂ hT₂ hne)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun T _ ↦ Finset.filter_subset _ _)
    have hMG_LT : ∀ T ∈ I.powerset, MG.card ≤ (LT T).card * C₀ ^ T.card := by
      intro T hT
      have hTI : T ⊆ I := Finset.mem_powerset.mp hT
      let FT := T.biUnion P
      have hFT_F : FT ⊆ F := Finset.biUnion_subset.mpr fun u hu ↦ hP_sub_F u (hTI hu)
      let F_rem := F \ FT
      have hex_flip : ∀ p ∈ MG, ∃ q ∈ LT T, patSub (Finset.sdiff_subset : F_rem ⊆ F) q =
          patSub (Finset.sdiff_subset : F_rem ⊆ F) p := by
        intro p hp
        have hpLF : p ∈ LF := (Finset.mem_filter.mp hp).1
        have hpov : IsGOverlapping g p := (Finset.mem_filter.mp hp).2
        have hplang : p ∈ lang X F := (Set.Finite.mem_toFinset _).mp hpLF
        let Supp : Option T → Finset G := fun o ↦ match o with
          | none => F_rem
          | some u => Q u.1
        have hSupp_disj : IsKDisjoint K Supp := by
          rw [isKDisjoint_iff]
          intro a b hab z hz k hk hzmem
          rcases a with _ | ⟨u, huT⟩ <;> rcases b with _ | ⟨v, hvT⟩
          · exact hab rfl
          · have hzFT : z ∈ P v := by
              rcases Finset.mem_smul_finset.mp hzmem with ⟨m', hm', hm'eq⟩
              simp only [smul_eq_mul] at hm'eq
              refine Finset.mem_smul_finset.mpr ⟨m' * k⁻¹, ?_, by
                calc v • (m' * k⁻¹) = (v * m') * k⁻¹ := by simp [smul_eq_mul, mul_assoc]
                  _ = (z * k) * k⁻¹ := by rw [hm'eq]
                  _ = z := by group⟩
              rw [show j = (j - 1) + 1 by omega, pow_succ]
              exact Finset.mul_mem_mul hm' (hKM₀ (hKs k hk))
            exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_biUnion.mpr ⟨v, hvT, hzFT⟩)
          · have hzFT : z * k ∈ P u := by
              rcases Finset.mem_smul_finset.mp hz with ⟨m', hm', rfl⟩
              refine Finset.mem_smul_finset.mpr ⟨m' * k, ?_, by simp [mul_assoc]⟩
              rw [show j = (j - 1) + 1 by omega, pow_succ]
              exact Finset.mul_mem_mul hm' (hKM₀ hk)
            exact (Finset.mem_sdiff.mp hzmem).2 (Finset.mem_biUnion.mpr ⟨u, huT, hzFT⟩)
          · have huv : u ≠ v := fun heq ↦ hab (by subst heq; rfl)
            rcases Finset.mem_smul_finset.mp hz with ⟨m₁, hm₁, rfl⟩
            rcases Finset.mem_smul_finset.mp hzmem with ⟨m₂, hm₂, hm₂eq⟩
            simp only [smul_eq_mul] at hm₂eq
            have hstep : u * (m₁ * k * m₂⁻¹) = v := by
              calc u * (m₁ * k * m₂⁻¹) = (u * m₁) * k * m₂⁻¹ := by group
                _ = (v * m₂) * m₂⁻¹ := by rw [hm₂eq]
                _ = v := by group
            have hmem : m₁ * k * m₂⁻¹ ∈ Ksep := by
              have h1 : m₁ * k ∈ M₀ ^ j := by
                rw [show j = (j - 1) + 1 by omega, pow_succ]
                exact Finset.mul_mem_mul hm₁ (hKM₀ hk)
              have h2 : m₁ * k * m₂⁻¹ ∈ M₀ ^ (j + (j - 1)) := by
                rw [pow_add]
                exact Finset.mul_mem_mul h1 (inv_mem_pow_of_symm hM₀s hm₂)
              exact pow_subset_pow_of_one_mem h1M₀ (by omega) h2
            exact hUdisj ⟨u, hIU (hTI huT)⟩ ⟨v, hIU (hTI hvT)⟩
              (fun heq ↦ huv (congrArg Subtype.val heq))
              u (Finset.mem_singleton_self _) (m₁ * k * m₂⁻¹) hmem (by simpa using hstep)
        have hpat_ex : ∀ u : T, ∃ pat : Supp (some u) → A, pat ∈ lang X (Supp (some u)) ∧
            ((hc : c u.1 ∈ M₀ ^ (j + 1)) →
              let h := hflip_in u.1 (hTI u.2) hc
              pat ⟨w u.1 (hTI u.2), hw_Q u.1 (hTI u.2)⟩ ≠ pat ⟨g⁻¹ * w u.1 (hTI u.2), h.1⟩) ∧
            ((hcn : c u.1 ∉ M₀ ^ (j + 1)) →
              pat ⟨w u.1 (hTI u.2), hw_Q u.1 (hTI u.2)⟩ ≠
                p ⟨g⁻¹ * w u.1 (hTI u.2), hgw_F u.1 (hTI u.2)⟩) := by
          intro ⟨u, huT⟩
          have huI := hTI huT
          by_cases hcm : c u ∈ M₀ ^ (j + 1)
          · obtain ⟨x₀, hx₀, hx₀ne⟩ := (hflip_in u huI hcm).2
            refine ⟨res (Q u) (leftShift (w u huI) x₀),
              res_mem_lang (mem_mulSubshift_leftShift_iff.mpr hx₀) _, ?_, fun hcn ↦ absurd hcm hcn⟩
            intro _
            simp only [res_apply, leftShift_apply, inv_mul_cancel]
            have harg : (w u huI)⁻¹ * (g⁻¹ * w u huI) = (s u huI)⁻¹ * c u * s u huI := by
              dsimp [w, c]; group
            rw [harg]
            exact hx₀ne.symm
          · by_cases hpy : y₁ 1 ≠ p ⟨g⁻¹ * w u huI, hgw_F u huI⟩
            · refine ⟨res (Q u) (leftShift (w u huI) y₁),
                res_mem_lang (mem_mulSubshift_leftShift_iff.mpr hy₁) _, fun hc ↦ absurd hc hcm, ?_⟩
              intro _
              simpa [res_apply, leftShift_apply] using hpy
            · have hpy₂ : y₂ 1 ≠ p ⟨g⁻¹ * w u huI, hgw_F u huI⟩ := by
                push Not at hpy
                intro heq
                exact hy_ne (hpy.trans heq.symm)
              refine ⟨res (Q u) (leftShift (w u huI) y₂),
                res_mem_lang (mem_mulSubshift_leftShift_iff.mpr hy₂) _, fun hc ↦ absurd hc hcm, ?_⟩
              intro _
              simpa [res_apply, leftShift_apply] using hpy₂
        let pat : ∀ o : Option T, Supp o → A := fun o ↦ match o with
          | none => patSub (Finset.sdiff_subset : F_rem ⊆ F) p
          | some u => (hpat_ex u).choose
        have hpat_lang : ∀ o : Option T, pat o ∈ lang X (Supp o) := fun o ↦ match o with
          | none => patSub_mem_lang (Finset.sdiff_subset : F_rem ⊆ F) hplang
          | some u => (hpat_ex u).choose_spec.1
        obtain ⟨x, hxX, hxres⟩ := lem_k_irreducible_main hSI hnt.nonempty hSupp_disj pat hpat_lang
        let q : F → A := res F x
        have hq_rem : patSub (Finset.sdiff_subset : F_rem ⊆ F) q =
            patSub (Finset.sdiff_subset : F_rem ⊆ F) p := by
          funext t
          have h1 := congrFun (hxres none) t
          simpa [q, pat, res_apply, patSub_apply] using h1
        refine ⟨q, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (res_mem_lang hxX F), ?_⟩,
          hq_rem⟩
        intro u huI
        constructor
        · intro hne
          by_contra huT
          have hw_rem : w u huI ∈ F_rem := Finset.mem_sdiff.mpr ⟨hw_F u huI, fun hmem ↦ by
            rcases Finset.mem_biUnion.mp hmem with ⟨v, hvT, hvmem⟩
            exact (Finset.disjoint_left.mp (hP_disj u huI v (hTI hvT) (fun heq ↦ huT (heq ▸ hvT))))
              (hQ_sub_P u (hw_Q u huI)) hvmem⟩
          have hgw_rem : g⁻¹ * w u huI ∈ F_rem := Finset.mem_sdiff.mpr ⟨hgw_F u huI, fun hmem ↦ by
            rcases Finset.mem_biUnion.mp hmem with ⟨v, hvT, hvmem⟩
            by_cases hcm : c u ∈ M₀ ^ (j + 1)
            · have hgwP : g⁻¹ * w u huI ∈ P u := hQ_sub_P u (hflip_in u huI hcm).1
              have hdisj := hP_disj u huI v (hTI hvT) (fun heq ↦ huT (heq ▸ hvT))
              exact (Finset.disjoint_left.mp hdisj) hgwP hvmem
            · exact (hgw_out u huI hcm).2 v (hTI hvT) hvmem⟩
          have hq1 := congrFun hq_rem ⟨w u huI, hw_rem⟩
          have hq2 := congrFun hq_rem ⟨g⁻¹ * w u huI, hgw_rem⟩
          simp only [patSub_apply] at hq1 hq2
          have hp_eq := (isGOverlapping_iff.mp hpov) (w u huI) (hw_F u huI) (hgw_F u huI)
          exact hne (hq1.trans (hp_eq.trans hq2.symm))
        · intro huT
          have hspec := (hpat_ex ⟨u, huT⟩).choose_spec
          have hqw : q ⟨w u huI, hw_F u huI⟩ = pat (some ⟨u, huT⟩) ⟨w u huI, hw_Q u huI⟩ := by
            have hev := congrFun (hxres (some ⟨u, huT⟩)) ⟨w u huI, hw_Q u huI⟩
            simpa [q, pat, res_apply] using hev
          by_cases hcm : c u ∈ M₀ ^ (j + 1)
          · have hqgw : q ⟨g⁻¹ * w u huI, hgw_F u huI⟩ =
                pat (some ⟨u, huT⟩) ⟨g⁻¹ * w u huI, (hflip_in u huI hcm).1⟩ := by
              have hev := congrFun (hxres (some ⟨u, huT⟩)) ⟨g⁻¹ * w u huI, (hflip_in u huI hcm).1⟩
              simpa [q, pat, res_apply] using hev
            rw [hqw, hqgw]
            exact hspec.2.1 hcm
          · have hgw_rem : g⁻¹ * w u huI ∈ F_rem := Finset.mem_sdiff.mpr
              ⟨hgw_F u huI, fun hmem ↦ by
                rcases Finset.mem_biUnion.mp hmem with ⟨v, hvT, hvmem⟩
                exact (hgw_out u huI hcm).2 v (hTI hvT) hvmem⟩
            have hqgw : q ⟨g⁻¹ * w u huI, hgw_F u huI⟩ = p ⟨g⁻¹ * w u huI, hgw_F u huI⟩ := by
              have hev := congrFun hq_rem ⟨g⁻¹ * w u huI, hgw_rem⟩
              simpa [patSub_apply] using hev
            rw [hqw, hqgw]
            exact hspec.2.2 hcm
      choose q_of hq_LT hq_rem using hex_flip
      let ψ : MG → (LT T) × (FT → A) := fun p ↦
        (⟨q_of p.1 p.2, hq_LT p.1 p.2⟩, fun x ↦ p.1 ⟨x.1, hFT_F x.2⟩)
      have hψ_inj : Function.Injective ψ := by
        intro p₁ p₂ heq
        apply Subtype.ext
        funext x
        by_cases hxFT : x.1 ∈ FT
        · exact congrFun (Prod.ext_iff.mp heq).2 ⟨x.1, hxFT⟩
        · have hx_rem : x.1 ∈ F_rem := Finset.mem_sdiff.mpr ⟨x.2, hxFT⟩
          have hq_eq : q_of p₁.1 p₁.2 = q_of p₂.1 p₂.2 :=
            Subtype.mk.inj (Prod.ext_iff.mp heq).1
          have h1 := congrFun (hq_rem p₁.1 p₁.2) ⟨x.1, hx_rem⟩
          have h2 := congrFun (hq_rem p₂.1 p₂.2) ⟨x.1, hx_rem⟩
          simp only [patSub_apply] at h1 h2
          exact h1.symm.trans ((congrFun hq_eq x).trans h2)
      let _ : Fintype A := Fintype.ofFinite A
      have hcard_le : Fintype.card MG ≤ Fintype.card ((LT T) × (FT → A)) :=
        Fintype.card_le_of_injective ψ hψ_inj
      simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun] at hcard_le
      have hFT_card : FT.card ≤ T.card * M₀.card ^ 7 := by
        calc FT.card ≤ ∑ u ∈ T, (P u).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ T, M₀.card ^ 7 := Finset.sum_le_sum fun u _ ↦ by
            have hPu : (P u).card ≤ M₀.card ^ j :=
              (Finset.card_smul_finset u (M₀ ^ j)).symm ▸ Finset.card_pow_le
            exact hPu.trans (Nat.pow_le_pow_right hM₀pos (by omega))
          _ = T.card * M₀.card ^ 7 := by simp
      have hA_pow : Fintype.card A ^ FT.card ≤ C₀ ^ T.card := by
        calc Fintype.card A ^ FT.card = Nat.card A ^ FT.card := by rw [Nat.card_eq_fintype_card]
          _ ≤ Nat.card A ^ (T.card * M₀.card ^ 7) := Nat.pow_le_pow_right hApos hFT_card
          _ = C₀ ^ T.card := by dsimp [C₀, markerConst]; rw [mul_comm, pow_mul]
      exact hcard_le.trans (Nat.mul_le_mul_left _ hA_pow)
    have hsum_bound : MG.card * (C₀ + 1) ^ I.card ≤ LF.card * C₀ ^ I.card := by
      have hadd : (1 + C₀) ^ I.card = ∑ T ∈ I.powerset, 1 ^ T.card * C₀ ^ (I.card - T.card) :=
        (Finset.sum_pow_mul_eq_add_pow 1 C₀ I).symm
      rw [add_comm C₀ 1, hadd, Finset.mul_sum]
      calc ∑ T ∈ I.powerset, MG.card * (1 ^ T.card * C₀ ^ (I.card - T.card))
          = ∑ T ∈ I.powerset, MG.card * C₀ ^ (I.card - T.card) := by simp
        _ ≤ ∑ T ∈ I.powerset, ((LT T).card * C₀ ^ T.card) * C₀ ^ (I.card - T.card) :=
          Finset.sum_le_sum fun T hT ↦ Nat.mul_le_mul_right _ (hMG_LT T hT)
        _ = ∑ T ∈ I.powerset, (LT T).card * C₀ ^ I.card := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hle : T.card ≤ I.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
        _ = (∑ T ∈ I.powerset, (LT T).card) * C₀ ^ I.card := (Finset.sum_mul _ _ _).symm
        _ ≤ LF.card * C₀ ^ I.card := Nat.mul_le_mul_right _ hLT_sum
    have hpow_pos : 0 < C₀ ^ (I.card - m) := pow_pos hC₀pos _
    have hmul_le : (MG.card * (C₀ + 1) ^ m) * C₀ ^ (I.card - m) ≤
        (LF.card * C₀ ^ m) * C₀ ^ (I.card - m) := by
      calc (MG.card * (C₀ + 1) ^ m) * C₀ ^ (I.card - m)
          ≤ MG.card * ((C₀ + 1) ^ m * (C₀ + 1) ^ (I.card - m)) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        _ = MG.card * (C₀ + 1) ^ I.card := by rw [← pow_add, Nat.add_sub_of_le hm_le_I]
        _ ≤ LF.card * C₀ ^ I.card := hsum_bound
        _ = (LF.card * C₀ ^ m) * C₀ ^ (I.card - m) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hm_le_I]
    rw [hMG_card, hLF_card]
    exact Nat.le_of_mul_le_mul_right hmul_le hpow_pos
  rcases le_or_gt G₃.card G₅.card with h35 | h53
  · exact hmain 5 G₅ (Or.inr rfl) (Finset.filter_subset _ _) (by omega) fun u hu _ ↦ by
      have h' := (Finset.mem_filter.mp hu).2
      exact Or.inl ⟨by simpa using h'.1, h'.2⟩
  · exact hmain 3 G₃ (Or.inl rfl) (Finset.filter_subset _ _) (by omega) fun u hu h4 ↦ by
      rcases (Finset.mem_filter.mp hu).2 with huK | hu4
      · exact Or.inr huK
      · exact absurd h4 hu4

end BinomialCounting

end Papers.arxiv_2501_14463
