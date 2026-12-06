module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bich Van Nguyen, Nguyen Cao Manh Thang,
   "Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to Equivariant
   Decomposition in Neural Architectures", arXiv:2507.08397, https://arxiv.org/abs/2507.08397.
   Original paper copyright (c) 2025 Bich Van Nguyen and Nguyen Cao Manh Thang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ConjFinite
public import Papers.arxiv_2507_08397.RepresentationsAndCharacters
public import Papers.arxiv_2507_08397.UnitriangularStructure

/-!
# Conjugacy Classes of $\mathrm{UT}_3(\mathbb{F}_3)$

This module formalizes Section 3.3.2 (`Paper-AMC2025-nbvan-v6.tex`, lines 641–684) of
Bich Van Nguyen and Nguyen Cao Manh Thang, *"Representation Theory of $UT_3(\mathbb{F}_3)$ and its
Applications to Equivariant Decomposition in Neural Architectures"* (`arXiv:2507.08397v1`).

We establish the coordinate criterion for conjugacy in $\mathrm{UT}_3(\mathbb{F}_3)$, explicitly
list the $11$ conjugacy classes $C_1, \dots, C_{11}$ (three central singletons and eight classes of
size $3$) together with their canonical representatives `ut3ClassRep`, prove the equivalence
`Fin 11 ≃ ConjClasses (UT_3(𝔽_3))`, and deduce that $\mathrm{UT}_3(\mathbb{F}_3)$ admits exactly
$11$ complex irreducible characters.

## Main declarations

* `isConj_ut3_zmod3_iff`: two elements $g(a, b, c)$ and $g(a', b', c')$ of
  $\mathrm{UT}_3(\mathbb{F}_3)$ are conjugate if and only if $a = a'$, $c = c'$, and
  $(a = 0 \wedge c = 0 \to b = b')$.
* `ut3ClassRep`, `ut3ClassRep_zero`–`ut3ClassRep_ten`: representatives of $C_1, \dots, C_{11}$.
* `ut3ConjClassFinset`, `ut3ConjClassFinset_zero`–`ut3ConjClassFinset_ten`,
  `coe_ut3ConjClassFinset_eq_carrier`: explicit finite sets $C_1, \dots, C_{11}$ and their
  identification with the `ConjClasses` carriers.
* `card_ut3ConjClassFinset_of_lt_three`, `card_ut3ConjClassFinset_of_three_le`: class sizes
  (`1` for $C_1, C_2, C_3$ and `3` for $C_4, \dots, C_{11}$).
* `ut3ConjClassesEquiv`, `ut3ConjClassesEquiv_apply`, `card_conjClasses_ut3_zmod3`,
  `card_irreducibleCharacters_ut3_zmod3`: bijection with `Fin 11` and counts of conjugacy classes
  and complex irreducible characters.

## Source correspondence

* Section 3.3.2 (`Paper-AMC2025-nbvan-v6.tex`, lines 641–684, and Table 1):
  `isConj_ut3_zmod3_iff`, `ut3ClassRep`, `ut3ConjClassFinset`, `coe_ut3ConjClassFinset_eq_carrier`,
  `card_ut3ConjClassFinset_of_lt_three`, `card_ut3ConjClassFinset_of_three_le`,
  `ut3ConjClassesEquiv`, `card_conjClasses_ut3_zmod3`, `card_irreducibleCharacters_ut3_zmod3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_08397

open Matrix Subgroup

/-! ### Classification of the $11$ Conjugacy Classes of $\mathrm{UT}_3(\mathbb{F}_3)$ -/

private lemma zmod3_mul_self_eq_one : ∀ {u : ZMod 3}, u ≠ 0 → u * u = 1 := by
  decide

/-- Two elements $g(a, b, c)$ and $g(a', b', c')$ of $\mathrm{UT}_3(\mathbb{F}_3)$ are conjugate if
and only if $a = a'$, $c = c'$, and whenever $a = c = 0$ one also has $b = b'$. -/
theorem isConj_ut3_zmod3_iff (a b c a' b' c' : ZMod 3) :
    IsConj (ut3 a b c) (ut3 a' b' c') ↔ a = a' ∧ c = c' ∧ (a = 0 ∧ c = 0 → b = b') := by
  rw [isConj_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    rw [← ut3_coords g, conj_ut3, ut3_inj] at hg
    rcases hg with ⟨rfl, hb, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    rintro ⟨rfl, rfl⟩
    simpa using hb
  · rintro ⟨rfl, rfl, h0⟩
    by_cases hc : c = 0
    · subst hc
      by_cases ha : a = 0
      · subst ha
        rw [h0 ⟨rfl, rfl⟩]
        exact ⟨1, by simp⟩
      · refine ⟨ut3 0 0 (a * (b - b')), ?_⟩
        rw [conj_ut3, ut3_inj]
        refine ⟨rfl, ?_, rfl⟩
        have ha2 : a * a = 1 := zmod3_mul_self_eq_one ha
        linear_combination -(b - b') * ha2
    · refine ⟨ut3 ((b' - b) * c) 0 0, ?_⟩
      rw [conj_ut3, ut3_inj]
      refine ⟨rfl, ?_, rfl⟩
      have hc2 : c * c = 1 := zmod3_mul_self_eq_one hc
      linear_combination (b' - b) * hc2

/-- Representatives of the $11$ conjugacy classes $C_1, \dots, C_{11}$ of
$\mathrm{UT}_3(\mathbb{F}_3)$ in canonical order:
$I_3, g(0,1,0), g(0,2,0), g(0,0,1), g(0,0,2), g(1,0,0), g(1,0,1), g(1,0,2), g(2,0,0), g(2,0,1),
g(2,0,2)$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3ClassRep : Fin 11 → TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)
  | ⟨0, _⟩ => ut3 0 0 0
  | ⟨1, _⟩ => ut3 0 1 0
  | ⟨2, _⟩ => ut3 0 2 0
  | ⟨3, _⟩ => ut3 0 0 1
  | ⟨4, _⟩ => ut3 0 0 2
  | ⟨5, _⟩ => ut3 1 0 0
  | ⟨6, _⟩ => ut3 1 0 1
  | ⟨7, _⟩ => ut3 1 0 2
  | ⟨8, _⟩ => ut3 2 0 0
  | ⟨9, _⟩ => ut3 2 0 1
  | ⟨10, _⟩ => ut3 2 0 2

@[simp, grind =]
theorem ut3ClassRep_zero : ut3ClassRep 0 = 1 :=
  ut3_zero

@[simp, grind =]
theorem ut3ClassRep_one : ut3ClassRep 1 = ut3 0 1 0 := by
  rfl

@[simp, grind =]
theorem ut3ClassRep_two : ut3ClassRep 2 = ut3 0 2 0 := by
  rfl

@[simp, grind =]
theorem ut3ClassRep_three : ut3ClassRep 3 = ut3 0 0 1 := by
  rfl

@[simp, grind =]
theorem ut3ClassRep_four : ut3ClassRep 4 = ut3 0 0 2 := by
  rfl

@[simp, grind =]
theorem ut3ClassRep_five : ut3ClassRep 5 = ut3 1 0 0 := by
  rfl

@[simp, grind =]
theorem ut3ClassRep_six : ut3ClassRep 6 = ut3 1 0 1 := by
  rfl

@[simp, grind =]
theorem ut3ClassRep_seven : ut3ClassRep 7 = ut3 1 0 2 := by
  rfl

@[simp, grind =]
theorem ut3ClassRep_eight : ut3ClassRep 8 = ut3 2 0 0 := by
  rfl

@[simp, grind =]
theorem ut3ClassRep_nine : ut3ClassRep 9 = ut3 2 0 1 := by
  rfl

@[simp, grind =]
theorem ut3ClassRep_ten : ut3ClassRep 10 = ut3 2 0 2 := by
  rfl

/-- The $11$ explicit conjugacy-class finite sets $C_1, \dots, C_{11}$ of
$\mathrm{UT}_3(\mathbb{F}_3)$: three central singletons $\{g(0, b, 0)\}$ for indices $0, 1, 2$, and
eight three-element sets $\{g(a, 0, c), g(a, 1, c), g(a, 2, c)\}$ for $(a, c) \neq (0, 0)$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3ConjClassFinset :
    Fin 11 → Finset (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
  | ⟨0, _⟩ => {ut3 0 0 0}
  | ⟨1, _⟩ => {ut3 0 1 0}
  | ⟨2, _⟩ => {ut3 0 2 0}
  | ⟨3, _⟩ => {ut3 0 0 1, ut3 0 1 1, ut3 0 2 1}
  | ⟨4, _⟩ => {ut3 0 0 2, ut3 0 1 2, ut3 0 2 2}
  | ⟨5, _⟩ => {ut3 1 0 0, ut3 1 1 0, ut3 1 2 0}
  | ⟨6, _⟩ => {ut3 1 0 1, ut3 1 1 1, ut3 1 2 1}
  | ⟨7, _⟩ => {ut3 1 0 2, ut3 1 1 2, ut3 1 2 2}
  | ⟨8, _⟩ => {ut3 2 0 0, ut3 2 1 0, ut3 2 2 0}
  | ⟨9, _⟩ => {ut3 2 0 1, ut3 2 1 1, ut3 2 2 1}
  | ⟨10, _⟩ => {ut3 2 0 2, ut3 2 1 2, ut3 2 2 2}

@[simp, grind =]
theorem ut3ConjClassFinset_zero : ut3ConjClassFinset 0 = {1} := by
  simp [ut3ConjClassFinset]

@[simp, grind =]
theorem ut3ConjClassFinset_one : ut3ConjClassFinset 1 = {ut3 0 1 0} := by
  rfl

@[simp, grind =]
theorem ut3ConjClassFinset_two : ut3ConjClassFinset 2 = {ut3 0 2 0} := by
  rfl

@[simp, grind =]
theorem ut3ConjClassFinset_three :
    ut3ConjClassFinset 3 = {ut3 0 0 1, ut3 0 1 1, ut3 0 2 1} := by
  rfl

@[simp, grind =]
theorem ut3ConjClassFinset_four :
    ut3ConjClassFinset 4 = {ut3 0 0 2, ut3 0 1 2, ut3 0 2 2} := by
  rfl

@[simp, grind =]
theorem ut3ConjClassFinset_five :
    ut3ConjClassFinset 5 = {ut3 1 0 0, ut3 1 1 0, ut3 1 2 0} := by
  rfl

@[simp, grind =]
theorem ut3ConjClassFinset_six :
    ut3ConjClassFinset 6 = {ut3 1 0 1, ut3 1 1 1, ut3 1 2 1} := by
  rfl

@[simp, grind =]
theorem ut3ConjClassFinset_seven :
    ut3ConjClassFinset 7 = {ut3 1 0 2, ut3 1 1 2, ut3 1 2 2} := by
  rfl

@[simp, grind =]
theorem ut3ConjClassFinset_eight :
    ut3ConjClassFinset 8 = {ut3 2 0 0, ut3 2 1 0, ut3 2 2 0} := by
  rfl

@[simp, grind =]
theorem ut3ConjClassFinset_nine :
    ut3ConjClassFinset 9 = {ut3 2 0 1, ut3 2 1 1, ut3 2 2 1} := by
  rfl

@[simp, grind =]
theorem ut3ConjClassFinset_ten :
    ut3ConjClassFinset 10 = {ut3 2 0 2, ut3 2 1 2, ut3 2 2 2} := by
  rfl

private lemma zmod3_eq_zero_or_one_or_two : ∀ b : ZMod 3, b = 0 ∨ b = 1 ∨ b = 2 := by
  decide

private lemma carrier_mk_ut3_zero_zero (b : ZMod 3) :
    (({ut3 0 b 0} : Finset (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) :
      Set (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) =
        (ConjClasses.mk (ut3 0 b 0)).carrier := by
  ext g
  rw [← ut3_coords g]
  simp only [Finset.coe_singleton, Set.mem_singleton_iff, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_ut3_zmod3_iff, ut3_inj]
  tauto

private lemma carrier_mk_ut3_of_ne_zero {a c : ZMod 3} (h : a ≠ 0 ∨ c ≠ 0) :
    (({ut3 a 0 c, ut3 a 1 c, ut3 a 2 c} :
      Finset (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) :
        Set (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) =
          (ConjClasses.mk (ut3 a 0 c)).carrier := by
  ext g
  rw [← ut3_coords g]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_ut3_zmod3_iff,
    ut3_inj]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, hb, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩)
    · exact ⟨rfl, rfl, fun _ ↦ hb⟩
    · exact ⟨rfl, rfl, fun ⟨ha, hc⟩ ↦ False.elim (h.elim (· ha) (· hc))⟩
    · exact ⟨rfl, rfl, fun ⟨ha, hc⟩ ↦ False.elim (h.elim (· ha) (· hc))⟩
  · rintro ⟨rfl, rfl, _⟩
    rcases zmod3_eq_zero_or_one_or_two (ut3CoordB g) with hb | hb | hb <;> simp [hb]

/-- Every `ut3ConjClassFinset i` coincides as a set with the carrier of the conjugacy class of
`ut3ClassRep i`. -/
theorem coe_ut3ConjClassFinset_eq_carrier (i : Fin 11) :
    (ut3ConjClassFinset i : Set (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) =
      (ConjClasses.mk (ut3ClassRep i)).carrier := by
  fin_cases i
  · exact carrier_mk_ut3_zero_zero 0
  · exact carrier_mk_ut3_zero_zero 1
  · exact carrier_mk_ut3_zero_zero 2
  · exact carrier_mk_ut3_of_ne_zero (Or.inr (by decide))
  · exact carrier_mk_ut3_of_ne_zero (Or.inr (by decide))
  · exact carrier_mk_ut3_of_ne_zero (Or.inl (by decide))
  · exact carrier_mk_ut3_of_ne_zero (Or.inl (by decide))
  · exact carrier_mk_ut3_of_ne_zero (Or.inl (by decide))
  · exact carrier_mk_ut3_of_ne_zero (Or.inl (by decide))
  · exact carrier_mk_ut3_of_ne_zero (Or.inl (by decide))
  · exact carrier_mk_ut3_of_ne_zero (Or.inl (by decide))

private lemma card_ut3_triple (a c : ZMod 3) :
    ({ut3 a 0 c, ut3 a 1 c, ut3 a 2 c} :
      Finset (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton, ut3_inj]
    decide
  · simp only [Finset.mem_insert, Finset.mem_singleton, ut3_inj]
    decide

/-- Each of the three central conjugacy classes $C_1, C_2, C_3$ (`i.val < 3`) has size $1$. -/
theorem card_ut3ConjClassFinset_of_lt_three {i : Fin 11} (hi : i.val < 3) :
    (ut3ConjClassFinset i).card = 1 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact Finset.card_singleton _
  | ⟨_ + 3, _⟩ => simp at hi

/-- Each of the eight non-central conjugacy classes $C_4, \dots, C_{11}$ (`3 ≤ i.val`) has
size $3$. -/
theorem card_ut3ConjClassFinset_of_three_le {i : Fin 11} (hi : 3 ≤ i.val) :
    (ut3ConjClassFinset i).card = 3 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp at hi
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ =>
    exact card_ut3_triple _ _

/-- Index in `Fin 11` of the conjugacy class of $g(a, b, c) \in \mathrm{UT}_3(\mathbb{F}_3)$,
mapping central elements $g(0, b, 0)$ to `0, 1, 2` and non-central elements $g(a, b, c)$ to
`3 * a.val + c.val + 2`. -/
@[nolint defsWithUnderscore]
def ut3ClassIdx (a b c : ZMod 3) : Fin 11 :=
  if a = 0 ∧ c = 0 then
    ⟨b.val, by
      have := b.val_lt
      omega⟩
  else
    ⟨3 * a.val + c.val + 2, by
      have := a.val_lt
      have := c.val_lt
      omega⟩

/-- Conjugacy-class index `ut3ClassIdx` is invariant under group conjugacy in
$\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem ut3ClassIdx_eq_of_isConj {g h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)}
    (hconj : IsConj g h) :
    ut3ClassIdx (ut3CoordA g) (ut3CoordB g) (ut3CoordC g) =
      ut3ClassIdx (ut3CoordA h) (ut3CoordB h) (ut3CoordC h) := by
  rw [← ut3_coords g, ← ut3_coords h, isConj_ut3_zmod3_iff] at hconj
  rcases hconj with ⟨ha, hc, h0⟩
  simp only [ut3ClassIdx, ha, hc]
  split_ifs with hcentral
  · rw [h0 ⟨ha.trans hcentral.1, hc.trans hcentral.2⟩]
  · rfl

/-- Bijection between `Fin 11` and the conjugacy classes of $\mathrm{UT}_3(\mathbb{F}_3)$ given by
`i ↦ ConjClasses.mk (ut3ClassRep i)`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3ConjClassesEquiv :
    Fin 11 ≃ ConjClasses (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) where
  toFun i := ConjClasses.mk (ut3ClassRep i)
  invFun := Quotient.lift (fun g ↦ ut3ClassIdx (ut3CoordA g) (ut3CoordB g) (ut3CoordC g))
    fun _ _ h ↦ ut3ClassIdx_eq_of_isConj h
  left_inv i := by
    change ut3ClassIdx (ut3CoordA (ut3ClassRep i)) (ut3CoordB (ut3ClassRep i))
      (ut3CoordC (ut3ClassRep i)) = i
    fin_cases i <;> simp [ut3ClassRep, ut3ClassIdx] <;> rfl
  right_inv x := by
    have hrep : ∀ {a b c : ZMod 3}, (a ≠ 0 ∨ c ≠ 0) → IsConj (ut3 a 0 c) (ut3 a b c) :=
      fun {a b c} h ↦ (isConj_ut3_zmod3_iff a 0 c a b c).mpr
        ⟨rfl, rfl, fun ⟨ha, hc⟩ ↦ False.elim (h.elim (· ha) (· hc))⟩
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    change ConjClasses.mk (ut3ClassRep (ut3ClassIdx (ut3CoordA g) (ut3CoordB g) (ut3CoordC g))) =
      ConjClasses.mk g
    rw [← ut3_coords g]
    generalize ut3CoordA g = a, ut3CoordB g = b, ut3CoordC g = c
    simp only [ut3CoordA_ut3, ut3CoordB_ut3, ut3CoordC_ut3, ConjClasses.mk_eq_mk_iff_isConj]
    fin_cases a <;> fin_cases c
    · fin_cases b
      · exact IsConj.refl _
      · exact IsConj.refl _
      · exact IsConj.refl _
    · exact hrep (Or.inr (by decide))
    · exact hrep (Or.inr (by decide))
    · exact hrep (Or.inl (by decide))
    · exact hrep (Or.inl (by decide))
    · exact hrep (Or.inl (by decide))
    · exact hrep (Or.inl (by decide))
    · exact hrep (Or.inl (by decide))
    · exact hrep (Or.inl (by decide))

@[simp]
theorem ut3ConjClassesEquiv_apply (i : Fin 11) :
    ut3ConjClassesEquiv i = ConjClasses.mk (ut3ClassRep i) := by
  rfl

/-- The group $\mathrm{UT}_3(\mathbb{F}_3)$ has exactly $11$ conjugacy classes. -/
theorem card_conjClasses_ut3_zmod3 :
    Nat.card (ConjClasses (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) = 11 := by
  rw [← Nat.card_congr ut3ConjClassesEquiv, Nat.card_fin]

/-- Consequently, $\mathrm{UT}_3(\mathbb{F}_3)$ has exactly $11$ distinct complex irreducible
characters (non-isomorphic irreducible complex representations). -/
theorem card_irreducibleCharacters_ut3_zmod3 :
    Nat.card (TauCeti.irreducibleCharacters ℂ
      (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) = 11 := by
  rw [card_irreducibleCharacters_complex_eq_card_conjClasses, card_conjClasses_ut3_zmod3]

end Papers.arxiv_2507_08397
