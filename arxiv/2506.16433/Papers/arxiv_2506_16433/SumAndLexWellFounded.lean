module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Coinductive
   well-foundedness", arXiv:2506.16433 (v2), https://arxiv.org/abs/2506.16433v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16433.ExistsWellFoundedSets

import Mathlib.Data.Fin.Basic

/-!
# Ordinal Sums, Coproducts, and Lexicographic Products of Well-Founded Sets

This module formalizes Section 6 Part 2 (`\label{sec: wfs}`, `Constructive_LNP2.tex:1698-1783`) of
Iosif Petrakis, *Coinductive well-foundedness* (`arXiv:2506.16433v2`), under standard Lean axioms:
the ordinal sum `\mathcal{X} + \mathcal{Y}`, the coproduct counterexample and sharp categorical
repairs in `(\mathbf{SetExtIneq}, \mathbf{StrExtFun})` and
`(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})`, and the lexicographic product
`\mathcal{X} \times_{\mathrm{lex}} \mathcal{Y}` with projection and dichotomy benchmarks.

## Main declarations

- `SetExtIneq.sum`, `SetExtIneqRel.sum`, `SetExtIneqRel.sumTag`, `SetExtIneqRel.sumInl`,
  `SetExtIneqRel.sumInr`, `SetExtIneqRel.sum_isExistsWF`, `ExistsWFSet.sum`,
  `SetExtIneqRel.sum_isStrong`, `SetExtIneqRel.sum_isDichotomous`.
- `not_exists_sum_desc_id_nat`, `not_isColimit_sumBinaryCofan_setExtIneqRel_nat`,
  `not_isColimit_sumBinaryCofan_existsWFSet_nat`, `SetExtIneq.sumBinaryCofanIsColimit`,
  `SetExtIneqRel.disjSum`, `ExistsWFSet.disjSum`, `ExistsWFSet.disjSumBinaryCofanIsColimit`.
- `SetExtIneqRel.lexProd`, `SetExtIneqRel.lexProd_isExistsWF`, `ExistsWFSet.lexProd`,
  `SetExtIneqRel.lexProd_isStrong`, `SetExtIneqRel.isStrong_of_lexProd_isStrong`,
  `SetExtIneqRel.isDichotomous_of_lexProd_isDichotomous`,
  `SetExtIneqRel.lexProd_isDichotomous_of_isDiscrete`, `lexProd_fst_not_preservesLt_nat`,
  `lexProd_snd_not_preservesLt_nat`, `emptyRelTwo`, `not_isDichotomous_emptyRelTwo_lexProd_bool2`.

## Source correspondence

- `\label{prp: basic2}`(iv) (`Constructive_LNP2.tex:1698-1705, 1720-1731, 1736`):
  `SetExtIneqRel.sum`, `SetExtIneqRel.sumTag`, `SetExtIneqRel.sum_rel_iff_tagged`,
  `SetExtIneqRel.sum_ne_iff_sumTag`, `SetExtIneqRel.sum_lt_iff_sumTag`, `SetExtIneqRel.sumInl`,
  `SetExtIneqRel.sumInr`, `SetExtIneqRel.sum_isExistsWF`, `ExistsWFSet.sum`,
  `SetExtIneqRel.sum_isStrong`, `SetExtIneqRel.sum_isDichotomous`.
- `Constructive_LNP2.tex:1736-1737`: `SetExtIneqRel.sumBinaryCofan`, `ExistsWFSet.sumBinaryCofan`,
  `not_exists_strExtFunRel_sum_desc_id_nat`, `not_exists_sum_desc_id_nat`,
  `not_isColimit_sumBinaryCofan_setExtIneqRel_nat`,
  `not_isColimit_sumBinaryCofan_existsWFSet_nat`, `SetExtIneq.sumBinaryCofanIsColimit`,
  `SetExtIneqRel.disjSum`, `SetExtIneqRel.disjSumDesc_ofFun_spec`, `ExistsWFSet.disjSum`,
  `ExistsWFSet.disjSumBinaryCofanIsColimit`.
- `\label{prp: lex}` (`Constructive_LNP2.tex:1739-1783`): `SetExtIneqRel.lexProd`,
  `SetExtIneqRel.lexProd_isExistsWF`, `ExistsWFSet.lexProd`, `SetExtIneqRel.lexProd_isStrong`,
  `SetExtIneqRel.isStrong_of_lexProd_isStrong`,
  `SetExtIneqRel.isDichotomous_of_lexProd_isDichotomous`,
  `SetExtIneqRel.lexProd_isDichotomous_of_isDiscrete`, `lexProd_fst_not_preservesLt_nat`,
  `lexProd_snd_not_preservesLt_nat`, `emptyRelTwo`, `not_isDichotomous_emptyRelTwo_lexProd_bool2`.

## Formalization Notes

- `Constructive_LNP2.tex:1736-1737`: `\mathcal{X} + \mathcal{Y}` under the ordinal sum (`1703`)
  is stated to be a coproduct in `(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})`, but on
  `\mathcal{N} + \mathcal{N}`, `(0, 1) < (1, 0)` blocks `(\mathrm{id}_{\mathcal{N}},
  \mathrm{id}_{\mathcal{N}})` (`not_isColimit_sumBinaryCofan_existsWFSet_nat`). Both sharp repairs
  are proved: `SetExtIneq.sumBinaryCofanIsColimit` in `(\mathbf{SetExtIneq}, \mathbf{StrExtFun})`
  and `ExistsWFSet.disjSumBinaryCofanIsColimit` on `disjSum`.
-/

public section

namespace Papers.arxiv_2506_16433

open CategoryTheory

universe u v w

/-! ### 1. Ordinal sum of existentially well-founded sets -/

namespace SetExtIneq

/-- Disjoint-union `Setoid` on `X ⊕ Y` for `X, Y ∈ \mathbf{SetExtIneq}`. -/
@[expose] def sumSetoid (X : SetExtIneq.{u}) (Y : SetExtIneq.{v}) : Setoid (X ⊕ Y) where
  r | Sum.inl x, Sum.inl x' => x ≈ x' | Sum.inl _, Sum.inr _ => False
    | Sum.inr _, Sum.inl _ => False | Sum.inr y, Sum.inr y' => y ≈ y'
  iseqv :=
    ⟨by rintro (x | y) <;> exact Setoid.refl _,
     by rintro (x₁ | y₁) (x₂ | y₂) h; exacts [Setoid.symm h, h, h, Setoid.symm h],
     by rintro (x₁ | y₁) (x₂ | y₂) (x₃ | y₃) h₁ h₂
        exacts [Setoid.trans h₁ h₂, h₂.elim, h₁.elim, h₁.elim,
          h₁.elim, h₁.elim, h₂.elim, Setoid.trans h₁ h₂]⟩

/-- Disjoint-union object `X + Y` in `\mathbf{SetExtIneq}` with summandwise equality and
apartness across distinct summands. -/
@[expose] def sum (X : SetExtIneq.{u}) (Y : SetExtIneq.{v}) : SetExtIneq.{max u v} where
  toBishopSet := @BishopSet.of (X ⊕ Y) (sumSetoid X Y)
  ne | Sum.inl x, Sum.inl x' => X.ne x x' | Sum.inl _, Sum.inr _ => True
     | Sum.inr _, Sum.inl _ => True | Sum.inr y, Sum.inr y' => Y.ne y y'
  irrefl' := by
    rintro (x₁ | y₁) (x₂ | y₂) heq hne
    exacts [X.toSetIneq.irrefl heq hne, heq, heq, Y.toSetIneq.irrefl heq hne]
  symm' := by
    rintro (x₁ | y₁) (x₂ | y₂) hne
    exacts [X.toSetIneq.ne_symm hne, trivial, trivial, Y.toSetIneq.ne_symm hne]
  ne_congr' := by
    rintro (x₁ | y₁) (x₂ | y₂) (x₃ | y₃) (x₄ | y₄) ha hb hne
    all_goals try exact False.elim ha
    all_goals try exact False.elim hb
    exacts [X.ne_congr ha hb hne, trivial, trivial, Y.ne_congr ha hb hne]

/-- Left canonical injection `\mathrm{inj}_X : X → X + Y` in `StrExtFun`. -/
def sumInl (X : SetExtIneq.{u}) (Y : SetExtIneq.{v}) :
    StrExtFun X.toSetIneq (X.sum Y).toSetIneq := ⟨⟨Sum.inl, fun _ _ h ↦ h⟩, fun _ _ h ↦ h⟩
@[simp] lemma sumInl_apply (X : SetExtIneq.{u}) (Y : SetExtIneq.{v}) (x : X) :
    sumInl X Y x = Sum.inl x := by rfl

/-- Right canonical injection `\mathrm{inj}_Y : Y → X + Y` in `StrExtFun`. -/
def sumInr (X : SetExtIneq.{u}) (Y : SetExtIneq.{v}) :
    StrExtFun Y.toSetIneq (X.sum Y).toSetIneq := ⟨⟨Sum.inr, fun _ _ h ↦ h⟩, fun _ _ h ↦ h⟩
@[simp] lemma sumInr_apply (X : SetExtIneq.{u}) (Y : SetExtIneq.{v}) (y : Y) :
    sumInr X Y y = Sum.inr y := by rfl

end SetExtIneq

namespace SetExtIneqRel

/-- Disjoint-union `Setoid` on `X ⊕ Y` for `X, Y ∈ \mathbf{SetExtIneqRel}`. -/
@[expose] def sumSetoid (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) : Setoid (X ⊕ Y) :=
  SetExtIneq.sumSetoid X.toSetExtIneq Y.toSetExtIneq

/-- Ordinal sum `\mathcal{X} + \mathcal{Y}` in `\mathbf{SetExtIneqRel}` on `X ⊕ Y`, placing
every left-summand element `Sum.inl x` strictly below every right-summand element `Sum.inr y`. -/
@[expose] def sum (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) : SetExtIneqRel.{max u v} where
  toSetExtIneq := X.toSetExtIneq.sum Y.toSetExtIneq
  lt | Sum.inl x, Sum.inl x' => X.lt x x' | Sum.inl _, Sum.inr _ => True
     | Sum.inr _, Sum.inl _ => False | Sum.inr y, Sum.inr y' => Y.lt y y'
  lt_congr' := by
    rintro (x₁ | y₁) (x₂ | y₂) (x₃ | y₃) (x₄ | y₄) ha hb hlt
    all_goals try exact False.elim ha
    all_goals try exact False.elim hb
    exacts [X.lt_congr ha hb hlt, hlt, hlt, Y.lt_congr ha hb hlt]

section
variable (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v})

@[simp] lemma sum_inl_rel_inl (x x' : X) :
    @HasEquiv.Equiv (X.sum Y) _ (Sum.inl x) (Sum.inl x') ↔ x ≈ x' := by rfl
@[simp] lemma sum_inr_rel_inr (y y' : Y) :
    @HasEquiv.Equiv (X.sum Y) _ (Sum.inr y) (Sum.inr y') ↔ y ≈ y' := by rfl
@[simp] lemma sum_inl_rel_inr (x : X) (y : Y) :
    ¬ @HasEquiv.Equiv (X.sum Y) _ (Sum.inl x) (Sum.inr y) := id
@[simp] lemma sum_inr_rel_inl (y : Y) (x : X) :
    ¬ @HasEquiv.Equiv (X.sum Y) _ (Sum.inr y) (Sum.inl x) := id
@[simp] lemma sum_inl_ne_inl (x₁ x₂ : X) :
    (X.sum Y).ne (Sum.inl x₁) (Sum.inl x₂) ↔ X.ne x₁ x₂ := by rfl
@[simp] lemma sum_inr_ne_inr (y₁ y₂ : Y) :
    (X.sum Y).ne (Sum.inr y₁) (Sum.inr y₂) ↔ Y.ne y₁ y₂ := by rfl
@[simp] lemma sum_inl_ne_inr (x : X) (y : Y) : (X.sum Y).ne (Sum.inl x) (Sum.inr y) := trivial
@[simp] lemma sum_inr_ne_inl (y : Y) (x : X) : (X.sum Y).ne (Sum.inr y) (Sum.inl x) := trivial
@[simp] lemma sum_inl_lt_inl (x₁ x₂ : X) :
    (X.sum Y).lt (Sum.inl x₁) (Sum.inl x₂) ↔ X.lt x₁ x₂ := by rfl
@[simp] lemma sum_inr_lt_inr (y₁ y₂ : Y) :
    (X.sum Y).lt (Sum.inr y₁) (Sum.inr y₂) ↔ Y.lt y₁ y₂ := by rfl
@[simp] lemma sum_inl_lt_inr (x : X) (y : Y) : (X.sum Y).lt (Sum.inl x) (Sum.inr y) := trivial
@[simp] lemma sum_inr_lt_inl (y : Y) (x : X) : ¬ (X.sum Y).lt (Sum.inr y) (Sum.inl x) := id

end

/-- Summand tag `α ⊕ β → Fin 2` sending `Sum.inl x` to `0` and `Sum.inr y` to `1`. -/
def sumTag {α : Type u} {β : Type v} : α ⊕ β → Fin 2 | Sum.inl _ => 0 | Sum.inr _ => 1
@[simp] lemma sumTag_inl {α : Type u} {β : Type v} (x : α) :
    sumTag (Sum.inl x : α ⊕ β) = 0 := by rfl
@[simp] lemma sumTag_inr {α : Type u} {β : Type v} (y : β) :
    sumTag (Sum.inr y : α ⊕ β) = 1 := by rfl

private lemma sum_inl_inj {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}} {x₁ x₂ : X}
    (h : (Sum.inl x₁ : X.sum Y) = Sum.inl x₂) : x₁ = x₂ := by
  cases (show @Eq (X ⊕ Y) _ _ from h); rfl
private lemma sum_inr_inj {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}} {y₁ y₂ : Y}
    (h : (Sum.inr y₁ : X.sum Y) = Sum.inr y₂) : y₁ = y₂ := by
  cases (show @Eq (X ⊕ Y) _ _ from h); rfl
private lemma sum_inl_ne_inr_eq {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}} {x : X} {y : Y}
    (h : (Sum.inl x : X.sum Y) = Sum.inr y) : False := by cases (show @Eq (X ⊕ Y) _ _ from h)

/-- Tagged characterization of `=_{X + Y}` via `(0, x)` and `(1, y)` summand decomposition. -/
theorem sum_rel_iff_tagged (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (w₁ w₂ : X.sum Y) :
    w₁ ≈ w₂ ↔ (∃ x₁ x₂ : X, w₁ = Sum.inl x₁ ∧ w₂ = Sum.inl x₂ ∧ x₁ ≈ x₂) ∨
      (∃ y₁ y₂ : Y, w₁ = Sum.inr y₁ ∧ w₂ = Sum.inr y₂ ∧ y₁ ≈ y₂) := by
  rcases w₁ with x₁ | y₁ <;> rcases w₂ with x₂ | y₂
  · exact ⟨fun h ↦ Or.inl ⟨x₁, x₂, rfl, rfl, h⟩, fun h ↦ h.elim
      (fun ⟨_, _, h₁, h₂, hr⟩ ↦ sum_inl_inj h₁ ▸ sum_inl_inj h₂ ▸ hr)
      fun ⟨_, _, h₁, _, _⟩ ↦ (sum_inl_ne_inr_eq h₁).elim⟩
  · exact ⟨False.elim, fun h ↦ h.elim (fun ⟨_, _, _, h₂, _⟩ ↦ (sum_inl_ne_inr_eq h₂.symm).elim)
      fun ⟨_, _, h₁, _, _⟩ ↦ (sum_inl_ne_inr_eq h₁).elim⟩
  · exact ⟨False.elim, fun h ↦ h.elim (fun ⟨_, _, h₁, _, _⟩ ↦ (sum_inl_ne_inr_eq h₁.symm).elim)
      fun ⟨_, _, _, h₂, _⟩ ↦ (sum_inl_ne_inr_eq h₂).elim⟩
  · exact ⟨fun h ↦ Or.inr ⟨y₁, y₂, rfl, rfl, h⟩, fun h ↦ h.elim
      (fun ⟨_, _, h₁, _, _⟩ ↦ (sum_inl_ne_inr_eq h₁.symm).elim)
      fun ⟨_, _, h₁, h₂, hr⟩ ↦ sum_inr_inj h₁ ▸ sum_inr_inj h₂ ▸ hr⟩

/-- Tagged characterization of `\neq_{X + Y}` matching `i \neq_{\mathbb{2}} j \vee \cdots`. -/
theorem sum_ne_iff_sumTag (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (w₁ w₂ : X.sum Y) :
    (X.sum Y).ne w₁ w₂ ↔ SetExtIneq.bool2.ne (sumTag w₁) (sumTag w₂) ∨
      (∃ x₁ x₂ : X, w₁ = Sum.inl x₁ ∧ w₂ = Sum.inl x₂ ∧ X.ne x₁ x₂) ∨
      (∃ y₁ y₂ : Y, w₁ = Sum.inr y₁ ∧ w₂ = Sum.inr y₂ ∧ Y.ne y₁ y₂) := by
  rcases w₁ with x₁ | y₁ <;> rcases w₂ with x₂ | y₂
  · refine ⟨fun h ↦ Or.inr (Or.inl ⟨x₁, x₂, rfl, rfl, h⟩), ?_⟩
    rintro (hb | ⟨_, _, h₁, h₂, hr⟩ | ⟨_, _, h₁, _, _⟩)
    exacts [(((SetExtIneq.bool2_ne 0 0).mp hb) rfl).elim,
      sum_inl_inj h₁ ▸ sum_inl_inj h₂ ▸ hr, (sum_inl_ne_inr_eq h₁).elim]
  · exact ⟨fun _ ↦ Or.inl ((SetExtIneq.bool2_ne 0 1).mpr (by decide)), fun _ ↦ trivial⟩
  · exact ⟨fun _ ↦ Or.inl ((SetExtIneq.bool2_ne 1 0).mpr (by decide)), fun _ ↦ trivial⟩
  · refine ⟨fun h ↦ Or.inr (Or.inr ⟨y₁, y₂, rfl, rfl, h⟩), ?_⟩
    rintro (hb | ⟨_, _, h₁, _, _⟩ | ⟨_, _, h₁, h₂, hr⟩)
    exacts [(((SetExtIneq.bool2_ne 1 1).mp hb) rfl).elim,
      (sum_inl_ne_inr_eq h₁.symm).elim, sum_inr_inj h₁ ▸ sum_inr_inj h₂ ▸ hr]

/-- Tagged characterization of `<_{X + Y}` matching `i <_{\mathbb{2}} j \vee \cdots`. -/
theorem sum_lt_iff_sumTag (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (w₁ w₂ : X.sum Y) :
    (X.sum Y).lt w₁ w₂ ↔ SetExtIneqRel.bool2.lt (sumTag w₁) (sumTag w₂) ∨
      (∃ x₁ x₂ : X, w₁ = Sum.inl x₁ ∧ w₂ = Sum.inl x₂ ∧ X.lt x₁ x₂) ∨
      (∃ y₁ y₂ : Y, w₁ = Sum.inr y₁ ∧ w₂ = Sum.inr y₂ ∧ Y.lt y₁ y₂) := by
  rcases w₁ with x₁ | y₁ <;> rcases w₂ with x₂ | y₂
  · refine ⟨fun h ↦ Or.inr (Or.inl ⟨x₁, x₂, rfl, rfl, h⟩), ?_⟩
    rintro (hb | ⟨_, _, h₁, h₂, hr⟩ | ⟨_, _, h₁, _, _⟩)
    exacts [(Nat.lt_irrefl 0 ((SetExtIneqRel.bool2_lt 0 0).mp hb)).elim,
      sum_inl_inj h₁ ▸ sum_inl_inj h₂ ▸ hr, (sum_inl_ne_inr_eq h₁).elim]
  · exact ⟨fun _ ↦ Or.inl ((SetExtIneqRel.bool2_lt 0 1).mpr (by decide)), fun _ ↦ trivial⟩
  · refine ⟨False.elim, ?_⟩; rintro (hb | ⟨_, _, h₁, _, _⟩ | ⟨_, _, _, h₂, _⟩)
    exacts [absurd ((SetExtIneqRel.bool2_lt 1 0).mp hb) (by decide),
      (sum_inl_ne_inr_eq h₁.symm).elim, (sum_inl_ne_inr_eq h₂).elim]
  · refine ⟨fun h ↦ Or.inr (Or.inr ⟨y₁, y₂, rfl, rfl, h⟩), ?_⟩
    rintro (hb | ⟨_, _, h₁, _, _⟩ | ⟨_, _, h₁, h₂, hr⟩)
    exacts [(Nat.lt_irrefl 1 ((SetExtIneqRel.bool2_lt 1 1).mp hb)).elim,
      (sum_inl_ne_inr_eq h₁.symm).elim, sum_inr_inj h₁ ▸ sum_inr_inj h₂ ▸ hr]

/-- Left canonical injection `\mathrm{inj}_X : X → X + Y` in `StrExtFunRel`. -/
def sumInl (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) : StrExtFunRel X (X.sum Y) :=
  ⟨SetExtIneq.sumInl X.toSetExtIneq Y.toSetExtIneq, fun _ _ h ↦ h⟩
@[simp] lemma sumInl_apply (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (x : X) :
    sumInl X Y x = Sum.inl x := by rfl

/-- Right canonical injection `\mathrm{inj}_Y : Y → X + Y` in `StrExtFunRel`. -/
def sumInr (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) : StrExtFunRel Y (X.sum Y) :=
  ⟨SetExtIneq.sumInr X.toSetExtIneq Y.toSetExtIneq, fun _ _ h ↦ h⟩
@[simp] lemma sumInr_apply (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (y : Y) :
    sumInr X Y y = Sum.inr y := by rfl

private lemma sum_isExistsWF_left_aux {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsExistsWF) {Q P : X.sum Y → Prop} (hQ : IsExtPred Q) (hP : IsExtPred P)
    (hstep : CoindStep (X.sum Y) Q P) (hex : ∃ x : X, Q (Sum.inl x)) : ∃ w : X.sum Y, P w := by
  have hQX : IsExtPred (fun x : X ↦ Q (Sum.inl x)) :=
    (isExtPred_iff _).mpr fun _ _ hxx' hqx ↦ (hQ.iff_of_rel hxx').mp hqx
  have hPX : IsExtPred (fun x : X ↦ P (Sum.inl x)) :=
    (isExtPred_iff _).mpr fun _ _ hxx' hpx ↦ (hP.iff_of_rel hxx').mp hpx
  have hstepX : CoindStep X (fun x ↦ Q (Sum.inl x)) (fun x ↦ P (Sum.inl x)) := by
    rw [coindStep_iff] at hstep ⊢; intro x hqx
    rcases hstep (Sum.inl x) hqx with hpx | ⟨x' | y', hlt, hqu⟩
    exacts [Or.inl hpx, Or.inr ⟨x', hlt, hqu⟩, hlt.elim]
  exact let ⟨x, hpx⟩ := (isExistsWF_iff X).mp hX hQX hPX hstepX hex; ⟨Sum.inl x, hpx⟩

/-- The ordinal sum `\mathcal{X} + \mathcal{Y}` of two existentially well-founded sets is
existentially well-founded, using `P_Y(y) := P((1, y)) \vee \exists x \in X,\; Q((0, x))`. -/
theorem sum_isExistsWF {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsExistsWF) (hY : Y.IsExistsWF) : (X.sum Y).IsExistsWF := by
  rw [isExistsWF_iff]; rintro Q P hQ hP hstep ⟨x₀ | y₀, hw₀⟩
  · exact sum_isExistsWF_left_aux hX hQ hP hstep ⟨x₀, hw₀⟩
  · let PY : Y → Prop := fun y ↦ P (Sum.inr y) ∨ ∃ x : X, Q (Sum.inl x)
    have hQY : IsExtPred (fun y : Y ↦ Q (Sum.inr y)) :=
      (isExtPred_iff _).mpr fun _ _ hyy' hqy ↦ (hQ.iff_of_rel hyy').mp hqy
    have hPY : IsExtPred PY := (isExtPred_iff _).mpr fun _ _ hyy' hpy ↦
      hpy.elim (fun hp ↦ Or.inl ((hP.iff_of_rel hyy').mp hp)) Or.inr
    have hstepY : CoindStep Y (fun y ↦ Q (Sum.inr y)) PY := by
      rw [coindStep_iff] at hstep ⊢; intro y hqy
      rcases hstep (Sum.inr y) hqy with hpy | ⟨x' | y', hlt, hqu⟩
      exacts [Or.inl (Or.inl hpy), Or.inl (Or.inr ⟨x', hqu⟩), Or.inr ⟨y', hlt, hqu⟩]
    rcases (isExistsWF_iff Y).mp hY hQY hPY hstepY ⟨y₀, hw₀⟩ with ⟨y, hpy | hexX⟩
    exacts [⟨Sum.inr y, hpy⟩, sum_isExistsWF_left_aux hX hQ hP hstep hexX]

/-- If `X` and `Y` are strong, then their ordinal sum `X.sum Y` is strong. -/
theorem sum_isStrong {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsStrong) (hY : Y.IsStrong) : (X.sum Y).IsStrong := by
  rw [isStrong_iff] at hX hY ⊢; rintro (x₁ | y₁) (x₂ | y₂) hlt
  exacts [hX hlt, trivial, hlt.elim, hY hlt]

/-- If `X` and `Y` are dichotomous, then their ordinal sum `X.sum Y` is dichotomous. -/
theorem sum_isDichotomous {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsDichotomous) (hY : Y.IsDichotomous) : (X.sum Y).IsDichotomous := by
  rw [isDichotomous_iff] at hX hY ⊢; rintro (x₁ | y₁) (x₂ | y₂) hne
  exacts [hX hne, Or.inl trivial, Or.inr trivial, hY hne]

/-- Binary cofan on the ordinal sum `X.sum Y` with injections `sumInl` and `sumInr`. -/
def sumBinaryCofan (X Y : SetExtIneqRel.{u}) : Limits.BinaryCofan X Y :=
  Limits.BinaryCofan.mk (P := X.sum Y)
    (StrExtRelHom.ofFun (sumInl X Y)) (StrExtRelHom.ofFun (sumInr X Y))

end SetExtIneqRel

namespace ExistsWFSet

/-- Ordinal sum `\mathcal{X} + \mathcal{Y}` of two existentially well-founded sets. -/
@[expose] def sum (X : ExistsWFSet.{u}) (Y : ExistsWFSet.{v}) : ExistsWFSet.{max u v} :=
  ⟨X.toSetExtIneqRel.sum Y.toSetExtIneqRel,
    SetExtIneqRel.sum_isExistsWF X.isExistsWF Y.isExistsWF⟩

/-- Binary cofan on the ordinal sum `X.sum Y` in `ExistsWFSet`. -/
def sumBinaryCofan (X Y : ExistsWFSet.{u}) : Limits.BinaryCofan X Y :=
  Limits.BinaryCofan.mk (P := X.sum Y)
    (homOf (SetExtIneqRel.sumInl X.toSetExtIneqRel Y.toSetExtIneqRel))
    (homOf (SetExtIneqRel.sumInr X.toSetExtIneqRel Y.toSetExtIneqRel))

end ExistsWFSet

/-! ### 2. Coproduct counterexample for the ordinal sum and sharp categorical repairs -/

/-- No `StrExtFunRel` morphism `\mathcal{N} + \mathcal{N} \to \mathcal{N}` restricts to the
identity on both summands, since `(0, 1) <_{\mathcal{N} + \mathcal{N}} (1, 0)` forces `1 < 0`. -/
theorem not_exists_strExtFunRel_sum_desc_id_nat :
    ¬ ∃ f : StrExtFunRel (SetExtIneqRel.nat.sum SetExtIneqRel.nat) SetExtIneqRel.nat,
      (∀ n : ℕ, f (Sum.inl (n : SetExtIneqRel.nat)) = n) ∧
      (∀ n : ℕ, f (Sum.inr (n : SetExtIneqRel.nat)) = n) := fun ⟨f, h₁, h₂⟩ ↦
  Nat.not_lt_zero 1 (h₁ 1 ▸ h₂ 0 ▸ (SetExtIneqRel.nat_lt
    (f (Sum.inl ((1 : ℕ) : SetExtIneqRel.nat)))
    (f (Sum.inr ((0 : ℕ) : SetExtIneqRel.nat)))).mp (f.map_lt trivial))

/-- Every relation-preserving map `\mathcal{N} + \mathcal{N} \to \mathcal{N}` is impossible, since
`n \le f(\mathrm{inl}\, n) < f(\mathrm{inr}\, 0)` for all `n : ℕ`. -/
theorem isEmpty_strExtFunRel_nat_sum_nat :
    IsEmpty (StrExtFunRel (SetExtIneqRel.nat.sum SetExtIneqRel.nat) SetExtIneqRel.nat) :=
  ⟨fun f ↦ by
    have hle : ∀ n : ℕ, n ≤ f (Sum.inl (n : SetExtIneqRel.nat)) := fun n ↦ by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih ((SetExtIneqRel.nat_lt _ _).mp
          (f.map_lt ((SetExtIneqRel.nat_lt n (n + 1)).mpr (Nat.lt_succ_self n)))))
    let m : ℕ := f (Sum.inr ((0 : ℕ) : SetExtIneqRel.nat))
    exact Nat.lt_irrefl m (Nat.lt_of_le_of_lt (hle m)
      ((SetExtIneqRel.nat_lt _ m).mp (f.map_lt trivial)))⟩

/-- No morphism `\mathcal{N} + \mathcal{N} \longrightarrow \mathcal{N}` in `SetExtIneqRel`
restricts to the identity on both summands. -/
theorem not_exists_sum_desc_id_nat :
    ¬ ∃ h : SetExtIneqRel.nat.sum SetExtIneqRel.nat ⟶ SetExtIneqRel.nat,
      StrExtRelHom.ofFun (SetExtIneqRel.sumInl SetExtIneqRel.nat SetExtIneqRel.nat) ≫ h =
        𝟙 SetExtIneqRel.nat ∧
      StrExtRelHom.ofFun (SetExtIneqRel.sumInr SetExtIneqRel.nat SetExtIneqRel.nat) ≫ h =
        𝟙 SetExtIneqRel.nat :=
  fun ⟨⟨qh⟩, _, _⟩ ↦ Quotient.inductionOn qh isEmpty_strExtFunRel_nat_sum_nat.false

/-- `sumBinaryCofan` on `\mathcal{N} + \mathcal{N}` is not a coproduct in `SetExtIneqRel`. -/
theorem not_isColimit_sumBinaryCofan_setExtIneqRel_nat :
    ¬ Nonempty (Limits.IsColimit
      (SetExtIneqRel.sumBinaryCofan SetExtIneqRel.nat SetExtIneqRel.nat)) :=
  fun ⟨hc⟩ ↦ not_exists_sum_desc_id_nat ⟨Limits.BinaryCofan.IsColimit.desc hc (𝟙 _) (𝟙 _),
    Limits.BinaryCofan.IsColimit.inl_desc hc (𝟙 _) (𝟙 _),
    Limits.BinaryCofan.IsColimit.inr_desc hc (𝟙 _) (𝟙 _)⟩

/-- `sumBinaryCofan` on `\mathcal{N} + \mathcal{N}` is not a coproduct in `ExistsWFSet`. -/
theorem not_isColimit_sumBinaryCofan_existsWFSet_nat :
    ¬ Nonempty (Limits.IsColimit
      (ExistsWFSet.sumBinaryCofan ExistsWFSet.nat ExistsWFSet.nat)) := fun ⟨hc⟩ ↦
  Quotient.inductionOn
    (Limits.BinaryCofan.IsColimit.desc hc (𝟙 ExistsWFSet.nat) (𝟙 ExistsWFSet.nat)).hom.val
    isEmpty_strExtFunRel_nat_sum_nat.false

namespace SetExtIneq

/-- Universal case-analysis map `[f, g] : X + Y → T` in `StrExtFun`. -/
def sumDesc {X : SetExtIneq.{u}} {Y : SetExtIneq.{v}} {T : SetExtIneq.{w}}
    (f : StrExtFun X.toSetIneq T.toSetIneq) (g : StrExtFun Y.toSetIneq T.toSetIneq) :
    StrExtFun (X.sum Y).toSetIneq T.toSetIneq :=
  ⟨⟨Sum.elim f g,
      by rintro (x₁ | y₁) (x₂ | y₂) h; exacts [f.map_rel h, h.elim, h.elim, g.map_rel h]⟩,
    by rintro (x₁ | y₁) (x₂ | y₂) h; exacts [f.strongExt h, trivial, trivial, g.strongExt h]⟩
@[simp] lemma sumDesc_inl {X : SetExtIneq.{u}} {Y : SetExtIneq.{v}} {T : SetExtIneq.{w}}
    (f : StrExtFun X.toSetIneq T.toSetIneq) (g : StrExtFun Y.toSetIneq T.toSetIneq) (x : X) :
    sumDesc f g (Sum.inl x) = f x := by rfl
@[simp] lemma sumDesc_inr {X : SetExtIneq.{u}} {Y : SetExtIneq.{v}} {T : SetExtIneq.{w}}
    (f : StrExtFun X.toSetIneq T.toSetIneq) (g : StrExtFun Y.toSetIneq T.toSetIneq) (y : Y) :
    sumDesc f g (Sum.inr y) = g y := by rfl

private lemma exists_hom_rep {X Y : SetExtIneq.{u}} (q : X ⟶ Y) :
    ∃ f : StrExtFun X.toSetIneq Y.toSetIneq, homOf (X := X) (Y := Y) f = q :=
  hom_ind (motive := fun q' ↦ ∃ f, homOf (X := X) (Y := Y) f = q') (fun f ↦ ⟨f, rfl⟩) q

/-- Quotient-level universal descender `X.sum Y ⟶ T` in `SetExtIneq`. -/
noncomputable def sumDescHom {X Y T : SetExtIneq.{u}} (f : X ⟶ T) (g : Y ⟶ T) : X.sum Y ⟶ T :=
  homOf (X := X.sum Y) (Y := T) (sumDesc (exists_hom_rep f).choose (exists_hom_rep g).choose)
@[simp] lemma sumDescHom_homOf {X Y T : SetExtIneq.{u}}
    (f : StrExtFun X.toSetIneq T.toSetIneq) (g : StrExtFun Y.toSetIneq T.toSetIneq) :
    sumDescHom (homOf (X := X) (Y := T) f) (homOf (X := Y) (Y := T) g) =
      homOf (X := X.sum Y) (Y := T) (sumDesc f g) := by
  have hf := (homOf_eq_iff _ _).mp (exists_hom_rep (homOf (X := X) (Y := T) f)).choose_spec
  have hg := (homOf_eq_iff _ _).mp (exists_hom_rep (homOf (X := Y) (Y := T) g)).choose_spec
  refine (homOf_eq_iff (X := X.sum Y) (Y := T) _ _).mpr ?_; rintro (x | y); exacts [hf x, hg y]

/-- Binary coproduct cofan `X + Y` in `SetExtIneq`. -/
def sumBinaryCofan (X Y : SetExtIneq.{u}) : Limits.BinaryCofan X Y :=
  Limits.BinaryCofan.mk (P := X.sum Y) (homOf (sumInl X Y)) (homOf (sumInr X Y))

/-- `X.sum Y` is a categorical binary coproduct of `X` and `Y` in `SetExtIneq`. -/
noncomputable def sumBinaryCofanIsColimit (X Y : SetExtIneq.{u}) :
    Limits.IsColimit (sumBinaryCofan X Y) :=
  Limits.BinaryCofan.IsColimit.mk (sumBinaryCofan X Y) (fun f g ↦ sumDescHom f g)
    (fun f g ↦ by
      rcases exists_hom_rep f with ⟨f', rfl⟩; rcases exists_hom_rep g with ⟨g', rfl⟩
      rw [sumDescHom_homOf]
      exact (homOf_comp (X := X) (Y := X.sum Y) (sumInl X Y) (sumDesc f' g')).symm.trans
        ((homOf_eq_iff (X := X) _ _).mpr fun x ↦
          ((StrExtFun.comp_apply (sumDesc f' g') (sumInl X Y) x).trans
            (sumDesc_inl f' g' x)) ▸ Setoid.refl (f' x)))
    (fun f g ↦ by
      rcases exists_hom_rep f with ⟨f', rfl⟩; rcases exists_hom_rep g with ⟨g', rfl⟩
      rw [sumDescHom_homOf]
      exact (homOf_comp (X := Y) (Y := X.sum Y) (sumInr X Y) (sumDesc f' g')).symm.trans
        ((homOf_eq_iff (X := Y) _ _).mpr fun y ↦
          ((StrExtFun.comp_apply (sumDesc f' g') (sumInr X Y) y).trans
            (sumDesc_inr f' g' y)) ▸ Setoid.refl (g' y)))
    (fun f g m hm₁ hm₂ ↦ by
      rcases exists_hom_rep f with ⟨f', rfl⟩; rcases exists_hom_rep g with ⟨g', rfl⟩
      rcases exists_hom_rep m with ⟨m', rfl⟩
      have h₁ := (homOf_eq_iff (X := X) _ _).mp
        ((homOf_comp (X := X) (Y := X.sum Y) (sumInl X Y) m').trans hm₁)
      have h₂ := (homOf_eq_iff (X := Y) _ _).mp
        ((homOf_comp (X := Y) (Y := X.sum Y) (sumInr X Y) m').trans hm₂)
      rw [sumDescHom_homOf]; refine (homOf_eq_iff (X := X.sum Y) _ _).mpr ?_; rintro (x | y)
      exacts [StrExtFun.comp_apply m' (sumInl X Y) x ▸ h₁ x,
        StrExtFun.comp_apply m' (sumInr X Y) y ▸ h₂ y])

end SetExtIneq

namespace SetExtIneqRel

/-- Disjoint-union sum `X.disjSum Y` in `\mathbf{SetExtIneqRel}` sharing the underlying
`\mathbf{SetExtIneq}` of `X.sum Y` and equipping `X ⊕ Y` with the summandwise strict relation
without cross-summand comparisons. -/
@[expose] def disjSum (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) :
    SetExtIneqRel.{max u v} where
  toSetExtIneq := (X.sum Y).toSetExtIneq
  lt | Sum.inl x, Sum.inl x' => X.lt x x' | Sum.inl _, Sum.inr _ => False
     | Sum.inr _, Sum.inl _ => False | Sum.inr y, Sum.inr y' => Y.lt y y'
  lt_congr' := by
    rintro (x₁ | y₁) (x₂ | y₂) (x₃ | y₃) (x₄ | y₄) ha hb hlt
    all_goals try exact False.elim ha
    all_goals try exact False.elim hb
    exacts [X.lt_congr ha hb hlt, hlt, hlt, Y.lt_congr ha hb hlt]

section
variable (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v})

@[simp] lemma disjSum_inl_lt_inl (x₁ x₂ : X) :
    (X.disjSum Y).lt (Sum.inl x₁) (Sum.inl x₂) ↔ X.lt x₁ x₂ := by rfl
@[simp] lemma disjSum_inr_lt_inr (y₁ y₂ : Y) :
    (X.disjSum Y).lt (Sum.inr y₁) (Sum.inr y₂) ↔ Y.lt y₁ y₂ := by rfl
@[simp] lemma disjSum_inl_lt_inr (x : X) (y : Y) :
    ¬ (X.disjSum Y).lt (Sum.inl x) (Sum.inr y) := id
@[simp] lemma disjSum_inr_lt_inl (y : Y) (x : X) :
    ¬ (X.disjSum Y).lt (Sum.inr y) (Sum.inl x) := id

/-- Canonical order-refinement morphism `X.disjSum Y → X.sum Y` in `StrExtFunRel`. -/
def disjSumToSum : StrExtFunRel (X.disjSum Y) (X.sum Y) :=
  ⟨⟨⟨fun w ↦ w, fun _ _ h ↦ h⟩, fun _ _ h ↦ h⟩,
    by rintro (x₁ | y₁) (x₂ | y₂) hlt; exacts [hlt, hlt.elim, hlt.elim, hlt]⟩
@[simp] lemma disjSumToSum_apply (w : X.disjSum Y) : disjSumToSum X Y w = w := by rfl

/-- Left canonical injection `\mathrm{inj}_X : X → X.disjSum Y` in `StrExtFunRel`. -/
def disjSumInl : StrExtFunRel X (X.disjSum Y) :=
  ⟨SetExtIneq.sumInl X.toSetExtIneq Y.toSetExtIneq, fun _ _ h ↦ h⟩
@[simp] lemma disjSumInl_apply (x : X) : disjSumInl X Y x = Sum.inl x := by rfl

/-- Right canonical injection `\mathrm{inj}_Y : Y → X.disjSum Y` in `StrExtFunRel`. -/
def disjSumInr : StrExtFunRel Y (X.disjSum Y) :=
  ⟨SetExtIneq.sumInr X.toSetExtIneq Y.toSetExtIneq, fun _ _ h ↦ h⟩
@[simp] lemma disjSumInr_apply (y : Y) : disjSumInr X Y y = Sum.inr y := by rfl

end

/-- If `X` and `Y` are existentially well-founded, then `X.disjSum Y` is existentially
well-founded. -/
theorem disjSum_isExistsWF {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsExistsWF) (hY : Y.IsExistsWF) : (X.disjSum Y).IsExistsWF :=
  (sum_isExistsWF hX hY).of_strExtFunRel (disjSumToSum X Y)

/-- If `X` and `Y` are strong, then `X.disjSum Y` is strong. -/
theorem disjSum_isStrong {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsStrong) (hY : Y.IsStrong) : (X.disjSum Y).IsStrong :=
  (sum_isStrong hX hY).of_strExtFunRel (disjSumToSum X Y)

/-- Universal case-analysis map `[f, g] : X.disjSum Y → T` in `StrExtFunRel`. -/
def disjSumDesc {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}} {T : SetExtIneqRel.{w}}
    (f : StrExtFunRel X T) (g : StrExtFunRel Y T) : StrExtFunRel (X.disjSum Y) T :=
  ⟨SetExtIneq.sumDesc f.toStrExtFun g.toStrExtFun,
    by rintro (x₁ | y₁) (x₂ | y₂) hlt; exacts [f.map_lt hlt, hlt.elim, hlt.elim, g.map_lt hlt]⟩
@[simp] lemma disjSumDesc_inl {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    {T : SetExtIneqRel.{w}} (f : StrExtFunRel X T) (g : StrExtFunRel Y T) (x : X) :
    disjSumDesc f g (Sum.inl x) = f x := by rfl
@[simp] lemma disjSumDesc_inr {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    {T : SetExtIneqRel.{w}} (f : StrExtFunRel X T) (g : StrExtFunRel Y T) (y : Y) :
    disjSumDesc f g (Sum.inr y) = g y := by rfl

/-- Binary coproduct cofan `X.disjSum Y` with injections `disjSumInl` and `disjSumInr` in
`SetExtIneqRel`. -/
def disjSumBinaryCofan (X Y : SetExtIneqRel.{u}) : Limits.BinaryCofan X Y :=
  Limits.BinaryCofan.mk (P := X.disjSum Y)
    (StrExtRelHom.ofFun (disjSumInl X Y)) (StrExtRelHom.ofFun (disjSumInr X Y))

/-- Universal coproduct factorization and uniqueness for `disjSumDesc` on `StrExtRelHom`. -/
theorem disjSumDesc_ofFun_spec {X Y T : SetExtIneqRel.{u}}
    (f : StrExtFunRel X T) (g : StrExtFunRel Y T) :
    StrExtRelHom.comp (StrExtRelHom.ofFun (disjSumInl X Y))
      (StrExtRelHom.ofFun (disjSumDesc f g)) = StrExtRelHom.ofFun f ∧
    StrExtRelHom.comp (StrExtRelHom.ofFun (disjSumInr X Y))
      (StrExtRelHom.ofFun (disjSumDesc f g)) = StrExtRelHom.ofFun g ∧
    ∀ m : StrExtFunRel (X.disjSum Y) T,
      StrExtRelHom.comp (StrExtRelHom.ofFun (disjSumInl X Y)) (StrExtRelHom.ofFun m) =
        StrExtRelHom.ofFun f →
      StrExtRelHom.comp (StrExtRelHom.ofFun (disjSumInr X Y)) (StrExtRelHom.ofFun m) =
        StrExtRelHom.ofFun g →
      StrExtRelHom.ofFun m = StrExtRelHom.ofFun (disjSumDesc f g) := by
  refine ⟨(StrExtRelHom.comp_ofFun _ _).trans ((StrExtRelHom.ofFun_eq_iff _ _).mpr fun x ↦ by
      rw [StrExtFunRel.comp_apply, disjSumInl_apply, disjSumDesc_inl]),
    (StrExtRelHom.comp_ofFun _ _).trans ((StrExtRelHom.ofFun_eq_iff _ _).mpr fun y ↦ by
      rw [StrExtFunRel.comp_apply, disjSumInr_apply, disjSumDesc_inr]), fun m hm₁ hm₂ ↦ ?_⟩
  have h₁ := (StrExtRelHom.ofFun_eq_iff _ _).mp ((StrExtRelHom.comp_ofFun _ m).symm.trans hm₁)
  have h₂ := (StrExtRelHom.ofFun_eq_iff _ _).mp ((StrExtRelHom.comp_ofFun _ m).symm.trans hm₂)
  refine (StrExtRelHom.ofFun_eq_iff _ _).mpr ?_; rintro (x | y)
  · have hx := h₁ x; rw [StrExtFunRel.comp_apply, disjSumInl_apply] at hx
    rw [disjSumDesc_inl]; exact hx
  · have hy := h₂ y; rw [StrExtFunRel.comp_apply, disjSumInr_apply] at hy
    rw [disjSumDesc_inr]; exact hy

end SetExtIneqRel

namespace ExistsWFSet

/-- Disjoint-union sum `X.disjSum Y` of two existentially well-founded sets. -/
@[expose] def disjSum (X : ExistsWFSet.{u}) (Y : ExistsWFSet.{v}) : ExistsWFSet.{max u v} :=
  ⟨X.toSetExtIneqRel.disjSum Y.toSetExtIneqRel,
    SetExtIneqRel.disjSum_isExistsWF X.isExistsWF Y.isExistsWF⟩

private lemma exists_hom_rep {X Y : ExistsWFSet.{u}} (q : X ⟶ Y) :
    ∃ f : StrExtFunRel X.toSetExtIneqRel Y.toSetExtIneqRel, homOf (X := X) (Y := Y) f = q :=
  hom_ind (motive := fun q' ↦ ∃ f, homOf (X := X) (Y := Y) f = q') (fun f ↦ ⟨f, rfl⟩) q

/-- Quotient-level universal descender `X.disjSum Y ⟶ T` in `ExistsWFSet`. -/
noncomputable def disjSumDescHom {X Y T : ExistsWFSet.{u}} (f : X ⟶ T) (g : Y ⟶ T) :
    X.disjSum Y ⟶ T :=
  homOf (X := X.disjSum Y) (Y := T)
    (SetExtIneqRel.disjSumDesc (exists_hom_rep f).choose (exists_hom_rep g).choose)

@[simp] lemma disjSumDescHom_homOf {X Y T : ExistsWFSet.{u}}
    (f : StrExtFunRel X.toSetExtIneqRel T.toSetExtIneqRel)
    (g : StrExtFunRel Y.toSetExtIneqRel T.toSetExtIneqRel) :
    disjSumDescHom (homOf (X := X) (Y := T) f) (homOf (X := Y) (Y := T) g) =
      homOf (X := X.disjSum Y) (Y := T) (SetExtIneqRel.disjSumDesc f g) := by
  have hf := (homOf_eq_iff _ _).mp (exists_hom_rep (homOf (X := X) (Y := T) f)).choose_spec
  have hg := (homOf_eq_iff _ _).mp (exists_hom_rep (homOf (X := Y) (Y := T) g)).choose_spec
  refine (homOf_eq_iff (X := X.disjSum Y) (Y := T) _ _).mpr ?_
  rintro (x | y); exacts [hf x, hg y]

/-- Binary coproduct cofan `X.disjSum Y` with injections `disjSumInl` and `disjSumInr` in
`ExistsWFSet`. -/
def disjSumBinaryCofan (X Y : ExistsWFSet.{u}) : Limits.BinaryCofan X Y :=
  Limits.BinaryCofan.mk (P := X.disjSum Y)
    (homOf (SetExtIneqRel.disjSumInl X.toSetExtIneqRel Y.toSetExtIneqRel))
    (homOf (SetExtIneqRel.disjSumInr X.toSetExtIneqRel Y.toSetExtIneqRel))

/-- `X.disjSum Y` is a categorical binary coproduct of `X` and `Y` in
`(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})`. -/
noncomputable def disjSumBinaryCofanIsColimit (X Y : ExistsWFSet.{u}) :
    Limits.IsColimit (disjSumBinaryCofan X Y) :=
  let inlXY := SetExtIneqRel.disjSumInl X.toSetExtIneqRel Y.toSetExtIneqRel
  let inrXY := SetExtIneqRel.disjSumInr X.toSetExtIneqRel Y.toSetExtIneqRel
  Limits.BinaryCofan.IsColimit.mk (disjSumBinaryCofan X Y) (fun f g ↦ disjSumDescHom f g)
    (fun f g ↦ by
      rcases exists_hom_rep f with ⟨f', rfl⟩; rcases exists_hom_rep g with ⟨g', rfl⟩
      rw [disjSumDescHom_homOf]; let d := SetExtIneqRel.disjSumDesc f' g'
      refine (homOf_comp (X := X) (Y := X.disjSum Y) inlXY d).symm.trans
        ((homOf_eq_iff (X := X) _ _).mpr fun x ↦ ?_)
      exact ((StrExtFunRel.comp_apply d inlXY x).trans
        (SetExtIneqRel.disjSumDesc_inl f' g' x)) ▸ Setoid.refl (f' x))
    (fun f g ↦ by
      rcases exists_hom_rep f with ⟨f', rfl⟩; rcases exists_hom_rep g with ⟨g', rfl⟩
      rw [disjSumDescHom_homOf]; let d := SetExtIneqRel.disjSumDesc f' g'
      refine (homOf_comp (X := Y) (Y := X.disjSum Y) inrXY d).symm.trans
        ((homOf_eq_iff (X := Y) _ _).mpr fun y ↦ ?_)
      exact ((StrExtFunRel.comp_apply d inrXY y).trans
        (SetExtIneqRel.disjSumDesc_inr f' g' y)) ▸ Setoid.refl (g' y))
    (fun f g m hm₁ hm₂ ↦ by
      rcases exists_hom_rep f with ⟨f', rfl⟩; rcases exists_hom_rep g with ⟨g', rfl⟩
      rcases exists_hom_rep m with ⟨m', rfl⟩
      have h₁ := (homOf_eq_iff (X := X) _ _).mp
        ((homOf_comp (X := X) (Y := X.disjSum Y) inlXY m').trans hm₁)
      have h₂ := (homOf_eq_iff (X := Y) _ _).mp
        ((homOf_comp (X := Y) (Y := X.disjSum Y) inrXY m').trans hm₂)
      rw [disjSumDescHom_homOf]; refine (homOf_eq_iff (X := X.disjSum Y) _ _).mpr ?_
      rintro (x | y)
      exacts [StrExtFunRel.comp_apply m' inlXY x ▸ h₁ x,
        StrExtFunRel.comp_apply m' inrXY y ▸ h₂ y])

end ExistsWFSet

/-! ### 3. Lexicographic product of existentially well-founded sets and benchmarks -/

namespace SetExtIneqRel

/-- Lexicographic product `\mathcal{X} \times_{\mathrm{lex}} \mathcal{Y}` on `X × Y` with
coordinatewise `=_X \times =_Y`, disjunctive inequality `x \neq_X x' \vee y \neq_Y y'`, and
lexicographic relation `x <_X x' \vee (x =_X x' \wedge y <_Y y')`. -/
@[expose] def lexProd (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) :
    SetExtIneqRel.{max u v} where
  toSetExtIneq := (X.prod Y).toSetExtIneq
  lt p q := X.lt p.1 q.1 ∨ (p.1 ≈ q.1 ∧ Y.lt p.2 q.2)
  lt_congr' _ _ _ _ hp hq hlt :=
    hlt.elim (fun hx ↦ Or.inl (X.lt_congr hp.1 hq.1 hx)) fun ⟨heq, hy⟩ ↦
      Or.inr ⟨Setoid.trans (Setoid.symm hp.1) (Setoid.trans heq hq.1), Y.lt_congr hp.2 hq.2 hy⟩

@[simp] lemma lexProd_rel_iff (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v})
    (p q : X.lexProd Y) : p ≈ q ↔ p.1 ≈ q.1 ∧ p.2 ≈ q.2 := by rfl
@[simp] lemma lexProd_ne (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p q : X.lexProd Y) :
    (X.lexProd Y).ne p q ↔ X.ne p.1 q.1 ∨ Y.ne p.2 q.2 := by rfl
@[simp] lemma lexProd_lt (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p q : X.lexProd Y) :
    (X.lexProd Y).lt p q ↔ X.lt p.1 q.1 ∨ (p.1 ≈ q.1 ∧ Y.lt p.2 q.2) := by rfl

private lemma lexProd_fiber_step {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hY : Y.IsExistsWF) {Q P : X.lexProd Y → Prop} (hQ : IsExtPred Q) (hP : IsExtPred P)
    (hstep : CoindStep (X.lexProd Y) Q P) (x₀ : X) (hexY : ∃ y : Y, Q (x₀, y)) :
    (∃ y : Y, P (x₀, y)) ∨ ∃ x' : X, X.lt x' x₀ ∧ ∃ z : Y, Q (x', z) := by
  let PY : Y → Prop := fun y ↦ P (x₀, y) ∨ ∃ x' : X, X.lt x' x₀ ∧ ∃ z : Y, Q (x', z)
  have hQY : IsExtPred (fun y : Y ↦ Q (x₀, y)) :=
    (isExtPred_iff _).mpr fun _ _ hyy' hqy ↦ (hQ.iff_of_rel ⟨Setoid.refl x₀, hyy'⟩).mp hqy
  have hPY : IsExtPred PY := (isExtPred_iff _).mpr fun _ _ hyy' hpy ↦
    hpy.elim (fun hp ↦ Or.inl ((hP.iff_of_rel ⟨Setoid.refl x₀, hyy'⟩).mp hp)) Or.inr
  have hstepY : CoindStep Y (fun y ↦ Q (x₀, y)) PY := by
    rw [coindStep_iff] at hstep ⊢; intro y hqy
    rcases hstep (x₀, y) hqy with hpy | ⟨⟨x', y'⟩, hx' | ⟨heq, hy'⟩, hqp'⟩
    exacts [Or.inl (Or.inl hpy), Or.inl (Or.inr ⟨x', hx', y', hqp'⟩),
      Or.inr ⟨y', hy', (@IsExtPred.iff_of_rel _ _ hQ (x', y') (x₀, y')
        ⟨heq, Setoid.refl y'⟩).mp hqp'⟩]
  rcases (isExistsWF_iff Y).mp hY hQY hPY hstepY hexY with ⟨y, hpy | hexX⟩
  exacts [Or.inl ⟨y, hpy⟩, Or.inr hexX]

/-- The lexicographic product `\mathcal{X} \times_{\mathrm{lex}} \mathcal{Y}` of two existentially
well-founded sets is existentially well-founded, applying `\exists\mathrm{WF}_Y` on fibers before
`\exists\mathrm{WF}_X` across first coordinates. -/
theorem lexProd_isExistsWF {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsExistsWF) (hY : Y.IsExistsWF) : (X.lexProd Y).IsExistsWF := by
  rw [isExistsWF_iff]; intro Q P hQ hP hstep ⟨⟨x₀, y₀⟩, hq₀⟩
  rcases lexProd_fiber_step hY hQ hP hstep x₀ ⟨y₀, hq₀⟩ with ⟨y, hpy⟩ | ⟨x₁, _, hz₁⟩
  · exact ⟨(x₀, y), hpy⟩
  · have hQX : IsExtPred (fun x : X ↦ ∃ y : Y, Q (x, y)) := (isExtPred_iff _).mpr
      fun _ _ hxx' ⟨y, hq⟩ ↦ ⟨y, (hQ.iff_of_rel ⟨hxx', Setoid.refl y⟩).mp hq⟩
    have hPX : IsExtPred (fun x : X ↦ ∃ y : Y, P (x, y)) := (isExtPred_iff _).mpr
      fun _ _ hxx' ⟨y, hp⟩ ↦ ⟨y, (hP.iff_of_rel ⟨hxx', Setoid.refl y⟩).mp hp⟩
    have hstepX : CoindStep X (fun x ↦ ∃ y : Y, Q (x, y)) (fun x ↦ ∃ y : Y, P (x, y)) :=
      (coindStep_iff _ _ _).mpr fun x hexY ↦ lexProd_fiber_step hY hQ hP hstep x hexY
    exact let ⟨x, y, hpxy⟩ := (isExistsWF_iff X).mp hX hQX hPX hstepX ⟨x₁, hz₁⟩; ⟨(x, y), hpxy⟩

/-- If `X` and `Y` are strong, then `X.lexProd Y` is strong. -/
theorem lexProd_isStrong {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsStrong) (hY : Y.IsStrong) : (X.lexProd Y).IsStrong := by
  rw [isStrong_iff] at hX hY ⊢
  exact fun _ _ hlt ↦ hlt.elim (fun hx ↦ Or.inl (hX hx)) fun ⟨_, hy⟩ ↦ Or.inr (hY hy)

/-- If `X.lexProd Y` is strong and `X`, `Y` are inhabited, then `X` and `Y` are strong. -/
theorem isStrong_of_lexProd_isStrong {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hlex : (X.lexProd Y).IsStrong) (hXne : Nonempty X) (hYne : Nonempty Y) :
    X.IsStrong ∧ Y.IsStrong := by
  rcases hXne with ⟨x₀⟩; rcases hYne with ⟨y₀⟩; rw [isStrong_iff] at hlex; refine ⟨?_, ?_⟩
  · rw [isStrong_iff]; intro x x' hx
    exact (@hlex (x, y₀) (x', y₀) (Or.inl hx)).elim id (False.elim ∘ Y.toSetIneq.ne_self_false y₀)
  · rw [isStrong_iff]; intro y y' hy
    exact (@hlex (x₀, y) (x₀, y') (Or.inr ⟨Setoid.refl x₀, hy⟩)).elim
      (False.elim ∘ X.toSetIneq.ne_self_false x₀) id

/-- If `X` is existentially well-founded, `X.lexProd Y` is dichotomous, and `X` and `Y` are
inhabited, then `X` and `Y` are dichotomous. -/
theorem isDichotomous_of_lexProd_isDichotomous {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hXwf : X.IsExistsWF) (hlex : (X.lexProd Y).IsDichotomous)
    (hXne : Nonempty X) (hYne : Nonempty Y) : X.IsDichotomous ∧ Y.IsDichotomous := by
  rcases hXne with ⟨x₀⟩; rcases hYne with ⟨y₀⟩; rw [isDichotomous_iff] at hlex; refine ⟨?_, ?_⟩
  · rw [isDichotomous_iff]; intro x x' hne
    rcases @hlex (x, y₀) (x', y₀) (Or.inl hne) with (hx | ⟨heq, _⟩) | (hx' | ⟨heq, _⟩)
    exacts [Or.inl hx, (X.toSetIneq.irrefl heq hne).elim,
      Or.inr hx', (X.toSetIneq.irrefl (Setoid.symm heq) hne).elim]
  · rw [isDichotomous_iff]; intro y y' hne
    rcases @hlex (x₀, y) (x₀, y') (Or.inr hne) with (hx₀ | ⟨_, hy⟩) | (hx₀ | ⟨_, hy'⟩)
    exacts [(hXwf.lt_irrefl x₀ hx₀).elim, Or.inl hy, (hXwf.lt_irrefl x₀ hx₀).elim, Or.inr hy']

/-- If `X` is discrete and both `X` and `Y` are dichotomous, then `X.lexProd Y` is dichotomous. -/
theorem lexProd_isDichotomous_of_isDiscrete {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hdisc : X.toSetIneq.IsDiscrete) (hX : X.IsDichotomous) (hY : Y.IsDichotomous) :
    (X.lexProd Y).IsDichotomous := by
  rw [SetIneq.isDiscrete_iff] at hdisc; rw [isDichotomous_iff] at hX hY ⊢
  rintro p q (hx | hy)
  · exact (hX hx).elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl)
  · rcases hdisc p.1 q.1 with heq | hx
    · exact (hY hy).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
        (fun h ↦ Or.inr (Or.inr ⟨Setoid.symm heq, h⟩))
    · exact (hX hx).elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl)

end SetExtIneqRel

namespace ExistsWFSet

/-- Lexicographic product `\mathcal{X} \times_{\mathrm{lex}} \mathcal{Y}` of two existentially
well-founded sets. -/
@[expose] def lexProd (X : ExistsWFSet.{u}) (Y : ExistsWFSet.{v}) : ExistsWFSet.{max u v} :=
  ⟨X.toSetExtIneqRel.lexProd Y.toSetExtIneqRel,
    SetExtIneqRel.lexProd_isExistsWF X.isExistsWF Y.isExistsWF⟩

/-- If `X` and `Y` in `ExistsWFSet` are strong, then `X.lexProd Y` is strong. -/
theorem lexProd_isStrong {X : ExistsWFSet.{u}} {Y : ExistsWFSet.{v}}
    (hX : X.toSetExtIneqRel.IsStrong) (hY : Y.toSetExtIneqRel.IsStrong) :
    (X.lexProd Y).toSetExtIneqRel.IsStrong := SetExtIneqRel.lexProd_isStrong hX hY

/-- If `X.lexProd Y` is strong for inhabited `X, Y ∈ ExistsWFSet`, then `X` and `Y` are strong. -/
theorem isStrong_of_lexProd_isStrong {X : ExistsWFSet.{u}} {Y : ExistsWFSet.{v}}
    (hlex : (X.lexProd Y).toSetExtIneqRel.IsStrong) (hXne : Nonempty X) (hYne : Nonempty Y) :
    X.toSetExtIneqRel.IsStrong ∧ Y.toSetExtIneqRel.IsStrong :=
  SetExtIneqRel.isStrong_of_lexProd_isStrong hlex hXne hYne

/-- If `X.lexProd Y` is dichotomous for inhabited `X, Y ∈ ExistsWFSet`, then `X` and `Y` are
dichotomous. -/
theorem isDichotomous_of_lexProd_isDichotomous {X : ExistsWFSet.{u}} {Y : ExistsWFSet.{v}}
    (hlex : (X.lexProd Y).toSetExtIneqRel.IsDichotomous)
    (hXne : Nonempty X) (hYne : Nonempty Y) :
    X.toSetExtIneqRel.IsDichotomous ∧ Y.toSetExtIneqRel.IsDichotomous :=
  SetExtIneqRel.isDichotomous_of_lexProd_isDichotomous X.isExistsWF hlex hXne hYne

end ExistsWFSet

/-- On `\mathcal{N} \times_{\mathrm{lex}} \mathcal{N}`, `Prod.fst` fails to preserve `<`. -/
theorem lexProd_fst_not_preservesLt_nat :
    ¬ (∀ p q : SetExtIneqRel.nat.lexProd SetExtIneqRel.nat,
      (SetExtIneqRel.nat.lexProd SetExtIneqRel.nat).lt p q → SetExtIneqRel.nat.lt p.1 q.1) :=
  fun h ↦ Nat.lt_irrefl 0 ((SetExtIneqRel.nat_lt 0 0).mp (h ((0 : ℕ), (0 : ℕ)) ((0 : ℕ), (1 : ℕ))
    (Or.inr ⟨rfl, (SetExtIneqRel.nat_lt 0 1).mpr (by decide)⟩)))

/-- On `\mathcal{N} \times_{\mathrm{lex}} \mathcal{N}`, `Prod.snd` fails to preserve `<`. -/
theorem lexProd_snd_not_preservesLt_nat :
    ¬ (∀ p q : SetExtIneqRel.nat.lexProd SetExtIneqRel.nat,
      (SetExtIneqRel.nat.lexProd SetExtIneqRel.nat).lt p q → SetExtIneqRel.nat.lt p.2 q.2) :=
  fun h ↦ Nat.not_lt_zero 1 ((SetExtIneqRel.nat_lt 1 0).mp
    (h ((0 : ℕ), (1 : ℕ)) ((1 : ℕ), (0 : ℕ))
      (Or.inl ((SetExtIneqRel.nat_lt 0 1).mpr (by decide)))))

/-- No `StrExtFunRel` morphism `\mathcal{N} \times_{\mathrm{lex}} \mathcal{N} \to \mathcal{N}`
has underlying map `Prod.fst`. -/
theorem not_exists_strExtFunRel_lexProd_fst_nat :
    ¬ ∃ f : StrExtFunRel (SetExtIneqRel.nat.lexProd SetExtIneqRel.nat) SetExtIneqRel.nat,
      ∀ p : SetExtIneqRel.nat.lexProd SetExtIneqRel.nat, f p = p.1 :=
  fun ⟨f, hf⟩ ↦ lexProd_fst_not_preservesLt_nat fun p q hlt ↦ hf p ▸ hf q ▸ f.map_lt hlt

/-- No `StrExtFunRel` morphism `\mathcal{N} \times_{\mathrm{lex}} \mathcal{N} \to \mathcal{N}`
has underlying map `Prod.snd`. -/
theorem not_exists_strExtFunRel_lexProd_snd_nat :
    ¬ ∃ f : StrExtFunRel (SetExtIneqRel.nat.lexProd SetExtIneqRel.nat) SetExtIneqRel.nat,
      ∀ p : SetExtIneqRel.nat.lexProd SetExtIneqRel.nat, f p = p.2 :=
  fun ⟨f, hf⟩ ↦ lexProd_snd_not_preservesLt_nat fun p q hlt ↦ hf p ▸ hf q ▸ f.map_lt hlt

/-- Two-element existentially well-founded set `(Fin 2, =, \emptyset, \emptyset)` with empty
inequality and empty strict relation. -/
@[expose] def emptyRelTwo : ExistsWFSet.{0} :=
  { toBishopSet := BishopSet.ofEq (Fin 2), ne := fun _ _ ↦ False, lt := fun _ _ ↦ False
    irrefl' := fun _ _ _ h ↦ h, symm' := fun _ _ h ↦ h, ne_congr' := fun _ _ _ _ _ _ h ↦ h
    lt_congr' := fun _ _ _ _ _ _ h ↦ h
    existsWF' := (SetExtIneqRel.isExistsWF_iff _).mpr fun Q P _ _ hstep ⟨x₀, hx₀⟩ ↦
      ((coindStep_iff _ Q P).mp hstep x₀ hx₀).elim (⟨x₀, ·⟩) fun ⟨_, hlt, _⟩ ↦ hlt.elim }

/-- `emptyRelTwo` is inhabited by `0 : Fin 2`. -/
instance instInhabitedEmptyRelTwo : Inhabited emptyRelTwo := ⟨(0 : Fin 2)⟩

/-- `emptyRelTwo` is strong. -/
theorem emptyRelTwo_isStrong : emptyRelTwo.toSetExtIneqRel.IsStrong :=
  (SetExtIneqRel.isStrong_iff _).mpr fun _ _ hlt ↦ hlt

/-- `emptyRelTwo` is dichotomous. -/
theorem emptyRelTwo_isDichotomous : emptyRelTwo.toSetExtIneqRel.IsDichotomous :=
  (SetExtIneqRel.isDichotomous_iff _).mpr fun _ _ hne ↦ hne.elim

/-- Although `emptyRelTwo` and `ExistsWFSet.bool2` are inhabited, strong, and dichotomous, their
lexicographic product fails dichotomy at `((0, 0), (1, 1))`. -/
theorem not_isDichotomous_emptyRelTwo_lexProd_bool2 :
    ¬ (emptyRelTwo.lexProd ExistsWFSet.bool2).toSetExtIneqRel.IsDichotomous := by
  rw [SetExtIneqRel.isDichotomous_iff]; intro h
  have hne := Or.inr (a := False) ((SetExtIneq.bool2_ne 0 1).mpr (by decide))
  rcases @h ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) hne with
    (hlt | ⟨heq, _⟩) | (hlt | ⟨heq, _⟩)
  exacts [hlt, absurd ((BishopSet.ofEq_rel (0 : Fin 2) 1).mp heq) (by decide),
    hlt, absurd ((BishopSet.ofEq_rel (1 : Fin 2) 0).mp heq) (by decide)]

end Papers.arxiv_2506_16433
