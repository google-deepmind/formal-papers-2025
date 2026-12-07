module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Castiglioni, Rodolfo C.
   Ertola-Biraben, "Rough sets semantics for the three-valued extension of first-order Priest's
   da Costa logic", arXiv:2505.09302v2, https://arxiv.org/abs/2505.09302. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2505_09302.DeductionBase
public import «Papers».arxiv_2505_09302.Semantics
import «Papers».arxiv_2505_09302.Deduction
import «Papers».arxiv_2505_09302.HenkinTransport
import «Papers».arxiv_2505_09302.HenkinModel
import «Papers».arxiv_2505_09302.Soundness
import «Papers».arxiv_2505_09302.RoughBridge

/-!
# Strong Completeness of $\mathbf{ID}_3$ for Kripke and Rough-Set Semantics (Section 5)

This module proves strong completeness of $\mathbf{ID}_3$ with respect to constant-domain
two-node Kripke models (`kripke_completeness`) and Pawlak rough-set semantics
(`rough_completeness`, Section 5, Corollary, line 995) via a transfinite Henkin–Hasenjaeger
canonical model construction over a regular successor cardinal, yielding
`cor_rough_soundness_and_completeness`:
$\Gamma \vdash_{\mathbf{ID}_3} \alpha \iff \Gamma \vDash \alpha$.

## Main declarations

- `Papers.arxiv_2505_09302.kripke_completeness`: $\Gamma \Vdash \alpha \implies
  \Gamma \vdash_{\mathbf{ID}_3} \alpha$.
- `Papers.arxiv_2505_09302.rough_completeness`: $\Gamma \vDash \alpha \implies
  \Gamma \vdash_{\mathbf{ID}_3} \alpha$.
- `Papers.arxiv_2505_09302.cor_rough_soundness_and_completeness`:
  $\Gamma \vdash_{\mathbf{ID}_3} \alpha \iff \Gamma \vDash \alpha$ (Section 5, Corollary, line 995).

## Source correspondence

- `Rough_sets_semantics_for_a_three-valued_logic.tex`
  (`arXiv:2505.09302v2`):
  - Section 5 (lines 995–1025): `kripke_completeness`, `rough_completeness`,
    `cor_rough_soundness_and_completeness`.
-/

public section

namespace Papers.arxiv_2505_09302

universe u v

/-! ### Transfinite Stage Recursion & Canonical Two-Node Model -/

section CanonicalModel

open Cardinal Ordinal

private def formulaStages {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (φ : Formula Rel (HVar.{u, v} Rel Var)) : Set (Stage.{u, v} Rel Var) :=
  {s | .inr s ∈ φ.allVars}

private lemma card_formulaStages_lt {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (φ : Formula Rel (HVar.{u, v} Rel Var)) :
    #(formulaStages.{u, v} φ) < regCard.{u, v} Rel Var := by
  have hfin : (formulaStages.{u, v} φ).Finite :=
    φ.allVars.finite_toSet.preimage fun _ _ _ _ h ↦ Sum.inr.inj h
  exact lt_trans hfin.lt_aleph0 (aleph0_lt_regCard Rel Var)

private lemma card_Iio_stage_lt {Rel : ℕ+ → Type u} {Var : Type v}
    (s : Stage.{u, v} Rel Var) :
    #({t : Stage.{u, v} Rel Var // t < s}) < regCard.{u, v} Rel Var := by
  let f : {t : Stage.{u, v} Rel Var // t < s} → (s.toOrd.1).ToType :=
    fun t ↦ Ordinal.ToType.mk ⟨t.1.toOrd.1, Ordinal.ToType.mk.symm.lt_iff_lt.mpr t.2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := Ordinal.ToType.mk.injective hab
    have h2 : a.1.toOrd = b.1.toOrd := Subtype.ext (Subtype.mk.inj h1)
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective h2)
  refine (Cardinal.mk_le_of_injective hinj).trans_lt ?_
  rw [Cardinal.mk_toType]
  by_contra! hle
  exact not_lt_of_ge ((Cardinal.ord_le_ord.mpr hle).trans (Cardinal.ord_card_le _)) s.toOrd.2

private lemma card_finset_biUnion_formulaStages_lt {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (S : Finset (Formula Rel (HVar.{u, v} Rel Var))) :
    #(⋃ ψ ∈ S, formulaStages.{u, v} ψ) < regCard.{u, v} Rel Var := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, mk_eq_zero]
    exact pos_of_gt (aleph0_lt_regCard Rel Var)
  | @insert φ S' _ ih =>
    have hunion : (⋃ ψ ∈ insert φ S', formulaStages.{u, v} ψ) =
        formulaStages.{u, v} φ ∪ ⋃ ψ ∈ S', formulaStages.{u, v} ψ := by
      ext x; simp
    rw [hunion]
    refine lt_of_le_of_lt (Cardinal.mk_union_le _ _) ?_
    exact add_lt_of_lt (le_of_lt (aleph0_lt_regCard Rel Var)) (card_formulaStages_lt φ) ih

private noncomputable def henkinChoicePair {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (L_core R_prev : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (φ : Formula Rel (HVar.{u, v} Rel Var))
    (w : HVar.{u, v} Rel Var) :
    Finset (Formula Rel (HVar.{u, v} Rel Var)) × Finset (Formula Rel (HVar.{u, v} Rel Var)) := by
  classical
  exact if IsPairConsistent ((insert φ L_core) ∪ lemSet Rel (HVar.{u, v} Rel Var)) R_prev then
    match φ with
    | .ex x ψ => ({.ex x ψ, ψ.subst x w}, ∅)
    | .dualNeg (.all x ψ) => ({.dualNeg (.all x ψ), .dualNeg (ψ.subst x w)}, ∅)
    | φ => ({φ}, ∅)
  else
    match φ with
    | .all x ψ => (∅, {.all x ψ, ψ.subst x w})
    | φ => (∅, {φ})

private noncomputable def henkinStepFn {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (s : Stage.{u, v} Rel Var)
    (ih : ∀ t : Stage.{u, v} Rel Var, t < s →
      Finset (Formula Rel (HVar.{u, v} Rel Var)) × Finset (Formula Rel (HVar.{u, v} Rel Var))) :
    Finset (Formula Rel (HVar.{u, v} Rel Var)) × Finset (Formula Rel (HVar.{u, v} Rel Var)) := by
  classical
  let φ := enumFormula Rel Var s
  let L_core : Set (Formula Rel (HVar.{u, v} Rel Var)) :=
    Γ₀ ∪ ⋃ t : {t : Stage.{u, v} Rel Var // t < s}, ↑(ih t.1 t.2).1
  let R_prev : Set (Formula Rel (HVar.{u, v} Rel Var)) :=
    Δ₀ ∪ ⋃ t : {t : Stage.{u, v} Rel Var // t < s}, ↑(ih t.1 t.2).2
  let used : Set (Stage.{u, v} Rel Var) :=
    formulaStages φ ∪
      ⋃ t : {t : Stage.{u, v} Rel Var // t < s},
        ⋃ ψ ∈ ((ih t.1 t.2).1 ∪ (ih t.1 t.2).2), formulaStages ψ
  have hused_lt : #used < regCard.{u, v} Rel Var := by
    refine lt_of_le_of_lt (Cardinal.mk_union_le _ _) ?_
    refine add_lt_of_lt (le_of_lt (aleph0_lt_regCard Rel Var)) (card_formulaStages_lt φ) ?_
    rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular (regCard_isRegular Rel Var)
      (card_Iio_stage_lt s)]
    intro t
    exact card_finset_biUnion_formulaStages_lt _
  have hex_fresh : ∃ w : Stage.{u, v} Rel Var, w ∉ used := by
    by_contra! hall
    have huniv : used = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, Cardinal.mk_univ, mk_stage] at hused_lt
    exact lt_irrefl _ hused_lt
  exact henkinChoicePair L_core R_prev φ (.inr (Classical.choose hex_fresh))

private noncomputable def henkinRec {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))) :
    Stage.{u, v} Rel Var →
      Finset (Formula Rel (HVar.{u, v} Rel Var)) × Finset (Formula Rel (HVar.{u, v} Rel Var)) :=
  WellFounded.fix wellFounded_lt (henkinStepFn Γ₀ Δ₀)

private lemma henkinRec_eq {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))) (s : Stage.{u, v} Rel Var) :
    henkinRec Γ₀ Δ₀ s = henkinStepFn Γ₀ Δ₀ s fun t _ ↦ henkinRec Γ₀ Δ₀ t :=
  WellFounded.fix_eq wellFounded_lt (henkinStepFn Γ₀ Δ₀) s

private noncomputable def henkinLeftCore {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (s : Stage.{u, v} Rel Var) : Set (Formula Rel (HVar.{u, v} Rel Var)) :=
  Γ₀ ∪ ⋃ t : {t : Stage.{u, v} Rel Var // t ≤ s}, ↑(henkinRec Γ₀ Δ₀ t.1).1

private noncomputable def henkinLeft {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (s : Stage.{u, v} Rel Var) : Set (Formula Rel (HVar.{u, v} Rel Var)) :=
  henkinLeftCore Γ₀ Δ₀ s ∪ lemSet Rel (HVar.{u, v} Rel Var)

private noncomputable def henkinRight {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (s : Stage.{u, v} Rel Var) : Set (Formula Rel (HVar.{u, v} Rel Var)) :=
  Δ₀ ∪ ⋃ t : {t : Stage.{u, v} Rel Var // t ≤ s}, ↑(henkinRec Γ₀ Δ₀ t.1).2

private noncomputable def henkinLeftCorePrev {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (s : Stage.{u, v} Rel Var) : Set (Formula Rel (HVar.{u, v} Rel Var)) :=
  Γ₀ ∪ ⋃ t : {t : Stage.{u, v} Rel Var // t < s}, ↑(henkinRec Γ₀ Δ₀ t.1).1

private noncomputable def henkinLeftPrev {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (s : Stage.{u, v} Rel Var) : Set (Formula Rel (HVar.{u, v} Rel Var)) :=
  henkinLeftCorePrev Γ₀ Δ₀ s ∪ lemSet Rel (HVar.{u, v} Rel Var)

private noncomputable def henkinRightPrev {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (s : Stage.{u, v} Rel Var) : Set (Formula Rel (HVar.{u, v} Rel Var)) :=
  Δ₀ ∪ ⋃ t : {t : Stage.{u, v} Rel Var // t < s}, ↑(henkinRec Γ₀ Δ₀ t.1).2

private lemma list_stage_bound {Rel : ℕ+ → Type u} {Var : Type v}
    {B : Set (Formula Rel (HVar.{u, v} Rel Var))}
    {F : Stage.{u, v} Rel Var → Finset (Formula Rel (HVar.{u, v} Rel Var))}
    {P : Stage.{u, v} Rel Var → Prop} :
    ∀ (M : List (Formula Rel (HVar.{u, v} Rel Var))),
      (∀ ψ ∈ M, ψ ∈ B ∪ ⋃ t : {t : Stage.{u, v} Rel Var // P t}, ↑(F t.1)) →
      (∀ ψ ∈ M, ψ ∈ B) ∨
      ∃ t : {t : Stage.{u, v} Rel Var // P t},
        ∀ ψ ∈ M, ψ ∈ B ∪ ⋃ r : {r : Stage.{u, v} Rel Var // P r ∧ r ≤ t.1}, ↑(F r.1)
  | [], _ => Or.inl fun _ h ↦ nomatch h
  | ψ :: M₀, hM => by
    rcases list_stage_bound M₀ (fun θ hθ ↦ hM θ (List.mem_cons_of_mem _ hθ)) with hB | ⟨t₀, ht₀⟩
    · rcases hM ψ List.mem_cons_self with hψB | hψU
      · exact Or.inl fun θ hθ ↦ (List.mem_cons.mp hθ).elim (· ▸ hψB) (hB θ)
      · rcases Set.mem_iUnion.mp hψU with ⟨t₁, ht₁⟩
        refine Or.inr ⟨t₁, fun θ hθ ↦ ?_⟩
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨t₁.1, t₁.2, le_rfl⟩, ht₁⟩)
        · exact Or.inl (hB θ hθ')
    · rcases hM ψ List.mem_cons_self with hψB | hψU
      · refine Or.inr ⟨t₀, fun θ hθ ↦ ?_⟩
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact Or.inl hψB
        · exact ht₀ θ hθ'
      · rcases Set.mem_iUnion.mp hψU with ⟨t₁, ht₁⟩
        rcases le_total t₀.1 t₁.1 with hle | hle
        · refine Or.inr ⟨t₁, fun θ hθ ↦ ?_⟩
          rcases List.mem_cons.mp hθ with rfl | hθ'
          · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨t₁.1, t₁.2, le_rfl⟩, ht₁⟩)
          · rcases ht₀ θ hθ' with h1 | h2
            · exact Or.inl h1
            · rcases Set.mem_iUnion.mp h2 with ⟨r, hr⟩
              exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r.1, r.2.1, r.2.2.trans hle⟩, hr⟩)
        · refine Or.inr ⟨t₀, fun θ hθ ↦ ?_⟩
          rcases List.mem_cons.mp hθ with rfl | hθ'
          · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨t₁.1, t₁.2, hle⟩, ht₁⟩)
          · exact ht₀ θ hθ'

private lemma henkin_stage_consistent {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    {Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))}
    (hΓ₀ : ∀ φ ∈ Γ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hΔ₀ : ∀ φ ∈ Δ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hbase : IsPairConsistent (Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) Δ₀) :
    ∀ s : Stage.{u, v} Rel Var,
      IsPairConsistent (henkinLeft Γ₀ Δ₀ s) (henkinRight Γ₀ Δ₀ s) := by
  classical
  intro s
  refine WellFounded.induction
    (C := fun s ↦ IsPairConsistent (henkinLeft Γ₀ Δ₀ s) (henkinRight Γ₀ Δ₀ s))
    wellFounded_lt s ?_
  intro s ih
  have hprev : IsPairConsistent (henkinLeftPrev Γ₀ Δ₀ s) (henkinRightPrev Γ₀ Δ₀ s) := by
      intro D hD ⟨Δ, hΔ, hd⟩
      have hΔ' : ∀ φ ∈ Δ,
          φ ∈ (Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) ∪
            ⋃ t : {t : Stage.{u, v} Rel Var // t < s}, ↑(henkinRec Γ₀ Δ₀ t.1).1 := by
        intro φ hφ
        rcases hΔ φ hφ with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
        · exact Or.inl (Or.inr h3)
      have hsubL : ∀ t : {t : Stage.{u, v} Rel Var // t < s},
          ((Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) ∪
            ⋃ r : {r : Stage.{u, v} Rel Var // r < s ∧ r ≤ t.1}, ↑(henkinRec Γ₀ Δ₀ r.1).1) ⊆
          henkinLeft Γ₀ Δ₀ t.1 := by
        intro t φ hφ
        rcases hφ with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
        · rcases Set.mem_iUnion.mp h3 with ⟨r, hr⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨r.1, r.2.2⟩, hr⟩))
      have hsubR : ∀ t : {t : Stage.{u, v} Rel Var // t < s},
          (Δ₀ ∪
            ⋃ r : {r : Stage.{u, v} Rel Var // r < s ∧ r ≤ t.1}, ↑(henkinRec Γ₀ Δ₀ r.1).2) ⊆
          henkinRight Γ₀ Δ₀ t.1 := by
        intro t φ hφ
        rcases hφ with h1 | h2
        · exact Or.inl h1
        · rcases Set.mem_iUnion.mp h2 with ⟨r, hr⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r.1, r.2.2⟩, hr⟩)
      have hsubLR : ∀ {t₁ t₂ : Stage.{u, v} Rel Var}, t₁ ≤ t₂ →
          henkinLeft Γ₀ Δ₀ t₁ ⊆ henkinLeft Γ₀ Δ₀ t₂ := by
        intro t₁ t₂ hle φ hφ
        rcases hφ with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · rcases Set.mem_iUnion.mp h2 with ⟨r, hr⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨r.1, r.2.trans hle⟩, hr⟩))
        · exact Or.inr h3
      have hsubRR : ∀ {t₁ t₂ : Stage.{u, v} Rel Var}, t₁ ≤ t₂ →
          henkinRight Γ₀ Δ₀ t₁ ⊆ henkinRight Γ₀ Δ₀ t₂ := by
        intro t₁ t₂ hle φ hφ
        rcases hφ with h1 | h2
        · exact Or.inl h1
        · rcases Set.mem_iUnion.mp h2 with ⟨r, hr⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r.1, r.2.trans hle⟩, hr⟩)
      rcases list_stage_bound (F := fun t ↦ (henkinRec Γ₀ Δ₀ t).1) Δ hΔ' with hΔB | ⟨t₁, ht₁⟩
      · rcases list_stage_bound (F := fun t ↦ (henkinRec Γ₀ Δ₀ t).2) D hD with hDB | ⟨t₂, ht₂⟩
        · exact hbase D hDB ⟨Δ, hΔB, hd⟩
        · exact ih t₂.1 t₂.2 D (fun ψ hψ ↦ hsubR t₂ (ht₂ ψ hψ))
            ⟨Δ, fun φ hφ ↦ (hΔB φ hφ).elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr, hd⟩
      · rcases list_stage_bound (F := fun t ↦ (henkinRec Γ₀ Δ₀ t).2) D hD with hDB | ⟨t₂, ht₂⟩
        · exact ih t₁.1 t₁.2 D (fun ψ hψ ↦ Or.inl (hDB ψ hψ))
            ⟨Δ, fun φ hφ ↦ hsubL t₁ (ht₁ φ hφ), hd⟩
        · rcases le_total t₁.1 t₂.1 with hle | hle
          · exact ih t₂.1 t₂.2 D (fun ψ hψ ↦ hsubR t₂ (ht₂ ψ hψ))
              ⟨Δ, fun φ hφ ↦ hsubLR hle (hsubL t₁ (ht₁ φ hφ)), hd⟩
          · exact ih t₁.1 t₁.2 D (fun ψ hψ ↦ hsubRR hle (hsubR t₂ (ht₂ ψ hψ)))
              ⟨Δ, fun φ hφ ↦ hsubL t₁ (ht₁ φ hφ), hd⟩
  have hL_eq : henkinLeft Γ₀ Δ₀ s =
      (henkinLeftCorePrev Γ₀ Δ₀ s ∪ ↑(henkinRec Γ₀ Δ₀ s).1) ∪
        lemSet Rel (HVar.{u, v} Rel Var) := by
    ext ψ
    simp only [henkinLeft, henkinLeftCore, henkinLeftCorePrev, Set.mem_union, Set.mem_iUnion,
      Finset.mem_coe]
    constructor
    · rintro ((h | ⟨⟨t, hts⟩, ht⟩) | hlem)
      · exact Or.inl (Or.inl (Or.inl h))
      · rcases lt_or_eq_of_le hts with hlt | rfl
        · exact Or.inl (Or.inl (Or.inr ⟨⟨t, hlt⟩, ht⟩))
        · exact Or.inl (Or.inr ht)
      · exact Or.inr hlem
    · rintro (((h | ⟨⟨t, hlt⟩, ht⟩) | hs) | hlem)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨⟨t, le_of_lt hlt⟩, ht⟩)
      · exact Or.inl (Or.inr ⟨⟨s, le_rfl⟩, hs⟩)
      · exact Or.inr hlem
  have hR_eq : henkinRight Γ₀ Δ₀ s = henkinRightPrev Γ₀ Δ₀ s ∪ ↑(henkinRec Γ₀ Δ₀ s).2 := by
    ext ψ
    simp only [henkinRight, henkinRightPrev, Set.mem_union, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro (h | ⟨⟨t, hts⟩, ht⟩)
      · exact Or.inl (Or.inl h)
      · rcases lt_or_eq_of_le hts with hlt | rfl
        · exact Or.inl (Or.inr ⟨⟨t, hlt⟩, ht⟩)
        · exact Or.inr ht
    · rintro ((h | ⟨⟨t, hlt⟩, ht⟩) | hs)
      · exact Or.inl h
      · exact Or.inr ⟨⟨t, le_of_lt hlt⟩, ht⟩
      · exact Or.inr ⟨⟨s, le_rfl⟩, hs⟩
  rw [hL_eq, hR_eq, henkinRec_eq]
  dsimp only [henkinStepFn]
  set φ := enumFormula Rel Var s
  set L_core := henkinLeftCorePrev Γ₀ Δ₀ s
  set R_prev := henkinRightPrev Γ₀ Δ₀ s
  set used : Set (Stage.{u, v} Rel Var) :=
    formulaStages φ ∪
      ⋃ t : {t : Stage.{u, v} Rel Var // t < s},
        ⋃ ψ ∈ ((henkinRec Γ₀ Δ₀ t.1).1 ∪ (henkinRec Γ₀ Δ₀ t.1).2), formulaStages ψ
  have hused_lt : #used < regCard.{u, v} Rel Var := by
    refine lt_of_le_of_lt (Cardinal.mk_union_le _ _) ?_
    refine add_lt_of_lt (le_of_lt (aleph0_lt_regCard Rel Var)) (card_formulaStages_lt φ) ?_
    rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular (regCard_isRegular Rel Var)
      (card_Iio_stage_lt s)]
    intro t
    exact card_finset_biUnion_formulaStages_lt _
  have hex_fresh : ∃ w : Stage.{u, v} Rel Var, w ∉ used := by
    by_contra! hall
    have huniv : used = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, Cardinal.mk_univ, mk_stage] at hused_lt
    exact lt_irrefl _ hused_lt
  let s_fresh := Classical.choose hex_fresh
  have hs_fresh : s_fresh ∉ used := Classical.choose_spec hex_fresh
  have hw_not_φ : (.inr s_fresh : HVar.{u, v} Rel Var) ∉ φ.allVars :=
    fun hm ↦ hs_fresh (Or.inl hm)
  have hw_not_L : ∀ χ ∈ L_core, (.inr s_fresh : HVar.{u, v} Rel Var) ∉ χ.allVars := by
    intro χ hχ hm
    rcases hχ with hΓ | hU
    · exact hΓ₀ χ hΓ s_fresh hm
    · rcases Set.mem_iUnion.mp hU with ⟨t, ht⟩
      apply hs_fresh
      right
      exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨χ, Set.mem_iUnion.mpr
        ⟨Finset.mem_union_left _ ht, hm⟩⟩⟩
  have hw_not_R : ∀ χ ∈ R_prev, (.inr s_fresh : HVar.{u, v} Rel Var) ∉ χ.allVars := by
    intro χ hχ hm
    rcases hχ with hΔ | hU
    · exact hΔ₀ χ hΔ s_fresh hm
    · rcases Set.mem_iUnion.mp hU with ⟨t, ht⟩
      apply hs_fresh
      right
      exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨χ, Set.mem_iUnion.mpr
        ⟨Finset.mem_union_right _ ht, hm⟩⟩⟩
  obtain ⟨ψ₀, hφ_eq⟩ : ∃ ψ₀, enumFormula Rel Var s = ψ₀ := ⟨_, rfl⟩
  rw [congrArg (fun ξ ↦ henkinChoicePair _ _ ξ _) hφ_eq]
  unfold henkinChoicePair
  split_ifs with hc
  · cases ψ₀ with
    | ex x ψ =>
      have hw_not_φ' : (.inr s_fresh : HVar.{u, v} Rel Var) ∉ (Formula.ex x ψ).allVars :=
        hφ_eq ▸ hw_not_φ
      have hsubL : L_core ∪ ↑({Formula.ex x ψ, ψ.subst x (.inr s_fresh)} :
          Finset (Formula Rel (HVar.{u, v} Rel Var))) =
          insert (ψ.subst x (.inr s_fresh)) (insert (.ex x ψ) L_core) := by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.union_insert,
          Set.union_singleton]
        exact Set.insert_comm _ _ _
      rw [hsubL, Finset.coe_empty, Set.union_empty]
      exact isPairConsistent_step_ex_lem hc hw_not_L hw_not_R hw_not_φ'
    | dualNeg χ =>
      have hw_not_φ' : (.inr s_fresh : HVar.{u, v} Rel Var) ∉ (Formula.dualNeg χ).allVars :=
        hφ_eq ▸ hw_not_φ
      cases χ with
      | all x ψ =>
        have hsubL : L_core ∪ ↑({Formula.dualNeg (.all x ψ),
            Formula.dualNeg (ψ.subst x (.inr s_fresh))} :
            Finset (Formula Rel (HVar.{u, v} Rel Var))) =
            insert (.dualNeg (ψ.subst x (.inr s_fresh))) (insert (.dualNeg (.all x ψ)) L_core) := by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.union_insert,
            Set.union_singleton]
          exact Set.insert_comm _ _ _
        rw [hsubL, Finset.coe_empty, Set.union_empty]
        exact isPairConsistent_step_dualNeg_all_lem hc hw_not_L hw_not_R hw_not_φ'
      | _ =>
        rw [Finset.coe_singleton, Set.union_singleton, Finset.coe_empty, Set.union_empty]
        exact hc
    | _ =>
      rw [Finset.coe_singleton, Set.union_singleton, Finset.coe_empty, Set.union_empty]
      exact hc
  · cases ψ₀ with
    | all x ψ =>
      have hw_not_φ' : (.inr s_fresh : HVar.{u, v} Rel Var) ∉ (Formula.all x ψ).allVars :=
        hφ_eq ▸ hw_not_φ
      have hc' : ¬ IsPairConsistent (insert (Formula.all x ψ)
          (L_core ∪ lemSet Rel (HVar.{u, v} Rel Var))) R_prev := by
        rwa [← Set.insert_union]
      have hsubR : R_prev ∪ ↑({Formula.all x ψ, ψ.subst x (.inr s_fresh)} :
          Finset (Formula Rel (HVar.{u, v} Rel Var))) =
          insert (ψ.subst x (.inr s_fresh)) (insert (.all x ψ) R_prev) := by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.union_insert,
          Set.union_singleton]
        exact Set.insert_comm _ _ _
      rw [Finset.coe_empty, Set.union_empty, hsubR]
      exact isPairConsistent_step_all_lem (isPairConsistent_step_right hprev hc')
        hw_not_L hw_not_R hw_not_φ'
    | _ =>
      have hc' : ¬ IsPairConsistent (insert ((enumFormula Rel Var) s)
          (L_core ∪ lemSet Rel (HVar.{u, v} Rel Var))) R_prev := by
        rwa [← Set.insert_union, hφ_eq]
      rw [Finset.coe_empty, Set.union_empty, Finset.coe_singleton, Set.union_singleton]
      exact isPairConsistent_step_right hprev (hφ_eq ▸ hc')

private noncomputable def henkinTotalLeft {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))) :
    Set (Formula Rel (HVar.{u, v} Rel Var)) :=
  (Γ₀ ∪ ⋃ s : Stage.{u, v} Rel Var, ↑(henkinRec Γ₀ Δ₀ s).1) ∪ lemSet Rel (HVar.{u, v} Rel Var)

private noncomputable def henkinTotalRight {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))) :
    Set (Formula Rel (HVar.{u, v} Rel Var)) :=
  Δ₀ ∪ ⋃ s : Stage.{u, v} Rel Var, ↑(henkinRec Γ₀ Δ₀ s).2

private lemma henkinTotal_consistent {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    {Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))}
    (hΓ₀ : ∀ φ ∈ Γ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hΔ₀ : ∀ φ ∈ Δ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hbase : IsPairConsistent (Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) Δ₀) :
    IsPairConsistent (henkinTotalLeft Γ₀ Δ₀) (henkinTotalRight Γ₀ Δ₀) := by
  classical
  intro D hD ⟨Δ, hΔ, hd⟩
  have hΔ' : ∀ φ ∈ Δ,
      φ ∈ (Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) ∪
        ⋃ s : {s : Stage.{u, v} Rel Var // True}, ↑(henkinRec Γ₀ Δ₀ s.1).1 := by
    intro φ hφ
    rcases hΔ φ hφ with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · rcases Set.mem_iUnion.mp h2 with ⟨s, hs⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨s, trivial⟩, hs⟩)
    · exact Or.inl (Or.inr h3)
  have hD' : ∀ ψ ∈ D,
      ψ ∈ Δ₀ ∪ ⋃ s : {s : Stage.{u, v} Rel Var // True}, ↑(henkinRec Γ₀ Δ₀ s.1).2 := by
    intro ψ hψ
    rcases hD ψ hψ with h1 | h2
    · exact Or.inl h1
    · rcases Set.mem_iUnion.mp h2 with ⟨s, hs⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨s, trivial⟩, hs⟩)
  have hsubL : ∀ s : {s : Stage.{u, v} Rel Var // True},
      ((Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) ∪
        ⋃ r : {r : Stage.{u, v} Rel Var // True ∧ r ≤ s.1}, ↑(henkinRec Γ₀ Δ₀ r.1).1) ⊆
      henkinLeft Γ₀ Δ₀ s.1 := by
    intro s φ hφ
    rcases hφ with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
    · rcases Set.mem_iUnion.mp h3 with ⟨r, hr⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨r.1, r.2.2⟩, hr⟩))
  have hsubR : ∀ s : {s : Stage.{u, v} Rel Var // True},
      (Δ₀ ∪
        ⋃ r : {r : Stage.{u, v} Rel Var // True ∧ r ≤ s.1}, ↑(henkinRec Γ₀ Δ₀ r.1).2) ⊆
      henkinRight Γ₀ Δ₀ s.1 := by
    intro s φ hφ
    rcases hφ with h1 | h2
    · exact Or.inl h1
    · rcases Set.mem_iUnion.mp h2 with ⟨r, hr⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r.1, r.2.2⟩, hr⟩)
  have hsubLR : ∀ {s₁ s₂ : Stage.{u, v} Rel Var}, s₁ ≤ s₂ →
      henkinLeft Γ₀ Δ₀ s₁ ⊆ henkinLeft Γ₀ Δ₀ s₂ := by
    intro s₁ s₂ hle φ hφ
    rcases hφ with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · rcases Set.mem_iUnion.mp h2 with ⟨r, hr⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨r.1, r.2.trans hle⟩, hr⟩))
    · exact Or.inr h3
  have hsubRR : ∀ {s₁ s₂ : Stage.{u, v} Rel Var}, s₁ ≤ s₂ →
      henkinRight Γ₀ Δ₀ s₁ ⊆ henkinRight Γ₀ Δ₀ s₂ := by
    intro s₁ s₂ hle φ hφ
    rcases hφ with h1 | h2
    · exact Or.inl h1
    · rcases Set.mem_iUnion.mp h2 with ⟨r, hr⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r.1, r.2.trans hle⟩, hr⟩)
  rcases list_stage_bound (F := fun t ↦ (henkinRec Γ₀ Δ₀ t).1) Δ hΔ' with hΔB | ⟨s₁, hs₁⟩
  · rcases list_stage_bound (F := fun t ↦ (henkinRec Γ₀ Δ₀ t).2) D hD' with hDB | ⟨s₂, hs₂⟩
    · exact hbase D hDB ⟨Δ, hΔB, hd⟩
    · exact henkin_stage_consistent hΓ₀ hΔ₀ hbase s₂.1 D (fun ψ hψ ↦ hsubR s₂ (hs₂ ψ hψ))
        ⟨Δ, fun φ hφ ↦ (hΔB φ hφ).elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr, hd⟩
  · rcases list_stage_bound (F := fun t ↦ (henkinRec Γ₀ Δ₀ t).2) D hD' with hDB | ⟨s₂, hs₂⟩
    · exact henkin_stage_consistent hΓ₀ hΔ₀ hbase s₁.1 D (fun ψ hψ ↦ Or.inl (hDB ψ hψ))
        ⟨Δ, fun φ hφ ↦ hsubL s₁ (hs₁ φ hφ), hd⟩
    · rcases le_total s₁.1 s₂.1 with hle | hle
      · exact henkin_stage_consistent hΓ₀ hΔ₀ hbase s₂.1 D (fun ψ hψ ↦ hsubR s₂ (hs₂ ψ hψ))
          ⟨Δ, fun φ hφ ↦ hsubLR hle (hsubL s₁ (hs₁ φ hφ)), hd⟩
      · exact henkin_stage_consistent hΓ₀ hΔ₀ hbase s₁.1 D
          (fun ψ hψ ↦ hsubRR hle (hsubR s₂ (hs₂ ψ hψ)))
          ⟨Δ, fun φ hφ ↦ hsubL s₁ (hs₁ φ hφ), hd⟩

private lemma henkinTotal_exhaustive {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (φ : Formula Rel (HVar.{u, v} Rel Var)) :
    φ ∈ henkinTotalLeft Γ₀ Δ₀ ∨ φ ∈ henkinTotalRight Γ₀ Δ₀ := by
  let s := (enumFormula Rel Var).symm φ
  have hφ : enumFormula Rel Var s = φ := (enumFormula Rel Var).apply_symm_apply φ
  have hmem : φ ∈ (henkinRec Γ₀ Δ₀ s).1 ∨ φ ∈ (henkinRec Γ₀ Δ₀ s).2 := by
    rw [henkinRec_eq]
    dsimp only [henkinStepFn]
    rw [congrArg (fun ξ ↦ henkinChoicePair _ _ ξ _) hφ]
    unfold henkinChoicePair
    split_ifs
    · cases φ with
      | ex x ψ => left; simp
      | dualNeg χ =>
        cases χ with
        | all x ψ => left; simp
        | _ => left; simp
      | _ => left; simp
    · cases φ with
      | all x ψ => right; simp
      | _ => right; simp
  rcases hmem with h1 | h2
  · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨s, h1⟩)))
  · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨s, h2⟩))

private lemma henkinRec_at_enum {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (s : Stage.{u, v} Rel Var) (ψ₀ : Formula Rel (HVar.{u, v} Rel Var))
    (hφ : enumFormula Rel Var s = ψ₀) :
    ∃ w : HVar.{u, v} Rel Var,
      henkinRec Γ₀ Δ₀ s =
        henkinChoicePair (Γ₀ ∪ ⋃ t : {t : Stage.{u, v} Rel Var // t < s}, ↑(henkinRec Γ₀ Δ₀ t.1).1)
          (Δ₀ ∪ ⋃ t : {t : Stage.{u, v} Rel Var // t < s}, ↑(henkinRec Γ₀ Δ₀ t.1).2) ψ₀ w := by
  rw [henkinRec_eq]
  dsimp only [henkinStepFn]
  exact ⟨_, congrArg (fun ξ ↦ henkinChoicePair _ _ ξ _) hφ⟩

private lemma henkinTotal_ex_witness {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    {Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))}
    (hΓ₀ : ∀ φ ∈ Γ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hΔ₀ : ∀ φ ∈ Δ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hbase : IsPairConsistent (Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) Δ₀)
    {x : HVar.{u, v} Rel Var} {ψ : Formula Rel (HVar.{u, v} Rel Var)}
    (hex : Formula.ex x ψ ∈ henkinTotalLeft Γ₀ Δ₀) :
    ∃ w : HVar.{u, v} Rel Var, ψ.subst x w ∈ henkinTotalLeft Γ₀ Δ₀ := by
  classical
  let s := (enumFormula Rel Var).symm (.ex x ψ)
  have hφ : enumFormula Rel Var s = .ex x ψ := (enumFormula Rel Var).apply_symm_apply _
  have hnotR : Formula.ex x ψ ∉ henkinTotalRight Γ₀ Δ₀ := fun hR ↦
    henkinTotal_consistent hΓ₀ hΔ₀ hbase [.ex x ψ]
      (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hR) (.hyp hex)
  rcases henkinRec_at_enum Γ₀ Δ₀ s (.ex x ψ) hφ with ⟨w, hw_rec⟩
  have hrec : ∃ w : HVar.{u, v} Rel Var, ψ.subst x w ∈ (henkinRec Γ₀ Δ₀ s).1 := by
    rw [hw_rec]
    dsimp only [henkinChoicePair]
    split_ifs with hc
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exfalso
      apply hnotR
      right
      refine Set.mem_iUnion.mpr ⟨s, ?_⟩
      rw [hw_rec]
      dsimp only [henkinChoicePair]
      rw [ite_eq_right (fun h ↦ absurd h hc)]
      exact Finset.mem_singleton_self _
  rcases hrec with ⟨w', hw⟩
  exact ⟨w', Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨s, hw⟩))⟩

private lemma henkinTotal_dualNeg_all_witness {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    {Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))}
    (hΓ₀ : ∀ φ ∈ Γ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hΔ₀ : ∀ φ ∈ Δ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hbase : IsPairConsistent (Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) Δ₀)
    {x : HVar.{u, v} Rel Var} {ψ : Formula Rel (HVar.{u, v} Rel Var)}
    (hd : Formula.dualNeg (.all x ψ) ∈ henkinTotalLeft Γ₀ Δ₀) :
    ∃ w : HVar.{u, v} Rel Var, Formula.dualNeg (ψ.subst x w) ∈ henkinTotalLeft Γ₀ Δ₀ := by
  classical
  let s := (enumFormula Rel Var).symm (.dualNeg (.all x ψ))
  have hφ : enumFormula Rel Var s = .dualNeg (.all x ψ) :=
    (enumFormula Rel Var).apply_symm_apply _
  have hnotR : Formula.dualNeg (.all x ψ) ∉ henkinTotalRight Γ₀ Δ₀ := fun hR ↦
    henkinTotal_consistent hΓ₀ hΔ₀ hbase [.dualNeg (.all x ψ)]
      (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hR) (.hyp hd)
  rcases henkinRec_at_enum Γ₀ Δ₀ s (.dualNeg (.all x ψ)) hφ with ⟨w, hw_rec⟩
  have hrec : ∃ w : HVar.{u, v} Rel Var,
      Formula.dualNeg (ψ.subst x w) ∈ (henkinRec Γ₀ Δ₀ s).1 := by
    rw [hw_rec]
    dsimp only [henkinChoicePair]
    split_ifs with hc
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exfalso
      apply hnotR
      right
      refine Set.mem_iUnion.mpr ⟨s, ?_⟩
      rw [hw_rec]
      dsimp only [henkinChoicePair]
      rw [ite_eq_right (fun h ↦ absurd h hc)]
      exact Finset.mem_singleton_self _
  rcases hrec with ⟨w', hw⟩
  exact ⟨w', Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨s, hw⟩))⟩

private lemma henkinTotal_all_right_witness {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    {Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))}
    (hΓ₀ : ∀ φ ∈ Γ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hΔ₀ : ∀ φ ∈ Δ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hbase : IsPairConsistent (Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) Δ₀)
    {x : HVar.{u, v} Rel Var} {ψ : Formula Rel (HVar.{u, v} Rel Var)}
    (hall : Formula.all x ψ ∈ henkinTotalRight Γ₀ Δ₀) :
    ∃ w : HVar.{u, v} Rel Var, ψ.subst x w ∈ henkinTotalRight Γ₀ Δ₀ := by
  classical
  let s := (enumFormula Rel Var).symm (.all x ψ)
  have hφ : enumFormula Rel Var s = .all x ψ := (enumFormula Rel Var).apply_symm_apply _
  have hnotL : Formula.all x ψ ∉ henkinTotalLeft Γ₀ Δ₀ := fun hL ↦
    henkinTotal_consistent hΓ₀ hΔ₀ hbase [.all x ψ]
      (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hall) (.hyp hL)
  rcases henkinRec_at_enum Γ₀ Δ₀ s (.all x ψ) hφ with ⟨w, hw_rec⟩
  have hrec : ∃ w : HVar.{u, v} Rel Var, ψ.subst x w ∈ (henkinRec Γ₀ Δ₀ s).2 := by
    rw [hw_rec]
    dsimp only [henkinChoicePair]
    split_ifs with hc
    · exfalso
      apply hnotL
      left
      right
      refine Set.mem_iUnion.mpr ⟨s, ?_⟩
      rw [hw_rec]
      dsimp only [henkinChoicePair]
      split_ifs
      exact Finset.mem_singleton_self _
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  rcases hrec with ⟨w', hw⟩
  exact ⟨w', Or.inr (Set.mem_iUnion.mpr ⟨s, hw⟩)⟩

private noncomputable def canonicalKripkeModel {Rel : ℕ+ → Type u} {Var : Type v}
    (A : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (hmono : ∀ (n : ℕ+) (r : Rel n) (t : Fin n → HVar.{u, v} Rel Var),
      Formula.dualNeg (.rel n r t) ∉ A → Formula.rel n r t ∈ A) :
    TwoNodeKripkeModel.{u, max u v, max u v} Rel (HVar.{u, v} Rel Var) where
  U := HVar.{u, v} Rel Var
  rel n r k := match k with
    | .one => {t | Formula.dualNeg (.rel n r t) ∉ A}
    | .half => {t | Formula.rel n r t ∈ A}
  mono n r k k' hkk' t ht := by
    cases k <;> cases k'
    · exact ht
    · exact hmono n r t ht
    · cases hkk'
    · exact ht
  assign := id

private lemma canonicalKripkeModel_forces_update {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (A : Set (Formula Rel (HVar.{u, v} Rel Var)))
    (hmono : ∀ (n : ℕ+) (r : Rel n) (t : Fin n → HVar.{u, v} Rel Var),
      Formula.dualNeg (.rel n r t) ∉ A → Formula.rel n r t ∈ A)
    (x w : HVar.{u, v} Rel Var) (k : TwoNode) (α : Formula Rel (HVar.{u, v} Rel Var)) :
    ((canonicalKripkeModel A hmono).update x w).forces k α ↔
      (canonicalKripkeModel A hmono).forces k (α.subst x w) :=
  TwoNodeKripkeModel.forces_subst (canonicalKripkeModel A hmono) x w k α

private theorem canonical_truth_lemma {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    {Γ₀ Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var))}
    (hΓ₀ : ∀ φ ∈ Γ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hΔ₀ : ∀ φ ∈ Δ₀, ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars)
    (hbase : IsPairConsistent (Γ₀ ∪ lemSet Rel (HVar.{u, v} Rel Var)) Δ₀) :
    let A := henkinTotalLeft Γ₀ Δ₀
    let B := henkinTotalRight Γ₀ Δ₀
    have hcons := henkinTotal_consistent hΓ₀ hΔ₀ hbase
    have hdisj : ∀ φ, φ ∉ B ↔ φ ∈ A := fun φ ↦
      ⟨fun hn ↦ (henkinTotal_exhaustive Γ₀ Δ₀ φ).resolve_right hn,
       fun hA hB ↦ hcons [φ] (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hB) (.hyp hA)⟩
    have hclosed : ∀ {φ}, Derives A φ → φ ∈ A := fun {φ} hd ↦
      (hdisj φ).mp fun hB ↦ hcons [φ] (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hB) hd
    have hprime : ∀ {α β}, Formula.or α β ∈ A → α ∈ A ∨ β ∈ A := by
      intro α β hor
      by_contra! hboth
      have hαB : α ∈ B := by by_contra hn; exact hboth.1 ((hdisj α).mp hn)
      have hβB : β ∈ B := by by_contra hn; exact hboth.2 ((hdisj β).mp hn)
      exact hcons [α, β] (fun θ hθ ↦ by
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact hαB
        · exact (List.mem_singleton.mp hθ') ▸ hβB) (.hyp hor)
    have hmono : ∀ (n : ℕ+) (r : Rel n) (t : Fin n → HVar.{u, v} Rel Var),
        Formula.dualNeg (.rel n r t) ∉ A → Formula.rel n r t ∈ A := fun n r t hn ↦
      (hprime (hclosed Derives.dualNegIntro)).resolve_right hn
    ∀ (φ : Formula Rel (HVar.{u, v} Rel Var)),
      ((canonicalKripkeModel A hmono).forces .half φ ↔ φ ∈ A) ∧
      ((canonicalKripkeModel A hmono).forces .one φ ↔ Formula.dualNeg φ ∉ A) := by
  intro A B hcons hdisj hclosed hprime hmono φ
  have hneg_iff : ∀ ψ, Formula.neg ψ ∈ A ↔ ψ ∉ A := by
    intro ψ
    refine ⟨fun hneg hψ ↦ hcons [] (fun _ h ↦ nomatch h) (.negElim (.hyp hψ) (.hyp hneg)),
      fun hn ↦ (hprime (Or.inr (lemSet.em ψ))).resolve_left hn⟩
  have hdneg_neg_iff : ∀ ψ, Formula.dualNeg (.neg ψ) ∈ A ↔ ψ ∈ A := by
    intro ψ
    have h1 : Formula.dualNeg (.neg ψ) ∈ A ↔ Formula.neg (.neg ψ) ∈ A :=
      ⟨fun h ↦ hclosed (derives_dualNeg_neg_iff.mp (.hyp h)),
       fun h ↦ hclosed (derives_dualNeg_neg_iff.mpr (.hyp h))⟩
    rw [h1, hneg_iff, hneg_iff, not_not]
  have h_aux : ∀ (m : ℕ) (ψ : Formula Rel (HVar.{u, v} Rel Var)),
      ψ.size ≤ m →
      ((canonicalKripkeModel A hmono).forces .half ψ ↔ ψ ∈ A) ∧
      ((canonicalKripkeModel A hmono).forces .one ψ ↔ Formula.dualNeg ψ ∉ A) := by
    intro m
    induction m with
    | zero =>
      intro ψ hm; cases ψ <;> simp [Formula.size] at hm
    | succ m ih =>
      intro ψ hm
      cases ψ with
      | bot =>
        refine ⟨?_, ?_⟩
        · simp only [TwoNodeKripkeModel.forces_bot]
          exact ⟨False.elim, fun h ↦ hcons [] (fun _ h ↦ nomatch h) (.hyp h)⟩
        · simp only [TwoNodeKripkeModel.forces_bot]
          refine ⟨False.elim, fun hn ↦ hn ?_⟩
          exact (hprime (hclosed Derives.dualNegIntro)).resolve_left
            fun h ↦ hcons [] (fun _ h ↦ nomatch h) (.hyp h)
      | rel n r args =>
        simp only [TwoNodeKripkeModel.forces_rel, canonicalKripkeModel]
        exact ⟨Iff.rfl, Iff.rfl⟩
      | and α β =>
        simp only [Formula.size] at hm
        rcases ih α (by omega) with ⟨hαh, hα1⟩
        rcases ih β (by omega) with ⟨hβh, hβ1⟩
        refine ⟨?_, ?_⟩
        · simp only [TwoNodeKripkeModel.forces_and, hαh, hβh]
          exact ⟨fun ⟨h1, h2⟩ ↦ hclosed (.andIntro (.hyp h1) (.hyp h2)),
            fun h ↦ ⟨hclosed (.andElimLeft (.hyp h)), hclosed (.andElimRight (.hyp h))⟩⟩
        · simp only [TwoNodeKripkeModel.forces_and, hα1, hβ1]
          refine ⟨fun ⟨h1, h2⟩ hd ↦ ?_, fun hn ↦ ⟨fun h1 ↦ hn ?_, fun h2 ↦ hn ?_⟩⟩
          · rcases hprime (hclosed ((derives_dualNeg_and_iff α β).mp (.hyp hd))) with h | h
            · exact h1 h
            · exact h2 h
          · exact hclosed ((derives_dualNeg_and_iff α β).mpr (.orIntroLeft (.hyp h1)))
          · exact hclosed ((derives_dualNeg_and_iff α β).mpr (.orIntroRight (.hyp h2)))
      | or α β =>
        simp only [Formula.size] at hm
        rcases ih α (by omega) with ⟨hαh, hα1⟩
        rcases ih β (by omega) with ⟨hβh, hβ1⟩
        refine ⟨?_, ?_⟩
        · simp only [TwoNodeKripkeModel.forces_or, hαh, hβh]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ hclosed (.orIntroLeft (.hyp h1)))
            (fun h2 ↦ hclosed (.orIntroRight (.hyp h2))), hprime⟩
        · simp only [TwoNodeKripkeModel.forces_or, hα1, hβ1]
          refine ⟨fun h hd ↦ ?_, fun hn ↦ ?_⟩
          · rcases h with h1 | h2
            · apply h1
              exact hclosed ((Derives.hyp hd).cut
                ((prop_SD_i (.orIntroLeft (.hyp (Set.mem_singleton _)))).weaken
                  (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
            · apply h2
              exact hclosed ((Derives.hyp hd).cut
                ((prop_SD_i (.orIntroRight (.hyp (Set.mem_singleton _)))).weaken
                  (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
          · by_contra! hboth
            exact hn (hclosed ⟨[.dualNeg α, .dualNeg β], fun θ hθ ↦ by
              rcases List.mem_cons.mp hθ with rfl | hθ'
              · exact hboth.1
              · exact (List.mem_singleton.mp hθ') ▸ hboth.2,
              .dualNegOr (.hyp List.mem_cons_self)
                (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
      | neg α =>
        simp only [Formula.size] at hm
        rcases ih α (by omega) with ⟨hαh, _⟩
        refine ⟨?_, ?_⟩
        · simp only [TwoNodeKripkeModel.forces_neg]
          refine ⟨fun h ↦ (hneg_iff α).mpr fun hαA ↦ h .half le_rfl (hαh.mpr hαA),
            fun hneg k' hk' hf ↦ ?_⟩
          have hk'h : k' = .half := le_antisymm (TwoNode.le_half k') hk'
          subst hk'h
          exact (hneg_iff α).mp hneg (hαh.mp hf)
        · simp only [TwoNodeKripkeModel.forces_neg]
          refine ⟨fun h hd ↦ ?_, fun hn k' _ hf ↦ ?_⟩
          · exact h .half (TwoNode.one_le .half) (hαh.mpr ((hdneg_neg_iff α).mp hd))
          · exact hn ((hdneg_neg_iff α).mpr
              (hαh.mp (TwoNodeKripkeModel.forces_mono (TwoNode.le_half k') hf)))
      | dualNeg α =>
        simp only [Formula.size] at hm
        rcases ih α (by omega) with ⟨hαh, hα1⟩
        refine ⟨?_, ?_⟩
        · simp only [TwoNodeKripkeModel.forces_dualNeg]
          refine ⟨?_, fun hd ↦ ⟨.one, TwoNode.one_le .half,
            fun hf1 ↦ (hα1.mp hf1) hd⟩⟩
          rintro ⟨k', _, hk'⟩
          cases k'
          · exact not_not.mp fun hnotD ↦ hk' (hα1.mpr hnotD)
          · exact (hprime (hclosed Derives.dualNegIntro)).resolve_left
              fun hαA ↦ hk' (hαh.mpr hαA)
        · simp only [TwoNodeKripkeModel.forces_dualNeg]
          refine ⟨?_, fun hDD ↦ ⟨.one, le_rfl, fun hf1 ↦ ?_⟩⟩
          · rintro ⟨k', hk', hk'f⟩
            have hk'1 : k' = .one := le_antisymm hk' (TwoNode.one_le k')
            subst hk'1
            have hdA : Formula.dualNeg α ∈ A :=
              not_not.mp fun hnotD ↦ hk'f (hα1.mpr hnotD)
            exact fun hDD ↦ hcons [] (fun _ h ↦ nomatch h) (.coStone (.hyp hdA) (.hyp hDD))
          · exact (hprime (hclosed Derives.dualNegIntro)).elim (hα1.mp hf1) hDD
      | all x α =>
        simp only [Formula.size] at hm
        refine ⟨?_, ?_⟩
        · simp only [TwoNodeKripkeModel.forces_all]
          refine ⟨fun hall ↦ ?_, fun hall k' hk' (w : HVar.{u, v} Rel Var) ↦ ?_⟩
          · by_contra hallA
            have hallB : Formula.all x α ∈ B := by
              by_contra hn; exact hallA ((hdisj _).mp hn)
            rcases henkinTotal_all_right_witness hΓ₀ hΔ₀ hbase hallB with ⟨w, hwB⟩
            have hwA : α.subst x w ∉ A := fun hwA ↦ (hdisj _).mpr hwA hwB
            have hsz : (α.subst x w).size ≤ m := by rw [Formula.size_subst]; omega
            have hsub := (canonicalKripkeModel_forces_update A hmono x w .half α).mp
              (hall .half le_rfl w)
            exact hwA ((ih (α.subst x w) hsz).1.mp hsub)
          · have hk'h : k' = .half := le_antisymm (TwoNode.le_half k') hk'
            subst hk'h
            rw [canonicalKripkeModel_forces_update]
            have hsz : (α.subst x w).size ≤ m := by rw [Formula.size_subst]; omega
            exact (ih (α.subst x w) hsz).1.mpr (hclosed (.allElim (.hyp hall)))
        · simp only [TwoNodeKripkeModel.forces_all]
          refine ⟨fun hall hd ↦ ?_, fun hn k' _ (w : HVar.{u, v} Rel Var) ↦ ?_⟩
          · rcases henkinTotal_dualNeg_all_witness hΓ₀ hΔ₀ hbase hd with ⟨w, hwA⟩
            have hsz : (α.subst x w).size ≤ m := by rw [Formula.size_subst]; omega
            have hsub := (canonicalKripkeModel_forces_update A hmono x w .one α).mp
              (hall .one (TwoNode.one_le .one) w)
            exact (ih (α.subst x w) hsz).2.mp hsub hwA
          · have hsz : (α.subst x w).size ≤ m := by rw [Formula.size_subst]; omega
            refine TwoNodeKripkeModel.forces_mono (TwoNode.one_le k') ?_
            rw [canonicalKripkeModel_forces_update]
            refine (ih (α.subst x w) hsz).2.mpr fun hdw ↦ hn ?_
            exact hclosed ((Derives.hyp hdw).cut
              ((prop_SD_i (.allElim (.hyp (Set.mem_singleton _)))).weaken
                (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
      | ex x α =>
        simp only [Formula.size] at hm
        refine ⟨?_, ?_⟩
        · simp only [TwoNodeKripkeModel.forces_ex]
          refine ⟨?_, fun hex ↦ ?_⟩
          · rintro ⟨(w : HVar.{u, v} Rel Var), hw⟩
            rw [canonicalKripkeModel_forces_update] at hw
            have hsz : (α.subst x w).size ≤ m := by rw [Formula.size_subst]; omega
            exact hclosed (.exIntro (.hyp ((ih (α.subst x w) hsz).1.mp hw)))
          · rcases henkinTotal_ex_witness hΓ₀ hΔ₀ hbase hex with ⟨w, hwA⟩
            have hsz : (α.subst x w).size ≤ m := by rw [Formula.size_subst]; omega
            refine ⟨w, ?_⟩
            rw [canonicalKripkeModel_forces_update]
            exact (ih (α.subst x w) hsz).1.mpr hwA
        · simp only [TwoNodeKripkeModel.forces_ex]
          refine ⟨?_, fun hn ↦ ?_⟩
          · rintro ⟨(w : HVar.{u, v} Rel Var), hw⟩ hd
            rw [canonicalKripkeModel_forces_update] at hw
            have hsz : (α.subst x w).size ≤ m := by rw [Formula.size_subst]; omega
            apply (ih (α.subst x w) hsz).2.mp hw
            exact hclosed ((Derives.hyp hd).cut
              ((prop_SD_i (.exIntro (.hyp (Set.mem_singleton _)))).weaken
                (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
          · by_contra! hall_not
            have hallA : Formula.all x (.dualNeg α) ∈ A := by
              by_contra hall_notA
              have hallB : Formula.all x (.dualNeg α) ∈ B := by
                by_contra hnB; exact hall_notA ((hdisj _).mp hnB)
              rcases henkinTotal_all_right_witness hΓ₀ hΔ₀ hbase hallB with ⟨w, hwB⟩
              rw [Formula.subst_dualNeg] at hwB
              have hw_notA : Formula.dualNeg (α.subst x w) ∉ A :=
                fun hwA ↦ (hdisj _).mpr hwA hwB
              have hsz : (α.subst x w).size ≤ m := by rw [Formula.size_subst]; omega
              have hf := (ih (α.subst x w) hsz).2.mpr hw_notA
              rw [← canonicalKripkeModel_forces_update] at hf
              exact hall_not w hf
            exact hn (hclosed ⟨[.all x (.dualNeg α)],
              fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hallA,
              .dualNegShift (.hyp List.mem_cons_self)⟩)
  exact h_aux φ.size φ le_rfl

private lemma notMem_allVars_mapVars_inl {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq (HVar.{u, v} Rel Var)]
    (ψ : Formula Rel Var) (s : Stage.{u, v} Rel Var) :
    (.inr s : HVar.{u, v} Rel Var) ∉
      (ψ.mapVars (fun v : Var ↦ (.inl (ULift.up v) : HVar.{u, v} Rel Var))).allVars := by
  induction ψ with
  | bot => simp
  | rel n r args => simp [Formula.mapVars_rel]
  | and α β ih₁ ih₂ => simp [Formula.mapVars_and, ih₁, ih₂]
  | or α β ih₁ ih₂ => simp [Formula.mapVars_or, ih₁, ih₂]
  | neg α ih => simp [Formula.mapVars_neg, ih]
  | dualNeg α ih => simp [Formula.mapVars_dualNeg, ih]
  | all x α ih => simp [Formula.mapVars_all, ih]
  | ex x α ih => simp [Formula.mapVars_ex, ih]

private lemma forces_mapVars_of_inj {Rel : ℕ+ → Type u} {Var₁ : Type*} {Var₂ : Type*}
    [DecidableEq Var₁] [DecidableEq Var₂]
    (S : TwoNodeKripkeStructure.{u, max u v} Rel) (e : Var₂ → S.U) (f : Var₁ → Var₂)
    (hf : Function.Injective f) (k : TwoNode) (α : Formula Rel Var₁) :
    ({ toTwoNodeKripkeStructure := S, assign := e } : TwoNodeKripkeModel Rel Var₂).forces k
      (α.mapVars f) ↔
    ({ toTwoNodeKripkeStructure := S, assign := e ∘ f } :
      TwoNodeKripkeModel Rel Var₁).forces k α := by
  induction α generalizing e k with
  | bot => rfl
  | rel n r args => simp [Formula.mapVars_rel, TwoNodeKripkeModel.forces_rel]
  | and α β ih₁ ih₂ =>
    simp only [Formula.mapVars_and, TwoNodeKripkeModel.forces_and, ih₁ e k, ih₂ e k]
  | or α β ih₁ ih₂ =>
    simp only [Formula.mapVars_or, TwoNodeKripkeModel.forces_or, ih₁ e k, ih₂ e k]
  | neg α ih =>
    simp only [Formula.mapVars_neg, TwoNodeKripkeModel.forces_neg]
    exact forall₂_congr fun k' _ ↦ not_congr (ih e k')
  | dualNeg α ih =>
    simp only [Formula.mapVars_dualNeg, TwoNodeKripkeModel.forces_dualNeg]
    exact exists_congr fun k' ↦ and_congr_right fun _ ↦ not_congr (ih e k')
  | all x α ih =>
    simp only [Formula.mapVars_all, TwoNodeKripkeModel.forces_all, TwoNodeKripkeModel.update]
    refine forall₂_congr fun k' _ ↦ forall_congr' fun u ↦ ?_
    have hcomp : Function.update e (f x) u ∘ f = Function.update (e ∘ f) x u := by
      funext v
      by_cases hvx : v = x
      · subst hvx; simp
      · simp [Function.comp_def, hvx, hf.ne hvx]
    rw [ih (Function.update e (f x) u) k', hcomp]
  | ex x α ih =>
    simp only [Formula.mapVars_ex, TwoNodeKripkeModel.forces_ex, TwoNodeKripkeModel.update]
    refine exists_congr fun u ↦ ?_
    have hcomp : Function.update e (f x) u ∘ f = Function.update (e ∘ f) x u := by
      funext v
      by_cases hvx : v = x
      · subst hvx; simp
      · simp [Function.comp_def, hvx, hf.ne hvx]
    rw [ih (Function.update e (f x) u) k, hcomp]

end CanonicalModel

/-! ### Strong Completeness Theorems (Section 5, Corollary, line 995) -/

section Completeness

/-- Strong completeness of $\mathbf{ID}_3$ with respect to constant-domain two-node Kripke
models over `(K, ≤) = {1 < 1/2}` (`Section 5`, line 995): `Γ ⊩ α → Γ ⊢_{ID_3} α`. -/
theorem kripke_completeness {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq Var] [Infinite Var]
    {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (hK : KripkeConsequence Γ α) : Derives Γ α := by
  classical
  by_contra hnot
  let ι : Var → HVar.{u, v} Rel Var := fun v ↦ .inl (ULift.up v)
  have hι_inj : Function.Injective ι := fun a b h ↦ ULift.up.inj (Sum.inl.inj h)
  let Γ' : Set (Formula Rel (HVar.{u, v} Rel Var)) := (·.mapVars ι) '' Γ
  let α' : Formula Rel (HVar.{u, v} Rel Var) := α.mapVars ι
  have hnot' : ¬ Derives Γ' α' := not_derives_mapVars_of_inj hι_inj hnot
  have hΓ'_fresh : ∀ φ ∈ Γ', ∀ s : Stage.{u, v} Rel Var,
      (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars := by
    rintro _ ⟨γ, _, rfl⟩ s
    exact notMem_allVars_mapVars_inl γ s
  have hα'_fresh : ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ α'.allVars :=
    notMem_allVars_mapVars_inl α
  let pullback :
      TwoNodeKripkeModel.{u, max u v, max u v} Rel (HVar.{u, v} Rel Var) →
        TwoNodeKripkeModel.{u, v, max u v} Rel Var :=
    fun M ↦ { toTwoNodeKripkeStructure := M.toTwoNodeKripkeStructure, assign := M.assign ∘ ι }
  have hpull_forces : ∀ (M : TwoNodeKripkeModel.{u, max u v, max u v} Rel (HVar.{u, v} Rel Var))
      (k : TwoNode) (ψ : Formula Rel Var),
      (pullback M).forces k ψ ↔ M.forces k (ψ.mapVars ι) := by
    intro M k ψ
    exact (forces_mapVars_of_inj M.toTwoNodeKripkeStructure M.assign ι hι_inj k ψ).symm
  rcases two_node_refutation_separation hnot' with hhalf | hone
  · set Δ₀ : Set (Formula Rel (HVar.{u, v} Rel Var)) := {α'}
    have hΔ₀_fresh : ∀ φ ∈ Δ₀, ∀ s : Stage.{u, v} Rel Var,
        (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars := by
      intro φ hφ s
      rw [Set.mem_singleton_iff.mp hφ]
      exact hα'_fresh s
    have hbase : IsPairConsistent (Γ' ∪ lemSet Rel (HVar.{u, v} Rel Var)) Δ₀ :=
      isPairConsistent_singleton_iff.mpr hhalf
    let A := henkinTotalLeft Γ' Δ₀
    let B := henkinTotalRight Γ' Δ₀
    have hcons := henkinTotal_consistent hΓ'_fresh hΔ₀_fresh hbase
    have hdisj : ∀ φ, φ ∉ B ↔ φ ∈ A := fun φ ↦
      ⟨fun hn ↦ (henkinTotal_exhaustive Γ' Δ₀ φ).resolve_right hn,
       fun hA hB ↦ hcons [φ] (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hB) (.hyp hA)⟩
    have hclosed : ∀ {φ}, Derives A φ → φ ∈ A := fun {φ} hd ↦
      (hdisj φ).mp fun hB ↦ hcons [φ] (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hB) hd
    have hprime : ∀ {ψ₁ ψ₂}, Formula.or ψ₁ ψ₂ ∈ A → ψ₁ ∈ A ∨ ψ₂ ∈ A := by
      intro ψ₁ ψ₂ hor
      by_contra! hboth
      have h1 : ψ₁ ∈ B := by by_contra hn; exact hboth.1 ((hdisj ψ₁).mp hn)
      have h2 : ψ₂ ∈ B := by by_contra hn; exact hboth.2 ((hdisj ψ₂).mp hn)
      exact hcons [ψ₁, ψ₂] (fun θ hθ ↦ by
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact h1
        · exact (List.mem_singleton.mp hθ') ▸ h2) (.hyp hor)
    have hmono : ∀ (n : ℕ+) (r : Rel n) (t : Fin n → HVar.{u, v} Rel Var),
        Formula.dualNeg (.rel n r t) ∉ A → Formula.rel n r t ∈ A := fun n r t hn ↦
      (hprime (hclosed Derives.dualNegIntro)).resolve_right hn
    let M := canonicalKripkeModel A hmono
    have htruth := canonical_truth_lemma hΓ'_fresh hΔ₀_fresh hbase
    have hΓ_forces : ∀ γ ∈ Γ, (pullback M).forces .half γ := by
      intro γ hγ
      rw [hpull_forces]
      exact (htruth (γ.mapVars ι)).1.mpr (Or.inl (Or.inl ⟨γ, hγ, rfl⟩))
    have hα_not : ¬ (pullback M).forces .half α := by
      rw [hpull_forces, (htruth α').1]
      intro hαA
      exact hcons [α'] (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ Or.inl rfl) (.hyp hαA)
    exact hα_not (hK (pullback M) .half hΓ_forces)
  · set Γ₀' : Set (Formula Rel (HVar.{u, v} Rel Var)) :=
      {φ | ∃ γ ∈ Γ', φ = .neg (.dualNeg γ)} ∪ {.dualNeg α'}
    have hΓ₀'_fresh : ∀ φ ∈ Γ₀', ∀ s : Stage.{u, v} Rel Var,
        (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars := by
      intro φ hφ s
      rcases hφ with ⟨γ, hγ, rfl⟩ | hα
      · simpa using hΓ'_fresh γ hγ s
      · rw [Set.mem_singleton_iff.mp hα]
        simpa using hα'_fresh s
    have hΔ₀_fresh : ∀ φ ∈ (∅ : Set (Formula Rel (HVar.{u, v} Rel Var))),
        ∀ s : Stage.{u, v} Rel Var, (.inr s : HVar.{u, v} Rel Var) ∉ φ.allVars :=
      fun _ h ↦ nomatch h
    have hbase : IsPairConsistent (Γ₀' ∪ lemSet Rel (HVar.{u, v} Rel Var)) ∅ :=
      isPairConsistent_empty_iff.mpr hone
    let A := henkinTotalLeft Γ₀' ∅
    let B := henkinTotalRight Γ₀' ∅
    have hcons := henkinTotal_consistent hΓ₀'_fresh hΔ₀_fresh hbase
    have hdisj : ∀ φ, φ ∉ B ↔ φ ∈ A := fun φ ↦
      ⟨fun hn ↦ (henkinTotal_exhaustive Γ₀' ∅ φ).resolve_right hn,
       fun hA hB ↦ hcons [φ] (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hB) (.hyp hA)⟩
    have hclosed : ∀ {φ}, Derives A φ → φ ∈ A := fun {φ} hd ↦
      (hdisj φ).mp fun hB ↦ hcons [φ] (fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hB) hd
    have hprime : ∀ {ψ₁ ψ₂}, Formula.or ψ₁ ψ₂ ∈ A → ψ₁ ∈ A ∨ ψ₂ ∈ A := by
      intro ψ₁ ψ₂ hor
      by_contra! hboth
      have h1 : ψ₁ ∈ B := by by_contra hn; exact hboth.1 ((hdisj ψ₁).mp hn)
      have h2 : ψ₂ ∈ B := by by_contra hn; exact hboth.2 ((hdisj ψ₂).mp hn)
      exact hcons [ψ₁, ψ₂] (fun θ hθ ↦ by
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact h1
        · exact (List.mem_singleton.mp hθ') ▸ h2) (.hyp hor)
    have hmono : ∀ (n : ℕ+) (r : Rel n) (t : Fin n → HVar.{u, v} Rel Var),
        Formula.dualNeg (.rel n r t) ∉ A → Formula.rel n r t ∈ A := fun n r t hn ↦
      (hprime (hclosed Derives.dualNegIntro)).resolve_right hn
    let M := canonicalKripkeModel A hmono
    have htruth := canonical_truth_lemma hΓ₀'_fresh hΔ₀_fresh hbase
    have hΓ_forces : ∀ γ ∈ Γ, (pullback M).forces .one γ := by
      intro γ hγ
      rw [hpull_forces, (htruth (γ.mapVars ι)).2]
      intro hDγ
      have hnegD : Formula.neg (.dualNeg (γ.mapVars ι)) ∈ A :=
        Or.inl (Or.inl (Or.inl ⟨γ.mapVars ι, ⟨γ, hγ, rfl⟩, rfl⟩))
      exact hcons [] (fun _ h ↦ nomatch h) (.negElim (.hyp hDγ) (.hyp hnegD))
    have hα_not : ¬ (pullback M).forces .one α := by
      rw [hpull_forces, (htruth α').2]
      intro hnotD
      exact hnotD (Or.inl (Or.inl (Or.inr rfl)))
    exact hα_not (hK (pullback M) .one hΓ_forces)

/-- Strong completeness of $\mathbf{ID}_3$ with respect to Pawlak rough-set semantics
(`Section 5`, Corollary, line 995): `Γ ⊨ α → Γ ⊢_{ID_3} α`. -/
theorem rough_completeness {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq Var] [Infinite Var]
    {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (hR : RoughConsequence Γ α) : Derives Γ α :=
  kripke_completeness ((thm_BT Γ α).mpr hR)

/-- Soundness and strong completeness of $\mathbf{ID}_3$ for Pawlak rough-set semantics
(`Section 5`, Corollary, line 995): `Γ ⊢_{ID_3} α ↔ Γ ⊨ α`. -/
theorem cor_rough_soundness_and_completeness {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq Var] [Infinite Var]
    (Γ : Set (Formula Rel Var)) (α : Formula Rel Var) :
    Derives Γ α ↔ RoughConsequence Γ α :=
  ⟨rough_soundness, rough_completeness⟩

end Completeness

end Papers.arxiv_2505_09302
