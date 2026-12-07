module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurenţiu Leuştean, Dafina Trufaş,
   "Matching logic -- a new axiomatization", arXiv:2506.13801 (v3),
   https://arxiv.org/abs/2506.13801v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13801.TdefSubstitution

/-!
# Substitutivity of Equal Patterns, Deduction Theorem, and Application Contexts in `𝒯_def`

Formalizes Subsections 2.2.7–2.2.9 of Laurenţiu Leuştean and Dafina Trufaş,
*"Matching logic -- a new axiomatization"* (`arXiv:2506.13801v3`), over the Hilbert proof system
`𝒯_def` (`tdefCalculus`) for applicative matching logic with definedness, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2506_13801.tdef_subst_equal_claim_notMem_freeVars`,
  `Papers.arxiv_2506_13801.tdef_subst_equal_claim_notMem_freeVars_definedEq`,
  `Papers.arxiv_2506_13801.tdef_subst_equal_one`,
  `Papers.arxiv_2506_13801.tdef_subst_equal_more`,
  `Papers.arxiv_2506_13801.tdef_subst_equal_of_isQuantifierFree`,
  `Papers.arxiv_2506_13801.tdef_subst_equal_of_freeVars_eq`,
  `Papers.arxiv_2506_13801.tdef_subst_equal_of_boundVars_eq`: Subsection 2.2.7 substitutivity of
  equal patterns for single and multiple subpattern occurrences and its quantifier-free,
  free-variable, and bound-variable specializations (`thm-subst-equal-patterns.tex:1-179`).
- `Papers.arxiv_2506_13801.tdef_deduction`,
  `Papers.arxiv_2506_13801.tdef_deduction_iff_of_isSentence`: Subsection 2.2.8 Deduction Theorem
  under restricted `(gen)` (`TdefProvableNoGenOnFree`) and unrestricted deduction equivalence for
  sentences (`thm-deduction.tex:1-156`).
- `Papers.arxiv_2506_13801.tdef_appContext_imp`,
  `Papers.arxiv_2506_13801.tdef_appContext_iff`,
  `Papers.arxiv_2506_13801.tdef_appContext_ceil_imp_ceil`,
  `Papers.arxiv_2506_13801.tdef_appContext_imp_ceil`,
  `Papers.arxiv_2506_13801.tdef_appContext_bot_iff`,
  `Papers.arxiv_2506_13801.tdef_appContext_or_iff`,
  `Papers.arxiv_2506_13801.tdef_appContext_exists_iff`,
  `Papers.arxiv_2506_13801.tdef_appContext_or_provable_iff`,
  `Papers.arxiv_2506_13801.tdef_appContext_exists_provable_iff`,
  `Papers.arxiv_2506_13801.tdef_appContext_neg_of_provable`: Subsection 2.2.9 framing,
  definedness absorption, `⊥`/`∨`/`∃` propagation, and dual negation rules for application contexts
  (`theorems-derived-rules-app-contexts.tex:1-227`).

## Source correspondence

- `thm-subst-equal-patterns.tex:1-179`: Subsection 2.2.7.
- `thm-deduction.tex:1-156`:
  Subsection 2.2.8.
- `theorems-derived-rules-app-contexts.tex:1-227` (`\label{section-app-contexts}`,
  `\label{framing-contexts-implies}` .. `\label{context-cp-imp-negCnegvp}`): Subsection 2.2.9.

## Formalization Notes

- In `thm-subst-equal-patterns.tex:170,175`, items (2) and (3) of the closing Proposition display
  `∀ x₁ ... ∀ xₙ (φ ↔ ψ) → (χ ↔ θ)` instead of `∀ x₁ ... ∀ xₙ (φ =_def ψ) → (χ ↔ θ)` (carrying
  over a clerical `↔`-for-`=_def` notation from lines 103, 116, and 120 of the proof of
  `\label{thm-subst-equal-one}`; refuted on the literal `↔` premise in `Soundness.lean` by
  `errata3_subst_iff_counterexample`; see `README.md#formalization-notes` Item 3). Both
  `tdef_subst_equal_of_freeVars_eq` and `tdef_subst_equal_of_boundVars_eq` formalize the repaired
  `Pattern.definedEq defSym φ ψ` statements following directly from `\label{thm-subst-equal-more}`.
-/

public section

universe u v

namespace Papers.arxiv_2506_13801

open MatchingLogic

section TdefDeductionContext

variable {Sym : Type v} {V : Type u}

private theorem tdef_of_prop {defSym : Sym} {Γ : Set (Pattern Sym V)} {β : Pattern Sym V}
    (h : propGcCalculus.Provable ∅ β) : (tdefCalculus defSym).Provable Γ β :=
  liftThm (propGc_weaker_tdef defSym) h

private theorem tdef_rule1 {defSym : Sym} {Γ : Set (Pattern Sym V)} {α β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α} β) (hα : (tdefCalculus defSym).Provable Γ α) :
    (tdefCalculus defSym).Provable Γ β :=
  liftRule1 (propGc_weaker_tdef defSym) hr hα

private theorem tdef_rule2 {defSym : Sym} {Γ : Set (Pattern Sym V)} {α₁ α₂ β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α₁, α₂} β) (h₁ : (tdefCalculus defSym).Provable Γ α₁)
    (h₂ : (tdefCalculus defSym).Provable Γ α₂) : (tdefCalculus defSym).Provable Γ β :=
  liftRule2 (propGc_weaker_tdef defSym) hr h₁ h₂

private theorem tdef_iff_intro {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h₁ : (tdefCalculus defSym).Provable Γ (.imp φ ψ))
    (h₂ : (tdefCalculus defSym).Provable Γ (.imp ψ φ)) :
    (tdefCalculus defSym).Provable Γ (φ.iff ψ) :=
  tdef_rule2 (prop_imp_and_imp_to_iff φ ψ) h₁ h₂

private theorem tdef_iff_mp {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp φ ψ) :=
  tdef_rule1 (prop_iff_to_imp_left φ ψ) h

private theorem tdef_iff_mpr {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp ψ φ) :=
  tdef_rule1 (prop_iff_to_imp_right φ ψ) h

private theorem tdef_iff_symm {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ (ψ.iff φ) :=
  tdef_rule1 (prop_sim_symm φ ψ) h

/-! ### Subsection 2.2.7: Substitutivity of Equal Patterns (`thm-subst-equal-patterns.tex:1-179`) -/

/-- Free-variable side-condition Claim in the quantifier step of `\label{thm-subst-equal-one}`
(`thm-subst-equal-patterns.tex:102-112`): if `z ∈ χ.boundVars` and
`(φ.freeVars ∪ ψ.freeVars) ∩ χ.boundVars ⊆ {u | u ∈ xs}`, then
`z ∉ (Pattern.forallList xs (φ.iff ψ)).freeVars`. -/
theorem tdef_subst_equal_claim_notMem_freeVars {φ ψ χ : Pattern Sym V} {xs : List V} {z : V}
    (hz : z ∈ χ.boundVars)
    (hxs : (φ.freeVars ∪ ψ.freeVars) ∩ χ.boundVars ⊆ {u | u ∈ xs}) :
    z ∉ (Pattern.forallList xs (φ.iff ψ)).freeVars := by
  rw [Pattern.freeVars_forallList, Pattern.freeVars_iff]
  by_cases hz_fv : z ∈ φ.freeVars ∪ ψ.freeVars
  · intro h
    exact h.2 (hxs ⟨hz_fv, hz⟩)
  · intro h
    exact hz_fv h.1

/-- Defined-equality form of the quantifier-step Claim (`thm-subst-equal-patterns.tex:102-112`):
because `(Pattern.definedEq defSym φ ψ).freeVars = (φ.iff ψ).freeVars`, if `z ∈ χ.boundVars` and
`(φ.freeVars ∪ ψ.freeVars) ∩ χ.boundVars ⊆ {u | u ∈ xs}`, then
`z ∉ (Pattern.forallList xs (Pattern.definedEq defSym φ ψ)).freeVars`. -/
theorem tdef_subst_equal_claim_notMem_freeVars_definedEq {defSym : Sym} {φ ψ χ : Pattern Sym V}
    {xs : List V} {z : V} (hz : z ∈ χ.boundVars)
    (hxs : (φ.freeVars ∪ ψ.freeVars) ∩ χ.boundVars ⊆ {u | u ∈ xs}) :
    z ∉ (Pattern.forallList xs (Pattern.definedEq defSym φ ψ)).freeVars := by
  have hEq :
      (Pattern.forallList xs (Pattern.definedEq defSym φ ψ)).freeVars =
        (Pattern.forallList xs (φ.iff ψ)).freeVars := by
    simp
  rw [hEq]
  exact tdef_subst_equal_claim_notMem_freeVars hz hxs

private theorem subst_equal_app_left [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {xs : List V} {φ ψ σ₁ δ σ₂ : Pattern Sym V}
    (h₁ : (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.forallList xs (Pattern.definedEq defSym φ ψ)) (σ₁.iff δ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.forallList xs (Pattern.definedEq defSym φ ψ))
        ((σ₁.app σ₂).iff (δ.app σ₂))) := by
  let A := Pattern.forallList xs (Pattern.definedEq defSym φ ψ)
  let B := Pattern.totality defSym (Pattern.forallList xs (φ.iff ψ))
  have hEq : (tdefCalculus defSym).Provable Γ (A.iff B) :=
    tdef_forallList_eqdef_iff_floor_forallList_iff xs φ ψ
  have h₂ := tdef_rule2 (prop_sim_pairs_to_left_1 A B (σ₁.iff δ)) hEq h₁
  have h₃ := tdef_floordelta_iff_app_left (χ := σ₂) h₂
  exact tdef_rule2 (prop_sim_pairs_to_left_1 B A ((σ₁.app σ₂).iff (δ.app σ₂)))
    (tdef_iff_symm hEq) h₃

private theorem subst_equal_app_right [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {xs : List V} {φ ψ σ₁ σ₂ δ : Pattern Sym V}
    (h₁ : (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.forallList xs (Pattern.definedEq defSym φ ψ)) (σ₂.iff δ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.forallList xs (Pattern.definedEq defSym φ ψ))
        ((σ₁.app σ₂).iff (σ₁.app δ))) := by
  let A := Pattern.forallList xs (Pattern.definedEq defSym φ ψ)
  let B := Pattern.totality defSym (Pattern.forallList xs (φ.iff ψ))
  have hEq : (tdefCalculus defSym).Provable Γ (A.iff B) :=
    tdef_forallList_eqdef_iff_floor_forallList_iff xs φ ψ
  have h₂ := tdef_rule2 (prop_sim_pairs_to_left_1 A B (σ₂.iff δ)) hEq h₁
  have h₃ := tdef_floordelta_iff_app_right (χ := σ₁) h₂
  exact tdef_rule2 (prop_sim_pairs_to_left_1 B A ((σ₁.app σ₂).iff (σ₁.app δ)))
    (tdef_iff_symm hEq) h₃

private theorem inter_subset_left_union {S B₁ B₂ X : Set V} (h : S ∩ (B₁ ∪ B₂) ⊆ X) :
    S ∩ B₁ ⊆ X :=
  Set.Subset.trans (Set.inter_subset_inter_right S Set.subset_union_left) h

private theorem inter_subset_right_union {S B₁ B₂ X : Set V} (h : S ∩ (B₁ ∪ B₂) ⊆ X) :
    S ∩ B₂ ⊆ X :=
  Set.Subset.trans (Set.inter_subset_inter_right S Set.subset_union_right) h

private theorem inter_subset_insert {S B X : Set V} {z : V} (h : S ∩ insert z B ⊆ X) :
    S ∩ B ⊆ X :=
  Set.Subset.trans (Set.inter_subset_inter_right S (Set.subset_insert z B)) h

/-- Single-occurrence substitutivity of equal patterns in `𝒯_def`
(`thm-subst-equal-patterns.tex:3-12`): over an infinite variable
supply `V`, if `θ` is obtained from `χ` by replacing one occurrence of `φ` with `ψ`
(`hrep.isSubpattern : φ.IsSubpattern χ`) and
`(φ.freeVars ∪ ψ.freeVars) ∩ χ.boundVars ⊆ {u | u ∈ xs}`, then
`Γ ⊢ Pattern.forallList xs (φ =_def ψ) → (χ ↔ θ)`. -/
theorem tdef_subst_equal_one [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {φ ψ χ θ : Pattern Sym V} {xs : List V} (hrep : Pattern.ReplacesOne φ ψ χ θ)
    (hxs : (φ.freeVars ∪ ψ.freeVars) ∩ χ.boundVars ⊆ {u | u ∈ xs}) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.forallList xs (Pattern.definedEq defSym φ ψ)) (χ.iff θ)) := by
  induction hrep with
  | here =>
      exact tdef_syllogism (tdef_forallList_imp xs (Pattern.definedEq defSym φ ψ))
        (tdef_equal_imp_dnd φ ψ)
  | neg _ ih =>
      rw [Pattern.boundVars_neg] at hxs
      exact tdef_syllogism (ih hxs) (tdef_of_prop (prop_vpdndpsi_neg _ _))
  | imp_left _ ih =>
      rw [Pattern.boundVars_imp] at hxs
      exact tdef_syllogism (ih (inter_subset_left_union hxs))
        (tdef_of_prop (prop_vpdndpsi_to_r _ _ _))
  | imp_right _ ih =>
      rw [Pattern.boundVars_imp] at hxs
      exact tdef_syllogism (ih (inter_subset_right_union hxs))
        (tdef_of_prop (prop_vpdndpsi_to_l _ _ _))
  | and_left _ ih =>
      rw [Pattern.boundVars_and] at hxs
      exact tdef_syllogism (ih (inter_subset_left_union hxs))
        (tdef_of_prop (prop_vpdndpsi_si_r _ _ _))
  | and_right _ ih =>
      rw [Pattern.boundVars_and] at hxs
      exact tdef_syllogism (ih (inter_subset_right_union hxs))
        (tdef_of_prop (prop_vpdndpsi_si_l _ _ _))
  | or_left _ ih =>
      rw [Pattern.boundVars_or] at hxs
      exact tdef_syllogism (ih (inter_subset_left_union hxs))
        (tdef_of_prop (prop_vpdndpsi_sau_r _ _ _))
  | or_right _ ih =>
      rw [Pattern.boundVars_or] at hxs
      exact tdef_syllogism (ih (inter_subset_right_union hxs))
        (tdef_of_prop (prop_vpdndpsi_sau_l _ _ _))
  | app_left _ ih =>
      rw [Pattern.boundVars_app] at hxs
      exact subst_equal_app_left (ih (inter_subset_left_union hxs))
  | app_right _ ih =>
      rw [Pattern.boundVars_app] at hxs
      exact subst_equal_app_right (ih (inter_subset_right_union hxs))
  | @all z σ δ _ ih =>
      have hz_mem : z ∈ (Pattern.all z σ).boundVars := by simp
      have hz := tdef_subst_equal_claim_notMem_freeVars_definedEq (defSym := defSym) hz_mem hxs
      rw [Pattern.boundVars_all] at hxs
      exact tdef_imp_forall_iff_of_notMem_freeVars hz (ih (inter_subset_insert hxs))
  | @ex z σ δ _ ih =>
      have hz_mem : z ∈ (Pattern.ex z σ).boundVars := by simp
      have hz := tdef_subst_equal_claim_notMem_freeVars_definedEq (defSym := defSym) hz_mem hxs
      rw [Pattern.boundVars_ex] at hxs
      exact tdef_imp_exists_iff_of_notMem_freeVars hz (ih (inter_subset_insert hxs))

/-- Substitutivity of equal patterns in `𝒯_def` (`thm-subst-equal-patterns.tex:127-136`): over
an infinite variable supply `V`, if `θ` is obtained from `χ`
by replacing one or more occurrences of `φ` with `ψ` (`hrep.isSubpattern : φ.IsSubpattern χ`) and
`(φ.freeVars ∪ ψ.freeVars) ∩ χ.boundVars ⊆ {u | u ∈ xs}`, then
`Γ ⊢ Pattern.forallList xs (φ =_def ψ) → (χ ↔ θ)`. -/
theorem tdef_subst_equal_more [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {φ ψ χ θ : Pattern Sym V} {xs : List V} (hrep : Pattern.ReplacesSome φ ψ χ θ)
    (hxs : (φ.freeVars ∪ ψ.freeVars) ∩ χ.boundVars ⊆ {u | u ∈ xs}) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.forallList xs (Pattern.definedEq defSym φ ψ)) (χ.iff θ)) := by
  induction hrep with
  | here =>
      exact tdef_syllogism (tdef_forallList_imp xs (Pattern.definedEq defSym φ ψ))
        (tdef_equal_imp_dnd φ ψ)
  | neg _ ih =>
      rw [Pattern.boundVars_neg] at hxs
      exact tdef_syllogism (ih hxs) (tdef_of_prop (prop_vpdndpsi_neg _ _))
  | imp_left _ ih =>
      rw [Pattern.boundVars_imp] at hxs
      exact tdef_syllogism (ih (inter_subset_left_union hxs))
        (tdef_of_prop (prop_vpdndpsi_to_r _ _ _))
  | imp_right _ ih =>
      rw [Pattern.boundVars_imp] at hxs
      exact tdef_syllogism (ih (inter_subset_right_union hxs))
        (tdef_of_prop (prop_vpdndpsi_to_l _ _ _))
  | imp_both _ _ ih₁ ih₂ =>
      rw [Pattern.boundVars_imp] at hxs
      exact tdef_rule2 (prop_imp_iff_trans _ _ _ _)
        (tdef_syllogism (ih₁ (inter_subset_left_union hxs))
          (tdef_of_prop (prop_vpdndpsi_to_r _ _ _)))
        (tdef_syllogism (ih₂ (inter_subset_right_union hxs))
          (tdef_of_prop (prop_vpdndpsi_to_l _ _ _)))
  | and_left _ ih =>
      rw [Pattern.boundVars_and] at hxs
      exact tdef_syllogism (ih (inter_subset_left_union hxs))
        (tdef_of_prop (prop_vpdndpsi_si_r _ _ _))
  | and_right _ ih =>
      rw [Pattern.boundVars_and] at hxs
      exact tdef_syllogism (ih (inter_subset_right_union hxs))
        (tdef_of_prop (prop_vpdndpsi_si_l _ _ _))
  | and_both _ _ ih₁ ih₂ =>
      rw [Pattern.boundVars_and] at hxs
      exact tdef_rule2 (prop_imp_iff_trans _ _ _ _)
        (tdef_syllogism (ih₁ (inter_subset_left_union hxs))
          (tdef_of_prop (prop_vpdndpsi_si_r _ _ _)))
        (tdef_syllogism (ih₂ (inter_subset_right_union hxs))
          (tdef_of_prop (prop_vpdndpsi_si_l _ _ _)))
  | or_left _ ih =>
      rw [Pattern.boundVars_or] at hxs
      exact tdef_syllogism (ih (inter_subset_left_union hxs))
        (tdef_of_prop (prop_vpdndpsi_sau_r _ _ _))
  | or_right _ ih =>
      rw [Pattern.boundVars_or] at hxs
      exact tdef_syllogism (ih (inter_subset_right_union hxs))
        (tdef_of_prop (prop_vpdndpsi_sau_l _ _ _))
  | or_both _ _ ih₁ ih₂ =>
      rw [Pattern.boundVars_or] at hxs
      exact tdef_rule2 (prop_imp_iff_trans _ _ _ _)
        (tdef_syllogism (ih₁ (inter_subset_left_union hxs))
          (tdef_of_prop (prop_vpdndpsi_sau_r _ _ _)))
        (tdef_syllogism (ih₂ (inter_subset_right_union hxs))
          (tdef_of_prop (prop_vpdndpsi_sau_l _ _ _)))
  | app_left _ ih =>
      rw [Pattern.boundVars_app] at hxs
      exact subst_equal_app_left (ih (inter_subset_left_union hxs))
  | app_right _ ih =>
      rw [Pattern.boundVars_app] at hxs
      exact subst_equal_app_right (ih (inter_subset_right_union hxs))
  | app_both _ _ ih₁ ih₂ =>
      rw [Pattern.boundVars_app] at hxs
      exact tdef_rule2 (prop_imp_iff_trans _ _ _ _)
        (subst_equal_app_left (ih₁ (inter_subset_left_union hxs)))
        (subst_equal_app_right (ih₂ (inter_subset_right_union hxs)))
  | @all z σ δ _ ih =>
      have hz_mem : z ∈ (Pattern.all z σ).boundVars := by simp
      have hz := tdef_subst_equal_claim_notMem_freeVars_definedEq (defSym := defSym) hz_mem hxs
      rw [Pattern.boundVars_all] at hxs
      exact tdef_imp_forall_iff_of_notMem_freeVars hz (ih (inter_subset_insert hxs))
  | @ex z σ δ _ ih =>
      have hz_mem : z ∈ (Pattern.ex z σ).boundVars := by simp
      have hz := tdef_subst_equal_claim_notMem_freeVars_definedEq (defSym := defSym) hz_mem hxs
      rw [Pattern.boundVars_ex] at hxs
      exact tdef_imp_exists_iff_of_notMem_freeVars hz (ih (inter_subset_insert hxs))

/-- Quantifier-free substitutivity of equal patterns in `𝒯_def`
(`thm-subst-equal-patterns.tex:159-166`, Proposition item (1)): over an infinite variable supply
`V`, if `χ` is quantifier-free and `θ` replaces one or more occurrences of `φ` in `χ` with `ψ`
(`hrep.isSubpattern : φ.IsSubpattern χ`), then `Γ ⊢ (φ =_def ψ) → (χ ↔ θ)`. -/
theorem tdef_subst_equal_of_isQuantifierFree [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {φ ψ χ θ : Pattern Sym V}
    (hrep : Pattern.ReplacesSome φ ψ χ θ) (hqf : χ.IsQuantifierFree) :
    (tdefCalculus defSym).Provable Γ (.imp (Pattern.definedEq defSym φ ψ) (χ.iff θ)) := by
  have h := tdef_subst_equal_more (defSym := defSym) (Γ := Γ) (xs := []) hrep (by
    rw [Pattern.isQuantifierFree_iff_boundVars_eq_empty.mp hqf]
    simp)
  rwa [Pattern.forallList_nil] at h

/-- Free-variable-closure substitutivity of equal patterns in `𝒯_def`
(`thm-subst-equal-patterns.tex:159-171`, Proposition item (2), repaired from `φ ↔ ψ` to
`φ =_def ψ`; see `README.md#formalization-notes` Item 3): over an infinite variable supply `V`, if
`θ` replaces one or
more occurrences of `φ` in `χ` with `ψ` (`hrep.isSubpattern : φ.IsSubpattern χ`) and
`{u | u ∈ xs} = φ.freeVars ∪ ψ.freeVars`, then `Γ ⊢ Pattern.forallList xs (φ =_def ψ) → (χ ↔ θ)`. -/
theorem tdef_subst_equal_of_freeVars_eq [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {φ ψ χ θ : Pattern Sym V} {xs : List V}
    (hrep : Pattern.ReplacesSome φ ψ χ θ)
    (hxs : {u | u ∈ xs} = φ.freeVars ∪ ψ.freeVars) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.forallList xs (Pattern.definedEq defSym φ ψ)) (χ.iff θ)) :=
  tdef_subst_equal_more hrep (hxs ▸ Set.inter_subset_left)

/-- Bound-variable-closure substitutivity of equal patterns in `𝒯_def`
(`thm-subst-equal-patterns.tex:159-176`, Proposition item (3), repaired from `φ ↔ ψ` to
`φ =_def ψ`; see `README.md#formalization-notes` Item 3): over an infinite variable supply `V`, if
`θ` replaces one or
more occurrences of `φ` in `χ` with `ψ` (`hrep.isSubpattern : φ.IsSubpattern χ`) and
`{u | u ∈ xs} = χ.boundVars`, then `Γ ⊢ Pattern.forallList xs (φ =_def ψ) → (χ ↔ θ)`. -/
theorem tdef_subst_equal_of_boundVars_eq [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {φ ψ χ θ : Pattern Sym V} {xs : List V}
    (hrep : Pattern.ReplacesSome φ ψ χ θ)
    (hxs : {u | u ∈ xs} = χ.boundVars) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.forallList xs (Pattern.definedEq defSym φ ψ)) (χ.iff θ)) :=
  tdef_subst_equal_more hrep (hxs ▸ Set.inter_subset_right)

/-! ### Subsection 2.2.8: A Deduction Theorem (`thm-deduction.tex:1-156`) -/

/-- Deduction Theorem for `𝒯_def` (`thm-deduction.tex:18-20`): over an
infinite variable supply `V`, if `ψ` has a `(Γ ∪ {φ})`-proof in `𝒯_def` with no applications of
`(gen)` on free variables of `φ` (`TdefProvableNoGenOnFree defSym Γ φ ψ`), then
`Γ ⊢ ⌊φ⌋ → ψ`. -/
theorem tdef_deduction [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {φ ψ : Pattern Sym V} (h : TdefProvableNoGenOnFree defSym Γ φ ψ) :
    (tdefCalculus defSym).Provable Γ (.imp (Pattern.totality defSym φ) ψ) := by
  rw [tdefProvableNoGenOnFree_def] at h
  induction h with
  | @hyp θ hmem =>
      rcases hmem with hθΓ | hθφ
      · exact tdef_syllogism (tdef_floor_elim φ)
          (tdef_mp (.hyp hθΓ) (tdef_of_prop (prop_vp_to_psi_to_vp θ φ)))
      · rcases Set.mem_singleton_iff.mp hθφ with rfl
        exact tdef_floor_elim θ
  | @ax θ hax =>
      rw [axioms_tdefCalculusAvoiding] at hax
      exact tdef_syllogism (tdef_floor_elim φ)
        (tdef_mp (tdef_ax hax) (tdef_of_prop (prop_vp_to_psi_to_vp θ φ)))
  | @rule r hr _ ih =>
      rw [rules_tdefCalculusAvoiding] at hr
      rcases hr with ⟨hp⟩ | ⟨x, θ, hx⟩ | ⟨ha⟩
      · cases hp with
        | modus_ponens α β =>
            exact tdef_rule2
              (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi
                (Pattern.totality defSym φ) α β)
              (ih α (by simp)) (ih (.imp α β) (by simp))
        | syllogism α β χ =>
            exact tdef_rule2
              (prop_vp_to_psi_to_chi_vp_to_chi_to_gamma_implies_vp_to_psi_to_gamma
                (Pattern.totality defSym φ) α β χ)
              (ih (.imp α β) (by simp)) (ih (.imp β χ) (by simp))
        | exportation α β χ =>
            exact tdef_rule1
              (prop_vp_to_psi_si_chi_to_gamma_iff_vp_to_psi_to_chi_to_gamma_mp
                (Pattern.totality defSym φ) α β χ)
              (ih (.imp (.and α β) χ) (by simp))
        | importation α β χ =>
            exact tdef_rule1
              (prop_vp_to_psi_si_chi_to_gamma_iff_vp_to_psi_to_chi_to_gamma_mpr
                (Pattern.totality defSym φ) α β χ)
              (ih (.imp α (.imp β χ)) (by simp))
        | expansion α β χ =>
            exact tdef_rule1
              (prop_expansion_extra_premise (Pattern.totality defSym φ) α β χ)
              (ih (.imp α β) (by simp))
      · have hx_tot : x ∉ (Pattern.totality defSym φ).freeVars := by
          simpa using hx
        exact tdef_mp (tdef_gen x (ih θ (by simp))) (tdef_forall_imp_to_imp_forall hx_tot)
      · cases ha with
        | framing_left α β χ =>
            exact tdef_floordelta_imp_app_left (ih (.imp α β) (by simp))
        | framing_right α β χ =>
            exact tdef_floordelta_imp_app_right (ih (.imp α β) (by simp))

/-- Deduction Theorem equivalence for sentences in `𝒯_def` (`thm-deduction.tex:134-139`): over an
infinite variable supply `V`, if `φ` is a sentence (`φ.IsSentence`), then `Γ ∪ {φ} ⊢ ψ` if and only
if `Γ ⊢ ⌊φ⌋ → ψ`. -/
theorem tdef_deduction_iff_of_isSentence [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} (hsent : φ.IsSentence) :
    (tdefCalculus defSym).Provable (Γ ∪ {φ}) ψ ↔
      (tdefCalculus defSym).Provable Γ (.imp (Pattern.totality defSym φ) ψ) := by
  constructor
  · intro h
    apply tdef_deduction
    rw [tdefProvableNoGenOnFree_def, Pattern.isSentence_iff.mp hsent, tdefCalculusAvoiding_empty]
    exact h
  · intro h
    have h₁ : (tdefCalculus defSym).Provable (Γ ∪ {φ}) (.imp (Pattern.totality defSym φ) ψ) :=
      h.mono Set.subset_union_left
    have hφ : (tdefCalculus defSym).Provable (Γ ∪ {φ}) φ :=
      .hyp (Set.mem_union_right Γ (Set.mem_singleton φ))
    exact tdef_mp (tdef_provable_iff_floor.mp hφ) h₁

/-! ### Subsection 2.2.9: Application Contexts
(`theorems-derived-rules-app-contexts.tex:1-227`) -/

/-- Implicational framing for application contexts in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:15-17`):
`Γ ⊢ φ → ψ` implies `Γ ⊢ C[φ] → C[ψ]`. -/
theorem tdef_appContext_imp {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : AppContext Sym V) {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp (C.fill φ) (C.fill ψ)) := by
  induction C with
  | hole =>
      rw [AppContext.fill_hole, AppContext.fill_hole]
      exact h
  | appLeft _ χ ih =>
      rw [AppContext.fill_appLeft, AppContext.fill_appLeft]
      exact tdef_framing_left χ ih
  | appRight χ _ ih =>
      rw [AppContext.fill_appRight, AppContext.fill_appRight]
      exact tdef_framing_right χ ih

/-- Equivalence framing for application contexts in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:15-20`):
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ C[φ] ↔ C[ψ]`. -/
theorem tdef_appContext_iff {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : AppContext Sym V) {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ ((C.fill φ).iff (C.fill ψ)) :=
  tdef_iff_intro (tdef_appContext_imp C (tdef_iff_mp h))
    (tdef_appContext_imp C (tdef_iff_mpr h))

/-- Definedness propagation out of an application context in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:46-50`):
`Γ ⊢ C[⌈φ⌉] → ⌈φ⌉`. -/
theorem tdef_appContext_ceil_imp_ceil {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : AppContext Sym V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (C.fill (Pattern.definedness defSym φ)) (Pattern.definedness defSym φ)) := by
  induction C with
  | hole =>
      rw [AppContext.fill_hole]
      exact tdef_of_prop (prop_vp_to_vp (Pattern.definedness defSym φ))
  | appLeft _ ψ ih =>
      rw [AppContext.fill_appLeft]
      exact tdef_syllogism (tdef_framing_left ψ ih) (tdef_ax (.prop_def_left φ ψ))
  | appRight χ _ ih =>
      rw [AppContext.fill_appRight]
      exact tdef_syllogism (tdef_framing_right χ ih) (tdef_ax (.prop_def_right φ χ))

/-- Definedness introduction from an application context in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:73-77`):
`Γ ⊢ C[φ] → ⌈φ⌉`. -/
theorem tdef_appContext_imp_ceil {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : AppContext Sym V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (C.fill φ) (Pattern.definedness defSym φ)) :=
  tdef_syllogism (tdef_appContext_imp C (tdef_ax (.imp_definedness φ)))
    (tdef_appContext_ceil_imp_ceil C φ)

/-- Strictness (`⊥`-propagation equivalence) for application contexts in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:88-90`):
`Γ ⊢ C[⊥] ↔ ⊥`. -/
theorem tdef_appContext_bot_iff {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : AppContext Sym V) :
    (tdefCalculus defSym).Provable Γ ((C.fill .bot).iff .bot) := by
  induction C with
  | hole =>
      rw [AppContext.fill_hole]
      exact tdef_of_prop (prop_sim_refl .bot)
  | appLeft _ χ ih =>
      rw [AppContext.fill_appLeft]
      exact tdef_iff_intro
        (tdef_syllogism (tdef_framing_left χ (tdef_iff_mp ih)) (tdef_propagation_bot_left χ))
        (tdef_ax (.prop (.ex_falso _)))
  | appRight χ _ ih =>
      rw [AppContext.fill_appRight]
      exact tdef_iff_intro
        (tdef_syllogism (tdef_framing_right χ (tdef_iff_mp ih)) (tdef_propagation_bot_right χ))
        (tdef_ax (.prop (.ex_falso _)))

/-- Disjunction propagation equivalence for application contexts in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:88-91`):
`Γ ⊢ C[φ ∨ ψ] ↔ C[φ] ∨ C[ψ]`. -/
theorem tdef_appContext_or_iff {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : AppContext Sym V) (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((C.fill (.or φ ψ)).iff (.or (C.fill φ) (C.fill ψ))) := by
  induction C with
  | hole =>
      rw [AppContext.fill_hole, AppContext.fill_hole, AppContext.fill_hole]
      exact tdef_of_prop (prop_sim_refl (.or φ ψ))
  | appLeft C₁ χ ih =>
      have h₅ : (tdefCalculus defSym).Provable Γ
          (.imp ((AppContext.appLeft C₁ χ).fill (.or φ ψ))
            (.or ((AppContext.appLeft C₁ χ).fill φ) ((AppContext.appLeft C₁ χ).fill ψ))) := by
        rw [AppContext.fill_appLeft, AppContext.fill_appLeft, AppContext.fill_appLeft]
        exact tdef_syllogism (tdef_framing_left χ (tdef_iff_mp ih))
          (tdef_ax (.prop_or_left (C₁.fill φ) (C₁.fill ψ) χ))
      exact tdef_iff_intro h₅ (tdef_rule2
        (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi
          ((AppContext.appLeft C₁ χ).fill φ) ((AppContext.appLeft C₁ χ).fill ψ)
          ((AppContext.appLeft C₁ χ).fill (.or φ ψ)))
        (tdef_appContext_imp (.appLeft C₁ χ) (tdef_ax (.prop (.weakening_or φ ψ))))
        (tdef_appContext_imp (.appLeft C₁ χ) (tdef_of_prop (prop_weak_sau_2 φ ψ))))
  | appRight χ C₁ ih =>
      have h₅ : (tdefCalculus defSym).Provable Γ
          (.imp ((AppContext.appRight χ C₁).fill (.or φ ψ))
            (.or ((AppContext.appRight χ C₁).fill φ) ((AppContext.appRight χ C₁).fill ψ))) := by
        rw [AppContext.fill_appRight, AppContext.fill_appRight, AppContext.fill_appRight]
        exact tdef_syllogism (tdef_framing_right χ (tdef_iff_mp ih))
          (tdef_ax (.prop_or_right (C₁.fill φ) (C₁.fill ψ) χ))
      exact tdef_iff_intro h₅ (tdef_rule2
        (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi
          ((AppContext.appRight χ C₁).fill φ) ((AppContext.appRight χ C₁).fill ψ)
          ((AppContext.appRight χ C₁).fill (.or φ ψ)))
        (tdef_appContext_imp (.appRight χ C₁) (tdef_ax (.prop (.weakening_or φ ψ))))
        (tdef_appContext_imp (.appRight χ C₁) (tdef_of_prop (prop_weak_sau_2 φ ψ))))

/-- Existential propagation equivalence for application contexts in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:88-95`): over an infinite
variable supply `V`, if `x ∉ (C.fill (.ex x φ)).freeVars`, then `Γ ⊢ C[∃ x, φ] ↔ ∃ x, C[φ]`. -/
theorem tdef_appContext_exists_iff [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : AppContext Sym V) {x : V} {φ : Pattern Sym V}
    (hx : x ∉ (C.fill (.ex x φ)).freeVars) :
    (tdefCalculus defSym).Provable Γ ((C.fill (.ex x φ)).iff (.ex x (C.fill φ))) := by
  induction C with
  | hole =>
      rw [AppContext.fill_hole, AppContext.fill_hole]
      exact tdef_of_prop (prop_sim_refl (.ex x φ))
  | appLeft C₁ χ ih =>
      have hx' : x ∉ (C₁.fill (.ex x φ)).freeVars ∪ χ.freeVars := by
        rwa [AppContext.fill_appLeft, Pattern.freeVars_app] at hx
      have hx₁ : x ∉ (C₁.fill (.ex x φ)).freeVars := fun h ↦ hx' (Or.inl h)
      have hxχ : x ∉ χ.freeVars := fun h ↦ hx' (Or.inr h)
      have h₅ : (tdefCalculus defSym).Provable Γ
          (.imp ((AppContext.appLeft C₁ χ).fill (.ex x φ))
            (.ex x ((AppContext.appLeft C₁ χ).fill φ))) := by
        rw [AppContext.fill_appLeft, AppContext.fill_appLeft]
        exact tdef_syllogism (tdef_framing_left χ (tdef_iff_mp (ih hx₁)))
          (tdef_propagation_exists_left hxχ)
      exact tdef_iff_intro h₅ (tdef_exists_quant_rule hx
        (tdef_appContext_imp (.appLeft C₁ χ) (tdef_exists_quant_x x φ)))
  | appRight χ C₁ ih =>
      have hx' : x ∉ χ.freeVars ∪ (C₁.fill (.ex x φ)).freeVars := by
        rwa [AppContext.fill_appRight, Pattern.freeVars_app] at hx
      have hxχ : x ∉ χ.freeVars := fun h ↦ hx' (Or.inl h)
      have hx₁ : x ∉ (C₁.fill (.ex x φ)).freeVars := fun h ↦ hx' (Or.inr h)
      have h₅ : (tdefCalculus defSym).Provable Γ
          (.imp ((AppContext.appRight χ C₁).fill (.ex x φ))
            (.ex x ((AppContext.appRight χ C₁).fill φ))) := by
        rw [AppContext.fill_appRight, AppContext.fill_appRight]
        exact tdef_syllogism (tdef_framing_right χ (tdef_iff_mp (ih hx₁)))
          (tdef_propagation_exists_right hxχ)
      exact tdef_iff_intro h₅ (tdef_exists_quant_rule hx
        (tdef_appContext_imp (.appRight χ C₁) (tdef_exists_quant_x x φ)))

/-- Provability equivalence for disjunction in an application context in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:193-195`):
`Γ ⊢ C[φ ∨ ψ]` if and only if `Γ ⊢ C[φ] ∨ C[ψ]`. -/
theorem tdef_appContext_or_provable_iff {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : AppContext Sym V) {φ ψ : Pattern Sym V} :
    (tdefCalculus defSym).Provable Γ (C.fill (.or φ ψ)) ↔
      (tdefCalculus defSym).Provable Γ (.or (C.fill φ) (C.fill ψ)) :=
  ⟨tdef_rule2 (prop_vpdndpsi_imp_vp_to_psi _ _) (tdef_appContext_or_iff C φ ψ),
    tdef_rule2 (prop_vpdndpsi_imp_psi_to_vp _ _) (tdef_appContext_or_iff C φ ψ)⟩

/-- Provability equivalence for existential quantification in an application context in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:193-199`): over an infinite
variable supply `V`, if `x ∉ (C.fill (.ex x φ)).freeVars`, then `Γ ⊢ C[∃ x, φ]` if and only if
`Γ ⊢ ∃ x, C[φ]`. -/
theorem tdef_appContext_exists_provable_iff [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} (C : AppContext Sym V) {x : V} {φ : Pattern Sym V}
    (hx : x ∉ (C.fill (.ex x φ)).freeVars) :
    (tdefCalculus defSym).Provable Γ (C.fill (.ex x φ)) ↔
      (tdefCalculus defSym).Provable Γ (.ex x (C.fill φ)) :=
  ⟨tdef_rule2 (prop_vpdndpsi_imp_vp_to_psi _ _) (tdef_appContext_exists_iff C hx),
    tdef_rule2 (prop_vpdndpsi_imp_psi_to_vp _ _) (tdef_appContext_exists_iff C hx)⟩

/-- Dual application-context rule in `𝒯_def`
(`theorems-derived-rules-app-contexts.tex:204-208`):
`Γ ⊢ φ` implies `Γ ⊢ ¬C[¬φ]`. -/
theorem tdef_appContext_neg_of_provable {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : AppContext Sym V) {φ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ φ) :
    (tdefCalculus defSym).Provable Γ (.neg (C.fill (.neg φ))) := by
  have h₃ := tdef_mp h (tdef_iff_mpr (tdef_of_prop (prop_negnegvp_dnd_vp φ)))
  have h₅ := tdef_mp h₃ (tdef_ax (.prop (.axiom_not_1 (.neg φ))))
  have h₆ := tdef_appContext_imp C h₅
  have h₈ := tdef_iff_mp (tdef_appContext_bot_iff (defSym := defSym) (Γ := Γ) C)
  have h₉ := tdef_syllogism h₆ h₈
  exact tdef_mp h₉ (tdef_ax (.prop (.axiom_not_2 (C.fill (.neg φ)))))

end TdefDeductionContext

end Papers.arxiv_2506_13801
