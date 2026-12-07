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

public import Papers.arxiv_2506_13801.Defs

/-!
# Soundness of Applicative Matching Logic Proof Systems and Counterexamples (`arXiv:2506.13801v3`)

Formalizes Section 2.4 (`soundness.tex:1-69`, Theorem `\label{soundness-AML-MG}`) of
Laurenţiu Leuştean and Dafina Trufaş, *"Matching logic -- a new axiomatization"*
(`arXiv:2506.13801v3`), establishing soundness of the new definedness calculus `𝒯_def`
(`tdefCalculus`) with respect to global definedness consequence `GlobalDefConsequence`, together
with soundness of `𝒢ᶜ` (`gcCalculus`), `ℋ` (`hCalculus`), and the singleton/existence extension
(`tdefSingletonCalculus`), consistency corollaries across arbitrary signatures and variable
carriers, and genuine semantic/provability counterexamples for `README.md#formalization-notes` Items
1–3.

## Main declarations

- `Papers.arxiv_2506_13801.eval_subf_of_freeFor`: capture-avoiding semantic substitution lemma
  identifying `M.eval ρ (φ.subf x y)` with `M.eval (updateVal ρ x (ρ y)) φ` under `φ.FreeFor x y`.
- `Papers.arxiv_2506_13801.valid_of_isPropGcAxiom`,
  `Papers.arxiv_2506_13801.valid_of_isPropGcRule`,
  `Papers.arxiv_2506_13801.valid_of_isAppRule`,
  `Papers.arxiv_2506_13801.valid_of_isTdefAxiom`,
  `Papers.arxiv_2506_13801.valid_of_isTdefRule`,
  `Papers.arxiv_2506_13801.valid_of_isGcAxiom`,
  `Papers.arxiv_2506_13801.valid_of_isGcRule`,
  `Papers.arxiv_2506_13801.valid_of_isHAxiom`,
  `Papers.arxiv_2506_13801.valid_of_isHRule`,
  `Papers.arxiv_2506_13801.valid_of_isTdefSingletonAxiom`: axiom validity and rule-closure lemmas
  for `𝒯_def`, `𝒢ᶜ`, `ℋ`, and `tdefSingletonCalculus` (`soundness.tex:16-69`).
- `Papers.arxiv_2506_13801.tdef_soundness`: Section 2.4 Main Soundness Theorem
  (`\label{soundness-AML-MG}`, `soundness.tex:6-69`) for `𝒯_def`.
- `Papers.arxiv_2506_13801.gc_soundness`, `Papers.arxiv_2506_13801.h_soundness`,
  `Papers.arxiv_2506_13801.tdefSingleton_soundness`: soundness of `𝒢ᶜ`, `ℋ`, and the
  `(singleton-simple)` + `(existence)` extension of `𝒯_def`.
- `Papers.arxiv_2506_13801.gcCalculus_consistent`,
  `Papers.arxiv_2506_13801.hCalculus_consistent`,
  `Papers.arxiv_2506_13801.tdefCalculus_consistent`,
  `Papers.arxiv_2506_13801.tdefSingletonCalculus_consistent`,
  `Papers.arxiv_2506_13801.nondegenerate_definedness_and_deduction_witness`: consistency (`∅ ⊬ ⊥`)
  of all four calculi and a non-degenerate two-element definedness/deduction witness.
- `Papers.arxiv_2506_13801.errata1_covariant_imp_counterexample`,
  `Papers.arxiv_2506_13801.errata2_eq_cong_or_right_counterexample`,
  `Papers.arxiv_2506_13801.errata2_eq_cong_and_right_counterexample`,
  `Papers.arxiv_2506_13801.errata3_subst_iff_counterexample`: compiling counterexamples on
  canonical carriers for `README.md#formalization-notes` Items 1–3.
-/

public section

universe u v w

namespace Papers.arxiv_2506_13801

open MatchingLogic

section SubstitutionSemantics

/-- Capture-avoiding semantic substitution lemma: whenever `φ.FreeFor x y` (`y` is free for `x` in
`φ`), evaluating `φ.subf x y` under valuation `ρ` coincides with evaluating `φ` under the updated
valuation `updateVal ρ x (ρ y)`. -/
theorem eval_subf_of_freeFor {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) (ρ : V → M.Carrier) (x y : V)
    {φ : Pattern Sym V} (hfree : φ.FreeFor x y) :
    M.eval ρ (φ.subf x y) = M.eval (updateVal ρ x (ρ y)) φ := by
  induction φ generalizing ρ with
  | var z =>
      by_cases hzx : z = x
      · subst hzx
        simp
      · simp [hzx]
  | sym _ | bot => simp
  | neg ψ ih =>
      rw [Pattern.freeFor_neg] at hfree
      simp [ih ρ hfree]
  | imp ψ₁ ψ₂ ih₁ ih₂ | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ | app ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Pattern.freeFor_imp, Pattern.freeFor_and, Pattern.freeFor_or,
        Pattern.freeFor_app] at hfree
      simp [ih₁ ρ hfree.1, ih₂ ρ hfree.2]
  | all z χ ih =>
      by_cases hx : x ∈ (Pattern.all z χ).freeVars
      · have hx' : x ∈ χ.freeVars ∧ x ≠ z := by
          simpa [Pattern.freeVars_all] using hx
        rw [Pattern.freeFor_all] at hfree
        obtain ⟨hyz, hχ⟩ := hfree hx'
        have hzx : z ≠ x := Ne.symm hx'.2
        rw [Pattern.subf_all_of_ne hzx, PatternInterpretation.eval_all,
          PatternInterpretation.eval_all]
        refine Set.iInter_congr fun a ↦ ?_
        rw [ih (updateVal ρ z a) hχ, updateVal_of_ne hyz, updateVal_comm hzx]
      · rw [Pattern.subf_eq_self_of_notMem_freeVars hx, M.eval_updateVal_of_notMem_freeVars hx]
  | ex z χ ih =>
      by_cases hx : x ∈ (Pattern.ex z χ).freeVars
      · have hx' : x ∈ χ.freeVars ∧ x ≠ z := by
          simpa [Pattern.freeVars_ex] using hx
        rw [Pattern.freeFor_ex] at hfree
        obtain ⟨hyz, hχ⟩ := hfree hx'
        have hzx : z ≠ x := Ne.symm hx'.2
        rw [Pattern.subf_ex_of_ne hzx, PatternInterpretation.eval_ex,
          PatternInterpretation.eval_ex]
        refine Set.iUnion_congr fun a ↦ ?_
        rw [ih (updateVal ρ z a) hχ, updateVal_of_ne hyz, updateVal_comm hzx]
      · rw [Pattern.subf_eq_self_of_notMem_freeVars hx, M.eval_updateVal_of_notMem_freeVars hx]

private theorem valid_imp_ex_of_freeFor {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {x y : V} {φ : Pattern Sym V}
    (hfree : φ.FreeFor x y) :
    M.Valid (.imp (φ.subf x y) (.ex x φ)) := by
  rw [M.valid_iff]
  intro ρ
  rw [M.eval_imp_eq_univ_iff, eval_subf_of_freeFor M ρ x y hfree, PatternInterpretation.eval_ex]
  exact Set.subset_iUnion (fun a ↦ M.eval (updateVal ρ x a) φ) (ρ y)

private theorem valid_all_imp_of_freeFor {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {x y : V} {φ : Pattern Sym V}
    (hfree : φ.FreeFor x y) :
    M.Valid (.imp (.all x φ) (φ.subf x y)) := by
  rw [M.valid_iff]
  intro ρ
  rw [M.eval_imp_eq_univ_iff, eval_subf_of_freeFor M ρ x y hfree, PatternInterpretation.eval_all]
  exact Set.iInter_subset (fun a ↦ M.eval (updateVal ρ x a) φ) (ρ y)

private theorem valid_all_intro_of_notMem_freeVars {Sym : Type v} {V : Type u}
    {M : PatternInterpretation.{v, w} Sym} {x : V} {φ ψ : Pattern Sym V}
    (hx : x ∉ φ.freeVars) (h : M.Valid (.imp φ ψ)) :
    M.Valid (.imp φ (.all x ψ)) := by
  rw [M.valid_iff] at h ⊢
  intro ρ
  rw [M.eval_imp_eq_univ_iff, PatternInterpretation.eval_all]
  refine Set.subset_iInter fun a ↦ ?_
  rw [← M.eval_updateVal_of_notMem_freeVars hx ρ a]
  exact (M.eval_imp_eq_univ_iff (updateVal ρ x a) φ ψ).mp (h (updateVal ρ x a))

end SubstitutionSemantics

section AxiomAndRuleSoundness

/-- Every propositional axiom or negation notation in `IsPropGcAxiom` is valid in every pattern
interpretation (`soundness.tex:21-24`). -/
theorem valid_of_isPropGcAxiom {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {φ : Pattern Sym V} (h : IsPropGcAxiom φ) :
    M.Valid φ := by
  cases h with
  | contraction_or φ => exact M.valid_or_idem φ
  | contraction_and φ =>
      rw [M.valid_iff]
      intro ρ
      ext c
      simp
  | weakening_or φ ψ => exact M.valid_or_intro_left φ ψ
  | weakening_and φ ψ => exact M.valid_and_elim_left φ ψ
  | permutation_or φ ψ => exact M.valid_or_comm φ ψ
  | permutation_and φ ψ =>
      rw [M.valid_iff]
      intro ρ
      ext c
      simp
      tauto
  | ex_falso φ => exact M.valid_bot_elim φ
  | lem φ => exact M.valid_em φ
  | axiom_not_1 φ => exact M.valid_neg_imp_bot φ
  | axiom_not_2 φ => exact M.valid_imp_bot_neg φ

/-- Validity in `M` is preserved by every propositional inference rule in `IsPropGcRule`
(`soundness.tex:57-59`). -/
theorem valid_of_isPropGcRule {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {r : DeductionRule Sym V}
    (hr : IsPropGcRule r) (hprem : ∀ p ∈ r.premises, M.Valid p) :
    M.Valid r.conclusion := by
  cases hr with
  | modus_ponens φ ψ =>
      exact (hprem (.imp φ ψ) (by simp)).mp (hprem φ (by simp))
  | syllogism φ ψ χ =>
      exact (hprem (.imp φ ψ) (by simp)).syllogism (hprem (.imp ψ χ) (by simp))
  | exportation φ ψ χ =>
      exact (hprem (.imp (.and φ ψ) χ) (by simp)).exportation
  | importation φ ψ χ =>
      exact (hprem (.imp φ (.imp ψ χ)) (by simp)).importation
  | expansion φ ψ χ =>
      exact (hprem (.imp φ ψ) (by simp)).expansion χ

/-- Validity in `M` is preserved by left and right application framing rules in `IsAppRule`
(`soundness.tex:66-68`). -/
theorem valid_of_isAppRule {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {r : DeductionRule Sym V}
    (hr : IsAppRule r) (hprem : ∀ p ∈ r.premises, M.Valid p) :
    M.Valid r.conclusion := by
  cases hr with
  | framing_left φ ψ χ =>
      exact (hprem (.imp φ ψ) (by simp)).framing_left χ
  | framing_right φ ψ χ =>
      exact (hprem (.imp φ ψ) (by simp)).framing_right χ

/-- Every axiom or notation of `𝒯_def` (`IsTdefAxiom defSym`) is valid in any pattern
interpretation `M` interpreting `defSym` as definedness (`soundness.tex:16-54`). -/
theorem valid_of_isTdefAxiom {Sym : Type v} {V : Type u} {defSym : Sym}
    {M : PatternInterpretation.{v, w} Sym} (hdef : M.InterpretsDefinedness defSym)
    {φ : Pattern Sym V} (h : IsTdefAxiom defSym φ) :
    M.Valid φ := by
  cases h with
  | prop hp => exact valid_of_isPropGcAxiom M hp
  | m1 x φ ψ => exact M.valid_all_imp_distrib x φ ψ
  | m2 x φ hx =>
      exact M.valid_imp_all_of_notMem_freeVars (Pattern.notMem_freeVars_of_notMem_vars hx)
  | m3 x y _ => exact M.valid_ex_definedEq_var hdef x y
  | axiom_exists_1 x φ => exact M.valid_ex_imp_neg_all_neg x φ
  | axiom_exists_2 x φ => exact M.valid_neg_all_neg_imp_ex x φ
  | prop_or_left φ ψ χ => exact M.valid_prop_or_left φ ψ χ
  | prop_or_right φ ψ χ => exact M.valid_prop_or_right χ φ ψ
  | prop_ex_left x φ ψ hx =>
      exact M.valid_prop_ex_left φ (Pattern.notMem_freeVars_of_notMem_vars hx)
  | prop_ex_right x φ ψ hx =>
      exact M.valid_prop_ex_right φ (Pattern.notMem_freeVars_of_notMem_vars hx)
  | prop_def_left φ ψ => exact M.valid_prop_definedness_left hdef φ ψ
  | prop_def_right φ ψ => exact M.valid_prop_definedness_right hdef φ ψ
  | definedness_var x => exact M.valid_definedness_var hdef x
  | imp_definedness φ => exact M.valid_imp_definedness hdef φ
  | definedness_bot_imp_bot => exact M.valid_definedness_bot_imp_bot defSym

/-- Validity in `M` is preserved by every deduction rule of `𝒯_def` (`IsTdefRule`,
`soundness.tex:55-68`). -/
theorem valid_of_isTdefRule {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {r : DeductionRule Sym V}
    (hr : IsTdefRule r) (hprem : ∀ p ∈ r.premises, M.Valid p) :
    M.Valid r.conclusion := by
  cases hr with
  | prop hp => exact valid_of_isPropGcRule M hp hprem
  | gen x φ => exact (hprem φ (by simp)).gen x
  | app ha => exact valid_of_isAppRule M ha hprem

/-- Every axiom of `𝒢ᶜ` (`IsGcAxiom`) is valid in every pattern interpretation. -/
theorem valid_of_isGcAxiom {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {φ : Pattern Sym V} (h : IsGcAxiom φ) :
    M.Valid φ := by
  cases h with
  | prop hp => exact valid_of_isPropGcAxiom M hp
  | ex_quantifier x y φ hfree => exact valid_imp_ex_of_freeFor M hfree
  | all_quantifier x y φ hfree => exact valid_all_imp_of_freeFor M hfree
  | prop_bot_right φ => exact M.valid_prop_bot_right φ
  | prop_bot_left φ => exact M.valid_prop_bot_left φ
  | prop_or_left φ ψ χ => exact M.valid_prop_or_left φ ψ χ
  | prop_or_right φ ψ χ => exact M.valid_prop_or_right χ φ ψ
  | prop_ex_left x φ ψ hx =>
      exact M.valid_prop_ex_left φ (Pattern.notMem_freeVars_of_notMem_vars hx)
  | prop_ex_right x φ ψ hx =>
      exact M.valid_prop_ex_right φ (Pattern.notMem_freeVars_of_notMem_vars hx)

/-- Validity in `M` is preserved by every deduction rule of `𝒢ᶜ` (`IsGcRule`). -/
theorem valid_of_isGcRule {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {r : DeductionRule Sym V}
    (hr : IsGcRule r) (hprem : ∀ p ∈ r.premises, M.Valid p) :
    M.Valid r.conclusion := by
  cases hr with
  | prop hp => exact valid_of_isPropGcRule M hp hprem
  | ex_rule x φ ψ hx => exact (hprem (.imp φ ψ) (by simp)).ex_elim hx
  | all_rule x φ ψ hx =>
      exact valid_all_intro_of_notMem_freeVars hx (hprem (.imp φ ψ) (by simp))
  | app ha => exact valid_of_isAppRule M ha hprem

/-- Every axiom or connective/quantifier notation of `ℋ` (`IsHAxiom`) is valid in every pattern
interpretation. -/
theorem valid_of_isHAxiom {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {φ : Pattern Sym V} (h : IsHAxiom φ) :
    M.Valid φ := by
  cases h with
  | axiom_1 φ ψ => exact M.valid_prop_k φ ψ
  | axiom_2 φ ψ χ => exact M.valid_prop_s φ ψ χ
  | axiom_3 φ => exact M.valid_dne φ
  | axiom_not_1 φ => exact M.valid_neg_imp_bot φ
  | axiom_not_2 φ => exact M.valid_imp_bot_neg φ
  | axiom_or_1 φ ψ =>
      rw [M.valid_iff]
      intro ρ
      ext c
      simp
      tauto
  | axiom_or_2 φ ψ =>
      rw [M.valid_iff]
      intro ρ
      ext c
      simp
      tauto
  | axiom_and_1 φ ψ =>
      rw [M.valid_iff]
      intro ρ
      ext c
      simp
      tauto
  | axiom_and_2 φ ψ =>
      rw [M.valid_iff]
      intro ρ
      ext c
      simp
      tauto
  | ex_quantifier x y φ hfree => exact valid_imp_ex_of_freeFor M hfree
  | axiom_forall_1 x φ =>
      rw [M.valid_iff]
      intro ρ
      rw [M.eval_imp_eq_univ_iff]
      intro c
      simp
  | axiom_forall_2 x φ =>
      rw [M.valid_iff]
      intro ρ
      rw [M.eval_imp_eq_univ_iff]
      intro c
      simp
  | prop_bot_right φ => exact M.valid_prop_bot_right φ
  | prop_bot_left φ => exact M.valid_prop_bot_left φ
  | prop_or_left φ ψ χ => exact M.valid_prop_or_left φ ψ χ
  | prop_or_right φ ψ χ => exact M.valid_prop_or_right χ φ ψ
  | prop_ex_star_left x φ ψ hx => exact M.valid_prop_ex_left φ hx
  | prop_ex_star_right x φ ψ hx => exact M.valid_prop_ex_right φ hx

/-- Validity in `M` is preserved by every deduction rule of `ℋ` (`IsHRule`). -/
theorem valid_of_isHRule {Sym : Type v} {V : Type u}
    (M : PatternInterpretation.{v, w} Sym) {r : DeductionRule Sym V}
    (hr : IsHRule r) (hprem : ∀ p ∈ r.premises, M.Valid p) :
    M.Valid r.conclusion := by
  cases hr with
  | modus_ponens φ ψ =>
      exact (hprem (.imp φ ψ) (by simp)).mp (hprem φ (by simp))
  | ex_rule x φ ψ hx =>
      exact (hprem (.imp φ ψ) (by simp)).ex_elim hx
  | app ha =>
      exact valid_of_isAppRule M ha hprem

/-- Every axiom of `tdefSingletonCalculus` (extending `𝒯_def` by `(singleton-simple)` and
`(existence)`, `membership-singleton.tex:5-9`) is valid in any definedness interpretation of
`defSym`. -/
theorem valid_of_isTdefSingletonAxiom {Sym : Type v} {V : Type u} {defSym : Sym}
    {M : PatternInterpretation.{v, w} Sym} (hdef : M.InterpretsDefinedness defSym)
    {φ : Pattern Sym V} (h : IsTdefSingletonAxiom defSym φ) :
    M.Valid φ := by
  cases h with
  | base hb => exact valid_of_isTdefAxiom hdef hb
  | singletons x φ =>
      rw [M.valid_iff]
      intro ρ
      have hsing := M.valid_iff.mp (M.valid_singleton_var defSym x φ) ρ
      simp only [PatternInterpretation.eval_neg, PatternInterpretation.eval_and,
        Set.compl_inter] at hsing
      simpa [Pattern.memPat_def] using hsing
  | existence x =>
      rw [M.valid_iff]
      intro ρ
      ext c
      simp

end AxiomAndRuleSoundness

section MainSoundnessAndConsistency

/-- Section 2.4, Theorem (`soundness.tex:6-69`): soundness of `𝒯_def`
with respect to global definedness consequence `GlobalDefConsequence` across all carrier universes.
If `Γ ⊢_{𝒯_def} φ`, then `Γ ⊨_def φ`. -/
theorem tdef_soundness {Sym : Type v} {V : Type u} (defSym : Sym)
    {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ φ) :
    GlobalDefConsequence.{u, v, w} defSym Γ φ := by
  rw [globalDefConsequence_def]
  intro M hdef hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax =>
      rw [axioms_tdefCalculus] at hax
      exact valid_of_isTdefAxiom hdef hax
  | rule hr _ ih =>
      rw [rules_tdefCalculus] at hr
      exact valid_of_isTdefRule M hr ih

/-- Soundness of the proof system `𝒢ᶜ` (`gcCalculus`) with respect to global semantic consequence
`GlobalConsequence` across all carrier universes. -/
theorem gc_soundness {Sym : Type v} {V : Type u}
    {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V}
    (h : gcCalculus.Provable Γ φ) :
    GlobalConsequence.{u, v, w} Γ φ := by
  rw [globalConsequence_def]
  intro M hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax =>
      rw [axioms_gcCalculus] at hax
      exact valid_of_isGcAxiom M hax
  | rule hr _ ih =>
      rw [rules_gcCalculus] at hr
      exact valid_of_isGcRule M hr ih

/-- Soundness of the Hilbert proof system `ℋ` (`hCalculus`) with respect to global semantic
consequence `GlobalConsequence` across all carrier universes. -/
theorem h_soundness {Sym : Type v} {V : Type u}
    {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V}
    (h : hCalculus.Provable Γ φ) :
    GlobalConsequence.{u, v, w} Γ φ := by
  rw [globalConsequence_def]
  intro M hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax =>
      rw [axioms_hCalculus] at hax
      exact valid_of_isHAxiom M hax
  | rule hr _ ih =>
      rw [rules_hCalculus] at hr
      exact valid_of_isHRule M hr ih

/-- Soundness of `tdefSingletonCalculus` (`𝒯_def` extended with `(singleton-simple)` and
`(existence)`, `membership-singleton.tex:5-9`) with respect to `GlobalDefConsequence`. -/
theorem tdefSingleton_soundness {Sym : Type v} {V : Type u} (defSym : Sym)
    {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V}
    (h : (tdefSingletonCalculus defSym).Provable Γ φ) :
    GlobalDefConsequence.{u, v, w} defSym Γ φ := by
  rw [globalDefConsequence_def]
  intro M hdef hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax =>
      rw [axioms_tdefSingletonCalculus] at hax
      exact valid_of_isTdefSingletonAxiom hdef hax
  | rule hr _ ih =>
      rw [rules_tdefSingletonCalculus] at hr
      exact valid_of_isTdefRule M hr ih

/-- Consistency of `𝒢ᶜ` (`gcCalculus`): `∅ ⊬_{𝒢ᶜ} ⊥` for any signature `Sym` and variable type
`V`. -/
theorem gcCalculus_consistent (Sym : Type v) (V : Type u) :
    ¬ (gcCalculus (Sym := Sym) (V := V)).Provable ∅ .bot := by
  intro h
  have hcons := gc_soundness.{u, v, 0} h
  rw [globalConsequence_def] at hcons
  exact (trivialDefinednessInterpretation Sym).not_valid_bot
    (hcons (trivialDefinednessInterpretation Sym) fun _ hmem ↦ False.elim hmem)

/-- Consistency of `ℋ` (`hCalculus`): `∅ ⊬_{ℋ} ⊥` for any signature `Sym` and variable type `V`. -/
theorem hCalculus_consistent (Sym : Type v) (V : Type u) :
    ¬ (hCalculus (Sym := Sym) (V := V)).Provable ∅ .bot := by
  intro h
  have hcons := h_soundness.{u, v, 0} h
  rw [globalConsequence_def] at hcons
  exact (trivialDefinednessInterpretation Sym).not_valid_bot
    (hcons (trivialDefinednessInterpretation Sym) fun _ hmem ↦ False.elim hmem)

/-- Consistency of `𝒯_def` (`tdefCalculus`): `∅ ⊬_{𝒯_def} ⊥` for any distinguished symbol `defSym`
and variable type `V`. -/
theorem tdefCalculus_consistent {Sym : Type v} (defSym : Sym) (V : Type u) :
    ¬ (tdefCalculus (V := V) defSym).Provable ∅ .bot :=
  fun h ↦ not_globalDefConsequence_empty_bot.{u, v, 0} defSym (tdef_soundness.{u, v, 0} defSym h)

/-- Consistency of `tdefSingletonCalculus`: `∅ ⊬ ⊥` when `𝒯_def` is extended by both
`(singleton-simple)` and `(existence)` (`membership-singleton.tex:5-9`), witnessed semantically on
the two-element definedness interpretation via `not_globalDefConsequence_empty_bot`. -/
theorem tdefSingletonCalculus_consistent {Sym : Type v} (defSym : Sym) (V : Type u) :
    ¬ (tdefSingletonCalculus (V := V) defSym).Provable ∅ .bot :=
  fun h ↦ not_globalDefConsequence_empty_bot.{u, v, 0} defSym
    (tdefSingleton_soundness.{u, v, 0} defSym h)

/-- Non-degenerate joint witness for the main soundness, definedness-interpretation, and restricted
deduction predicates: over the infinite variable supply `ℕ` and two-symbol signature `Bool`, the
two-element non-constant interpretation `boolSwapInterpretation false (fun _ ↦ {true})` has two
distinct carrier elements, interprets `false` as definedness, validates all `𝒯_def` and
`tdefSingletonCalculus` axioms, and `TdefProvableNoGenOnFree` holds non-trivially on an open
pattern `.var 0` with an application of `(gen)` on the distinct variable `1`. -/
theorem nondegenerate_definedness_and_deduction_witness :
    let M := boolSwapInterpretation false (fun _ ↦ {true})
    (∃ a b : M.Carrier, a ≠ b) ∧
      M.InterpretsDefinedness false ∧
      (∀ φ : Pattern Bool ℕ, IsTdefSingletonAxiom false φ → M.Valid φ) ∧
      TdefProvableNoGenOnFree (V := ℕ) false ∅ (.var 0) (.all 1 (.var 0)) := by
  refine ⟨⟨false, true, Bool.false_ne_true⟩,
    interpretsDefinedness_boolSwapInterpretation false (fun _ ↦ {true}), ?_, ?_⟩
  · intro φ hφ
    exact valid_of_isTdefSingletonAxiom
      (interpretsDefinedness_boolSwapInterpretation false (fun _ ↦ {true})) hφ
  · rw [tdefProvableNoGenOnFree_def]
    refine .rule (r := ⟨[.var 0], .all 1 (.var 0)⟩) ?_ ?_
    · rw [rules_tdefCalculusAvoiding]
      exact IsTdefRuleAvoiding.gen 1 (.var 0) (by simp)
    · intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact .hyp (Set.mem_union_right ∅ (Set.mem_singleton (Pattern.var 0)))

end MainSoundnessAndConsistency

section ErrataCounterexamples

private theorem tdef_provable_totality_of_provable {Sym : Type v} {V : Type u} (defSym : Sym)
    {α : Pattern Sym V} (hα : (tdefCalculus (V := V) defSym).Provable ∅ α) :
    (tdefCalculus (V := V) defSym).Provable ∅ (Pattern.totality defSym α) := by
  have hnot1 : (tdefCalculus defSym).Provable ∅ (.imp (.neg α) (.imp α .bot)) :=
    tdef_ax (.prop (.axiom_not_1 α))
  have himp : (tdefCalculus defSym).Provable ∅ (.imp (.and (.neg α) α) .bot) :=
    tdef_importation hnot1
  have hperm : (tdefCalculus defSym).Provable ∅ (.imp (.and α (.neg α)) (.and (.neg α) α)) :=
    tdef_ax (.prop (.permutation_and α (.neg α)))
  have hand : (tdefCalculus defSym).Provable ∅ (.imp (.and α (.neg α)) .bot) :=
    tdef_syllogism hperm himp
  have hexp : (tdefCalculus defSym).Provable ∅ (.imp α (.imp (.neg α) .bot)) :=
    tdef_exportation hand
  have hneg_bot : (tdefCalculus defSym).Provable ∅ (.imp (.neg α) .bot) :=
    tdef_mp hα hexp
  have hframe :
      (tdefCalculus defSym).Provable ∅
        (.imp (Pattern.definedness defSym (.neg α)) (Pattern.definedness defSym .bot)) := by
    rw [Pattern.definedness_def, Pattern.definedness_def]
    exact tdef_framing_right (.sym defSym) hneg_bot
  have hceil_bot :
      (tdefCalculus (V := V) defSym).Provable ∅ (.imp (Pattern.definedness defSym .bot) .bot) :=
    tdef_ax .definedness_bot_imp_bot
  have hdef_bot :
      (tdefCalculus defSym).Provable ∅ (.imp (Pattern.definedness defSym (.neg α)) .bot) :=
    tdef_syllogism hframe hceil_bot
  rw [Pattern.totality_def]
  exact tdef_mp hdef_bot (tdef_ax (.prop (.axiom_not_2 (Pattern.definedness defSym (.neg α)))))

private theorem tdef_provable_definedEq_bot_bot {Sym : Type v} {V : Type u} (defSym : Sym) :
    (tdefCalculus (V := V) defSym).Provable ∅ (Pattern.definedEq defSym .bot .bot) := by
  have hbot : (tdefCalculus (V := V) defSym).Provable ∅ (.imp .bot .bot) :=
    tdef_ax (.prop (.ex_falso .bot))
  have hiff : (tdefCalculus (V := V) defSym).Provable ∅ (Pattern.iff .bot .bot) := by
    rw [Pattern.iff_def]
    exact tdef_mp hbot (tdef_ax (.prop (.contraction_and (.imp .bot .bot))))
  rw [Pattern.definedEq_def]
  exact tdef_provable_totality_of_provable defSym hiff

/-- Genuine counterexample to the literal covariant-antecedent statement of
`\label{psi-to-vp-chi-to-gamma-vp-to-chi-to-psi-to-gamma}` (`appML-theorems-derived-rules.tex:634`,
`README.md#formalization-notes` Item 1): for `φ = ⊥`, `ψ = ¬ ⊥`, `χ = ⊥`, `γ = ⊥` in
`Pattern Unit ℕ`, both
`∅ ⊢_{𝒢ᶜ} φ → ψ` and `∅ ⊢_{𝒢ᶜ} χ → γ` hold, while `∅ ⊬_{𝒢ᶜ} (φ → χ) → (ψ → γ)`. -/
theorem errata1_covariant_imp_counterexample :
    (gcCalculus (Sym := Unit) (V := ℕ)).Provable ∅ (.imp .bot (.neg .bot)) ∧
      (gcCalculus (Sym := Unit) (V := ℕ)).Provable ∅ (.imp .bot .bot) ∧
      ¬ (gcCalculus (Sym := Unit) (V := ℕ)).Provable ∅
          (.imp (.imp .bot .bot) (.imp (.neg .bot) .bot)) := by
  refine ⟨gc_ax (.prop (.ex_falso (.neg .bot))), gc_ax (.prop (.ex_falso .bot)), ?_⟩
  intro hprov
  let M := trivialDefinednessInterpretation Unit
  let ρ : ℕ → M.Carrier := fun _ ↦ false
  have hcons := gc_soundness.{0, 0, 0} hprov
  rw [globalConsequence_def] at hcons
  have hval := M.valid_iff.mp (hcons M fun _ hmem ↦ False.elim hmem) ρ
  have hmem : false ∈ M.eval ρ (.imp (.imp .bot .bot) (.imp (.neg .bot) .bot)) := by
    rw [hval]
    trivial
  simp at hmem

/-- Genuine counterexample to the literal premise `Γ ⊢ ψ =_def ψ` of `\label{lemma-eq-cong-or-2}`
(`theorems-derived-rules-equal.tex:53`, `README.md#formalization-notes` Item 2): for `φ = ¬ ⊥`,
`ψ = ⊥`, `χ = ⊥` in
`Pattern Unit ℕ`, `∅ ⊢_{𝒯_def} ψ =_def ψ` holds, while
`∅ ⊬_{𝒯_def} (χ ∨ φ) =_def (χ ∨ ψ)`. -/
theorem errata2_eq_cong_or_right_counterexample :
    (tdefCalculus (V := ℕ) ()).Provable ∅ (Pattern.definedEq () .bot .bot) ∧
      ¬ (tdefCalculus (V := ℕ) ()).Provable ∅
          (Pattern.definedEq () (.or .bot (.neg .bot)) (.or .bot .bot)) := by
  refine ⟨tdef_provable_definedEq_bot_bot (), ?_⟩
  intro hprov
  let M := trivialDefinednessInterpretation Unit
  let ρ : ℕ → M.Carrier := fun _ ↦ false
  have hdef : M.InterpretsDefinedness () :=
    interpretsDefinedness_trivialDefinednessInterpretation Unit ()
  have hcons := tdef_soundness.{0, 0, 0} () hprov
  rw [globalDefConsequence_def] at hcons
  have hval := M.valid_iff.mp (hcons M hdef fun _ hmem ↦ False.elim hmem) ρ
  have heq := (M.eval_definedEq_eq_univ_iff hdef ρ _ _).mp hval
  have hmem : false ∈ M.eval ρ (.or .bot .bot) := by
    rw [← heq]
    simp
  simp at hmem

/-- Genuine counterexample to the literal premise `Γ ⊢ ψ =_def ψ` of `\label{lemma-eq-cong-and-2}`
(`theorems-derived-rules-equal.tex:57`, `README.md#formalization-notes` Item 2): for `φ = ¬ ⊥`,
`ψ = ⊥`, `χ = ¬ ⊥` in
`Pattern Unit ℕ`, `∅ ⊢_{𝒯_def} ψ =_def ψ` holds, while
`∅ ⊬_{𝒯_def} (χ ∧ φ) =_def (χ ∧ ψ)`. -/
theorem errata2_eq_cong_and_right_counterexample :
    (tdefCalculus (V := ℕ) ()).Provable ∅ (Pattern.definedEq () .bot .bot) ∧
      ¬ (tdefCalculus (V := ℕ) ()).Provable ∅
          (Pattern.definedEq () (.and (.neg .bot) (.neg .bot)) (.and (.neg .bot) .bot)) := by
  refine ⟨tdef_provable_definedEq_bot_bot (), ?_⟩
  intro hprov
  let M := trivialDefinednessInterpretation Unit
  let ρ : ℕ → M.Carrier := fun _ ↦ false
  have hdef : M.InterpretsDefinedness () :=
    interpretsDefinedness_trivialDefinednessInterpretation Unit ()
  have hcons := tdef_soundness.{0, 0, 0} () hprov
  rw [globalDefConsequence_def] at hcons
  have hval := M.valid_iff.mp (hcons M hdef fun _ hmem ↦ False.elim hmem) ρ
  have heq := (M.eval_definedEq_eq_univ_iff hdef ρ _ _).mp hval
  have hmem : false ∈ M.eval ρ (.and (.neg .bot) .bot) := by
    rw [← heq]
    simp
  simp at hmem

/-- Genuine counterexample to the literal `↔`-premise statements of items (2) and (3) of the
closing Proposition in `thm-subst-equal-patterns.tex:170,175` (`README.md#formalization-notes` Item
3): over
`Sym = Bool` with `defSym = false` and `V = ℕ`, taking `φ = .sym true`, `ψ = ⊥`,
`χ = (.sym true) · (.sym true)`, `θ = (.sym true) · ⊥`, and `xs = []`, `φ` is a subpattern of `χ`,
`θ` replaces one occurrence of `φ` in `χ` with `ψ`, `{z | z ∈ xs}` equals both
`φ.freeVars ∪ ψ.freeVars` and `χ.boundVars`, yet
`∅ ⊬_{𝒯_def} (∀ xs, (φ ↔ ψ)) → (χ ↔ θ)`. -/
theorem errata3_subst_iff_counterexample :
    Pattern.IsSubpattern (.sym true : Pattern Bool ℕ) (.app (.sym true) (.sym true)) ∧
      Pattern.ReplacesSome (.sym true : Pattern Bool ℕ) .bot
        (.app (.sym true) (.sym true)) (.app (.sym true) .bot) ∧
      {z : ℕ | z ∈ ([] : List ℕ)} =
        (.sym true : Pattern Bool ℕ).freeVars ∪ (.bot : Pattern Bool ℕ).freeVars ∧
      {z : ℕ | z ∈ ([] : List ℕ)} =
        (Pattern.app (.sym true : Pattern Bool ℕ) (.sym true)).boundVars ∧
      ¬ (tdefCalculus (V := ℕ) false).Provable ∅
          (.imp (Pattern.forallList ([] : List ℕ) (Pattern.iff (.sym true) .bot))
            (Pattern.iff (.app (.sym true) (.sym true)) (.app (.sym true) .bot))) := by
  refine ⟨.app_right .refl, .app_right .here, by simp, by simp, ?_⟩
  intro hprov
  let M := boolSwapInterpretation false (fun _ ↦ {true})
  have hdef : M.InterpretsDefinedness false :=
    interpretsDefinedness_boolSwapInterpretation false (fun _ ↦ {true})
  let ρ : ℕ → M.Carrier := fun _ ↦ false
  have hcons := tdef_soundness.{0, 0, 0} false hprov
  rw [globalDefConsequence_def] at hcons
  have hval := M.valid_iff.mp (hcons M hdef fun _ hmem ↦ False.elim hmem) ρ
  rw [Pattern.forallList_nil, M.eval_imp_eq_univ_iff] at hval
  have hsym : M.eval ρ (.sym true) = ({true} : Set Bool) := by
    rw [PatternInterpretation.eval_sym]
    exact boolSwapInterpretation_interp_of_ne (by decide) (fun _ ↦ {true})
  have hante : false ∈ M.eval ρ (Pattern.iff (.sym true) .bot) := by
    simp [Pattern.iff_def, hsym]
  have hcons' := hval hante
  have happ₁ : M.eval ρ (.app (.sym true) (.sym true)) = ({false} : Set Bool) := by
    rw [PatternInterpretation.eval_app, hsym, PatternInterpretation.setApp_singleton_singleton]
    exact boolSwapInterpretation_app_true_true false (fun _ ↦ {true})
  have happ₂ : M.eval ρ (.app (.sym true) .bot) = ∅ := by
    simp
  simp [Pattern.iff_def, happ₁, happ₂] at hcons'

end ErrataCounterexamples

end Papers.arxiv_2506_13801
