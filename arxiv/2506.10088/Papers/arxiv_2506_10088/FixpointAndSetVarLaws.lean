module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurenţiu Leuştean, "Notes on applicative
   matching logic", arXiv:2506.10088 (v3), https://arxiv.org/abs/2506.10088. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2506_10088.Language
public import Papers.arxiv_2506_10088.Positivity
public import Papers.arxiv_2506_10088.Substitution
public import Papers.arxiv_2506_10088.SubstitutionFree
public import Papers.arxiv_2506_10088.ContextsAndDerived
public import Papers.arxiv_2506_10088.Semantics
public import Papers.arxiv_2506_10088.Consequence
public import Papers.arxiv_2506_10088.SemanticSubstitutions

import Mathlib.Data.Set.Lattice.Bounded
import Papers.arxiv_2506_10088.SetTheoryAndFixpoints

/-!
# AML Set-Variable Substitution and Fixpoint Laws

This module formalizes the semantic consequence and validity laws for set-variable substitution
and least fixpoints (`\mu`) in applicative matching logic (AML), from the examples subsection of
Laurenţiu Leuştean, *Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard
Lean axioms.

## Main declarations

- Set-variable substitution laws (`AML-semantics-examples-set-variables.tex`):
  `models_subfS_of_models`, `valid_subfS_of_valid`, `globalConseq_subfS`,
  `globalConseqSet_subfS`, `globalConseq_freeSubS`, `globalConseqSet_freeSubS`.
- Fixpoint and Knaster–Tarski laws (`AML-semantics-examples-mu-nu.tex`):
  `strongEquiv_pre_fixpoint`, `valid_pre_fixpoint_iff`, `valid_pre_fixpoint_imp`,
  `valid_imp_pre_fixpoint`, `localConseq_knaster_tarski`, `localConseqSet_knaster_tarski`,
  `globalConseq_knaster_tarski`, `globalConseqSet_knaster_tarski`.
- Non-vacuity and sharpness counterexamples (`not_localConseq_subfS`, `not_localConseq_freeSubS`,
  `not_globalConseq_subfS_capture`, `valid_pre_fixpoint_nontrivial_example`,
  `not_valid_pre_fixpoint_of_not_isPositiveIn`, `not_strongConseq_knaster_tarski`).

## Source correspondence

- `AML-semantics-examples-set-variables.tex`:
  `\label{set-variable-substitution-prop-1}`, `\label{set-variable-substitution-free-2}`.
- `AML-semantics-examples-mu-nu.tex`:
  `\label{pre-fixpoint-dnd}`,
  `\label{Knaster-Tarski-rule-gsc-prop-2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

section SetVariableSubstitutionLaws

variable {Sig : Type u}

/-- If `X` is free for `ψ` in `φ`, then set-variable substitution `subfS X ψ φ` preserves
structure satisfaction (`Models`). -/
theorem models_subfS_of_models {A : AMLStructure.{u, v} Sig} {X : SVar} {ψ φ : Pattern Sig}
    (hfree : IsFreeForS X ψ φ) (h : Models A φ) : Models A (subfS X ψ φ) := by
  rw [models_def] at h ⊢
  intro e
  rw [satisfies_def, evalp_subfS hfree e]
  exact (satisfies_def _ _ _).mp (h (e.updateS X (evalp A e ψ)))

/-- If `X` is free for `ψ` in `φ`, then set-variable substitution `subfS X ψ φ` preserves
validity. -/
theorem valid_subfS_of_valid {X : SVar} {ψ φ : Pattern Sig} (hfree : IsFreeForS X ψ φ)
    (h : Valid.{u, v} φ) : Valid.{u, v} (subfS X ψ φ) := by
  rw [valid_def] at h ⊢
  exact fun A => models_subfS_of_models hfree (h A)

/-- Proposition `\ref{set-variable-substitution-prop-1}`: if `X` is free for `ψ` in `φ`,
then `φ ⊨_g Subf^X_ψ φ`. -/
theorem globalConseq_subfS {X : SVar} {ψ φ : Pattern Sig} (hfree : IsFreeForS X ψ φ) :
    GlobalConseq.{u, v} φ (subfS X ψ φ) :=
  (globalConseq_def φ (subfS X ψ φ)).mpr fun _ hA => models_subfS_of_models hfree hA

/-- Proposition `\ref{set-variable-substitution-prop-2}`: if `X` is free for `ψ` in `φ` and
`Γ ⊨_g φ`, then `Γ ⊨_g Subf^X_ψ φ`. -/
theorem globalConseqSet_subfS {Γ : Set (Pattern Sig)} {X : SVar} {ψ φ : Pattern Sig}
    (hfree : IsFreeForS X ψ φ) (hΓ : GlobalConseqSet.{u, v} Γ φ) :
    GlobalConseqSet.{u, v} Γ (subfS X ψ φ) :=
  (lem_gsc_gleq_Gamma Γ φ (subfS X ψ φ)).1 (globalConseq_subfS hfree) hΓ

/-- Proposition `\ref{set-variable-substitution-free-1}`: for all patterns `φ, ψ` and set
variable `X`, `φ ⊨_g FSub^X_ψ φ`. -/
theorem globalConseq_freeSubS (X : SVar) (ψ φ : Pattern Sig) :
    GlobalConseq.{u, v} φ (freeSubS X ψ φ) := by
  by_cases hfree : IsFreeForS X ψ φ
  · rw [freeSubS_of_isFreeForS hfree]
    exact globalConseq_subfS hfree
  · rw [globalConseq_def]
    intro A hA
    rw [freeSubS_of_not_isFreeForS hfree]
    have hθ : Models A (renameBoundVars φ ψ) := (models_iff_renameBoundVars A φ ψ).mp hA
    exact (globalConseq_def _ _).mp (globalConseq_subfS (isFreeForS_renameVars X ψ φ)) A hθ

/-- Proposition `\ref{set-variable-substitution-free-2}`: for all patterns `φ, ψ`,
`Γ ⊨_g φ` implies `Γ ⊨_g FSub^X_ψ φ`. -/
theorem globalConseqSet_freeSubS {Γ : Set (Pattern Sig)} {X : SVar} {ψ φ : Pattern Sig}
    (hΓ : GlobalConseqSet.{u, v} Γ φ) :
    GlobalConseqSet.{u, v} Γ (freeSubS X ψ φ) :=
  (lem_gsc_gleq_Gamma Γ φ (freeSubS X ψ φ)).1 (globalConseq_freeSubS X ψ φ) hΓ

end SetVariableSubstitutionLaws

section FixpointAndKnasterTarskiLaws

variable {Sig : Type u}

/-- Strong logical equivalence form of `\eqref{pre-fixpoint-dnd}`: if `φ` is positive in `X`
and `X` is free for `μ X. φ` in `φ`, then `Subf^X_{μ X. φ} φ ≡_s μ X. φ`. -/
theorem strongEquiv_pre_fixpoint {φ : Pattern Sig} {X : SVar} (hpos : IsPositiveIn φ X)
    (hfree : IsFreeForS X (Pattern.mu X φ) φ) :
    StrongEquiv.{u, v} (subfS X (Pattern.mu X φ) φ) (Pattern.mu X φ) :=
  (strongEquiv_def _ _).mpr fun A e =>
    (evalp_subfS hfree e).trans (fKntar_mu_fixpoint A e hpos)

/-- Equation `\eqref{pre-fixpoint-dnd}`: if `φ` is positive in `X` and `X` is free for
`μ X. φ` in `φ`, then `⊨ Subf^X_{μ X. φ} φ ↔ μ X. φ`. -/
theorem valid_pre_fixpoint_iff {φ : Pattern Sig} {X : SVar} (hpos : IsPositiveIn φ X)
    (hfree : IsFreeForS X (Pattern.mu X φ) φ) :
    Valid.{u, v} (patIff (subfS X (Pattern.mu X φ) φ) (Pattern.mu X φ)) :=
  (strongEquiv_iff_valid_iff _ _).mp (strongEquiv_pre_fixpoint hpos hfree)

/-- Pre-fixpoint implication direction of `\eqref{pre-fixpoint-dnd}`: if `φ` is positive in `X`
and `X` is free for `μ X. φ` in `φ`, then `⊨ Subf^X_{μ X. φ} φ → μ X. φ`. -/
theorem valid_pre_fixpoint_imp {φ : Pattern Sig} {X : SVar} (hpos : IsPositiveIn φ X)
    (hfree : IsFreeForS X (Pattern.mu X φ) φ) :
    Valid.{u, v} (Pattern.imp (subfS X (Pattern.mu X φ) φ) (Pattern.mu X φ)) :=
  ((valid_patIff_iff _ _).mp (valid_pre_fixpoint_iff hpos hfree)).1

/-- Unfolding implication direction of `\eqref{pre-fixpoint-dnd}`: if `φ` is positive in `X`
and `X` is free for `μ X. φ` in `φ`, then `⊨ μ X. φ → Subf^X_{μ X. φ} φ`. -/
theorem valid_imp_pre_fixpoint {φ : Pattern Sig} {X : SVar} (hpos : IsPositiveIn φ X)
    (hfree : IsFreeForS X (Pattern.mu X φ) φ) :
    Valid.{u, v} (Pattern.imp (Pattern.mu X φ) (subfS X (Pattern.mu X φ) φ)) :=
  ((valid_patIff_iff _ _).mp (valid_pre_fixpoint_iff hpos hfree)).2

/-- Proposition `\ref{Knaster-Tarski-rule-lsc-prop-1}`: if `X` is free for `ψ` in `φ`, then
`Subf^X_ψ φ → ψ ⊨_l μ X. φ → ψ`. -/
theorem localConseq_knaster_tarski {X : SVar} {ψ φ : Pattern Sig} (hfree : IsFreeForS X ψ φ) :
    LocalConseq.{u, v} (Pattern.imp (subfS X ψ φ) ψ) (Pattern.imp (Pattern.mu X φ) ψ) := by
  rw [localConseq_def]
  intro A e hsat
  rw [satisfies_imp_iff] at hsat ⊢
  rw [evalp_subfS hfree e] at hsat
  rw [evalp_mu_eq_iInter]
  exact Set.biInter_subset_of_mem hsat

/-- Proposition `\ref{Knaster-Tarski-rule-lsc-prop-2}`: if `X` is free for `ψ` in `φ` and
`Γ ⊨_l Subf^X_ψ φ → ψ`, then `Γ ⊨_l μ X. φ → ψ`. -/
theorem localConseqSet_knaster_tarski {Γ : Set (Pattern Sig)} {X : SVar} {ψ φ : Pattern Sig}
    (hfree : IsFreeForS X ψ φ)
    (hΓ : LocalConseqSet.{u, v} Γ (Pattern.imp (subfS X ψ φ) ψ)) :
    LocalConseqSet.{u, v} Γ (Pattern.imp (Pattern.mu X φ) ψ) :=
  (lem_lsc_lleq_Gamma Γ (Pattern.imp (subfS X ψ φ) ψ) (Pattern.imp (Pattern.mu X φ) ψ)).1
    (localConseq_knaster_tarski hfree) hΓ

/-- Proposition `\ref{Knaster-Tarski-rule-gsc-prop-1}`: if `X` is free for `ψ` in `φ`, then
`Subf^X_ψ φ → ψ ⊨_g μ X. φ → ψ`. -/
theorem globalConseq_knaster_tarski {X : SVar} {ψ φ : Pattern Sig} (hfree : IsFreeForS X ψ φ) :
    GlobalConseq.{u, v} (Pattern.imp (subfS X ψ φ) ψ) (Pattern.imp (Pattern.mu X φ) ψ) :=
  localConseq_imp_globalConseq (localConseq_knaster_tarski hfree)

/-- Proposition `\ref{Knaster-Tarski-rule-gsc-prop-2}`: if `X` is free for `ψ` in `φ` and
`Γ ⊨_g Subf^X_ψ φ → ψ`, then `Γ ⊨_g μ X. φ → ψ`. -/
theorem globalConseqSet_knaster_tarski {Γ : Set (Pattern Sig)} {X : SVar} {ψ φ : Pattern Sig}
    (hfree : IsFreeForS X ψ φ)
    (hΓ : GlobalConseqSet.{u, v} Γ (Pattern.imp (subfS X ψ φ) ψ)) :
    GlobalConseqSet.{u, v} Γ (Pattern.imp (Pattern.mu X φ) ψ) :=
  (lem_gsc_gleq_Gamma Γ (Pattern.imp (subfS X ψ φ) ψ) (Pattern.imp (Pattern.mu X φ) ψ)).1
    (globalConseq_knaster_tarski hfree) hΓ

end FixpointAndKnasterTarskiLaws

section SharpnessAndNonVacuity

variable {Sig : Type u}

/-- Sharpness of `globalConseq_subfS`: set-variable substitution does not preserve local
satisfaction (`X_0 ⊭_l Subf^{X_0}_⊥ X_0`), even when `X_0` is free for `⊥`. -/
theorem not_localConseq_subfS :
    ¬ LocalConseq.{u, v} (Pattern.svar 0 : Pattern Sig) (subfS 0 patBot (Pattern.svar 0)) := by
  intro h
  obtain ⟨a, _, _⟩ := boolStructure_nontrivial.{u, v} Sig
  let A : AMLStructure.{u, v} Sig := boolStructure.{u, v} Sig
  let e : Valuation A := ⟨fun _ => a, fun _ => Set.univ⟩
  have hsat : Satisfies A e (Pattern.svar 0) := (satisfies_svar_iff 0).mpr rfl
  have hbot : Satisfies A e patBot := by
    simpa [subfS_svar_self] using (localConseq_def _ _).mp h A e hsat
  exact not_satisfies_patBot hbot

/-- Sharpness of `globalConseq_freeSubS`: free set-variable substitution does not preserve local
satisfaction (`X_0 ⊭_l FSub^{X_0}_⊥ X_0`). -/
theorem not_localConseq_freeSubS :
    ¬ LocalConseq.{u, v} (Pattern.svar 0 : Pattern Sig)
      (freeSubS 0 patBot (Pattern.svar 0)) := by
  rw [freeSubS_of_isFreeForS (by simp)]
  exact not_localConseq_subfS

/-- Sharpness of the `IsFreeForS` condition: for `φ := (∃ x_0. X_0) → X_0` and `ψ := x_0`,
`X_0` is not free for `x_0` in `φ` and `φ ⊭_g Subf^{X_0}_{x_0} φ` due to variable capture,
whereas capture-avoiding `φ ⊨_g FSub^{X_0}_{x_0} φ` still holds. -/
theorem not_globalConseq_subfS_capture :
    let φ : Pattern Sig := Pattern.imp (Pattern.ex 0 (Pattern.svar 0)) (Pattern.svar 0)
    let ψ : Pattern Sig := Pattern.evar 0
    ¬ IsFreeForS 0 ψ φ ∧
      ¬ GlobalConseq.{u, v} φ (subfS 0 ψ φ) ∧
      GlobalConseq.{u, v} φ (freeSubS 0 ψ φ) := by
  intro φ ψ
  refine ⟨?_, ?_, globalConseq_freeSubS 0 ψ φ⟩
  · simp [φ, ψ]
  · intro h
    let A : AMLStructure.{u, v} Sig := boolStructure.{u, v} Sig
    have hmodφ : Models A φ := (models_def A φ).mpr fun e => by
      rw [satisfies_imp_iff, evalp_ex, evalp_svar]
      rintro a ha; obtain ⟨_, ha'⟩ := Set.mem_iUnion.mp ha; simpa [evalp_svar] using ha'
    obtain ⟨e⟩ := Valuation.nonempty A
    have hsat := (models_def A _).mp ((globalConseq_def _ _).mp h A hmodφ) e
    rw [show subfS 0 ψ φ = Pattern.imp (Pattern.ex 0 (Pattern.evar 0)) (Pattern.evar 0) by
      simp [φ, ψ], satisfies_imp_iff, evalp_ex, evalp_evar] at hsat
    have huniv : (⋃ a : A.Carrier, evalp A (e.updateE 0 a) (Pattern.evar 0)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun a => Set.mem_iUnion.mpr ⟨a, by simp⟩
    rw [huniv] at hsat
    exact boolStructure_not_subsingleton.{u, v} Sig ⟨fun a b =>
      (Set.mem_singleton_iff.mp (hsat (Set.mem_univ a))).trans
        (Set.mem_singleton_iff.mp (hsat (Set.mem_univ b))).symm⟩

/-- Non-vacuity witness for `\eqref{pre-fixpoint-dnd}`: on `φ := x_0 ∨ X_0`, positivity and
substitutability hold jointly, `valid_pre_fixpoint_iff` applies, and the least fixpoint evaluates
on `boolStructure` to a nonempty proper subset. -/
theorem valid_pre_fixpoint_nontrivial_example :
    let φ : Pattern Sig := patOr (Pattern.evar 0) (Pattern.svar 0)
    IsPositiveIn φ 0 ∧
      IsFreeForS 0 (Pattern.mu 0 φ) φ ∧
      Valid.{u, v} (patIff (subfS 0 (Pattern.mu 0 φ) φ) (Pattern.mu 0 φ)) ∧
      ∃ (A : AMLStructure.{u, v} Sig) (e : Valuation A),
        evalp A e (Pattern.mu 0 φ) ≠ ∅ ∧ evalp A e (Pattern.mu 0 φ) ≠ Set.univ := by
  intro φ
  have hpos : IsPositiveIn φ 0 := by simp [φ, patOr_def, patNeg_def, patBot_def]
  have hfree : IsFreeForS 0 (Pattern.mu 0 φ) φ := by simp [φ, patOr_def, patNeg_def, patBot_def]
  obtain ⟨a, b, hne⟩ := boolStructure_nontrivial.{u, v} Sig
  let A : AMLStructure.{u, v} Sig := boolStructure.{u, v} Sig
  let e : Valuation A := ⟨fun _ => a, fun _ => ∅⟩
  refine ⟨hpos, hfree, valid_pre_fixpoint_iff hpos hfree, A, e, ?_, ?_⟩
  · intro heq
    have hfp := fKntar_mu_fixpoint A e hpos; rw [heq] at hfp
    have hmem : a ∈ (∅ : Set A.Carrier) := by rw [← hfp]; simp [φ, e]
    exact hmem
  · intro heq
    have hsub : evalp A e (Pattern.mu 0 φ) ⊆ ({a} : Set A.Carrier) := by
      rw [evalp_mu_eq_iInter]; exact Set.biInter_subset_of_mem (by simp [φ, e])
    rw [heq] at hsub
    exact hne (Set.mem_singleton_iff.mp (hsub (Set.mem_univ b))).symm

/-- Sharpness of `IsPositiveIn φ X` in `\eqref{pre-fixpoint-dnd}` and `valid_pre_fixpoint_imp`:
for `φ := ¬ (⊤ · X_1)`, `X_1` is free for `μ X_1. φ` in `φ` (`IsFreeForS` holds), `φ` is not
positive in `X_1`, and both `Subf^{X_1}_{μ X_1. φ} φ → μ X_1. φ` and the biconditional fail to
be valid. -/
theorem not_valid_pre_fixpoint_of_not_isPositiveIn :
    let φ : Pattern Sig := patNeg (Pattern.appl patTop (Pattern.svar 1))
    ¬ IsPositiveIn φ 1 ∧
      IsFreeForS 1 (Pattern.mu 1 φ) φ ∧
      ¬ Valid.{u, v} (Pattern.imp (subfS 1 (Pattern.mu 1 φ) φ) (Pattern.mu 1 φ)) ∧
      ¬ Valid.{u, v} (patIff (subfS 1 (Pattern.mu 1 φ) φ) (Pattern.mu 1 φ)) := by
  intro φ
  have hnotpos : ¬ IsPositiveIn φ 1 := by
    rw [show φ = patNeg (Pattern.appl patTop (Pattern.svar 1)) from rfl, patNeg_def, patBot_def]
    simp
  have hfree : IsFreeForS 1 (Pattern.mu 1 φ) φ :=
    isFreeForS_of_freeVars_subset_singleton (by simp [φ]) (by simp [φ])
  have hnotimp : ¬ Valid.{u, v} (Pattern.imp (subfS 1 (Pattern.mu 1 φ) φ) (Pattern.mu 1 φ)) := by
    intro hv
    let A : AMLStructure.{u, v} Sig :=
      ⟨ULift.{v} Bool, ⟨⟨false⟩⟩, fun _ c => {⟨!c.down⟩}, fun _ => Set.univ⟩
    obtain ⟨e⟩ := Valuation.nonempty A
    have hsat := (satisfies_imp_iff _ _).mp ((models_def A _).mp ((valid_def _).mp hv A) e)
    rw [evalp_subfS hfree e] at hsat
    have hmu : evalp A e (Pattern.mu 1 φ) = ∅ := by
      rw [evalp_mu_eq_iInter]; ext ⟨b⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall]
      refine ⟨{⟨!b⟩}, fun ⟨bx⟩ hx => ?_, fun h => by
        cases b <;> exact absurd (congrArg ULift.down h) (by decide)⟩
      simp only [φ, evalp_patNeg, evalp_appl, evalp_patTop, evalp_svar,
        Valuation.updateS_svarVal_self, AMLStructure.extApp_def, mem_appSet_iff, Set.mem_univ,
        Set.mem_singleton_iff, true_and, Set.mem_compl_iff, not_exists, not_and] at hx
      by_cases hbx : bx = b
      · subst hbx; exfalso; exact hx ⟨false⟩ ⟨!bx⟩ rfl (by simp [A])
      · cases b <;> cases bx <;> simp at hbx ⊢
    rw [hmu, show evalp A (e.updateS 1 ∅) φ = Set.univ by
      simp [φ, AMLStructure.extApp_empty_right]] at hsat
    exact hsat (Set.mem_univ (⟨false⟩ : ULift.{v} Bool))
  exact ⟨hnotpos, hfree, hnotimp, fun hviff => hnotimp ((valid_patIff_iff _ _).mp hviff).1⟩

/-- Sharpness of `localConseq_knaster_tarski`: the Knaster–Tarski rule holds for local
consequence `⊨_l`, but does not strengthen to strong consequence `⊨_s`. -/
theorem not_strongConseq_knaster_tarski :
    let φ : Pattern Sig := patOr (Pattern.evar 0) (Pattern.appl (Pattern.evar 0) (Pattern.svar 0))
    let ψ : Pattern Sig := Pattern.svar 1
    IsFreeForS 0 ψ φ ∧
      ¬ StrongConseq.{u, v} (Pattern.imp (subfS 0 ψ φ) ψ) (Pattern.imp (Pattern.mu 0 φ) ψ) := by
  intro φ ψ
  have hfree : IsFreeForS 0 ψ φ := by simp [φ, patOr_def, patNeg_def, patBot_def]
  refine ⟨hfree, fun hs => ?_⟩
  let A : AMLStructure.{u, v} Sig :=
    ⟨ULift.{v} (Fin 3), ⟨⟨0⟩⟩,
      fun b c => if b.down = 2 ∧ c.down = 2 then {⟨1⟩} else ∅, fun _ => ∅⟩
  let e : Valuation A := ⟨fun _ => ⟨2⟩, fun _ => {⟨0⟩}⟩
  have hsub := (strongConseq_def _ _).mp hs A e
  have h1_in_lhs : (⟨1⟩ : ULift.{v} (Fin 3)) ∈ evalp A e (Pattern.imp (subfS 0 ψ φ) ψ) := by
    rw [evalp_imp_eq_compl_union, evalp_subfS hfree e]
    refine Or.inl ?_
    simp only [φ, ψ, evalp_patOr, evalp_evar, evalp_appl, evalp_svar,
      Valuation.updateS_svarVal_self, Valuation.updateS_evarVal, AMLStructure.extApp_def,
      Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, mem_appSet_iff]
    rintro (h12 | ⟨_, _, c, hc, hbc⟩)
    · have h12' : ((⟨1⟩ : ULift.{v} (Fin 3)).down) = ((⟨2⟩ : ULift.{v} (Fin 3)).down) :=
        congrArg ULift.down h12
      exact absurd h12' (by decide)
    · have hc0 : c.down = 0 := congrArg ULift.down hc
      simp only [A] at hbc; split_ifs at hbc with h2
      · exact absurd (hc0.symm.trans h2.2) (by decide)
      · exact hbc
  have h1_in_mu : (⟨1⟩ : ULift.{v} (Fin 3)) ∈ evalp A e (Pattern.mu 0 φ) := by
    rw [evalp_mu_eq_iInter]
    refine Set.mem_iInter₂.mpr fun B hB => hB ?_
    have h2B : (⟨2⟩ : ULift.{v} (Fin 3)) ∈ B := hB (by simp [φ, e])
    simp only [φ, evalp_patOr, evalp_appl, evalp_evar, evalp_svar,
      Valuation.updateS_svarVal_self, AMLStructure.extApp_def, Set.mem_union, mem_appSet_iff]
    exact Or.inr ⟨⟨2⟩, by simp [e], ⟨2⟩, h2B, by simp [A]⟩
  rcases (evalp_imp_eq_compl_union A e (Pattern.mu 0 φ) ψ ▸ hsub h1_in_lhs) with hnot | h10
  · exact hnot h1_in_mu
  · simp only [ψ, evalp_svar, e, Set.mem_singleton_iff] at h10
    exact absurd (congrArg ULift.down h10) (by decide)

end SharpnessAndNonVacuity

end Papers.arxiv_2506_10088
