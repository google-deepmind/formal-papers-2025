module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Borja Sierra Miranda,
   "Provability Models", arXiv:2510.06696, https://arxiv.org/abs/2510.06696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.NormalCompleteness
public import PaperLib.Logic.Modal.Interpretability
public import PaperLib.Logic.Modal.PolymodalSyntax

/-!
# Propositional Theories, Converse Well-Founded Trees, and Unimodal Provability Models

Core definitions and foundational lemmas for *Provability Models* by Mojtaba Mojtahedi and
Borja Sierra Miranda (`arXiv:2510.06696`), covering:

- **Propositional theories and inference rules (§2.2)**: `InferenceRule`, `PropTheory`,
  `PropTheory.Derives`, `PropTheory.Proves`, `PropTheory.TheorySub`, `PropTheory.TheoryEquiv`,
  unimodal rules `mpRule`, `necRule`, `loebRule`, and closure predicates `HasMP`, `HasNec`,
  `HasLoeb`, `IsClassic`.
- **Accessibility relations, converse well-foundedness, and trees (§2.3)**:
  `IsConverseWellFounded`, `relPlus`, `ImmediatePred`, `IsTreeRel`, `SiblingRel`, `DepRel`,
  immediate-predecessor existence and uniqueness, and converse well-foundedness of `DepRel` on
  converse well-founded trees (`cwf_depRel`).
- **Unimodal provability pre-models and provability models (§3, Definition 3.1)**:
  `ProvabilityPreModel`, `Accessible`, `Satisfies`, `SatisfiesPlus`, `IsPurelyModal`,
  `IsModalComplete`, `IsClassic`, `IsProvabilityModel`, `HasNec`, `HasLoebRule`,
  `IsLocallyComplete`, `IsLocallySound`, `Valid`, `LocalConsequence`, `IsSoundFor`,
  `IsCompleteFor`, `IsStronglyCompleteFor`, `IsSubmodel`, `IsLIsomorphic`, `IsBiFinite`, and a
  nontrivial `Fin 3` converse well-founded tree provability model witness.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_06696

open UnimodalFormula

/-! ### Propositional theories and inference rules (§2.2) -/

section PropTheories

/-- A single-conclusion propositional inference rule with a finite set of premises and a single
conclusion formula. -/
@[ext]
structure InferenceRule (F : Type*) where
  /-- Finite set of premise formulas of the rule. -/
  premises : Finset F
  /-- Single conclusion formula of the rule. -/
  conclusion : F

/-- A propositional theory over a formula type `F`, consisting of a set of axioms and a set of
single-conclusion inference rules. -/
@[ext]
structure PropTheory (F : Type*) where
  /-- Axiom set of the theory. -/
  axioms : Set F
  /-- Set of single-conclusion inference rules of the theory. -/
  rules : Set (InferenceRule F)

namespace PropTheory

variable {F : Type*}

/-- Derivability `Γ ⊢_T φ` of a formula `φ` from hypotheses `Γ` in a propositional theory `T`. -/
inductive Derives (T : PropTheory F) (Γ : Set F) : F → Prop
  | ax {φ : F} (h : φ ∈ T.axioms) : Derives T Γ φ
  | hyp {φ : F} (h : φ ∈ Γ) : Derives T Γ φ
  | rule {r : InferenceRule F} (hr : r ∈ T.rules)
      (hprem : ∀ ψ ∈ r.premises, Derives T Γ ψ) : Derives T Γ r.conclusion

/-- Monotonicity of theory derivability in the hypothesis set. -/
theorem Derives.mono {T : PropTheory F} {Γ Δ : Set F} (hsub : Γ ⊆ Δ) {φ : F}
    (h : T.Derives Γ φ) : T.Derives Δ φ := by
  induction h with
  | ax h => exact .ax h
  | hyp h => exact .hyp (hsub h)
  | rule hr _ ih => exact .rule hr ih

/-- Monotonicity of theory derivability when both axioms and rules enlarge. -/
theorem Derives.mono_theory {T₁ T₂ : PropTheory F} (hax : T₁.axioms ⊆ T₂.axioms)
    (hrul : T₁.rules ⊆ T₂.rules) {Γ : Set F} {φ : F} (h : T₁.Derives Γ φ) :
    T₂.Derives Γ φ := by
  induction h with
  | ax h => exact .ax (hax h)
  | hyp h => exact .hyp h
  | rule hr _ ih => exact .rule (hrul hr) ih

/-- Cut rule for propositional theory derivability. -/
theorem Derives.cut {T : PropTheory F} {Γ Δ : Set F} {φ : F}
    (h : T.Derives Γ φ) (hΓ : ∀ ψ ∈ Γ, T.Derives Δ ψ) : T.Derives Δ φ := by
  induction h with
  | ax h => exact .ax h
  | hyp h => exact hΓ _ h
  | rule hr _ ih => exact .rule hr ih

/-- Compactness of propositional theory derivability: every derivation uses finitely many
hypotheses. -/
theorem derives_iff_exists_finset {T : PropTheory F} {Γ : Set F} {φ : F} :
    T.Derives Γ φ ↔ ∃ s : Finset F, (s : Set F) ⊆ Γ ∧ T.Derives (s : Set F) φ := by
  classical
  constructor
  · intro h
    induction h with
    | ax hax => exact ⟨∅, by simp, .ax hax⟩
    | @hyp ψ hψ => exact ⟨{ψ}, by simpa using hψ, .hyp (by simp)⟩
    | @rule r hr _ ih =>
      choose s hs hder using ih
      refine ⟨r.premises.attach.biUnion (fun x ↦ s x.1 x.2), ?_, ?_⟩
      · intro ψ hψ
        simp only [Finset.coe_biUnion, Finset.coe_attach, Set.mem_iUnion, Set.mem_univ,
          Finset.mem_coe, exists_true_left] at hψ
        rcases hψ with ⟨⟨χ, hχ⟩, hmem⟩
        exact hs χ hχ hmem
      · refine .rule hr (fun ψ hψ ↦ (hder ψ hψ).mono ?_)
        intro χ hχ
        simp only [Finset.coe_biUnion, Finset.coe_attach, Set.mem_iUnion, Set.mem_univ,
          Finset.mem_coe, exists_true_left]
        exact ⟨⟨ψ, hψ⟩, hχ⟩
  · rintro ⟨s, hs, hder⟩
    exact hder.mono hs

/-- A formula `φ` is a theorem of `T` (`T ⊢ φ`) if it is derivable from no hypotheses. -/
@[expose] def Proves (T : PropTheory F) (φ : F) : Prop := T.Derives ∅ φ
lemma proves_def (T : PropTheory F) (φ : F) : T.Proves φ = T.Derives ∅ φ := rfl
@[simp, grind =] lemma proves_iff {T : PropTheory F} {φ : F} :
    T.Proves φ ↔ T.Derives ∅ φ := Iff.rfl

theorem Proves.ax {T : PropTheory F} {φ : F} (h : φ ∈ T.axioms) : T.Proves φ := Derives.ax h
theorem Proves.rule {T : PropTheory F} {r : InferenceRule F} (hr : r ∈ T.rules)
    (hprem : ∀ ψ ∈ r.premises, T.Proves ψ) : T.Proves r.conclusion := Derives.rule hr hprem
theorem Proves.toDerives {T : PropTheory F} {φ : F} (h : T.Proves φ) (Γ : Set F) :
    T.Derives Γ φ := h.mono (Set.empty_subset Γ)
theorem Proves.mono_theory {T₁ T₂ : PropTheory F} (hax : T₁.axioms ⊆ T₂.axioms)
    (hrul : T₁.rules ⊆ T₂.rules) {φ : F} (h : T₁.Proves φ) : T₂.Proves φ :=
  Derives.mono_theory hax hrul h

/-- When a theory has no inference rules, derivability reduces to axioms or hypotheses. -/
theorem derives_iff_of_rules_empty {T : PropTheory F} (h : T.rules = ∅) {Γ : Set F} {φ : F} :
    T.Derives Γ φ ↔ φ ∈ T.axioms ∨ φ ∈ Γ := by
  constructor
  · intro hd
    induction hd with
    | ax hax => exact Or.inl hax
    | hyp hhyp => exact Or.inr hhyp
    | rule hr => simp [h] at hr
  · rintro (hax | hhyp)
    · exact .ax hax
    · exact .hyp hhyp

/-- When a theory has no inference rules, its theorems are precisely its axioms. -/
theorem proves_iff_of_rules_empty {T : PropTheory F} (h : T.rules = ∅) {φ : F} :
    T.Proves φ ↔ φ ∈ T.axioms := by
  simp [proves_iff, derives_iff_of_rules_empty h]

/-- If the axioms of `T` are closed under every rule in `T`, then theorems coincide with
axioms. -/
theorem proves_iff_mem_axioms_of_closed {T : PropTheory F}
    (hclosed : ∀ r ∈ T.rules, (∀ ψ ∈ r.premises, ψ ∈ T.axioms) → r.conclusion ∈ T.axioms)
    {φ : F} : T.Proves φ ↔ φ ∈ T.axioms := by
  constructor
  · intro h
    induction h with
    | ax hax => exact hax
    | hyp hhyp => exact False.elim hhyp
    | rule hr _ ih => exact hclosed _ hr ih
  · exact Proves.ax

/-- Theory inclusion `T₁ ⊆ T₂`: every theorem of `T₁` is a theorem of `T₂`. -/
@[expose] def TheorySub (T₁ T₂ : PropTheory F) : Prop := ∀ φ, T₁.Proves φ → T₂.Proves φ
lemma theorySub_def (T₁ T₂ : PropTheory F) :
    T₁.TheorySub T₂ = ∀ φ, T₁.Proves φ → T₂.Proves φ := rfl
@[simp, grind =] lemma theorySub_iff {T₁ T₂ : PropTheory F} :
    T₁.TheorySub T₂ ↔ ∀ φ, T₁.Proves φ → T₂.Proves φ := Iff.rfl

theorem TheorySub.refl (T : PropTheory F) : T.TheorySub T := fun _ (h : T.Proves _) ↦ h
theorem TheorySub.trans {T₁ T₂ T₃ : PropTheory F}
    (h₁₂ : T₁.TheorySub T₂) (h₂₃ : T₂.TheorySub T₃) : T₁.TheorySub T₃ :=
  fun φ h ↦ h₂₃ φ (h₁₂ φ h)
theorem theorySub_of_subset {T₁ T₂ : PropTheory F} (hax : T₁.axioms ⊆ T₂.axioms)
    (hrul : T₁.rules ⊆ T₂.rules) : T₁.TheorySub T₂ :=
  fun _ h ↦ h.mono_theory hax hrul

/-- Theory equivalence: two theories prove the exact same set of theorems. -/
@[expose] def TheoryEquiv (T₁ T₂ : PropTheory F) : Prop := T₁.TheorySub T₂ ∧ T₂.TheorySub T₁
lemma theoryEquiv_def (T₁ T₂ : PropTheory F) :
    T₁.TheoryEquiv T₂ = (T₁.TheorySub T₂ ∧ T₂.TheorySub T₁) := rfl
@[simp, grind =] lemma theoryEquiv_iff {T₁ T₂ : PropTheory F} :
    T₁.TheoryEquiv T₂ ↔ T₁.TheorySub T₂ ∧ T₂.TheorySub T₁ := Iff.rfl

theorem theoryEquiv_iff_proves_iff {T₁ T₂ : PropTheory F} :
    T₁.TheoryEquiv T₂ ↔ ∀ φ, T₁.Proves φ ↔ T₂.Proves φ :=
  ⟨fun h φ ↦ ⟨h.1 φ, h.2 φ⟩, fun h ↦ ⟨fun φ ↦ (h φ).1, fun φ ↦ (h φ).2⟩⟩
theorem TheoryEquiv.refl (T : PropTheory F) : T.TheoryEquiv T :=
  ⟨TheorySub.refl T, TheorySub.refl T⟩
theorem TheoryEquiv.symm {T₁ T₂ : PropTheory F} (h : T₁.TheoryEquiv T₂) : T₂.TheoryEquiv T₁ :=
  ⟨h.2, h.1⟩
theorem TheoryEquiv.trans {T₁ T₂ T₃ : PropTheory F}
    (h₁₂ : T₁.TheoryEquiv T₂) (h₂₃ : T₂.TheoryEquiv T₃) : T₁.TheoryEquiv T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

end PropTheory

/-! ### Standard unimodal inference rules and logical closure properties -/

section UnimodalRules

variable {P : Type*}

/-- A unimodal formula is never equal to an implication whose antecedent is itself. -/
theorem ne_imp_left (φ ψ : UnimodalFormula P) : φ ≠ φ.imp ψ := by
  induction φ generalizing ψ with
  | var _ | bot | box _ => simp
  | imp α β ih₁ _ =>
    intro h; injection h with h₁ _; exact ih₁ β h₁

/-- Single-conclusion modus ponens rule `{φ, φ → ψ} / ψ` on unimodal formulas. -/
@[expose] def mpRule (φ ψ : UnimodalFormula P) : InferenceRule (UnimodalFormula P) where
  premises := Finset.cons φ {φ.imp ψ} (by simp [ne_imp_left])
  conclusion := ψ
lemma mpRule_def (φ ψ : UnimodalFormula P) :
    mpRule φ ψ = ⟨Finset.cons φ {φ.imp ψ} (by simp [ne_imp_left]), ψ⟩ := rfl
@[simp, grind =] lemma mem_mpRule_premises (φ ψ χ : UnimodalFormula P) :
    χ ∈ (mpRule φ ψ).premises ↔ χ = φ ∨ χ = φ.imp ψ := by simp [mpRule]
@[simp, grind =] lemma mpRule_conclusion (φ ψ : UnimodalFormula P) :
    (mpRule φ ψ).conclusion = ψ := rfl
lemma mpRule_premises_eq [DecidableEq P] (φ ψ : UnimodalFormula P) :
    (mpRule φ ψ).premises = {φ, φ.imp ψ} := by simp [mpRule]

/-- Single-conclusion necessitation rule `{φ} / □φ` on unimodal formulas. -/
@[expose] def necRule (φ : UnimodalFormula P) : InferenceRule (UnimodalFormula P) where
  premises := {φ}
  conclusion := φ.box
lemma necRule_def (φ : UnimodalFormula P) : necRule φ = ⟨{φ}, φ.box⟩ := rfl
@[simp, grind =] lemma necRule_premises (φ : UnimodalFormula P) :
    (necRule φ).premises = {φ} := rfl
@[simp, grind =] lemma necRule_conclusion (φ : UnimodalFormula P) :
    (necRule φ).conclusion = φ.box := rfl

/-- Single-conclusion Löb rule `{□φ → φ} / φ` on unimodal formulas. -/
@[expose] def loebRule (φ : UnimodalFormula P) : InferenceRule (UnimodalFormula P) where
  premises := {(φ.box).imp φ}
  conclusion := φ
lemma loebRule_def (φ : UnimodalFormula P) : loebRule φ = ⟨{(φ.box).imp φ}, φ⟩ := rfl
@[simp, grind =] lemma loebRule_premises (φ : UnimodalFormula P) :
    (loebRule φ).premises = {(φ.box).imp φ} := rfl
@[simp, grind =] lemma loebRule_conclusion (φ : UnimodalFormula P) :
    (loebRule φ).conclusion = φ := rfl

namespace PropTheory

/-- Closure of a unimodal propositional theory under modus ponens on theorems. -/
@[expose] def HasMP (T : PropTheory (UnimodalFormula P)) : Prop :=
  ∀ φ ψ, T.Proves (φ.imp ψ) → T.Proves φ → T.Proves ψ
lemma hasMP_def (T : PropTheory (UnimodalFormula P)) :
    T.HasMP = ∀ φ ψ, T.Proves (φ.imp ψ) → T.Proves φ → T.Proves ψ := rfl
lemma hasMP_iff {T : PropTheory (UnimodalFormula P)} :
    T.HasMP ↔ ∀ φ ψ, T.Proves (φ.imp ψ) → T.Proves φ → T.Proves ψ := Iff.rfl

theorem derives_mp_of_mpRule_mem {T : PropTheory (UnimodalFormula P)}
    {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P} (hr : mpRule φ ψ ∈ T.rules)
    (himp : T.Derives Γ (φ.imp ψ)) (hφ : T.Derives Γ φ) : T.Derives Γ ψ := by
  refine Derives.rule hr fun χ hχ ↦ ?_
  simp only [mem_mpRule_premises] at hχ
  rcases hχ with rfl | rfl
  · exact hφ
  · exact himp

theorem hasMP_of_mpRule_mem {T : PropTheory (UnimodalFormula P)}
    (hr : ∀ φ ψ, mpRule φ ψ ∈ T.rules) : T.HasMP :=
  fun φ ψ himp hφ ↦ derives_mp_of_mpRule_mem (hr φ ψ) himp hφ

theorem HasMP.of_theoryEquiv {T₁ T₂ : PropTheory (UnimodalFormula P)}
    (heq : T₁.TheoryEquiv T₂) (h : T₁.HasMP) : T₂.HasMP :=
  fun φ ψ himp hφ ↦ heq.1 ψ (h φ ψ (heq.2 _ himp) (heq.2 _ hφ))

/-- Closure of a unimodal propositional theory under necessitation on theorems. -/
@[expose] def HasNec (T : PropTheory (UnimodalFormula P)) : Prop :=
  ∀ φ, T.Proves φ → T.Proves φ.box
lemma hasNec_def (T : PropTheory (UnimodalFormula P)) :
    T.HasNec = ∀ φ, T.Proves φ → T.Proves φ.box := rfl
lemma hasNec_iff {T : PropTheory (UnimodalFormula P)} :
    T.HasNec ↔ ∀ φ, T.Proves φ → T.Proves φ.box := Iff.rfl

theorem derives_nec_of_necRule_mem {T : PropTheory (UnimodalFormula P)}
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (hr : necRule φ ∈ T.rules)
    (hφ : T.Derives Γ φ) : T.Derives Γ φ.box := by
  refine Derives.rule hr fun χ hχ ↦ ?_
  simp only [necRule_premises, Finset.mem_singleton] at hχ
  rwa [hχ]

theorem hasNec_of_necRule_mem {T : PropTheory (UnimodalFormula P)}
    (hr : ∀ φ, necRule φ ∈ T.rules) : T.HasNec :=
  fun φ hφ ↦ derives_nec_of_necRule_mem (hr φ) hφ

theorem HasNec.of_theoryEquiv {T₁ T₂ : PropTheory (UnimodalFormula P)}
    (heq : T₁.TheoryEquiv T₂) (h : T₁.HasNec) : T₂.HasNec :=
  fun φ hφ ↦ heq.1 φ.box (h φ (heq.2 φ hφ))

/-- Closure of a unimodal propositional theory under Löb's rule on theorems. -/
@[expose] def HasLoeb (T : PropTheory (UnimodalFormula P)) : Prop :=
  ∀ φ, T.Proves ((φ.box).imp φ) → T.Proves φ
lemma hasLoeb_def (T : PropTheory (UnimodalFormula P)) :
    T.HasLoeb = ∀ φ, T.Proves ((φ.box).imp φ) → T.Proves φ := rfl
lemma hasLoeb_iff {T : PropTheory (UnimodalFormula P)} :
    T.HasLoeb ↔ ∀ φ, T.Proves ((φ.box).imp φ) → T.Proves φ := Iff.rfl

theorem derives_loeb_of_loebRule_mem {T : PropTheory (UnimodalFormula P)}
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (hr : loebRule φ ∈ T.rules)
    (hφ : T.Derives Γ ((φ.box).imp φ)) : T.Derives Γ φ := by
  refine Derives.rule hr fun χ hχ ↦ ?_
  simp only [loebRule_premises, Finset.mem_singleton] at hχ
  rwa [hχ]

theorem hasLoeb_of_loebRule_mem {T : PropTheory (UnimodalFormula P)}
    (hr : ∀ φ, loebRule φ ∈ T.rules) : T.HasLoeb :=
  fun φ hφ ↦ derives_loeb_of_loebRule_mem (hr φ) hφ

theorem HasLoeb.of_theoryEquiv {T₁ T₂ : PropTheory (UnimodalFormula P)}
    (heq : T₁.TheoryEquiv T₂) (h : T₁.HasLoeb) : T₂.HasLoeb :=
  fun φ hφ ↦ heq.1 φ (h φ (heq.2 _ hφ))

/-- A unimodal propositional theory is classical if it is closed under modus ponens and proves
every classical propositional tautology. -/
@[expose] def IsClassic (T : PropTheory (UnimodalFormula P)) : Prop :=
  T.HasMP ∧ ∀ φ, IsTautology φ → T.Proves φ
lemma isClassic_def (T : PropTheory (UnimodalFormula P)) :
    T.IsClassic = (T.HasMP ∧ ∀ φ, IsTautology φ → T.Proves φ) := rfl
lemma isClassic_iff {T : PropTheory (UnimodalFormula P)} :
    T.IsClassic ↔ T.HasMP ∧ ∀ φ, IsTautology φ → T.Proves φ := Iff.rfl

/-- A classical theory is closed under classical propositional derivability from its theorems. -/
theorem IsClassic.proves_of_derivesCL {T : PropTheory (UnimodalFormula P)} (h : T.IsClassic)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (hd : DerivesCL Γ φ)
    (hΓ : ∀ ψ ∈ Γ, T.Proves ψ) : T.Proves φ := by
  induction hd with
  | hyp hmem => exact hΓ _ hmem
  | axK ψ χ => exact h.2 _ (DerivesCL.axK ψ χ)
  | axS ψ χ θ => exact h.2 _ (DerivesCL.axS ψ χ θ)
  | axDNE ψ => exact h.2 _ (DerivesCL.axDNE ψ)
  | mp _ _ ih₁ ih₂ => exact h.1 _ _ ih₁ ih₂

theorem IsClassic.of_theoryEquiv {T₁ T₂ : PropTheory (UnimodalFormula P)}
    (heq : T₁.TheoryEquiv T₂) (h : T₁.IsClassic) : T₂.IsClassic :=
  ⟨h.1.of_theoryEquiv heq, fun φ ht ↦ heq.1 φ (h.2 φ ht)⟩

end PropTheory

end UnimodalRules

end PropTheories

/-! ### Accessibility relations, converse well-foundedness, and trees (§2.3) -/

section AccessibilityTrees

variable {W : Type*}

/-- A binary relation `R` on `W` is converse well-founded if `fun u w ↦ R w u` is well-founded. -/
@[expose] def IsConverseWellFounded (R : W → W → Prop) : Prop :=
  WellFounded (fun u w ↦ R w u)
lemma isConverseWellFounded_def (R : W → W → Prop) :
    IsConverseWellFounded R = WellFounded (fun u w ↦ R w u) := rfl
lemma isConverseWellFounded_iff {R : W → W → Prop} :
    IsConverseWellFounded R ↔ WellFounded (fun u w ↦ R w u) := Iff.rfl

/-- Converse well-foundedness is equivalent to every nonempty subset having an `R`-maximal
element. -/
theorem isConverseWellFounded_iff_forall_has_max (R : W → W → Prop) :
    IsConverseWellFounded R ↔ ∀ S : Set W, S.Nonempty → ∃ m ∈ S, ∀ z ∈ S, ¬ R m z :=
  KripkeFrame.wellFounded_inv_iff_has_max R

/-- Frame validity of Löb's axiom is equivalent to transitivity and converse well-foundedness. -/
theorem frameValid_loebFormula_iff_trans_and_cwf {P : Type*} (R : W → W → Prop) (p : P) :
    FrameValid R (loebFormula p) ↔
      (∀ w u v : W, R w u → R u v → R w v) ∧ IsConverseWellFounded R :=
  UnimodalFormula.frameValid_loebFormula_iff R p

/-- Converse well-foundedness is equivalent to the nonexistence of an infinite `R`-ascending
chain. -/
theorem isConverseWellFounded_iff_no_inf_chain (R : W → W → Prop) :
    IsConverseWellFounded R ↔ ¬ ∃ f : ℕ → W, ∀ n, R (f n) (f (n + 1)) := by
  constructor
  · intro hwf ⟨f, hf⟩
    have hacc : ∀ w, ¬ ∃ n, f n = w := by
      intro w
      refine WellFounded.induction (C := fun w ↦ ¬ ∃ n, f n = w) hwf w ?_
      intro x ih ⟨n, hn⟩
      subst hn
      exact ih (f (n + 1)) (hf n) ⟨n + 1, rfl⟩
    exact hacc (f 0) ⟨0, rfl⟩
  · intro hno
    rw [isConverseWellFounded_iff_forall_has_max]
    by_contra h
    push Not at h
    rcases h with ⟨S, ⟨w₀, hw₀⟩, hstep⟩
    choose next hnext_mem hnext_rel using hstep
    let f : ℕ → {x : W // x ∈ S} :=
      Nat.rec ⟨w₀, hw₀⟩ (fun _ x ↦ ⟨next x.1 x.2, hnext_mem x.1 x.2⟩)
    exact hno ⟨fun n ↦ (f n).1, fun n ↦ hnext_rel (f n).1 (f n).2⟩

theorem IsConverseWellFounded.irrefl {R : W → W → Prop} (h : IsConverseWellFounded R) (w : W) :
    ¬ R w w := fun hww ↦
  (isConverseWellFounded_iff_no_inf_chain R).mp h ⟨fun _ ↦ w, fun _ ↦ hww⟩

theorem IsConverseWellFounded.of_subrelation {R₁ R₂ : W → W → Prop}
    (h₂ : IsConverseWellFounded R₂) (hsub : ∀ {w u}, R₁ w u → R₂ w u) :
    IsConverseWellFounded R₁ :=
  Subrelation.wf (fun h ↦ hsub h) h₂

theorem IsConverseWellFounded.of_finite_trans_irrefl [Finite W] {R : W → W → Prop}
    (hTrans : ∀ w u v : W, R w u → R u v → R w v) (hIrrefl : ∀ w : W, ¬ R w w) :
    IsConverseWellFounded R :=
  ((frameValid_loebFormula_iff_trans_and_cwf R ()).mp
    (UnimodalFormula.frameValid_loebFormula_of_finite_trans_irrefl R () hTrans hIrrefl)).2

/-- Transitive closure `R⁺` of an accessibility relation `R`. -/
@[expose] def relPlus (R : W → W → Prop) : W → W → Prop := Relation.TransGen R
lemma relPlus_def (R : W → W → Prop) : relPlus R = Relation.TransGen R := rfl
@[simp, grind =] lemma relPlus_iff {R : W → W → Prop} {w u : W} :
    relPlus R w u ↔ Relation.TransGen R w u := Iff.rfl

theorem relPlus_single {R : W → W → Prop} {w u : W} (h : R w u) : relPlus R w u :=
  Relation.TransGen.single h
theorem relPlus_trans {R : W → W → Prop} {w u v : W}
    (h₁ : relPlus R w u) (h₂ : relPlus R u v) : relPlus R w v :=
  Relation.TransGen.trans h₁ h₂

theorem relPlus_iff_of_trans {R : W → W → Prop}
    (hTrans : ∀ w u v, R w u → R u v → R w v) {w u : W} :
    relPlus R w u ↔ R w u := by
  constructor
  · intro h
    induction h with
    | single h => exact h
    | tail _ hbc ih => exact hTrans _ _ _ ih hbc
  · exact relPlus_single

/-- Converse well-foundedness passes to the transitive closure `relPlus R`. -/
theorem IsConverseWellFounded.transGen {R : W → W → Prop} (h : IsConverseWellFounded R) :
    IsConverseWellFounded (relPlus R) :=
  Subrelation.wf (fun hwu ↦ Relation.transGen_swap.mp hwu) (WellFounded.transGen h)

theorem IsConverseWellFounded.relPlus_irrefl {R : W → W → Prop}
    (h : IsConverseWellFounded R) (w : W) : ¬ relPlus R w w :=
  h.transGen.irrefl w

theorem IsConverseWellFounded.relPlus_asymm {R : W → W → Prop}
    (h : IsConverseWellFounded R) {w u : W} (hwu : relPlus R w u) : ¬ relPlus R u w :=
  fun huw ↦ h.relPlus_irrefl w (relPlus_trans hwu huw)

/-- Immediate predecessor relation `w ⊏¹ u`: `R w u` holds with no `R⁺`-intermediary. -/
@[expose] def ImmediatePred (R : W → W → Prop) (w u : W) : Prop :=
  R w u ∧ ¬ ∃ v, relPlus R w v ∧ relPlus R v u
lemma immediatePred_def (R : W → W → Prop) (w u : W) :
    ImmediatePred R w u = (R w u ∧ ¬ ∃ v, relPlus R w v ∧ relPlus R v u) := rfl
@[simp, grind =] lemma immediatePred_iff {R : W → W → Prop} {w u : W} :
    ImmediatePred R w u ↔ R w u ∧ ¬ ∃ v, relPlus R w v ∧ relPlus R v u := Iff.rfl

theorem ImmediatePred.relPlus {R : W → W → Prop} {w u : W} (h : ImmediatePred R w u) :
    relPlus R w u := relPlus_single h.1

/-- A relation `R` on `W` is a tree if any two `R`-predecessors of a node are equal or
`R⁺`-comparable. -/
@[expose] def IsTreeRel (R : W → W → Prop) : Prop :=
  ∀ w u v, R w v → R u v → w = u ∨ relPlus R w u ∨ relPlus R u w
lemma isTreeRel_def (R : W → W → Prop) :
    IsTreeRel R = ∀ w u v, R w v → R u v → w = u ∨ relPlus R w u ∨ relPlus R u w := rfl
lemma isTreeRel_iff {R : W → W → Prop} :
    IsTreeRel R ↔ ∀ w u v, R w v → R u v → w = u ∨ relPlus R w u ∨ relPlus R u w := Iff.rfl

/-- In a converse well-founded relation, any `R⁺`-step factors through an immediate
predecessor. -/
theorem exists_immediatePred_of_relPlus {R : W → W → Prop} (hCwf : IsConverseWellFounded R)
    {w u : W} (hwu : relPlus R w u) :
    ∃ p, ImmediatePred R p u ∧ (p = w ∨ relPlus R w p) := by
  let S : Set W := {z | (z = w ∨ relPlus R w z) ∧ relPlus R z u}
  have hS : S.Nonempty := ⟨w, Or.inl rfl, hwu⟩
  rcases (isConverseWellFounded_iff_forall_has_max (relPlus R)).mp hCwf.transGen S hS with
    ⟨p, ⟨hpw, hpu⟩, hmax⟩
  have hnobetween : ¬ ∃ v, relPlus R p v ∧ relPlus R v u := by
    rintro ⟨v, hpv, hvu⟩
    have hvS : v ∈ S := ⟨Or.inr (hpw.elim (fun h ↦ h ▸ hpv) (fun h ↦ relPlus_trans h hpv)), hvu⟩
    exact hmax v hvS hpv
  have hRpu : R p u := by
    cases hpu with
    | single h => exact h
    | tail hpv hvu => exact False.elim (hnobetween ⟨_, hpv, relPlus_single hvu⟩)
  exact ⟨p, ⟨hRpu, hnobetween⟩, hpw⟩

/-- In a converse well-founded relation, every `R`-step `R w u` factors through an immediate
predecessor `p` of `u` with `p = w` or `relPlus R w p`. -/
theorem exists_immediatePred_of_rel {R : W → W → Prop} (hCwf : IsConverseWellFounded R)
    {w u : W} (hwu : R w u) :
    ∃ p, ImmediatePred R p u ∧ (p = w ∨ relPlus R w p) :=
  exists_immediatePred_of_relPlus hCwf (relPlus_single hwu)

/-- In a tree relation, immediate predecessors are unique. -/
theorem immediatePred_unique {R : W → W → Prop} (hTree : IsTreeRel R) {p₁ p₂ u : W}
    (h₁ : ImmediatePred R p₁ u) (h₂ : ImmediatePred R p₂ u) : p₁ = p₂ := by
  rcases hTree p₁ p₂ u h₁.1 h₂.1 with rfl | h12 | h21
  · rfl
  · exact False.elim (h₁.2 ⟨p₂, h12, h₂.relPlus⟩)
  · exact False.elim (h₂.2 ⟨p₁, h21, h₁.relPlus⟩)

/-- In a converse well-founded tree, any `R⁺`-predecessor `x` of `y` lies below or equals the
immediate predecessor `p` of `y`. -/
theorem eq_or_relPlus_of_relPlus_of_immediatePred {R : W → W → Prop}
    (hCwf : IsConverseWellFounded R) (hTree : IsTreeRel R) {x y p : W}
    (hxy : relPlus R x y) (hp : ImmediatePred R p y) : x = p ∨ relPlus R x p := by
  rcases exists_immediatePred_of_relPlus hCwf hxy with ⟨q, hq, hqx⟩
  have hqp : q = p := immediatePred_unique hTree hq hp
  subst hqp
  rcases hqx with rfl | hxp
  · exact Or.inl rfl
  · exact Or.inr hxp

/-- Sibling relation `w ∼_⊏ u`: either `w = u` or `w` and `u` share an immediate predecessor. -/
@[expose] def SiblingRel (R : W → W → Prop) (w u : W) : Prop :=
  w = u ∨ ∃ v, ImmediatePred R v w ∧ ImmediatePred R v u
lemma siblingRel_def (R : W → W → Prop) (w u : W) :
    SiblingRel R w u = (w = u ∨ ∃ v, ImmediatePred R v w ∧ ImmediatePred R v u) := rfl
@[simp, grind =] lemma siblingRel_iff {R : W → W → Prop} {w u : W} :
    SiblingRel R w u ↔ w = u ∨ ∃ v, ImmediatePred R v w ∧ ImmediatePred R v u := Iff.rfl

theorem siblingRel_refl (R : W → W → Prop) (w : W) : SiblingRel R w w := Or.inl rfl
theorem siblingRel_symm {R : W → W → Prop} {w u : W} (h : SiblingRel R w u) :
    SiblingRel R u w := by
  rcases h with rfl | ⟨v, hvw, hvu⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨v, hvu, hvw⟩

/-- Dependency relation `w \hat{⊏} u`: there exists a sibling `v` of `w` with `relPlus R v u`. -/
@[expose] def DepRel (R : W → W → Prop) (w u : W) : Prop :=
  ∃ v, SiblingRel R w v ∧ relPlus R v u
lemma depRel_def (R : W → W → Prop) (w u : W) :
    DepRel R w u = ∃ v, SiblingRel R w v ∧ relPlus R v u := rfl
@[simp, grind =] lemma depRel_iff {R : W → W → Prop} {w u : W} :
    DepRel R w u ↔ ∃ v, SiblingRel R w v ∧ relPlus R v u := Iff.rfl

theorem depRel_of_relPlus {R : W → W → Prop} {w u : W} (h : relPlus R w u) : DepRel R w u :=
  ⟨w, siblingRel_refl R w, h⟩
theorem depRel_of_rel {R : W → W → Prop} {w u : W} (h : R w u) : DepRel R w u :=
  depRel_of_relPlus (relPlus_single h)
theorem depRel_of_immediatePred_of_relPlus {R : W → W → Prop} {p w x u : W}
    (hpw : ImmediatePred R p w) (hpx : ImmediatePred R p x) (hxu : relPlus R x u) :
    DepRel R w u :=
  ⟨x, Or.inr ⟨p, hpw, hpx⟩, hxu⟩

/-- On a converse well-founded tree, the dependency relation `DepRel R` is transitive. -/
theorem depRel_trans {R : W → W → Prop} (hTree : IsTreeRel R) (hCwf : IsConverseWellFounded R)
    {w u z : W} (hwu : DepRel R w u) (huz : DepRel R u z) : DepRel R w z := by
  rcases hwu with ⟨x, hwx, hxu⟩
  rcases huz with ⟨y, huy, hyz⟩
  rcases huy with rfl | ⟨p, hpu, hpy⟩
  · exact ⟨x, hwx, relPlus_trans hxu hyz⟩
  · rcases eq_or_relPlus_of_relPlus_of_immediatePred hCwf hTree hxu hpu with rfl | hxp
    · exact ⟨x, hwx, relPlus_trans hpy.relPlus hyz⟩
    · exact ⟨x, hwx, relPlus_trans (relPlus_trans hxp hpy.relPlus) hyz⟩

/-- On a converse well-founded tree `(W, R)`, the dependency relation `DepRel R` is also converse
well-founded. -/
theorem cwf_depRel {R : W → W → Prop} (hTree : IsTreeRel R) (hCwf : IsConverseWellFounded R) :
    IsConverseWellFounded (DepRel R) := by
  rw [isConverseWellFounded_iff_no_inf_chain]
  rintro ⟨w, hw⟩
  have hex : ∀ i : ℕ, ∃ v : W,
      (v = w i ∧ relPlus R v (w (i + 1))) ∨
      (ImmediatePred R v (w i) ∧ ∃ x, ImmediatePred R v x ∧ relPlus R x (w (i + 1))) := by
    intro i
    rcases hw i with ⟨x, hx, hxw⟩
    rcases hx with rfl | ⟨p, hpw, hpx⟩
    · exact ⟨w i, Or.inl ⟨rfl, hxw⟩⟩
    · exact ⟨p, Or.inr ⟨hpw, x, hpx, hxw⟩⟩
  choose v hv using hex
  have hv_rel : ∀ i : ℕ, relPlus R (v i) (w (i + 1)) := by
    intro i
    rcases hv i with ⟨_, h⟩ | ⟨_, x, hpx, hxw⟩
    · exact h
    · exact relPlus_trans hpx.relPlus hxw
  have hv_step : ∀ i : ℕ, v i = v (i + 1) ∨ relPlus R (v i) (v (i + 1)) := by
    intro i
    rcases hv (i + 1) with ⟨heq, _⟩ | ⟨hpred, _⟩
    · exact Or.inr (heq ▸ hv_rel i)
    · exact eq_or_relPlus_of_relPlus_of_immediatePred hCwf hTree (hv_rel i) hpred
  have hv_even : ∀ i : ℕ, relPlus R (v (2 * i)) (v (2 * (i + 1))) := by
    intro i
    have h1 := hv_step (2 * i)
    have h2 := hv_step (2 * i + 1)
    have hidx : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
    rw [hidx]
    rcases h1 with heq1 | hlt1
    · rcases h2 with heq2 | hlt2
      · exfalso
        rcases hv (2 * i + 1) with ⟨hvw, _⟩ | ⟨_, x, hpx, hxw⟩
        · have : relPlus R (v (2 * i)) (v (2 * i)) := by
            simpa [heq1, hvw] using hv_rel (2 * i)
          exact hCwf.relPlus_irrefl _ this
        · have hx_bet : relPlus R (v (2 * i + 1 + 1)) x ∧ relPlus R x (w (2 * i + 1 + 1)) :=
            ⟨heq2 ▸ hpx.relPlus, hxw⟩
          rcases hv (2 * i + 1 + 1) with ⟨hvw2, _⟩ | ⟨hpred2, _⟩
          · exact hCwf.relPlus_irrefl _ (relPlus_trans hx_bet.1 (hvw2 ▸ hx_bet.2))
          · exact hpred2.2 ⟨x, hx_bet⟩
      · exact heq1 ▸ hlt2
    · rcases h2 with heq2 | hlt2
      · exact heq2 ▸ hlt1
      · exact relPlus_trans hlt1 hlt2
  exact (isConverseWellFounded_iff_no_inf_chain (relPlus R)).mp hCwf.transGen
    ⟨fun i ↦ v (2 * i), hv_even⟩

end AccessibilityTrees

/-! ### Unimodal provability pre-models and provability models (§3, Definition 3.1) -/

section ProvabilityModels

/-- A unimodal provability pre-model over world type `W` and propositional atoms `P`: a nonempty
Kripke model together with a propositional theory assigned to each world. -/
structure ProvabilityPreModel (W : Type*) (P : Type*) where
  /-- Nonemptiness of the set of worlds. -/
  nonempty : Nonempty W
  /-- Accessibility relation on worlds stored as a set of ordered pairs. -/
  relSet : Set (W × W)
  /-- Propositional theory assigned to each world. -/
  theory : W → PropTheory (UnimodalFormula P)
  /-- Valuation of propositional variables. -/
  val : P → Set W

/-- A unimodal formula is purely modal if every propositional variable lies in the scope of a
`box` modality. -/
@[expose] def IsPurelyModal {P : Type*} : UnimodalFormula P → Prop
  | .var _ => False
  | .bot => True
  | .imp φ ψ => IsPurelyModal φ ∧ IsPurelyModal ψ
  | .box _ => True

section PurelyModal

variable {P : Type*}

lemma isPurelyModal_def (φ : UnimodalFormula P) :
    IsPurelyModal φ = UnimodalFormula.casesOn φ (fun _ ↦ False) True
      (fun ψ χ ↦ IsPurelyModal ψ ∧ IsPurelyModal χ) (fun _ ↦ True) := by
  cases φ <;> rfl
@[simp, grind =] lemma isPurelyModal_var (p : P) : IsPurelyModal (var p) ↔ False := Iff.rfl
@[simp, grind =] lemma isPurelyModal_bot :
    IsPurelyModal (bot : UnimodalFormula P) ↔ True := Iff.rfl
@[simp, grind =] lemma isPurelyModal_imp (φ ψ : UnimodalFormula P) :
    IsPurelyModal (imp φ ψ) ↔ IsPurelyModal φ ∧ IsPurelyModal ψ := Iff.rfl
@[simp, grind =] lemma isPurelyModal_box (φ : UnimodalFormula P) :
    IsPurelyModal (box φ) ↔ True := Iff.rfl
@[simp] lemma isPurelyModal_neg (φ : UnimodalFormula P) :
    IsPurelyModal φ.neg ↔ IsPurelyModal φ := by rw [neg_def]; simp
@[simp] lemma isPurelyModal_top : IsPurelyModal (top : UnimodalFormula P) ↔ True := by
  rw [top_def]; simp
@[simp] lemma isPurelyModal_or (φ ψ : UnimodalFormula P) :
    IsPurelyModal (φ.or ψ) ↔ IsPurelyModal φ ∧ IsPurelyModal ψ := by rw [or_def]; simp
@[simp] lemma isPurelyModal_and (φ ψ : UnimodalFormula P) :
    IsPurelyModal (φ.and ψ) ↔ IsPurelyModal φ ∧ IsPurelyModal ψ := by rw [and_def]; simp
@[simp] lemma isPurelyModal_iff (φ ψ : UnimodalFormula P) :
    IsPurelyModal (φ.iff ψ) ↔ IsPurelyModal φ ∧ IsPurelyModal ψ := by
  rw [UnimodalFormula.iff_def]; simp [and_comm]
@[simp] lemma isPurelyModal_diamond (φ : UnimodalFormula P) :
    IsPurelyModal φ.diamond ↔ True := by rw [diamond_def]; simp
@[simp] lemma isPurelyModal_conjList (l : List (UnimodalFormula P)) :
    IsPurelyModal (conjList l) ↔ ∀ φ ∈ l, IsPurelyModal φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
@[simp] lemma isPurelyModal_disjList (l : List (UnimodalFormula P)) :
    IsPurelyModal (disjList l) ↔ ∀ φ ∈ l, IsPurelyModal φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

theorem isPurelyModal_boxIter_succ (n : ℕ) (φ : UnimodalFormula P) :
    IsPurelyModal (boxIter (n + 1) φ) := by simp

/-- A unimodal formula is purely modal iff it has no unboxed propositional variables. -/
theorem isPurelyModal_iff_unboxedVars_eq_empty [DecidableEq P] (φ : UnimodalFormula P) :
    IsPurelyModal φ ↔ unboxedVars φ = ∅ := by
  induction φ with
  | var _ | bot | box _ => simp
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end PurelyModal

namespace ProvabilityPreModel

variable {W P : Type*}

/-- Accessibility relation `w ⊏ u` of a provability pre-model `M`. -/
@[expose] def rel (M : ProvabilityPreModel W P) (w u : W) : Prop :=
  (w, u) ∈ M.relSet

/-- A world `w` is accessible (`w ∈ W^⊏`) if it has an `M.rel`-predecessor. -/
@[expose] def Accessible (M : ProvabilityPreModel W P) (w : W) : Prop := ∃ u, M.rel u w
lemma accessible_def (M : ProvabilityPreModel W P) (w : W) :
    M.Accessible w = ∃ u, M.rel u w := rfl
@[simp, grind =] lemma accessible_iff {M : ProvabilityPreModel W P} {w : W} :
    M.Accessible w ↔ ∃ u, M.rel u w := Iff.rfl

/-- Satisfaction `M, w ||⊨ φ` of a unimodal formula `φ` at world `w` in a provability
pre-model `M`. -/
@[expose] def Satisfies (M : ProvabilityPreModel W P) : W → UnimodalFormula P → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .imp φ ψ => M.Satisfies w φ → M.Satisfies w ψ
  | w, .box φ => ∀ u, M.rel w u → (M.theory u).Proves φ

lemma satisfies_def (M : ProvabilityPreModel W P) (w : W) (φ : UnimodalFormula P) :
    M.Satisfies w φ = UnimodalFormula.casesOn φ (fun p ↦ w ∈ M.val p) False
      (fun ψ χ ↦ M.Satisfies w ψ → M.Satisfies w χ)
      (fun ψ ↦ ∀ u, M.rel w u → (M.theory u).Proves ψ) := by
  cases φ with
  | var p => exact Eq.refl (w ∈ M.val p)
  | bot => rfl
  | imp _ _ => rfl
  | box _ => rfl
@[simp, grind =] lemma satisfies_var (M : ProvabilityPreModel W P) (w : W) (p : P) :
    M.Satisfies w (var p) ↔ w ∈ M.val p := Iff.rfl
@[simp, grind =] lemma satisfies_bot (M : ProvabilityPreModel W P) (w : W) :
    M.Satisfies w bot ↔ False := Iff.rfl
@[simp, grind =] lemma satisfies_imp (M : ProvabilityPreModel W P) (w : W)
    (φ ψ : UnimodalFormula P) :
    M.Satisfies w (imp φ ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := Iff.rfl
@[simp, grind =] lemma satisfies_box (M : ProvabilityPreModel W P) (w : W)
    (φ : UnimodalFormula P) :
    M.Satisfies w (box φ) ↔ ∀ u, M.rel w u → (M.theory u).Proves φ := Iff.rfl
@[simp, grind =] lemma satisfies_neg (M : ProvabilityPreModel W P) (w : W)
    (φ : UnimodalFormula P) : M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := by rw [neg_def]; simp
@[simp, grind =] lemma satisfies_top (M : ProvabilityPreModel W P) (w : W) :
    M.Satisfies w top ↔ True := by rw [top_def]; simp
@[simp, grind =] lemma satisfies_or (M : ProvabilityPreModel W P) (w : W)
    (φ ψ : UnimodalFormula P) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  rw [or_def]; simp [Classical.or_iff_not_imp_left]
@[simp, grind =] lemma satisfies_and (M : ProvabilityPreModel W P) (w : W)
    (φ ψ : UnimodalFormula P) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by rw [and_def]; simp
@[simp, grind =] lemma satisfies_iff_connective (M : ProvabilityPreModel W P) (w : W)
    (φ ψ : UnimodalFormula P) :
    M.Satisfies w (φ.iff ψ) ↔ (M.Satisfies w φ ↔ M.Satisfies w ψ) := by
  rw [UnimodalFormula.iff_def]; simp [iff_iff_implies_and_implies]
@[simp, grind =] lemma satisfies_diamond (M : ProvabilityPreModel W P) (w : W)
    (φ : UnimodalFormula P) :
    M.Satisfies w φ.diamond ↔ ∃ u, M.rel w u ∧ ¬ (M.theory u).Proves φ.neg := by
  rw [diamond_def]; simp
@[simp, grind =] lemma satisfies_boxdot (M : ProvabilityPreModel W P) (w : W)
    (φ : UnimodalFormula P) :
    M.Satisfies w φ.boxdot ↔ M.Satisfies w φ ∧ ∀ u, M.rel w u → (M.theory u).Proves φ := by
  rw [boxdot_def]; simp
@[simp, grind =] lemma satisfies_conjList (M : ProvabilityPreModel W P) (w : W)
    (l : List (UnimodalFormula P)) :
    M.Satisfies w (conjList l) ↔ ∀ φ ∈ l, M.Satisfies w φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
@[simp, grind =] lemma satisfies_disjList (M : ProvabilityPreModel W P) (w : W)
    (l : List (UnimodalFormula P)) :
    M.Satisfies w (disjList l) ↔ ∃ φ ∈ l, M.Satisfies w φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

/-- Classical propositional derivability is sound for satisfaction at any world of a provability
pre-model. -/
theorem satisfies_of_derivesCL (M : ProvabilityPreModel W P) (w : W)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (hd : DerivesCL Γ φ) (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) : M.Satisfies w φ := by
  classical
  have heval : ∀ χ : UnimodalFormula P,
      propEval (fun p ↦ decide (w ∈ M.val p))
        (fun ψ ↦ decide (∀ u, M.rel w u → (M.theory u).Proves ψ)) χ = true ↔
        M.Satisfies w χ := by
    intro χ
    induction χ with
    | var _ | bot | box _ => simp
    | imp ψ θ ih₁ ih₂ =>
      simp only [propEval_imp, Bool.or_eq_true, Bool.not_eq_true', satisfies_imp]
      rw [← ih₁, ← ih₂]
      cases propEval (fun p ↦ decide (w ∈ M.val p))
        (fun ψ ↦ decide (∀ u, M.rel w u → (M.theory u).Proves ψ)) ψ <;> simp
  rw [← heval φ]
  exact hd.propEval_eq_true _ _ (fun ψ hψ ↦ (heval ψ).mpr (hΓ ψ hψ))

/-- Every classical propositional tautology holds at every world of every provability
pre-model. -/
theorem satisfies_of_isTautology (M : ProvabilityPreModel W P) (w : W)
    {φ : UnimodalFormula P} (ht : IsTautology φ) : M.Satisfies w φ :=
  M.satisfies_of_derivesCL w ht (fun _ h ↦ False.elim h)

/-- Satisfaction of a purely modal formula at `w` depends only on the theories at
`M.rel`-successors of `w` up to theory equivalence. -/
theorem satisfies_congr_of_isPurelyModal {M₁ M₂ : ProvabilityPreModel W P} {w : W}
    (hrel : ∀ u, M₁.rel w u ↔ M₂.rel w u)
    (htheory : ∀ u, M₁.rel w u → (M₁.theory u).TheoryEquiv (M₂.theory u))
    {φ : UnimodalFormula P} (hφ : IsPurelyModal φ) :
    M₁.Satisfies w φ ↔ M₂.Satisfies w φ := by
  induction φ with
  | var _ => exact False.elim hφ
  | bot => simp
  | imp ψ χ ih₁ ih₂ => simp [ih₁ hφ.1, ih₂ hφ.2]
  | box ψ =>
    simp only [satisfies_box]
    exact ⟨fun h u hu₂ ↦ (htheory u ((hrel u).mpr hu₂)).1 ψ (h u ((hrel u).mpr hu₂)),
      fun h u hu₁ ↦ (htheory u hu₁).2 ψ (h u ((hrel u).mp hu₁))⟩

/-- Persistent satisfaction `M, w ||⊨⁺ φ`: some `u ⊏ w` satisfies `φ` at every `v ⊐⁺ u`. -/
@[expose] def SatisfiesPlus (M : ProvabilityPreModel W P) (w : W) (φ : UnimodalFormula P) : Prop :=
  ∃ u, M.rel u w ∧ ∀ v, relPlus M.rel u v → M.Satisfies v φ
lemma satisfiesPlus_def (M : ProvabilityPreModel W P) (w : W) (φ : UnimodalFormula P) :
    M.SatisfiesPlus w φ = ∃ u, M.rel u w ∧ ∀ v, relPlus M.rel u v → M.Satisfies v φ := rfl
@[simp, grind =] lemma satisfiesPlus_iff {M : ProvabilityPreModel W P} {w : W}
    {φ : UnimodalFormula P} :
    M.SatisfiesPlus w φ ↔ ∃ u, M.rel u w ∧ ∀ v, relPlus M.rel u v → M.Satisfies v φ := Iff.rfl

theorem SatisfiesPlus.accessible {M : ProvabilityPreModel W P} {w : W} {φ : UnimodalFormula P}
    (h : M.SatisfiesPlus w φ) : M.Accessible w := let ⟨u, huw, _⟩ := h; ⟨u, huw⟩
theorem SatisfiesPlus.satisfies {M : ProvabilityPreModel W P} {w : W} {φ : UnimodalFormula P}
    (h : M.SatisfiesPlus w φ) : M.Satisfies w φ :=
  let ⟨_, huw, hall⟩ := h; hall w (relPlus_single huw)

/-- Modal completeness: every purely modal formula with `M, w ||⊨⁺ φ` is provable at `w`. -/
@[expose] def IsModalComplete (M : ProvabilityPreModel W P) : Prop :=
  ∀ w φ, IsPurelyModal φ → M.SatisfiesPlus w φ → (M.theory w).Proves φ
lemma isModalComplete_def (M : ProvabilityPreModel W P) :
    M.IsModalComplete =
      ∀ w φ, IsPurelyModal φ → M.SatisfiesPlus w φ → (M.theory w).Proves φ := rfl
lemma isModalComplete_iff {M : ProvabilityPreModel W P} :
    M.IsModalComplete ↔
      ∀ w φ, IsPurelyModal φ → M.SatisfiesPlus w φ → (M.theory w).Proves φ := Iff.rfl

/-- Classicality: the theory at every accessible world is classical. -/
@[expose] def IsClassic (M : ProvabilityPreModel W P) : Prop :=
  ∀ w, M.Accessible w → (M.theory w).IsClassic
lemma isClassic_def (M : ProvabilityPreModel W P) :
    M.IsClassic = ∀ w, M.Accessible w → (M.theory w).IsClassic := rfl
lemma isClassic_iff {M : ProvabilityPreModel W P} :
    M.IsClassic ↔ ∀ w, M.Accessible w → (M.theory w).IsClassic := Iff.rfl

/-- A provability model (under the standing classicality convention) is a classical and modally
complete provability pre-model. -/
@[expose] def IsProvabilityModel (M : ProvabilityPreModel W P) : Prop :=
  M.IsClassic ∧ M.IsModalComplete
lemma isProvabilityModel_def (M : ProvabilityPreModel W P) :
    M.IsProvabilityModel = (M.IsClassic ∧ M.IsModalComplete) := rfl
lemma isProvabilityModel_iff {M : ProvabilityPreModel W P} :
    M.IsProvabilityModel ↔ M.IsClassic ∧ M.IsModalComplete := Iff.rfl

/-- Logical property of necessitation: every accessible world's theory has necessitation. -/
@[expose] def HasNec (M : ProvabilityPreModel W P) : Prop :=
  ∀ w, M.Accessible w → (M.theory w).HasNec
lemma hasNec_def (M : ProvabilityPreModel W P) :
    M.HasNec = ∀ w, M.Accessible w → (M.theory w).HasNec := rfl
lemma hasNec_iff {M : ProvabilityPreModel W P} :
    M.HasNec ↔ ∀ w, M.Accessible w → (M.theory w).HasNec := Iff.rfl

/-- Logical property of Löb's rule: every accessible world's theory has Löb's rule. -/
@[expose] def HasLoebRule (M : ProvabilityPreModel W P) : Prop :=
  ∀ w, M.Accessible w → (M.theory w).HasLoeb
lemma hasLoebRule_def (M : ProvabilityPreModel W P) :
    M.HasLoebRule = ∀ w, M.Accessible w → (M.theory w).HasLoeb := rfl
lemma hasLoebRule_iff {M : ProvabilityPreModel W P} :
    M.HasLoebRule ↔ ∀ w, M.Accessible w → (M.theory w).HasLoeb := Iff.rfl

/-- Local completeness: at every accessible world `w`, `M, w ||⊨⁺ φ` implies `M.theory w ⊢ φ`. -/
@[expose] def IsLocallyComplete (M : ProvabilityPreModel W P) : Prop :=
  ∀ w φ, M.Accessible w → M.SatisfiesPlus w φ → (M.theory w).Proves φ
lemma isLocallyComplete_def (M : ProvabilityPreModel W P) :
    M.IsLocallyComplete =
      ∀ w φ, M.Accessible w → M.SatisfiesPlus w φ → (M.theory w).Proves φ := rfl
lemma isLocallyComplete_iff {M : ProvabilityPreModel W P} :
    M.IsLocallyComplete ↔
      ∀ w φ, M.Accessible w → M.SatisfiesPlus w φ → (M.theory w).Proves φ := Iff.rfl

theorem IsLocallyComplete.isModalComplete {M : ProvabilityPreModel W P}
    (h : M.IsLocallyComplete) : M.IsModalComplete :=
  fun w φ _ hplus ↦ h w φ hplus.accessible hplus

/-- Local soundness: at every accessible world `w`, `M.theory w ⊢ φ` implies `M, w ||⊨ φ`. -/
@[expose] def IsLocallySound (M : ProvabilityPreModel W P) : Prop :=
  ∀ w φ, M.Accessible w → (M.theory w).Proves φ → M.Satisfies w φ
lemma isLocallySound_def (M : ProvabilityPreModel W P) :
    M.IsLocallySound = ∀ w φ, M.Accessible w → (M.theory w).Proves φ → M.Satisfies w φ := rfl
lemma isLocallySound_iff {M : ProvabilityPreModel W P} :
    M.IsLocallySound ↔ ∀ w φ, M.Accessible w → (M.theory w).Proves φ → M.Satisfies w φ := Iff.rfl

/-- Validity `M ||⊨ φ` of a formula `φ` across all worlds of `M`. -/
@[expose] def Valid (M : ProvabilityPreModel W P) (φ : UnimodalFormula P) : Prop :=
  ∀ w, M.Satisfies w φ
lemma valid_def (M : ProvabilityPreModel W P) (φ : UnimodalFormula P) :
    M.Valid φ = ∀ w, M.Satisfies w φ := rfl
@[simp, grind =] lemma valid_iff {M : ProvabilityPreModel W P} {φ : UnimodalFormula P} :
    M.Valid φ ↔ ∀ w, M.Satisfies w φ := Iff.rfl

theorem Valid.satisfiesPlus {M : ProvabilityPreModel W P} {φ : UnimodalFormula P}
    (hvalid : M.Valid φ) {w : W} (hw : M.Accessible w) : M.SatisfiesPlus w φ :=
  let ⟨u, huw⟩ := hw; ⟨u, huw, fun v _ ↦ hvalid v⟩

/-- If a purely modal formula `φ` is valid in a provability model `M`, then `φ` is provable in the
theory of every accessible world. -/
theorem IsProvabilityModel.proves_of_valid_of_isPurelyModal {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) {φ : UnimodalFormula P} (hφ : IsPurelyModal φ)
    (hvalid : M.Valid φ) {w : W} (hw : M.Accessible w) : (M.theory w).Proves φ :=
  hM.2 w φ hφ (hvalid.satisfiesPlus hw)

/-- Submodel relation `M₁ ⊆ M₂`: same frame and valuation, and pointwise theory inclusion. -/
@[expose] def IsSubmodel (M₁ M₂ : ProvabilityPreModel W P) : Prop :=
  M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧ ∀ w, (M₁.theory w).TheorySub (M₂.theory w)
lemma isSubmodel_def (M₁ M₂ : ProvabilityPreModel W P) :
    M₁.IsSubmodel M₂ =
      (M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧ ∀ w, (M₁.theory w).TheorySub (M₂.theory w)) := rfl
lemma isSubmodel_iff {M₁ M₂ : ProvabilityPreModel W P} :
    M₁.IsSubmodel M₂ ↔
      M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧ ∀ w, (M₁.theory w).TheorySub (M₂.theory w) := Iff.rfl

theorem IsSubmodel.refl (M : ProvabilityPreModel W P) : M.IsSubmodel M :=
  ⟨rfl, rfl, fun w ↦ PropTheory.TheorySub.refl (M.theory w)⟩
theorem IsSubmodel.trans {M₁ M₂ M₃ : ProvabilityPreModel W P}
    (h₁₂ : M₁.IsSubmodel M₂) (h₂₃ : M₂.IsSubmodel M₃) : M₁.IsSubmodel M₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun w ↦ (h₁₂.2.2 w).trans (h₂₃.2.2 w)⟩

/-- l-isomorphism: same frame and valuation, and pointwise theory equivalence. -/
@[expose] def IsLIsomorphic (M₁ M₂ : ProvabilityPreModel W P) : Prop :=
  M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧ ∀ w, (M₁.theory w).TheoryEquiv (M₂.theory w)
lemma isLIsomorphic_def (M₁ M₂ : ProvabilityPreModel W P) :
    M₁.IsLIsomorphic M₂ =
      (M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧ ∀ w, (M₁.theory w).TheoryEquiv (M₂.theory w)) := rfl
lemma isLIsomorphic_iff {M₁ M₂ : ProvabilityPreModel W P} :
    M₁.IsLIsomorphic M₂ ↔
      M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧ ∀ w, (M₁.theory w).TheoryEquiv (M₂.theory w) := Iff.rfl

theorem isLIsomorphic_iff_isSubmodel_and {M₁ M₂ : ProvabilityPreModel W P} :
    M₁.IsLIsomorphic M₂ ↔ M₁.IsSubmodel M₂ ∧ M₂.IsSubmodel M₁ :=
  ⟨fun ⟨hr, hv, ht⟩ ↦ ⟨⟨hr, hv, fun w ↦ (ht w).1⟩, ⟨hr.symm, hv.symm, fun w ↦ (ht w).2⟩⟩,
    fun ⟨⟨hr, hv, h12⟩, ⟨_, _, h21⟩⟩ ↦ ⟨hr, hv, fun w ↦ ⟨h12 w, h21 w⟩⟩⟩

theorem IsLIsomorphic.refl (M : ProvabilityPreModel W P) : M.IsLIsomorphic M :=
  ⟨rfl, rfl, fun w ↦ PropTheory.TheoryEquiv.refl (M.theory w)⟩
theorem IsLIsomorphic.symm {M₁ M₂ : ProvabilityPreModel W P} (h : M₁.IsLIsomorphic M₂) :
    M₂.IsLIsomorphic M₁ := ⟨h.1.symm, h.2.1.symm, fun w ↦ (h.2.2 w).symm⟩
theorem IsLIsomorphic.trans {M₁ M₂ M₃ : ProvabilityPreModel W P}
    (h₁₂ : M₁.IsLIsomorphic M₂) (h₂₃ : M₂.IsLIsomorphic M₃) : M₁.IsLIsomorphic M₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun w ↦ (h₁₂.2.2 w).trans (h₂₃.2.2 w)⟩

theorem IsLIsomorphic.accessible_iff {M₁ M₂ : ProvabilityPreModel W P}
    (h : M₁.IsLIsomorphic M₂) (w : W) : M₁.Accessible w ↔ M₂.Accessible w := by
  simp [Accessible, h.1]

/-- l-isomorphic pre-models satisfy the exact same formulas at every world. -/
theorem IsLIsomorphic.satisfies_iff {M₁ M₂ : ProvabilityPreModel W P}
    (h : M₁.IsLIsomorphic M₂) (w : W) (φ : UnimodalFormula P) :
    M₁.Satisfies w φ ↔ M₂.Satisfies w φ := by
  induction φ with
  | var _ => simp [h.2.1]
  | bot => simp
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box ψ =>
    simp only [satisfies_box, h.1]
    exact ⟨fun hs u hu ↦ (h.2.2 u).1 ψ (hs u hu), fun hs u hu ↦ (h.2.2 u).2 ψ (hs u hu)⟩

theorem IsLIsomorphic.satisfiesPlus_iff {M₁ M₂ : ProvabilityPreModel W P}
    (h : M₁.IsLIsomorphic M₂) (w : W) (φ : UnimodalFormula P) :
    M₁.SatisfiesPlus w φ ↔ M₂.SatisfiesPlus w φ := by
  simp [SatisfiesPlus, h.1, h.satisfies_iff]

theorem IsLIsomorphic.valid_iff {M₁ M₂ : ProvabilityPreModel W P}
    (h : M₁.IsLIsomorphic M₂) (φ : UnimodalFormula P) : M₁.Valid φ ↔ M₂.Valid φ := by
  simp [Valid, h.satisfies_iff]

theorem IsLIsomorphic.isProvabilityModel_iff {M₁ M₂ : ProvabilityPreModel W P}
    (h : M₁.IsLIsomorphic M₂) : M₁.IsProvabilityModel ↔ M₂.IsProvabilityModel :=
  ⟨fun ⟨hc, hm⟩ ↦ ⟨fun w hw ↦ (hc w ((h.accessible_iff w).mpr hw)).of_theoryEquiv (h.2.2 w),
      fun w φ hφ hp ↦ (h.2.2 w).1 φ (hm w φ hφ ((h.satisfiesPlus_iff w φ).mpr hp))⟩,
    fun ⟨hc, hm⟩ ↦ ⟨fun w hw ↦ (hc w ((h.accessible_iff w).mp hw)).of_theoryEquiv (h.2.2 w).symm,
      fun w φ hφ hp ↦ (h.2.2 w).2 φ (hm w φ hφ ((h.satisfiesPlus_iff w φ).mp hp))⟩⟩

theorem IsLIsomorphic.hasNec_iff {M₁ M₂ : ProvabilityPreModel W P}
    (h : M₁.IsLIsomorphic M₂) : M₁.HasNec ↔ M₂.HasNec :=
  ⟨fun hn w hw ↦ (hn w ((h.accessible_iff w).mpr hw)).of_theoryEquiv (h.2.2 w),
    fun hn w hw ↦ (hn w ((h.accessible_iff w).mp hw)).of_theoryEquiv (h.2.2 w).symm⟩

theorem IsLIsomorphic.hasLoebRule_iff {M₁ M₂ : ProvabilityPreModel W P}
    (h : M₁.IsLIsomorphic M₂) : M₁.HasLoebRule ↔ M₂.HasLoebRule :=
  ⟨fun hl w hw ↦ (hl w ((h.accessible_iff w).mpr hw)).of_theoryEquiv (h.2.2 w),
    fun hl w hw ↦ (hl w ((h.accessible_iff w).mp hw)).of_theoryEquiv (h.2.2 w).symm⟩

/-- A provability pre-model is bi-finite if `W` is finite and every world has finitely many axioms
and no inference rules. -/
@[expose] def IsBiFinite (M : ProvabilityPreModel W P) : Prop :=
  Finite W ∧ ∀ w, (M.theory w).axioms.Finite ∧ (M.theory w).rules = ∅
lemma isBiFinite_def (M : ProvabilityPreModel W P) :
    M.IsBiFinite = (Finite W ∧ ∀ w, (M.theory w).axioms.Finite ∧ (M.theory w).rules = ∅) := rfl
lemma isBiFinite_iff {M : ProvabilityPreModel W P} :
    M.IsBiFinite ↔ Finite W ∧ ∀ w, (M.theory w).axioms.Finite ∧ (M.theory w).rules = ∅ := Iff.rfl

theorem IsBiFinite.finite_theorems {M : ProvabilityPreModel W P} (h : M.IsBiFinite) (w : W) :
    {φ | (M.theory w).Proves φ}.Finite := by
  have heq : {φ | (M.theory w).Proves φ} = (M.theory w).axioms := by
    ext φ; exact PropTheory.proves_iff_of_rules_empty (h.2 w).2
  rw [heq]; exact (h.2 w).1

end ProvabilityPreModel

/-! ### Local semantic consequence, soundness, and completeness -/

section Semantics

variable {W P : Type*}

/-- Local semantic consequence `Γ ||⊨_𝔓 φ` with respect to a class `𝔓` of provability
pre-models. -/
@[expose] def LocalConsequence (𝔓 : Set (ProvabilityPreModel W P))
    (Γ : Set (UnimodalFormula P)) (φ : UnimodalFormula P) : Prop :=
  ∀ M ∈ 𝔓, ∀ w, (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ
lemma localConsequence_def (𝔓 : Set (ProvabilityPreModel W P))
    (Γ : Set (UnimodalFormula P)) (φ : UnimodalFormula P) :
    LocalConsequence 𝔓 Γ φ =
      ∀ M ∈ 𝔓, ∀ w, (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ := rfl
lemma localConsequence_iff {𝔓 : Set (ProvabilityPreModel W P)}
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} :
    LocalConsequence 𝔓 Γ φ ↔
      ∀ M ∈ 𝔓, ∀ w, (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ := Iff.rfl

theorem localConsequence_empty_iff (𝔓 : Set (ProvabilityPreModel W P)) (φ : UnimodalFormula P) :
    LocalConsequence 𝔓 ∅ φ ↔ ∀ M ∈ 𝔓, M.Valid φ := by
  simp [LocalConsequence, ProvabilityPreModel.Valid]

/-- Soundness of a unimodal theory `T` for a class `𝔓` of provability pre-models. -/
@[expose] def IsSoundFor (T : PropTheory (UnimodalFormula P))
    (𝔓 : Set (ProvabilityPreModel W P)) : Prop :=
  ∀ M ∈ 𝔓, ∀ φ, T.Proves φ → M.Valid φ
lemma isSoundFor_def (T : PropTheory (UnimodalFormula P)) (𝔓 : Set (ProvabilityPreModel W P)) :
    IsSoundFor T 𝔓 = ∀ M ∈ 𝔓, ∀ φ, T.Proves φ → M.Valid φ := rfl
lemma isSoundFor_iff {T : PropTheory (UnimodalFormula P)} {𝔓 : Set (ProvabilityPreModel W P)} :
    IsSoundFor T 𝔓 ↔ ∀ M ∈ 𝔓, ∀ φ, T.Proves φ → M.Valid φ := Iff.rfl

/-- Completeness of a unimodal theory `T` for a class `𝔓` of provability pre-models. -/
@[expose] def IsCompleteFor (T : PropTheory (UnimodalFormula P))
    (𝔓 : Set (ProvabilityPreModel W P)) : Prop :=
  ∀ φ, (∀ M ∈ 𝔓, M.Valid φ) → T.Proves φ
lemma isCompleteFor_def (T : PropTheory (UnimodalFormula P))
    (𝔓 : Set (ProvabilityPreModel W P)) :
    IsCompleteFor T 𝔓 = ∀ φ, (∀ M ∈ 𝔓, M.Valid φ) → T.Proves φ := rfl
lemma isCompleteFor_iff {T : PropTheory (UnimodalFormula P)} {𝔓 : Set (ProvabilityPreModel W P)} :
    IsCompleteFor T 𝔓 ↔ ∀ φ, (∀ M ∈ 𝔓, M.Valid φ) → T.Proves φ := Iff.rfl

/-- Strong completeness of a unimodal theory `T` for a class `𝔓` of provability pre-models under
local semantic consequence. -/
@[expose] def IsStronglyCompleteFor (T : PropTheory (UnimodalFormula P))
    (𝔓 : Set (ProvabilityPreModel W P)) : Prop :=
  ∀ Γ φ, LocalConsequence 𝔓 Γ φ → T.Derives Γ φ
lemma isStronglyCompleteFor_def (T : PropTheory (UnimodalFormula P))
    (𝔓 : Set (ProvabilityPreModel W P)) :
    IsStronglyCompleteFor T 𝔓 = ∀ Γ φ, LocalConsequence 𝔓 Γ φ → T.Derives Γ φ := rfl
lemma isStronglyCompleteFor_iff {T : PropTheory (UnimodalFormula P)}
    {𝔓 : Set (ProvabilityPreModel W P)} :
    IsStronglyCompleteFor T 𝔓 ↔ ∀ Γ φ, LocalConsequence 𝔓 Γ φ → T.Derives Γ φ := Iff.rfl

theorem IsStronglyCompleteFor.isCompleteFor {T : PropTheory (UnimodalFormula P)}
    {𝔓 : Set (ProvabilityPreModel W P)} (h : IsStronglyCompleteFor T 𝔓) :
    IsCompleteFor T 𝔓 :=
  fun φ hval ↦ h ∅ φ ((localConsequence_empty_iff 𝔓 φ).mpr hval)

end Semantics

end ProvabilityModels

/-! ### Nontrivial `Fin 3` converse well-founded tree provability model witness -/

section NonVacuityWitness

variable {P : Type*}

/-- Rule set containing modus ponens, necessitation, and Löb's rule on unimodal formulas. -/
@[expose] def standardGLRules (P : Type*) : Set (InferenceRule (UnimodalFormula P)) :=
  {r | (∃ φ ψ, r = mpRule φ ψ) ∨ (∃ φ, r = necRule φ) ∨ (∃ φ, r = loebRule φ)}

/-- Explicit provability pre-model on `Fin 3` ordered by `(· < ·)` (`0 ⊏ 1 ⊏ 2`), where each world
`w` carries the boxdot-truth theory of `(Fin 3, <, V)` with modus ponens, necessitation, and Löb's
rule. -/
@[expose] def fin3ProvabilityModel (V : P → Set (Fin 3)) : ProvabilityPreModel (Fin 3) P where
  nonempty := ⟨0⟩
  relSet := {p | p.1 < p.2}
  theory w :=
    { axioms := {φ | UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w φ.boxdot}
      rules := standardGLRules P }
  val := V

theorem fin3ProvabilityModel_isConverseWellFounded (V : P → Set (Fin 3)) :
    IsConverseWellFounded (fin3ProvabilityModel V).rel := by
  refine IsConverseWellFounded.of_finite_trans_irrefl ?_ ?_
  · intro a b c hab hbc
    exact lt_trans (show a < b from hab) (show b < c from hbc)
  · intro a ha
    exact lt_irrefl a (show a < a from ha)

theorem fin3ProvabilityModel_isTreeRel (V : P → Set (Fin 3)) :
    IsTreeRel (fin3ProvabilityModel V).rel := by
  intro w u _ _ _
  rcases lt_trichotomy w u with hlt | rfl | hgt
  · exact Or.inr (Or.inl (relPlus_single hlt))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (relPlus_single hgt))

/-- At every world `w : Fin 3`, theoremhood in `(fin3ProvabilityModel V).theory w` coincides with
Kripke satisfaction of `φ.boxdot` at `w`. -/
theorem fin3ProvabilityModel_proves_iff (V : P → Set (Fin 3)) (w : Fin 3)
    (φ : UnimodalFormula P) :
    ((fin3ProvabilityModel V).theory w).Proves φ ↔
      UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w φ.boxdot := by
  refine PropTheory.proves_iff_mem_axioms_of_closed ?_
  intro r hr hprem
  rcases hr with ⟨ψ, χ, rfl⟩ | ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
  · have hψ : UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w ψ.boxdot :=
      hprem ψ (by simp)
    have himp : UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w (ψ.imp χ).boxdot :=
      hprem (ψ.imp χ) (by simp)
    change UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w χ.boxdot
    simp only [satisfies_boxdot, satisfies_imp] at hψ himp ⊢
    exact ⟨himp.1 hψ.1, fun u hu ↦ himp.2 u hu (hψ.2 u hu)⟩
  · have hψ : UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w ψ.boxdot :=
      hprem ψ (by simp)
    change UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w ψ.box.boxdot
    simp only [satisfies_boxdot, satisfies_box] at hψ ⊢
    exact ⟨hψ.2, fun u hu v hv ↦ hψ.2 v (lt_trans hu hv)⟩
  · have hloeb :
        UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w ((ψ.box).imp ψ).boxdot :=
      hprem ((ψ.box).imp ψ) (by simp)
    change UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w ψ.boxdot
    simp only [satisfies_boxdot, satisfies_imp, satisfies_box] at hloeb ⊢
    have hge : ∀ x : Fin 3, w ≤ x →
        UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V x ψ := by
      intro x
      refine WellFounded.induction
        (C := fun x ↦ w ≤ x → UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V x ψ)
        (fin3ProvabilityModel_isConverseWellFounded V) x ?_
      intro x ih hwx
      have hbox : ∀ y : Fin 3, x < y →
          UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V y ψ :=
        fun y hxy ↦ ih y hxy (le_of_lt (lt_of_le_of_lt hwx hxy))
      rcases eq_or_lt_of_le hwx with rfl | hlt
      · exact hloeb.1 hbox
      · exact hloeb.2 x hlt hbox
    exact ⟨hge w le_rfl, fun u hu ↦ hge u (le_of_lt hu)⟩

/-- Satisfaction in `fin3ProvabilityModel V` coincides with Kripke satisfaction on
`(Fin 3, <, V)`. -/
theorem fin3ProvabilityModel_satisfies_iff (V : P → Set (Fin 3)) (w : Fin 3)
    (φ : UnimodalFormula P) :
    (fin3ProvabilityModel V).Satisfies w φ ↔
      UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box ψ =>
    simp only [ProvabilityPreModel.satisfies_box, fin3ProvabilityModel_proves_iff,
      satisfies_boxdot, satisfies_box]
    change (∀ u : Fin 3, w < u →
        UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V u ψ ∧
        ∀ v : Fin 3, u < v → UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V v ψ) ↔
      ∀ u : Fin 3, w < u → UnimodalFormula.satisfies ((· < ·) : Fin 3 → Fin 3 → Prop) V u ψ
    exact ⟨fun h u hu ↦ (h u hu).1, fun h u hu ↦ ⟨h u hu, fun v hv ↦ h v (lt_trans hu hv)⟩⟩

theorem fin3ProvabilityModel_hasNec (V : P → Set (Fin 3)) :
    (fin3ProvabilityModel V).HasNec :=
  fun _ _ ↦ PropTheory.hasNec_of_necRule_mem (fun φ ↦ Or.inr (Or.inl ⟨φ, rfl⟩))

theorem fin3ProvabilityModel_hasLoebRule (V : P → Set (Fin 3)) :
    (fin3ProvabilityModel V).HasLoebRule :=
  fun _ _ ↦ PropTheory.hasLoeb_of_loebRule_mem (fun φ ↦ Or.inr (Or.inr ⟨φ, rfl⟩))

theorem fin3ProvabilityModel_isProvabilityModel (V : P → Set (Fin 3)) :
    (fin3ProvabilityModel V).IsProvabilityModel := by
  constructor
  · intro w _
    refine ⟨PropTheory.hasMP_of_mpRule_mem (fun φ ψ ↦ Or.inl ⟨φ, ψ, rfl⟩), fun φ ht ↦ ?_⟩
    rw [fin3ProvabilityModel_proves_iff, satisfies_boxdot]
    exact ⟨ht.satisfies _ _ w, fun u _ ↦ ht.satisfies _ _ u⟩
  · intro w φ _ ⟨u, huw, hall⟩
    rw [fin3ProvabilityModel_proves_iff, satisfies_boxdot]
    refine ⟨(fin3ProvabilityModel_satisfies_iff V w φ).mp (hall w (relPlus_single huw)), ?_⟩
    intro v hwv
    exact (fin3ProvabilityModel_satisfies_iff V v φ).mp
      (hall v (relPlus_trans (relPlus_single huw) (relPlus_single hwv)))

/-- Joint non-vacuity witness: `fin3ProvabilityModel` is a nontrivial converse well-founded tree
provability model on `Fin 3` (`0 ⊏ 1 ⊏ 2`) with necessitation and Löb's rule, separating worlds
`0` and `2` by `□⊥`. -/
theorem fin3ProvabilityModel_nonvacuity (V : P → Set (Fin 3)) :
    let M := fin3ProvabilityModel V
    M.rel 0 1 ∧ M.rel 1 2 ∧ IsConverseWellFounded M.rel ∧ IsTreeRel M.rel ∧
      M.IsProvabilityModel ∧ M.HasNec ∧ M.HasLoebRule ∧
      M.Satisfies 2 (box bot) ∧ ¬ M.Satisfies 0 (box bot) := by
  refine ⟨show (0 : Fin 3) < 1 by decide, show (1 : Fin 3) < 2 by decide,
    fin3ProvabilityModel_isConverseWellFounded V, fin3ProvabilityModel_isTreeRel V,
    fin3ProvabilityModel_isProvabilityModel V, fin3ProvabilityModel_hasNec V,
    fin3ProvabilityModel_hasLoebRule V, ?_, ?_⟩
  · rw [fin3ProvabilityModel_satisfies_iff, satisfies_box]
    intro u hu; omega
  · rw [fin3ProvabilityModel_satisfies_iff, satisfies_box]
    intro h
    exact (satisfies_bot ((· < ·) : Fin 3 → Fin 3 → Prop) V 1) (h 1 (by decide))

end NonVacuityWitness

end Papers.arxiv_2510_06696
