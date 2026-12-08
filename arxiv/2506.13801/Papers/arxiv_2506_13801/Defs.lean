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

public import Papers.arxiv_2506_13801.Prerequisites.Logic.ProofTheory.MatchingLogic.Semantics
public import Papers.arxiv_2506_13801.Prerequisites.Logic.ProofTheory.MatchingLogic.Substitution

/-!
# Proof Systems and Abstract Preliminaries for Applicative Matching Logic (`arXiv:2506.13801v3`)

Defines the Hilbert-style proof systems studied in Laurenţiu Leuştean and Dafina Trufaş,
*"Matching logic -- a new axiomatization"* (`arXiv:2506.13801v3`), over the canonical shared
carriers `MatchingLogic.Pattern` and `MatchingLogic.HilbertCalculus`, together with the restricted
generalization relation for the Deduction Theorem, the singleton/existence extension, propositional
subcalculus lifting helpers, and the Appendix D results.

## Main declarations

- `Papers.arxiv_2506_13801.propGcCalculus`: common propositional Gentzen-Hilbert subcalculus
  shared by `𝒢ᶜ` and `𝒯_def` (Appendices A and C, Propositional section).
- `Papers.arxiv_2506_13801.gcCalculus`: proof system `𝒢ᶜ` for first-order applicative matching
  logic `AML` (Chapter 1 & Appendix A, `proof-system-appML-Gc.tex`).
- `Papers.arxiv_2506_13801.hCalculus`: standard Hilbert proof system `ℋ` for `AML` (Section 1.2
  & Appendix B, `proof-system-appML-now.tex`).
- `Papers.arxiv_2506_13801.tdefCalculus`: new proof system `𝒯_def` for applicative matching
  logic with definedness `AML_def` (Chapter 2 & Appendix C, `proof-system-appML-new.tex`).
- `Papers.arxiv_2506_13801.tdefCalculusAvoiding`,
  `Papers.arxiv_2506_13801.TdefProvableNoGenOnFree`: `Γ ∪ {φ}`-provability in `𝒯_def` without
  applications of `(gen)` on free variables of `φ` (`thm-deduction.tex`).
- `Papers.arxiv_2506_13801.tdefSingletonCalculus`: extension of `𝒯_def` by `(singleton-simple)`
  and `(existence)` (`membership-singleton.tex`).
- `Papers.arxiv_2506_13801.prelim_*`: all 17 Appendix D theorems, lemmas, and propositions
  (`prelim-abstractML.tex`), plus the non-transitive congruence counterexample for Theorem D.2.
-/

public section

universe u v

namespace Papers.arxiv_2506_13801

open MatchingLogic

section Calculi

variable {Sym : Type v} {V : Type u}

/-- Propositional axioms and negation notations common to `𝒢ᶜ` and `𝒯_def`
(`proof-system-appML-Gc.tex:5-64`, `proof-system-appML-new.tex:5-64`). -/
inductive IsPropGcAxiom : Pattern Sym V → Prop
  | contraction_or (φ : Pattern Sym V) : IsPropGcAxiom (.imp (.or φ φ) φ)
  | contraction_and (φ : Pattern Sym V) : IsPropGcAxiom (.imp φ (.and φ φ))
  | weakening_or (φ ψ : Pattern Sym V) : IsPropGcAxiom (.imp φ (.or φ ψ))
  | weakening_and (φ ψ : Pattern Sym V) : IsPropGcAxiom (.imp (.and φ ψ) φ)
  | permutation_or (φ ψ : Pattern Sym V) : IsPropGcAxiom (.imp (.or φ ψ) (.or ψ φ))
  | permutation_and (φ ψ : Pattern Sym V) : IsPropGcAxiom (.imp (.and φ ψ) (.and ψ φ))
  | ex_falso (φ : Pattern Sym V) : IsPropGcAxiom (.imp .bot φ)
  | lem (φ : Pattern Sym V) : IsPropGcAxiom (.or φ (.neg φ))
  | axiom_not_1 (φ : Pattern Sym V) : IsPropGcAxiom (.imp (.neg φ) (.imp φ .bot))
  | axiom_not_2 (φ : Pattern Sym V) : IsPropGcAxiom (.imp (.imp φ .bot) (.neg φ))

/-- Propositional deduction rules common to `𝒢ᶜ` and `𝒯_def`
(`proof-system-appML-Gc.tex:15-57`, `proof-system-appML-new.tex:15-57`). -/
inductive IsPropGcRule : DeductionRule Sym V → Prop
  | modus_ponens (φ ψ : Pattern Sym V) :
      IsPropGcRule ⟨[φ, .imp φ ψ], ψ⟩
  | syllogism (φ ψ χ : Pattern Sym V) :
      IsPropGcRule ⟨[.imp φ ψ, .imp ψ χ], .imp φ χ⟩
  | exportation (φ ψ χ : Pattern Sym V) :
      IsPropGcRule ⟨[.imp (.and φ ψ) χ], .imp φ (.imp ψ χ)⟩
  | importation (φ ψ χ : Pattern Sym V) :
      IsPropGcRule ⟨[.imp φ (.imp ψ χ)], .imp (.and φ ψ) χ⟩
  | expansion (φ ψ χ : Pattern Sym V) :
      IsPropGcRule ⟨[.imp φ ψ], .imp (.or χ φ) (.or χ ψ)⟩

/-- Application framing deduction rules shared by `𝒢ᶜ`, `ℋ`, and `𝒯_def`
(`proof-system-appML-Gc.tex:121-139`). -/
inductive IsAppRule : DeductionRule Sym V → Prop
  | framing_left (φ ψ χ : Pattern Sym V) :
      IsAppRule ⟨[.imp φ ψ], .imp (.app φ χ) (.app ψ χ)⟩
  | framing_right (φ ψ χ : Pattern Sym V) :
      IsAppRule ⟨[.imp φ ψ], .imp (.app χ φ) (.app χ ψ)⟩

/-- Common propositional Hilbert subcalculus shared by `𝒢ᶜ` and `𝒯_def`. -/
def propGcCalculus : HilbertCalculus Sym V where
  axioms := {φ | IsPropGcAxiom φ}
  rules := {r | IsPropGcRule r}

/-- Axiom instances (including negation notations) of the proof system `𝒢ᶜ`
(`proof-system-appML-Gc.tex`). -/
inductive IsGcAxiom : Pattern Sym V → Prop
  | prop {φ : Pattern Sym V} : IsPropGcAxiom φ → IsGcAxiom φ
  | ex_quantifier (x y : V) (φ : Pattern Sym V) :
      φ.FreeFor x y → IsGcAxiom (.imp (φ.subf x y) (.ex x φ))
  | all_quantifier (x y : V) (φ : Pattern Sym V) :
      φ.FreeFor x y → IsGcAxiom (.imp (.all x φ) (φ.subf x y))
  | prop_bot_right (φ : Pattern Sym V) : IsGcAxiom (.imp (.app φ .bot) .bot)
  | prop_bot_left (φ : Pattern Sym V) : IsGcAxiom (.imp (.app .bot φ) .bot)
  | prop_or_left (φ ψ χ : Pattern Sym V) :
      IsGcAxiom (.imp (.app (.or φ ψ) χ) (.or (.app φ χ) (.app ψ χ)))
  | prop_or_right (φ ψ χ : Pattern Sym V) :
      IsGcAxiom (.imp (.app χ (.or φ ψ)) (.or (.app χ φ) (.app χ ψ)))
  | prop_ex_left (x : V) (φ ψ : Pattern Sym V) :
      x ∉ ψ.vars → IsGcAxiom (.imp (.app (.ex x φ) ψ) (.ex x (.app φ ψ)))
  | prop_ex_right (x : V) (φ ψ : Pattern Sym V) :
      x ∉ ψ.vars → IsGcAxiom (.imp (.app ψ (.ex x φ)) (.ex x (.app ψ φ)))

/-- Deduction-rule instances of the proof system `𝒢ᶜ` (`proof-system-appML-Gc.tex`). -/
inductive IsGcRule : DeductionRule Sym V → Prop
  | prop {r : DeductionRule Sym V} : IsPropGcRule r → IsGcRule r
  | ex_rule (x : V) (φ ψ : Pattern Sym V) :
      x ∉ ψ.freeVars → IsGcRule ⟨[.imp φ ψ], .imp (.ex x φ) ψ⟩
  | all_rule (x : V) (φ ψ : Pattern Sym V) :
      x ∉ φ.freeVars → IsGcRule ⟨[.imp φ ψ], .imp φ (.all x ψ)⟩
  | app {r : DeductionRule Sym V} : IsAppRule r → IsGcRule r

/-- Proof system `𝒢ᶜ` for first-order applicative matching logic (`proof-system-appML-Gc.tex`). -/
def gcCalculus : HilbertCalculus Sym V where
  axioms := {φ | IsGcAxiom φ}
  rules := {r | IsGcRule r}

/-- Axiom instances (including connective/quantifier notations) of the proof system `ℋ`
(`proof-system-appML-now.tex`). -/
inductive IsHAxiom : Pattern Sym V → Prop
  | axiom_1 (φ ψ : Pattern Sym V) : IsHAxiom (.imp φ (.imp ψ φ))
  | axiom_2 (φ ψ χ : Pattern Sym V) :
      IsHAxiom (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | axiom_3 (φ : Pattern Sym V) : IsHAxiom (.imp (.neg (.neg φ)) φ)
  | axiom_not_1 (φ : Pattern Sym V) : IsHAxiom (.imp (.neg φ) (.imp φ .bot))
  | axiom_not_2 (φ : Pattern Sym V) : IsHAxiom (.imp (.imp φ .bot) (.neg φ))
  | axiom_or_1 (φ ψ : Pattern Sym V) : IsHAxiom (.imp (.or φ ψ) (.imp (.neg φ) ψ))
  | axiom_or_2 (φ ψ : Pattern Sym V) : IsHAxiom (.imp (.imp (.neg φ) ψ) (.or φ ψ))
  | axiom_and_1 (φ ψ : Pattern Sym V) : IsHAxiom (.imp (.and φ ψ) (.neg (.or (.neg φ) (.neg ψ))))
  | axiom_and_2 (φ ψ : Pattern Sym V) : IsHAxiom (.imp (.neg (.or (.neg φ) (.neg ψ))) (.and φ ψ))
  | ex_quantifier (x y : V) (φ : Pattern Sym V) :
      φ.FreeFor x y → IsHAxiom (.imp (φ.subf x y) (.ex x φ))
  | axiom_forall_1 (x : V) (φ : Pattern Sym V) :
      IsHAxiom (.imp (.all x φ) (.neg (.ex x (.neg φ))))
  | axiom_forall_2 (x : V) (φ : Pattern Sym V) :
      IsHAxiom (.imp (.neg (.ex x (.neg φ))) (.all x φ))
  | prop_bot_right (φ : Pattern Sym V) : IsHAxiom (.imp (.app φ .bot) .bot)
  | prop_bot_left (φ : Pattern Sym V) : IsHAxiom (.imp (.app .bot φ) .bot)
  | prop_or_left (φ ψ χ : Pattern Sym V) :
      IsHAxiom (.imp (.app (.or φ ψ) χ) (.or (.app φ χ) (.app ψ χ)))
  | prop_or_right (φ ψ χ : Pattern Sym V) :
      IsHAxiom (.imp (.app χ (.or φ ψ)) (.or (.app χ φ) (.app χ ψ)))
  | prop_ex_star_left (x : V) (φ ψ : Pattern Sym V) :
      x ∉ ψ.freeVars → IsHAxiom (.imp (.app (.ex x φ) ψ) (.ex x (.app φ ψ)))
  | prop_ex_star_right (x : V) (φ ψ : Pattern Sym V) :
      x ∉ ψ.freeVars → IsHAxiom (.imp (.app ψ (.ex x φ)) (.ex x (.app ψ φ)))

/-- Deduction-rule instances of the proof system `ℋ` (`proof-system-appML-now.tex`). -/
inductive IsHRule : DeductionRule Sym V → Prop
  | modus_ponens (φ ψ : Pattern Sym V) : IsHRule ⟨[φ, .imp φ ψ], ψ⟩
  | ex_rule (x : V) (φ ψ : Pattern Sym V) :
      x ∉ ψ.freeVars → IsHRule ⟨[.imp φ ψ], .imp (.ex x φ) ψ⟩
  | app {r : DeductionRule Sym V} : IsAppRule r → IsHRule r

/-- Proof system `ℋ` for first-order applicative matching logic (`proof-system-appML-now.tex`). -/
def hCalculus : HilbertCalculus Sym V where
  axioms := {φ | IsHAxiom φ}
  rules := {r | IsHRule r}

/-- Axiom instances (including negation/existential notations and definedness axioms) of the new
proof system `𝒯_def` (`proof-system-appML-new.tex`). -/
inductive IsTdefAxiom (defSym : Sym) : Pattern Sym V → Prop
  | prop {φ : Pattern Sym V} : IsPropGcAxiom φ → IsTdefAxiom defSym φ
  | m1 (x : V) (φ ψ : Pattern Sym V) :
      IsTdefAxiom defSym (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ)))
  | m2 (x : V) (φ : Pattern Sym V) :
      x ∉ φ.vars → IsTdefAxiom defSym (.imp φ (.all x φ))
  | m3 (x y : V) :
      y ≠ x → IsTdefAxiom defSym (.ex x (Pattern.definedEq defSym (.var x) (.var y)))
  | axiom_exists_1 (x : V) (φ : Pattern Sym V) :
      IsTdefAxiom defSym (.imp (.ex x φ) (.neg (.all x (.neg φ))))
  | axiom_exists_2 (x : V) (φ : Pattern Sym V) :
      IsTdefAxiom defSym (.imp (.neg (.all x (.neg φ))) (.ex x φ))
  | prop_or_left (φ ψ χ : Pattern Sym V) :
      IsTdefAxiom defSym (.imp (.app (.or φ ψ) χ) (.or (.app φ χ) (.app ψ χ)))
  | prop_or_right (φ ψ χ : Pattern Sym V) :
      IsTdefAxiom defSym (.imp (.app χ (.or φ ψ)) (.or (.app χ φ) (.app χ ψ)))
  | prop_ex_left (x : V) (φ ψ : Pattern Sym V) :
      x ∉ ψ.vars → IsTdefAxiom defSym (.imp (.app (.ex x φ) ψ) (.ex x (.app φ ψ)))
  | prop_ex_right (x : V) (φ ψ : Pattern Sym V) :
      x ∉ ψ.vars → IsTdefAxiom defSym (.imp (.app ψ (.ex x φ)) (.ex x (.app ψ φ)))
  | prop_def_left (φ ψ : Pattern Sym V) :
      IsTdefAxiom defSym
        (.imp (.app (Pattern.definedness defSym φ) ψ) (Pattern.definedness defSym φ))
  | prop_def_right (φ ψ : Pattern Sym V) :
      IsTdefAxiom defSym
        (.imp (.app ψ (Pattern.definedness defSym φ)) (Pattern.definedness defSym φ))
  | definedness_var (x : V) :
      IsTdefAxiom defSym (Pattern.definedness defSym (.var x))
  | imp_definedness (φ : Pattern Sym V) :
      IsTdefAxiom defSym (.imp φ (Pattern.definedness defSym φ))
  | definedness_bot_imp_bot :
      IsTdefAxiom defSym (.imp (Pattern.definedness defSym .bot) .bot)

/-- Deduction-rule instances of the proof system `𝒯_def` (`proof-system-appML-new.tex`). -/
inductive IsTdefRule : DeductionRule Sym V → Prop
  | prop {r : DeductionRule Sym V} : IsPropGcRule r → IsTdefRule r
  | gen (x : V) (φ : Pattern Sym V) : IsTdefRule ⟨[φ], .all x φ⟩
  | app {r : DeductionRule Sym V} : IsAppRule r → IsTdefRule r

/-- Proof system `𝒯_def` for applicative matching logic with definedness
(`proof-system-appML-new.tex`). -/
def tdefCalculus (defSym : Sym) : HilbertCalculus Sym V where
  axioms := {φ | IsTdefAxiom defSym φ}
  rules := {r | IsTdefRule r}

/-- Deduction-rule instances of `𝒯_def` avoiding `(gen)` on variables in `avoid : Set V`
(`thm-deduction.tex:8-14`). -/
inductive IsTdefRuleAvoiding (avoid : Set V) : DeductionRule Sym V → Prop
  | prop {r : DeductionRule Sym V} : IsPropGcRule r → IsTdefRuleAvoiding avoid r
  | gen (x : V) (φ : Pattern Sym V) : x ∉ avoid → IsTdefRuleAvoiding avoid ⟨[φ], .all x φ⟩
  | app {r : DeductionRule Sym V} : IsAppRule r → IsTdefRuleAvoiding avoid r

/-- Restricted Hilbert calculus `𝒯_def` forbidding `(gen)` on variables in `avoid`. -/
def tdefCalculusAvoiding (defSym : Sym) (avoid : Set V) : HilbertCalculus Sym V where
  axioms := {φ | IsTdefAxiom defSym φ}
  rules := {r | IsTdefRuleAvoiding avoid r}

/-- Restricted provability `Γ ∪ {φ} ⊢^* ψ` (`thm-deduction.tex:8-14`): `ψ` has a
`(Γ ∪ {φ})`-proof in `𝒯_def` with no applications of `(gen)` on any `x ∈ φ.freeVars`. -/
def TdefProvableNoGenOnFree (defSym : Sym) (Γ : Set (Pattern Sym V)) (φ ψ : Pattern Sym V) :
    Prop :=
  (tdefCalculusAvoiding defSym φ.freeVars).Provable (Γ ∪ {φ}) ψ

theorem tdefProvableNoGenOnFree_def (defSym : Sym) (Γ : Set (Pattern Sym V))
    (φ ψ : Pattern Sym V) :
    TdefProvableNoGenOnFree defSym Γ φ ψ =
      (tdefCalculusAvoiding defSym φ.freeVars).Provable (Γ ∪ {φ}) ψ := by rfl

/-- When `avoid = ∅`, `tdefCalculusAvoiding defSym ∅` coincides with `tdefCalculus defSym`. -/
@[simp, grind =]
theorem tdefCalculusAvoiding_empty (defSym : Sym) :
    tdefCalculusAvoiding (V := V) defSym ∅ = tdefCalculus defSym := by
  ext x
  · rfl
  · constructor
    · rintro (⟨h⟩ | ⟨x, φ, _⟩ | ⟨h⟩)
      · exact .prop h
      · exact .gen x φ
      · exact .app h
    · rintro (⟨h⟩ | ⟨x, φ⟩ | ⟨h⟩)
      · exact .prop h
      · exact .gen x φ (Set.notMem_empty x)
      · exact .app h

/-- Additional `(singleton-simple)` and `(existence)` axioms studied in
`membership-singleton.tex:5-9`. -/
inductive IsTdefSingletonAxiom (defSym : Sym) : Pattern Sym V → Prop
  | base {φ : Pattern Sym V} : IsTdefAxiom defSym φ → IsTdefSingletonAxiom defSym φ
  | singletons (x : V) (φ : Pattern Sym V) :
      IsTdefSingletonAxiom defSym
        (.or (.neg (Pattern.memPat defSym x φ)) (.neg (Pattern.memPat defSym x (.neg φ))))
  | existence (x : V) :
      IsTdefSingletonAxiom defSym (.ex x (.var x))

/-- Extension of `𝒯_def` by `(singleton-simple)` and `(existence)`
(`membership-singleton.tex:5-9`). -/
def tdefSingletonCalculus (defSym : Sym) : HilbertCalculus Sym V where
  axioms := {φ | IsTdefSingletonAxiom defSym φ}
  rules := {r | IsTdefRule r}

@[simp, grind =]
theorem axioms_propGcCalculus :
    (propGcCalculus (Sym := Sym) (V := V)).axioms = {φ | IsPropGcAxiom φ} := by rfl

@[simp, grind =]
theorem rules_propGcCalculus :
    (propGcCalculus (Sym := Sym) (V := V)).rules = {r | IsPropGcRule r} := by rfl

@[simp, grind =]
theorem axioms_gcCalculus :
    (gcCalculus (Sym := Sym) (V := V)).axioms = {φ | IsGcAxiom φ} := by rfl

@[simp, grind =]
theorem rules_gcCalculus :
    (gcCalculus (Sym := Sym) (V := V)).rules = {r | IsGcRule r} := by rfl

@[simp, grind =]
theorem axioms_hCalculus :
    (hCalculus (Sym := Sym) (V := V)).axioms = {φ | IsHAxiom φ} := by rfl

@[simp, grind =]
theorem rules_hCalculus :
    (hCalculus (Sym := Sym) (V := V)).rules = {r | IsHRule r} := by rfl

@[simp, grind =]
theorem axioms_tdefCalculus (defSym : Sym) :
    (tdefCalculus (V := V) defSym).axioms = {φ | IsTdefAxiom defSym φ} := by rfl

@[simp, grind =]
theorem rules_tdefCalculus (defSym : Sym) :
    (tdefCalculus (V := V) defSym).rules = {r | IsTdefRule r} := by rfl

@[simp, grind =]
theorem axioms_tdefCalculusAvoiding (defSym : Sym) (avoid : Set V) :
    (tdefCalculusAvoiding defSym avoid).axioms = {φ | IsTdefAxiom defSym φ} := by rfl

@[simp, grind =]
theorem rules_tdefCalculusAvoiding (defSym : Sym) (avoid : Set V) :
    (tdefCalculusAvoiding defSym avoid).rules = {r | IsTdefRuleAvoiding avoid r} := by rfl

@[simp, grind =]
theorem axioms_tdefSingletonCalculus (defSym : Sym) :
    (tdefSingletonCalculus (V := V) defSym).axioms = {φ | IsTdefSingletonAxiom defSym φ} := by rfl

@[simp, grind =]
theorem rules_tdefSingletonCalculus (defSym : Sym) :
    (tdefSingletonCalculus (V := V) defSym).rules = {r | IsTdefRule r} := by rfl

end Calculi

section RuleHelpersAndLifts

variable {Sym : Type v} {V : Type u}

/-- Inclusion `propGcCalculus ≲ gcCalculus`. -/
theorem propGc_weaker_gc :
    (propGcCalculus (Sym := Sym) (V := V)).IsWeakerThan gcCalculus :=
  HilbertCalculus.IsWeakerThan.of_subset (fun _ h ↦ .prop h) (fun _ h ↦ .prop h)

/-- Inclusion `propGcCalculus ≲ tdefCalculus defSym`. -/
theorem propGc_weaker_tdef (defSym : Sym) :
    (propGcCalculus (Sym := Sym) (V := V)).IsWeakerThan (tdefCalculus defSym) :=
  HilbertCalculus.IsWeakerThan.of_subset (fun _ h ↦ .prop h) (fun _ h ↦ .prop h)

/-- Inclusion `propGcCalculus ≲ tdefCalculusAvoiding defSym avoid`. -/
theorem propGc_weaker_tdefAvoiding (defSym : Sym) (avoid : Set V) :
    (propGcCalculus (Sym := Sym) (V := V)).IsWeakerThan (tdefCalculusAvoiding defSym avoid) :=
  HilbertCalculus.IsWeakerThan.of_subset (fun _ h ↦ .prop h) (fun _ h ↦ .prop h)

/-- Inclusion `tdefCalculusAvoiding defSym avoid ≲ tdefCalculus defSym`. -/
theorem tdefAvoiding_weaker_tdef (defSym : Sym) (avoid : Set V) :
    (tdefCalculusAvoiding (V := V) defSym avoid).IsWeakerThan (tdefCalculus defSym) :=
  HilbertCalculus.IsWeakerThan.of_subset (fun _ h ↦ h) (by
    rintro _ (⟨h⟩ | ⟨x, φ, _⟩ | ⟨h⟩)
    · exact .prop h
    · exact .gen x φ
    · exact .app h)

/-- Inclusion `tdefCalculus defSym ≲ tdefSingletonCalculus defSym`. -/
theorem tdef_weaker_tdefSingleton (defSym : Sym) :
    (tdefCalculus (V := V) defSym).IsWeakerThan (tdefSingletonCalculus defSym) :=
  HilbertCalculus.IsWeakerThan.of_subset (fun _ h ↦ .base h) (fun _ h ↦ h)

/-- Inclusion `propGcCalculus ≲ tdefSingletonCalculus defSym`. -/
theorem propGc_weaker_tdefSingleton (defSym : Sym) :
    (propGcCalculus (Sym := Sym) (V := V)).IsWeakerThan (tdefSingletonCalculus defSym) :=
  (propGc_weaker_tdef defSym).trans (tdef_weaker_tdefSingleton defSym)

/-- Lift an `∅`-theorem along an `IsWeakerThan` morphism to any hypothesis set `Γ`. -/
theorem liftThm {S₁ S₂ : HilbertCalculus Sym V} (hW : S₁.IsWeakerThan S₂)
    {Γ : Set (Pattern Sym V)} {β : Pattern Sym V} (hth : S₁.Provable ∅ β) :
    S₂.Provable Γ β :=
  ((HilbertCalculus.isWeakerThan_def S₁ S₂ ▸ hW) ∅ β hth).mono (Set.empty_subset Γ)

/-- Lift a 1-premise `S₁` derivation `{α} ⊢_{S₁} β` along `S₁ ≲ S₂`. -/
theorem liftRule1 {S₁ S₂ : HilbertCalculus Sym V} (hW : S₁.IsWeakerThan S₂)
    {Γ : Set (Pattern Sym V)} {α β : Pattern Sym V}
    (hr : S₁.Provable {α} β) (hα : S₂.Provable Γ α) :
    S₂.Provable Γ β :=
  ((HilbertCalculus.isWeakerThan_def S₁ S₂ ▸ hW) {α} β hr).cut (by rintro _ rfl; exact hα)

/-- Lift a 2-premise `S₁` derivation `{α₁, α₂} ⊢_{S₁} β` along `S₁ ≲ S₂`. -/
theorem liftRule2 {S₁ S₂ : HilbertCalculus Sym V} (hW : S₁.IsWeakerThan S₂)
    {Γ : Set (Pattern Sym V)} {α₁ α₂ β : Pattern Sym V}
    (hr : S₁.Provable {α₁, α₂} β) (h₁ : S₂.Provable Γ α₁) (h₂ : S₂.Provable Γ α₂) :
    S₂.Provable Γ β :=
  ((HilbertCalculus.isWeakerThan_def S₁ S₂ ▸ hW) {α₁, α₂} β hr).cut (by
    rintro δ (rfl | rfl)
    · exact h₁
    · exact h₂)

/-- Axiom introduction in `propGcCalculus`. -/
theorem propGc_ax {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V} (h : IsPropGcAxiom φ) :
    propGcCalculus.Provable Γ φ :=
  .ax h

/-- Axiom introduction in `gcCalculus`. -/
theorem gc_ax {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V} (h : IsGcAxiom φ) :
    gcCalculus.Provable Γ φ :=
  .ax h

/-- Axiom introduction in `hCalculus`. -/
theorem h_ax {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V} (h : IsHAxiom φ) :
    hCalculus.Provable Γ φ :=
  .ax h

/-- Axiom introduction in `tdefCalculus defSym`. -/
theorem tdef_ax {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V}
    (h : IsTdefAxiom defSym φ) : (tdefCalculus defSym).Provable Γ φ :=
  .ax h

/-- Axiom introduction in `tdefSingletonCalculus defSym`. -/
theorem tdefSing_ax {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V}
    (h : IsTdefSingletonAxiom defSym φ) : (tdefSingletonCalculus defSym).Provable Γ φ :=
  .ax h

private theorem forall_mem_singleton {P : Pattern Sym V → Prop} {a : Pattern Sym V} (ha : P a) :
    ∀ p ∈ [a], P p := by
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  exact ha

private theorem forall_mem_pair {P : Pattern Sym V → Prop} {a b : Pattern Sym V} (ha : P a)
    (hb : P b) : ∀ p ∈ [a, b], P p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ha
  · rcases List.mem_singleton.mp hp with rfl
    exact hb

/-- Modus ponens in `propGcCalculus`. -/
theorem propGc_mp {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h₁ : propGcCalculus.Provable Γ φ) (h₂ : propGcCalculus.Provable Γ (.imp φ ψ)) :
    propGcCalculus.Provable Γ ψ :=
  .rule (r := ⟨[φ, .imp φ ψ], ψ⟩) (IsPropGcRule.modus_ponens φ ψ) (forall_mem_pair h₁ h₂)

/-- Syllogism in `propGcCalculus`. -/
theorem propGc_syllogism {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : propGcCalculus.Provable Γ (.imp φ ψ)) (h₂ : propGcCalculus.Provable Γ (.imp ψ χ)) :
    propGcCalculus.Provable Γ (.imp φ χ) :=
  .rule (r := ⟨[.imp φ ψ, .imp ψ χ], .imp φ χ⟩) (IsPropGcRule.syllogism φ ψ χ)
    (forall_mem_pair h₁ h₂)

/-- Exportation in `propGcCalculus`. -/
theorem propGc_exportation {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : propGcCalculus.Provable Γ (.imp (.and φ ψ) χ)) :
    propGcCalculus.Provable Γ (.imp φ (.imp ψ χ)) :=
  .rule (r := ⟨[.imp (.and φ ψ) χ], .imp φ (.imp ψ χ)⟩)
    (IsPropGcRule.exportation φ ψ χ) (forall_mem_singleton h)

/-- Importation in `propGcCalculus`. -/
theorem propGc_importation {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : propGcCalculus.Provable Γ (.imp φ (.imp ψ χ))) :
    propGcCalculus.Provable Γ (.imp (.and φ ψ) χ) :=
  .rule (r := ⟨[.imp φ (.imp ψ χ)], .imp (.and φ ψ) χ⟩)
    (IsPropGcRule.importation φ ψ χ) (forall_mem_singleton h)

/-- Expansion in `propGcCalculus`. -/
theorem propGc_expansion {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} (χ : Pattern Sym V)
    (h : propGcCalculus.Provable Γ (.imp φ ψ)) :
    propGcCalculus.Provable Γ (.imp (.or χ φ) (.or χ ψ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.or χ φ) (.or χ ψ)⟩)
    (IsPropGcRule.expansion φ ψ χ) (forall_mem_singleton h)

/-- Modus ponens in `gcCalculus`. -/
theorem gc_mp {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ φ) (h₂ : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ ψ :=
  .rule (r := ⟨[φ, .imp φ ψ], ψ⟩) (IsGcRule.prop (.modus_ponens φ ψ)) (forall_mem_pair h₁ h₂)

/-- Syllogism in `gcCalculus`. -/
theorem gc_syllogism {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ ψ)) (h₂ : gcCalculus.Provable Γ (.imp ψ χ)) :
    gcCalculus.Provable Γ (.imp φ χ) :=
  .rule (r := ⟨[.imp φ ψ, .imp ψ χ], .imp φ χ⟩) (IsGcRule.prop (.syllogism φ ψ χ))
    (forall_mem_pair h₁ h₂)

/-- Exportation in `gcCalculus`. -/
theorem gc_exportation {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp (.and φ ψ) χ)) :
    gcCalculus.Provable Γ (.imp φ (.imp ψ χ)) :=
  .rule (r := ⟨[.imp (.and φ ψ) χ], .imp φ (.imp ψ χ)⟩) (IsGcRule.prop (.exportation φ ψ χ))
    (forall_mem_singleton h)

/-- Importation in `gcCalculus`. -/
theorem gc_importation {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ (.imp ψ χ))) :
    gcCalculus.Provable Γ (.imp (.and φ ψ) χ) :=
  .rule (r := ⟨[.imp φ (.imp ψ χ)], .imp (.and φ ψ) χ⟩) (IsGcRule.prop (.importation φ ψ χ))
    (forall_mem_singleton h)

/-- Expansion in `gcCalculus`. -/
theorem gc_expansion {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} (χ : Pattern Sym V)
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.or χ φ) (.or χ ψ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.or χ φ) (.or χ ψ)⟩) (IsGcRule.prop (.expansion φ ψ χ))
    (forall_mem_singleton h)

/-- `∃`-quantifier rule in `gcCalculus`. -/
theorem gc_ex_rule {Γ : Set (Pattern Sym V)} {x : V} {φ ψ : Pattern Sym V}
    (hx : x ∉ ψ.freeVars) (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.ex x φ) ψ) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.ex x φ) ψ⟩) (IsGcRule.ex_rule x φ ψ hx)
    (forall_mem_singleton h)

/-- `∀`-quantifier rule in `gcCalculus`. -/
theorem gc_all_rule {Γ : Set (Pattern Sym V)} {x : V} {φ ψ : Pattern Sym V}
    (hx : x ∉ φ.freeVars) (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp φ (.all x ψ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp φ (.all x ψ)⟩) (IsGcRule.all_rule x φ ψ hx)
    (forall_mem_singleton h)

/-- Left framing rule in `gcCalculus`. -/
theorem gc_framing_left {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} (χ : Pattern Sym V)
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.app φ χ) (.app ψ χ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.app φ χ) (.app ψ χ)⟩) (IsGcRule.app (.framing_left φ ψ χ))
    (forall_mem_singleton h)

/-- Right framing rule in `gcCalculus`. -/
theorem gc_framing_right {Γ : Set (Pattern Sym V)} (χ : Pattern Sym V) {φ ψ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.app χ φ) (.app χ ψ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.app χ φ) (.app χ ψ)⟩) (IsGcRule.app (.framing_right φ ψ χ))
    (forall_mem_singleton h)

/-- Modus ponens in `hCalculus`. -/
theorem h_mp {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h₁ : hCalculus.Provable Γ φ) (h₂ : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ ψ :=
  .rule (r := ⟨[φ, .imp φ ψ], ψ⟩) (IsHRule.modus_ponens φ ψ) (forall_mem_pair h₁ h₂)

/-- `∃`-quantifier rule in `hCalculus`. -/
theorem h_ex_rule {Γ : Set (Pattern Sym V)} {x : V} {φ ψ : Pattern Sym V}
    (hx : x ∉ ψ.freeVars) (h : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ (.imp (.ex x φ) ψ) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.ex x φ) ψ⟩) (IsHRule.ex_rule x φ ψ hx)
    (forall_mem_singleton h)

/-- Left framing rule in `hCalculus`. -/
theorem h_framing_left {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} (χ : Pattern Sym V)
    (h : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ (.imp (.app φ χ) (.app ψ χ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.app φ χ) (.app ψ χ)⟩) (IsHRule.app (.framing_left φ ψ χ))
    (forall_mem_singleton h)

/-- Right framing rule in `hCalculus`. -/
theorem h_framing_right {Γ : Set (Pattern Sym V)} (χ : Pattern Sym V) {φ ψ : Pattern Sym V}
    (h : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ (.imp (.app χ φ) (.app χ ψ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.app χ φ) (.app χ ψ)⟩) (IsHRule.app (.framing_right φ ψ χ))
    (forall_mem_singleton h)

/-- Modus ponens in `tdefCalculus defSym`. -/
theorem tdef_mp {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h₁ : (tdefCalculus defSym).Provable Γ φ)
    (h₂ : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ ψ :=
  .rule (r := ⟨[φ, .imp φ ψ], ψ⟩) (IsTdefRule.prop (.modus_ponens φ ψ))
    (forall_mem_pair h₁ h₂)

/-- Syllogism in `tdefCalculus defSym`. -/
theorem tdef_syllogism {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : (tdefCalculus defSym).Provable Γ (.imp φ ψ))
    (h₂ : (tdefCalculus defSym).Provable Γ (.imp ψ χ)) :
    (tdefCalculus defSym).Provable Γ (.imp φ χ) :=
  .rule (r := ⟨[.imp φ ψ, .imp ψ χ], .imp φ χ⟩) (IsTdefRule.prop (.syllogism φ ψ χ))
    (forall_mem_pair h₁ h₂)

/-- Exportation in `tdefCalculus defSym`. -/
theorem tdef_exportation {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp (.and φ ψ) χ)) :
    (tdefCalculus defSym).Provable Γ (.imp φ (.imp ψ χ)) :=
  .rule (r := ⟨[.imp (.and φ ψ) χ], .imp φ (.imp ψ χ)⟩) (IsTdefRule.prop (.exportation φ ψ χ))
    (forall_mem_singleton h)

/-- Importation in `tdefCalculus defSym`. -/
theorem tdef_importation {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp φ (.imp ψ χ))) :
    (tdefCalculus defSym).Provable Γ (.imp (.and φ ψ) χ) :=
  .rule (r := ⟨[.imp φ (.imp ψ χ)], .imp (.and φ ψ) χ⟩) (IsTdefRule.prop (.importation φ ψ χ))
    (forall_mem_singleton h)

/-- Expansion in `tdefCalculus defSym`. -/
theorem tdef_expansion {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (χ : Pattern Sym V) (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp (.or χ φ) (.or χ ψ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.or χ φ) (.or χ ψ)⟩) (IsTdefRule.prop (.expansion φ ψ χ))
    (forall_mem_singleton h)

/-- Universal generalization `(gen)` in `tdefCalculus defSym`. -/
theorem tdef_gen {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V) {φ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ φ) :
    (tdefCalculus defSym).Provable Γ (.all x φ) :=
  .rule (r := ⟨[φ], .all x φ⟩) (IsTdefRule.gen x φ) (forall_mem_singleton h)

/-- Left framing rule in `tdefCalculus defSym`. -/
theorem tdef_framing_left {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (χ : Pattern Sym V) (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp (.app φ χ) (.app ψ χ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.app φ χ) (.app ψ χ)⟩) (IsTdefRule.app (.framing_left φ ψ χ))
    (forall_mem_singleton h)

/-- Right framing rule in `tdefCalculus defSym`. -/
theorem tdef_framing_right {defSym : Sym} {Γ : Set (Pattern Sym V)} (χ : Pattern Sym V)
    {φ ψ : Pattern Sym V} (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp (.app χ φ) (.app χ ψ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.app χ φ) (.app χ ψ)⟩) (IsTdefRule.app (.framing_right φ ψ χ))
    (forall_mem_singleton h)

/-- Modus ponens in `tdefSingletonCalculus defSym`. -/
theorem tdefSing_mp {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h₁ : (tdefSingletonCalculus defSym).Provable Γ φ)
    (h₂ : (tdefSingletonCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefSingletonCalculus defSym).Provable Γ ψ :=
  .rule (r := ⟨[φ, .imp φ ψ], ψ⟩) (IsTdefRule.prop (.modus_ponens φ ψ))
    (forall_mem_pair h₁ h₂)

/-- Syllogism in `tdefSingletonCalculus defSym`. -/
theorem tdefSing_syllogism {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : (tdefSingletonCalculus defSym).Provable Γ (.imp φ ψ))
    (h₂ : (tdefSingletonCalculus defSym).Provable Γ (.imp ψ χ)) :
    (tdefSingletonCalculus defSym).Provable Γ (.imp φ χ) :=
  .rule (r := ⟨[.imp φ ψ, .imp ψ χ], .imp φ χ⟩) (IsTdefRule.prop (.syllogism φ ψ χ))
    (forall_mem_pair h₁ h₂)

/-- Expansion in `tdefSingletonCalculus defSym`. -/
theorem tdefSing_expansion {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (χ : Pattern Sym V) (h : (tdefSingletonCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefSingletonCalculus defSym).Provable Γ (.imp (.or χ φ) (.or χ ψ)) :=
  .rule (r := ⟨[.imp φ ψ], .imp (.or χ φ) (.or χ ψ)⟩) (IsTdefRule.prop (.expansion φ ψ χ))
    (forall_mem_singleton h)

/-- Universal generalization `(gen)` in `tdefSingletonCalculus defSym`. -/
theorem tdefSing_gen {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V) {φ : Pattern Sym V}
    (h : (tdefSingletonCalculus defSym).Provable Γ φ) :
    (tdefSingletonCalculus defSym).Provable Γ (.all x φ) :=
  .rule (r := ⟨[φ], .all x φ⟩) (IsTdefRule.gen x φ) (forall_mem_singleton h)

end RuleHelpersAndLifts

section AppendixD

variable {Sym : Type v} {V : Type u}

/-- Appendix D, Theorem (`prelim-abstractML.tex:8-13`): context replacement for any pattern
congruence
`R`. -/
theorem prelim_replacement_context {R : Pattern Sym V → Pattern Sym V → Prop}
    (hR : IsPatternCongruence R) (C : PatternContext Sym V) {φ ψ : Pattern Sym V} (h : R φ ψ) :
    R (C.fill φ) (C.fill ψ) :=
  hR.fill C h

/-- Appendix D, Theorem (`prelim-abstractML.tex:16-22`, repaired with transitivity; see
`README.md#formalization-notes`
Item 4): multi-occurrence replacement for any transitive pattern congruence `R` (`hrep.isSubpattern`
witnesses `φ.IsSubpattern χ`). -/
theorem prelim_replacement_replacesSome {R : Pattern Sym V → Pattern Sym V → Prop}
    (hR : IsPatternCongruence R) (htrans : ∀ {α β γ}, R α β → R β γ → R α γ)
    {φ ψ χ θ : Pattern Sym V} (hrep : Pattern.ReplacesSome φ ψ χ θ) (h : R φ ψ) : R χ θ :=
  hR.replacesSome htrans hrep h

/-- Genuine counterexample to the literal non-transitive statement of
`\label{replacement-thm-more-occurence-abstractML}` (`prelim-abstractML.tex:16-22`,
`README.md#formalization-notes`
Item 4): over the infinite variable supply `ℕ`, `Pattern.ReplacesOne (.var 0) (.var 1)` is a
pattern congruence (`IsPatternCongruence`) relating `.var 0` to `.var 1`, while replacing both
occurrences of `.var 0` in `(.var 0).app (.var 0)` fails `ReplacesOne`. -/
theorem prelim_replacement_replacesSome_counterexample_without_trans :
    IsPatternCongruence (Pattern.ReplacesOne (.var 0 : Pattern Unit ℕ) (.var 1)) ∧
      Pattern.IsSubpattern (.var 0) ((.var 0 : Pattern Unit ℕ).app (.var 0)) ∧
      Pattern.ReplacesSome (.var 0) (.var 1)
        ((.var 0 : Pattern Unit ℕ).app (.var 0))
        ((.var 1 : Pattern Unit ℕ).app (.var 1)) ∧
      Pattern.ReplacesOne (.var 0 : Pattern Unit ℕ) (.var 1)
        (.var 0) (.var 1) ∧
      ¬ Pattern.ReplacesOne (.var 0 : Pattern Unit ℕ) (.var 1)
          ((.var 0 : Pattern Unit ℕ).app (.var 0))
          ((.var 1 : Pattern Unit ℕ).app (.var 1)) := by
  refine ⟨?_, .app_left .refl, .app_both .here .here, .here, ?_⟩
  · exact
      { neg := fun h ↦ .neg h
        imp_left := fun h ↦ .imp_left h
        imp_right := fun h ↦ .imp_right h
        and_left := fun h ↦ .and_left h
        and_right := fun h ↦ .and_right h
        or_left := fun h ↦ .or_left h
        or_right := fun h ↦ .or_right h
        app_left := fun h ↦ .app_left h
        app_right := fun h ↦ .app_right h
        all := fun x {_ _} h ↦ .all x h
        ex := fun x {_ _} h ↦ .ex x h }
  · intro h
    cases h

/-- Appendix D, Theorem (`prelim-abstractML.tex:25-38`): general bound-variable renaming
(`subb`) congruence. -/
theorem prelim_congruence_subb [Infinite V] {R : Pattern Sym V → Pattern Sym V → Prop}
    (hcong : IsPatternCongruence R) (hrefl : ∀ φ, R φ φ)
    (htrans : ∀ {α β γ}, R α β → R β γ → R α γ)
    (halpha_all : ∀ (φ : Pattern Sym V) (x z : V),
      x ≠ z → x ∉ φ.boundVars → z ∉ φ.vars → R (.all x φ) (.all z (φ.subf x z)))
    (halpha_ex : ∀ (φ : Pattern Sym V) (x z : V),
      x ≠ z → x ∉ φ.boundVars → z ∉ φ.vars → R (.ex x φ) (.ex z (φ.subf x z)))
    (φ : Pattern Sym V) (x y : V) (hy : y ∉ φ.vars) :
    R φ (φ.subb x y) :=
  Pattern.congruence_subb hcong hrefl htrans halpha_all halpha_ex φ x y hy

/-- Appendix D, Lemma (`prelim-abstractML.tex:44-48`). -/
theorem prelim_subf_notMem_vars {φ : Pattern Sym V} {x y : V} (hne : x ≠ y)
    (hb : x ∉ φ.boundVars) : x ∉ (φ.subf x y).vars :=
  Pattern.notMem_vars_subf_of_ne_of_notMem_boundVars hne hb

/-- Appendix D, Lemma (`prelim-abstractML.tex:51-55`). -/
theorem prelim_subf_notMem_boundVars {φ : Pattern Sym V} {x y : V} (hb : y ∉ φ.boundVars) :
    y ∉ (φ.subf x y).boundVars :=
  Pattern.notMem_boundVars_subf_of_notMem_boundVars hb

/-- Appendix D, Lemma (`prelim-abstractML.tex:58-62`). -/
theorem prelim_subf_subf_of_notMem_vars {φ : Pattern Sym V} (x y : V) {z : V}
    (hz : z ∉ φ.vars) : (φ.subf x z).subf z y = φ.subf x y :=
  Pattern.subf_subf_of_notMem_vars hz

/-- Appendix D, Lemma (`prelim-abstractML.tex:64-68`). -/
theorem prelim_subf_inv_of_notMem_vars {φ : Pattern Sym V} (x : V) {y : V}
    (hy : y ∉ φ.vars) : (φ.subf x y).subf y x = φ :=
  Pattern.subf_inv_of_notMem_vars hy

/-- Appendix D, Lemma (`prelim-abstractML.tex:71-75`). -/
theorem prelim_notMem_boundVars_subb {φ : Pattern Sym V} {x y : V} (hne : x ≠ y) :
    x ∉ (φ.subb x y).boundVars :=
  Pattern.notMem_boundVars_subb_of_ne hne

/-- Appendix D, Lemma (`prelim-abstractML.tex:78-82`). -/
theorem prelim_notMem_vars_subb {φ : Pattern Sym V} {x y : V} (hne : x ≠ y)
    (hf : x ∉ φ.freeVars) : x ∉ (φ.subb x y).vars :=
  Pattern.notMem_vars_subb_of_ne_of_notMem_freeVars hne hf

/-- Appendix D, Lemma (`prelim-abstractML.tex:85-88`). -/
theorem prelim_notMem_vars_subf_subb {φ : Pattern Sym V} {x y z : V} (hxy : x ≠ y)
    (hxz : x ≠ z) : x ∉ ((φ.subb x z).subf x y).vars :=
  Pattern.notMem_vars_subf_subb_of_ne hxy hxz

/-- Appendix D, Lemma (`prelim-abstractML.tex:91-95`). -/
theorem prelim_subb_subf_subb_of_notMem_vars {φ : Pattern Sym V} (x y : V) {z : V}
    (hz : z ∉ φ.vars) : ((φ.subb x z).subf x y).subb z x = φ.subf x y :=
  Pattern.subb_subf_subb_of_notMem_vars hz

/-- Appendix D, Lemma (`prelim-abstractML.tex:98-100`). -/
theorem prelim_freeFor_self (x : V) (φ : Pattern Sym V) : φ.FreeFor x x :=
  Pattern.freeFor_self x φ

/-- Appendix D, Lemma (`prelim-abstractML.tex:103-106`). -/
theorem prelim_freeFor_of_notMem_vars (x : V) {y : V} {φ : Pattern Sym V} (hy : y ∉ φ.vars) :
    φ.FreeFor x y :=
  Pattern.freeFor_of_notMem_vars hy

/-- Appendix D, Lemma (`prelim-abstractML.tex:109-113`). -/
theorem prelim_freeFor_subb {φ : Pattern Sym V} {x y : V} (z : V) (h : φ.FreeFor x y) :
    (φ.subb x z).FreeFor x y :=
  h.subb

/-- Appendix D, Lemma (`prelim-abstractML.tex:116-120`). -/
theorem prelim_freeFor_subf_of_notMem_vars {φ : Pattern Sym V} {x y z : V} (hz : z ∉ φ.vars)
    (h : φ.FreeFor x y) : (φ.subf x z).FreeFor z y :=
  h.subf_of_notMem_vars hz

/-- Appendix D, Proposition (`prelim-abstractML.tex:129-137`). -/
theorem prelim_weaker_of_axioms_and_rules {S₁ S₂ : HilbertCalculus Sym V}
    (hax : ∀ φ ∈ S₁.axioms, S₂.Provable ∅ φ)
    (hrules : ∀ Γ : Set (Pattern Sym V), IsClosedUnderRules {φ | S₂.Provable Γ φ} S₁.rules) :
    S₁.IsWeakerThan S₂ :=
  HilbertCalculus.IsWeakerThan.of_axioms_and_rules hax hrules

/-- Appendix D, Proposition (`prelim-abstractML.tex:141-147`). -/
theorem prelim_equiv_iff_weaker_and_weaker {S₁ S₂ : HilbertCalculus Sym V} :
    S₁.IsEquivCalculus S₂ ↔ S₁.IsWeakerThan S₂ ∧ S₂.IsWeakerThan S₁ :=
  HilbertCalculus.isEquivCalculus_iff_isWeakerThan_and_isWeakerThan

end AppendixD

end Papers.arxiv_2506_13801
