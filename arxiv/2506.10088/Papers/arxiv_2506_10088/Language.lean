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

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Insert

/-!
# AML Signature, Polish Patterns, Unique Readability, and Recursion Principle

This module formalizes the foundational language of applicative matching logic (AML) from
Section 2 and Sections 2.1–2.2 of Laurenţiu Leuştean, *Notes on applicative matching logic*
(`arXiv:2506.10088v3`):

- **AML signatures, symbols, and expressions (`EVar`, `SVar`, `Sym`, `Expr`, `sym_disjoint`)**:
  countable element variables `EVar` ($v_n$) and set variables `SVar` ($V_n$), arbitrary constant
  type `Sig : Type u` ($\Sigma$), pairwise disjoint symbols `Sym Sig`, and finite Polish
  expressions `Expr Sig := List (Sym Sig)`.
- **Patterns and induction (`IsAtomic`, `IsPattern`, `IsPatternAlt`, `Pattern`, `induction_pat`)**:
  both the inductive and impredicative definitions of $\mathrm{Pattern}_\tau$, equivalence of the
  two definitions, and the induction principle on `Pattern Sig`.
- **Unique readability and recursion (`unique_read_patterns`, `unique_subpat_exists_mu`,
  `unique_subpat_to_appl`, `recursion_principle`, `Pattern.fold`)**: unique readability of Polish
  expressions via a computable prefix parser (no `DecidableEq Sig` needed), unique subpattern
  spans starting at quantifiers, binders, applications, and implications, and the recursion
  principle on patterns.

## Main declarations

- `Papers.arxiv_2506_10088.EVar`, `SVar`, `Sym`, `Expr`, `sym_disjoint`.
- `Papers.arxiv_2506_10088.IsAtomic`, `IsPattern`, `IsPatternAlt`,
  `isPattern_iff_isPatternAlt`, `isPatternAlt_iff`.
- `Papers.arxiv_2506_10088.Pattern`, `Pattern.induction_pat`, `Pattern.ind`,
  `Pattern.unique_read_patterns`, `Pattern.subexpr`, `Pattern.unique_subpat_exists_mu`,
  `Pattern.unique_subpat_to_appl`, `Pattern.fold`, `Pattern.recursion_principle`.

## Source correspondence

- `AML-language.tex`: `Sym`, `Expr`, `IsAtomic`, `IsPattern`,
  `IsPatternAlt`, `isPattern_iff_isPatternAlt`, `Pattern`, `Pattern.induction_pat`.
- `AML-language-unique-read.tex`: `Pattern.unique_read_patterns`,
  `Pattern.unique_subpat_exists_mu`, `Pattern.unique_subpat_to_appl`.
- `AML-language-recursion.tex`:
  `Pattern.fold`, `Pattern.recursion_principle`.

## Formalization Notes

- In `AML-language.tex:68`, the BNF displays `x ∈ SVar` instead of `X ∈ SVar` (typographical).
- In `AML-language-unique-read.tex:145-146`, `\chi = \vp_{j+1}...\vp_{l_1}` in the uniqueness
  proof stands for `\chi^1 = \vp_{j_1+1}...\vp_{l_1}` (typographical).
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

/-- Countable set of element variables $EVar = \{v_n \mid n \in \mathbb{N}\}$. -/
abbrev EVar : Type := ℕ

/-- Countable set of set variables $SVar = \{V_n \mid n \in \mathbb{N}\}$. -/
abbrev SVar : Type := ℕ

/-- Symbols `Sym_τ = EVar ∪ SVar ∪ {→, ∃, μ, Appl} ∪ Σ`, pairwise disjoint by construction. -/
inductive Sym (Sig : Type u) : Type u where
  /-- Element variable symbol $v_n \in EVar$. -/
  | evar : EVar → Sym Sig
  /-- Set variable symbol $V_n \in SVar$. -/
  | svar : SVar → Sym Sig
  /-- Constant symbol $\sigma \in \Sigma$. -/
  | const : Sig → Sym Sig
  /-- Application symbol $\mathrm{Appl}$. -/
  | appl : Sym Sig
  /-- Implication symbol $\to$. -/
  | imp : Sym Sig
  /-- Existential quantifier symbol $\exists$. -/
  | ex : Sym Sig
  /-- Least-fixpoint binder symbol $\mu$. -/
  | mu : Sym Sig
  deriving DecidableEq

/-- Finite Polish expressions over `Sym Sig`. -/
abbrev Expr (Sig : Type u) : Type u := List (Sym Sig)

private inductive PTree (Sig : Type u) : Type u where
  | evar : EVar → PTree Sig
  | svar : SVar → PTree Sig
  | const : Sig → PTree Sig
  | appl : PTree Sig → PTree Sig → PTree Sig
  | imp : PTree Sig → PTree Sig → PTree Sig
  | ex : EVar → PTree Sig → PTree Sig
  | mu : SVar → PTree Sig → PTree Sig

section SignaturesAndExpressions

variable {Sig : Type u}

/-- Disjointness of element-variable, set-variable, and constant symbol constructors. -/
theorem sym_disjoint :
    Disjoint (Set.range (Sym.evar : EVar → Sym Sig)) (Set.range Sym.svar) ∧
    Disjoint (Set.range (Sym.evar : EVar → Sym Sig)) (Set.range Sym.const) ∧
    Disjoint (Set.range (Sym.svar : SVar → Sym Sig)) (Set.range Sym.const) := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  · rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  · rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h

/-- Predicate characterizing atomic $\tau$-patterns (`x ∈ EVar`, `X ∈ SVar`, or `σ ∈ Σ`). -/
@[expose]
def IsAtomic (e : Expr Sig) : Prop :=
  (∃ x : EVar, e = [.evar x]) ∨ (∃ X : SVar, e = [.svar X]) ∨ (∃ σ : Sig, e = [.const σ])

/-- Definitional unfolding of `IsAtomic`. -/
theorem isAtomic_def (e : Expr Sig) :
    IsAtomic e =
      ((∃ x : EVar, e = [.evar x]) ∨ (∃ X : SVar, e = [.svar X]) ∨
        (∃ σ : Sig, e = [.const σ])) :=
  rfl

/-- Characterization of `IsAtomic`. -/
@[simp]
theorem isAtomic_iff {e : Expr Sig} :
    IsAtomic e ↔
      (∃ x : EVar, e = [.evar x]) ∨ (∃ X : SVar, e = [.svar X]) ∨
        (∃ σ : Sig, e = [.const σ]) :=
  Iff.rfl

/-- Inductive definition of Polish $\tau$-patterns. -/
inductive IsPattern : Expr Sig → Prop where
  | of_atomic {e : Expr Sig} : IsAtomic e → IsPattern e
  | appl {φ ψ : Expr Sig} : IsPattern φ → IsPattern ψ → IsPattern (.appl :: (φ ++ ψ))
  | imp {φ ψ : Expr Sig} : IsPattern φ → IsPattern ψ → IsPattern (.imp :: (φ ++ ψ))
  | ex (x : EVar) {φ : Expr Sig} : IsPattern φ → IsPattern (.ex :: .evar x :: φ)
  | mu (X : SVar) {φ : Expr Sig} : IsPattern φ → IsPattern (.mu :: .svar X :: φ)

/-- Element variables are patterns. -/
theorem isPattern_evar (x : EVar) : IsPattern ([.evar x] : Expr Sig) :=
  .of_atomic (Or.inl ⟨x, rfl⟩)

/-- Set variables are patterns. -/
theorem isPattern_svar (X : SVar) : IsPattern ([.svar X] : Expr Sig) :=
  .of_atomic (Or.inr (Or.inl ⟨X, rfl⟩))

/-- Constant symbols are patterns. -/
theorem isPattern_const (σ : Sig) : IsPattern ([.const σ] : Expr Sig) :=
  .of_atomic (Or.inr (Or.inr ⟨σ, rfl⟩))

/-- Impredicative definition of Polish $\tau$-patterns. -/
@[expose]
def IsPatternAlt (e : Expr Sig) : Prop :=
  ∀ Γ : Set (Expr Sig),
    (∀ a : Expr Sig, IsAtomic a → a ∈ Γ) →
    (∀ φ ψ : Expr Sig, φ ∈ Γ → ψ ∈ Γ → (.appl :: (φ ++ ψ)) ∈ Γ) →
    (∀ φ ψ : Expr Sig, φ ∈ Γ → ψ ∈ Γ → (.imp :: (φ ++ ψ)) ∈ Γ) →
    (∀ (x : EVar) (φ : Expr Sig), φ ∈ Γ → (.ex :: .evar x :: φ) ∈ Γ) →
    (∀ (X : SVar) (φ : Expr Sig), φ ∈ Γ → (.mu :: .svar X :: φ) ∈ Γ) →
    e ∈ Γ

/-- Definitional unfolding of `IsPatternAlt`. -/
theorem isPatternAlt_def (e : Expr Sig) :
    IsPatternAlt e =
      ∀ Γ : Set (Expr Sig),
        (∀ a : Expr Sig, IsAtomic a → a ∈ Γ) →
        (∀ φ ψ : Expr Sig, φ ∈ Γ → ψ ∈ Γ → (.appl :: (φ ++ ψ)) ∈ Γ) →
        (∀ φ ψ : Expr Sig, φ ∈ Γ → ψ ∈ Γ → (.imp :: (φ ++ ψ)) ∈ Γ) →
        (∀ (x : EVar) (φ : Expr Sig), φ ∈ Γ → (.ex :: .evar x :: φ) ∈ Γ) →
        (∀ (X : SVar) (φ : Expr Sig), φ ∈ Γ → (.mu :: .svar X :: φ) ∈ Γ) →
        e ∈ Γ :=
  rfl

/-- Equivalence of the inductive and impredicative definitions of patterns. -/
theorem isPattern_iff_isPatternAlt {e : Expr Sig} : IsPattern e ↔ IsPatternAlt e := by
  constructor
  · intro h Γ ha hap him hex hmu
    induction h with
    | of_atomic ha0 => exact ha _ ha0
    | appl _ _ ih1 ih2 => exact hap _ _ ih1 ih2
    | imp _ _ ih1 ih2 => exact him _ _ ih1 ih2
    | ex x _ ih => exact hex x _ ih
    | mu X _ ih => exact hmu X _ ih
  · intro h
    exact h { d | IsPattern d } (fun _ ha => IsPattern.of_atomic ha)
      (fun _ _ h1 h2 => IsPattern.appl h1 h2)
      (fun _ _ h1 h2 => IsPattern.imp h1 h2)
      (fun x _ h1 => IsPattern.ex x h1)
      (fun X _ h1 => IsPattern.mu X h1)

/-- Characterization of `IsPatternAlt` in terms of `IsPattern`. -/
@[simp]
theorem isPatternAlt_iff {e : Expr Sig} : IsPatternAlt e ↔ IsPattern e :=
  isPattern_iff_isPatternAlt.symm

end SignaturesAndExpressions

/-- Type of $\tau$-patterns, defined as Polish expressions satisfying `IsPattern`. -/
structure Pattern (Sig : Type u) : Type u where
  /-- Underlying Polish expression of the pattern. -/
  expr : Expr Sig
  /-- Proof that the expression is well-formed as a pattern. -/
  isPattern : IsPattern expr

namespace Pattern

section ConstructorsAndInduction

variable {Sig : Type u}

@[ext]
theorem ext {φ ψ : Pattern Sig} (h : φ.expr = ψ.expr) : φ = ψ := by
  cases φ; cases ψ; subst h; rfl

/-- Construct an element-variable pattern `x`. -/
@[expose]
def evar (x : EVar) : Pattern Sig := ⟨[.evar x], isPattern_evar x⟩

/-- Construct a set-variable pattern `X`. -/
@[expose]
def svar (X : SVar) : Pattern Sig := ⟨[.svar X], isPattern_svar X⟩

/-- Construct a constant pattern `σ`. -/
@[expose]
def const (σ : Sig) : Pattern Sig := ⟨[.const σ], isPattern_const σ⟩

/-- Construct an application pattern `Appl φ ψ`. -/
@[expose]
def appl (φ ψ : Pattern Sig) : Pattern Sig :=
  ⟨.appl :: (φ.expr ++ ψ.expr), IsPattern.appl φ.isPattern ψ.isPattern⟩

/-- Construct an implication pattern `φ → ψ`. -/
@[expose]
def imp (φ ψ : Pattern Sig) : Pattern Sig :=
  ⟨.imp :: (φ.expr ++ ψ.expr), IsPattern.imp φ.isPattern ψ.isPattern⟩

/-- Construct an existential pattern `∃ x. φ`. -/
@[expose]
def ex (x : EVar) (φ : Pattern Sig) : Pattern Sig :=
  ⟨.ex :: .evar x :: φ.expr, IsPattern.ex x φ.isPattern⟩

/-- Construct a least-fixpoint pattern `μ X. φ`. -/
@[expose]
def mu (X : SVar) (φ : Pattern Sig) : Pattern Sig :=
  ⟨.mu :: .svar X :: φ.expr, IsPattern.mu X φ.isPattern⟩

@[simp] theorem evar_expr (x : EVar) : (evar x : Pattern Sig).expr = [.evar x] := rfl
@[simp] theorem svar_expr (X : SVar) : (svar X : Pattern Sig).expr = [.svar X] := rfl
@[simp] theorem const_expr (σ : Sig) : (const σ : Pattern Sig).expr = [.const σ] := rfl
@[simp] theorem appl_expr (φ ψ : Pattern Sig) :
    (appl φ ψ).expr = .appl :: (φ.expr ++ ψ.expr) := rfl
@[simp] theorem imp_expr (φ ψ : Pattern Sig) :
    (imp φ ψ).expr = .imp :: (φ.expr ++ ψ.expr) := rfl
@[simp] theorem ex_expr (x : EVar) (φ : Pattern Sig) :
    (ex x φ).expr = .ex :: .evar x :: φ.expr := rfl
@[simp] theorem mu_expr (X : SVar) (φ : Pattern Sig) :
    (mu X φ).expr = .mu :: .svar X :: φ.expr := rfl

instance instInhabited : Inhabited (Pattern Sig) := ⟨evar 0⟩

instance instNontrivial : Nontrivial (Pattern Sig) :=
  ⟨⟨evar 0, evar 1, fun h => by
    have h' := congrArg Pattern.expr h
    simp at h'⟩⟩

/-- Induction principle on patterns. -/
theorem induction_pat (Γ : Set (Pattern Sig))
    (hatom : (∀ x : EVar, evar x ∈ Γ) ∧ (∀ X : SVar, svar X ∈ Γ) ∧ (∀ σ : Sig, const σ ∈ Γ))
    (happl : ∀ φ ψ : Pattern Sig, φ ∈ Γ → ψ ∈ Γ → appl φ ψ ∈ Γ)
    (himp : ∀ φ ψ : Pattern Sig, φ ∈ Γ → ψ ∈ Γ → imp φ ψ ∈ Γ)
    (hex : ∀ (x : EVar) (φ : Pattern Sig), φ ∈ Γ → ex x φ ∈ Γ)
    (hmu : ∀ (X : SVar) (φ : Pattern Sig), φ ∈ Γ → mu X φ ∈ Γ) :
    Γ = Set.univ := by
  ext φ
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  rcases φ with ⟨e, he⟩
  induction he with
  | of_atomic ha =>
    rcases ha with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
    · exact hatom.1 x
    · exact hatom.2.1 X
    · exact hatom.2.2 σ
  | @appl φ0 ψ0 hφ hψ ih1 ih2 => exact happl ⟨φ0, hφ⟩ ⟨ψ0, hψ⟩ (ih1 trivial) (ih2 trivial)
  | @imp φ0 ψ0 hφ hψ ih1 ih2 => exact himp ⟨φ0, hφ⟩ ⟨ψ0, hψ⟩ (ih1 trivial) (ih2 trivial)
  | @ex x φ0 hφ ih => exact hex x ⟨φ0, hφ⟩ (ih trivial)
  | @mu X φ0 hφ ih => exact hmu X ⟨φ0, hφ⟩ (ih trivial)

/-- Induction principle on `Pattern Sig` stated as a Lean eliminator. -/
@[elab_as_elim]
theorem ind {P : Pattern Sig → Prop}
    (hevar : ∀ x : EVar, P (evar x))
    (hsvar : ∀ X : SVar, P (svar X))
    (hconst : ∀ σ : Sig, P (const σ))
    (happl : ∀ φ ψ : Pattern Sig, P φ → P ψ → P (appl φ ψ))
    (himp : ∀ φ ψ : Pattern Sig, P φ → P ψ → P (imp φ ψ))
    (hex : ∀ (x : EVar) (φ : Pattern Sig), P φ → P (ex x φ))
    (hmu : ∀ (X : SVar) (φ : Pattern Sig), P φ → P (mu X φ))
    (φ : Pattern Sig) : P φ := by
  have hu := induction_pat { ψ : Pattern Sig | P ψ } ⟨hevar, hsvar, hconst⟩
    (fun φ ψ h1 h2 => happl φ ψ h1 h2) (fun φ ψ h1 h2 => himp φ ψ h1 h2)
    (fun x φ h1 => hex x φ h1) (fun X φ h1 => hmu X φ h1)
  have hmem : φ ∈ ({ ψ : Pattern Sig | P ψ } : Set (Pattern Sig)) := by rw [hu]; trivial
  exact hmem

end ConstructorsAndInduction

section UniqueReadability

variable {Sig : Type u}

private def ptreeExpr : PTree Sig → Expr Sig
  | .evar x => [.evar x]
  | .svar X => [.svar X]
  | .const σ => [.const σ]
  | .appl t1 t2 => .appl :: (ptreeExpr t1 ++ ptreeExpr t2)
  | .imp t1 t2 => .imp :: (ptreeExpr t1 ++ ptreeExpr t2)
  | .ex x t => .ex :: .evar x :: ptreeExpr t
  | .mu X t => .mu :: .svar X :: ptreeExpr t

private theorem ptreeExpr_isPattern : ∀ t : PTree Sig, IsPattern (ptreeExpr t)
  | .evar x => isPattern_evar x
  | .svar X => isPattern_svar X
  | .const σ => isPattern_const σ
  | .appl t1 t2 => IsPattern.appl (ptreeExpr_isPattern t1) (ptreeExpr_isPattern t2)
  | .imp t1 t2 => IsPattern.imp (ptreeExpr_isPattern t1) (ptreeExpr_isPattern t2)
  | .ex x t => IsPattern.ex x (ptreeExpr_isPattern t)
  | .mu X t => IsPattern.mu X (ptreeExpr_isPattern t)

private def ptreeToPattern (t : PTree Sig) : Pattern Sig :=
  ⟨ptreeExpr t, ptreeExpr_isPattern t⟩

private def parsePrefix : ℕ → Expr Sig → Option (PTree Sig × Expr Sig)
  | 0, _ => none
  | _ + 1, .evar x :: rest => some (.evar x, rest)
  | _ + 1, .svar X :: rest => some (.svar X, rest)
  | _ + 1, .const σ :: rest => some (.const σ, rest)
  | n + 1, .appl :: rest =>
    match parsePrefix n rest with
    | none => none
    | some (t1, r1) =>
      match parsePrefix n r1 with
      | none => none
      | some (t2, r2) => some (.appl t1 t2, r2)
  | n + 1, .imp :: rest =>
    match parsePrefix n rest with
    | none => none
    | some (t1, r1) =>
      match parsePrefix n r1 with
      | none => none
      | some (t2, r2) => some (.imp t1 t2, r2)
  | n + 1, .ex :: .evar x :: rest =>
    match parsePrefix n rest with
    | none => none
    | some (t, r) => some (.ex x t, r)
  | n + 1, .mu :: .svar X :: rest =>
    match parsePrefix n rest with
    | none => none
    | some (t, r) => some (.mu X t, r)
  | _ + 1, _ => none

private theorem parsePrefix_append {e : Expr Sig} (he : IsPattern e) :
    ∀ {n : ℕ}, e.length ≤ n → ∀ (rest : Expr Sig),
      ∃ t : PTree Sig, ptreeExpr t = e ∧ parsePrefix n (e ++ rest) = some (t, rest) := by
  induction he with
  | of_atomic ha =>
    intro n hn rest
    rcases ha with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
    · cases n with
      | zero => simp at hn
      | succ _ => exact ⟨.evar x, rfl, rfl⟩
    · cases n with
      | zero => simp at hn
      | succ _ => exact ⟨.svar X, rfl, rfl⟩
    · cases n with
      | zero => simp at hn
      | succ _ => exact ⟨.const σ, rfl, rfl⟩
  | @appl φ ψ hφ hψ ihφ ihψ =>
    intro n hn rest
    simp only [List.length_cons, List.length_append] at hn
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨t1, ht1, hp1⟩ := ihφ (n := m) (by omega) (ψ ++ rest)
      obtain ⟨t2, ht2, hp2⟩ := ihψ (n := m) (by omega) rest
      refine ⟨.appl t1 t2, by simp [ptreeExpr, ht1, ht2], ?_⟩
      simp [parsePrefix, List.append_assoc, hp1, hp2]
  | @imp φ ψ hφ hψ ihφ ihψ =>
    intro n hn rest
    simp only [List.length_cons, List.length_append] at hn
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨t1, ht1, hp1⟩ := ihφ (n := m) (by omega) (ψ ++ rest)
      obtain ⟨t2, ht2, hp2⟩ := ihψ (n := m) (by omega) rest
      refine ⟨.imp t1 t2, by simp [ptreeExpr, ht1, ht2], ?_⟩
      simp [parsePrefix, List.append_assoc, hp1, hp2]
  | @ex x φ hφ ihφ =>
    intro n hn rest
    simp only [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨t, ht, hp⟩ := ihφ (n := m) (by omega) rest
      refine ⟨.ex x t, by simp [ptreeExpr, ht], ?_⟩
      simp [parsePrefix, hp]
  | @mu X φ hφ ihφ =>
    intro n hn rest
    simp only [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨t, ht, hp⟩ := ihφ (n := m) (by omega) rest
      refine ⟨.mu X t, by simp [ptreeExpr, ht], ?_⟩
      simp [parsePrefix, hp]

private theorem isPattern_append_inj {p1 p2 s1 s2 : Expr Sig}
    (hp1 : IsPattern p1) (hp2 : IsPattern p2) (h : p1 ++ s1 = p2 ++ s2) :
    p1 = p2 ∧ s1 = s2 := by
  obtain ⟨t1, ht1, hparse1⟩ := parsePrefix_append hp1 (le_max_left p1.length p2.length) s1
  obtain ⟨t2, ht2, hparse2⟩ := parsePrefix_append hp2 (le_max_right p1.length p2.length) s2
  rw [h, hparse2] at hparse1
  cases hparse1
  exact ⟨ht1.symm.trans ht2, rfl⟩

/-- Element-variable patterns are distinct from set-variable patterns. -/
@[simp] theorem evar_ne_svar (x : EVar) (X : SVar) : (evar x : Pattern Sig) ≠ svar X := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Element-variable patterns are distinct from constant patterns. -/
@[simp] theorem evar_ne_const (x : EVar) (σ : Sig) : (evar x : Pattern Sig) ≠ const σ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Element-variable patterns are distinct from application patterns. -/
@[simp] theorem evar_ne_appl (x : EVar) (φ ψ : Pattern Sig) :
    (evar x : Pattern Sig) ≠ appl φ ψ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Element-variable patterns are distinct from implication patterns. -/
@[simp] theorem evar_ne_imp (x : EVar) (φ ψ : Pattern Sig) :
    (evar x : Pattern Sig) ≠ imp φ ψ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Element-variable patterns are distinct from existential patterns. -/
@[simp] theorem evar_ne_ex (x y : EVar) (φ : Pattern Sig) :
    (evar x : Pattern Sig) ≠ ex y φ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Element-variable patterns are distinct from least-fixpoint patterns. -/
@[simp] theorem evar_ne_mu (x : EVar) (X : SVar) (φ : Pattern Sig) :
    (evar x : Pattern Sig) ≠ mu X φ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Set-variable patterns are distinct from element-variable patterns. -/
@[simp] theorem svar_ne_evar (X : SVar) (x : EVar) : (svar X : Pattern Sig) ≠ evar x :=
  (evar_ne_svar x X).symm

/-- Set-variable patterns are distinct from constant patterns. -/
@[simp] theorem svar_ne_const (X : SVar) (σ : Sig) : (svar X : Pattern Sig) ≠ const σ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Set-variable patterns are distinct from application patterns. -/
@[simp] theorem svar_ne_appl (X : SVar) (φ ψ : Pattern Sig) :
    (svar X : Pattern Sig) ≠ appl φ ψ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Set-variable patterns are distinct from implication patterns. -/
@[simp] theorem svar_ne_imp (X : SVar) (φ ψ : Pattern Sig) :
    (svar X : Pattern Sig) ≠ imp φ ψ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Set-variable patterns are distinct from existential patterns. -/
@[simp] theorem svar_ne_ex (X : SVar) (x : EVar) (φ : Pattern Sig) :
    (svar X : Pattern Sig) ≠ ex x φ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Set-variable patterns are distinct from least-fixpoint patterns. -/
@[simp] theorem svar_ne_mu (X Y : SVar) (φ : Pattern Sig) :
    (svar X : Pattern Sig) ≠ mu Y φ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Constant patterns are distinct from element-variable patterns. -/
@[simp] theorem const_ne_evar (σ : Sig) (x : EVar) : (const σ : Pattern Sig) ≠ evar x :=
  (evar_ne_const x σ).symm

/-- Constant patterns are distinct from set-variable patterns. -/
@[simp] theorem const_ne_svar (σ : Sig) (X : SVar) : (const σ : Pattern Sig) ≠ svar X :=
  (svar_ne_const X σ).symm

/-- Constant patterns are distinct from application patterns. -/
@[simp] theorem const_ne_appl (σ : Sig) (φ ψ : Pattern Sig) :
    (const σ : Pattern Sig) ≠ appl φ ψ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Constant patterns are distinct from implication patterns. -/
@[simp] theorem const_ne_imp (σ : Sig) (φ ψ : Pattern Sig) :
    (const σ : Pattern Sig) ≠ imp φ ψ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Constant patterns are distinct from existential patterns. -/
@[simp] theorem const_ne_ex (σ : Sig) (x : EVar) (φ : Pattern Sig) :
    (const σ : Pattern Sig) ≠ ex x φ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Constant patterns are distinct from least-fixpoint patterns. -/
@[simp] theorem const_ne_mu (σ : Sig) (X : SVar) (φ : Pattern Sig) :
    (const σ : Pattern Sig) ≠ mu X φ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Application patterns are distinct from element-variable patterns. -/
@[simp] theorem appl_ne_evar (φ ψ : Pattern Sig) (x : EVar) :
    appl φ ψ ≠ (evar x : Pattern Sig) :=
  (evar_ne_appl x φ ψ).symm

/-- Application patterns are distinct from set-variable patterns. -/
@[simp] theorem appl_ne_svar (φ ψ : Pattern Sig) (X : SVar) :
    appl φ ψ ≠ (svar X : Pattern Sig) :=
  (svar_ne_appl X φ ψ).symm

/-- Application patterns are distinct from constant patterns. -/
@[simp] theorem appl_ne_const (φ ψ : Pattern Sig) (σ : Sig) :
    appl φ ψ ≠ (const σ : Pattern Sig) :=
  (const_ne_appl σ φ ψ).symm

/-- Application patterns are distinct from implication patterns. -/
@[simp] theorem appl_ne_imp (φ1 ψ1 φ2 ψ2 : Pattern Sig) : appl φ1 ψ1 ≠ imp φ2 ψ2 := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Application patterns are distinct from existential patterns. -/
@[simp] theorem appl_ne_ex (φ ψ : Pattern Sig) (x : EVar) (χ : Pattern Sig) :
    appl φ ψ ≠ ex x χ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Application patterns are distinct from least-fixpoint patterns. -/
@[simp] theorem appl_ne_mu (φ ψ : Pattern Sig) (X : SVar) (χ : Pattern Sig) :
    appl φ ψ ≠ mu X χ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Implication patterns are distinct from element-variable patterns. -/
@[simp] theorem imp_ne_evar (φ ψ : Pattern Sig) (x : EVar) :
    imp φ ψ ≠ (evar x : Pattern Sig) :=
  (evar_ne_imp x φ ψ).symm

/-- Implication patterns are distinct from set-variable patterns. -/
@[simp] theorem imp_ne_svar (φ ψ : Pattern Sig) (X : SVar) :
    imp φ ψ ≠ (svar X : Pattern Sig) :=
  (svar_ne_imp X φ ψ).symm

/-- Implication patterns are distinct from constant patterns. -/
@[simp] theorem imp_ne_const (φ ψ : Pattern Sig) (σ : Sig) :
    imp φ ψ ≠ (const σ : Pattern Sig) :=
  (const_ne_imp σ φ ψ).symm

/-- Implication patterns are distinct from application patterns. -/
@[simp] theorem imp_ne_appl (φ1 ψ1 φ2 ψ2 : Pattern Sig) : imp φ1 ψ1 ≠ appl φ2 ψ2 :=
  (appl_ne_imp φ2 ψ2 φ1 ψ1).symm

/-- Implication patterns are distinct from existential patterns. -/
@[simp] theorem imp_ne_ex (φ ψ : Pattern Sig) (x : EVar) (χ : Pattern Sig) :
    imp φ ψ ≠ ex x χ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Implication patterns are distinct from least-fixpoint patterns. -/
@[simp] theorem imp_ne_mu (φ ψ : Pattern Sig) (X : SVar) (χ : Pattern Sig) :
    imp φ ψ ≠ mu X χ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Existential patterns are distinct from element-variable patterns. -/
@[simp] theorem ex_ne_evar (x y : EVar) (φ : Pattern Sig) :
    ex x φ ≠ (evar y : Pattern Sig) :=
  (evar_ne_ex y x φ).symm

/-- Existential patterns are distinct from set-variable patterns. -/
@[simp] theorem ex_ne_svar (x : EVar) (φ : Pattern Sig) (X : SVar) :
    ex x φ ≠ (svar X : Pattern Sig) :=
  (svar_ne_ex X x φ).symm

/-- Existential patterns are distinct from constant patterns. -/
@[simp] theorem ex_ne_const (x : EVar) (φ : Pattern Sig) (σ : Sig) :
    ex x φ ≠ (const σ : Pattern Sig) :=
  (const_ne_ex σ x φ).symm

/-- Existential patterns are distinct from application patterns. -/
@[simp] theorem ex_ne_appl (x : EVar) (χ φ ψ : Pattern Sig) : ex x χ ≠ appl φ ψ :=
  (appl_ne_ex φ ψ x χ).symm

/-- Existential patterns are distinct from implication patterns. -/
@[simp] theorem ex_ne_imp (x : EVar) (χ φ ψ : Pattern Sig) : ex x χ ≠ imp φ ψ :=
  (imp_ne_ex φ ψ x χ).symm

/-- Existential patterns are distinct from least-fixpoint patterns. -/
@[simp] theorem ex_ne_mu (x : EVar) (φ : Pattern Sig) (X : SVar) (ψ : Pattern Sig) :
    ex x φ ≠ mu X ψ := by
  intro h; have h' := congrArg Pattern.expr h; simp at h'

/-- Least-fixpoint patterns are distinct from element-variable patterns. -/
@[simp] theorem mu_ne_evar (X : SVar) (φ : Pattern Sig) (x : EVar) :
    mu X φ ≠ (evar x : Pattern Sig) :=
  (evar_ne_mu x X φ).symm

/-- Least-fixpoint patterns are distinct from set-variable patterns. -/
@[simp] theorem mu_ne_svar (X Y : SVar) (φ : Pattern Sig) :
    mu X φ ≠ (svar Y : Pattern Sig) :=
  (svar_ne_mu Y X φ).symm

/-- Least-fixpoint patterns are distinct from constant patterns. -/
@[simp] theorem mu_ne_const (X : SVar) (φ : Pattern Sig) (σ : Sig) :
    mu X φ ≠ (const σ : Pattern Sig) :=
  (const_ne_mu σ X φ).symm

/-- Least-fixpoint patterns are distinct from application patterns. -/
@[simp] theorem mu_ne_appl (X : SVar) (χ φ ψ : Pattern Sig) : mu X χ ≠ appl φ ψ :=
  (appl_ne_mu φ ψ X χ).symm

/-- Least-fixpoint patterns are distinct from implication patterns. -/
@[simp] theorem mu_ne_imp (X : SVar) (χ φ ψ : Pattern Sig) : mu X χ ≠ imp φ ψ :=
  (imp_ne_mu φ ψ X χ).symm

/-- Least-fixpoint patterns are distinct from existential patterns. -/
@[simp] theorem mu_ne_ex (X : SVar) (ψ : Pattern Sig) (x : EVar) (φ : Pattern Sig) :
    mu X ψ ≠ ex x φ :=
  (ex_ne_mu x φ X ψ).symm

@[simp] theorem evar_inj {x y : EVar} : (evar x : Pattern Sig) = evar y ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg Pattern.expr h
    simp only [evar_expr, List.cons.injEq, Sym.evar.injEq, and_true] at h'
    exact h'
  · rintro rfl; rfl

@[simp] theorem svar_inj {X Y : SVar} : (svar X : Pattern Sig) = svar Y ↔ X = Y := by
  constructor
  · intro h
    have h' := congrArg Pattern.expr h
    simp only [svar_expr, List.cons.injEq, Sym.svar.injEq, and_true] at h'
    exact h'
  · rintro rfl; rfl

@[simp] theorem const_inj {σ τ : Sig} : (const σ : Pattern Sig) = const τ ↔ σ = τ := by
  constructor
  · intro h
    have h' := congrArg Pattern.expr h
    simp only [const_expr, List.cons.injEq, Sym.const.injEq, and_true] at h'
    exact h'
  · rintro rfl; rfl

theorem appl_inj {φ1 φ2 ψ1 ψ2 : Pattern Sig} (h : appl φ1 ψ1 = appl φ2 ψ2) :
    φ1 = φ2 ∧ ψ1 = ψ2 := by
  have h' := congrArg Pattern.expr h
  simp only [appl_expr, List.cons.injEq, true_and] at h'
  obtain ⟨h1, h2⟩ := isPattern_append_inj φ1.isPattern φ2.isPattern h'
  exact ⟨Pattern.ext h1, Pattern.ext h2⟩

@[simp] theorem appl_inj_iff {φ1 φ2 ψ1 ψ2 : Pattern Sig} :
    appl φ1 ψ1 = appl φ2 ψ2 ↔ φ1 = φ2 ∧ ψ1 = ψ2 :=
  ⟨appl_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

theorem imp_inj {φ1 φ2 ψ1 ψ2 : Pattern Sig} (h : imp φ1 ψ1 = imp φ2 ψ2) :
    φ1 = φ2 ∧ ψ1 = ψ2 := by
  have h' := congrArg Pattern.expr h
  simp only [imp_expr, List.cons.injEq, true_and] at h'
  obtain ⟨h1, h2⟩ := isPattern_append_inj φ1.isPattern φ2.isPattern h'
  exact ⟨Pattern.ext h1, Pattern.ext h2⟩

@[simp] theorem imp_inj_iff {φ1 φ2 ψ1 ψ2 : Pattern Sig} :
    imp φ1 ψ1 = imp φ2 ψ2 ↔ φ1 = φ2 ∧ ψ1 = ψ2 :=
  ⟨imp_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

theorem ex_inj {x y : EVar} {φ ψ : Pattern Sig} (h : ex x φ = ex y ψ) :
    x = y ∧ φ = ψ := by
  have h' := congrArg Pattern.expr h
  simp only [ex_expr, List.cons.injEq, Sym.evar.injEq, true_and] at h'
  exact ⟨h'.1, Pattern.ext h'.2⟩

@[simp] theorem ex_inj_iff {x y : EVar} {φ ψ : Pattern Sig} :
    ex x φ = ex y ψ ↔ x = y ∧ φ = ψ :=
  ⟨ex_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

theorem mu_inj {X Y : SVar} {φ ψ : Pattern Sig} (h : mu X φ = mu Y ψ) :
    X = Y ∧ φ = ψ := by
  have h' := congrArg Pattern.expr h
  simp only [mu_expr, List.cons.injEq, Sym.svar.injEq, true_and] at h'
  exact ⟨h'.1, Pattern.ext h'.2⟩

@[simp] theorem mu_inj_iff {X Y : SVar} {φ ψ : Pattern Sig} :
    mu X φ = mu Y ψ ↔ X = Y ∧ φ = ψ :=
  ⟨mu_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Unique readability of patterns. -/
theorem unique_read_patterns (φ : Pattern Sig) :
    (0 < φ.expr.length) ∧
    ((∃ x : EVar, φ = evar x) ∨ (∃ X : SVar, φ = svar X) ∨ (∃ σ : Sig, φ = const σ) ∨
      (∃ ψ χ : Pattern Sig, φ = appl ψ χ) ∨ (∃ ψ χ : Pattern Sig, φ = imp ψ χ) ∨
      (∃ (x : EVar) (ψ : Pattern Sig), φ = ex x ψ) ∨
      (∃ (X : SVar) (ψ : Pattern Sig), φ = mu X ψ)) ∧
    (∀ k : ℕ, 0 < k → k < φ.expr.length → ¬ IsPattern (φ.expr.take k)) ∧
    (((∃ x : EVar, φ = evar x) →
        ¬ (∃ X : SVar, φ = svar X) ∧ ¬ (∃ σ : Sig, φ = const σ) ∧
        ¬ (∃ ψ χ : Pattern Sig, φ = appl ψ χ) ∧ ¬ (∃ ψ χ : Pattern Sig, φ = imp ψ χ) ∧
        ¬ (∃ (x : EVar) (ψ : Pattern Sig), φ = ex x ψ) ∧
        ¬ (∃ (X : SVar) (ψ : Pattern Sig), φ = mu X ψ)) ∧
     ((∃ X : SVar, φ = svar X) →
        ¬ (∃ σ : Sig, φ = const σ) ∧ ¬ (∃ ψ χ : Pattern Sig, φ = appl ψ χ) ∧
        ¬ (∃ ψ χ : Pattern Sig, φ = imp ψ χ) ∧ ¬ (∃ (x : EVar) (ψ : Pattern Sig), φ = ex x ψ) ∧
        ¬ (∃ (X : SVar) (ψ : Pattern Sig), φ = mu X ψ)) ∧
     ((∃ σ : Sig, φ = const σ) →
        ¬ (∃ ψ χ : Pattern Sig, φ = appl ψ χ) ∧ ¬ (∃ ψ χ : Pattern Sig, φ = imp ψ χ) ∧
        ¬ (∃ (x : EVar) (ψ : Pattern Sig), φ = ex x ψ) ∧
        ¬ (∃ (X : SVar) (ψ : Pattern Sig), φ = mu X ψ)) ∧
     ((∃ ψ χ : Pattern Sig, φ = appl ψ χ) →
        ¬ (∃ ψ χ : Pattern Sig, φ = imp ψ χ) ∧ ¬ (∃ (x : EVar) (ψ : Pattern Sig), φ = ex x ψ) ∧
        ¬ (∃ (X : SVar) (ψ : Pattern Sig), φ = mu X ψ)) ∧
     ((∃ ψ χ : Pattern Sig, φ = imp ψ χ) →
        ¬ (∃ (x : EVar) (ψ : Pattern Sig), φ = ex x ψ) ∧
        ¬ (∃ (X : SVar) (ψ : Pattern Sig), φ = mu X ψ)) ∧
     ((∃ (x : EVar) (ψ : Pattern Sig), φ = ex x ψ) →
        ¬ (∃ (X : SVar) (ψ : Pattern Sig), φ = mu X ψ)) ∧
     (∀ x y : EVar, (evar x : Pattern Sig) = evar y → x = y) ∧
     (∀ X Y : SVar, (svar X : Pattern Sig) = svar Y → X = Y) ∧
     (∀ σ τ : Sig, (const σ : Pattern Sig) = const τ → σ = τ) ∧
     (∀ φ1 φ2 ψ1 ψ2 : Pattern Sig, appl φ1 ψ1 = appl φ2 ψ2 → φ1 = φ2 ∧ ψ1 = ψ2) ∧
     (∀ φ1 φ2 ψ1 ψ2 : Pattern Sig, imp φ1 ψ1 = imp φ2 ψ2 → φ1 = φ2 ∧ ψ1 = ψ2) ∧
     (∀ (x y : EVar) (ψ1 ψ2 : Pattern Sig), ex x ψ1 = ex y ψ2 → x = y ∧ ψ1 = ψ2) ∧
     (∀ (X Y : SVar) (ψ1 ψ2 : Pattern Sig), mu X ψ1 = mu Y ψ2 → X = Y ∧ ψ1 = ψ2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · induction φ using Pattern.ind <;> simp
  · induction φ using Pattern.ind with
    | hevar x => exact Or.inl ⟨x, rfl⟩
    | hsvar X => exact Or.inr (Or.inl ⟨X, rfl⟩)
    | hconst σ => exact Or.inr (Or.inr (Or.inl ⟨σ, rfl⟩))
    | happl ψ χ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, χ, rfl⟩)))
    | himp ψ χ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, χ, rfl⟩))))
    | hex x ψ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ψ, rfl⟩)))))
    | hmu X ψ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨X, ψ, rfl⟩)))))
  · intro k hk0 hkn htake
    have hcat : φ.expr.take k ++ φ.expr.drop k = φ.expr ++ [] := by simp
    obtain ⟨heq, _⟩ := isPattern_append_inj htake φ.isPattern hcat
    have hlen : (φ.expr.take k).length = φ.expr.length := congrArg List.length heq
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hkn)] at hlen
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
      fun _ _ => evar_inj.mp, fun _ _ => svar_inj.mp, fun _ _ => const_inj.mp,
      fun _ _ _ _ => appl_inj, fun _ _ _ _ => imp_inj,
      fun _ _ _ _ => ex_inj, fun _ _ _ _ => mu_inj⟩
    · rintro ⟨x, rfl⟩
      refine ⟨by rintro ⟨X, h⟩; simp at h, by rintro ⟨σ, h⟩; simp at h,
        by rintro ⟨ψ, χ, h⟩; simp at h, by rintro ⟨ψ, χ, h⟩; simp at h,
        by rintro ⟨y, ψ, h⟩; simp at h, by rintro ⟨X, ψ, h⟩; simp at h⟩
    · rintro ⟨X, rfl⟩
      refine ⟨by rintro ⟨σ, h⟩; simp at h, by rintro ⟨ψ, χ, h⟩; simp at h,
        by rintro ⟨ψ, χ, h⟩; simp at h, by rintro ⟨y, ψ, h⟩; simp at h,
        by rintro ⟨Y, ψ, h⟩; simp at h⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨by rintro ⟨ψ, χ, h⟩; simp at h, by rintro ⟨ψ, χ, h⟩; simp at h,
        by rintro ⟨y, ψ, h⟩; simp at h, by rintro ⟨X, ψ, h⟩; simp at h⟩
    · rintro ⟨ψ1, χ1, rfl⟩
      refine ⟨by rintro ⟨ψ2, χ2, h⟩; simp at h, by rintro ⟨y, ψ, h⟩; simp at h,
        by rintro ⟨X, ψ, h⟩; simp at h⟩
    · rintro ⟨ψ1, χ1, rfl⟩
      exact ⟨by rintro ⟨y, ψ, h⟩; simp at h, by rintro ⟨X, ψ, h⟩; simp at h⟩
    · rintro ⟨x, ψ1, rfl⟩ ⟨X, ψ2, h⟩
      simp at h

/-- Proper nonempty initial segments of a pattern are not patterns. -/
theorem not_isPattern_take {φ : Pattern Sig} {k : ℕ} (hk0 : 0 < k) (hkn : k < φ.expr.length) :
    ¬ IsPattern (φ.expr.take k) :=
  (unique_read_patterns φ).2.2.1 k hk0 hkn

/-- Slice `e_i ... e_j` of an expression `e` with 0-based inclusive bounds `i ≤ j`. -/
def subexpr (e : Expr Sig) (i j : ℕ) : Expr Sig :=
  (e.drop i).take (j + 1 - i)

@[simp]
theorem subexpr_length {e : Expr Sig} {i j : ℕ} (hij : i ≤ j) (hj : j < e.length) :
    (subexpr e i j).length = j + 1 - i := by
  simp only [subexpr, List.length_take, List.length_drop]
  omega

theorem subexpr_length_min (e : Expr Sig) (i j : ℕ) :
    (subexpr e i j).length = min (j + 1 - i) (e.length - i) := by
  simp only [subexpr, List.length_take, List.length_drop]

theorem subexpr_shift_add {a b : Expr Sig} {i j : ℕ} (hi : a.length ≤ i) (hij : i ≤ j) :
    subexpr (a ++ b) i j = subexpr b (i - a.length) (j - a.length) := by
  simp only [subexpr, List.drop_append, List.drop_eq_nil_of_le hi, List.nil_append]
  have hsub : j + 1 - i = (j - a.length) + 1 - (i - a.length) := by omega
  rw [hsub]

theorem subexpr_take_left {a b : Expr Sig} {i j : ℕ} (hij : i ≤ j) (hj : j < a.length) :
    subexpr (a ++ b) i j = subexpr a i j := by
  simp only [subexpr]
  have hia : i ≤ a.length := by omega
  rw [List.drop_append_of_le_length hia]
  exact List.take_append_of_le_length (by rw [List.length_drop]; omega)

theorem subexpr_full {e : Expr Sig} (hne : 0 < e.length) :
    subexpr e 0 (e.length - 1) = e := by
  simp only [subexpr, List.drop_zero, Nat.sub_zero]
  have hlen : e.length - 1 + 1 = e.length := by omega
  rw [hlen, List.take_length]

theorem subexpr_prefix_of_lt {e : Expr Sig} {i j k : ℕ}
    (hij : i ≤ j) (hjk : j < k) :
    (subexpr e i k).take (j + 1 - i) = subexpr e i j := by
  simp only [subexpr, List.take_take]
  have hmin : min (j + 1 - i) (k + 1 - i) = j + 1 - i := by omega
  rw [hmin]

@[simp]
theorem subexpr_cons_zero_zero (s : Sym Sig) (rest : Expr Sig) :
    subexpr (s :: rest) 0 0 = [s] := by
  simp [subexpr]

theorem subexpr_take_prefix {a b : Expr Sig} {j : ℕ} (hj : a.length ≤ j + 1) :
    (subexpr (a ++ b) 0 j).take a.length = a := by
  simp only [subexpr, List.drop_zero, Nat.sub_zero, List.take_take, Nat.min_eq_left hj]
  exact List.take_left

theorem subexpr_take_one_at {s : Sym Sig} {e : Expr Sig} {i j : ℕ}
    (hij : i ≤ j) (hi : e[i]? = some s) :
    (subexpr e i j).take 1 = [s] := by
  simp only [subexpr, List.take_take]
  have hmin : min 1 (j + 1 - i) = 1 := by omega
  rw [hmin]
  cases h : e.drop i with
  | nil =>
    have hge := List.drop_eq_nil_iff.mp h
    have := List.getElem?_eq_none hge
    simp_all
  | cons a tl =>
    have hhead : (e.drop i)[0]? = some a := by simp [h]
    rw [List.getElem?_drop, Nat.add_zero, hi] at hhead
    cases hhead; rfl

private theorem subexpr_singleton_shift {s : Sym Sig} {e : Expr Sig} {i j : ℕ}
    (hi : 0 < i) (hij : i ≤ j) :
    subexpr (s :: e) i j = subexpr e (i - 1) (j - 1) := by
  change subexpr ([s] ++ e) i j = subexpr e (i - 1) (j - 1)
  exact subexpr_shift_add (by simp; omega) hij

private theorem subexpr_cons2_shift {s1 s2 : Sym Sig} {e : Expr Sig} {i j : ℕ}
    (hi : 2 ≤ i) (hij : i ≤ j) :
    subexpr (s1 :: s2 :: e) i j = subexpr e (i - 2) (j - 2) := by
  change subexpr ([s1, s2] ++ e) i j = subexpr e (i - 2) (j - 2)
  exact subexpr_shift_add (by simp; omega) hij

private theorem unique_subpat_exists_mu_aux {e : Expr Sig} {i j k : ℕ}
    (hij : i ≤ j) (hj : j < e.length) (hpj : IsPattern (subexpr e i j))
    (hik : i ≤ k) (hk : k < e.length) (hpk : IsPattern (subexpr e i k)) : j = k := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exfalso
    have hlen : (subexpr e i k).length = k + 1 - i := subexpr_length hik hk
    have hsub := not_isPattern_take (φ := ⟨subexpr e i k, hpk⟩) (k := j + 1 - i)
      (by omega) (by rw [hlen]; omega)
    rw [subexpr_prefix_of_lt hij hjk] at hsub
    exact hsub hpj
  · rfl
  · exfalso
    have hlen : (subexpr e i j).length = j + 1 - i := subexpr_length hij hj
    have hsub := not_isPattern_take (φ := ⟨subexpr e i j, hpj⟩) (k := k + 1 - i)
      (by omega) (by rw [hlen]; omega)
    rw [subexpr_prefix_of_lt hik hkj] at hsub
    exact hsub hpk

private theorem unique_subpat_exists_mu_bin {s : Sym Sig} {ψ χ : Pattern Sig}
    (hs : s ≠ .ex ∧ s ≠ .mu)
    (ihψ : ∀ {i : ℕ}, (ψ.expr[i]? = some .ex ∨ ψ.expr[i]? = some .mu) →
      ∃ j : ℕ, i < j ∧ j < ψ.expr.length ∧ IsPattern (subexpr ψ.expr i j))
    (ihχ : ∀ {i : ℕ}, (χ.expr[i]? = some .ex ∨ χ.expr[i]? = some .mu) →
      ∃ j : ℕ, i < j ∧ j < χ.expr.length ∧ IsPattern (subexpr χ.expr i j))
    {i : ℕ} (hi : (s :: ψ.expr ++ χ.expr)[i]? = some .ex ∨
      (s :: ψ.expr ++ χ.expr)[i]? = some .mu) :
    ∃ j : ℕ, i < j ∧ j < (s :: ψ.expr ++ χ.expr).length ∧
      IsPattern (subexpr (s :: ψ.expr ++ χ.expr) i j) := by
  have hi0 : i ≠ 0 := by rintro rfl; rcases hi with h | h <;> simp [hs.1, hs.2] at h
  have hi' : (ψ.expr ++ χ.expr)[i - 1]? = some .ex ∨
      (ψ.expr ++ χ.expr)[i - 1]? = some .mu := by
    rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩; simpa using hi
  by_cases hm : i - 1 < ψ.expr.length
  · rw [List.getElem?_append_left hm] at hi'
    obtain ⟨j, hij, hj, hpat⟩ := ihψ hi'
    refine ⟨j + 1, by omega, by simp; omega, ?_⟩
    rw [show s :: ψ.expr ++ χ.expr = (s :: ψ.expr) ++ χ.expr from rfl,
      subexpr_take_left (by omega) (by simp; omega),
      subexpr_singleton_shift (by omega) (by omega)]
    simpa using hpat
  · rw [List.getElem?_append_right (by omega)] at hi'
    obtain ⟨j, hij, hj, hpat⟩ := ihχ hi'
    refine ⟨j + 1 + ψ.expr.length, by omega, by simp; omega, ?_⟩
    rw [show s :: ψ.expr ++ χ.expr = (s :: ψ.expr) ++ χ.expr from rfl,
      subexpr_shift_add (by simp; omega) (by omega)]
    have h1 : i - (s :: ψ.expr).length = i - 1 - ψ.expr.length := by simp; omega
    have h2 : j + 1 + ψ.expr.length - (s :: ψ.expr).length = j := by simp; omega
    rw [h1, h2]; exact hpat

private theorem unique_subpat_exists_mu_binder {s1 s2 : Sym Sig} {ψ : Pattern Sig}
    (hs2 : s2 ≠ .ex ∧ s2 ≠ .mu)
    (hfull : IsPattern (s1 :: s2 :: ψ.expr))
    (ihψ : ∀ {i : ℕ}, (ψ.expr[i]? = some .ex ∨ ψ.expr[i]? = some .mu) →
      ∃ j : ℕ, i < j ∧ j < ψ.expr.length ∧ IsPattern (subexpr ψ.expr i j))
    {i : ℕ} (hi : (s1 :: s2 :: ψ.expr)[i]? = some .ex ∨
      (s1 :: s2 :: ψ.expr)[i]? = some .mu) :
    ∃ j : ℕ, i < j ∧ j < (s1 :: s2 :: ψ.expr).length ∧
      IsPattern (subexpr (s1 :: s2 :: ψ.expr) i j) := by
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨(s1 :: s2 :: ψ.expr).length - 1, by simp, by simp, ?_⟩
    rw [subexpr_full (by simp)]; exact hfull
  · have hi1 : i ≠ 1 := by rintro rfl; rcases hi with h | h <;> simp [hs2.1, hs2.2] at h
    have hi2 : 2 ≤ i := by omega
    have hi' : ψ.expr[i - 2]? = some .ex ∨ ψ.expr[i - 2]? = some .mu := by
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; simpa using hi
    obtain ⟨j, hij, hj, hpat⟩ := ihψ hi'
    refine ⟨j + 2, by omega, by simp; omega, ?_⟩
    rw [subexpr_cons2_shift hi2 (by omega)]; simpa using hpat

private theorem unique_subpat_exists_mu_ex {φ : Pattern Sig} :
    ∀ {i : ℕ}, (φ.expr[i]? = some .ex ∨ φ.expr[i]? = some .mu) →
      ∃ j : ℕ, i < j ∧ j < φ.expr.length ∧ IsPattern (subexpr φ.expr i j) := by
  induction φ using Pattern.ind with
  | hevar x => intro i hi; cases i <;> rcases hi with h | h <;> simp at h
  | hsvar X => intro i hi; cases i <;> rcases hi with h | h <;> simp at h
  | hconst σ => intro i hi; cases i <;> rcases hi with h | h <;> simp at h
  | happl ψ χ ihψ ihχ =>
    intro i hi
    simpa [appl_expr] using unique_subpat_exists_mu_bin (s := .appl) (by simp) ihψ ihχ hi
  | himp ψ χ ihψ ihχ =>
    intro i hi
    simpa [imp_expr] using unique_subpat_exists_mu_bin (s := .imp) (by simp) ihψ ihχ hi
  | hex x ψ ihψ =>
    intro i hi
    simpa [ex_expr] using unique_subpat_exists_mu_binder (s1 := .ex) (s2 := .evar x)
      (by simp) (ex x ψ).isPattern ihψ hi
  | hmu X ψ ihψ =>
    intro i hi
    simpa [mu_expr] using unique_subpat_exists_mu_binder (s1 := .mu) (s2 := .svar X)
      (by simp) (mu X ψ).isPattern ihψ hi

/-- Unique subpattern span starting at a quantifier or binder position `i`. -/
theorem unique_subpat_exists_mu (φ : Pattern Sig) {i : ℕ}
    (hi : φ.expr[i]? = some .ex ∨ φ.expr[i]? = some .mu) :
    ∃! j : ℕ, i < j ∧ j < φ.expr.length ∧ IsPattern (subexpr φ.expr i j) := by
  obtain ⟨j, hj⟩ := unique_subpat_exists_mu_ex hi
  exact ⟨j, hj, fun k hk =>
    unique_subpat_exists_mu_aux hk.1.le hk.2.1 hk.2.2 hj.1.le hj.2.1 hj.2.2⟩

private theorem unique_subpat_to_appl_bin {s : Sym Sig} {ψ χ : Pattern Sig}
    (ihψ : ∀ {i : ℕ}, (ψ.expr[i]? = some .appl ∨ ψ.expr[i]? = some .imp) →
      ∃ p : ℕ × ℕ, i < p.1 ∧ p.1 < p.2 ∧ p.2 < ψ.expr.length ∧
        IsPattern (subexpr ψ.expr (i + 1) p.1) ∧
        IsPattern (subexpr ψ.expr (p.1 + 1) p.2))
    (ihχ : ∀ {i : ℕ}, (χ.expr[i]? = some .appl ∨ χ.expr[i]? = some .imp) →
      ∃ p : ℕ × ℕ, i < p.1 ∧ p.1 < p.2 ∧ p.2 < χ.expr.length ∧
        IsPattern (subexpr χ.expr (i + 1) p.1) ∧
        IsPattern (subexpr χ.expr (p.1 + 1) p.2))
    {i : ℕ} (hi : (s :: ψ.expr ++ χ.expr)[i]? = some .appl ∨
      (s :: ψ.expr ++ χ.expr)[i]? = some .imp) :
    ∃ p : ℕ × ℕ, i < p.1 ∧ p.1 < p.2 ∧ p.2 < (s :: ψ.expr ++ χ.expr).length ∧
      IsPattern (subexpr (s :: ψ.expr ++ χ.expr) (i + 1) p.1) ∧
      IsPattern (subexpr (s :: ψ.expr ++ χ.expr) (p.1 + 1) p.2) := by
  have hψpos := (unique_read_patterns ψ).1
  have hχpos := (unique_read_patterns χ).1
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨(ψ.expr.length, ψ.expr.length + χ.expr.length),
      hψpos, by omega, by simp, ?_, ?_⟩
    · change IsPattern (subexpr ((s :: ψ.expr) ++ χ.expr) 1 ψ.expr.length)
      rw [subexpr_take_left hψpos (by simp), subexpr_singleton_shift (by omega) hψpos]
      simpa [subexpr_full hψpos] using ψ.isPattern
    · change IsPattern (subexpr ((s :: ψ.expr) ++ χ.expr) (ψ.expr.length + 1)
        (ψ.expr.length + χ.expr.length))
      rw [subexpr_shift_add (by simp) (by omega)]
      have h1 : ψ.expr.length + 1 - (s :: ψ.expr).length = 0 := by simp
      have h2 : ψ.expr.length + χ.expr.length - (s :: ψ.expr).length = χ.expr.length - 1 := by
        simp; omega
      rw [h1, h2, subexpr_full hχpos]; exact χ.isPattern
  · have hi' : (ψ.expr ++ χ.expr)[i - 1]? = some .appl ∨
        (ψ.expr ++ χ.expr)[i - 1]? = some .imp := by
      rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, rfl⟩; simpa using hi
    by_cases hm : i - 1 < ψ.expr.length
    · rw [List.getElem?_append_left hm] at hi'
      obtain ⟨⟨j, l⟩, hij, hjl, hl, hp1, hp2⟩ := ihψ hi'
      refine ⟨(j + 1, l + 1), by omega, by omega, by simp; omega, ?_, ?_⟩
      · change IsPattern (subexpr ((s :: ψ.expr) ++ χ.expr) (i + 1) (j + 1))
        rw [subexpr_take_left (by omega) (by simp; omega),
          subexpr_singleton_shift (by omega) (by omega)]
        have h1 : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [h1]; exact hp1
      · change IsPattern (subexpr ((s :: ψ.expr) ++ χ.expr) (j + 1 + 1) (l + 1))
        rw [subexpr_take_left (by omega) (by simp; omega),
          subexpr_singleton_shift (by omega) (by omega)]
        exact hp2
    · rw [List.getElem?_append_right (by omega)] at hi'
      obtain ⟨⟨j, l⟩, hij, hjl, hl, hp1, hp2⟩ := ihχ hi'
      refine ⟨(j + 1 + ψ.expr.length, l + 1 + ψ.expr.length),
        by omega, by omega, by simp; omega, ?_, ?_⟩
      · change IsPattern (subexpr ((s :: ψ.expr) ++ χ.expr) (i + 1) (j + 1 + ψ.expr.length))
        rw [subexpr_shift_add (by simp; omega) (by omega)]
        have h1 : i + 1 - (s :: ψ.expr).length = (i - 1 - ψ.expr.length) + 1 := by simp; omega
        have h2 : j + 1 + ψ.expr.length - (s :: ψ.expr).length = j := by simp; omega
        rw [h1, h2]; exact hp1
      · change IsPattern (subexpr ((s :: ψ.expr) ++ χ.expr) (j + 1 + ψ.expr.length + 1)
          (l + 1 + ψ.expr.length))
        rw [subexpr_shift_add (by simp) (by omega)]
        have h1 : j + 1 + ψ.expr.length + 1 - (s :: ψ.expr).length = j + 1 := by simp
        have h2 : l + 1 + ψ.expr.length - (s :: ψ.expr).length = l := by simp; omega
        rw [h1, h2]; exact hp2

private theorem unique_subpat_to_appl_binder {s1 s2 : Sym Sig} {ψ : Pattern Sig}
    (hs1 : s1 ≠ .appl ∧ s1 ≠ .imp) (hs2 : s2 ≠ .appl ∧ s2 ≠ .imp)
    (ihψ : ∀ {i : ℕ}, (ψ.expr[i]? = some .appl ∨ ψ.expr[i]? = some .imp) →
      ∃ p : ℕ × ℕ, i < p.1 ∧ p.1 < p.2 ∧ p.2 < ψ.expr.length ∧
        IsPattern (subexpr ψ.expr (i + 1) p.1) ∧
        IsPattern (subexpr ψ.expr (p.1 + 1) p.2))
    {i : ℕ} (hi : (s1 :: s2 :: ψ.expr)[i]? = some .appl ∨
      (s1 :: s2 :: ψ.expr)[i]? = some .imp) :
    ∃ p : ℕ × ℕ, i < p.1 ∧ p.1 < p.2 ∧ p.2 < (s1 :: s2 :: ψ.expr).length ∧
      IsPattern (subexpr (s1 :: s2 :: ψ.expr) (i + 1) p.1) ∧
      IsPattern (subexpr (s1 :: s2 :: ψ.expr) (p.1 + 1) p.2) := by
  have hi0 : i ≠ 0 := by rintro rfl; rcases hi with h | h <;> simp [hs1.1, hs1.2] at h
  have hi1 : i ≠ 1 := by rintro rfl; rcases hi with h | h <;> simp [hs2.1, hs2.2] at h
  have hi2 : 2 ≤ i := by omega
  have hi' : ψ.expr[i - 2]? = some .appl ∨ ψ.expr[i - 2]? = some .imp := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; simpa using hi
  obtain ⟨⟨j, l⟩, hij, hjl, hl, hp1, hp2⟩ := ihψ hi'
  refine ⟨(j + 2, l + 2), by omega, by omega, by simp; omega, ?_, ?_⟩
  · rw [subexpr_cons2_shift (by omega) (by omega)]
    have h1 : i + 1 - 2 = (i - 2) + 1 := by omega
    rw [h1]; exact hp1
  · rw [subexpr_cons2_shift (by omega) (by omega)]
    exact hp2

private theorem unique_subpat_to_appl_ex {φ : Pattern Sig} :
    ∀ {i : ℕ}, (φ.expr[i]? = some .appl ∨ φ.expr[i]? = some .imp) →
      ∃ p : ℕ × ℕ, i < p.1 ∧ p.1 < p.2 ∧ p.2 < φ.expr.length ∧
        IsPattern (subexpr φ.expr (i + 1) p.1) ∧
        IsPattern (subexpr φ.expr (p.1 + 1) p.2) := by
  induction φ using Pattern.ind with
  | hevar x => intro i hi; cases i <;> rcases hi with h | h <;> simp at h
  | hsvar X => intro i hi; cases i <;> rcases hi with h | h <;> simp at h
  | hconst σ => intro i hi; cases i <;> rcases hi with h | h <;> simp at h
  | happl ψ χ ihψ ihχ =>
    intro i hi; simpa [appl_expr] using unique_subpat_to_appl_bin (s := .appl) ihψ ihχ hi
  | himp ψ χ ihψ ihχ =>
    intro i hi; simpa [imp_expr] using unique_subpat_to_appl_bin (s := .imp) ihψ ihχ hi
  | hex x ψ ihψ =>
    intro i hi
    simpa [ex_expr] using unique_subpat_to_appl_binder (s1 := .ex) (s2 := .evar x)
      (by simp) (by simp) ihψ hi
  | hmu X ψ ihψ =>
    intro i hi
    simpa [mu_expr] using unique_subpat_to_appl_binder (s1 := .mu) (s2 := .svar X)
      (by simp) (by simp) ihψ hi

/-- Unique left and right subpattern spans starting after `Appl` or `→` at position `i`. -/
theorem unique_subpat_to_appl (φ : Pattern Sig) {i : ℕ}
    (hi : φ.expr[i]? = some .appl ∨ φ.expr[i]? = some .imp) :
    ∃! p : ℕ × ℕ,
      i < p.1 ∧ p.1 < p.2 ∧ p.2 < φ.expr.length ∧
      IsPattern (subexpr φ.expr (i + 1) p.1) ∧
      IsPattern (subexpr φ.expr (p.1 + 1) p.2) := by
  obtain ⟨p, hp⟩ := unique_subpat_to_appl_ex hi
  refine ⟨p, hp, ?_⟩
  rintro ⟨j1, l1⟩ ⟨hij1, hjl1, hl1, hp1, hq1⟩
  rcases p with ⟨j2, l2⟩
  rcases hp with ⟨hij2, hjl2, hl2, hp2, hq2⟩
  have hj : j1 = j2 :=
    unique_subpat_exists_mu_aux (i := i + 1) (by omega) (by omega) hp1 (by omega) (by omega) hp2
  subst hj
  have hl : l1 = l2 :=
    unique_subpat_exists_mu_aux (i := j1 + 1) (by omega) hl1 hq1 (by omega) hl2 hq2
  subst hl; rfl

private theorem ptreeExpr_inj : ∀ {t1 t2 : PTree Sig}, ptreeExpr t1 = ptreeExpr t2 → t1 = t2
  | .evar x, .evar y, h => by
    simp only [ptreeExpr, List.cons.injEq, Sym.evar.injEq, and_true] at h
    rw [h]
  | .svar X, .svar Y, h => by
    simp only [ptreeExpr, List.cons.injEq, Sym.svar.injEq, and_true] at h
    rw [h]
  | .const σ, .const τ, h => by
    simp only [ptreeExpr, List.cons.injEq, Sym.const.injEq, and_true] at h
    rw [h]
  | .appl t1 t2, .appl u1 u2, h => by
    simp only [ptreeExpr, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := isPattern_append_inj (ptreeExpr_isPattern t1) (ptreeExpr_isPattern u1) h
    rw [ptreeExpr_inj h1, ptreeExpr_inj h2]
  | .imp t1 t2, .imp u1 u2, h => by
    simp only [ptreeExpr, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := isPattern_append_inj (ptreeExpr_isPattern t1) (ptreeExpr_isPattern u1) h
    rw [ptreeExpr_inj h1, ptreeExpr_inj h2]
  | .ex x t, .ex y u, h => by
    simp only [ptreeExpr, List.cons.injEq, Sym.evar.injEq, true_and] at h
    rw [h.1, ptreeExpr_inj h.2]
  | .mu X t, .mu Y u, h => by
    simp only [ptreeExpr, List.cons.injEq, Sym.svar.injEq, true_and] at h
    rw [h.1, ptreeExpr_inj h.2]
  | .evar _, .svar _, h | .evar _, .const _, h | .evar _, .appl _ _, h | .evar _, .imp _ _, h
  | .evar _, .ex _ _, h | .evar _, .mu _ _, h
  | .svar _, .evar _, h | .svar _, .const _, h | .svar _, .appl _ _, h | .svar _, .imp _ _, h
  | .svar _, .ex _ _, h | .svar _, .mu _ _, h
  | .const _, .evar _, h | .const _, .svar _, h | .const _, .appl _ _, h | .const _, .imp _ _, h
  | .const _, .ex _ _, h | .const _, .mu _ _, h
  | .appl _ _, .evar _, h | .appl _ _, .svar _, h | .appl _ _, .const _, h | .appl _ _, .imp _ _, h
  | .appl _ _, .ex _ _, h | .appl _ _, .mu _ _, h
  | .imp _ _, .evar _, h | .imp _ _, .svar _, h | .imp _ _, .const _, h | .imp _ _, .appl _ _, h
  | .imp _ _, .ex _ _, h | .imp _ _, .mu _ _, h
  | .ex _ _, .evar _, h | .ex _ _, .svar _, h | .ex _ _, .const _, h | .ex _ _, .appl _ _, h
  | .ex _ _, .imp _ _, h | .ex _ _, .mu _ _, h
  | .mu _ _, .evar _, h | .mu _ _, .svar _, h | .mu _ _, .const _, h | .mu _ _, .appl _ _, h
  | .mu _ _, .imp _ _, h | .mu _ _, .ex _ _, h => by simp [ptreeExpr] at h

private def parsePattern (φ : Pattern Sig) : PTree Sig :=
  match parsePrefix φ.expr.length φ.expr with
  | some (t, _) => t
  | none => .evar 0

private theorem ptreeToPattern_parsePattern (φ : Pattern Sig) :
    ptreeToPattern (parsePattern φ) = φ := by
  have h := parsePrefix_append φ.isPattern (le_refl φ.expr.length) []
  rw [List.append_nil] at h
  obtain ⟨t, ht, hp⟩ := h
  apply Pattern.ext
  change ptreeExpr (parsePattern φ) = φ.expr
  simp [parsePattern, hp, ht]

private theorem parsePattern_ptreeToPattern (t : PTree Sig) :
    parsePattern (ptreeToPattern t) = t := by
  have h := parsePrefix_append (ptreeExpr_isPattern t) (le_refl (ptreeExpr t).length) []
  rw [List.append_nil] at h
  obtain ⟨t', ht', hp⟩ := h
  change (match parsePrefix (ptreeExpr t).length (ptreeExpr t) with
    | some (u, _) => u
    | none => .evar 0) = t
  rw [hp]
  exact ptreeExpr_inj ht'

private def foldPTree {D : Type v}
    (gEVar : EVar → D) (gSVar : SVar → D) (gConst : Sig → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D)
    (gMu : D → SVar → Pattern Sig → D) : PTree Sig → D
  | .evar x => gEVar x
  | .svar X => gSVar X
  | .const σ => gConst σ
  | .appl t1 t2 =>
    gAppl (foldPTree gEVar gSVar gConst gAppl gImp gEx gMu t1)
      (foldPTree gEVar gSVar gConst gAppl gImp gEx gMu t2)
      (ptreeToPattern t1) (ptreeToPattern t2)
  | .imp t1 t2 =>
    gImp (foldPTree gEVar gSVar gConst gAppl gImp gEx gMu t1)
      (foldPTree gEVar gSVar gConst gAppl gImp gEx gMu t2)
      (ptreeToPattern t1) (ptreeToPattern t2)
  | .ex x t => gEx (foldPTree gEVar gSVar gConst gAppl gImp gEx gMu t) x (ptreeToPattern t)
  | .mu X t => gMu (foldPTree gEVar gSVar gConst gAppl gImp gEx gMu t) X (ptreeToPattern t)

/-- Structural recursion combinator on `Pattern Sig` justified by unique readability. -/
def fold {D : Type v}
    (gEVar : EVar → D) (gSVar : SVar → D) (gConst : Sig → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D)
    (gMu : D → SVar → Pattern Sig → D)
    (φ : Pattern Sig) : D :=
  foldPTree gEVar gSVar gConst gAppl gImp gEx gMu (parsePattern φ)

@[simp]
theorem fold_evar {D : Type v}
    (gEVar : EVar → D) (gSVar : SVar → D) (gConst : Sig → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D) (gMu : D → SVar → Pattern Sig → D) (x : EVar) :
    fold gEVar gSVar gConst gAppl gImp gEx gMu (evar x) = gEVar x := by
  have h := parsePattern_ptreeToPattern (.evar x : PTree Sig)
  change foldPTree gEVar gSVar gConst gAppl gImp gEx gMu
    (parsePattern (ptreeToPattern (.evar x))) = gEVar x
  rw [h]; rfl

@[simp]
theorem fold_svar {D : Type v}
    (gEVar : EVar → D) (gSVar : SVar → D) (gConst : Sig → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D) (gMu : D → SVar → Pattern Sig → D) (X : SVar) :
    fold gEVar gSVar gConst gAppl gImp gEx gMu (svar X) = gSVar X := by
  have h := parsePattern_ptreeToPattern (.svar X : PTree Sig)
  change foldPTree gEVar gSVar gConst gAppl gImp gEx gMu
    (parsePattern (ptreeToPattern (.svar X))) = gSVar X
  rw [h]; rfl

@[simp]
theorem fold_const {D : Type v}
    (gEVar : EVar → D) (gSVar : SVar → D) (gConst : Sig → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D) (gMu : D → SVar → Pattern Sig → D) (σ : Sig) :
    fold gEVar gSVar gConst gAppl gImp gEx gMu (const σ) = gConst σ := by
  have h := parsePattern_ptreeToPattern (.const σ : PTree Sig)
  change foldPTree gEVar gSVar gConst gAppl gImp gEx gMu
    (parsePattern (ptreeToPattern (.const σ))) = gConst σ
  rw [h]; rfl

private theorem ptreeExpr_parsePattern (φ : Pattern Sig) :
    ptreeExpr (parsePattern φ) = φ.expr :=
  congrArg Pattern.expr (ptreeToPattern_parsePattern φ)

@[simp]
theorem fold_appl {D : Type v}
    (gEVar : EVar → D) (gSVar : SVar → D) (gConst : Sig → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D) (gMu : D → SVar → Pattern Sig → D)
    (φ ψ : Pattern Sig) :
    fold gEVar gSVar gConst gAppl gImp gEx gMu (appl φ ψ) =
      gAppl (fold gEVar gSVar gConst gAppl gImp gEx gMu φ)
        (fold gEVar gSVar gConst gAppl gImp gEx gMu ψ) φ ψ := by
  have h := parsePattern_ptreeToPattern (.appl (parsePattern φ) (parsePattern ψ))
  have hφ : ptreeToPattern (parsePattern φ) = φ := ptreeToPattern_parsePattern φ
  have hψ : ptreeToPattern (parsePattern ψ) = ψ := ptreeToPattern_parsePattern ψ
  have heq : ptreeToPattern (.appl (parsePattern φ) (parsePattern ψ)) = appl φ ψ := by
    apply Pattern.ext
    change .appl :: (ptreeExpr (parsePattern φ) ++ ptreeExpr (parsePattern ψ)) =
      .appl :: (φ.expr ++ ψ.expr)
    rw [ptreeExpr_parsePattern φ, ptreeExpr_parsePattern ψ]
  rw [← heq]
  change foldPTree gEVar gSVar gConst gAppl gImp gEx gMu
    (parsePattern (ptreeToPattern (.appl (parsePattern φ) (parsePattern ψ)))) = _
  rw [h]; simp [foldPTree, fold, hφ, hψ]

@[simp]
theorem fold_imp {D : Type v}
    (gEVar : EVar → D) (gSVar : SVar → D) (gConst : Sig → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D) (gMu : D → SVar → Pattern Sig → D)
    (φ ψ : Pattern Sig) :
    fold gEVar gSVar gConst gAppl gImp gEx gMu (imp φ ψ) =
      gImp (fold gEVar gSVar gConst gAppl gImp gEx gMu φ)
        (fold gEVar gSVar gConst gAppl gImp gEx gMu ψ) φ ψ := by
  have h := parsePattern_ptreeToPattern (.imp (parsePattern φ) (parsePattern ψ))
  have hφ : ptreeToPattern (parsePattern φ) = φ := ptreeToPattern_parsePattern φ
  have hψ : ptreeToPattern (parsePattern ψ) = ψ := ptreeToPattern_parsePattern ψ
  have heq : ptreeToPattern (.imp (parsePattern φ) (parsePattern ψ)) = imp φ ψ := by
    apply Pattern.ext
    change .imp :: (ptreeExpr (parsePattern φ) ++ ptreeExpr (parsePattern ψ)) =
      .imp :: (φ.expr ++ ψ.expr)
    rw [ptreeExpr_parsePattern φ, ptreeExpr_parsePattern ψ]
  rw [← heq]
  change foldPTree gEVar gSVar gConst gAppl gImp gEx gMu
    (parsePattern (ptreeToPattern (.imp (parsePattern φ) (parsePattern ψ)))) = _
  rw [h]; simp [foldPTree, fold, hφ, hψ]

@[simp]
theorem fold_ex {D : Type v}
    (gEVar : EVar → D) (gSVar : SVar → D) (gConst : Sig → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D) (gMu : D → SVar → Pattern Sig → D)
    (x : EVar) (φ : Pattern Sig) :
    fold gEVar gSVar gConst gAppl gImp gEx gMu (ex x φ) =
      gEx (fold gEVar gSVar gConst gAppl gImp gEx gMu φ) x φ := by
  have h := parsePattern_ptreeToPattern (.ex x (parsePattern φ))
  have hφ : ptreeToPattern (parsePattern φ) = φ := ptreeToPattern_parsePattern φ
  have heq : ptreeToPattern (.ex x (parsePattern φ)) = ex x φ := by
    apply Pattern.ext
    change .ex :: .evar x :: ptreeExpr (parsePattern φ) = .ex :: .evar x :: φ.expr
    rw [ptreeExpr_parsePattern φ]
  rw [← heq]
  change foldPTree gEVar gSVar gConst gAppl gImp gEx gMu
    (parsePattern (ptreeToPattern (.ex x (parsePattern φ)))) = _
  rw [h]; simp [foldPTree, fold, hφ]

@[simp]
theorem fold_mu {D : Type v}
    (gEVar : EVar → D) (gSVar : SVar → D) (gConst : Sig → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D) (gMu : D → SVar → Pattern Sig → D)
    (X : SVar) (φ : Pattern Sig) :
    fold gEVar gSVar gConst gAppl gImp gEx gMu (mu X φ) =
      gMu (fold gEVar gSVar gConst gAppl gImp gEx gMu φ) X φ := by
  have h := parsePattern_ptreeToPattern (.mu X (parsePattern φ))
  have hφ : ptreeToPattern (parsePattern φ) = φ := ptreeToPattern_parsePattern φ
  have heq : ptreeToPattern (.mu X (parsePattern φ)) = mu X φ := by
    apply Pattern.ext
    change .mu :: .svar X :: ptreeExpr (parsePattern φ) = .mu :: .svar X :: φ.expr
    rw [ptreeExpr_parsePattern φ]
  rw [← heq]
  change foldPTree gEVar gSVar gConst gAppl gImp gEx gMu
    (parsePattern (ptreeToPattern (.mu X (parsePattern φ)))) = _
  rw [h]; simp [foldPTree, fold, hφ]

/-- Recursion principle on patterns. -/
theorem recursion_principle {D : Type v}
    (g0 : { e : Expr Sig // IsAtomic e } → D)
    (gAppl gImp : D → D → Pattern Sig → Pattern Sig → D)
    (gEx : D → EVar → Pattern Sig → D)
    (gMu : D → SVar → Pattern Sig → D) :
    ∃! F : Pattern Sig → D,
      (∀ (e : Expr Sig) (he : IsAtomic e), F ⟨e, IsPattern.of_atomic he⟩ = g0 ⟨e, he⟩) ∧
      (∀ φ ψ : Pattern Sig, F (appl φ ψ) = gAppl (F φ) (F ψ) φ ψ) ∧
      (∀ φ ψ : Pattern Sig, F (imp φ ψ) = gImp (F φ) (F ψ) φ ψ) ∧
      (∀ (x : EVar) (φ : Pattern Sig), F (ex x φ) = gEx (F φ) x φ) ∧
      (∀ (X : SVar) (φ : Pattern Sig), F (mu X φ) = gMu (F φ) X φ) := by
  let F := fold
    (fun x => g0 ⟨[.evar x], Or.inl ⟨x, rfl⟩⟩)
    (fun X => g0 ⟨[.svar X], Or.inr (Or.inl ⟨X, rfl⟩)⟩)
    (fun σ => g0 ⟨[.const σ], Or.inr (Or.inr ⟨σ, rfl⟩)⟩)
    gAppl gImp gEx gMu
  refine ⟨F, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rcases he with ⟨x, rfl⟩ | ⟨X, rfl⟩ | ⟨σ, rfl⟩
    · exact fold_evar _ _ _ _ _ _ _ x
    · exact fold_svar _ _ _ _ _ _ _ X
    · exact fold_const _ _ _ _ _ _ _ σ
  · intro φ ψ; exact fold_appl _ _ _ _ _ _ _ φ ψ
  · intro φ ψ; exact fold_imp _ _ _ _ _ _ _ φ ψ
  · intro x φ; exact fold_ex _ _ _ _ _ _ _ x φ
  · intro X φ; exact fold_mu _ _ _ _ _ _ _ X φ
  · intro G ⟨hg0, hga, hgi, hge, hgm⟩
    funext φ
    induction φ using Pattern.ind with
    | hevar x => dsimp only [F]; rw [fold_evar]; exact hg0 [.evar x] (Or.inl ⟨x, rfl⟩)
    | hsvar X => dsimp only [F]; rw [fold_svar]; exact hg0 [.svar X] (Or.inr (Or.inl ⟨X, rfl⟩))
    | hconst σ => dsimp only [F]; rw [fold_const]; exact hg0 [.const σ] (Or.inr (Or.inr ⟨σ, rfl⟩))
    | happl φ ψ ih1 ih2 => dsimp only [F]; rw [fold_appl, hga, ih1, ih2]
    | himp φ ψ ih1 ih2 => dsimp only [F]; rw [fold_imp, hgi, ih1, ih2]
    | hex x φ ih => dsimp only [F]; rw [fold_ex, hge, ih]
    | hmu X φ ih => dsimp only [F]; rw [fold_mu, hgm, ih]

end UniqueReadability

end Pattern

end Papers.arxiv_2506_10088
