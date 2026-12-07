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

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Insert

/-!
# AML Contexts, Unique Readability, and Recursion Principle

This module formalizes the syntax, induction principle, unique readability, and recursion
principle for applicative matching logic (AML) contexts from Section 2.9 of Laurenţiu Leuştean,
*Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard Lean axioms.
`Papers.arxiv_2506_10088.ContextsAndDerived` re-exports this module alongside context
substitution, context free variables, and derived connectives.

## Main declarations

- `Papers.arxiv_2506_10088.ContextSym`, `ContextExpr`, `IsContext`, `IsContextAlt`,
  `isContext_iff_isContextAlt`.
- `Papers.arxiv_2506_10088.AMLContext`, `AMLContext.box`, `AMLContext.applLeft`,
  `AMLContext.applRight`, `AMLContext.induction_contexts`, `AMLContext.ind`,
  `AMLContext.boxCount`, `AMLContext.boxCount_eq_one`.
- `Papers.arxiv_2506_10088.AMLContext.unique_read_contexts`, `AMLContext.fold`,
  `AMLContext.recursion_principle_contexts`.

## Source correspondence

- `AML-language-contexts.tex`.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v

/-- Symbols for $\tau$-contexts `Sym_□ = Sym_τ ∪ {□} ∪ {Appl_□}`
(`AML-language-contexts.tex:4`). -/
inductive ContextSym (Sig : Type u) : Type u where
  /-- Embedded pattern symbol from `Sym Sig`. -/
  | ofSym : Sym Sig → ContextSym Sig
  /-- Hole symbol $\Box$. -/
  | box : ContextSym Sig
  /-- Context application symbol $\mathrm{Appl}_\Box$. -/
  | applC : ContextSym Sig
  deriving DecidableEq

/-- Finite Polish expressions over `ContextSym Sig`. -/
abbrev ContextExpr (Sig : Type u) : Type u := List (ContextSym Sig)

private inductive CTree (Sig : Type u) : Type u where
  | box : CTree Sig
  | applLeft : CTree Sig → Pattern Sig → CTree Sig
  | applRight : Pattern Sig → CTree Sig → CTree Sig

section ContextExpressions

variable {Sig : Type u}

/-- Injectivity of `ContextSym.ofSym`. -/
theorem ContextSym.ofSym_injective :
    Function.Injective (ContextSym.ofSym : Sym Sig → ContextSym Sig) :=
  fun _ _ h => by cases h; rfl

/-- Boolean predicate testing whether a context symbol is the hole $\Box$. -/
def ContextSym.isBox : ContextSym Sig → Bool
  | .box => true
  | .applC => false
  | .ofSym _ => false

/-- Definitional unfolding of `ContextSym.isBox`. -/
theorem ContextSym.isBox_def (s : ContextSym Sig) :
    s.isBox = match s with | .box => true | .applC => false | .ofSym _ => false := by
  cases s <;> simp [ContextSym.isBox]

@[simp] theorem ContextSym.isBox_box : (ContextSym.box : ContextSym Sig).isBox = true := by
  rw [ContextSym.isBox]

@[simp] theorem ContextSym.isBox_applC :
    (ContextSym.applC : ContextSym Sig).isBox = false := by
  rw [ContextSym.isBox]

@[simp] theorem ContextSym.isBox_ofSym (s : Sym Sig) :
    (ContextSym.ofSym s : ContextSym Sig).isBox = false := by
  rw [ContextSym.isBox]

/-- Inductive predicate characterizing Polish $\tau$-contexts
(`AML-language-contexts.tex:7-16`). -/
inductive IsContext : ContextExpr Sig → Prop where
  | box : IsContext [.box]
  | applLeft {C : ContextExpr Sig} {φ : Pattern Sig} :
      IsContext C → IsContext (.applC :: (C ++ φ.expr.map .ofSym))
  | applRight {φ : Pattern Sig} {C : ContextExpr Sig} :
      IsContext C → IsContext (.applC :: (φ.expr.map .ofSym ++ C))

/-- Impredicative definition of $\tau$-contexts (`AML-language-contexts.tex`). -/
def IsContextAlt (e : ContextExpr Sig) : Prop :=
  ∀ Γ : Set (ContextExpr Sig),
    [.box] ∈ Γ →
    (∀ (C : ContextExpr Sig) (φ : Pattern Sig),
      C ∈ Γ → (.applC :: (C ++ φ.expr.map .ofSym)) ∈ Γ) →
    (∀ (φ : Pattern Sig) (C : ContextExpr Sig),
      C ∈ Γ → (.applC :: (φ.expr.map .ofSym ++ C)) ∈ Γ) →
    e ∈ Γ

/-- Definitional unfolding of `IsContextAlt`. -/
theorem isContextAlt_def (e : ContextExpr Sig) :
    IsContextAlt e =
      ∀ Γ : Set (ContextExpr Sig),
        [.box] ∈ Γ →
        (∀ (C : ContextExpr Sig) (φ : Pattern Sig),
          C ∈ Γ → (.applC :: (C ++ φ.expr.map .ofSym)) ∈ Γ) →
        (∀ (φ : Pattern Sig) (C : ContextExpr Sig),
          C ∈ Γ → (.applC :: (φ.expr.map .ofSym ++ C)) ∈ Γ) →
        e ∈ Γ := by
  rw [IsContextAlt]

/-- Equivalence of inductive and impredicative definitions of contexts. -/
theorem isContext_iff_isContextAlt {e : ContextExpr Sig} : IsContext e ↔ IsContextAlt e := by
  constructor
  · intro h Γ hbox hleft hright
    induction h with
    | box => exact hbox
    | @applLeft C φ _ ih => exact hleft C φ ih
    | @applRight φ C _ ih => exact hright φ C ih
  · intro h
    exact h { d | IsContext d } IsContext.box
      (fun _ _ hc => IsContext.applLeft hc)
      (fun _ _ hc => IsContext.applRight hc)

end ContextExpressions

/-- Type of $\tau$-contexts, defined as expressions over `ContextSym Sig` satisfying
`IsContext`. -/
structure AMLContext (Sig : Type u) : Type u where
  /-- Underlying Polish context expression. -/
  expr : ContextExpr Sig
  /-- Proof that the expression is a well-formed $\tau$-context. -/
  isContext : IsContext expr

namespace AMLContext

section ConstructorsAndInduction

variable {Sig : Type u}

@[ext]
theorem ext {C1 C2 : AMLContext Sig} (h : C1.expr = C2.expr) : C1 = C2 := by
  cases C1; cases C2; subst h; rfl

/-- Hole context $\Box$. -/
def box : AMLContext Sig := ⟨[.box], IsContext.box⟩

/-- Left context application $\mathrm{Appl}_\Box\, C\, \varphi$. -/
def applLeft (C : AMLContext Sig) (φ : Pattern Sig) : AMLContext Sig :=
  ⟨.applC :: (C.expr ++ φ.expr.map .ofSym), IsContext.applLeft C.isContext⟩

/-- Right context application $\mathrm{Appl}_\Box\, \varphi\, C$. -/
def applRight (φ : Pattern Sig) (C : AMLContext Sig) : AMLContext Sig :=
  ⟨.applC :: (φ.expr.map .ofSym ++ C.expr), IsContext.applRight C.isContext⟩

/-- Definitional unfolding of `AMLContext.box`. -/
theorem box_def : (box : AMLContext Sig) = ⟨[.box], IsContext.box⟩ := by rw [box]

/-- Definitional unfolding of `AMLContext.applLeft`. -/
theorem applLeft_def (C : AMLContext Sig) (φ : Pattern Sig) :
    applLeft C φ = ⟨.applC :: (C.expr ++ φ.expr.map .ofSym), IsContext.applLeft C.isContext⟩ := by
  rw [applLeft]

/-- Definitional unfolding of `AMLContext.applRight`. -/
theorem applRight_def (φ : Pattern Sig) (C : AMLContext Sig) :
    applRight φ C =
      ⟨.applC :: (φ.expr.map .ofSym ++ C.expr), IsContext.applRight C.isContext⟩ := by
  rw [applRight]

@[simp] theorem box_expr : (box : AMLContext Sig).expr = [.box] := by rw [box]

@[simp] theorem applLeft_expr (C : AMLContext Sig) (φ : Pattern Sig) :
    (applLeft C φ).expr = .applC :: (C.expr ++ φ.expr.map .ofSym) := by rw [applLeft]

@[simp] theorem applRight_expr (φ : Pattern Sig) (C : AMLContext Sig) :
    (applRight φ C).expr = .applC :: (φ.expr.map .ofSym ++ C.expr) := by rw [applRight]

instance instInhabited : Inhabited (AMLContext Sig) := ⟨box⟩

instance instNontrivial : Nontrivial (AMLContext Sig) :=
  ⟨⟨box, applLeft box (Pattern.evar 0), fun h => by
    have h' := congrArg AMLContext.expr h
    simp at h'⟩⟩

/-- Induction principle on contexts. -/
theorem induction_contexts (Γ : Set (AMLContext Sig))
    (hbox : box ∈ Γ)
    (hleft : ∀ (C : AMLContext Sig) (φ : Pattern Sig), C ∈ Γ → applLeft C φ ∈ Γ)
    (hright : ∀ (φ : Pattern Sig) (C : AMLContext Sig), C ∈ Γ → applRight φ C ∈ Γ) :
    Γ = Set.univ := by
  ext C
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have halt : IsContextAlt C.expr := isContext_iff_isContextAlt.mp C.isContext
  have hmem := halt (AMLContext.expr '' Γ) ⟨box, hbox, rfl⟩
    (by
      rintro _ φ ⟨C1, hC1, rfl⟩
      exact ⟨applLeft C1 φ, hleft C1 φ hC1, by simp⟩)
    (by
      rintro φ _ ⟨C1, hC1, rfl⟩
      exact ⟨applRight φ C1, hright φ C1 hC1, by simp⟩)
  rcases hmem with ⟨D, hD, hDeq⟩
  rwa [← AMLContext.ext hDeq]

/-- Induction principle on `AMLContext Sig` stated as a Lean eliminator. -/
@[elab_as_elim]
theorem ind {P : AMLContext Sig → Prop}
    (hbox : P box)
    (hleft : ∀ (C : AMLContext Sig) (φ : Pattern Sig), P C → P (applLeft C φ))
    (hright : ∀ (φ : Pattern Sig) (C : AMLContext Sig), P C → P (applRight φ C))
    (C : AMLContext Sig) : P C := by
  have hu := induction_contexts { D : AMLContext Sig | P D } hbox hleft hright
  have hmem : C ∈ ({ D : AMLContext Sig | P D } : Set (AMLContext Sig)) := by
    rw [hu]; trivial
  exact hmem

/-- Number of occurrences of $\Box$ in `C.expr` (`AML-language-contexts.tex:58-69`). -/
def boxCount (C : AMLContext Sig) : ℕ :=
  C.expr.countP (ContextSym.isBox (Sig := Sig))

/-- Definitional unfolding of `AMLContext.boxCount`. -/
theorem boxCount_def (C : AMLContext Sig) :
    boxCount C = C.expr.countP (ContextSym.isBox (Sig := Sig)) := by
  rw [boxCount]

@[simp] theorem boxCount_box : boxCount (box : AMLContext Sig) = 1 := by
  simp [boxCount]

@[simp] theorem boxCount_applLeft (C : AMLContext Sig) (φ : Pattern Sig) :
    boxCount (applLeft C φ) = boxCount C := by
  simp [boxCount, List.countP_append]

@[simp] theorem boxCount_applRight (φ : Pattern Sig) (C : AMLContext Sig) :
    boxCount (applRight φ C) = boxCount C := by
  simp [boxCount, List.countP_append]

/-- Equivalence between `boxCount` and `List.count .box` when `DecidableEq Sig` is available. -/
theorem boxCount_eq_count [DecidableEq Sig] (C : AMLContext Sig) :
    boxCount C = C.expr.count .box := by
  rw [boxCount]
  induction C.expr with
  | nil => rfl
  | cons s tl ih => cases s <;> simp [ih]

/-- $\Box$ occurs exactly once in every context $C$ (`AML-language-contexts.tex:58-69`). -/
theorem boxCount_eq_one (C : AMLContext Sig) : boxCount C = 1 := by
  induction C using AMLContext.ind with
  | hbox => simp
  | hleft _ _ ih => simp [ih]
  | hright _ _ ih => simp [ih]

end ConstructorsAndInduction

section UniqueReadability

variable {Sig : Type u}

private def ctreeExpr : CTree Sig → ContextExpr Sig
  | .box => [.box]
  | .applLeft c φ => .applC :: (ctreeExpr c ++ φ.expr.map .ofSym)
  | .applRight φ c => .applC :: (φ.expr.map .ofSym ++ ctreeExpr c)

private theorem ctreeExpr_isContext : ∀ c : CTree Sig, IsContext (ctreeExpr c)
  | .box => IsContext.box
  | .applLeft c _ => IsContext.applLeft (ctreeExpr_isContext c)
  | .applRight _ c => IsContext.applRight (ctreeExpr_isContext c)

private def ctreeToContext (c : CTree Sig) : AMLContext Sig :=
  ⟨ctreeExpr c, ctreeExpr_isContext c⟩

private def parsePatPrefix : ℕ → ContextExpr Sig → Option (Pattern Sig × ContextExpr Sig)
  | 0, _ => none
  | _ + 1, .ofSym (.evar x) :: rest => some (Pattern.evar x, rest)
  | _ + 1, .ofSym (.svar X) :: rest => some (Pattern.svar X, rest)
  | _ + 1, .ofSym (.const σ) :: rest => some (Pattern.const σ, rest)
  | n + 1, .ofSym .appl :: rest =>
    match parsePatPrefix n rest with
    | none => none
    | some (φ, r1) =>
      match parsePatPrefix n r1 with
      | none => none
      | some (ψ, r2) => some (Pattern.appl φ ψ, r2)
  | n + 1, .ofSym .imp :: rest =>
    match parsePatPrefix n rest with
    | none => none
    | some (φ, r1) =>
      match parsePatPrefix n r1 with
      | none => none
      | some (ψ, r2) => some (Pattern.imp φ ψ, r2)
  | n + 1, .ofSym .ex :: .ofSym (.evar x) :: rest =>
    match parsePatPrefix n rest with
    | none => none
    | some (φ, r) => some (Pattern.ex x φ, r)
  | n + 1, .ofSym .mu :: .ofSym (.svar X) :: rest =>
    match parsePatPrefix n rest with
    | none => none
    | some (φ, r) => some (Pattern.mu X φ, r)
  | _ + 1, _ => none

private def parseCtxPrefix : ℕ → ContextExpr Sig → Option (CTree Sig × ContextExpr Sig)
  | 0, _ => none
  | _ + 1, .box :: rest => some (.box, rest)
  | n + 1, .applC :: rest =>
    match parseCtxPrefix n rest with
    | some (c, r1) =>
      match parsePatPrefix n r1 with
      | some (φ, r2) => some (.applLeft c φ, r2)
      | none => none
    | none =>
      match parsePatPrefix n rest with
      | some (φ, r1) =>
        match parseCtxPrefix n r1 with
        | some (c, r2) => some (.applRight φ c, r2)
        | none => none
      | none => none
  | _ + 1, _ => none

private theorem parsePatPrefix_append (φ : Pattern Sig) :
    ∀ {n : ℕ}, φ.expr.length ≤ n → ∀ (rest : ContextExpr Sig),
      parsePatPrefix n (φ.expr.map ContextSym.ofSym ++ rest) = some (φ, rest) := by
  induction φ using Pattern.ind with
  | hevar x => intro n hn rest; cases n with | zero => simp at hn | succ _ => rfl
  | hsvar X => intro n hn rest; cases n with | zero => simp at hn | succ _ => rfl
  | hconst σ => intro n hn rest; cases n with | zero => simp at hn | succ _ => rfl
  | happl φ ψ ihφ ihψ =>
    intro n hn rest
    simp only [Pattern.appl_expr, List.length_cons, List.length_append] at hn
    cases n with
    | zero => omega
    | succ m =>
      have h1 := ihφ (n := m) (by omega) (ψ.expr.map ContextSym.ofSym ++ rest)
      have h2 := ihψ (n := m) (by omega) rest
      simp only [Pattern.appl_expr, List.map_cons, List.map_append, List.cons_append,
        List.append_assoc, parsePatPrefix, h1, h2]
  | himp φ ψ ihφ ihψ =>
    intro n hn rest
    simp only [Pattern.imp_expr, List.length_cons, List.length_append] at hn
    cases n with
    | zero => omega
    | succ m =>
      have h1 := ihφ (n := m) (by omega) (ψ.expr.map ContextSym.ofSym ++ rest)
      have h2 := ihψ (n := m) (by omega) rest
      simp only [Pattern.imp_expr, List.map_cons, List.map_append, List.cons_append,
        List.append_assoc, parsePatPrefix, h1, h2]
  | hex x φ ihφ =>
    intro n hn rest
    simp only [Pattern.ex_expr, List.length_cons] at hn
    cases n with
    | zero => omega
    | succ m =>
      have h1 := ihφ (n := m) (by omega) rest
      simp only [Pattern.ex_expr, List.map_cons, List.cons_append, parsePatPrefix, h1]
  | hmu X φ ihφ =>
    intro n hn rest
    simp only [Pattern.mu_expr, List.length_cons] at hn
    cases n with
    | zero => omega
    | succ m =>
      have h1 := ihφ (n := m) (by omega) rest
      simp only [Pattern.mu_expr, List.map_cons, List.cons_append, parsePatPrefix, h1]

private theorem parseCtxPrefix_ofSym_cons (n : ℕ) (s : Sym Sig) (rest : ContextExpr Sig) :
    parseCtxPrefix n (.ofSym s :: rest) = none := by
  cases n <;> rfl

private theorem parseCtxPrefix_append_pat (n : ℕ) (φ : Pattern Sig) (rest : ContextExpr Sig) :
    parseCtxPrefix n (φ.expr.map ContextSym.ofSym ++ rest) = none := by
  have hpos := (Pattern.unique_read_patterns φ).1
  cases h : φ.expr with
  | nil => simp [h] at hpos
  | cons s tl =>
    simp only [List.map_cons, List.cons_append]
    exact parseCtxPrefix_ofSym_cons n s _

private theorem parseCtxPrefix_isContext_append {e : ContextExpr Sig} (he : IsContext e) :
    ∀ {n : ℕ}, e.length ≤ n → ∀ (rest : ContextExpr Sig),
      ∃ c : CTree Sig, ctreeExpr c = e ∧ parseCtxPrefix n (e ++ rest) = some (c, rest) := by
  induction he with
  | box =>
    intro n hn rest
    cases n with
    | zero => simp at hn
    | succ _ => exact ⟨.box, rfl, rfl⟩
  | @applLeft C0 φ hC0 ih =>
    intro n hn rest
    simp only [List.length_cons, List.length_append, List.length_map] at hn
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨c, hc, hp1⟩ := ih (n := m) (by omega) (φ.expr.map .ofSym ++ rest)
      have hp2 := parsePatPrefix_append φ (n := m) (by omega) rest
      refine ⟨.applLeft c φ, by simp [ctreeExpr, hc], ?_⟩
      simp only [List.cons_append, List.append_assoc, parseCtxPrefix, hp1, hp2]
  | @applRight φ C0 hC0 ih =>
    intro n hn rest
    simp only [List.length_cons, List.length_append, List.length_map] at hn
    cases n with
    | zero => omega
    | succ m =>
      have hnone := parseCtxPrefix_append_pat m φ (C0 ++ rest)
      have hp1 := parsePatPrefix_append φ (n := m) (by omega) (C0 ++ rest)
      obtain ⟨c, hc, hp2⟩ := ih (n := m) (by omega) rest
      refine ⟨.applRight φ c, by simp [ctreeExpr, hc], ?_⟩
      simp only [List.cons_append, List.append_assoc, parseCtxPrefix, hnone, hp1, hp2]

private theorem isContext_append_inj {p1 p2 s1 s2 : ContextExpr Sig}
    (hp1 : IsContext p1) (hp2 : IsContext p2) (h : p1 ++ s1 = p2 ++ s2) :
    p1 = p2 ∧ s1 = s2 := by
  obtain ⟨c1, hc1, hp1'⟩ :=
    parseCtxPrefix_isContext_append hp1 (le_max_left p1.length p2.length) s1
  obtain ⟨c2, hc2, hp2'⟩ :=
    parseCtxPrefix_isContext_append hp2 (le_max_right p1.length p2.length) s2
  rw [h, hp2'] at hp1'
  cases hp1'
  exact ⟨hc1.symm.trans hc2, rfl⟩

private theorem isPattern_map_append_inj {φ1 φ2 : Pattern Sig} {s1 s2 : ContextExpr Sig}
    (h : φ1.expr.map ContextSym.ofSym ++ s1 = φ2.expr.map ContextSym.ofSym ++ s2) :
    φ1 = φ2 ∧ s1 = s2 := by
  have hp1 := parsePatPrefix_append φ1 (le_max_left φ1.expr.length φ2.expr.length) s1
  have hp2 := parsePatPrefix_append φ2 (le_max_right φ1.expr.length φ2.expr.length) s2
  rw [h, hp2] at hp1
  cases hp1
  exact ⟨rfl, rfl⟩

private theorem isContext_head_box_or_applC {e : ContextExpr Sig} (he : IsContext e) :
    ∃ tl : ContextExpr Sig, e = .box :: tl ∨ e = .applC :: tl := by
  cases he with
  | box => exact ⟨[], Or.inl rfl⟩
  | applLeft _ => exact ⟨_, Or.inr rfl⟩
  | applRight _ => exact ⟨_, Or.inr rfl⟩

/-- Proper initial segments of a context are not contexts. -/
theorem not_isContext_take {C : AMLContext Sig} {k : ℕ}
    (hk : k < C.expr.length) : ¬ IsContext (C.expr.take k) := by
  intro htake
  have hcat : C.expr.take k ++ C.expr.drop k = C.expr ++ [] := by simp
  obtain ⟨heq, _⟩ := isContext_append_inj htake C.isContext hcat
  have hlen : (C.expr.take k).length = C.expr.length := congrArg List.length heq
  rw [List.length_take, Nat.min_eq_left hk.le] at hlen
  omega

@[simp]
theorem box_ne_applLeft (C : AMLContext Sig) (φ : Pattern Sig) :
    (box : AMLContext Sig) ≠ applLeft C φ := by
  intro h; have h' := congrArg AMLContext.expr h; simp at h'

@[simp]
theorem box_ne_applRight (φ : Pattern Sig) (C : AMLContext Sig) :
    (box : AMLContext Sig) ≠ applRight φ C := by
  intro h; have h' := congrArg AMLContext.expr h; simp at h'

theorem applLeft_ne_applRight (C1 C2 : AMLContext Sig) (φ1 φ2 : Pattern Sig) :
    applLeft C1 φ1 ≠ applRight φ2 C2 := by
  intro h
  have h' := congrArg AMLContext.expr h
  simp only [applLeft_expr, applRight_expr, List.cons.injEq, true_and] at h'
  obtain ⟨tl, hbox | happl⟩ := isContext_head_box_or_applC C1.isContext <;>
    have hpos := (Pattern.unique_read_patterns φ2).1 <;>
    cases hφ : φ2.expr <;> simp_all

theorem applLeft_inj {C1 C2 : AMLContext Sig} {φ1 φ2 : Pattern Sig}
    (h : applLeft C1 φ1 = applLeft C2 φ2) : C1 = C2 ∧ φ1 = φ2 := by
  have h' := congrArg AMLContext.expr h
  simp only [applLeft_expr, List.cons.injEq, true_and] at h'
  obtain ⟨hC, hφ⟩ := isContext_append_inj C1.isContext C2.isContext h'
  have hφ' := List.map_injective_iff.mpr (ContextSym.ofSym_injective (Sig := Sig)) hφ
  exact ⟨AMLContext.ext hC, Pattern.ext hφ'⟩

theorem applRight_inj {φ1 φ2 : Pattern Sig} {C1 C2 : AMLContext Sig}
    (h : applRight φ1 C1 = applRight φ2 C2) : φ1 = φ2 ∧ C1 = C2 := by
  have h' := congrArg AMLContext.expr h
  simp only [applRight_expr, List.cons.injEq, true_and] at h'
  obtain ⟨hφ, hC⟩ := isPattern_map_append_inj h'
  exact ⟨hφ, AMLContext.ext hC⟩

/-- Unique readability of contexts. -/
theorem unique_read_contexts (C : AMLContext Sig) :
    (0 < C.expr.length) ∧
    (C = box ∨ (∃ (C1 : AMLContext Sig) (φ : Pattern Sig), C = applLeft C1 φ) ∨
      (∃ (φ : Pattern Sig) (C1 : AMLContext Sig), C = applRight φ C1)) ∧
    (∀ k : ℕ, 0 < k → k < C.expr.length → ¬ IsContext (C.expr.take k)) ∧
    ((C = box → ¬ (∃ C1 φ, C = applLeft C1 φ) ∧ ¬ (∃ φ C1, C = applRight φ C1)) ∧
     ((∃ C1 φ, C = applLeft C1 φ) → ¬ (∃ φ C1, C = applRight φ C1)) ∧
     (∀ (C1 C2 : AMLContext Sig) (φ1 φ2 : Pattern Sig),
       applLeft C1 φ1 = applLeft C2 φ2 → C1 = C2 ∧ φ1 = φ2) ∧
     (∀ (φ1 φ2 : Pattern Sig) (C1 C2 : AMLContext Sig),
       applRight φ1 C1 = applRight φ2 C2 → φ1 = φ2 ∧ C1 = C2)) := by
  refine ⟨?_, ?_, fun _ _ hk => not_isContext_take hk, ?_⟩
  · induction C using AMLContext.ind <;> simp
  · induction C using AMLContext.ind with
    | hbox => exact Or.inl rfl
    | hleft C1 φ _ => exact Or.inr (Or.inl ⟨C1, φ, rfl⟩)
    | hright φ C1 _ => exact Or.inr (Or.inr ⟨φ, C1, rfl⟩)
  · refine ⟨?_, ?_, fun _ _ _ _ => applLeft_inj, fun _ _ _ _ => applRight_inj⟩
    · rintro rfl; exact ⟨by rintro ⟨C1, φ, h⟩; exact box_ne_applLeft C1 φ h,
        by rintro ⟨φ, C1, h⟩; exact box_ne_applRight φ C1 h⟩
    · rintro ⟨C1, φ1, rfl⟩ ⟨φ2, C2, h⟩; exact applLeft_ne_applRight C1 C2 φ1 φ2 h

private theorem ctreeExpr_inj : ∀ {c1 c2 : CTree Sig}, ctreeExpr c1 = ctreeExpr c2 → c1 = c2
  | .box, .box, _ => rfl
  | .applLeft c1 φ1, .applLeft c2 φ2, h => by
    simp only [ctreeExpr, List.cons.injEq, true_and] at h
    obtain ⟨hC, hφ⟩ := isContext_append_inj (ctreeExpr_isContext c1) (ctreeExpr_isContext c2) h
    have hφ' := Pattern.ext
      (List.map_injective_iff.mpr (ContextSym.ofSym_injective (Sig := Sig)) hφ)
    rw [ctreeExpr_inj hC, hφ']
  | .applRight φ1 c1, .applRight φ2 c2, h => by
    simp only [ctreeExpr, List.cons.injEq, true_and] at h
    obtain ⟨hφ, hC⟩ := isPattern_map_append_inj h
    rw [hφ, ctreeExpr_inj hC]
  | .applLeft c1 φ1, .applRight φ2 c2, h => by
    exact absurd (AMLContext.ext h) (applLeft_ne_applRight (ctreeToContext c1) (ctreeToContext c2)
      φ1 φ2)
  | .applRight φ1 c1, .applLeft c2 φ2, h => by
    exact absurd (AMLContext.ext h.symm) (applLeft_ne_applRight (ctreeToContext c2)
      (ctreeToContext c1) φ2 φ1)
  | .box, .applLeft _ _, h | .box, .applRight _ _, h
  | .applLeft _ _, .box, h | .applRight _ _, .box, h => by simp [ctreeExpr] at h

private def parseCtx (C : AMLContext Sig) : CTree Sig :=
  match parseCtxPrefix C.expr.length C.expr with
  | some (c, _) => c
  | none => .box

private theorem ctreeToContext_parseCtx (C : AMLContext Sig) :
    ctreeToContext (parseCtx C) = C := by
  have h := parseCtxPrefix_isContext_append C.isContext (le_refl C.expr.length) []
  rw [List.append_nil] at h
  obtain ⟨c, hc, hp⟩ := h
  apply AMLContext.ext
  change ctreeExpr (parseCtx C) = C.expr
  simp [parseCtx, hp, hc]

private theorem parseCtx_ctreeToContext (c : CTree Sig) :
    parseCtx (ctreeToContext c) = c := by
  have h := parseCtxPrefix_isContext_append (ctreeExpr_isContext c)
    (le_refl (ctreeExpr c).length) []
  rw [List.append_nil] at h
  obtain ⟨c', hc', hp⟩ := h
  change (match parseCtxPrefix (ctreeExpr c).length (ctreeExpr c) with
    | some (u, _) => u
    | none => .box) = c
  rw [hp]
  exact ctreeExpr_inj hc'

private theorem ctreeExpr_parseCtx (C : AMLContext Sig) :
    ctreeExpr (parseCtx C) = C.expr :=
  congrArg AMLContext.expr (ctreeToContext_parseCtx C)

private def foldCTree {D : Type v} (gBox : D) (gLeft gRight : D → Pattern Sig → D) :
    CTree Sig → D
  | .box => gBox
  | .applLeft c φ => gLeft (foldCTree gBox gLeft gRight c) φ
  | .applRight φ c => gRight (foldCTree gBox gLeft gRight c) φ

/-- Structural recursion combinator on `AMLContext Sig` justified by unique readability. -/
def fold {D : Type v} (gBox : D) (gLeft gRight : D → Pattern Sig → D)
    (C : AMLContext Sig) : D :=
  foldCTree gBox gLeft gRight (parseCtx C)

@[simp]
theorem fold_box {D : Type v} (gBox : D) (gLeft gRight : D → Pattern Sig → D) :
    fold gBox gLeft gRight (box : AMLContext Sig) = gBox := by
  have h := parseCtx_ctreeToContext (.box : CTree Sig)
  change foldCTree gBox gLeft gRight (parseCtx (ctreeToContext (.box : CTree Sig))) = gBox
  rw [h]; rfl

@[simp]
theorem fold_applLeft {D : Type v} (gBox : D) (gLeft gRight : D → Pattern Sig → D)
    (C : AMLContext Sig) (φ : Pattern Sig) :
    fold gBox gLeft gRight (applLeft C φ) = gLeft (fold gBox gLeft gRight C) φ := by
  have h := parseCtx_ctreeToContext (.applLeft (parseCtx C) φ)
  have heq : ctreeToContext (.applLeft (parseCtx C) φ) = applLeft C φ := by
    apply AMLContext.ext
    rw [applLeft_expr]
    change .applC :: (ctreeExpr (parseCtx C) ++ φ.expr.map .ofSym) =
      .applC :: (C.expr ++ φ.expr.map .ofSym)
    rw [ctreeExpr_parseCtx C]
  rw [← heq]
  change foldCTree gBox gLeft gRight (parseCtx (ctreeToContext (.applLeft (parseCtx C) φ))) = _
  rw [h]; simp [foldCTree, fold]

@[simp]
theorem fold_applRight {D : Type v} (gBox : D) (gLeft gRight : D → Pattern Sig → D)
    (φ : Pattern Sig) (C : AMLContext Sig) :
    fold gBox gLeft gRight (applRight φ C) = gRight (fold gBox gLeft gRight C) φ := by
  have h := parseCtx_ctreeToContext (.applRight φ (parseCtx C))
  have heq : ctreeToContext (.applRight φ (parseCtx C)) = applRight φ C := by
    apply AMLContext.ext
    rw [applRight_expr]
    change .applC :: (φ.expr.map .ofSym ++ ctreeExpr (parseCtx C)) =
      .applC :: (φ.expr.map .ofSym ++ C.expr)
    rw [ctreeExpr_parseCtx C]
  rw [← heq]
  change foldCTree gBox gLeft gRight (parseCtx (ctreeToContext (.applRight φ (parseCtx C)))) = _
  rw [h]; simp [foldCTree, fold]

/-- Recursion principle on contexts. -/
theorem recursion_principle_contexts {D : Type v} (gBox : D)
    (gLeft gRight : D → Pattern Sig → D) :
    ∃! F : AMLContext Sig → D,
      F box = gBox ∧
      (∀ (C : AMLContext Sig) (φ : Pattern Sig), F (applLeft C φ) = gLeft (F C) φ) ∧
      (∀ (φ : Pattern Sig) (C : AMLContext Sig), F (applRight φ C) = gRight (F C) φ) := by
  let F := fold (Sig := Sig) gBox gLeft gRight
  refine ⟨F, ⟨fold_box _ _ _, fold_applLeft _ _ _, fold_applRight _ _ _⟩, ?_⟩
  intro G ⟨hb, hl, hr⟩
  funext C
  induction C using AMLContext.ind with
  | hbox => dsimp only [F]; rw [fold_box, hb]
  | hleft C1 φ ih => dsimp only [F]; rw [fold_applLeft, hl, ih]
  | hright φ C1 ih => dsimp only [F]; rw [fold_applRight, hr, ih]

end UniqueReadability

end AMLContext

end Papers.arxiv_2506_10088
