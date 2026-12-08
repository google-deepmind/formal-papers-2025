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

public import Papers.arxiv_2506_13801.Prerequisites.Logic.ProofTheory.MatchingLogic.Congruence

/-!
# Variable Substitution, Capture Avoidance, and Alpha-Congruence in Applicative Matching Logic

Capture-allowing free-variable substitution `subf`, bound-variable renaming `subb`, the syntactic
capture-avoidance predicate `FreeFor`, single- and multi-occurrence free-variable replacement
relations, syntactic substitution identities, and the general alpha-congruence theorem lifting
single-binder alpha-renaming across any reflexive, transitive pattern congruence over an infinite
variable supply.

## Main declarations

- `MatchingLogic.Pattern.subf`: capture-allowing substitution `φ.subf x y` replacing free
  occurrences of `x` in `φ` with `y`.
- `MatchingLogic.Pattern.subb`: bound-variable renaming `φ.subb x y` renaming quantifier binders
  `∀ x` / `∃ x` and their bound occurrences of `x` to `y`.
- `MatchingLogic.Pattern.FreeFor`: syntactic capture-avoidance predicate certifying that no free
  occurrence of `x` in `φ` lies in the scope of `∀ y` or `∃ y`.
- `MatchingLogic.Pattern.ReplacesOneFreeVarAt`, `MatchingLogic.Pattern.ReplacesOneFreeVar`,
  `MatchingLogic.Pattern.ReplacesFreeVarsAt`, `MatchingLogic.Pattern.ReplacesFreeVars`: strict and
  reflexive single- and multi-occurrence free-variable replacement relations and their stepwise
  decomposition under `FreeFor`.
- `MatchingLogic.Pattern.congruence_subb`: general alpha-congruence theorem `R φ (φ.subb x y)` for
  any reflexive, transitive `IsPatternCongruence R` closed under single-binder alpha-renaming,
  proved under standard Lean axioms.
-/

public section

universe u v

namespace MatchingLogic

namespace Pattern

section Substitution

variable {Sym : Type v} {V : Type u}

/-! ### Free-variable substitution `subf` -/

/-- Capture-allowing free-variable substitution `φ.subf x y` (`φ[y / x]^f`), replacing every free
occurrence of `x` in `φ` with `y`. -/
noncomputable def subf (x y : V) : Pattern Sym V → Pattern Sym V
  | .var z => @ite _ (z = x) (Classical.propDecidable _) (.var y) (.var z)
  | .sym σ => .sym σ
  | .bot => .bot
  | .neg φ => .neg (φ.subf x y)
  | .imp φ ψ => .imp (φ.subf x y) (ψ.subf x y)
  | .and φ ψ => .and (φ.subf x y) (ψ.subf x y)
  | .or φ ψ => .or (φ.subf x y) (ψ.subf x y)
  | .app φ ψ => .app (φ.subf x y) (ψ.subf x y)
  | .all z φ => @ite _ (z = x) (Classical.propDecidable _) (.all z φ) (.all z (φ.subf x y))
  | .ex z φ => @ite _ (z = x) (Classical.propDecidable _) (.ex z φ) (.ex z (φ.subf x y))

@[simp, grind =]
theorem subf_var_self (x y : V) : (var x : Pattern Sym V).subf x y = .var y := by simp [subf]

@[simp, grind =]
theorem subf_var_of_ne {x y z : V} (h : z ≠ x) : (var z : Pattern Sym V).subf x y = .var z := by
  simp [subf, h]

@[simp, grind =]
theorem subf_sym (x y : V) (σ : Sym) : (sym σ : Pattern Sym V).subf x y = .sym σ := by rfl

@[simp, grind =] theorem subf_bot (x y : V) : (bot : Pattern Sym V).subf x y = .bot := by rfl

@[simp, grind =]
theorem subf_neg (x y : V) (φ : Pattern Sym V) : φ.neg.subf x y = (φ.subf x y).neg := by rfl

@[simp, grind =]
theorem subf_imp (x y : V) (φ ψ : Pattern Sym V) :
    (φ.imp ψ).subf x y = (φ.subf x y).imp (ψ.subf x y) := by rfl

@[simp, grind =]
theorem subf_and (x y : V) (φ ψ : Pattern Sym V) :
    (φ.and ψ).subf x y = (φ.subf x y).and (ψ.subf x y) := by rfl

@[simp, grind =]
theorem subf_or (x y : V) (φ ψ : Pattern Sym V) :
    (φ.or ψ).subf x y = (φ.subf x y).or (ψ.subf x y) := by rfl

@[simp, grind =]
theorem subf_app (x y : V) (φ ψ : Pattern Sym V) :
    (φ.app ψ).subf x y = (φ.subf x y).app (ψ.subf x y) := by rfl

@[simp, grind =]
theorem subf_all_self (x y : V) (φ : Pattern Sym V) : (all x φ).subf x y = .all x φ := by
  simp [subf]

@[simp, grind =]
theorem subf_all_of_ne {x y z : V} (h : z ≠ x) (φ : Pattern Sym V) :
    (all z φ).subf x y = .all z (φ.subf x y) := by simp [subf, h]

@[simp, grind =]
theorem subf_ex_self (x y : V) (φ : Pattern Sym V) : (ex x φ).subf x y = .ex x φ := by
  simp [subf]

@[simp, grind =]
theorem subf_ex_of_ne {x y z : V} (h : z ≠ x) (φ : Pattern Sym V) :
    (ex z φ).subf x y = .ex z (φ.subf x y) := by simp [subf, h]

@[simp, grind =]
theorem subf_iff (x y : V) (φ ψ : Pattern Sym V) :
    (φ.iff ψ).subf x y = (φ.subf x y).iff (ψ.subf x y) := by simp [iff_def]

@[simp, grind =]
theorem subf_definedness (defSym : Sym) (x y : V) (φ : Pattern Sym V) :
    (definedness defSym φ).subf x y = definedness defSym (φ.subf x y) := by simp [definedness_def]

@[simp, grind =]
theorem subf_totality (defSym : Sym) (x y : V) (φ : Pattern Sym V) :
    (totality defSym φ).subf x y = totality defSym (φ.subf x y) := by simp [totality_def]

@[simp, grind =]
theorem subf_definedEq (defSym : Sym) (x y : V) (φ ψ : Pattern Sym V) :
    (definedEq defSym φ ψ).subf x y = definedEq defSym (φ.subf x y) (ψ.subf x y) := by
  simp [definedEq_def]

/-- Free-variable substitution preserves syntactic tree size. -/
@[simp, grind =]
theorem size_subf (x y : V) (φ : Pattern Sym V) : (φ.subf x y).size = φ.size := by
  induction φ with
  | var z => by_cases hzx : z = x <;> simp [hzx]
  | sym _ | bot => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all z _ ih | ex z _ ih => by_cases hzx : z = x <;> simp [hzx, ih]

/-- Substituting `x` for free `x` in `φ` leaves `φ` unchanged. -/
@[simp, grind =]
theorem subf_self (x : V) (φ : Pattern Sym V) : φ.subf x x = φ := by
  induction φ with
  | var z => by_cases hzx : z = x <;> simp [hzx]
  | sym _ | bot => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all z _ ih | ex z _ ih => by_cases hzx : z = x <;> simp [hzx, ih]

/-- If `x` does not occur free in `φ`, then `φ.subf x y = φ`. -/
theorem subf_eq_self_of_notMem_freeVars {x y : V} {φ : Pattern Sym V} (h : x ∉ φ.freeVars) :
    φ.subf x y = φ := by
  induction φ with
  | var z =>
      have hzx : z ≠ x := fun hzx ↦ h (by simp [hzx])
      simp [hzx]
  | sym _ | bot => rfl
  | neg _ ih => simp [ih (by simpa using h)]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [freeVars_imp, freeVars_and, freeVars_or, freeVars_app, Set.mem_union,
        not_or] at h
      simp [ih₁ h.1, ih₂ h.2]
  | all z χ ih | ex z χ ih =>
      by_cases hzx : z = x
      · subst z; simp
      · have hxχ : x ∉ χ.freeVars := fun hx ↦ h (by simp [hx, Ne.symm hzx])
        simp [hzx, ih hxχ]

/-! ### Bound-variable renaming `subb` -/

/-- Bound-variable renaming `φ.subb x y` (`φ[y / x]^b`), renaming every quantifier binder `∀ x` or
`∃ x` in `φ` together with its bound occurrences of `x` to `y`. -/
noncomputable def subb (x y : V) : Pattern Sym V → Pattern Sym V
  | .var z => .var z
  | .sym σ => .sym σ
  | .bot => .bot
  | .neg φ => .neg (φ.subb x y)
  | .imp φ ψ => .imp (φ.subb x y) (ψ.subb x y)
  | .and φ ψ => .and (φ.subb x y) (ψ.subb x y)
  | .or φ ψ => .or (φ.subb x y) (ψ.subb x y)
  | .app φ ψ => .app (φ.subb x y) (ψ.subb x y)
  | .all z φ =>
      @ite _ (z = x) (Classical.propDecidable _) (.all y ((φ.subb x y).subf x y))
        (.all z (φ.subb x y))
  | .ex z φ =>
      @ite _ (z = x) (Classical.propDecidable _) (.ex y ((φ.subb x y).subf x y))
        (.ex z (φ.subb x y))

@[simp, grind =]
theorem subb_var (x y z : V) : (var z : Pattern Sym V).subb x y = .var z := by rfl

@[simp, grind =]
theorem subb_sym (x y : V) (σ : Sym) : (sym σ : Pattern Sym V).subb x y = .sym σ := by rfl

@[simp, grind =] theorem subb_bot (x y : V) : (bot : Pattern Sym V).subb x y = .bot := by rfl

@[simp, grind =]
theorem subb_neg (x y : V) (φ : Pattern Sym V) : φ.neg.subb x y = (φ.subb x y).neg := by rfl

@[simp, grind =]
theorem subb_imp (x y : V) (φ ψ : Pattern Sym V) :
    (φ.imp ψ).subb x y = (φ.subb x y).imp (ψ.subb x y) := by rfl

@[simp, grind =]
theorem subb_and (x y : V) (φ ψ : Pattern Sym V) :
    (φ.and ψ).subb x y = (φ.subb x y).and (ψ.subb x y) := by rfl

@[simp, grind =]
theorem subb_or (x y : V) (φ ψ : Pattern Sym V) :
    (φ.or ψ).subb x y = (φ.subb x y).or (ψ.subb x y) := by rfl

@[simp, grind =]
theorem subb_app (x y : V) (φ ψ : Pattern Sym V) :
    (φ.app ψ).subb x y = (φ.subb x y).app (ψ.subb x y) := by rfl

@[simp, grind =]
theorem subb_all_self (x y : V) (φ : Pattern Sym V) :
    (all x φ).subb x y = .all y ((φ.subb x y).subf x y) := by simp [subb]

@[simp, grind =]
theorem subb_all_of_ne {x y z : V} (h : z ≠ x) (φ : Pattern Sym V) :
    (all z φ).subb x y = .all z (φ.subb x y) := by simp [subb, h]

@[simp, grind =]
theorem subb_ex_self (x y : V) (φ : Pattern Sym V) :
    (ex x φ).subb x y = .ex y ((φ.subb x y).subf x y) := by simp [subb]

@[simp, grind =]
theorem subb_ex_of_ne {x y z : V} (h : z ≠ x) (φ : Pattern Sym V) :
    (ex z φ).subb x y = .ex z (φ.subb x y) := by simp [subb, h]

@[simp, grind =]
theorem subb_iff (x y : V) (φ ψ : Pattern Sym V) :
    (φ.iff ψ).subb x y = (φ.subb x y).iff (ψ.subb x y) := by simp [iff_def]

@[simp, grind =]
theorem subb_definedness (defSym : Sym) (x y : V) (φ : Pattern Sym V) :
    (definedness defSym φ).subb x y = definedness defSym (φ.subb x y) := by simp [definedness_def]

@[simp, grind =]
theorem subb_totality (defSym : Sym) (x y : V) (φ : Pattern Sym V) :
    (totality defSym φ).subb x y = totality defSym (φ.subb x y) := by simp [totality_def]

@[simp, grind =]
theorem subb_definedEq (defSym : Sym) (x y : V) (φ ψ : Pattern Sym V) :
    (definedEq defSym φ ψ).subb x y = definedEq defSym (φ.subb x y) (ψ.subb x y) := by
  simp [definedEq_def]

/-- Bound-variable renaming preserves syntactic tree size. -/
@[simp, grind =]
theorem size_subb (x y : V) (φ : Pattern Sym V) : (φ.subb x y).size = φ.size := by
  induction φ with
  | var _ | sym _ | bot => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all z _ ih | ex z _ ih => by_cases hzx : z = x <;> simp [hzx, ih]

/-- Renaming bound `x` to `x` in `φ` leaves `φ` unchanged. -/
@[simp, grind =]
theorem subb_self (x : V) (φ : Pattern Sym V) : φ.subb x x = φ := by
  induction φ with
  | var _ | sym _ | bot => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all z _ ih | ex z _ ih => by_cases hzx : z = x <;> simp [hzx, ih]

/-- If `x` does not occur bound in `φ`, then `φ.subb x y = φ`. -/
theorem subb_eq_self_of_notMem_boundVars {x y : V} {φ : Pattern Sym V} (h : x ∉ φ.boundVars) :
    φ.subb x y = φ := by
  induction φ with
  | var _ | sym _ | bot => rfl
  | neg _ ih => simp [ih (by simpa using h)]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [boundVars_imp, boundVars_and, boundVars_or, boundVars_app, Set.mem_union,
        not_or] at h
      simp [ih₁ h.1, ih₂ h.2]
  | all z χ ih | ex z χ ih =>
      simp only [boundVars_all, boundVars_ex, Set.mem_insert_iff, not_or] at h
      simp [Ne.symm h.1, ih h.2]

/-! ### Capture-avoidance predicate `FreeFor` -/

/-- `φ.FreeFor x y` holds when no free occurrence of `x` in `φ` lies within the scope of a
quantifier `∀ y` or `∃ y`, so substituting `y` for free `x` in `φ` captures no variable. -/
def FreeFor (x y : V) : Pattern Sym V → Prop
  | .var _ | .sym _ | .bot => True
  | .neg φ => φ.FreeFor x y
  | .imp φ ψ | .and φ ψ | .or φ ψ | .app φ ψ => φ.FreeFor x y ∧ ψ.FreeFor x y
  | .all z φ => x ∈ (all z φ).freeVars → y ≠ z ∧ φ.FreeFor x y
  | .ex z φ => x ∈ (ex z φ).freeVars → y ≠ z ∧ φ.FreeFor x y

@[simp] theorem freeFor_var (x y z : V) : (var z : Pattern Sym V).FreeFor x y := by trivial

@[simp] theorem freeFor_sym (x y : V) (σ : Sym) : (sym σ : Pattern Sym V).FreeFor x y := by trivial

@[simp] theorem freeFor_bot (x y : V) : (bot : Pattern Sym V).FreeFor x y := by trivial

@[simp, grind =]
theorem freeFor_neg (x y : V) (φ : Pattern Sym V) : φ.neg.FreeFor x y ↔ φ.FreeFor x y := by rfl

@[simp, grind =]
theorem freeFor_imp (x y : V) (φ ψ : Pattern Sym V) :
    (φ.imp ψ).FreeFor x y ↔ φ.FreeFor x y ∧ ψ.FreeFor x y := by rfl

@[simp, grind =]
theorem freeFor_and (x y : V) (φ ψ : Pattern Sym V) :
    (φ.and ψ).FreeFor x y ↔ φ.FreeFor x y ∧ ψ.FreeFor x y := by rfl

@[simp, grind =]
theorem freeFor_or (x y : V) (φ ψ : Pattern Sym V) :
    (φ.or ψ).FreeFor x y ↔ φ.FreeFor x y ∧ ψ.FreeFor x y := by rfl

@[simp, grind =]
theorem freeFor_app (x y : V) (φ ψ : Pattern Sym V) :
    (φ.app ψ).FreeFor x y ↔ φ.FreeFor x y ∧ ψ.FreeFor x y := by rfl

@[simp, grind =]
theorem freeFor_all (x y z : V) (φ : Pattern Sym V) :
    (all z φ).FreeFor x y ↔ (x ∈ φ.freeVars ∧ x ≠ z → y ≠ z ∧ φ.FreeFor x y) := by
  simp [FreeFor]

@[simp, grind =]
theorem freeFor_ex (x y z : V) (φ : Pattern Sym V) :
    (ex z φ).FreeFor x y ↔ (x ∈ φ.freeVars ∧ x ≠ z → y ≠ z ∧ φ.FreeFor x y) := by
  simp [FreeFor]

@[simp, grind =]
theorem freeFor_iff (x y : V) (φ ψ : Pattern Sym V) :
    (φ.iff ψ).FreeFor x y ↔ φ.FreeFor x y ∧ ψ.FreeFor x y := by
  simp only [iff_def, freeFor_and, freeFor_imp]; tauto

@[simp, grind =]
theorem freeFor_definedness (defSym : Sym) (x y : V) (φ : Pattern Sym V) :
    (definedness defSym φ).FreeFor x y ↔ φ.FreeFor x y := by simp [definedness_def]

@[simp, grind =]
theorem freeFor_totality (defSym : Sym) (x y : V) (φ : Pattern Sym V) :
    (totality defSym φ).FreeFor x y ↔ φ.FreeFor x y := by simp [totality_def]

@[simp, grind =]
theorem freeFor_definedEq (defSym : Sym) (x y : V) (φ ψ : Pattern Sym V) :
    (definedEq defSym φ ψ).FreeFor x y ↔ φ.FreeFor x y ∧ ψ.FreeFor x y := by simp [definedEq_def]

/-- If `x` does not occur free in `φ`, then `φ.FreeFor x y` holds vacuously. -/
theorem freeFor_of_notMem_freeVars {x y : V} {φ : Pattern Sym V} (h : x ∉ φ.freeVars) :
    φ.FreeFor x y := by
  induction φ with
  | var _ | sym _ | bot => trivial
  | neg _ ih => exact ih (by simpa using h)
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [freeVars_imp, freeVars_and, freeVars_or, freeVars_app, Set.mem_union,
        not_or] at h
      exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all z _ _ | ex z _ _ =>
      simp only [freeVars_all, freeVars_ex, Set.mem_sdiff, Set.mem_singleton_iff] at h
      simp [h]

/-! ### Single- and multi-occurrence free-variable replacement -/

/-- `ReplacesOneFreeVarAt x y φ ψ` holds when `ψ` is obtained from `φ` by replacing exactly one
free occurrence of `x` in `φ` with `y`. -/
inductive ReplacesOneFreeVarAt (x y : V) : Pattern Sym V → Pattern Sym V → Prop
  | var : ReplacesOneFreeVarAt x y (.var x) (.var y)
  | neg {χ δ} : ReplacesOneFreeVarAt x y χ δ → ReplacesOneFreeVarAt x y (.neg χ) (.neg δ)
  | imp_left {χ₁ δ₁ χ₂} :
      ReplacesOneFreeVarAt x y χ₁ δ₁ → ReplacesOneFreeVarAt x y (.imp χ₁ χ₂) (.imp δ₁ χ₂)
  | imp_right {χ₁ χ₂ δ₂} :
      ReplacesOneFreeVarAt x y χ₂ δ₂ → ReplacesOneFreeVarAt x y (.imp χ₁ χ₂) (.imp χ₁ δ₂)
  | and_left {χ₁ δ₁ χ₂} :
      ReplacesOneFreeVarAt x y χ₁ δ₁ → ReplacesOneFreeVarAt x y (.and χ₁ χ₂) (.and δ₁ χ₂)
  | and_right {χ₁ χ₂ δ₂} :
      ReplacesOneFreeVarAt x y χ₂ δ₂ → ReplacesOneFreeVarAt x y (.and χ₁ χ₂) (.and χ₁ δ₂)
  | or_left {χ₁ δ₁ χ₂} :
      ReplacesOneFreeVarAt x y χ₁ δ₁ → ReplacesOneFreeVarAt x y (.or χ₁ χ₂) (.or δ₁ χ₂)
  | or_right {χ₁ χ₂ δ₂} :
      ReplacesOneFreeVarAt x y χ₂ δ₂ → ReplacesOneFreeVarAt x y (.or χ₁ χ₂) (.or χ₁ δ₂)
  | app_left {χ₁ δ₁ χ₂} :
      ReplacesOneFreeVarAt x y χ₁ δ₁ → ReplacesOneFreeVarAt x y (.app χ₁ χ₂) (.app δ₁ χ₂)
  | app_right {χ₁ χ₂ δ₂} :
      ReplacesOneFreeVarAt x y χ₂ δ₂ → ReplacesOneFreeVarAt x y (.app χ₁ χ₂) (.app χ₁ δ₂)
  | all {z χ δ} (hne : x ≠ z) :
      ReplacesOneFreeVarAt x y χ δ → ReplacesOneFreeVarAt x y (.all z χ) (.all z δ)
  | ex {z χ δ} (hne : x ≠ z) :
      ReplacesOneFreeVarAt x y χ δ → ReplacesOneFreeVarAt x y (.ex z χ) (.ex z δ)

/-- `ReplacesOneFreeVar x y φ ψ` holds when either `x ∉ φ.freeVars` and `ψ = φ`, or `ψ` is
obtained from `φ` by replacing one free occurrence of `x` with `y`. -/
def ReplacesOneFreeVar (x y : V) (φ ψ : Pattern Sym V) : Prop :=
  (x ∉ φ.freeVars ∧ ψ = φ) ∨ ReplacesOneFreeVarAt x y φ ψ

theorem replacesOneFreeVar_def (x y : V) (φ ψ : Pattern Sym V) :
    ReplacesOneFreeVar x y φ ψ = ((x ∉ φ.freeVars ∧ ψ = φ) ∨ ReplacesOneFreeVarAt x y φ ψ) := by
  rfl

theorem replacesOneFreeVar_iff {x y : V} {φ ψ : Pattern Sym V} :
    ReplacesOneFreeVar x y φ ψ ↔ (x ∉ φ.freeVars ∧ ψ = φ) ∨ ReplacesOneFreeVarAt x y φ ψ := by
  rfl

/-- `ReplacesFreeVarsAt x y φ ψ` holds when `ψ` is obtained from `φ` by simultaneously replacing
one or more free occurrences of `x` in `φ` with `y`. -/
inductive ReplacesFreeVarsAt (x y : V) : Pattern Sym V → Pattern Sym V → Prop
  | var : ReplacesFreeVarsAt x y (.var x) (.var y)
  | neg {χ δ} : ReplacesFreeVarsAt x y χ δ → ReplacesFreeVarsAt x y (.neg χ) (.neg δ)
  | imp_left {χ₁ δ₁ χ₂} :
      ReplacesFreeVarsAt x y χ₁ δ₁ → ReplacesFreeVarsAt x y (.imp χ₁ χ₂) (.imp δ₁ χ₂)
  | imp_right {χ₁ χ₂ δ₂} :
      ReplacesFreeVarsAt x y χ₂ δ₂ → ReplacesFreeVarsAt x y (.imp χ₁ χ₂) (.imp χ₁ δ₂)
  | imp_both {χ₁ δ₁ χ₂ δ₂} :
      ReplacesFreeVarsAt x y χ₁ δ₁ → ReplacesFreeVarsAt x y χ₂ δ₂ →
        ReplacesFreeVarsAt x y (.imp χ₁ χ₂) (.imp δ₁ δ₂)
  | and_left {χ₁ δ₁ χ₂} :
      ReplacesFreeVarsAt x y χ₁ δ₁ → ReplacesFreeVarsAt x y (.and χ₁ χ₂) (.and δ₁ χ₂)
  | and_right {χ₁ χ₂ δ₂} :
      ReplacesFreeVarsAt x y χ₂ δ₂ → ReplacesFreeVarsAt x y (.and χ₁ χ₂) (.and χ₁ δ₂)
  | and_both {χ₁ δ₁ χ₂ δ₂} :
      ReplacesFreeVarsAt x y χ₁ δ₁ → ReplacesFreeVarsAt x y χ₂ δ₂ →
        ReplacesFreeVarsAt x y (.and χ₁ χ₂) (.and δ₁ δ₂)
  | or_left {χ₁ δ₁ χ₂} :
      ReplacesFreeVarsAt x y χ₁ δ₁ → ReplacesFreeVarsAt x y (.or χ₁ χ₂) (.or δ₁ χ₂)
  | or_right {χ₁ χ₂ δ₂} :
      ReplacesFreeVarsAt x y χ₂ δ₂ → ReplacesFreeVarsAt x y (.or χ₁ χ₂) (.or χ₁ δ₂)
  | or_both {χ₁ δ₁ χ₂ δ₂} :
      ReplacesFreeVarsAt x y χ₁ δ₁ → ReplacesFreeVarsAt x y χ₂ δ₂ →
        ReplacesFreeVarsAt x y (.or χ₁ χ₂) (.or δ₁ δ₂)
  | app_left {χ₁ δ₁ χ₂} :
      ReplacesFreeVarsAt x y χ₁ δ₁ → ReplacesFreeVarsAt x y (.app χ₁ χ₂) (.app δ₁ χ₂)
  | app_right {χ₁ χ₂ δ₂} :
      ReplacesFreeVarsAt x y χ₂ δ₂ → ReplacesFreeVarsAt x y (.app χ₁ χ₂) (.app χ₁ δ₂)
  | app_both {χ₁ δ₁ χ₂ δ₂} :
      ReplacesFreeVarsAt x y χ₁ δ₁ → ReplacesFreeVarsAt x y χ₂ δ₂ →
        ReplacesFreeVarsAt x y (.app χ₁ χ₂) (.app δ₁ δ₂)
  | all {z χ δ} (hne : x ≠ z) :
      ReplacesFreeVarsAt x y χ δ → ReplacesFreeVarsAt x y (.all z χ) (.all z δ)
  | ex {z χ δ} (hne : x ≠ z) :
      ReplacesFreeVarsAt x y χ δ → ReplacesFreeVarsAt x y (.ex z χ) (.ex z δ)

/-- `ReplacesFreeVars x y φ ψ` holds when either `x ∉ φ.freeVars` and `ψ = φ`, or `ψ` is obtained
from `φ` by simultaneously replacing one or more free occurrences of `x` with `y`. -/
def ReplacesFreeVars (x y : V) (φ ψ : Pattern Sym V) : Prop :=
  (x ∉ φ.freeVars ∧ ψ = φ) ∨ ReplacesFreeVarsAt x y φ ψ

theorem replacesFreeVars_def (x y : V) (φ ψ : Pattern Sym V) :
    ReplacesFreeVars x y φ ψ = ((x ∉ φ.freeVars ∧ ψ = φ) ∨ ReplacesFreeVarsAt x y φ ψ) := by
  rfl

theorem replacesFreeVars_iff {x y : V} {φ ψ : Pattern Sym V} :
    ReplacesFreeVars x y φ ψ ↔ (x ∉ φ.freeVars ∧ ψ = φ) ∨ ReplacesFreeVarsAt x y φ ψ := by
  rfl

/-- Strict single-occurrence replacement of `x` in `φ` witnesses `x ∈ φ.freeVars`. -/
theorem ReplacesOneFreeVarAt.mem_freeVars {x y : V} {φ ψ : Pattern Sym V}
    (h : ReplacesOneFreeVarAt x y φ ψ) : x ∈ φ.freeVars := by
  induction h with
  | var => simp
  | neg _ ih => simpa using ih
  | imp_left _ ih | and_left _ ih | or_left _ ih | app_left _ ih => simp [ih]
  | imp_right _ ih | and_right _ ih | or_right _ ih | app_right _ ih => simp [ih]
  | all hne _ ih | ex hne _ ih => simp [ih, hne]

/-- Strict multi-occurrence replacement of `x` in `φ` witnesses `x ∈ φ.freeVars`. -/
theorem ReplacesFreeVarsAt.mem_freeVars {x y : V} {φ ψ : Pattern Sym V}
    (h : ReplacesFreeVarsAt x y φ ψ) : x ∈ φ.freeVars := by
  induction h with
  | var => simp
  | neg _ ih => simpa using ih
  | imp_left _ ih | and_left _ ih | or_left _ ih | app_left _ ih => simp [ih]
  | imp_right _ ih | and_right _ ih | or_right _ ih | app_right _ ih => simp [ih]
  | imp_both _ _ ih _ | and_both _ _ ih _ | or_both _ _ ih _ | app_both _ _ ih _ => simp [ih]
  | all hne _ ih | ex hne _ ih => simp [ih, hne]

/-- Replacing one free occurrence of `x` with `x` itself yields `ψ = φ`. -/
theorem ReplacesOneFreeVarAt.eq_self_of_eq {x : V} {φ ψ : Pattern Sym V}
    (h : ReplacesOneFreeVarAt x x φ ψ) : ψ = φ := by
  induction h with
  | var => rfl
  | neg _ ih | imp_left _ ih | imp_right _ ih | and_left _ ih | and_right _ ih
  | or_left _ ih | or_right _ ih | app_left _ ih | app_right _ ih
  | all _ _ ih | ex _ _ ih => rw [ih]

/-- Reflexive single-occurrence replacement of `x` with `x` yields `ψ = φ`. -/
theorem ReplacesOneFreeVar.eq_self_of_eq {x : V} {φ ψ : Pattern Sym V}
    (h : ReplacesOneFreeVar x x φ ψ) : ψ = φ := by
  rcases h with ⟨_, rfl⟩ | h
  · rfl
  · exact h.eq_self_of_eq

/-- Strict single-occurrence replacement implies strict multi-occurrence replacement. -/
theorem ReplacesOneFreeVarAt.replacesFreeVarsAt {x y : V} {φ ψ : Pattern Sym V}
    (h : ReplacesOneFreeVarAt x y φ ψ) : ReplacesFreeVarsAt x y φ ψ := by
  induction h with
  | var => exact .var
  | neg _ ih => exact .neg ih
  | imp_left _ ih => exact .imp_left ih
  | imp_right _ ih => exact .imp_right ih
  | and_left _ ih => exact .and_left ih
  | and_right _ ih => exact .and_right ih
  | or_left _ ih => exact .or_left ih
  | or_right _ ih => exact .or_right ih
  | app_left _ ih => exact .app_left ih
  | app_right _ ih => exact .app_right ih
  | all hne _ ih => exact .all hne ih
  | ex hne _ ih => exact .ex hne ih

/-- Reflexive single-occurrence replacement implies reflexive multi-occurrence replacement. -/
theorem ReplacesOneFreeVar.replacesFreeVars {x y : V} {φ ψ : Pattern Sym V}
    (h : ReplacesOneFreeVar x y φ ψ) : ReplacesFreeVars x y φ ψ :=
  h.imp id ReplacesOneFreeVarAt.replacesFreeVarsAt

/-- When `x ∈ φ.freeVars`, `φ.subf x y` is obtained by strict multi-occurrence free-variable
replacement of `x` with `y`. -/
theorem replacesFreeVarsAt_subf_of_mem_freeVars {x y : V} {φ : Pattern Sym V}
    (h : x ∈ φ.freeVars) : ReplacesFreeVarsAt x y φ (φ.subf x y) := by
  induction φ with
  | var z =>
      simp only [freeVars_var, Set.mem_singleton_iff] at h
      subst z
      simpa using ReplacesFreeVarsAt.var
  | sym _ | bot => simp at h
  | neg _ ih => exact .neg (ih (by simpa using h))
  | imp χ₁ χ₂ ih₁ ih₂ =>
      simp only [freeVars_imp, Set.mem_union] at h
      by_cases h₁ : x ∈ χ₁.freeVars <;> by_cases h₂ : x ∈ χ₂.freeVars
      · exact .imp_both (ih₁ h₁) (ih₂ h₂)
      · rw [subf_imp, subf_eq_self_of_notMem_freeVars h₂]; exact .imp_left (ih₁ h₁)
      · rw [subf_imp, subf_eq_self_of_notMem_freeVars h₁]; exact .imp_right (ih₂ h₂)
      · cases h.elim h₁ h₂
  | and χ₁ χ₂ ih₁ ih₂ =>
      simp only [freeVars_and, Set.mem_union] at h
      by_cases h₁ : x ∈ χ₁.freeVars <;> by_cases h₂ : x ∈ χ₂.freeVars
      · exact .and_both (ih₁ h₁) (ih₂ h₂)
      · rw [subf_and, subf_eq_self_of_notMem_freeVars h₂]; exact .and_left (ih₁ h₁)
      · rw [subf_and, subf_eq_self_of_notMem_freeVars h₁]; exact .and_right (ih₂ h₂)
      · cases h.elim h₁ h₂
  | or χ₁ χ₂ ih₁ ih₂ =>
      simp only [freeVars_or, Set.mem_union] at h
      by_cases h₁ : x ∈ χ₁.freeVars <;> by_cases h₂ : x ∈ χ₂.freeVars
      · exact .or_both (ih₁ h₁) (ih₂ h₂)
      · rw [subf_or, subf_eq_self_of_notMem_freeVars h₂]; exact .or_left (ih₁ h₁)
      · rw [subf_or, subf_eq_self_of_notMem_freeVars h₁]; exact .or_right (ih₂ h₂)
      · cases h.elim h₁ h₂
  | app χ₁ χ₂ ih₁ ih₂ =>
      simp only [freeVars_app, Set.mem_union] at h
      by_cases h₁ : x ∈ χ₁.freeVars <;> by_cases h₂ : x ∈ χ₂.freeVars
      · exact .app_both (ih₁ h₁) (ih₂ h₂)
      · rw [subf_app, subf_eq_self_of_notMem_freeVars h₂]; exact .app_left (ih₁ h₁)
      · rw [subf_app, subf_eq_self_of_notMem_freeVars h₁]; exact .app_right (ih₂ h₂)
      · cases h.elim h₁ h₂
  | all z χ ih =>
      simp only [freeVars_all, Set.mem_sdiff, Set.mem_singleton_iff] at h
      rw [subf_all_of_ne (Ne.symm h.2)]; exact .all h.2 (ih h.1)
  | ex z χ ih =>
      simp only [freeVars_ex, Set.mem_sdiff, Set.mem_singleton_iff] at h
      rw [subf_ex_of_ne (Ne.symm h.2)]; exact .ex h.2 (ih h.1)

/-- `φ.subf x y` is always obtained from `φ` by reflexive multi-occurrence free-variable
replacement of `x` with `y`. -/
theorem replacesFreeVars_subf (x y : V) (φ : Pattern Sym V) :
    ReplacesFreeVars x y φ (φ.subf x y) := by
  by_cases hx : x ∈ φ.freeVars
  · exact Or.inr (replacesFreeVarsAt_subf_of_mem_freeVars hx)
  · exact Or.inl ⟨hx, subf_eq_self_of_notMem_freeVars hx⟩

/-- Strict multi-occurrence replacement of `x` with `y` introduces at most `y` as a new free
variable. -/
theorem ReplacesFreeVarsAt.freeVars_subset {x y : V} {φ ψ : Pattern Sym V}
    (h : ReplacesFreeVarsAt x y φ ψ) : ψ.freeVars ⊆ insert y φ.freeVars := by
  induction h with
  | var => intro z hz; simp_all
  | neg _ ih => simpa using ih
  | imp_left _ ih | and_left _ ih | or_left _ ih | app_left _ ih =>
      intro z hz
      simp only [freeVars_imp, freeVars_and, freeVars_or, freeVars_app, Set.mem_union] at hz
      rcases hz with hz | hz
      · rcases ih hz with rfl | hz <;> simp [*]
      · simp [hz]
  | imp_right _ ih | and_right _ ih | or_right _ ih | app_right _ ih =>
      intro z hz
      simp only [freeVars_imp, freeVars_and, freeVars_or, freeVars_app, Set.mem_union] at hz
      rcases hz with hz | hz
      · simp [hz]
      · rcases ih hz with rfl | hz <;> simp [*]
  | imp_both _ _ ih₁ ih₂ | and_both _ _ ih₁ ih₂ | or_both _ _ ih₁ ih₂ | app_both _ _ ih₁ ih₂ =>
      intro z hz
      simp only [freeVars_imp, freeVars_and, freeVars_or, freeVars_app, Set.mem_union] at hz
      rcases hz with hz | hz
      · rcases ih₁ hz with rfl | hz <;> simp [*]
      · rcases ih₂ hz with rfl | hz <;> simp [*]
  | all _ _ ih | ex _ _ ih =>
      intro u hu
      simp only [freeVars_all, freeVars_ex, Set.mem_sdiff, Set.mem_singleton_iff] at hu
      rcases ih hu.1 with rfl | hu₁
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (by simp [hu₁, hu.2])

/-- Strict multi-occurrence replacement of `x` with `y` preserves `FreeFor x y`. -/
theorem ReplacesFreeVarsAt.freeFor {x y : V} {φ ψ : Pattern Sym V}
    (h : ReplacesFreeVarsAt x y φ ψ) (hff : φ.FreeFor x y) : ψ.FreeFor x y := by
  induction h with
  | var => trivial
  | neg _ ih => exact ih hff
  | imp_left _ ih | and_left _ ih | or_left _ ih | app_left _ ih => exact ⟨ih hff.1, hff.2⟩
  | imp_right _ ih | and_right _ ih | or_right _ ih | app_right _ ih => exact ⟨hff.1, ih hff.2⟩
  | imp_both _ _ ih₁ ih₂ | and_both _ _ ih₁ ih₂ | or_both _ _ ih₁ ih₂ | app_both _ _ ih₁ ih₂ =>
      exact ⟨ih₁ hff.1, ih₂ hff.2⟩
  | all hne hχ ih =>
      rw [freeFor_all] at hff ⊢
      obtain ⟨hyz, hχ_ff⟩ := hff ⟨hχ.mem_freeVars, hne⟩
      exact fun _ ↦ ⟨hyz, ih hχ_ff⟩
  | ex hne hχ ih =>
      rw [freeFor_ex] at hff ⊢
      obtain ⟨hyz, hχ_ff⟩ := hff ⟨hχ.mem_freeVars, hne⟩
      exact fun _ ↦ ⟨hyz, ih hχ_ff⟩

/-- Strict single-occurrence replacement of `x` with `y` preserves `FreeFor x y`. -/
theorem ReplacesOneFreeVarAt.freeFor {x y : V} {φ ψ : Pattern Sym V}
    (h : ReplacesOneFreeVarAt x y φ ψ) (hff : φ.FreeFor x y) : ψ.FreeFor x y :=
  h.replacesFreeVarsAt.freeFor hff

private theorem step_or_single_map {x y : V} (f : Pattern Sym V → Pattern Sym V)
    (h₁ : ∀ {α β}, ReplacesOneFreeVarAt x y α β → ReplacesOneFreeVarAt x y (f α) (f β))
    (hm : ∀ {α β}, ReplacesFreeVarsAt x y α β → ReplacesFreeVarsAt x y (f α) (f β))
    {χ δ : Pattern Sym V}
    (ih : ReplacesOneFreeVarAt x y χ δ ∨
      ∃ δ', ReplacesFreeVarsAt x y χ δ' ∧ ReplacesOneFreeVarAt x y δ' δ) :
    ReplacesOneFreeVarAt x y (f χ) (f δ) ∨
      ∃ ψ', ReplacesFreeVarsAt x y (f χ) ψ' ∧ ReplacesOneFreeVarAt x y ψ' (f δ) := by
  rcases ih with hs | ⟨δ', hmany, hs⟩
  · exact Or.inl (h₁ hs)
  · exact Or.inr ⟨f δ', hm hmany, h₁ hs⟩

private theorem ReplacesFreeVarsAt.step_or_single_aux {x y : V} {φ ψ : Pattern Sym V}
    (h : ReplacesFreeVarsAt x y φ ψ) :
    ReplacesOneFreeVarAt x y φ ψ ∨
      ∃ ψ', ReplacesFreeVarsAt x y φ ψ' ∧ ReplacesOneFreeVarAt x y ψ' ψ := by
  induction h with
  | var => exact Or.inl .var
  | neg _ ih => exact step_or_single_map .neg .neg .neg ih
  | imp_left _ ih => exact step_or_single_map (fun α ↦ .imp α _) .imp_left .imp_left ih
  | imp_right _ ih => exact step_or_single_map (.imp _) .imp_right .imp_right ih
  | imp_both hL _ _ ihR =>
      rcases ihR with h₁ | ⟨δ₂', hm, h₁⟩
      · exact Or.inr ⟨.imp _ _, .imp_left hL, .imp_right h₁⟩
      · exact Or.inr ⟨.imp _ δ₂', .imp_both hL hm, .imp_right h₁⟩
  | and_left _ ih => exact step_or_single_map (fun α ↦ .and α _) .and_left .and_left ih
  | and_right _ ih => exact step_or_single_map (.and _) .and_right .and_right ih
  | and_both hL _ _ ihR =>
      rcases ihR with h₁ | ⟨δ₂', hm, h₁⟩
      · exact Or.inr ⟨.and _ _, .and_left hL, .and_right h₁⟩
      · exact Or.inr ⟨.and _ δ₂', .and_both hL hm, .and_right h₁⟩
  | or_left _ ih => exact step_or_single_map (fun α ↦ .or α _) .or_left .or_left ih
  | or_right _ ih => exact step_or_single_map (.or _) .or_right .or_right ih
  | or_both hL _ _ ihR =>
      rcases ihR with h₁ | ⟨δ₂', hm, h₁⟩
      · exact Or.inr ⟨.or _ _, .or_left hL, .or_right h₁⟩
      · exact Or.inr ⟨.or _ δ₂', .or_both hL hm, .or_right h₁⟩
  | app_left _ ih => exact step_or_single_map (fun α ↦ .app α _) .app_left .app_left ih
  | app_right _ ih => exact step_or_single_map (.app _) .app_right .app_right ih
  | app_both hL _ _ ihR =>
      rcases ihR with h₁ | ⟨δ₂', hm, h₁⟩
      · exact Or.inr ⟨.app _ _, .app_left hL, .app_right h₁⟩
      · exact Or.inr ⟨.app _ δ₂', .app_both hL hm, .app_right h₁⟩
  | all hne _ ih => exact step_or_single_map (.all _) (.all hne) (.all hne) ih
  | ex hne _ ih => exact step_or_single_map (.ex _) (.ex hne) (.ex hne) ih

/-- Under `φ.FreeFor x y`, any strict multi-occurrence free-variable replacement is either a single
replacement or factors into a strict multi-occurrence replacement to a capture-avoiding `ψ'`
followed by a single replacement. -/
theorem ReplacesFreeVarsAt.step_or_single {x y : V} {φ ψ : Pattern Sym V}
    (hff : φ.FreeFor x y) (h : ReplacesFreeVarsAt x y φ ψ) :
    ReplacesOneFreeVarAt x y φ ψ ∨
      ∃ ψ', ReplacesFreeVarsAt x y φ ψ' ∧ ψ'.FreeFor x y ∧ ReplacesOneFreeVarAt x y ψ' ψ := by
  rcases h.step_or_single_aux with h₁ | ⟨ψ', hm, h₁⟩
  · exact Or.inl h₁
  · exact Or.inr ⟨ψ', hm, hm.freeFor hff, h₁⟩

private inductive FreeVarChain (x y : V) : Pattern Sym V → Pattern Sym V → Prop
  | single {φ ψ} : ReplacesOneFreeVarAt x y φ ψ → FreeVarChain x y φ ψ
  | step {φ ψ χ} : FreeVarChain x y φ ψ → ReplacesOneFreeVarAt x y ψ χ → FreeVarChain x y φ χ

private theorem FreeVarChain.trans {x y : V} {φ ψ χ : Pattern Sym V}
    (h₁ : FreeVarChain x y φ ψ) (h₂ : FreeVarChain x y ψ χ) : FreeVarChain x y φ χ := by
  induction h₂ with
  | single hs => exact .step h₁ hs
  | step _ hs ih => exact .step ih hs

private theorem FreeVarChain.map {x y : V} (f : Pattern Sym V → Pattern Sym V)
    (hf : ∀ {α β}, ReplacesOneFreeVarAt x y α β → ReplacesOneFreeVarAt x y (f α) (f β))
    {φ ψ : Pattern Sym V} (h : FreeVarChain x y φ ψ) : FreeVarChain x y (f φ) (f ψ) := by
  induction h with
  | single hs => exact .single (hf hs)
  | step _ hs ih => exact .step ih (hf hs)

private theorem ReplacesFreeVarsAt.toFreeVarChain {x y : V} {φ ψ : Pattern Sym V}
    (h : ReplacesFreeVarsAt x y φ ψ) : FreeVarChain x y φ ψ := by
  induction h with
  | var => exact .single .var
  | neg _ ih => exact ih.map .neg .neg
  | imp_left _ ih => exact ih.map (fun α ↦ .imp α _) .imp_left
  | imp_right _ ih => exact ih.map (.imp _) .imp_right
  | imp_both _ _ ih₁ ih₂ =>
      exact (ih₁.map (fun α ↦ .imp α _) .imp_left).trans (ih₂.map (.imp _) .imp_right)
  | and_left _ ih => exact ih.map (fun α ↦ .and α _) .and_left
  | and_right _ ih => exact ih.map (.and _) .and_right
  | and_both _ _ ih₁ ih₂ =>
      exact (ih₁.map (fun α ↦ .and α _) .and_left).trans (ih₂.map (.and _) .and_right)
  | or_left _ ih => exact ih.map (fun α ↦ .or α _) .or_left
  | or_right _ ih => exact ih.map (.or _) .or_right
  | or_both _ _ ih₁ ih₂ =>
      exact (ih₁.map (fun α ↦ .or α _) .or_left).trans (ih₂.map (.or _) .or_right)
  | app_left _ ih => exact ih.map (fun α ↦ .app α _) .app_left
  | app_right _ ih => exact ih.map (.app _) .app_right
  | app_both _ _ ih₁ ih₂ =>
      exact (ih₁.map (fun α ↦ .app α _) .app_left).trans (ih₂.map (.app _) .app_right)
  | all hne _ ih => exact ih.map (.all _) (.all hne)
  | ex hne _ ih => exact ih.map (.ex _) (.ex hne)

/-- Elimination principle reducing any strict multi-occurrence free-variable replacement under
`φ.FreeFor x y` to a transitive chain of capture-avoiding single-occurrence replacements. -/
theorem ReplacesFreeVarsAt.induction_freeFor {x y : V}
    {P : Pattern Sym V → Pattern Sym V → Prop}
    (hsingle : ∀ {α β}, α.FreeFor x y → ReplacesOneFreeVarAt x y α β → P α β)
    (htrans : ∀ {α β γ}, P α β → P β γ → P α γ)
    {φ ψ : Pattern Sym V} (hff : φ.FreeFor x y) (h : ReplacesFreeVarsAt x y φ ψ) :
    P φ ψ := by
  suffices ∀ {α β}, FreeVarChain x y α β → α.FreeFor x y → P α β ∧ β.FreeFor x y from
    (this h.toFreeVarChain hff).1
  intro α β hchain hα
  induction hchain with
  | single hs => exact ⟨hsingle hα hs, hs.freeFor hα⟩
  | step _ hs ih => exact ⟨htrans ih.1 (hsingle ih.2 hs), hs.freeFor ih.2⟩

/-- Elimination principle reducing any reflexive multi-occurrence free-variable replacement under
`φ.FreeFor x y` to the vacuous case `x ∉ φ.freeVars` and transitive chains of capture-avoiding
single-occurrence replacements. -/
theorem ReplacesFreeVars.induction_freeFor {x y : V}
    {P : Pattern Sym V → Pattern Sym V → Prop}
    (hrefl : ∀ α, α.FreeFor x y → x ∉ α.freeVars → P α α)
    (hsingle : ∀ {α β}, α.FreeFor x y → ReplacesOneFreeVarAt x y α β → P α β)
    (htrans : ∀ {α β γ}, P α β → P β γ → P α γ)
    {φ ψ : Pattern Sym V} (hff : φ.FreeFor x y) (h : ReplacesFreeVars x y φ ψ) :
    P φ ψ := by
  rcases h with ⟨hx, rfl⟩ | h
  · exact hrefl _ hff hx
  · exact h.induction_freeFor hsingle htrans hff

/-! ### Syntactic substitution and capture-avoidance identities -/

/-- Free-variable substitution leaves the set of bound variables unchanged. -/
@[simp, grind =]
theorem boundVars_subf (x y : V) (φ : Pattern Sym V) :
    (φ.subf x y).boundVars = φ.boundVars := by
  induction φ with
  | var z => by_cases hzx : z = x <;> simp [hzx]
  | sym _ | bot => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all z _ ih | ex z _ ih => by_cases hzx : z = x <;> simp [hzx, ih]

/-- When `x ≠ y`, `x` never occurs free in `φ.subf x y`. -/
theorem notMem_freeVars_subf_of_ne {x y : V} (hne : x ≠ y) (φ : Pattern Sym V) :
    x ∉ (φ.subf x y).freeVars := by
  induction φ with
  | var z =>
      by_cases hzx : z = x
      · subst z; simp [hne]
      · simp [hzx, Ne.symm hzx]
  | sym _ | bot => simp
  | neg _ ih => simpa using ih
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all z _ ih | ex z _ ih =>
      by_cases hzx : z = x
      · subst z; simp
      · simp [hzx, ih]

/-- If `x ≠ y` and `x ∉ φ.boundVars`, then `x` does not occur at all in `φ.subf x y`. -/
theorem notMem_vars_subf_of_ne_of_notMem_boundVars {x y : V} {φ : Pattern Sym V}
    (hne : x ≠ y) (hb : x ∉ φ.boundVars) : x ∉ (φ.subf x y).vars := by
  rw [vars_eq_freeVars_union_boundVars, boundVars_subf]
  simp [notMem_freeVars_subf_of_ne hne φ, hb]

/-- If `y ∉ φ.boundVars`, then `y ∉ (φ.subf x y).boundVars`. -/
theorem notMem_boundVars_subf_of_notMem_boundVars {x y : V} {φ : Pattern Sym V}
    (hb : y ∉ φ.boundVars) : y ∉ (φ.subf x y).boundVars := by simpa using hb

/-- Free-variable substitution chains through any fresh intermediate variable `z ∉ φ.vars`. -/
theorem subf_subf_of_notMem_vars {x y z : V} {φ : Pattern Sym V} (hz : z ∉ φ.vars) :
    (φ.subf x z).subf z y = φ.subf x y := by
  induction φ with
  | var u =>
      have huz : u ≠ z := fun h ↦ hz (by simp [h])
      by_cases hux : u = x
      · subst u; simp
      · simp [hux, huz]
  | sym _ | bot => rfl
  | neg _ ih => simp [ih (by simpa using hz)]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [vars_imp, vars_and, vars_or, vars_app, Set.mem_union, not_or] at hz
      simp [ih₁ hz.1, ih₂ hz.2]
  | all u χ ih | ex u χ ih =>
      simp only [vars_all, vars_ex, Set.mem_insert_iff, not_or] at hz
      have huz : u ≠ z := Ne.symm hz.1
      by_cases hux : u = x
      · subst u
        simp [huz, subf_eq_self_of_notMem_freeVars (notMem_freeVars_of_notMem_vars hz.2)]
      · simp [hux, huz, ih hz.2]

/-- If `y ∉ φ.vars`, substituting `y` for free `x` and then `x` for free `y` recovers `φ`. -/
theorem subf_inv_of_notMem_vars {x y : V} {φ : Pattern Sym V} (hy : y ∉ φ.vars) :
    (φ.subf x y).subf y x = φ := by
  rw [subf_subf_of_notMem_vars hy, subf_self]

private theorem mem_freeVars_subf_iff_of_ne {x y u : V} (hux : u ≠ x) (huy : u ≠ y)
    (φ : Pattern Sym V) : u ∈ (φ.subf x y).freeVars ↔ u ∈ φ.freeVars := by
  induction φ with
  | var z =>
      by_cases hzx : z = x
      · subst z; simp [hux, huy]
      · simp [hzx]
  | sym _ | bot => simp
  | neg _ ih => simpa using ih
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all z _ ih | ex z _ ih =>
      by_cases hzx : z = x
      · subst z; simp
      · simp [hzx, ih]

/-- Outside `{y}`, `φ.subb x y` has the exact same free variables as `φ`. -/
theorem freeVars_subb_diff_singleton (x y : V) (φ : Pattern Sym V) :
    (φ.subb x y).freeVars \ {y} = φ.freeVars \ {y} := by
  induction φ with
  | var _ | sym _ | bot => rfl
  | neg _ ih => simpa using ih
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      ext u
      have h₁ := Set.ext_iff.mp ih₁ u
      have h₂ := Set.ext_iff.mp ih₂ u
      simp only [Set.mem_sdiff, Set.mem_singleton_iff] at h₁ h₂
      simp only [subb_imp, subb_and, subb_or, subb_app, freeVars_imp, freeVars_and, freeVars_or,
        freeVars_app, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      tauto
  | all z χ ih | ex z χ ih =>
      by_cases hzx : z = x
      · subst z
        by_cases hxy : x = y
        · subst x; simp
        · ext u
          by_cases huy : u = y
          · subst u; simp
          · by_cases hux : u = x
            · subst u; simp [notMem_freeVars_subf_of_ne hxy]
            · have hmem := mem_freeVars_subf_iff_of_ne hux huy (χ.subb x y)
              have hih := Set.ext_iff.mp ih u
              simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hih
              simp only [subb_all_self, subb_ex_self, freeVars_all, freeVars_ex, Set.mem_sdiff,
                Set.mem_singleton_iff]
              tauto
      · ext u
        have hih := Set.ext_iff.mp ih u
        simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hih
        simp only [subb_all_of_ne hzx, subb_ex_of_ne hzx, freeVars_all, freeVars_ex,
          Set.mem_sdiff, Set.mem_singleton_iff]
        tauto

/-- Bound-variable renaming never introduces new free variables. -/
theorem freeVars_subb_subset (x y : V) (φ : Pattern Sym V) :
    (φ.subb x y).freeVars ⊆ φ.freeVars := by
  induction φ with
  | var _ | sym _ | bot => exact Set.Subset.rfl
  | neg _ ih => simpa using ih
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [subb_imp, subb_and, subb_or, subb_app, freeVars_imp, freeVars_and, freeVars_or,
        freeVars_app]
      exact Set.union_subset_union ih₁ ih₂
  | all z χ ih | ex z χ ih =>
      by_cases hzx : z = x
      · subst z
        by_cases hxy : x = y
        · subst x; simp
        · intro u hu
          simp only [subb_all_self, subb_ex_self, freeVars_all, freeVars_ex, Set.mem_sdiff,
            Set.mem_singleton_iff] at hu ⊢
          have hux : u ≠ x := fun h ↦ by
            subst u
            exact notMem_freeVars_subf_of_ne hxy (χ.subb x y) hu.1
          exact ⟨ih ((mem_freeVars_subf_iff_of_ne hux hu.2 (χ.subb x y)).mp hu.1), hux⟩
      · intro u hu
        simp only [subb_all_of_ne hzx, subb_ex_of_ne hzx, freeVars_all, freeVars_ex,
          Set.mem_sdiff] at hu ⊢
        exact ⟨ih hu.1, hu.2⟩

private theorem notMem_freeVars_subb_all (x z : V) (β : Pattern Sym V) :
    x ∉ ((all x β).subb x z).freeVars := fun h ↦ by
  have h' := freeVars_subb_subset x z (all x β) h
  simp at h'

private theorem notMem_freeVars_subb_ex (x z : V) (β : Pattern Sym V) :
    x ∉ ((ex x β).subb x z).freeVars := fun h ↦ by
  have h' := freeVars_subb_subset x z (ex x β) h
  simp at h'

/-- When `y ∉ φ.freeVars`, `φ.subb x y` has the exact same free variables as `φ`. -/
theorem freeVars_subb_of_notMem_freeVars {x y : V} {φ : Pattern Sym V} (hy : y ∉ φ.freeVars) :
    (φ.subb x y).freeVars = φ.freeVars := by
  apply Set.Subset.antisymm (freeVars_subb_subset x y φ)
  intro u hu
  have huy : u ≠ y := fun h ↦ hy (h ▸ hu)
  have hmem : u ∈ φ.freeVars \ {y} := ⟨hu, huy⟩
  rw [← freeVars_subb_diff_singleton x y φ] at hmem
  exact hmem.1

/-- Bound variables of `φ.subb x y` are contained in `insert y (φ.boundVars \ {x})`. -/
theorem boundVars_subb_subset (x y : V) (φ : Pattern Sym V) :
    (φ.subb x y).boundVars ⊆ insert y (φ.boundVars \ {x}) := by
  induction φ with
  | var _ | sym _ | bot => simp
  | neg _ ih => simpa using ih
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      intro u hu
      simp only [subb_imp, subb_and, subb_or, subb_app, boundVars_imp, boundVars_and,
        boundVars_or, boundVars_app, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff] at hu ⊢
      rcases hu with hu | hu
      · rcases ih₁ hu with rfl | ⟨hu, hux⟩ <;> tauto
      · rcases ih₂ hu with rfl | ⟨hu, hux⟩ <;> tauto
  | all z _ ih | ex z _ ih =>
      by_cases hzx : z = x
      · subst z
        intro u hu
        simp only [subb_all_self, subb_ex_self, boundVars_all, boundVars_ex, boundVars_subf,
          Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hu ⊢
        rcases hu with rfl | hu
        · exact Or.inl rfl
        · rcases ih hu with rfl | ⟨hu, hux⟩ <;> tauto
      · intro u hu
        simp only [subb_all_of_ne hzx, subb_ex_of_ne hzx, boundVars_all, boundVars_ex,
          Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hu ⊢
        rcases hu with rfl | hu
        · exact Or.inr ⟨Or.inl rfl, hzx⟩
        · rcases ih hu with rfl | ⟨hu, hux⟩ <;> tauto

/-- Occurring variables of `φ.subb x y` are contained in `insert y φ.vars`. -/
theorem vars_subb_subset (x y : V) (φ : Pattern Sym V) :
    (φ.subb x y).vars ⊆ insert y φ.vars := by
  intro u hu
  rw [vars_eq_freeVars_union_boundVars] at hu
  rcases hu with hu | hu
  · exact Set.mem_insert_of_mem _ (φ.freeVars_subset_vars (freeVars_subb_subset x y φ hu))
  · rcases boundVars_subb_subset x y φ hu with rfl | ⟨hu, _⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (φ.boundVars_subset_vars hu)

/-- When `x ≠ y`, `x` does not occur bound in `φ.subb x y`. -/
theorem notMem_boundVars_subb_of_ne {x y : V} {φ : Pattern Sym V} (hne : x ≠ y) :
    x ∉ (φ.subb x y).boundVars := by
  intro hx
  rcases boundVars_subb_subset x y φ hx with hxy | ⟨_, hxx⟩
  · exact hne hxy
  · exact hxx rfl

/-- If `x ≠ y` and `x ∉ φ.freeVars`, then `x` does not occur in `φ.subb x y`. -/
theorem notMem_vars_subb_of_ne_of_notMem_freeVars {x y : V} {φ : Pattern Sym V}
    (hne : x ≠ y) (hf : x ∉ φ.freeVars) : x ∉ (φ.subb x y).vars := by
  rw [vars_eq_freeVars_union_boundVars]
  rintro (hfree | hbound)
  · exact hf (freeVars_subb_subset x y φ hfree)
  · exact notMem_boundVars_subb_of_ne hne hbound

/-- If `x ≠ y` and `x ≠ z`, then `x` does not occur in `(φ.subb x z).subf x y`. -/
theorem notMem_vars_subf_subb_of_ne {x y z : V} {φ : Pattern Sym V}
    (hxy : x ≠ y) (hxz : x ≠ z) : x ∉ ((φ.subb x z).subf x y).vars :=
  notMem_vars_subf_of_ne_of_notMem_boundVars hxy (notMem_boundVars_subb_of_ne hxz)

private theorem subb_subb_and_subf_aux {x z : V} {α : Pattern Sym V}
    (hz : z ∉ α.vars) (t : V) :
    (α.subb x z).subb z t = α.subb x t ∧
      (((α.subb x z).subf x z).subb z t).subf z t = (α.subb x t).subf x t := by
  induction α with
  | var u =>
      have huz : u ≠ z := fun h ↦ hz (by simp [h])
      refine ⟨rfl, ?_⟩
      by_cases hux : u = x
      · subst u; simp
      · simp [hux, huz]
  | sym _ | bot => exact ⟨rfl, rfl⟩
  | neg _ ih =>
      obtain ⟨hA, hB⟩ := ih (by simpa using hz)
      exact ⟨by simp [hA], by simp [hB]⟩
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [vars_imp, vars_and, vars_or, vars_app, Set.mem_union, not_or] at hz
      obtain ⟨hA₁, hB₁⟩ := ih₁ hz.1
      obtain ⟨hA₂, hB₂⟩ := ih₂ hz.2
      exact ⟨by simp [hA₁, hA₂], by simp [hB₁, hB₂]⟩
  | all u β ih =>
      have hz' := hz
      simp only [vars_all, Set.mem_insert_iff, not_or] at hz
      have huz : u ≠ z := Ne.symm hz.1
      obtain ⟨hA, hB⟩ := ih hz.2
      by_cases hux : u = x
      · subst u
        have hA_all : ((all x β).subb x z).subb z t = (all x β).subb x t := by simp [hB]
        have hz₁ : z ∉ ((all x β).subb x t).freeVars :=
          fun h ↦ notMem_freeVars_of_notMem_vars hz' (freeVars_subb_subset x t (all x β) h)
        refine ⟨hA_all, ?_⟩
        rw [subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_all x z β), hA_all,
          subf_eq_self_of_notMem_freeVars hz₁,
          subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_all x t β)]
      · exact ⟨by simp [hux, huz, hA], by simp [hux, huz, hB]⟩
  | ex u β ih =>
      have hz' := hz
      simp only [vars_ex, Set.mem_insert_iff, not_or] at hz
      have huz : u ≠ z := Ne.symm hz.1
      obtain ⟨hA, hB⟩ := ih hz.2
      by_cases hux : u = x
      · subst u
        have hA_ex : ((ex x β).subb x z).subb z t = (ex x β).subb x t := by simp [hB]
        have hz₁ : z ∉ ((ex x β).subb x t).freeVars :=
          fun h ↦ notMem_freeVars_of_notMem_vars hz' (freeVars_subb_subset x t (ex x β) h)
        refine ⟨hA_ex, ?_⟩
        rw [subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_ex x z β), hA_ex,
          subf_eq_self_of_notMem_freeVars hz₁,
          subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_ex x t β)]
      · exact ⟨by simp [hux, huz, hA], by simp [hux, huz, hB]⟩

/-- Bound-variable renaming chains through any fresh intermediate variable `z ∉ φ.vars`. -/
theorem subb_subb_of_notMem_vars {x y z : V} {φ : Pattern Sym V} (hz : z ∉ φ.vars) :
    (φ.subb x z).subb z y = φ.subb x y :=
  (subb_subb_and_subf_aux hz y).1

/-- Renaming bound `x` to fresh `z ∉ φ.vars`, substituting `y` for free `x`, and renaming bound `z`
back to `x` equals `φ.subf x y`. -/
theorem subb_subf_subb_of_notMem_vars {x y z : V} {φ : Pattern Sym V} (hz : z ∉ φ.vars) :
    ((φ.subb x z).subf x y).subb z x = φ.subf x y := by
  induction φ with
  | var u =>
      by_cases hux : u = x
      · subst u; simp
      · simp [hux]
  | sym _ | bot => rfl
  | neg _ ih => simp [ih (by simpa using hz)]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [vars_imp, vars_and, vars_or, vars_app, Set.mem_union, not_or] at hz
      simp [ih₁ hz.1, ih₂ hz.2]
  | all u χ ih =>
      have hz' := hz
      simp only [vars_all, Set.mem_insert_iff, not_or] at hz
      by_cases hux : u = x
      · subst u
        rw [subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_all x z χ),
          subb_subb_of_notMem_vars hz', subb_self, subf_all_self]
      · simp [hux, Ne.symm hz.1, ih hz.2]
  | ex u χ ih =>
      have hz' := hz
      simp only [vars_ex, Set.mem_insert_iff, not_or] at hz
      by_cases hux : u = x
      · subst u
        rw [subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_ex x z χ),
          subb_subb_of_notMem_vars hz', subb_self, subf_ex_self]
      · simp [hux, Ne.symm hz.1, ih hz.2]

/-- Every variable `x` satisfies `φ.FreeFor x x` on every pattern `φ`. -/
@[simp]
theorem freeFor_self (x : V) (φ : Pattern Sym V) : φ.FreeFor x x := by
  induction φ with
  | var _ | sym _ | bot => trivial
  | neg _ ih => exact ih
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | all _ _ ih | ex _ _ ih =>
      simp only [freeFor_all, freeFor_ex]
      exact fun h ↦ ⟨h.2, ih⟩

/-- If `y ∉ φ.boundVars`, then `φ.FreeFor x y` holds for every `x`. -/
theorem freeFor_of_notMem_boundVars {x y : V} {φ : Pattern Sym V} (hy : y ∉ φ.boundVars) :
    φ.FreeFor x y := by
  induction φ with
  | var _ | sym _ | bot => trivial
  | neg _ ih => exact ih (by simpa using hy)
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [boundVars_imp, boundVars_and, boundVars_or, boundVars_app, Set.mem_union,
        not_or] at hy
      exact ⟨ih₁ hy.1, ih₂ hy.2⟩
  | all _ _ ih | ex _ _ ih =>
      simp only [boundVars_all, boundVars_ex, Set.mem_insert_iff, not_or] at hy
      simp only [freeFor_all, freeFor_ex]
      exact fun _ ↦ ⟨hy.1, ih hy.2⟩

/-- If `y ∉ φ.vars`, then `φ.FreeFor x y` holds for every `x`. -/
theorem freeFor_of_notMem_vars {x y : V} {φ : Pattern Sym V} (hy : y ∉ φ.vars) :
    φ.FreeFor x y :=
  freeFor_of_notMem_boundVars (notMem_boundVars_of_notMem_vars hy)

/-- Renaming bound `x` to `z` preserves `FreeFor x y`. -/
theorem FreeFor.subb {x y z : V} {φ : Pattern Sym V} (h : φ.FreeFor x y) :
    (φ.subb x z).FreeFor x y := by
  induction φ with
  | var _ | sym _ | bot => trivial
  | neg _ ih => exact ih h
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all u χ ih =>
      by_cases hux : u = x
      · subst u; exact freeFor_of_notMem_freeVars (notMem_freeVars_subb_all x z χ)
      · rw [subb_all_of_ne hux, freeFor_all]
        rw [freeFor_all] at h
        exact fun hx ↦ ⟨(h ⟨freeVars_subb_subset x z χ hx.1, hx.2⟩).1,
          ih (h ⟨freeVars_subb_subset x z χ hx.1, hx.2⟩).2⟩
  | ex u χ ih =>
      by_cases hux : u = x
      · subst u; exact freeFor_of_notMem_freeVars (notMem_freeVars_subb_ex x z χ)
      · rw [subb_ex_of_ne hux, freeFor_ex]
        rw [freeFor_ex] at h
        exact fun hx ↦ ⟨(h ⟨freeVars_subb_subset x z χ hx.1, hx.2⟩).1,
          ih (h ⟨freeVars_subb_subset x z χ hx.1, hx.2⟩).2⟩

/-- If `z ∉ φ.vars` and `φ.FreeFor x y`, then `(φ.subf x z).FreeFor z y`. -/
theorem FreeFor.subf_of_notMem_vars {x y z : V} {φ : Pattern Sym V}
    (hz : z ∉ φ.vars) (h : φ.FreeFor x y) : (φ.subf x z).FreeFor z y := by
  induction φ with
  | var u => by_cases hux : u = x <;> simp [hux]
  | sym _ | bot => trivial
  | neg _ ih => exact ih (by simpa using hz) h
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [vars_imp, vars_and, vars_or, vars_app, Set.mem_union, not_or] at hz
      exact ⟨ih₁ hz.1 h.1, ih₂ hz.2 h.2⟩
  | all u χ ih =>
      have hz' := hz
      simp only [vars_all, Set.mem_insert_iff, not_or] at hz
      by_cases hux : u = x
      · subst u
        rw [subf_all_self]
        exact freeFor_of_notMem_freeVars (notMem_freeVars_of_notMem_vars hz')
      · rw [subf_all_of_ne hux, freeFor_all]
        rw [freeFor_all] at h
        intro hz_mem
        have hxχ : x ∈ χ.freeVars := by
          by_contra hxχ
          rw [subf_eq_self_of_notMem_freeVars hxχ] at hz_mem
          exact notMem_freeVars_of_notMem_vars hz.2 hz_mem.1
        exact ⟨(h ⟨hxχ, Ne.symm hux⟩).1, ih hz.2 (h ⟨hxχ, Ne.symm hux⟩).2⟩
  | ex u χ ih =>
      have hz' := hz
      simp only [vars_ex, Set.mem_insert_iff, not_or] at hz
      by_cases hux : u = x
      · subst u
        rw [subf_ex_self]
        exact freeFor_of_notMem_freeVars (notMem_freeVars_of_notMem_vars hz')
      · rw [subf_ex_of_ne hux, freeFor_ex]
        rw [freeFor_ex] at h
        intro hz_mem
        have hxχ : x ∈ χ.freeVars := by
          by_contra hxχ
          rw [subf_eq_self_of_notMem_freeVars hxχ] at hz_mem
          exact notMem_freeVars_of_notMem_vars hz.2 hz_mem.1
        exact ⟨(h ⟨hxχ, Ne.symm hux⟩).1, ih hz.2 (h ⟨hxχ, Ne.symm hux⟩).2⟩

/-! ### General alpha-congruence theorem -/

private theorem congruence_subb_subf_aux {R : Pattern Sym V → Pattern Sym V → Prop}
    (hcong : IsPatternCongruence R) (hrefl : ∀ φ, R φ φ)
    (htrans : ∀ {α β γ}, R α β → R β γ → R α γ) {k : ℕ}
    (ih_subb : ∀ (ψ : Pattern Sym V), ψ.size ≤ k → ∀ (u v : V), v ∉ ψ.vars → R ψ (ψ.subb u v))
    {x y w : V} (hyw : y ≠ w) (θ : Pattern Sym V) (hsz : θ.size ≤ k)
    (hw : w ∉ θ.vars) (hy : y ∉ θ.vars) :
    R ((θ.subb x w).subf x y) ((θ.subb x y).subf x y) := by
  induction θ with
  | var _ | sym _ | bot => exact hrefl _
  | neg θ₁ ih =>
      simp only [size_neg] at hsz
      simp only [vars_neg] at hw hy
      exact hcong.neg (ih (by omega) hw hy)
  | imp θ₁ θ₂ ih₁ ih₂ =>
      simp only [size_imp] at hsz
      simp only [vars_imp, Set.mem_union, not_or] at hw hy
      exact htrans (hcong.imp_left (ih₁ (by omega) hw.1 hy.1))
        (hcong.imp_right (ih₂ (by omega) hw.2 hy.2))
  | and θ₁ θ₂ ih₁ ih₂ =>
      simp only [size_and] at hsz
      simp only [vars_and, Set.mem_union, not_or] at hw hy
      exact htrans (hcong.and_left (ih₁ (by omega) hw.1 hy.1))
        (hcong.and_right (ih₂ (by omega) hw.2 hy.2))
  | or θ₁ θ₂ ih₁ ih₂ =>
      simp only [size_or] at hsz
      simp only [vars_or, Set.mem_union, not_or] at hw hy
      exact htrans (hcong.or_left (ih₁ (by omega) hw.1 hy.1))
        (hcong.or_right (ih₂ (by omega) hw.2 hy.2))
  | app θ₁ θ₂ ih₁ ih₂ =>
      simp only [size_app] at hsz
      simp only [vars_app, Set.mem_union, not_or] at hw hy
      exact htrans (hcong.app_left (ih₁ (by omega) hw.1 hy.1))
        (hcong.app_right (ih₂ (by omega) hw.2 hy.2))
  | all v θ₁ ih =>
      by_cases hvx : v = x
      · subst v
        have hy_subb : y ∉ ((all x θ₁).subb x w).vars := fun hmem ↦
          (vars_subb_subset x w (all x θ₁) hmem).elim hyw hy
        rw [subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_all x w θ₁),
          subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_all x y θ₁),
          ← subb_subb_of_notMem_vars (x := x) (y := y) hw]
        exact ih_subb ((all x θ₁).subb x w) (by simpa using hsz) w y hy_subb
      · simp only [size_all] at hsz
        simp only [vars_all, Set.mem_insert_iff, not_or] at hw hy
        simp only [subb_all_of_ne hvx, subf_all_of_ne hvx]
        exact hcong.all v (ih (by omega) hw.2 hy.2)
  | ex v θ₁ ih =>
      by_cases hvx : v = x
      · subst v
        have hy_subb : y ∉ ((ex x θ₁).subb x w).vars := fun hmem ↦
          (vars_subb_subset x w (ex x θ₁) hmem).elim hyw hy
        rw [subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_ex x w θ₁),
          subf_eq_self_of_notMem_freeVars (notMem_freeVars_subb_ex x y θ₁),
          ← subb_subb_of_notMem_vars (x := x) (y := y) hw]
        exact ih_subb ((ex x θ₁).subb x w) (by simpa using hsz) w y hy_subb
      · simp only [size_ex] at hsz
        simp only [vars_ex, Set.mem_insert_iff, not_or] at hw hy
        simp only [subb_ex_of_ne hvx, subf_ex_of_ne hvx]
        exact hcong.ex v (ih (by omega) hw.2 hy.2)

/-- General alpha-congruence theorem: over an infinite variable supply `V`, any reflexive,
transitive pattern congruence `R` closed under single-binder alpha-renaming on `∀` and `∃` relates
every pattern `φ` to `φ.subb x y` whenever `y ∉ φ.vars`. -/
theorem congruence_subb [Infinite V] {R : Pattern Sym V → Pattern Sym V → Prop}
    (hcong : IsPatternCongruence R) (hrefl : ∀ φ, R φ φ)
    (htrans : ∀ {α β γ}, R α β → R β γ → R α γ)
    (halpha_all : ∀ (φ : Pattern Sym V) (x z : V),
      x ≠ z → x ∉ φ.boundVars → z ∉ φ.vars → R (.all x φ) (.all z (φ.subf x z)))
    (halpha_ex : ∀ (φ : Pattern Sym V) (x z : V),
      x ≠ z → x ∉ φ.boundVars → z ∉ φ.vars → R (.ex x φ) (.ex z (φ.subf x z)))
    (φ : Pattern Sym V) (x y : V) (hy : y ∉ φ.vars) :
    R φ (φ.subb x y) := by
  suffices ∀ n (ψ : Pattern Sym V), ψ.size = n → ∀ (u v : V), v ∉ ψ.vars → R ψ (ψ.subb u v) from
    this φ.size φ rfl x y hy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro ψ hsz u v hv
      by_cases huv : u = v
      · subst u; rw [subb_self]; exact hrefl ψ
      · cases ψ with
        | var _ | sym _ | bot => exact hrefl _
        | neg χ =>
            simp only [size_neg] at hsz
            simp only [vars_neg] at hv
            exact hcong.neg (ih χ.size (by omega) χ rfl u v hv)
        | imp χ₁ χ₂ =>
            simp only [size_imp] at hsz
            simp only [vars_imp, Set.mem_union, not_or] at hv
            exact htrans (hcong.imp_left (ih χ₁.size (by omega) χ₁ rfl u v hv.1))
              (hcong.imp_right (ih χ₂.size (by omega) χ₂ rfl u v hv.2))
        | and χ₁ χ₂ =>
            simp only [size_and] at hsz
            simp only [vars_and, Set.mem_union, not_or] at hv
            exact htrans (hcong.and_left (ih χ₁.size (by omega) χ₁ rfl u v hv.1))
              (hcong.and_right (ih χ₂.size (by omega) χ₂ rfl u v hv.2))
        | or χ₁ χ₂ =>
            simp only [size_or] at hsz
            simp only [vars_or, Set.mem_union, not_or] at hv
            exact htrans (hcong.or_left (ih χ₁.size (by omega) χ₁ rfl u v hv.1))
              (hcong.or_right (ih χ₂.size (by omega) χ₂ rfl u v hv.2))
        | app χ₁ χ₂ =>
            simp only [size_app] at hsz
            simp only [vars_app, Set.mem_union, not_or] at hv
            exact htrans (hcong.app_left (ih χ₁.size (by omega) χ₁ rfl u v hv.1))
              (hcong.app_right (ih χ₂.size (by omega) χ₂ rfl u v hv.2))
        | all z χ =>
            simp only [size_all] at hsz
            simp only [vars_all, Set.mem_insert_iff, not_or] at hv
            by_cases hzu : z = u
            · subst z
              rw [subb_all_self]
              obtain ⟨w, hwχ, hw_extra⟩ := exists_fresh_for_pattern χ {u, v} (by simp)
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_extra
              have huw : u ≠ w := Ne.symm hw_extra.1
              have hvw : v ≠ w := Ne.symm hw_extra.2
              have hv_subb : v ∉ (χ.subb u w).vars := fun hmem ↦
                (vars_subb_subset u w χ hmem).elim hvw hv.2
              have h₁ : R (.all u χ) (.all u (χ.subb u w)) :=
                hcong.all u (ih χ.size (by omega) χ rfl u w hwχ)
              have h₂ : R (.all u (χ.subb u w)) (.all v ((χ.subb u w).subf u v)) :=
                halpha_all (χ.subb u w) u v huv (notMem_boundVars_subb_of_ne huw) hv_subb
              have h₃ : R (.all v ((χ.subb u w).subf u v)) (.all v ((χ.subb u v).subf u v)) :=
                hcong.all v (congruence_subb_subf_aux hcong hrefl htrans
                  (fun θ hθ ↦ ih θ.size (by omega) θ rfl) hvw χ le_rfl hwχ hv.2)
              exact htrans h₁ (htrans h₂ h₃)
            · rw [subb_all_of_ne hzu]
              exact hcong.all z (ih χ.size (by omega) χ rfl u v hv.2)
        | ex z χ =>
            simp only [size_ex] at hsz
            simp only [vars_ex, Set.mem_insert_iff, not_or] at hv
            by_cases hzu : z = u
            · subst z
              rw [subb_ex_self]
              obtain ⟨w, hwχ, hw_extra⟩ := exists_fresh_for_pattern χ {u, v} (by simp)
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_extra
              have huw : u ≠ w := Ne.symm hw_extra.1
              have hvw : v ≠ w := Ne.symm hw_extra.2
              have hv_subb : v ∉ (χ.subb u w).vars := fun hmem ↦
                (vars_subb_subset u w χ hmem).elim hvw hv.2
              have h₁ : R (.ex u χ) (.ex u (χ.subb u w)) :=
                hcong.ex u (ih χ.size (by omega) χ rfl u w hwχ)
              have h₂ : R (.ex u (χ.subb u w)) (.ex v ((χ.subb u w).subf u v)) :=
                halpha_ex (χ.subb u w) u v huv (notMem_boundVars_subb_of_ne huw) hv_subb
              have h₃ : R (.ex v ((χ.subb u w).subf u v)) (.ex v ((χ.subb u v).subf u v)) :=
                hcong.ex v (congruence_subb_subf_aux hcong hrefl htrans
                  (fun θ hθ ↦ ih θ.size (by omega) θ rfl) hvw χ le_rfl hwχ hv.2)
              exact htrans h₁ (htrans h₂ h₃)
            · rw [subb_ex_of_ne hzu]
              exact hcong.ex z (ih χ.size (by omega) χ rfl u v hv.2)

end Substitution

end Pattern

end MatchingLogic
