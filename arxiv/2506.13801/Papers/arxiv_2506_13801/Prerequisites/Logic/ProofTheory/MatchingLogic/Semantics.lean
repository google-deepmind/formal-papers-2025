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

public import Papers.arxiv_2506_13801.Prerequisites.Logic.ProofTheory.MatchingLogic.Syntax
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Set-Valued Semantics and Definedness Interpretations of Applicative Matching Logic

Universe-polymorphic set-valued semantics of first-order applicative matching logic over an
arbitrary constant signature `Sym : Type v`, element-variable carrier `V : Type u`, and semantic
carrier in `Type w`. Every pattern evaluates under an element valuation to a subset of the carrier,
binary application acts by pointwise nondeterministic set extension, quantifiers act by indexed set
intersections and unions, and distinguished definedness symbols enforce two-valued emptiness vs.
universality behavior on definedness, totality, defined equality, and membership patterns.

## Main declarations

- `MatchingLogic.updateVal`: classical single-point update of an element valuation without requiring
  `[DecidableEq V]`.
- `MatchingLogic.PatternInterpretation`: nonempty carrier equipped with pointwise nondeterministic
  binary application `Carrier → Carrier → Set Carrier` and symbol interpretation
  `Sym → Set Carrier`, together with set extension `PatternInterpretation.setApp` and pattern
  evaluation `PatternInterpretation.eval`.
- `MatchingLogic.PatternInterpretation.eval_congr_freeVars`,
  `MatchingLogic.PatternInterpretation.eval_updateVal_of_notMem_freeVars`: free-variable coincidence
  theorems for pattern evaluation.
- `MatchingLogic.PatternInterpretation.InterpretsDefinedness`: semantic axiom requiring
  `⟦defSym⟧ · {a} = Set.univ` for every carrier element `a`, yielding two-valued characterizations
  of `Pattern.definedness`, `Pattern.totality`, `Pattern.definedEq`, and `Pattern.memPat`.
- `MatchingLogic.PatternInterpretation.Valid`, `MatchingLogic.GlobalConsequence`,
  `MatchingLogic.GlobalDefConsequence`: pattern validity, global semantic consequence, definedness
  consequence, and soundness lemmas for propositional, first-order, propagation, framing, and
  definedness axioms and inference rules.
- `MatchingLogic.trivialDefinednessInterpretation`, `MatchingLogic.boolSwapInterpretation`: concrete
  two-element definedness interpretations on `Bool`, including a non-degenerate interpretation with
  non-constant binary application, proved under standard Lean axioms.
-/

public section

universe u v w

namespace MatchingLogic

section ValuationUpdate

variable {V : Type u} {α : Type w}

/-- Classical single-point update of a valuation `ρ : V → α` at `x` with value `a`, requiring no
decidable-equality typeclass on `V`. -/
noncomputable def updateVal (ρ : V → α) (x : V) (a : α) (z : V) : α :=
  @ite _ (z = x) (Classical.propDecidable _) a (ρ z)

theorem updateVal_def (ρ : V → α) (x : V) (a : α) (z : V) :
    updateVal ρ x a z = @ite _ (z = x) (Classical.propDecidable _) a (ρ z) := by rfl

@[simp, grind =] theorem updateVal_self (ρ : V → α) (x : V) (a : α) : updateVal ρ x a x = a := by
  simp [updateVal_def]

@[simp, grind =] theorem updateVal_of_ne {ρ : V → α} {x z : V} {a : α} (h : z ≠ x) :
    updateVal ρ x a z = ρ z := by simp [updateVal_def, h]

@[simp, grind =] theorem updateVal_idem (ρ : V → α) (x : V) (a b : α) :
    updateVal (updateVal ρ x a) x b = updateVal ρ x b := by
  ext z; by_cases h : z = x <;> simp [h]

/-- Updating a valuation at distinct variables `x ≠ y` commutes. -/
theorem updateVal_comm {ρ : V → α} {x y : V} (h : x ≠ y) (a b : α) :
    updateVal (updateVal ρ x a) y b = updateVal (updateVal ρ y b) x a := by
  ext z; by_cases hzx : z = x
  · subst hzx; simp [h]
  · by_cases hzy : z = y
    · subst hzy; simp [Ne.symm h]
    · simp [hzx, hzy]

@[simp, grind =] theorem updateVal_eq_self (ρ : V → α) (x : V) : updateVal ρ x (ρ x) = ρ := by
  ext z; by_cases h : z = x
  · subst h; simp
  · simp [h]
end ValuationUpdate

/-- Set-valued applicative pattern interpretation over constant signature `Sym` with carrier in
`Type w`. -/
@[ext]
structure PatternInterpretation (Sym : Type v) : Type (max v (w + 1)) where
  /-- Underlying carrier type of elements. -/
  Carrier : Type w
  /-- Nonemptiness of the carrier. -/
  nonempty : Nonempty Carrier
  /-- Pointwise nondeterministic binary application `a · b ⊆ Carrier`. -/
  app : Carrier → Carrier → Set Carrier
  /-- Interpretation of constant symbols as subsets of `Carrier`. -/
  interp : Sym → Set Carrier

namespace PatternInterpretation

section Evaluation
variable {Sym : Type v} {V : Type u} (M : PatternInterpretation.{v, w} Sym)

/-- Canonical `Nonempty` instance on the carrier of a pattern interpretation. -/
instance instNonemptyCarrier : Nonempty M.Carrier := M.nonempty

/-- Pointwise set extension `A · B = ⋃_{a ∈ A, b ∈ B} (a · b)` on subsets of `M.Carrier`. -/
def setApp (A B : Set M.Carrier) : Set M.Carrier := {c | ∃ a ∈ A, ∃ b ∈ B, c ∈ M.app a b}

theorem setApp_def (A B : Set M.Carrier) :
    M.setApp A B = {c | ∃ a ∈ A, ∃ b ∈ B, c ∈ M.app a b} := by rfl

@[simp, grind =] theorem mem_setApp {A B : Set M.Carrier} {c : M.Carrier} :
    c ∈ M.setApp A B ↔ ∃ a ∈ A, ∃ b ∈ B, c ∈ M.app a b := by rfl

@[simp, grind =] theorem setApp_empty_left (B : Set M.Carrier) : M.setApp ∅ B = ∅ := by ext c; simp

@[simp, grind =] theorem setApp_empty_right (A : Set M.Carrier) : M.setApp A ∅ = ∅ := by ext c; simp

@[simp, grind =] theorem setApp_union_left (A₁ A₂ B : Set M.Carrier) :
    M.setApp (A₁ ∪ A₂) B = M.setApp A₁ B ∪ M.setApp A₂ B := by
  ext c; simp [or_and_right, exists_or]

@[simp, grind =] theorem setApp_union_right (A B₁ B₂ : Set M.Carrier) :
    M.setApp A (B₁ ∪ B₂) = M.setApp A B₁ ∪ M.setApp A B₂ := by
  ext c; simp [or_and_right, and_or_left, exists_or]

@[simp, grind =] theorem setApp_iUnion_left {ι : Sort*} (f : ι → Set M.Carrier)
    (B : Set M.Carrier) : M.setApp (⋃ i, f i) B = ⋃ i, M.setApp (f i) B := by
  ext c; simp only [mem_setApp, Set.mem_iUnion]
  exact ⟨fun ⟨a, ⟨i, hai⟩, b, hb, hc⟩ ↦ ⟨i, a, hai, b, hb, hc⟩,
    fun ⟨i, a, hai, b, hb, hc⟩ ↦ ⟨a, ⟨i, hai⟩, b, hb, hc⟩⟩

@[simp, grind =] theorem setApp_iUnion_right {ι : Sort*} (A : Set M.Carrier)
    (g : ι → Set M.Carrier) : M.setApp A (⋃ i, g i) = ⋃ i, M.setApp A (g i) := by
  ext c; simp only [mem_setApp, Set.mem_iUnion]
  exact ⟨fun ⟨a, ha, b, ⟨i, hbi⟩, hc⟩ ↦ ⟨i, a, ha, b, hbi, hc⟩,
    fun ⟨i, a, ha, b, hbi, hc⟩ ↦ ⟨a, ha, b, ⟨i, hbi⟩, hc⟩⟩

/-- Monotonicity of `setApp` in both subset arguments. -/
theorem setApp_mono {A₁ A₂ B₁ B₂ : Set M.Carrier} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    M.setApp A₁ B₁ ⊆ M.setApp A₂ B₂ :=
  fun _ ⟨a, ha, b, hb, hc⟩ ↦ ⟨a, hA ha, b, hB hb, hc⟩

@[simp, grind =] theorem setApp_singleton_singleton (a b : M.Carrier) :
    M.setApp {a} {b} = M.app a b := by ext c; simp

/-- Set-valued evaluation `⟦φ⟧_ρ` of a pattern `φ` in interpretation `M` under valuation `ρ`. -/
noncomputable def eval (ρ : V → M.Carrier) : Pattern Sym V → Set M.Carrier
  | .var x => {ρ x}
  | .sym σ => M.interp σ
  | .bot => ∅
  | .neg φ => (eval ρ φ)ᶜ
  | .imp φ ψ => (eval ρ φ)ᶜ ∪ eval ρ ψ
  | .and φ ψ => eval ρ φ ∩ eval ρ ψ
  | .or φ ψ => eval ρ φ ∪ eval ρ ψ
  | .app φ ψ => M.setApp (eval ρ φ) (eval ρ ψ)
  | .all x φ => ⋂ a : M.Carrier, eval (updateVal ρ x a) φ
  | .ex x φ => ⋃ a : M.Carrier, eval (updateVal ρ x a) φ

@[simp, grind =] theorem eval_var (ρ : V → M.Carrier) (x : V) : M.eval ρ (.var x) = {ρ x} := by rfl

@[simp, grind =] theorem eval_sym (ρ : V → M.Carrier) (σ : Sym) :
    M.eval ρ (.sym σ) = M.interp σ := by rfl

@[simp, grind =] theorem eval_bot (ρ : V → M.Carrier) : M.eval ρ (.bot : Pattern Sym V) = ∅ := by
  rfl

@[simp, grind =] theorem eval_neg (ρ : V → M.Carrier) (φ : Pattern Sym V) :
    M.eval ρ (.neg φ) = (M.eval ρ φ)ᶜ := by rfl

@[simp, grind =] theorem eval_imp (ρ : V → M.Carrier) (φ ψ : Pattern Sym V) :
    M.eval ρ (.imp φ ψ) = (M.eval ρ φ)ᶜ ∪ M.eval ρ ψ := by rfl

@[simp, grind =] theorem eval_and (ρ : V → M.Carrier) (φ ψ : Pattern Sym V) :
    M.eval ρ (.and φ ψ) = M.eval ρ φ ∩ M.eval ρ ψ := by rfl

@[simp, grind =] theorem eval_or (ρ : V → M.Carrier) (φ ψ : Pattern Sym V) :
    M.eval ρ (.or φ ψ) = M.eval ρ φ ∪ M.eval ρ ψ := by rfl

@[simp, grind =] theorem eval_app (ρ : V → M.Carrier) (φ ψ : Pattern Sym V) :
    M.eval ρ (.app φ ψ) = M.setApp (M.eval ρ φ) (M.eval ρ ψ) := by rfl

@[simp, grind =] theorem eval_all (ρ : V → M.Carrier) (x : V) (φ : Pattern Sym V) :
    M.eval ρ (.all x φ) = ⋂ a : M.Carrier, M.eval (updateVal ρ x a) φ := by rfl

@[simp, grind =] theorem eval_ex (ρ : V → M.Carrier) (x : V) (φ : Pattern Sym V) :
    M.eval ρ (.ex x φ) = ⋃ a : M.Carrier, M.eval (updateVal ρ x a) φ := by rfl

/-- An implication pattern evaluates to `Set.univ` under `ρ` if and only if `⟦φ⟧_ρ ⊆ ⟦ψ⟧_ρ`. -/
theorem eval_imp_eq_univ_iff (ρ : V → M.Carrier) (φ ψ : Pattern Sym V) :
    M.eval ρ (.imp φ ψ) = Set.univ ↔ M.eval ρ φ ⊆ M.eval ρ ψ := by
  rw [eval_imp, Set.eq_univ_iff_forall, Set.subset_def]
  refine ⟨fun h c hcφ ↦ (h c).resolve_left (not_not.mpr hcφ), fun h c ↦ ?_⟩
  by_cases hcφ : c ∈ M.eval ρ φ
  · exact Or.inr (h c hcφ)
  · exact Or.inl hcφ

/-- A derived equivalence `φ.iff ψ` evaluates to `Set.univ` under `ρ` iff `⟦φ⟧_ρ = ⟦ψ⟧_ρ`. -/
@[simp, grind =] theorem eval_iff_eq_univ_iff (ρ : V → M.Carrier) (φ ψ : Pattern Sym V) :
    M.eval ρ (φ.iff ψ) = Set.univ ↔ M.eval ρ φ = M.eval ρ ψ := by
  have hinter : ∀ A B : Set M.Carrier, A ∩ B = Set.univ ↔ A = Set.univ ∧ B = Set.univ := by
    intro A B; simp [Set.eq_univ_iff_forall, forall_and]
  rw [Pattern.iff_def, eval_and, hinter, eval_imp_eq_univ_iff, eval_imp_eq_univ_iff,
    Set.Subset.antisymm_iff]

/-- Coincidence lemma: evaluation of `φ` depends only on the valuation on `φ.freeVars`. -/
theorem eval_congr_freeVars {ρ₁ ρ₂ : V → M.Carrier} {φ : Pattern Sym V}
    (h : ∀ x ∈ φ.freeVars, ρ₁ x = ρ₂ x) : M.eval ρ₁ φ = M.eval ρ₂ φ := by
  induction φ generalizing ρ₁ ρ₂ with
  | var x => simp [h x (by simp)]
  | sym _ | bot => rfl
  | neg _ ih => rw [Pattern.freeVars_neg] at h; simp [ih h]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
      simp only [Pattern.freeVars_imp, Pattern.freeVars_and, Pattern.freeVars_or,
        Pattern.freeVars_app] at h
      simp [ih₁ fun x hx ↦ h x (Set.mem_union_left _ hx),
        ih₂ fun x hx ↦ h x (Set.mem_union_right _ hx)]
  | all x ψ ih =>
      rw [Pattern.freeVars_all] at h; simp only [eval_all]
      refine Set.iInter_congr fun a ↦ ih fun z hz ↦ ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, h z (by simp [hz, hzx])]
  | ex x ψ ih =>
      rw [Pattern.freeVars_ex] at h; simp only [eval_ex]
      refine Set.iUnion_congr fun a ↦ ih fun z hz ↦ ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, h z (by simp [hz, hzx])]

/-- Updating a valuation at a variable `x ∉ φ.freeVars` leaves `M.eval ρ φ` unchanged. -/
theorem eval_updateVal_of_notMem_freeVars {x : V} {φ : Pattern Sym V} (hx : x ∉ φ.freeVars)
    (ρ : V → M.Carrier) (a : M.Carrier) : M.eval (updateVal ρ x a) φ = M.eval ρ φ :=
  M.eval_congr_freeVars fun _ hz ↦ updateVal_of_ne (fun hzx ↦ hx (hzx ▸ hz))

/-- Vacuous universal quantification over `x ∉ φ.freeVars` leaves evaluation unchanged. -/
theorem eval_all_of_notMem_freeVars {x : V} {φ : Pattern Sym V} (hx : x ∉ φ.freeVars)
    (ρ : V → M.Carrier) : M.eval ρ (.all x φ) = M.eval ρ φ := by
  rw [eval_all]; simp only [M.eval_updateVal_of_notMem_freeVars hx, Set.iInter_const]

/-- Vacuous existential quantification over `x ∉ φ.freeVars` leaves evaluation unchanged. -/
theorem eval_ex_of_notMem_freeVars {x : V} {φ : Pattern Sym V} (hx : x ∉ φ.freeVars)
    (ρ : V → M.Carrier) : M.eval ρ (.ex x φ) = M.eval ρ φ := by
  rw [eval_ex]; simp only [M.eval_updateVal_of_notMem_freeVars hx, Set.iUnion_const]
end Evaluation

section Definedness
variable {Sym : Type v} {V : Type u}

/-- Predicate stating that `M` interprets `defSym` as definedness (`⟦defSym⟧ · {a} = Set.univ`). -/
def InterpretsDefinedness (M : PatternInterpretation.{v, w} Sym) (defSym : Sym) : Prop :=
  ∀ a : M.Carrier, M.setApp (M.interp defSym) {a} = Set.univ

theorem interpretsDefinedness_def (M : PatternInterpretation.{v, w} Sym) (defSym : Sym) :
    M.InterpretsDefinedness defSym =
      ∀ a : M.Carrier, M.setApp (M.interp defSym) {a} = Set.univ := by rfl

@[simp, grind =] theorem interpretsDefinedness_iff {M : PatternInterpretation.{v, w} Sym}
    {defSym : Sym} : M.InterpretsDefinedness defSym ↔
      ∀ a : M.Carrier, M.setApp (M.interp defSym) {a} = Set.univ := by rfl

/-- Whenever `⟦φ⟧_ρ = ∅`, the definedness pattern `⌈φ⌉` evaluates to `∅`. -/
theorem eval_definedness_of_eq_empty (M : PatternInterpretation.{v, w} Sym) (defSym : Sym)
    {ρ : V → M.Carrier} {φ : Pattern Sym V} (hemp : M.eval ρ φ = ∅) :
    M.eval ρ (Pattern.definedness defSym φ) = ∅ := by
  rw [Pattern.definedness_def, eval_app, eval_sym, hemp, setApp_empty_right]

section WithInterpretsDefinedness
variable {M : PatternInterpretation.{v, w} Sym} {defSym : Sym}

/-- Under `M.InterpretsDefinedness defSym`, `⌈φ⌉` evaluates to `Set.univ` when `⟦φ⟧_ρ.Nonempty`. -/
theorem eval_definedness_of_nonempty (hdef : M.InterpretsDefinedness defSym) {ρ : V → M.Carrier}
    {φ : Pattern Sym V} (hne : (M.eval ρ φ).Nonempty) :
    M.eval ρ (Pattern.definedness defSym φ) = Set.univ := by
  obtain ⟨a, ha⟩ := hne
  rw [Pattern.definedness_def, eval_app, eval_sym, ← Set.univ_subset_iff, ← hdef a]
  exact M.setApp_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ha)

/-- Two-valued dichotomy for `⌈φ⌉` in a definedness interpretation (`Set.univ` vs. `∅`). -/
theorem eval_definedness_dichotomy (hdef : M.InterpretsDefinedness defSym) (ρ : V → M.Carrier)
    (φ : Pattern Sym V) :
    (M.eval ρ (Pattern.definedness defSym φ) = Set.univ ∧ (M.eval ρ φ).Nonempty) ∨
      (M.eval ρ (Pattern.definedness defSym φ) = ∅ ∧ M.eval ρ φ = ∅) := by
  rcases Set.eq_empty_or_nonempty (M.eval ρ φ) with hemp | hne
  · exact Or.inr ⟨M.eval_definedness_of_eq_empty defSym hemp, hemp⟩
  · exact Or.inl ⟨M.eval_definedness_of_nonempty hdef hne, hne⟩

/-- Under `M.InterpretsDefinedness defSym`, `⟦⌈φ⌉⟧_ρ = Set.univ` iff `⟦φ⟧_ρ` is nonempty. -/
theorem eval_definedness_eq_univ_iff (hdef : M.InterpretsDefinedness defSym) (ρ : V → M.Carrier)
    (φ : Pattern Sym V) :
    M.eval ρ (Pattern.definedness defSym φ) = Set.univ ↔ (M.eval ρ φ).Nonempty := by
  refine ⟨fun huniv ↦ ?_, M.eval_definedness_of_nonempty hdef⟩
  rcases Set.eq_empty_or_nonempty (M.eval ρ φ) with hemp | hne
  · rw [M.eval_definedness_of_eq_empty defSym hemp] at huniv
    exact False.elim ((Set.empty_ne_univ (α := M.Carrier)) huniv)
  · exact hne

/-- Under `M.InterpretsDefinedness defSym`, `⌊φ⌋` evaluates to `Set.univ` iff `⟦φ⟧_ρ = Set.univ`. -/
theorem eval_totality_eq_univ_iff (hdef : M.InterpretsDefinedness defSym) (ρ : V → M.Carrier)
    (φ : Pattern Sym V) :
    M.eval ρ (Pattern.totality defSym φ) = Set.univ ↔ M.eval ρ φ = Set.univ := by
  rw [Pattern.totality_def, eval_neg, Set.compl_univ_iff]
  refine ⟨fun h ↦ ?_, fun huniv ↦ ?_⟩
  · by_contra hne
    have hcne : (M.eval ρ (.neg φ)).Nonempty := Set.nonempty_compl.mpr hne
    have huniv := M.eval_definedness_of_nonempty hdef hcne
    rw [h] at huniv; exact (Set.empty_ne_univ (α := M.Carrier)) huniv
  · apply M.eval_definedness_of_eq_empty; rw [eval_neg, huniv, Set.compl_univ]

/-- Under `M.InterpretsDefinedness defSym`, if `⟦φ⟧_ρ ≠ Set.univ`, then `⌊φ⌋` evaluates to `∅`. -/
theorem eval_totality_of_ne_univ (hdef : M.InterpretsDefinedness defSym) {ρ : V → M.Carrier}
    {φ : Pattern Sym V} (hne : M.eval ρ φ ≠ Set.univ) :
    M.eval ρ (Pattern.totality defSym φ) = ∅ := by
  rw [Pattern.totality_def, eval_neg, Set.compl_empty_iff]
  have hcne : (M.eval ρ (.neg φ)).Nonempty := Set.nonempty_compl.mpr hne
  exact M.eval_definedness_of_nonempty hdef hcne

/-- Under `M.InterpretsDefinedness defSym`, `⟦φ =_def ψ⟧_ρ = Set.univ` iff `⟦φ⟧_ρ = ⟦ψ⟧_ρ`. -/
theorem eval_definedEq_eq_univ_iff (hdef : M.InterpretsDefinedness defSym) (ρ : V → M.Carrier)
    (φ ψ : Pattern Sym V) :
    M.eval ρ (Pattern.definedEq defSym φ ψ) = Set.univ ↔ M.eval ρ φ = M.eval ρ ψ := by
  rw [Pattern.definedEq_def, M.eval_totality_eq_univ_iff hdef, M.eval_iff_eq_univ_iff]

/-- Under `M.InterpretsDefinedness defSym`, if `⟦φ⟧_ρ ≠ ⟦ψ⟧_ρ`, then `⟦φ =_def ψ⟧_ρ = ∅`. -/
theorem eval_definedEq_of_ne (hdef : M.InterpretsDefinedness defSym) {ρ : V → M.Carrier}
    {φ ψ : Pattern Sym V} (hne : M.eval ρ φ ≠ M.eval ρ ψ) :
    M.eval ρ (Pattern.definedEq defSym φ ψ) = ∅ := by
  rw [Pattern.definedEq_def]
  exact M.eval_totality_of_ne_univ hdef (mt (M.eval_iff_eq_univ_iff ρ φ ψ).mp hne)

/-- Under `M.InterpretsDefinedness defSym`, `⟦x ∈_def φ⟧_ρ = Set.univ` iff `ρ x ∈ ⟦φ⟧_ρ`. -/
theorem eval_memPat_eq_univ_iff (hdef : M.InterpretsDefinedness defSym) (ρ : V → M.Carrier)
    (x : V) (φ : Pattern Sym V) :
    M.eval ρ (Pattern.memPat defSym x φ) = Set.univ ↔ ρ x ∈ M.eval ρ φ := by
  rw [Pattern.memPat_def, M.eval_definedness_eq_univ_iff hdef, eval_and, eval_var,
    Set.singleton_inter_nonempty]
end WithInterpretsDefinedness
end Definedness

section ValidityAndSoundness

variable {Sym : Type v} {V : Type u}

/-- Pattern `φ` is valid in interpretation `M` (`M ⊨ φ`) if `⟦φ⟧_ρ = Set.univ` for every element
valuation `ρ`. -/
def Valid (M : PatternInterpretation.{v, w} Sym) (φ : Pattern Sym V) : Prop :=
  ∀ ρ : V → M.Carrier, M.eval ρ φ = Set.univ

theorem valid_def (M : PatternInterpretation.{v, w} Sym) (φ : Pattern Sym V) :
    M.Valid φ = ∀ ρ : V → M.Carrier, M.eval ρ φ = Set.univ := by rfl

@[simp, grind =] theorem valid_iff {M : PatternInterpretation.{v, w} Sym} {φ : Pattern Sym V} :
    M.Valid φ ↔ ∀ ρ : V → M.Carrier, M.eval ρ φ = Set.univ := by rfl

section UnconditionalValid

variable (M : PatternInterpretation.{v, w} Sym)

/-- Falsum `⊥` is never valid in any pattern interpretation (by nonemptiness of `M.Carrier`). -/
theorem not_valid_bot : ¬ M.Valid (.bot : Pattern Sym V) := by
  obtain ⟨a₀⟩ := M.nonempty
  exact fun h ↦ (Set.empty_ne_univ (α := M.Carrier)) (h fun _ ↦ a₀)

/-- Reflexivity tautology `φ → φ`. -/
theorem valid_imp_refl (φ : Pattern Sym V) : M.Valid (.imp φ φ) :=
  fun ρ ↦ (M.eval_imp_eq_univ_iff ρ φ φ).mpr Set.Subset.rfl

/-- Propositional weakening axiom `φ → (ψ → φ)`. -/
theorem valid_prop_k (φ ψ : Pattern Sym V) : M.Valid (.imp φ (.imp ψ φ)) := by
  intro ρ; ext c; simp; tauto

/-- Propositional Frege distribution axiom `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
theorem valid_prop_s (φ ψ χ : Pattern Sym V) :
    M.Valid (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) := by
  intro ρ; ext c; simp; tauto

/-- Classical contraposition axiom `(¬φ → ¬ψ) → (ψ → φ)`. -/
theorem valid_contra (φ ψ : Pattern Sym V) :
    M.Valid (.imp (.imp (.neg φ) (.neg ψ)) (.imp ψ φ)) := by intro ρ; ext c; simp; tauto

/-- Principle of explosion `⊥ → φ`. -/
theorem valid_bot_elim (φ : Pattern Sym V) : M.Valid (.imp .bot φ) := by intro ρ; simp

/-- Negation elimination `¬φ → (φ → ⊥)`. -/
theorem valid_neg_imp_bot (φ : Pattern Sym V) : M.Valid (.imp (.neg φ) (.imp φ .bot)) := by
  intro ρ; ext c; simp

/-- Negation introduction `(φ → ⊥) → ¬φ`. -/
theorem valid_imp_bot_neg (φ : Pattern Sym V) : M.Valid (.imp (.imp φ .bot) (.neg φ)) := by
  intro ρ; ext c; simp

/-- Double-negation elimination `¬¬φ → φ`. -/
theorem valid_dne (φ : Pattern Sym V) : M.Valid (.imp (.neg (.neg φ)) φ) := by intro ρ; ext c; simp

/-- Law of excluded middle `φ ∨ ¬φ`. -/
theorem valid_em (φ : Pattern Sym V) : M.Valid (.or φ (.neg φ)) := by intro ρ; ext c; simp

/-- Left conjunction elimination `(φ ∧ ψ) → φ`. -/
theorem valid_and_elim_left (φ ψ : Pattern Sym V) : M.Valid (.imp (.and φ ψ) φ) := by
  intro ρ; ext c; simp; tauto

/-- Right conjunction elimination `(φ ∧ ψ) → ψ`. -/
theorem valid_and_elim_right (φ ψ : Pattern Sym V) : M.Valid (.imp (.and φ ψ) ψ) := by
  intro ρ; ext c; simp; tauto

/-- Conjunction introduction `φ → (ψ → (φ ∧ ψ))`. -/
theorem valid_and_intro (φ ψ : Pattern Sym V) : M.Valid (.imp φ (.imp ψ (.and φ ψ))) := by
  intro ρ; ext c; simp; tauto

/-- Left disjunction introduction `φ → (φ ∨ ψ)`. -/
theorem valid_or_intro_left (φ ψ : Pattern Sym V) : M.Valid (.imp φ (.or φ ψ)) := by
  intro ρ; ext c; simp; tauto

/-- Right disjunction introduction `ψ → (φ ∨ ψ)`. -/
theorem valid_or_intro_right (φ ψ : Pattern Sym V) : M.Valid (.imp ψ (.or φ ψ)) := by
  intro ρ; ext c; simp; tauto

/-- Disjunction elimination `(φ → χ) → ((ψ → χ) → ((φ ∨ ψ) → χ))`. -/
theorem valid_or_elim (φ ψ χ : Pattern Sym V) :
    M.Valid (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ))) := by
  intro ρ; ext c; simp; tauto

/-- Disjunction idempotence `(φ ∨ φ) → φ`. -/
theorem valid_or_idem (φ : Pattern Sym V) : M.Valid (.imp (.or φ φ) φ) := by intro ρ; ext c; simp

/-- Disjunction commutativity `(φ ∨ ψ) → (ψ ∨ φ)`. -/
theorem valid_or_comm (φ ψ : Pattern Sym V) : M.Valid (.imp (.or φ ψ) (.or ψ φ)) := by
  intro ρ; ext c; simp; tauto

/-- Disjunction associativity `(φ ∨ (ψ ∨ χ)) → ((φ ∨ ψ) ∨ χ)`. -/
theorem valid_or_assoc (φ ψ χ : Pattern Sym V) :
    M.Valid (.imp (.or φ (.or ψ χ)) (.or (.or φ ψ) χ)) := by intro ρ; ext c; simp; tauto

/-- Quantifier distribution axiom `(M1)`: `(∀ x, φ → ψ) → ((∀ x, φ) → (∀ x, ψ))`. -/
theorem valid_all_imp_distrib (x : V) (φ ψ : Pattern Sym V) :
    M.Valid (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ))) := by
  intro ρ; rw [eval_imp_eq_univ_iff]; intro c hc
  rw [eval_imp, Set.mem_union, Set.mem_compl_iff]
  by_cases hcφ : c ∈ M.eval ρ (.all x φ)
  · right; rw [eval_all, Set.mem_iInter] at hc hcφ ⊢
    exact fun a ↦ (hc a).resolve_left (not_not.mpr (hcφ a))
  · exact Or.inl hcφ

/-- Vacuous universal quantification axiom `(M2)`: `φ → ∀ x, φ` whenever `x ∉ φ.freeVars`. -/
theorem valid_imp_all_of_notMem_freeVars {x : V} {φ : Pattern Sym V} (hx : x ∉ φ.freeVars) :
    M.Valid (.imp φ (.all x φ)) := by
  intro ρ; rw [eval_imp_eq_univ_iff, M.eval_all_of_notMem_freeVars hx]

/-- Existential-universal duality evaluation `⟦∃ x, φ⟧_ρ = ⟦¬ ∀ x, ¬ φ⟧_ρ`. -/
theorem eval_ex_eq_neg_all_neg (ρ : V → M.Carrier) (x : V) (φ : Pattern Sym V) :
    M.eval ρ (.ex x φ) = M.eval ρ (.neg (.all x (.neg φ))) := by ext c; simp

/-- Existential duality axiom 1 (`(∃ x, φ) → ¬ ∀ x, ¬ φ`). -/
theorem valid_ex_imp_neg_all_neg (x : V) (φ : Pattern Sym V) :
    M.Valid (.imp (.ex x φ) (.neg (.all x (.neg φ)))) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_ex_eq_neg_all_neg]

/-- Existential duality axiom 2 (`(¬ ∀ x, ¬ φ) → ∃ x, φ`). -/
theorem valid_neg_all_neg_imp_ex (x : V) (φ : Pattern Sym V) :
    M.Valid (.imp (.neg (.all x (.neg φ))) (.ex x φ)) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_ex_eq_neg_all_neg]

/-- Same-variable universal instantiation `(∀ x, φ) → φ`. -/
theorem valid_all_imp (x : V) (φ : Pattern Sym V) : M.Valid (.imp (.all x φ) φ) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_all]; intro c hc
  have h := Set.mem_iInter.mp hc (ρ x); rwa [updateVal_eq_self] at h

/-- Same-variable existential introduction `φ → ∃ x, φ`. -/
theorem valid_imp_ex (x : V) (φ : Pattern Sym V) : M.Valid (.imp φ (.ex x φ)) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_ex]; intro c hc
  exact Set.mem_iUnion.mpr ⟨ρ x, by rwa [updateVal_eq_self]⟩

/-- Left bottom propagation `(⊥ · φ) → ⊥`. -/
theorem valid_prop_bot_left (φ : Pattern Sym V) : M.Valid (.imp (.app .bot φ) .bot) := by
  intro ρ; simp

/-- Right bottom propagation `(φ · ⊥) → ⊥`. -/
theorem valid_prop_bot_right (φ : Pattern Sym V) : M.Valid (.imp (.app φ .bot) .bot) := by
  intro ρ; simp

/-- Left disjunction propagation `((φ₁ ∨ φ₂) · ψ) → ((φ₁ · ψ) ∨ (φ₂ · ψ))`. -/
theorem valid_prop_or_left (φ₁ φ₂ ψ : Pattern Sym V) :
    M.Valid (.imp (.app (.or φ₁ φ₂) ψ) (.or (.app φ₁ ψ) (.app φ₂ ψ))) := by
  intro ρ
  rw [eval_imp_eq_univ_iff, eval_app, eval_or, setApp_union_left, eval_or, eval_app, eval_app]

/-- Right disjunction propagation `(φ · (ψ₁ ∨ ψ₂)) → ((φ · ψ₁) ∨ (φ · ψ₂))`. -/
theorem valid_prop_or_right (φ ψ₁ ψ₂ : Pattern Sym V) :
    M.Valid (.imp (.app φ (.or ψ₁ ψ₂)) (.or (.app φ ψ₁) (.app φ ψ₂))) := by
  intro ρ
  rw [eval_imp_eq_univ_iff, eval_app, eval_or, setApp_union_right, eval_or, eval_app, eval_app]

/-- Left existential propagation `((∃ x, φ) · ψ) → ∃ x, (φ · ψ)` whenever `x ∉ ψ.freeVars`. -/
theorem valid_prop_ex_left {x : V} (φ : Pattern Sym V) {ψ : Pattern Sym V} (hx : x ∉ ψ.freeVars) :
    M.Valid (.imp (.app (.ex x φ) ψ) (.ex x (.app φ ψ))) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_app, eval_ex, setApp_iUnion_left, eval_ex]
  refine Set.iUnion_mono fun a ↦ ?_
  rw [eval_app, M.eval_updateVal_of_notMem_freeVars hx ρ a]

/-- Right existential propagation `(ψ · (∃ x, φ)) → ∃ x, (ψ · φ)` whenever `x ∉ ψ.freeVars`. -/
theorem valid_prop_ex_right {x : V} {ψ : Pattern Sym V} (φ : Pattern Sym V) (hx : x ∉ ψ.freeVars) :
    M.Valid (.imp (.app ψ (.ex x φ)) (.ex x (.app ψ φ))) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_app, eval_ex, setApp_iUnion_right, eval_ex]
  refine Set.iUnion_mono fun a ↦ ?_
  rw [eval_app, M.eval_updateVal_of_notMem_freeVars hx ρ a]

/-- Strictness of definedness on falsum: `⌈⊥⌉ → ⊥`. -/
theorem valid_definedness_bot_imp_bot (defSym : Sym) :
    M.Valid (.imp (Pattern.definedness defSym (.bot : Pattern Sym V)) .bot) := by
  intro ρ; rw [eval_imp_eq_univ_iff, M.eval_definedness_of_eq_empty defSym (eval_bot M ρ), eval_bot]

/-- Element-variable singleton axiom `¬ (⌈x ∧ φ⌉ ∧ ⌈x ∧ ¬ φ⌉)`. -/
theorem valid_singleton_var (defSym : Sym) (x : V) (φ : Pattern Sym V) :
    M.Valid (.neg (.and (Pattern.definedness defSym (.and (.var x) φ))
      (Pattern.definedness defSym (.and (.var x) (.neg φ))))) := by
  intro ρ; rw [eval_neg, eval_and, Set.compl_univ_iff]
  by_cases hx : ρ x ∈ M.eval ρ φ
  · have h₂ : M.eval ρ (.and (.var x) (.neg φ)) = ∅ := by
      ext c; simp only [eval_and, eval_var, eval_neg, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact not_not.mpr hx
    rw [M.eval_definedness_of_eq_empty defSym h₂, Set.inter_empty]
  · have h₁ : M.eval ρ (.and (.var x) φ) = ∅ := by
      ext c; simp only [eval_and, eval_var, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact hx
    rw [M.eval_definedness_of_eq_empty defSym h₁, Set.empty_inter]

end UnconditionalValid

section DefinednessAndRulesValid

variable {M : PatternInterpretation.{v, w} Sym}

/-- Variable witness / singleton existence axiom `(M3)`: `∃ x, (x =_def y)`. -/
theorem valid_ex_definedEq_var {defSym : Sym} (hdef : M.InterpretsDefinedness defSym) (x y : V) :
    M.Valid (.ex x (Pattern.definedEq defSym (.var x) (.var y))) := by
  intro ρ; rw [eval_ex, Set.eq_univ_iff_forall]; intro c; rw [Set.mem_iUnion]
  by_cases hxy : x = y
  · subst hxy; obtain ⟨a₀⟩ := M.nonempty; refine ⟨a₀, ?_⟩
    rw [(M.eval_definedEq_eq_univ_iff hdef _ _ _).mpr rfl]; trivial
  · refine ⟨ρ y, ?_⟩
    have heq :
        M.eval (updateVal ρ x (ρ y)) (Pattern.definedEq defSym (.var x) (.var y)) = Set.univ := by
      rw [M.eval_definedEq_eq_univ_iff hdef, eval_var, eval_var, updateVal_self,
        updateVal_of_ne (Ne.symm hxy)]
    rw [heq]; trivial

/-- Left definedness propagation `(⌈φ⌉ · ψ) → ⌈φ⌉` in any definedness interpretation. -/
theorem valid_prop_definedness_left {defSym : Sym} (hdef : M.InterpretsDefinedness defSym)
    (φ ψ : Pattern Sym V) :
    M.Valid (.imp (.app (Pattern.definedness defSym φ) ψ) (Pattern.definedness defSym φ)) := by
  intro ρ; rw [eval_imp_eq_univ_iff]
  rcases M.eval_definedness_dichotomy hdef ρ φ with ⟨huniv, _⟩ | ⟨hemp, _⟩
  · rw [huniv]; exact Set.subset_univ _
  · rw [eval_app, hemp, setApp_empty_left]

/-- Right definedness propagation `(ψ · ⌈φ⌉) → ⌈φ⌉` in any definedness interpretation. -/
theorem valid_prop_definedness_right {defSym : Sym} (hdef : M.InterpretsDefinedness defSym)
    (φ ψ : Pattern Sym V) :
    M.Valid (.imp (.app ψ (Pattern.definedness defSym φ)) (Pattern.definedness defSym φ)) := by
  intro ρ; rw [eval_imp_eq_univ_iff]
  rcases M.eval_definedness_dichotomy hdef ρ φ with ⟨huniv, _⟩ | ⟨hemp, _⟩
  · rw [huniv]; exact Set.subset_univ _
  · rw [eval_app, hemp, setApp_empty_right]

/-- Variable definedness axiom `⌈x⌉` in any definedness interpretation. -/
theorem valid_definedness_var {defSym : Sym} (hdef : M.InterpretsDefinedness defSym) (x : V) :
    M.Valid (Pattern.definedness defSym (.var x)) :=
  fun _ ↦ M.eval_definedness_of_nonempty hdef (by simp)

/-- Definedness introduction `φ → ⌈φ⌉` in any definedness interpretation. -/
theorem valid_imp_definedness {defSym : Sym} (hdef : M.InterpretsDefinedness defSym)
    (φ : Pattern Sym V) : M.Valid (.imp φ (Pattern.definedness defSym φ)) := by
  intro ρ; rw [eval_imp_eq_univ_iff]; intro c hc
  rw [M.eval_definedness_of_nonempty hdef ⟨c, hc⟩]; trivial

/-- Preservation of `Valid` under modus ponens (`mp`). -/
theorem Valid.mp {φ ψ : Pattern Sym V} (himp : M.Valid (.imp φ ψ)) (hφ : M.Valid φ) :
    M.Valid ψ := by
  intro ρ; rw [← Set.univ_subset_iff, ← hφ ρ]
  exact (M.eval_imp_eq_univ_iff ρ φ ψ).mp (himp ρ)

/-- Preservation of `Valid` under hypothetical syllogism (`syllogism`). -/
theorem Valid.syllogism {φ ψ χ : Pattern Sym V} (h₁ : M.Valid (.imp φ ψ))
    (h₂ : M.Valid (.imp ψ χ)) : M.Valid (.imp φ χ) := by
  intro ρ; rw [eval_imp_eq_univ_iff]
  exact ((M.eval_imp_eq_univ_iff ρ φ ψ).mp (h₁ ρ)).trans
    ((M.eval_imp_eq_univ_iff ρ ψ χ).mp (h₂ ρ))

/-- Preservation of `Valid` under exportation: from `(φ ∧ ψ) → χ` infer `φ → (ψ → χ)`. -/
theorem Valid.exportation {φ ψ χ : Pattern Sym V} (h : M.Valid (.imp (.and φ ψ) χ)) :
    M.Valid (.imp φ (.imp ψ χ)) := by
  intro ρ; have hsub := (M.eval_imp_eq_univ_iff ρ (.and φ ψ) χ).mp (h ρ)
  rw [eval_and] at hsub; rw [eval_imp_eq_univ_iff]; intro c hcφ
  rw [eval_imp, Set.mem_union, Set.mem_compl_iff]
  by_cases hcψ : c ∈ M.eval ρ ψ
  · exact Or.inr (hsub ⟨hcφ, hcψ⟩)
  · exact Or.inl hcψ

/-- Preservation of `Valid` under importation: from `φ → (ψ → χ)` infer `(φ ∧ ψ) → χ`. -/
theorem Valid.importation {φ ψ χ : Pattern Sym V} (h : M.Valid (.imp φ (.imp ψ χ))) :
    M.Valid (.imp (.and φ ψ) χ) := by
  intro ρ; have hsub := (M.eval_imp_eq_univ_iff ρ φ (.imp ψ χ)).mp (h ρ)
  rw [eval_imp_eq_univ_iff, eval_and]
  exact fun _ ⟨hcφ, hcψ⟩ ↦ (hsub hcφ).resolve_left (not_not.mpr hcψ)

/-- Preservation of `Valid` under disjunctive expansion: from `φ → ψ` infer `(χ ∨ φ) → (χ ∨ ψ)`. -/
theorem Valid.expansion {φ ψ : Pattern Sym V} (χ : Pattern Sym V) (h : M.Valid (.imp φ ψ)) :
    M.Valid (.imp (.or χ φ) (.or χ ψ)) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_or, eval_or]
  exact Set.union_subset_union_right _ ((M.eval_imp_eq_univ_iff ρ φ ψ).mp (h ρ))

/-- Preservation of `Valid` under universal generalization (`gen`). -/
theorem Valid.gen {φ : Pattern Sym V} (x : V) (h : M.Valid φ) : M.Valid (.all x φ) := by
  intro ρ; rw [eval_all]; exact Set.iInter_eq_univ.mpr fun a ↦ h (updateVal ρ x a)

/-- Preservation of `Valid` under existential elimination when `x ∉ ψ.freeVars`. -/
theorem Valid.ex_elim {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ ψ.freeVars)
    (h : M.Valid (.imp φ ψ)) : M.Valid (.imp (.ex x φ) ψ) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_ex]; refine Set.iUnion_subset fun a ↦ ?_
  rw [← M.eval_updateVal_of_notMem_freeVars hx ρ a]
  exact (M.eval_imp_eq_univ_iff (updateVal ρ x a) φ ψ).mp (h (updateVal ρ x a))

/-- Preservation of `Valid` under left application framing (`framing-left`). -/
theorem Valid.framing_left {φ₁ φ₂ : Pattern Sym V} (ψ : Pattern Sym V)
    (h : M.Valid (.imp φ₁ φ₂)) : M.Valid (.imp (.app φ₁ ψ) (.app φ₂ ψ)) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_app, eval_app]
  exact M.setApp_mono ((M.eval_imp_eq_univ_iff ρ φ₁ φ₂).mp (h ρ)) Set.Subset.rfl

/-- Preservation of `Valid` under right application framing (`framing-right`). -/
theorem Valid.framing_right (φ : Pattern Sym V) {ψ₁ ψ₂ : Pattern Sym V}
    (h : M.Valid (.imp ψ₁ ψ₂)) : M.Valid (.imp (.app φ ψ₁) (.app φ ψ₂)) := by
  intro ρ; rw [eval_imp_eq_univ_iff, eval_app, eval_app]
  exact M.setApp_mono Set.Subset.rfl ((M.eval_imp_eq_univ_iff ρ ψ₁ ψ₂).mp (h ρ))

end DefinednessAndRulesValid

end ValidityAndSoundness

end PatternInterpretation

section ConsequenceAndWitnesses

variable {Sym : Type v} {V : Type u}

/-- Global semantic consequence `Γ ⊨ φ` in carrier universe `w`. -/
def GlobalConsequence (Γ : Set (Pattern Sym V)) (φ : Pattern Sym V) : Prop :=
  ∀ (M : PatternInterpretation.{v, w} Sym), (∀ γ ∈ Γ, M.Valid γ) → M.Valid φ

theorem globalConsequence_def (Γ : Set (Pattern Sym V)) (φ : Pattern Sym V) :
    GlobalConsequence.{u, v, w} Γ φ =
      ∀ (M : PatternInterpretation.{v, w} Sym), (∀ γ ∈ Γ, M.Valid γ) → M.Valid φ := by rfl

/-- Global semantic consequence `Γ ⊨_def φ` over definedness interpretations of `defSym`. -/
def GlobalDefConsequence (defSym : Sym) (Γ : Set (Pattern Sym V)) (φ : Pattern Sym V) : Prop :=
  ∀ (M : PatternInterpretation.{v, w} Sym),
    M.InterpretsDefinedness defSym → (∀ γ ∈ Γ, M.Valid γ) → M.Valid φ

theorem globalDefConsequence_def (defSym : Sym) (Γ : Set (Pattern Sym V)) (φ : Pattern Sym V) :
    GlobalDefConsequence.{u, v, w} defSym Γ φ =
      ∀ (M : PatternInterpretation.{v, w} Sym),
        M.InterpretsDefinedness defSym → (∀ γ ∈ Γ, M.Valid γ) → M.Valid φ := by rfl

/-- Every global consequence is in particular a global definedness consequence. -/
theorem GlobalConsequence.to_globalDefConsequence {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V}
    (defSym : Sym) (h : GlobalConsequence.{u, v, w} Γ φ) :
    GlobalDefConsequence.{u, v, w} defSym Γ φ := fun M _ hΓ ↦ h M hΓ

/-- Trivial two-element definedness interpretation on `Bool` (`app _ _ = Set.univ`). -/
@[instance_reducible, expose]
def trivialDefinednessInterpretation (Sym : Type v) : PatternInterpretation.{v, 0} Sym where
  Carrier := Bool
  nonempty := ⟨false⟩
  app _ _ := Set.univ
  interp _ := Set.univ

/-- `trivialDefinednessInterpretation Sym` interprets every symbol as a definedness symbol. -/
theorem interpretsDefinedness_trivialDefinednessInterpretation (Sym : Type v) (defSym : Sym) :
    (trivialDefinednessInterpretation Sym).InterpretsDefinedness defSym := by
  intro a; rw [← Set.univ_subset_iff]
  have hsub := (trivialDefinednessInterpretation Sym).setApp_mono
    (Set.subset_univ ({false} : Set Bool)) (Set.Subset.refl {a})
  rwa [PatternInterpretation.setApp_singleton_singleton] at hsub

/-- Non-degenerate two-element definedness interpretation on `Bool`: `false` acts as definedness
(`false · b = Set.univ`), while `true` acts by Boolean swap (`true · false = {true}`,
`true · true = {false}`). -/
@[instance_reducible, expose]
noncomputable def boolSwapInterpretation (defSym : Sym) (s : Sym → Set Bool) :
    PatternInterpretation.{v, 0} Sym where
  Carrier := Bool
  nonempty := ⟨false⟩
  app b₁ b₂ :=
    match b₁, b₂ with | false, _ => Set.univ | true, false => {true} | true, true => {false}
  interp σ := @ite _ (σ = defSym) (Classical.propDecidable _) {false} (s σ)

@[simp, grind =] theorem boolSwapInterpretation_interp_self (defSym : Sym) (s : Sym → Set Bool) :
    (boolSwapInterpretation defSym s).interp defSym = {false} := by simp [boolSwapInterpretation]

@[simp, grind =] theorem boolSwapInterpretation_interp_of_ne {defSym σ : Sym} (h : σ ≠ defSym)
    (s : Sym → Set Bool) : (boolSwapInterpretation defSym s).interp σ = s σ := by
  simp [boolSwapInterpretation, h]

@[simp, grind =] theorem boolSwapInterpretation_app_false (defSym : Sym) (s : Sym → Set Bool)
    (b : Bool) : (boolSwapInterpretation defSym s).app false b = Set.univ := by rfl

@[simp, grind =] theorem boolSwapInterpretation_app_true_false (defSym : Sym) (s : Sym → Set Bool) :
    (boolSwapInterpretation defSym s).app true false = {true} := by rfl

@[simp, grind =] theorem boolSwapInterpretation_app_true_true (defSym : Sym) (s : Sym → Set Bool) :
    (boolSwapInterpretation defSym s).app true true = {false} := by rfl

/-- `boolSwapInterpretation defSym s` genuinely interprets `defSym` as a definedness symbol. -/
theorem interpretsDefinedness_boolSwapInterpretation (defSym : Sym) (s : Sym → Set Bool) :
    (boolSwapInterpretation defSym s).InterpretsDefinedness defSym := by
  intro a
  rw [boolSwapInterpretation_interp_self, PatternInterpretation.setApp_singleton_singleton,
    boolSwapInterpretation_app_false]

/-- Non-degeneracy of application in `boolSwapInterpretation`: `true · false ≠ true · true`. -/
theorem boolSwapInterpretation_app_true_ne (defSym : Sym) (s : Sym → Set Bool) :
    (boolSwapInterpretation defSym s).app true false ≠
      (boolSwapInterpretation defSym s).app true true := by
  rw [boolSwapInterpretation_app_true_false, boolSwapInterpretation_app_true_true]
  intro h; have ht : true ∈ ({false} : Set Bool) := h ▸ Set.mem_singleton true; simp at ht

/-- Consistency of global definedness consequence across all carrier universes: `∅ ⊭_def ⊥`. -/
theorem not_globalDefConsequence_empty_bot (defSym : Sym) :
    ¬ GlobalDefConsequence.{u, v, w} defSym (∅ : Set (Pattern Sym V)) .bot := by
  intro h
  let M : PatternInterpretation.{v, w} Sym :=
    ⟨ULift.{w} Bool, ⟨⟨false⟩⟩, fun _ _ ↦ Set.univ, fun _ ↦ Set.univ⟩
  have hdef : M.InterpretsDefinedness defSym := by
    intro a; rw [← Set.univ_subset_iff]
    have hsub := M.setApp_mono (Set.subset_univ ({⟨false⟩} : Set M.Carrier)) (Set.Subset.refl {a})
    rwa [PatternInterpretation.setApp_singleton_singleton] at hsub
  exact M.not_valid_bot (h M hdef fun _ hmem ↦ False.elim hmem)

end ConsequenceAndWitnesses

end MatchingLogic
