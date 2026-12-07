module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Rosko, "On the Golden Ratio and
   Stable Self-Application", arXiv:2510.08934 (v3), https://arxiv.org/abs/2510.08934v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Primrec.Arithmetic
public import PaperLib.Logic.ProofTheory.SequentCalculus.Defs
public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2510_08934.CarrylessPairing

/-!
# Local Syntactic Proof Checker and Primitive Recursiveness

Formalization of Section 3 (`content.tex:206–290`: line codes, axiom heads `K` and `S`,
Modus Ponens alignment, and bounded witness `W(φ, D)`) and Section 4.1 (`content.tex:296–308`)
of Milan Rosko, *On the Golden Ratio and Stable Self-Application* (`arXiv:2510.08934v3`).

Formula codes are encoded on `ℕ` via `carrylessPair` over the canonical formula carrier
`PropForm ℕ` (`PaperLib.Logic.ProofTheory.SequentCalculus.Defs`), restricted to its
implicational fragment `IsImplicational`.

## Main declarations

- `Papers.arxiv_2510_08934.IsImplicational`: implicational fragment of `PropForm α`.
- `Papers.arxiv_2510_08934.encodePropForm`, `Papers.arxiv_2510_08934.decodePropForm?`,
  `Papers.arxiv_2510_08934.IsImplFormCode`, `Papers.arxiv_2510_08934.parseImpCode`:
  carryless Gödel coding and implication parsing on `PropForm ℕ`.
- `Papers.arxiv_2510_08934.axiomTag`, `Papers.arxiv_2510_08934.mpTag`,
  `Papers.arxiv_2510_08934.encodeLineCode`, `Papers.arxiv_2510_08934.lineTag`,
  `Papers.arxiv_2510_08934.lineFormula`: carryless proof-line encoding `ℓ = π_CL(t, φ)`.
- `Papers.arxiv_2510_08934.kSchema`, `Papers.arxiv_2510_08934.sSchema`,
  `Papers.arxiv_2510_08934.substSchema`, `Papers.arxiv_2510_08934.isKHeadCode`,
  `Papers.arxiv_2510_08934.isSHeadCode`, `Papers.arxiv_2510_08934.isAxiomHeadCode`:
  implicational Hilbert axiom-head patterns and syntactic matching under uniform substitution.
- `Papers.arxiv_2510_08934.IsMPAligned`, `Papers.arxiv_2510_08934.IsAcceptedLine`,
  `Papers.arxiv_2510_08934.IsBoundedWitness`: Modus Ponens alignment and bounded witness
  predicate `W(φ, D)`.
- `Papers.arxiv_2510_08934.primrecPred_isImplFormCode`,
  `Papers.arxiv_2510_08934.primrecPred_isAxiomHeadCode`,
  `Papers.arxiv_2510_08934.primrecRel_isMPAligned`,
  `Papers.arxiv_2510_08934.primrecRel_isBoundedWitness`: primitive recursiveness of pair
  decoding, axiom-head recognition, MP alignment, and bounded witness verification.

## Source correspondence

- `content.tex`: Definition `Line code`.
- `content.tex`: Definition `Axiom schema pattern`.
- `content.tex`: Definition `MP alignment`.
- `content.tex`: Definition `Bounded witness`.
- `content.tex`: Proposition on primitive recursiveness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_08934

/-! ### Implicational Formulas and Carryless Gödel Coding -/

/-- Implicational fragment predicate on `PropForm α`: true iff `φ` contains no `PropForm.bot`. -/
@[nolint defsWithUnderscore]
def IsImplicational {α : Type*} : PropForm α → Prop
  | .var _ => True
  | .bot => False
  | .imp φ ψ => IsImplicational φ ∧ IsImplicational ψ

/-- Computable Boolean recognizer for the implicational fragment of `PropForm α`. -/
@[nolint defsWithUnderscore]
def isImplicationalBool {α : Type*} : PropForm α → Bool
  | .var _ => true
  | .bot => false
  | .imp φ ψ => isImplicationalBool φ && isImplicationalBool ψ

/-- Characterization of `isImplicationalBool φ = true` via `IsImplicational φ`. -/
theorem isImplicationalBool_eq_true {α : Type*} (φ : PropForm α) :
    isImplicationalBool φ = true ↔ IsImplicational φ := by
  induction φ with
  | var _ => simp [isImplicationalBool, IsImplicational]
  | bot => simp [isImplicationalBool, IsImplicational]
  | imp φ ψ ih1 ih2 => simp [isImplicationalBool, IsImplicational, ih1, ih2]

/-- Decidability of `IsImplicational`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsImplicational {α : Type*} :
    DecidablePred (@IsImplicational α) := fun φ ↦
  decidable_of_iff (isImplicationalBool φ = true) (isImplicationalBool_eq_true φ)

/-- `IsImplicational` on an atomic variable. -/
@[simp]
theorem isImplicational_var {α : Type*} (a : α) : IsImplicational (PropForm.var a) := by
  trivial

/-- `IsImplicational` fails on falsum `PropForm.bot`. -/
@[simp]
theorem not_isImplicational_bot {α : Type*} : ¬ IsImplicational (PropForm.bot : PropForm α) := by
  exact id

/-- `IsImplicational` on an implication `φ.imp ψ`. -/
@[simp]
theorem isImplicational_imp {α : Type*} (φ ψ : PropForm α) :
    IsImplicational (φ.imp ψ) ↔ IsImplicational φ ∧ IsImplicational ψ := by
  rfl

/-- Carryless Gödel encoding `PropForm ℕ → ℕ`: `var n ↦ π_CL(0, n)`,
`imp φ ψ ↦ π_CL(1, π_CL(⌈φ⌉, ⌈ψ⌉))`, `bot ↦ π_CL(2, 0)`. -/
@[nolint defsWithUnderscore]
def encodePropForm : PropForm ℕ → ℕ
  | .var n => carrylessPair 0 n
  | .bot => carrylessPair 2 0
  | .imp φ ψ => carrylessPair 1 (carrylessPair (encodePropForm φ) (encodePropForm ψ))

/-- `encodePropForm` on `PropForm.var`. -/
@[simp]
theorem encodePropForm_var (n : ℕ) : encodePropForm (.var n) = carrylessPair 0 n := by rfl

/-- `encodePropForm` on `PropForm.bot`. -/
@[simp]
theorem encodePropForm_bot : encodePropForm .bot = carrylessPair 2 0 := by rfl

/-- `encodePropForm` on `PropForm.imp`. -/
@[simp]
theorem encodePropForm_imp (φ ψ : PropForm ℕ) :
    encodePropForm (φ.imp ψ) =
      carrylessPair 1 (carrylessPair (encodePropForm φ) (encodePropForm ψ)) := by
  rfl

/-- Explicit inverse decoder `decodePropForm? : ℕ → Option (PropForm ℕ)` using well-founded
subcode descent on `c`. -/
@[nolint defsWithUnderscore]
def decodePropForm? (c : ℕ) : Option (PropForm ℕ) :=
  if evenBits c = 0 then some (.var (oddBits c))
  else if evenBits c = 1 then
    (decodePropForm? (evenBits (oddBits c))).bind fun φ ↦
      (decodePropForm? (oddBits (oddBits c))).map fun ψ ↦ .imp φ ψ
  else if evenBits c = 2 ∧ oddBits c = 0 then some .bot
  else none
termination_by c
decreasing_by
  · exact (subcodes_lt_of_evenBits_eq_one (by assumption)).1
  · exact (subcodes_lt_of_evenBits_eq_one (by assumption)).2

/-- Decoding `encodePropForm φ` recovers `some φ`. -/
@[simp]
theorem decodePropForm?_encodePropForm (φ : PropForm ℕ) :
    decodePropForm? (encodePropForm φ) = some φ := by
  induction φ with
  | var n =>
    rw [encodePropForm_var, decodePropForm?]
    simp
  | bot =>
    rw [encodePropForm_bot, decodePropForm?]
    simp
  | imp φ ψ ih1 ih2 =>
    rw [encodePropForm_imp, decodePropForm?]
    simp [ih1, ih2]

/-- `encodePropForm` is injective. -/
theorem encodePropForm_injective : Function.Injective encodePropForm := by
  intro φ ψ h
  have hd := congrArg decodePropForm? h
  simpa using hd

/-- Equality of encoded formulas reduces to formula equality. -/
@[simp]
theorem encodePropForm_inj {φ ψ : PropForm ℕ} :
    encodePropForm φ = encodePropForm ψ ↔ φ = ψ :=
  encodePropForm_injective.eq_iff

/-- Re-encoding a successfully decoded formula recovers the original code `c`. -/
theorem encodePropForm_of_decodePropForm?_eq_some {c : ℕ} {φ : PropForm ℕ}
    (h : decodePropForm? c = some φ) : encodePropForm φ = c := by
  induction c using Nat.strongRecOn generalizing φ with
  | ind c ih =>
    rw [decodePropForm?] at h
    split_ifs at h with h0 h1 h2
    · injection h with hφ
      subst hφ
      rw [encodePropForm_var, ← h0, carrylessPair_evenBits_oddBits]
    · have hlt := subcodes_lt_of_evenBits_eq_one h1
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨φ₁, hdec1, φ₂, hdec2, rfl⟩
      have he1 := ih _ hlt.1 hdec1
      have he2 := ih _ hlt.2 hdec2
      rw [encodePropForm_imp, he1, he2, carrylessPair_evenBits_oddBits, ← h1,
        carrylessPair_evenBits_oddBits]
    · injection h with hφ
      subst hφ
      rw [encodePropForm_bot, ← h2.1, ← h2.2, carrylessPair_evenBits_oddBits]

/-- Computable Boolean checker deciding whether `c : ℕ` encodes an implicational formula. -/
@[nolint defsWithUnderscore]
def isImplFormCodeBool (c : ℕ) : Bool :=
  if evenBits c = 0 then true
  else if evenBits c = 1 then
    isImplFormCodeBool (evenBits (oddBits c)) && isImplFormCodeBool (oddBits (oddBits c))
  else false
termination_by c
decreasing_by
  · exact (subcodes_lt_of_evenBits_eq_one (by assumption)).1
  · exact (subcodes_lt_of_evenBits_eq_one (by assumption)).2

/-- Predicate recognizing codes of formulas in the implicational fragment. -/
@[nolint defsWithUnderscore]
def IsImplFormCode (c : ℕ) : Prop :=
  isImplFormCodeBool c = true

/-- Definitional unfolding of `IsImplFormCode`. -/
theorem isImplFormCode_def (c : ℕ) :
    IsImplFormCode c = (isImplFormCodeBool c = true) := by
  rfl

/-- Decidability of `IsImplFormCode`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsImplFormCode : DecidablePred IsImplFormCode :=
  fun c ↦ decidable_of_iff (isImplFormCodeBool c = true) (by rw [isImplFormCode_def])

/-- Characterization of `IsImplFormCode`: `c` is an implicational formula code iff it decodes to
an implicational `PropForm ℕ`. -/
theorem isImplFormCode_iff_exists (c : ℕ) :
    IsImplFormCode c ↔ ∃ φ : PropForm ℕ, IsImplicational φ ∧ encodePropForm φ = c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [IsImplFormCode, isImplFormCodeBool]
    split_ifs with h0 h1
    · constructor
      · intro _
        refine ⟨.var (oddBits c), isImplicational_var _, ?_⟩
        rw [encodePropForm_var, ← h0, carrylessPair_evenBits_oddBits]
      · intro _; rfl
    · have hlt := subcodes_lt_of_evenBits_eq_one h1
      rw [Bool.and_eq_true]
      have ih1 := ih _ hlt.1
      have ih2 := ih _ hlt.2
      change (IsImplFormCode (evenBits (oddBits c)) ∧ IsImplFormCode (oddBits (oddBits c))) ↔ _
      rw [ih1, ih2]
      constructor
      · rintro ⟨⟨φ₁, hφ₁, he1⟩, ⟨φ₂, hφ₂, he2⟩⟩
        refine ⟨φ₁.imp φ₂, ⟨hφ₁, hφ₂⟩, ?_⟩
        rw [encodePropForm_imp, he1, he2, carrylessPair_evenBits_oddBits, ← h1,
          carrylessPair_evenBits_oddBits]
      · rintro ⟨φ, hφ, he⟩
        cases φ with
        | var n =>
          rw [encodePropForm_var] at he
          have hev : evenBits c = 0 := by rw [← he, evenBits_carrylessPair]
          omega
        | bot => exact False.elim hφ
        | imp φ₁ φ₂ =>
          rw [encodePropForm_imp] at he
          have hodd : oddBits c = carrylessPair (encodePropForm φ₁) (encodePropForm φ₂) := by
            rw [← he, oddBits_carrylessPair]
          refine ⟨⟨φ₁, hφ.1, ?_⟩, ⟨φ₂, hφ.2, ?_⟩⟩
          · rw [hodd, evenBits_carrylessPair]
          · rw [hodd, oddBits_carrylessPair]
    · simp only [false_iff, not_exists, not_and]
      intro φ hφ he
      cases φ with
      | var n =>
        rw [encodePropForm_var] at he
        have : evenBits c = 0 := by rw [← he, evenBits_carrylessPair]
        exact h0 this
      | bot => exact hφ
      | imp φ₁ φ₂ =>
        rw [encodePropForm_imp] at he
        have : evenBits c = 1 := by rw [← he, evenBits_carrylessPair]
        exact h1 this

/-- An encoded formula `encodePropForm φ` satisfies `IsImplFormCode` iff `φ` is implicational. -/
@[simp]
theorem isImplFormCode_encodePropForm {φ : PropForm ℕ} :
    IsImplFormCode (encodePropForm φ) ↔ IsImplicational φ := by
  rw [isImplFormCode_iff_exists]
  constructor
  · rintro ⟨ψ, hψ, he⟩
    have := encodePropForm_injective he
    subst this
    exact hψ
  · intro hφ
    exact ⟨φ, hφ, rfl⟩

/-- `parseImpCode c` parses the outer implication structure of a code `c`, returning
`some (A, B)` when `evenBits c = 1` and `none` otherwise. -/
@[nolint defsWithUnderscore]
def parseImpCode (c : ℕ) : Option (ℕ × ℕ) :=
  if evenBits c = 1 then some (evenBits (oddBits c), oddBits (oddBits c)) else none

/-- `parseImpCode` is definitionally `if evenBits c = 1 then some ... else none`. -/
theorem parseImpCode_def (c : ℕ) :
    parseImpCode c =
      if evenBits c = 1 then some (evenBits (oddBits c), oddBits (oddBits c)) else none := by
  rfl

/-- `parseImpCode` on an encoded implication code `carrylessPair 1 (carrylessPair a b)`. -/
@[simp]
theorem parseImpCode_carrylessPair (a b : ℕ) :
    parseImpCode (carrylessPair 1 (carrylessPair a b)) = some (a, b) := by
  simp [parseImpCode_def]

/-- `parseImpCode` on a variable code `carrylessPair 0 n` returns `none`. -/
@[simp]
theorem parseImpCode_carrylessPair_zero (n : ℕ) :
    parseImpCode (carrylessPair 0 n) = none := by
  simp [parseImpCode_def]

/-- `parseImpCode` on an encoded implication `φ.imp ψ`. -/
theorem parseImpCode_encodePropForm_imp (φ ψ : PropForm ℕ) :
    parseImpCode (encodePropForm (φ.imp ψ)) = some (encodePropForm φ, encodePropForm ψ) := by
  simp

/-- `parseImpCode` on an encoded atomic variable returns `none`. -/
theorem parseImpCode_encodePropForm_var (n : ℕ) :
    parseImpCode (encodePropForm (.var n)) = none := by
  simp

/-- Characterization of `parseImpCode c = some (a, b)`. -/
theorem parseImpCode_eq_some_iff {c a b : ℕ} :
    parseImpCode c = some (a, b) ↔ c = carrylessPair 1 (carrylessPair a b) := by
  rw [parseImpCode_def]
  split_ifs with h
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      rw [carrylessPair_evenBits_oddBits, ← h, carrylessPair_evenBits_oddBits]
    · rintro rfl
      simp
  · simp only [false_iff]
    intro heq
    apply h
    rw [heq, evenBits_carrylessPair]

/-- Components of a valid implicational code under `parseImpCode` are themselves valid
implicational formula codes. -/
theorem isImplFormCode_of_parseImpCode_eq_some {c a b : ℕ} (hc : IsImplFormCode c)
    (hp : parseImpCode c = some (a, b)) : IsImplFormCode a ∧ IsImplFormCode b := by
  rcases (isImplFormCode_iff_exists c).mp hc with ⟨φ, hφ, he⟩
  rw [parseImpCode_eq_some_iff] at hp
  cases φ with
  | var n =>
    rw [encodePropForm_var] at he
    have : evenBits c = 0 := by rw [← he, evenBits_carrylessPair]
    have : evenBits c = 1 := by rw [hp, evenBits_carrylessPair]
    omega
  | bot => exact False.elim hφ
  | imp φ₁ φ₂ =>
    rw [encodePropForm_imp] at he
    have heq : carrylessPair (encodePropForm φ₁) (encodePropForm φ₂) = carrylessPair a b := by
      have := congrArg oddBits (he.trans hp)
      simpa using this
    obtain ⟨ha, hb⟩ := carrylessPair_inj.mp heq
    rw [← ha, ← hb]
    exact ⟨isImplFormCode_encodePropForm.mpr hφ.1, isImplFormCode_encodePropForm.mpr hφ.2⟩

/-! ### Line Codes, Axiom Heads (K, S), MP Alignment, and Bounded Witnesses -/

/-- Canonical tag `0` marking an axiom-instance proof line. -/
@[nolint defsWithUnderscore]
def axiomTag : ℕ := 0

/-- Definitional unfolding of `axiomTag`. -/
theorem axiomTag_def : axiomTag = 0 := by rfl

/-- Tag `mpTag p q = π_CL(1, π_CL(p, q))` marking a Modus Ponens step citing earlier lines `p`
and `q`. -/
@[nolint defsWithUnderscore]
def mpTag (p q : ℕ) : ℕ := carrylessPair 1 (carrylessPair p q)

/-- Definitional unfolding of `mpTag`. -/
theorem mpTag_def (p q : ℕ) : mpTag p q = carrylessPair 1 (carrylessPair p q) := by rfl

/-- Line code `ℓ = π_CL(t, φ)` pairing a tag `t` with a formula code `φ`. -/
@[nolint defsWithUnderscore]
def encodeLineCode (t φ : ℕ) : ℕ := carrylessPair t φ

/-- Definitional unfolding of `encodeLineCode`. -/
theorem encodeLineCode_def (t φ : ℕ) : encodeLineCode t φ = carrylessPair t φ := by rfl

/-- Extracting the tag `even(ℓ)` from a line code `ℓ`. -/
@[nolint defsWithUnderscore]
def lineTag (l : ℕ) : ℕ := evenBits l

/-- Definitional unfolding of `lineTag`. -/
theorem lineTag_def (l : ℕ) : lineTag l = evenBits l := by rfl

/-- Extracting the formula code `odd(ℓ)` from a line code `ℓ`. -/
@[nolint defsWithUnderscore]
def lineFormula (l : ℕ) : ℕ := oddBits l

/-- Definitional unfolding of `lineFormula`. -/
theorem lineFormula_def (l : ℕ) : lineFormula l = oddBits l := by rfl

/-- Predicate identifying an axiom-instance tag (`t = 0`). -/
@[nolint defsWithUnderscore]
def isAxiomTag (t : ℕ) : Prop := t = axiomTag

/-- Definitional unfolding of `isAxiomTag`. -/
theorem isAxiomTag_def (t : ℕ) : isAxiomTag t = (t = axiomTag) := by rfl

/-- Predicate identifying a Modus Ponens tag (`even(t) = 1`). -/
@[nolint defsWithUnderscore]
def isMPTag (t : ℕ) : Prop := evenBits t = 1

/-- Definitional unfolding of `isMPTag`. -/
theorem isMPTag_def (t : ℕ) : isMPTag t = (evenBits t = 1) := by rfl

/-- Left cited premise index `even(odd(t))` stored in a Modus Ponens tag `t`. -/
@[nolint defsWithUnderscore]
def mpTagLeft (t : ℕ) : ℕ := evenBits (oddBits t)

/-- Definitional unfolding of `mpTagLeft`. -/
theorem mpTagLeft_def (t : ℕ) : mpTagLeft t = evenBits (oddBits t) := by rfl

/-- Right cited implication index `odd(odd(t))` stored in a Modus Ponens tag `t`. -/
@[nolint defsWithUnderscore]
def mpTagRight (t : ℕ) : ℕ := oddBits (oddBits t)

/-- Definitional unfolding of `mpTagRight`. -/
theorem mpTagRight_def (t : ℕ) : mpTagRight t = oddBits (oddBits t) := by rfl

@[simp] theorem lineTag_encodeLineCode (t φ : ℕ) : lineTag (encodeLineCode t φ) = t := by
  simp [lineTag, encodeLineCode]

@[simp] theorem lineFormula_encodeLineCode (t φ : ℕ) : lineFormula (encodeLineCode t φ) = φ := by
  simp [lineFormula, encodeLineCode]

@[simp] theorem isAxiomTag_axiomTag : isAxiomTag axiomTag := by rfl

@[simp] theorem isMPTag_mpTag (p q : ℕ) : isMPTag (mpTag p q) := by simp [isMPTag, mpTag]

@[simp] theorem mpTagLeft_mpTag (p q : ℕ) : mpTagLeft (mpTag p q) = p := by
  simp [mpTagLeft, mpTag]

@[simp] theorem mpTagRight_mpTag (p q : ℕ) : mpTagRight (mpTag p q) = q := by
  simp [mpTagRight, mpTag]

@[simp] theorem not_isMPTag_axiomTag : ¬ isMPTag axiomTag := by simp [isMPTag, axiomTag]

/-- Combinator `K` axiom schema `A → (B → A)`. -/
@[nolint defsWithUnderscore]
def kSchema {α : Type*} (A B : PropForm α) : PropForm α := A.imp (B.imp A)

/-- Definitional unfolding of `kSchema`. -/
theorem kSchema_def {α : Type*} (A B : PropForm α) :
    kSchema A B = A.imp (B.imp A) := by
  rfl

/-- Combinator `S` axiom schema `(A → (B → C)) → ((A → B) → (A → C))`. -/
@[nolint defsWithUnderscore]
def sSchema {α : Type*} (A B C : PropForm α) : PropForm α :=
  (A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))

/-- Definitional unfolding of `sSchema`. -/
theorem sSchema_def {α : Type*} (A B C : PropForm α) :
    sSchema A B C = (A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)) := by
  rfl

/-- Schematic uniform substitution replacing each variable `i : α` by `σ i : PropForm β`. -/
@[nolint defsWithUnderscore]
def substSchema {α β : Type*} (σ : α → PropForm β) : PropForm α → PropForm β
  | .var i => σ i
  | .bot => .bot
  | .imp φ ψ => (substSchema σ φ).imp (substSchema σ ψ)

/-- Outer schematic pattern `0 → (1 → 0)` for axiom head `K`. -/
@[nolint defsWithUnderscore]
def kPattern : PropForm (Fin 3) :=
  (PropForm.var 0).imp ((PropForm.var 1).imp (PropForm.var 0))

/-- Outer schematic pattern `(0 → (1 → 2)) → ((0 → 1) → (0 → 2))` for axiom head `S`. -/
@[nolint defsWithUnderscore]
def sPattern : PropForm (Fin 3) :=
  ((PropForm.var 0).imp ((PropForm.var 1).imp (PropForm.var 2))).imp
    (((PropForm.var 0).imp (PropForm.var 1)).imp ((PropForm.var 0).imp (PropForm.var 2)))

/-- Substituting `σ` into `kPattern` produces `kSchema (σ 0) (σ 1)`. -/
@[simp]
theorem substSchema_kPattern {β : Type*} (σ : Fin 3 → PropForm β) :
    substSchema σ kPattern = kSchema (σ 0) (σ 1) := by
  rfl

/-- Substituting `σ` into `sPattern` produces `sSchema (σ 0) (σ 1) (σ 2)`. -/
@[simp]
theorem substSchema_sPattern {β : Type*} (σ : Fin 3 → PropForm β) :
    substSchema σ sPattern = sSchema (σ 0) (σ 1) (σ 2) := by
  rfl

/-- Syntactic head check for axiom schema `K`: `c` is a valid implicational code whose outer
implication tree has shape `a → (b → a')` with `a = a'`. -/
@[nolint defsWithUnderscore]
def isKHeadCode (c : ℕ) : Prop :=
  IsImplFormCode c ∧
    match parseImpCode c with
    | some (a, bc) =>
      match parseImpCode bc with
      | some (_, a') => a = a'
      | none => False
    | none => False

/-- Syntactic head check for axiom schema `S`: `c` is a valid implicational code whose outer
implication tree has shape `(a → (b → c')) → ((a' → b') → (a'' → c''))` with matching codes. -/
@[nolint defsWithUnderscore]
def isSHeadCode (c : ℕ) : Prop :=
  IsImplFormCode c ∧
    match parseImpCode c with
    | some (lhs, rhs) =>
      match parseImpCode lhs, parseImpCode rhs with
      | some (a, bc), some (ab, ac) =>
        match parseImpCode bc, parseImpCode ab, parseImpCode ac with
        | some (b, c1), some (a', b'), some (a'', c2) =>
          a = a' ∧ a = a'' ∧ b = b' ∧ c1 = c2
        | _, _, _ => False
      | _, _ => False
    | none => False

/-- Syntactic axiom-head recognizer accepting instances of either `K` or `S`. -/
@[nolint defsWithUnderscore]
def isAxiomHeadCode (c : ℕ) : Prop :=
  isKHeadCode c ∨ isSHeadCode c

/-- Characterization of `isKHeadCode c` as matching `kSchema A B` for implicational formulas. -/
theorem isKHeadCode_iff (c : ℕ) :
    isKHeadCode c ↔
      ∃ A B : PropForm ℕ, IsImplicational A ∧ IsImplicational B ∧
        c = encodePropForm (kSchema A B) := by
  constructor
  · rintro ⟨hc, hk⟩
    rcases hp1 : parseImpCode c with _ | ⟨a, bc⟩
    · simp [hp1] at hk
    · rw [hp1] at hk
      dsimp only at hk
      rcases hp2 : parseImpCode bc with _ | ⟨b, a'⟩
      · simp [hp2] at hk
      · rw [hp2] at hk
        dsimp only at hk
        subst hk
        have ⟨ha, hbc⟩ := isImplFormCode_of_parseImpCode_eq_some hc hp1
        have ⟨hb, _⟩ := isImplFormCode_of_parseImpCode_eq_some hbc hp2
        rcases (isImplFormCode_iff_exists a).mp ha with ⟨A, hA, rfl⟩
        rcases (isImplFormCode_iff_exists b).mp hb with ⟨B, hB, rfl⟩
        refine ⟨A, B, hA, hB, ?_⟩
        rw [parseImpCode_eq_some_iff] at hp1 hp2
        rw [hp1, hp2]
        rfl
  · rintro ⟨A, B, hA, hB, rfl⟩
    refine ⟨isImplFormCode_encodePropForm.mpr ⟨hA, hB, hA⟩, ?_⟩
    simp [kSchema]

/-- Characterization of `isSHeadCode c` as matching `sSchema A B C` for implicational formulas. -/
theorem isSHeadCode_iff (c : ℕ) :
    isSHeadCode c ↔
      ∃ A B C : PropForm ℕ, IsImplicational A ∧ IsImplicational B ∧ IsImplicational C ∧
        c = encodePropForm (sSchema A B C) := by
  constructor
  · rintro ⟨hc, hs⟩
    rcases hp1 : parseImpCode c with _ | ⟨lhs, rhs⟩
    · simp [hp1] at hs
    · rw [hp1] at hs
      dsimp only at hs
      rcases hp2 : parseImpCode lhs with _ | ⟨a, bc⟩
      · simp [hp2] at hs
      · rcases hp3 : parseImpCode rhs with _ | ⟨ab, ac⟩
        · simp [hp2, hp3] at hs
        · rw [hp2, hp3] at hs
          dsimp only at hs
          rcases hp4 : parseImpCode bc with _ | ⟨b, c1⟩
          · simp [hp4] at hs
          · rcases hp5 : parseImpCode ab with _ | ⟨a', b'⟩
            · simp [hp4, hp5] at hs
            · rcases hp6 : parseImpCode ac with _ | ⟨a'', c2⟩
              · simp [hp4, hp5, hp6] at hs
              · rw [hp4, hp5, hp6] at hs
                dsimp only at hs
                rcases hs with ⟨rfl, rfl, rfl, rfl⟩
                have ⟨hlhs, hrhs⟩ := isImplFormCode_of_parseImpCode_eq_some hc hp1
                have ⟨ha, hbc⟩ := isImplFormCode_of_parseImpCode_eq_some hlhs hp2
                have ⟨hb, hc1⟩ := isImplFormCode_of_parseImpCode_eq_some hbc hp4
                rcases (isImplFormCode_iff_exists a).mp ha with ⟨A, hA, rfl⟩
                rcases (isImplFormCode_iff_exists b).mp hb with ⟨B, hB, rfl⟩
                rcases (isImplFormCode_iff_exists c1).mp hc1 with ⟨C, hC, rfl⟩
                refine ⟨A, B, C, hA, hB, hC, ?_⟩
                rw [parseImpCode_eq_some_iff] at hp1 hp2 hp3 hp4 hp5 hp6
                rw [hp1, hp2, hp3, hp4, hp5, hp6]
                rfl
  · rintro ⟨A, B, C, hA, hB, hC, rfl⟩
    refine ⟨isImplFormCode_encodePropForm.mpr ⟨⟨hA, hB, hC⟩, ⟨⟨hA, hB⟩, ⟨hA, hC⟩⟩⟩, ?_⟩
    simp [sSchema]

/-- Characterization of `isAxiomHeadCode c` as matching either `K` or `S`. -/
theorem isAxiomHeadCode_iff (c : ℕ) :
    isAxiomHeadCode c ↔ isKHeadCode c ∨ isSHeadCode c := by
  rfl

/-- Characterization of `isAxiomHeadCode c` via uniform substitution into `kPattern` or
`sPattern`. -/
theorem isAxiomHeadCode_iff_substSchema (c : ℕ) :
    isAxiomHeadCode c ↔
      ∃ σ : Fin 3 → PropForm ℕ, (∀ i, IsImplicational (σ i)) ∧
        (c = encodePropForm (substSchema σ kPattern) ∨
          c = encodePropForm (substSchema σ sPattern)) := by
  constructor
  · rintro (hk | hs)
    · rcases (isKHeadCode_iff c).mp hk with ⟨A, B, hA, hB, he⟩
      let σ : Fin 3 → PropForm ℕ := fun i ↦ match i with | 0 => A | 1 => B | 2 => A
      refine ⟨σ, fun i ↦ by fin_cases i <;> assumption, Or.inl ?_⟩
      simpa [σ, kPattern, substSchema, kSchema] using he
    · rcases (isSHeadCode_iff c).mp hs with ⟨A, B, C, hA, hB, hC, he⟩
      let σ : Fin 3 → PropForm ℕ := fun i ↦ match i with | 0 => A | 1 => B | 2 => C
      refine ⟨σ, fun i ↦ by fin_cases i <;> assumption, Or.inr ?_⟩
      simpa [σ, sPattern, substSchema, sSchema] using he
  · rintro ⟨σ, hσ, hk | hs⟩
    · rw [substSchema_kPattern] at hk
      exact Or.inl ((isKHeadCode_iff c).mpr ⟨σ 0, σ 1, hσ 0, hσ 1, hk⟩)
    · rw [substSchema_sPattern] at hs
      exact Or.inr ((isSHeadCode_iff c).mpr ⟨σ 0, σ 1, σ 2, hσ 0, hσ 1, hσ 2, hs⟩)

/-- Modus Ponens alignment at line index `j` of derivation `D`: line `j` carries an MP tag citing
earlier lines `p, q < j`, the formula on `q` parses as `A → B`, the formula on `p` equals `A`, and
the formula on `j` equals `B`. -/
@[nolint defsWithUnderscore]
def IsMPAligned (D : List ℕ) (j : ℕ) : Prop :=
  j < D.length ∧
    let lj := D.getD j 0
    let t := lineTag lj
    let φ := lineFormula lj
    let p := mpTagLeft t
    let q := mpTagRight t
    isMPTag t ∧ p < j ∧ q < j ∧
      IsImplFormCode (lineFormula (D.getD p 0)) ∧
      IsImplFormCode (lineFormula (D.getD q 0)) ∧
      IsImplFormCode φ ∧
      parseImpCode (lineFormula (D.getD q 0)) = some (lineFormula (D.getD p 0), φ)

/-- Characterization of `IsMPAligned D j`. -/
theorem isMPAligned_iff (D : List ℕ) (j : ℕ) :
    IsMPAligned D j ↔
      j < D.length ∧
        isMPTag (lineTag (D.getD j 0)) ∧
        mpTagLeft (lineTag (D.getD j 0)) < j ∧
        mpTagRight (lineTag (D.getD j 0)) < j ∧
        IsImplFormCode (lineFormula (D.getD (mpTagLeft (lineTag (D.getD j 0))) 0)) ∧
        IsImplFormCode (lineFormula (D.getD (mpTagRight (lineTag (D.getD j 0))) 0)) ∧
        IsImplFormCode (lineFormula (D.getD j 0)) ∧
        parseImpCode (lineFormula (D.getD (mpTagRight (lineTag (D.getD j 0))) 0)) =
          some (lineFormula (D.getD (mpTagLeft (lineTag (D.getD j 0))) 0),
            lineFormula (D.getD j 0)) := by
  rfl

/-- Acceptance of line `j` in derivation `D`: either `j` has an axiom tag and matches `K` or `S`,
or `j` passes Modus Ponens alignment. -/
@[nolint defsWithUnderscore]
def IsAcceptedLine (D : List ℕ) (j : ℕ) : Prop :=
  j < D.length ∧
    ((isAxiomTag (lineTag (D.getD j 0)) ∧ isAxiomHeadCode (lineFormula (D.getD j 0))) ∨
      IsMPAligned D j)

/-- Characterization of `IsAcceptedLine D j`. -/
theorem isAcceptedLine_iff (D : List ℕ) (j : ℕ) :
    IsAcceptedLine D j ↔
      j < D.length ∧
        ((isAxiomTag (lineTag (D.getD j 0)) ∧ isAxiomHeadCode (lineFormula (D.getD j 0))) ∨
          IsMPAligned D j) := by
  rfl

/-- Bounded witness predicate `W(φ, D)`: `D` is nonempty, `φ` is a valid implicational formula code,
the last line of `D` carries `φ`, and every line of `D` is accepted by an axiom-head check or MP
alignment. -/
@[nolint defsWithUnderscore]
def IsBoundedWitness (φ : ℕ) (D : List ℕ) : Prop :=
  D ≠ [] ∧ IsImplFormCode φ ∧ D.getLast?.map lineFormula = some φ ∧
    ∀ j < D.length, IsAcceptedLine D j

/-- Definitional unfolding of `IsBoundedWitness`. -/
theorem isBoundedWitness_def (φ : ℕ) (D : List ℕ) :
    IsBoundedWitness φ D =
      (D ≠ [] ∧ IsImplFormCode φ ∧ D.getLast?.map lineFormula = some φ ∧
        ∀ j < D.length, IsAcceptedLine D j) := by
  rfl

/-- Characterization of `IsBoundedWitness φ D`. -/
theorem isBoundedWitness_iff (φ : ℕ) (D : List ℕ) :
    IsBoundedWitness φ D ↔
      D ≠ [] ∧ IsImplFormCode φ ∧ D.getLast?.map lineFormula = some φ ∧
        ∀ j < D.length, IsAcceptedLine D j := by
  rfl

/-! ### Primitive Recursiveness of Proof-Checking Predicates -/

/-- `IsImplFormCode` is a primitive recursive predicate on `ℕ`. -/
theorem primrecPred_isImplFormCode : PrimrecPred IsImplFormCode := by
  let g : Unit → List Bool → Option Bool := fun _ ih ↦
    let c := ih.length
    if evenBits c = 0 then some true
    else if evenBits c = 1 then
      let p := oddBits c
      (ih[evenBits p]?).bind fun b1 ↦
        (ih[oddBits p]?).map fun b2 ↦ b1 && b2
    else some false
  have hg : Primrec₂ g := by
    refine .mk ?_
    have hc : Primrec fun p : Unit × List Bool ↦ p.2.length :=
      Primrec.list_length.comp Primrec.snd
    have hec : Primrec fun p : Unit × List Bool ↦ evenBits p.2.length :=
      primrec_evenBits.comp hc
    have hp : Primrec fun p : Unit × List Bool ↦ oddBits p.2.length :=
      primrec_oddBits.comp hc
    have hep : Primrec fun p : Unit × List Bool ↦ evenBits (oddBits p.2.length) :=
      primrec_evenBits.comp hp
    have hop : Primrec fun p : Unit × List Bool ↦ oddBits (oddBits p.2.length) :=
      primrec_oddBits.comp hp
    have hopt : Primrec fun p : Unit × List Bool ↦
        (p.2[evenBits (oddBits p.2.length)]?).bind fun b1 ↦
          (p.2[oddBits (oddBits p.2.length)]?).map fun b2 ↦ b1 && b2 :=
      Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd hep)
        (Primrec.option_map (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
          (hop.comp Primrec.fst))
          (Primrec.and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
    exact Primrec.ite (Primrec.eq.comp hec (Primrec.const 0)) (Primrec.const (some true))
      (Primrec.ite (Primrec.eq.comp hec (Primrec.const 1)) hopt (Primrec.const (some false)))
  have hrec : Primrec₂ fun (_ : Unit) c ↦ isImplFormCodeBool c := by
    refine Primrec.nat_strong_rec (fun _ c ↦ isImplFormCodeBool c) hg fun _ c ↦ ?_
    rw [isImplFormCodeBool]
    simp only [g, List.length_map, List.length_range]
    split_ifs with h0 h1
    · rfl
    · have hlt := subcodes_lt_of_evenBits_eq_one h1
      simp [hlt.1, hlt.2]
    · rfl
  have hbool : Primrec isImplFormCodeBool := hrec.comp (Primrec.const ()) Primrec.id
  exact (Primrec.eq.comp hbool (Primrec.const true)).of_eq fun _ ↦ (by rfl)

/-- `parseImpCode` is primitive recursive. -/
theorem primrec_parseImpCode : Primrec parseImpCode :=
  (Primrec.ite (Primrec.eq.comp primrec_evenBits (Primrec.const 1))
    (Primrec.option_some.comp
      (Primrec.pair (primrec_evenBits.comp primrec_oddBits)
        (primrec_oddBits.comp primrec_oddBits)))
    (Primrec.const none)).of_eq fun c ↦ (parseImpCode_def c).symm

/-- `lineTag` is primitive recursive. -/
theorem primrec_lineTag : Primrec lineTag := primrec_evenBits

/-- `lineFormula` is primitive recursive. -/
theorem primrec_lineFormula : Primrec lineFormula := primrec_oddBits

/-- `mpTagLeft` is primitive recursive. -/
theorem primrec_mpTagLeft : Primrec mpTagLeft := primrec_evenBits.comp primrec_oddBits

/-- `mpTagRight` is primitive recursive. -/
theorem primrec_mpTagRight : Primrec mpTagRight := primrec_oddBits.comp primrec_oddBits

private lemma isKHeadCode_eq_dec (c : ℕ) :
    isKHeadCode c ↔
      IsImplFormCode c ∧
      evenBits c = 1 ∧
      evenBits (oddBits (oddBits c)) = 1 ∧
      evenBits (oddBits c) = oddBits (oddBits (oddBits (oddBits c))) := by
  rw [isKHeadCode, parseImpCode_def]
  split_ifs with h1
  · dsimp only
    rw [parseImpCode_def]
    split_ifs with h2
    · simp only [h1, h2, true_and]
    · simp [h1, h2]
  · simp [h1]

private lemma isSHeadCode_eq_dec (c : ℕ) :
    isSHeadCode c ↔
      IsImplFormCode c ∧
      evenBits c = 1 ∧
      let lhs := evenBits (oddBits c)
      let rhs := oddBits (oddBits c)
      evenBits lhs = 1 ∧
      evenBits rhs = 1 ∧
      let a := evenBits (oddBits lhs)
      let bc := oddBits (oddBits lhs)
      let ab := evenBits (oddBits rhs)
      let ac := oddBits (oddBits rhs)
      evenBits bc = 1 ∧
      evenBits ab = 1 ∧
      evenBits ac = 1 ∧
      a = evenBits (oddBits ab) ∧
      a = evenBits (oddBits ac) ∧
      evenBits (oddBits bc) = oddBits (oddBits ab) ∧
      oddBits (oddBits bc) = oddBits (oddBits ac) := by
  rw [isSHeadCode, parseImpCode_def]
  split_ifs with h1
  · dsimp only
    rw [parseImpCode_def, parseImpCode_def]
    split_ifs with h2 h3
    · dsimp only
      rw [parseImpCode_def, parseImpCode_def, parseImpCode_def]
      split_ifs with h4 h5 h6
      · simp [h1, h2, h3, h4, h5, h6]
      · simp [h1, h2, h3, h4, h5, h6]
      · simp [h1, h2, h3, h4, h5]
      · simp [h1, h2, h3, h4, h5]
      · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3, h4]
    · simp [h1, h2, h3]
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-- Axiom-head recognition for `K` (`isKHeadCode`) is primitive recursive. -/
theorem primrecPred_isKHeadCode : PrimrecPred isKHeadCode := by
  have he1 : PrimrecPred fun c ↦ evenBits c = 1 :=
    Primrec.eq.comp primrec_evenBits (Primrec.const 1)
  have he2 : PrimrecPred fun c ↦ evenBits (oddBits (oddBits c)) = 1 :=
    Primrec.eq.comp (primrec_evenBits.comp (primrec_oddBits.comp primrec_oddBits))
      (Primrec.const 1)
  have he3 : PrimrecPred fun c ↦ evenBits (oddBits c) = oddBits (oddBits (oddBits (oddBits c))) :=
    Primrec.eq.comp (primrec_evenBits.comp primrec_oddBits)
      (primrec_oddBits.comp (primrec_oddBits.comp (primrec_oddBits.comp primrec_oddBits)))
  exact (primrecPred_isImplFormCode.and (he1.and (he2.and he3))).of_eq fun c ↦
    (isKHeadCode_eq_dec c).symm

/-- Axiom-head recognition for `S` (`isSHeadCode`) is primitive recursive. -/
theorem primrecPred_isSHeadCode : PrimrecPred isSHeadCode := by
  let lhs : ℕ → ℕ := fun c ↦ evenBits (oddBits c)
  let rhs : ℕ → ℕ := fun c ↦ oddBits (oddBits c)
  have hlhs : Primrec lhs := primrec_evenBits.comp primrec_oddBits
  have hrhs : Primrec rhs := primrec_oddBits.comp primrec_oddBits
  let a : ℕ → ℕ := fun c ↦ evenBits (oddBits (lhs c))
  let bc : ℕ → ℕ := fun c ↦ oddBits (oddBits (lhs c))
  let ab : ℕ → ℕ := fun c ↦ evenBits (oddBits (rhs c))
  let ac : ℕ → ℕ := fun c ↦ oddBits (oddBits (rhs c))
  have ha : Primrec a := primrec_evenBits.comp (primrec_oddBits.comp hlhs)
  have hbc : Primrec bc := primrec_oddBits.comp (primrec_oddBits.comp hlhs)
  have hab : Primrec ab := primrec_evenBits.comp (primrec_oddBits.comp hrhs)
  have hac : Primrec ac := primrec_oddBits.comp (primrec_oddBits.comp hrhs)
  have p1 : PrimrecPred fun c ↦ evenBits c = 1 :=
    Primrec.eq.comp primrec_evenBits (Primrec.const 1)
  have p2 : PrimrecPred fun c ↦ evenBits (lhs c) = 1 :=
    Primrec.eq.comp (primrec_evenBits.comp hlhs) (Primrec.const 1)
  have p3 : PrimrecPred fun c ↦ evenBits (rhs c) = 1 :=
    Primrec.eq.comp (primrec_evenBits.comp hrhs) (Primrec.const 1)
  have p4 : PrimrecPred fun c ↦ evenBits (bc c) = 1 :=
    Primrec.eq.comp (primrec_evenBits.comp hbc) (Primrec.const 1)
  have p5 : PrimrecPred fun c ↦ evenBits (ab c) = 1 :=
    Primrec.eq.comp (primrec_evenBits.comp hab) (Primrec.const 1)
  have p6 : PrimrecPred fun c ↦ evenBits (ac c) = 1 :=
    Primrec.eq.comp (primrec_evenBits.comp hac) (Primrec.const 1)
  have p7 : PrimrecPred fun c ↦ a c = evenBits (oddBits (ab c)) :=
    Primrec.eq.comp ha (primrec_evenBits.comp (primrec_oddBits.comp hab))
  have p8 : PrimrecPred fun c ↦ a c = evenBits (oddBits (ac c)) :=
    Primrec.eq.comp ha (primrec_evenBits.comp (primrec_oddBits.comp hac))
  have p9 : PrimrecPred fun c ↦ evenBits (oddBits (bc c)) = oddBits (oddBits (ab c)) :=
    Primrec.eq.comp (primrec_evenBits.comp (primrec_oddBits.comp hbc))
      (primrec_oddBits.comp (primrec_oddBits.comp hab))
  have p10 : PrimrecPred fun c ↦ oddBits (oddBits (bc c)) = oddBits (oddBits (ac c)) :=
    Primrec.eq.comp (primrec_oddBits.comp (primrec_oddBits.comp hbc))
      (primrec_oddBits.comp (primrec_oddBits.comp hac))
  have pall :=
    primrecPred_isImplFormCode.and
      (p1.and (p2.and (p3.and (p4.and (p5.and (p6.and (p7.and (p8.and (p9.and p10)))))))))
  exact pall.of_eq fun c ↦ (isSHeadCode_eq_dec c).symm

/-- Axiom-head recognition (`isAxiomHeadCode`) is primitive recursive. -/
theorem primrecPred_isAxiomHeadCode : PrimrecPred isAxiomHeadCode :=
  (primrecPred_isKHeadCode.or primrecPred_isSHeadCode).of_eq fun _ ↦ by rfl

/-- Modus Ponens alignment `IsMPAligned` is a primitive recursive relation on `(D, j)`. -/
theorem primrecRel_isMPAligned : PrimrecRel IsMPAligned := by
  have hget : Primrec₂ fun (D : List ℕ) (i : ℕ) ↦ D.getD i 0 := Primrec.list_getD 0
  have hlj : Primrec fun q : List ℕ × ℕ ↦ q.1.getD q.2 0 :=
    hget.comp Primrec.fst Primrec.snd
  have ht : Primrec fun q : List ℕ × ℕ ↦ lineTag (q.1.getD q.2 0) :=
    primrec_lineTag.comp hlj
  have hφ : Primrec fun q : List ℕ × ℕ ↦ lineFormula (q.1.getD q.2 0) :=
    primrec_lineFormula.comp hlj
  have hp : Primrec fun q : List ℕ × ℕ ↦ mpTagLeft (lineTag (q.1.getD q.2 0)) :=
    primrec_mpTagLeft.comp ht
  have hq : Primrec fun q : List ℕ × ℕ ↦ mpTagRight (lineTag (q.1.getD q.2 0)) :=
    primrec_mpTagRight.comp ht
  have hfp : Primrec fun q : List ℕ × ℕ ↦
      lineFormula (q.1.getD (mpTagLeft (lineTag (q.1.getD q.2 0))) 0) :=
    primrec_lineFormula.comp (hget.comp Primrec.fst hp)
  have hfq : Primrec fun q : List ℕ × ℕ ↦
      lineFormula (q.1.getD (mpTagRight (lineTag (q.1.getD q.2 0))) 0) :=
    primrec_lineFormula.comp (hget.comp Primrec.fst hq)
  have c1 : PrimrecPred fun q : List ℕ × ℕ ↦ q.2 < q.1.length :=
    Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp Primrec.fst)
  have c2 : PrimrecPred fun q : List ℕ × ℕ ↦ isMPTag (lineTag (q.1.getD q.2 0)) :=
    Primrec.eq.comp (primrec_evenBits.comp ht) (Primrec.const 1)
  have c3 : PrimrecPred fun q : List ℕ × ℕ ↦ mpTagLeft (lineTag (q.1.getD q.2 0)) < q.2 :=
    Primrec.nat_lt.comp hp Primrec.snd
  have c4 : PrimrecPred fun q : List ℕ × ℕ ↦ mpTagRight (lineTag (q.1.getD q.2 0)) < q.2 :=
    Primrec.nat_lt.comp hq Primrec.snd
  have c5 : PrimrecPred fun q : List ℕ × ℕ ↦
      IsImplFormCode (lineFormula (q.1.getD (mpTagLeft (lineTag (q.1.getD q.2 0))) 0)) :=
    primrecPred_isImplFormCode.comp hfp
  have c6 : PrimrecPred fun q : List ℕ × ℕ ↦
      IsImplFormCode (lineFormula (q.1.getD (mpTagRight (lineTag (q.1.getD q.2 0))) 0)) :=
    primrecPred_isImplFormCode.comp hfq
  have c7 : PrimrecPred fun q : List ℕ × ℕ ↦ IsImplFormCode (lineFormula (q.1.getD q.2 0)) :=
    primrecPred_isImplFormCode.comp hφ
  have c8 : PrimrecPred fun q : List ℕ × ℕ ↦
      parseImpCode (lineFormula (q.1.getD (mpTagRight (lineTag (q.1.getD q.2 0))) 0)) =
        some (lineFormula (q.1.getD (mpTagLeft (lineTag (q.1.getD q.2 0))) 0),
          lineFormula (q.1.getD q.2 0)) :=
    Primrec.eq.comp (primrec_parseImpCode.comp hfq)
      (Primrec.option_some.comp (Primrec.pair hfp hφ))
  exact (c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and c8))))))).primrecRel.of_eq
    fun _ _ ↦ by rfl

/-- Line acceptance `IsAcceptedLine` is a primitive recursive relation on `(D, j)`. -/
theorem primrecRel_isAcceptedLine : PrimrecRel IsAcceptedLine := by
  have hget : Primrec₂ fun (D : List ℕ) (i : ℕ) ↦ D.getD i 0 := Primrec.list_getD 0
  have hlj : Primrec fun q : List ℕ × ℕ ↦ q.1.getD q.2 0 :=
    hget.comp Primrec.fst Primrec.snd
  have c1 : PrimrecPred fun q : List ℕ × ℕ ↦ q.2 < q.1.length :=
    Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp Primrec.fst)
  have cax : PrimrecPred fun q : List ℕ × ℕ ↦
      isAxiomTag (lineTag (q.1.getD q.2 0)) ∧ isAxiomHeadCode (lineFormula (q.1.getD q.2 0)) :=
    (Primrec.eq.comp (primrec_lineTag.comp hlj) (Primrec.const axiomTag)).and
      (primrecPred_isAxiomHeadCode.comp (primrec_lineFormula.comp hlj))
  exact (c1.and (cax.or primrecRel_isMPAligned)).primrecRel.of_eq fun _ _ ↦ by rfl

/-- **Bounded witness verification**: `IsBoundedWitness φ D` (`W(φ, D)`) is a primitive recursive
binary relation on `(φ, D)`. -/
theorem primrecRel_isBoundedWitness : PrimrecRel IsBoundedWitness := by
  have hne : PrimrecPred fun p : ℕ × List ℕ ↦ p.2 ≠ [] :=
    (Primrec.eq.comp Primrec.snd (Primrec.const [])).not
  have hphi : PrimrecPred fun p : ℕ × List ℕ ↦ IsImplFormCode p.1 :=
    primrecPred_isImplFormCode.comp Primrec.fst
  have hgetLast : Primrec (List.getLast? : List ℕ → Option ℕ) :=
    (Primrec.list_head?.comp Primrec.list_reverse).of_eq fun l ↦ by
      simp [List.head?_reverse]
  have hlast : PrimrecPred fun p : ℕ × List ℕ ↦
      (p.2.getLast?.map lineFormula) = some p.1 :=
    Primrec.eq.comp
      (Primrec.option_map (hgetLast.comp Primrec.snd) (primrec_lineFormula.comp Primrec.snd).to₂)
      (Primrec.option_some.comp Primrec.fst)
  have hall : PrimrecPred fun p : ℕ × List ℕ ↦ ∀ j < p.2.length, IsAcceptedLine p.2 j :=
    (PrimrecRel.forall_lt_bound (Primrec.list_length.comp Primrec.id)
      primrecRel_isAcceptedLine).comp Primrec.snd
  exact (hne.and (hphi.and (hlast.and hall))).primrecRel.of_eq fun _ _ ↦ by rfl

end Papers.arxiv_2510_08934
