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

public import PaperLib.Logic.ProofTheory.HilbertCompleteness
public import PaperLib.ModelTheory.Arithmetic.LobIncompleteness
public import Papers.arxiv_2510_08934.ProofChecker

import Mathlib.Tactic.FinCases

/-!
# Verification Scope: Local Soundness, Implicational Separation, and Arithmetic Boundary

Formalization of Section 4.2 (`content.tex:310–322`) and the proof-theoretic boundaries discussed
in Section 3.2 (`content.tex:228–247`, Hilbert--Ackermann 1928) and Section 4.3
(`content.tex:324–328`, Gödel 1931 and Löb 1955) of Milan Rosko,
*On the Golden Ratio and Stable Self-Application* (`arXiv:2510.08934v3`).

## Main declarations

- `Papers.arxiv_2510_08934.line_local_soundness`: preservation of semantic validity along any
  accepted line `j` relative to its earlier cited lines in a derivation `D`.
- `Papers.arxiv_2510_08934.local_soundness`: derivation-level local soundness for any intended
  semantics `Valid : PropForm ℕ → Prop` validating `K`, `S`, and Modus Ponens.
- `Papers.arxiv_2510_08934.code_local_soundness`: code-level local soundness over arbitrary
  code predicates `ValidCode : ℕ → Prop`.
- `Papers.arxiv_2510_08934.hilbertDeriv_of_isBoundedWitness`,
  `Papers.arxiv_2510_08934.isTautology_of_isBoundedWitness`: soundness into `HilbertDeriv` and
  Boolean tautology validity (`∀ v : ℕ → Bool, φ.eval v = true`, via
  `PropForm.SemanticEntails ∅ φ`).
- `Papers.arxiv_2510_08934.identityDerivCode`,
  `Papers.arxiv_2510_08934.isBoundedWitness_identityDerivCode`: explicit 5-line `SKK`
  derivation of `A → A` witnessing non-vacuity of `IsBoundedWitness`.
- `Papers.arxiv_2510_08934.heytingEval`,
  `Papers.arxiv_2510_08934.not_isBoundedWitness_peirce_and_dne`: three-valued Heyting
  countermodel proving Peirce's law (a classical tautology) and double-negation elimination have no
  bounded witness in the `K`/`S` fragment.
- `Papers.arxiv_2510_08934.arithmetic_reflection_boundary`,
  `Papers.arxiv_2510_08934.not_models_peano_reflection_bot`: Löb/Gödel boundary showing internal
  reflection for `⊥` fails in Peano Arithmetic despite primitive-recursive external checking.

## Source correspondence

- `content.tex`: Proposition `Local soundness`.
- `content.tex`: non-completeness of `{K, S}` for full classical
  propositional logic.
- `content.tex`: Gödel/Löb boundary on internal reflection.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_08934

open FirstOrder FirstOrder.Language

/-! ### Local Soundness (Formula Semantics and Code Semantics) -/

/-- Linewise local soundness: if an intended semantics `Valid : PropForm ℕ → Prop` validates
the axiom schemas `K` and `S` and preserves validity under Modus Ponens, then whenever line
`j < D.length` is accepted by the checker and its earlier cited lines (the two indices
`mpTagLeft` and `mpTagRight` when line `j` carries an MP tag; none for an axiom step) decode to
valid implicational formulas, line `j` also decodes to a valid implicational formula. -/
theorem line_local_soundness {Valid : PropForm ℕ → Prop}
    (hK : ∀ A B : PropForm ℕ, IsImplicational A → IsImplicational B → Valid (kSchema A B))
    (hS : ∀ A B C : PropForm ℕ, IsImplicational A → IsImplicational B → IsImplicational C →
      Valid (sSchema A B C))
    (hMP : ∀ A B : PropForm ℕ, IsImplicational A → IsImplicational B →
      Valid (A.imp B) → Valid A → Valid B)
    {D : List ℕ} {j : ℕ} (hacc : IsAcceptedLine D j)
    (hcited : ∀ i, isMPTag (lineTag (D.getD j 0)) →
      (i = mpTagLeft (lineTag (D.getD j 0)) ∨ i = mpTagRight (lineTag (D.getD j 0))) →
      ∃ ψ : PropForm ℕ,
        decodePropForm? (lineFormula (D.getD i 0)) = some ψ ∧ IsImplicational ψ ∧ Valid ψ) :
    ∃ φ : PropForm ℕ,
      decodePropForm? (lineFormula (D.getD j 0)) = some φ ∧ IsImplicational φ ∧ Valid φ := by
  rw [isAcceptedLine_iff] at hacc
  rcases hacc with ⟨_, ⟨_, hax⟩ | hmp⟩
  · rw [isAxiomHeadCode_iff] at hax
    rcases hax with hk | hs
    · rcases (isKHeadCode_iff _).mp hk with ⟨A, B, hA, hB, heq⟩
      refine ⟨kSchema A B, ?_, ?_, hK A B hA hB⟩
      · rw [heq, decodePropForm?_encodePropForm]
      · simp [kSchema_def, hA, hB]
    · rcases (isSHeadCode_iff _).mp hs with ⟨A, B, C, hA, hB, hC, heq⟩
      refine ⟨sSchema A B C, ?_, ?_, hS A B C hA hB hC⟩
      · rw [heq, decodePropForm?_encodePropForm]
      · simp [sSchema_def, hA, hB, hC]
  · rw [isMPAligned_iff] at hmp
    rcases hmp with ⟨_, hmptag, _, _, _, _, hφ, hparse⟩
    rcases hcited _ hmptag (Or.inl rfl) with ⟨A, hdecA, hA_imp, hA_val⟩
    rcases hcited _ hmptag (Or.inr rfl) with ⟨AB, hdecAB, _, hAB_val⟩
    rcases (isImplFormCode_iff_exists (lineFormula (D.getD j 0))).mp hφ with ⟨B, hB_imp, heB⟩
    have heA : encodePropForm A = lineFormula (D.getD _ 0) :=
      encodePropForm_of_decodePropForm?_eq_some hdecA
    have heAB : encodePropForm AB = lineFormula (D.getD _ 0) :=
      encodePropForm_of_decodePropForm?_eq_some hdecAB
    rw [parseImpCode_eq_some_iff] at hparse
    have hAB_eq : AB = A.imp B := by
      apply encodePropForm_injective
      rw [heAB, hparse, ← heA, ← heB, encodePropForm_imp]
    rw [hAB_eq] at hAB_val
    refine ⟨B, ?_, hB_imp, hMP A B hA_imp hB_imp hAB_val hA_val⟩
    rw [← heB, decodePropForm?_encodePropForm]

/-- Derivation-wide local soundness: every line in a bounded witness `W(φ, D)` decodes to a valid
implicational formula under any intended semantics validating `K`, `S`, and Modus Ponens. -/
theorem local_soundness_all_lines {Valid : PropForm ℕ → Prop}
    (hK : ∀ A B : PropForm ℕ, IsImplicational A → IsImplicational B → Valid (kSchema A B))
    (hS : ∀ A B C : PropForm ℕ, IsImplicational A → IsImplicational B → IsImplicational C →
      Valid (sSchema A B C))
    (hMP : ∀ A B : PropForm ℕ, IsImplicational A → IsImplicational B →
      Valid (A.imp B) → Valid A → Valid B)
    {c : ℕ} {D : List ℕ} (hw : IsBoundedWitness c D) :
    ∀ j < D.length, ∃ φ : PropForm ℕ,
      decodePropForm? (lineFormula (D.getD j 0)) = some φ ∧ IsImplicational φ ∧ Valid φ := by
  have hlines := ((isBoundedWitness_iff _ _).mp hw).2.2.2
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    refine line_local_soundness hK hS hMP (hlines j hj) fun i hmptag hi ↦ ?_
    have hlt : i < j := by
      rcases (isAcceptedLine_iff D j).mp (hlines j hj) with ⟨_, ⟨hax, _⟩ | hmp⟩
      · rw [isAxiomTag_def] at hax
        rw [hax] at hmptag
        exact False.elim (not_isMPTag_axiomTag hmptag)
      · rcases (isMPAligned_iff D j).mp hmp with ⟨_, _, hpj, hqj, _⟩
        rcases hi with rfl | rfl <;> assumption
    exact ih i hlt (hlt.trans hj)

/-- **Proposition (Local soundness)**: if `W(⌈φ⌉, D)` holds and the intended semantics validates
`K`, `S`, and Modus Ponens, then `φ` is valid. -/
theorem local_soundness {Valid : PropForm ℕ → Prop}
    (hK : ∀ A B : PropForm ℕ, IsImplicational A → IsImplicational B → Valid (kSchema A B))
    (hS : ∀ A B C : PropForm ℕ, IsImplicational A → IsImplicational B → IsImplicational C →
      Valid (sSchema A B C))
    (hMP : ∀ A B : PropForm ℕ, IsImplicational A → IsImplicational B →
      Valid (A.imp B) → Valid A → Valid B)
    {φ : PropForm ℕ} {D : List ℕ} (hw : IsBoundedWitness (encodePropForm φ) D) :
    IsImplicational φ ∧ Valid φ := by
  have hw' := (isBoundedWitness_iff _ _).mp hw
  have hlen : 0 < D.length := List.length_pos_of_ne_nil hw'.1
  have hlast_idx : D.length - 1 < D.length := Nat.sub_lt hlen Nat.zero_lt_one
  rcases local_soundness_all_lines hK hS hMP hw (D.length - 1) hlast_idx with
    ⟨ψ, hdec, hψ_imp, hψ_val⟩
  have hlast_eq : lineFormula (D.getD (D.length - 1) 0) = encodePropForm φ := by
    have hgetLast := hw'.2.2.1
    rw [List.getLast?_eq_some_getLast hw'.1, Option.map_some, Option.some.injEq,
      List.getLast_eq_getElem] at hgetLast
    simpa [List.getD_eq_getElem?_getD, hlast_idx] using hgetLast
  rw [hlast_eq, decodePropForm?_encodePropForm, Option.some.injEq] at hdec
  subst hdec
  exact ⟨hψ_imp, hψ_val⟩

/-- Code-level local soundness for an arbitrary semantic predicate `ValidCode : ℕ → Prop`. -/
theorem code_local_soundness {ValidCode : ℕ → Prop}
    (hAx : ∀ c : ℕ, isAxiomHeadCode c → ValidCode c)
    (hMP : ∀ a b : ℕ, IsImplFormCode a → IsImplFormCode b →
      ValidCode (carrylessPair 1 (carrylessPair a b)) → ValidCode a → ValidCode b)
    {c : ℕ} {D : List ℕ} (hw : IsBoundedWitness c D) : ValidCode c := by
  let Valid : PropForm ℕ → Prop := fun φ ↦ ValidCode (encodePropForm φ)
  have hK : ∀ A B : PropForm ℕ, IsImplicational A → IsImplicational B → Valid (kSchema A B) :=
    fun A B hA hB ↦ hAx _ ((isAxiomHeadCode_iff _).mpr
      (Or.inl ((isKHeadCode_iff _).mpr ⟨A, B, hA, hB, rfl⟩)))
  have hS : ∀ A B C : PropForm ℕ, IsImplicational A → IsImplicational B → IsImplicational C →
      Valid (sSchema A B C) :=
    fun A B C hA hB hC ↦ hAx _ ((isAxiomHeadCode_iff _).mpr
      (Or.inr ((isSHeadCode_iff _).mpr ⟨A, B, C, hA, hB, hC, rfl⟩)))
  have hMP' : ∀ A B : PropForm ℕ, IsImplicational A → IsImplicational B →
      Valid (A.imp B) → Valid A → Valid B := by
    intro A B hA hB hAB hA'
    dsimp only [Valid] at hAB hA' ⊢
    rw [encodePropForm_imp] at hAB
    exact hMP (encodePropForm A) (encodePropForm B)
      (isImplFormCode_encodePropForm.mpr hA) (isImplFormCode_encodePropForm.mpr hB) hAB hA'
  have hcode := ((isBoundedWitness_iff _ _).mp hw).2.1
  rcases (isImplFormCode_iff_exists c).mp hcode with ⟨φ, _, rfl⟩
  exact (local_soundness hK hS hMP' hw).2

/-! ### Instantiation onto Hilbert Calculus and Boolean Semantics -/

/-- Every boundedly witnessed formula `φ` is derivable in `HilbertDeriv ∅ φ`. -/
theorem hilbertDeriv_of_isBoundedWitness {φ : PropForm ℕ} {D : List ℕ}
    (hw : IsBoundedWitness (encodePropForm φ) D) : PropForm.HilbertProves ∅ φ := by
  refine (local_soundness (Valid := PropForm.HilbertProves ∅) ?_ ?_ ?_ hw).2
  · intro A B _ _
    rw [kSchema_def]
    exact ⟨HilbertDeriv.k A B⟩
  · intro A B C _ _ _
    rw [sSchema_def]
    exact ⟨HilbertDeriv.s A B C⟩
  · intro A B _ _ ⟨hab⟩ ⟨ha⟩
    exact ⟨HilbertDeriv.mp hab ha⟩

/-- Every boundedly witnessed formula `φ` is a Boolean tautology. -/
theorem isTautology_of_isBoundedWitness {φ : PropForm ℕ} {D : List ℕ}
    (hw : IsBoundedWitness (encodePropForm φ) D) : ∀ v : ℕ → Bool, φ.eval v = true := by
  have hprov := hilbertDeriv_of_isBoundedWitness hw
  have hent := (PropForm.hilbertProves_iff_semanticEntails (∅ : Set (PropForm ℕ)) φ).mp hprov
  intro v
  exact hent v (fun _ hmem ↦ False.elim hmem)

/-! ### Explicit SKK Derivation Witness and Negative Checks -/

/-- Explicit 5-line derivation code of `A → A` from `S`, `K`, and Modus Ponens. -/
@[nolint defsWithUnderscore]
def identityDerivCode (A : PropForm ℕ) : List ℕ :=
  let cAA := encodePropForm (A.imp A)
  let cS := encodePropForm (sSchema A (A.imp A) A)
  let cK1 := encodePropForm (kSchema A (A.imp A))
  let cImp := encodePropForm ((A.imp (A.imp A)).imp (A.imp A))
  let cK2 := encodePropForm (kSchema A A)
  [ encodeLineCode axiomTag cS,
    encodeLineCode axiomTag cK1,
    encodeLineCode (mpTag 1 0) cImp,
    encodeLineCode axiomTag cK2,
    encodeLineCode (mpTag 3 2) cAA ]

/-- For every implicational formula `A`, `identityDerivCode A` is a valid bounded witness for
`A → A`. -/
theorem isBoundedWitness_identityDerivCode {A : PropForm ℕ} (hA : IsImplicational A) :
    IsBoundedWitness (encodePropForm (A.imp A)) (identityDerivCode A) := by
  have hAA : IsImplicational (A.imp A) := (isImplicational_imp A A).mpr ⟨hA, hA⟩
  have hS : isAxiomHeadCode (encodePropForm (sSchema A (A.imp A) A)) :=
    (isAxiomHeadCode_iff _).mpr (Or.inr ((isSHeadCode_iff _).mpr ⟨A, A.imp A, A, hA, hAA, hA, rfl⟩))
  have hK1 : isAxiomHeadCode (encodePropForm (kSchema A (A.imp A))) :=
    (isAxiomHeadCode_iff _).mpr (Or.inl ((isKHeadCode_iff _).mpr ⟨A, A.imp A, hA, hAA, rfl⟩))
  have hK2 : isAxiomHeadCode (encodePropForm (kSchema A A)) :=
    (isAxiomHeadCode_iff _).mpr (Or.inl ((isKHeadCode_iff _).mpr ⟨A, A, hA, hA, rfl⟩))
  have hImp : IsImplicational ((A.imp (A.imp A)).imp (A.imp A)) := by simp [hA]
  have hS_form : IsImplFormCode (encodePropForm (sSchema A (A.imp A) A)) :=
    isImplFormCode_encodePropForm.mpr (by simp [sSchema_def, hA])
  have hK1_form : IsImplFormCode (encodePropForm (kSchema A (A.imp A))) :=
    isImplFormCode_encodePropForm.mpr (by simp [kSchema_def, hA])
  have hImp_form : IsImplFormCode (encodePropForm ((A.imp (A.imp A)).imp (A.imp A))) :=
    isImplFormCode_encodePropForm.mpr hImp
  have hK2_form : IsImplFormCode (encodePropForm (kSchema A A)) :=
    isImplFormCode_encodePropForm.mpr (by simp [kSchema_def, hA])
  have hAA_form : IsImplFormCode (encodePropForm (A.imp A)) :=
    isImplFormCode_encodePropForm.mpr hAA
  rw [isBoundedWitness_iff]
  refine ⟨by simp [identityDerivCode], hAA_form, ?_, ?_⟩
  · simp [identityDerivCode]
  · intro j hj
    simp only [identityDerivCode, List.length_cons, List.length_nil] at hj
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rw [isAcceptedLine_iff]
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp [identityDerivCode], Or.inl ⟨?_, ?_⟩⟩
      · simp [identityDerivCode, List.getD_eq_getElem?_getD]
      · simpa [identityDerivCode, List.getD_eq_getElem?_getD] using hS
    · refine ⟨by simp [identityDerivCode], Or.inl ⟨?_, ?_⟩⟩
      · simp [identityDerivCode, List.getD_eq_getElem?_getD]
      · simpa [identityDerivCode, List.getD_eq_getElem?_getD] using hK1
    · refine ⟨by simp [identityDerivCode], Or.inr ?_⟩
      rw [isMPAligned_iff]
      simp only [identityDerivCode, List.length_cons, List.length_nil, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        lineTag_encodeLineCode, lineFormula_encodeLineCode, isMPTag_mpTag, mpTagLeft_mpTag,
        mpTagRight_mpTag]
      refine ⟨by decide, trivial, by decide, by decide, hK1_form, hS_form, hImp_form, ?_⟩
      simp [sSchema_def, kSchema_def]
    · refine ⟨by simp [identityDerivCode], Or.inl ⟨?_, ?_⟩⟩
      · simp [identityDerivCode, List.getD_eq_getElem?_getD]
      · simpa [identityDerivCode, List.getD_eq_getElem?_getD] using hK2
    · refine ⟨by simp [identityDerivCode], Or.inr ?_⟩
      rw [isMPAligned_iff]
      simp only [identityDerivCode, List.length_cons, List.length_nil, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        lineTag_encodeLineCode, lineFormula_encodeLineCode, isMPTag_mpTag, mpTagLeft_mpTag,
        mpTagRight_mpTag]
      refine ⟨by decide, trivial, by decide, by decide, hK2_form, hImp_form, hAA_form, ?_⟩
      simp [kSchema_def]

/-- Concrete positive witness: `W(⌈p_0 → p_0⌉, identityDerivCode (var 0))`. -/
theorem exists_positive_boundedWitness :
    ∃ D : List ℕ, IsBoundedWitness (encodePropForm ((PropForm.var 0).imp (.var 0))) D :=
  ⟨identityDerivCode (.var 0), isBoundedWitness_identityDerivCode (isImplicational_var 0)⟩

/-- Negative witness: an empty derivation certifies no formula, and a self-citing MP step at
index `0` fails line acceptance; moreover `var 0` has no bounded witness. -/
theorem boundedWitness_negative_witnesses :
    (∀ c : ℕ, ¬ IsBoundedWitness c []) ∧
      (¬ IsAcceptedLine [encodeLineCode (mpTag 0 0) (encodePropForm (.var 0))] 0) ∧
      (∀ D : List ℕ, ¬ IsBoundedWitness (encodePropForm (.var 0)) D) := by
  refine ⟨fun _ h ↦ ((isBoundedWitness_iff _ _).mp h).1 rfl, ?_, ?_⟩
  · intro hacc
    rw [isAcceptedLine_iff] at hacc
    rcases hacc with ⟨_, ⟨hax, _⟩ | hmp⟩
    · simp [List.getD_eq_getElem?_getD, isAxiomTag_def, axiomTag_def, mpTag_def] at hax
    · rw [isMPAligned_iff] at hmp
      rcases hmp with ⟨_, _, hp0, _⟩
      simp [List.getD_eq_getElem?_getD] at hp0
  · intro D hw
    have htaut := isTautology_of_isBoundedWitness hw (fun _ ↦ false)
    simp at htaut

/-! ### Separation Between the Implicational {K, S} Fragment and Full Propositional Logic -/

/-- Three-valued Heyting (Gödel `G3`) implication on `Fin 3`: `x ⇒ y = 2` if `x ≤ y`, else `y`.
-/
@[nolint defsWithUnderscore]
def heytingImp (x y : Fin 3) : Fin 3 :=
  if x ≤ y then 2 else y

/-- Three-valued Heyting evaluation of `PropForm ℕ`. -/
@[nolint defsWithUnderscore]
def heytingEval (v : ℕ → Fin 3) : PropForm ℕ → Fin 3
  | .var n => v n
  | .bot => 0
  | .imp φ ψ => heytingImp (heytingEval v φ) (heytingEval v ψ)

private lemma heytingImp_k (a b : Fin 3) : heytingImp a (heytingImp b a) = 2 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma heytingImp_s (a b c : Fin 3) :
    heytingImp (heytingImp a (heytingImp b c))
      (heytingImp (heytingImp a b) (heytingImp a c)) = 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma heytingImp_mp {a b : Fin 3} (hab : heytingImp a b = 2) (ha : a = 2) : b = 2 := by
  subst ha
  fin_cases b <;> revert hab <;> decide

/-- Every boundedly witnessed formula evaluates to `2` in the 3-valued Heyting algebra under
every valuation. -/
theorem heytingEval_eq_two_of_isBoundedWitness {φ : PropForm ℕ} {D : List ℕ}
    (hw : IsBoundedWitness (encodePropForm φ) D) (v : ℕ → Fin 3) :
    heytingEval v φ = 2 := by
  refine (local_soundness (Valid := fun ψ ↦ ∀ w : ℕ → Fin 3, heytingEval w ψ = 2)
    ?_ ?_ ?_ hw).2 v
  · intro A B _ _ w
    rw [kSchema_def]
    exact heytingImp_k (heytingEval w A) (heytingEval w B)
  · intro A B C _ _ _ w
    rw [sSchema_def]
    exact heytingImp_s (heytingEval w A) (heytingEval w B) (heytingEval w C)
  · intro A B _ _ hAB hA w
    exact heytingImp_mp (hAB w) (hA w)

/-- Peirce's law `((p_0 → p_1) → p_0) → p_0`. -/
@[nolint defsWithUnderscore]
def peirceFormula : PropForm ℕ :=
  (((PropForm.var 0).imp (.var 1)).imp (.var 0)).imp (.var 0)

/-- Double-negation elimination `((p_0 → ⊥) → ⊥) → p_0`. -/
@[nolint defsWithUnderscore]
def dneFormula : PropForm ℕ :=
  (((PropForm.var 0).imp .bot).imp .bot).imp (.var 0)

/-- Peirce's law is a classical Boolean tautology, yet has no bounded witness in the `{K, S}`
implicational checker; double-negation elimination likewise has no bounded witness. -/
theorem not_isBoundedWitness_peirce_and_dne :
    (∀ v : ℕ → Bool, peirceFormula.eval v = true) ∧
      (∀ D : List ℕ, ¬ IsBoundedWitness (encodePropForm peirceFormula) D) ∧
      (∀ D : List ℕ, ¬ IsBoundedWitness (encodePropForm dneFormula) D) := by
  refine ⟨fun v ↦ ?_, fun D hw ↦ ?_, fun D hw ↦ ?_⟩
  · simp only [peirceFormula, PropForm.eval_imp, PropForm.eval_var]
    cases v 0 <;> cases v 1 <;> rfl
  · have h := heytingEval_eq_two_of_isBoundedWitness hw (fun n ↦ if n = 0 then 1 else 0)
    have h1 : heytingEval (fun n ↦ if n = 0 then (1 : Fin 3) else 0) peirceFormula = 1 := by
      simp [peirceFormula, heytingEval, heytingImp]
    omega
  · have himp := isImplFormCode_encodePropForm.mp ((isBoundedWitness_iff _ _).mp hw).2.1
    simp [dneFormula] at himp

/-! ### Arithmetic Boundary: No Internal Global Reflection -/

/-- Contextual reflection boundary (`PaperLib.ModelTheory.Arithmetic.LobIncompleteness`):
any arithmetic sentence `σ` whose internal reflection principle `Prov_PA(⌈σ⌉) ⟹ σ` holds in
Peano Arithmetic must already hold in all models of Peano Arithmetic; in particular, internal
reflection fails for `⊥`, and `Con(PA)` is unprovable in Peano Arithmetic. -/
theorem arithmetic_reflection_boundary
    (σ : FirstOrder.Language.Sentence FirstOrder.Language.arithmetic)
    (hRefl : FirstOrder.Arithmetic.peanoTheory ⊨ᵇ
      (FirstOrder.Arithmetic.substNumeral FirstOrder.Arithmetic.peanoPresentation.provFormula
        (FirstOrder.Arithmetic.encodeSentence σ) ⟹ σ)) :
    FirstOrder.Arithmetic.peanoTheory ⊨ᵇ σ :=
  FirstOrder.Arithmetic.models_peanoTheory_of_models_provFormula_imp hRefl

/-- Peano Arithmetic cannot prove the internal reflection sentence `Prov_PA(⌈⊥⌉) ⟹ ⊥`. -/
theorem not_models_peano_reflection_bot :
    ¬ (FirstOrder.Arithmetic.peanoTheory ⊨ᵇ
      (FirstOrder.Arithmetic.substNumeral FirstOrder.Arithmetic.peanoPresentation.provFormula
        (FirstOrder.Arithmetic.encodeSentence ⊥) ⟹ ⊥)) := by
  intro hRefl
  have hbot : FirstOrder.Arithmetic.peanoTheory ⊨ᵇ
      (⊥ : FirstOrder.Language.Sentence FirstOrder.Language.arithmetic) :=
    arithmetic_reflection_boundary ⊥ hRefl
  have hreal : ℕ ⊨ (⊥ : FirstOrder.Language.Sentence FirstOrder.Language.arithmetic) :=
    hbot.realize_sentence ℕ
  simp at hreal

end Papers.arxiv_2510_08934
