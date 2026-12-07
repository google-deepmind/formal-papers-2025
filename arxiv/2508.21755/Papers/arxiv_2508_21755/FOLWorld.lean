module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "Analysis of Semantic Communication for Logic-based Hypothesis Deduction",
   arXiv:2508.21755 (v2), https://arxiv.org/abs/2508.21755v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Logic World Representation, Inductive Probabilities, and Cont-Information

Formalizes Section III and Appendix C of Saz, Xiong, and Fekri, *Analysis of Semantic Communication
for Logic-based Hypothesis Deduction* (`arXiv:2508.21755v2`):

- **Binary relational FOL structures** (`binaryRelLanguage`, `relWorldStructure`,
  `relFormulaRealize`, `relSentenceRealize`): links relational world interpretations
  `R : I_P → E → E → Prop` on an entity domain `E` and predicate index set `I_P` to
  `FirstOrder.Language.Structure` and syntactic formula/sentence realization.
- **Definition 1 (Q-sentence, `main.tex:104-124`)**: `QSentenceIndex`, `polaritySign`,
  `signedLiteral`, `qSentence`, `qSentenceFormula`, `realize_qSentenceFormula`,
  `realizedQSentence`, `existsUnique_qSentence`, and `natCard_qSentenceIndex`.
- **Definition 2 (Attributive constituent, Eq. 1, `main.tex:127-144`)**: `AttributiveIndex`,
  `attributiveConstituent`, `attributiveConstituentFormula`,
  `realize_attributiveConstituentFormula`, `realizedAttributive`,
  `existsUnique_attributiveConstituent`, and `natCard_attributiveIndex`.
- **Definition 3 (Constituent of width $w$, Eq. 2, `main.tex:148-165`)**: `ConstituentIndex`,
  `constituentWidth`, `conjunctiveConstituent`, `conjunctiveConstituentSentence`,
  `constituentHolds`, `constituentHolds_iff_polarity`, `natCard_constituentIndex`,
  `constituentSentence`, `worldConstituent`, and `existsUnique_constituentHolds`.
- **Theorem 1 (Distributive normal forms of general sentences in FOL, Eq. 3,
  `main.tex:175-188`)**: `WorldStatement`, `entails`, `equivStatement`, `IsConstituentDetermined`,
  the syntactic Hintikka constituent fragment `IsConstituentFragment`, syntactic Hintikka
  representation `fol_representation_in_infinite_world` (and semantic counterpart
  `fol_representation_in_infinite_world_semantic`), and syntactic non-representability
  counterexamples `theorem1_reflexive_loop_not_constituent_representable` and
  `theorem1_triangle_not_constituent_representable`.
- **Appendix C (Sentence event space and probability, `main.tex:478-482`)**,
  **Definition 4 (Inductive logical probability, Eq. 4, `main.tex:192-210`)**, and
  **Definition 5 (Cont-information, Eq. 5, `main.tex:214-220`)**: `sentenceEvent`, `sentenceProb`,
  `sentenceProb_not`, `sentenceProb_sup`, `entailingConstituents`,
  `sentenceEvent_eq_biUnion_entailingConstituents`, `inductiveLogicalProb`,
  `sum_inductiveLogicalProb_constituent_eq_one`,
  `inductiveLogicalProb_eq_sum_entailingConstituents`, `contInfo`, `contInfoOfProb`,
  `inductiveLogicalProb_add_contInfo`, `confirmingCount`, and `entityTypeCount`.

## Main declarations

- `Papers.arxiv_2508_21755.binaryRelLanguage`, `relWorldStructure`, `relFormulaRealize`,
  `relSentenceRealize`, `QSentenceIndex`, `qSentence`, `qSentenceFormula`, `AttributiveIndex`,
  `attributiveConstituent`, `attributiveConstituentFormula`, `ConstituentIndex`, `constituentWidth`,
  `conjunctiveConstituent`, `constituentHolds`, `constituentHolds_iff_polarity`,
  `natCard_constituentIndex`, `conjunctiveConstituentSentence`, `constituentSentence`.
- `Papers.arxiv_2508_21755.IsConstituentFragment`, `fol_representation_in_infinite_world`,
  `theorem1_reflexive_loop_not_constituent_representable`,
  `theorem1_triangle_not_constituent_representable`.
- `Papers.arxiv_2508_21755.sentenceEvent`, `sentenceProb`, `entailingConstituents`,
  `inductiveLogicalProb`, `sum_inductiveLogicalProb_constituent_eq_one`,
  `inductiveLogicalProb_eq_sum_entailingConstituents`, `contInfo`, `contInfoOfProb`,
  `confirmingCount`, `entityTypeCount`.
-/

public section

namespace Papers.arxiv_2508_21755

open scoped BigOperators FirstOrder
open FirstOrder.Language (BoundedFormula Sentence Term)

section FOLHierarchy

universe u v

variable {I_P : Type u} {E : Type v}

/-- Canonical first-order relational language with binary predicate symbols indexed by `I_P`
(`main.tex:95-99`). -/
@[expose] def binaryRelLanguage (I_P : Type u) : FirstOrder.Language.{0, u} where
  Functions := fun _ ↦ Empty
  Relations
    | 2 => I_P
    | _ => PEmpty

/-- A binary relational interpretation `R : I_P → E → E → Prop` on entity set `E` equips `E` with a
`FirstOrder.Language.Structure` over `binaryRelLanguage I_P`. -/
@[expose, instance_reducible]
def relWorldStructure (R : I_P → E → E → Prop) : (binaryRelLanguage I_P).Structure E where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs :=
    match n, r, xs with
    | 2, r, xs => R r (xs 0) (xs 1)
    | 0, r, _ => PEmpty.elim r
    | 1, r, _ => PEmpty.elim r
    | _ + 3, r, _ => PEmpty.elim r

/-- Realization of a bounded formula `φ` over `binaryRelLanguage I_P` in the relational world
structure `relWorldStructure R`. -/
def relFormulaRealize {α : Type*} {k : ℕ} (R : I_P → E → E → Prop)
    (φ : (binaryRelLanguage I_P).BoundedFormula α k) (v : α → E) (xs : Fin k → E) : Prop :=
  @BoundedFormula.Realize _ E (relWorldStructure R) _ _ φ v xs

/-- Definitional unfolding of `relFormulaRealize`. -/
@[simp, grind =]
theorem relFormulaRealize_iff {α : Type*} {k : ℕ} (R : I_P → E → E → Prop)
    (φ : (binaryRelLanguage I_P).BoundedFormula α k) (v : α → E) (xs : Fin k → E) :
    relFormulaRealize R φ v xs ↔
      @BoundedFormula.Realize _ E (relWorldStructure R) _ _ φ v xs :=
  Iff.rfl

/-- Realization of a sentence `φ` over `binaryRelLanguage I_P` in the relational world structure
`relWorldStructure R`. -/
def relSentenceRealize (R : I_P → E → E → Prop)
    (φ : (binaryRelLanguage I_P).Sentence) : Prop :=
  @Sentence.Realize _ E (relWorldStructure R) φ

/-- Definitional unfolding of `relSentenceRealize`. -/
@[simp, grind =]
theorem relSentenceRealize_iff (R : I_P → E → E → Prop)
    (φ : (binaryRelLanguage I_P).Sentence) :
    relSentenceRealize R φ ↔ @Sentence.Realize _ E (relWorldStructure R) φ :=
  Iff.rfl

private theorem fin_snoc_empty (x : E) : Fin.snoc (α := fun _ ↦ E) ![] x = ![x] := by
  funext ⟨0, _⟩; rfl

private theorem fin_snoc_one (x b : E) : Fin.snoc (![x] : Fin 1 → E) b = ![x, b] := by
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem fin_snoc_two (x y z : E) :
    Fin.snoc (![x, y] : Fin 2 → E) z = ![x, y, z] := by
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem realize_rel₂_bin {k : ℕ} (R : I_P → E → E → Prop) (r : I_P) (i j : Fin k)
    (xs : Fin k → E) :
    relFormulaRealize R ((show (binaryRelLanguage I_P).Relations 2 from r).boundedFormula₂
      (Term.var (Sum.inr i)) (Term.var (Sum.inr j))) Empty.elim xs ↔ R r (xs i) (xs j) := by
  let _ := relWorldStructure R
  rw [relFormulaRealize_iff, BoundedFormula.realize_rel₂]; rfl

private theorem relSentenceRealize_eq_formulaRealize (R : I_P → E → E → Prop)
    (φ : (binaryRelLanguage I_P).Sentence) :
    relSentenceRealize R φ ↔ relFormulaRealize R φ Empty.elim ![] := by
  rw [relSentenceRealize_iff, relFormulaRealize_iff]
  change @BoundedFormula.Realize _ E (relWorldStructure R) _ _ φ default default ↔ _
  rw [Subsingleton.elim (default : Empty → E) Empty.elim,
    Subsingleton.elim (default : Fin 0 → E) (![] : Fin 0 → E)]

private theorem relSentenceRealize_ex (R : I_P → E → E → Prop)
    (θ : (binaryRelLanguage I_P).BoundedFormula Empty 1) :
    relSentenceRealize R θ.ex ↔ ∃ x : E, relFormulaRealize R θ Empty.elim ![x] := by
  let _ := relWorldStructure R
  rw [relSentenceRealize_eq_formulaRealize, relFormulaRealize_iff, BoundedFormula.realize_ex]
  exact exists_congr fun x ↦ by rw [relFormulaRealize_iff, fin_snoc_empty x]

private theorem relSentenceRealize_all (R : I_P → E → E → Prop)
    (θ : (binaryRelLanguage I_P).BoundedFormula Empty 1) :
    relSentenceRealize R θ.all ↔ ∀ x : E, relFormulaRealize R θ Empty.elim ![x] := by
  let _ := relWorldStructure R
  rw [relSentenceRealize_eq_formulaRealize, relFormulaRealize_iff, BoundedFormula.realize_all]
  exact forall_congr' fun x ↦ by rw [relFormulaRealize_iff, fin_snoc_empty x]

private theorem relSentenceRealize_listInf (R : I_P → E → E → Prop)
    (fs : List (binaryRelLanguage I_P).Sentence) :
    relSentenceRealize R (BoundedFormula.listInf fs) ↔ ∀ φ ∈ fs, relSentenceRealize R φ := by
  let _ := relWorldStructure R
  rw [relSentenceRealize_eq_formulaRealize, relFormulaRealize_iff, BoundedFormula.realize_listInf]
  exact forall₂_congr fun φ _ ↦ by rw [relSentenceRealize_eq_formulaRealize, relFormulaRealize_iff]

private theorem relSentenceRealize_listSup (R : I_P → E → E → Prop)
    (fs : List (binaryRelLanguage I_P).Sentence) :
    relSentenceRealize R (BoundedFormula.listSup fs) ↔ ∃ φ ∈ fs, relSentenceRealize R φ := by
  let _ := relWorldStructure R
  rw [relSentenceRealize_eq_formulaRealize, relFormulaRealize_iff, BoundedFormula.realize_listSup]
  exact exists_congr fun φ ↦ and_congr_right fun _ ↦ by
    rw [relSentenceRealize_eq_formulaRealize, relFormulaRealize_iff]

private theorem relSentenceRealize_top (R : I_P → E → E → Prop) :
    relSentenceRealize R (⊤ : (binaryRelLanguage I_P).Sentence) ↔ True :=
  let _ := relWorldStructure R; by simp [relSentenceRealize_iff]

private theorem relSentenceRealize_inf (R : I_P → E → E → Prop)
    (φ ψ : (binaryRelLanguage I_P).Sentence) :
    relSentenceRealize R (φ ⊓ ψ) ↔ relSentenceRealize R φ ∧ relSentenceRealize R ψ :=
  let _ := relWorldStructure R; by simp [relSentenceRealize_iff]

/-- Sign value in `{+1, -1} ⊂ ℤ` associated with a Boolean polarity (`main.tex:106, 115-121`). -/
def polaritySign (b : Bool) : ℤ := if b then 1 else -1

/-- Definitional unfolding of `polaritySign`. -/
theorem polaritySign_def (b : Bool) : polaritySign b = if b then 1 else -1 := by rfl

@[simp, grind =]
theorem polaritySign_true : polaritySign true = 1 := by rfl

@[simp, grind =]
theorem polaritySign_false : polaritySign false = -1 := by rfl

/-- Every Boolean polarity maps into `{1, -1}`. -/
theorem polaritySign_mem_pair (b : Bool) : polaritySign b = 1 ∨ polaritySign b = -1 := by
  cases b <;> simp [polaritySign]

/-- Signed literal $\delta P$: holds when $P$ matches the Boolean polarity `pol` (`true` for $+1$,
`false` for $-1$). -/
def signedLiteral (pol : Bool) (P : Prop) : Prop := if pol then P else ¬ P

/-- Definitional unfolding of `signedLiteral`. -/
theorem signedLiteral_def (pol : Bool) (P : Prop) :
    signedLiteral pol P = if pol then P else ¬ P := by rfl

@[simp, grind =]
theorem signedLiteral_true (P : Prop) : signedLiteral true P ↔ P := by simp [signedLiteral]

@[simp, grind =]
theorem signedLiteral_false (P : Prop) : signedLiteral false P ↔ ¬ P := by simp [signedLiteral]

/-- `signedLiteral pol P` holds iff `(pol = true ↔ P)`. -/
theorem signedLiteral_iff_eq_true (pol : Bool) (P : Prop) :
    signedLiteral pol P ↔ (pol = true ↔ P) := by cases pol <;> simp [signedLiteral]

/-- Index type $\mathcal{I}_{\mathcal{Q}}$ of Q-sentences over predicate index set $\mathcal{I}_P$,
assigning a pair of polarities $(\delta_r, \delta'_r) \in \{+1, -1\}^2$ to each
$r \in \mathcal{I}_P$ (Definition 1, `main.tex:104-112`). -/
abbrev QSentenceIndex (I_P : Type u) : Type u := I_P → Bool × Bool

/-- **Definition 1 (Q-sentence, `main.tex:104-112`)**:
$Q_i(a, b) = \bigwedge_{r \in \mathcal{I}_P} \delta_r R_r(a, b) \land \delta'_r R_r(b, a)$. -/
def qSentence (R : I_P → E → E → Prop) (q : QSentenceIndex I_P) (a b : E) : Prop :=
  ∀ r : I_P, signedLiteral (q r).1 (R r a b) ∧ signedLiteral (q r).2 (R r b a)

/-- Definitional unfolding of `qSentence`. -/
theorem qSentence_iff (R : I_P → E → E → Prop) (q : QSentenceIndex I_P) (a b : E) :
    qSentence R q a b ↔
      ∀ r : I_P, signedLiteral (q r).1 (R r a b) ∧ signedLiteral (q r).2 (R r b a) :=
  Iff.rfl

/-- The unique Q-sentence index realized by the ordered entity pair `(a, b)` in world `R`. -/
noncomputable def realizedQSentence (R : I_P → E → E → Prop) (a b : E) : QSentenceIndex I_P :=
  by classical exact fun r ↦ (decide (R r a b), decide (R r b a))

/-- Definitional unfolding of `realizedQSentence`. -/
theorem realizedQSentence_def (R : I_P → E → E → Prop) (a b : E) :
    realizedQSentence R a b =
      by classical exact fun r ↦ (decide (R r a b), decide (R r b a)) := by rfl

/-- The pair `(a, b)` satisfies its realized Q-sentence `realizedQSentence R a b`. -/
theorem qSentence_realizedQSentence (R : I_P → E → E → Prop) (a b : E) :
    qSentence R (realizedQSentence R a b) a b := by
  classical
  intro r
  simp only [realizedQSentence, signedLiteral_iff_eq_true, decide_eq_true_eq, and_self]

/-- A Q-sentence `q` holds at `(a, b)` in world `R` iff `q = realizedQSentence R a b`. -/
theorem qSentence_iff_eq_realizedQSentence (R : I_P → E → E → Prop)
    (q : QSentenceIndex I_P) (a b : E) :
    qSentence R q a b ↔ q = realizedQSentence R a b := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ qSentence_realizedQSentence R a b⟩
  ext r : 1
  have hr := h r
  rw [signedLiteral_iff_eq_true, signedLiteral_iff_eq_true] at hr
  exact Prod.ext (Bool.eq_iff_iff.mpr (hr.1.trans decide_eq_true_iff.symm))
    (Bool.eq_iff_iff.mpr (hr.2.trans decide_eq_true_iff.symm))

/-- Every ordered pair of entities `(a, b)` satisfies a unique Q-sentence in any world `R`. -/
theorem existsUnique_qSentence (R : I_P → E → E → Prop) (a b : E) :
    ∃! q : QSentenceIndex I_P, qSentence R q a b :=
  ⟨realizedQSentence R a b, qSentence_realizedQSentence R a b,
    fun q hq ↦ (qSentence_iff_eq_realizedQSentence R q a b).mp hq⟩

/-- For a finite predicate set $\mathcal{I}_P$, there are $4^{|\mathcal{I}_P|}$ Q-sentence
indices (`main.tex:124`). -/
theorem natCard_qSentenceIndex [Finite I_P] :
    Nat.card (QSentenceIndex I_P) = 4 ^ Nat.card I_P := by
  classical
  have _ : Fintype I_P := Fintype.ofFinite I_P
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]

/-- Index type of attributive constituents $C_z(x)$, assigning a polarity $\delta_i \in \{+1, -1\}$
to each Q-sentence index $i \in \mathcal{I}_{\mathcal{Q}}$ (Definition 2, `main.tex:127-134`). -/
abbrev AttributiveIndex (I_P : Type u) : Type u := QSentenceIndex I_P → Bool

/-- **Definition 2 (Attributive Constituent, Eq. 1, `main.tex:127-134`)**:
$C_z(x) = \bigwedge_{i \in \mathcal{I}_{\mathcal{Q}}} \delta_i ((\exists b)\, Q_i(x, b))$. -/
def attributiveConstituent (R : I_P → E → E → Prop) (z : AttributiveIndex I_P) (x : E) : Prop :=
  ∀ q : QSentenceIndex I_P, signedLiteral (z q) (∃ b : E, qSentence R q x b)

/-- Definitional unfolding of `attributiveConstituent`. -/
theorem attributiveConstituent_iff (R : I_P → E → E → Prop)
    (z : AttributiveIndex I_P) (x : E) :
    attributiveConstituent R z x ↔
      ∀ q : QSentenceIndex I_P, signedLiteral (z q) (∃ b : E, qSentence R q x b) :=
  Iff.rfl

/-- The unique attributive constituent index realized by entity `x` in world `R`. -/
noncomputable def realizedAttributive (R : I_P → E → E → Prop) (x : E) : AttributiveIndex I_P :=
  by classical exact fun q ↦ decide (∃ b : E, qSentence R q x b)

/-- Definitional unfolding of `realizedAttributive`. -/
theorem realizedAttributive_def (R : I_P → E → E → Prop) (x : E) :
    realizedAttributive R x =
      by classical exact fun q ↦ decide (∃ b : E, qSentence R q x b) := by rfl

/-- Entity `x` satisfies its realized attributive constituent `realizedAttributive R x`. -/
theorem attributiveConstituent_realizedAttributive (R : I_P → E → E → Prop) (x : E) :
    attributiveConstituent R (realizedAttributive R x) x := by
  classical
  intro q
  simp only [realizedAttributive, signedLiteral_iff_eq_true, decide_eq_true_eq]

/-- An attributive constituent `z` holds at `x` in world `R` iff `z = realizedAttributive R x`. -/
theorem attributiveConstituent_iff_eq_realizedAttributive (R : I_P → E → E → Prop)
    (z : AttributiveIndex I_P) (x : E) :
    attributiveConstituent R z x ↔ z = realizedAttributive R x := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ attributiveConstituent_realizedAttributive R x⟩
  ext q
  have hq := (signedLiteral_iff_eq_true (z q) (∃ b : E, qSentence R q x b)).mp (h q)
  exact Bool.eq_iff_iff.mpr (hq.trans decide_eq_true_iff.symm)

/-- Every entity `x : E` satisfies a unique attributive constituent in any world `R`. -/
theorem existsUnique_attributiveConstituent (R : I_P → E → E → Prop) (x : E) :
    ∃! z : AttributiveIndex I_P, attributiveConstituent R z x :=
  ⟨realizedAttributive R x, attributiveConstituent_realizedAttributive R x,
    fun z hz ↦ (attributiveConstituent_iff_eq_realizedAttributive R z x).mp hz⟩

/-- For a finite predicate set $\mathcal{I}_P$, there are $2^{4^{|\mathcal{I}_P|}}$ attributive
constituent indices (`main.tex:144`). -/
theorem natCard_attributiveIndex [Finite I_P] :
    Nat.card (AttributiveIndex I_P) = 2 ^ (4 ^ Nat.card I_P) := by
  classical
  have _ : Fintype I_P := Fintype.ofFinite I_P
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]

/-- Index type $\mathcal{I}_{\mathcal{C}}$ of constituents over $\mathcal{I}_P$: finite subsets of
attributive constituents (Definition 3, `main.tex:148-155`). -/
abbrev ConstituentIndex (I_P : Type u) : Type u := Finset (AttributiveIndex I_P)

/-- Width $w = |C|$ of a constituent $C \in \mathcal{I}_{\mathcal{C}}$ (`main.tex:150-154`). -/
def constituentWidth (C : ConstituentIndex I_P) : ℕ := C.card

/-- Definitional unfolding of `constituentWidth`. -/
theorem constituentWidth_def (C : ConstituentIndex I_P) : constituentWidth C = C.card := by rfl

/-- Positive-polarity part of Definition 3 (Eq. 2, `main.tex:148-155`):
$\bigwedge_{C_A \in C} (\exists x_1)\, C_A(x_1)$, asserting that every attributive constituent in
`C` (those with $\delta_{k, C_A} = +1$) is instantiated by some entity $x \in \mathbf{E}$. -/
def conjunctiveConstituent (R : I_P → E → E → Prop) (C : ConstituentIndex I_P) : Prop :=
  ∀ z ∈ C, ∃ x : E, attributiveConstituent R z x

/-- Definitional unfolding of `conjunctiveConstituent`. -/
theorem conjunctiveConstituent_iff (R : I_P → E → E → Prop) (C : ConstituentIndex I_P) :
    conjunctiveConstituent R C ↔ ∀ z ∈ C, ∃ x : E, attributiveConstituent R z x :=
  Iff.rfl

/-- **Definition 3 (Constituent of width $w$, Eq. 2, `main.tex:148-161`)**: constituent $C$ holds
in world $R$ when $C$ is the exact set of attributive constituents instantiated in $R$, i.e.,
$\bigwedge_{z \in C} (\exists x, C_z(x)) \land \forall x, \bigvee_{z \in C} C_z(x)$, equivalent to
the signed-polarity conjunction of Eq. 2. -/
def constituentHolds (R : I_P → E → E → Prop) (C : ConstituentIndex I_P) : Prop :=
  conjunctiveConstituent R C ∧ ∀ x : E, ∀ z : AttributiveIndex I_P,
    attributiveConstituent R z x → z ∈ C

/-- Definitional unfolding of `constituentHolds`. -/
theorem constituentHolds_iff (R : I_P → E → E → Prop) (C : ConstituentIndex I_P) :
    constituentHolds R C ↔
      conjunctiveConstituent R C ∧
        ∀ x : E, ∀ z : AttributiveIndex I_P, attributiveConstituent R z x → z ∈ C :=
  Iff.rfl

/-- Exact equivalence between `constituentHolds` and the signed-polarity conjunction of
Definition 3 (Eq. 2, `main.tex:148-161`): every attributive constituent in `C` is instantiated
($\delta_{k, C_A} = +1$) and every attributive constituent outside `C` is not instantiated
($\delta_{k, C_A} = -1$). -/
theorem constituentHolds_iff_polarity (R : I_P → E → E → Prop) (C : ConstituentIndex I_P) :
    constituentHolds R C ↔
      ∀ z : AttributiveIndex I_P,
        (z ∈ C → ∃ x : E, attributiveConstituent R z x) ∧
        (z ∉ C → ¬ ∃ x : E, attributiveConstituent R z x) := by
  constructor
  · intro ⟨h1, h2⟩ z
    exact ⟨fun hz ↦ h1 z hz, fun hnz ⟨x, hx⟩ ↦ hnz (h2 x z hx)⟩
  · intro h
    refine ⟨fun z hz ↦ (h z).1 hz, fun x z hz ↦ ?_⟩
    by_contra hnz
    exact (h z).2 hnz ⟨x, hz⟩

/-- Cardinality of the constituent index set:
$|\mathcal{I}_{\mathcal{C}}| = 2^{2^{4^{|\mathbf{P}|}}}$ (`main.tex:163`). -/
theorem natCard_constituentIndex [Finite I_P] :
    Nat.card (ConstituentIndex I_P) = 2 ^ (2 ^ (4 ^ Nat.card I_P)) := by
  classical
  have _ : Fintype I_P := Fintype.ofFinite I_P
  rw [Nat.card_eq_fintype_card, Fintype.card_finset, ← Nat.card_eq_fintype_card,
    natCard_attributiveIndex]

/-- A constituent `constituentHolds R C` (Definition 3) entails its positive-polarity conjunction
`conjunctiveConstituent R C`. -/
theorem constituentHolds.to_conjunctiveConstituent {R : I_P → E → E → Prop}
    {C : ConstituentIndex I_P} (h : constituentHolds R C) : conjunctiveConstituent R C := h.1

/-- The unique constituent `worldConstituent R` realized by world `R` over a finite predicate set
`I_P`. -/
noncomputable def worldConstituent [Finite I_P] (R : I_P → E → E → Prop) :
    ConstituentIndex I_P := by
  classical
  have _ : Fintype I_P := Fintype.ofFinite I_P
  exact Finset.univ.filter fun z ↦ ∃ x : E, attributiveConstituent R z x

/-- Membership in `worldConstituent R` iff some entity satisfies `z`. -/
@[simp, grind =]
theorem mem_worldConstituent_iff [Finite I_P] (R : I_P → E → E → Prop)
    (z : AttributiveIndex I_P) :
    z ∈ worldConstituent R ↔ ∃ x : E, attributiveConstituent R z x := by
  classical
  have _ : Fintype I_P := Fintype.ofFinite I_P
  simp [worldConstituent]

/-- The conjunctive constituent `conjunctiveConstituent R C` holds iff `C ⊆ worldConstituent R`. -/
theorem conjunctiveConstituent_iff_subset_worldConstituent [Finite I_P]
    (R : I_P → E → E → Prop) (C : ConstituentIndex I_P) :
    conjunctiveConstituent R C ↔ C ⊆ worldConstituent R := by
  simp [conjunctiveConstituent, Finset.subset_iff]

/-- Every world `R` satisfies its own constituent `worldConstituent R`. -/
theorem constituentHolds_worldConstituent [Finite I_P] (R : I_P → E → E → Prop) :
    constituentHolds R (worldConstituent R) :=
  ⟨fun z hz ↦ (mem_worldConstituent_iff R z).mp hz,
    fun x z hz ↦ (mem_worldConstituent_iff R z).mpr ⟨x, hz⟩⟩

/-- A full constituent `C` holds in world `R` iff `C = worldConstituent R`. -/
theorem constituentHolds_iff_eq_worldConstituent [Finite I_P]
    (R : I_P → E → E → Prop) (C : ConstituentIndex I_P) :
    constituentHolds R C ↔ C = worldConstituent R := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ constituentHolds_worldConstituent R⟩
  ext z; rw [mem_worldConstituent_iff]
  exact ⟨fun hz ↦ h1 z hz, fun ⟨x, hx⟩ ↦ h2 x z hx⟩

/-- The constituents $\{C^{w,k} \in \mathcal{C}\}$ partition the space of worlds: every world `R`
satisfies a unique constituent (`main.tex:165`). -/
theorem existsUnique_constituentHolds [Finite I_P] (R : I_P → E → E → Prop) :
    ∃! C : ConstituentIndex I_P, constituentHolds R C :=
  ⟨worldConstituent R, constituentHolds_worldConstituent R,
    fun C hC ↦ (constituentHolds_iff_eq_worldConstituent R C).mp hC⟩

/-- When the entity domain `E` is nonempty, the realized constituent of any world `R` has positive
width $w \ge 1$. -/
theorem constituentWidth_worldConstituent_pos [Finite I_P] [Nonempty E]
    (R : I_P → E → E → Prop) :
    0 < constituentWidth (worldConstituent R) := by
  classical
  rcases ‹Nonempty E› with ⟨x₀⟩
  rw [constituentWidth_def, Finset.card_pos]
  exact ⟨realizedAttributive R x₀,
    (mem_worldConstituent_iff R _).mpr ⟨x₀, attributiveConstituent_realizedAttributive R x₀⟩⟩

private theorem realize_if_not {α : Type*} {k : ℕ} (R : I_P → E → E → Prop)
    (pol : Bool) (φ : (binaryRelLanguage I_P).BoundedFormula α k) (v : α → E) (xs : Fin k → E) :
    relFormulaRealize R (if pol then φ else ∼φ) v xs ↔
      signedLiteral pol (relFormulaRealize R φ v xs) := by
  let _ := relWorldStructure R
  cases pol <;> simp [signedLiteral, relFormulaRealize_iff]

/-- Syntactic bounded formula $Q_q(v_0, v_1)$ over `binaryRelLanguage I_P` with two bound
variables corresponding to Q-sentence index `q` (Definition 1, `main.tex:104-112`). -/
noncomputable def qSentenceFormula [Fintype I_P] (q : QSentenceIndex I_P) :
    (binaryRelLanguage I_P).BoundedFormula Empty 2 :=
  BoundedFormula.listInf
    ((Finset.univ : Finset I_P).toList.map fun (r : I_P) ↦
      let fwd := (show (binaryRelLanguage I_P).Relations 2 from r).boundedFormula₂
        (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
      let bwd := (show (binaryRelLanguage I_P).Relations 2 from r).boundedFormula₂
        (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))
      (if (q r).1 then fwd else ∼fwd) ⊓ (if (q r).2 then bwd else ∼bwd))

/-- Definitional unfolding of `qSentenceFormula`. -/
theorem qSentenceFormula_def [Fintype I_P] (q : QSentenceIndex I_P) :
    qSentenceFormula q =
      BoundedFormula.listInf
        ((Finset.univ : Finset I_P).toList.map fun (r : I_P) ↦
          let fwd := (show (binaryRelLanguage I_P).Relations 2 from r).boundedFormula₂
            (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
          let bwd := (show (binaryRelLanguage I_P).Relations 2 from r).boundedFormula₂
            (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))
          (if (q r).1 then fwd else ∼fwd) ⊓ (if (q r).2 then bwd else ∼bwd)) :=
  by rfl

/-- Realizing `qSentenceFormula q` at bound pair `![a, b]` holds iff `qSentence R q a b`. -/
theorem realize_qSentenceFormula [Fintype I_P] (R : I_P → E → E → Prop)
    (q : QSentenceIndex I_P) (a b : E) :
    relFormulaRealize R (qSentenceFormula q) Empty.elim ![a, b] ↔ qSentence R q a b := by
  let _ := relWorldStructure R
  rw [relFormulaRealize_iff, qSentenceFormula_def, BoundedFormula.realize_listInf]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun r ↦ ?_
  rw [BoundedFormula.realize_inf, ← relFormulaRealize_iff, ← relFormulaRealize_iff,
    realize_if_not, realize_if_not, realize_rel₂_bin R r 0 1, realize_rel₂_bin R r 1 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Syntactic bounded formula $C_z(v_0)$ over `binaryRelLanguage I_P` with one bound variable
corresponding to attributive constituent index `z` (Definition 2, Eq. 1, `main.tex:127-134`). -/
noncomputable def attributiveConstituentFormula [Fintype I_P] (z : AttributiveIndex I_P) :
    (binaryRelLanguage I_P).BoundedFormula Empty 1 :=
  let _ := Classical.decEq I_P
  BoundedFormula.listInf
    ((Finset.univ : Finset (QSentenceIndex I_P)).toList.map fun q ↦
      if z q then (qSentenceFormula q).ex else ∼(qSentenceFormula q).ex)

/-- Definitional unfolding of `attributiveConstituentFormula`. -/
theorem attributiveConstituentFormula_def [Fintype I_P] (z : AttributiveIndex I_P) :
    attributiveConstituentFormula z =
      let _ := Classical.decEq I_P
      BoundedFormula.listInf
        ((Finset.univ : Finset (QSentenceIndex I_P)).toList.map fun q ↦
          if z q then (qSentenceFormula q).ex else ∼(qSentenceFormula q).ex) :=
  by rfl

/-- Realizing `attributiveConstituentFormula z` at bound entity `![x]` holds iff
`attributiveConstituent R z x`. -/
theorem realize_attributiveConstituentFormula [Fintype I_P] (R : I_P → E → E → Prop)
    (z : AttributiveIndex I_P) (x : E) :
    relFormulaRealize R (attributiveConstituentFormula z) Empty.elim ![x] ↔
      attributiveConstituent R z x := by
  let _ := relWorldStructure R
  let _ := Classical.decEq I_P
  rw [relFormulaRealize_iff, attributiveConstituentFormula_def, BoundedFormula.realize_listInf]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun q ↦ ?_
  rw [← relFormulaRealize_iff, realize_if_not, relFormulaRealize_iff, BoundedFormula.realize_ex]
  cases z q <;> simp only [signedLiteral_false, signedLiteral_true, not_iff_not] <;>
    exact exists_congr fun b ↦ by
      rw [fin_snoc_one, ← relFormulaRealize_iff, realize_qSentenceFormula]

/-- Realizing the existential closure `(attributiveConstituentFormula z).ex` holds iff some entity
`x : E` satisfies `attributiveConstituent R z x`. -/
theorem relSentenceRealize_ex_attributiveConstituentFormula [Fintype I_P]
    (R : I_P → E → E → Prop) (z : AttributiveIndex I_P) :
    relSentenceRealize R (attributiveConstituentFormula z).ex ↔
      ∃ x : E, attributiveConstituent R z x := by
  rw [relSentenceRealize_ex]
  exact exists_congr fun x ↦ realize_attributiveConstituentFormula R z x

/-- Syntactic positive-polarity conjunction $\bigwedge_{z \in C} \exists x, C_z(x)$ over
`binaryRelLanguage I_P`, forming the positive-polarity part of Definition 3 (Eq. 2,
`main.tex:148-155`). -/
noncomputable def conjunctiveConstituentSentence [Fintype I_P] (C : ConstituentIndex I_P) :
    (binaryRelLanguage I_P).Sentence :=
  BoundedFormula.listInf (C.toList.map fun z ↦ (attributiveConstituentFormula z).ex)

/-- Definitional unfolding of `conjunctiveConstituentSentence`. -/
theorem conjunctiveConstituentSentence_def [Fintype I_P] (C : ConstituentIndex I_P) :
    conjunctiveConstituentSentence C =
      BoundedFormula.listInf (C.toList.map fun z ↦ (attributiveConstituentFormula z).ex) :=
  by rfl

/-- Realizing `conjunctiveConstituentSentence C` holds iff `conjunctiveConstituent R C`. -/
theorem relSentenceRealize_conjunctiveConstituentSentence [Fintype I_P]
    (R : I_P → E → E → Prop) (C : ConstituentIndex I_P) :
    relSentenceRealize R (conjunctiveConstituentSentence C) ↔ conjunctiveConstituent R C := by
  rw [conjunctiveConstituentSentence_def, relSentenceRealize_listInf]
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · intro h z hz
    exact (relSentenceRealize_ex_attributiveConstituentFormula R z).mp (h _ ⟨z, hz, rfl⟩)
  · rintro h φ ⟨z, hz, rfl⟩
    exact (relSentenceRealize_ex_attributiveConstituentFormula R z).mpr (h z hz)

/-- **Definition 3 (Syntactic constituent sentence, Eq. 2, `main.tex:148-161`)**:
full Hintikka constituent sentence
$\bigwedge_{z \in C} (\exists x, C_z(x)) \land \forall x, \bigvee_{z \in C} C_z(x)$ over
`binaryRelLanguage I_P`, equivalent to the signed-polarity conjunction of Eq. 2. -/
noncomputable def constituentSentence [Fintype I_P] (C : ConstituentIndex I_P) :
    (binaryRelLanguage I_P).Sentence :=
  conjunctiveConstituentSentence C ⊓
    (BoundedFormula.listSup (C.toList.map attributiveConstituentFormula)).all

/-- Definitional unfolding of `constituentSentence`. -/
theorem constituentSentence_def [Fintype I_P] (C : ConstituentIndex I_P) :
    constituentSentence C =
      conjunctiveConstituentSentence C ⊓
        (BoundedFormula.listSup (C.toList.map attributiveConstituentFormula)).all :=
  by rfl

/-- Realizing `constituentSentence C` holds iff `constituentHolds R C`. -/
theorem relSentenceRealize_constituentSentence [Fintype I_P]
    (R : I_P → E → E → Prop) (C : ConstituentIndex I_P) :
    relSentenceRealize R (constituentSentence C) ↔ constituentHolds R C := by
  let _ := relWorldStructure R
  rw [constituentSentence_def, relSentenceRealize_inf,
    relSentenceRealize_conjunctiveConstituentSentence, relSentenceRealize_all, constituentHolds_iff]
  refine and_congr_right fun _ ↦ ?_
  have hall : (∀ x : E, relFormulaRealize R
      (BoundedFormula.listSup (C.toList.map attributiveConstituentFormula)) Empty.elim ![x]) ↔
      ∀ x : E, ∃ z ∈ C, attributiveConstituent R z x := by
    refine forall_congr' fun x ↦ ?_
    rw [relFormulaRealize_iff, BoundedFormula.realize_listSup]
    simp only [List.mem_map, Finset.mem_toList, exists_exists_and_eq_and]
    exact exists_congr fun z ↦ and_congr_right fun _ ↦ by
      rw [← relFormulaRealize_iff, realize_attributiveConstituentFormula]
  rw [hall]
  refine ⟨fun h x z hz ↦ ?_, fun h x ↦ ⟨realizedAttributive R x, ?_, ?_⟩⟩
  · rcases h x with ⟨z', hz', hzx'⟩
    rwa [(existsUnique_attributiveConstituent R x).unique hz hzx']
  · exact h x _ (attributiveConstituent_realizedAttributive R x)
  · exact attributiveConstituent_realizedAttributive R x

end FOLHierarchy

section Theorem1Representation

universe u v

variable {I_P : Type u} {E : Type v}

/-- A semantic statement (FOL sentence evaluation predicate) over worlds `(I_P, E)`. -/
abbrev WorldStatement (I_P : Type u) (E : Type v) : Type (max u v) :=
  (I_P → E → E → Prop) → Prop

/-- Semantic entailment $m_1 \models m_2$ over all relational worlds on `(I_P, E)`. -/
def entails (m₁ m₂ : WorldStatement I_P E) : Prop := ∀ R : I_P → E → E → Prop, m₁ R → m₂ R

/-- Definitional unfolding of `entails`. -/
theorem entails_iff (m₁ m₂ : WorldStatement I_P E) :
    entails m₁ m₂ ↔ ∀ R : I_P → E → E → Prop, m₁ R → m₂ R := Iff.rfl

/-- Logical equivalence $m_1 \equiv m_2$ over all relational worlds on `(I_P, E)`. -/
def equivStatement (m₁ m₂ : WorldStatement I_P E) : Prop := ∀ R : I_P → E → E → Prop, m₁ R ↔ m₂ R

/-- Definitional unfolding of `equivStatement`. -/
theorem equivStatement_iff (m₁ m₂ : WorldStatement I_P E) :
    equivStatement m₁ m₂ ↔ ∀ R : I_P → E → E → Prop, m₁ R ↔ m₂ R := Iff.rfl

/-- A world statement `m` belongs to the Hintikka constituent algebra (`IsConstituentDetermined m`)
if its truth value depends only on the constituent `worldConstituent R` realized in world `R`. -/
def IsConstituentDetermined [Finite I_P] (m : WorldStatement I_P E) : Prop :=
  ∀ R₁ R₂ : I_P → E → E → Prop, worldConstituent R₁ = worldConstituent R₂ → (m R₁ ↔ m R₂)

/-- Definitional unfolding of `IsConstituentDetermined`. -/
theorem isConstituentDetermined_iff [Finite I_P] (m : WorldStatement I_P E) :
    IsConstituentDetermined m ↔
      ∀ R₁ R₂ : I_P → E → E → Prop, worldConstituent R₁ = worldConstituent R₂ → (m R₁ ↔ m R₂) :=
  Iff.rfl

/-- Every positive-polarity constituent conjunction `conjunctiveConstituent · C` is constituent
determined. -/
theorem isConstituentDetermined_conjunctiveConstituent [Finite I_P] (C : ConstituentIndex I_P) :
    IsConstituentDetermined (fun R : I_P → E → E → Prop ↦ conjunctiveConstituent R C) := by
  intro R₁ R₂ hEq; dsimp only
  rw [conjunctiveConstituent_iff_subset_worldConstituent,
    conjunctiveConstituent_iff_subset_worldConstituent, hEq]

/-- Every full constituent `constituentHolds · C` is constituent determined. -/
theorem isConstituentDetermined_constituentHolds [Finite I_P] (C : ConstituentIndex I_P) :
    IsConstituentDetermined (fun R : I_P → E → E → Prop ↦ constituentHolds R C) := by
  intro R₁ R₂ hEq; dsimp only
  rw [constituentHolds_iff_eq_worldConstituent, constituentHolds_iff_eq_worldConstituent, hEq]

/-- Syntactic Hintikka constituent fragment of `(binaryRelLanguage I_P).Sentence`: Boolean
combinations generated by existential attributive constituent sentences
`(attributiveConstituentFormula z).ex` and full constituent sentences `constituentSentence C`. -/
inductive IsConstituentFragment [Fintype I_P] : (binaryRelLanguage I_P).Sentence → Prop
  /-- Existential closure of an attributive constituent formula. -/
  | exAttributive (z : AttributiveIndex I_P) :
      IsConstituentFragment (attributiveConstituentFormula z).ex
  /-- Full Hintikka constituent sentence. -/
  | constituent (C : ConstituentIndex I_P) :
      IsConstituentFragment (constituentSentence C)
  /-- Falsum sentence `⊥`. -/
  | bot : IsConstituentFragment ⊥
  /-- Verum sentence `⊤`. -/
  | top : IsConstituentFragment ⊤
  /-- Negation `∼φ`. -/
  | not {φ : (binaryRelLanguage I_P).Sentence} :
      IsConstituentFragment φ → IsConstituentFragment (∼φ)
  /-- Conjunction `φ ⊓ ψ`. -/
  | inf {φ ψ : (binaryRelLanguage I_P).Sentence} :
      IsConstituentFragment φ → IsConstituentFragment ψ → IsConstituentFragment (φ ⊓ ψ)
  /-- Disjunction `φ ⊔ ψ`. -/
  | sup {φ ψ : (binaryRelLanguage I_P).Sentence} :
      IsConstituentFragment φ → IsConstituentFragment ψ → IsConstituentFragment (φ ⊔ ψ)
  /-- Implication `φ.imp ψ`. -/
  | imp {φ ψ : (binaryRelLanguage I_P).Sentence} :
      IsConstituentFragment φ → IsConstituentFragment ψ → IsConstituentFragment (φ.imp ψ)

/-- Closure of `IsConstituentFragment` under biimplication `φ.iff ψ`. -/
theorem IsConstituentFragment.iff [Fintype I_P] {φ ψ : (binaryRelLanguage I_P).Sentence}
    (hφ : IsConstituentFragment φ) (hψ : IsConstituentFragment ψ) :
    IsConstituentFragment (φ.iff ψ) := (hφ.imp hψ).inf (hψ.imp hφ)

/-- Closure of `IsConstituentFragment` under finite list conjunction `listInf`. -/
theorem IsConstituentFragment.listInf [Fintype I_P] {fs : List (binaryRelLanguage I_P).Sentence}
    (hfs : ∀ φ ∈ fs, IsConstituentFragment φ) :
    IsConstituentFragment (BoundedFormula.listInf fs) := by
  induction fs with
  | nil => exact .top
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).inf (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem φ hψ))

/-- Closure of `IsConstituentFragment` under finite list disjunction `listSup`. -/
theorem IsConstituentFragment.listSup [Fintype I_P] {fs : List (binaryRelLanguage I_P).Sentence}
    (hfs : ∀ φ ∈ fs, IsConstituentFragment φ) :
    IsConstituentFragment (BoundedFormula.listSup fs) := by
  induction fs with
  | nil => exact .bot
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).sup (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem φ hψ))

/-- Every positive-polarity constituent sentence `conjunctiveConstituentSentence C` belongs to
`IsConstituentFragment`. -/
theorem IsConstituentFragment.conjunctiveConstituentSentence [Fintype I_P]
    (C : ConstituentIndex I_P) : IsConstituentFragment (conjunctiveConstituentSentence C) := by
  rw [conjunctiveConstituentSentence_def]
  exact .listInf fun _ hφ ↦ by rcases List.mem_map.mp hφ with ⟨z, _, rfl⟩; exact .exAttributive z

/-- Every syntactic sentence in `IsConstituentFragment` has constituent-determined semantics
(`IsConstituentDetermined`). -/
theorem IsConstituentFragment.isConstituentDetermined [Fintype I_P]
    {φ : (binaryRelLanguage I_P).Sentence} (hφ : IsConstituentFragment φ) :
    IsConstituentDetermined (fun R : I_P → E → E → Prop ↦ relSentenceRealize R φ) := by
  intro R₁ R₂ hEq; dsimp only
  induction hφ with
  | exAttributive z =>
    rw [relSentenceRealize_ex_attributiveConstituentFormula,
      relSentenceRealize_ex_attributiveConstituentFormula,
      ← mem_worldConstituent_iff, ← mem_worldConstituent_iff, hEq]
  | constituent C =>
    rw [relSentenceRealize_constituentSentence, relSentenceRealize_constituentSentence,
      constituentHolds_iff_eq_worldConstituent, constituentHolds_iff_eq_worldConstituent, hEq]
  | bot =>
    simp only [relSentenceRealize_eq_formulaRealize, relFormulaRealize_iff,
      BoundedFormula.realize_bot]
  | top => rw [relSentenceRealize_top, relSentenceRealize_top]
  | not _ ih =>
    rw [relSentenceRealize_iff, relSentenceRealize_iff,
      @Sentence.realize_not _ _ (relWorldStructure R₁),
      @Sentence.realize_not _ _ (relWorldStructure R₂)]
    exact not_congr ih
  | inf _ _ ih₁ ih₂ => rw [relSentenceRealize_inf, relSentenceRealize_inf, ih₁, ih₂]
  | sup _ _ ih₁ ih₂ =>
    rw [relSentenceRealize_iff, relSentenceRealize_iff,
      @Sentence.realize_sup _ _ (relWorldStructure R₁),
      @Sentence.realize_sup _ _ (relWorldStructure R₂)]
    exact or_congr ih₁ ih₂
  | imp _ _ ih₁ ih₂ =>
    rw [relSentenceRealize_iff, relSentenceRealize_iff,
      @Sentence.realize_imp _ _ (relWorldStructure R₁),
      @Sentence.realize_imp _ _ (relWorldStructure R₂)]
    exact imp_congr ih₁ ih₂

/-- Semantic counterpart of Theorem 1 (Eq. 3, `main.tex:175-188`): any constituent-determined
statement `m` is equivalent to the disjunction of all constituents `C` that semantically entail
`m` ($C^{w,k} \models m$). -/
theorem fol_representation_in_infinite_world_semantic [Finite I_P]
    {m : WorldStatement I_P E} (hm : IsConstituentDetermined m) :
    equivStatement m (fun R ↦ ∃ C : ConstituentIndex I_P,
      entails (fun R' ↦ constituentHolds R' C) m ∧ constituentHolds R C) := by
  refine fun R ↦ ⟨fun hmR ↦ ⟨worldConstituent R, fun R' hR' ↦ ?_,
      constituentHolds_worldConstituent R⟩, fun ⟨_, hEnt, hCR⟩ ↦ hEnt R hCR⟩
  exact (hm R' R ((constituentHolds_iff_eq_worldConstituent R' _).mp hR').symm).mpr hmR

/-- Exact semantic-to-syntactic form of Theorem 1 (`main.tex:175-188`, Eq. 3): any closed sentence
$\varphi$ whose realization is constituent determined (`IsConstituentDetermined`) is logically
equivalent to the finite syntactic disjunction `listSup (cs.map constituentSentence)` of
depth-2 constituent sentences $C^{w,k}$ entailing $\varphi$. -/
theorem fol_representation_in_infinite_world_of_isConstituentDetermined [Fintype I_P]
    {φ : (binaryRelLanguage I_P).Sentence}
    (hφ : IsConstituentDetermined (fun R : I_P → E → E → Prop ↦ relSentenceRealize R φ)) :
    ∃ cs : List (ConstituentIndex I_P),
      (∀ C ∈ cs, ∀ R' : I_P → E → E → Prop,
        relSentenceRealize R' (constituentSentence C) → relSentenceRealize R' φ) ∧
      ∀ R : I_P → E → E → Prop,
        relSentenceRealize R φ ↔
          relSentenceRealize R (BoundedFormula.listSup (cs.map constituentSentence)) := by
  classical
  let cs : List (ConstituentIndex I_P) :=
    ((Finset.univ : Finset (ConstituentIndex I_P)).filter fun C ↦
      ∀ R' : I_P → E → E → Prop,
        relSentenceRealize R' (constituentSentence C) → relSentenceRealize R' φ).toList
  refine ⟨cs, fun C hC ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hC)).2, fun R ↦ ?_⟩
  rw [relSentenceRealize_listSup]; simp only [List.mem_map]
  refine ⟨fun hR ↦ ⟨constituentSentence (worldConstituent R), ⟨worldConstituent R, ?_, rfl⟩,
      (relSentenceRealize_constituentSentence R _).mpr (constituentHolds_worldConstituent R)⟩,
    fun ⟨_, ⟨C, hC, rfl⟩, hCR⟩ ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hC)).2 R hCR⟩
  rw [Finset.mem_toList, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun R' hR' ↦ ?_⟩
  rw [relSentenceRealize_constituentSentence, constituentHolds_iff_eq_worldConstituent] at hR'
  exact (hφ R' R hR'.symm).mpr hR

/-- **Theorem 1 (Distributive Normal Forms of General Sentences in FOL, `main.tex:175-188`,
Eq. 3)**:
Any sentence $\varphi$ in the syntactic Hintikka constituent fragment `IsConstituentFragment` is
logically equivalent to the finite syntactic disjunction `listSup (cs.map constituentSentence)` of
constituent sentences $C^{w,k}$ entailing $\varphi$ ($C^{w,k} \models \varphi$):
$$\varphi \equiv \bigvee_{C^{w,k} \in \mathcal{C} : C^{w,k} \models \varphi} C^{w,k}.$$ -/
theorem fol_representation_in_infinite_world [Fintype I_P]
    {φ : (binaryRelLanguage I_P).Sentence} (hφ : IsConstituentFragment φ) :
    ∃ cs : List (ConstituentIndex I_P),
      (∀ C ∈ cs, ∀ R' : I_P → E → E → Prop,
        relSentenceRealize R' (constituentSentence C) → relSentenceRealize R' φ) ∧
      ∀ R : I_P → E → E → Prop,
        relSentenceRealize R φ ↔
          relSentenceRealize R (BoundedFormula.listSup (cs.map constituentSentence)) :=
  fol_representation_in_infinite_world_of_isConstituentDetermined hφ.isConstituentDetermined

/-- Exact necessity-and-sufficiency characterization of Theorem 1 (`main.tex:175-188`, Eq. 3) for
depth-2 constituents: a closed sentence $\varphi$ is equivalent over `(I_P, E)` to a finite
disjunction of depth-2 constituent sentences if and only if its realization is constituent
determined (`IsConstituentDetermined`). -/
theorem fol_representation_in_infinite_world_iff [Fintype I_P]
    (φ : (binaryRelLanguage I_P).Sentence) :
    IsConstituentDetermined (fun R : I_P → E → E → Prop ↦ relSentenceRealize R φ) ↔
      ∃ cs : List (ConstituentIndex I_P),
        (∀ C ∈ cs, ∀ R' : I_P → E → E → Prop,
          relSentenceRealize R' (constituentSentence C) → relSentenceRealize R' φ) ∧
        ∀ R : I_P → E → E → Prop,
          relSentenceRealize R φ ↔
            relSentenceRealize R (BoundedFormula.listSup (cs.map constituentSentence)) := by
  refine ⟨fol_representation_in_infinite_world_of_isConstituentDetermined, fun ⟨cs, _, hEq⟩ ↦ ?_⟩
  have hDet : IsConstituentDetermined
      (fun R : I_P → E → E → Prop ↦
        relSentenceRealize R (BoundedFormula.listSup (cs.map constituentSentence))) :=
    (IsConstituentFragment.listSup fun _ h ↦ by
      rcases List.mem_map.mp h with ⟨C, _, rfl⟩; exact .constituent C).isConstituentDetermined
  intro R₁ R₂ hW; dsimp only
  rw [hEq R₁, hEq R₂]
  exact hDet R₁ R₂ hW

/-- Syntactic first-order sentence asserting existence of a reflexive loop `∃ x, R x x` over
`binaryRelLanguage Unit`. -/
def reflexiveLoopSentence : (binaryRelLanguage Unit).Sentence :=
  ((show (binaryRelLanguage Unit).Relations 2 from ()).boundedFormula₂
    (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))).ex

/-- Definitional unfolding of `reflexiveLoopSentence`. -/
theorem reflexiveLoopSentence_def :
    reflexiveLoopSentence =
      ((show (binaryRelLanguage Unit).Relations 2 from ()).boundedFormula₂
        (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))).ex := by rfl

/-- Realizing `reflexiveLoopSentence` in world `R` holds iff `∃ x : E, R () x x`. -/
theorem relSentenceRealize_reflexiveLoopSentence (R : Unit → E → E → Prop) :
    relSentenceRealize R reflexiveLoopSentence ↔ ∃ x : E, R () x x := by
  let _ := relWorldStructure R; rw [reflexiveLoopSentence_def, relSentenceRealize_ex]
  exact exists_congr fun x ↦ by rw [relFormulaRealize_iff, BoundedFormula.realize_rel₂]; rfl

private theorem realizedAttributive_unit_eq_of_symm {R₁ R₂ : Unit → ℕ → ℕ → Prop}
    (hSym₁ : ∀ x y, R₁ () x y → R₁ () y x) (hSym₂ : ∀ x y, R₂ () x y → R₂ () y x)
    (hEdge₁ : ∀ x, ∃ b, R₁ () x b) (hEdge₂ : ∀ x, ∃ b, R₂ () x b)
    (hNon₁ : ∀ x, ∃ b, ¬ R₁ () x b) (hNon₂ : ∀ x, ∃ b, ¬ R₂ () x b) :
    worldConstituent R₁ = worldConstituent R₂ := by
  have aux (R : Unit → ℕ → ℕ → Prop) (hSym : ∀ x y, R () x y → R () y x)
      (hEdge : ∀ x, ∃ b, R () x b) (hNon : ∀ x, ∃ b, ¬ R () x b)
      (x : ℕ) (q : QSentenceIndex Unit) : (∃ b, qSentence R q x b) ↔ (q ()).1 = (q ()).2 := by
    cases h1 : (q ()).1 <;> cases h2 : (q ()).2 <;>
      simp only [qSentence_iff, h1, h2, Unique.forall_iff, PUnit.default_eq_unit,
        signedLiteral_false, signedLiteral_true, Bool.false_eq_true, Bool.true_eq_false,
        eq_self, iff_true, iff_false, not_exists, not_and, not_not]
    · exact (hNon x).imp fun b hb ↦ ⟨hb, fun h ↦ hb (hSym b x h)⟩
    · exact fun b h₁ h₂ ↦ h₁ (hSym b x h₂)
    · exact fun b h₁ ↦ hSym x b h₁
    · exact (hEdge x).imp fun b hb ↦ ⟨hb, hSym x b hb⟩
  have hAttr (x : ℕ) : realizedAttributive R₁ x = realizedAttributive R₂ x := by
    ext q; rw [Bool.eq_iff_iff]
    have ha₁ :=
      (signedLiteral_iff_eq_true _ _).mp (attributiveConstituent_realizedAttributive R₁ x q)
    have ha₂ :=
      (signedLiteral_iff_eq_true _ _).mp (attributiveConstituent_realizedAttributive R₂ x q)
    rw [ha₁, ha₂, aux R₁ hSym₁ hEdge₁ hNon₁ x q, aux R₂ hSym₂ hEdge₂ hNon₂ x q]
  ext z
  simp only [mem_worldConstituent_iff, attributiveConstituent_iff_eq_realizedAttributive, hAttr]

/-- **First syntactic counterexample to unrestricted Theorem 1 (`main.tex:175-188`, Eq. 3)**:
the FOL sentence $\varphi_{\mathrm{refl}} = \exists x\, R(x, x)$ separates two relational worlds
$R_1, R_2$ on $\mathbf{E} = \mathbb{N}$ (`Infinite ℕ`) that realize the exact same depth-2 Hintikka
constituent `worldConstituent R₁ = worldConstituent R₂`. Consequently, $\varphi_{\mathrm{refl}}$
is not equivalent to any disjunction of depth-2 constituent sentences. -/
theorem theorem1_reflexive_loop_not_constituent_representable :
    Infinite ℕ ∧
      ∃ R₁ R₂ : Unit → ℕ → ℕ → Prop,
        worldConstituent R₁ = worldConstituent R₂ ∧
        relSentenceRealize R₁ reflexiveLoopSentence ∧
        ¬ relSentenceRealize R₂ reflexiveLoopSentence ∧
        (∀ S : Finset (ConstituentIndex Unit),
          ¬ ∀ R : Unit → ℕ → ℕ → Prop,
            relSentenceRealize R reflexiveLoopSentence ↔
              relSentenceRealize R
                (BoundedFormula.listSup (S.toList.map constituentSentence))) := by
  let R₁ : Unit → ℕ → ℕ → Prop := fun _ x y ↦ (x + y) % 2 = 1 ∨ (x = 0 ∧ y = 0)
  let R₂ : Unit → ℕ → ℕ → Prop := fun _ x y ↦ (x + y) % 2 = 1
  have h1 : relSentenceRealize R₁ reflexiveLoopSentence :=
    (relSentenceRealize_reflexiveLoopSentence R₁).mpr ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  have h2 : ¬ relSentenceRealize R₂ reflexiveLoopSentence := by
    rw [relSentenceRealize_reflexiveLoopSentence]; rintro ⟨x, hx⟩; dsimp only [R₂] at hx; omega
  have hWC : worldConstituent R₁ = worldConstituent R₂ :=
    realizedAttributive_unit_eq_of_symm
      (fun x y h ↦ by dsimp only [R₁] at h ⊢; omega) (fun x y h ↦ by dsimp only [R₂] at h ⊢; omega)
      (fun x ↦ ⟨x + 1, Or.inl (by omega)⟩) (fun x ↦ ⟨x + 1, by dsimp only [R₂]; omega⟩)
      (fun x ↦ ⟨x + 2, by dsimp only [R₁]; omega⟩) (fun x ↦ ⟨x + 2, by dsimp only [R₂]; omega⟩)
  refine ⟨inferInstance, R₁, R₂, hWC, h1, h2, fun S hEqv ↦ ?_⟩
  have hFrag : IsConstituentFragment (BoundedFormula.listSup (S.toList.map constituentSentence)) :=
    .listSup fun _ hφ ↦ by rcases List.mem_map.mp hφ with ⟨C, _, rfl⟩; exact .constituent C
  exact h2 ((hEqv R₂).mpr ((hFrag.isConstituentDetermined (E := ℕ) R₁ R₂ hWC).mp ((hEqv R₁).mp h1)))

/-- `reflexiveLoopSentence` does not belong to `IsConstituentFragment`. -/
theorem not_isConstituentFragment_reflexiveLoopSentence :
    ¬ IsConstituentFragment reflexiveLoopSentence := fun hFrag ↦ by
  obtain ⟨_, R₁, R₂, hWC, h1, h2, _⟩ := theorem1_reflexive_loop_not_constituent_representable
  exact h2 ((hFrag.isConstituentDetermined (E := ℕ) R₁ R₂ hWC).mp h1)

/-- Syntactic first-order sentence asserting existence of a directed 3-cycle
`∃ x y z, R x y ∧ R y z ∧ R z x` over `binaryRelLanguage Unit`. -/
def triangleSentence : (binaryRelLanguage Unit).Sentence :=
  let r₂ : (binaryRelLanguage Unit).Relations 2 := ()
  let v (k : Fin 3) : (binaryRelLanguage Unit).Term (Empty ⊕ Fin 3) := Term.var (Sum.inr k)
  ((r₂.boundedFormula₂ (v 0) (v 1) ⊓ r₂.boundedFormula₂ (v 1) (v 2)) ⊓
    r₂.boundedFormula₂ (v 2) (v 0)).ex.ex.ex

/-- Definitional unfolding of `triangleSentence`. -/
theorem triangleSentence_def :
    triangleSentence =
      let r₂ : (binaryRelLanguage Unit).Relations 2 := ()
      let v (k : Fin 3) : (binaryRelLanguage Unit).Term (Empty ⊕ Fin 3) := Term.var (Sum.inr k)
      ((r₂.boundedFormula₂ (v 0) (v 1) ⊓ r₂.boundedFormula₂ (v 1) (v 2)) ⊓
        r₂.boundedFormula₂ (v 2) (v 0)).ex.ex.ex := by rfl

/-- Realizing `triangleSentence` in world `R` holds iff
`∃ x y z : E, R () x y ∧ R () y z ∧ R () z x`. -/
theorem relSentenceRealize_triangleSentence (R : Unit → E → E → Prop) :
    relSentenceRealize R triangleSentence ↔ ∃ x y z : E, R () x y ∧ R () y z ∧ R () z x := by
  let _ := relWorldStructure R; rw [triangleSentence_def, relSentenceRealize_ex]
  refine exists_congr fun x ↦ ?_; rw [relFormulaRealize_iff, BoundedFormula.realize_ex]
  refine exists_congr fun y ↦ ?_; rw [BoundedFormula.realize_ex]
  refine exists_congr fun z ↦ ?_
  rw [fin_snoc_one, fin_snoc_two, BoundedFormula.realize_inf, BoundedFormula.realize_inf]
  exact and_assoc

/-- **Second syntactic counterexample to unrestricted Theorem 1 (`main.tex:175-188`, Eq. 3)**:
the triangle sentence $\varphi_{\mathrm{tri}} = \exists x\, y\, z\, (R(x, y) \land R(y, z) \land
R(z, x))$ separates disjoint triangles $R_{\mathrm{tri}}$ from disjoint 4-cycles
$R_{C_4}$ on $\mathbf{E} = \mathbb{N}$ (`Infinite ℕ`)—both irreflexive and symmetric—while
`worldConstituent R_tri = worldConstituent R_c4`. Thus $\varphi_{\mathrm{tri}}$ is not
equivalent to any disjunction of depth-2 constituents even over irreflexive symmetric worlds. -/
theorem theorem1_triangle_not_constituent_representable :
    Infinite ℕ ∧
      ∃ R_tri R_c4 : Unit → ℕ → ℕ → Prop,
        (∀ x : ℕ, ¬ R_tri () x x) ∧
        (∀ x y : ℕ, R_tri () x y → R_tri () y x) ∧
        (∀ x : ℕ, ¬ R_c4 () x x) ∧
        (∀ x y : ℕ, R_c4 () x y → R_c4 () y x) ∧
        worldConstituent R_tri = worldConstituent R_c4 ∧
        relSentenceRealize R_tri triangleSentence ∧
        ¬ relSentenceRealize R_c4 triangleSentence ∧
        (∀ S : Finset (ConstituentIndex Unit),
          ¬ ∀ R : Unit → ℕ → ℕ → Prop,
            (∀ x : ℕ, ¬ R () x x) → (∀ x y : ℕ, R () x y → R () y x) →
            (relSentenceRealize R triangleSentence ↔
              relSentenceRealize R
                (BoundedFormula.listSup (S.toList.map constituentSentence)))) := by
  let R_tri : Unit → ℕ → ℕ → Prop := fun _ x y ↦ x / 3 = y / 3 ∧ x ≠ y
  let R_c4 : Unit → ℕ → ℕ → Prop := fun _ x y ↦ x / 4 = y / 4 ∧ (x + y) % 2 = 1
  have hTri_irrefl : ∀ x : ℕ, ¬ R_tri () x x := fun x hx ↦ hx.2 rfl
  have hTri_symm : ∀ x y : ℕ, R_tri () x y → R_tri () y x := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
  have hC4_irrefl : ∀ x : ℕ, ¬ R_c4 () x x := by intro x hx; dsimp only [R_c4] at hx; omega
  have hC4_symm : ∀ x y : ℕ, R_c4 () x y → R_c4 () y x := by
    intro x y h; dsimp only [R_c4] at h ⊢; omega
  have hTri_sat : relSentenceRealize R_tri triangleSentence :=
    (relSentenceRealize_triangleSentence R_tri).mpr ⟨0, 1, 2, by simp [R_tri]⟩
  have hC4_unsat : ¬ relSentenceRealize R_c4 triangleSentence := by
    rw [relSentenceRealize_triangleSentence]; rintro ⟨x, y, z, hxy, hyz, hzx⟩
    dsimp only [R_c4] at hxy hyz hzx; omega
  have hWC : worldConstituent R_tri = worldConstituent R_c4 :=
    realizedAttributive_unit_eq_of_symm hTri_symm hC4_symm
      (fun x ↦ ⟨3 * (x / 3) + (x + 1) % 3, by dsimp only [R_tri]; omega⟩)
      (fun x ↦ ⟨4 * (x / 4) + (x + 1) % 4, by dsimp only [R_c4]; omega⟩)
      (fun x ↦ ⟨x, hTri_irrefl x⟩) (fun x ↦ ⟨x, hC4_irrefl x⟩)
  refine ⟨inferInstance, R_tri, R_c4, hTri_irrefl, hTri_symm, hC4_irrefl, hC4_symm, hWC,
    hTri_sat, hC4_unsat, fun S hEqv ↦ ?_⟩
  have hFrag : IsConstituentFragment (BoundedFormula.listSup (S.toList.map constituentSentence)) :=
    .listSup fun _ hφ ↦ by rcases List.mem_map.mp hφ with ⟨C, _, rfl⟩; exact .constituent C
  exact hC4_unsat ((hEqv R_c4 hC4_irrefl hC4_symm).mpr
    ((hFrag.isConstituentDetermined (E := ℕ) R_tri R_c4 hWC).mp
      ((hEqv R_tri hTri_irrefl hTri_symm).mp hTri_sat)))

/-- `triangleSentence` does not belong to `IsConstituentFragment`. -/
theorem not_isConstituentFragment_triangleSentence :
    ¬ IsConstituentFragment triangleSentence := fun hFrag ↦ by
  obtain ⟨_, R_tri, R_c4, _, _, _, _, hWC, h1, h2, _⟩ :=
    theorem1_triangle_not_constituent_representable
  exact h2 ((hFrag.isConstituentDetermined (E := ℕ) R_tri R_c4 hWC).mp h1)

end Theorem1Representation

section InductiveProbabilityAndContInfo

universe u v

variable {I_P : Type u} {E : Type v}

/-- **Appendix C (Sentence event, `main.tex:478-482`)**:
$[\varphi] := \{\mathcal{M} \in \Omega : \mathcal{M} \models \varphi\}$, the set of binary
relational worlds on `(I_P, E)` realizing the closed FOL sentence `φ`. -/
def sentenceEvent (φ : (binaryRelLanguage I_P).Sentence) : Set (I_P → E → E → Prop) :=
  {R | relSentenceRealize R φ}

/-- Membership in `sentenceEvent φ` holds iff world `R` realizes sentence `φ`. -/
@[simp, grind =]
theorem mem_sentenceEvent_iff (φ : (binaryRelLanguage I_P).Sentence)
    (R : I_P → E → E → Prop) :
    R ∈ sentenceEvent φ ↔ relSentenceRealize R φ :=
  Iff.rfl

/-- The verum sentence `⊤` determines the full outcome space `Set.univ`. -/
@[simp]
theorem sentenceEvent_top :
    sentenceEvent (E := E) (⊤ : (binaryRelLanguage I_P).Sentence) = Set.univ := by
  ext R
  simp [mem_sentenceEvent_iff]

/-- The falsum sentence `⊥` determines the empty event `∅`. -/
@[simp]
theorem sentenceEvent_bot :
    sentenceEvent (E := E) (⊥ : (binaryRelLanguage I_P).Sentence) = ∅ := by
  ext R
  let _ := relWorldStructure R
  simp [mem_sentenceEvent_iff]

/-- Negation corresponds to set complement: $[\neg \varphi] = [\varphi]^c$ (`main.tex:482`). -/
@[simp]
theorem sentenceEvent_not (φ : (binaryRelLanguage I_P).Sentence) :
    sentenceEvent (E := E) (∼φ) = (sentenceEvent (E := E) φ)ᶜ := by
  ext R
  let _ := relWorldStructure R
  simp [mem_sentenceEvent_iff]

/-- Conjunction corresponds to set intersection: $[\varphi \land \psi] = [\varphi] \cap [\psi]$. -/
@[simp]
theorem sentenceEvent_inf (φ ψ : (binaryRelLanguage I_P).Sentence) :
    sentenceEvent (E := E) (φ ⊓ ψ) = sentenceEvent (E := E) φ ∩ sentenceEvent (E := E) ψ := by
  ext R
  simp [mem_sentenceEvent_iff]

/-- Disjunction corresponds to set union: $[\varphi \lor \psi] = [\varphi] \cup [\psi]$. -/
@[simp]
theorem sentenceEvent_sup (φ ψ : (binaryRelLanguage I_P).Sentence) :
    sentenceEvent (E := E) (φ ⊔ ψ) = sentenceEvent (E := E) φ ∪ sentenceEvent (E := E) ψ := by
  ext R
  let _ := relWorldStructure R
  simp [mem_sentenceEvent_iff]

/-- Distinct constituents determine pairwise disjoint events in the model space
(`main.tex:165, 187`). -/
theorem pairwise_disjoint_sentenceEvent_constituent [Fintype I_P] :
    Pairwise (Function.onFun Disjoint fun C : ConstituentIndex I_P ↦
      sentenceEvent (E := E) (constituentSentence C)) := by
  intro C₁ C₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro R h₁ h₂
  rw [mem_sentenceEvent_iff, relSentenceRealize_constituentSentence,
    constituentHolds_iff_eq_worldConstituent] at h₁ h₂
  exact hne (h₁.trans h₂.symm)

/-- Constituent events cover the entire model space: $\bigcup_{C \in \mathcal{C}} [C] = \Omega$
(`main.tex:165, 187`). -/
theorem iUnion_sentenceEvent_constituent [Fintype I_P] :
    (⋃ C : ConstituentIndex I_P, sentenceEvent (E := E) (constituentSentence C)) = Set.univ := by
  ext R
  simp only [Set.mem_iUnion, mem_sentenceEvent_iff, relSentenceRealize_constituentSentence,
    Set.mem_univ, iff_true]
  exact ⟨worldConstituent R, constituentHolds_worldConstituent R⟩

/-- **Appendix C (Sentence probability, `main.tex:482`)**:
$\Pr(\varphi) := \mu([\varphi])$, the real-valued measure assigned by `μ` to the event
`sentenceEvent φ`. -/
noncomputable def sentenceProb [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ : (binaryRelLanguage I_P).Sentence) : ℝ :=
  μ.real (sentenceEvent φ)

/-- Definitional unfolding of `sentenceProb`. -/
theorem sentenceProb_def [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ : (binaryRelLanguage I_P).Sentence) :
    sentenceProb μ φ = μ.real (sentenceEvent φ) := by rfl

/-- Nonnegativity of `sentenceProb`: $0 \le \Pr(\varphi)$. -/
theorem sentenceProb_nonneg [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ : (binaryRelLanguage I_P).Sentence) :
    0 ≤ sentenceProb μ φ :=
  ENNReal.toReal_nonneg

/-- Upper bound $\Pr(\varphi) \le 1$ for any probability measure `μ`. -/
theorem sentenceProb_le_one [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsProbabilityMeasure μ]
    (φ : (binaryRelLanguage I_P).Sentence) :
    sentenceProb μ φ ≤ 1 :=
  MeasureTheory.measureReal_le_one

/-- For a probability measure `μ`, $\Pr(\top) = 1$. -/
@[simp]
theorem sentenceProb_top [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsProbabilityMeasure μ] :
    sentenceProb μ (⊤ : (binaryRelLanguage I_P).Sentence) = 1 := by
  rw [sentenceProb_def, sentenceEvent_top, MeasureTheory.probReal_univ]

/-- For any measure `μ`, $\Pr(\bot) = 0$. -/
@[simp]
theorem sentenceProb_bot [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) :
    sentenceProb μ (⊥ : (binaryRelLanguage I_P).Sentence) = 0 := by
  simp [sentenceProb_def, sentenceEvent_bot, MeasureTheory.measureReal_def]

/-- **Appendix C complement identity (`main.tex:482`)**:
for a probability measure `μ` and measurable sentence event $[\varphi]$,
$\Pr(\neg \varphi) = 1 - \Pr(\varphi)$. -/
theorem sentenceProb_not [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsProbabilityMeasure μ]
    (φ : (binaryRelLanguage I_P).Sentence)
    (hφ : MeasurableSet (sentenceEvent (E := E) φ)) :
    sentenceProb μ (∼φ) = 1 - sentenceProb μ φ := by
  have h := MeasureTheory.probReal_add_probReal_compl (μ := μ) hφ
  rw [sentenceProb_def, sentenceProb_def, sentenceEvent_not]
  linarith

/-- **Appendix C inclusion–exclusion identity (`main.tex:482`)**:
for a finite measure `μ` and measurable sentence events $[\varphi], [\psi]$,
$\Pr(\varphi \lor \psi) = \Pr(\varphi) + \Pr(\psi) - \Pr(\varphi \land \psi)$. -/
theorem sentenceProb_sup [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsFiniteMeasure μ]
    (φ ψ : (binaryRelLanguage I_P).Sentence)
    (hφ : MeasurableSet (sentenceEvent (E := E) φ))
    (hψ : MeasurableSet (sentenceEvent (E := E) ψ)) :
    sentenceProb μ (φ ⊔ ψ) =
      sentenceProb μ φ + sentenceProb μ ψ - sentenceProb μ (φ ⊓ ψ) := by
  rw [sentenceProb_def, sentenceProb_def, sentenceProb_def, sentenceProb_def,
    sentenceEvent_sup, sentenceEvent_inf]
  have h1e : μ (sentenceEvent (E := E) φ ∪ sentenceEvent (E := E) ψ) =
      μ (sentenceEvent (E := E) φ) +
        μ (sentenceEvent (E := E) ψ \ sentenceEvent (E := E) φ) := by
    rw [← Set.union_sdiff_self,
      MeasureTheory.measure_union disjoint_sdiff_self_right (hψ.diff hφ)]
  have h2e : μ (sentenceEvent (E := E) ψ ∩ sentenceEvent (E := E) φ) +
      μ (sentenceEvent (E := E) ψ \ sentenceEvent (E := E) φ) =
      μ (sentenceEvent (E := E) ψ) :=
    MeasureTheory.measure_inter_add_sdiff (sentenceEvent (E := E) ψ) hφ
  have h1 : μ.real (sentenceEvent (E := E) φ ∪ sentenceEvent (E := E) ψ) =
      μ.real (sentenceEvent (E := E) φ) +
        μ.real (sentenceEvent (E := E) ψ \ sentenceEvent (E := E) φ) := by
    simp only [MeasureTheory.measureReal_def, h1e]
    exact ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)
  have h2 : μ.real (sentenceEvent (E := E) ψ ∩ sentenceEvent (E := E) φ) +
      μ.real (sentenceEvent (E := E) ψ \ sentenceEvent (E := E) φ) =
      μ.real (sentenceEvent (E := E) ψ) := by
    simp only [MeasureTheory.measureReal_def, ← h2e]
    exact (ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _)
      (MeasureTheory.measure_ne_top μ _)).symm
  rw [Set.inter_comm] at h2
  linarith

/-- Finite set of constituents $C \in \mathcal{C}$ semantically entailing sentence `φ`
($C \models \varphi$) over entity domain `E` (Theorem 1, `main.tex:187, 208`). -/
noncomputable def entailingConstituents [Fintype I_P]
    (φ : (binaryRelLanguage I_P).Sentence) : Finset (ConstituentIndex I_P) := by
  classical
  exact Finset.univ.filter fun C ↦
    ∀ R : I_P → E → E → Prop,
      relSentenceRealize R (constituentSentence C) → relSentenceRealize R φ

/-- Membership characterization of `entailingConstituents φ`. -/
theorem mem_entailingConstituents_iff [Fintype I_P]
    (φ : (binaryRelLanguage I_P).Sentence) (C : ConstituentIndex I_P) :
    C ∈ entailingConstituents (E := E) φ ↔
      ∀ R : I_P → E → E → Prop,
        relSentenceRealize R (constituentSentence C) → relSentenceRealize R φ := by
  classical
  simp [entailingConstituents]

/-- For any sentence `φ` in the Hintikka constituent fragment `IsConstituentFragment`, its model
event is the disjoint union of the events of all entailing constituents (`main.tex:187, 208`). -/
theorem sentenceEvent_eq_biUnion_entailingConstituents [Fintype I_P]
    {φ : (binaryRelLanguage I_P).Sentence} (hφ : IsConstituentFragment φ) :
    sentenceEvent (E := E) φ =
      ⋃ C ∈ entailingConstituents (E := E) φ,
        sentenceEvent (E := E) (constituentSentence C) := by
  ext R
  simp only [mem_sentenceEvent_iff, Set.mem_iUnion, exists_prop, mem_entailingConstituents_iff]
  refine ⟨fun hR ↦ ⟨worldConstituent R, fun R' hR' ↦ ?_,
      (relSentenceRealize_constituentSentence R _).mpr (constituentHolds_worldConstituent R)⟩,
    fun ⟨_, hEnt, hCR⟩ ↦ hEnt R hCR⟩
  rw [relSentenceRealize_constituentSentence, constituentHolds_iff_eq_worldConstituent] at hR'
  exact (hφ.isConstituentDetermined R' R hR'.symm).mpr hR

/-- **Definition 4 (Inductive Logical Probability, Eq. 4, `main.tex:192-197`)**:
$$c(\varphi, e) = p(\varphi \mid e) = \frac{p(\varphi \land e)}{p(e)},$$
defined from the sentence probability measure `sentenceProb μ`. -/
noncomputable def inductiveLogicalProb [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ e : (binaryRelLanguage I_P).Sentence) : ℝ :=
  sentenceProb μ (φ ⊓ e) / sentenceProb μ e

/-- Definitional unfolding of `inductiveLogicalProb`. -/
theorem inductiveLogicalProb_def [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ e : (binaryRelLanguage I_P).Sentence) :
    inductiveLogicalProb μ φ e = sentenceProb μ (φ ⊓ e) / sentenceProb μ e := by rfl

/-- Nonnegativity of `inductiveLogicalProb`: $0 \le c(\varphi, e)$. -/
theorem inductiveLogicalProb_nonneg [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ e : (binaryRelLanguage I_P).Sentence) :
    0 ≤ inductiveLogicalProb μ φ e := by
  rw [inductiveLogicalProb_def]
  exact div_nonneg (sentenceProb_nonneg μ _) (sentenceProb_nonneg μ _)

/-- Upper bound $c(\varphi, e) \le 1$ for any finite measure `μ`. -/
theorem inductiveLogicalProb_le_one [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsFiniteMeasure μ]
    (φ e : (binaryRelLanguage I_P).Sentence) :
    inductiveLogicalProb μ φ e ≤ 1 := by
  rw [inductiveLogicalProb_def]
  refine div_le_one_of_le₀ ?_ (sentenceProb_nonneg μ e)
  rw [sentenceProb_def, sentenceProb_def, sentenceEvent_inf, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def]
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _)
    (MeasureTheory.measure_mono Set.inter_subset_right)

/-- Monotonicity of `inductiveLogicalProb` under semantic entailment: if $\varphi \models \psi$,
then $c(\varphi, e) \le c(\psi, e)$. -/
theorem inductiveLogicalProb_mono [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsFiniteMeasure μ]
    {φ ψ : (binaryRelLanguage I_P).Sentence} (e : (binaryRelLanguage I_P).Sentence)
    (h : ∀ R : I_P → E → E → Prop, relSentenceRealize R φ → relSentenceRealize R ψ) :
    inductiveLogicalProb μ φ e ≤ inductiveLogicalProb μ ψ e := by
  rw [inductiveLogicalProb_def, inductiveLogicalProb_def]
  refine div_le_div_of_nonneg_right ?_ (sentenceProb_nonneg μ e)
  rw [sentenceProb_def, sentenceProb_def, sentenceEvent_inf, sentenceEvent_inf,
    MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _)
    (MeasureTheory.measure_mono fun R hR ↦ ⟨h R hR.1, hR.2⟩)

/-- **Constituent measure $\mathcal{P}_I$ normalization (`main.tex:199-206`)**:
for any finite measure `μ` and measurable evidence sentence `e` with $p(e) \ne 0$, the inductive
logical probabilities of all constituents sum to $1$:
$$\sum_{C^{w,k} \in \mathcal{C}} c(C^{w,k}, e) = 1.$$ -/
theorem sum_inductiveLogicalProb_constituent_eq_one [Fintype I_P]
    [Fintype (ConstituentIndex I_P)] [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsFiniteMeasure μ]
    (e : (binaryRelLanguage I_P).Sentence)
    (hC : ∀ C : ConstituentIndex I_P,
      MeasurableSet (sentenceEvent (E := E) (constituentSentence C)))
    (he : MeasurableSet (sentenceEvent (E := E) e))
    (hpe : sentenceProb μ e ≠ 0) :
    ∑ C : ConstituentIndex I_P, inductiveLogicalProb μ (constituentSentence C) e = 1 := by
  simp_rw [inductiveLogicalProb_def]
  rw [← Finset.sum_div]
  have hsum : ∑ C : ConstituentIndex I_P, sentenceProb μ (constituentSentence C ⊓ e) =
      sentenceProb μ e := by
    simp_rw [sentenceProb_def, sentenceEvent_inf, MeasureTheory.measureReal_def]
    rw [← ENNReal.toReal_sum (fun C _ ↦ MeasureTheory.measure_ne_top μ _),
      ← MeasureTheory.measure_biUnion_finset (s := Finset.univ)]
    · simp only [Finset.mem_univ, Set.iUnion_true]
      rw [← Set.iUnion_inter, iUnion_sentenceEvent_constituent, Set.univ_inter]
    · intro C₁ _ C₂ _ hne
      exact (pairwise_disjoint_sentenceEvent_constituent hne).mono
        Set.inter_subset_left Set.inter_subset_left
    · exact fun C _ ↦ (hC C).inter he
  rw [hsum, div_self hpe]

/-- **Hypothesis probability via Theorem 1 (`main.tex:208`)**:
for any sentence `φ` in `IsConstituentFragment`, its inductive logical probability given evidence
`e` is the sum of the constituent probabilities over all constituents entailing `φ`:
$$c(\varphi, e) = \sum_{C \in \mathcal{C} : C \models \varphi} c(C, e).$$ -/
theorem inductiveLogicalProb_eq_sum_entailingConstituents [Fintype I_P]
    [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsFiniteMeasure μ]
    {φ : (binaryRelLanguage I_P).Sentence} (hφ : IsConstituentFragment φ)
    (e : (binaryRelLanguage I_P).Sentence)
    (hC : ∀ C : ConstituentIndex I_P,
      MeasurableSet (sentenceEvent (E := E) (constituentSentence C)))
    (he : MeasurableSet (sentenceEvent (E := E) e)) :
    inductiveLogicalProb μ φ e =
      ∑ C ∈ entailingConstituents (E := E) φ, inductiveLogicalProb μ (constituentSentence C) e := by
  simp_rw [inductiveLogicalProb_def]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [sentenceProb_def, sentenceEvent_inf, MeasureTheory.measureReal_def]
  rw [← ENNReal.toReal_sum (fun C _ ↦ MeasureTheory.measure_ne_top μ _),
    sentenceEvent_eq_biUnion_entailingConstituents hφ, Set.iUnion₂_inter,
    MeasureTheory.measure_biUnion_finset]
  · intro C₁ _ C₂ _ hne
    exact (pairwise_disjoint_sentenceEvent_constituent hne).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact fun C _ ↦ (hC C).inter he

/-- **Definition 5 (Cont-Information from probability, Eq. 5, `main.tex:214-220`)**:
$\mathrm{cont}(\varphi; e) = 1 - p(\varphi \mid e)$. -/
def contInfoOfProb (p : ℝ) : ℝ := 1 - p

/-- Definitional unfolding of `contInfoOfProb`. -/
theorem contInfoOfProb_def (p : ℝ) : contInfoOfProb p = 1 - p := by rfl

/-- **Definition 5 (Cont-Information, Eq. 5, `main.tex:214-220`)**:
$\mathrm{cont}(\varphi; e) := 1 - c(\varphi, e) = 1 - p(\varphi \mid e)$. -/
noncomputable def contInfo [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ e : (binaryRelLanguage I_P).Sentence) : ℝ :=
  1 - inductiveLogicalProb μ φ e

/-- Definitional unfolding of `contInfo`. -/
theorem contInfo_def [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ e : (binaryRelLanguage I_P).Sentence) :
    contInfo μ φ e = 1 - inductiveLogicalProb μ φ e := by rfl

/-- `contInfo` coincides with `contInfoOfProb` applied to `inductiveLogicalProb`. -/
theorem contInfo_eq_contInfoOfProb [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ e : (binaryRelLanguage I_P).Sentence) :
    contInfo μ φ e = contInfoOfProb (inductiveLogicalProb μ φ e) := by rfl

/-- Complementarity identity $c(\varphi, e) + \mathrm{cont}(\varphi; e) = 1$. -/
@[simp, grind =]
theorem inductiveLogicalProb_add_contInfo [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ e : (binaryRelLanguage I_P).Sentence) :
    inductiveLogicalProb μ φ e + contInfo μ φ e = 1 := by
  rw [contInfo_def]; ring

/-- Nonnegativity of `contInfo`: $0 \le \mathrm{cont}(\varphi; e)$ for any finite measure `μ`. -/
theorem contInfo_nonneg [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsFiniteMeasure μ]
    (φ e : (binaryRelLanguage I_P).Sentence) :
    0 ≤ contInfo μ φ e := by
  rw [contInfo_def]; linarith [inductiveLogicalProb_le_one μ φ e]

/-- Upper bound $\mathrm{cont}(\varphi; e) \le 1$. -/
theorem contInfo_le_one [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (φ e : (binaryRelLanguage I_P).Sentence) :
    contInfo μ φ e ≤ 1 := by
  rw [contInfo_def]; linarith [inductiveLogicalProb_nonneg μ φ e]

/-- Anti-monotonicity of `contInfo`: if $\varphi \models \psi$, then
$\mathrm{cont}(\psi; e) \le \mathrm{cont}(\varphi; e)$. -/
theorem contInfo_anti [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop)) [MeasureTheory.IsFiniteMeasure μ]
    {φ ψ : (binaryRelLanguage I_P).Sentence} (e : (binaryRelLanguage I_P).Sentence)
    (h : ∀ R : I_P → E → E → Prop, relSentenceRealize R φ → relSentenceRealize R ψ) :
    contInfo μ ψ e ≤ contInfo μ φ e := by
  rw [contInfo_def, contInfo_def]; linarith [inductiveLogicalProb_mono μ e h]

/-- Number of observations in `obs` satisfying the confirmation predicate `confirm`. -/
noncomputable def confirmingCount {Obs : Type*} (confirm : Obs → Prop) (obs : List Obs) : ℕ :=
  by classical exact obs.countP (fun o ↦ decide (confirm o))

/-- Definitional unfolding of `confirmingCount`. -/
theorem confirmingCount_def {Obs : Type*} (confirm : Obs → Prop) (obs : List Obs) :
    confirmingCount confirm obs =
      by classical exact obs.countP (fun o ↦ decide (confirm o)) := by rfl

/-- Congruence for `confirmingCount` when confirmation predicates agree on `obs`. -/
theorem confirmingCount_congr {Obs : Type*} {p q : Obs → Prop} {obs : List Obs}
    (hpq : ∀ o ∈ obs, p o ↔ q o) :
    confirmingCount p obs = confirmingCount q obs := by
  classical
  exact List.countP_congr fun o ho ↦ by simp only [decide_eq_true_eq, hpq o ho]

/-- Evaluation of `confirmingCount` for a decidable predicate `p`. -/
theorem confirmingCount_eq_countP {Obs : Type*} (p : Obs → Prop) [DecidablePred p]
    (obs : List Obs) :
    confirmingCount p obs = obs.countP (fun o ↦ decide (p o)) := by
  classical
  exact List.countP_congr fun o _ ↦ by simp only [decide_eq_true_eq]

/-- Empty observation list has confirming count `0`. -/
@[simp, grind =]
theorem confirmingCount_nil {Obs : Type*} (confirm : Obs → Prop) :
    confirmingCount confirm [] = 0 := by classical simp [confirmingCount]

/-- Prepending a confirming observation increases `confirmingCount` by `1`. -/
theorem confirmingCount_cons_pos {Obs : Type*} {confirm : Obs → Prop} {o : Obs}
    (h : confirm o) (obs : List Obs) :
    confirmingCount confirm (o :: obs) = confirmingCount confirm obs + 1 :=
  by classical simp [confirmingCount, h]

/-- Prepending a non-confirming observation leaves `confirmingCount` unchanged. -/
theorem confirmingCount_cons_neg {Obs : Type*} {confirm : Obs → Prop} {o : Obs}
    (h : ¬ confirm o) (obs : List Obs) :
    confirmingCount confirm (o :: obs) = confirmingCount confirm obs :=
  by classical simp [confirmingCount, h]

/-- Confirming count never exceeds the total observation count `obs.length`. -/
theorem confirmingCount_le_length {Obs : Type*} (confirm : Obs → Prop) (obs : List Obs) :
    confirmingCount confirm obs ≤ obs.length := by classical exact List.countP_le_length

/-- Confirming counts over a finite partition of `obs` by `Fin w` disjoint predicates sum to
`obs.length`. -/
theorem sum_confirmingCount_eq_length {Obs : Type*} {w : ℕ}
    (confirm : Fin w → Obs → Prop) (obs : List Obs)
    (hpart : ∀ o ∈ obs, ∃! j : Fin w, confirm j o) :
    ∑ j : Fin w, confirmingCount (confirm j) obs = obs.length := by
  induction obs with
  | nil => simp
  | cons o obs ih =>
    rcases hpart o List.mem_cons_self with ⟨j₀, hj₀, hj₀_uniq⟩
    have hsplit : ∀ j : Fin w, confirmingCount (confirm j) (o :: obs) =
        confirmingCount (confirm j) obs + if j = j₀ then 1 else 0 := fun j ↦ by
      by_cases hjj₀ : j = j₀
      · subst hjj₀; simp [confirmingCount_cons_pos hj₀]
      · simp [confirmingCount_cons_neg (fun h ↦ hjj₀ (hj₀_uniq j h)), hjj₀]
    simp_rw [hsplit, Finset.sum_add_distrib, ih fun o' ho' ↦ hpart o' (List.mem_cons_of_mem o ho'),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, List.length_cons]

/-- Count of observed entities in `obs : List E` realizing attributive constituent `z` in
world `R` (`main.tex:127-134, 247`). -/
noncomputable def entityTypeCount {I_P : Type*} {E : Type*}
    (R : I_P → E → E → Prop) (obs : List E) (z : AttributiveIndex I_P) : ℕ :=
  confirmingCount (fun x ↦ attributiveConstituent R z x) obs

/-- Definitional unfolding of `entityTypeCount`. -/
theorem entityTypeCount_def {I_P : Type*} {E : Type*}
    (R : I_P → E → E → Prop) (obs : List E) (z : AttributiveIndex I_P) :
    entityTypeCount R obs z = confirmingCount (fun x ↦ attributiveConstituent R z x) obs := by rfl

/-- Observed entity counts for all attributive constituents in `worldConstituent R` partition
`obs` and sum to `obs.length`. -/
theorem sum_entityTypeCount_worldConstituent_eq_length {I_P : Type*} {E : Type*} [Finite I_P]
    (R : I_P → E → E → Prop) (obs : List E) :
    ∑ z ∈ worldConstituent R, entityTypeCount R obs z = obs.length := by
  classical
  induction obs with
  | nil => simp [entityTypeCount_def]
  | cons x obs ih =>
    have hz₀ : realizedAttributive R x ∈ worldConstituent R :=
      (mem_worldConstituent_iff R _).mpr ⟨x, attributiveConstituent_realizedAttributive R x⟩
    have hsplit : ∀ z ∈ worldConstituent R, entityTypeCount R (x :: obs) z =
        entityTypeCount R obs z + if z = realizedAttributive R x then 1 else 0 := fun z _ ↦ by
      rw [entityTypeCount_def, entityTypeCount_def]
      by_cases hz : z = realizedAttributive R x
      · subst hz; rw [confirmingCount_cons_pos (attributiveConstituent_realizedAttributive R x)]
        simp only [↓reduceIte]
      · rw [confirmingCount_cons_neg fun h ↦
          hz ((attributiveConstituent_iff_eq_realizedAttributive R z x).mp h)]
        simp only [hz, ↓reduceIte, Nat.add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ (h hz₀).elim, List.length_cons]

end InductiveProbabilityAndContInfo

end Papers.arxiv_2508_21755

end
