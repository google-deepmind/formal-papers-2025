module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreu Ballus Santacana, "An Incremental
   Framework for Topological Dialogue Semantics: Efficient Reasoning in Discrete Spaces",
   arXiv:2506.00615 (v2), https://arxiv.org/abs/2506.00615v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Core Definitions for Topological Dialogue Semantics

This module formalizes the core syntactic and semantic definitions of Section 3 (and the atomic
proposition alphabet of the worked example in Section 6.1) of Andreu Ballús Santacana,
*"An Incremental Framework for Topological Dialogue Semantics: Efficient Reasoning in Discrete
Spaces"* (`arXiv:2506.00615v2`).

## Main declarations

* `Papers.arxiv_2506_00615.Formula`: propositional dialogue formulas generated from atomic
  propositions by negation, conjunction, and disjunction.
* `Papers.arxiv_2506_00615.Formula.eval`: recursive semantic evaluation of formulas from an
  atomic valuation into subsets of a semantic space $X$.
* `Papers.arxiv_2506_00615.SemanticAtlas`: a semantic atlas $(X, \nu)$ interpreting formulas as
  subsets of a semantic space $X$ compatible with Boolean set operations.
* `Papers.arxiv_2506_00615.SemanticAtlas.isOpen_interp`,
  `Papers.arxiv_2506_00615.SemanticAtlas.interpOpens`: openness of interpreted formulas in the
  discrete topology $\mathcal{O}(X)$ (`TopologicalSpace.Opens X`).
* `Papers.arxiv_2506_00615.SemanticAtlas.Satisfies`,
  `Papers.arxiv_2506_00615.SemanticAtlas.IsConsistent`,
  `Papers.arxiv_2506_00615.SemanticAtlas.Entails`: point satisfaction $x \models \phi$,
  consistency $\bigcap_{\phi \in \Phi} \nu(\phi) \neq \emptyset$, and logical consequence
  $\bigcap_{\phi \in \Phi} \nu(\phi) \subseteq \nu(\psi)$.
* `Papers.arxiv_2506_00615.SemanticAtlas.utteranceFamily`,
  `Papers.arxiv_2506_00615.utteranceSet`: interpreted open-set families $S_i = \nu(U_i)$ and
  selected utterance sets $\{U_i \mid i \in \sigma\}$.
* `Papers.arxiv_2506_00615.ExampleAtom`: the two-atom alphabet $\{p, q\}$ used in the worked
  examples.

## Source correspondence

* Section 3.1: `Formula`, `Formula.eval`.
* Section 3.2: `SemanticAtlas`, `SemanticAtlas.isOpen_interp`, `SemanticAtlas.interpOpens`,
  `SemanticAtlas.ofValuation`, `SemanticAtlas.ext_atom`.
* Section 3.3: `SemanticAtlas.Satisfies`, `SemanticAtlas.IsConsistent`, `SemanticAtlas.Entails`.
* Section 3.4: `SemanticAtlas.utteranceFamily`, `utteranceSet`.
* Section 6.1: `ExampleAtom`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

namespace Papers.arxiv_2506_00615

/-! ### Propositional Dialogue Language -/

/-- The propositional dialogue language $\mathcal{L}$ generated from a type of atomic propositions
$P$ using negation ($\neg$), conjunction ($\land$), and disjunction ($\lor$). -/
inductive Formula (P : Type*) : Type _
  /-- An atomic proposition $p \in P$. -/
  | atom (p : P) : Formula P
  /-- Propositional negation $\neg \phi$. -/
  | not (φ : Formula P) : Formula P
  /-- Propositional conjunction $\phi \land \psi$. -/
  | and (φ ψ : Formula P) : Formula P
  /-- Propositional disjunction $\phi \lor \psi$. -/
  | or (φ ψ : Formula P) : Formula P
  deriving DecidableEq, Repr

namespace Formula

variable {P X : Type*}

/-- Recursive evaluation of a propositional formula in $\mathcal{L}$ under an atomic interpretation
$v : P \to \mathcal{P}(X)$. -/
def eval (v : P → Set X) : Formula P → Set X
  | .atom p => v p
  | .not φ => (eval v φ)ᶜ
  | .and φ ψ => eval v φ ∩ eval v ψ
  | .or φ ψ => eval v φ ∪ eval v ψ

theorem eval_def (v : P → Set X) (φ : Formula P) :
    eval v φ =
      match φ with
      | .atom p => v p
      | .not ψ => (eval v ψ)ᶜ
      | .and ψ₁ ψ₂ => eval v ψ₁ ∩ eval v ψ₂
      | .or ψ₁ ψ₂ => eval v ψ₁ ∪ eval v ψ₂ := by
  cases φ <;> rfl

@[simp]
theorem eval_atom (v : P → Set X) (p : P) : eval v (.atom p) = v p := by
  rfl

@[simp]
theorem eval_not (v : P → Set X) (φ : Formula P) : eval v (.not φ) = (eval v φ)ᶜ := by
  rfl

@[simp]
theorem eval_and (v : P → Set X) (φ ψ : Formula P) :
    eval v (.and φ ψ) = eval v φ ∩ eval v ψ := by
  rfl

@[simp]
theorem eval_or (v : P → Set X) (φ ψ : Formula P) :
    eval v (.or φ ψ) = eval v φ ∪ eval v ψ := by
  rfl

end Formula

/-! ### Discrete Topological Model and Semantic Atlas -/

/-- A semantic atlas $(X, \nu)$ over a semantic space $X$ and atomic propositions $P$ consists of
an interpretation map $\nu : \mathcal{L} \to \mathcal{P}(X)$ respecting conjunctions as
intersections, disjunctions as unions, and negations as set complements in $X$. -/
@[ext]
structure SemanticAtlas (P X : Type*) where
  /-- The interpretation map $\nu : \mathcal{L} \to \mathcal{P}(X)$. -/
  interp : Formula P → Set X
  /-- Conjunctions are interpreted by intersections:
  $\nu(\phi \land \psi) = \nu(\phi) \cap \nu(\psi)$. -/
  interp_and : ∀ φ ψ : Formula P, interp (.and φ ψ) = interp φ ∩ interp ψ
  /-- Disjunctions are interpreted by unions:
  $\nu(\phi \lor \psi) = \nu(\phi) \cup \nu(\psi)$. -/
  interp_or : ∀ φ ψ : Formula P, interp (.or φ ψ) = interp φ ∪ interp ψ
  /-- Negations are interpreted by complements in $X$:
  $\nu(\neg \phi) = X \setminus \nu(\phi)$. -/
  interp_not : ∀ φ : Formula P, interp (.not φ) = (interp φ)ᶜ

namespace SemanticAtlas

variable {P X : Type*}

attribute [simp] interp_and interp_or interp_not

/-- Negation is interpreted as the set difference $X \setminus \nu(\phi)$. -/
theorem interp_not_eq_diff (A : SemanticAtlas P X) (φ : Formula P) :
    A.interp (.not φ) = Set.univ \ A.interp φ := by
  rw [A.interp_not, Set.compl_eq_univ_sdiff]

/-- Every subset assigned by a semantic atlas is an open set in a discrete topological space
$X$. -/
theorem isOpen_interp [TopologicalSpace X] [DiscreteTopology X]
    (A : SemanticAtlas P X) (φ : Formula P) :
    IsOpen (A.interp φ) :=
  isOpen_discrete (A.interp φ)

/-- The open-set interpretation $\nu : \mathcal{L} \to \mathcal{O}(X)$ taking values in
`TopologicalSpace.Opens X` for a discrete semantic space $X$. -/
def interpOpens [TopologicalSpace X] [DiscreteTopology X]
    (A : SemanticAtlas P X) (φ : Formula P) : TopologicalSpace.Opens X :=
  ⟨A.interp φ, A.isOpen_interp φ⟩

theorem interpOpens_def [TopologicalSpace X] [DiscreteTopology X]
    (A : SemanticAtlas P X) (φ : Formula P) :
    A.interpOpens φ = ⟨A.interp φ, A.isOpen_interp φ⟩ := by
  rfl

@[simp]
theorem coe_interpOpens [TopologicalSpace X] [DiscreteTopology X]
    (A : SemanticAtlas P X) (φ : Formula P) :
    (A.interpOpens φ : Set X) = A.interp φ := by
  rfl

/-- The canonical semantic atlas on $X$ induced by an atomic valuation
$v : P \to \mathcal{P}(X)$. -/
def ofValuation (v : P → Set X) : SemanticAtlas P X where
  interp := Formula.eval v
  interp_and _ _ := rfl
  interp_or _ _ := rfl
  interp_not _ := rfl

theorem ofValuation_def (v : P → Set X) :
    (ofValuation v).interp = Formula.eval v := by
  rfl

@[simp]
theorem ofValuation_interp (v : P → Set X) (φ : Formula P) :
    (ofValuation v).interp φ = Formula.eval v φ := by
  rfl

/-- Every semantic atlas agrees with the recursive formula evaluation induced by its restriction
to atomic propositions. -/
theorem interp_eq_eval_atom (A : SemanticAtlas P X) (φ : Formula P) :
    A.interp φ = Formula.eval (fun p ↦ A.interp (.atom p)) φ := by
  induction φ with
  | atom p => rfl
  | not φ ih => simp [ih]
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [ihφ, ihψ]

/-- Two semantic atlases on $X$ are equal if and only if they agree on all atomic propositions. -/
theorem ext_atom {A₁ A₂ : SemanticAtlas P X}
    (h : ∀ p : P, A₁.interp (.atom p) = A₂.interp (.atom p)) :
    A₁ = A₂ := by
  ext φ x
  have hv : (fun p ↦ A₁.interp (.atom p)) = (fun p ↦ A₂.interp (.atom p)) := funext h
  rw [A₁.interp_eq_eval_atom, A₂.interp_eq_eval_atom, hv]

/-! ### Satisfaction, Consistency, and Logical Consequence -/

/-- A point $x \in X$ satisfies a formula $\phi$, written $x \models \phi$, if $x \in \nu(\phi)$. -/
def Satisfies (A : SemanticAtlas P X) (x : X) (φ : Formula P) : Prop :=
  x ∈ A.interp φ

theorem satisfies_def (A : SemanticAtlas P X) (x : X) (φ : Formula P) :
    A.Satisfies x φ = (x ∈ A.interp φ) := by
  rfl

@[simp]
theorem satisfies_iff (A : SemanticAtlas P X) (x : X) (φ : Formula P) :
    A.Satisfies x φ ↔ x ∈ A.interp φ := by
  rfl

theorem satisfies_and_iff (A : SemanticAtlas P X) (x : X) (φ ψ : Formula P) :
    A.Satisfies x (.and φ ψ) ↔ A.Satisfies x φ ∧ A.Satisfies x ψ := by
  simp [Satisfies]

theorem satisfies_or_iff (A : SemanticAtlas P X) (x : X) (φ ψ : Formula P) :
    A.Satisfies x (.or φ ψ) ↔ A.Satisfies x φ ∨ A.Satisfies x ψ := by
  simp [Satisfies]

theorem satisfies_not_iff (A : SemanticAtlas P X) (x : X) (φ : Formula P) :
    A.Satisfies x (.not φ) ↔ ¬ A.Satisfies x φ := by
  simp [Satisfies]

/-- A set of formulas $\Phi \subseteq \mathcal{L}$ is consistent in a semantic atlas $A$ if
$\bigcap_{\phi \in \Phi} \nu(\phi) \neq \emptyset$. -/
def IsConsistent (A : SemanticAtlas P X) (Φ : Set (Formula P)) : Prop :=
  (⋂ φ ∈ Φ, A.interp φ).Nonempty

theorem isConsistent_def (A : SemanticAtlas P X) (Φ : Set (Formula P)) :
    A.IsConsistent Φ = (⋂ φ ∈ Φ, A.interp φ).Nonempty := by
  rfl

@[simp]
theorem isConsistent_iff (A : SemanticAtlas P X) (Φ : Set (Formula P)) :
    A.IsConsistent Φ ↔ ∃ x : X, ∀ φ ∈ Φ, A.Satisfies x φ := by
  simp [IsConsistent, Set.Nonempty]

/-- The empty set of formulas is consistent if and only if the semantic space $X$ is nonempty. -/
theorem isConsistent_empty_iff (A : SemanticAtlas P X) :
    A.IsConsistent ∅ ↔ Nonempty X := by
  simp [IsConsistent, ← Set.nonempty_iff_univ_nonempty]

/-- A singleton formula set $\{\phi\}$ is consistent if and only if $\nu(\phi)$ is nonempty. -/
theorem isConsistent_singleton_iff (A : SemanticAtlas P X) (φ : Formula P) :
    A.IsConsistent {φ} ↔ (A.interp φ).Nonempty := by
  simp [IsConsistent]

/-- Any subset of a consistent set of formulas is consistent. -/
theorem IsConsistent.mono {A : SemanticAtlas P X} {Φ Ψ : Set (Formula P)}
    (hΨ : A.IsConsistent Ψ) (hΦΨ : Φ ⊆ Ψ) :
    A.IsConsistent Φ := by
  rcases hΨ with ⟨x, hx⟩
  exact ⟨x, Set.biInter_subset_biInter_left hΦΨ hx⟩

/-- A formula and its negation are never jointly consistent. -/
theorem not_isConsistent_pair_not (A : SemanticAtlas P X) (φ : Formula P) :
    ¬ A.IsConsistent {φ, .not φ} := by
  rw [isConsistent_iff]
  rintro ⟨x, hx⟩
  have h₁ : A.Satisfies x φ := hx φ (by simp)
  have h₂ : A.Satisfies x (.not φ) := hx (.not φ) (by simp)
  exact (satisfies_not_iff A x φ).mp h₂ h₁

/-- A set of formulas $\Phi \subseteq \mathcal{L}$ entails a formula $\psi$, written
$\Phi \models \psi$, if $\bigcap_{\phi \in \Phi} \nu(\phi) \subseteq \nu(\psi)$. -/
def Entails (A : SemanticAtlas P X) (Φ : Set (Formula P)) (ψ : Formula P) : Prop :=
  (⋂ φ ∈ Φ, A.interp φ) ⊆ A.interp ψ

theorem entails_def (A : SemanticAtlas P X) (Φ : Set (Formula P)) (ψ : Formula P) :
    A.Entails Φ ψ = ((⋂ φ ∈ Φ, A.interp φ) ⊆ A.interp ψ) := by
  rfl

@[simp]
theorem entails_iff (A : SemanticAtlas P X) (Φ : Set (Formula P)) (ψ : Formula P) :
    A.Entails Φ ψ ↔ ∀ x : X, (∀ φ ∈ Φ, A.Satisfies x φ) → A.Satisfies x ψ := by
  simp [Entails, Set.subset_def]

/-- Any formula belonging to $\Phi$ is entailed by $\Phi$. -/
theorem entails_of_mem (A : SemanticAtlas P X) {Φ : Set (Formula P)} {ψ : Formula P}
    (hψ : ψ ∈ Φ) :
    A.Entails Φ ψ := by
  rw [entails_iff]
  intro x hx
  exact hx ψ hψ

/-- Entailment is monotonic in the premise set $\Phi$. -/
theorem Entails.mono {A : SemanticAtlas P X} {Φ Ψ : Set (Formula P)} {χ : Formula P}
    (h : A.Entails Φ χ) (hΦΨ : Φ ⊆ Ψ) :
    A.Entails Ψ χ := by
  exact (Set.biInter_subset_biInter_left hΦΨ).trans h

/-- A set of formulas entails a conjunction $\psi_1 \land \psi_2$ if and only if it entails both
conjuncts. -/
theorem entails_and_iff (A : SemanticAtlas P X) (Φ : Set (Formula P)) (ψ₁ ψ₂ : Formula P) :
    A.Entails Φ (.and ψ₁ ψ₂) ↔ A.Entails Φ ψ₁ ∧ A.Entails Φ ψ₂ := by
  simp [Entails]

/-- An inconsistent set of formulas entails every formula. -/
theorem entails_of_not_isConsistent {A : SemanticAtlas P X} {Φ : Set (Formula P)}
    (h : ¬ A.IsConsistent Φ) (ψ : Formula P) :
    A.Entails Φ ψ := by
  rw [IsConsistent, Set.not_nonempty_iff_eq_empty] at h
  rw [Entails, h]
  exact Set.empty_subset _

/-! ### Dialogue Sequences and Utterance Families -/

/-- The family of subsets $\mathcal{S} = (S_i)_{i \in I}$ with $S_i = \nu(U_i) \subseteq X$
associated with an indexed family or sequence of dialogue utterances $U : I \to \mathcal{L}$. -/
def utteranceFamily {I : Type*} (A : SemanticAtlas P X) (U : I → Formula P) : I → Set X :=
  fun i ↦ A.interp (U i)

theorem utteranceFamily_def {I : Type*} (A : SemanticAtlas P X) (U : I → Formula P) :
    A.utteranceFamily U = fun i ↦ A.interp (U i) := by
  rfl

@[simp]
theorem utteranceFamily_apply {I : Type*} (A : SemanticAtlas P X) (U : I → Formula P) (i : I) :
    A.utteranceFamily U i = A.interp (U i) := by
  rfl

end SemanticAtlas

/-- The set of utterance formulas $\{U_i \mid i \in \sigma\} \subseteq \mathcal{L}$ selected by an
index subset $\sigma \subseteq I$. -/
def utteranceSet {P I : Type*} (U : I → Formula P) (σ : Finset I) : Set (Formula P) :=
  U '' (σ : Set I)

theorem utteranceSet_def {P I : Type*} (U : I → Formula P) (σ : Finset I) :
    utteranceSet U σ = U '' (σ : Set I) := by
  rfl

@[simp]
theorem mem_utteranceSet_iff {P I : Type*} {U : I → Formula P} {σ : Finset I}
    {φ : Formula P} :
    φ ∈ utteranceSet U σ ↔ ∃ i ∈ σ, U i = φ := by
  simp [utteranceSet]

/-! ### Atomic Propositions for the Three-World Worked Example -/

/-- The two propositional atoms $p$ and $q$ used in the three-world worked example on
$X = \{1, 2, 3\}$. -/
inductive ExampleAtom : Type
  /-- Atomic proposition $p$. -/
  | p : ExampleAtom
  /-- Atomic proposition $q$. -/
  | q : ExampleAtom
  deriving DecidableEq, Repr

end Papers.arxiv_2506_00615

end
