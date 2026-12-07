module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans van Ditmarsch, Tim French, Rustam
   Galimullin, and Louwe B. Kuijer, "Modal Logic for Simulation, Refinement, and Mutual
   Ignorance", arXiv:2511.22390, https://arxiv.org/abs/2511.22390 (EPTCS 437, 2025, pp. 379-398,
   doi:10.4204/EPTCS.437.30). Original paper copyright (c) 2025 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2511_22390.Syntax

/-!
# Hilbert Proof Systems for ML, RML, OML, SML, and ROSML

This module defines the five Hilbert-style proof systems from Section 4.1 of the paper:

- **ML** (`Papers.arxiv_2511_22390.DerivesML`): basic multi-agent modal logic over
  $\mathcal{L}^\Box$;
- **RML** (`Papers.arxiv_2511_22390.DerivesRML`): refinement modal logic extending **ML** on
  $\mathcal{L}^{\Box\leftleftarrows}$ with **REF** (**RQ1**–**RQ4**);
- **OML** (`Papers.arxiv_2511_22390.DerivesOML`): origin modal logic extending **ML** on
  $\mathcal{L}^{\Box\circ}$ with **ORI** (**O1**, **OT**, **O5**, **OExch**, **OFull**,
  **ODual**, **ODisj**, **OMP**, **ON**);
- **SML** (`Papers.arxiv_2511_22390.DerivesSML`): simulation modal logic extending **ML** on
  $\mathcal{L}^{\Box\rightrightarrows}$ with **SIM**$_{\mathsf{cons}}$ (**SQ1**–**SQ3** and the
  **ML**-consistency-guarded schema **SQ4**$_{\mathsf{cons}}$);
- **ROSML** (`Papers.arxiv_2511_22390.DerivesROSML`): combined system over the full language
  $\mathcal{L}$ combining **ML** + **REF** + **ORI** + **SIM** (with unguarded **SQ4**).

It also establishes fragment preservation, modular inclusions across systems, propositional and
modal derived rules, and the paper's example derivations of refinement monotonicity (**AR**) and
origin necessitation.

## Main declarations

- **Agent conjunction**: `Papers.arxiv_2511_22390.conjAgents`, `conjAgents_def`, and fragment
  lemmas.
- **Proof systems**: `Papers.arxiv_2511_22390.DerivesML`,
  `Papers.arxiv_2511_22390.ConsistentML`, `Papers.arxiv_2511_22390.DerivesRML`,
  `Papers.arxiv_2511_22390.DerivesOML`, `Papers.arxiv_2511_22390.DerivesSML`,
  `Papers.arxiv_2511_22390.DerivesROSML`.
- **Fragment preservation and inclusions**: `DerivesML.isBasicModal`,
  `DerivesRML.isRmlFormula`, `DerivesOML.isOmlFormula`, `DerivesSML.isSmlFormula`,
  `DerivesML.toRML`, `DerivesML.toOML`, `DerivesML.toSML`, `DerivesML.toROSML`,
  `DerivesRML.toROSML`, `DerivesOML.toROSML`.
- **Derived rules and example derivations**: `DerivesML` congruence/Boolean/modal helpers,
  `DerivesRML.ar`, `DerivesOML.originNec`, `DerivesSML.ar`, `DerivesROSML.ar_rmlDia`,
  `DerivesROSML.ar_smlDia`, and `DerivesROSML.originNec`.

## Source correspondence

Anchored to `SimTARK.tex` (arXiv:2511.22390):

- Section 4.1 ("Proof Systems"): **ML** (`DerivesML`), **RML** (`DerivesRML`), **AR** derivation
  (`DerivesRML.ar`), **OML** (`DerivesOML`), origin necessitation (`DerivesOML.originNec`),
  **ROSML** (`DerivesROSML`), and **SML** (`DerivesSML`, `ConsistentML`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22390

universe u

section ConjAgents

variable {P A : Type u} [Nonempty P] [Fintype A]

/-- Finite conjunction $\bigwedge_{a \in A} f(a)$ over all agents in a finite type `A`. -/
@[expose] noncomputable def conjAgents (f : A → Formula P A) : Formula P A :=
  Formula.conjList (Finset.univ.toList.map f)

theorem conjAgents_def (f : A → Formula P A) :
    conjAgents f = Formula.conjList (Finset.univ.toList.map f) := rfl

@[simp, grind =]
theorem Formula.isPropFormula_conjAgents (f : A → Formula P A) :
    (conjAgents f).IsPropFormula ↔ ∀ a : A, (f a).IsPropFormula := by
  simp only [conjAgents_def, Formula.isPropFormula_conjList, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact ⟨fun h a ↦ h (f a) ⟨a, rfl⟩, fun h _ ⟨a, hEq⟩ ↦ hEq ▸ h a⟩

@[simp, grind =]
theorem Formula.isBasicModal_conjAgents (f : A → Formula P A) :
    (conjAgents f).IsBasicModal ↔ ∀ a : A, (f a).IsBasicModal := by
  simp only [conjAgents_def, Formula.isBasicModal_conjList, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact ⟨fun h a ↦ h (f a) ⟨a, rfl⟩, fun h _ ⟨a, hEq⟩ ↦ hEq ▸ h a⟩

@[simp, grind =]
theorem Formula.isRmlFormula_conjAgents (f : A → Formula P A) :
    (conjAgents f).IsRmlFormula ↔ ∀ a : A, (f a).IsRmlFormula := by
  simp only [conjAgents_def, Formula.isRmlFormula_conjList, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact ⟨fun h a ↦ h (f a) ⟨a, rfl⟩, fun h _ ⟨a, hEq⟩ ↦ hEq ▸ h a⟩

@[simp, grind =]
theorem Formula.isSmlFormula_conjAgents (f : A → Formula P A) :
    (conjAgents f).IsSmlFormula ↔ ∀ a : A, (f a).IsSmlFormula := by
  simp only [conjAgents_def, Formula.isSmlFormula_conjList, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact ⟨fun h a ↦ h (f a) ⟨a, rfl⟩, fun h _ ⟨a, hEq⟩ ↦ hEq ▸ h a⟩

@[simp, grind =]
theorem Formula.isOmlFormula_conjAgents (f : A → Formula P A) :
    (conjAgents f).IsOmlFormula ↔ ∀ a : A, (f a).IsOmlFormula := by
  simp only [conjAgents_def, Formula.isOmlFormula_conjList, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact ⟨fun h a ↦ h (f a) ⟨a, rfl⟩, fun h _ ⟨a, hEq⟩ ↦ hEq ▸ h a⟩

end ConjAgents

section ProofSystems

/-- Derivability in the basic multi-agent modal logic **ML** over the fragment
$\mathcal{L}^\Box$. -/
inductive DerivesML {P A : Type u} : Formula P A → Prop where
  /-- **Prop**: substitution instances of classical propositional tautologies in
  $\mathcal{L}^\Box$. -/
  | prop {φ : Formula P A} : φ.IsBasicModal → φ.IsPropTautology → DerivesML φ
  /-- **K**: epistemic distribution axiom $\Box_a(\varphi \to \psi) \to
  (\Box_a \varphi \to \Box_a \psi)$ for $\varphi, \psi \in \mathcal{L}^\Box$. -/
  | k (a : A) {φ ψ : Formula P A} : φ.IsBasicModal → ψ.IsBasicModal →
      DerivesML ((Formula.box a (φ.imp ψ)).imp ((Formula.box a φ).imp (Formula.box a ψ)))
  /-- **MP**: modus ponens from $\varphi \to \psi$ and $\varphi$ to $\psi$. -/
  | mp {φ ψ : Formula P A} : DerivesML (φ.imp ψ) → DerivesML φ → DerivesML ψ
  /-- **N**: epistemic necessitation from $\varphi$ to $\Box_a \varphi$. -/
  | nec (a : A) {φ : Formula P A} : DerivesML φ → DerivesML (Formula.box a φ)
  /-- **RE**: replacement of equivalents from $\chi \leftrightarrow \psi$ to
  $\varphi[\chi / p] \leftrightarrow \varphi[\psi / p]$ for $\varphi \in \mathcal{L}^\Box$. -/
  | re {p : P} {χ ψ φ : Formula P A} : φ.IsBasicModal → DerivesML (χ.iff ψ) →
      DerivesML ((φ.substAtom p χ).iff (φ.substAtom p ψ))

/-- Syntactic **ML**-consistency of a basic modal formula $\varphi \in \mathcal{L}^\Box$:
$\varphi \in \mathcal{L}^\Box$ and $\not\vdash_{\mathbf{ML}} \neg\varphi$. -/
@[expose] def ConsistentML {P A : Type u} (φ : Formula P A) : Prop :=
  φ.IsBasicModal ∧ ¬ DerivesML φ.neg

theorem consistentML_def {P A : Type u} (φ : Formula P A) :
    ConsistentML φ = (φ.IsBasicModal ∧ ¬ DerivesML φ.neg) := rfl

/-- Derivability in refinement modal logic **RML** = **ML** + **REF** over the fragment
$\mathcal{L}^{\Box\leftleftarrows}$. -/
inductive DerivesRML {P A : Type u} [Nonempty P] [Fintype A] : Formula P A → Prop where
  /-- **Prop**: substitution instances of propositional tautologies in
  $\mathcal{L}^{\Box\leftleftarrows}$. -/
  | prop {φ : Formula P A} : φ.IsRmlFormula → φ.IsPropTautology → DerivesRML φ
  /-- **K**: epistemic distribution axiom in $\mathcal{L}^{\Box\leftleftarrows}$. -/
  | k (a : A) {φ ψ : Formula P A} : φ.IsRmlFormula → ψ.IsRmlFormula →
      DerivesRML ((Formula.box a (φ.imp ψ)).imp ((Formula.box a φ).imp (Formula.box a ψ)))
  /-- **MP**: modus ponens. -/
  | mp {φ ψ : Formula P A} : DerivesRML (φ.imp ψ) → DerivesRML φ → DerivesRML ψ
  /-- **N**: epistemic necessitation. -/
  | nec (a : A) {φ : Formula P A} : DerivesRML φ → DerivesRML (Formula.box a φ)
  /-- **RE**: replacement of equivalents in $\mathcal{L}^{\Box\leftleftarrows}$. -/
  | re {p : P} {χ ψ φ : Formula P A} : φ.IsRmlFormula → DerivesRML (χ.iff ψ) →
      DerivesRML ((φ.substAtom p χ).iff (φ.substAtom p ψ))
  /-- **RQ1**: $\langle\leftleftarrows\rangle\varphi_0 \leftrightarrow \varphi_0$ for
  $\varphi_0 \in \mathcal{L}_0$. -/
  | rq1 {φ₀ : Formula P A} : φ₀.IsPropFormula → DerivesRML (φ₀.rmlDia.iff φ₀)
  /-- **RQ2**: $\langle\leftleftarrows\rangle(\varphi \vee \psi) \leftrightarrow
  (\langle\leftleftarrows\rangle\varphi \vee \langle\leftleftarrows\rangle\psi)$. -/
  | rq2 {φ ψ : Formula P A} : φ.IsRmlFormula → ψ.IsRmlFormula →
      DerivesRML ((φ.or ψ).rmlDia.iff (φ.rmlDia.or ψ.rmlDia))
  /-- **RQ3**: $\langle\leftleftarrows\rangle(\varphi_0 \wedge \varphi) \leftrightarrow
  (\varphi_0 \wedge \langle\leftleftarrows\rangle\varphi)$ for $\varphi_0 \in \mathcal{L}_0$. -/
  | rq3 {φ₀ φ : Formula P A} : φ₀.IsPropFormula → φ.IsRmlFormula →
      DerivesRML ((φ₀.and φ).rmlDia.iff (φ₀.and φ.rmlDia))
  /-- **RQ4**: cover reduction
  $\langle\leftleftarrows\rangle \bigwedge_{a \in A} \nabla_a \Phi_a \leftrightarrow
  \bigwedge_{a \in A} \bigwedge_{\varphi \in \Phi_a} \Diamond_a
  \langle\leftleftarrows\rangle \varphi$. -/
  | rq4 (Φ : A → List (Formula P A)) : (∀ a, ∀ φ ∈ Φ a, φ.IsRmlFormula) →
      DerivesRML ((conjAgents (fun a ↦ Formula.cover a (Φ a))).rmlDia.iff
        (conjAgents (fun a ↦ Formula.conjList ((Φ a).map (fun φ ↦ Formula.dia a φ.rmlDia)))))

/-- Derivability in origin modal logic **OML** = **ML** + **ORI** over the fragment
$\mathcal{L}^{\Box\circ}$. -/
inductive DerivesOML {P A : Type u} [Nonempty P] : Formula P A → Prop where
  /-- **Prop**: substitution instances of propositional tautologies in
  $\mathcal{L}^{\Box\circ}$. -/
  | prop {φ : Formula P A} : φ.IsOmlFormula → φ.IsPropTautology → DerivesOML φ
  /-- **K**: epistemic distribution axiom in $\mathcal{L}^{\Box\circ}$. -/
  | k (a : A) {φ ψ : Formula P A} : φ.IsOmlFormula → ψ.IsOmlFormula →
      DerivesOML ((Formula.box a (φ.imp ψ)).imp ((Formula.box a φ).imp (Formula.box a ψ)))
  /-- **MP**: modus ponens. -/
  | mp {φ ψ : Formula P A} : DerivesOML (φ.imp ψ) → DerivesOML φ → DerivesOML ψ
  /-- **N**: epistemic necessitation. -/
  | nec (a : A) {φ : Formula P A} : DerivesOML φ → DerivesOML (Formula.box a φ)
  /-- **RE**: replacement of equivalents in $\mathcal{L}^{\Box\circ}$. -/
  | re {p : P} {χ ψ φ : Formula P A} : φ.IsOmlFormula → DerivesOML (χ.iff ψ) →
      DerivesOML ((φ.substAtom p χ).iff (φ.substAtom p ψ))
  /-- **O1**: $[\circ]\varphi_0 \leftrightarrow \varphi_0$ for $\varphi_0 \in \mathcal{L}_0$. -/
  | o1 {φ₀ : Formula P A} : φ₀.IsPropFormula → DerivesOML (φ₀.originBox.iff φ₀)
  /-- **OT**: $[\circ](\Box_a \varphi \to \varphi)$. -/
  | ot (a : A) {φ : Formula P A} : φ.IsOmlFormula →
      DerivesOML (((Formula.box a φ).imp φ).originBox)
  /-- **O5**: $[\circ](\Diamond_a \varphi \to \Box_a \Diamond_a \varphi)$. -/
  | o5 (a : A) {φ : Formula P A} : φ.IsOmlFormula →
      DerivesOML (((Formula.dia a φ).imp (Formula.box a (Formula.dia a φ))).originBox)
  /-- **OExch**: $[\circ](\Box_a \varphi \to \Box_b \varphi)$. -/
  | oExch (a b : A) {φ : Formula P A} : φ.IsOmlFormula →
      DerivesOML (((Formula.box a φ).imp (Formula.box b φ)).originBox)
  /-- **OFull**: $[\circ]\Diamond_a(\bigwedge_{p \in Q_1} p \wedge \bigwedge_{p \in Q_2} \neg p)$
  whenever $Q_1 \cap Q_2 = \emptyset$. -/
  | oFull (a : A) (q₁ q₂ : List P) : (∀ p, p ∈ q₁ → p ∉ q₂) →
      DerivesOML ((Formula.dia a
        ((Formula.conjList (q₁.map Formula.atom)).and
          (Formula.conjList (q₂.map (fun p ↦ (Formula.atom p).neg))))).originBox)
  /-- **ODual**: $[\circ]\neg\varphi \leftrightarrow \neg[\circ]\varphi$. -/
  | oDual {φ : Formula P A} : φ.IsOmlFormula → DerivesOML (φ.neg.originBox.iff φ.originBox.neg)
  /-- **ODisj**: $[\circ](\varphi \vee \psi) \leftrightarrow ([\circ]\varphi \vee [\circ]\psi)$. -/
  | oDisj {φ ψ : Formula P A} : φ.IsOmlFormula → ψ.IsOmlFormula →
      DerivesOML ((φ.or ψ).originBox.iff (φ.originBox.or ψ.originBox))
  /-- **OMP**: from $[\circ](\varphi \to \psi)$ and $[\circ]\varphi$ infer $[\circ]\psi$. -/
  | omp {φ ψ : Formula P A} :
      DerivesOML (φ.imp ψ).originBox → DerivesOML φ.originBox → DerivesOML ψ.originBox
  /-- **ON**: from $[\circ]\varphi$ infer $[\circ]\Box_a\varphi$. -/
  | on (a : A) {φ : Formula P A} :
      DerivesOML φ.originBox → DerivesOML (Formula.box a φ).originBox

/-- Derivability in simulation modal logic **SML** = **ML** + **SIM**$_{\mathsf{cons}}$ over the
fragment $\mathcal{L}^{\Box\rightrightarrows}$. -/
inductive DerivesSML {P A : Type u} [Nonempty P] [Fintype A] : Formula P A → Prop where
  /-- **Prop**: substitution instances of propositional tautologies in
  $\mathcal{L}^{\Box\rightrightarrows}$. -/
  | prop {φ : Formula P A} : φ.IsSmlFormula → φ.IsPropTautology → DerivesSML φ
  /-- **K**: epistemic distribution axiom in $\mathcal{L}^{\Box\rightrightarrows}$. -/
  | k (a : A) {φ ψ : Formula P A} : φ.IsSmlFormula → ψ.IsSmlFormula →
      DerivesSML ((Formula.box a (φ.imp ψ)).imp ((Formula.box a φ).imp (Formula.box a ψ)))
  /-- **MP**: modus ponens. -/
  | mp {φ ψ : Formula P A} : DerivesSML (φ.imp ψ) → DerivesSML φ → DerivesSML ψ
  /-- **N**: epistemic necessitation. -/
  | nec (a : A) {φ : Formula P A} : DerivesSML φ → DerivesSML (Formula.box a φ)
  /-- **RE**: replacement of equivalents in $\mathcal{L}^{\Box\rightrightarrows}$. -/
  | re {p : P} {χ ψ φ : Formula P A} : φ.IsSmlFormula → DerivesSML (χ.iff ψ) →
      DerivesSML ((φ.substAtom p χ).iff (φ.substAtom p ψ))
  /-- **SQ1**: $\langle\rightrightarrows\rangle\varphi_0 \leftrightarrow \varphi_0$ for
  $\varphi_0 \in \mathcal{L}_0$. -/
  | sq1 {φ₀ : Formula P A} : φ₀.IsPropFormula → DerivesSML (φ₀.smlDia.iff φ₀)
  /-- **SQ2**: $\langle\rightrightarrows\rangle(\varphi \vee \psi) \leftrightarrow
  (\langle\rightrightarrows\rangle\varphi \vee \langle\rightrightarrows\rangle\psi)$. -/
  | sq2 {φ ψ : Formula P A} : φ.IsSmlFormula → ψ.IsSmlFormula →
      DerivesSML ((φ.or ψ).smlDia.iff (φ.smlDia.or ψ.smlDia))
  /-- **SQ3**: $\langle\rightrightarrows\rangle(\varphi_0 \wedge \varphi) \leftrightarrow
  (\varphi_0 \wedge \langle\rightrightarrows\rangle\varphi)$ for $\varphi_0 \in \mathcal{L}_0$. -/
  | sq3 {φ₀ φ : Formula P A} : φ₀.IsPropFormula → φ.IsSmlFormula →
      DerivesSML ((φ₀.and φ).smlDia.iff (φ₀.and φ.smlDia))
  /-- **SQ4**$_{\mathsf{cons}}$: cover reduction
  $\langle\rightrightarrows\rangle \bigwedge_{a \in A} \nabla_a \Phi_a \leftrightarrow
  \bigwedge_{a \in A} \Box_a \bigvee_{\varphi \in \Phi_a} \langle\rightrightarrows\rangle \varphi$
  when every $\varphi \in \Phi_a$ is a consistent $\mathcal{L}^\Box$ formula. -/
  | sq4Cons (Φ : A → List (Formula P A)) : (∀ a, ∀ φ ∈ Φ a, ConsistentML φ) →
      DerivesSML ((conjAgents (fun a ↦ Formula.cover a (Φ a))).smlDia.iff
        (conjAgents (fun a ↦ Formula.box a (Formula.disjList ((Φ a).map Formula.smlDia)))))

/-- Derivability in the combined refinement, origin, and simulation modal logic
**ROSML** = **ML** + **REF** + **ORI** + **SIM** over the full language $\mathcal{L}$. -/
inductive DerivesROSML {P A : Type u} [Nonempty P] [Fintype A] : Formula P A → Prop where
  /-- **Prop**: substitution instances of classical propositional tautologies. -/
  | prop {φ : Formula P A} : φ.IsPropTautology → DerivesROSML φ
  /-- **K**: epistemic distribution axiom. -/
  | k (a : A) {φ ψ : Formula P A} :
      DerivesROSML ((Formula.box a (φ.imp ψ)).imp ((Formula.box a φ).imp (Formula.box a ψ)))
  /-- **MP**: modus ponens. -/
  | mp {φ ψ : Formula P A} : DerivesROSML (φ.imp ψ) → DerivesROSML φ → DerivesROSML ψ
  /-- **N**: epistemic necessitation. -/
  | nec (a : A) {φ : Formula P A} : DerivesROSML φ → DerivesROSML (Formula.box a φ)
  /-- **RE**: replacement of equivalents. -/
  | re {p : P} {χ ψ : Formula P A} (φ : Formula P A) : DerivesROSML (χ.iff ψ) →
      DerivesROSML ((φ.substAtom p χ).iff (φ.substAtom p ψ))
  /-- **RQ1**: $\langle\leftleftarrows\rangle\varphi_0 \leftrightarrow \varphi_0$ for
  $\varphi_0 \in \mathcal{L}_0$. -/
  | rq1 {φ₀ : Formula P A} : φ₀.IsPropFormula → DerivesROSML (φ₀.rmlDia.iff φ₀)
  /-- **RQ2**: $\langle\leftleftarrows\rangle(\varphi \vee \psi) \leftrightarrow
  (\langle\leftleftarrows\rangle\varphi \vee \langle\leftleftarrows\rangle\psi)$. -/
  | rq2 {φ ψ : Formula P A} : DerivesROSML ((φ.or ψ).rmlDia.iff (φ.rmlDia.or ψ.rmlDia))
  /-- **RQ3**: $\langle\leftleftarrows\rangle(\varphi_0 \wedge \varphi) \leftrightarrow
  (\varphi_0 \wedge \langle\leftleftarrows\rangle\varphi)$ for $\varphi_0 \in \mathcal{L}_0$. -/
  | rq3 {φ₀ φ : Formula P A} : φ₀.IsPropFormula →
      DerivesROSML ((φ₀.and φ).rmlDia.iff (φ₀.and φ.rmlDia))
  /-- **RQ4**: refinement cover reduction. -/
  | rq4 (Φ : A → List (Formula P A)) :
      DerivesROSML ((conjAgents (fun a ↦ Formula.cover a (Φ a))).rmlDia.iff
        (conjAgents (fun a ↦ Formula.conjList ((Φ a).map (fun φ ↦ Formula.dia a φ.rmlDia)))))
  /-- **O1**: $[\circ]\varphi_0 \leftrightarrow \varphi_0$ for $\varphi_0 \in \mathcal{L}_0$. -/
  | o1 {φ₀ : Formula P A} : φ₀.IsPropFormula → DerivesROSML (φ₀.originBox.iff φ₀)
  /-- **OT**: $[\circ](\Box_a \varphi \to \varphi)$. -/
  | ot (a : A) {φ : Formula P A} : DerivesROSML (((Formula.box a φ).imp φ).originBox)
  /-- **O5**: $[\circ](\Diamond_a \varphi \to \Box_a \Diamond_a \varphi)$. -/
  | o5 (a : A) {φ : Formula P A} :
      DerivesROSML (((Formula.dia a φ).imp (Formula.box a (Formula.dia a φ))).originBox)
  /-- **OExch**: $[\circ](\Box_a \varphi \to \Box_b \varphi)$. -/
  | oExch (a b : A) {φ : Formula P A} :
      DerivesROSML (((Formula.box a φ).imp (Formula.box b φ)).originBox)
  /-- **OFull**: $[\circ]\Diamond_a(\bigwedge_{p \in Q_1} p \wedge \bigwedge_{p \in Q_2} \neg p)$
  whenever $Q_1 \cap Q_2 = \emptyset$. -/
  | oFull (a : A) (q₁ q₂ : List P) : (∀ p, p ∈ q₁ → p ∉ q₂) →
      DerivesROSML ((Formula.dia a
        ((Formula.conjList (q₁.map Formula.atom)).and
          (Formula.conjList (q₂.map (fun p ↦ (Formula.atom p).neg))))).originBox)
  /-- **ODual**: $[\circ]\neg\varphi \leftrightarrow \neg[\circ]\varphi$. -/
  | oDual {φ : Formula P A} : DerivesROSML (φ.neg.originBox.iff φ.originBox.neg)
  /-- **ODisj**: $[\circ](\varphi \vee \psi) \leftrightarrow ([\circ]\varphi \vee [\circ]\psi)$. -/
  | oDisj {φ ψ : Formula P A} :
      DerivesROSML ((φ.or ψ).originBox.iff (φ.originBox.or ψ.originBox))
  /-- **OMP**: from $[\circ](\varphi \to \psi)$ and $[\circ]\varphi$ infer $[\circ]\psi$. -/
  | omp {φ ψ : Formula P A} :
      DerivesROSML (φ.imp ψ).originBox → DerivesROSML φ.originBox → DerivesROSML ψ.originBox
  /-- **ON**: from $[\circ]\varphi$ infer $[\circ]\Box_a\varphi$. -/
  | on (a : A) {φ : Formula P A} :
      DerivesROSML φ.originBox → DerivesROSML (Formula.box a φ).originBox
  /-- **SQ1**: $\langle\rightrightarrows\rangle\varphi_0 \leftrightarrow \varphi_0$ for
  $\varphi_0 \in \mathcal{L}_0$. -/
  | sq1 {φ₀ : Formula P A} : φ₀.IsPropFormula → DerivesROSML (φ₀.smlDia.iff φ₀)
  /-- **SQ2**: $\langle\rightrightarrows\rangle(\varphi \vee \psi) \leftrightarrow
  (\langle\rightrightarrows\rangle\varphi \vee \langle\rightrightarrows\rangle\psi)$. -/
  | sq2 {φ ψ : Formula P A} : DerivesROSML ((φ.or ψ).smlDia.iff (φ.smlDia.or ψ.smlDia))
  /-- **SQ3**: $\langle\rightrightarrows\rangle(\varphi_0 \wedge \varphi) \leftrightarrow
  (\varphi_0 \wedge \langle\rightrightarrows\rangle\varphi)$ for $\varphi_0 \in \mathcal{L}_0$. -/
  | sq3 {φ₀ φ : Formula P A} : φ₀.IsPropFormula →
      DerivesROSML ((φ₀.and φ).smlDia.iff (φ₀.and φ.smlDia))
  /-- **SQ4**: unguarded simulation cover reduction combining $\Box_a$ disjunctions and origin
  accessibility. -/
  | sq4 (Φ : A → List (Formula P A)) :
      DerivesROSML ((conjAgents (fun a ↦ Formula.cover a (Φ a))).smlDia.iff
        (conjAgents (fun a ↦
          (Formula.box a (Formula.disjList ((Φ a).map Formula.smlDia))).and
            (Formula.conjList ((Φ a).map (fun φ ↦ Formula.dia a φ.rmlDia))).originBox)))

end ProofSystems

section FragmentPreservationAndInclusions

variable {P A : Type u}

/-- Every theorem of **ML** belongs to the basic modal fragment $\mathcal{L}^\Box$. -/
theorem DerivesML.isBasicModal {φ : Formula P A} (h : DerivesML φ) : φ.IsBasicModal := by
  induction h with
  | prop hbm _ => exact hbm
  | k a hφ hψ => simp [hφ, hψ]
  | mp _ _ ih₁ ih₂ => exact ih₁.2
  | nec a _ ih => exact ih
  | re hφ _ ih =>
    simp only [Formula.isBasicModal_iff] at ih ⊢
    exact ⟨hφ.substAtom ih.1, hφ.substAtom ih.2⟩

/-- Every theorem of **RML** belongs to the refinement fragment
$\mathcal{L}^{\Box\leftleftarrows}$. -/
theorem DerivesRML.isRmlFormula [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesRML φ) :
    φ.IsRmlFormula := by
  induction h with
  | prop hrml _ => exact hrml
  | k a hφ hψ => simp [hφ, hψ]
  | mp _ _ ih₁ ih₂ => exact ih₁.2
  | nec a _ ih => exact ih
  | re hφ _ ih =>
    simp only [Formula.isRmlFormula_iff] at ih ⊢
    exact ⟨hφ.substAtom ih.1, hφ.substAtom ih.2⟩
  | rq1 h₀ => simp [h₀.isBasicModal.isRmlFormula]
  | rq2 hφ hψ => simp [hφ, hψ]
  | rq3 h₀ hφ => simp [h₀.isBasicModal.isRmlFormula, hφ]
  | rq4 Φ hΦ =>
    simp only [Formula.isRmlFormula_iff, Formula.isRmlFormula_rmlDia,
      Formula.isRmlFormula_conjAgents, Formula.isRmlFormula_cover,
      Formula.isRmlFormula_conjList, List.mem_map]
    refine ⟨fun a φ hφ ↦ hΦ a φ hφ, fun a _ ⟨φ, hφ, hEq⟩ ↦ hEq ▸ hΦ a φ hφ⟩

/-- Every theorem of **OML** belongs to the origin fragment $\mathcal{L}^{\Box\circ}$. -/
theorem DerivesOML.isOmlFormula [Nonempty P] {φ : Formula P A} (h : DerivesOML φ) :
    φ.IsOmlFormula := by
  induction h with
  | prop homl _ => exact homl
  | k a hφ hψ => simp [hφ, hψ]
  | mp _ _ ih₁ ih₂ => exact ih₁.2
  | nec a _ ih => exact ih
  | re hφ _ ih =>
    simp only [Formula.isOmlFormula_iff] at ih ⊢
    exact ⟨hφ.substAtom ih.1, hφ.substAtom ih.2⟩
  | o1 h₀ => simp [h₀.isBasicModal.isOmlFormula]
  | ot a hφ => simp [hφ]
  | o5 a hφ => simp [hφ]
  | oExch a b hφ => simp [hφ]
  | oFull a q₁ q₂ _ =>
    simp only [Formula.isOmlFormula_originBox, Formula.isOmlFormula_dia,
      Formula.isOmlFormula_and, Formula.isOmlFormula_conjList, List.mem_map]
    exact ⟨fun _ ⟨p, _, hEq⟩ ↦ hEq ▸ trivial, fun _ ⟨p, _, hEq⟩ ↦ hEq ▸ trivial⟩
  | oDual hφ => simp [hφ]
  | oDisj hφ hψ => simp [hφ, hψ]
  | omp _ _ ih₁ ih₂ => exact ih₁.2
  | on a _ ih => exact ih

/-- Every theorem of **SML** belongs to the simulation fragment
$\mathcal{L}^{\Box\rightrightarrows}$. -/
theorem DerivesSML.isSmlFormula [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesSML φ) :
    φ.IsSmlFormula := by
  induction h with
  | prop hsml _ => exact hsml
  | k a hφ hψ => simp [hφ, hψ]
  | mp _ _ ih₁ ih₂ => exact ih₁.2
  | nec a _ ih => exact ih
  | re hφ _ ih =>
    simp only [Formula.isSmlFormula_iff] at ih ⊢
    exact ⟨hφ.substAtom ih.1, hφ.substAtom ih.2⟩
  | sq1 h₀ => simp [h₀.isBasicModal.isSmlFormula]
  | sq2 hφ hψ => simp [hφ, hψ]
  | sq3 h₀ hφ => simp [h₀.isBasicModal.isSmlFormula, hφ]
  | sq4Cons Φ hΦ =>
    simp only [Formula.isSmlFormula_iff, Formula.isSmlFormula_smlDia,
      Formula.isSmlFormula_conjAgents, Formula.isSmlFormula_cover,
      Formula.isSmlFormula_box, Formula.isSmlFormula_disjList, List.mem_map]
    refine ⟨fun a φ hφ ↦ (hΦ a φ hφ).1.isSmlFormula, fun a _ ⟨φ, hφ, hEq⟩ ↦ ?_⟩
    exact hEq ▸ (hΦ a φ hφ).1.isSmlFormula

/-- Every theorem of **ML** is derivable in **RML**. -/
theorem DerivesML.toRML [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesML φ) :
    DerivesRML φ := by
  induction h with
  | prop hbm htaut => exact .prop hbm.isRmlFormula htaut
  | k a hφ hψ => exact .k a hφ.isRmlFormula hψ.isRmlFormula
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec a _ ih => exact .nec a ih
  | re hφ _ ih => exact .re hφ.isRmlFormula ih

/-- Every theorem of **ML** is derivable in **OML**. -/
theorem DerivesML.toOML [Nonempty P] {φ : Formula P A} (h : DerivesML φ) : DerivesOML φ := by
  induction h with
  | prop hbm htaut => exact .prop hbm.isOmlFormula htaut
  | k a hφ hψ => exact .k a hφ.isOmlFormula hψ.isOmlFormula
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec a _ ih => exact .nec a ih
  | re hφ _ ih => exact .re hφ.isOmlFormula ih

/-- Every theorem of **ML** is derivable in **SML**. -/
theorem DerivesML.toSML [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesML φ) :
    DerivesSML φ := by
  induction h with
  | prop hbm htaut => exact .prop hbm.isSmlFormula htaut
  | k a hφ hψ => exact .k a hφ.isSmlFormula hψ.isSmlFormula
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec a _ ih => exact .nec a ih
  | re hφ _ ih => exact .re hφ.isSmlFormula ih

/-- Every theorem of **ML** is derivable in **ROSML**. -/
theorem DerivesML.toROSML [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesML φ) :
    DerivesROSML φ := by
  induction h with
  | prop _ htaut => exact .prop htaut
  | k a _ _ => exact .k a
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec a _ ih => exact .nec a ih
  | re _ _ ih => exact .re _ ih

/-- Every theorem of **RML** is derivable in **ROSML**. -/
theorem DerivesRML.toROSML [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesRML φ) :
    DerivesROSML φ := by
  induction h with
  | prop _ htaut => exact .prop htaut
  | k a _ _ => exact .k a
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec a _ ih => exact .nec a ih
  | re _ _ ih => exact .re _ ih
  | rq1 h₀ => exact .rq1 h₀
  | rq2 _ _ => exact .rq2
  | rq3 h₀ _ => exact .rq3 h₀
  | rq4 Φ _ => exact .rq4 Φ

/-- Every theorem of **OML** is derivable in **ROSML**. -/
theorem DerivesOML.toROSML [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesOML φ) :
    DerivesROSML φ := by
  induction h with
  | prop _ htaut => exact .prop htaut
  | k a _ _ => exact .k a
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec a _ ih => exact .nec a ih
  | re _ _ ih => exact .re _ ih
  | o1 h₀ => exact .o1 h₀
  | ot a _ => exact .ot a
  | o5 a _ => exact .o5 a
  | oExch a b _ => exact .oExch a b
  | oFull a q₁ q₂ hq => exact .oFull a q₁ q₂ hq
  | oDual _ => exact .oDual
  | oDisj _ _ => exact .oDisj
  | omp _ _ ih₁ ih₂ => exact .omp ih₁ ih₂
  | on a _ ih => exact .on a ih

end FragmentPreservationAndInclusions

section PropTautologies

variable {P A : Type u}

private theorem taut_iff_refl (φ : Formula P A) : (φ.iff φ).IsPropTautology := fun v ↦ by simp

private theorem taut_iff_symm (φ ψ : Formula P A) :
    ((φ.iff ψ).imp (ψ.iff φ)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_iff_trans (φ ψ χ : Formula P A) :
    ((φ.iff ψ).imp ((ψ.iff χ).imp (φ.iff χ))).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v <;> cases ψ.propEval v <;> cases χ.propEval v <;> rfl

private theorem taut_iff_mp (φ ψ : Formula P A) :
    ((φ.iff ψ).imp (φ.imp ψ)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_iff_mpr (φ ψ : Formula P A) :
    ((φ.iff ψ).imp (ψ.imp φ)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_iff_intro (φ ψ : Formula P A) :
    ((φ.imp ψ).imp ((ψ.imp φ).imp (φ.iff ψ))).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_imp_refl (φ : Formula P A) : (φ.imp φ).IsPropTautology := fun v ↦ by simp

private theorem taut_imp_trans (φ ψ χ : Formula P A) :
    ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp]
  cases φ.propEval v <;> cases ψ.propEval v <;> cases χ.propEval v <;> rfl

private theorem taut_and_intro (φ ψ : Formula P A) :
    (φ.imp (ψ.imp (φ.and ψ))).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_and_left (φ ψ : Formula P A) :
    ((φ.and ψ).imp φ).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_and_right (φ ψ : Formula P A) :
    ((φ.and ψ).imp ψ).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_contrapose (φ ψ : Formula P A) :
    ((φ.imp ψ).imp (ψ.neg.imp φ.neg)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_neg]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_neg_neg_imp (φ : Formula P A) : (φ.neg.neg.imp φ).IsPropTautology :=
  fun v ↦ by simp

private theorem taut_imp_neg_neg (φ : Formula P A) : (φ.imp φ.neg.neg).IsPropTautology :=
  fun v ↦ by simp

private theorem taut_neg_imp_imp_neg (φ ψ : Formula P A) :
    ((φ.and ψ).neg.imp (φ.imp ψ.neg)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_imp_neg_imp_neg_and (φ ψ : Formula P A) :
    ((φ.imp ψ.neg).imp (φ.and ψ).neg).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_and_comb_imp (χ φ ψ : Formula P A) :
    ((χ.imp φ).imp ((χ.imp ψ).imp (χ.imp (φ.and ψ)))).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases χ.propEval v <;> cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_or_iff_right_of_imp (φ ψ : Formula P A) :
    ((φ.imp ψ).imp ((φ.or ψ).iff ψ)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_or]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_imp_of_or_iff_right (φ ψ : Formula P A) :
    (((φ.or ψ).iff ψ).imp (φ.imp ψ)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_or]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_imp_top [Nonempty P] (φ : Formula P A) :
    (φ.imp Formula.top).IsPropTautology := fun v ↦ by simp

private theorem taut_imp_of_pos (φ ψ : Formula P A) :
    (ψ.imp (φ.imp ψ)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_curry_imp (a b c : Formula P A) :
    ((a.imp (b.imp c)).imp ((a.imp b).imp (a.imp c))).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp]
  cases a.propEval v <;> cases b.propEval v <;> cases c.propEval v <;> rfl

private theorem taut_iff_congr_or (a₁ a₂ b₁ b₂ : Formula P A) :
    ((a₁.iff a₂).imp ((b₁.iff b₂).imp ((a₁.or b₁).iff (a₂.or b₂)))).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_or]
  cases a₁.propEval v <;> cases a₂.propEval v <;> cases b₁.propEval v <;> cases b₂.propEval v <;>
    rfl

end PropTautologies

section GenericHilbert

variable {P A : Type u}

private theorem hilbert_imp_of {F : Formula P A → Prop}
    (hneg : ∀ {θ}, F θ.neg ↔ F θ) (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    {θ₁ θ₂ : Formula P A} : F (θ₁.imp θ₂) ↔ F θ₁ ∧ F θ₂ := by
  simp only [Formula.imp_def, Formula.or_def, hneg, hand]

private theorem hilbert_or_of {F : Formula P A → Prop}
    (hneg : ∀ {θ}, F θ.neg ↔ F θ) (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    {θ₁ θ₂ : Formula P A} : F (θ₁.or θ₂) ↔ F θ₁ ∧ F θ₂ := by
  simp only [Formula.or_def, hneg, hand]

private theorem hilbert_iff_of {F : Formula P A → Prop}
    (hneg : ∀ {θ}, F θ.neg ↔ F θ) (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    {θ₁ θ₂ : Formula P A} : F (θ₁.iff θ₂) ↔ F θ₁ ∧ F θ₂ := by
  rw [Formula.iff_def, hand, hilbert_imp_of hneg hand, hilbert_imp_of hneg hand]
  tauto

private theorem hilbert_iff_symm {D F : Formula P A → Prop}
    (hF : ∀ {θ}, D θ → F θ) (hneg : ∀ {θ}, F θ.neg ↔ F θ)
    (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    (hprop : ∀ {θ}, F θ → θ.IsPropTautology → D θ)
    (hmp : ∀ {θ₁ θ₂}, D (θ₁.imp θ₂) → D θ₁ → D θ₂) {φ ψ : Formula P A}
    (h : D (φ.iff ψ)) : D (ψ.iff φ) := by
  obtain ⟨hφ, hψ⟩ := (hilbert_iff_of hneg hand).mp (hF h)
  have ht : F ((φ.iff ψ).imp (ψ.iff φ)) := by
    simp only [hilbert_imp_of hneg hand, hilbert_iff_of hneg hand]
    exact ⟨⟨hφ, hψ⟩, ⟨hψ, hφ⟩⟩
  exact hmp (hprop ht (taut_iff_symm φ ψ)) h

private theorem hilbert_iff_trans {D F : Formula P A → Prop}
    (hF : ∀ {θ}, D θ → F θ) (hneg : ∀ {θ}, F θ.neg ↔ F θ)
    (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    (hprop : ∀ {θ}, F θ → θ.IsPropTautology → D θ)
    (hmp : ∀ {θ₁ θ₂}, D (θ₁.imp θ₂) → D θ₁ → D θ₂) {φ ψ χ : Formula P A}
    (h₁ : D (φ.iff ψ)) (h₂ : D (ψ.iff χ)) : D (φ.iff χ) := by
  obtain ⟨hφ, hψ⟩ := (hilbert_iff_of hneg hand).mp (hF h₁)
  obtain ⟨_, hχ⟩ := (hilbert_iff_of hneg hand).mp (hF h₂)
  have ht : F ((φ.iff ψ).imp ((ψ.iff χ).imp (φ.iff χ))) := by
    simp only [hilbert_imp_of hneg hand, hilbert_iff_of hneg hand]
    exact ⟨⟨hφ, hψ⟩, ⟨⟨hψ, hχ⟩, ⟨hφ, hχ⟩⟩⟩
  exact hmp (hmp (hprop ht (taut_iff_trans φ ψ χ)) h₁) h₂

private theorem hilbert_iff_mp {D F : Formula P A → Prop}
    (hF : ∀ {θ}, D θ → F θ) (hneg : ∀ {θ}, F θ.neg ↔ F θ)
    (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    (hprop : ∀ {θ}, F θ → θ.IsPropTautology → D θ)
    (hmp : ∀ {θ₁ θ₂}, D (θ₁.imp θ₂) → D θ₁ → D θ₂) {φ ψ : Formula P A}
    (h : D (φ.iff ψ)) : D (φ.imp ψ) := by
  obtain ⟨hφ, hψ⟩ := (hilbert_iff_of hneg hand).mp (hF h)
  have ht : F ((φ.iff ψ).imp (φ.imp ψ)) := by
    simp only [hilbert_imp_of hneg hand, hilbert_iff_of hneg hand]
    exact ⟨⟨hφ, hψ⟩, ⟨hφ, hψ⟩⟩
  exact hmp (hprop ht (taut_iff_mp φ ψ)) h

private theorem hilbert_iff_mpr {D F : Formula P A → Prop}
    (hF : ∀ {θ}, D θ → F θ) (hneg : ∀ {θ}, F θ.neg ↔ F θ)
    (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    (hprop : ∀ {θ}, F θ → θ.IsPropTautology → D θ)
    (hmp : ∀ {θ₁ θ₂}, D (θ₁.imp θ₂) → D θ₁ → D θ₂) {φ ψ : Formula P A}
    (h : D (φ.iff ψ)) : D (ψ.imp φ) := by
  obtain ⟨hφ, hψ⟩ := (hilbert_iff_of hneg hand).mp (hF h)
  have ht : F ((φ.iff ψ).imp (ψ.imp φ)) := by
    simp only [hilbert_imp_of hneg hand, hilbert_iff_of hneg hand]
    exact ⟨⟨hφ, hψ⟩, ⟨hψ, hφ⟩⟩
  exact hmp (hprop ht (taut_iff_mpr φ ψ)) h

private theorem hilbert_box_imp {D F : Formula P A → Prop}
    (hF : ∀ {θ}, D θ → F θ) (hneg : ∀ {θ}, F θ.neg ↔ F θ)
    (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    (hk : ∀ (a : A) {θ₁ θ₂}, F θ₁ → F θ₂ →
      D ((Formula.box a (θ₁.imp θ₂)).imp ((Formula.box a θ₁).imp (Formula.box a θ₂))))
    (hmp : ∀ {θ₁ θ₂}, D (θ₁.imp θ₂) → D θ₁ → D θ₂)
    (hnec : ∀ (a : A) {θ}, D θ → D (Formula.box a θ))
    (a : A) {φ ψ : Formula P A} (h : D (φ.imp ψ)) :
    D ((Formula.box a φ).imp (Formula.box a ψ)) := by
  obtain ⟨hφ, hψ⟩ := (hilbert_imp_of hneg hand).mp (hF h)
  exact hmp (hk a hφ hψ) (hnec a h)

private theorem hilbert_ar {D F : Formula P A → Prop} {op : Formula P A → Formula P A}
    (hF : ∀ {θ}, D θ → F θ) (hneg : ∀ {θ}, F θ.neg ↔ F θ)
    (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    (hop : ∀ {θ}, F (op θ) ↔ F θ)
    (hprop : ∀ {θ}, F θ → θ.IsPropTautology → D θ)
    (hmp : ∀ {θ₁ θ₂}, D (θ₁.imp θ₂) → D θ₁ → D θ₂)
    (hreOp : ∀ {χ ψ : Formula P A}, D (χ.iff ψ) → D ((op χ).iff (op ψ)))
    (hq2 : ∀ {θ₁ θ₂}, F θ₁ → F θ₂ → D ((op (θ₁.or θ₂)).iff ((op θ₁).or (op θ₂))))
    {φ ψ : Formula P A} (h : D (φ.imp ψ)) : D ((op φ).imp (op ψ)) := by
  obtain ⟨hφ, hψ⟩ := (hilbert_imp_of hneg hand).mp (hF h)
  have hstep2F : F ((φ.imp ψ).imp ((φ.or ψ).iff ψ)) := by
    simp only [hilbert_imp_of hneg hand, hilbert_iff_of hneg hand, hilbert_or_of hneg hand]
    exact ⟨⟨hφ, hψ⟩, ⟨⟨hφ, hψ⟩, hψ⟩⟩
  have hstep2 := hmp (hprop hstep2F (taut_or_iff_right_of_imp φ ψ)) h
  have hsymm := hilbert_iff_symm hF (fun {θ} ↦ @hneg θ) (fun {θ₁ θ₂} ↦ @hand θ₁ θ₂) hprop hmp
    (hq2 hφ hψ)
  have hstep5 := hilbert_iff_trans hF (fun {θ} ↦ @hneg θ) (fun {θ₁ θ₂} ↦ @hand θ₁ θ₂) hprop hmp
    hsymm (hreOp hstep2)
  have hconclF : F ((((op φ).or (op ψ)).iff (op ψ)).imp ((op φ).imp (op ψ))) := by
    simp only [hilbert_imp_of hneg hand, hilbert_iff_of hneg hand, hilbert_or_of hneg hand, hop]
    exact ⟨⟨⟨hφ, hψ⟩, hψ⟩, ⟨hφ, hψ⟩⟩
  exact hmp (hprop hconclF (taut_imp_of_or_iff_right (op φ) (op ψ))) hstep5

private theorem hilbert_originNec [Nonempty P] {D F : Formula P A → Prop}
    (hF : ∀ {θ}, D θ → F θ) (hneg : ∀ {θ}, F θ.neg ↔ F θ)
    (hand : ∀ {θ₁ θ₂}, F (θ₁.and θ₂) ↔ F θ₁ ∧ F θ₂)
    (hFatom : ∀ p : P, F (Formula.atom p))
    (hForig : ∀ {θ}, F θ.originBox ↔ F θ)
    (hprop : ∀ {θ}, F θ → θ.IsPropTautology → D θ)
    (hmp : ∀ {θ₁ θ₂}, D (θ₁.imp θ₂) → D θ₁ → D θ₂)
    (hoDual : ∀ {θ}, F θ → D (θ.neg.originBox.iff θ.originBox.neg))
    (hoDisj : ∀ {θ₁ θ₂}, F θ₁ → F θ₂ →
      D ((θ₁.or θ₂).originBox.iff (θ₁.originBox.or θ₂.originBox)))
    (hreOrig : ∀ {χ ψ : Formula P A}, D (χ.iff ψ) → D (χ.originBox.iff ψ.originBox))
    {φ : Formula P A} (h : D φ) : D φ.originBox := by
  let p₀ : P := Classical.arbitrary P
  have hφ : F φ := hF h
  have hp₀ : F (Formula.atom (A := A) p₀) := hFatom p₀
  let topAt : Formula P A := (Formula.atom p₀).or (Formula.atom p₀).neg
  have hstep2 : D (φ.iff topAt) := by
    have ht : (φ.imp (φ.iff topAt)).IsPropTautology := fun v ↦ by
      simp only [topAt, Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_or,
        Formula.propEval_neg]
      cases φ.propEval v <;> cases (Formula.atom (A := A) p₀).propEval v <;> rfl
    have htf : F (φ.imp (φ.iff topAt)) := by
      simp only [topAt, hilbert_imp_of hneg hand, hilbert_iff_of hneg hand,
        hilbert_or_of hneg hand, hneg]
      exact ⟨hφ, ⟨hφ, ⟨hp₀, hp₀⟩⟩⟩
    exact hmp (hprop htf ht) h
  have hstep3F : F ((Formula.atom (A := A) p₀).originBox.or
      (Formula.atom (A := A) p₀).originBox.neg) := by
    simp only [hilbert_or_of hneg hand, hneg, hForig]
    exact ⟨hp₀, hp₀⟩
  have hstep3 := hprop hstep3F (fun v ↦ by simp)
  have hdualSymm := hilbert_iff_symm hF (fun {θ} ↦ @hneg θ) (fun {θ₁ θ₂} ↦ @hand θ₁ θ₂)
    hprop hmp (hoDual hp₀)
  have hreflF : F ((Formula.atom (A := A) p₀).originBox.iff
      (Formula.atom (A := A) p₀).originBox) := by
    simp only [hilbert_iff_of hneg hand, hForig]
    exact ⟨hp₀, hp₀⟩
  have hrefl := hprop hreflF (taut_iff_refl _)
  have hcongrF : F (((Formula.atom (A := A) p₀).originBox.iff
      (Formula.atom (A := A) p₀).originBox).imp
      ((((Formula.atom (A := A) p₀).originBox.neg.iff
        (Formula.atom (A := A) p₀).neg.originBox)).imp
        ((((Formula.atom (A := A) p₀).originBox.or
          (Formula.atom (A := A) p₀).originBox.neg).iff
          ((Formula.atom (A := A) p₀).originBox.or
            (Formula.atom (A := A) p₀).neg.originBox))))) := by
    simp only [hilbert_imp_of hneg hand, hilbert_iff_of hneg hand, hilbert_or_of hneg hand,
      hneg, hForig]
    exact ⟨⟨hp₀, hp₀⟩, ⟨⟨hp₀, hp₀⟩, ⟨⟨hp₀, hp₀⟩, ⟨hp₀, hp₀⟩⟩⟩⟩
  have hcongr := hmp (hmp (hprop hcongrF (taut_iff_congr_or _ _ _ _)) hrefl) hdualSymm
  have hstep4 := hmp (hilbert_iff_mp hF (fun {θ} ↦ @hneg θ) (fun {θ₁ θ₂} ↦ @hand θ₁ θ₂)
    hprop hmp hcongr) hstep3
  have hstep5 := hmp (hilbert_iff_mpr hF (fun {θ} ↦ @hneg θ) (fun {θ₁ θ₂} ↦ @hand θ₁ θ₂)
    hprop hmp (hoDisj hp₀ (hneg.mpr hp₀))) hstep4
  exact hmp (hilbert_iff_mpr hF (fun {θ} ↦ @hneg θ) (fun {θ₁ θ₂} ↦ @hand θ₁ θ₂)
    hprop hmp (hreOrig hstep2)) hstep5

end GenericHilbert

section MLHelpers

variable {P A : Type u}

/-- Reflexivity of provable equivalence in **ML**. -/
theorem DerivesML.iff_refl {φ : Formula P A} (hφ : φ.IsBasicModal) : DerivesML (φ.iff φ) :=
  .prop (by simp [hφ]) (taut_iff_refl φ)

/-- Symmetry of provable equivalence in **ML**. -/
theorem DerivesML.iff_symm {φ ψ : Formula P A} (h : DerivesML (φ.iff ψ)) : DerivesML (ψ.iff φ) :=
  hilbert_iff_symm DerivesML.isBasicModal (fun {θ} ↦ Formula.isBasicModal_neg θ)
    (fun {θ₁ θ₂} ↦ Formula.isBasicModal_and θ₁ θ₂) DerivesML.prop DerivesML.mp h

/-- Transitivity of provable equivalence in **ML**. -/
theorem DerivesML.iff_trans {φ ψ χ : Formula P A} (h₁ : DerivesML (φ.iff ψ))
    (h₂ : DerivesML (ψ.iff χ)) : DerivesML (φ.iff χ) :=
  hilbert_iff_trans DerivesML.isBasicModal (fun {θ} ↦ Formula.isBasicModal_neg θ)
    (fun {θ₁ θ₂} ↦ Formula.isBasicModal_and θ₁ θ₂) DerivesML.prop DerivesML.mp h₁ h₂

/-- Forward implication from a provable equivalence in **ML**. -/
theorem DerivesML.iff_mp {φ ψ : Formula P A} (h : DerivesML (φ.iff ψ)) : DerivesML (φ.imp ψ) :=
  hilbert_iff_mp DerivesML.isBasicModal (fun {θ} ↦ Formula.isBasicModal_neg θ)
    (fun {θ₁ θ₂} ↦ Formula.isBasicModal_and θ₁ θ₂) DerivesML.prop DerivesML.mp h

/-- Backward implication from a provable equivalence in **ML**. -/
theorem DerivesML.iff_mpr {φ ψ : Formula P A} (h : DerivesML (φ.iff ψ)) : DerivesML (ψ.imp φ) :=
  hilbert_iff_mpr DerivesML.isBasicModal (fun {θ} ↦ Formula.isBasicModal_neg θ)
    (fun {θ₁ θ₂} ↦ Formula.isBasicModal_and θ₁ θ₂) DerivesML.prop DerivesML.mp h

/-- Reflexivity of provable implication in **ML**. -/
theorem DerivesML.imp_refl {φ : Formula P A} (hφ : φ.IsBasicModal) : DerivesML (φ.imp φ) :=
  .prop (by simp [hφ]) (taut_imp_refl φ)

/-- Transitivity of provable implication in **ML**. -/
theorem DerivesML.imp_trans {φ ψ χ : Formula P A} (h₁ : DerivesML (φ.imp ψ))
    (h₂ : DerivesML (ψ.imp χ)) : DerivesML (φ.imp χ) := by
  have hbm₁ := h₁.isBasicModal
  have hbm₂ := h₂.isBasicModal
  simp only [Formula.isBasicModal_imp] at hbm₁ hbm₂
  exact .mp (.mp (.prop (by simp [hbm₁.1, hbm₁.2, hbm₂.2]) (taut_imp_trans φ ψ χ)) h₁) h₂

/-- Conjunction introduction in **ML**. -/
theorem DerivesML.and_intro {φ ψ : Formula P A} (h₁ : DerivesML φ) (h₂ : DerivesML ψ) :
    DerivesML (φ.and ψ) :=
  .mp (.mp (.prop (by simp [h₁.isBasicModal, h₂.isBasicModal]) (taut_and_intro φ ψ)) h₁) h₂

/-- Left conjunction elimination in **ML**. -/
theorem DerivesML.and_left {φ ψ : Formula P A} (hφ : φ.IsBasicModal) (hψ : ψ.IsBasicModal) :
    DerivesML ((φ.and ψ).imp φ) :=
  .prop (by simp [hφ, hψ]) (taut_and_left φ ψ)

/-- Right conjunction elimination in **ML**. -/
theorem DerivesML.and_right {φ ψ : Formula P A} (hφ : φ.IsBasicModal) (hψ : ψ.IsBasicModal) :
    DerivesML ((φ.and ψ).imp ψ) :=
  .prop (by simp [hφ, hψ]) (taut_and_right φ ψ)

/-- Contraposition in **ML**. -/
theorem DerivesML.contrapose {φ ψ : Formula P A} (h : DerivesML (φ.imp ψ)) :
    DerivesML (ψ.neg.imp φ.neg) := by
  have hbm := h.isBasicModal
  simp only [Formula.isBasicModal_imp] at hbm
  exact .mp (.prop (by simp [hbm.1, hbm.2]) (taut_contrapose φ ψ)) h

/-- Double negation elimination in **ML**. -/
theorem DerivesML.neg_neg_imp {φ : Formula P A} (hφ : φ.IsBasicModal) :
    DerivesML (φ.neg.neg.imp φ) :=
  .prop (by simp [hφ]) (taut_neg_neg_imp φ)

/-- Double negation introduction in **ML**. -/
theorem DerivesML.imp_neg_neg {φ : Formula P A} (hφ : φ.IsBasicModal) :
    DerivesML (φ.imp φ.neg.neg) :=
  .prop (by simp [hφ]) (taut_imp_neg_neg φ)

/-- Converting `⊢ ¬(φ ∧ ψ)` into `⊢ φ → ¬ψ` in **ML**. -/
theorem DerivesML.imp_neg_of_neg_and {φ ψ : Formula P A} (h : DerivesML (φ.and ψ).neg) :
    DerivesML (φ.imp ψ.neg) := by
  have hbm := h.isBasicModal
  simp only [Formula.isBasicModal_neg, Formula.isBasicModal_and] at hbm
  exact .mp (.prop (by simp [hbm.1, hbm.2]) (taut_neg_imp_imp_neg φ ψ)) h

/-- Converting `⊢ φ → ¬ψ` into `⊢ ¬(φ ∧ ψ)` in **ML**. -/
theorem DerivesML.neg_and_of_imp_neg {φ ψ : Formula P A} (h : DerivesML (φ.imp ψ.neg)) :
    DerivesML (φ.and ψ).neg := by
  have hbm := h.isBasicModal
  simp only [Formula.isBasicModal_imp, Formula.isBasicModal_neg] at hbm
  exact .mp (.prop (by simp [hbm.1, hbm.2]) (taut_imp_neg_imp_neg_and φ ψ)) h

/-- Combining two implications with shared antecedent into a conjunction in **ML**. -/
theorem DerivesML.imp_and {χ φ ψ : Formula P A} (h₁ : DerivesML (χ.imp φ))
    (h₂ : DerivesML (χ.imp ψ)) : DerivesML (χ.imp (φ.and ψ)) := by
  have hbm₁ := h₁.isBasicModal
  have hbm₂ := h₂.isBasicModal
  simp only [Formula.isBasicModal_imp] at hbm₁ hbm₂
  exact .mp (.mp (.prop (by simp [hbm₁.1, hbm₁.2, hbm₂.2]) (taut_and_comb_imp χ φ ψ)) h₁) h₂

/-- Propositional truth $\top$ is derivable in **ML**. -/
theorem DerivesML.top [Nonempty P] : DerivesML (Formula.top : Formula P A) :=
  .prop (by simp) (fun v ↦ by simp)

/-- From $\vdash_{\mathbf{ML}} \chi \to \neg\varphi$ and $\vdash_{\mathbf{ML}} \chi \to \varphi$,
derive $\vdash_{\mathbf{ML}} \neg\chi$. -/
theorem DerivesML.neg_of_imp_both {χ φ : Formula P A} (h₁ : DerivesML (χ.imp φ.neg))
    (h₂ : DerivesML (χ.imp φ)) : DerivesML χ.neg := by
  have hbm₁ := h₁.isBasicModal
  simp only [Formula.isBasicModal_imp, Formula.isBasicModal_neg] at hbm₁
  have ht : ((χ.imp φ.neg).imp ((χ.imp φ).imp χ.neg)).IsPropTautology := fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg]
    cases χ.propEval v <;> cases φ.propEval v <;> rfl
  exact .mp (.mp (.prop (by simp [hbm₁.1, hbm₁.2]) ht) h₁) h₂

/-- Monotonicity of epistemic box $\Box_a$ in **ML**. -/
theorem DerivesML.box_imp (a : A) {φ ψ : Formula P A} (h : DerivesML (φ.imp ψ)) :
    DerivesML ((Formula.box a φ).imp (Formula.box a ψ)) :=
  hilbert_box_imp DerivesML.isBasicModal (fun {θ} ↦ Formula.isBasicModal_neg θ)
    (fun {θ₁ θ₂} ↦ Formula.isBasicModal_and θ₁ θ₂) DerivesML.k DerivesML.mp DerivesML.nec a h

/-- Provable equivalence is preserved by $\Box_a$ in **ML**. -/
theorem DerivesML.box_iff (a : A) {φ ψ : Formula P A} (h : DerivesML (φ.iff ψ)) :
    DerivesML ((Formula.box a φ).iff (Formula.box a ψ)) := by
  have hbm := h.isBasicModal
  simp only [Formula.isBasicModal_iff] at hbm
  have h₁ := DerivesML.box_imp a h.iff_mp
  have h₂ := DerivesML.box_imp a h.iff_mpr
  exact .mp (.mp (.prop (by simp [hbm.1, hbm.2]) (taut_iff_intro _ _)) h₁) h₂

/-- Monotonicity of epistemic diamond $\Diamond_a$ in **ML**. -/
theorem DerivesML.dia_imp (a : A) {φ ψ : Formula P A} (h : DerivesML (φ.imp ψ)) :
    DerivesML ((Formula.dia a φ).imp (Formula.dia a ψ)) :=
  (DerivesML.box_imp a h.contrapose).contrapose

/-- Epistemic box distributes over implication from conjunction of premises into `conjList` in
**ML**. -/
theorem DerivesML.imp_conjList [Nonempty P] {χ : Formula P A} (hχ : χ.IsBasicModal)
    {l : List (Formula P A)} (hl : ∀ ψ ∈ l, ψ.IsBasicModal)
    (h : ∀ ψ ∈ l, DerivesML (χ.imp ψ)) :
    DerivesML (χ.imp (Formula.conjList l)) := by
  induction l with
  | nil => exact .prop (by simp [hχ]) (taut_imp_top χ)
  | cons ψ rest ih =>
    have hrest : ∀ θ ∈ rest, θ.IsBasicModal := fun θ hθ ↦ hl θ (by simp [hθ])
    exact (h ψ (by simp)).imp_and (ih hrest fun θ hθ ↦ h θ (by simp [hθ]))

/-- A finite conjunction `conjList l` implies each of its members in **ML**. -/
theorem DerivesML.conjList_imp_mem [Nonempty P] {l : List (Formula P A)}
    (hl : ∀ ψ ∈ l, ψ.IsBasicModal) {φ : Formula P A} (hφ : φ ∈ l) :
    DerivesML ((Formula.conjList l).imp φ) := by
  induction l with
  | nil => simp at hφ
  | cons ψ rest ih =>
    have hψ : ψ.IsBasicModal := hl ψ (by simp)
    have hrest : ∀ θ ∈ rest, θ.IsBasicModal := fun θ hθ ↦ hl θ (by simp [hθ])
    have hcrest : (Formula.conjList rest).IsBasicModal :=
      (Formula.isBasicModal_conjList rest).mpr hrest
    rcases List.mem_cons.mp hφ with rfl | hmem
    · exact DerivesML.and_left hψ hcrest
    · exact (DerivesML.and_right hψ hcrest).imp_trans (ih hrest hmem)

/-- Subset weakening for `conjList` in **ML**. -/
theorem DerivesML.conjList_imp_of_subset [Nonempty P] {l₁ l₂ : List (Formula P A)}
    (hl₁ : ∀ ψ ∈ l₁, ψ.IsBasicModal) (hl₂ : ∀ ψ ∈ l₂, ψ.IsBasicModal)
    (hsub : ∀ ψ ∈ l₁, ψ ∈ l₂) :
    DerivesML ((Formula.conjList l₂).imp (Formula.conjList l₁)) :=
  DerivesML.imp_conjList ((Formula.isBasicModal_conjList l₂).mpr hl₂) hl₁
    (fun ψ hψ ↦ DerivesML.conjList_imp_mem hl₂ (hsub ψ hψ))

/-- Box distributes over `conjList` in **ML**. -/
theorem DerivesML.conjList_box_imp_box_conjList [Nonempty P] (a : A) {l : List (Formula P A)}
    (hl : ∀ ψ ∈ l, ψ.IsBasicModal) :
    DerivesML ((Formula.conjList (l.map (Formula.box a))).imp
      (Formula.box a (Formula.conjList l))) := by
  induction l with
  | nil =>
    have hbox : DerivesML (Formula.box a (Formula.top : Formula P A)) :=
      .nec a (.prop (by simp) (by intro v; simp))
    exact .mp (.prop (by simp) (taut_imp_of_pos Formula.top (Formula.box a Formula.top))) hbox
  | cons ψ rest ih =>
    have hψ : ψ.IsBasicModal := hl ψ (by simp)
    have hrest : ∀ θ ∈ rest, θ.IsBasicModal := fun θ hθ ↦ hl θ (by simp [hθ])
    have hbmRest : (Formula.conjList rest).IsBasicModal :=
      (Formula.isBasicModal_conjList rest).mpr hrest
    have hbmBoxRest : (Formula.conjList (rest.map (Formula.box a))).IsBasicModal := by
      refine (Formula.isBasicModal_conjList (rest.map (Formula.box a))).mpr ?_
      intro y hy
      obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hy
      exact hrest θ hθ
    have h1 : DerivesML ((Formula.conjList ((ψ :: rest).map (Formula.box a))).imp
        (Formula.box a ψ)) :=
      DerivesML.and_left (by simp [hψ]) hbmBoxRest
    have h2 : DerivesML ((Formula.conjList ((ψ :: rest).map (Formula.box a))).imp
        (Formula.box a (Formula.conjList rest))) :=
      (DerivesML.and_right (by simp [hψ]) hbmBoxRest).imp_trans (ih hrest)
    have himp : DerivesML (Formula.box a
        (ψ.imp ((Formula.conjList rest).imp (ψ.and (Formula.conjList rest))))) :=
      .nec a (.prop (by simp [hψ, hbmRest]) (taut_and_intro ψ (Formula.conjList rest)))
    have hk₁ : DerivesML ((Formula.box a ψ).imp
        (Formula.box a ((Formula.conjList rest).imp (ψ.and (Formula.conjList rest))))) :=
      .mp (.k a hψ (by simp [hψ, hbmRest])) himp
    have hk₂ : DerivesML
        ((Formula.box a ((Formula.conjList rest).imp (ψ.and (Formula.conjList rest)))).imp
          ((Formula.box a (Formula.conjList rest)).imp
            (Formula.box a (ψ.and (Formula.conjList rest))))) :=
      .k a hbmRest (by simp [hψ, hbmRest])
    have hm := h1.imp_trans (hk₁.imp_trans hk₂)
    have hcur : DerivesML
        (((Formula.conjList ((ψ :: rest).map (Formula.box a))).imp
          ((Formula.box a (Formula.conjList rest)).imp
            (Formula.box a (ψ.and (Formula.conjList rest))))).imp
          (((Formula.conjList ((ψ :: rest).map (Formula.box a))).imp
            (Formula.box a (Formula.conjList rest))).imp
            ((Formula.conjList ((ψ :: rest).map (Formula.box a))).imp
              (Formula.box a (ψ.and (Formula.conjList rest)))))) :=
      .prop (by simp [hψ, hbmRest, hbmBoxRest]) (taut_curry_imp _ _ _)
    exact .mp (.mp hcur hm) h2

end MLHelpers

section PaperExampleDerivations

variable {P A : Type u}

/-- Example derivation of the refinement monotonicity rule **AR**: from
$\vdash_{\mathbf{RML}} \varphi \to \psi$, infer
$\vdash_{\mathbf{RML}} \langle\leftleftarrows\rangle\varphi \to
\langle\leftleftarrows\rangle\psi$. -/
theorem DerivesRML.ar [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesRML (φ.imp ψ)) : DerivesRML (φ.rmlDia.imp ψ.rmlDia) := by
  let p₀ : P := Classical.arbitrary P
  refine hilbert_ar (F := Formula.IsRmlFormula) (op := Formula.rmlDia)
    DerivesRML.isRmlFormula (fun {θ} ↦ Formula.isRmlFormula_neg θ)
    (fun {θ₁ θ₂} ↦ Formula.isRmlFormula_and θ₁ θ₂) (fun {θ} ↦ Formula.isRmlFormula_rmlDia θ)
    DerivesRML.prop DerivesRML.mp (fun hiff ↦ ?_) DerivesRML.rq2 h
  simpa [Formula.substAtom_rmlDia, Formula.substAtom_atom_self] using
    DerivesRML.re (p := p₀) (φ := (Formula.atom p₀).rmlDia) (by simp) hiff

/-- Origin necessitation is derivable in **OML**: from $\vdash_{\mathbf{OML}} \varphi$, infer
$\vdash_{\mathbf{OML}} [\circ]\varphi$. -/
theorem DerivesOML.originNec [Nonempty P] {φ : Formula P A} (h : DerivesOML φ) :
    DerivesOML φ.originBox := by
  let p₀ : P := Classical.arbitrary P
  refine hilbert_originNec (F := Formula.IsOmlFormula)
    DerivesOML.isOmlFormula (fun {θ} ↦ Formula.isOmlFormula_neg θ)
    (fun {θ₁ θ₂} ↦ Formula.isOmlFormula_and θ₁ θ₂) (fun p ↦ Formula.isOmlFormula_atom p)
    (fun {θ} ↦ Formula.isOmlFormula_originBox θ) DerivesOML.prop DerivesOML.mp
    DerivesOML.oDual DerivesOML.oDisj (fun hiff ↦ ?_) h
  simpa [Formula.substAtom_originBox, Formula.substAtom_atom_self] using
    DerivesOML.re (p := p₀) (φ := (Formula.atom (A := A) p₀).originBox) (by simp) hiff

/-- Monotonicity rule for $\langle\rightrightarrows\rangle$ in **SML**: from
$\vdash_{\mathbf{SML}} \varphi \to \psi$, infer
$\vdash_{\mathbf{SML}} \langle\rightrightarrows\rangle\varphi \to
\langle\rightrightarrows\rangle\psi$. -/
theorem DerivesSML.ar [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesSML (φ.imp ψ)) : DerivesSML (φ.smlDia.imp ψ.smlDia) := by
  let p₀ : P := Classical.arbitrary P
  refine hilbert_ar (F := Formula.IsSmlFormula) (op := Formula.smlDia)
    DerivesSML.isSmlFormula (fun {θ} ↦ Formula.isSmlFormula_neg θ)
    (fun {θ₁ θ₂} ↦ Formula.isSmlFormula_and θ₁ θ₂) (fun {θ} ↦ Formula.isSmlFormula_smlDia θ)
    DerivesSML.prop DerivesSML.mp (fun hiff ↦ ?_) DerivesSML.sq2 h
  simpa [Formula.substAtom_smlDia, Formula.substAtom_atom_self] using
    DerivesSML.re (p := p₀) (φ := (Formula.atom p₀).smlDia) (by simp) hiff

/-- Monotonicity rule for $\langle\leftleftarrows\rangle$ in **ROSML**. -/
theorem DerivesROSML.ar_rmlDia [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesROSML (φ.imp ψ)) : DerivesROSML (φ.rmlDia.imp ψ.rmlDia) := by
  let p₀ : P := Classical.arbitrary P
  refine hilbert_ar (F := fun _ ↦ True) (op := Formula.rmlDia)
    (fun _ ↦ trivial) (fun {_} ↦ Iff.rfl) (fun {_ _} ↦ ⟨fun h₁ ↦ ⟨h₁, h₁⟩, fun _ ↦ trivial⟩)
    (fun {_} ↦ Iff.rfl) (fun _ ht ↦ .prop ht) DerivesROSML.mp (fun hiff ↦ ?_)
    (fun _ _ ↦ .rq2) h
  simpa [Formula.substAtom_rmlDia, Formula.substAtom_atom_self] using
    DerivesROSML.re (p := p₀) (Formula.atom p₀).rmlDia hiff

/-- Monotonicity rule for $\langle\rightrightarrows\rangle$ in **ROSML**. -/
theorem DerivesROSML.ar_smlDia [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesROSML (φ.imp ψ)) : DerivesROSML (φ.smlDia.imp ψ.smlDia) := by
  let p₀ : P := Classical.arbitrary P
  refine hilbert_ar (F := fun _ ↦ True) (op := Formula.smlDia)
    (fun _ ↦ trivial) (fun {_} ↦ Iff.rfl) (fun {_ _} ↦ ⟨fun h₁ ↦ ⟨h₁, h₁⟩, fun _ ↦ trivial⟩)
    (fun {_} ↦ Iff.rfl) (fun _ ht ↦ .prop ht) DerivesROSML.mp (fun hiff ↦ ?_)
    (fun _ _ ↦ .sq2) h
  simpa [Formula.substAtom_smlDia, Formula.substAtom_atom_self] using
    DerivesROSML.re (p := p₀) (Formula.atom p₀).smlDia hiff

/-- Origin necessitation is derivable in **ROSML**. -/
theorem DerivesROSML.originNec [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesROSML φ) :
    DerivesROSML φ.originBox := by
  let p₀ : P := Classical.arbitrary P
  refine hilbert_originNec (F := fun _ ↦ True)
    (fun _ ↦ trivial) (fun {_} ↦ Iff.rfl) (fun {_ _} ↦ ⟨fun h₁ ↦ ⟨h₁, h₁⟩, fun _ ↦ trivial⟩)
    (fun _ ↦ trivial) (fun {_} ↦ Iff.rfl) (fun _ ht ↦ .prop ht) DerivesROSML.mp
    (fun _ ↦ .oDual) (fun _ _ ↦ .oDisj) (fun hiff ↦ ?_) h
  simpa [Formula.substAtom_originBox, Formula.substAtom_atom_self] using
    DerivesROSML.re (p := p₀) (Formula.atom (A := A) p₀).originBox hiff

end PaperExampleDerivations

end Papers.arxiv_2511_22390
