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

public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2511_22390.Syntax

import Mathlib.Data.Fin.Basic

/-!
# Semantics, Simulation, Refinement, and Mutual Factual Ignorance

This module defines Kripke (epistemic) models, the canonical mutual factual ignorance model
$M^\circ$, isolated models, simulation/refinement/bisimulation relations, Tarskian semantics for
the full language $\mathcal{L}$, bisimulation invariance, and all semantic results from Sections 2
and 3 of the paper, including a concrete counterexample to the unrestricted simulation McKinsey
principle together with a repaired validity under mutual-simulation invariance.

## Main declarations

- **Models**: `Papers.arxiv_2511_22390.KripkeModel`, `KripkeModel.originModel`,
  `KripkeModel.isolatedModel`, `KripkeModel.twoAgentExampleModel`.
- **Structural relations**: `IsSimulation`, `IsRefinement`, `IsBisimulation`, `Simulates`,
  `Refines`, `Bisimilar`, duality (`simulates_iff_refines`), reflexivity, transitivity, symmetry,
  confluence (`Refines.confluent`, `Simulates.confluent`), and extremal characterizations
  (`originModel_refines`, `simulates_originModel`, `refines_isolatedModel`,
  `bisimilar_isolatedModel_of_refines`).
- **Tarskian semantics**: `Satisfies`, `Valid`, `Satisfiable`, `satisfies_of_isPropTautology`,
  `Bisimilar.satisfies_iff`, `satisfies_substAtom_iff_of_valid_iff`.
- **Refinement and simulation validities**: `valid_rml_T`, `valid_rml_4`, `valid_rml_CR`,
  `valid_rml_MK`, `valid_sml_T`, `valid_sml_4`, `valid_sml_CR`,
  `not_satisfies_sml_MK_box_dia_top`, `not_valid_sml_MK`, `valid_sml_MK_of_mutualSim_invariant`,
  `valid_sml_MK_of_isNegFormula`, `valid_sml_MK_of_isPropFormula`.
- **Preservation and origin results**: `Simulates.satisfies_of_isNegFormula`,
  `exists_isRefinement_originModel`, `valid_of_originModel_rmlBox`,
  `valid_iff_originModel_rmlBox`.
- **Two-agent intended-domain witness**: `twoAgentExampleModel_simulates_originModel`,
  `not_bisimilar_twoAgentExampleModel_originModel`.

## Source correspondence

Anchored to `SimTARK.tex` (arXiv:2511.22390):

- Section 2 ("Structures", "Semantics", two-agent example): `KripkeModel`, `originModel`,
  `IsBisimulation`, `IsSimulation`, `IsRefinement`, `Bisimilar`, `Simulates`, `Refines`,
  `Satisfies`, `Valid`, `Satisfiable`, `twoAgentExampleModel`.
- Section 3 ("Refinement"): `Refines.confluent`, `valid_rml_T`, `valid_rml_4`, `valid_rml_CR`,
  `valid_rml_MK`.
- Section 3 ("Simulation", `propSIMform`): `Simulates.confluent`, `valid_sml_T`, `valid_sml_4`,
  `valid_sml_CR`, `not_valid_sml_MK`, `valid_sml_MK_of_mutualSim_invariant`,
  `Simulates.satisfies_of_isNegFormula`.
- Section 3 ("Mutual Factual Ignorance", `prop:MI2ref`): `originModel_refines`,
  `exists_isRefinement_originModel`, `valid_of_originModel_rmlBox`,
  `valid_iff_originModel_rmlBox`.

## Formalization Notes

In Section 3 (`propSIMform`, item 4), the simulation McKinsey schema
$[\rightrightarrows]\langle\rightrightarrows\rangle\varphi \to
\langle\rightrightarrows\rangle[\rightrightarrows]\varphi$ is asserted to be valid for arbitrary
formulas $\varphi$, on the premise that $M^\circ$ is a maximal simulation with no distinct
simulations beyond itself. However, $M^\circ$ admits non-bisimilar simulations (such as adding a
dead-end state without altering valuations); for $\varphi = \Box_a \Diamond_a \top$, the formula
$[\rightrightarrows]\langle\rightrightarrows\rangle \varphi \to
\langle\rightrightarrows\rangle[\rightrightarrows]\varphi$ fails at every pointed model
(`not_satisfies_sml_MK_box_dia_top`, `not_valid_sml_MK`). The McKinsey schema holds whenever
$\varphi$ is invariant under mutual simulation (`valid_sml_MK_of_mutualSim_invariant`), and in
particular for all formulas in the negative fragment $\mathcal{L}^\Box_-$
(`valid_sml_MK_of_isNegFormula`).
-/

public section

namespace Papers.arxiv_2511_22390

universe u

/-- A Kripke (epistemic) model $M = (S, R, V)$ over propositional atoms `P` and agents `A`,
consisting of a nonempty domain of states, an accessibility relation for each agent, and a
valuation assigning to each state the set of atoms true there. -/
structure KripkeModel (P : Type u) (A : Type u) : Type (u + 1) where
  /-- The domain $S$ of states (worlds). -/
  State : Type u
  /-- The domain of states is nonempty. -/
  nonempty : Nonempty State
  /-- The accessibility relation $R_a \subseteq S \times S$ for each agent $a \in A$. -/
  rel : A → State → Set State
  /-- The valuation $V : S \to \mathcal{P}(P)$ giving the true atoms at each state. -/
  val : State → Set P

namespace KripkeModel

/-- The mutual factual ignorance (origin) model $M^\circ = (\mathcal{P}(P), R^\circ, V^\circ)$,
whose states are all subsets of $P$, with universal accessibility $R^\circ_a = S^\circ \times
S^\circ$ for every agent $a \in A$, and identity valuation $V^\circ(s) = s$. -/
@[expose] def originModel (P A : Type u) : KripkeModel P A where
  State := Set P
  nonempty := ⟨∅⟩
  rel _ _ := Set.univ
  val s := s

theorem originModel_def (P A : Type u) :
    originModel P A = ⟨Set P, ⟨∅⟩, fun (_ : A) (_ : Set P) ↦ Set.univ, fun s ↦ s⟩ := rfl

@[simp, grind =]
theorem originModel_state (P A : Type u) : (originModel P A).State = Set P := rfl

@[simp, grind =]
theorem originModel_rel (P A : Type u) (a : A) (s t : Set P) :
    t ∈ (originModel P A).rel a s ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_univ t⟩

@[simp, grind =]
theorem originModel_val (P A : Type u) (s : Set P) : (originModel P A).val s = s := rfl

/-- The isolated one-state model with valuation `v` and empty accessibility relations for all
agents, serving as a maximal refinement of any pointed model with valuation `v`. -/
@[expose] def isolatedModel {P A : Type u} (v : Set P) : KripkeModel P A where
  State := PUnit
  nonempty := ⟨PUnit.unit⟩
  rel _ _ := ∅
  val _ := v

theorem isolatedModel_def {P A : Type u} (v : Set P) :
    (isolatedModel v : KripkeModel P A) = ⟨PUnit, ⟨PUnit.unit⟩, fun _ _ ↦ ∅, fun _ ↦ v⟩ :=
  rfl

@[simp, grind =]
theorem isolatedModel_state {P A : Type u} (v : Set P) :
    (isolatedModel v : KripkeModel P A).State = PUnit := rfl

@[simp, grind =]
theorem isolatedModel_rel {P A : Type u} (v : Set P) (a : A) (s t : PUnit) :
    t ∈ (isolatedModel v : KripkeModel P A).rel a s ↔ False :=
  ⟨fun h ↦ h, False.elim⟩

@[simp, grind =]
theorem isolatedModel_val {P A : Type u} (v : Set P) (s : PUnit) :
    (isolatedModel v : KripkeModel P A).val s = v := rfl

end KripkeModel

section Relations

variable {P A : Type u}

/-- A nonempty relation $Z \subseteq S \times S'$ is a simulation from $M$ to $M'$ if it satisfies
**atoms** ($V(s) = V'(s')$) and **forth** (every $a$-transition from $s$ is matched by an
$a$-transition from $s'$). -/
@[expose] def IsSimulation (M M' : KripkeModel P A) (Z : M.State → M'.State → Prop) : Prop :=
  (∃ s s', Z s s') ∧
    ∀ s s', Z s s' →
      M.val s = M'.val s' ∧ ∀ a t, t ∈ M.rel a s → ∃ t', t' ∈ M'.rel a s' ∧ Z t t'

theorem isSimulation_def (M M' : KripkeModel P A) (Z : M.State → M'.State → Prop) :
    IsSimulation M M' Z =
      ((∃ s s', Z s s') ∧
        ∀ s s', Z s s' →
          M.val s = M'.val s' ∧ ∀ a t, t ∈ M.rel a s → ∃ t', t' ∈ M'.rel a s' ∧ Z t t') := rfl

/-- A nonempty relation $Z \subseteq S \times S'$ is a refinement from $M$ to $M'$ if it satisfies
**atoms** ($V(s) = V'(s')$) and **back** (every $a$-transition from $s'$ is matched by an
$a$-transition from $s$). -/
@[expose] def IsRefinement (M M' : KripkeModel P A) (Z : M.State → M'.State → Prop) : Prop :=
  (∃ s s', Z s s') ∧
    ∀ s s', Z s s' →
      M.val s = M'.val s' ∧ ∀ a t', t' ∈ M'.rel a s' → ∃ t, t ∈ M.rel a s ∧ Z t t'

theorem isRefinement_def (M M' : KripkeModel P A) (Z : M.State → M'.State → Prop) :
    IsRefinement M M' Z =
      ((∃ s s', Z s s') ∧
        ∀ s s', Z s s' →
          M.val s = M'.val s' ∧ ∀ a t', t' ∈ M'.rel a s' → ∃ t, t ∈ M.rel a s ∧ Z t t') := rfl

/-- A relation $Z \subseteq S \times S'$ is a bisimulation between $M$ and $M'$ if it is both a
simulation and a refinement. -/
@[expose] def IsBisimulation (M M' : KripkeModel P A) (Z : M.State → M'.State → Prop) : Prop :=
  IsSimulation M M' Z ∧ IsRefinement M M' Z

theorem isBisimulation_def (M M' : KripkeModel P A) (Z : M.State → M'.State → Prop) :
    IsBisimulation M M' Z = (IsSimulation M M' Z ∧ IsRefinement M M' Z) := rfl

/-- Pointed simulation relation $M_s \rightrightarrows M'_{s'}$: there is a simulation between $M$
and $M'$ linking $s$ to $s'$. -/
@[expose] def Simulates (M : KripkeModel P A) (s : M.State) (M' : KripkeModel P A) (s' : M'.State) :
    Prop :=
  ∃ Z, IsSimulation M M' Z ∧ Z s s'

theorem simulates_def (M : KripkeModel P A) (s : M.State) (M' : KripkeModel P A) (s' : M'.State) :
    Simulates M s M' s' = (∃ Z, IsSimulation M M' Z ∧ Z s s') := rfl

/-- Pointed refinement relation $M_s \leftleftarrows M'_{s'}$: there is a refinement between $M$
and $M'$ linking $s$ to $s'$. -/
@[expose] def Refines (M : KripkeModel P A) (s : M.State) (M' : KripkeModel P A) (s' : M'.State) :
    Prop :=
  ∃ Z, IsRefinement M M' Z ∧ Z s s'

theorem refines_def (M : KripkeModel P A) (s : M.State) (M' : KripkeModel P A) (s' : M'.State) :
    Refines M s M' s' = (∃ Z, IsRefinement M M' Z ∧ Z s s') := rfl

/-- Pointed bisimilarity $M_s \leftrightarrows M'_{s'}$: there is a bisimulation between $M$ and
$M'$ linking $s$ to $s'$. -/
@[expose] def Bisimilar (M : KripkeModel P A) (s : M.State) (M' : KripkeModel P A) (s' : M'.State) :
    Prop :=
  ∃ Z, IsBisimulation M M' Z ∧ Z s s'

theorem bisimilar_def (M : KripkeModel P A) (s : M.State) (M' : KripkeModel P A) (s' : M'.State) :
    Bisimilar M s M' s' = (∃ Z, IsBisimulation M M' Z ∧ Z s s') := rfl

/-- Duality of simulations and refinements: $Z$ is a simulation from $M$ to $M'$ if and only if
its converse is a refinement from $M'$ to $M$. -/
theorem isSimulation_iff_isRefinement_flip {M M' : KripkeModel P A}
    {Z : M.State → M'.State → Prop} :
    IsSimulation M M' Z ↔ IsRefinement M' M (fun s' s ↦ Z s s') := by
  constructor
  · rintro ⟨⟨s₀, s₀', h₀⟩, h⟩
    refine ⟨⟨s₀', s₀, h₀⟩, fun s' s hz ↦ ?_⟩
    obtain ⟨hval, hforth⟩ := h s s' hz
    exact ⟨hval.symm, hforth⟩
  · rintro ⟨⟨s₀', s₀, h₀⟩, h⟩
    refine ⟨⟨s₀, s₀', h₀⟩, fun s s' hz ↦ ?_⟩
    obtain ⟨hval, hback⟩ := h s' s hz
    exact ⟨hval.symm, hback⟩

/-- Duality of pointed simulation and refinement: $M_s \rightrightarrows M'_{s'}$ if and only if
$M'_{s'} \leftleftarrows M_s$. -/
theorem simulates_iff_refines {M M' : KripkeModel P A} {s : M.State} {s' : M'.State} :
    Simulates M s M' s' ↔ Refines M' s' M s := by
  constructor
  · rintro ⟨Z, hZ, hss'⟩
    exact ⟨fun y x ↦ Z x y, isSimulation_iff_isRefinement_flip.mp hZ, hss'⟩
  · rintro ⟨Z, hZ, hss'⟩
    exact ⟨fun x y ↦ Z y x, isSimulation_iff_isRefinement_flip.mpr hZ, hss'⟩

/-- Bisimulations are closed under converse. -/
theorem IsBisimulation.symm {M M' : KripkeModel P A} {Z : M.State → M'.State → Prop}
    (h : IsBisimulation M M' Z) : IsBisimulation M' M (fun s' s ↦ Z s s') :=
  ⟨isSimulation_iff_isRefinement_flip.mpr h.2, isSimulation_iff_isRefinement_flip.mp h.1⟩

/-- Every pointed model simulates itself. -/
theorem Simulates.refl (M : KripkeModel P A) (s : M.State) : Simulates M s M s := by
  refine ⟨Eq, ⟨⟨s, s, rfl⟩, fun x y hxy ↦ ?_⟩, rfl⟩
  subst hxy
  exact ⟨rfl, fun a t hrel ↦ ⟨t, hrel, rfl⟩⟩

/-- Every pointed model refines itself. -/
theorem Refines.refl (M : KripkeModel P A) (s : M.State) : Refines M s M s :=
  simulates_iff_refines.mp (Simulates.refl M s)

/-- Every pointed model is bisimilar to itself. -/
theorem Bisimilar.refl (M : KripkeModel P A) (s : M.State) : Bisimilar M s M s := by
  refine ⟨Eq, ⟨⟨⟨s, s, rfl⟩, fun x y hxy ↦ ?_⟩, ⟨⟨s, s, rfl⟩, fun x y hxy ↦ ?_⟩⟩, rfl⟩
  · subst hxy
    exact ⟨rfl, fun a t hrel ↦ ⟨t, hrel, rfl⟩⟩
  · subst hxy
    exact ⟨rfl, fun a t hrel ↦ ⟨t, hrel, rfl⟩⟩

/-- Simulation is transitive. -/
theorem Simulates.trans {M₁ M₂ M₃ : KripkeModel P A}
    {s₁ : M₁.State} {s₂ : M₂.State} {s₃ : M₃.State}
    (h₁₂ : Simulates M₁ s₁ M₂ s₂) (h₂₃ : Simulates M₂ s₂ M₃ s₃) :
    Simulates M₁ s₁ M₃ s₃ := by
  rcases h₁₂ with ⟨Z₁, hZ₁, hs₁₂⟩
  rcases h₂₃ with ⟨Z₂, hZ₂, hs₂₃⟩
  refine ⟨fun x z ↦ ∃ y, Z₁ x y ∧ Z₂ y z, ⟨⟨s₁, s₃, s₂, hs₁₂, hs₂₃⟩, ?_⟩, ⟨s₂, hs₁₂, hs₂₃⟩⟩
  rintro x z ⟨y, hxy, hyz⟩
  obtain ⟨hv₁, hf₁⟩ := hZ₁.2 x y hxy
  obtain ⟨hv₂, hf₂⟩ := hZ₂.2 y z hyz
  refine ⟨hv₁.trans hv₂, fun a x' hrel ↦ ?_⟩
  obtain ⟨y', hrel₂, hxy'⟩ := hf₁ a x' hrel
  obtain ⟨z', hrel₃, hyz'⟩ := hf₂ a y' hrel₂
  exact ⟨z', hrel₃, y', hxy', hyz'⟩

/-- Refinement is transitive. -/
theorem Refines.trans {M₁ M₂ M₃ : KripkeModel P A}
    {s₁ : M₁.State} {s₂ : M₂.State} {s₃ : M₃.State}
    (h₁₂ : Refines M₁ s₁ M₂ s₂) (h₂₃ : Refines M₂ s₂ M₃ s₃) :
    Refines M₁ s₁ M₃ s₃ :=
  simulates_iff_refines.mp ((simulates_iff_refines.mpr h₂₃).trans (simulates_iff_refines.mpr h₁₂))

/-- Bisimilarity is symmetric. -/
theorem Bisimilar.symm {M M' : KripkeModel P A} {s : M.State} {s' : M'.State}
    (h : Bisimilar M s M' s') : Bisimilar M' s' M s := by
  rcases h with ⟨Z, hZ, hss'⟩
  exact ⟨fun y x ↦ Z x y, hZ.symm, hss'⟩

/-- Bisimilarity is transitive. -/
theorem Bisimilar.trans {M₁ M₂ M₃ : KripkeModel P A}
    {s₁ : M₁.State} {s₂ : M₂.State} {s₃ : M₃.State}
    (h₁₂ : Bisimilar M₁ s₁ M₂ s₂) (h₂₃ : Bisimilar M₂ s₂ M₃ s₃) :
    Bisimilar M₁ s₁ M₃ s₃ := by
  rcases h₁₂ with ⟨Z₁, hZ₁, hs₁₂⟩
  rcases h₂₃ with ⟨Z₂, hZ₂, hs₂₃⟩
  refine ⟨fun x z ↦ ∃ y, Z₁ x y ∧ Z₂ y z, ⟨⟨⟨s₁, s₃, s₂, hs₁₂, hs₂₃⟩, ?_⟩,
    ⟨⟨s₁, s₃, s₂, hs₁₂, hs₂₃⟩, ?_⟩⟩, ⟨s₂, hs₁₂, hs₂₃⟩⟩
  · rintro x z ⟨y, hxy, hyz⟩
    obtain ⟨hv₁, hf₁⟩ := hZ₁.1.2 x y hxy
    obtain ⟨hv₂, hf₂⟩ := hZ₂.1.2 y z hyz
    refine ⟨hv₁.trans hv₂, fun a x' hrel ↦ ?_⟩
    obtain ⟨y', hrel₂, hxy'⟩ := hf₁ a x' hrel
    obtain ⟨z', hrel₃, hyz'⟩ := hf₂ a y' hrel₂
    exact ⟨z', hrel₃, y', hxy', hyz'⟩
  · rintro x z ⟨y, hxy, hyz⟩
    obtain ⟨hv₁, hb₁⟩ := hZ₁.2.2 x y hxy
    obtain ⟨hv₂, hb₂⟩ := hZ₂.2.2 y z hyz
    refine ⟨hv₁.trans hv₂, fun a z' hrel ↦ ?_⟩
    obtain ⟨y', hrel₂, hyz'⟩ := hb₂ a z' hrel
    obtain ⟨x', hrel₁, hxy'⟩ := hb₁ a y' hrel₂
    exact ⟨x', hrel₁, y', hxy', hyz'⟩

/-- Bisimilar pointed models simulate each other. -/
theorem Bisimilar.simulates {M M' : KripkeModel P A} {s : M.State} {s' : M'.State}
    (h : Bisimilar M s M' s') : Simulates M s M' s' := by
  rcases h with ⟨Z, hZ, hss'⟩
  exact ⟨Z, hZ.1, hss'⟩

/-- Bisimilar pointed models refine each other. -/
theorem Bisimilar.refines {M M' : KripkeModel P A} {s : M.State} {s' : M'.State}
    (h : Bisimilar M s M' s') : Refines M s M' s' := by
  rcases h with ⟨Z, hZ, hss'⟩
  exact ⟨Z, hZ.2, hss'⟩

/-- Simulated pointed states have the same atomic valuation. -/
theorem Simulates.val_eq {M M' : KripkeModel P A} {s : M.State} {s' : M'.State}
    (h : Simulates M s M' s') : M.val s = M'.val s' := by
  rcases h with ⟨Z, hZ, hss'⟩
  exact (hZ.2 s s' hss').1

/-- Refined pointed states have the same atomic valuation. -/
theorem Refines.val_eq {M M' : KripkeModel P A} {s : M.State} {s' : M'.State}
    (h : Refines M s M' s') : M.val s = M'.val s' :=
  (simulates_iff_refines.mpr h).val_eq.symm

/-- Bisimilar pointed states have the same atomic valuation. -/
theorem Bisimilar.val_eq {M M' : KripkeModel P A} {s : M.State} {s' : M'.State}
    (h : Bisimilar M s M' s') : M.val s = M'.val s' :=
  h.simulates.val_eq

/-- Every model $M$ is a refinement of the mutual factual ignorance model $M^\circ$, via the
refinement relation $Z = \{(V(s), s) \mid s \in S\}$. -/
theorem exists_isRefinement_originModel (M : KripkeModel P A) :
    ∃ Z, IsRefinement (KripkeModel.originModel P A) M Z ∧ ∀ s : M.State, Z (M.val s) s := by
  obtain ⟨s₀⟩ := M.nonempty
  refine ⟨fun u s ↦ u = M.val s, ⟨⟨M.val s₀, s₀, rfl⟩, ?_⟩, fun _ ↦ rfl⟩
  rintro u s rfl
  exact ⟨rfl, fun a t _ ↦ ⟨M.val t, trivial, rfl⟩⟩

/-- Every pointed model $M_s$ is a refinement of $M^\circ_{V(s)}$. -/
theorem originModel_refines (M : KripkeModel P A) (s : M.State) :
    Refines (KripkeModel.originModel P A) (M.val s) M s := by
  obtain ⟨Z, hZ, hall⟩ := exists_isRefinement_originModel M
  exact ⟨Z, hZ, hall s⟩

/-- The mutual factual ignorance model $M^\circ_{V(s)}$ simulates every pointed model $M_s$. -/
theorem simulates_originModel (M : KripkeModel P A) (s : M.State) :
    Simulates M s (KripkeModel.originModel P A) (M.val s) :=
  simulates_iff_refines.mpr (originModel_refines M s)

/-- The isolated one-state model at valuation $V(s)$ refines every pointed model $M_s$. -/
theorem refines_isolatedModel (M : KripkeModel P A) (s : M.State) :
    Refines M s (KripkeModel.isolatedModel (M.val s)) PUnit.unit := by
  refine ⟨fun x _ ↦ x = s, ⟨⟨s, PUnit.unit, rfl⟩, ?_⟩, rfl⟩
  rintro x ⟨⟩ rfl
  exact ⟨rfl, fun _ _ hrel ↦ False.elim hrel⟩

/-- Every refinement of an isolated model is bisimilar to that isolated model. -/
theorem bisimilar_isolatedModel_of_refines {v : Set P} {M : KripkeModel P A} {s : M.State}
    (h : Refines (KripkeModel.isolatedModel v) PUnit.unit M s) :
    Bisimilar (KripkeModel.isolatedModel v) PUnit.unit M s := by
  rcases h with ⟨Z, hZ, hunit⟩
  refine ⟨Z, ⟨⟨⟨PUnit.unit, s, hunit⟩, ?_⟩, hZ⟩, hunit⟩
  intro u t hut
  exact ⟨(hZ.2 u t hut).1, fun _ _ hrel ↦ False.elim hrel⟩

/-- Pointed refinement is confluent (Church–Rosser): any two refinements of $M_s$ admit a common
refinement, witnessed by the isolated model at valuation $V(s)$. -/
theorem Refines.confluent {M M₁ M₂ : KripkeModel P A}
    {s : M.State} {s₁ : M₁.State} {s₂ : M₂.State}
    (h₁ : Refines M s M₁ s₁) (h₂ : Refines M s M₂ s₂) :
    ∃ (M₃ : KripkeModel P A) (s₃ : M₃.State),
      Refines M₁ s₁ M₃ s₃ ∧ Refines M₂ s₂ M₃ s₃ := by
  refine ⟨KripkeModel.isolatedModel (M.val s), PUnit.unit, ?_, ?_⟩
  · rw [h₁.val_eq]
    exact refines_isolatedModel M₁ s₁
  · rw [h₂.val_eq]
    exact refines_isolatedModel M₂ s₂

/-- Pointed simulation is confluent (Church–Rosser): any two simulations of $M_s$ admit a common
simulation, witnessed by the mutual factual ignorance model $M^\circ_{V(s)}$. -/
theorem Simulates.confluent {M M₁ M₂ : KripkeModel P A}
    {s : M.State} {s₁ : M₁.State} {s₂ : M₂.State}
    (h₁ : Simulates M s M₁ s₁) (h₂ : Simulates M s M₂ s₂) :
    ∃ (M₃ : KripkeModel P A) (s₃ : M₃.State),
      Simulates M₁ s₁ M₃ s₃ ∧ Simulates M₂ s₂ M₃ s₃ := by
  refine ⟨KripkeModel.originModel P A, M.val s, ?_, ?_⟩
  · rw [h₁.val_eq]
    exact simulates_originModel M₁ s₁
  · rw [h₂.val_eq]
    exact simulates_originModel M₂ s₂

end Relations

section Semantics

variable {P A : Type u}

/-- Tarskian satisfaction relation $M_s \models \varphi$ for the full language $\mathcal{L}$. -/
@[expose] def Satisfies : (M : KripkeModel P A) → M.State → Formula P A → Prop
  | M, s, .atom p => p ∈ M.val s
  | M, s, .neg φ => ¬ Satisfies M s φ
  | M, s, .and φ ψ => Satisfies M s φ ∧ Satisfies M s ψ
  | M, s, .box a φ => ∀ t, t ∈ M.rel a s → Satisfies M t φ
  | M, s, .rmlBox φ => ∀ (M' : KripkeModel P A) (s' : M'.State), Refines M s M' s' →
      Satisfies M' s' φ
  | M, s, .smlBox φ => ∀ (M' : KripkeModel P A) (s' : M'.State), Simulates M s M' s' →
      Satisfies M' s' φ
  | M, s, .originBox φ => Satisfies (KripkeModel.originModel P A) (M.val s) φ

theorem satisfies_def (M : KripkeModel P A) (s : M.State) (φ : Formula P A) :
    Satisfies M s φ = match φ with
      | .atom p => p ∈ M.val s
      | .neg ψ => ¬ Satisfies M s ψ
      | .and ψ χ => Satisfies M s ψ ∧ Satisfies M s χ
      | .box a ψ => ∀ t, t ∈ M.rel a s → Satisfies M t ψ
      | .rmlBox ψ => ∀ (M' : KripkeModel P A) (s' : M'.State), Refines M s M' s' →
          Satisfies M' s' ψ
      | .smlBox ψ => ∀ (M' : KripkeModel P A) (s' : M'.State), Simulates M s M' s' →
          Satisfies M' s' ψ
      | .originBox ψ => Satisfies (KripkeModel.originModel P A) (M.val s) ψ := by
  let _ := M.val
  cases φ <;> rfl

/-- Semantic validity $\models \varphi$: $\varphi$ holds at every state of every Kripke model. -/
@[expose] def Valid (φ : Formula P A) : Prop :=
  ∀ (M : KripkeModel P A) (s : M.State), Satisfies M s φ

theorem valid_def (φ : Formula P A) :
    Valid φ = (∀ (M : KripkeModel P A) (s : M.State), Satisfies M s φ) := rfl

/-- Semantic satisfiability: $\varphi$ holds at some state of some Kripke model. -/
@[expose] def Satisfiable (φ : Formula P A) : Prop :=
  ∃ (M : KripkeModel P A) (s : M.State), Satisfies M s φ

theorem satisfiable_def (φ : Formula P A) :
    Satisfiable φ = (∃ (M : KripkeModel P A) (s : M.State), Satisfies M s φ) := rfl

@[simp, grind =]
theorem satisfies_atom (M : KripkeModel P A) (s : M.State) (p : P) :
    Satisfies M s (.atom p) ↔ p ∈ M.val s := by rfl

@[simp, grind =]
theorem satisfies_neg (M : KripkeModel P A) (s : M.State) (φ : Formula P A) :
    Satisfies M s φ.neg ↔ ¬ Satisfies M s φ := by rfl

@[simp, grind =]
theorem satisfies_and (M : KripkeModel P A) (s : M.State) (φ ψ : Formula P A) :
    Satisfies M s (φ.and ψ) ↔ Satisfies M s φ ∧ Satisfies M s ψ := by rfl

@[simp, grind =]
theorem satisfies_box (M : KripkeModel P A) (s : M.State) (a : A) (φ : Formula P A) :
    Satisfies M s (.box a φ) ↔ ∀ t, t ∈ M.rel a s → Satisfies M t φ := by rfl

@[simp, grind =]
theorem satisfies_rmlBox (M : KripkeModel P A) (s : M.State) (φ : Formula P A) :
    Satisfies M s φ.rmlBox ↔
      ∀ (M' : KripkeModel P A) (s' : M'.State), Refines M s M' s' → Satisfies M' s' φ := by rfl

@[simp, grind =]
theorem satisfies_smlBox (M : KripkeModel P A) (s : M.State) (φ : Formula P A) :
    Satisfies M s φ.smlBox ↔
      ∀ (M' : KripkeModel P A) (s' : M'.State), Simulates M s M' s' → Satisfies M' s' φ := by rfl

@[simp, grind =]
theorem satisfies_originBox (M : KripkeModel P A) (s : M.State) (φ : Formula P A) :
    Satisfies M s φ.originBox ↔ Satisfies (KripkeModel.originModel P A) (M.val s) φ := by rfl

@[simp, grind =]
theorem satisfies_or (M : KripkeModel P A) (s : M.State) (φ ψ : Formula P A) :
    Satisfies M s (φ.or ψ) ↔ Satisfies M s φ ∨ Satisfies M s ψ := by
  classical
  simp only [Formula.or_def, satisfies_neg M s, satisfies_and M s]
  tauto

@[simp, grind =]
theorem satisfies_imp (M : KripkeModel P A) (s : M.State) (φ ψ : Formula P A) :
    Satisfies M s (φ.imp ψ) ↔ (Satisfies M s φ → Satisfies M s ψ) := by
  classical
  simp only [Formula.imp_def, satisfies_or M s, satisfies_neg M s]
  tauto

@[simp, grind =]
theorem satisfies_iff (M : KripkeModel P A) (s : M.State) (φ ψ : Formula P A) :
    Satisfies M s (φ.iff ψ) ↔ (Satisfies M s φ ↔ Satisfies M s ψ) := by
  simp only [Formula.iff_def, satisfies_and M s, satisfies_imp M s]
  tauto

@[simp, grind =]
theorem satisfies_topOf (M : KripkeModel P A) (s : M.State) (p : P) :
    Satisfies M s (.topOf p) ↔ True := by
  classical
  simp only [Formula.topOf_def, satisfies_or, satisfies_neg, satisfies_atom, iff_true]
  exact Classical.em (p ∈ M.val s)

@[simp, grind =]
theorem satisfies_botOf (M : KripkeModel P A) (s : M.State) (p : P) :
    Satisfies M s (.botOf p) ↔ False := by
  simp [Formula.botOf_def, satisfies_neg M s]

@[simp, grind =]
theorem satisfies_top [Nonempty P] (M : KripkeModel P A) (s : M.State) :
    Satisfies M s Formula.top ↔ True := by
  simp [Formula.top_def, satisfies_topOf M s]

@[simp, grind =]
theorem satisfies_bot [Nonempty P] (M : KripkeModel P A) (s : M.State) :
    Satisfies M s Formula.bot ↔ False := by
  simp [Formula.bot_def, satisfies_botOf M s]

@[simp, grind =]
theorem satisfies_dia (M : KripkeModel P A) (s : M.State) (a : A) (φ : Formula P A) :
    Satisfies M s (.dia a φ) ↔ ∃ t, t ∈ M.rel a s ∧ Satisfies M t φ := by
  classical
  simp only [Formula.dia_def, satisfies_neg M s, satisfies_box M s]
  push Not
  constructor
  · rintro ⟨t, ht, hneg⟩
    exact ⟨t, ht, not_not.mp ((not_congr (satisfies_neg M t φ)).mp hneg)⟩
  · rintro ⟨t, ht, hsat⟩
    exact ⟨t, ht, (not_congr (satisfies_neg M t φ)).mpr (not_not.mpr hsat)⟩

@[simp, grind =]
theorem satisfies_rmlDia (M : KripkeModel P A) (s : M.State) (φ : Formula P A) :
    Satisfies M s φ.rmlDia ↔
      ∃ (M' : KripkeModel P A) (s' : M'.State), Refines M s M' s' ∧ Satisfies M' s' φ := by
  classical
  simp only [Formula.rmlDia_def, satisfies_neg M s, satisfies_rmlBox M s]
  push Not
  constructor
  · rintro ⟨M', s', href, hneg⟩
    exact ⟨M', s', href, not_not.mp ((not_congr (satisfies_neg M' s' φ)).mp hneg)⟩
  · rintro ⟨M', s', href, hsat⟩
    exact ⟨M', s', href, (not_congr (satisfies_neg M' s' φ)).mpr (not_not.mpr hsat)⟩

@[simp, grind =]
theorem satisfies_smlDia (M : KripkeModel P A) (s : M.State) (φ : Formula P A) :
    Satisfies M s φ.smlDia ↔
      ∃ (M' : KripkeModel P A) (s' : M'.State), Simulates M s M' s' ∧ Satisfies M' s' φ := by
  classical
  simp only [Formula.smlDia_def, satisfies_neg M s, satisfies_smlBox M s]
  push Not
  constructor
  · rintro ⟨M', s', hsim, hneg⟩
    exact ⟨M', s', hsim, not_not.mp ((not_congr (satisfies_neg M' s' φ)).mp hneg)⟩
  · rintro ⟨M', s', hsim, hsat⟩
    exact ⟨M', s', hsim, (not_congr (satisfies_neg M' s' φ)).mpr (not_not.mpr hsat)⟩

@[simp, grind =]
theorem satisfies_conjList [Nonempty P] (M : KripkeModel P A) (s : M.State)
    (l : List (Formula P A)) :
    Satisfies M s (.conjList l) ↔ ∀ φ ∈ l, Satisfies M s φ := by
  induction l with
  | nil => simp [satisfies_top M s]
  | cons φ rest ih => simp [satisfies_and M s, ih]

@[simp, grind =]
theorem satisfies_disjList [Nonempty P] (M : KripkeModel P A) (s : M.State)
    (l : List (Formula P A)) :
    Satisfies M s (.disjList l) ↔ ∃ φ ∈ l, Satisfies M s φ := by
  induction l with
  | nil => simp [satisfies_bot M s]
  | cons φ rest ih => simp [satisfies_or M s, ih]

@[simp, grind =]
theorem satisfies_cover [Nonempty P] (M : KripkeModel P A) (s : M.State) (a : A)
    (Φ : List (Formula P A)) :
    Satisfies M s (.cover a Φ) ↔
      (∀ φ ∈ Φ, ∃ t, t ∈ M.rel a s ∧ Satisfies M t φ) ∧
        ∀ t, t ∈ M.rel a s → ∃ φ ∈ Φ, Satisfies M t φ := by
  simp [Formula.cover_def, satisfies_and M s, satisfies_conjList M s,
    satisfies_box M s, satisfies_dia M s]

/-- Satisfaction of a propositional formula depends only on the atomic valuation at the state. -/
theorem satisfies_isPropFormula_iff_of_val_eq {M M' : KripkeModel P A}
    {s : M.State} {s' : M'.State} {φ : Formula P A}
    (hφ : φ.IsPropFormula) (hval : M.val s = M'.val s') :
    Satisfies M s φ ↔ Satisfies M' s' φ := by
  induction φ with
  | atom p => simp [hval]
  | neg _ ih => simp [ih hφ]
  | and _ _ ih₁ ih₂ => simp [ih₁ hφ.1, ih₂ hφ.2]
  | box _ _ _ => exact False.elim hφ
  | rmlBox _ _ => exact False.elim hφ
  | smlBox _ _ => exact False.elim hφ
  | originBox _ _ => exact False.elim hφ

/-- Relating Boolean evaluation `propEval` to Kripke satisfaction using the truth indicator at
`M_s`. -/
private theorem satisfies_iff_propEval_decide (M : KripkeModel P A) (s : M.State)
    (φ : Formula P A) :
    Satisfies M s φ ↔
      φ.propEval (fun ψ ↦ by classical exact decide (Satisfies M s ψ)) = true := by
  classical
  induction φ with
  | atom p => simp
  | neg ψ ih =>
    simp only [satisfies_neg, Formula.propEval_neg, Bool.not_eq_true']
    rw [ih]
    cases ψ.propEval (fun θ ↦ decide (Satisfies M s θ)) <;> simp
  | and ψ χ ih₁ ih₂ =>
    simp [ih₁, ih₂]
  | box a ψ _ => simp
  | rmlBox ψ _ => simp
  | smlBox ψ _ => simp
  | originBox ψ _ => simp

/-- Every substitution instance of a classical propositional tautology is semantically valid. -/
theorem satisfies_of_isPropTautology {φ : Formula P A} (h : φ.IsPropTautology) : Valid φ := by
  intro M s
  rw [satisfies_iff_propEval_decide M s φ]
  exact h _

/-- On propositional formulas, Kripke satisfaction coincides with `propEval` induced by the state
valuation. -/
theorem satisfies_isPropFormula_iff_propEval (M : KripkeModel P A) (s : M.State)
    {φ : Formula P A} (hφ : φ.IsPropFormula) :
    Satisfies M s φ ↔
      φ.propEval (fun ψ ↦ match ψ with
        | .atom p => by classical exact decide (p ∈ M.val s)
        | _ => false) = true := by
  classical
  rw [satisfies_iff_propEval_decide M s φ]
  have heq := Formula.propEval_eq_of_isPropFormula hφ
    (v₁ := fun ψ ↦ decide (Satisfies M s ψ))
    (v₂ := fun ψ ↦ match ψ with | .atom p => decide (p ∈ M.val s) | _ => false)
    (fun _ ↦ rfl)
  rw [heq]
  rfl

/-- Full language $\mathcal{L}$ is invariant under bisimulation: bisimilar pointed models satisfy
the exact same formulas. -/
theorem Bisimilar.satisfies_iff {M M' : KripkeModel P A} {s : M.State} {s' : M'.State}
    (h : Bisimilar M s M' s') (φ : Formula P A) :
    Satisfies M s φ ↔ Satisfies M' s' φ := by
  induction φ generalizing M M' s s' with
  | atom p => simp [h.val_eq]
  | neg ψ ih => simp [ih h]
  | and ψ χ ih₁ ih₂ => simp [ih₁ h, ih₂ h]
  | box a ψ ih =>
    rcases h with ⟨Z, hZ, hss'⟩
    constructor
    · intro hbox t' hrel'
      obtain ⟨t, hrel, htt'⟩ := (hZ.2.2 s s' hss').2 a t' hrel'
      exact (ih ⟨Z, hZ, htt'⟩).mp (hbox t hrel)
    · intro hbox t hrel
      obtain ⟨t', hrel', htt'⟩ := (hZ.1.2 s s' hss').2 a t hrel
      exact (ih ⟨Z, hZ, htt'⟩).mpr (hbox t' hrel')
  | rmlBox ψ _ =>
    constructor
    · intro hrml M'' s'' href
      exact hrml M'' s'' (h.refines.trans href)
    · intro hrml M'' s'' href
      exact hrml M'' s'' (h.symm.refines.trans href)
  | smlBox ψ _ =>
    constructor
    · intro hsml M'' s'' hsim
      exact hsml M'' s'' (h.simulates.trans hsim)
    · intro hsml M'' s'' hsim
      exact hsml M'' s'' (h.symm.simulates.trans hsim)
  | originBox ψ _ =>
    simp [h.val_eq]

/-- Soundness of the replacement of equivalents rule **RE**: if $\chi \leftrightarrow \psi$ is
valid, then $\varphi[\chi / p] \leftrightarrow \varphi[\psi / p]$ is valid for every formula
$\varphi$. -/
theorem satisfies_substAtom_iff_of_valid_iff {p : P} {χ ψ : Formula P A}
    (h : Valid (χ.iff ψ)) (φ : Formula P A) :
    Valid ((φ.substAtom p χ).iff (φ.substAtom p ψ)) := by
  have heq : ∀ (M : KripkeModel P A) (s : M.State),
      Satisfies M s (φ.substAtom p χ) ↔ Satisfies M s (φ.substAtom p ψ) := by
    induction φ with
    | atom q =>
      intro M s
      classical
      by_cases hq : q = p
      · subst hq
        simpa using (satisfies_iff M s χ ψ).mp (h M s)
      · simp [hq]
    | neg θ ih =>
      intro M s
      simp [ih M s]
    | and θ₁ θ₂ ih₁ ih₂ =>
      intro M s
      simp [ih₁ M s, ih₂ M s]
    | box a θ ih =>
      intro M s
      simp only [Formula.substAtom_box, satisfies_box]
      constructor
      · intro hbox t hrel
        exact (ih M t).mp (hbox t hrel)
      · intro hbox t hrel
        exact (ih M t).mpr (hbox t hrel)
    | rmlBox θ ih =>
      intro M s
      simp only [Formula.substAtom_rmlBox, satisfies_rmlBox]
      constructor
      · intro hrml M' s' href
        exact (ih M' s').mp (hrml M' s' href)
      · intro hrml M' s' href
        exact (ih M' s').mpr (hrml M' s' href)
    | smlBox θ ih =>
      intro M s
      simp only [Formula.substAtom_smlBox, satisfies_smlBox]
      constructor
      · intro hsml M' s' hsim
        exact (ih M' s').mp (hsml M' s' hsim)
      · intro hsml M' s' hsim
        exact (ih M' s').mpr (hsml M' s' hsim)
    | originBox θ ih =>
      intro M s
      simp only [Formula.substAtom_originBox, satisfies_originBox]
      exact ih (KripkeModel.originModel P A) (M.val s)
  intro M s
  exact (satisfies_iff M s _ _).mpr (heq M s)

end Semantics

section Section3Results

variable {P A : Type u}

/-- Reflexivity validity (**T**$^\leftleftarrows$) for refinement quantification:
$\models [\leftleftarrows]\varphi \to \varphi$. -/
theorem valid_rml_T (φ : Formula P A) : Valid (φ.rmlBox.imp φ) := by
  intro M s
  simp only [satisfies_imp, satisfies_rmlBox]
  intro h
  exact h M s (Refines.refl M s)

/-- Transitivity validity (**4**$^\leftleftarrows$) for refinement quantification:
$\models \langle\leftleftarrows\rangle\langle\leftleftarrows\rangle\varphi \to
\langle\leftleftarrows\rangle\varphi$. -/
theorem valid_rml_4 (φ : Formula P A) : Valid (φ.rmlDia.rmlDia.imp φ.rmlDia) := by
  intro M s
  simp only [satisfies_imp, satisfies_rmlDia]
  rintro ⟨M₁, s₁, href₁, M₂, s₂, href₂, hsat⟩
  exact ⟨M₂, s₂, href₁.trans href₂, hsat⟩

/-- Church–Rosser validity (**CR**$^\leftleftarrows$) for refinement quantification:
$\models \langle\leftleftarrows\rangle[\leftleftarrows]\varphi \to
[\leftleftarrows]\langle\leftleftarrows\rangle\varphi$. -/
theorem valid_rml_CR (φ : Formula P A) : Valid (φ.rmlBox.rmlDia.imp φ.rmlDia.rmlBox) := by
  intro M s
  simp only [satisfies_imp, satisfies_rmlDia, satisfies_rmlBox]
  rintro ⟨M₁, s₁, href₁, hbox⟩ M₂ s₂ href₂
  obtain ⟨M₃, s₃, href₁₃, href₂₃⟩ := href₁.confluent href₂
  exact ⟨M₃, s₃, href₂₃, hbox M₃ s₃ href₁₃⟩

/-- McKinsey validity (**MK**$^\leftleftarrows$) for refinement quantification:
$\models [\leftleftarrows]\langle\leftleftarrows\rangle\varphi \to
\langle\leftleftarrows\rangle[\leftleftarrows]\varphi$. -/
theorem valid_rml_MK (φ : Formula P A) : Valid (φ.rmlDia.rmlBox.imp φ.rmlBox.rmlDia) := by
  intro M s
  simp only [satisfies_imp, satisfies_rmlBox, satisfies_rmlDia]
  intro h
  obtain ⟨M₁, s₁, href₁, hsat⟩ := h (KripkeModel.isolatedModel (M.val s)) PUnit.unit
    (refines_isolatedModel M s)
  have hbisim := bisimilar_isolatedModel_of_refines href₁
  refine ⟨KripkeModel.isolatedModel (M.val s), PUnit.unit, refines_isolatedModel M s, ?_⟩
  intro M₂ s₂ href₂
  have hbisim₂ := bisimilar_isolatedModel_of_refines href₂
  exact ((hbisim.symm.trans hbisim₂).satisfies_iff φ).mp hsat

/-- Reflexivity validity (**T**$^\rightrightarrows$) for simulation quantification:
$\models [\rightrightarrows]\varphi \to \varphi$. -/
theorem valid_sml_T (φ : Formula P A) : Valid (φ.smlBox.imp φ) := by
  intro M s
  simp only [satisfies_imp, satisfies_smlBox]
  intro h
  exact h M s (Simulates.refl M s)

/-- Transitivity validity (**4**$^\rightrightarrows$) for simulation quantification:
$\models \langle\rightrightarrows\rangle\langle\rightrightarrows\rangle\varphi \to
\langle\rightrightarrows\rangle\varphi$. -/
theorem valid_sml_4 (φ : Formula P A) : Valid (φ.smlDia.smlDia.imp φ.smlDia) := by
  intro M s
  simp only [satisfies_imp, satisfies_smlDia]
  rintro ⟨M₁, s₁, hsim₁, M₂, s₂, hsim₂, hsat⟩
  exact ⟨M₂, s₂, hsim₁.trans hsim₂, hsat⟩

/-- Church–Rosser validity (**CR**$^\rightrightarrows$) for simulation quantification:
$\models \langle\rightrightarrows\rangle[\rightrightarrows]\varphi \to
[\rightrightarrows]\langle\rightrightarrows\rangle\varphi$. -/
theorem valid_sml_CR (φ : Formula P A) : Valid (φ.smlBox.smlDia.imp φ.smlDia.smlBox) := by
  intro M s
  simp only [satisfies_imp, satisfies_smlDia, satisfies_smlBox]
  rintro ⟨M₁, s₁, hsim₁, hbox⟩ M₂ s₂ hsim₂
  obtain ⟨M₃, s₃, hsim₁₃, hsim₂₃⟩ := hsim₁.confluent hsim₂
  exact ⟨M₃, s₃, hsim₂₃, hbox M₃ s₃ hsim₁₃⟩

/-- Helper model augmenting `M` with a single dead-end state reachable from every state of `M`
along agent `a`, while keeping all existing transitions intact. -/
private def addDeadEndModel (M : KripkeModel P A) (a : A) : KripkeModel P A where
  State := Option M.State
  nonempty := ⟨none⟩
  rel b x := { y |
    match x, y with
    | some s, some t => t ∈ M.rel b s
    | some _, none => b = a
    | none, _ => False }
  val x :=
    match x with
    | some s => M.val s
    | none => ∅

private theorem simulates_addDeadEndModel (M : KripkeModel P A) (s : M.State) (a : A) :
    Simulates M s (addDeadEndModel M a) (some s) := by
  refine ⟨fun x y ↦ y = some x, ⟨⟨s, some s, rfl⟩, ?_⟩, rfl⟩
  rintro x _ rfl
  exact ⟨rfl, fun b t hrel ↦ ⟨some t, hrel, rfl⟩⟩

/-- Helper model making every state reflexive (and retaining all existing transitions of `M`). -/
private def reflexiveClosureModel (M : KripkeModel P A) : KripkeModel P A where
  State := M.State
  nonempty := M.nonempty
  rel b x := { y | y ∈ M.rel b x ∨ x = y }
  val := M.val

private theorem simulates_reflexiveClosureModel (M : KripkeModel P A) (s : M.State) :
    Simulates M s (reflexiveClosureModel M) s := by
  refine ⟨Eq, ⟨⟨s, s, rfl⟩, ?_⟩, rfl⟩
  rintro x y rfl
  exact ⟨rfl, fun b t hrel ↦ ⟨t, Or.inl hrel, rfl⟩⟩

/-- Counterexample to the unrestricted simulation McKinsey principle: for any agent `a` and
nonempty atom type `P`, the formula
$[\rightrightarrows]\langle\rightrightarrows\rangle(\Box_a\Diamond_a\top) \to
\langle\rightrightarrows\rangle[\rightrightarrows](\Box_a\Diamond_a\top)$
fails at every pointed Kripke model $M_s$. -/
theorem not_satisfies_sml_MK_box_dia_top [Nonempty P] (a : A) (M : KripkeModel P A) (s : M.State) :
    ¬ Satisfies M s
      ((Formula.box a (Formula.dia a Formula.top)).smlDia.smlBox.imp
        (Formula.box a (Formula.dia a Formula.top)).smlBox.smlDia) := by
  simp only [satisfies_imp, satisfies_smlBox, satisfies_smlDia, satisfies_box, satisfies_dia,
    satisfies_top, and_true]
  intro h
  have hant : ∀ (M₁ : KripkeModel P A) (s₁ : M₁.State), Simulates M s M₁ s₁ →
      ∃ (M₂ : KripkeModel P A) (s₂ : M₂.State), Simulates M₁ s₁ M₂ s₂ ∧
        ∀ t, t ∈ M₂.rel a s₂ → ∃ u, u ∈ M₂.rel a t := by
    intro M₁ s₁ _
    refine ⟨reflexiveClosureModel M₁, s₁, simulates_reflexiveClosureModel M₁ s₁, ?_⟩
    intro t _
    exact ⟨t, Or.inr rfl⟩
  obtain ⟨M₁, s₁, hsim₁, hcons⟩ := h hant
  have hdead := hcons (addDeadEndModel M₁ a) (some s₁) (simulates_addDeadEndModel M₁ s₁ a)
  obtain ⟨u, hu⟩ := hdead none rfl
  exact hu

/-- The unrestricted simulation McKinsey schema
$[\rightrightarrows]\langle\rightrightarrows\rangle\varphi \to
\langle\rightrightarrows\rangle[\rightrightarrows]\varphi$
is not valid in general whenever $P$ is nonempty and $A$ has an agent `a`. -/
theorem not_valid_sml_MK [Nonempty P] (a : A) :
    ¬ Valid
      ((((Formula.box a (Formula.dia a (Formula.top : Formula P A))).smlDia).smlBox).imp
        (((Formula.box a (Formula.dia a (Formula.top : Formula P A))).smlBox).smlDia)) := by
  intro hval
  exact not_satisfies_sml_MK_box_dia_top a (KripkeModel.isolatedModel (∅ : Set P)) PUnit.unit
    (hval (KripkeModel.isolatedModel (∅ : Set P)) PUnit.unit)

/-- Repaired simulation McKinsey validity: if $\varphi$ is invariant under mutual simulation, then
$[\rightrightarrows]\langle\rightrightarrows\rangle\varphi \to
\langle\rightrightarrows\rangle[\rightrightarrows]\varphi$ is valid. -/
theorem valid_sml_MK_of_mutualSim_invariant {φ : Formula P A}
    (hinv : ∀ (M : KripkeModel P A) (s : M.State) (M' : KripkeModel P A) (s' : M'.State),
      Simulates M s M' s' → Simulates M' s' M s → (Satisfies M s φ ↔ Satisfies M' s' φ)) :
    Valid (φ.smlDia.smlBox.imp φ.smlBox.smlDia) := by
  intro M s
  simp only [satisfies_imp, satisfies_smlBox, satisfies_smlDia]
  intro h
  obtain ⟨M₁, s₁, hsim₁, hsat₁⟩ :=
    h (KripkeModel.originModel P A) (M.val s) (simulates_originModel M s)
  have hv₁ : M₁.val s₁ = M.val s := hsim₁.val_eq.symm
  have hsim₁_back : Simulates M₁ s₁ (KripkeModel.originModel P A) (M.val s) := by
    simpa [hv₁] using simulates_originModel M₁ s₁
  have hsat₀ : Satisfies (KripkeModel.originModel P A) (M.val s) φ :=
    (hinv (KripkeModel.originModel P A) (M.val s) M₁ s₁ hsim₁ hsim₁_back).mpr hsat₁
  refine ⟨KripkeModel.originModel P A, M.val s, simulates_originModel M s, ?_⟩
  intro M₂ s₂ hsim₂
  have hv₂ : M₂.val s₂ = M.val s := hsim₂.val_eq.symm
  have hsim₂_back : Simulates M₂ s₂ (KripkeModel.originModel P A) (M.val s) := by
    simpa [hv₂] using simulates_originModel M₂ s₂
  exact (hinv (KripkeModel.originModel P A) (M.val s) M₂ s₂ hsim₂ hsim₂_back).mp hsat₀

/-- Simulations preserve formulas in the negative (ignorance) fragment $\mathcal{L}^\Box_-$. -/
theorem Simulates.satisfies_of_isNegFormula {M M' : KripkeModel P A}
    {s : M.State} {s' : M'.State} {φ : Formula P A}
    (hneg : φ.IsNegFormula) (hsat : Satisfies M s φ) (hsim : Simulates M s M' s') :
    Satisfies M' s' φ := by
  induction hneg generalizing M M' s s' with
  | atom p =>
    simpa [hsim.val_eq] using hsat
  | negAtom p =>
    simpa [hsim.val_eq] using hsat
  | or _ _ ih₁ ih₂ =>
    rcases (satisfies_or M s _ _).mp hsat with h₁ | h₂
    · exact (satisfies_or M' s' _ _).mpr (Or.inl (ih₁ h₁ hsim))
    · exact (satisfies_or M' s' _ _).mpr (Or.inr (ih₂ h₂ hsim))
  | and _ _ ih₁ ih₂ =>
    exact ⟨ih₁ hsat.1 hsim, ih₂ hsat.2 hsim⟩
  | dia a _ ih =>
    rcases (satisfies_dia M s a _).mp hsat with ⟨t, hrel, ht⟩
    rcases hsim with ⟨Z, hZ, hss'⟩
    obtain ⟨t', hrel', htt'⟩ := (hZ.2 s s' hss').2 a t hrel
    exact (satisfies_dia M' s' a _).mpr ⟨t', hrel', ih ht ⟨Z, hZ, htt'⟩⟩

/-- The simulation McKinsey principle holds for all formulas in the negative fragment
$\mathcal{L}^\Box_-$. -/
theorem valid_sml_MK_of_isNegFormula {φ : Formula P A} (hneg : φ.IsNegFormula) :
    Valid (φ.smlDia.smlBox.imp φ.smlBox.smlDia) :=
  valid_sml_MK_of_mutualSim_invariant fun _ _ _ _ h₁₂ h₂₁ ↦
    ⟨fun h ↦ h₁₂.satisfies_of_isNegFormula hneg h, fun h ↦ h₂₁.satisfies_of_isNegFormula hneg h⟩

/-- The simulation McKinsey principle holds for all propositional formulas $\varphi \in
\mathcal{L}_0$. -/
theorem valid_sml_MK_of_isPropFormula {φ : Formula P A} (hprop : φ.IsPropFormula) :
    Valid (φ.smlDia.smlBox.imp φ.smlBox.smlDia) :=
  valid_sml_MK_of_mutualSim_invariant fun _ _ _ _ h₁₂ _ ↦
    satisfies_isPropFormula_iff_of_val_eq hprop h₁₂.val_eq

/-- If $\varphi$ holds after every refinement of every state of the mutual factual ignorance model
$M^\circ$, then $\varphi$ is valid. -/
theorem valid_of_originModel_rmlBox {φ : Formula P A}
    (h : ∀ v : Set P, Satisfies (KripkeModel.originModel P A) v φ.rmlBox) :
    Valid φ := by
  intro M s
  exact (satisfies_rmlBox (KripkeModel.originModel P A) (M.val s) φ).mp (h (M.val s)) M s
    (originModel_refines M s)

/-- A formula is valid if and only if $[\leftleftarrows]\varphi$ holds at every state of the
mutual factual ignorance model $M^\circ$. -/
theorem valid_iff_originModel_rmlBox (φ : Formula P A) :
    Valid φ ↔ ∀ v : Set P, Satisfies (KripkeModel.originModel P A) v φ.rmlBox := by
  constructor
  · intro hval v M s _
    exact hval M s
  · exact valid_of_originModel_rmlBox

end Section3Results

section TwoAgentExample

/-- The five-state, two-agent epistemic example model from Section 2, where agents `false` ($a$)
and `true` ($b$) both know the single atom `PUnit.unit` ($p$) at the middle state `(2 : Fin 5)`
but are mutually uncertain whether the other knows $p$. -/
@[expose] def KripkeModel.twoAgentExampleModel : KripkeModel PUnit.{1} Bool where
  State := Fin 5
  nonempty := ⟨2⟩
  rel a x := { y |
    x = y ∨
      match a with
      | false => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
      | true => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) }
  val x := if x = 0 ∨ x = 4 then ∅ else {PUnit.unit}

theorem KripkeModel.twoAgentExampleModel_def :
    KripkeModel.twoAgentExampleModel =
      ⟨Fin 5, ⟨2⟩,
        fun a x ↦ { y | x = y ∨ match a with
          | false => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
          | true => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) },
        fun x ↦ if x = 0 ∨ x = 4 then ∅ else {PUnit.unit}⟩ := rfl

@[simp, grind =]
theorem KripkeModel.twoAgentExampleModel_val_two :
    KripkeModel.twoAgentExampleModel.val (2 : Fin 5) = ({PUnit.unit} : Set PUnit.{1}) := by
  change (if (2 : Fin 5) = 0 ∨ (2 : Fin 5) = 4 then ∅ else {PUnit.unit}) = _
  simp

/-- The two-agent example model at state `(2 : Fin 5)` is simulated by the mutual factual
ignorance model $M^\circ_{\{p\}}$. -/
theorem twoAgentExampleModel_simulates_originModel :
    Simulates KripkeModel.twoAgentExampleModel (2 : Fin 5)
      (KripkeModel.originModel PUnit.{1} Bool) ({PUnit.unit} : Set PUnit.{1}) := by
  simpa using simulates_originModel KripkeModel.twoAgentExampleModel (2 : Fin 5)

/-- At state `(2 : Fin 5)` of the two-agent example model, agent `false` ($a$) knows the atom $p$,
witnessing that the two-agent model is strictly more informative than (hence not bisimilar to)
$M^\circ_{\{p\}}$. -/
theorem not_bisimilar_twoAgentExampleModel_originModel :
    ¬ Bisimilar KripkeModel.twoAgentExampleModel (2 : Fin 5)
      (KripkeModel.originModel PUnit.{1} Bool) ({PUnit.unit} : Set PUnit.{1}) := by
  intro hbisim
  have hknow : Satisfies KripkeModel.twoAgentExampleModel (2 : Fin 5)
      (Formula.box false (Formula.atom PUnit.unit)) := by
    intro (t : Fin 5) hrel
    change PUnit.unit ∈ (if t = 0 ∨ t = 4 then (∅ : Set PUnit.{1}) else {PUnit.unit})
    change (2 : Fin 5) = t ∨
      ((2 : Fin 5) = 0 ∧ t = 1) ∨ ((2 : Fin 5) = 1 ∧ t = 0) ∨
      ((2 : Fin 5) = 2 ∧ t = 3) ∨ ((2 : Fin 5) = 3 ∧ t = 2) at hrel
    rcases hrel with rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · simp only [Fin.reduceEq, or_self, ↓reduceIte]; rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simp only [Fin.reduceEq, or_self, ↓reduceIte]; rfl
    · exact absurd h (by decide)
  have horig := (hbisim.satisfies_iff (Formula.box false (Formula.atom PUnit.unit))).mp hknow
  have hbot : PUnit.unit ∈ (∅ : Set PUnit.{1}) := horig (∅ : Set PUnit.{1}) trivial
  exact hbot

end TwoAgentExample

end Papers.arxiv_2511_22390
