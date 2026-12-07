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

public import Papers.arxiv_2511_22390.MLCompleteness

/-!
# Soundness of RML, OML, SML, and ROSML

This module proves semantic soundness of all four extended Hilbert proof systems from Section 4.2
of the paper: **RML**, **OML**, **SML**, and **ROSML**.

In particular:
- Soundness of **RML** (`DerivesRML.sound`) builds the explicit rooted disjoint-union refinement
  witness $M'$ for the right-to-left direction of **RQ4**.
- Soundness of **OML** (`DerivesOML.sound`) verifies **ORI** from the S5 and universal
  accessibility properties of the mutual factual ignorance model $M^\circ$.
- Soundness of **SML** (`DerivesSML.sound`) combines the rooted disjoint-union simulation
  witness $M'$ (`valid_sq4_of_satisfiable`) with `satisfiable_of_consistentML` from
  `MLCompleteness` so that consistency hypotheses on $\mathcal{L}^\Box$ formulas translate into
  semantic satisfiability unconditionally. We also formalize the counterexample showing that
  **SQ4** without consistency (or origin/refinement guards) is unsound
  (`not_valid_sq4_without_consistency`).
- Soundness of **ROSML** (`DerivesROSML.sound`) verifies **SQ4** via `originModel_refines` and
  `valid_sq4_of_satisfiable`.

## Main declarations

- **Agent conjunction semantics**: `Papers.arxiv_2511_22390.satisfies_conjAgents`.
- **RML soundness**: `valid_rq1`, `valid_rq2`, `valid_rq3`, `valid_rq4`,
  `Papers.arxiv_2511_22390.DerivesRML.sound`.
- **OML soundness**: `valid_o1`, `valid_ot`, `valid_o5`, `valid_oExch`, `valid_oFull`,
  `valid_oDual`, `valid_oDisj`, `valid_omp`, `valid_on`,
  `Papers.arxiv_2511_22390.DerivesOML.sound`.
- **SML and ROSML soundness**: `valid_sq1`, `valid_sq2`, `valid_sq3`,
  `valid_sq4_of_satisfiable`, `Papers.arxiv_2511_22390.not_valid_sq4_without_consistency`,
  `Papers.arxiv_2511_22390.DerivesSML.sound`, `valid_sq4`,
  `Papers.arxiv_2511_22390.DerivesROSML.sound`.

## Source correspondence

Anchored to `SimTARK.tex` (arXiv:2511.22390):

- Section 4.1 (`SQ4_cons` counterexample): `not_valid_sq4_without_consistency`.
- Section 4.2 ("Soundness"): `prop:RMLsoundness` (`DerivesRML.sound`), `prop:OMLsoundness`
  (`DerivesOML.sound`), `prop:SMLsoundness` (`DerivesSML.sound`), and `prop:ROSMLsoundness`
  (`DerivesROSML.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22390

universe u

section ConjAgentsSemantics

/-- Satisfaction of an agent-indexed conjunction `conjAgents f` holds if and only if every agent's
conjunct holds. -/
@[simp, grind =]
theorem satisfies_conjAgents {P A : Type u} [Nonempty P] [Fintype A]
    (M : KripkeModel P A) (s : M.State) (f : A → Formula P A) :
    Satisfies M s (conjAgents f) ↔ ∀ a : A, Satisfies M s (f a) := by
  simp only [conjAgents_def, satisfies_conjList, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  constructor
  · intro h a
    exact h (f a) ⟨a, rfl⟩
  · rintro h _ ⟨a, rfl⟩
    exact h a

end ConjAgentsSemantics

section RootedUnionHelper

/-- Disjoint union of an indexed family `ms` of Kripke models augmented with a fresh root state
`none` whose outgoing transitions are prescribed by `edge`. -/
private def rootedUnionModel {P A Idx : Type u} (v₀ : Set P) (ms : Idx → KripkeModel P A)
    (edge : A → (i : Idx) → (ms i).State → Prop) : KripkeModel P A where
  State := Option (Σ i : Idx, (ms i).State)
  nonempty := ⟨none⟩
  rel b x := { y |
    match x, y with
    | none, some ⟨i, u⟩ => edge b i u
    | some ⟨i, u⟩, some ⟨j, v⟩ => ∃ h : i = j, (h ▸ v) ∈ (ms i).rel b u
    | _, _ => False }
  val x :=
    match x with
    | none => v₀
    | some ⟨i, u⟩ => (ms i).val u

private theorem bisimilar_rootedUnionModel {P A Idx : Type u} (v₀ : Set P)
    (ms : Idx → KripkeModel P A) (edge : A → (i : Idx) → (ms i).State → Prop)
    (i : Idx) (u : (ms i).State) :
    Bisimilar (ms i) u (rootedUnionModel v₀ ms edge) (some ⟨i, u⟩) := by
  refine ⟨fun x y ↦ y = some ⟨i, x⟩,
    ⟨⟨⟨u, some ⟨i, u⟩, rfl⟩, ?_⟩, ⟨⟨u, some ⟨i, u⟩, rfl⟩, ?_⟩⟩, rfl⟩
  · rintro x _ rfl
    exact ⟨rfl, fun b v hrel ↦ ⟨some ⟨i, v⟩, ⟨rfl, hrel⟩, rfl⟩⟩
  · rintro x _ rfl
    refine ⟨rfl, fun b y hrel ↦ ?_⟩
    rcases y with _ | ⟨j, v⟩
    · exact False.elim hrel
    · obtain ⟨rfl, hrel'⟩ := hrel
      exact ⟨v, hrel', rfl⟩

end RootedUnionHelper

section MLCoreSoundness

variable {P A : Type u}

private theorem valid_k (a : A) (φ ψ : Formula P A) :
    Valid ((Formula.box a (φ.imp ψ)).imp ((Formula.box a φ).imp (Formula.box a ψ))) := by
  intro M s
  simp only [satisfies_imp, satisfies_box]
  exact fun h₁ h₂ t ht ↦ h₁ t ht (h₂ t ht)

private theorem valid_mp {φ ψ : Formula P A} (h₁ : Valid (φ.imp ψ)) (h₂ : Valid φ) :
    Valid ψ :=
  fun M s ↦ (satisfies_imp M s φ ψ).mp (h₁ M s) (h₂ M s)

private theorem valid_nec (a : A) {φ : Formula P A} (h : Valid φ) :
    Valid (Formula.box a φ) :=
  fun M _ t _ ↦ h M t

end MLCoreSoundness

section RMLSoundness

variable {P A : Type u}

/-- Soundness of **RQ1**: $\models \langle\leftleftarrows\rangle \varphi_0 \leftrightarrow
\varphi_0$ for propositional formulas $\varphi_0 \in \mathcal{L}_0$. -/
theorem valid_rq1 {φ₀ : Formula P A} (h₀ : φ₀.IsPropFormula) : Valid (φ₀.rmlDia.iff φ₀) := by
  intro M s
  simp only [satisfies_iff, satisfies_rmlDia]
  constructor
  · rintro ⟨M', s', href, hsat⟩
    exact (satisfies_isPropFormula_iff_of_val_eq h₀ href.val_eq).mpr hsat
  · intro hsat
    exact ⟨M, s, Refines.refl M s, hsat⟩

/-- Soundness of **RQ2**: $\models \langle\leftleftarrows\rangle(\varphi \vee \psi)
\leftrightarrow (\langle\leftleftarrows\rangle\varphi \vee \langle\leftleftarrows\rangle\psi)$. -/
theorem valid_rq2 (φ ψ : Formula P A) :
    Valid ((φ.or ψ).rmlDia.iff (φ.rmlDia.or ψ.rmlDia)) := by
  intro M s
  simp only [satisfies_iff, satisfies_rmlDia, satisfies_or]
  constructor
  · rintro ⟨M', s', href, h₁ | h₂⟩
    · exact Or.inl ⟨M', s', href, h₁⟩
    · exact Or.inr ⟨M', s', href, h₂⟩
  · rintro (⟨M', s', href, h₁⟩ | ⟨M', s', href, h₂⟩)
    · exact ⟨M', s', href, Or.inl h₁⟩
    · exact ⟨M', s', href, Or.inr h₂⟩

/-- Soundness of **RQ3**: $\models \langle\leftleftarrows\rangle(\varphi_0 \wedge \varphi)
\leftrightarrow (\varphi_0 \wedge \langle\leftleftarrows\rangle\varphi)$ for
$\varphi_0 \in \mathcal{L}_0$. -/
theorem valid_rq3 {φ₀ : Formula P A} (h₀ : φ₀.IsPropFormula) (φ : Formula P A) :
    Valid ((φ₀.and φ).rmlDia.iff (φ₀.and φ.rmlDia)) := by
  intro M s
  simp only [satisfies_iff, satisfies_rmlDia, satisfies_and]
  constructor
  · rintro ⟨M', s', href, h₁, h₂⟩
    exact ⟨(satisfies_isPropFormula_iff_of_val_eq h₀ href.val_eq).mpr h₁, ⟨M', s', href, h₂⟩⟩
  · rintro ⟨h₁, M', s', href, h₂⟩
    exact ⟨M', s', href, (satisfies_isPropFormula_iff_of_val_eq h₀ href.val_eq).mp h₁, h₂⟩

/-- Soundness of **RQ4**: $\models \langle\leftleftarrows\rangle \bigwedge_{a \in A} \nabla_a
\Phi_a \leftrightarrow \bigwedge_{a \in A} \bigwedge_{\varphi \in \Phi_a} \Diamond_a
\langle\leftleftarrows\rangle \varphi$. -/
theorem valid_rq4 [Nonempty P] [Fintype A] (Φ : A → List (Formula P A)) :
    Valid ((conjAgents (fun a ↦ Formula.cover a (Φ a))).rmlDia.iff
      (conjAgents (fun a ↦ Formula.conjList ((Φ a).map (fun φ ↦ Formula.dia a φ.rmlDia))))) := by
  intro M s₀
  simp only [satisfies_iff, satisfies_rmlDia, satisfies_conjAgents, satisfies_conjList,
    List.mem_map]
  constructor
  · rintro ⟨M', s₀', href, hcov⟩ a _ ⟨φ, hφ, rfl⟩
    obtain ⟨hcov₁, _⟩ := (satisfies_cover M' s₀' a (Φ a)).mp (hcov a)
    obtain ⟨t', hrel', hsat'⟩ := hcov₁ φ hφ
    rcases href with ⟨Z, hZ, hss'⟩
    obtain ⟨t, hrel, htt'⟩ := (hZ.2 s₀ s₀' hss').2 a t' hrel'
    exact (satisfies_dia M s₀ a φ.rmlDia).mpr
      ⟨t, hrel, (satisfies_rmlDia M t φ).mpr ⟨M', t', ⟨Z, hZ, htt'⟩, hsat'⟩⟩
  · intro h
    let Idx := Σ a : A, {ψ : Formula P A // ψ ∈ Φ a}
    have hspec : ∀ i : Idx, ∃ (t : M.State) (M' : KripkeModel P A) (s' : M'.State)
        (Z : M.State → M'.State → Prop),
        t ∈ M.rel i.1 s₀ ∧ IsRefinement M M' Z ∧ Z t s' ∧ Satisfies M' s' i.2.1 := by
      intro ⟨a, ⟨φ, hφ⟩⟩
      obtain ⟨t, hrel, hsatDia⟩ :=
        (satisfies_dia M s₀ a φ.rmlDia).mp (h a (Formula.dia a φ.rmlDia) ⟨φ, hφ, rfl⟩)
      obtain ⟨M', s', ⟨Z, hZ, hts'⟩, hsat⟩ := (satisfies_rmlDia M t φ).mp hsatDia
      exact ⟨t, M', s', Z, hrel, hZ, hts', hsat⟩
    let sWit (i : Idx) : M.State := Classical.choose (hspec i)
    let hWit₁ (i : Idx) := Classical.choose_spec (hspec i)
    let mWit (i : Idx) : KripkeModel P A := Classical.choose (hWit₁ i)
    let hWit₂ (i : Idx) := Classical.choose_spec (hWit₁ i)
    let s'Wit (i : Idx) : (mWit i).State := Classical.choose (hWit₂ i)
    let hWit₃ (i : Idx) := Classical.choose_spec (hWit₂ i)
    let ZWit (i : Idx) : M.State → (mWit i).State → Prop := Classical.choose (hWit₃ i)
    let hWit₄ (i : Idx) := Classical.choose_spec (hWit₃ i)
    let edge (b : A) (i : Idx) (u : (mWit i).State) : Prop := b = i.1 ∧ u = s'Wit i
    let M' := rootedUnionModel (M.val s₀) mWit edge
    let Z : M.State → M'.State → Prop := fun x y ↦
      Option.casesOn y (x = s₀) fun ⟨i, u⟩ ↦ ZWit i x u
    have href : Refines M s₀ M' none := by
      refine ⟨Z, ⟨⟨s₀, none, rfl⟩, ?_⟩, rfl⟩
      rintro x y hz
      cases y with
      | none =>
        have hEq : x = s₀ := hz
        subst hEq
        refine ⟨rfl, fun b y' hrel' ↦ ?_⟩
        rcases y' with _ | ⟨j, v⟩
        · exact False.elim hrel'
        · obtain ⟨rfl, rfl⟩ := hrel'
          exact ⟨sWit j, (hWit₄ j).1, (hWit₄ j).2.2.1⟩
      | some iu =>
        obtain ⟨i, u⟩ := iu
        refine ⟨((hWit₄ i).2.1.2 x u hz).1, fun b y' hrel' ↦ ?_⟩
        rcases y' with _ | ⟨j, v⟩
        · exact False.elim hrel'
        · obtain ⟨rfl, hrel''⟩ := hrel'
          exact ((hWit₄ i).2.1.2 x u hz).2 b v hrel''
    refine ⟨M', none, href, fun a ↦ (satisfies_cover M' none a (Φ a)).mpr ⟨?_, ?_⟩⟩
    · intro φ hφ
      let i : Idx := ⟨a, ⟨φ, hφ⟩⟩
      refine ⟨some ⟨i, s'Wit i⟩, ⟨rfl, rfl⟩, ?_⟩
      exact ((bisimilar_rootedUnionModel (M.val s₀) mWit edge i (s'Wit i)).satisfies_iff φ).mp
        (hWit₄ i).2.2.2
    · intro y hrel'
      rcases y with _ | ⟨⟨a', ⟨φ, hφ⟩⟩, u⟩
      · exact False.elim hrel'
      · obtain ⟨rfl, rfl⟩ := hrel'
        refine ⟨φ, hφ, ?_⟩
        exact ((bisimilar_rootedUnionModel (M.val s₀) mWit edge ⟨a, ⟨φ, hφ⟩⟩
          (s'Wit ⟨a, ⟨φ, hφ⟩⟩)).satisfies_iff φ).mp (hWit₄ ⟨a, ⟨φ, hφ⟩⟩).2.2.2

/-- Soundness of **RML**: every formula derivable in `DerivesRML` is valid on all Kripke
models. -/
theorem DerivesRML.sound [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesRML φ) :
    Valid φ := by
  induction h with
  | prop _ htaut => exact satisfies_of_isPropTautology htaut
  | k a _ _ => exact valid_k a _ _
  | mp _ _ ih₁ ih₂ => exact valid_mp ih₁ ih₂
  | nec a _ ih => exact valid_nec a ih
  | re _ _ ih => exact satisfies_substAtom_iff_of_valid_iff ih _
  | rq1 h₀ => exact valid_rq1 h₀
  | rq2 _ _ => exact valid_rq2 _ _
  | rq3 h₀ _ => exact valid_rq3 h₀ _
  | rq4 Φ _ => exact valid_rq4 Φ

end RMLSoundness

section OMLSoundness

variable {P A : Type u}

/-- Soundness of **O1**: $\models [\circ]\varphi_0 \leftrightarrow \varphi_0$ for propositional
formulas $\varphi_0 \in \mathcal{L}_0$. -/
theorem valid_o1 {φ₀ : Formula P A} (h₀ : φ₀.IsPropFormula) : Valid (φ₀.originBox.iff φ₀) := by
  intro M s
  rw [satisfies_iff, satisfies_originBox]
  exact satisfies_isPropFormula_iff_of_val_eq h₀ (KripkeModel.originModel_val P A (M.val s))

/-- Soundness of **OT**: $\models [\circ](\Box_a \varphi \to \varphi)$. -/
theorem valid_ot (a : A) (φ : Formula P A) : Valid (((Formula.box a φ).imp φ).originBox) := by
  suffices h : ∀ v : (KripkeModel.originModel P A).State,
      Satisfies (KripkeModel.originModel P A) v ((Formula.box a φ).imp φ) from
    fun M s ↦ (satisfies_originBox M s _).mpr (h (M.val s))
  intro v
  simp only [satisfies_imp, satisfies_box]
  intro hbox
  exact hbox v trivial

/-- Soundness of **O5**: $\models [\circ](\Diamond_a \varphi \to \Box_a \Diamond_a \varphi)$. -/
theorem valid_o5 (a : A) (φ : Formula P A) :
    Valid (((Formula.dia a φ).imp (Formula.box a (Formula.dia a φ))).originBox) := by
  suffices h : ∀ v : (KripkeModel.originModel P A).State,
      Satisfies (KripkeModel.originModel P A) v
        ((Formula.dia a φ).imp (Formula.box a (Formula.dia a φ))) from
    fun M s ↦ (satisfies_originBox M s _).mpr (h (M.val s))
  intro v
  simp only [satisfies_imp, satisfies_dia, satisfies_box]
  rintro ⟨t, _, hsat⟩ u _
  exact ⟨t, trivial, hsat⟩

/-- Soundness of **OExch**: $\models [\circ](\Box_a \varphi \to \Box_b \varphi)$. -/
theorem valid_oExch (a b : A) (φ : Formula P A) :
    Valid (((Formula.box a φ).imp (Formula.box b φ)).originBox) := by
  suffices h : ∀ v : (KripkeModel.originModel P A).State,
      Satisfies (KripkeModel.originModel P A) v ((Formula.box a φ).imp (Formula.box b φ)) from
    fun M s ↦ (satisfies_originBox M s _).mpr (h (M.val s))
  intro v
  simp only [satisfies_imp, satisfies_box]
  intro hbox t ht
  exact hbox t ht

/-- Soundness of **OFull**: $\models [\circ]\Diamond_a(\bigwedge_{p \in Q_1} p \wedge
\bigwedge_{p \in Q_2} \neg p)$ whenever $Q_1 \cap Q_2 = \emptyset$. -/
theorem valid_oFull [Nonempty P] (a : A) (q₁ q₂ : List P) (hq : ∀ p, p ∈ q₁ → p ∉ q₂) :
    Valid ((Formula.dia a
      ((Formula.conjList (q₁.map Formula.atom)).and
        (Formula.conjList (q₂.map (fun p ↦ (Formula.atom p).neg))))).originBox) := by
  suffices h : ∀ v : (KripkeModel.originModel P A).State,
      Satisfies (KripkeModel.originModel P A) v (Formula.dia a
        ((Formula.conjList (q₁.map Formula.atom)).and
          (Formula.conjList (q₂.map (fun p ↦ (Formula.atom p).neg))))) from
    fun M s ↦ (satisfies_originBox M s _).mpr (h (M.val s))
  intro v
  simp only [satisfies_dia, satisfies_and, satisfies_conjList, List.mem_map]
  refine ⟨({p : P | p ∈ q₁} : (KripkeModel.originModel P A).State), trivial, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hp
  · rintro _ ⟨p, hp, rfl⟩
    exact fun hmem ↦ hq p hmem hp

/-- Soundness of **ODual**: $\models [\circ]\neg\varphi \leftrightarrow \neg[\circ]\varphi$. -/
theorem valid_oDual (φ : Formula P A) : Valid (φ.neg.originBox.iff φ.originBox.neg) := by
  intro M s
  rw [satisfies_iff, satisfies_originBox, satisfies_neg]
  let v : (KripkeModel.originModel P A).State := M.val s
  change (Satisfies (KripkeModel.originModel P A) v φ.neg ↔
    ¬ Satisfies (KripkeModel.originModel P A) v φ)
  simp

/-- Soundness of **ODisj**: $\models [\circ](\varphi \vee \psi) \leftrightarrow
([\circ]\varphi \vee [\circ]\psi)$. -/
theorem valid_oDisj (φ ψ : Formula P A) :
    Valid ((φ.or ψ).originBox.iff (φ.originBox.or ψ.originBox)) := by
  intro M s
  rw [satisfies_iff, satisfies_originBox, satisfies_or]
  let v : (KripkeModel.originModel P A).State := M.val s
  change (Satisfies (KripkeModel.originModel P A) v (φ.or ψ) ↔
    Satisfies (KripkeModel.originModel P A) v φ ∨
      Satisfies (KripkeModel.originModel P A) v ψ)
  simp

/-- Soundness of **OMP**: validity is preserved from $[\circ](\varphi \to \psi)$ and
$[\circ]\varphi$ to $[\circ]\psi$. -/
theorem valid_omp {φ ψ : Formula P A} (h₁ : Valid (φ.imp ψ).originBox)
    (h₂ : Valid φ.originBox) : Valid ψ.originBox := by
  intro M s
  exact (satisfies_imp (KripkeModel.originModel P A) (M.val s) φ ψ).mp
    ((satisfies_originBox M s _).mp (h₁ M s)) ((satisfies_originBox M s _).mp (h₂ M s))

/-- Soundness of **ON**: validity is preserved from $[\circ]\varphi$ to $[\circ]\Box_a\varphi$. -/
theorem valid_on (a : A) {φ : Formula P A} (h : Valid φ.originBox) :
    Valid (Formula.box a φ).originBox :=
  fun _ _ t _ ↦ h (KripkeModel.originModel P A) t

/-- Soundness of **OML**: every formula derivable in `DerivesOML` is valid on all Kripke
models. -/
theorem DerivesOML.sound [Nonempty P] {φ : Formula P A} (h : DerivesOML φ) : Valid φ := by
  induction h with
  | prop _ htaut => exact satisfies_of_isPropTautology htaut
  | k a _ _ => exact valid_k a _ _
  | mp _ _ ih₁ ih₂ => exact valid_mp ih₁ ih₂
  | nec a _ ih => exact valid_nec a ih
  | re _ _ ih => exact satisfies_substAtom_iff_of_valid_iff ih _
  | o1 h₀ => exact valid_o1 h₀
  | ot a _ => exact valid_ot a _
  | o5 a _ => exact valid_o5 a _
  | oExch a b _ => exact valid_oExch a b _
  | oFull a q₁ q₂ hq => exact valid_oFull a q₁ q₂ hq
  | oDual _ => exact valid_oDual _
  | oDisj _ _ => exact valid_oDisj _ _
  | omp _ _ ih₁ ih₂ => exact valid_omp ih₁ ih₂
  | on a _ ih => exact valid_on a ih

end OMLSoundness

section SMLAndROSMLSoundness

variable {P A : Type u}

/-- Soundness of **SQ1**: $\models \langle\rightrightarrows\rangle\varphi_0 \leftrightarrow
\varphi_0$ for propositional formulas $\varphi_0 \in \mathcal{L}_0$. -/
theorem valid_sq1 {φ₀ : Formula P A} (h₀ : φ₀.IsPropFormula) : Valid (φ₀.smlDia.iff φ₀) := by
  intro M s
  simp only [satisfies_iff, satisfies_smlDia]
  constructor
  · rintro ⟨M', s', hsim, hsat⟩
    exact (satisfies_isPropFormula_iff_of_val_eq h₀ hsim.val_eq).mpr hsat
  · intro hsat
    exact ⟨M, s, Simulates.refl M s, hsat⟩

/-- Soundness of **SQ2**: $\models \langle\rightrightarrows\rangle(\varphi \vee \psi)
\leftrightarrow (\langle\rightrightarrows\rangle\varphi \vee
\langle\rightrightarrows\rangle\psi)$. -/
theorem valid_sq2 (φ ψ : Formula P A) :
    Valid ((φ.or ψ).smlDia.iff (φ.smlDia.or ψ.smlDia)) := by
  intro M s
  simp only [satisfies_iff, satisfies_smlDia, satisfies_or]
  constructor
  · rintro ⟨M', s', hsim, h₁ | h₂⟩
    · exact Or.inl ⟨M', s', hsim, h₁⟩
    · exact Or.inr ⟨M', s', hsim, h₂⟩
  · rintro (⟨M', s', hsim, h₁⟩ | ⟨M', s', hsim, h₂⟩)
    · exact ⟨M', s', hsim, Or.inl h₁⟩
    · exact ⟨M', s', hsim, Or.inr h₂⟩

/-- Soundness of **SQ3**: $\models \langle\rightrightarrows\rangle(\varphi_0 \wedge \varphi)
\leftrightarrow (\varphi_0 \wedge \langle\rightrightarrows\rangle\varphi)$ for
$\varphi_0 \in \mathcal{L}_0$. -/
theorem valid_sq3 {φ₀ : Formula P A} (h₀ : φ₀.IsPropFormula) (φ : Formula P A) :
    Valid ((φ₀.and φ).smlDia.iff (φ₀.and φ.smlDia)) := by
  intro M s
  simp only [satisfies_iff, satisfies_smlDia, satisfies_and]
  constructor
  · rintro ⟨M', s', hsim, h₁, h₂⟩
    exact ⟨(satisfies_isPropFormula_iff_of_val_eq h₀ hsim.val_eq).mpr h₁, ⟨M', s', hsim, h₂⟩⟩
  · rintro ⟨h₁, M', s', hsim, h₂⟩
    exact ⟨M', s', hsim, (satisfies_isPropFormula_iff_of_val_eq h₀ hsim.val_eq).mp h₁, h₂⟩

/-- Forward (left-to-right) direction of simulation cover reduction without consistency
assumptions. -/
theorem satisfies_sq4_mp [Nonempty P] [Fintype A] (Φ : A → List (Formula P A))
    (M : KripkeModel P A) (s : M.State)
    (h : Satisfies M s (conjAgents (fun a ↦ Formula.cover a (Φ a))).smlDia) :
    Satisfies M s (conjAgents (fun a ↦
      Formula.box a (Formula.disjList ((Φ a).map Formula.smlDia)))) := by
  obtain ⟨M', s', ⟨Z, hZ, hss'⟩, hcov⟩ := (satisfies_smlDia M s _).mp h
  refine (satisfies_conjAgents M s _).mpr fun a t hrel ↦ ?_
  obtain ⟨t', hrel', htt'⟩ := (hZ.2 s s' hss').2 a t hrel
  obtain ⟨_, hcov₂⟩ := (satisfies_cover M' s' a (Φ a)).mp
    ((satisfies_conjAgents M' s' _).mp hcov a)
  obtain ⟨φ, hφ, hsat'⟩ := hcov₂ t' hrel'
  refine (satisfies_disjList M t _).mpr ⟨φ.smlDia, List.mem_map.mpr ⟨φ, hφ, rfl⟩, ?_⟩
  exact (satisfies_smlDia M t φ).mpr ⟨M', t', ⟨Z, hZ, htt'⟩, hsat'⟩

/-- Semantic soundness of **SQ4**$_{\mathsf{cons}}$: the simulation cover equivalence holds
whenever every formula $\varphi \in \Phi_a$ is semantically satisfiable. -/
theorem valid_sq4_of_satisfiable [Nonempty P] [Fintype A] (Φ : A → List (Formula P A))
    (hsat : ∀ a : A, ∀ φ ∈ Φ a, Satisfiable φ) :
    Valid ((conjAgents (fun a ↦ Formula.cover a (Φ a))).smlDia.iff
      (conjAgents (fun a ↦ Formula.box a (Formula.disjList ((Φ a).map Formula.smlDia))))) := by
  intro M s₀
  refine (satisfies_iff M s₀ _ _).mpr ⟨satisfies_sq4_mp Φ M s₀, fun hbox ↦ ?_⟩
  have hbox' : ∀ a : A, ∀ t : M.State, t ∈ M.rel a s₀ →
      ∃ φ ∈ Φ a, ∃ (M' : KripkeModel P A) (s' : M'.State) (Z : M.State → M'.State → Prop),
        IsSimulation M M' Z ∧ Z t s' ∧ Satisfies M' s' φ := by
    intro a t hrel
    have ht := ((satisfies_conjAgents M s₀ _).mp hbox a) t hrel
    obtain ⟨_, hmem, hsat⟩ := (satisfies_disjList M t _).mp ht
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨M', s', ⟨Z, hZ, hts'⟩, hsat'⟩ := (satisfies_smlDia M t φ).mp hsat
    exact ⟨φ, hφ, M', s', Z, hZ, hts', hsat'⟩
  let IdxL := Σ a : A, {t : M.State // t ∈ M.rel a s₀}
  let IdxR := Σ a : A, {φ : Formula P A // φ ∈ Φ a}
  let Idx := IdxL ⊕ IdxR
  let φL (p : IdxL) : Formula P A := Classical.choose (hbox' p.1 p.2.1 p.2.2)
  let hL₁ (p : IdxL) := Classical.choose_spec (hbox' p.1 p.2.1 p.2.2)
  let mL (p : IdxL) : KripkeModel P A := Classical.choose (hL₁ p).2
  let hL₂ (p : IdxL) := Classical.choose_spec (hL₁ p).2
  let tL (p : IdxL) : (mL p).State := Classical.choose (hL₂ p)
  let hL₃ (p : IdxL) := Classical.choose_spec (hL₂ p)
  let ZL (p : IdxL) : M.State → (mL p).State → Prop := Classical.choose (hL₃ p)
  let hL₄ (p : IdxL) := Classical.choose_spec (hL₃ p)
  let mR (q : IdxR) : KripkeModel P A := Classical.choose (hsat q.1 q.2.1 q.2.2)
  let hR₁ (q : IdxR) := Classical.choose_spec (hsat q.1 q.2.1 q.2.2)
  let tR (q : IdxR) : (mR q).State := Classical.choose (hR₁ q)
  let hR₂ (q : IdxR) := Classical.choose_spec (hR₁ q)
  let ms : Idx → KripkeModel P A
    | .inl p => mL p
    | .inr q => mR q
  let pt : (i : Idx) → (ms i).State
    | .inl p => tL p
    | .inr q => tR q
  let agentOf : Idx → A
    | .inl p => p.1
    | .inr q => q.1
  let edge (b : A) (i : Idx) (u : (ms i).State) : Prop := b = agentOf i ∧ u = pt i
  let M' := rootedUnionModel (M.val s₀) ms edge
  let Z : M.State → M'.State → Prop := fun x y ↦
    Option.casesOn y (x = s₀) fun ⟨i, u⟩ ↦
      Sum.casesOn (motive := fun i ↦ (ms i).State → Prop) i (fun p ↦ ZL p x) (fun _ _ ↦ False) u
  have hsim : Simulates M s₀ M' none := by
    refine ⟨Z, ⟨⟨s₀, none, rfl⟩, ?_⟩, rfl⟩
    rintro x y hz
    cases y with
    | none =>
      have hEq : x = s₀ := hz
      subst hEq
      refine ⟨rfl, fun b t hrel ↦ ?_⟩
      let p : IdxL := ⟨b, ⟨t, hrel⟩⟩
      exact ⟨some ⟨.inl p, pt (.inl p)⟩, ⟨rfl, rfl⟩, (hL₄ p).2.1⟩
    | some iu =>
      obtain ⟨i, u⟩ := iu
      cases i with
      | inl p =>
        refine ⟨((hL₄ p).1.2 x u hz).1, fun b x' hrel ↦ ?_⟩
        obtain ⟨u', hrel', hxu'⟩ := ((hL₄ p).1.2 x u hz).2 b x' hrel
        exact ⟨some ⟨.inl p, u'⟩, ⟨rfl, hrel'⟩, hxu'⟩
      | inr q => exact False.elim hz
  refine (satisfies_smlDia M s₀ _).mpr ⟨M', none, hsim, (satisfies_conjAgents M' none _).mpr ?_⟩
  intro a
  refine (satisfies_cover M' none a (Φ a)).mpr ⟨?_, ?_⟩
  · intro φ hφ
    let q : IdxR := ⟨a, ⟨φ, hφ⟩⟩
    refine ⟨some ⟨.inr q, pt (.inr q)⟩, ⟨rfl, rfl⟩, ?_⟩
    exact ((bisimilar_rootedUnionModel (M.val s₀) ms edge (.inr q) (pt (.inr q))).satisfies_iff
      φ).mp (hR₂ q)
  · intro y hrel'
    rcases y with _ | ⟨i, u⟩
    · exact False.elim hrel'
    · obtain ⟨rfl, rfl⟩ := hrel'
      rcases i with ⟨a', ⟨t, ht⟩⟩ | ⟨a', ⟨φ, hφ⟩⟩
      · refine ⟨φL ⟨a', ⟨t, ht⟩⟩, (hL₁ ⟨a', ⟨t, ht⟩⟩).1, ?_⟩
        exact ((bisimilar_rootedUnionModel (M.val s₀) ms edge (.inl ⟨a', ⟨t, ht⟩⟩)
          (tL ⟨a', ⟨t, ht⟩⟩)).satisfies_iff _).mp (hL₄ ⟨a', ⟨t, ht⟩⟩).2.2
      · refine ⟨φ, hφ, ?_⟩
        exact ((bisimilar_rootedUnionModel (M.val s₀) ms edge (.inr ⟨a', ⟨φ, hφ⟩⟩)
          (tR ⟨a', ⟨φ, hφ⟩⟩)).satisfies_iff _).mp (hR₂ ⟨a', ⟨φ, hφ⟩⟩)

/-- Counterexample showing why consistency is required in **SQ4**$_{\mathsf{cons}}$: with
$\Phi_a = [\top, \bot]$, the right-hand side holds at the isolated one-state model whereas the
left-hand side is false at every pointed model. -/
theorem not_valid_sq4_without_consistency [Nonempty P] [Fintype A] [Nonempty A] :
    ¬ Valid
      ((conjAgents (fun a : A ↦ Formula.cover (P := P) a [Formula.top, Formula.bot])).smlDia.iff
        (conjAgents (fun a : A ↦
          Formula.box a (Formula.disjList
            (([Formula.top, Formula.bot] : List (Formula P A)).map Formula.smlDia))))) := by
  intro hval
  let u₀ : (KripkeModel.isolatedModel (∅ : Set P) : KripkeModel P A).State := PUnit.unit
  have hsat := hval (KripkeModel.isolatedModel (∅ : Set P)) u₀
  have hrhs : Satisfies (KripkeModel.isolatedModel (∅ : Set P) : KripkeModel P A) u₀
      (conjAgents (fun a : A ↦
        Formula.box a (Formula.disjList
          (([Formula.top, Formula.bot] : List (Formula P A)).map Formula.smlDia)))) := by
    simp only [satisfies_conjAgents, satisfies_box]
    intro _ _ hrel
    exact False.elim hrel
  obtain ⟨M', s', _, hcov⟩ :=
    (satisfies_smlDia (KripkeModel.isolatedModel (∅ : Set P) : KripkeModel P A) u₀ _).mp
      (((satisfies_iff (KripkeModel.isolatedModel (∅ : Set P) : KripkeModel P A) u₀ _ _).mp
        hsat).mpr hrhs)
  obtain ⟨a₀⟩ := (‹Nonempty A› : Nonempty A)
  obtain ⟨hcov₁, _⟩ := (satisfies_cover M' s' a₀ [Formula.top, Formula.bot]).mp
    ((satisfies_conjAgents M' s' _).mp hcov a₀)
  obtain ⟨t', _, hbot⟩ := hcov₁ Formula.bot (by simp)
  exact (satisfies_bot M' t').mp hbot

/-- Soundness of **SML**: every formula derivable in `DerivesSML` is valid on all Kripke
models. Uses `satisfiable_of_consistentML` to discharge the consistency side condition of
**SQ4**$_{\mathsf{cons}}$. -/
theorem DerivesSML.sound [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesSML φ) :
    Valid φ := by
  induction h with
  | prop _ htaut => exact satisfies_of_isPropTautology htaut
  | k a _ _ => exact valid_k a _ _
  | mp _ _ ih₁ ih₂ => exact valid_mp ih₁ ih₂
  | nec a _ ih => exact valid_nec a ih
  | re _ _ ih => exact satisfies_substAtom_iff_of_valid_iff ih _
  | sq1 h₀ => exact valid_sq1 h₀
  | sq2 _ _ => exact valid_sq2 _ _
  | sq3 h₀ _ => exact valid_sq3 h₀ _
  | sq4Cons Φ hΦ =>
    exact valid_sq4_of_satisfiable Φ (fun a φ hφ ↦ satisfiable_of_consistentML (hΦ a φ hφ))

/-- Soundness of **SQ4** in **ROSML**: unguarded simulation cover reduction combining
$\Box_a$-disjunctions with origin accessibility. -/
theorem valid_sq4 [Nonempty P] [Fintype A] (Φ : A → List (Formula P A)) :
    Valid ((conjAgents (fun a ↦ Formula.cover a (Φ a))).smlDia.iff
      (conjAgents (fun a ↦
        (Formula.box a (Formula.disjList ((Φ a).map Formula.smlDia))).and
          (Formula.conjList ((Φ a).map (fun φ ↦ Formula.dia a φ.rmlDia))).originBox))) := by
  intro M s
  refine (satisfies_iff M s _ _).mpr ⟨?_, ?_⟩
  · intro hlhs
    refine (satisfies_conjAgents M s _).mpr fun a ↦ ⟨?_, ?_⟩
    · exact (satisfies_conjAgents M s _).mp (satisfies_sq4_mp Φ M s hlhs) a
    · obtain ⟨M', s', _, hcov⟩ := (satisfies_smlDia M s _).mp hlhs
      obtain ⟨hcov₁, _⟩ := (satisfies_cover M' s' a (Φ a)).mp
        ((satisfies_conjAgents M' s' _).mp hcov a)
      let v : (KripkeModel.originModel P A).State := M.val s
      rw [satisfies_originBox]
      change Satisfies (KripkeModel.originModel P A) v
        (Formula.conjList ((Φ a).map (fun φ ↦ Formula.dia a φ.rmlDia)))
      simp only [satisfies_conjList, List.mem_map]
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨t', _, hsat'⟩ := hcov₁ φ hφ
      refine (satisfies_dia (KripkeModel.originModel P A) v a φ.rmlDia).mpr
        ⟨(M'.val t' : (KripkeModel.originModel P A).State), trivial, ?_⟩
      exact (satisfies_rmlDia (KripkeModel.originModel P A)
        (M'.val t' : (KripkeModel.originModel P A).State) φ).mpr
        ⟨M', t', originModel_refines M' t', hsat'⟩
  · intro hrhs
    have hbox : Satisfies M s (conjAgents (fun a ↦
        Formula.box a (Formula.disjList ((Φ a).map Formula.smlDia)))) :=
      (satisfies_conjAgents M s _).mpr fun a ↦ ((satisfies_conjAgents M s _).mp hrhs a).1
    have hsat : ∀ a : A, ∀ φ ∈ Φ a, Satisfiable φ := by
      intro a φ hφ
      have horig := ((satisfies_conjAgents M s _).mp hrhs a).2
      rw [satisfies_originBox] at horig
      let v : (KripkeModel.originModel P A).State := M.val s
      change Satisfies (KripkeModel.originModel P A) v
        (Formula.conjList ((Φ a).map (fun φ ↦ Formula.dia a φ.rmlDia))) at horig
      simp only [satisfies_conjList, List.mem_map] at horig
      obtain ⟨w, _, hrml⟩ := (satisfies_dia (KripkeModel.originModel P A) v a φ.rmlDia).mp
        (horig (Formula.dia a φ.rmlDia) ⟨φ, hφ, rfl⟩)
      obtain ⟨M', s', _, hsat'⟩ :=
        (satisfies_rmlDia (KripkeModel.originModel P A) w φ).mp hrml
      exact ⟨M', s', hsat'⟩
    exact (((satisfies_iff M s _ _).mp (valid_sq4_of_satisfiable Φ hsat M s)).mpr hbox)

/-- Soundness of **ROSML**: every formula derivable in `DerivesROSML` is valid on all Kripke
models. -/
theorem DerivesROSML.sound [Nonempty P] [Fintype A] {φ : Formula P A} (h : DerivesROSML φ) :
    Valid φ := by
  induction h with
  | prop htaut => exact satisfies_of_isPropTautology htaut
  | k a => exact valid_k a _ _
  | mp _ _ ih₁ ih₂ => exact valid_mp ih₁ ih₂
  | nec a _ ih => exact valid_nec a ih
  | re _ _ ih => exact satisfies_substAtom_iff_of_valid_iff ih _
  | rq1 h₀ => exact valid_rq1 h₀
  | rq2 => exact valid_rq2 _ _
  | rq3 h₀ => exact valid_rq3 h₀ _
  | rq4 Φ => exact valid_rq4 Φ
  | o1 h₀ => exact valid_o1 h₀
  | ot a => exact valid_ot a _
  | o5 a => exact valid_o5 a _
  | oExch a b => exact valid_oExch a b _
  | oFull a q₁ q₂ hq => exact valid_oFull a q₁ q₂ hq
  | oDual => exact valid_oDual _
  | oDisj => exact valid_oDisj _ _
  | omp _ _ ih₁ ih₂ => exact valid_omp ih₁ ih₂
  | on a _ ih => exact valid_on a ih
  | sq1 h₀ => exact valid_sq1 h₀
  | sq2 => exact valid_sq2 _ _
  | sq3 h₀ => exact valid_sq3 h₀ _
  | sq4 Φ => exact valid_sq4 Φ

end SMLAndROSMLSoundness

end Papers.arxiv_2511_22390
