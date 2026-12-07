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

public import Papers.arxiv_2511_22390.Soundness

/-!
# Syntactic Reduction and Completeness for RML and SML

This module establishes syntactic normal forms (Boolean disjunctive normal form and consistent
cover normal form) for basic modal formulas $\mathcal{L}^\Box$, proves inside-out syntactic
elimination of refinement quantifiers in **RML** and simulation quantifiers in **SML**, and
concludes completeness of **RML** (`prop:RMLComplete`) and **SML** (`prop:SMLComplete`) via
`DerivesML.complete`.

## Main declarations

- **Top-level Boolean decomposition and DNF**: `Formula.topAtoms`, `Formula.topBoxes`,
  `Formula.atomClause`, `Formula.boxClause`, `exists_dnf_basicModal`.
- **Consistent cover normal form**: `exists_coverNormalForm_consistent`.
- **RML reduction and completeness**: `exists_basicModal_rmlDia`,
  `exists_basicModal_of_isRmlFormula`, `DerivesRML.complete`, `derivesRML_iff_valid`.
- **SML reduction and completeness**: `exists_basicModal_smlDia`,
  `exists_basicModal_of_isSmlFormula`, `DerivesSML.complete`, `derivesSML_iff_valid`.

## Source correspondence

Anchored to `SimTARK.tex` (arXiv:2511.22390):

- Section 4.3 ("Completeness"): Proposition `prop:RMLComplete` (`DerivesRML.complete`,
  `derivesRML_iff_valid`) and Proposition `prop:SMLComplete` (`DerivesSML.complete`,
  `derivesSML_iff_valid`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22390

universe u

section BooleanDNF

variable {P A : Type u}

namespace Formula

/-- The list of propositional atoms occurring at the top Boolean level of `φ` (not descending
inside modal operators). -/
@[expose] def topAtoms : Formula P A → List P
  | .atom p => [p]
  | .neg ψ => topAtoms ψ
  | .and ψ χ => topAtoms ψ ++ topAtoms χ
  | _ => []

theorem topAtoms_def (φ : Formula P A) :
    φ.topAtoms = match φ with
      | .atom p => [p]
      | .neg ψ => ψ.topAtoms
      | .and ψ χ => ψ.topAtoms ++ χ.topAtoms
      | _ => [] := by
  cases φ <;> rfl

@[simp, grind =]
theorem topAtoms_atom (p : P) : (atom p : Formula P A).topAtoms = [p] := rfl

@[simp, grind =]
theorem topAtoms_neg (φ : Formula P A) : φ.neg.topAtoms = φ.topAtoms := rfl

@[simp, grind =]
theorem topAtoms_and (φ ψ : Formula P A) :
    (φ.and ψ).topAtoms = φ.topAtoms ++ ψ.topAtoms := rfl

@[simp, grind =]
theorem topAtoms_box (a : A) (φ : Formula P A) : (box a φ).topAtoms = [] := rfl

/-- The list of pairs `(a, ψ)` for epistemic box subformulas $\Box_a \psi$ occurring at the top
Boolean level of `φ`. -/
@[expose] def topBoxes : Formula P A → List (A × Formula P A)
  | .box a ψ => [(a, ψ)]
  | .neg ψ => topBoxes ψ
  | .and ψ χ => topBoxes ψ ++ topBoxes χ
  | _ => []

theorem topBoxes_def (φ : Formula P A) :
    φ.topBoxes = match φ with
      | .box a ψ => [(a, ψ)]
      | .neg ψ => ψ.topBoxes
      | .and ψ χ => ψ.topBoxes ++ χ.topBoxes
      | _ => [] := by
  cases φ <;> rfl

@[simp, grind =]
theorem topBoxes_atom (p : P) : (atom p : Formula P A).topBoxes = [] := rfl

@[simp, grind =]
theorem topBoxes_neg (φ : Formula P A) : φ.neg.topBoxes = φ.topBoxes := rfl

@[simp, grind =]
theorem topBoxes_and (φ ψ : Formula P A) :
    (φ.and ψ).topBoxes = φ.topBoxes ++ ψ.topBoxes := rfl

@[simp, grind =]
theorem topBoxes_box (a : A) (φ : Formula P A) : (box a φ).topBoxes = [(a, φ)] := rfl

/-- Every top-level box subformula of a basic modal formula is basic modal and has strictly smaller
modal depth. -/
theorem mem_topBoxes_spec {φ : Formula P A} (hbm : φ.IsBasicModal)
    {x : A × Formula P A} (hx : x ∈ φ.topBoxes) :
    x.2.IsBasicModal ∧ x.2.modalDepth + 1 ≤ φ.modalDepth := by
  induction φ with
  | atom _ => simp at hx
  | neg ψ ih => exact ih hbm hx
  | and ψ χ ih₁ ih₂ =>
    simp only [topBoxes_and, List.mem_append] at hx
    rcases hx with h₁ | h₂
    · obtain ⟨hb, hd⟩ := ih₁ hbm.1 h₁
      exact ⟨hb, le_trans hd (le_max_left _ _)⟩
    · obtain ⟨hb, hd⟩ := ih₂ hbm.2 h₂
      exact ⟨hb, le_trans hd (le_max_right _ _)⟩
  | box a ψ _ =>
    simp only [topBoxes_box, List.mem_singleton] at hx
    subst hx
    exact ⟨hbm, le_rfl⟩
  | rmlBox _ _ => exact False.elim hbm
  | smlBox _ _ => exact False.elim hbm
  | originBox _ _ => exact False.elim hbm

/-- Conjunction of positive atomic literals `pa` and negative atomic literals `na`:
$\bigwedge_{p \in \text{pa}} p \wedge \bigwedge_{p \in \text{na}} \neg p$. -/
@[expose] noncomputable def atomClause [Nonempty P] (pa na : List P) : Formula P A :=
  (conjList (pa.map atom)).and (conjList (na.map (fun p ↦ (atom p).neg)))

theorem atomClause_def [Nonempty P] (pa na : List P) :
    (atomClause pa na : Formula P A) =
      (conjList (pa.map atom)).and (conjList (na.map (fun p ↦ (atom p).neg))) := rfl

@[simp]
theorem isPropFormula_atomClause [Nonempty P] (pa na : List P) :
    (atomClause pa na : Formula P A).IsPropFormula := by
  simp only [atomClause_def, isPropFormula_and, isPropFormula_conjList, List.mem_map]
  exact ⟨fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ trivial, fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ trivial⟩

@[simp]
theorem isBasicModal_atomClause [Nonempty P] (pa na : List P) :
    (atomClause pa na : Formula P A).IsBasicModal :=
  (isPropFormula_atomClause pa na).isBasicModal

/-- Conjunction of positive epistemic boxes `pb` and negated boxes written as diamonds `nb`:
$\bigwedge_{(a,\psi) \in \text{pb}} \Box_a \psi \wedge
\bigwedge_{(a,\psi) \in \text{nb}} \Diamond_a \neg \psi$. -/
@[expose] noncomputable def boxClause [Nonempty P] (pb nb : List (A × Formula P A)) : Formula P A :=
  (conjList (pb.map (fun x ↦ box x.1 x.2))).and
    (conjList (nb.map (fun x ↦ dia x.1 x.2.neg)))

theorem boxClause_def [Nonempty P] (pb nb : List (A × Formula P A)) :
    boxClause pb nb =
      (conjList (pb.map (fun x ↦ box x.1 x.2))).and
        (conjList (nb.map (fun x ↦ dia x.1 x.2.neg))) := rfl

@[simp, grind =]
theorem isBasicModal_boxClause [Nonempty P] (pb nb : List (A × Formula P A)) :
    (boxClause pb nb).IsBasicModal ↔
      (∀ x ∈ pb, x.2.IsBasicModal) ∧ (∀ x ∈ nb, x.2.IsBasicModal) := by
  simp only [boxClause_def, isBasicModal_and, isBasicModal_conjList, List.mem_map]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x hx ↦ h₁ (box x.1 x.2) ⟨x, hx, rfl⟩,
      fun x hx ↦ h₂ (dia x.1 x.2.neg) ⟨x, hx, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h₁ x hx, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h₂ x hx⟩

end Formula

private theorem satisfies_iff_propEval_decide' (M : KripkeModel P A) (s : M.State)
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
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ _ => simp
  | rmlBox _ _ => simp
  | smlBox _ _ => simp
  | originBox _ _ => simp

private theorem propEval_eq_of_isBasicModal {φ : Formula P A} (hbm : φ.IsBasicModal)
    {v₁ v₂ : Formula P A → Bool}
    (ha : ∀ p ∈ φ.topAtoms, v₁ (.atom p) = v₂ (.atom p))
    (hb : ∀ x ∈ φ.topBoxes, v₁ (.box x.1 x.2) = v₂ (.box x.1 x.2)) :
    φ.propEval v₁ = φ.propEval v₂ := by
  induction φ with
  | atom p => exact ha p (by simp)
  | neg ψ ih =>
    simp only [Formula.propEval_neg]
    rw [ih hbm ha hb]
  | and ψ χ ih₁ ih₂ =>
    simp only [Formula.propEval_and]
    rw [ih₁ hbm.1 (fun p hp ↦ ha p (by simp [hp])) (fun x hx ↦ hb x (by simp [hx])),
      ih₂ hbm.2 (fun p hp ↦ ha p (by simp [hp])) (fun x hx ↦ hb x (by simp [hx]))]
  | box a ψ _ => exact hb (a, ψ) (by simp)
  | rmlBox _ _ => exact False.elim hbm
  | smlBox _ _ => exact False.elim hbm
  | originBox _ _ => exact False.elim hbm

/-- All $2^{|l|}$ partitions of a list `l` into a positive sublist and a negative sublist. -/
private def allSplits {α : Type u} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs =>
      (allSplits xs).map (fun p ↦ (x :: p.1, p.2)) ++
        (allSplits xs).map (fun p ↦ (p.1, x :: p.2))

private theorem mem_allSplits_spec {α : Type u} {l pos neg : List α}
    (h : (pos, neg) ∈ allSplits l) :
    (∀ x ∈ pos, x ∈ l) ∧ (∀ x ∈ neg, x ∈ l) ∧ (∀ x ∈ l, x ∈ pos ∨ x ∈ neg) := by
  induction l generalizing pos neg with
  | nil =>
    simp only [allSplits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons a xs ih =>
    simp only [allSplits, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨p, n⟩, hmem, hEq⟩ | ⟨⟨p, n⟩, hmem, hEq⟩
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      obtain ⟨hp, hn, hcov⟩ := ih hmem
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ List.mem_cons_of_mem a (hn x hx), fun x hx ↦ ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hp x hx')
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl List.mem_cons_self
        · rcases hcov x hx' with h₁ | h₂
          · exact Or.inl (List.mem_cons_of_mem a h₁)
          · exact Or.inr h₂
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      obtain ⟨hp, hn, hcov⟩ := ih hmem
      refine ⟨fun x hx ↦ List.mem_cons_of_mem a (hp x hx), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hn x hx')
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr List.mem_cons_self
        · rcases hcov x hx' with h₁ | h₂
          · exact Or.inl h₁
          · exact Or.inr (List.mem_cons_of_mem a h₂)

private theorem mem_allSplits_disjoint {α : Type u} {l pos neg : List α}
    (hnodup : l.Nodup) (h : (pos, neg) ∈ allSplits l) :
    ∀ x, x ∈ pos → x ∉ neg := by
  induction l generalizing pos neg with
  | nil =>
    simp only [allSplits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hanot, hxs⟩ := hnodup
    simp only [allSplits, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨p, n⟩, hmem, hEq⟩ | ⟨⟨p, n⟩, hmem, hEq⟩
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      obtain ⟨_, hn, _⟩ := mem_allSplits_spec hmem
      intro x hx hxn
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hanot (hn x hxn)
      · exact ih hxs hmem x hx' hxn
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      obtain ⟨hp, _, _⟩ := mem_allSplits_spec hmem
      intro x hx hxn
      rcases List.mem_cons.mp hxn with rfl | hxn'
      · exact hanot (hp x hx)
      · exact ih hxs hmem x hx hxn'

private theorem exists_mem_allSplits {α : Type u} (Q : α → Prop) (l : List α) :
    ∃ p ∈ allSplits l, (∀ x ∈ p.1, Q x) ∧ (∀ x ∈ p.2, ¬ Q x) := by
  induction l with
  | nil => exact ⟨([], []), by simp [allSplits], by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨⟨pos, neg⟩, hmem, hpos, hneg⟩ := ih
    by_cases ha : Q a
    · refine ⟨(a :: pos, neg), ?_, ?_, hneg⟩
      · simp only [allSplits, List.mem_append, List.mem_map]
        exact Or.inl ⟨(pos, neg), hmem, rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hpos x hx'
    · refine ⟨(pos, a :: neg), ?_, hpos, ?_⟩
      · simp only [allSplits, List.mem_append, List.mem_map]
        exact Or.inr ⟨(pos, neg), hmem, rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hneg x hx'

private theorem satisfies_atomClause [Nonempty P] (M : KripkeModel P A) (s : M.State)
    (pa na : List P) :
    Satisfies M s (Formula.atomClause pa na) ↔
      (∀ p ∈ pa, p ∈ M.val s) ∧ (∀ p ∈ na, p ∉ M.val s) := by
  simp only [Formula.atomClause_def, satisfies_and, satisfies_conjList, List.mem_map]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun p hp ↦ h₁ (.atom p) ⟨p, hp, rfl⟩,
      fun p hp ↦ h₂ (Formula.atom p).neg ⟨p, hp, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ h₁ p hp, fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ h₂ p hp⟩

private theorem satisfies_boxClause [Nonempty P] (M : KripkeModel P A) (s : M.State)
    (pb nb : List (A × Formula P A)) :
    Satisfies M s (Formula.boxClause pb nb) ↔
      (∀ x ∈ pb, Satisfies M s (.box x.1 x.2)) ∧
        (∀ x ∈ nb, ¬ Satisfies M s (.box x.1 x.2)) := by
  classical
  simp only [Formula.boxClause_def, satisfies_and, satisfies_conjList, List.mem_map]
  have hdia : ∀ x : A × Formula P A,
      Satisfies M s (.dia x.1 x.2.neg) ↔ ¬ Satisfies M s (.box x.1 x.2) := by
    intro x
    simp only [satisfies_dia, satisfies_neg, satisfies_box]
    push Not
    rfl
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x hx ↦ h₁ (.box x.1 x.2) ⟨x, hx, rfl⟩,
      fun x hx ↦ (hdia x).mp (h₂ (.dia x.1 x.2.neg) ⟨x, hx, rfl⟩)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h₁ x hx,
      fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (hdia x).mpr (h₂ x hx)⟩

/-- Boolean disjunctive normal form for basic modal formulas: every $\varphi \in \mathcal{L}^\Box$
is provably equivalent in **ML** to a finite disjunction of clauses `atomClause pa na ∧
boxClause pb nb`, where each `(pa, na)` is disjoint and every element of `pb` and `nb` is a
top-level box subformula of `φ`. -/
theorem exists_dnf_basicModal [Nonempty P] {φ : Formula P A} (hbm : φ.IsBasicModal) :
    ∃ clauses : List ((List P × List P) × (List (A × Formula P A) × List (A × Formula P A))),
      (∀ c ∈ clauses, (∀ p, p ∈ c.1.1 → p ∉ c.1.2) ∧
        (∀ x ∈ c.2.1, x ∈ φ.topBoxes) ∧ (∀ x ∈ c.2.2, x ∈ φ.topBoxes)) ∧
      DerivesML (φ.iff (Formula.disjList (clauses.map fun c ↦
        (Formula.atomClause c.1.1 c.1.2).and (Formula.boxClause c.2.1 c.2.2)))) := by
  classical
  let atList := φ.topAtoms.dedup
  let bxList := φ.topBoxes.dedup
  let evalOf : List P → List (A × Formula P A) → Formula P A → Bool :=
    fun pa pb θ ↦ match θ with
      | .atom p => decide (p ∈ pa)
      | .box a ψ => decide ((a, ψ) ∈ pb)
      | _ => false
  let allPairs := (allSplits atList).flatMap fun aSplit ↦
    (allSplits bxList).map fun bSplit ↦ (aSplit, bSplit)
  let clauses := allPairs.filter fun c ↦ φ.propEval (evalOf c.1.1 c.2.1)
  have hspec : ∀ c ∈ clauses, (∀ p, p ∈ c.1.1 → p ∉ c.1.2) ∧
      (∀ x ∈ c.2.1, x ∈ φ.topBoxes) ∧ (∀ x ∈ c.2.2, x ∈ φ.topBoxes) := by
    intro c hc
    simp only [clauses, allPairs, List.mem_filter, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨⟨aSplit, haSplit, bSplit, hbSplit, rfl⟩, _⟩ := hc
    obtain ⟨hpb, hnb, _⟩ := mem_allSplits_spec hbSplit
    refine ⟨mem_allSplits_disjoint (List.nodup_dedup _) haSplit, ?_, ?_⟩
    · intro x hx
      exact List.mem_dedup.mp (hpb x hx)
    · intro x hx
      exact List.mem_dedup.mp (hnb x hx)
  refine ⟨clauses, hspec, ?_⟩
  have hrhsbm : (Formula.disjList (clauses.map fun c ↦
      (Formula.atomClause c.1.1 c.1.2).and (Formula.boxClause c.2.1 c.2.2))).IsBasicModal := by
    simp only [Formula.isBasicModal_disjList, List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨_, hpb, hnb⟩ := hspec c hc
    simp only [Formula.isBasicModal_and, Formula.isBasicModal_atomClause, true_and,
      Formula.isBasicModal_boxClause]
    exact ⟨fun x hx ↦ (Formula.mem_topBoxes_spec hbm (hpb x hx)).1,
      fun x hx ↦ (Formula.mem_topBoxes_spec hbm (hnb x hx)).1⟩
  refine DerivesML.complete (by simp [hbm, hrhsbm]) fun M s ↦ ?_
  rw [satisfies_iff, satisfies_disjList]
  constructor
  · intro hsat
    obtain ⟨⟨pa, na⟩, haMem, hpa, hna⟩ := exists_mem_allSplits (fun p ↦ p ∈ M.val s) atList
    obtain ⟨⟨pb, nb⟩, hbMem, hpb, hnb⟩ :=
      exists_mem_allSplits (fun x : A × Formula P A ↦ Satisfies M s (.box x.1 x.2)) bxList
    obtain ⟨_, _, hcovA⟩ := mem_allSplits_spec haMem
    obtain ⟨_, _, hcovB⟩ := mem_allSplits_spec hbMem
    have heval : φ.propEval (evalOf pa pb) = true := by
      have heq := propEval_eq_of_isBasicModal hbm (v₁ := evalOf pa pb)
        (v₂ := fun θ ↦ decide (Satisfies M s θ))
        (fun p hp ↦ by
          have hp' : p ∈ atList := List.mem_dedup.mpr hp
          simp only [evalOf, satisfies_atom]
          by_cases hmem : p ∈ pa
          · simp [hmem, hpa p hmem]
          · have hneg : p ∈ na := (hcovA p hp').resolve_left hmem
            simp [hmem, hna p hneg])
        (fun x hx ↦ by
          have hx' : x ∈ bxList := List.mem_dedup.mpr hx
          simp only [evalOf]
          by_cases hmem : x ∈ pb
          · simp [hmem, hpb x hmem]
          · have hneg : x ∈ nb := (hcovB x hx').resolve_left hmem
            simp [hmem, hnb x hneg])
      rw [heq]
      exact (satisfies_iff_propEval_decide' M s φ).mp hsat
    have hcMem : ((pa, na), (pb, nb)) ∈ clauses := by
      simp only [clauses, allPairs, List.mem_filter, List.mem_flatMap, List.mem_map]
      exact ⟨⟨(pa, na), haMem, (pb, nb), hbMem, rfl⟩, heval⟩
    refine ⟨(Formula.atomClause pa na).and (Formula.boxClause pb nb),
      List.mem_map.mpr ⟨((pa, na), (pb, nb)), hcMem, rfl⟩, ?_⟩
    exact ⟨(satisfies_atomClause M s pa na).mpr ⟨hpa, hna⟩,
      (satisfies_boxClause M s pb nb).mpr ⟨hpb, hnb⟩⟩
  · rintro ⟨_, hmem, hsat⟩
    obtain ⟨⟨⟨pa, na⟩, ⟨pb, nb⟩⟩, hcMem, rfl⟩ := List.mem_map.mp hmem
    simp only [clauses, allPairs, List.mem_filter, List.mem_flatMap, List.mem_map] at hcMem
    obtain ⟨⟨_, haMem, _, hbMem, hEq⟩, heval⟩ := hcMem
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    obtain ⟨hpa, hna⟩ := (satisfies_atomClause M s pa na).mp hsat.1
    obtain ⟨hpb, hnb⟩ := (satisfies_boxClause M s pb nb).mp hsat.2
    obtain ⟨_, _, hcovA⟩ := mem_allSplits_spec haMem
    obtain ⟨_, _, hcovB⟩ := mem_allSplits_spec hbMem
    apply (satisfies_iff_propEval_decide' M s φ).mpr
    have heq := propEval_eq_of_isBasicModal hbm (v₁ := fun θ ↦ decide (Satisfies M s θ))
      (v₂ := evalOf pa pb)
      (fun p hp ↦ by
        have hp' : p ∈ atList := List.mem_dedup.mpr hp
        simp only [evalOf, satisfies_atom]
        by_cases hmem : p ∈ pa
        · simp [hmem, hpa p hmem]
        · have hneg : p ∈ na := (hcovA p hp').resolve_left hmem
          simp [hmem, hna p hneg])
      (fun x hx ↦ by
        have hx' : x ∈ bxList := List.mem_dedup.mpr hx
        simp only [evalOf]
        by_cases hmem : x ∈ pb
        · simp [hmem, hpb x hmem]
        · have hneg : x ∈ nb := (hcovB x hx').resolve_left hmem
          simp [hmem, hnb x hneg])
    rw [heq]
    exact heval

end BooleanDNF

section CoverNormalForm

variable {P A : Type u}

/-- Finite Cartesian product of choice lists over a finite list of keys. -/
private noncomputable def funChoices {α β : Type u} (d : β) (choices : α → List β) :
    List α → List (α → β)
  | [] => [fun _ ↦ d]
  | a :: rest => by
      classical
      exact (choices a).flatMap fun b ↦
        (funChoices d choices rest).map fun f x ↦ if x = a then b else f x

private theorem mem_funChoices_spec {α β : Type u} {d : β} {choices : α → List β}
    {l : List α} (hnodup : l.Nodup) {f : α → β} (hf : f ∈ funChoices d choices l) :
    ∀ a ∈ l, f a ∈ choices a := by
  classical
  induction l generalizing f with
  | nil => intro a ha; simp at ha
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hanot, hrest⟩ := hnodup
    simp only [funChoices, List.mem_flatMap, List.mem_map] at hf
    obtain ⟨b, hb, g, hg, rfl⟩ := hf
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · simpa using hb
    · have hne : x ≠ a := fun hEq ↦ hanot (hEq ▸ hx')
      simpa [hne] using ih hrest hg x hx'

private theorem exists_mem_funChoices {α β : Type u} {d : β} {choices : α → List β}
    {R : α → β → Prop} {l : List α} (hnodup : l.Nodup)
    (h : ∀ a ∈ l, ∃ b ∈ choices a, R a b) :
    ∃ f ∈ funChoices d choices l, ∀ a ∈ l, R a (f a) := by
  classical
  induction l with
  | nil => exact ⟨fun _ ↦ d, by simp [funChoices], fun _ ha ↦ by simp at ha⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hanot, hrest⟩ := hnodup
    obtain ⟨b, hb, hRab⟩ := h a List.mem_cons_self
    obtain ⟨g, hg, hRg⟩ := ih hrest fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    refine ⟨fun x ↦ if x = a then b else g x, ?_, ?_⟩
    · simp only [funChoices, List.mem_flatMap, List.mem_map]
      exact ⟨b, hb, g, hg, rfl⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simpa using hRab
      · have hne : x ≠ a := fun hEq ↦ hanot (hEq ▸ hx')
        simpa [hne] using hRg x hx'

private theorem satisfies_cover_choices [Nonempty P] (M : KripkeModel P A) (s : M.State)
    (a : A) (dias : List (Formula P A)) (θ : Formula P A) :
    (Satisfies M s (.box a θ) ∧ ∀ δ ∈ dias, Satisfies M s (.dia a δ)) ↔
      ∃ Φ ∈ (match dias with
        | [] => [[], [θ]]
        | d :: ds => [(d :: ds).map (fun δ : Formula P A ↦ δ.and θ) ++ [θ]]),
        Satisfies M s (.cover a Φ) := by
  cases dias with
  | nil =>
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · intro hbox
      by_cases hex : ∃ t, t ∈ M.rel a s
      · refine ⟨[θ], by simp, (satisfies_cover M s a [θ]).mpr
          ⟨?_, fun t ht ↦ ⟨θ, by simp, hbox t ht⟩⟩⟩
        obtain ⟨t₀, ht₀⟩ := hex
        intro φ hφ
        simp only [List.mem_singleton] at hφ
        exact ⟨t₀, ht₀, hφ ▸ hbox t₀ ht₀⟩
      · refine ⟨[], by simp, (satisfies_cover M s a []).mpr
          ⟨by simp, fun t ht ↦ False.elim (hex ⟨t, ht⟩)⟩⟩
    · rintro ⟨Φ, hΦ, hcov⟩ t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hΦ
      obtain ⟨_, hall⟩ := (satisfies_cover M s a Φ).mp hcov
      obtain ⟨φ, hφ, hsat⟩ := hall t ht
      rcases hΦ with rfl | rfl
      · simp at hφ
      · simp only [List.mem_singleton] at hφ
        exact hφ ▸ hsat
  | cons d ds =>
    simp only [List.mem_singleton, exists_eq_left, satisfies_cover, satisfies_box, satisfies_dia]
    constructor
    · rintro ⟨hbox, hdia⟩
      refine ⟨?_, fun t ht ↦ ⟨θ, by simp, hbox t ht⟩⟩
      intro φ hφ
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hφ
      rcases hφ with ⟨δ, hδ, rfl⟩ | rfl
      · obtain ⟨t, ht, hsat⟩ := hdia δ hδ
        exact ⟨t, ht, hsat, hbox t ht⟩
      · obtain ⟨t, ht, _⟩ := hdia d List.mem_cons_self
        exact ⟨t, ht, hbox t ht⟩
    · rintro ⟨hcov₁, hcov₂⟩
      refine ⟨fun t ht ↦ ?_, fun δ hδ ↦ ?_⟩
      · obtain ⟨φ, hφ, hsat⟩ := hcov₂ t ht
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hφ
        rcases hφ with ⟨_, _, rfl⟩ | rfl
        · exact hsat.2
        · exact hsat
      · obtain ⟨t, ht, hsat⟩ := hcov₁ (δ.and θ) (by
          simp only [List.mem_append, List.mem_map]
          exact Or.inl ⟨δ, hδ, rfl⟩)
        exact ⟨t, ht, hsat.1⟩

/-- Consistent cover normal form for basic modal formulas: every $\varphi \in \mathcal{L}^\Box$ of
modal depth at most $n + 1$ is provably equivalent in **ML** to a finite disjunction of cover
conjunctions $\varphi_0 \wedge \bigwedge_{a \in A} \nabla_a \Phi_a$, where each $\varphi_0$ is
propositional and every $\psi \in \Phi_a$ is a basic modal formula of modal depth at most $n$ that
is **ML**-consistent. -/
theorem exists_coverNormalForm_consistent [Nonempty P] [Fintype A]
    {φ : Formula P A} {n : ℕ} (hbm : φ.IsBasicModal) (hd : φ.modalDepth ≤ n + 1) :
    ∃ clauses : List (Formula P A × (A → List (Formula P A))),
      (∀ c ∈ clauses, c.1.IsPropFormula ∧
        ∀ a : A, ∀ ψ ∈ c.2 a, ψ.IsBasicModal ∧ ψ.modalDepth ≤ n ∧ ConsistentML ψ) ∧
      DerivesML (φ.iff (Formula.disjList (clauses.map fun c ↦
        c.1.and (conjAgents (fun a ↦ Formula.cover a (c.2 a)))))) := by
  classical
  obtain ⟨dnfClauses, hdnfSpec, hdnfML⟩ := exists_dnf_basicModal hbm
  let expandClause :
      (List P × List P) × (List (A × Formula P A) × List (A × Formula P A)) →
        List (Formula P A × (A → List (Formula P A))) := fun c ↦
    let φ₀ := Formula.atomClause c.1.1 c.1.2
    let boxes (a : A) := (c.2.1.filter fun x ↦ decide (x.1 = a)).map Prod.snd
    let dias (a : A) := (c.2.2.filter fun x ↦ decide (x.1 = a)).map fun x ↦ x.2.neg
    let θ (a : A) := Formula.conjList (boxes a)
    let choices (a : A) : List (List (Formula P A)) :=
      match dias a with
      | [] => [[], [θ a]]
      | d :: ds => [(d :: ds).map (fun δ ↦ δ.and (θ a)) ++ [θ a]]
    (funChoices ([] : List (Formula P A)) choices Finset.univ.toList).map fun Φ ↦ (φ₀, Φ)
  let rawClauses := dnfClauses.flatMap expandClause
  let clauses := rawClauses.filter fun c ↦
    decide (∀ a : A, ∀ ψ ∈ c.2 a, ConsistentML ψ)
  have hspecRaw : ∀ c ∈ rawClauses, c.1.IsPropFormula ∧
      ∀ a : A, ∀ ψ ∈ c.2 a, ψ.IsBasicModal ∧ ψ.modalDepth ≤ n := by
    intro c hc
    simp only [rawClauses, List.mem_flatMap] at hc
    obtain ⟨d, hdMem, hcMem⟩ := hc
    obtain ⟨_, hpb, hnb⟩ := hdnfSpec d hdMem
    simp only [expandClause, List.mem_map] at hcMem
    obtain ⟨Φ, hΦMem, rfl⟩ := hcMem
    refine ⟨Formula.isPropFormula_atomClause _ _, fun a ψ hψ ↦ ?_⟩
    dsimp only at hψ
    have hΦa := mem_funChoices_spec (Finset.nodup_toList Finset.univ) hΦMem a (by simp)
    have hboxProp : ∀ ξ ∈ (d.2.1.filter fun x ↦ decide (x.1 = a)).map Prod.snd,
        ξ.IsBasicModal ∧ ξ.modalDepth ≤ n := by
      intro ξ hξ
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hξ
      obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hξ
      obtain ⟨hxbm, hxd⟩ := Formula.mem_topBoxes_spec hbm (hpb x hx)
      exact ⟨hxbm, by omega⟩
    have hθbm : (Formula.conjList
        ((d.2.1.filter fun x ↦ decide (x.1 = a)).map Prod.snd)).IsBasicModal :=
      (Formula.isBasicModal_conjList _).mpr fun ξ hξ ↦ (hboxProp ξ hξ).1
    have hθd : (Formula.conjList
        ((d.2.1.filter fun x ↦ decide (x.1 = a)).map Prod.snd)).modalDepth ≤ n :=
      Formula.modalDepth_conjList_le fun ξ hξ ↦ (hboxProp ξ hξ).2
    have hdiaProp : ∀ δ ∈ (d.2.2.filter fun x ↦ decide (x.1 = a)).map (fun x ↦ x.2.neg),
        δ.IsBasicModal ∧ δ.modalDepth ≤ n := by
      intro δ hδ
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hδ
      obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hδ
      obtain ⟨hxbm, hxd⟩ := Formula.mem_topBoxes_spec hbm (hnb x hx)
      exact ⟨hxbm, by simp; omega⟩
    cases hds : (d.2.2.filter fun x ↦ decide (x.1 = a)).map (fun x ↦ x.2.neg) with
    | nil =>
      rw [hds] at hΦa
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hΦa
      rcases hΦa with hEq | hEq
      · rw [hEq] at hψ; simp at hψ
      · rw [hEq] at hψ
        simp only [List.mem_singleton] at hψ
        exact hψ ▸ ⟨hθbm, hθd⟩
    | cons δ₀ δs =>
      rw [hds] at hΦa
      simp only [List.mem_singleton] at hΦa
      rw [hΦa] at hψ
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hψ
      rcases hψ with ⟨δ, hδ, rfl⟩ | rfl
      · have hδ' : δ ∈ (d.2.2.filter fun x ↦ decide (x.1 = a)).map (fun x ↦ x.2.neg) := by
          rw [hds]; exact hδ
        obtain ⟨hδbm, hδd⟩ := hdiaProp δ hδ'
        exact ⟨⟨hδbm, hθbm⟩, Nat.max_le.mpr ⟨hδd, hθd⟩⟩
      · exact ⟨hθbm, hθd⟩
  have hspec : ∀ c ∈ clauses, c.1.IsPropFormula ∧
      ∀ a : A, ∀ ψ ∈ c.2 a, ψ.IsBasicModal ∧ ψ.modalDepth ≤ n ∧ ConsistentML ψ := by
    intro c hc
    simp only [clauses, List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨hprop, hrest⟩ := hspecRaw c hc.1
    exact ⟨hprop, fun a ψ hψ ↦ ⟨(hrest a ψ hψ).1, (hrest a ψ hψ).2, hc.2 a ψ hψ⟩⟩
  refine ⟨clauses, hspec, ?_⟩
  have hrhsbm : (Formula.disjList (clauses.map fun c ↦
      c.1.and (conjAgents (fun a ↦ Formula.cover a (c.2 a))))).IsBasicModal := by
    simp only [Formula.isBasicModal_disjList, List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨hprop, hrest⟩ := hspec c hc
    simp only [Formula.isBasicModal_and, Formula.isBasicModal_conjAgents,
      Formula.isBasicModal_cover]
    exact ⟨hprop.isBasicModal, fun a ψ hψ ↦ (hrest a ψ hψ).1⟩
  refine DerivesML.complete (by simp [hbm, hrhsbm]) fun M s ↦ ?_
  have hdnfSat := (satisfies_iff M s _ _).mp (hdnfML.sound M s)
  rw [satisfies_iff, hdnfSat, satisfies_disjList, satisfies_disjList]
  have hboxEq : ∀ (pb nb : List (A × Formula P A)),
      Satisfies M s (Formula.boxClause pb nb) ↔
        ∀ a : A,
          Satisfies M s (.box a (Formula.conjList ((pb.filter fun x ↦ decide (x.1 = a)).map
            Prod.snd))) ∧
          ∀ δ ∈ (nb.filter fun x ↦ decide (x.1 = a)).map (fun x ↦ x.2.neg),
            Satisfies M s (.dia a δ) := by
    intro pb nb
    rw [satisfies_boxClause]
    constructor
    · rintro ⟨hpb, hnb⟩ a
      refine ⟨?_, ?_⟩
      · intro t ht
        simp only [satisfies_conjList, List.mem_map, List.mem_filter, decide_eq_true_eq]
        rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩
        exact hpb x hx t ht
      · intro δ hδ
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hδ
        obtain ⟨x, ⟨hx, rfl⟩, rfl⟩ := hδ
        have hnot := hnb x hx
        simp only [satisfies_box, not_forall] at hnot
        obtain ⟨t, ht, hnt⟩ := hnot
        exact (satisfies_dia M s x.1 x.2.neg).mpr ⟨t, ht, hnt⟩
    · intro h
      refine ⟨fun x hx t ht ↦ ?_, fun x hx hbox ↦ ?_⟩
      · have hconj := (h x.1).1 t ht
        simp only [satisfies_conjList, List.mem_map, List.mem_filter, decide_eq_true_eq] at hconj
        exact hconj x.2 ⟨x, ⟨hx, rfl⟩, rfl⟩
      · have hdia := (satisfies_dia M s x.1 x.2.neg).mp ((h x.1).2 x.2.neg (by
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨x, ⟨hx, rfl⟩, rfl⟩))
        obtain ⟨t, ht, hnt⟩ := hdia
        exact hnt (hbox t ht)
  constructor
  · rintro ⟨_, hmem, hsat⟩
    obtain ⟨d, hdMem, rfl⟩ := List.mem_map.mp hmem
    have hboxes := (hboxEq d.2.1 d.2.2).mp hsat.2
    have hcov : ∀ a ∈ (Finset.univ : Finset A).toList,
        ∃ Φ ∈ (match (d.2.2.filter fun x ↦ decide (x.1 = a)).map (fun x ↦ x.2.neg) with
          | [] => [[], [Formula.conjList
              ((d.2.1.filter fun x : A × Formula P A ↦ decide (x.1 = a)).map Prod.snd)]]
          | d₀ :: ds =>
              [(d₀ :: ds).map (fun δ : Formula P A ↦ δ.and (Formula.conjList
                ((d.2.1.filter fun x : A × Formula P A ↦ decide (x.1 = a)).map Prod.snd))) ++
                [Formula.conjList
                  ((d.2.1.filter fun x : A × Formula P A ↦ decide (x.1 = a)).map Prod.snd)]]),
          Satisfies M s (.cover a Φ) :=
      fun a _ ↦ (satisfies_cover_choices M s a _ _).mp (hboxes a)
    obtain ⟨Φ, hΦMem, hΦSat⟩ := exists_mem_funChoices (Finset.nodup_toList Finset.univ) hcov
    have hrawMem : (Formula.atomClause d.1.1 d.1.2, Φ) ∈ rawClauses := by
      simp only [rawClauses, List.mem_flatMap, expandClause, List.mem_map]
      exact ⟨d, hdMem, Φ, hΦMem, rfl⟩
    have hcons : ∀ a : A, ∀ ψ ∈ Φ a, ConsistentML ψ := by
      intro a ψ hψ
      have hψbm := ((hspecRaw _ hrawMem).2 a ψ hψ).1
      obtain ⟨hcov₁, _⟩ := (satisfies_cover M s a (Φ a)).mp (hΦSat a (by simp))
      obtain ⟨t, _, htsat⟩ := hcov₁ ψ hψ
      exact (consistentML_iff_satisfiable hψbm).mpr ⟨M, t, htsat⟩
    have hcMem : (Formula.atomClause d.1.1 d.1.2, Φ) ∈ clauses := by
      simp only [clauses, List.mem_filter, decide_eq_true_eq]
      exact ⟨hrawMem, hcons⟩
    refine ⟨(Formula.atomClause d.1.1 d.1.2).and (conjAgents fun a ↦ Formula.cover a (Φ a)),
      List.mem_map.mpr ⟨(_, Φ), hcMem, rfl⟩, hsat.1, ?_⟩
    exact (satisfies_conjAgents M s _).mpr fun a ↦ hΦSat a (by simp)
  · rintro ⟨_, hmem, hsat⟩
    obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp hmem
    simp only [clauses, List.mem_filter, decide_eq_true_eq] at hcMem
    simp only [rawClauses, List.mem_flatMap, expandClause, List.mem_map] at hcMem
    obtain ⟨⟨d, hdMem, Φ, hΦMem, rfl⟩, _⟩ := hcMem
    refine ⟨(Formula.atomClause d.1.1 d.1.2).and (Formula.boxClause d.2.1 d.2.2),
      List.mem_map.mpr ⟨d, hdMem, rfl⟩, hsat.1, ?_⟩
    apply (hboxEq d.2.1 d.2.2).mpr
    intro a
    apply (satisfies_cover_choices M s a _ _).mpr
    exact ⟨Φ a, mem_funChoices_spec (Finset.nodup_toList Finset.univ) hΦMem a (by simp),
      (satisfies_conjAgents M s _).mp hsat.2 a⟩

end CoverNormalForm

section CongruenceHelpers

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

private theorem taut_neg_iff (φ ψ : Formula P A) :
    ((φ.iff ψ).imp (φ.neg.iff ψ.neg)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_neg]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_and_iff (a₁ a₂ b₁ b₂ : Formula P A) :
    ((a₁.iff a₂).imp ((b₁.iff b₂).imp ((a₁.and b₁).iff (a₂.and b₂)))).IsPropTautology :=
  fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_and]
    cases a₁.propEval v <;> cases a₂.propEval v <;> cases b₁.propEval v <;> cases b₂.propEval v <;>
      rfl

private theorem taut_or_iff (a₁ a₂ b₁ b₂ : Formula P A) :
    ((a₁.iff a₂).imp ((b₁.iff b₂).imp ((a₁.or b₁).iff (a₂.or b₂)))).IsPropTautology :=
  fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_or]
    cases a₁.propEval v <;> cases a₂.propEval v <;> cases b₁.propEval v <;> cases b₂.propEval v <;>
      rfl

private theorem taut_iff_neg_neg (φ : Formula P A) : (φ.iff φ.neg.neg).IsPropTautology :=
  fun v ↦ by simp

/-- Reflexivity of provable equivalence in **RML**. -/
theorem DerivesRML.iff_refl [Nonempty P] [Fintype A] {φ : Formula P A} (hφ : φ.IsRmlFormula) :
    DerivesRML (φ.iff φ) :=
  .prop (by simp [hφ]) (taut_iff_refl φ)

/-- Symmetry of provable equivalence in **RML**. -/
theorem DerivesRML.iff_symm [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesRML (φ.iff ψ)) : DerivesRML (ψ.iff φ) :=
  .mp (.prop (by have hf := h.isRmlFormula; simp_all) (taut_iff_symm φ ψ)) h

/-- Transitivity of provable equivalence in **RML**. -/
theorem DerivesRML.iff_trans [Nonempty P] [Fintype A] {φ ψ χ : Formula P A}
    (h₁ : DerivesRML (φ.iff ψ)) (h₂ : DerivesRML (ψ.iff χ)) : DerivesRML (φ.iff χ) :=
  .mp (.mp (.prop (by have hf₁ := h₁.isRmlFormula; have hf₂ := h₂.isRmlFormula; simp_all)
    (taut_iff_trans φ ψ χ)) h₁) h₂

/-- Forward implication from a provable equivalence in **RML**. -/
theorem DerivesRML.iff_mp [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesRML (φ.iff ψ)) : DerivesRML (φ.imp ψ) :=
  .mp (.prop (by have hf := h.isRmlFormula; simp_all) (taut_iff_mp φ ψ)) h

/-- Backward implication from a provable equivalence in **RML**. -/
theorem DerivesRML.iff_mpr [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesRML (φ.iff ψ)) : DerivesRML (ψ.imp φ) :=
  .mp (.prop (by have hf := h.isRmlFormula; simp_all) (taut_iff_mpr φ ψ)) h

/-- Negation congruence for provable equivalence in **RML**. -/
theorem DerivesRML.neg_iff [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesRML (φ.iff ψ)) : DerivesRML (φ.neg.iff ψ.neg) :=
  .mp (.prop (by have hf := h.isRmlFormula; simp_all) (taut_neg_iff φ ψ)) h

/-- Conjunction congruence for provable equivalence in **RML**. -/
theorem DerivesRML.and_iff [Nonempty P] [Fintype A] {a₁ a₂ b₁ b₂ : Formula P A}
    (h₁ : DerivesRML (a₁.iff a₂)) (h₂ : DerivesRML (b₁.iff b₂)) :
    DerivesRML ((a₁.and b₁).iff (a₂.and b₂)) :=
  .mp (.mp (.prop (by have hf₁ := h₁.isRmlFormula; have hf₂ := h₂.isRmlFormula; simp_all)
    (taut_and_iff a₁ a₂ b₁ b₂)) h₁) h₂

/-- Disjunction congruence for provable equivalence in **RML**. -/
theorem DerivesRML.or_iff [Nonempty P] [Fintype A] {a₁ a₂ b₁ b₂ : Formula P A}
    (h₁ : DerivesRML (a₁.iff a₂)) (h₂ : DerivesRML (b₁.iff b₂)) :
    DerivesRML ((a₁.or b₁).iff (a₂.or b₂)) :=
  .mp (.mp (.prop (by have hf₁ := h₁.isRmlFormula; have hf₂ := h₂.isRmlFormula; simp_all)
    (taut_or_iff a₁ a₂ b₁ b₂)) h₁) h₂

/-- Epistemic box congruence for provable equivalence in **RML**. -/
theorem DerivesRML.box_iff [Nonempty P] [Fintype A] (a : A) {φ ψ : Formula P A}
    (h : DerivesRML (φ.iff ψ)) : DerivesRML ((Formula.box a φ).iff (Formula.box a ψ)) := by
  have hf := h.isRmlFormula; simp only [Formula.isRmlFormula_iff] at hf
  exact .mp (.mp (.prop (by simp [hf.1, hf.2]) (taut_iff_intro _ _))
    (.mp (.k a hf.1 hf.2) (.nec a h.iff_mp))) (.mp (.k a hf.2 hf.1) (.nec a h.iff_mpr))

/-- Epistemic diamond congruence for provable equivalence in **RML**. -/
theorem DerivesRML.dia_iff [Nonempty P] [Fintype A] (a : A) {φ ψ : Formula P A}
    (h : DerivesRML (φ.iff ψ)) : DerivesRML ((Formula.dia a φ).iff (Formula.dia a ψ)) :=
  (DerivesRML.box_iff a h.neg_iff).neg_iff

/-- Refinement diamond congruence for provable equivalence in **RML**. -/
theorem DerivesRML.rmlDia_iff [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesRML (φ.iff ψ)) : DerivesRML (φ.rmlDia.iff ψ.rmlDia) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_rmlDia, Formula.substAtom_atom_self] using
    DerivesRML.re (p := p₀) (φ := (Formula.atom p₀).rmlDia) (by simp) h

/-- Refinement box congruence for provable equivalence in **RML**. -/
theorem DerivesRML.rmlBox_iff [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesRML (φ.iff ψ)) : DerivesRML (φ.rmlBox.iff ψ.rmlBox) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_rmlBox, Formula.substAtom_atom_self] using
    DerivesRML.re (p := p₀) (φ := (Formula.atom p₀).rmlBox) (by simp) h

/-- Distributivity of $\langle\leftleftarrows\rangle$ over `disjList` in **RML**. -/
theorem DerivesRML.rmlDia_disjList_iff [Nonempty P] [Fintype A] {l : List (Formula P A)}
    (hl : ∀ φ ∈ l, φ.IsRmlFormula) :
    DerivesRML ((Formula.disjList l).rmlDia.iff (Formula.disjList (l.map Formula.rmlDia))) := by
  induction l with
  | nil => exact .rq1 (by simp)
  | cons φ rest ih =>
    have hφ : φ.IsRmlFormula := hl φ List.mem_cons_self
    have hrest : ∀ ψ ∈ rest, ψ.IsRmlFormula := fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ)
    exact (DerivesRML.rq2 hφ ((Formula.isRmlFormula_disjList rest).mpr hrest)).iff_trans
      ((DerivesRML.iff_refl (by simp [hφ])).or_iff (ih hrest))

/-- Reflexivity of provable equivalence in **SML**. -/
theorem DerivesSML.iff_refl [Nonempty P] [Fintype A] {φ : Formula P A} (hφ : φ.IsSmlFormula) :
    DerivesSML (φ.iff φ) :=
  .prop (by simp [hφ]) (taut_iff_refl φ)

/-- Symmetry of provable equivalence in **SML**. -/
theorem DerivesSML.iff_symm [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesSML (φ.iff ψ)) : DerivesSML (ψ.iff φ) :=
  .mp (.prop (by have hf := h.isSmlFormula; simp_all) (taut_iff_symm φ ψ)) h

/-- Transitivity of provable equivalence in **SML**. -/
theorem DerivesSML.iff_trans [Nonempty P] [Fintype A] {φ ψ χ : Formula P A}
    (h₁ : DerivesSML (φ.iff ψ)) (h₂ : DerivesSML (ψ.iff χ)) : DerivesSML (φ.iff χ) :=
  .mp (.mp (.prop (by have hf₁ := h₁.isSmlFormula; have hf₂ := h₂.isSmlFormula; simp_all)
    (taut_iff_trans φ ψ χ)) h₁) h₂

/-- Forward implication from a provable equivalence in **SML**. -/
theorem DerivesSML.iff_mp [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesSML (φ.iff ψ)) : DerivesSML (φ.imp ψ) :=
  .mp (.prop (by have hf := h.isSmlFormula; simp_all) (taut_iff_mp φ ψ)) h

/-- Backward implication from a provable equivalence in **SML**. -/
theorem DerivesSML.iff_mpr [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesSML (φ.iff ψ)) : DerivesSML (ψ.imp φ) :=
  .mp (.prop (by have hf := h.isSmlFormula; simp_all) (taut_iff_mpr φ ψ)) h

/-- Negation congruence for provable equivalence in **SML**. -/
theorem DerivesSML.neg_iff [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesSML (φ.iff ψ)) : DerivesSML (φ.neg.iff ψ.neg) :=
  .mp (.prop (by have hf := h.isSmlFormula; simp_all) (taut_neg_iff φ ψ)) h

/-- Conjunction congruence for provable equivalence in **SML**. -/
theorem DerivesSML.and_iff [Nonempty P] [Fintype A] {a₁ a₂ b₁ b₂ : Formula P A}
    (h₁ : DerivesSML (a₁.iff a₂)) (h₂ : DerivesSML (b₁.iff b₂)) :
    DerivesSML ((a₁.and b₁).iff (a₂.and b₂)) :=
  .mp (.mp (.prop (by have hf₁ := h₁.isSmlFormula; have hf₂ := h₂.isSmlFormula; simp_all)
    (taut_and_iff a₁ a₂ b₁ b₂)) h₁) h₂

/-- Disjunction congruence for provable equivalence in **SML**. -/
theorem DerivesSML.or_iff [Nonempty P] [Fintype A] {a₁ a₂ b₁ b₂ : Formula P A}
    (h₁ : DerivesSML (a₁.iff a₂)) (h₂ : DerivesSML (b₁.iff b₂)) :
    DerivesSML ((a₁.or b₁).iff (a₂.or b₂)) :=
  .mp (.mp (.prop (by have hf₁ := h₁.isSmlFormula; have hf₂ := h₂.isSmlFormula; simp_all)
    (taut_or_iff a₁ a₂ b₁ b₂)) h₁) h₂

/-- Epistemic box congruence for provable equivalence in **SML**. -/
theorem DerivesSML.box_iff [Nonempty P] [Fintype A] (a : A) {φ ψ : Formula P A}
    (h : DerivesSML (φ.iff ψ)) : DerivesSML ((Formula.box a φ).iff (Formula.box a ψ)) := by
  have hf := h.isSmlFormula; simp only [Formula.isSmlFormula_iff] at hf
  exact .mp (.mp (.prop (by simp [hf.1, hf.2]) (taut_iff_intro _ _))
    (.mp (.k a hf.1 hf.2) (.nec a h.iff_mp))) (.mp (.k a hf.2 hf.1) (.nec a h.iff_mpr))

/-- Simulation diamond congruence for provable equivalence in **SML**. -/
theorem DerivesSML.smlDia_iff [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesSML (φ.iff ψ)) : DerivesSML (φ.smlDia.iff ψ.smlDia) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_smlDia, Formula.substAtom_atom_self] using
    DerivesSML.re (p := p₀) (φ := (Formula.atom p₀).smlDia) (by simp) h

/-- Simulation box congruence for provable equivalence in **SML**. -/
theorem DerivesSML.smlBox_iff [Nonempty P] [Fintype A] {φ ψ : Formula P A}
    (h : DerivesSML (φ.iff ψ)) : DerivesSML (φ.smlBox.iff ψ.smlBox) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_smlBox, Formula.substAtom_atom_self] using
    DerivesSML.re (p := p₀) (φ := (Formula.atom p₀).smlBox) (by simp) h

/-- Distributivity of $\langle\rightrightarrows\rangle$ over `disjList` in **SML**. -/
theorem DerivesSML.smlDia_disjList_iff [Nonempty P] [Fintype A] {l : List (Formula P A)}
    (hl : ∀ φ ∈ l, φ.IsSmlFormula) :
    DerivesSML ((Formula.disjList l).smlDia.iff (Formula.disjList (l.map Formula.smlDia))) := by
  induction l with
  | nil => exact .sq1 (by simp)
  | cons φ rest ih =>
    have hφ : φ.IsSmlFormula := hl φ List.mem_cons_self
    have hrest : ∀ ψ ∈ rest, ψ.IsSmlFormula := fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ)
    exact (DerivesSML.sq2 hφ ((Formula.isSmlFormula_disjList rest).mpr hrest)).iff_trans
      ((DerivesSML.iff_refl (by simp [hφ])).or_iff (ih hrest))

/-- Lifts pointwise provable equivalences over a list to `conjList`. -/
theorem exists_conjList_equiv {α : Type u} [Nonempty P]
    {D Q : Formula P A → Prop} {f : α → Formula P A}
    (htop : Q Formula.top) (htopRefl : D ((Formula.top : Formula P A).iff Formula.top))
    (handQ : ∀ {x y : Formula P A}, Q x → Q y → Q (x.and y))
    (handD : ∀ {a₁ a₂ b₁ b₂ : Formula P A}, D (a₁.iff a₂) → D (b₁.iff b₂) →
      D ((a₁.and b₁).iff (a₂.and b₂)))
    (l : List α) (h : ∀ x ∈ l, ∃ θ : Formula P A, Q θ ∧ D ((f x).iff θ)) :
    ∃ θ : Formula P A, Q θ ∧ D ((Formula.conjList (l.map f)).iff θ) := by
  induction l with
  | nil => exact ⟨Formula.top, htop, htopRefl⟩
  | cons x rest ih =>
    obtain ⟨θ₁, hQ₁, hD₁⟩ := h x List.mem_cons_self
    obtain ⟨θ₂, hQ₂, hD₂⟩ := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    exact ⟨θ₁.and θ₂, handQ hQ₁ hQ₂, handD hD₁ hD₂⟩

/-- Lifts pointwise provable equivalences over a list to `disjList`. -/
theorem exists_disjList_equiv {α : Type u} [Nonempty P]
    {D Q : Formula P A → Prop} {f : α → Formula P A}
    (hbot : Q Formula.bot) (hbotRefl : D ((Formula.bot : Formula P A).iff Formula.bot))
    (horQ : ∀ {x y : Formula P A}, Q x → Q y → Q (x.or y))
    (horD : ∀ {a₁ a₂ b₁ b₂ : Formula P A}, D (a₁.iff a₂) → D (b₁.iff b₂) →
      D ((a₁.or b₁).iff (a₂.or b₂)))
    (l : List α) (h : ∀ x ∈ l, ∃ θ : Formula P A, Q θ ∧ D ((f x).iff θ)) :
    ∃ θ : Formula P A, Q θ ∧ D ((Formula.disjList (l.map f)).iff θ) := by
  induction l with
  | nil => exact ⟨Formula.bot, hbot, hbotRefl⟩
  | cons x rest ih =>
    obtain ⟨θ₁, hQ₁, hD₁⟩ := h x List.mem_cons_self
    obtain ⟨θ₂, hQ₂, hD₂⟩ := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    exact ⟨θ₁.or θ₂, horQ hQ₁ hQ₂, horD hD₁ hD₂⟩

end CongruenceHelpers

section RMLReductionAndCompleteness

variable {P A : Type u} [Nonempty P] [Fintype A]

private theorem exists_basicModal_rmlDia_aux :
    ∀ n : ℕ, ∀ φ : Formula P A, φ.IsBasicModal → φ.modalDepth ≤ n →
      ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesRML (φ.rmlDia.iff θ)
  | 0, φ, hbm, hd => by
    have hprop := Formula.isPropFormula_of_isBasicModal_of_modalDepth_eq_zero hbm
      (Nat.eq_zero_of_le_zero hd)
    exact ⟨φ, hbm, .rq1 hprop⟩
  | n + 1, φ, hbm, hd => by
    obtain ⟨clauses, hspec, hml⟩ := exists_coverNormalForm_consistent hbm hd
    have hclausesRml : ∀ c ∈ clauses,
        (c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).IsRmlFormula := by
      intro c hc
      obtain ⟨hprop, hrest⟩ := hspec c hc
      simp only [Formula.isRmlFormula_and, Formula.isRmlFormula_conjAgents,
        Formula.isRmlFormula_cover]
      exact ⟨hprop.isBasicModal.isRmlFormula, fun a ψ hψ ↦ (hrest a ψ hψ).1.isRmlFormula⟩
    have hstep1 : DerivesRML (φ.rmlDia.iff
        (Formula.disjList (clauses.map fun c ↦
          (c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).rmlDia))) := by
      have h1 := hml.toRML.rmlDia_iff
      have h2 := DerivesRML.rmlDia_disjList_iff (l := clauses.map fun c ↦
        c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))) (by
          rintro _ hmem
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
          exact hclausesRml c hc)
      rw [List.map_map] at h2
      exact h1.iff_trans h2
    have hclauseRed : ∀ c ∈ clauses, ∃ θ : Formula P A, θ.IsBasicModal ∧
        DerivesRML ((c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).rmlDia.iff θ) := by
      intro c hc
      obtain ⟨hprop, hrest⟩ := hspec c hc
      have hcovRml : (conjAgents fun a ↦ Formula.cover a (c.2 a)).IsRmlFormula :=
        (Formula.isRmlFormula_conjAgents _).mpr fun a ↦
          (Formula.isRmlFormula_cover a (c.2 a)).mpr fun ψ hψ ↦ (hrest a ψ hψ).1.isRmlFormula
      have hrq3 : DerivesRML ((c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).rmlDia.iff
          (c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a)).rmlDia)) :=
        .rq3 hprop hcovRml
      have hrq4 : DerivesRML ((conjAgents fun a ↦ Formula.cover a (c.2 a)).rmlDia.iff
          (conjAgents fun a ↦ Formula.conjList ((c.2 a).map fun ψ ↦ Formula.dia a ψ.rmlDia))) :=
        .rq4 c.2 fun a ψ hψ ↦ (hrest a ψ hψ).1.isRmlFormula
      have hagents : ∃ η : Formula P A, η.IsBasicModal ∧
          DerivesRML ((conjAgents fun a ↦
            Formula.conjList ((c.2 a).map fun ψ ↦ Formula.dia a ψ.rmlDia)).iff η) := by
        rw [conjAgents_def]
        refine exists_conjList_equiv (Q := Formula.IsBasicModal) (D := DerivesRML)
          (by simp) (DerivesRML.iff_refl (by simp)) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
          DerivesRML.and_iff Finset.univ.toList fun a _ ↦ ?_
        refine exists_conjList_equiv (Q := Formula.IsBasicModal) (D := DerivesRML)
          (by simp) (DerivesRML.iff_refl (by simp)) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
          DerivesRML.and_iff (c.2 a) fun ψ hψ ↦ ?_
        obtain ⟨θψ, hθbm, hθder⟩ :=
          exists_basicModal_rmlDia_aux n ψ (hrest a ψ hψ).1 (hrest a ψ hψ).2.1
        exact ⟨Formula.dia a θψ, hθbm, DerivesRML.dia_iff a hθder⟩
      obtain ⟨η, hηbm, hηder⟩ := hagents
      exact ⟨c.1.and η, ⟨hprop.isBasicModal, hηbm⟩,
        hrq3.iff_trans ((DerivesRML.iff_refl hprop.isBasicModal.isRmlFormula).and_iff
          (hrq4.iff_trans hηder))⟩
    obtain ⟨θ, hθbm, hθder⟩ := exists_disjList_equiv (Q := Formula.IsBasicModal) (D := DerivesRML)
      (by simp) (DerivesRML.iff_refl (by simp)) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
      DerivesRML.or_iff clauses hclauseRed
    exact ⟨θ, hθbm, hstep1.iff_trans hθder⟩

/-- Single-step syntactic reduction in **RML**: for every basic modal formula $\varphi \in
\mathcal{L}^\Box$, $\langle\leftleftarrows\rangle\varphi$ is provably equivalent in **RML** to a
basic modal formula. -/
theorem exists_basicModal_rmlDia {φ : Formula P A} (hbm : φ.IsBasicModal) :
    ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesRML (φ.rmlDia.iff θ) :=
  exists_basicModal_rmlDia_aux φ.modalDepth φ hbm le_rfl

/-- Full syntactic elimination for $\mathcal{L}^{\Box\leftleftarrows}$: every refinement modal logic
formula is provably equivalent in **RML** to a basic modal formula $\theta \in \mathcal{L}^\Box$. -/
theorem exists_basicModal_of_isRmlFormula {φ : Formula P A} (hrml : φ.IsRmlFormula) :
    ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesRML (φ.iff θ) := by
  induction φ with
  | atom p => exact ⟨.atom p, trivial, DerivesRML.iff_refl trivial⟩
  | neg ψ ih =>
    obtain ⟨θ, hbm, hder⟩ := ih hrml
    exact ⟨θ.neg, hbm, hder.neg_iff⟩
  | and ψ χ ih₁ ih₂ =>
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih₁ hrml.1
    obtain ⟨θ₂, hbm₂, hder₂⟩ := ih₂ hrml.2
    exact ⟨θ₁.and θ₂, ⟨hbm₁, hbm₂⟩, hder₁.and_iff hder₂⟩
  | box a ψ ih =>
    obtain ⟨θ, hbm, hder⟩ := ih hrml
    exact ⟨.box a θ, hbm, DerivesRML.box_iff a hder⟩
  | rmlBox ψ ih =>
    have hψ : ψ.IsRmlFormula := hrml
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih hψ
    obtain ⟨θ₂, hbm₂, hder₂⟩ := exists_basicModal_rmlDia (φ := θ₁.neg) hbm₁
    have hnn : DerivesRML (ψ.rmlBox.iff ψ.neg.rmlDia.neg) := by
      have h1 : DerivesRML (ψ.iff ψ.neg.neg) := .prop (by simp [hψ]) (taut_iff_neg_neg ψ)
      have h2 : DerivesRML (ψ.neg.neg.rmlBox.iff ψ.neg.neg.rmlBox.neg.neg) :=
        .prop (by simp [hψ]) (taut_iff_neg_neg _)
      exact h1.rmlBox_iff.iff_trans h2
    exact ⟨θ₂.neg, hbm₂, hnn.iff_trans ((hder₁.neg_iff.rmlDia_iff).iff_trans hder₂).neg_iff⟩
  | smlBox _ _ => exact False.elim hrml
  | originBox _ _ => exact False.elim hrml

/-- Completeness of **RML** (`prop:RMLComplete`): every semantically valid formula in
$\mathcal{L}^{\Box\leftleftarrows}$ is derivable in `DerivesRML`. -/
theorem DerivesRML.complete {φ : Formula P A} (hrml : φ.IsRmlFormula) (hval : Valid φ) :
    DerivesRML φ := by
  obtain ⟨θ, hbm, hiff⟩ := exists_basicModal_of_isRmlFormula hrml
  have hvalθ : Valid θ := fun M s ↦
    ((satisfies_iff M s φ θ).mp (hiff.sound M s)).mp (hval M s)
  exact .mp hiff.iff_mpr (DerivesML.complete hbm hvalθ).toRML

/-- Soundness and completeness characterization for **RML** on $\mathcal{L}^{\Box\leftleftarrows}$:
$\vdash_{\mathbf{RML}} \varphi \iff \models \varphi$. -/
theorem derivesRML_iff_valid {φ : Formula P A} (hrml : φ.IsRmlFormula) :
    DerivesRML φ ↔ Valid φ :=
  ⟨DerivesRML.sound, DerivesRML.complete hrml⟩

end RMLReductionAndCompleteness

section SMLReductionAndCompleteness

variable {P A : Type u} [Nonempty P] [Fintype A]

private theorem exists_basicModal_smlDia_aux :
    ∀ n : ℕ, ∀ φ : Formula P A, φ.IsBasicModal → φ.modalDepth ≤ n →
      ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesSML (φ.smlDia.iff θ)
  | 0, φ, hbm, hd => by
    have hprop := Formula.isPropFormula_of_isBasicModal_of_modalDepth_eq_zero hbm
      (Nat.eq_zero_of_le_zero hd)
    exact ⟨φ, hbm, .sq1 hprop⟩
  | n + 1, φ, hbm, hd => by
    obtain ⟨clauses, hspec, hml⟩ := exists_coverNormalForm_consistent hbm hd
    have hclausesSml : ∀ c ∈ clauses,
        (c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).IsSmlFormula := by
      intro c hc
      obtain ⟨hprop, hrest⟩ := hspec c hc
      simp only [Formula.isSmlFormula_and, Formula.isSmlFormula_conjAgents,
        Formula.isSmlFormula_cover]
      exact ⟨hprop.isBasicModal.isSmlFormula, fun a ψ hψ ↦ (hrest a ψ hψ).1.isSmlFormula⟩
    have hstep1 : DerivesSML (φ.smlDia.iff
        (Formula.disjList (clauses.map fun c ↦
          (c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).smlDia))) := by
      have h1 := hml.toSML.smlDia_iff
      have h2 := DerivesSML.smlDia_disjList_iff (l := clauses.map fun c ↦
        c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))) (by
          rintro _ hmem
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
          exact hclausesSml c hc)
      rw [List.map_map] at h2
      exact h1.iff_trans h2
    have hclauseRed : ∀ c ∈ clauses, ∃ θ : Formula P A, θ.IsBasicModal ∧
        DerivesSML ((c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).smlDia.iff θ) := by
      intro c hc
      obtain ⟨hprop, hrest⟩ := hspec c hc
      have hcovSml : (conjAgents fun a ↦ Formula.cover a (c.2 a)).IsSmlFormula :=
        (Formula.isSmlFormula_conjAgents _).mpr fun a ↦
          (Formula.isSmlFormula_cover a (c.2 a)).mpr fun ψ hψ ↦ (hrest a ψ hψ).1.isSmlFormula
      have hsq3 : DerivesSML ((c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).smlDia.iff
          (c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a)).smlDia)) :=
        .sq3 hprop hcovSml
      have hsq4 := DerivesSML.sq4Cons c.2 fun a ψ hψ ↦ (hrest a ψ hψ).2.2
      have hagents : ∃ η : Formula P A, η.IsBasicModal ∧
          DerivesSML ((conjAgents fun a ↦
            Formula.box a (Formula.disjList ((c.2 a).map Formula.smlDia))).iff η) := by
        rw [conjAgents_def]
        refine exists_conjList_equiv (Q := Formula.IsBasicModal) (D := DerivesSML)
          (by simp) (DerivesSML.iff_refl (by simp)) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
          DerivesSML.and_iff Finset.univ.toList fun a _ ↦ ?_
        obtain ⟨δ, hδbm, hδder⟩ := exists_disjList_equiv (Q := Formula.IsBasicModal)
          (D := DerivesSML) (by simp) (DerivesSML.iff_refl (by simp)) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
          DerivesSML.or_iff (c.2 a) fun ψ hψ ↦
            exists_basicModal_smlDia_aux n ψ (hrest a ψ hψ).1 (hrest a ψ hψ).2.1
        exact ⟨Formula.box a δ, hδbm, DerivesSML.box_iff a hδder⟩
      obtain ⟨η, hηbm, hηder⟩ := hagents
      exact ⟨c.1.and η, ⟨hprop.isBasicModal, hηbm⟩,
        hsq3.iff_trans ((DerivesSML.iff_refl hprop.isBasicModal.isSmlFormula).and_iff
          (hsq4.iff_trans hηder))⟩
    obtain ⟨θ, hθbm, hθder⟩ := exists_disjList_equiv (Q := Formula.IsBasicModal) (D := DerivesSML)
      (by simp) (DerivesSML.iff_refl (by simp)) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
      DerivesSML.or_iff clauses hclauseRed
    exact ⟨θ, hθbm, hstep1.iff_trans hθder⟩

/-- Single-step syntactic reduction in **SML**: for every basic modal formula $\varphi \in
\mathcal{L}^\Box$, $\langle\rightrightarrows\rangle\varphi$ is provably equivalent in **SML** to a
basic modal formula. -/
theorem exists_basicModal_smlDia {φ : Formula P A} (hbm : φ.IsBasicModal) :
    ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesSML (φ.smlDia.iff θ) :=
  exists_basicModal_smlDia_aux φ.modalDepth φ hbm le_rfl

/-- Full syntactic elimination for $\mathcal{L}^{\Box\rightrightarrows}$: every simulation modal
logic formula is provably equivalent in **SML** to a basic modal formula
$\theta \in \mathcal{L}^\Box$. -/
theorem exists_basicModal_of_isSmlFormula {φ : Formula P A} (hsml : φ.IsSmlFormula) :
    ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesSML (φ.iff θ) := by
  induction φ with
  | atom p => exact ⟨.atom p, trivial, DerivesSML.iff_refl trivial⟩
  | neg ψ ih =>
    obtain ⟨θ, hbm, hder⟩ := ih hsml
    exact ⟨θ.neg, hbm, hder.neg_iff⟩
  | and ψ χ ih₁ ih₂ =>
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih₁ hsml.1
    obtain ⟨θ₂, hbm₂, hder₂⟩ := ih₂ hsml.2
    exact ⟨θ₁.and θ₂, ⟨hbm₁, hbm₂⟩, hder₁.and_iff hder₂⟩
  | box a ψ ih =>
    obtain ⟨θ, hbm, hder⟩ := ih hsml
    exact ⟨.box a θ, hbm, DerivesSML.box_iff a hder⟩
  | rmlBox _ _ => exact False.elim hsml
  | smlBox ψ ih =>
    have hψ : ψ.IsSmlFormula := hsml
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih hψ
    obtain ⟨θ₂, hbm₂, hder₂⟩ := exists_basicModal_smlDia (φ := θ₁.neg) hbm₁
    have hnn : DerivesSML (ψ.smlBox.iff ψ.neg.smlDia.neg) := by
      have h1 : DerivesSML (ψ.iff ψ.neg.neg) := .prop (by simp [hψ]) (taut_iff_neg_neg ψ)
      have h2 : DerivesSML (ψ.neg.neg.smlBox.iff ψ.neg.neg.smlBox.neg.neg) :=
        .prop (by simp [hψ]) (taut_iff_neg_neg _)
      exact h1.smlBox_iff.iff_trans h2
    exact ⟨θ₂.neg, hbm₂, hnn.iff_trans ((hder₁.neg_iff.smlDia_iff).iff_trans hder₂).neg_iff⟩
  | originBox _ _ => exact False.elim hsml

/-- Completeness of **SML** (`prop:SMLComplete`): every semantically valid formula in
$\mathcal{L}^{\Box\rightrightarrows}$ is derivable in `DerivesSML`. -/
theorem DerivesSML.complete {φ : Formula P A} (hsml : φ.IsSmlFormula) (hval : Valid φ) :
    DerivesSML φ := by
  obtain ⟨θ, hbm, hiff⟩ := exists_basicModal_of_isSmlFormula hsml
  have hvalθ : Valid θ := fun M s ↦
    ((satisfies_iff M s φ θ).mp (hiff.sound M s)).mp (hval M s)
  exact .mp hiff.iff_mpr (DerivesML.complete hbm hvalθ).toSML

/-- Soundness and completeness characterization for **SML** on
$\mathcal{L}^{\Box\rightrightarrows}$: $\vdash_{\mathbf{SML}} \varphi \iff \models \varphi$. -/
theorem derivesSML_iff_valid {φ : Formula P A} (hsml : φ.IsSmlFormula) :
    DerivesSML φ ↔ Valid φ :=
  ⟨DerivesSML.sound, DerivesSML.complete hsml⟩

end SMLReductionAndCompleteness

end Papers.arxiv_2511_22390
