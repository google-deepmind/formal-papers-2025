module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Ekaterina
   Piotrovskaya, Elaine Pimentel, "A Sequent Calculus Perspective on Base-Extension Semantics
   (Technical Report)", arXiv:2505.18589 (v1), https://arxiv.org/abs/2505.18589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18589.Prerequisites.Logic.ProofTheory.SequentCalculus.MultiplicativeCut
public import Papers.arxiv_2505_18589.Support
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic

/-!
# Sequent-Based Base-Extension Semantics: Simulation Bases and Classical Completeness

Completeness of `IntFormula.CLpProves` with respect to structural validity `Valid`
(`arXiv:2505.18589v2`, Section 4): hypothetical-from-categorical reduction, subformula closures and
atomic mappings, simulation bases `simulationBase`, `uST`, and `uHS`, proof simulation, deduction
translation into `IntFormula.CLpCutDeriv`, and classical completeness via Gentzen cut elimination.

## Main declarations

- `categorical_reduces_to_hypothetical`, `discharge_singleton_axioms`, `atomicDerives_stBase_iff`,
  `not_atomicDerives_stBase_empty`, `not_categorical_reduces_to_hypothetical_empty`.
- `subformulaClosure`, `AtomicMapping`, `AtomicMapping.eval`, `AtomicMapping.image`,
  `AtomicMapping.invFormula`, `AtomicMapping.nonempty`.
- `simAndLRule`, `simAndRRule`, `simOrLRule`, `simOrRRule`, `simImpLRule`, `simImpRRule`,
  `simBotLRule`, `simBotRRule`, `simulationBase`, `uST`, `uHS`.
- `naiveSimulationBase`, `not_mainlemma_naiveSimulationBase`, `mainlemma`,
  `uSTDeduction_to_clpCutDeriv`, `uSTDerives_to_clpCutProves`, `completeness`.

## Source correspondence

- `Sequent-PtS.tex`
  (`\label{lemma:categoricalreducestohypothetical}`, lines 607–761) and
  `appendix-proofs.tex` (lines 111–377).

## Formalization Notes

1. `Sequent-PtS.tex` (`\label{lemma:categoricalreducestohypothetical}`, lines 607–636) omits the
   nonemptiness condition `Γ_At.Nonempty` (alongside the Section 2.1 standing closure assumption
   `hsBase ⊆ B`), failing at `Γ_At = ∅` over `stBase`
   (`not_categorical_reduces_to_hypothetical_empty`). General assumption discharge uses
   `discharge_singleton_axioms`.
2. `Sequent-PtS.tex` (lines 643–645) instantiates simulation rules over `A, B ∈ Σ` rather than
   `subformulaClosure Σ`, falsifying `\label{mainlemma}` (`not_mainlemma_naiveSimulationBase`).
-/

public section

namespace Papers.arxiv_2505_18589

universe u

section CategoricalReduction
variable {At : Type u}

private lemma der_unary {B : SequentBase At} {p c : AtomicSequent At}
    (hr : (⟨[p], c⟩ : AtomicSequentRule At) ∈ B) (hp : AtomicDerives B p.antecedent p.succedent) :
    AtomicDerives B c.antecedent c.succedent := by
  classical
  simpa using (AtomicDerives.mix ⟨[p], c⟩ (fun _ ↦ ∅) (fun _ ↦ ∅) hr fun ⟨i, hi⟩ ↦ by
    rcases i with _ | i; exacts [by simpa using hp, by simp at hi])

private lemma der_binary {B : SequentBase At} {p₁ p₂ c : AtomicSequent At}
    (hr : (⟨[p₁, p₂], c⟩ : AtomicSequentRule At) ∈ B)
    (hp₁ : AtomicDerives B p₁.antecedent p₁.succedent)
    (hp₂ : AtomicDerives B p₂.antecedent p₂.succedent) :
    AtomicDerives B c.antecedent c.succedent := by
  classical
  simpa using (AtomicDerives.mix ⟨[p₁, p₂], c⟩ (fun _ ↦ ∅) (fun _ ↦ ∅) hr fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | i; exacts [by simpa using hp₁, by simpa using hp₂, by simp at hi; omega])

private lemma dischargeAxiomsAux [DecidableEq At] {B R : SequentBase At} (hB : hsBase ⊆ B)
    (Γ_At : Finset At) (hR : ∀ r ∈ R, ∃ Δ₀ : Finset At,
      r = AtomicSequentRule.atomicAxiom ∅ Δ₀ ∧ (Γ_At ∩ Δ₀).Nonempty)
    {Ξ_At Υ_At : Finset At} (d : AtomicDeduction (B ∪ R) Ξ_At Υ_At) :
    AtomicDerives B (Γ_At ∪ Ξ_At) Υ_At := by
  induction d with
  | axiomWeaken Θ_At Ω_At hr =>
    rcases hr with hrB | hrR
    · simpa [Finset.union_assoc] using AtomicDerives.axiomWeaken (Γ_At ∪ Θ_At) Ω_At hrB
    · obtain ⟨Δ₀, hEq, p, hp⟩ := hR _ hrR; rw [Finset.mem_inter] at hp
      obtain ⟨rfl, rfl⟩ := AtomicSequentRule.atomicAxiom_inj.mp hEq
      exact AtomicDerives.ainit hB (Finset.mem_union_left _ hp.1) (Finset.mem_union_left _ hp.2)
  | mix r Θ Ω hr _ ih =>
    rcases hr with hrB | hrR
    · refine (AtomicDerives.mix r (fun i ↦ Γ_At ∪ Θ i) Ω hrB fun i ↦ ?_).weaken ?_ le_rfl
      · simpa [Finset.union_assoc] using ih i
      · intro x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        rintro (⟨i, h | h⟩ | h); exacts [Or.inl h, Or.inr (Or.inl ⟨i, h⟩), Or.inr (Or.inr h)]
    · obtain ⟨Δ₀, rfl, p, hp⟩ := hR r hrR; rw [Finset.mem_inter] at hp
      exact AtomicDerives.ainit hB (Finset.mem_union_left _ hp.1)
        (Finset.mem_union_left _ (by simpa using hp.2))

/-- For `hsBase ⊆ B` and nonempty `Γ_At`, if every extension `C ⊇ B` deriving `∅ ⇒ Γ_At` also
derives `∅ ⇒ Δ_At`, then `B` derives `Γ_At ⇒ Δ_At`. -/
theorem categorical_reduces_to_hypothetical {B : SequentBase At} {Γ_At Δ_At : Finset At}
    (hB : hsBase ⊆ B) (hΓ : Γ_At.Nonempty)
    (h : ∀ ⦃C : SequentBase At⦄, B ⊆ C → AtomicDerives C ∅ Γ_At → AtomicDerives C ∅ Δ_At) :
    AtomicDerives B Γ_At Δ_At := by
  classical
  let ax := AtomicSequentRule.atomicAxiom ∅ Γ_At
  have hd₀ : AtomicDerives (B ∪ {ax}) ∅ Γ_At := by
    simpa using AtomicDerives.axiomWeaken (B := B ∪ {ax}) ∅ ∅ (Set.mem_union_right B rfl)
  obtain ⟨d⟩ := atomicDerives_iff.mp (h Set.subset_union_left hd₀)
  simpa using dischargeAxiomsAux hB Γ_At (fun _ hr ↦ ⟨Γ_At, hr, by simpa using hΓ⟩) d

/-- Discharging singleton atomic axioms `∅ ⇒ {p}` (`p ∈ Γ_At`) added to `B ⊇ hsBase` yields
`AtomicDerives B Γ_At Δ_At` for arbitrary (possibly empty) `Γ_At`. -/
theorem discharge_singleton_axioms {B : SequentBase At} {Γ_At Δ_At : Finset At} (hB : hsBase ⊆ B)
    (hd : AtomicDerives (B ∪ {r | ∃ p ∈ Γ_At, r = AtomicSequentRule.atomicAxiom ∅ {p}}) ∅ Δ_At) :
    AtomicDerives B Γ_At Δ_At := by
  classical
  obtain ⟨d⟩ := atomicDerives_iff.mp hd
  refine Finset.union_empty Γ_At ▸ dischargeAxiomsAux hB Γ_At (fun _ hr ↦ ?_) d
  rcases hr with ⟨p, hp, rfl⟩
  exact ⟨{p}, rfl, ⟨p, Finset.mem_inter.mpr ⟨hp, Finset.mem_singleton_self p⟩⟩⟩

private lemma atomicDerives_bool_sound {B : SequentBase At} (v : At → Bool)
    (hB : ∀ r ∈ B, (∀ s ∈ r.premises, (∀ p ∈ s.antecedent, v p = true) →
      ∃ q ∈ s.succedent, v q = true) →
      (∀ p ∈ r.conclusion.antecedent, v p = true) → ∃ q ∈ r.conclusion.succedent, v q = true)
    {Γ_At Δ_At : Finset At} (hd : AtomicDerives B Γ_At Δ_At)
    (hΓ : ∀ p ∈ Γ_At, v p = true) : ∃ q ∈ Δ_At, v q = true := by
  classical
  replace hd := atomicDerives_iff.mp hd; rcases hd with ⟨d⟩
  induction d with
  | axiomWeaken Θ_At Ω_At hr =>
    obtain ⟨q, hq, hv⟩ := hB _ hr (by simp) fun p hp ↦
      hΓ p (Finset.mem_union_right _ (by simpa using hp))
    exact ⟨q, Finset.mem_union_left _ (by simpa using hq), hv⟩
  | mix r Θ Ω hr _ ih =>
    by_cases hex : ∃ i : Fin r.premises.length, ∃ q ∈ Ω i, v q = true
    · obtain ⟨i, q, hq, hv⟩ := hex
      exact ⟨q, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩), hv⟩
    · push Not at hex
      refine (hB r hr (fun s hs hsΓ ↦ ?_) fun p hp ↦ hΓ p (Finset.mem_union_right _ hp)).imp
        fun q ⟨hq, hv⟩ ↦ ⟨Finset.mem_union_left _ hq, hv⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
      obtain ⟨q, hq, hv⟩ := ih i fun p hp ↦ (Finset.mem_union.mp hp).elim
        (fun hΘ ↦ hΓ p (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hΘ⟩))) (hsΓ p)
      exact (Finset.mem_union.mp hq).elim (⟨q, ·, hv⟩) fun hΩ ↦ absurd hv (hex i q hΩ)

private lemma stBase_bool_sound (v : At → Bool) {r : AtomicSequentRule At} (hr : r ∈ stBase)
    (hprem : ∀ s ∈ r.premises, (∀ p ∈ s.antecedent, v p = true) → ∃ q ∈ s.succedent, v q = true)
    (hconc : ∀ p ∈ r.conclusion.antecedent, v p = true) :
    ∃ q ∈ r.conclusion.succedent, v q = true := by
  classical
  rcases mem_stBase_iff.mp hr with ⟨p, _, _, rfl⟩ | ⟨p, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩
  · exact ⟨p, by simp, hconc p (by simp)⟩
  · by_cases hvp : v p = true
    · obtain ⟨q, hq, hv⟩ := hprem ⟨insert p Γ₂, Δ₂⟩ (by simp) fun x hx ↦
        (Finset.mem_insert.mp hx).elim (· ▸ hvp) fun hx' ↦ hconc x (by simp [hx'])
      exact ⟨q, by simp [hq], hv⟩
    · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert p Δ₁⟩ (by simp) fun x hx ↦ hconc x (by simp [hx])
      exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd (h ▸ hv) hvp)
        fun hq ↦ ⟨q, by simp [hq], hv⟩

/-- In `stBase`, `Γ_At ⇒ Δ_At` is derivable iff `Γ_At ∩ Δ_At` is nonempty. -/
theorem atomicDerives_stBase_iff [DecidableEq At] {Γ_At Δ_At : Finset At} :
    AtomicDerives stBase Γ_At Δ_At ↔ (Γ_At ∩ Δ_At).Nonempty := by
  refine ⟨fun hd ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · obtain ⟨q, hqΔ, hqΓ⟩ := atomicDerives_bool_sound (fun x ↦ decide (x ∈ Γ_At))
      (fun _ hr hp hc ↦ stBase_bool_sound _ hr hp hc) hd fun _ hp ↦ decide_eq_true hp
    exact ⟨q, Finset.mem_inter.mpr ⟨of_decide_eq_true hqΓ, hqΔ⟩⟩
  · exact AtomicDerives.ainit hsBase_subset_stBase (Finset.mem_of_mem_inter_left hp)
      (Finset.mem_of_mem_inter_right hp)

/-- The empty atomic sequent `∅ ⇒ ∅` is not derivable in `stBase`. -/
theorem not_atomicDerives_stBase_empty : ¬ AtomicDerives (stBase : SequentBase At) ∅ ∅ := by
  classical rw [atomicDerives_stBase_iff]; simp

/-- Counterexample showing that categorical-to-hypothetical reduction fails at `Γ_At = Δ_At = ∅`
over `stBase` when `Γ_At.Nonempty` is omitted. -/
theorem not_categorical_reduces_to_hypothetical_empty :
    stBase ⊆ (stBase : SequentBase ℕ) ∧
      (∀ ⦃C : SequentBase ℕ⦄, stBase ⊆ C → AtomicDerives C ∅ ∅ → AtomicDerives C ∅ ∅) ∧
      ¬ AtomicDerives (stBase : SequentBase ℕ) ∅ ∅ :=
  ⟨Set.Subset.rfl, fun _ _ h ↦ h, not_atomicDerives_stBase_empty⟩

end CategoricalReduction

section SubformulaClosureAndMapping
variable {At : Type u} [DecidableEq At] {S₀ : Finset (IntFormula At)} {A B χ : IntFormula At}

/-- Finite subformula closure `Σ_S` of a finite set of formulas `S₀`. -/
def subformulaClosure (S₀ : Finset (IntFormula At)) : Finset (IntFormula At) :=
  S₀.biUnion IntFormula.subformulas
lemma subformulaClosure_def (S₀ : Finset (IntFormula At)) :
    subformulaClosure S₀ = S₀.biUnion IntFormula.subformulas := by rfl
@[simp] theorem mem_subformulaClosure_iff :
    χ ∈ subformulaClosure S₀ ↔ ∃ φ ∈ S₀, IntFormula.IsSubformula χ φ := by
  rw [subformulaClosure_def, Finset.mem_biUnion]; simp_rw [IntFormula.mem_subformulas_iff]
/-- Every finite formula set `S₀` is contained in `subformulaClosure S₀`. -/
theorem subset_subformulaClosure (S₀ : Finset (IntFormula At)) : S₀ ⊆ subformulaClosure S₀ :=
  fun φ hφ ↦ mem_subformulaClosure_iff.mpr ⟨φ, hφ, .refl φ⟩
private lemma sub_mem (h : B ∈ subformulaClosure S₀) (hab : IntFormula.IsSubformula A B) :
    A ∈ subformulaClosure S₀ :=
  let ⟨φ, hφ, hs⟩ := mem_subformulaClosure_iff.mp h
  mem_subformulaClosure_iff.mpr ⟨φ, hφ, hab.trans hs⟩
/-- Left conjunct closure of `subformulaClosure`. -/
theorem and_left_mem_subformulaClosure (h : A.and B ∈ subformulaClosure S₀) :
    A ∈ subformulaClosure S₀ := sub_mem h ((IntFormula.IsSubformula.refl A).and_left B)
/-- Right conjunct closure of `subformulaClosure`. -/
theorem and_right_mem_subformulaClosure (h : A.and B ∈ subformulaClosure S₀) :
    B ∈ subformulaClosure S₀ := sub_mem h ((IntFormula.IsSubformula.refl B).and_right A)
/-- Left disjunct closure of `subformulaClosure`. -/
theorem or_left_mem_subformulaClosure (h : A.or B ∈ subformulaClosure S₀) :
    A ∈ subformulaClosure S₀ := sub_mem h ((IntFormula.IsSubformula.refl A).or_left B)
/-- Right disjunct closure of `subformulaClosure`. -/
theorem or_right_mem_subformulaClosure (h : A.or B ∈ subformulaClosure S₀) :
    B ∈ subformulaClosure S₀ := sub_mem h ((IntFormula.IsSubformula.refl B).or_right A)
/-- Antecedent closure of `subformulaClosure` under implication. -/
theorem imp_left_mem_subformulaClosure (h : A.imp B ∈ subformulaClosure S₀) :
    A ∈ subformulaClosure S₀ := sub_mem h ((IntFormula.IsSubformula.refl A).imp_left B)
/-- Succedent closure of `subformulaClosure` under implication. -/
theorem imp_right_mem_subformulaClosure (h : A.imp B ∈ subformulaClosure S₀) :
    B ∈ subformulaClosure S₀ := sub_mem h ((IntFormula.IsSubformula.refl B).imp_right A)

/-- An atomic mapping `α : Σ_S → At` for `S₀`, injective and fixing all atomic formulas. -/
@[ext] structure AtomicMapping (S₀ : Finset (IntFormula At)) where
  /-- Underlying atom assignment `B ↦ p^B` on `subformulaClosure S₀`. -/
  toFun : ↥(subformulaClosure S₀) → At
  /-- Injectivity of the atom assignment on `subformulaClosure S₀`. -/
  injective : Function.Injective toFun
  /-- Identity action `α(p) = p` on propositional variables in `subformulaClosure S₀`. -/
  map_var : ∀ (p : At) (hp : .var p ∈ subformulaClosure S₀), toFun ⟨.var p, hp⟩ = p

namespace AtomicMapping
variable (α : AtomicMapping S₀)

/-- Evaluates an `AtomicMapping` on `B ∈ subformulaClosure S₀` to yield atom `p^B`. -/
def eval (B : IntFormula At) (hB : B ∈ subformulaClosure S₀) : At := α.toFun ⟨B, hB⟩
lemma eval_def (B : IntFormula At) (hB : B ∈ subformulaClosure S₀) :
    α.eval B hB = α.toFun ⟨B, hB⟩ := by rfl
@[simp] theorem eval_var (p : At) (hp : .var p ∈ subformulaClosure S₀) :
    α.eval (.var p) hp = p := α.map_var p hp
@[simp] theorem eval_injective {B₁ B₂ : IntFormula At} (h₁ : B₁ ∈ subformulaClosure S₀)
    (h₂ : B₂ ∈ subformulaClosure S₀) : α.eval B₁ h₁ = α.eval B₂ h₂ ↔ B₁ = B₂ :=
  ⟨fun h ↦ congrArg Subtype.val (α.injective h), fun h ↦ by subst h; rfl⟩
/-- Image `S_At = {p^B | B ∈ S}` of a subformula set `S ⊆ subformulaClosure S₀` under `α`. -/
def image (S : Finset (IntFormula At)) (hS : S ⊆ subformulaClosure S₀) : Finset At :=
  S.attach.image fun x ↦ α.eval x.1 (hS x.2)
lemma image_def (S : Finset (IntFormula At)) (hS : S ⊆ subformulaClosure S₀) :
    α.image S hS = S.attach.image (fun x ↦ α.eval x.1 (hS x.2)) := by rfl
@[simp] theorem mem_image_iff {S : Finset (IntFormula At)} (hS : S ⊆ subformulaClosure S₀)
    {p : At} : p ∈ α.image S hS ↔ ∃ (B : IntFormula At) (hB : B ∈ S), α.eval B (hS hB) = p := by
  simp [image_def]
@[simp] theorem image_empty (h : (∅ : Finset (IntFormula At)) ⊆ subformulaClosure S₀) :
    α.image ∅ h = ∅ := by ext; simp
@[simp] theorem image_singleton (B : IntFormula At) (h : {B} ⊆ subformulaClosure S₀) :
    α.image {B} h = {α.eval B (h (Finset.mem_singleton_self B))} := by ext; simp [eq_comm]
@[simp] theorem image_insert (B : IntFormula At) (S : Finset (IntFormula At))
    (h : insert B S ⊆ subformulaClosure S₀) : α.image (insert B S) h =
      insert (α.eval B (h (Finset.mem_insert_self B S)))
        (α.image S ((Finset.subset_insert B S).trans h)) := by
  ext p; simp only [mem_image_iff, Finset.mem_insert]
  exact ⟨fun ⟨C, hC, hp⟩ ↦ hC.elim (fun h ↦ Or.inl (h ▸ hp.symm)) (fun hCS ↦ Or.inr ⟨C, hCS, hp⟩),
    fun hp ↦ hp.elim (fun h ↦ ⟨B, Or.inl rfl, h.symm⟩) fun ⟨C, hCS, hp⟩ ↦ ⟨C, Or.inr hCS, hp⟩⟩
@[simp] theorem image_union (S₁ S₂ : Finset (IntFormula At)) (h : S₁ ∪ S₂ ⊆ subformulaClosure S₀) :
    α.image (S₁ ∪ S₂) h = α.image S₁ (Finset.subset_union_left.trans h) ∪
      α.image S₂ (Finset.subset_union_right.trans h) := by
  ext p; simp only [mem_image_iff, Finset.mem_union]
  exact ⟨fun ⟨C, hC, hp⟩ ↦ hC.elim (fun h₁ ↦ Or.inl ⟨C, h₁, hp⟩) (fun h₂ ↦ Or.inr ⟨C, h₂, hp⟩),
    fun hp ↦ hp.elim (fun ⟨C, h₁, hp⟩ ↦ ⟨C, Or.inl h₁, hp⟩) fun ⟨C, h₂, hp⟩ ↦ ⟨C, Or.inr h₂, hp⟩⟩
/-- On a degree-`0` formula set `S`, embedding `α.image S hS` via `atomSet` recovers `S`. -/
theorem atomSet_image_of_setDegree_eq_zero {S : Finset (IntFormula At)}
    (hS : S ⊆ subformulaClosure S₀) (hdeg : setDegree S = 0) : atomSet (α.image S hS) = S := by
  have hAt := atomSet_extractAtoms_of_setDegree_eq_zero hdeg
  suffices α.image S hS = extractAtoms S by rw [this, hAt]
  ext p; simp only [mem_image_iff, mem_extractAtoms_iff]
  refine ⟨fun ⟨B, hB, hp⟩ ↦ ?_, fun hp ↦ ⟨.var p, hp, α.eval_var p (hS hp)⟩⟩
  rcases mem_atomSet_iff.mp (hAt.symm ▸ hB) with ⟨q, -, rfl⟩; rw [α.eval_var] at hp; exact hp ▸ hB
/-- Inverse lookup sending `p^B` (`B ∈ subformulaClosure S₀`) to `B` and other atoms to `.var p`. -/
noncomputable def invFormula (p : At) : IntFormula At := by
  classical
  exact if h : ∃ (B : IntFormula At) (hB : B ∈ subformulaClosure S₀), α.eval B hB = p then h.choose
    else .var p
@[simp] theorem invFormula_eval (hB : B ∈ subformulaClosure S₀) :
    α.invFormula (α.eval B hB) = B := by
  classical unfold invFormula
  have hex : ∃ (B' : _) (hB' : B' ∈ subformulaClosure S₀), α.eval B' hB' = α.eval B hB :=
    ⟨B, hB, rfl⟩
  simp only [hex, ↓reduceDIte]; exact (α.eval_injective hex.choose_spec.1 hB).mp hex.choose_spec.2
@[simp] theorem image_invFormula_image {S : Finset (IntFormula At)}
    (hS : S ⊆ subformulaClosure S₀) : (α.image S hS).image α.invFormula = S := by
  ext C; simp only [Finset.mem_image, mem_image_iff]
  exact ⟨fun ⟨_, ⟨B', hB', rfl⟩, hEq⟩ ↦ (α.invFormula_eval (hS hB') ▸ hEq) ▸ hB',
    fun hC ↦ ⟨α.eval C (hS hC), ⟨C, hC, rfl⟩, α.invFormula_eval (hS hC)⟩⟩
/-- Over an infinite atom type `At`, every finite formula set `S₀` admits an `AtomicMapping`. -/
theorem nonempty [Infinite At] (S₀ : Finset (IntFormula At)) : Nonempty (AtomicMapping S₀) := by
  let S := subformulaClosure S₀
  obtain ⟨U, hU, hcard⟩ := (extractAtoms S).finite_toSet.infinite_compl.exists_subset_card_eq S.card
  let e : ↥S ≃ ↥U := S.equivOfCardEq hcard.symm
  let f : ↥S → At := fun x ↦ match x with
    | ⟨.var p, _⟩ => p | ⟨.bot, h⟩ => (e ⟨.bot, h⟩).1 | ⟨.and A B, h⟩ => (e ⟨.and A B, h⟩).1
    | ⟨.or A B, h⟩ => (e ⟨.or A B, h⟩).1 | ⟨.imp A B, h⟩ => (e ⟨.imp A B, h⟩).1
  have hnv : ∀ (z : ↥S) (p : At), .var p ∈ S → (e z).1 ≠ p :=
    fun z p hp hEq ↦ hU (e z).2 (Finset.mem_coe.mpr (hEq ▸ mem_extractAtoms_iff.mpr hp))
  refine ⟨⟨f, fun x y hxy ↦ ?_, fun _ _ ↦ rfl⟩⟩
  rcases x with ⟨_ | _ | _ | _ | _, hx⟩ <;> rcases y with ⟨_ | _ | _ | _ | _, hy⟩ <;>
    dsimp only [f] at hxy
  · subst hxy; rfl
  all_goals first | exact absurd hxy.symm (hnv _ _ hx) | exact absurd hxy (hnv _ _ hy) |
    exact e.injective (Subtype.ext hxy)

end AtomicMapping
end SubformulaClosureAndMapping

section SimulationBases
variable {At : Type u} [DecidableEq At] {S₀ : Finset (IntFormula At)}

section UnaryConnSimRules
variable (p a b : At) (Γ Δ : Finset At)

/-- Atomic left-conjunction simulation rule `L∧`. -/
def simAndLRule : AtomicSequentRule At := ⟨[⟨insert a (insert b Γ), Δ⟩], ⟨insert p Γ, Δ⟩⟩
lemma simAndLRule_def :
    simAndLRule p a b Γ Δ = ⟨[⟨insert a (insert b Γ), Δ⟩], ⟨insert p Γ, Δ⟩⟩ := by rfl
@[simp] theorem simAndLRule_premises :
    (simAndLRule p a b Γ Δ).premises = [⟨insert a (insert b Γ), Δ⟩] := by rfl
@[simp] theorem simAndLRule_conclusion :
    (simAndLRule p a b Γ Δ).conclusion = ⟨insert p Γ, Δ⟩ := by rfl
/-- Atomic right-disjunction simulation rule `R∨`. -/
def simOrRRule : AtomicSequentRule At := ⟨[⟨Γ, insert a (insert b Δ)⟩], ⟨Γ, insert p Δ⟩⟩
lemma simOrRRule_def :
    simOrRRule p a b Γ Δ = ⟨[⟨Γ, insert a (insert b Δ)⟩], ⟨Γ, insert p Δ⟩⟩ := by rfl
@[simp] theorem simOrRRule_premises :
    (simOrRRule p a b Γ Δ).premises = [⟨Γ, insert a (insert b Δ)⟩] := by rfl
@[simp] theorem simOrRRule_conclusion :
    (simOrRRule p a b Γ Δ).conclusion = ⟨Γ, insert p Δ⟩ := by rfl
/-- Atomic right-implication simulation rule `R→`. -/
def simImpRRule : AtomicSequentRule At := ⟨[⟨insert a Γ, insert b Δ⟩], ⟨Γ, insert p Δ⟩⟩
lemma simImpRRule_def :
    simImpRRule p a b Γ Δ = ⟨[⟨insert a Γ, insert b Δ⟩], ⟨Γ, insert p Δ⟩⟩ := by rfl
@[simp] theorem simImpRRule_premises :
    (simImpRRule p a b Γ Δ).premises = [⟨insert a Γ, insert b Δ⟩] := by rfl
@[simp] theorem simImpRRule_conclusion :
    (simImpRRule p a b Γ Δ).conclusion = ⟨Γ, insert p Δ⟩ := by rfl

end UnaryConnSimRules

section BinaryConnSimRules
variable (p a b : At) (Γ Δ Γ' Δ' : Finset At)

/-- Atomic right-conjunction simulation rule `R∧`. -/
def simAndRRule : AtomicSequentRule At :=
  ⟨[⟨Γ, insert a Δ⟩, ⟨Γ', insert b Δ'⟩], ⟨Γ ∪ Γ', insert p (Δ ∪ Δ')⟩⟩
lemma simAndRRule_def : simAndRRule p a b Γ Δ Γ' Δ' =
    ⟨[⟨Γ, insert a Δ⟩, ⟨Γ', insert b Δ'⟩], ⟨Γ ∪ Γ', insert p (Δ ∪ Δ')⟩⟩ := by rfl
@[simp] theorem simAndRRule_premises :
    (simAndRRule p a b Γ Δ Γ' Δ').premises = [⟨Γ, insert a Δ⟩, ⟨Γ', insert b Δ'⟩] := by rfl
@[simp] theorem simAndRRule_conclusion :
    (simAndRRule p a b Γ Δ Γ' Δ').conclusion = ⟨Γ ∪ Γ', insert p (Δ ∪ Δ')⟩ := by rfl
/-- Atomic left-disjunction simulation rule `L∨`. -/
def simOrLRule : AtomicSequentRule At :=
  ⟨[⟨insert a Γ, Δ⟩, ⟨insert b Γ', Δ'⟩], ⟨insert p (Γ ∪ Γ'), Δ ∪ Δ'⟩⟩
lemma simOrLRule_def : simOrLRule p a b Γ Δ Γ' Δ' =
    ⟨[⟨insert a Γ, Δ⟩, ⟨insert b Γ', Δ'⟩], ⟨insert p (Γ ∪ Γ'), Δ ∪ Δ'⟩⟩ := by rfl
@[simp] theorem simOrLRule_premises :
    (simOrLRule p a b Γ Δ Γ' Δ').premises = [⟨insert a Γ, Δ⟩, ⟨insert b Γ', Δ'⟩] := by rfl
@[simp] theorem simOrLRule_conclusion :
    (simOrLRule p a b Γ Δ Γ' Δ').conclusion = ⟨insert p (Γ ∪ Γ'), Δ ∪ Δ'⟩ := by rfl
/-- Atomic left-implication simulation rule `L→`. -/
def simImpLRule : AtomicSequentRule At :=
  ⟨[⟨Γ, insert a Δ⟩, ⟨insert b Γ', Δ'⟩], ⟨insert p (Γ ∪ Γ'), Δ ∪ Δ'⟩⟩
lemma simImpLRule_def : simImpLRule p a b Γ Δ Γ' Δ' =
    ⟨[⟨Γ, insert a Δ⟩, ⟨insert b Γ', Δ'⟩], ⟨insert p (Γ ∪ Γ'), Δ ∪ Δ'⟩⟩ := by rfl
@[simp] theorem simImpLRule_premises :
    (simImpLRule p a b Γ Δ Γ' Δ').premises = [⟨Γ, insert a Δ⟩, ⟨insert b Γ', Δ'⟩] := by rfl
@[simp] theorem simImpLRule_conclusion :
    (simImpLRule p a b Γ Δ Γ' Δ').conclusion = ⟨insert p (Γ ∪ Γ'), Δ ∪ Δ'⟩ := by rfl

end BinaryConnSimRules

section BotSimRules
variable (p : At) (Γ Δ : Finset At)

/-- Atomic left-falsity simulation axiom `L⊥`. -/
def simBotLRule : AtomicSequentRule At := AtomicSequentRule.atomicAxiom (insert p Γ) Δ
lemma simBotLRule_def : simBotLRule p Γ Δ = AtomicSequentRule.atomicAxiom (insert p Γ) Δ := by rfl
@[simp] theorem simBotLRule_premises : (simBotLRule p Γ Δ).premises = [] := by
  simp [simBotLRule_def]
@[simp] theorem simBotLRule_conclusion :
    (simBotLRule p Γ Δ).conclusion = ⟨insert p Γ, Δ⟩ := by simp [simBotLRule_def]
/-- Atomic right-falsity simulation rule `R⊥`. -/
def simBotRRule : AtomicSequentRule At := ⟨[⟨Γ, Δ⟩], ⟨Γ, insert p Δ⟩⟩
lemma simBotRRule_def : simBotRRule p Γ Δ = ⟨[⟨Γ, Δ⟩], ⟨Γ, insert p Δ⟩⟩ := by rfl
@[simp] theorem simBotRRule_premises : (simBotRRule p Γ Δ).premises = [⟨Γ, Δ⟩] := by rfl
@[simp] theorem simBotRRule_conclusion : (simBotRRule p Γ Δ).conclusion = ⟨Γ, insert p Δ⟩ := by rfl

end BotSimRules

/-- Simulation base `U` generated by all simulation rules over `subformulaClosure S₀`. -/
def simulationBase (α : AtomicMapping S₀) : SequentBase At :=
  {r | (∃ A B h hA hB Γ Δ, r = simAndLRule (α.eval (A.and B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
    (∃ A B h hA hB Γ Δ Γ' Δ',
      r = simAndRRule (α.eval (A.and B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
    (∃ A B h hA hB Γ Δ Γ' Δ',
      r = simOrLRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
    (∃ A B h hA hB Γ Δ, r = simOrRRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
    (∃ A B h hA hB Γ Δ Γ' Δ',
      r = simImpLRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
    (∃ A B h hA hB Γ Δ, r = simImpRRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
    (∃ h Γ Δ, r = simBotLRule (α.eval .bot h) Γ Δ) ∨ (∃ h Γ Δ, r = simBotRRule (α.eval .bot h) Γ Δ)}
@[simp] theorem mem_simulationBase_iff {α : AtomicMapping S₀} {r : AtomicSequentRule At} :
    r ∈ simulationBase α ↔
      (∃ A B h hA hB Γ Δ, r = simAndLRule (α.eval (A.and B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
      (∃ A B h hA hB Γ Δ Γ' Δ',
        r = simAndRRule (α.eval (A.and B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
      (∃ A B h hA hB Γ Δ Γ' Δ',
        r = simOrLRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
      (∃ A B h hA hB Γ Δ, r = simOrRRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
      (∃ A B h hA hB Γ Δ Γ' Δ',
        r = simImpLRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
      (∃ A B h hA hB Γ Δ, r = simImpRRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
      (∃ h Γ Δ, r = simBotLRule (α.eval .bot h) Γ Δ) ∨
      (∃ h Γ Δ, r = simBotRRule (α.eval .bot h) Γ Δ) := by rfl

/-- Structural closure `U^ST = simulationBase α ∪ stBase` of a simulation base. -/
def uST (α : AtomicMapping S₀) : SequentBase At := simulationBase α ∪ stBase
/-- Cut-free closure `U^HS = simulationBase α ∪ hsBase` of a simulation base. -/
def uHS (α : AtomicMapping S₀) : SequentBase At := simulationBase α ∪ hsBase
lemma uST_def (α : AtomicMapping S₀) : uST α = simulationBase α ∪ stBase := by rfl
lemma uHS_def (α : AtomicMapping S₀) : uHS α = simulationBase α ∪ hsBase := by rfl
@[simp] theorem mem_uST_iff {α : AtomicMapping S₀} {r : AtomicSequentRule At} :
    r ∈ uST α ↔ r ∈ simulationBase α ∨ r ∈ stBase := Set.mem_union ..
@[simp] theorem mem_uHS_iff {α : AtomicMapping S₀} {r : AtomicSequentRule At} :
    r ∈ uHS α ↔ r ∈ simulationBase α ∨ r ∈ hsBase := Set.mem_union ..
/-- `stBase` is contained in `uST α`. -/
theorem stBase_subset_uST (α : AtomicMapping S₀) : stBase ⊆ uST α := Set.subset_union_right
/-- `hsBase` is contained in `uHS α`. -/
theorem hsBase_subset_uHS (α : AtomicMapping S₀) : hsBase ⊆ uHS α := Set.subset_union_right
/-- `hsBase` is contained in `uST α`. -/
theorem hsBase_subset_uST (α : AtomicMapping S₀) : hsBase ⊆ uST α :=
  hsBase_subset_stBase.trans (stBase_subset_uST α)
/-- `uHS α` is contained in `uST α`. -/
theorem uHS_subset_uST (α : AtomicMapping S₀) : uHS α ⊆ uST α :=
  Set.union_subset_union_right _ hsBase_subset_stBase

/-- Variant simulation base instantiating binary connective rules only when `A ∈ S₀` and `B ∈ S₀`
for a total atom assignment `f`. -/
def naiveSimulationBase (S₀ : Finset (IntFormula At)) (f : IntFormula At → At) : SequentBase At :=
  {r | (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ, r = simAndLRule (f (A.and B)) (f A) (f B) Γ Δ) ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ Γ' Δ', r = simAndRRule (f (A.and B)) (f A) (f B) Γ Δ Γ' Δ') ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ Γ' Δ', r = simOrLRule (f (A.or B)) (f A) (f B) Γ Δ Γ' Δ') ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ, r = simOrRRule (f (A.or B)) (f A) (f B) Γ Δ) ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ Γ' Δ', r = simImpLRule (f (A.imp B)) (f A) (f B) Γ Δ Γ' Δ') ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ, r = simImpRRule (f (A.imp B)) (f A) (f B) Γ Δ) ∨
    (∃ Γ Δ, r = simBotLRule (f .bot) Γ Δ) ∨ (∃ Γ Δ, r = simBotRRule (f .bot) Γ Δ)}

private def demoAtomMap : IntFormula ℕ → ℕ
  | .var n => if n < 3 then n else 5 * n | .bot => 3
  | .and A B => 5 * (Nat.pair (demoAtomMap A) (demoAtomMap B) + 1) + 1
  | .or A B => 5 * (Nat.pair (demoAtomMap A) (demoAtomMap B) + 1) + 2
  | .imp A B => 5 * (Nat.pair (demoAtomMap A) (demoAtomMap B) + 1) + 4

private lemma demoAtomMap_injective : Function.Injective demoAtomMap := by
  intro φ₁; induction φ₁ with
  | var _ | bot =>
    rintro (_ | _ | _ | _ | _) h <;> simp only [demoAtomMap, IntFormula.var.injEq] at h ⊢ <;>
      try split_ifs at h
    all_goals omega
  | and A₁ B₁ ihA ihB | or A₁ B₁ ihA ihB | imp A₁ B₁ ihA ihB =>
    rintro (_ | _ | ⟨A₂, B₂⟩ | ⟨A₂, B₂⟩ | ⟨A₂, B₂⟩) h <;> simp only [demoAtomMap] at h <;>
      try split_ifs at h
    all_goals try omega
    have hp : Nat.pair (demoAtomMap A₁) (demoAtomMap B₁) =
      Nat.pair (demoAtomMap A₂) (demoAtomMap B₂) := by omega
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp hp; rw [ihA h₁, ihB h₂]

/-- Counterexample witnessing that instantiating simulation rules only for `A, B ∈ Γ ∪ Δ`
(`naiveSimulationBase`) falsifies simulation equivalence on `Γ = {(p₀ ∧ p₁) ∧ p₂}`,
`Δ = {p₀}`. -/
theorem not_mainlemma_naiveSimulationBase :
    let φ₀ : IntFormula ℕ := .var 0; let φ₁ : IntFormula ℕ := .var 1
    let φ₂ : IntFormula ℕ := .var 2
    let ψ := φ₀.and φ₁; let χ := ψ.and φ₂
    let Γ : Finset (IntFormula ℕ) := {χ}; let Δ : Finset (IntFormula ℕ) := {φ₀}
    ∃ (f : IntFormula ℕ → ℕ) (α : AtomicMapping (Γ ∪ Δ))
      (hS : {ψ} ⊆ subformulaClosure (Γ ∪ Δ)) (B : SequentBase ℕ),
      Function.Injective f ∧
      (∀ (x : IntFormula ℕ) (hx : x ∈ subformulaClosure (Γ ∪ Δ)), α.eval x hx = f x) ∧
      naiveSimulationBase (Γ ∪ Δ) f ∪ stBase ⊆ B ∧
      ¬ (Supports B ({ψ} ∪ atomSet ∅) ↔ AtomicDerives B ∅ (α.image {ψ} hS ∪ ∅)) := by
  intro φ₀ φ₁ φ₂ ψ χ Γ Δ
  have hvar : ∀ p : ℕ, .var p ∈ subformulaClosure (Γ ∪ Δ) → demoAtomMap (.var p) = p := by
    intro p hp
    rcases mem_subformulaClosure_iff.mp hp with ⟨φ, hφ, hs⟩
    have hs' := IntFormula.mem_subformulas_iff.mpr hs
    rcases (by simpa [Γ, Δ] using hφ : φ = χ ∨ φ = φ₀) with rfl | rfl
    · rcases (by simpa [χ, ψ, φ₀, φ₁, φ₂, or_assoc] using hs' : p = 0 ∨ p = 1 ∨ p = 2) with
        rfl | rfl | rfl <;> rfl
    · obtain rfl : p = 0 := by simpa [φ₀] using hs'
      rfl
  let α : AtomicMapping (Γ ∪ Δ) :=
    ⟨fun x ↦ demoAtomMap x.1, fun _ _ h ↦ Subtype.ext (demoAtomMap_injective h), hvar⟩
  have hS : {ψ} ⊆ subformulaClosure (Γ ∪ Δ) := Finset.singleton_subset_iff.mpr <|
    and_left_mem_subformulaClosure <|
      subset_subformulaClosure (Γ ∪ Δ) (Finset.mem_union_left _ (Finset.mem_singleton_self χ))
  let B : SequentBase ℕ := (naiveSimulationBase (Γ ∪ Δ) demoAtomMap ∪ stBase) ∪
    {AtomicSequentRule.atomicAxiom ∅ {demoAtomMap ψ}}
  refine ⟨demoAtomMap, α, hS, B, demoAtomMap_injective, fun _ _ ↦ rfl, Set.subset_union_left,
    fun hiff ↦ ?_⟩
  have hd0 : AtomicDerives B ∅ {0} := (supports_singleton_var_iff B 0).mp <| by
    have hs := hiff.mpr (by simpa [α, AtomicMapping.eval_def] using
      AtomicDerives.axiomWeaken (B := B) ∅ ∅ (Set.mem_union_right _ rfl))
    simp only [atomSet_empty, Finset.union_empty, ψ, supports_singleton_and] at hs; exact hs.1
  let v : ℕ → Bool := fun n ↦ (n == demoAtomMap ψ) || (n % 5 == 4)
  have hv0 : ∀ A ∈ Γ ∪ Δ, v (demoAtomMap A) = false := fun A hA ↦ by
    rcases (by simpa [Γ, Δ] using hA : A = χ ∨ A = φ₀) with rfl | rfl
    · simp only [v, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, demoAtomMap_injective.eq_iff]
      exact ⟨by simp [χ, ψ], by simp only [χ, demoAtomMap]; omega⟩
    · decide
  have hv_and : ∀ A ∈ Γ ∪ Δ, ∀ B' ∈ Γ ∪ Δ, v (demoAtomMap (A.and B')) = false := fun A _ B' hB' ↦ by
    have hne : B' ≠ φ₁ := by
      rcases (by simpa [Γ, Δ] using hB' : B' = χ ∨ B' = φ₀) with rfl | rfl <;> simp [χ, φ₀, φ₁]
    simp only [v, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, demoAtomMap_injective.eq_iff]
    exact ⟨fun h ↦ hne (IntFormula.and.inj h).2, by simp only [demoAtomMap]; omega⟩
  obtain ⟨q, hq, hvq⟩ := atomicDerives_bool_sound v (fun r hr hprem hconc ↦ by
    rcases hr with (hr_sim | hr_st) | hr_ax
    · rcases hr_sim with ⟨A, hA, B', hB', _, _, rfl⟩ | ⟨A, hA, B', _, Γ₁, Δ₁, _, _, rfl⟩ |
          ⟨A, _, B', _, _, _, _, _, rfl⟩ | ⟨A, hA, B', hB', Γ₁, Δ₁, rfl⟩ |
          ⟨A, hA, _, _, Γ₁, Δ₁, _, _, rfl⟩ | ⟨A, _, B', _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨Γ₁, Δ₁, rfl⟩
      · exact absurd (hconc (demoAtomMap (A.and B')) (by simp)) (by rw [hv_and A hA B' hB']; decide)
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert (demoAtomMap A) Δ₁⟩ (by simp)
          fun p hp ↦ hconc p (by simp [hp])
        exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd hv (by simp [h, hv0 A hA]))
          fun hq ↦ ⟨q, by simp [hq], hv⟩
      · have hv_or : v (demoAtomMap (A.or B')) = false := by
          simp only [v, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
            demoAtomMap_injective.eq_iff]
          exact ⟨by simp [ψ], by simp only [demoAtomMap]; omega⟩
        exact absurd (hconc (demoAtomMap (A.or B')) (by simp)) (by rw [hv_or]; decide)
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert (demoAtomMap A) (insert (demoAtomMap B') Δ₁)⟩
          (by simp) hconc
        rcases Finset.mem_insert.mp hq with rfl | hq; · exact absurd hv (by simp [hv0 A hA])
        exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd hv (by simp [h, hv0 B' hB']))
          fun hq ↦ ⟨q, by simp [hq], hv⟩
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert (demoAtomMap A) Δ₁⟩ (by simp)
          fun p hp ↦ hconc p (by simp [hp])
        exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd hv (by simp [h, hv0 A hA]))
          fun hq ↦ ⟨q, by simp [hq], hv⟩
      · exact ⟨demoAtomMap (A.imp B'), by simp, by
          simp only [v, Bool.or_eq_true, beq_iff_eq]; right; simp only [demoAtomMap]; omega⟩
      · exact absurd (hconc (demoAtomMap .bot) (by simp)) (by decide)
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, Δ₁⟩ (by simp) hconc; exact ⟨q, by simp [hq], hv⟩
    · exact stBase_bool_sound v hr_st hprem hconc
    · rw [Set.mem_singleton_iff.mp hr_ax]; exact ⟨demoAtomMap ψ, by simp, by simp [v]⟩)
    hd0 (by simp)
  exact absurd (Finset.mem_singleton.mp hq ▸ hvq : v 0 = true) (by decide)

end SimulationBases

section MainLemmaAndCompleteness
variable {At : Type u}

private lemma acut_one [DecidableEq At] {B : SequentBase At} (hst : stBase ⊆ B) {p q : At}
    {Ξ : Finset At} (hd : AtomicDerives B ∅ (insert p Ξ))
    (hL : AtomicDerives B (insert p ∅) {q}) : AtomicDerives B ∅ (insert q Ξ) := by
  have h := AtomicDerives.acut hst hd hL
  rwa [Finset.empty_union, Finset.union_comm, Finset.singleton_union] at h

private lemma simulation_iff_supports [DecidableEq At] {S₀ : Finset (IntFormula At)}
    (α : AtomicMapping S₀) :
    ∀ n : ℕ, ∀ {S : Finset (IntFormula At)} (hS : S ⊆ subformulaClosure S₀),
      setDegree S = n → ∀ (Θ_At : Finset At) {B : SequentBase At}, uST α ⊆ B →
      (Supports B (S ∪ atomSet Θ_At) ↔ AtomicDerives B ∅ (α.image S hS ∪ Θ_At)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hn Θ_At B hB; subst hn
    by_cases hdeg : setDegree S = 0
    · conv_lhs => rw [← α.atomSet_image_of_setDegree_eq_zero hS hdeg]
      rw [← atomSet_union, supports_atomSet_iff]
    · obtain ⟨φ, hφ, hpos⟩ := exists_pos_formulaDegree_of_setDegree_ne_zero hdeg
      let Ω := S.erase φ
      have h_er : formulaDegree φ + setDegree Ω = setDegree S := add_setDegree_erase hφ
      have hΩ : Ω ⊆ subformulaClosure S₀ := (Finset.erase_subset φ S).trans hS
      have hφ_cl : φ ∈ subformulaClosure S₀ := hS hφ
      have himg : α.image S hS = insert (α.eval φ hφ_cl) (α.image Ω hΩ) := by
        have hins : insert φ Ω ⊆ subformulaClosure S₀ := Finset.insert_erase hφ ▸ hS
        have hEq : α.image S hS = α.image (insert φ Ω) hins := by
          congr 1; exact (Finset.insert_erase hφ).symm
        rw [hEq, α.image_insert]
      rw [show S ∪ atomSet Θ_At = insert φ (Ω ∪ atomSet Θ_At) by
          rw [← Finset.insert_union, Finset.insert_erase hφ], himg, Finset.insert_union]
      let Ξ_At := α.image Ω hΩ ∪ Θ_At
      have hsim : simulationBase α ⊆ B := Set.subset_union_left.trans hB
      have hst : stBase ⊆ B := (stBase_subset_uST α).trans hB
      have hhs : hsBase ⊆ B := (hsBase_subset_uST α).trans hB
      cases φ with
      | var _ => simp at hpos
      | bot =>
        rw [supports_insert_bot, ih (setDegree Ω) (by simp at h_er; omega) hΩ rfl Θ_At hB]
        refine ⟨fun hd ↦ hd.weaken Finset.Subset.rfl (Finset.subset_insert _ _), fun hd ↦ ?_⟩
        have hr : simBotLRule (α.eval .bot hφ_cl) ∅ ∅ ∈ B := hsim <| mem_simulationBase_iff.mpr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hφ_cl, ∅, ∅, rfl⟩
        have hL := AtomicDerives.axiomWeaken (B := B) ∅ ∅
          (simBotLRule_def (α.eval .bot hφ_cl) ∅ ∅ ▸ hr)
        rw [Finset.empty_union, Finset.empty_union] at hL
        have hcut := AtomicDerives.acut hst hd hL
        rwa [Finset.empty_union, Finset.union_empty] at hcut
      | and A B' =>
        have hA := and_left_mem_subformulaClosure hφ_cl
        have hB' := and_right_mem_subformulaClosure hφ_cl
        rw [supports_insert_and, ← Finset.insert_union, ← Finset.insert_union,
          ih _ (by have := setDegree_insert_le A Ω; simp at h_er; omega)
            (Finset.insert_subset hA hΩ) rfl Θ_At hB,
          ih _ (by have := setDegree_insert_le B' Ω; simp at h_er; omega)
            (Finset.insert_subset hB' hΩ) rfl Θ_At hB]
        simp only [AtomicMapping.image_insert, Finset.insert_union]
        refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun hd ↦ ⟨?_, ?_⟩⟩
        · have hr := hsim (mem_simulationBase_iff.mpr
            (Or.inr (Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, Ξ_At, ∅, Ξ_At, rfl⟩)))
          rw [simAndRRule_def] at hr; have h := der_binary hr h₁ h₂
          rwa [Finset.empty_union, Finset.union_idempotent] at h
        · have hr := hsim (mem_simulationBase_iff.mpr
            (Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, {α.eval A hA}, rfl⟩))
          rw [simAndLRule_def] at hr; exact acut_one hst hd (der_unary hr
            (AtomicDerives.ainit hhs (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _)))
        · have hr := hsim (mem_simulationBase_iff.mpr
            (Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, {α.eval B' hB'}, rfl⟩))
          rw [simAndLRule_def] at hr; exact acut_one hst hd (der_unary hr
            (AtomicDerives.ainit hhs (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              (Finset.mem_singleton_self _)))
      | or A B' =>
        have hA := or_left_mem_subformulaClosure hφ_cl
        have hB' := or_right_mem_subformulaClosure hφ_cl
        rw [supports_insert_or, show insert A (insert B' (Ω ∪ atomSet Θ_At)) =
          insert A (insert B' Ω) ∪ atomSet Θ_At by simp [Finset.insert_union],
          ih _ (by have := setDegree_insert_le A (insert B' Ω); have := setDegree_insert_le B' Ω
                   simp at h_er; omega)
            (Finset.insert_subset hA (Finset.insert_subset hB' hΩ)) rfl Θ_At hB]
        simp only [AtomicMapping.image_insert, Finset.insert_union]
        refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
        · have hr := hsim <| mem_simulationBase_iff.mpr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, Ξ_At, rfl⟩
          rw [simOrRRule_def] at hr; exact der_unary hr hd
        · have hr := hsim <| mem_simulationBase_iff.mpr <| Or.inr <| Or.inr <| Or.inl
            ⟨A, B', hφ_cl, hA, hB', ∅, {α.eval A hA}, ∅, {α.eval B' hB'}, rfl⟩
          rw [simOrLRule_def] at hr
          have hL := der_binary hr
            (AtomicDerives.ainit hhs (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _))
            (AtomicDerives.ainit hhs (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _))
          rw [Finset.empty_union] at hL; have hcut := AtomicDerives.acut hst hd hL
          have hfin : Ξ_At ∪ ({α.eval A hA} ∪ {α.eval B' hB'}) =
              insert (α.eval A hA) (insert (α.eval B' hB') Ξ_At) := by ext; simp
          rwa [Finset.empty_union, hfin] at hcut
      | imp A B' =>
        have hA := imp_left_mem_subformulaClosure hφ_cl
        have hB' := imp_right_mem_subformulaClosure hφ_cl
        have hAs : {A} ⊆ subformulaClosure S₀ := Finset.singleton_subset_iff.mpr hA
        have hB'Ω : insert B' Ω ⊆ subformulaClosure S₀ := Finset.insert_subset hB' hΩ
        have hdA : setDegree ({A} : Finset (IntFormula At)) < setDegree S := by
          have := setDegree_insert_le A ∅; simp at h_er this; omega
        have hdB' : setDegree (insert B' Ω) < setDegree S := by
          have := setDegree_insert_le B' Ω; simp at h_er; omega
        rw [supports_insert_imp, entails_singleton_left]
        refine ⟨fun hent ↦ ?_, fun hd C hBC Υ_At hsuppA ↦ ?_⟩
        · have hpAB : AtomicDerives B {α.eval A hA} (insert (α.eval B' hB') Ξ_At) :=
            categorical_reduces_to_hypothetical hhs (Finset.singleton_nonempty _) fun C hBC hpA ↦ by
              have hC := hB.trans hBC
              have hsB' : Supports C (insert B' Ω ∪ atomSet Θ_At) := by
                simpa [Finset.insert_union] using hent hBC ∅
                  (by simpa using (ih _ hdA hAs rfl ∅ hC).mpr (by simpa using hpA))
              simpa [Ξ_At, Finset.insert_union] using (ih _ hdB' hB'Ω rfl Θ_At hC).mp hsB'
          have hr := hsim <| mem_simulationBase_iff.mpr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, Ξ_At, rfl⟩
          rw [simImpRRule_def] at hr
          exact der_unary hr (hpAB.weaken (by intro; simp) le_rfl)
        · have hC := hB.trans hBC; have hstC := (stBase_subset_uST α).trans hC
          have hhsC := (hsBase_subset_uST α).trans hC
          have hdA_C : AtomicDerives C ∅ (insert (α.eval A hA) Υ_At) := by
            have h0 := (ih _ hdA hAs rfl Υ_At hC).mp (by simpa using hsuppA)
            rwa [α.image_singleton, Finset.singleton_union] at h0
          have hr := (Set.subset_union_left.trans hC) <| mem_simulationBase_iff.mpr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨A, B', hφ_cl, hA, hB', {α.eval A hA}, ∅, ∅, {α.eval B' hB'}, rfl⟩
          rw [simImpLRule_def] at hr
          have hImpL := der_binary hr
            (AtomicDerives.ainit hhsC (Finset.mem_singleton_self _) (Finset.mem_insert_self _ _))
            (AtomicDerives.ainit hhsC (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _))
          rw [Finset.union_empty, Finset.empty_union] at hImpL
          have hcut₁ : AtomicDerives C (insert (α.eval A hA) ∅) (insert (α.eval B' hB') Ξ_At) :=
            (AtomicDerives.acut hstC (hd.mono_base hBC) hImpL).weaken
              (by intro x; simp) (by intro x; simp [Ξ_At])
          have hcut₂ := AtomicDerives.acut hstC hdA_C hcut₁
          have hfin : Υ_At ∪ insert (α.eval B' hB') Ξ_At =
              α.image (insert B' Ω) hB'Ω ∪ (Θ_At ∪ Υ_At) := by
            rw [α.image_insert]; dsimp [Ξ_At]; ext; simp only [Finset.mem_union, Finset.mem_insert]
            tauto
          rw [Finset.empty_union, hfin] at hcut₂
          have hsB' := (ih _ hdB' hB'Ω rfl (Θ_At ∪ Υ_At) hC).mpr hcut₂
          have hset : insert B' Ω ∪ atomSet (Θ_At ∪ Υ_At) =
              atomSet Υ_At ∪ insert B' (Ω ∪ atomSet Θ_At) := by
            rw [atomSet_union]; ext; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          exact hset ▸ hsB'

/-- Simulation equivalence: for any `S ⊆ subformulaClosure (Γ ∪ Δ)`, atomic context `Θ_At`,
and base `B ⊇ uST α`, `Supports B (S ∪ atomSet Θ_At)` iff
`AtomicDerives B ∅ (α.image S hS ∪ Θ_At)`. -/
theorem mainlemma [DecidableEq At] {Γ Δ : Finset (IntFormula At)}
    (α : AtomicMapping (Γ ∪ Δ)) (Θ_At : Finset At) {S : Finset (IntFormula At)}
    (hS : S ⊆ subformulaClosure (Γ ∪ Δ)) {B : SequentBase At} (hB : uST α ⊆ B) :
    Supports B (S ∪ atomSet Θ_At) ↔ AtomicDerives B ∅ (α.image S hS ∪ Θ_At) :=
  simulation_iff_supports α (setDegree S) hS rfl Θ_At hB

private lemma u_left {β : Type*} [DecidableEq β] (a b c : Finset β) :
    (a ∪ b) ∪ (a ∪ c) = a ∪ (b ∪ c) := by ext; simp; tauto
private lemma u_right {β : Type*} [DecidableEq β] (a b c : Finset β) :
    (b ∪ a) ∪ (c ∪ a) = (b ∪ c) ∪ a := by ext; simp

private lemma uST_axiom [DecidableEq At] {S₀ : Finset (IntFormula At)} (α : AtomicMapping S₀)
    {r : AtomicSequentRule At} (hr : r ∈ uST α) (h0 : r.premises = []) {Γ₀ Δ₀ : Finset At}
    (hΓ : r.conclusion.antecedent ⊆ Γ₀) (hΔ : r.conclusion.succedent ⊆ Δ₀) :
    IntFormula.CLpCutProves (Γ₀.image α.invFormula) (Δ₀.image α.invFormula) := by
  rcases mem_uST_iff.mp hr with hr_sim | hr_st
  · rcases mem_simulationBase_iff.mp hr_sim with
      ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨hb, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    pick_goal 7
    · exact IntFormula.clpCutProves_iff.mpr ⟨(IntFormula.CLpCutDeriv.botL _ _).weaken
        (Finset.insert_subset (Finset.mem_image.mpr
          ⟨α.eval .bot hb, hΓ (by simp), α.invFormula_eval hb⟩) le_rfl) le_rfl⟩
    all_goals simp at h0
  · rcases mem_stBase_iff.mp hr_st with ⟨p, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
    · exact IntFormula.clpCutProves_iff.mpr
        ⟨(IntFormula.CLpCutDeriv.init _ _ (α.invFormula p)).weaken
          (Finset.insert_subset (Finset.mem_image_of_mem _ (hΓ (by simp))) le_rfl)
          (Finset.insert_subset (Finset.mem_image_of_mem _ (hΔ (by simp))) le_rfl)⟩
    · simp at h0

private lemma clp_andL {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ insert A (insert B Γ₁)) (Δ₁ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ insert (A.and B) Γ₁) (Δ₁ ∪ Δ₀) := by
  rw [Finset.union_insert, Finset.union_insert] at h
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  rw [Finset.union_insert]; exact IntFormula.clpCutProves_iff.mpr ⟨.andL A B d⟩

private lemma clp_andR {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Γ₂ Δ₂ Δ₀ : Finset (IntFormula β)}
    (h₁ : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert A Δ₁ ∪ Δ₀))
    (h₂ : IntFormula.CLpCutProves (Γ₀ ∪ Γ₂) (insert B Δ₂ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ (Γ₁ ∪ Γ₂)) (insert (A.and B) (Δ₁ ∪ Δ₂) ∪ Δ₀) := by
  rw [Finset.insert_union] at h₁ h₂
  obtain ⟨d₁⟩ := IntFormula.clpCutProves_iff.mp h₁
  obtain ⟨d₂⟩ := IntFormula.clpCutProves_iff.mp h₂
  have d := IntFormula.CLpCutDeriv.andR A B d₁ d₂
  rw [u_left, u_right, ← Finset.insert_union] at d
  exact IntFormula.clpCutProves_iff.mpr ⟨d⟩

private lemma clp_orL {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Γ₂ Δ₂ Δ₀ : Finset (IntFormula β)}
    (h₁ : IntFormula.CLpCutProves (Γ₀ ∪ insert A Γ₁) (Δ₁ ∪ Δ₀))
    (h₂ : IntFormula.CLpCutProves (Γ₀ ∪ insert B Γ₂) (Δ₂ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ insert (A.or B) (Γ₁ ∪ Γ₂)) ((Δ₁ ∪ Δ₂) ∪ Δ₀) := by
  rw [Finset.union_insert] at h₁ h₂
  obtain ⟨d₁⟩ := IntFormula.clpCutProves_iff.mp h₁
  obtain ⟨d₂⟩ := IntFormula.clpCutProves_iff.mp h₂
  have d := IntFormula.CLpCutDeriv.orL A B d₁ d₂
  rw [u_left, ← Finset.union_insert, u_right] at d
  exact IntFormula.clpCutProves_iff.mpr ⟨d⟩

private lemma clp_orR {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert A (insert B Δ₁) ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert (A.or B) Δ₁ ∪ Δ₀) := by
  rw [Finset.insert_union, Finset.insert_union] at h
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  rw [Finset.insert_union]; exact IntFormula.clpCutProves_iff.mpr ⟨.orR A B d⟩

private lemma clp_impL {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Γ₂ Δ₂ Δ₀ : Finset (IntFormula β)}
    (h₁ : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert A Δ₁ ∪ Δ₀))
    (h₂ : IntFormula.CLpCutProves (Γ₀ ∪ insert B Γ₂) (Δ₂ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ insert (A.imp B) (Γ₁ ∪ Γ₂)) ((Δ₁ ∪ Δ₂) ∪ Δ₀) := by
  rw [Finset.insert_union] at h₁; rw [Finset.union_insert] at h₂
  obtain ⟨d₁⟩ := IntFormula.clpCutProves_iff.mp h₁
  obtain ⟨d₂⟩ := IntFormula.clpCutProves_iff.mp h₂
  have d := IntFormula.CLpCutDeriv.impL A B d₁ d₂
  rw [u_left, ← Finset.union_insert, u_right] at d
  exact IntFormula.clpCutProves_iff.mpr ⟨d⟩

private lemma clp_impR {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ insert A Γ₁) (insert B Δ₁ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert (A.imp B) Δ₁ ∪ Δ₀) := by
  rw [Finset.union_insert, Finset.insert_union] at h
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  rw [Finset.insert_union]; exact IntFormula.clpCutProves_iff.mpr ⟨.impR A B d⟩

private lemma clp_botR {β : Type*} [DecidableEq β] {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (Δ₁ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert .bot Δ₁ ∪ Δ₀) := by
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  rw [Finset.insert_union]; exact IntFormula.clpCutProves_iff.mpr ⟨d.botR⟩

private lemma clp_cut {β : Type*} [DecidableEq β] {C : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Γ₂ Δ₂ Δ₀ : Finset (IntFormula β)}
    (h₁ : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert C Δ₁ ∪ Δ₀))
    (h₂ : IntFormula.CLpCutProves (Γ₀ ∪ insert C Γ₂) (Δ₂ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ (Γ₁ ∪ Γ₂)) ((Δ₁ ∪ Δ₂) ∪ Δ₀) := by
  rw [Finset.insert_union] at h₁; rw [Finset.union_insert] at h₂
  obtain ⟨d₁⟩ := IntFormula.clpCutProves_iff.mp h₁
  obtain ⟨d₂⟩ := IntFormula.clpCutProves_iff.mp h₂
  have d := IntFormula.CLpCutDeriv.cut C d₁ d₂
  rw [u_left, u_right] at d
  exact IntFormula.clpCutProves_iff.mpr ⟨d⟩

/-- Translates atomic derivability in `uST α` into `CLp + Cut` provability under `α.invFormula`. -/
theorem uSTDerives_to_clpCutProves [DecidableEq At] {S₀ : Finset (IntFormula At)}
    (α : AtomicMapping S₀) {Ξ_At Υ_At : Finset At} (hd : AtomicDerives (uST α) Ξ_At Υ_At) :
    IntFormula.CLpCutProves (Ξ_At.image α.invFormula) (Υ_At.image α.invFormula) := by
  let f := α.invFormula
  replace hd := atomicDerives_iff.mp hd; rcases hd with ⟨d⟩
  induction d with
  | axiomWeaken Θ_At Ω_At hr =>
    exact uST_axiom α hr (by simp) (by simp) (by simp)
  | mix r Θ Ω hr _ ih =>
    let Γ₀ := (Finset.univ.biUnion Θ).image f
    let Δ₀ := (Finset.univ.biUnion Ω).image f
    have hp : ∀ i : Fin r.premises.length, IntFormula.CLpCutProves
        (Γ₀ ∪ (r.premises.get i).antecedent.image f)
        ((r.premises.get i).succedent.image f ∪ Δ₀) := fun i ↦ by
      have hi := ih i; rw [Finset.image_union, Finset.image_union] at hi
      exact hi.weaken (Finset.union_subset_union_left (Finset.image_subset_image
          (Finset.subset_biUnion_of_mem Θ (Finset.mem_univ i))))
        (Finset.union_subset_union_right (Finset.image_subset_image
          (Finset.subset_biUnion_of_mem Ω (Finset.mem_univ i))))
    rcases mem_uST_iff.mp hr with hr_sim | hr_st
    · rw [Finset.image_union, Finset.image_union]
      rcases mem_simulationBase_iff.mp hr_sim with
        ⟨A, B, h, hA, hB, Γ₁, Δ₁, rfl⟩ | ⟨A, B, h, hA, hB, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩ |
        ⟨A, B, h, hA, hB, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩ | ⟨A, B, h, hA, hB, Γ₁, Δ₁, rfl⟩ |
        ⟨A, B, h, hA, hB, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩ | ⟨A, B, h, hA, hB, Γ₁, Δ₁, rfl⟩ |
        ⟨h, Γ₁, Δ₁, rfl⟩ | ⟨h, Γ₁, Δ₁, rfl⟩
      · have h0 := hp ⟨0, by simp⟩
        simp only [simAndLRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          Finset.image_insert, f, α.invFormula_eval] at h0
        simp only [simAndLRule_conclusion, Finset.image_insert, α.invFormula_eval]
        exact clp_andL h0
      · have h1 := hp ⟨0, by simp⟩; have h2 := hp ⟨1, by simp⟩
        simp only [simAndRRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, Finset.image_insert, f, α.invFormula_eval] at h1 h2
        simp only [simAndRRule_conclusion, Finset.image_insert, Finset.image_union,
          α.invFormula_eval]
        exact clp_andR h1 h2
      · have h1 := hp ⟨0, by simp⟩; have h2 := hp ⟨1, by simp⟩
        simp only [simOrLRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, Finset.image_insert, f, α.invFormula_eval] at h1 h2
        simp only [simOrLRule_conclusion, Finset.image_insert, Finset.image_union,
          α.invFormula_eval]
        exact clp_orL h1 h2
      · have h0 := hp ⟨0, by simp⟩
        simp only [simOrRRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          Finset.image_insert, f, α.invFormula_eval] at h0
        simp only [simOrRRule_conclusion, Finset.image_insert, α.invFormula_eval]
        exact clp_orR h0
      · have h1 := hp ⟨0, by simp⟩; have h2 := hp ⟨1, by simp⟩
        simp only [simImpLRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, Finset.image_insert, f, α.invFormula_eval] at h1 h2
        simp only [simImpLRule_conclusion, Finset.image_insert, Finset.image_union,
          α.invFormula_eval]
        exact clp_impL h1 h2
      · have h0 := hp ⟨0, by simp⟩
        simp only [simImpRRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          Finset.image_insert, f, α.invFormula_eval] at h0
        simp only [simImpRRule_conclusion, Finset.image_insert, α.invFormula_eval]
        exact clp_impR h0
      · rw [← Finset.image_union, ← Finset.image_union]
        exact uST_axiom α hr (by simp) Finset.subset_union_right Finset.subset_union_left
      · have h0 := hp ⟨0, by simp⟩
        simp only [simBotRRule_premises, List.get_eq_getElem, List.getElem_cons_zero] at h0
        simp only [simBotRRule_conclusion, Finset.image_insert, α.invFormula_eval]
        exact clp_botR h0
    · rcases mem_stBase_iff.mp hr_st with ⟨p, Γ₁, Δ₁, rfl⟩ | ⟨p, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩
      · exact uST_axiom α hr (by simp) Finset.subset_union_right Finset.subset_union_left
      · rw [Finset.image_union, Finset.image_union]
        have h1 := hp ⟨0, by simp⟩; have h2 := hp ⟨1, by simp⟩
        simp only [acutRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, Finset.image_insert] at h1 h2
        simp only [acutRule_conclusion, Finset.image_union]
        exact clp_cut h1 h2

/-- Translates an `AtomicDeduction` in `uST α` into an `IntFormula.CLpCutDeriv` via
`α.invFormula`. -/
noncomputable def uSTDeduction_to_clpCutDeriv [DecidableEq At] {S₀ : Finset (IntFormula At)}
    (α : AtomicMapping S₀) {Ξ_At Υ_At : Finset At} (d : AtomicDeduction (uST α) Ξ_At Υ_At) :
    IntFormula.CLpCutDeriv (Ξ_At.image α.invFormula) (Υ_At.image α.invFormula) :=
  (IntFormula.clpCutProves_iff.mp (uSTDerives_to_clpCutProves α (atomicDerives_iff.mpr ⟨d⟩))).some

/-- Classical completeness: every structurally valid sequent `Valid Γ Δ` over an infinite atom type
`At` is cut-free provable in `IntFormula.CLpProves`. -/
theorem completeness [Infinite At] {Γ Δ : Finset (IntFormula At)} (h : Valid Γ Δ) :
    IntFormula.CLpProves Γ Δ := by
  classical
  obtain ⟨α⟩ := AtomicMapping.nonempty (Γ ∪ Δ)
  have hΓ : Γ ⊆ subformulaClosure (Γ ∪ Δ) :=
    Finset.subset_union_left.trans (subset_subformulaClosure (Γ ∪ Δ))
  have hΔ : Δ ⊆ subformulaClosure (Γ ∪ Δ) :=
    Finset.subset_union_right.trans (subset_subformulaClosure (Γ ∪ Δ))
  let B : SequentBase At :=
    uST α ∪ {r | ∃ p ∈ α.image Γ hΓ, r = AtomicSequentRule.atomicAxiom ∅ {p}}
  have huST_B : uST α ⊆ B := Set.subset_union_left
  have hent := (entails_iff.mp (valid_iff.mp h (stBase_subset_uST α))) huST_B (fun _ ↦ ∅)
    fun A hA ↦ by
      have hAs : {A} ⊆ subformulaClosure (Γ ∪ Δ) := Finset.singleton_subset_iff.mpr (hΓ hA)
      have hp : α.eval A (hΓ hA) ∈ α.image Γ hΓ := (α.mem_image_iff hΓ).mpr ⟨A, hA, rfl⟩
      have hdA : AtomicDerives B ∅ (α.image {A} hAs ∪ ∅) := by
        simpa using AtomicDerives.axiomWeaken (B := B) ∅ ∅ (Set.mem_union_right _ ⟨_, hp, rfl⟩)
      simpa using (mainlemma α ∅ hAs huST_B).mpr hdA
  have hsuppΔ : Supports B (Δ ∪ atomSet ∅) := by
    have hbi : (Γ.biUnion fun _ : IntFormula At ↦ (∅ : Finset At)) = ∅ := by ext; simp
    rwa [hbi, atomSet_empty, Finset.empty_union, ← Finset.union_empty Δ, ← atomSet_empty] at hent
  have hd_B : AtomicDerives B ∅ (α.image Δ hΔ) := by
    simpa using (mainlemma α ∅ hΔ huST_B).mp hsuppΔ
  obtain ⟨d⟩ := atomicDerives_iff.mp (discharge_singleton_axioms (hsBase_subset_uST α) hd_B)
  have d_cut : IntFormula.CLpCutDeriv Γ Δ := by
    simpa [α.image_invFormula_image hΓ, α.image_invFormula_image hΔ] using
      uSTDeduction_to_clpCutDeriv α d
  exact IntFormula.clpCutProves_iff_clpProves.mp (IntFormula.clpCutProves_iff.mpr ⟨d_cut⟩)

end MainLemmaAndCompleteness

end Papers.arxiv_2505_18589
