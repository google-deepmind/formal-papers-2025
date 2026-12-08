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
public import Papers.arxiv_2505_18589.Semantics
public import Papers.arxiv_2505_18589.Completeness

import Mathlib.Data.Nat.Pairing

/-!
# Sequent-Based Base-Extension Semantics: Quasi-Simulation Bases and Cut-Free Completeness

Cut-free completeness of `IntFormula.CLpProves` with respect to cut-free validity `CutFreeValid`
(`arXiv:2505.18589v2`, Section 5): failure of the structural simulation lemma over cut-free
simulation bases `uHS`, quasi-simulation bases `quasiBase` and `qBase`, cut-free simulation
equivalence `mainlemmacutfree`, rule-replacement translation into `IntFormula.CLpCutDeriv`,
cut-free completeness `cutFree_completeness`, and adequacy equivalences between `CLpProves`,
`Valid`, and `CutFreeValid`.

## Main declarations

- `failure_mainlemma_uHS_for`, `failure_mainlemma_uHS`: counterexample showing `mainlemma` fails
  over extensions of `uHS`.
- `qAnd1Rule`, `qAnd2Rule`, `qOrRule`, `qImpRule`, `qBotRule`, `quasiBase`, `qBase`,
  `mem_quasiBase_iff`, `mem_qBase_iff`, `hsBase_subset_qBase`.
- `naiveQuasiBase`, `not_mainlemmacutfree_naiveQuasiBase`: necessity of instantiating
  quasi-simulation rules over `subformulaClosure S₀`.
- `mainlemmacutfree`: cut-free simulation equivalence over extensions of `qBase α`.
- `qBaseDerives_to_clpCutProves`, `qBaseDeduction_to_clpCutDeriv`, `cutFree_completeness`.
- `clpProves_iff_valid`, `clpProves_iff_cutFreeValid`, `valid_iff_cutFreeValid`.

## Source correspondence

- `Sequent-PtS.tex` (`\label{failuremainlemma}`, lines 766–774):
  `failure_mainlemma_uHS_for`, `failure_mainlemma_uHS`.
- `Sequent-PtS.tex` (`\label{fig:quasi}`, lines 792–817):
  `qAnd1Rule`, `qAnd2Rule`, `qOrRule`, `qImpRule`, `qBotRule`, `quasiBase`, `qBase`.
- `Sequent-PtS.tex` (`\label{mainlemmacutfree}`, lines 819–823)
  and `appendix-proofs.tex` (lines 379–463): `mainlemmacutfree`.
- `Sequent-PtS.tex` (`\label{thm:cutfreecompleteness}`, lines
  825–954): `qBaseDerives_to_clpCutProves`, `qBaseDeduction_to_clpCutDeriv`,
  `cutFree_completeness`, `clpProves_iff_valid`, `clpProves_iff_cutFreeValid`,
  `valid_iff_cutFreeValid`.

## Formalization Notes

1. `Sequent-PtS.tex` (lines 815–817) must instantiate quasi-simulation rules over compound
   formulas in `subformulaClosure S₀` rather than `A, B ∈ S₀`
   (`not_mainlemmacutfree_naiveQuasiBase`).
-/

public section

namespace Papers.arxiv_2505_18589

universe u

section FailureOfCutFreeSimulation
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
    rcases i with _ | _ | i
    exacts [by simpa using hp₁, by simpa using hp₂, by simp at hi; omega])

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

private lemma hsBase_bool_sound (v : At → Bool) {r : AtomicSequentRule At} (hr : r ∈ hsBase)
    (hconc : ∀ p ∈ r.conclusion.antecedent, v p = true) :
    ∃ q ∈ r.conclusion.succedent, v q = true := by
  classical
  rcases mem_hsBase_iff.mp hr with ⟨p, _, _, rfl⟩
  exact ⟨p, by simp, hconc p (by simp)⟩

private lemma atomicDerives_nonempty_or_mem {B : SequentBase At} {p₀ : At}
    (hB : ∀ r ∈ B, r.conclusion.antecedent.Nonempty ∨ p₀ ∈ r.conclusion.succedent)
    {Ξ_At Υ_At : Finset At} (hd : AtomicDerives B Ξ_At Υ_At) :
    Ξ_At.Nonempty ∨ p₀ ∈ Υ_At := by
  classical
  obtain ⟨d⟩ := atomicDerives_iff.mp hd
  cases d with
  | axiomWeaken _ _ hr =>
    have h := hB _ hr
    simp only [AtomicSequentRule.atomicAxiom_conclusion] at h
    exact h.elim (fun ⟨x, hx⟩ ↦ Or.inl ⟨x, Finset.mem_union_right _ hx⟩)
      fun hp ↦ Or.inr (Finset.mem_union_left _ hp)
  | mix _ _ _ hr _ =>
    exact (hB _ hr).elim (fun ⟨x, hx⟩ ↦ Or.inl ⟨x, Finset.mem_union_right _ hx⟩)
      fun hp ↦ Or.inr (Finset.mem_union_left _ hp)

/-- For every atomic mapping `α` on `{(var 0).and (var 1), var 0}`, extending `uHS α` with the
singleton axiom `∅ ⇒ {α(var 0 ∧ var 1)}` yields a base `B` deriving `∅ ⇒ α({var 0 ∧ var 1})`
while failing to support `var 0 ∧ var 1`. -/
theorem failure_mainlemma_uHS_for :
    let φ₀ : IntFormula ℕ := .var 0
    let φ₁ : IntFormula ℕ := .var 1
    let ψ := φ₀.and φ₁
    let Γ : Finset (IntFormula ℕ) := {ψ}
    let Δ : Finset (IntFormula ℕ) := {φ₀}
    ∀ (α : AtomicMapping (Γ ∪ Δ)) (hS : {ψ} ⊆ subformulaClosure (Γ ∪ Δ)),
      ∃ B : SequentBase ℕ, uHS α ⊆ B ∧
        AtomicDerives B ∅ (α.image {ψ} hS ∪ ∅) ∧
        ¬ Supports B ({ψ} ∪ atomSet ∅) ∧
        ¬ (Supports B ({ψ} ∪ atomSet ∅) ↔ AtomicDerives B ∅ (α.image {ψ} hS ∪ ∅)) := by
  intro φ₀ φ₁ ψ Γ Δ α hS
  have hψ : ψ ∈ subformulaClosure (Γ ∪ Δ) := hS (Finset.mem_singleton_self ψ)
  have h0 : φ₀ ∈ subformulaClosure (Γ ∪ Δ) :=
    subset_subformulaClosure (Γ ∪ Δ) (Finset.mem_union_right _ (Finset.mem_singleton_self φ₀))
  let pψ := α.eval ψ hψ
  let B : SequentBase ℕ := uHS α ∪ {AtomicSequentRule.atomicAxiom ∅ {pψ}}
  have huHS : uHS α ⊆ B := Set.subset_union_left
  have hd_ax : AtomicDerives B ∅ (α.image {ψ} hS ∪ ∅) := by
    simpa [pψ] using AtomicDerives.axiomWeaken (B := B) ∅ ∅ (Set.mem_union_right _ rfl)
  have hB_inv : ∀ r ∈ B, r.conclusion.antecedent.Nonempty ∨ pψ ∈ r.conclusion.succedent := by
    intro r hr
    rcases hr with hr_uHS | hr_ax
    · rcases mem_uHS_iff.mp hr_uHS with hr_sim | hr_hs
      · have hsub_and : ∀ {A B' : IntFormula ℕ},
            A.and B' ∈ subformulaClosure (Γ ∪ Δ) → A.and B' = ψ := by
          intro A B' hmem
          rcases mem_subformulaClosure_iff.mp hmem with ⟨φ, hφ, hs⟩
          have hs' := IntFormula.mem_subformulas_iff.mpr hs
          rcases (by simpa [Γ, Δ] using hφ : φ = ψ ∨ φ = φ₀) with rfl | rfl
          · simpa [ψ, φ₀, φ₁] using hs'
          · simp [φ₀] at hs'
        have hno_or : ∀ {A B' : IntFormula ℕ}, A.or B' ∉ subformulaClosure (Γ ∪ Δ) := by
          intro A B' hmem
          rcases mem_subformulaClosure_iff.mp hmem with ⟨φ, hφ, hs⟩
          have hs' := IntFormula.mem_subformulas_iff.mpr hs
          rcases (by simpa [Γ, Δ] using hφ : φ = ψ ∨ φ = φ₀) with rfl | rfl <;>
            simp [ψ, φ₀, φ₁] at hs'
        have hno_imp : ∀ {A B' : IntFormula ℕ}, A.imp B' ∉ subformulaClosure (Γ ∪ Δ) := by
          intro A B' hmem
          rcases mem_subformulaClosure_iff.mp hmem with ⟨φ, hφ, hs⟩
          have hs' := IntFormula.mem_subformulas_iff.mpr hs
          rcases (by simpa [Γ, Δ] using hφ : φ = ψ ∨ φ = φ₀) with rfl | rfl <;>
            simp [ψ, φ₀, φ₁] at hs'
        have hno_bot : IntFormula.bot ∉ subformulaClosure (Γ ∪ Δ) := by
          intro hmem
          rcases mem_subformulaClosure_iff.mp hmem with ⟨φ, hφ, hs⟩
          have hs' := IntFormula.mem_subformulas_iff.mpr hs
          rcases (by simpa [Γ, Δ] using hφ : φ = ψ ∨ φ = φ₀) with rfl | rfl <;>
            simp [ψ, φ₀, φ₁] at hs'
        rcases mem_simulationBase_iff.mp hr_sim with
          ⟨A, B', h, _, _, _, _, rfl⟩ | ⟨A, B', h, _, _, _, _, _, _, rfl⟩ |
          ⟨A, B', h, _, _, _, _, _, _, rfl⟩ | ⟨A, B', h, _, _, _, _, rfl⟩ |
          ⟨A, B', h, _, _, _, _, _, _, rfl⟩ | ⟨A, B', h, _, _, _, _, rfl⟩ |
          ⟨h, _, _, rfl⟩ | ⟨h, _, _, rfl⟩
        · simp only [simAndLRule_conclusion]; exact Or.inl ⟨_, Finset.mem_insert_self _ _⟩
        · have hpeq : α.eval (A.and B') h = pψ := (α.eval_injective h hψ).mpr (hsub_and h)
          simp only [simAndRRule_conclusion]; exact Or.inr (by simp [hpeq])
        · simp only [simOrLRule_conclusion]; exact Or.inl ⟨_, Finset.mem_insert_self _ _⟩
        · exact absurd h hno_or
        · simp only [simImpLRule_conclusion]; exact Or.inl ⟨_, Finset.mem_insert_self _ _⟩
        · exact absurd h hno_imp
        · simp only [simBotLRule_conclusion]; exact Or.inl ⟨_, Finset.mem_insert_self _ _⟩
        · exact absurd h hno_bot
      · rcases mem_hsBase_iff.mp hr_hs with ⟨p, _, _, rfl⟩
        exact Or.inl ⟨p, by simp⟩
    · rw [Set.mem_singleton_iff.mp hr_ax]
      exact Or.inr (by simp)
  have hnsupp : ¬ Supports B ({ψ} ∪ atomSet ∅) := fun hsupp ↦ by
    simp only [atomSet_empty, Finset.union_empty, ψ, supports_singleton_and] at hsupp
    have hd0 : AtomicDerives B ∅ {0} := (supports_singleton_var_iff B 0).mp hsupp.1
    rcases atomicDerives_nonempty_or_mem hB_inv hd0 with ⟨x, hx⟩ | hp0
    · exact Finset.notMem_empty x hx
    · have hp_eq : α.eval ψ hψ = α.eval φ₀ h0 := by
        have h0' : α.eval φ₀ h0 = 0 := α.eval_var 0 h0
        simpa [pψ, h0'] using Finset.mem_singleton.mp hp0
      have hform := (α.eval_injective hψ h0).mp hp_eq
      simp [ψ, φ₀] at hform
  exact ⟨B, huHS, hd_ax, hnsupp, fun hiff ↦ hnsupp (hiff.mpr hd_ax)⟩

/-- Counterexample showing that `mainlemma` fails over extensions of `uHS`: there exist an
atomic mapping `α` on `{(var 0).and (var 1), var 0}` and an extension `B ⊇ uHS α` deriving
`∅ ⇒ α({var 0 ∧ var 1})` without supporting `var 0 ∧ var 1`. -/
theorem failure_mainlemma_uHS :
    let φ₀ : IntFormula ℕ := .var 0
    let φ₁ : IntFormula ℕ := .var 1
    let ψ := φ₀.and φ₁
    let Γ : Finset (IntFormula ℕ) := {ψ}
    let Δ : Finset (IntFormula ℕ) := {φ₀}
    ∃ (α : AtomicMapping (Γ ∪ Δ)) (hS : {ψ} ⊆ subformulaClosure (Γ ∪ Δ)) (B : SequentBase ℕ),
      uHS α ⊆ B ∧ AtomicDerives B ∅ (α.image {ψ} hS ∪ ∅) ∧ ¬ Supports B ({ψ} ∪ atomSet ∅) ∧
      ¬ (Supports B ({ψ} ∪ atomSet ∅) ↔ AtomicDerives B ∅ (α.image {ψ} hS ∪ ∅)) := by
  intro φ₀ φ₁ ψ Γ Δ
  obtain ⟨α⟩ := AtomicMapping.nonempty (Γ ∪ Δ)
  have hS : {ψ} ⊆ subformulaClosure (Γ ∪ Δ) := Finset.singleton_subset_iff.mpr <|
    subset_subformulaClosure (Γ ∪ Δ) (Finset.mem_union_left _ (Finset.mem_singleton_self ψ))
  obtain ⟨B, hB⟩ := failure_mainlemma_uHS_for α hS
  exact ⟨α, hS, B, hB⟩

end FailureOfCutFreeSimulation

section QuasiSimulationBases
variable {At : Type u} [DecidableEq At] {S₀ : Finset (IntFormula At)}

section UnaryQuasiRules
variable (p a b : At) (Γ Δ : Finset At)

/-- Quasi-simulation left-projection conjunction rule `Q∧₁`. -/
def qAnd1Rule : AtomicSequentRule At := ⟨[⟨Γ, insert p Δ⟩], ⟨Γ, insert a Δ⟩⟩
lemma qAnd1Rule_def : qAnd1Rule p a Γ Δ = ⟨[⟨Γ, insert p Δ⟩], ⟨Γ, insert a Δ⟩⟩ := by rfl
@[simp] theorem qAnd1Rule_premises : (qAnd1Rule p a Γ Δ).premises = [⟨Γ, insert p Δ⟩] := by rfl
@[simp] theorem qAnd1Rule_conclusion : (qAnd1Rule p a Γ Δ).conclusion = ⟨Γ, insert a Δ⟩ := by rfl

/-- Quasi-simulation right-projection conjunction rule `Q∧₂`. -/
def qAnd2Rule : AtomicSequentRule At := ⟨[⟨Γ, insert p Δ⟩], ⟨Γ, insert b Δ⟩⟩
lemma qAnd2Rule_def : qAnd2Rule p b Γ Δ = ⟨[⟨Γ, insert p Δ⟩], ⟨Γ, insert b Δ⟩⟩ := by rfl
@[simp] theorem qAnd2Rule_premises : (qAnd2Rule p b Γ Δ).premises = [⟨Γ, insert p Δ⟩] := by rfl
@[simp] theorem qAnd2Rule_conclusion : (qAnd2Rule p b Γ Δ).conclusion = ⟨Γ, insert b Δ⟩ := by rfl

/-- Quasi-simulation disjunction inversion rule `Q∨`. -/
def qOrRule : AtomicSequentRule At := ⟨[⟨Γ, insert p Δ⟩], ⟨Γ, insert a (insert b Δ)⟩⟩
lemma qOrRule_def :
    qOrRule p a b Γ Δ = ⟨[⟨Γ, insert p Δ⟩], ⟨Γ, insert a (insert b Δ)⟩⟩ := by rfl
@[simp] theorem qOrRule_premises : (qOrRule p a b Γ Δ).premises = [⟨Γ, insert p Δ⟩] := by rfl
@[simp] theorem qOrRule_conclusion :
    (qOrRule p a b Γ Δ).conclusion = ⟨Γ, insert a (insert b Δ)⟩ := by rfl

/-- Quasi-simulation falsum elimination rule `Q⊥`. -/
def qBotRule : AtomicSequentRule At := ⟨[⟨Γ, insert p Δ⟩], ⟨Γ, Δ⟩⟩
lemma qBotRule_def : qBotRule p Γ Δ = ⟨[⟨Γ, insert p Δ⟩], ⟨Γ, Δ⟩⟩ := by rfl
@[simp] theorem qBotRule_premises : (qBotRule p Γ Δ).premises = [⟨Γ, insert p Δ⟩] := by rfl
@[simp] theorem qBotRule_conclusion : (qBotRule p Γ Δ).conclusion = ⟨Γ, Δ⟩ := by rfl

end UnaryQuasiRules

section BinaryQuasiRules
variable (p a b : At) (Γ Δ Γ' Δ' : Finset At)

/-- Quasi-simulation implication modus ponens rule `Q→`. -/
def qImpRule : AtomicSequentRule At :=
  ⟨[⟨Γ, insert p Δ⟩, ⟨Γ', insert a Δ'⟩], ⟨Γ ∪ Γ', insert b (Δ ∪ Δ')⟩⟩
lemma qImpRule_def : qImpRule p a b Γ Δ Γ' Δ' =
    ⟨[⟨Γ, insert p Δ⟩, ⟨Γ', insert a Δ'⟩], ⟨Γ ∪ Γ', insert b (Δ ∪ Δ')⟩⟩ := by rfl
@[simp] theorem qImpRule_premises :
    (qImpRule p a b Γ Δ Γ' Δ').premises = [⟨Γ, insert p Δ⟩, ⟨Γ', insert a Δ'⟩] := by rfl
@[simp] theorem qImpRule_conclusion :
    (qImpRule p a b Γ Δ Γ' Δ').conclusion = ⟨Γ ∪ Γ', insert b (Δ ∪ Δ')⟩ := by rfl

end BinaryQuasiRules

/-- Quasi-simulation rules over `subformulaClosure S₀` for an atomic mapping `α`. -/
def quasiBase (α : AtomicMapping S₀) : SequentBase At :=
  {r | (∃ A B : IntFormula At, ∃ h hA Γ Δ,
      r = qAnd1Rule (α.eval (A.and B) h) (α.eval A hA) Γ Δ) ∨
    (∃ A B : IntFormula At, ∃ h hB Γ Δ,
      r = qAnd2Rule (α.eval (A.and B) h) (α.eval B hB) Γ Δ) ∨
    (∃ A B : IntFormula At, ∃ h hA hB Γ Δ Γ' Δ',
      r = simAndRRule (α.eval (A.and B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
    (∃ A B : IntFormula At, ∃ h hA hB Γ Δ,
      r = qOrRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
    (∃ A B : IntFormula At, ∃ h hA hB Γ Δ,
      r = simOrRRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
    (∃ A B : IntFormula At, ∃ h hA hB Γ Δ Γ' Δ',
      r = qImpRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
    (∃ A B : IntFormula At, ∃ h hA hB Γ Δ,
      r = simImpRRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
    (∃ h Γ Δ, r = qBotRule (α.eval .bot h) Γ Δ)}

lemma quasiBase_def (α : AtomicMapping S₀) : quasiBase α =
    {r | (∃ A B : IntFormula At, ∃ h hA Γ Δ,
        r = qAnd1Rule (α.eval (A.and B) h) (α.eval A hA) Γ Δ) ∨
      (∃ A B : IntFormula At, ∃ h hB Γ Δ,
        r = qAnd2Rule (α.eval (A.and B) h) (α.eval B hB) Γ Δ) ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ Γ' Δ',
        r = simAndRRule (α.eval (A.and B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ,
        r = qOrRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ,
        r = simOrRRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ Γ' Δ',
        r = qImpRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ,
        r = simImpRRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
      (∃ h Γ Δ, r = qBotRule (α.eval .bot h) Γ Δ)} := by rfl

@[simp] theorem mem_quasiBase_iff {α : AtomicMapping S₀} {r : AtomicSequentRule At} :
    r ∈ quasiBase α ↔
      (∃ A B : IntFormula At, ∃ h hA Γ Δ,
        r = qAnd1Rule (α.eval (A.and B) h) (α.eval A hA) Γ Δ) ∨
      (∃ A B : IntFormula At, ∃ h hB Γ Δ,
        r = qAnd2Rule (α.eval (A.and B) h) (α.eval B hB) Γ Δ) ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ Γ' Δ',
        r = simAndRRule (α.eval (A.and B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ,
        r = qOrRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ,
        r = simOrRRule (α.eval (A.or B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ Γ' Δ',
        r = qImpRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ Γ' Δ') ∨
      (∃ A B : IntFormula At, ∃ h hA hB Γ Δ,
        r = simImpRRule (α.eval (A.imp B) h) (α.eval A hA) (α.eval B hB) Γ Δ) ∨
      (∃ h Γ Δ, r = qBotRule (α.eval .bot h) Γ Δ) := by rfl

/-- Full cut-free quasi-simulation base `Q = quasiBase α ∪ hsBase`. -/
def qBase (α : AtomicMapping S₀) : SequentBase At := quasiBase α ∪ hsBase
lemma qBase_def (α : AtomicMapping S₀) : qBase α = quasiBase α ∪ hsBase := by rfl
@[simp] theorem mem_qBase_iff {α : AtomicMapping S₀} {r : AtomicSequentRule At} :
    r ∈ qBase α ↔ r ∈ quasiBase α ∨ r ∈ hsBase := Set.mem_union ..
/-- `hsBase` is contained in `qBase α`. -/
theorem hsBase_subset_qBase (α : AtomicMapping S₀) : hsBase ⊆ qBase α := Set.subset_union_right

/-- Variant quasi-simulation base instantiating binary connective rules only when `A ∈ S₀` and
`B ∈ S₀` for a total atom assignment `f`. -/
def naiveQuasiBase (S₀ : Finset (IntFormula At)) (f : IntFormula At → At) : SequentBase At :=
  {r | (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ, r = qAnd1Rule (f (A.and B)) (f A) Γ Δ) ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ, r = qAnd2Rule (f (A.and B)) (f B) Γ Δ) ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ Γ' Δ', r = simAndRRule (f (A.and B)) (f A) (f B) Γ Δ Γ' Δ') ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ, r = qOrRule (f (A.or B)) (f A) (f B) Γ Δ) ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ, r = simOrRRule (f (A.or B)) (f A) (f B) Γ Δ) ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ Γ' Δ', r = qImpRule (f (A.imp B)) (f A) (f B) Γ Δ Γ' Δ') ∨
    (∃ A ∈ S₀, ∃ B ∈ S₀, ∃ Γ Δ, r = simImpRRule (f (A.imp B)) (f A) (f B) Γ Δ) ∨
    (∃ Γ Δ, r = qBotRule (f .bot) Γ Δ)}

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

/-- Counterexample witnessing that instantiating quasi-simulation rules only for `A, B ∈ Γ ∪ Δ`
(`naiveQuasiBase`) falsifies cut-free simulation equivalence on `Γ = {(p₀ ∧ p₁) ∧ p₂}`,
`Δ = {p₀}`. -/
theorem not_mainlemmacutfree_naiveQuasiBase :
    let φ₀ : IntFormula ℕ := .var 0; let φ₁ : IntFormula ℕ := .var 1
    let φ₂ : IntFormula ℕ := .var 2
    let ψ := φ₀.and φ₁; let χ := ψ.and φ₂
    let Γ : Finset (IntFormula ℕ) := {χ}; let Δ : Finset (IntFormula ℕ) := {φ₀}
    ∃ (f : IntFormula ℕ → ℕ) (α : AtomicMapping (Γ ∪ Δ))
      (hS : {ψ} ⊆ subformulaClosure (Γ ∪ Δ)) (B : SequentBase ℕ),
      Function.Injective f ∧
      (∀ (x : IntFormula ℕ) (hx : x ∈ subformulaClosure (Γ ∪ Δ)), α.eval x hx = f x) ∧
      naiveQuasiBase (Γ ∪ Δ) f ∪ hsBase ⊆ B ∧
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
  let B : SequentBase ℕ := (naiveQuasiBase (Γ ∪ Δ) demoAtomMap ∪ hsBase) ∪
    {AtomicSequentRule.atomicAxiom ∅ {demoAtomMap ψ}}
  refine ⟨demoAtomMap, α, hS, B, demoAtomMap_injective, fun x hx ↦ α.eval_def x hx,
    Set.subset_union_left, fun hiff ↦ ?_⟩
  have hd0 : AtomicDerives B ∅ {0} := (supports_singleton_var_iff B 0).mp <| by
    have hs := hiff.mpr (by simpa [α, AtomicMapping.eval_def] using
      AtomicDerives.axiomWeaken (B := B) ∅ ∅ (Set.mem_union_right _ rfl))
    simp only [atomSet_empty, Finset.union_empty, ψ, supports_singleton_and] at hs; exact hs.1
  let v : ℕ → Bool := fun n ↦ (n == demoAtomMap ψ) || (n % 5 == 4)
  have hv0 : ∀ A ∈ Γ ∪ Δ, v (demoAtomMap A) = false := fun A hA ↦ by
    rcases (by simpa [Γ, Δ] using hA : A = χ ∨ A = φ₀) with rfl | rfl
    · simp only [v, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
        demoAtomMap_injective.eq_iff]
      exact ⟨by simp [χ, ψ], by simp only [χ, demoAtomMap]; omega⟩
    · decide
  have hv_and : ∀ A ∈ Γ ∪ Δ, ∀ B' ∈ Γ ∪ Δ, v (demoAtomMap (A.and B')) = false :=
    fun A _ B' hB' ↦ by
    have hne : B' ≠ φ₁ := by
      rcases (by simpa [Γ, Δ] using hB' : B' = χ ∨ B' = φ₀) with rfl | rfl <;> simp [χ, φ₀, φ₁]
    simp only [v, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, demoAtomMap_injective.eq_iff]
    exact ⟨fun h ↦ hne (IntFormula.and.inj h).2, by simp only [demoAtomMap]; omega⟩
  obtain ⟨q, hq, hvq⟩ := atomicDerives_bool_sound v (fun r hr hprem hconc ↦ by
    rcases hr with (hr_q | hr_hs) | hr_ax
    · rcases hr_q with ⟨A, hA, B', hB', Γ₁, Δ₁, rfl⟩ | ⟨A, hA, B', hB', Γ₁, Δ₁, rfl⟩ |
          ⟨A, hA, B', _, Γ₁, Δ₁, _, _, rfl⟩ | ⟨A, _, B', _, Γ₁, Δ₁, rfl⟩ |
          ⟨A, hA, B', hB', Γ₁, Δ₁, rfl⟩ | ⟨A, hA, _, _, _, _, Γ₂, Δ₂, rfl⟩ |
          ⟨A, _, B', _, _, _, rfl⟩ | ⟨Γ₁, Δ₁, rfl⟩
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert (demoAtomMap (A.and B')) Δ₁⟩ (by simp) hconc
        exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd hv (by simp [h, hv_and A hA B' hB']))
          fun hq ↦ ⟨q, by simp [hq], hv⟩
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert (demoAtomMap (A.and B')) Δ₁⟩ (by simp) hconc
        exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd hv (by simp [h, hv_and A hA B' hB']))
          fun hq ↦ ⟨q, by simp [hq], hv⟩
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert (demoAtomMap A) Δ₁⟩ (by simp)
          fun p hp ↦ hconc p (by simp [hp])
        exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd hv (by simp [h, hv0 A hA]))
          fun hq ↦ ⟨q, by simp [hq], hv⟩
      · have hv_or : v (demoAtomMap (A.or B')) = false := by
          simp only [v, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
            demoAtomMap_injective.eq_iff]
          exact ⟨by simp [ψ], by simp only [demoAtomMap]; omega⟩
        obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert (demoAtomMap (A.or B')) Δ₁⟩ (by simp) hconc
        exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd hv (by simp [h, hv_or]))
          fun hq ↦ ⟨q, by simp [hq], hv⟩
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert (demoAtomMap A) (insert (demoAtomMap B') Δ₁)⟩
          (by simp) fun p hp ↦ hconc p (by simp [hp])
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact absurd hv (by simp [hv0 A hA])
        exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd hv (by simp [h, hv0 B' hB']))
          fun hq ↦ ⟨q, by simp [hq], hv⟩
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₂, insert (demoAtomMap A) Δ₂⟩ (by simp)
          fun p hp ↦ hconc p (by simp [hp])
        exact (Finset.mem_insert.mp hq).elim (fun h ↦ absurd hv (by simp [h, hv0 A hA]))
          fun hq ↦ ⟨q, by simp [hq], hv⟩
      · exact ⟨demoAtomMap (A.imp B'), by simp, by
          simp only [v, Bool.or_eq_true, beq_iff_eq]; right; simp only [demoAtomMap]; omega⟩
      · obtain ⟨q, hq, hv⟩ := hprem ⟨Γ₁, insert (demoAtomMap .bot) Δ₁⟩ (by simp) hconc
        refine (Finset.mem_insert.mp hq).elim (fun h ↦ False.elim ?_)
          fun hq ↦ ⟨q, by simp [hq], hv⟩
        simp only [h, v, ψ, demoAtomMap, Bool.or_eq_true, beq_iff_eq] at hv; omega
    · exact hsBase_bool_sound v hr_hs hconc
    · rw [Set.mem_singleton_iff.mp hr_ax]; exact ⟨demoAtomMap ψ, by simp, by simp [v]⟩)
    hd0 (by simp)
  exact absurd (Finset.mem_singleton.mp hq ▸ hvq : v 0 = true) (by decide)

end QuasiSimulationBases

section MainLemmaCutFreeAndCompleteness
variable {At : Type u}

private lemma quasi_iff_supports [DecidableEq At] {S₀ : Finset (IntFormula At)}
    (α : AtomicMapping S₀) :
    ∀ n : ℕ, ∀ {S : Finset (IntFormula At)} (hS : S ⊆ subformulaClosure S₀),
      setDegree S = n → ∀ (Θ_At : Finset At) {B : SequentBase At}, qBase α ⊆ B →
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
      have hq : quasiBase α ⊆ B := Set.subset_union_left.trans hB
      have hhs : hsBase ⊆ B := (hsBase_subset_qBase α).trans hB
      cases φ with
      | var _ => simp at hpos
      | bot =>
        rw [supports_insert_bot, ih (setDegree Ω) (by simp at h_er; omega) hΩ rfl Θ_At hB]
        refine ⟨fun hd ↦ hd.weaken Finset.Subset.rfl (Finset.subset_insert _ _), fun hd ↦ ?_⟩
        have hr := hq <| mem_quasiBase_iff.mpr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr ⟨hφ_cl, ∅, Ξ_At, rfl⟩
        rw [qBotRule_def] at hr
        exact der_unary hr hd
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
        · have hr := hq (mem_quasiBase_iff.mpr
            (Or.inr (Or.inr (Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, Ξ_At, ∅, Ξ_At, rfl⟩))))
          rw [simAndRRule_def] at hr; have h := der_binary hr h₁ h₂
          rwa [Finset.empty_union, Finset.union_idempotent] at h
        · have hr := hq (mem_quasiBase_iff.mpr
            (Or.inl ⟨A, B', hφ_cl, hA, ∅, Ξ_At, rfl⟩))
          rw [qAnd1Rule_def] at hr; exact der_unary hr hd
        · have hr := hq (mem_quasiBase_iff.mpr
            (Or.inr (Or.inl ⟨A, B', hφ_cl, hB', ∅, Ξ_At, rfl⟩)))
          rw [qAnd2Rule_def] at hr; exact der_unary hr hd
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
        · have hr := hq <| mem_quasiBase_iff.mpr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, Ξ_At, rfl⟩
          rw [simOrRRule_def] at hr; exact der_unary hr hd
        · have hr := hq <| mem_quasiBase_iff.mpr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, Ξ_At, rfl⟩
          rw [qOrRule_def] at hr; exact der_unary hr hd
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
            categorical_reduces_to_hypothetical hhs (Finset.singleton_nonempty _)
              fun C hBC hpA ↦ by
              have hC := hB.trans hBC
              have hsB' : Supports C (insert B' Ω ∪ atomSet Θ_At) := by
                simpa [Finset.insert_union] using hent hBC ∅
                  (by simpa using (ih _ hdA hAs rfl ∅ hC).mpr (by simpa using hpA))
              simpa [Ξ_At, Finset.insert_union] using (ih _ hdB' hB'Ω rfl Θ_At hC).mp hsB'
          have hr := hq <| mem_quasiBase_iff.mpr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, Ξ_At, rfl⟩
          rw [simImpRRule_def] at hr
          exact der_unary hr (hpAB.weaken (by intro; simp) le_rfl)
        · have hC := hB.trans hBC; have hqC := Set.subset_union_left.trans hC
          have hdA_C : AtomicDerives C ∅ (insert (α.eval A hA) Υ_At) := by
            have h0 := (ih _ hdA hAs rfl Υ_At hC).mp (by simpa using hsuppA)
            rwa [α.image_singleton, Finset.singleton_union] at h0
          have hr := hqC <| mem_quasiBase_iff.mpr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inl ⟨A, B', hφ_cl, hA, hB', ∅, Ξ_At, ∅, Υ_At, rfl⟩
          rw [qImpRule_def] at hr
          have hder := der_binary hr (hd.mono_base hBC) hdA_C
          have hfin : insert (α.eval B' hB') (Ξ_At ∪ Υ_At) =
              α.image (insert B' Ω) hB'Ω ∪ (Θ_At ∪ Υ_At) := by
            rw [α.image_insert]; dsimp [Ξ_At]
            ext; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          rw [Finset.empty_union, hfin] at hder
          have hsB' := (ih _ hdB' hB'Ω rfl (Θ_At ∪ Υ_At) hC).mpr hder
          have hset : insert B' Ω ∪ atomSet (Θ_At ∪ Υ_At) =
              atomSet Υ_At ∪ insert B' (Ω ∪ atomSet Θ_At) := by
            rw [atomSet_union]; ext; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          exact hset ▸ hsB'

/-- Cut-free simulation equivalence: for any `S ⊆ subformulaClosure (Γ ∪ Δ)`, atomic context
`Θ_At`, and base `B ⊇ qBase α`, `Supports B (S ∪ atomSet Θ_At)` iff
`AtomicDerives B ∅ (α.image S hS ∪ Θ_At)`. -/
theorem mainlemmacutfree [DecidableEq At] {Γ Δ : Finset (IntFormula At)}
    (α : AtomicMapping (Γ ∪ Δ)) (Θ_At : Finset At) {S : Finset (IntFormula At)}
    (hS : S ⊆ subformulaClosure (Γ ∪ Δ)) {B : SequentBase At} (hB : qBase α ⊆ B) :
    Supports B (S ∪ atomSet Θ_At) ↔ AtomicDerives B ∅ (α.image S hS ∪ Θ_At) :=
  quasi_iff_supports α (setDegree S) hS rfl Θ_At hB

private lemma u_left {β : Type*} [DecidableEq β] (a b c : Finset β) :
    (a ∪ b) ∪ (a ∪ c) = a ∪ (b ∪ c) := by ext; simp; tauto
private lemma u_right {β : Type*} [DecidableEq β] (a b c : Finset β) :
    (b ∪ a) ∪ (c ∪ a) = (b ∪ c) ∪ a := by ext; simp

private lemma qBase_axiom [DecidableEq At] {S₀ : Finset (IntFormula At)} (α : AtomicMapping S₀)
    {r : AtomicSequentRule At} (hr : r ∈ qBase α) (h0 : r.premises = []) {Γ₀ Δ₀ : Finset At}
    (hΓ : r.conclusion.antecedent ⊆ Γ₀) (hΔ : r.conclusion.succedent ⊆ Δ₀) :
    IntFormula.CLpCutProves (Γ₀.image α.invFormula) (Δ₀.image α.invFormula) := by
  rcases mem_qBase_iff.mp hr with hr_q | hr_hs
  · rcases mem_quasiBase_iff.mp hr_q with
      ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp at h0
  · rcases mem_hsBase_iff.mp hr_hs with ⟨p, _, _, rfl⟩
    exact IntFormula.clpCutProves_iff.mpr
      ⟨(IntFormula.CLpCutDeriv.init _ _ (α.invFormula p)).weaken
        (Finset.insert_subset (Finset.mem_image_of_mem _ (hΓ (by simp))) le_rfl)
        (Finset.insert_subset (Finset.mem_image_of_mem _ (hΔ (by simp))) le_rfl)⟩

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

private lemma clp_orR {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert A (insert B Δ₁) ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert (A.or B) Δ₁ ∪ Δ₀) := by
  rw [Finset.insert_union, Finset.insert_union] at h
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  rw [Finset.insert_union]; exact IntFormula.clpCutProves_iff.mpr ⟨.orR A B d⟩

private lemma clp_impR {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ insert A Γ₁) (insert B Δ₁ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert (A.imp B) Δ₁ ∪ Δ₀) := by
  rw [Finset.union_insert, Finset.insert_union] at h
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  rw [Finset.insert_union]; exact IntFormula.clpCutProves_iff.mpr ⟨.impR A B d⟩

private lemma clp_qAnd1 {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert (A.and B) Δ₁ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert A Δ₁ ∪ Δ₀) := by
  rw [Finset.insert_union] at h
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  have dL : IntFormula.CLpCutDeriv (insert (A.and B) ∅) {A} :=
    IntFormula.CLpCutDeriv.andL A B (IntFormula.CLpCutDeriv.init {B} ∅ A)
  have dcut := IntFormula.CLpCutDeriv.cut (A.and B) d dL
  rw [Finset.union_empty, show (Δ₁ ∪ Δ₀) ∪ {A} = insert A Δ₁ ∪ Δ₀ by
    ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto] at dcut
  exact IntFormula.clpCutProves_iff.mpr ⟨dcut⟩

private lemma clp_qAnd2 {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert (A.and B) Δ₁ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert B Δ₁ ∪ Δ₀) := by
  rw [Finset.insert_union] at h
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  have dL : IntFormula.CLpCutDeriv (insert (A.and B) ∅) {B} :=
    IntFormula.CLpCutDeriv.andL A B
      (Finset.insert_comm A B ∅ ▸ IntFormula.CLpCutDeriv.init {A} ∅ B)
  have dcut := IntFormula.CLpCutDeriv.cut (A.and B) d dL
  rw [Finset.union_empty, show (Δ₁ ∪ Δ₀) ∪ {B} = insert B Δ₁ ∪ Δ₀ by
    ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto] at dcut
  exact IntFormula.clpCutProves_iff.mpr ⟨dcut⟩

private lemma clp_qOr {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert (A.or B) Δ₁ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert A (insert B Δ₁) ∪ Δ₀) := by
  rw [Finset.insert_union] at h
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  have dL : IntFormula.CLpCutDeriv (insert (A.or B) ∅) {A, B} := by
    have d0 := IntFormula.CLpCutDeriv.orL A B
      (IntFormula.CLpCutDeriv.init ∅ ∅ A) (IntFormula.CLpCutDeriv.init ∅ ∅ B)
    rwa [Finset.insert_union, Finset.empty_union] at d0
  have dcut := IntFormula.CLpCutDeriv.cut (A.or B) d dL
  rw [Finset.union_empty, show (Δ₁ ∪ Δ₀) ∪ {A, B} = insert A (insert B Δ₁) ∪ Δ₀ by
    ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto] at dcut
  exact IntFormula.clpCutProves_iff.mpr ⟨dcut⟩

private lemma clp_qBot {β : Type*} [DecidableEq β] {Γ₀ Γ₁ Δ₁ Δ₀ : Finset (IntFormula β)}
    (h : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert .bot Δ₁ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (Δ₁ ∪ Δ₀) := by
  rw [Finset.insert_union] at h
  obtain ⟨d⟩ := IntFormula.clpCutProves_iff.mp h
  have dcut := IntFormula.CLpCutDeriv.cut .bot d (IntFormula.CLpCutDeriv.botL ∅ ∅)
  rw [Finset.union_empty, Finset.union_empty] at dcut
  exact IntFormula.clpCutProves_iff.mpr ⟨dcut⟩

private lemma clp_qImp {β : Type*} [DecidableEq β] {A B : IntFormula β}
    {Γ₀ Γ₁ Δ₁ Γ₂ Δ₂ Δ₀ : Finset (IntFormula β)}
    (h₁ : IntFormula.CLpCutProves (Γ₀ ∪ Γ₁) (insert (A.imp B) Δ₁ ∪ Δ₀))
    (h₂ : IntFormula.CLpCutProves (Γ₀ ∪ Γ₂) (insert A Δ₂ ∪ Δ₀)) :
    IntFormula.CLpCutProves (Γ₀ ∪ (Γ₁ ∪ Γ₂)) (insert B (Δ₁ ∪ Δ₂) ∪ Δ₀) := by
  rw [Finset.insert_union] at h₁ h₂
  obtain ⟨d₁⟩ := IntFormula.clpCutProves_iff.mp h₁
  obtain ⟨d₂⟩ := IntFormula.clpCutProves_iff.mp h₂
  have dImpL : IntFormula.CLpCutDeriv (insert A {A.imp B}) {B} := by
    have d0 := IntFormula.CLpCutDeriv.impL A B
      (IntFormula.CLpCutDeriv.init ∅ ∅ A) (IntFormula.CLpCutDeriv.init ∅ ∅ B)
    rwa [Finset.union_empty, Finset.empty_union, Finset.insert_comm] at d0
  have dcut₁ : IntFormula.CLpCutDeriv (insert (A.imp B) (Γ₀ ∪ Γ₂)) ((Δ₂ ∪ Δ₀) ∪ {B}) := by
    have d0 := IntFormula.CLpCutDeriv.cut A d₂ dImpL
    rwa [show (Γ₀ ∪ Γ₂) ∪ {A.imp B} = insert (A.imp B) (Γ₀ ∪ Γ₂) by
      ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto] at d0
  have dcut₂ := IntFormula.CLpCutDeriv.cut (A.imp B) d₁ dcut₁
  rw [u_left, show (Δ₁ ∪ Δ₀) ∪ ((Δ₂ ∪ Δ₀) ∪ {B}) = insert B (Δ₁ ∪ Δ₂) ∪ Δ₀ by
    ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto] at dcut₂
  exact IntFormula.clpCutProves_iff.mpr ⟨dcut₂⟩

/-- Translates atomic derivability in `qBase α` into `CLp + Cut` provability under
`α.invFormula` via the rule-replacement transformations `Q∧₁*`, `Q∧₂*`, `Q∨*`, `Q→*`, `Q⊥*`. -/
theorem qBaseDerives_to_clpCutProves [DecidableEq At] {S₀ : Finset (IntFormula At)}
    (α : AtomicMapping S₀) {Ξ_At Υ_At : Finset At} (hd : AtomicDerives (qBase α) Ξ_At Υ_At) :
    IntFormula.CLpCutProves (Ξ_At.image α.invFormula) (Υ_At.image α.invFormula) := by
  let f := α.invFormula
  replace hd := atomicDerives_iff.mp hd; rcases hd with ⟨d⟩
  induction d with
  | axiomWeaken Θ_At Ω_At hr =>
    exact qBase_axiom α hr (by simp) (by simp) (by simp)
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
    rcases mem_qBase_iff.mp hr with hr_q | hr_hs
    · rw [Finset.image_union, Finset.image_union]
      rcases mem_quasiBase_iff.mp hr_q with
        ⟨A, B, h, hA, Γ₁, Δ₁, rfl⟩ | ⟨A, B, h, hB, Γ₁, Δ₁, rfl⟩ |
        ⟨A, B, h, hA, hB, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩ | ⟨A, B, h, hA, hB, Γ₁, Δ₁, rfl⟩ |
        ⟨A, B, h, hA, hB, Γ₁, Δ₁, rfl⟩ | ⟨A, B, h, hA, hB, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩ |
        ⟨A, B, h, hA, hB, Γ₁, Δ₁, rfl⟩ | ⟨h, Γ₁, Δ₁, rfl⟩
      · have h0 := hp ⟨0, by simp⟩
        simp only [qAnd1Rule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          Finset.image_insert, f, α.invFormula_eval] at h0
        simp only [qAnd1Rule_conclusion, Finset.image_insert, α.invFormula_eval]
        exact clp_qAnd1 h0
      · have h0 := hp ⟨0, by simp⟩
        simp only [qAnd2Rule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          Finset.image_insert, f, α.invFormula_eval] at h0
        simp only [qAnd2Rule_conclusion, Finset.image_insert, α.invFormula_eval]
        exact clp_qAnd2 h0
      · have h1 := hp ⟨0, by simp⟩; have h2 := hp ⟨1, by simp⟩
        simp only [simAndRRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, Finset.image_insert, f, α.invFormula_eval] at h1 h2
        simp only [simAndRRule_conclusion, Finset.image_insert, Finset.image_union,
          α.invFormula_eval]
        exact clp_andR h1 h2
      · have h0 := hp ⟨0, by simp⟩
        simp only [qOrRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          Finset.image_insert, f, α.invFormula_eval] at h0
        simp only [qOrRule_conclusion, Finset.image_insert, α.invFormula_eval]
        exact clp_qOr h0
      · have h0 := hp ⟨0, by simp⟩
        simp only [simOrRRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          Finset.image_insert, f, α.invFormula_eval] at h0
        simp only [simOrRRule_conclusion, Finset.image_insert, α.invFormula_eval]
        exact clp_orR h0
      · have h1 := hp ⟨0, by simp⟩; have h2 := hp ⟨1, by simp⟩
        simp only [qImpRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, Finset.image_insert, f, α.invFormula_eval] at h1 h2
        simp only [qImpRule_conclusion, Finset.image_insert, Finset.image_union,
          α.invFormula_eval]
        exact clp_qImp h1 h2
      · have h0 := hp ⟨0, by simp⟩
        simp only [simImpRRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          Finset.image_insert, f, α.invFormula_eval] at h0
        simp only [simImpRRule_conclusion, Finset.image_insert, α.invFormula_eval]
        exact clp_impR h0
      · have h0 := hp ⟨0, by simp⟩
        simp only [qBotRule_premises, List.get_eq_getElem, List.getElem_cons_zero,
          Finset.image_insert, f, α.invFormula_eval] at h0
        simp only [qBotRule_conclusion]
        exact clp_qBot h0
    · rcases mem_hsBase_iff.mp hr_hs with ⟨p, Γ₁, Δ₁, rfl⟩
      exact qBase_axiom α hr (by simp) Finset.subset_union_right Finset.subset_union_left

/-- Translates an `AtomicDeduction` in `qBase α` into an `IntFormula.CLpCutDeriv` via
`α.invFormula`. -/
noncomputable def qBaseDeduction_to_clpCutDeriv [DecidableEq At] {S₀ : Finset (IntFormula At)}
    (α : AtomicMapping S₀) {Ξ_At Υ_At : Finset At} (d : AtomicDeduction (qBase α) Ξ_At Υ_At) :
    IntFormula.CLpCutDeriv (Ξ_At.image α.invFormula) (Υ_At.image α.invFormula) :=
  (IntFormula.clpCutProves_iff.mp
    (qBaseDerives_to_clpCutProves α (atomicDerives_iff.mpr ⟨d⟩))).some

/-- Cut-free completeness: every cut-free valid sequent `CutFreeValid Γ Δ` over an infinite atom
type `At` is cut-free provable in `IntFormula.CLpProves`. -/
theorem cutFree_completeness [Infinite At] {Γ Δ : Finset (IntFormula At)}
    (h : CutFreeValid Γ Δ) : IntFormula.CLpProves Γ Δ := by
  classical
  obtain ⟨α⟩ := AtomicMapping.nonempty (Γ ∪ Δ)
  have hΓ : Γ ⊆ subformulaClosure (Γ ∪ Δ) :=
    Finset.subset_union_left.trans (subset_subformulaClosure (Γ ∪ Δ))
  have hΔ : Δ ⊆ subformulaClosure (Γ ∪ Δ) :=
    Finset.subset_union_right.trans (subset_subformulaClosure (Γ ∪ Δ))
  let B : SequentBase At :=
    qBase α ∪ {r | ∃ p ∈ α.image Γ hΓ, r = AtomicSequentRule.atomicAxiom ∅ {p}}
  have hqB : qBase α ⊆ B := Set.subset_union_left
  have hent := (entails_iff.mp (cutFreeValid_iff.mp h (hsBase_subset_qBase α))) hqB (fun _ ↦ ∅)
    fun A hA ↦ by
      have hAs : {A} ⊆ subformulaClosure (Γ ∪ Δ) := Finset.singleton_subset_iff.mpr (hΓ hA)
      have hp : α.eval A (hΓ hA) ∈ α.image Γ hΓ := (α.mem_image_iff hΓ).mpr ⟨A, hA, rfl⟩
      have hdA : AtomicDerives B ∅ (α.image {A} hAs ∪ ∅) := by
        simpa using AtomicDerives.axiomWeaken (B := B) ∅ ∅ (Set.mem_union_right _ ⟨_, hp, rfl⟩)
      simpa using (mainlemmacutfree α ∅ hAs hqB).mpr hdA
  have hsuppΔ : Supports B (Δ ∪ atomSet ∅) := by
    have hbi : (Γ.biUnion fun _ : IntFormula At ↦ (∅ : Finset At)) = ∅ := by ext; simp
    rwa [hbi, atomSet_empty, Finset.empty_union, ← Finset.union_empty Δ, ← atomSet_empty] at hent
  have hd_B : AtomicDerives B ∅ (α.image Δ hΔ) := by
    simpa using (mainlemmacutfree α ∅ hΔ hqB).mp hsuppΔ
  obtain ⟨d⟩ := atomicDerives_iff.mp (discharge_singleton_axioms (hsBase_subset_qBase α) hd_B)
  have d_cut : IntFormula.CLpCutDeriv Γ Δ := by
    simpa [α.image_invFormula_image hΓ, α.image_invFormula_image hΔ] using
      qBaseDeduction_to_clpCutDeriv α d
  exact IntFormula.clpCutProves_iff_clpProves.mp (IntFormula.clpCutProves_iff.mpr ⟨d_cut⟩)

/-- Adequacy of `CLpProves` with respect to structural validity `Valid`. -/
theorem clpProves_iff_valid [Infinite At] {Γ Δ : Finset (IntFormula At)} :
    IntFormula.CLpProves Γ Δ ↔ Valid Γ Δ := ⟨soundness, completeness⟩

/-- Adequacy of `CLpProves` with respect to cut-free validity `CutFreeValid`. -/
theorem clpProves_iff_cutFreeValid [Infinite At] {Γ Δ : Finset (IntFormula At)} :
    IntFormula.CLpProves Γ Δ ↔ CutFreeValid Γ Δ := ⟨cutFree_soundness, cutFree_completeness⟩

/-- Equivalence between structural validity `Valid` and cut-free validity `CutFreeValid`. -/
theorem valid_iff_cutFreeValid [Infinite At] {Γ Δ : Finset (IntFormula At)} :
    Valid Γ Δ ↔ CutFreeValid Γ Δ :=
  ⟨fun h ↦ cutFree_soundness (completeness h), CutFreeValid.valid⟩

/-! ### Non-Vacuity Checks -/

/-- Non-vacuity check: cut-free completeness yields a `CLpProves` proof of excluded middle. -/
theorem clpProves_excluded_middle_of_cutFreeValid :
    IntFormula.CLpProves (∅ : Finset (IntFormula ℕ))
      {(IntFormula.var 0).or (IntFormula.var 0).neg} :=
  cutFree_completeness cutFreeValid_excluded_middle

/-- Non-vacuity check: `∅ ⇒ {var 0}` is not cut-free valid over `ℕ`. -/
theorem not_cutFreeValid_var_zero :
    ¬ CutFreeValid (∅ : Finset (IntFormula ℕ)) {IntFormula.var 0} :=
  fun h ↦ not_valid_var_zero h.valid

/-- Non-vacuity check: `∅ ⇒ {var 0}` is not provable in `IntFormula.CLpProves`. -/
theorem not_clpProves_var_zero :
    ¬ IntFormula.CLpProves (∅ : Finset (IntFormula ℕ)) {IntFormula.var 0} :=
  fun h ↦ not_valid_var_zero (clpProves_iff_valid.mp h)

end MainLemmaCutFreeAndCompleteness

end Papers.arxiv_2505_18589
