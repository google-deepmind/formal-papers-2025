module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Mierzewski, "Probabilistically
   stable revision and comparative probability: a representation theorem and applications",
   arXiv:2509.02495 (v1), https://arxiv.org/abs/2509.02495. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02495.Defs
public import PaperLib.Logic.Propositional.Basic

/-!
# The Ramsey Test, KLM Nonmonotonic Logics, and System P Completeness

This module formalizes Section 3.1 of Krzysztof Mierzewski, *Probabilistically stable revision and
comparative probability: a representation theorem and applications* (`arXiv:2509.02495v1`),
covering probabilistic $\alpha$-models with Ramsey-test satisfaction, Kraus--Lehmann--Magidor (KLM)
nonmonotonic inference rules and systems $\mathsf{C}$, $\mathsf{P}$, $\mathsf{R}$, and
$\mathsf{O}$, Shoham-driven acceptance rules $\kappa_q$ and their plausibility-order
characterization, and the soundness and completeness of System $\mathsf{P}$ with respect to
probabilistic $\kappa_q$-models under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02495.FlatConditional`, `Papers.arxiv_2509_02495.AlphaModel`,
  `Papers.arxiv_2509_02495.AlphaModel.SatisfiesCond`: flat conditionals and probabilistic
  $\alpha$-models with Ramsey-test satisfaction.
- `Papers.arxiv_2509_02495.KLMRef`, `Papers.arxiv_2509_02495.KLMLeftEquiv`,
  `Papers.arxiv_2509_02495.KLMRightWeakening`, `Papers.arxiv_2509_02495.KLMCut`,
  `Papers.arxiv_2509_02495.KLMAnd`, `Papers.arxiv_2509_02495.KLMOr`,
  `Papers.arxiv_2509_02495.KLMWAnd`, `Papers.arxiv_2509_02495.KLMWOr`,
  `Papers.arxiv_2509_02495.KLMCM`, `Papers.arxiv_2509_02495.KLMRM`,
  `Papers.arxiv_2509_02495.KLMVCM`, `Papers.arxiv_2509_02495.KLMExOr`,
  `Papers.arxiv_2509_02495.IsSystemC`, `Papers.arxiv_2509_02495.IsSystemP`,
  `Papers.arxiv_2509_02495.IsSystemR`, `Papers.arxiv_2509_02495.IsSystemO`: KLM inference
  rules and nonmonotonic logical systems, together with `IsSystemC.klmAnd`.
- `Papers.arxiv_2509_02495.DerivableP`: inductive derivability in System $\mathsf{P}$, with
  `DerivableP.and`, `DerivableP.conjList`, and `DerivableP.conjFinset`.
- `Papers.arxiv_2509_02495.kappaRule`, `Papers.arxiv_2509_02495.kappaLt`,
  `Papers.arxiv_2509_02495.mem_kappaRule_iff_div_max_ge`,
  `Papers.arxiv_2509_02495.kappaRule_eq_min_kappaLt`,
  `Papers.arxiv_2509_02495.inducedRevisionPlan_kappaRule_eq`: Shoham-driven acceptance $\kappa_q$
  and its odds-ratio order-minimization characterizations.
- `Papers.arxiv_2509_02495.ValidInKappaModels`,
  `Papers.arxiv_2509_02495.derivableP_iff_validInKappaModels`: semantic consequence over
  $\kappa_q$-models and the soundness and completeness theorem for System $\mathsf{P}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.02495v1`):

- Section 3.1 (`main.tex:238-243`), Definition 7: `FlatConditional`, `AlphaModel`,
  `AlphaModel.SatisfiesCond`.
- Section 3.1 (`main.tex:249-285, 375`), Definition 8:
  `KLMRef`, `KLMLeftEquiv`, `KLMRightWeakening`, `KLMCut`, `KLMAnd`, `KLMOr`, `KLMWAnd`, `KLMWOr`,
  `KLMCM`, `KLMRM`, `KLMVCM`, `KLMExOr`, `IsSystemC`, `IsSystemP`, `IsSystemR`, `IsSystemO`,
  `IsSystemC.klmAnd`, `DerivableP`.
- Section 3.1 (`main.tex:290-299`): `kappaRule`, `kappaLt`, `mem_kappaRule_iff_div_max_ge`,
  `mem_kappaRule_iff_div_max_ge_of_isProbDist`, `kappaRule_eq_min_kappaLt`,
  `inducedRevisionPlan_kappaRule_eq`.
- Section 3.1 (`main.tex:303-308`), Theorem 3.1:
  `isSystemP_satisfiesCond_kappaRule`, `derivableP_sound_kappaRule`, `ValidInKappaModels`,
  `derivableP_iff_validInKappaModels`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory PropositionalLogic
open scoped BigOperators

/-! ### Flat Conditionals and Probabilistic $\alpha$-Models -/

/-- A flat conditional $\varphi \mathrel{\mid\!\sim} \psi$ represented as an ordered pair of
propositional formulas over $\Phi$. -/
abbrev FlatConditional (Φ : Type*) := PropFormula Φ × PropFormula Φ

/-- A finite probabilistic $\alpha$-model $\mathfrak{M} = (\Omega, \mu, \llbracket \cdot \rrbracket,
\alpha)$ over propositional variables $\Phi$ and a finite state space $\Omega$. -/
structure AlphaModel (Φ : Type*) (Ω : Type*) [Fintype Ω] where
  /-- Underlying probability mass function $\mu : \Omega \to \mathbb{R}$. -/
  μ : Ω → ℝ
  /-- Proof that $\mu$ is a probability distribution on $\Omega$. -/
  hμ : IsProbDist μ
  /-- Atomic valuation assigning an event $\llbracket p \rrbracket \subseteq \Omega$ to each
  variable $p \in \Phi$. -/
  val : Φ → Set Ω
  /-- Acceptance rule $\alpha : (\Omega \to \mathbb{R}) \to \mathcal{P}(\Omega)$. -/
  α : AcceptanceRule Ω

/-- Ramsey-test conditional satisfaction $\varphi \mathrel{\mid\!\sim_{\mathfrak{M}}} \psi$ in an
$\alpha$-model $\mathfrak{M}$: either $\alpha(\mu_{\llbracket \varphi \rrbracket}) \subseteq
\llbracket \psi \rrbracket$ or $\mu(\llbracket \varphi \rrbracket) = 0$. -/
def AlphaModel.SatisfiesCond {Φ Ω : Type*} [Fintype Ω] (M : AlphaModel Φ Ω)
    (φ ψ : PropFormula Φ) : Prop :=
  M.α (condProbDist M.μ (truthSet M.val φ)) ⊆ truthSet M.val ψ ∨
    eventProb M.μ (truthSet M.val φ) = 0

lemma AlphaModel.satisfiesCond_def {Φ Ω : Type*} [Fintype Ω] (M : AlphaModel Φ Ω)
    (φ ψ : PropFormula Φ) : M.SatisfiesCond φ ψ =
      (M.α (condProbDist M.μ (truthSet M.val φ)) ⊆ truthSet M.val ψ ∨
        eventProb M.μ (truthSet M.val φ) = 0) := by rfl

@[simp] lemma AlphaModel.satisfiesCond_iff {Φ Ω : Type*} [Fintype Ω] (M : AlphaModel Φ Ω)
    (φ ψ : PropFormula Φ) : M.SatisfiesCond φ ψ ↔
      M.α (condProbDist M.μ (truthSet M.val φ)) ⊆ truthSet M.val ψ ∨
        eventProb M.μ (truthSet M.val φ) = 0 := Iff.rfl

/-- Equivalence between Ramsey-test conditional satisfaction in an $\alpha$-model and inclusion of
the $\alpha$-induced revision plan `inducedRevisionPlan`. -/
lemma AlphaModel.satisfiesCond_iff_inducedRevisionPlan_subset {Φ Ω : Type*} [Fintype Ω]
    (M : AlphaModel Φ Ω) (φ ψ : PropFormula Φ) :
    M.SatisfiesCond φ ψ ↔ inducedRevisionPlan M.α M.μ (truthSet M.val φ) ⊆ truthSet M.val ψ := by
  rw [M.satisfiesCond_iff]
  rcases eq_or_lt_of_le (eventProb_nonneg M.hμ.nonneg (truthSet M.val φ)) with hzero | hpos
  · simp [inducedRevisionPlan_of_le_zero M.α hzero.symm.le, hzero.symm]
  · simp [inducedRevisionPlan_of_pos M.α hpos, hpos.ne']

/-! ### KLM Nonmonotonic Inference Rules and Systems -/

section KLMRules

variable {Φ : Type*}

/-- Reflexivity rule $(\mathsf{Ref})$: $\varphi \mathrel{\mid\!\sim} \varphi$. -/
@[expose] def KLMRef (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop := ∀ φ, nc φ φ
lemma klmRef_def (nc : PropFormula Φ → PropFormula Φ → Prop) : KLMRef nc = ∀ φ, nc φ φ := by rfl
lemma klmRef_iff {nc : PropFormula Φ → PropFormula Φ → Prop} : KLMRef nc ↔ ∀ φ, nc φ φ := Iff.rfl

/-- Left Logical Equivalence rule $(\mathsf{Left\ Equivalence})$. -/
@[expose] def KLMLeftEquiv (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ γ⦄, SemEquiv φ ψ → nc φ γ → nc ψ γ
lemma klmLeftEquiv_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMLeftEquiv nc = ∀ ⦃φ ψ γ⦄, SemEquiv φ ψ → nc φ γ → nc ψ γ := by rfl
lemma klmLeftEquiv_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMLeftEquiv nc ↔ ∀ ⦃φ ψ γ⦄, SemEquiv φ ψ → nc φ γ → nc ψ γ := Iff.rfl

/-- Right Weakening rule $(\mathsf{Right\ Weakening})$. -/
@[expose] def KLMRightWeakening (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ γ⦄, nc φ ψ → Entails ψ γ → nc φ γ
lemma klmRightWeakening_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMRightWeakening nc = ∀ ⦃φ ψ γ⦄, nc φ ψ → Entails ψ γ → nc φ γ := by rfl
lemma klmRightWeakening_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMRightWeakening nc ↔ ∀ ⦃φ ψ γ⦄, nc φ ψ → Entails ψ γ → nc φ γ := Iff.rfl

/-- Cautious Cut rule $(\mathsf{Cut})$. -/
@[expose] def KLMCut (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ β γ⦄, nc (.and φ β) γ → nc φ β → nc φ γ
lemma klmCut_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMCut nc = ∀ ⦃φ β γ⦄, nc (.and φ β) γ → nc φ β → nc φ γ := by rfl
lemma klmCut_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMCut nc ↔ ∀ ⦃φ β γ⦄, nc (.and φ β) γ → nc φ β → nc φ γ := Iff.rfl

/-- Conjunction rule $(\mathsf{And})$. -/
@[expose] def KLMAnd (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ γ⦄, nc φ ψ → nc φ γ → nc φ (.and ψ γ)
lemma klmAnd_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMAnd nc = ∀ ⦃φ ψ γ⦄, nc φ ψ → nc φ γ → nc φ (.and ψ γ) := by rfl
lemma klmAnd_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMAnd nc ↔ ∀ ⦃φ ψ γ⦄, nc φ ψ → nc φ γ → nc φ (.and ψ γ) := Iff.rfl

/-- Disjunction rule $(\mathsf{Or})$. -/
@[expose] def KLMOr (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ γ⦄, nc φ γ → nc ψ γ → nc (.or φ ψ) γ
lemma klmOr_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMOr nc = ∀ ⦃φ ψ γ⦄, nc φ γ → nc ψ γ → nc (.or φ ψ) γ := by rfl
lemma klmOr_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMOr nc ↔ ∀ ⦃φ ψ γ⦄, nc φ γ → nc ψ γ → nc (.or φ ψ) γ := Iff.rfl

/-- Weak Conjunction rule $(\mathsf{WAnd})$. -/
@[expose] def KLMWAnd (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ γ⦄, nc φ ψ → nc (.and φ (.neg γ)) γ → nc φ (.and ψ γ)
lemma klmWAnd_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMWAnd nc = ∀ ⦃φ ψ γ⦄, nc φ ψ → nc (.and φ (.neg γ)) γ → nc φ (.and ψ γ) := by rfl
lemma klmWAnd_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMWAnd nc ↔ ∀ ⦃φ ψ γ⦄, nc φ ψ → nc (.and φ (.neg γ)) γ → nc φ (.and ψ γ) := Iff.rfl

/-- Weak Disjunction rule $(\mathsf{WOr})$. -/
@[expose] def KLMWOr (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ γ⦄, nc (.and φ ψ) γ → nc (.and φ (.neg ψ)) γ → nc φ γ
lemma klmWOr_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMWOr nc = ∀ ⦃φ ψ γ⦄, nc (.and φ ψ) γ → nc (.and φ (.neg ψ)) γ → nc φ γ := by rfl
lemma klmWOr_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMWOr nc ↔ ∀ ⦃φ ψ γ⦄, nc (.and φ ψ) γ → nc (.and φ (.neg ψ)) γ → nc φ γ := Iff.rfl

/-- Cautious Monotonicity rule $(\mathsf{CM})$. -/
@[expose] def KLMCM (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ γ⦄, nc φ ψ → nc φ γ → nc (.and φ ψ) γ
lemma klmCM_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMCM nc = ∀ ⦃φ ψ γ⦄, nc φ ψ → nc φ γ → nc (.and φ ψ) γ := by rfl
lemma klmCM_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMCM nc ↔ ∀ ⦃φ ψ γ⦄, nc φ ψ → nc φ γ → nc (.and φ ψ) γ := Iff.rfl

/-- Rational Monotonicity rule $(\mathsf{RM})$. -/
@[expose] def KLMRM (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ γ⦄, nc φ γ → ¬ nc φ (.neg ψ) → nc (.and φ ψ) γ
lemma klmRM_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMRM nc = ∀ ⦃φ ψ γ⦄, nc φ γ → ¬ nc φ (.neg ψ) → nc (.and φ ψ) γ := by rfl
lemma klmRM_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMRM nc ↔ ∀ ⦃φ ψ γ⦄, nc φ γ → ¬ nc φ (.neg ψ) → nc (.and φ ψ) γ := Iff.rfl

/-- Very Cautious Monotonicity rule $(\mathsf{VCM})$. -/
@[expose] def KLMVCM (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ γ⦄, nc φ (.and ψ γ) → nc (.and φ ψ) γ
lemma klmVCM_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMVCM nc = ∀ ⦃φ ψ γ⦄, nc φ (.and ψ γ) → nc (.and φ ψ) γ := by rfl
lemma klmVCM_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMVCM nc ↔ ∀ ⦃φ ψ γ⦄, nc φ (.and ψ γ) → nc (.and φ ψ) γ := Iff.rfl

/-- Exhaustive Case-Reasoning rule $(\mathsf{exOr})$. -/
@[expose] def KLMExOr (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  ∀ ⦃φ ψ⦄, nc φ ψ → nc (.neg φ) ψ → nc .top ψ
lemma klmExOr_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    KLMExOr nc = ∀ ⦃φ ψ⦄, nc φ ψ → nc (.neg φ) ψ → nc .top ψ := by rfl
lemma klmExOr_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    KLMExOr nc ↔ ∀ ⦃φ ψ⦄, nc φ ψ → nc (.neg φ) ψ → nc .top ψ := Iff.rfl

/-- Cumulative nonmonotonic consequence (System $\mathsf{C}$). -/
@[expose] def IsSystemC (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  KLMRef nc ∧ KLMLeftEquiv nc ∧ KLMRightWeakening nc ∧ KLMCut nc ∧ KLMCM nc
lemma isSystemC_def (nc : PropFormula Φ → PropFormula Φ → Prop) : IsSystemC nc =
    (KLMRef nc ∧ KLMLeftEquiv nc ∧ KLMRightWeakening nc ∧ KLMCut nc ∧ KLMCM nc) := by rfl
lemma isSystemC_iff {nc : PropFormula Φ → PropFormula Φ → Prop} : IsSystemC nc ↔
    KLMRef nc ∧ KLMLeftEquiv nc ∧ KLMRightWeakening nc ∧ KLMCut nc ∧ KLMCM nc := Iff.rfl

/-- Preferential nonmonotonic consequence (System $\mathsf{P}$). -/
@[expose]
def IsSystemP (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop := IsSystemC nc ∧ KLMOr nc
lemma isSystemP_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    IsSystemP nc = (IsSystemC nc ∧ KLMOr nc) := by rfl
lemma isSystemP_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    IsSystemP nc ↔ IsSystemC nc ∧ KLMOr nc := Iff.rfl

/-- Rational nonmonotonic consequence (System $\mathsf{R}$). -/
@[expose]
def IsSystemR (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop := IsSystemP nc ∧ KLMRM nc
lemma isSystemR_def (nc : PropFormula Φ → PropFormula Φ → Prop) :
    IsSystemR nc = (IsSystemP nc ∧ KLMRM nc) := by rfl
lemma isSystemR_iff {nc : PropFormula Φ → PropFormula Φ → Prop} :
    IsSystemR nc ↔ IsSystemP nc ∧ KLMRM nc := Iff.rfl

/-- Hawthorne's probabilistic consequence system (System $\mathsf{O}$). -/
@[expose] def IsSystemO (nc : PropFormula Φ → PropFormula Φ → Prop) : Prop :=
  KLMRef nc ∧ KLMLeftEquiv nc ∧ KLMRightWeakening nc ∧ KLMWAnd nc ∧ KLMWOr nc ∧ KLMVCM nc
lemma isSystemO_def (nc : PropFormula Φ → PropFormula Φ → Prop) : IsSystemO nc =
    (KLMRef nc ∧ KLMLeftEquiv nc ∧ KLMRightWeakening nc ∧ KLMWAnd nc ∧ KLMWOr nc ∧ KLMVCM nc) := by
  rfl
lemma isSystemO_iff {nc : PropFormula Φ → PropFormula Φ → Prop} : IsSystemO nc ↔
    KLMRef nc ∧ KLMLeftEquiv nc ∧ KLMRightWeakening nc ∧ KLMWAnd nc ∧ KLMWOr nc ∧ KLMVCM nc :=
  Iff.rfl

/-- Every cumulative consequence relation (System $\mathsf{C}$) satisfies $(\mathsf{And})$. -/
theorem IsSystemC.klmAnd {nc : PropFormula Φ → PropFormula Φ → Prop} (hC : IsSystemC nc) :
    KLMAnd nc := by
  rcases hC with ⟨hRef, _, hRW, hCut, hCM⟩
  intro φ ψ γ hφψ hφγ
  have h1 : nc (.and φ ψ) γ := hCM hφψ hφγ
  have h2 : nc (.and (.and φ ψ) γ) (.and ψ γ) :=
    hRW (hRef _) (entails_iff_eval.mpr fun v hv ↦ by simp_all)
  exact hCut (hCut h2 h1) hφψ

/-- In the presence of $(\mathsf{Left\ Equivalence})$, $(\mathsf{Or})$ implies $(\mathsf{WOr})$. -/
theorem klmWOr_of_klmOr {nc : PropFormula Φ → PropFormula Φ → Prop}
    (hLE : KLMLeftEquiv nc) (hOr : KLMOr nc) : KLMWOr nc := fun φ ψ _ h1 h2 ↦
  hLE (semEquiv_iff_eval.mpr fun v ↦ by simp; cases eval v φ <;> cases eval v ψ <;> rfl) (hOr h1 h2)

/-- In the presence of $(\mathsf{Left\ Equivalence})$, $(\mathsf{WOr})$ implies
$(\mathsf{exOr})$. -/
theorem klmExOr_of_klmWOr {nc : PropFormula Φ → PropFormula Φ → Prop}
    (hLE : KLMLeftEquiv nc) (hWOr : KLMWOr nc) : KLMExOr nc := fun φ _ h1 h2 ↦
  hWOr (hLE (show SemEquiv φ (.and .top φ) from semEquiv_iff_eval.mpr fun _ ↦ by simp) h1)
    (hLE (show SemEquiv (.neg φ) (.and .top (.neg φ)) from
      semEquiv_iff_eval.mpr fun _ ↦ by simp) h2)

end KLMRules

/-! ### Syntactic Derivability in System $\mathsf{P}$ -/

/-- Inductive derivability $\Gamma \vdash_{\mathsf{P}} \varphi \mathrel{\mid\!\sim} \psi$ in
System $\mathsf{P}$ from a set $\Gamma$ of flat conditionals. -/
inductive DerivableP {Φ : Type*} (Γ : Set (FlatConditional Φ)) :
    PropFormula Φ → PropFormula Φ → Prop where
  /-- Any premise $(\varphi, \psi) \in \Gamma$ is derivable. -/
  | premise {φ ψ : PropFormula Φ} : (φ, ψ) ∈ Γ → DerivableP Γ φ ψ
  /-- Reflexivity $(\mathsf{Ref})$. -/
  | refl (φ : PropFormula Φ) : DerivableP Γ φ φ
  /-- Left Logical Equivalence $(\mathsf{Left\ Equivalence})$. -/
  | leftEquiv {φ ψ γ : PropFormula Φ} : SemEquiv φ ψ → DerivableP Γ φ γ → DerivableP Γ ψ γ
  /-- Right Weakening $(\mathsf{Right\ Weakening})$. -/
  | rightWeakening {φ ψ γ : PropFormula Φ} : DerivableP Γ φ ψ → Entails ψ γ → DerivableP Γ φ γ
  /-- Cautious Cut $(\mathsf{Cut})$. -/
  | cut {φ β γ : PropFormula Φ} : DerivableP Γ (.and φ β) γ → DerivableP Γ φ β → DerivableP Γ φ γ
  /-- Cautious Monotonicity $(\mathsf{CM})$. -/
  | cm {φ ψ γ : PropFormula Φ} : DerivableP Γ φ ψ → DerivableP Γ φ γ → DerivableP Γ (.and φ ψ) γ
  /-- Disjunction $(\mathsf{Or})$. -/
  | or {φ ψ γ : PropFormula Φ} : DerivableP Γ φ γ → DerivableP Γ ψ γ → DerivableP Γ (.or φ ψ) γ

/-- Syntactic derivability `DerivableP Γ` satisfies all rules of System $\mathsf{C}$. -/
theorem isSystemC_derivableP {Φ : Type*} (Γ : Set (FlatConditional Φ)) :
    IsSystemC (DerivableP Γ) :=
  ⟨DerivableP.refl, fun _ _ _ h₁ h₂ ↦ DerivableP.leftEquiv h₁ h₂,
    fun _ _ _ h₁ h₂ ↦ DerivableP.rightWeakening h₁ h₂,
    fun _ _ _ h₁ h₂ ↦ DerivableP.cut h₁ h₂, fun _ _ _ h₁ h₂ ↦ DerivableP.cm h₁ h₂⟩

/-- Syntactic derivability `DerivableP Γ` satisfies all rules of System $\mathsf{P}$. -/
theorem isSystemP_derivableP {Φ : Type*} (Γ : Set (FlatConditional Φ)) :
    IsSystemP (DerivableP Γ) :=
  ⟨isSystemC_derivableP Γ, fun _ _ _ h₁ h₂ ↦ DerivableP.or h₁ h₂⟩

/-- Derived $(\mathsf{And})$ rule for `DerivableP`. -/
theorem DerivableP.and {Φ : Type*} {Γ : Set (FlatConditional Φ)} {φ ψ γ : PropFormula Φ}
    (h₁ : DerivableP Γ φ ψ) (h₂ : DerivableP Γ φ γ) : DerivableP Γ φ (.and ψ γ) :=
  (isSystemC_derivableP Γ).klmAnd h₁ h₂

/-- Every formula $\varphi$ defeasibly entails $\top$ in System $\mathsf{P}$. -/
theorem DerivableP.top_right {Φ : Type*} (Γ : Set (FlatConditional Φ)) (φ : PropFormula Φ) :
    DerivableP Γ φ .top :=
  DerivableP.rightWeakening (DerivableP.refl φ) (entails_iff_eval.mpr fun _ _ ↦ by simp)

/-- Finite list conjunction rule for `DerivableP`. -/
theorem DerivableP.conjList {Φ : Type*} {Γ : Set (FlatConditional Φ)} {φ : PropFormula Φ}
    {l : List (PropFormula Φ)} (hl : ∀ ψ ∈ l, DerivableP Γ φ ψ) :
    DerivableP Γ φ (PropositionalLogic.conjList l) := by
  induction l with
  | nil => rw [conjList_nil]; exact DerivableP.top_right Γ φ
  | cons ψ tl ih =>
    rw [conjList_cons]
    exact DerivableP.and (hl ψ List.mem_cons_self)
      (ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ))

/-- Finite-set conjunction rule for `DerivableP`. -/
theorem DerivableP.conjFinset {Φ : Type*} {Γ : Set (FlatConditional Φ)} {φ : PropFormula Φ}
    {s : Finset (PropFormula Φ)} (hs : ∀ ψ ∈ s, DerivableP Γ φ ψ) :
    DerivableP Γ φ (PropositionalLogic.conjFinset s) := by
  rw [conjFinset_def]
  exact DerivableP.conjList fun ψ hψ ↦ hs ψ (Finset.mem_toList.mp hψ)

/-! ### Shoham-Driven Acceptance Rule $\kappa_q$ and Plausibility Orders -/

/-- Lin and Kelly's Shoham-driven acceptance rule $\kappa_q(\mu)$, selecting all states $\omega$
for which every state $x$ has mass at most $q \cdot \mu(\omega)$. -/
def kappaRule {Ω : Type*} (q : ℝ) (μ : Ω → ℝ) : Set Ω := {ω : Ω | ∀ x : Ω, μ x ≤ q * μ ω}

lemma kappaRule_def {Ω : Type*} (q : ℝ) (μ : Ω → ℝ) :
    kappaRule q μ = {ω : Ω | ∀ x : Ω, μ x ≤ q * μ ω} := by rfl
lemma mem_kappaRule_iff {Ω : Type*} {q : ℝ} {μ : Ω → ℝ} {ω : Ω} :
    ω ∈ kappaRule q μ ↔ ∀ x : Ω, μ x ≤ q * μ ω := Iff.rfl

/-- Ratio-to-maximum characterization of $\kappa_q(\mu)$: when $q > 0$ and the maximum mass
$M = \max_{x \in \Omega} \mu(x)$ is strictly positive, $\omega \in \kappa_q(\mu)$ holds if and only
if $\mu(\omega) / M \ge 1 / q$. -/
theorem mem_kappaRule_iff_div_max_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q : ℝ} (hq : 0 < q)
    {μ : Ω → ℝ}
    (hmax : 0 < (Finset.univ.image μ).max' (Finset.univ_nonempty.image μ)) (ω : Ω) :
    ω ∈ kappaRule q μ ↔
      1 / q ≤ μ ω / (Finset.univ.image μ).max' (Finset.univ_nonempty.image μ) := by
  set M := (Finset.univ.image μ).max' (Finset.univ_nonempty.image μ)
  have hM_le : (∀ x : Ω, μ x ≤ q * μ ω) ↔ M ≤ q * μ ω := by rw [Finset.max'_le_iff]; simp
  rw [mem_kappaRule_iff, hM_le, le_div_iff₀ hmax, one_div_mul_eq_div, div_le_iff₀ hq, mul_comm]

/-- Ratio-to-maximum characterization of $\kappa_q(\mu)$ for any probability distribution $\mu$ and
threshold $q > 0$. -/
theorem mem_kappaRule_iff_div_max_ge_of_isProbDist {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {q : ℝ} (hq : 0 < q) (ω : Ω) :
    let _ : Nonempty Ω := hμ.nonempty
    ω ∈ kappaRule q μ ↔
      1 / q ≤ μ ω / (Finset.univ.image μ).max' (Finset.univ_nonempty.image μ) := by
  let _ : Nonempty Ω := hμ.nonempty
  obtain ⟨x₀, hx₀⟩ := hμ.exists_pos
  have hmax : 0 < (Finset.univ.image μ).max' (Finset.univ_nonempty.image μ) :=
    lt_of_lt_of_le hx₀ (Finset.le_max' _ (μ x₀) (Finset.mem_image_of_mem μ (Finset.mem_univ x₀)))
  exact mem_kappaRule_iff_div_max_ge hq hmax ω

/-- Strict plausibility relation $\omega_1 \prec_\mu \omega_2$ induced by $\mu$ and $q$, holding
when $\mu(\omega_1) > q \cdot \mu(\omega_2)$. -/
def kappaLt {Ω : Type*} (q : ℝ) (μ : Ω → ℝ) (ω₁ ω₂ : Ω) : Prop := q * μ ω₂ < μ ω₁

lemma kappaLt_def {Ω : Type*} (q : ℝ) (μ : Ω → ℝ) (ω₁ ω₂ : Ω) :
    kappaLt q μ ω₁ ω₂ = (q * μ ω₂ < μ ω₁) := by rfl
@[simp] lemma kappaLt_iff {Ω : Type*} {q : ℝ} {μ : Ω → ℝ} {ω₁ ω₂ : Ω} :
    kappaLt q μ ω₁ ω₂ ↔ q * μ ω₂ < μ ω₁ := Iff.rfl

/-- Odds-ratio characterization of `kappaLt` on positive-mass states. -/
lemma kappaLt_iff_div_gt {Ω : Type*} {q : ℝ} {μ : Ω → ℝ} {ω₁ ω₂ : Ω} (hω₂ : 0 < μ ω₂) :
    kappaLt q μ ω₁ ω₂ ↔ q < μ ω₁ / μ ω₂ := by rw [kappaLt_iff, lt_div_iff₀ hω₂]

/-- Order-minimization characterization of $\kappa_q(\mu)$: accepted states are precisely the
$\prec_\mu$-minimal states. -/
theorem kappaRule_eq_min_kappaLt {Ω : Type*} (q : ℝ) (μ : Ω → ℝ) :
    kappaRule q μ = {ω : Ω | ¬ ∃ v : Ω, kappaLt q μ v ω} := by
  ext ω; simp [mem_kappaRule_iff, not_lt]

/-- Order-restriction characterization of $\kappa_q$-induced Bayesian revision: for any probability
distribution $\mu$, threshold $q \ge 1$, and positive-probability event $X$,
$r^{\kappa_q}_\mu(X) = \min(\prec_\mu \upharpoonright X)$. -/
theorem inducedRevisionPlan_kappaRule_eq {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {q : ℝ} (hq : 1 ≤ q) {X : Set Ω} (hX : 0 < eventProb μ X) :
    inducedRevisionPlan (kappaRule q) μ X = {ω ∈ X | ¬ ∃ v ∈ X, kappaLt q μ v ω} := by
  rw [inducedRevisionPlan_of_pos (kappaRule q) hX]
  obtain ⟨x₀, hx₀X, hx₀pos⟩ := (eventProb_pos_iff_exists_pos hμ.nonneg X).mp hX
  ext ω
  simp only [mem_kappaRule_iff, Set.mem_ofPred, kappaLt_iff, not_exists, not_and, not_lt]
  refine ⟨fun h ↦ ?_, fun ⟨hωX, hmin⟩ x ↦ ?_⟩
  · have hωX : ω ∈ X := by
      by_contra hnot
      have hle := h x₀
      rw [condProbDist_of_not_mem μ hnot, mul_zero, condProbDist_of_mem μ hx₀X] at hle
      linarith [div_pos hx₀pos hX]
    refine ⟨hωX, fun v hvX ↦ ?_⟩
    have hv := h v
    rwa [condProbDist_of_mem μ hvX, condProbDist_of_mem μ hωX, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hX] at hv
  · by_cases hxX : x ∈ X
    · rw [condProbDist_of_mem μ hxX, condProbDist_of_mem μ hωX, ← mul_div_assoc,
        div_le_div_iff_of_pos_right hX]
      exact hmin x hxX
    · rw [condProbDist_of_not_mem μ hxX, condProbDist_of_mem μ hωX]
      exact mul_nonneg (by linarith) (div_nonneg (hμ.nonneg ω) hX.le)

/-! ### Soundness and Completeness of System $\mathsf{P}$ for $\kappa_q$-Models -/

private lemma satisfiesCond_kappaRule_iff {Φ Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {q : ℝ} (hq : 1 ≤ q) (val : Φ → Set Ω) (φ ψ : PropFormula Φ) :
    (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond φ ψ ↔
      ∀ ω ∈ truthSet val φ, 0 < μ ω →
        (∀ v ∈ truthSet val φ, μ v ≤ q * μ ω) → ω ∈ truthSet val ψ := by
  rw [AlphaModel.satisfiesCond_iff_inducedRevisionPlan_subset]
  set A := truthSet val φ
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg A) with hzero | hpos
  · rw [inducedRevisionPlan_of_le_zero (kappaRule q) hzero.symm.le]
    simp only [Set.empty_subset, true_iff]
    exact fun ω hωA hωpos _ ↦ by linarith [single_le_eventProb hμ.nonneg hωA, hzero]
  · rw [inducedRevisionPlan_kappaRule_eq hμ hq hpos]
    obtain ⟨v₀, hv₀A, hv₀pos⟩ := (eventProb_pos_iff_exists_pos hμ.nonneg A).mp hpos
    simp only [Set.subset_def, Set.mem_ofPred, kappaLt_iff, not_exists, not_and, not_lt, and_imp]
    refine ⟨fun h ω hωA _ hmin ↦ h ω hωA hmin, fun h ω hωA hmin ↦ h ω hωA ?_ hmin⟩
    by_contra hnp
    have hω0 : μ ω = 0 := le_antisymm (not_lt.mp hnp) (hμ.nonneg ω)
    have hle := hmin v₀ hv₀A
    rw [hω0, mul_zero] at hle
    linarith

private lemma exists_kappaMin_dominating {Ω : Type*} [Finite Ω] {μ : Ω → ℝ} {q : ℝ}
    (hq : 1 ≤ q) {A : Set Ω} {x : Ω} (hxA : x ∈ A) (hxpos : 0 < μ x) :
    ∃ ω ∈ A, 0 < μ ω ∧ μ x ≤ μ ω ∧ ∀ v ∈ A, μ v ≤ q * μ ω := by
  classical
  let _ := Fintype.ofFinite Ω
  let F : Finset Ω := Finset.univ.filter (· ∈ A)
  have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA⟩
  obtain ⟨ω, hωF, hωmax⟩ := Finset.exists_max_image F μ ⟨x, hxF⟩
  refine ⟨ω, (Finset.mem_filter.mp hωF).2, lt_of_lt_of_le hxpos (hωmax x hxF), hωmax x hxF,
    fun v hvA ↦ ?_⟩
  have hvle : μ v ≤ μ ω := hωmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvA⟩)
  have hωnn : 0 ≤ μ ω := le_trans hxpos.le (hωmax x hxF)
  linarith [le_mul_of_one_le_left hωnn hq]

/-- Every probabilistic $\kappa_q$-model on a finite state space ($q \ge 1$) validates all
inference rules of System $\mathsf{P}$. -/
theorem isSystemP_satisfiesCond_kappaRule {Φ Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {q : ℝ} (hq : 1 ≤ q) (val : Φ → Set Ω) :
    IsSystemP (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro φ; rw [satisfiesCond_kappaRule_iff hμ hq]; exact fun _ hω _ _ ↦ hω
  · intro φ ψ γ heq hφ
    rw [satisfiesCond_kappaRule_iff hμ hq] at hφ ⊢; rwa [← heq.truthSet_eq val]
  · intro φ ψ γ hφ hent
    rw [satisfiesCond_kappaRule_iff hμ hq] at hφ ⊢
    exact fun ω hωA hpos hmin ↦ hent.truthSet_subset val (hφ ω hωA hpos hmin)
  · intro φ β γ h1 h2
    rw [satisfiesCond_kappaRule_iff hμ hq] at h1 h2 ⊢
    exact fun ω hωφ hpos hmin ↦ h1 ω ⟨hωφ, h2 ω hωφ hpos hmin⟩ hpos fun v hv ↦ hmin v hv.1
  · intro φ ψ γ h1 h2
    rw [satisfiesCond_kappaRule_iff hμ hq] at h1 h2 ⊢
    refine fun ω hω hpos hmin ↦ h2 ω hω.1 hpos fun x hxφ ↦ ?_
    rcases le_or_gt (μ x) 0 with hxle | hxpos
    · exact hxle.trans (mul_nonneg (by linarith) hpos.le)
    · obtain ⟨u, huφ, hupos, hxle, humin⟩ := exists_kappaMin_dominating hq hxφ hxpos
      exact hxle.trans (hmin u ⟨huφ, h1 u huφ hupos humin⟩)
  · intro φ ψ γ h1 h2
    rw [satisfiesCond_kappaRule_iff hμ hq] at h1 h2 ⊢
    intro ω hω hpos hmin
    rcases hω with hωφ | hωψ
    · exact h1 ω hωφ hpos fun v hv ↦ hmin v (Or.inl hv)
    · exact h2 ω hωψ hpos fun v hv ↦ hmin v (Or.inr hv)

/-- Soundness of System $\mathsf{P}$ on arbitrary finite $\kappa_q$-models ($q \ge 1$). -/
theorem derivableP_sound_kappaRule {Φ Ω : Type*} [Fintype Ω] {Γ : Set (FlatConditional Φ)}
    {φ ψ : PropFormula Φ} (hderiv : DerivableP Γ φ ψ) {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {q : ℝ} (hq : 1 ≤ q) (val : Φ → Set Ω)
    (hΓ : ∀ c ∈ Γ, (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond c.1 c.2) :
    (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond φ ψ := by
  rcases isSystemP_satisfiesCond_kappaRule hμ hq val with ⟨⟨hRef, hLE, hRW, hCut, hCM⟩, hOr⟩
  induction hderiv with
  | premise hc => exact hΓ _ hc
  | refl θ => exact hRef θ
  | leftEquiv heq _ ih => exact hLE heq ih
  | rightWeakening _ hent ih => exact hRW ih hent
  | cut _ _ ih₁ ih₂ => exact hCut ih₁ ih₂
  | cm _ _ ih₁ ih₂ => exact hCM ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact hOr ih₁ ih₂

/-- Semantic consequence $\Gamma \vDash_{\mathcal{K}} \varphi \mathrel{\mid\!\sim} \psi$ across
all finite probabilistic $\kappa_q$-models ($q \ge 1$). -/
def ValidInKappaModels {Φ : Type*} (Γ : Finset (FlatConditional Φ))
    (φ ψ : PropFormula Φ) : Prop :=
  ∀ (n : ℕ) (μ : Fin n → ℝ) (hμ : IsProbDist μ) (q : ℝ), 1 ≤ q →
    ∀ (val : Φ → Set (Fin n)),
      (∀ c ∈ Γ, (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond c.1 c.2) →
      (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond φ ψ

lemma validInKappaModels_def {Φ : Type*} (Γ : Finset (FlatConditional Φ))
    (φ ψ : PropFormula Φ) : ValidInKappaModels Γ φ ψ =
      ∀ (n : ℕ) (μ : Fin n → ℝ) (hμ : IsProbDist μ) (q : ℝ), 1 ≤ q →
        ∀ (val : Φ → Set (Fin n)),
          (∀ c ∈ Γ, (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond c.1 c.2) →
          (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond φ ψ := by rfl

lemma validInKappaModels_iff {Φ : Type*} {Γ : Finset (FlatConditional Φ)}
    {φ ψ : PropFormula Φ} : ValidInKappaModels Γ φ ψ ↔
      ∀ (n : ℕ) (μ : Fin n → ℝ) (hμ : IsProbDist μ) (q : ℝ), 1 ≤ q →
        ∀ (val : Φ → Set (Fin n)),
          (∀ c ∈ Γ, (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond c.1 c.2) →
          (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond φ ψ := Iff.rfl

/-! ### Ordered Valuation Chains and Completeness Proof -/

private inductive ValuationChain {Φ : Type*} (φ₀ ψ₀ : PropFormula Φ) :
    Set (FlatConditional Φ) → List (Φ → Bool) → Prop where
  | single (S : Set (FlatConditional Φ)) (v : Φ → Bool) :
      eval v φ₀ = true → eval v ψ₀ = false →
      (∀ c ∈ S, eval v c.1 = true → eval v c.2 = true) →
      ValuationChain φ₀ ψ₀ S [v]
  | cons (S S' : Set (FlatConditional Φ)) (v : Φ → Bool) (L : List (Φ → Bool)) :
      eval v φ₀ = false →
      (∀ c ∈ S, eval v c.1 = true → eval v c.2 = true) →
      (∀ c ∈ S, eval v c.1 = false → c ∈ S') →
      ValuationChain φ₀ ψ₀ S' L →
      ValuationChain φ₀ ψ₀ S (v :: L)

private lemma ValuationChain.length_pos {Φ : Type*} {φ₀ ψ₀ : PropFormula Φ}
    {S : Set (FlatConditional Φ)} {L : List (Φ → Bool)} (hL : ValuationChain φ₀ ψ₀ S L) :
    0 < L.length := by cases hL <;> simp

private lemma ValuationChain.eval_phi_iff_last {Φ : Type*} {φ₀ ψ₀ : PropFormula Φ}
    {S : Set (FlatConditional Φ)} {L : List (Φ → Bool)} (hL : ValuationChain φ₀ ψ₀ S L)
    (i : Fin L.length) : eval L[i] φ₀ = true ↔ i.1 + 1 = L.length := by
  induction hL with
  | single _ _ hφ _ _ =>
    rcases i with ⟨k, hk⟩; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simpa using hφ
  | cons _ _ v tl hv _ _ htl ih =>
    have hlen : 0 < tl.length := htl.length_pos
    rcases i with ⟨_ | k, hk⟩
    · change eval v φ₀ = true ↔ 0 + 1 = tl.length + 1; rw [hv]; simp [hlen.ne']
    · simpa using ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private lemma ValuationChain.eval_psi_of_last {Φ : Type*} {φ₀ ψ₀ : PropFormula Φ}
    {S : Set (FlatConditional Φ)} {L : List (Φ → Bool)} (hL : ValuationChain φ₀ ψ₀ S L)
    (i : Fin L.length) (hi : i.1 + 1 = L.length) : eval L[i] ψ₀ = false := by
  induction hL with
  | single _ _ _ hψ _ =>
    rcases i with ⟨k, hk⟩; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact hψ
  | cons _ _ _ tl _ _ _ htl ih =>
    have hlen : 0 < tl.length := htl.length_pos
    rcases i with ⟨_ | k, hk⟩
    · change 0 + 1 = tl.length + 1 at hi; omega
    · exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (Nat.add_right_cancel hi)

private lemma ValuationChain.first_true_consequent {Φ : Type*} {φ₀ ψ₀ : PropFormula Φ}
    {S : Set (FlatConditional Φ)} {L : List (Φ → Bool)} (hL : ValuationChain φ₀ ψ₀ S L)
    {c : FlatConditional Φ} (hc : c ∈ S) (i : Fin L.length) (hi : eval L[i] c.1 = true)
    (hfirst : ∀ j : Fin L.length, j.1 < i.1 → eval L[j] c.1 = false) :
    eval L[i] c.2 = true := by
  induction hL with
  | single _ _ _ _ hcS =>
    rcases i with ⟨k, hk⟩; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact hcS c hc hi
  | cons _ _ v _ _ hv_true hv_false _ ih =>
    rcases i with ⟨_ | k, hk⟩
    · exact hv_true c hc hi
    · exact ih (hv_false c hc (hfirst ⟨0, by simp⟩ (Nat.zero_lt_succ k)))
        ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hi fun j hj ↦
        hfirst ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_lt_succ hj)

private lemma exists_kappaCountermodel_of_chain {Φ : Type*} {φ₀ ψ₀ : PropFormula Φ}
    {Γ : Finset (FlatConditional Φ)} {L : List (Φ → Bool)}
    (hL : ValuationChain φ₀ ψ₀ (Γ : Set (FlatConditional Φ)) L) (q : ℝ) (hq : 1 ≤ q) :
    ∃ (n : ℕ) (μ : Fin n → ℝ) (hμ : IsProbDist μ) (val : Φ → Set (Fin n)),
      (∀ c ∈ Γ, (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond c.1 c.2) ∧
      ¬ (AlphaModel.mk μ hμ val (kappaRule q)).SatisfiesCond φ₀ ψ₀ := by
  classical
  let n := L.length
  have hn : 0 < n := hL.length_pos
  let w : Fin n → ℝ := fun i ↦ (q + 1) ^ (n - 1 - i.1)
  have hw_pos : ∀ i : Fin n, 0 < w i := fun _ ↦ pow_pos (by linarith) _
  let Z : ℝ := ∑ i : Fin n, w i
  have hZ_pos : 0 < Z := lt_of_lt_of_le (hw_pos ⟨0, hn⟩)
    (Finset.single_le_sum (fun j _ ↦ (hw_pos j).le) (Finset.mem_univ _))
  let μ : Fin n → ℝ := fun i ↦ w i / Z
  have hμ_pos : ∀ i : Fin n, 0 < μ i := fun i ↦ div_pos (hw_pos i) hZ_pos
  have hμ : IsProbDist μ :=
    isProbDist_iff.mpr ⟨fun i ↦ (hμ_pos i).le, by rw [← Finset.sum_div, div_self hZ_pos.ne']⟩
  let val : Φ → Set (Fin n) := fun p ↦ {i : Fin n | L[i] p = true}
  have hvalAt : ∀ i : Fin n, valAt val i = L[i] := fun i ↦ by
    funext p; exact Bool.eq_iff_iff.mpr (by simp [val])
  have hmem_ts : ∀ (i : Fin n) (θ : PropFormula Φ), i ∈ truthSet val θ ↔ eval L[i] θ = true := by
    intro i θ; rw [mem_truthSet_iff_eval, hvalAt i]
  have hdom : ∀ i j : Fin n, i.1 < j.1 → q * μ j < μ i := by
    intro i j hij
    have hj_lt : j.1 < n := j.2
    let d : ℕ := n - 1 - i.1 - (n - 1 - j.1 + 1)
    have hexp : n - 1 - i.1 = d + (n - 1 - j.1 + 1) := by omega
    set P : ℝ := (q + 1) ^ (n - 1 - j.1)
    set Q : ℝ := (q + 1) ^ d
    have hP_pos : 0 < P := pow_pos (by linarith) _
    have hQ_ge : 1 ≤ Q := one_le_pow₀ (by linarith)
    have hQP : P * (q + 1) ≤ Q * (P * (q + 1)) :=
      le_mul_of_one_le_left (mul_nonneg hP_pos.le (by linarith)) hQ_ge
    have hlin : q * P + P = P * (q + 1) := by ring
    have hw_lt : q * w j < w i := by
      change q * P < (q + 1) ^ (n - 1 - i.1)
      rw [hexp, pow_add, pow_succ]
      change q * P < Q * (P * (q + 1))
      linarith
    calc q * μ j = (q * w j) / Z := (mul_div_assoc q (w j) Z).symm
      _ < w i / Z := div_lt_div_of_pos_right hw_lt hZ_pos
  refine ⟨n, μ, hμ, val, fun c hcΓ ↦ ?_, ?_⟩
  · rw [satisfiesCond_kappaRule_iff hμ hq]
    intro ω hω1 _ hmin
    let F : Finset (Fin n) := Finset.univ.filter fun j ↦ eval L[j] c.1 = true
    have hωF : ω ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (hmem_ts ω c.1).mp hω1⟩
    let i₀ : Fin n := F.min' ⟨ω, hωF⟩
    have hi₀1 : eval L[i₀] c.1 = true := (Finset.mem_filter.mp (Finset.min'_mem F ⟨ω, hωF⟩)).2
    have h_eq : i₀ = ω := by
      rcases lt_or_eq_of_le (Finset.min'_le F ω hωF) with hlt | heq
      · exact absurd (hdom i₀ ω hlt) (not_lt.mpr (hmin i₀ ((hmem_ts i₀ c.1).mpr hi₀1)))
      · exact heq
    have hfirst : ∀ j : Fin n, j.1 < i₀.1 → eval L[j] c.1 = false := fun j hj ↦ by
      cases hjeval : eval L[j] c.1
      · rfl
      · exact absurd (Finset.min'_le F j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjeval⟩))
          (not_le_of_gt hj)
    rw [← h_eq, hmem_ts]
    exact hL.first_true_consequent hcΓ i₀ hi₀1 hfirst
  · rw [satisfiesCond_kappaRule_iff hμ hq]
    push Not
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hilast : ilast.1 + 1 = n := Nat.sub_add_cancel hn
    refine ⟨ilast, (hmem_ts ilast φ₀).mpr ((hL.eval_phi_iff_last ilast).mpr hilast),
      hμ_pos ilast, fun v hv ↦ ?_, ?_⟩
    · have hv_eq : v = ilast := by
        ext; have hv1 := (hL.eval_phi_iff_last v).mp ((hmem_ts v φ₀).mp hv); omega
      rw [hv_eq]
      exact le_mul_of_one_le_left (hμ_pos ilast).le hq
    · rw [hmem_ts, hL.eval_psi_of_last ilast hilast]; decide

private lemma derivableP_or_chain {Φ : Type*} (Γ : Finset (FlatConditional Φ))
    (φ₀ ψ₀ : PropFormula Φ) :
    ∀ (k : ℕ) (Δ : Finset (FlatConditional Φ)), Δ ⊆ Γ → Δ.card = k →
      DerivableP (Γ : Set (FlatConditional Φ)) φ₀ ψ₀ ∨
        ∃ L : List (Φ → Bool), ValuationChain φ₀ ψ₀ (Δ : Set (FlatConditional Φ)) L := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Δ hΔΓ hcard
    by_cases ha : ∃ v : Φ → Bool, eval v φ₀ = true ∧ eval v ψ₀ = false ∧
        ∀ c ∈ Δ, eval v c.1 = true → eval v c.2 = true
    · obtain ⟨v, hvφ, hvψ, hvc⟩ := ha
      exact Or.inr ⟨[v], ValuationChain.single _ v hvφ hvψ hvc⟩
    · by_cases hb : ∃ v : Φ → Bool, eval v φ₀ = false ∧
          (∀ c ∈ Δ, eval v c.1 = true → eval v c.2 = true) ∧ ∃ c ∈ Δ, eval v c.1 = true
      · obtain ⟨v, hvφ, hvc, c₀, hc₀Δ, hc₀1⟩ := hb
        let Δ' : Finset (FlatConditional Φ) := Δ.filter fun c ↦ !eval v c.1
        have hΔ'Δ : Δ' ⊆ Δ := Finset.filter_subset _ Δ
        have hc₀_not : c₀ ∉ Δ' := by simp [Δ', hc₀1]
        have hlt : Δ'.card < k := hcard ▸ Finset.card_lt_card
          (ssubset_iff_subset_not_subset.mpr ⟨hΔ'Δ, fun hsub ↦ hc₀_not (hsub hc₀Δ)⟩)
        rcases ih Δ'.card hlt Δ' (hΔ'Δ.trans hΔΓ) rfl with hderiv | ⟨L, hL⟩
        · exact Or.inl hderiv
        · exact Or.inr ⟨v :: L, ValuationChain.cons _ _ v L hvφ hvc
            (fun c hc hfalse ↦ Finset.mem_filter.mpr ⟨hc, by simp [hfalse]⟩) hL⟩
      · refine Or.inl ?_
        let D : PropFormula Φ := .or φ₀ (disjFinset (Δ.image Prod.fst))
        let mat : FlatConditional Φ → PropFormula Φ := fun c ↦ .neg (.and c.1 (.neg c.2))
        let G : PropFormula Φ := conjFinset (Δ.image mat)
        have hD_each : ∀ c ∈ Δ, DerivableP (Γ : Set (FlatConditional Φ)) D (mat c) := fun c hcΔ ↦ by
          have hc_mat : DerivableP (Γ : Set (FlatConditional Φ)) c.1 (mat c) :=
            DerivableP.rightWeakening (DerivableP.premise (hΔΓ hcΔ))
              (entails_iff_eval.mpr fun v hv ↦ by simp [mat, hv])
          have heq_pos : SemEquiv c.1 (.and D c.1) := semEquiv_iff_eval.mpr fun v ↦ by
            cases hc1 : eval v c.1
            · simp [hc1]
            · have hdisj : eval v (disjFinset (Δ.image Prod.fst)) = true :=
                (eval_disjFinset_eq_true_iff v _).mpr
                  ⟨c.1, Finset.mem_image_of_mem Prod.fst hcΔ, hc1⟩
              simp [D, hc1, hdisj]
          have h_neg : DerivableP (Γ : Set (FlatConditional Φ)) (.and D (.neg c.1)) (mat c) :=
            DerivableP.rightWeakening (DerivableP.refl _) (entails_iff_eval.mpr fun v hv ↦ by
              simp only [eval_and, eval_neg, Bool.and_eq_true, Bool.not_eq_true'] at hv
              simp [mat, hv.2])
          have heq_or : SemEquiv (.or (.and D c.1) (.and D (.neg c.1))) D :=
            semEquiv_iff_eval.mpr fun v ↦ by simp; cases eval v D <;> cases eval v c.1 <;> rfl
          exact DerivableP.leftEquiv heq_or (DerivableP.or (DerivableP.leftEquiv heq_pos hc_mat)
            h_neg)
        have hDG : DerivableP (Γ : Set (FlatConditional Φ)) D G :=
          DerivableP.conjFinset fun θ hθ ↦ by
            rcases Finset.mem_image.mp hθ with ⟨c, hcΔ, rfl⟩; exact hD_each c hcΔ
        have hDDG : DerivableP (Γ : Set (FlatConditional Φ)) D (.and D G) :=
          DerivableP.and (DerivableP.refl D) hDG
        have h_eval_c : ∀ v : Φ → Bool, eval v G = true →
            ∀ c ∈ Δ, eval v c.1 = true → eval v c.2 = true := fun v hvG c hcΔ hc1 ↦ by
          have hm := (eval_conjFinset_eq_true_iff v _).mp hvG (mat c)
            (Finset.mem_image_of_mem mat hcΔ)
          cases hc2 : eval v c.2 <;> simp [mat, hc1, hc2] at hm ⊢
        have hent_phi : Entails (.and D G) φ₀ := entails_iff_eval.mpr fun v hv ↦ by
          simp only [eval_and, Bool.and_eq_true] at hv
          cases hvφ : eval v φ₀
          · exfalso
            simp only [D, eval_or, hvφ, Bool.false_or, eval_disjFinset_eq_true_iff] at hv
            obtain ⟨_, hθ, hvθ⟩ := hv.1
            obtain ⟨c, hcΔ, rfl⟩ := Finset.mem_image.mp hθ
            exact hb ⟨v, hvφ, h_eval_c v hv.2, c, hcΔ, hvθ⟩
          · rfl
        have hent_psi : Entails (.and D G) ψ₀ := entails_iff_eval.mpr fun v hv ↦ by
          have hvφ : eval v φ₀ = true := entails_iff_eval.mp hent_phi v hv
          simp only [eval_and, Bool.and_eq_true] at hv
          cases hvψ : eval v ψ₀
          · exact absurd ⟨v, hvφ, hvψ, h_eval_c v hv.2⟩ ha
          · rfl
        have heq_Dphi : SemEquiv (.and D φ₀) φ₀ :=
          semEquiv_iff_eval.mpr fun v ↦ by simp [D]; cases eval v φ₀ <;> simp
        exact DerivableP.leftEquiv heq_Dphi
          (DerivableP.cm (DerivableP.rightWeakening hDDG hent_phi)
            (DerivableP.rightWeakening hDDG hent_psi))

/-- System $\mathsf{P}$ soundness and completeness: a flat conditional
$\varphi_0 \mathrel{\mid\!\sim} \psi_0$ is syntactically derivable in System $\mathsf{P}$ from a
finite premise set $\Gamma$ if and only if it is semantically valid across the class of all
probabilistic $\kappa_q$-models ($q \ge 1$). -/
theorem derivableP_iff_validInKappaModels {Φ : Type*} (Γ : Finset (FlatConditional Φ))
    (φ₀ ψ₀ : PropFormula Φ) :
    DerivableP (Γ : Set (FlatConditional Φ)) φ₀ ψ₀ ↔ ValidInKappaModels Γ φ₀ ψ₀ := by
  refine ⟨fun hderiv n μ hμ q hq val hΓ ↦ derivableP_sound_kappaRule hderiv hμ hq val hΓ,
    fun hval ↦ ?_⟩
  rcases derivableP_or_chain Γ φ₀ ψ₀ Γ.card Γ Finset.Subset.rfl rfl with hderiv | ⟨L, hL⟩
  · exact hderiv
  · obtain ⟨n, μ, hμ, val, hΓ_sat, hnot_sat⟩ := exists_kappaCountermodel_of_chain hL 1 le_rfl
    exact absurd (hval n μ hμ 1 le_rfl val hΓ_sat) hnot_sat

end Papers.arxiv_2509_02495
