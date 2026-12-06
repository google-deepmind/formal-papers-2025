module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norihiro Kamide, "Unified Gentzen Approach
   to Connexive Logics over Wansing's C", arXiv:2501.00498, https://arxiv.org/abs/2501.00498,
   DOI: https://doi.org/10.4204/EPTCS.415.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00498.Syntax

/-!
# Gentzen-Style Natural Deduction Systems and Reduction Relation for Connexive Logics

Capture-free locally-nameless natural deduction systems $\mathrm{NJ}^+$, $\mathrm{nC}$,
$\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$ over Wansing's basic connexive logic
$\mathrm{C}$, together with open-assumption tracking (`oa`), normality (`isNormal`, `IsNormal`),
capture-free context lifting and substitution (`insertCtxAt`, `liftPrefix`, `substBoundAt`,
`substOpen`, `abstractOpen`), elimination frames (`ElimFrame`), and the Prawitz-style reduction
relation `Reduces` ($\gg$).

## Main declarations

- `Papers.arxiv_2501_00498.NatDedSystem`: selector for $\mathrm{NJ}^+$, $\mathrm{nC}$,
  $\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$, with rule-availability predicates
  `hasNeg`, `hasEM`, `hasGEM` and sequent-calculus correspondence `toSeqSystem`.
- `Papers.arxiv_2501_00498.NDeriv`, `Papers.arxiv_2501_00498.NatDedProves`: capture-free
  De Bruijn natural deduction derivations and provability with zero open assumptions.
- `Papers.arxiv_2501_00498.NDeriv.oa`, `Papers.arxiv_2501_00498.NDeriv.isIntroOrElimSplit`,
  `Papers.arxiv_2501_00498.NDeriv.isNormal`, `Papers.arxiv_2501_00498.NDeriv.IsNormal`:
  open assumptions, maximum-formula heads, and normality predicate.
- `Papers.arxiv_2501_00498.NDeriv.insertCtxAt`, `Papers.arxiv_2501_00498.NDeriv.liftPrefix`,
  `Papers.arxiv_2501_00498.NDeriv.substBoundAt`, `Papers.arxiv_2501_00498.NDeriv.substOpen`,
  `Papers.arxiv_2501_00498.NDeriv.abstractOpen`: capture-free structural operations.
- `Papers.arxiv_2501_00498.ElimFrame`, `Papers.arxiv_2501_00498.Reduces`,
  `Papers.arxiv_2501_00498.exists_reduces_iff_not_isNormal`: reduction relation $\gg$,
  open-assumption inclusion under reduction, and characterization of normal derivations.

## Source correspondence

- `connexive-logics-EPTCS.tex` (`arXiv:2501.00498`, Section 3 `c3-natural-deduction-section`):
  `natural-deduction-definition` ($\mathrm{NJ}^+$, $\mathrm{nC}$, $\mathrm{nC3}$, $\mathrm{nMC}$,
  $\mathrm{nCN}$), Definitions 3.3 and 3.5 (introduction/elimination rules, `oa`, provability,
  maximum formulas, and normality), and `nc-family-reduction` (reduction relation $\gg$).

## Formalization Notes

No discrepancies affect the definitions in Section 3 (while vacuous discharge in $(\to\mathrm{I})$
and $(\sim\!\to\mathrm{I})$ causes open-assumption inclusion rather than equality under
$\beta$-reduction in $\mathrm{nC}$).
-/

public section

namespace Papers.arxiv_2501_00498

universe u

/-! ### Natural Deduction System Selector -/

/-- Gentzen-style natural deduction systems: positive intuitionistic $\mathrm{NJ}^+$ and the
connexive family $\mathrm{nC}$, $\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$. -/
inductive NatDedSystem : Type
  /-- Positive intuitionistic natural deduction system $\mathrm{NJ}^+$. -/
  | njPlus
  /-- Basic connexive natural deduction system $\mathrm{nC}$. -/
  | nC
  /-- Connexive natural deduction system $\mathrm{nC3} = \mathrm{nC} + (\mathrm{EM})$. -/
  | nC3
  /-- Material connexive natural deduction system $\mathrm{nMC} = \mathrm{nC} + (\mathrm{GEM})$. -/
  | nMC
  /-- Cantwell's connexive natural deduction system
  $\mathrm{nCN} = \mathrm{nC3} + (\mathrm{GEM})$. -/
  | nCN
  deriving DecidableEq, Repr

namespace NatDedSystem

/-- Whether connexive negation rules are enabled in `L : NatDedSystem`. -/
@[expose] def hasNeg : NatDedSystem → Bool
  | njPlus => false
  | nC | nC3 | nMC | nCN => true

/-- Whether the excluded middle rule `(EM)` is enabled in `L : NatDedSystem`. -/
@[expose] def hasEM : NatDedSystem → Bool
  | nC3 | nCN => true
  | njPlus | nC | nMC => false

/-- Whether the generalized excluded middle rule `(GEM)` is enabled in `L : NatDedSystem`. -/
@[expose] def hasGEM : NatDedSystem → Bool
  | nMC | nCN => true
  | njPlus | nC | nC3 => false

/-- Companion Gentzen sequent calculus corresponding to `L : NatDedSystem` for the embedding
between natural deduction and cut-free sequent derivations. -/
@[expose] def toSeqSystem : NatDedSystem → SeqSystem
  | njPlus => .sC
  | nC => .sC
  | nC3 => .sC3
  | nMC => .sMCStar
  | nCN => .sCNStar

@[simp] lemma hasNeg_njPlus : njPlus.hasNeg = false := rfl
@[simp] lemma hasNeg_nC : nC.hasNeg = true := rfl
@[simp] lemma hasNeg_nC3 : nC3.hasNeg = true := rfl
@[simp] lemma hasNeg_nMC : nMC.hasNeg = true := rfl
@[simp] lemma hasNeg_nCN : nCN.hasNeg = true := rfl

@[simp] lemma hasEM_njPlus : njPlus.hasEM = false := rfl
@[simp] lemma hasEM_nC : nC.hasEM = false := rfl
@[simp] lemma hasEM_nC3 : nC3.hasEM = true := rfl
@[simp] lemma hasEM_nMC : nMC.hasEM = false := rfl
@[simp] lemma hasEM_nCN : nCN.hasEM = true := rfl

@[simp] lemma hasGEM_njPlus : njPlus.hasGEM = false := rfl
@[simp] lemma hasGEM_nC : nC.hasGEM = false := rfl
@[simp] lemma hasGEM_nC3 : nC3.hasGEM = false := rfl
@[simp] lemma hasGEM_nMC : nMC.hasGEM = true := rfl
@[simp] lemma hasGEM_nCN : nCN.hasGEM = true := rfl

@[simp] lemma toSeqSystem_njPlus : njPlus.toSeqSystem = .sC := rfl
@[simp] lemma toSeqSystem_nC : nC.toSeqSystem = .sC := rfl
@[simp] lemma toSeqSystem_nC3 : nC3.toSeqSystem = .sC3 := rfl
@[simp] lemma toSeqSystem_nMC : nMC.toSeqSystem = .sMCStar := rfl
@[simp] lemma toSeqSystem_nCN : nCN.toSeqSystem = .sCNStar := rfl

@[simp] lemma hasExMiddle_toSeqSystem (L : NatDedSystem) :
    L.toSeqSystem.hasExMiddle = L.hasEM := by cases L <;> rfl
@[simp] lemma hasGExMiddle_toSeqSystem (L : NatDedSystem) :
    L.toSeqSystem.hasGExMiddle = L.hasGEM := by cases L <;> rfl
@[simp] lemma hasPeirce_toSeqSystem (L : NatDedSystem) :
    L.toSeqSystem.hasPeirce = false := by cases L <;> rfl

end NatDedSystem

/-! ### Capture-Free Natural Deduction Derivations -/

/-- Locally-nameless Gentzen-style natural deduction derivations in `L : NatDedSystem`. Open
assumptions are represented by `assume`, while assumptions discharged by an enclosing binder are
represented by De Bruijn indices `bound i` into the bound context `Γ : List (Formula α)`. -/
inductive NDeriv {α : Type u} [DecidableEq α] (L : NatDedSystem) :
    List (Formula α) → Formula α → Type u
  /-- Open assumption leaf `φ`. -/
  | assume (φ : Formula α) {Γ : List (Formula α)} : NDeriv L Γ φ
  /-- Bound (discharged) assumption leaf referencing `Γ.get i`. -/
  | bound {Γ : List (Formula α)} (i : Fin Γ.length) : NDeriv L Γ (Γ.get i)
  /-- Implication introduction `(→I)`. -/
  | impI (φ ψ : Formula α) {Γ} : NDeriv L (φ :: Γ) ψ → NDeriv L Γ (.imp φ ψ)
  /-- Implication elimination `(→E)`. -/
  | impE {φ ψ Γ} : NDeriv L Γ (.imp φ ψ) → NDeriv L Γ φ → NDeriv L Γ ψ
  /-- Conjunction introduction `(∧I)`. -/
  | andI {φ ψ Γ} : NDeriv L Γ φ → NDeriv L Γ ψ → NDeriv L Γ (.and φ ψ)
  /-- First conjunction elimination `(∧E1)`. -/
  | andE1 {φ ψ Γ} : NDeriv L Γ (.and φ ψ) → NDeriv L Γ φ
  /-- Second conjunction elimination `(∧E2)`. -/
  | andE2 {φ ψ Γ} : NDeriv L Γ (.and φ ψ) → NDeriv L Γ ψ
  /-- First disjunction introduction `(∨I1)`. -/
  | orI1 {φ Γ} (ψ : Formula α) : NDeriv L Γ φ → NDeriv L Γ (.or φ ψ)
  /-- Second disjunction introduction `(∨I2)`. -/
  | orI2 (φ : Formula α) {ψ Γ} : NDeriv L Γ ψ → NDeriv L Γ (.or φ ψ)
  /-- Disjunction elimination `(∨E)`. -/
  | orE {φ ψ γ Γ} :
      NDeriv L Γ (.or φ ψ) → NDeriv L (φ :: Γ) γ → NDeriv L (ψ :: Γ) γ → NDeriv L Γ γ
  /-- Double negation introduction `(∼∼I)`. -/
  | cnegCnegI (hNeg : L.hasNeg = true) {φ Γ} : NDeriv L Γ φ → NDeriv L Γ (.cneg (.cneg φ))
  /-- Double negation elimination `(∼∼E)`. -/
  | cnegCnegE (hNeg : L.hasNeg = true) {φ Γ} : NDeriv L Γ (.cneg (.cneg φ)) → NDeriv L Γ φ
  /-- Negated implication introduction `(∼→I)`. -/
  | cnegImpI (hNeg : L.hasNeg = true) (φ ψ : Formula α) {Γ} :
      NDeriv L (φ :: Γ) (.cneg ψ) → NDeriv L Γ (.cneg (.imp φ ψ))
  /-- Negated implication elimination `(∼→E)`. -/
  | cnegImpE (hNeg : L.hasNeg = true) {φ ψ Γ} :
      NDeriv L Γ (.cneg (.imp φ ψ)) → NDeriv L Γ φ → NDeriv L Γ (.cneg ψ)
  /-- First negated conjunction introduction `(∼∧I1)`. -/
  | cnegAndI1 (hNeg : L.hasNeg = true) {φ Γ} (ψ : Formula α) :
      NDeriv L Γ (.cneg φ) → NDeriv L Γ (.cneg (.and φ ψ))
  /-- Second negated conjunction introduction `(∼∧I2)`. -/
  | cnegAndI2 (hNeg : L.hasNeg = true) (φ : Formula α) {ψ Γ} :
      NDeriv L Γ (.cneg ψ) → NDeriv L Γ (.cneg (.and φ ψ))
  /-- Negated conjunction elimination `(∼∧E)`. -/
  | cnegAndE (hNeg : L.hasNeg = true) {φ ψ γ Γ} :
      NDeriv L Γ (.cneg (.and φ ψ)) → NDeriv L (.cneg φ :: Γ) γ →
      NDeriv L (.cneg ψ :: Γ) γ → NDeriv L Γ γ
  /-- Negated disjunction introduction `(∼∨I)`. -/
  | cnegOrI (hNeg : L.hasNeg = true) {φ ψ Γ} :
      NDeriv L Γ (.cneg φ) → NDeriv L Γ (.cneg ψ) → NDeriv L Γ (.cneg (.or φ ψ))
  /-- First negated disjunction elimination `(∼∨E1)`. -/
  | cnegOrE1 (hNeg : L.hasNeg = true) {φ ψ Γ} :
      NDeriv L Γ (.cneg (.or φ ψ)) → NDeriv L Γ (.cneg φ)
  /-- Second negated disjunction elimination `(∼∨E2)`. -/
  | cnegOrE2 (hNeg : L.hasNeg = true) {φ ψ Γ} :
      NDeriv L Γ (.cneg (.or φ ψ)) → NDeriv L Γ (.cneg ψ)
  /-- Excluded middle rule `(EM)`. -/
  | emRule (hEM : L.hasEM = true) (φ : Formula α) {γ Γ} :
      NDeriv L (.cneg φ :: Γ) γ → NDeriv L (φ :: Γ) γ → NDeriv L Γ γ
  /-- Generalized excluded middle rule `(GEM)`. -/
  | gemRule (hGEM : L.hasGEM = true) (φ ψ : Formula α) {γ Γ} :
      NDeriv L (.imp φ ψ :: Γ) γ → NDeriv L (φ :: Γ) γ → NDeriv L Γ γ

namespace NDeriv

variable {α : Type u} [DecidableEq α] {L : NatDedSystem}

/-- Equality transport on the bound context of `NDeriv`. -/
@[expose] def castCtx {Γ₁ Γ₂ : List (Formula α)} {φ : Formula α} (h : Γ₁ = Γ₂)
    (d : NDeriv L Γ₁ φ) : NDeriv L Γ₂ φ :=
  h ▸ d

/-- Equality transport on the end-formula of `NDeriv`. -/
@[expose] def castFormula {Γ : List (Formula α)} {φ₁ φ₂ : Formula α} (h : φ₁ = φ₂)
    (d : NDeriv L Γ φ₁) : NDeriv L Γ φ₂ :=
  h ▸ d

@[simp] lemma castCtx_rfl {Γ : List (Formula α)} {φ : Formula α} (d : NDeriv L Γ φ) :
    d.castCtx rfl = d := rfl

@[simp] lemma castFormula_rfl {Γ : List (Formula α)} {φ : Formula α} (d : NDeriv L Γ φ) :
    d.castFormula rfl = d := rfl

/-! ### Open Assumptions, Provability, and Normality -/

/-- Finite set `oa(d)` of open assumptions occurring in a natural deduction derivation `d`. -/
@[expose] def oa : ∀ {Γ : List (Formula α)} {φ : Formula α}, NDeriv L Γ φ → Finset (Formula α)
  | _, _, .assume φ => {φ}
  | _, _, .bound _ => ∅
  | _, _, .impI _ _ d => d.oa
  | _, _, .impE d₁ d₂ => d₁.oa ∪ d₂.oa
  | _, _, .andI d₁ d₂ => d₁.oa ∪ d₂.oa
  | _, _, .andE1 d => d.oa
  | _, _, .andE2 d => d.oa
  | _, _, .orI1 _ d => d.oa
  | _, _, .orI2 _ d => d.oa
  | _, _, .orE d₁ d₂ d₃ => d₁.oa ∪ d₂.oa ∪ d₃.oa
  | _, _, .cnegCnegI _ d => d.oa
  | _, _, .cnegCnegE _ d => d.oa
  | _, _, .cnegImpI _ _ _ d => d.oa
  | _, _, .cnegImpE _ d₁ d₂ => d₁.oa ∪ d₂.oa
  | _, _, .cnegAndI1 _ _ d => d.oa
  | _, _, .cnegAndI2 _ _ d => d.oa
  | _, _, .cnegAndE _ d₁ d₂ d₃ => d₁.oa ∪ d₂.oa ∪ d₃.oa
  | _, _, .cnegOrI _ d₁ d₂ => d₁.oa ∪ d₂.oa
  | _, _, .cnegOrE1 _ d => d.oa
  | _, _, .cnegOrE2 _ d => d.oa
  | _, _, .emRule _ _ d₁ d₂ => d₁.oa ∪ d₂.oa
  | _, _, .gemRule _ _ _ d₁ d₂ => d₁.oa ∪ d₂.oa

@[simp, grind =] lemma oa_castCtx {Γ₁ Γ₂ : List (Formula α)} {φ : Formula α} (h : Γ₁ = Γ₂)
    (d : NDeriv L Γ₁ φ) : (d.castCtx h).oa = d.oa := by subst h; rfl
@[simp, grind =] lemma oa_castFormula {Γ : List (Formula α)} {φ₁ φ₂ : Formula α} (h : φ₁ = φ₂)
    (d : NDeriv L Γ φ₁) : (d.castFormula h).oa = d.oa := by subst h; rfl

section
variable {Γ : List (Formula α)} {φ ψ γ : Formula α}

@[simp, grind =] lemma oa_assume (φ : Formula α) :
    (assume (L := L) (Γ := Γ) φ).oa = {φ} := rfl
@[simp, grind =] lemma oa_bound (i : Fin Γ.length) : (bound (L := L) i).oa = ∅ := rfl
@[simp, grind =] lemma oa_impI (φ ψ : Formula α) (d : NDeriv L (φ :: Γ) ψ) :
    (impI φ ψ d).oa = d.oa := rfl
@[simp, grind =] lemma oa_impE (d₁ : NDeriv L Γ (.imp φ ψ)) (d₂ : NDeriv L Γ φ) :
    (impE d₁ d₂).oa = d₁.oa ∪ d₂.oa := rfl
@[simp, grind =] lemma oa_andI (d₁ : NDeriv L Γ φ) (d₂ : NDeriv L Γ ψ) :
    (andI d₁ d₂).oa = d₁.oa ∪ d₂.oa := rfl
@[simp, grind =] lemma oa_andE1 (d : NDeriv L Γ (.and φ ψ)) : (andE1 d).oa = d.oa := rfl
@[simp, grind =] lemma oa_andE2 (d : NDeriv L Γ (.and φ ψ)) : (andE2 d).oa = d.oa := rfl
@[simp, grind =] lemma oa_orI1 (ψ : Formula α) (d : NDeriv L Γ φ) : (orI1 ψ d).oa = d.oa := rfl
@[simp, grind =] lemma oa_orI2 (φ : Formula α) (d : NDeriv L Γ ψ) : (orI2 φ d).oa = d.oa := rfl
@[simp, grind =] lemma oa_orE (d₁ : NDeriv L Γ (.or φ ψ)) (d₂ : NDeriv L (φ :: Γ) γ)
    (d₃ : NDeriv L (ψ :: Γ) γ) : (orE d₁ d₂ d₃).oa = d₁.oa ∪ d₂.oa ∪ d₃.oa := rfl
@[simp, grind =] lemma oa_cnegCnegI (hNeg : L.hasNeg = true) (d : NDeriv L Γ φ) :
    (cnegCnegI hNeg d).oa = d.oa := rfl
@[simp, grind =] lemma oa_cnegCnegE (hNeg : L.hasNeg = true) (d : NDeriv L Γ (.cneg (.cneg φ))) :
    (cnegCnegE hNeg d).oa = d.oa := rfl
@[simp, grind =] lemma oa_cnegImpI (hNeg : L.hasNeg = true) (φ ψ : Formula α)
    (d : NDeriv L (φ :: Γ) (.cneg ψ)) : (cnegImpI hNeg φ ψ d).oa = d.oa := rfl
@[simp, grind =] lemma oa_cnegImpE (hNeg : L.hasNeg = true)
    (d₁ : NDeriv L Γ (.cneg (.imp φ ψ))) (d₂ : NDeriv L Γ φ) :
    (cnegImpE hNeg d₁ d₂).oa = d₁.oa ∪ d₂.oa := rfl
@[simp, grind =] lemma oa_cnegAndI1 (hNeg : L.hasNeg = true) (ψ : Formula α)
    (d : NDeriv L Γ (.cneg φ)) : (cnegAndI1 hNeg ψ d).oa = d.oa := rfl
@[simp, grind =] lemma oa_cnegAndI2 (hNeg : L.hasNeg = true) (φ : Formula α)
    (d : NDeriv L Γ (.cneg ψ)) : (cnegAndI2 hNeg φ d).oa = d.oa := rfl
@[simp, grind =] lemma oa_cnegAndE (hNeg : L.hasNeg = true)
    (d₁ : NDeriv L Γ (.cneg (.and φ ψ))) (d₂ : NDeriv L (.cneg φ :: Γ) γ)
    (d₃ : NDeriv L (.cneg ψ :: Γ) γ) : (cnegAndE hNeg d₁ d₂ d₃).oa = d₁.oa ∪ d₂.oa ∪ d₃.oa := rfl
@[simp, grind =] lemma oa_cnegOrI (hNeg : L.hasNeg = true) (d₁ : NDeriv L Γ (.cneg φ))
    (d₂ : NDeriv L Γ (.cneg ψ)) : (cnegOrI hNeg d₁ d₂).oa = d₁.oa ∪ d₂.oa := rfl
@[simp, grind =] lemma oa_cnegOrE1 (hNeg : L.hasNeg = true) (d : NDeriv L Γ (.cneg (.or φ ψ))) :
    (cnegOrE1 hNeg d).oa = d.oa := rfl
@[simp, grind =] lemma oa_cnegOrE2 (hNeg : L.hasNeg = true) (d : NDeriv L Γ (.cneg (.or φ ψ))) :
    (cnegOrE2 hNeg d).oa = d.oa := rfl
@[simp, grind =] lemma oa_emRule (hEM : L.hasEM = true) (φ : Formula α)
    (d₁ : NDeriv L (.cneg φ :: Γ) γ) (d₂ : NDeriv L (φ :: Γ) γ) :
    (emRule hEM φ d₁ d₂).oa = d₁.oa ∪ d₂.oa := rfl
@[simp, grind =] lemma oa_gemRule (hGEM : L.hasGEM = true) (φ ψ : Formula α)
    (d₁ : NDeriv L (.imp φ ψ :: Γ) γ) (d₂ : NDeriv L (φ :: Γ) γ) :
    (gemRule hGEM φ ψ d₁ d₂).oa = d₁.oa ∪ d₂.oa := rfl

end

/-- Whether the last inference of `d` is an introduction rule (`true` for the eleven introduction
rules including `(EM)` and `(GEM)`, `false` otherwise). -/
@[expose] def isIntroRoot : ∀ {Γ : List (Formula α)} {φ : Formula α}, NDeriv L Γ φ → Bool
  | _, _, .impI _ _ _ | _, _, .andI _ _ | _, _, .orI1 _ _ | _, _, .orI2 _ _
  | _, _, .cnegCnegI _ _ | _, _, .cnegImpI _ _ _ _ | _, _, .cnegAndI1 _ _ _
  | _, _, .cnegAndI2 _ _ _ | _, _, .cnegOrI _ _ _ | _, _, .emRule _ _ _ _
  | _, _, .gemRule _ _ _ _ _ => true
  | _, _, _ => false

/-- Whether the last inference of `d` is an elimination rule (`true` for the nine elimination
rules, `false` otherwise). -/
@[expose] def isElimRoot : ∀ {Γ : List (Formula α)} {φ : Formula α}, NDeriv L Γ φ → Bool
  | _, _, .impE _ _ | _, _, .andE1 _ | _, _, .andE2 _ | _, _, .orE _ _ _
  | _, _, .cnegCnegE _ _ | _, _, .cnegImpE _ _ _ | _, _, .cnegAndE _ _ _ _
  | _, _, .cnegOrE1 _ _ | _, _, .cnegOrE2 _ _ => true
  | _, _, _ => false

/-- Whether the conclusion of `d` qualifies as a potential maximum formula when used as the major
premise of an elimination rule (`true` for all eleven introduction rules, `(∨E)`, and
`(∼∧E)`). -/
@[expose] def isIntroOrElimSplit : ∀ {Γ : List (Formula α)} {φ : Formula α}, NDeriv L Γ φ → Bool
  | _, _, .impI _ _ _ | _, _, .andI _ _ | _, _, .orI1 _ _ | _, _, .orI2 _ _
  | _, _, .orE _ _ _ | _, _, .cnegCnegI _ _ | _, _, .cnegImpI _ _ _ _
  | _, _, .cnegAndI1 _ _ _ | _, _, .cnegAndI2 _ _ _ | _, _, .cnegAndE _ _ _ _
  | _, _, .cnegOrI _ _ _ | _, _, .emRule _ _ _ _ | _, _, .gemRule _ _ _ _ _ => true
  | _, _, _ => false

@[simp, grind =] lemma isIntroOrElimSplit_castCtx {Γ₁ Γ₂ : List (Formula α)} {φ : Formula α}
    (h : Γ₁ = Γ₂) (d : NDeriv L Γ₁ φ) :
    (d.castCtx h).isIntroOrElimSplit = d.isIntroOrElimSplit := by subst h; rfl
@[simp, grind =] lemma isIntroOrElimSplit_castFormula {Γ : List (Formula α)} {φ₁ φ₂ : Formula α}
    (h : φ₁ = φ₂) (d : NDeriv L Γ φ₁) :
    (d.castFormula h).isIntroOrElimSplit = d.isIntroOrElimSplit := by subst h; rfl

section
variable {Γ : List (Formula α)} {φ ψ γ : Formula α}

@[simp, grind =] lemma isIntroOrElimSplit_assume (φ : Formula α) :
    (assume (L := L) (Γ := Γ) φ).isIntroOrElimSplit = false := rfl
@[simp, grind =] lemma isIntroOrElimSplit_bound (i : Fin Γ.length) :
    (bound (L := L) i).isIntroOrElimSplit = false := rfl
@[simp, grind =] lemma isIntroOrElimSplit_impI (φ ψ : Formula α) (d : NDeriv L (φ :: Γ) ψ) :
    (impI φ ψ d).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_impE (d₁ : NDeriv L Γ (.imp φ ψ))
    (d₂ : NDeriv L Γ φ) : (impE d₁ d₂).isIntroOrElimSplit = false := rfl
@[simp, grind =] lemma isIntroOrElimSplit_andI (d₁ : NDeriv L Γ φ) (d₂ : NDeriv L Γ ψ) :
    (andI d₁ d₂).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_andE1 (d : NDeriv L Γ (.and φ ψ)) :
    (andE1 d).isIntroOrElimSplit = false := rfl
@[simp, grind =] lemma isIntroOrElimSplit_andE2 (d : NDeriv L Γ (.and φ ψ)) :
    (andE2 d).isIntroOrElimSplit = false := rfl
@[simp, grind =] lemma isIntroOrElimSplit_orI1 (ψ : Formula α) (d : NDeriv L Γ φ) :
    (orI1 ψ d).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_orI2 (φ : Formula α) (d : NDeriv L Γ ψ) :
    (orI2 φ d).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_orE (d₁ : NDeriv L Γ (.or φ ψ))
    (d₂ : NDeriv L (φ :: Γ) γ) (d₃ : NDeriv L (ψ :: Γ) γ) :
    (orE d₁ d₂ d₃).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegCnegI (hNeg : L.hasNeg = true) (d : NDeriv L Γ φ) :
    (cnegCnegI hNeg d).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegCnegE (hNeg : L.hasNeg = true)
    (d : NDeriv L Γ (.cneg (.cneg φ))) : (cnegCnegE hNeg d).isIntroOrElimSplit = false := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegImpI (hNeg : L.hasNeg = true) (φ ψ : Formula α)
    (d : NDeriv L (φ :: Γ) (.cneg ψ)) : (cnegImpI hNeg φ ψ d).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegImpE (hNeg : L.hasNeg = true)
    (d₁ : NDeriv L Γ (.cneg (.imp φ ψ))) (d₂ : NDeriv L Γ φ) :
    (cnegImpE hNeg d₁ d₂).isIntroOrElimSplit = false := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegAndI1 (hNeg : L.hasNeg = true) (ψ : Formula α)
    (d : NDeriv L Γ (.cneg φ)) : (cnegAndI1 hNeg ψ d).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegAndI2 (hNeg : L.hasNeg = true) (φ : Formula α)
    (d : NDeriv L Γ (.cneg ψ)) : (cnegAndI2 hNeg φ d).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegAndE (hNeg : L.hasNeg = true)
    (d₁ : NDeriv L Γ (.cneg (.and φ ψ))) (d₂ : NDeriv L (.cneg φ :: Γ) γ)
    (d₃ : NDeriv L (.cneg ψ :: Γ) γ) : (cnegAndE hNeg d₁ d₂ d₃).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegOrI (hNeg : L.hasNeg = true)
    (d₁ : NDeriv L Γ (.cneg φ)) (d₂ : NDeriv L Γ (.cneg ψ)) :
    (cnegOrI hNeg d₁ d₂).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegOrE1 (hNeg : L.hasNeg = true)
    (d : NDeriv L Γ (.cneg (.or φ ψ))) : (cnegOrE1 hNeg d).isIntroOrElimSplit = false := rfl
@[simp, grind =] lemma isIntroOrElimSplit_cnegOrE2 (hNeg : L.hasNeg = true)
    (d : NDeriv L Γ (.cneg (.or φ ψ))) : (cnegOrE2 hNeg d).isIntroOrElimSplit = false := rfl
@[simp, grind =] lemma isIntroOrElimSplit_emRule (hEM : L.hasEM = true) (φ : Formula α)
    (d₁ : NDeriv L (.cneg φ :: Γ) γ) (d₂ : NDeriv L (φ :: Γ) γ) :
    (emRule hEM φ d₁ d₂).isIntroOrElimSplit = true := rfl
@[simp, grind =] lemma isIntroOrElimSplit_gemRule (hGEM : L.hasGEM = true) (φ ψ : Formula α)
    (d₁ : NDeriv L (.imp φ ψ :: Γ) γ) (d₂ : NDeriv L (φ :: Γ) γ) :
    (gemRule hGEM φ ψ d₁ d₂).isIntroOrElimSplit = true := rfl

end

/-- Boolean normality check on `NDeriv`: no elimination rule has a major premise with
`isIntroOrElimSplit = true`, and all subderivations are normal. -/
@[expose] def isNormal : ∀ {Γ : List (Formula α)} {φ : Formula α}, NDeriv L Γ φ → Bool
  | _, _, .assume _ => true
  | _, _, .bound _ => true
  | _, _, .impI _ _ d => d.isNormal
  | _, _, .impE d₁ d₂ => !d₁.isIntroOrElimSplit && d₁.isNormal && d₂.isNormal
  | _, _, .andI d₁ d₂ => d₁.isNormal && d₂.isNormal
  | _, _, .andE1 d => !d.isIntroOrElimSplit && d.isNormal
  | _, _, .andE2 d => !d.isIntroOrElimSplit && d.isNormal
  | _, _, .orI1 _ d => d.isNormal
  | _, _, .orI2 _ d => d.isNormal
  | _, _, .orE d₁ d₂ d₃ => !d₁.isIntroOrElimSplit && d₁.isNormal && d₂.isNormal && d₃.isNormal
  | _, _, .cnegCnegI _ d => d.isNormal
  | _, _, .cnegCnegE _ d => !d.isIntroOrElimSplit && d.isNormal
  | _, _, .cnegImpI _ _ _ d => d.isNormal
  | _, _, .cnegImpE _ d₁ d₂ => !d₁.isIntroOrElimSplit && d₁.isNormal && d₂.isNormal
  | _, _, .cnegAndI1 _ _ d => d.isNormal
  | _, _, .cnegAndI2 _ _ d => d.isNormal
  | _, _, .cnegAndE _ d₁ d₂ d₃ =>
      !d₁.isIntroOrElimSplit && d₁.isNormal && d₂.isNormal && d₃.isNormal
  | _, _, .cnegOrI _ d₁ d₂ => d₁.isNormal && d₂.isNormal
  | _, _, .cnegOrE1 _ d => !d.isIntroOrElimSplit && d.isNormal
  | _, _, .cnegOrE2 _ d => !d.isIntroOrElimSplit && d.isNormal
  | _, _, .emRule _ _ d₁ d₂ => d₁.isNormal && d₂.isNormal
  | _, _, .gemRule _ _ _ d₁ d₂ => d₁.isNormal && d₂.isNormal

@[simp, grind =] lemma isNormal_castCtx {Γ₁ Γ₂ : List (Formula α)} {φ : Formula α} (h : Γ₁ = Γ₂)
    (d : NDeriv L Γ₁ φ) : (d.castCtx h).isNormal = d.isNormal := by subst h; rfl
@[simp, grind =] lemma isNormal_castFormula {Γ : List (Formula α)} {φ₁ φ₂ : Formula α}
    (h : φ₁ = φ₂) (d : NDeriv L Γ φ₁) : (d.castFormula h).isNormal = d.isNormal := by subst h; rfl

section
variable {Γ : List (Formula α)} {φ ψ γ : Formula α}

@[simp, grind =] lemma isNormal_assume (φ : Formula α) :
    (assume (L := L) (Γ := Γ) φ).isNormal = true := rfl
@[simp, grind =] lemma isNormal_bound (i : Fin Γ.length) :
    (bound (L := L) i).isNormal = true := rfl
@[simp, grind =] lemma isNormal_impI (φ ψ : Formula α) (d : NDeriv L (φ :: Γ) ψ) :
    (impI φ ψ d).isNormal = d.isNormal := rfl
@[simp, grind =] lemma isNormal_impE (d₁ : NDeriv L Γ (.imp φ ψ)) (d₂ : NDeriv L Γ φ) :
    (impE d₁ d₂).isNormal = (!d₁.isIntroOrElimSplit && d₁.isNormal && d₂.isNormal) := rfl
@[simp, grind =] lemma isNormal_andI (d₁ : NDeriv L Γ φ) (d₂ : NDeriv L Γ ψ) :
    (andI d₁ d₂).isNormal = (d₁.isNormal && d₂.isNormal) := rfl
@[simp, grind =] lemma isNormal_andE1 (d : NDeriv L Γ (.and φ ψ)) :
    (andE1 d).isNormal = (!d.isIntroOrElimSplit && d.isNormal) := rfl
@[simp, grind =] lemma isNormal_andE2 (d : NDeriv L Γ (.and φ ψ)) :
    (andE2 d).isNormal = (!d.isIntroOrElimSplit && d.isNormal) := rfl
@[simp, grind =] lemma isNormal_orI1 (ψ : Formula α) (d : NDeriv L Γ φ) :
    (orI1 ψ d).isNormal = d.isNormal := rfl
@[simp, grind =] lemma isNormal_orI2 (φ : Formula α) (d : NDeriv L Γ ψ) :
    (orI2 φ d).isNormal = d.isNormal := rfl
@[simp, grind =] lemma isNormal_orE (d₁ : NDeriv L Γ (.or φ ψ)) (d₂ : NDeriv L (φ :: Γ) γ)
    (d₃ : NDeriv L (ψ :: Γ) γ) :
    (orE d₁ d₂ d₃).isNormal =
      (!d₁.isIntroOrElimSplit && d₁.isNormal && d₂.isNormal && d₃.isNormal) := rfl
@[simp, grind =] lemma isNormal_cnegCnegI (hNeg : L.hasNeg = true) (d : NDeriv L Γ φ) :
    (cnegCnegI hNeg d).isNormal = d.isNormal := rfl
@[simp, grind =] lemma isNormal_cnegCnegE (hNeg : L.hasNeg = true)
    (d : NDeriv L Γ (.cneg (.cneg φ))) :
    (cnegCnegE hNeg d).isNormal = (!d.isIntroOrElimSplit && d.isNormal) := rfl
@[simp, grind =] lemma isNormal_cnegImpI (hNeg : L.hasNeg = true) (φ ψ : Formula α)
    (d : NDeriv L (φ :: Γ) (.cneg ψ)) : (cnegImpI hNeg φ ψ d).isNormal = d.isNormal := rfl
@[simp, grind =] lemma isNormal_cnegImpE (hNeg : L.hasNeg = true)
    (d₁ : NDeriv L Γ (.cneg (.imp φ ψ))) (d₂ : NDeriv L Γ φ) :
    (cnegImpE hNeg d₁ d₂).isNormal =
      (!d₁.isIntroOrElimSplit && d₁.isNormal && d₂.isNormal) := rfl
@[simp, grind =] lemma isNormal_cnegAndI1 (hNeg : L.hasNeg = true) (ψ : Formula α)
    (d : NDeriv L Γ (.cneg φ)) : (cnegAndI1 hNeg ψ d).isNormal = d.isNormal := rfl
@[simp, grind =] lemma isNormal_cnegAndI2 (hNeg : L.hasNeg = true) (φ : Formula α)
    (d : NDeriv L Γ (.cneg ψ)) : (cnegAndI2 hNeg φ d).isNormal = d.isNormal := rfl
@[simp, grind =] lemma isNormal_cnegAndE (hNeg : L.hasNeg = true)
    (d₁ : NDeriv L Γ (.cneg (.and φ ψ))) (d₂ : NDeriv L (.cneg φ :: Γ) γ)
    (d₃ : NDeriv L (.cneg ψ :: Γ) γ) :
    (cnegAndE hNeg d₁ d₂ d₃).isNormal =
      (!d₁.isIntroOrElimSplit && d₁.isNormal && d₂.isNormal && d₃.isNormal) := rfl
@[simp, grind =] lemma isNormal_cnegOrI (hNeg : L.hasNeg = true) (d₁ : NDeriv L Γ (.cneg φ))
    (d₂ : NDeriv L Γ (.cneg ψ)) :
    (cnegOrI hNeg d₁ d₂).isNormal = (d₁.isNormal && d₂.isNormal) := rfl
@[simp, grind =] lemma isNormal_cnegOrE1 (hNeg : L.hasNeg = true)
    (d : NDeriv L Γ (.cneg (.or φ ψ))) :
    (cnegOrE1 hNeg d).isNormal = (!d.isIntroOrElimSplit && d.isNormal) := rfl
@[simp, grind =] lemma isNormal_cnegOrE2 (hNeg : L.hasNeg = true)
    (d : NDeriv L Γ (.cneg (.or φ ψ))) :
    (cnegOrE2 hNeg d).isNormal = (!d.isIntroOrElimSplit && d.isNormal) := rfl
@[simp, grind =] lemma isNormal_emRule (hEM : L.hasEM = true) (φ : Formula α)
    (d₁ : NDeriv L (.cneg φ :: Γ) γ) (d₂ : NDeriv L (φ :: Γ) γ) :
    (emRule hEM φ d₁ d₂).isNormal = (d₁.isNormal && d₂.isNormal) := rfl
@[simp, grind =] lemma isNormal_gemRule (hGEM : L.hasGEM = true) (φ ψ : Formula α)
    (d₁ : NDeriv L (.imp φ ψ :: Γ) γ) (d₂ : NDeriv L (φ :: Γ) γ) :
    (gemRule hGEM φ ψ d₁ d₂).isNormal = (d₁.isNormal && d₂.isNormal) := rfl

end

/-- Propositional normality predicate: `d` contains no maximum formula. -/
@[expose] def IsNormal {Γ : List (Formula α)} {φ : Formula α} (d : NDeriv L Γ φ) : Prop :=
  d.isNormal = true

lemma isNormal_def {Γ : List (Formula α)} {φ : Formula α} (d : NDeriv L Γ φ) :
    d.IsNormal = (d.isNormal = true) := rfl

@[simp, grind =] theorem isNormal_iff {Γ : List (Formula α)} {φ : Formula α}
    (d : NDeriv L Γ φ) : d.IsNormal ↔ d.isNormal = true := Iff.rfl

end NDeriv

/-- Natural deduction provability `L ⊢ φ`: there exists a derivation of `φ` in `L` with no
open assumptions and empty bound context. -/
@[expose] def NatDedProves {α : Type u} [DecidableEq α] (L : NatDedSystem) (φ : Formula α) : Prop :=
  ∃ d : NDeriv L [] φ, d.oa = ∅

lemma natDedProves_def {α : Type u} [DecidableEq α] (L : NatDedSystem) (φ : Formula α) :
    NatDedProves L φ = (∃ d : NDeriv L [] φ, d.oa = ∅) := rfl

@[simp, grind =] theorem natDedProves_iff {α : Type u} [DecidableEq α] (L : NatDedSystem)
    (φ : Formula α) : NatDedProves L φ ↔ ∃ d : NDeriv L [] φ, d.oa = ∅ := Iff.rfl

namespace NDeriv

variable {α : Type u} [DecidableEq α] {L : NatDedSystem}

/-! ### Capture-Free Context Lifting, Bound Substitution, and Open Assumptions -/

private lemma finset_erase_singleton_ne {β : Type*} [DecidableEq β] {a b : β} (h : a ≠ b) :
    ({a} : Finset β).erase b = {a} := by
  ext x; simp only [Finset.mem_erase, Finset.mem_singleton]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hx ▸ h, hx⟩⟩

private lemma finset_erase_union {β : Type*} [DecidableEq β] (s t : Finset β) (a : β) :
    (s ∪ t).erase a = s.erase a ∪ t.erase a := by
  ext x; simp [Finset.mem_erase, Finset.mem_union]; tauto

omit [DecidableEq α] in
/-- Shift a De Bruijn index in `Δ ++ Γ` past an entry inserted at `Δ.length`. -/
def insertFin (Δ : List (Formula α)) (θ : Formula α) (Γ : List (Formula α))
    (i : Fin (Δ ++ Γ).length) : Fin (Δ ++ θ :: Γ).length :=
  if h : i.val < Δ.length then
    ⟨i.val, by have := i.isLt; simp only [List.length_append, List.length_cons] at *; omega⟩
  else
    ⟨i.val + 1, by have := i.isLt; simp only [List.length_append, List.length_cons] at *; omega⟩

omit [DecidableEq α] in
/-- Lookup in `Δ ++ θ :: Γ` via `insertFin` equals lookup in `Δ ++ Γ`. -/
lemma get_insertFin (Δ : List (Formula α)) (θ : Formula α) (Γ : List (Formula α))
    (i : Fin (Δ ++ Γ).length) : (Δ ++ θ :: Γ).get (insertFin Δ θ Γ i) = (Δ ++ Γ).get i := by
  simp only [insertFin, List.get_eq_getElem]
  split_ifs with h
  · rw [List.getElem_append_left h, List.getElem_append_left h]
  · have hle : Δ.length ≤ i.val := Nat.le_of_not_lt h
    have hpos : i.val + 1 - Δ.length = (i.val - Δ.length) + 1 := by omega
    rw [List.getElem_append_right (Nat.le_of_lt (Nat.lt_succ_of_le hle)),
      List.getElem_append_right hle]
    simp [hpos]

omit [DecidableEq α] in
/-- Lookup of the newly inserted entry `θ` at index `Δ.length` in `Δ ++ θ :: Γ`. -/
lemma get_insertIdx (Δ : List (Formula α)) (θ : Formula α) (Γ : List (Formula α)) :
    (Δ ++ θ :: Γ).get ⟨Δ.length, by simp⟩ = θ := by simp [List.get_eq_getElem]

omit [DecidableEq α] in
/-- Lift a context-index renaming under one bound formula `ψ`. -/
def liftRen {Γ₁ Γ₂ : List (Formula α)} (ψ : Formula α)
    (f : Fin Γ₁.length → Fin Γ₂.length) :
    Fin (ψ :: Γ₁).length → Fin (ψ :: Γ₂).length
  | ⟨0, _⟩ => ⟨0, by simp⟩
  | ⟨k + 1, hk⟩ => (f ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ

omit [DecidableEq α] in
/-- Lookup compatibility under one-step renaming lifting `liftRen`. -/
lemma get_liftRen {Γ₁ Γ₂ : List (Formula α)} (ψ : Formula α)
    (f : Fin Γ₁.length → Fin Γ₂.length) (hf : ∀ i, Γ₂.get (f i) = Γ₁.get i) :
    ∀ i, (ψ :: Γ₂).get (liftRen ψ f i) = (ψ :: Γ₁).get i
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, hk⟩ => hf ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private def mapOa (θ? : Option (Formula α)) (S : Finset (Formula α)) : Finset (Formula α) :=
  match θ? with
  | none => S
  | some θ => S.erase θ

private lemma mapOa_union (θ? : Option (Formula α)) (s t : Finset (Formula α)) :
    mapOa θ? (s ∪ t) = mapOa θ? s ∪ mapOa θ? t := by
  cases θ? <;> simp [mapOa, finset_erase_union]

/-- Simultaneous De Bruijn renaming and optional abstraction of an open assumption `θ?`. -/
def mapRen (θ? : Option (Formula α)) :
    ∀ {Γ₁ Γ₂ : List (Formula α)} (f : Fin Γ₁.length → Fin Γ₂.length),
      (∀ i, Γ₂.get (f i) = Γ₁.get i) →
      ∀ (k : Fin Γ₂.length), (∀ θ, θ? = some θ → Γ₂.get k = θ) →
      ∀ {φ : Formula α}, NDeriv L Γ₁ φ → NDeriv L Γ₂ φ
  | _, _, _, _, k, hk, _, .assume φ =>
      match θ? with
      | none => .assume φ
      | some θ =>
          if h : φ = θ then castFormula ((hk θ rfl).trans h.symm) (.bound k) else .assume φ
  | _, _, f, hf, _, _, _, .bound i => castFormula (hf i) (.bound (f i))
  | _, _, f, hf, k, hk, _, .impI φ ψ d =>
      .impI φ ψ (mapRen θ? (liftRen φ f) (get_liftRen φ f hf) k.succ hk d)
  | _, _, f, hf, k, hk, _, .impE d₁ d₂ =>
      .impE (mapRen θ? f hf k hk d₁) (mapRen θ? f hf k hk d₂)
  | _, _, f, hf, k, hk, _, .andI d₁ d₂ =>
      .andI (mapRen θ? f hf k hk d₁) (mapRen θ? f hf k hk d₂)
  | _, _, f, hf, k, hk, _, .andE1 d => .andE1 (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .andE2 d => .andE2 (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .orI1 ψ d => .orI1 ψ (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .orI2 φ d => .orI2 φ (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .orE (φ := φ) (ψ := ψ) d₁ d₂ d₃ =>
      .orE (mapRen θ? f hf k hk d₁)
        (mapRen θ? (liftRen φ f) (get_liftRen φ f hf) k.succ hk d₂)
        (mapRen θ? (liftRen ψ f) (get_liftRen ψ f hf) k.succ hk d₃)
  | _, _, f, hf, k, hk, _, .cnegCnegI h d => .cnegCnegI h (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .cnegCnegE h d => .cnegCnegE h (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .cnegImpI h φ ψ d =>
      .cnegImpI h φ ψ (mapRen θ? (liftRen φ f) (get_liftRen φ f hf) k.succ hk d)
  | _, _, f, hf, k, hk, _, .cnegImpE h d₁ d₂ =>
      .cnegImpE h (mapRen θ? f hf k hk d₁) (mapRen θ? f hf k hk d₂)
  | _, _, f, hf, k, hk, _, .cnegAndI1 h ψ d => .cnegAndI1 h ψ (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .cnegAndI2 h φ d => .cnegAndI2 h φ (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .cnegAndE h (φ := φ) (ψ := ψ) d₁ d₂ d₃ =>
      .cnegAndE h (mapRen θ? f hf k hk d₁)
        (mapRen θ? (liftRen (.cneg φ) f) (get_liftRen (.cneg φ) f hf) k.succ hk d₂)
        (mapRen θ? (liftRen (.cneg ψ) f) (get_liftRen (.cneg ψ) f hf) k.succ hk d₃)
  | _, _, f, hf, k, hk, _, .cnegOrI h d₁ d₂ =>
      .cnegOrI h (mapRen θ? f hf k hk d₁) (mapRen θ? f hf k hk d₂)
  | _, _, f, hf, k, hk, _, .cnegOrE1 h d => .cnegOrE1 h (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .cnegOrE2 h d => .cnegOrE2 h (mapRen θ? f hf k hk d)
  | _, _, f, hf, k, hk, _, .emRule h φ d₁ d₂ =>
      .emRule h φ
        (mapRen θ? (liftRen (.cneg φ) f) (get_liftRen (.cneg φ) f hf) k.succ hk d₁)
        (mapRen θ? (liftRen φ f) (get_liftRen φ f hf) k.succ hk d₂)
  | _, _, f, hf, k, hk, _, .gemRule h φ ψ d₁ d₂ =>
      .gemRule h φ ψ
        (mapRen θ? (liftRen (.imp φ ψ) f) (get_liftRen (.imp φ ψ) f hf) k.succ hk d₁)
        (mapRen θ? (liftRen φ f) (get_liftRen φ f hf) k.succ hk d₂)

private lemma oa_mapRen (θ? : Option (Formula α)) :
    ∀ {Γ₁ Γ₂ : List (Formula α)} (f : Fin Γ₁.length → Fin Γ₂.length)
      (hf : ∀ i, Γ₂.get (f i) = Γ₁.get i) (k : Fin Γ₂.length)
      (hk : ∀ θ, θ? = some θ → Γ₂.get k = θ) {φ : Formula α} (d : NDeriv L Γ₁ φ),
      (mapRen θ? f hf k hk d).oa = mapOa θ? d.oa := by
  intro Γ₁ Γ₂ f hf k hk φ d
  induction d generalizing Γ₂ with
  | assume φ =>
      cases θ? with
      | none => rfl
      | some θ =>
          simp only [mapRen, mapOa]
          split_ifs with h
          · subst h; simp
          · simp [finset_erase_singleton_ne h]
  | bound => cases θ? <;> simp [mapRen, mapOa]
  | impI _ _ _ ih | andE1 _ ih | andE2 _ ih | orI1 _ _ ih | orI2 _ _ ih
  | cnegCnegI _ _ ih | cnegCnegE _ _ ih | cnegImpI _ _ _ _ ih
  | cnegAndI1 _ _ _ ih | cnegAndI2 _ _ _ ih | cnegOrE1 _ _ ih | cnegOrE2 _ _ ih =>
      exact ih _ _ _ _
  | impE _ _ ih₁ ih₂ | andI _ _ ih₁ ih₂ | cnegImpE _ _ _ ih₁ ih₂
  | cnegOrI _ _ _ ih₁ ih₂ => simp [mapRen, ih₁ _ _ _ _, ih₂ _ _ _ _, mapOa_union]
  | emRule _ _ _ _ ih₁ ih₂ => simp [mapRen, ih₁ _ _ _ _, ih₂ _ _ _ _, mapOa_union]
  | gemRule _ _ _ _ _ ih₁ ih₂ => simp [mapRen, ih₁ _ _ _ _, ih₂ _ _ _ _, mapOa_union]
  | orE _ _ _ ih₁ ih₂ ih₃ | cnegAndE _ _ _ _ ih₁ ih₂ ih₃ =>
      simp [mapRen, ih₁ _ _ _ _, ih₂ _ _ _ _, ih₃ _ _ _ _, mapOa_union]

private lemma isIntroOrElimSplit_mapRen (θ? : Option (Formula α)) :
    ∀ {Γ₁ Γ₂ : List (Formula α)} (f : Fin Γ₁.length → Fin Γ₂.length)
      (hf : ∀ i, Γ₂.get (f i) = Γ₁.get i) (k : Fin Γ₂.length)
      (hk : ∀ θ, θ? = some θ → Γ₂.get k = θ) {φ : Formula α} (d : NDeriv L Γ₁ φ),
      (mapRen θ? f hf k hk d).isIntroOrElimSplit = d.isIntroOrElimSplit := by
  intro Γ₁ Γ₂ f hf k hk φ d
  cases d with
  | assume =>
      cases θ? with
      | none => rfl
      | some θ => simp only [mapRen]; split_ifs <;> simp
  | _ => simp [mapRen]

private lemma isNormal_mapRen (θ? : Option (Formula α)) :
    ∀ {Γ₁ Γ₂ : List (Formula α)} (f : Fin Γ₁.length → Fin Γ₂.length)
      (hf : ∀ i, Γ₂.get (f i) = Γ₁.get i) (k : Fin Γ₂.length)
      (hk : ∀ θ, θ? = some θ → Γ₂.get k = θ) {φ : Formula α} (d : NDeriv L Γ₁ φ),
      (mapRen θ? f hf k hk d).isNormal = d.isNormal := by
  intro Γ₁ Γ₂ f hf k hk φ d
  induction d generalizing Γ₂ with
  | assume =>
      cases θ? with
      | none => rfl
      | some θ => simp only [mapRen]; split_ifs <;> simp
  | bound => simp [mapRen]
  | impI _ _ _ ih | orI1 _ _ ih | orI2 _ _ ih | cnegCnegI _ _ ih | cnegImpI _ _ _ _ ih
  | cnegAndI1 _ _ _ ih | cnegAndI2 _ _ _ ih => exact ih _ _ _ _
  | andI _ _ ih₁ ih₂ | cnegOrI _ _ _ ih₁ ih₂ | emRule _ _ _ _ ih₁ ih₂ =>
      simp [mapRen, ih₁ _ _ _ _, ih₂ _ _ _ _]
  | gemRule _ _ _ _ _ ih₁ ih₂ => simp [mapRen, ih₁ _ _ _ _, ih₂ _ _ _ _]
  | andE1 _ ih | andE2 _ ih | cnegCnegE _ _ ih | cnegOrE1 _ _ ih | cnegOrE2 _ _ ih =>
      simp [mapRen, ih _ _ _ _, isIntroOrElimSplit_mapRen]
  | impE _ _ ih₁ ih₂ | cnegImpE _ _ _ ih₁ ih₂ =>
      simp [mapRen, ih₁ _ _ _ _, ih₂ _ _ _ _, isIntroOrElimSplit_mapRen]
  | orE _ _ _ ih₁ ih₂ ih₃ | cnegAndE _ _ _ _ ih₁ ih₂ ih₃ =>
      simp [mapRen, ih₁ _ _ _ _, ih₂ _ _ _ _, ih₃ _ _ _ _, isIntroOrElimSplit_mapRen]

/-- Capture-free weakening of the bound context by inserting `θ` at position `Δ.length`. -/
def insertCtxAt (Δ : List (Formula α)) (θ : Formula α) {Γ : List (Formula α)}
    {φ : Formula α} (d : NDeriv L (Δ ++ Γ) φ) : NDeriv L (Δ ++ θ :: Γ) φ :=
  mapRen none (insertFin Δ θ Γ) (get_insertFin Δ θ Γ) ⟨Δ.length, by simp⟩
    (fun _ h ↦ by cases h) d

/-- Capture-free weakening of the bound context at index `0`. -/
def insertCtx0 (θ : Formula α) {Γ : List (Formula α)} {φ : Formula α}
    (d : NDeriv L Γ φ) : NDeriv L (θ :: Γ) φ :=
  d.insertCtxAt [] θ

@[simp, grind =] theorem oa_insertCtxAt (Δ : List (Formula α)) (θ : Formula α) {Γ φ}
    (d : NDeriv L (Δ ++ Γ) φ) : (d.insertCtxAt Δ θ).oa = d.oa := oa_mapRen none _ _ _ _ d
@[simp, grind =] theorem oa_insertCtx0 (θ : Formula α) {Γ φ} (d : NDeriv L Γ φ) :
    (d.insertCtx0 θ).oa = d.oa := oa_insertCtxAt [] θ d
@[simp, grind =] lemma isIntroOrElimSplit_insertCtxAt (Δ : List (Formula α)) (θ : Formula α)
    {Γ φ} (d : NDeriv L (Δ ++ Γ) φ) :
    (d.insertCtxAt Δ θ).isIntroOrElimSplit = d.isIntroOrElimSplit :=
  isIntroOrElimSplit_mapRen none _ _ _ _ d
@[simp, grind =] lemma isIntroOrElimSplit_insertCtx0 (θ : Formula α) {Γ φ} (d : NDeriv L Γ φ) :
    (d.insertCtx0 θ).isIntroOrElimSplit = d.isIntroOrElimSplit :=
  isIntroOrElimSplit_insertCtxAt [] θ d
@[simp, grind =] theorem isNormal_insertCtxAt (Δ : List (Formula α)) (θ : Formula α) {Γ φ}
    (d : NDeriv L (Δ ++ Γ) φ) : (d.insertCtxAt Δ θ).isNormal = d.isNormal :=
  isNormal_mapRen none _ _ _ _ d
@[simp, grind =] theorem isNormal_insertCtx0 (θ : Formula α) {Γ φ} (d : NDeriv L Γ φ) :
    (d.insertCtx0 θ).isNormal = d.isNormal := isNormal_insertCtxAt [] θ d

/-- Capture-free lifting of a derivation by prepending an entire bound-context prefix `Δ`. -/
def liftPrefix : ∀ (Δ : List (Formula α)) {Γ : List (Formula α)} {φ : Formula α},
    NDeriv L Γ φ → NDeriv L (Δ ++ Γ) φ
  | [], _, _, d => d
  | θ :: Δ, _, _, d => (d.liftPrefix Δ).insertCtx0 θ

@[simp, grind =] theorem oa_liftPrefix (Δ : List (Formula α)) {Γ φ} (d : NDeriv L Γ φ) :
    (d.liftPrefix Δ).oa = d.oa := by
  induction Δ with | nil => rfl | cons θ _ ih => simp [liftPrefix, ih]
@[simp, grind =] lemma isIntroOrElimSplit_liftPrefix (Δ : List (Formula α)) {Γ φ}
    (d : NDeriv L Γ φ) : (d.liftPrefix Δ).isIntroOrElimSplit = d.isIntroOrElimSplit := by
  induction Δ with | nil => rfl | cons θ _ ih => simp [liftPrefix, ih]
@[simp, grind =] theorem isNormal_liftPrefix (Δ : List (Formula α)) {Γ φ} (d : NDeriv L Γ φ) :
    (d.liftPrefix Δ).isNormal = d.isNormal := by
  induction Δ with | nil => rfl | cons θ _ ih => simp [liftPrefix, ih]

/-- Context prefix lifting preserves normality (`IsNormal`). -/
theorem IsNormal.liftPrefix {Δ Γ : List (Formula α)} {φ : Formula α} {d : NDeriv L Γ φ}
    (hd : d.IsNormal) : (d.liftPrefix Δ).IsNormal := by simpa [IsNormal] using hd

/-- Lift a bound-variable substitution under one binder `ψ`. -/
def liftSubst {Γ₁ Γ₂ : List (Formula α)} (ψ : Formula α)
    (σ : ∀ i : Fin Γ₁.length, NDeriv L Γ₂ (Γ₁.get i)) :
    ∀ i : Fin (ψ :: Γ₁).length, NDeriv L (ψ :: Γ₂) ((ψ :: Γ₁).get i)
  | ⟨0, _⟩ => .bound ⟨0, by simp⟩
  | ⟨k + 1, hk⟩ => (σ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).insertCtx0 ψ

/-- Simultaneous capture-free substitution for all bound assumptions in `Γ₁`. -/
def substBound :
    ∀ {Γ₁ Γ₂ : List (Formula α)}, (∀ i : Fin Γ₁.length, NDeriv L Γ₂ (Γ₁.get i)) →
      ∀ {φ : Formula α}, NDeriv L Γ₁ φ → NDeriv L Γ₂ φ
  | _, _, _, _, .assume φ => .assume φ
  | _, _, σ, _, .bound i => σ i
  | _, _, σ, _, .impI φ ψ d => .impI φ ψ (substBound (liftSubst φ σ) d)
  | _, _, σ, _, .impE d₁ d₂ => .impE (substBound σ d₁) (substBound σ d₂)
  | _, _, σ, _, .andI d₁ d₂ => .andI (substBound σ d₁) (substBound σ d₂)
  | _, _, σ, _, .andE1 d => .andE1 (substBound σ d)
  | _, _, σ, _, .andE2 d => .andE2 (substBound σ d)
  | _, _, σ, _, .orI1 ψ d => .orI1 ψ (substBound σ d)
  | _, _, σ, _, .orI2 φ d => .orI2 φ (substBound σ d)
  | _, _, σ, _, .orE (φ := φ) (ψ := ψ) d₁ d₂ d₃ =>
      .orE (substBound σ d₁) (substBound (liftSubst φ σ) d₂) (substBound (liftSubst ψ σ) d₃)
  | _, _, σ, _, .cnegCnegI h d => .cnegCnegI h (substBound σ d)
  | _, _, σ, _, .cnegCnegE h d => .cnegCnegE h (substBound σ d)
  | _, _, σ, _, .cnegImpI h φ ψ d => .cnegImpI h φ ψ (substBound (liftSubst φ σ) d)
  | _, _, σ, _, .cnegImpE h d₁ d₂ => .cnegImpE h (substBound σ d₁) (substBound σ d₂)
  | _, _, σ, _, .cnegAndI1 h ψ d => .cnegAndI1 h ψ (substBound σ d)
  | _, _, σ, _, .cnegAndI2 h φ d => .cnegAndI2 h φ (substBound σ d)
  | _, _, σ, _, .cnegAndE h (φ := φ) (ψ := ψ) d₁ d₂ d₃ =>
      .cnegAndE h (substBound σ d₁)
        (substBound (liftSubst (.cneg φ) σ) d₂) (substBound (liftSubst (.cneg ψ) σ) d₃)
  | _, _, σ, _, .cnegOrI h d₁ d₂ => .cnegOrI h (substBound σ d₁) (substBound σ d₂)
  | _, _, σ, _, .cnegOrE1 h d => .cnegOrE1 h (substBound σ d)
  | _, _, σ, _, .cnegOrE2 h d => .cnegOrE2 h (substBound σ d)
  | _, _, σ, _, .emRule h φ d₁ d₂ =>
      .emRule h φ (substBound (liftSubst (.cneg φ) σ) d₁) (substBound (liftSubst φ σ) d₂)
  | _, _, σ, _, .gemRule h φ ψ d₁ d₂ =>
      .gemRule h φ ψ (substBound (liftSubst (.imp φ ψ) σ) d₁) (substBound (liftSubst φ σ) d₂)

private lemma oa_liftSubst_subset {Γ₁ Γ₂ : List (Formula α)} (ψ : Formula α)
    {σ : ∀ i : Fin Γ₁.length, NDeriv L Γ₂ (Γ₁.get i)} {S : Finset (Formula α)}
    (hσ : ∀ i, (σ i).oa ⊆ S) : ∀ i, (liftSubst ψ σ i).oa ⊆ S
  | ⟨0, _⟩ => by simp [liftSubst, oa]
  | ⟨k + 1, hk⟩ => by simpa [liftSubst] using hσ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private lemma oa_substBound_subset :
    ∀ {Γ₁ Γ₂ : List (Formula α)} (σ : ∀ i : Fin Γ₁.length, NDeriv L Γ₂ (Γ₁.get i))
      {S : Finset (Formula α)} (_hσ : ∀ i, (σ i).oa ⊆ S) {φ : Formula α}
      (d : NDeriv L Γ₁ φ), (substBound σ d).oa ⊆ d.oa ∪ S := by
  intro Γ₁ Γ₂ σ S hσ φ d
  induction d generalizing Γ₂ with
  | assume => simp [substBound]
  | bound i => exact (hσ i).trans Finset.subset_union_right
  | impI _ _ _ ih | cnegImpI _ _ _ _ ih => exact ih _ (oa_liftSubst_subset _ hσ)
  | andE1 _ ih | andE2 _ ih | orI1 _ _ ih | orI2 _ _ ih | cnegCnegI _ _ ih
  | cnegCnegE _ _ ih | cnegAndI1 _ _ _ ih | cnegAndI2 _ _ _ ih | cnegOrE1 _ _ ih
  | cnegOrE2 _ _ ih => exact ih _ hσ
  | impE _ _ ih₁ ih₂ | andI _ _ ih₁ ih₂ | cnegImpE _ _ _ ih₁ ih₂
  | cnegOrI _ _ _ ih₁ ih₂ =>
      simp only [substBound, oa]
      exact Finset.union_subset
        ((ih₁ _ hσ).trans (Finset.union_subset_union_left Finset.subset_union_left))
        ((ih₂ _ hσ).trans (Finset.union_subset_union_left Finset.subset_union_right))
  | emRule _ _ _ _ ih₁ ih₂ =>
      simp only [substBound, oa]
      exact Finset.union_subset
        ((ih₁ _ (oa_liftSubst_subset _ hσ)).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((ih₂ _ (oa_liftSubst_subset _ hσ)).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
  | gemRule _ _ _ _ _ ih₁ ih₂ =>
      simp only [substBound, oa]
      exact Finset.union_subset
        ((ih₁ _ (oa_liftSubst_subset _ hσ)).trans
          (Finset.union_subset_union_left Finset.subset_union_left))
        ((ih₂ _ (oa_liftSubst_subset _ hσ)).trans
          (Finset.union_subset_union_left Finset.subset_union_right))
  | orE _ _ _ ih₁ ih₂ ih₃ | cnegAndE _ _ _ _ ih₁ ih₂ ih₃ =>
      simp only [substBound, oa]
      exact Finset.union_subset
        (Finset.union_subset
          ((ih₁ _ hσ).trans (Finset.union_subset_union_left
            (Finset.subset_union_left.trans Finset.subset_union_left)))
          ((ih₂ _ (oa_liftSubst_subset _ hσ)).trans (Finset.union_subset_union_left
            (Finset.subset_union_right.trans Finset.subset_union_left))))
        ((ih₃ _ (oa_liftSubst_subset _ hσ)).trans
          (Finset.union_subset_union_left Finset.subset_union_right))

/-- Single-index bound substitution environment replacing index `Δ.length` by `e`. -/
def substBoundAtSubst (Δ : List (Formula α)) {θ : Formula α} {Γ : List (Formula α)}
    (e : NDeriv L Γ θ) (i : Fin (Δ ++ θ :: Γ).length) :
    NDeriv L (Δ ++ Γ) ((Δ ++ θ :: Γ).get i) :=
  if hlt : i.val < Δ.length then
    castFormula (by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_left hlt, List.getElem_append_left hlt])
      (.bound ⟨i.val, by
        have := i.isLt; simp only [List.length_append, List.length_cons] at *; omega⟩)
  else if heq : i.val = Δ.length then
    castFormula (by
      have hlen : i.val - Δ.length = 0 := by omega
      simp [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_eq heq.symm), hlen])
      (e.liftPrefix Δ)
  else
    castFormula (by
      have hle : Δ.length ≤ i.val - 1 := by omega
      have hge : Δ.length ≤ i.val := by omega
      have hpos : i.val - Δ.length = (i.val - 1 - Δ.length) + 1 := by omega
      simp [List.get_eq_getElem, List.getElem_append_right hge,
        List.getElem_append_right hle, hpos])
      (.bound ⟨i.val - 1, by
        have := i.isLt; simp only [List.length_append, List.length_cons] at *; omega⟩)

private lemma oa_substBoundAtSubst_subset (Δ : List (Formula α)) {θ : Formula α}
    {Γ : List (Formula α)} (e : NDeriv L Γ θ) (i : Fin (Δ ++ θ :: Γ).length) :
    (substBoundAtSubst Δ e i).oa ⊆ e.oa := by
  simp only [substBoundAtSubst]
  split_ifs <;> simp

/-- Capture-free substitution of `e : NDeriv L Γ θ` for the bound assumption at index
`Δ.length` in `d : NDeriv L (Δ ++ θ :: Γ) γ`. -/
def substBoundAt (Δ : List (Formula α)) {θ γ : Formula α} {Γ : List (Formula α)}
    (d : NDeriv L (Δ ++ θ :: Γ) γ) (e : NDeriv L Γ θ) : NDeriv L (Δ ++ Γ) γ :=
  substBound (substBoundAtSubst Δ e) d

/-- Capture-free substitution for the outermost bound assumption at index `0`. -/
def substBound0 {θ γ : Formula α} {Γ : List (Formula α)}
    (d : NDeriv L (θ :: Γ) γ) (e : NDeriv L Γ θ) : NDeriv L Γ γ :=
  d.substBoundAt [] e

/-- Bound substitution at `Δ.length` includes at most `d.oa ∪ e.oa` open assumptions. -/
theorem oa_substBoundAt_subset (Δ : List (Formula α)) {θ γ : Formula α}
    {Γ : List (Formula α)} (d : NDeriv L (Δ ++ θ :: Γ) γ) (e : NDeriv L Γ θ) :
    (d.substBoundAt Δ e).oa ⊆ d.oa ∪ e.oa :=
  oa_substBound_subset (substBoundAtSubst Δ e) (oa_substBoundAtSubst_subset Δ e) d

/-- Substituting for bound index `0` includes at most `d.oa ∪ e.oa` open assumptions. -/
theorem oa_substBound0_subset {θ γ : Formula α} {Γ : List (Formula α)}
    (d : NDeriv L (θ :: Γ) γ) (e : NDeriv L Γ θ) :
    (d.substBound0 e).oa ⊆ d.oa ∪ e.oa := oa_substBoundAt_subset [] d e

/-- Capture-free substitution of a closed-context derivation `m : NDeriv L [] θ` for every open
assumption `assume θ` in `d`. -/
def substOpen :
    ∀ {Γ : List (Formula α)} {φ : Formula α},
      NDeriv L Γ φ → (θ : Formula α) → NDeriv L [] θ → NDeriv L Γ φ
  | Γ, _, .assume φ, θ, m =>
      if h : φ = θ then
        castFormula h.symm (castCtx (List.append_nil Γ) (m.liftPrefix Γ))
      else
        .assume φ
  | _, _, .bound i, _, _ => .bound i
  | _, _, .impI φ ψ d, θ, m => .impI φ ψ (d.substOpen θ m)
  | _, _, .impE d₁ d₂, θ, m => .impE (d₁.substOpen θ m) (d₂.substOpen θ m)
  | _, _, .andI d₁ d₂, θ, m => .andI (d₁.substOpen θ m) (d₂.substOpen θ m)
  | _, _, .andE1 d, θ, m => .andE1 (d.substOpen θ m)
  | _, _, .andE2 d, θ, m => .andE2 (d.substOpen θ m)
  | _, _, .orI1 ψ d, θ, m => .orI1 ψ (d.substOpen θ m)
  | _, _, .orI2 φ d, θ, m => .orI2 φ (d.substOpen θ m)
  | _, _, .orE d₁ d₂ d₃, θ, m =>
      .orE (d₁.substOpen θ m) (d₂.substOpen θ m) (d₃.substOpen θ m)
  | _, _, .cnegCnegI h d, θ, m => .cnegCnegI h (d.substOpen θ m)
  | _, _, .cnegCnegE h d, θ, m => .cnegCnegE h (d.substOpen θ m)
  | _, _, .cnegImpI h φ ψ d, θ, m => .cnegImpI h φ ψ (d.substOpen θ m)
  | _, _, .cnegImpE h d₁ d₂, θ, m => .cnegImpE h (d₁.substOpen θ m) (d₂.substOpen θ m)
  | _, _, .cnegAndI1 h ψ d, θ, m => .cnegAndI1 h ψ (d.substOpen θ m)
  | _, _, .cnegAndI2 h φ d, θ, m => .cnegAndI2 h φ (d.substOpen θ m)
  | _, _, .cnegAndE h d₁ d₂ d₃, θ, m =>
      .cnegAndE h (d₁.substOpen θ m) (d₂.substOpen θ m) (d₃.substOpen θ m)
  | _, _, .cnegOrI h d₁ d₂, θ, m => .cnegOrI h (d₁.substOpen θ m) (d₂.substOpen θ m)
  | _, _, .cnegOrE1 h d, θ, m => .cnegOrE1 h (d.substOpen θ m)
  | _, _, .cnegOrE2 h d, θ, m => .cnegOrE2 h (d.substOpen θ m)
  | _, _, .emRule h φ d₁ d₂, θ, m => .emRule h φ (d₁.substOpen θ m) (d₂.substOpen θ m)
  | _, _, .gemRule h φ ψ d₁ d₂, θ, m =>
      .gemRule h φ ψ (d₁.substOpen θ m) (d₂.substOpen θ m)

/-- Substituting `m` for open assumption `θ` yields at most `(d.oa.erase θ) ∪ m.oa`. -/
theorem oa_substOpen_subset (θ : Formula α) (m : NDeriv L [] θ) {Γ : List (Formula α)}
    {φ : Formula α} (d : NDeriv L Γ φ) : (d.substOpen θ m).oa ⊆ d.oa.erase θ ∪ m.oa := by
  induction d with
  | assume φ =>
      simp only [substOpen]
      split_ifs with h
      · subst h; simp
      · simp [finset_erase_singleton_ne h]
  | bound => simp [substOpen]
  | impI _ _ _ ih | andE1 _ ih | andE2 _ ih | orI1 _ _ ih | orI2 _ _ ih
  | cnegCnegI _ _ ih | cnegCnegE _ _ ih | cnegImpI _ _ _ _ ih
  | cnegAndI1 _ _ _ ih | cnegAndI2 _ _ _ ih | cnegOrE1 _ _ ih | cnegOrE2 _ _ ih => exact ih
  | impE _ _ ih₁ ih₂ | andI _ _ ih₁ ih₂ | cnegImpE _ _ _ ih₁ ih₂
  | cnegOrI _ _ _ ih₁ ih₂ | emRule _ _ _ _ ih₁ ih₂ | gemRule _ _ _ _ _ ih₁ ih₂ =>
      simp only [substOpen, oa, finset_erase_union]
      exact Finset.union_subset
        (ih₁.trans (Finset.union_subset_union_left Finset.subset_union_left))
        (ih₂.trans (Finset.union_subset_union_left Finset.subset_union_right))
  | orE _ _ _ ih₁ ih₂ ih₃ | cnegAndE _ _ _ _ ih₁ ih₂ ih₃ =>
      simp only [substOpen, oa, finset_erase_union]
      exact Finset.union_subset (Finset.union_subset
        (ih₁.trans (Finset.union_subset_union_left
          (Finset.subset_union_left.trans Finset.subset_union_left)))
        (ih₂.trans (Finset.union_subset_union_left
          (Finset.subset_union_right.trans Finset.subset_union_left))))
        (ih₃.trans (Finset.union_subset_union_left Finset.subset_union_right))

private lemma isIntroOrElimSplit_substOpen (θ : Formula α) (m : NDeriv L [] θ)
    (hm : m.isIntroOrElimSplit = false) {Γ : List (Formula α)} {φ : Formula α}
    (d : NDeriv L Γ φ) : (d.substOpen θ m).isIntroOrElimSplit = d.isIntroOrElimSplit := by
  cases d with
  | assume => simp only [substOpen]; split_ifs <;> simp [hm]
  | _ => rfl

private lemma isNormal_substOpen (θ : Formula α) (m : NDeriv L [] θ) {Γ : List (Formula α)}
    {φ : Formula α} (d : NDeriv L Γ φ) (hd : d.isNormal = true) (hm : m.isNormal = true)
    (hmSplit : m.isIntroOrElimSplit = false) : (d.substOpen θ m).isNormal = true := by
  induction d with
  | assume => simp only [substOpen]; split_ifs <;> simp [hm]
  | bound => rfl
  | impI _ _ _ ih | orI1 _ _ ih | orI2 _ _ ih | cnegCnegI _ _ ih | cnegImpI _ _ _ _ ih
  | cnegAndI1 _ _ _ ih | cnegAndI2 _ _ _ ih => exact ih hd
  | andI _ _ ih₁ ih₂ | cnegOrI _ _ _ ih₁ ih₂ | emRule _ _ _ _ ih₁ ih₂
  | gemRule _ _ _ _ _ ih₁ ih₂ =>
      simp only [substOpen, isNormal, Bool.and_eq_true] at hd ⊢; exact ⟨ih₁ hd.1, ih₂ hd.2⟩
  | andE1 _ ih | andE2 _ ih | cnegCnegE _ _ ih | cnegOrE1 _ _ ih | cnegOrE2 _ _ ih =>
      simp only [substOpen, isNormal, Bool.and_eq_true] at hd ⊢
      rw [isIntroOrElimSplit_substOpen θ m hmSplit]; exact ⟨hd.1, ih hd.2⟩
  | impE _ _ ih₁ ih₂ | cnegImpE _ _ _ ih₁ ih₂ =>
      simp only [substOpen, isNormal, Bool.and_eq_true] at hd ⊢
      rw [isIntroOrElimSplit_substOpen θ m hmSplit]; exact ⟨⟨hd.1.1, ih₁ hd.1.2⟩, ih₂ hd.2⟩
  | orE _ _ _ ih₁ ih₂ ih₃ | cnegAndE _ _ _ _ ih₁ ih₂ ih₃ =>
      simp only [substOpen, isNormal, Bool.and_eq_true] at hd ⊢
      rw [isIntroOrElimSplit_substOpen θ m hmSplit]
      exact ⟨⟨⟨hd.1.1.1, ih₁ hd.1.1.2⟩, ih₂ hd.1.2⟩, ih₃ hd.2⟩

/-- Substituting a non-splitting normal derivation for an open assumption preserves `IsNormal`. -/
theorem IsNormal.substOpen {θ : Formula α} {m : NDeriv L [] θ} {Γ : List (Formula α)}
    {φ : Formula α} {d : NDeriv L Γ φ} (hd : d.IsNormal) (hm : m.IsNormal)
    (hmSplit : m.isIntroOrElimSplit = false) : (d.substOpen θ m).IsNormal :=
  isNormal_substOpen θ m d hd hm hmSplit

/-- Capture-free abstraction (discharge) of every open assumption `assume θ` in `d` into the
newly inserted bound assumption at index `Δ.length`. -/
def abstractOpen (Δ : List (Formula α)) (θ : Formula α) {Γ : List (Formula α)}
    {φ : Formula α} (d : NDeriv L (Δ ++ Γ) φ) : NDeriv L (Δ ++ θ :: Γ) φ :=
  mapRen (some θ) (insertFin Δ θ Γ) (get_insertFin Δ θ Γ) ⟨Δ.length, by simp⟩
    (fun θ' h ↦ by cases h; exact get_insertIdx Δ θ Γ) d

/-- Capture-free abstraction (discharge) of every open assumption `assume θ` into index `0`. -/
def abstractOpen0 (θ : Formula α) {Γ : List (Formula α)} {φ : Formula α}
    (d : NDeriv L Γ φ) : NDeriv L (θ :: Γ) φ :=
  d.abstractOpen [] θ

@[simp, grind =] theorem oa_abstractOpen (Δ : List (Formula α)) (θ : Formula α) {Γ φ}
    (d : NDeriv L (Δ ++ Γ) φ) : (d.abstractOpen Δ θ).oa = d.oa.erase θ :=
  oa_mapRen (some θ) _ _ _ _ d
@[simp, grind =] theorem oa_abstractOpen0 (θ : Formula α) {Γ φ} (d : NDeriv L Γ φ) :
    (d.abstractOpen0 θ).oa = d.oa.erase θ := oa_abstractOpen [] θ d
@[simp, grind =] lemma isIntroOrElimSplit_abstractOpen (Δ : List (Formula α)) (θ : Formula α)
    {Γ φ} (d : NDeriv L (Δ ++ Γ) φ) :
    (d.abstractOpen Δ θ).isIntroOrElimSplit = d.isIntroOrElimSplit :=
  isIntroOrElimSplit_mapRen (some θ) _ _ _ _ d
@[simp, grind =] lemma isIntroOrElimSplit_abstractOpen0 (θ : Formula α) {Γ φ}
    (d : NDeriv L Γ φ) : (d.abstractOpen0 θ).isIntroOrElimSplit = d.isIntroOrElimSplit :=
  isIntroOrElimSplit_abstractOpen [] θ d
@[simp, grind =] theorem isNormal_abstractOpen (Δ : List (Formula α)) (θ : Formula α) {Γ φ}
    (d : NDeriv L (Δ ++ Γ) φ) : (d.abstractOpen Δ θ).isNormal = d.isNormal :=
  isNormal_mapRen (some θ) _ _ _ _ d
@[simp, grind =] theorem isNormal_abstractOpen0 (θ : Formula α) {Γ φ} (d : NDeriv L Γ φ) :
    (d.abstractOpen0 θ).isNormal = d.isNormal := isNormal_abstractOpen [] θ d

/-- Open-assumption abstraction at `Δ.length` preserves normality (`IsNormal`). -/
theorem IsNormal.abstractOpen {Δ Γ : List (Formula α)} {θ φ : Formula α}
    {d : NDeriv L (Δ ++ Γ) φ} (hd : d.IsNormal) : (d.abstractOpen Δ θ).IsNormal := by
  simpa [IsNormal] using hd

/-- Open-assumption abstraction at index `0` preserves normality (`IsNormal`). -/
theorem IsNormal.abstractOpen0 {Γ : List (Formula α)} {θ φ : Formula α}
    {d : NDeriv L Γ φ} (hd : d.IsNormal) : (d.abstractOpen0 θ).IsNormal := hd.abstractOpen

end NDeriv

/-! ### Elimination Frames and Prawitz-Style Reduction Relation -/

/-- One-step elimination context `ElimFrame L Γ χ δ` representing an elimination rule whose major
premise has formula `χ` and context `Γ`, storing any minor premises. -/
inductive ElimFrame {α : Type u} [DecidableEq α] (L : NatDedSystem) :
    List (Formula α) → Formula α → Formula α → Type u
  /-- Implication elimination frame `(→E)` waiting for major premise `φ → ψ`. -/
  | impE {φ ψ Γ} : NDeriv L Γ φ → ElimFrame L Γ (.imp φ ψ) ψ
  /-- First conjunction elimination frame `(∧E1)`. -/
  | andE1 {φ ψ Γ} : ElimFrame L Γ (.and φ ψ) φ
  /-- Second conjunction elimination frame `(∧E2)`. -/
  | andE2 {φ ψ Γ} : ElimFrame L Γ (.and φ ψ) ψ
  /-- Disjunction elimination frame `(∨E)` waiting for major premise `φ ∨ ψ`. -/
  | orE {φ ψ δ Γ} : NDeriv L (φ :: Γ) δ → NDeriv L (ψ :: Γ) δ → ElimFrame L Γ (.or φ ψ) δ
  /-- Double negation elimination frame `(∼∼E)`. -/
  | cnegCnegE (hNeg : L.hasNeg = true) {φ Γ} : ElimFrame L Γ (.cneg (.cneg φ)) φ
  /-- Negated implication elimination frame `(∼→E)` waiting for major premise `∼(φ → ψ)`. -/
  | cnegImpE (hNeg : L.hasNeg = true) {φ ψ Γ} :
      NDeriv L Γ φ → ElimFrame L Γ (.cneg (.imp φ ψ)) (.cneg ψ)
  /-- Negated conjunction elimination frame `(∼∧E)` waiting for major premise `∼(φ ∧ ψ)`. -/
  | cnegAndE (hNeg : L.hasNeg = true) {φ ψ δ Γ} :
      NDeriv L (.cneg φ :: Γ) δ → NDeriv L (.cneg ψ :: Γ) δ →
      ElimFrame L Γ (.cneg (.and φ ψ)) δ
  /-- First negated disjunction elimination frame `(∼∨E1)`. -/
  | cnegOrE1 (hNeg : L.hasNeg = true) {φ ψ Γ} : ElimFrame L Γ (.cneg (.or φ ψ)) (.cneg φ)
  /-- Second negated disjunction elimination frame `(∼∨E2)`. -/
  | cnegOrE2 (hNeg : L.hasNeg = true) {φ ψ Γ} : ElimFrame L Γ (.cneg (.or φ ψ)) (.cneg ψ)

namespace ElimFrame

variable {α : Type u} [DecidableEq α] {L : NatDedSystem}

/-- Plug a major-premise derivation `d : NDeriv L Γ χ` into an elimination frame `F`. -/
def apply : ∀ {Γ : List (Formula α)} {χ δ : Formula α},
    ElimFrame L Γ χ δ → NDeriv L Γ χ → NDeriv L Γ δ
  | _, _, _, .impE e, d => .impE d e
  | _, _, _, .andE1, d => .andE1 d
  | _, _, _, .andE2, d => .andE2 d
  | _, _, _, .orE e₁ e₂, d => .orE d e₁ e₂
  | _, _, _, .cnegCnegE h, d => .cnegCnegE h d
  | _, _, _, .cnegImpE h e, d => .cnegImpE h d e
  | _, _, _, .cnegAndE h e₁ e₂, d => .cnegAndE h d e₁ e₂
  | _, _, _, .cnegOrE1 h, d => .cnegOrE1 h d
  | _, _, _, .cnegOrE2 h, d => .cnegOrE2 h d

/-- Capture-free lifting of the minor premises in an elimination frame under a binder `θ`. -/
def lift (θ : Formula α) : ∀ {Γ : List (Formula α)} {χ δ : Formula α},
    ElimFrame L Γ χ δ → ElimFrame L (θ :: Γ) χ δ
  | _, _, _, .impE e => .impE (e.insertCtx0 θ)
  | _, _, _, .andE1 => .andE1
  | _, _, _, .andE2 => .andE2
  | _, _, _, .orE (φ := φ) (ψ := ψ) e₁ e₂ =>
      .orE (e₁.insertCtxAt [φ] θ) (e₂.insertCtxAt [ψ] θ)
  | _, _, _, .cnegCnegE h => .cnegCnegE h
  | _, _, _, .cnegImpE h e => .cnegImpE h (e.insertCtx0 θ)
  | _, _, _, .cnegAndE h (φ := φ) (ψ := ψ) e₁ e₂ =>
      .cnegAndE h (e₁.insertCtxAt [.cneg φ] θ) (e₂.insertCtxAt [.cneg ψ] θ)
  | _, _, _, .cnegOrE1 h => .cnegOrE1 h
  | _, _, _, .cnegOrE2 h => .cnegOrE2 h

/-- Open assumptions occurring in the minor premises of an elimination frame. -/
def oa : ∀ {Γ : List (Formula α)} {χ δ : Formula α},
    ElimFrame L Γ χ δ → Finset (Formula α)
  | _, _, _, .impE e => e.oa
  | _, _, _, .andE1 | _, _, _, .andE2 | _, _, _, .cnegCnegE _
  | _, _, _, .cnegOrE1 _ | _, _, _, .cnegOrE2 _ => ∅
  | _, _, _, .orE e₁ e₂ | _, _, _, .cnegAndE _ e₁ e₂ => e₁.oa ∪ e₂.oa
  | _, _, _, .cnegImpE _ e => e.oa

/-- Whether all minor premises stored in an elimination frame are normal. -/
def isNormal : ∀ {Γ : List (Formula α)} {χ δ : Formula α}, ElimFrame L Γ χ δ → Bool
  | _, _, _, .impE e | _, _, _, .cnegImpE _ e => e.isNormal
  | _, _, _, .andE1 | _, _, _, .andE2 | _, _, _, .cnegCnegE _
  | _, _, _, .cnegOrE1 _ | _, _, _, .cnegOrE2 _ => true
  | _, _, _, .orE e₁ e₂ | _, _, _, .cnegAndE _ e₁ e₂ => e₁.isNormal && e₂.isNormal

/-- Propositional normality of the minor premises stored in an elimination frame. -/
def IsNormal {Γ : List (Formula α)} {χ δ : Formula α} (F : ElimFrame L Γ χ δ) : Prop :=
  F.isNormal = true

section
variable {Γ : List (Formula α)} {χ δ : Formula α}

@[simp, grind =] theorem oa_lift (θ : Formula α) (F : ElimFrame L Γ χ δ) :
    (F.lift θ).oa = F.oa := by cases F <;> simp [lift, oa]
@[simp, grind =] theorem oa_apply (F : ElimFrame L Γ χ δ) (d : NDeriv L Γ χ) :
    (F.apply d).oa = d.oa ∪ F.oa := by cases F <;> simp [apply, oa, Finset.union_assoc]
@[simp, grind =] theorem isNormal_lift (θ : Formula α) (F : ElimFrame L Γ χ δ) :
    (F.lift θ).isNormal = F.isNormal := by cases F <;> simp [lift, isNormal]
@[simp, grind =] theorem isNormal_apply (F : ElimFrame L Γ χ δ) (d : NDeriv L Γ χ) :
    (F.apply d).isNormal = (!d.isIntroOrElimSplit && d.isNormal && F.isNormal) := by
  cases F <;> simp [apply, isNormal, Bool.and_assoc]

theorem isNormal_apply_iff (F : ElimFrame L Γ χ δ) (d : NDeriv L Γ χ) :
    (F.apply d).IsNormal ↔ d.isIntroOrElimSplit = false ∧ d.IsNormal ∧ F.IsNormal := by
  simp [NDeriv.IsNormal, IsNormal, isNormal_apply, Bool.and_eq_true, and_assoc]

end

end ElimFrame

/-- One-step Prawitz-style reduction relation `≫` on `NDeriv L Γ φ`, consisting of the eleven
$\beta$-redexes, the four commuting reductions for `(∨E)`, `(∼∧E)`, `(EM)`, and `(GEM)`, and
congruence closure under every inference rule. -/
inductive Reduces {α : Type u} [DecidableEq α] (L : NatDedSystem) :
    ∀ {Γ : List (Formula α)} {φ : Formula α}, NDeriv L Γ φ → NDeriv L Γ φ → Prop
  /-- Beta reduction for `(→I)/(→E)`. -/
  | betaImp {φ ψ : Formula α} {Γ : List (Formula α)}
      (d : NDeriv L (φ :: Γ) ψ) (e : NDeriv L Γ φ) :
      Reduces L (.impE (.impI φ ψ d) e) (d.substBound0 e)
  /-- First beta reduction for `(∧I)/(∧E1)`. -/
  | betaAnd1 {φ ψ : Formula α} {Γ : List (Formula α)}
      (d₁ : NDeriv L Γ φ) (d₂ : NDeriv L Γ ψ) : Reduces L (.andE1 (.andI d₁ d₂)) d₁
  /-- Second beta reduction for `(∧I)/(∧E2)`. -/
  | betaAnd2 {φ ψ : Formula α} {Γ : List (Formula α)}
      (d₁ : NDeriv L Γ φ) (d₂ : NDeriv L Γ ψ) : Reduces L (.andE2 (.andI d₁ d₂)) d₂
  /-- First beta reduction for `(∨I1)/(∨E)`. -/
  | betaOr1 {φ ψ γ : Formula α} {Γ : List (Formula α)}
      (d : NDeriv L Γ φ) (e₁ : NDeriv L (φ :: Γ) γ) (e₂ : NDeriv L (ψ :: Γ) γ) :
      Reduces L (.orE (.orI1 ψ d) e₁ e₂) (e₁.substBound0 d)
  /-- Second beta reduction for `(∨I2)/(∨E)`. -/
  | betaOr2 {φ ψ γ : Formula α} {Γ : List (Formula α)}
      (d : NDeriv L Γ ψ) (e₁ : NDeriv L (φ :: Γ) γ) (e₂ : NDeriv L (ψ :: Γ) γ) :
      Reduces L (.orE (.orI2 φ d) e₁ e₂) (e₂.substBound0 d)
  /-- Beta reduction for `(∼∼I)/(∼∼E)`. -/
  | betaCnegCneg (hNeg₁ hNeg₂ : L.hasNeg = true) {φ : Formula α} {Γ : List (Formula α)}
      (d : NDeriv L Γ φ) : Reduces L (.cnegCnegE hNeg₁ (.cnegCnegI hNeg₂ d)) d
  /-- Beta reduction for `(∼→I)/(∼→E)`. -/
  | betaCnegImp (hNeg₁ hNeg₂ : L.hasNeg = true) {φ ψ : Formula α} {Γ : List (Formula α)}
      (d : NDeriv L (φ :: Γ) (.cneg ψ)) (e : NDeriv L Γ φ) :
      Reduces L (.cnegImpE hNeg₁ (.cnegImpI hNeg₂ φ ψ d) e) (d.substBound0 e)
  /-- First beta reduction for `(∼∧I1)/(∼∧E)`. -/
  | betaCnegAnd1 (hNeg₁ hNeg₂ : L.hasNeg = true) {φ ψ γ : Formula α} {Γ : List (Formula α)}
      (d : NDeriv L Γ (.cneg φ)) (e₁ : NDeriv L (.cneg φ :: Γ) γ)
      (e₂ : NDeriv L (.cneg ψ :: Γ) γ) :
      Reduces L (.cnegAndE hNeg₁ (.cnegAndI1 hNeg₂ ψ d) e₁ e₂) (e₁.substBound0 d)
  /-- Second beta reduction for `(∼∧I2)/(∼∧E)`. -/
  | betaCnegAnd2 (hNeg₁ hNeg₂ : L.hasNeg = true) {φ ψ γ : Formula α} {Γ : List (Formula α)}
      (d : NDeriv L Γ (.cneg ψ)) (e₁ : NDeriv L (.cneg φ :: Γ) γ)
      (e₂ : NDeriv L (.cneg ψ :: Γ) γ) :
      Reduces L (.cnegAndE hNeg₁ (.cnegAndI2 hNeg₂ φ d) e₁ e₂) (e₂.substBound0 d)
  /-- First beta reduction for `(∼∨I)/(∼∨E1)`. -/
  | betaCnegOr1 (hNeg₁ hNeg₂ : L.hasNeg = true) {φ ψ : Formula α} {Γ : List (Formula α)}
      (d₁ : NDeriv L Γ (.cneg φ)) (d₂ : NDeriv L Γ (.cneg ψ)) :
      Reduces L (.cnegOrE1 hNeg₁ (.cnegOrI hNeg₂ d₁ d₂)) d₁
  /-- Second beta reduction for `(∼∨I)/(∼∨E2)`. -/
  | betaCnegOr2 (hNeg₁ hNeg₂ : L.hasNeg = true) {φ ψ : Formula α} {Γ : List (Formula α)}
      (d₁ : NDeriv L Γ (.cneg φ)) (d₂ : NDeriv L Γ (.cneg ψ)) :
      Reduces L (.cnegOrE2 hNeg₁ (.cnegOrI hNeg₂ d₁ d₂)) d₂
  /-- Commuting reduction for `(∨E)` under an elimination frame `F`. -/
  | commOrE {φ ψ γ δ : Formula α} {Γ : List (Formula α)} (F : ElimFrame L Γ γ δ)
      (d₁ : NDeriv L Γ (.or φ ψ)) (d₂ : NDeriv L (φ :: Γ) γ) (d₃ : NDeriv L (ψ :: Γ) γ) :
      Reduces L (F.apply (.orE d₁ d₂ d₃))
        (.orE d₁ ((F.lift φ).apply d₂) ((F.lift ψ).apply d₃))
  /-- Commuting reduction for `(∼∧E)` under an elimination frame `F`. -/
  | commCnegAndE (hNeg : L.hasNeg = true) {φ ψ γ δ : Formula α} {Γ : List (Formula α)}
      (F : ElimFrame L Γ γ δ) (d₁ : NDeriv L Γ (.cneg (.and φ ψ)))
      (d₂ : NDeriv L (.cneg φ :: Γ) γ) (d₃ : NDeriv L (.cneg ψ :: Γ) γ) :
      Reduces L (F.apply (.cnegAndE hNeg d₁ d₂ d₃))
        (.cnegAndE hNeg d₁ ((F.lift (.cneg φ)).apply d₂) ((F.lift (.cneg ψ)).apply d₃))
  /-- Commuting reduction for `(EM)` under an elimination frame `F`. -/
  | commEM (hEM : L.hasEM = true) (φ : Formula α) {γ δ : Formula α} {Γ : List (Formula α)}
      (F : ElimFrame L Γ γ δ) (d₁ : NDeriv L (.cneg φ :: Γ) γ) (d₂ : NDeriv L (φ :: Γ) γ) :
      Reduces L (F.apply (.emRule hEM φ d₁ d₂))
        (.emRule hEM φ ((F.lift (.cneg φ)).apply d₁) ((F.lift φ).apply d₂))
  /-- Commuting reduction for `(GEM)` under an elimination frame `F`. -/
  | commGEM (hGEM : L.hasGEM = true) (φ ψ : Formula α) {γ δ : Formula α}
      {Γ : List (Formula α)} (F : ElimFrame L Γ γ δ)
      (d₁ : NDeriv L (.imp φ ψ :: Γ) γ) (d₂ : NDeriv L (φ :: Γ) γ) :
      Reduces L (F.apply (.gemRule hGEM φ ψ d₁ d₂))
        (.gemRule hGEM φ ψ ((F.lift (.imp φ ψ)).apply d₁) ((F.lift φ).apply d₂))
  /-- Congruence under `(→I)`. -/
  | congImpI (φ ψ : Formula α) {Γ : List (Formula α)} {d d' : NDeriv L (φ :: Γ) ψ} :
      Reduces L d d' → Reduces L (.impI φ ψ d) (.impI φ ψ d')
  /-- Congruence in the major premise of `(→E)`. -/
  | congImpEL {φ ψ : Formula α} {Γ : List (Formula α)} {d₁ d₁' : NDeriv L Γ (.imp φ ψ)}
      (d₂ : NDeriv L Γ φ) : Reduces L d₁ d₁' → Reduces L (.impE d₁ d₂) (.impE d₁' d₂)
  /-- Congruence in the minor premise of `(→E)`. -/
  | congImpER {φ ψ : Formula α} {Γ : List (Formula α)} (d₁ : NDeriv L Γ (.imp φ ψ))
      {d₂ d₂' : NDeriv L Γ φ} : Reduces L d₂ d₂' → Reduces L (.impE d₁ d₂) (.impE d₁ d₂')
  /-- Congruence in the left premise of `(∧I)`. -/
  | congAndIL {φ ψ : Formula α} {Γ : List (Formula α)} {d₁ d₁' : NDeriv L Γ φ}
      (d₂ : NDeriv L Γ ψ) : Reduces L d₁ d₁' → Reduces L (.andI d₁ d₂) (.andI d₁' d₂)
  /-- Congruence in the right premise of `(∧I)`. -/
  | congAndIR {φ ψ : Formula α} {Γ : List (Formula α)} (d₁ : NDeriv L Γ φ)
      {d₂ d₂' : NDeriv L Γ ψ} : Reduces L d₂ d₂' → Reduces L (.andI d₁ d₂) (.andI d₁ d₂')
  /-- Congruence under `(∧E1)`. -/
  | congAndE1 {φ ψ Γ} {d d' : NDeriv L Γ (.and φ ψ)} :
      Reduces L d d' → Reduces L (.andE1 d) (.andE1 d')
  /-- Congruence under `(∧E2)`. -/
  | congAndE2 {φ ψ Γ} {d d' : NDeriv L Γ (.and φ ψ)} :
      Reduces L d d' → Reduces L (.andE2 d) (.andE2 d')
  /-- Congruence under `(∨I1)`. -/
  | congOrI1 {φ Γ} (ψ : Formula α) {d d' : NDeriv L Γ φ} :
      Reduces L d d' → Reduces L (.orI1 ψ d) (.orI1 ψ d')
  /-- Congruence under `(∨I2)`. -/
  | congOrI2 (φ : Formula α) {ψ Γ} {d d' : NDeriv L Γ ψ} :
      Reduces L d d' → Reduces L (.orI2 φ d) (.orI2 φ d')
  /-- Congruence in the major premise of `(∨E)`. -/
  | congOrEMaj {φ ψ γ Γ} {d₁ d₁' : NDeriv L Γ (.or φ ψ)}
      (d₂ : NDeriv L (φ :: Γ) γ) (d₃ : NDeriv L (ψ :: Γ) γ) :
      Reduces L d₁ d₁' → Reduces L (.orE d₁ d₂ d₃) (.orE d₁' d₂ d₃)
  /-- Congruence in the first minor premise of `(∨E)`. -/
  | congOrEL {φ ψ γ Γ} (d₁ : NDeriv L Γ (.or φ ψ)) {d₂ d₂' : NDeriv L (φ :: Γ) γ}
      (d₃ : NDeriv L (ψ :: Γ) γ) : Reduces L d₂ d₂' → Reduces L (.orE d₁ d₂ d₃) (.orE d₁ d₂' d₃)
  /-- Congruence in the second minor premise of `(∨E)`. -/
  | congOrER {φ ψ γ Γ} (d₁ : NDeriv L Γ (.or φ ψ)) (d₂ : NDeriv L (φ :: Γ) γ)
      {d₃ d₃' : NDeriv L (ψ :: Γ) γ} :
      Reduces L d₃ d₃' → Reduces L (.orE d₁ d₂ d₃) (.orE d₁ d₂ d₃')
  /-- Congruence under `(∼∼I)`. -/
  | congCnegCnegI (hNeg : L.hasNeg = true) {φ Γ} {d d' : NDeriv L Γ φ} :
      Reduces L d d' → Reduces L (.cnegCnegI hNeg d) (.cnegCnegI hNeg d')
  /-- Congruence under `(∼∼E)`. -/
  | congCnegCnegE (hNeg : L.hasNeg = true) {φ Γ} {d d' : NDeriv L Γ (.cneg (.cneg φ))} :
      Reduces L d d' → Reduces L (.cnegCnegE hNeg d) (.cnegCnegE hNeg d')
  /-- Congruence under `(∼→I)`. -/
  | congCnegImpI (hNeg : L.hasNeg = true) (φ ψ : Formula α) {Γ}
      {d d' : NDeriv L (φ :: Γ) (.cneg ψ)} :
      Reduces L d d' → Reduces L (.cnegImpI hNeg φ ψ d) (.cnegImpI hNeg φ ψ d')
  /-- Congruence in the major premise of `(∼→E)`. -/
  | congCnegImpEL (hNeg : L.hasNeg = true) {φ ψ Γ} {d₁ d₁' : NDeriv L Γ (.cneg (.imp φ ψ))}
      (d₂ : NDeriv L Γ φ) :
      Reduces L d₁ d₁' → Reduces L (.cnegImpE hNeg d₁ d₂) (.cnegImpE hNeg d₁' d₂)
  /-- Congruence in the minor premise of `(∼→E)`. -/
  | congCnegImpER (hNeg : L.hasNeg = true) {φ ψ Γ} (d₁ : NDeriv L Γ (.cneg (.imp φ ψ)))
      {d₂ d₂' : NDeriv L Γ φ} :
      Reduces L d₂ d₂' → Reduces L (.cnegImpE hNeg d₁ d₂) (.cnegImpE hNeg d₁ d₂')
  /-- Congruence under `(∼∧I1)`. -/
  | congCnegAndI1 (hNeg : L.hasNeg = true) {φ Γ} (ψ : Formula α) {d d' : NDeriv L Γ (.cneg φ)} :
      Reduces L d d' → Reduces L (.cnegAndI1 hNeg ψ d) (.cnegAndI1 hNeg ψ d')
  /-- Congruence under `(∼∧I2)`. -/
  | congCnegAndI2 (hNeg : L.hasNeg = true) (φ : Formula α) {ψ Γ} {d d' : NDeriv L Γ (.cneg ψ)} :
      Reduces L d d' → Reduces L (.cnegAndI2 hNeg φ d) (.cnegAndI2 hNeg φ d')
  /-- Congruence in the major premise of `(∼∧E)`. -/
  | congCnegAndEMaj (hNeg : L.hasNeg = true) {φ ψ γ Γ} {d₁ d₁' : NDeriv L Γ (.cneg (.and φ ψ))}
      (d₂ : NDeriv L (.cneg φ :: Γ) γ) (d₃ : NDeriv L (.cneg ψ :: Γ) γ) :
      Reduces L d₁ d₁' → Reduces L (.cnegAndE hNeg d₁ d₂ d₃) (.cnegAndE hNeg d₁' d₂ d₃)
  /-- Congruence in the first minor premise of `(∼∧E)`. -/
  | congCnegAndEL (hNeg : L.hasNeg = true) {φ ψ γ Γ} (d₁ : NDeriv L Γ (.cneg (.and φ ψ)))
      {d₂ d₂' : NDeriv L (.cneg φ :: Γ) γ} (d₃ : NDeriv L (.cneg ψ :: Γ) γ) :
      Reduces L d₂ d₂' → Reduces L (.cnegAndE hNeg d₁ d₂ d₃) (.cnegAndE hNeg d₁ d₂' d₃)
  /-- Congruence in the second minor premise of `(∼∧E)`. -/
  | congCnegAndER (hNeg : L.hasNeg = true) {φ ψ γ Γ} (d₁ : NDeriv L Γ (.cneg (.and φ ψ)))
      (d₂ : NDeriv L (.cneg φ :: Γ) γ) {d₃ d₃' : NDeriv L (.cneg ψ :: Γ) γ} :
      Reduces L d₃ d₃' → Reduces L (.cnegAndE hNeg d₁ d₂ d₃) (.cnegAndE hNeg d₁ d₂ d₃')
  /-- Congruence in the left premise of `(∼∨I)`. -/
  | congCnegOrIL (hNeg : L.hasNeg = true) {φ ψ Γ} {d₁ d₁' : NDeriv L Γ (.cneg φ)}
      (d₂ : NDeriv L Γ (.cneg ψ)) :
      Reduces L d₁ d₁' → Reduces L (.cnegOrI hNeg d₁ d₂) (.cnegOrI hNeg d₁' d₂)
  /-- Congruence in the right premise of `(∼∨I)`. -/
  | congCnegOrIR (hNeg : L.hasNeg = true) {φ ψ Γ} (d₁ : NDeriv L Γ (.cneg φ))
      {d₂ d₂' : NDeriv L Γ (.cneg ψ)} :
      Reduces L d₂ d₂' → Reduces L (.cnegOrI hNeg d₁ d₂) (.cnegOrI hNeg d₁ d₂')
  /-- Congruence under `(∼∨E1)`. -/
  | congCnegOrE1 (hNeg : L.hasNeg = true) {φ ψ Γ} {d d' : NDeriv L Γ (.cneg (.or φ ψ))} :
      Reduces L d d' → Reduces L (.cnegOrE1 hNeg d) (.cnegOrE1 hNeg d')
  /-- Congruence under `(∼∨E2)`. -/
  | congCnegOrE2 (hNeg : L.hasNeg = true) {φ ψ Γ} {d d' : NDeriv L Γ (.cneg (.or φ ψ))} :
      Reduces L d d' → Reduces L (.cnegOrE2 hNeg d) (.cnegOrE2 hNeg d')
  /-- Congruence in the left premise of `(EM)`. -/
  | congEML (hEM : L.hasEM = true) (φ : Formula α) {γ Γ} {d₁ d₁' : NDeriv L (.cneg φ :: Γ) γ}
      (d₂ : NDeriv L (φ :: Γ) γ) :
      Reduces L d₁ d₁' → Reduces L (.emRule hEM φ d₁ d₂) (.emRule hEM φ d₁' d₂)
  /-- Congruence in the right premise of `(EM)`. -/
  | congEMR (hEM : L.hasEM = true) (φ : Formula α) {γ Γ} (d₁ : NDeriv L (.cneg φ :: Γ) γ)
      {d₂ d₂' : NDeriv L (φ :: Γ) γ} :
      Reduces L d₂ d₂' → Reduces L (.emRule hEM φ d₁ d₂) (.emRule hEM φ d₁ d₂')
  /-- Congruence in the left premise of `(GEM)`. -/
  | congGEML (hGEM : L.hasGEM = true) (φ ψ : Formula α) {γ Γ}
      {d₁ d₁' : NDeriv L (.imp φ ψ :: Γ) γ} (d₂ : NDeriv L (φ :: Γ) γ) :
      Reduces L d₁ d₁' → Reduces L (.gemRule hGEM φ ψ d₁ d₂) (.gemRule hGEM φ ψ d₁' d₂)
  /-- Congruence in the right premise of `(GEM)`. -/
  | congGEMR (hGEM : L.hasGEM = true) (φ ψ : Formula α) {γ Γ}
      (d₁ : NDeriv L (.imp φ ψ :: Γ) γ) {d₂ d₂' : NDeriv L (φ :: Γ) γ} :
      Reduces L d₂ d₂' → Reduces L (.gemRule hGEM φ ψ d₁ d₂) (.gemRule hGEM φ ψ d₁ d₂')

section ReductionProperties

variable {α : Type u} [DecidableEq α] {L : NatDedSystem}

/-- Open assumptions can only stay the same or shrink along a reduction step `d ≫ d'`. -/
theorem Reduces.oa_subset {Γ : List (Formula α)} {φ : Formula α} {d d' : NDeriv L Γ φ}
    (h : Reduces L d d') : d'.oa ⊆ d.oa := by
  induction h with
  | betaImp d e | betaCnegImp _ _ d e => exact NDeriv.oa_substBound0_subset d e
  | betaAnd1 _ _ | betaCnegOr1 _ _ _ _ => exact Finset.subset_union_left
  | betaAnd2 _ _ | betaCnegOr2 _ _ _ _ => exact Finset.subset_union_right
  | betaOr1 d e₁ _ =>
      exact (NDeriv.oa_substBound0_subset e₁ d).trans (fun _ hx ↦ by
        simp only [NDeriv.oa_orE, NDeriv.oa_orI1, Finset.mem_union] at hx ⊢
        rcases hx with hx | hx <;> tauto)
  | betaOr2 d _ e₂ =>
      exact (NDeriv.oa_substBound0_subset e₂ d).trans (fun _ hx ↦ by
        simp only [NDeriv.oa_orE, NDeriv.oa_orI2, Finset.mem_union] at hx ⊢
        rcases hx with hx | hx <;> tauto)
  | betaCnegCneg _ _ _ => exact Finset.Subset.rfl
  | betaCnegAnd1 _ _ d e₁ _ =>
      exact (NDeriv.oa_substBound0_subset e₁ d).trans (fun _ hx ↦ by
        simp only [NDeriv.oa_cnegAndE, NDeriv.oa_cnegAndI1, Finset.mem_union] at hx ⊢
        rcases hx with hx | hx <;> tauto)
  | betaCnegAnd2 _ _ d _ e₂ =>
      exact (NDeriv.oa_substBound0_subset e₂ d).trans (fun _ hx ↦ by
        simp only [NDeriv.oa_cnegAndE, NDeriv.oa_cnegAndI2, Finset.mem_union] at hx ⊢
        rcases hx with hx | hx <;> tauto)
  | commOrE F d₁ d₂ d₃ | commCnegAndE _ F d₁ d₂ d₃ =>
      intro x hx
      simp only [NDeriv.oa_orE, NDeriv.oa_cnegAndE, ElimFrame.oa_apply, ElimFrame.oa_lift,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | (hx | hx)) | (hx | hx) <;> tauto
  | commEM _ _ F d₁ d₂ | commGEM _ _ _ F d₁ d₂ =>
      intro x hx
      simp only [NDeriv.oa_emRule, NDeriv.oa_gemRule, ElimFrame.oa_apply, ElimFrame.oa_lift,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | (hx | hx) <;> tauto
  | congAndE1 _ ih | congAndE2 _ ih => exact ih
  | congOrI1 _ _ ih | congOrI2 _ _ ih | congCnegCnegI _ _ ih | congCnegCnegE _ _ ih
  | congCnegOrE1 _ _ ih | congCnegOrE2 _ _ ih => exact ih
  | congImpI _ _ _ ih | congCnegAndI1 _ _ _ ih | congCnegAndI2 _ _ _ ih => exact ih
  | congCnegImpI _ _ _ _ ih => exact ih
  | congImpEL _ _ ih | congAndIL _ _ ih => exact Finset.union_subset_union_left ih
  | congCnegImpEL _ _ _ ih | congCnegOrIL _ _ _ ih => exact Finset.union_subset_union_left ih
  | congEML _ _ _ _ ih => exact Finset.union_subset_union_left ih
  | congGEML _ _ _ _ _ ih => exact Finset.union_subset_union_left ih
  | congImpER _ _ ih | congAndIR _ _ ih => exact Finset.union_subset_union_right ih
  | congCnegImpER _ _ _ ih | congCnegOrIR _ _ _ ih => exact Finset.union_subset_union_right ih
  | congEMR _ _ _ _ ih => exact Finset.union_subset_union_right ih
  | congGEMR _ _ _ _ _ ih => exact Finset.union_subset_union_right ih
  | congOrEMaj _ _ _ ih | congCnegAndEMaj _ _ _ _ ih =>
      exact Finset.union_subset_union_left (Finset.union_subset_union_left ih)
  | congOrEL _ _ _ ih | congCnegAndEL _ _ _ _ ih =>
      exact Finset.union_subset_union_left (Finset.union_subset_union_right ih)
  | congOrER _ _ _ ih | congCnegAndER _ _ _ _ ih => exact Finset.union_subset_union_right ih

/-- A reducible derivation is never normal. -/
theorem Reduces.not_isNormal {Γ : List (Formula α)} {φ : Formula α} {d d' : NDeriv L Γ φ}
    (h : Reduces L d d') : ¬ d.IsNormal := by
  have hFalse : d.isNormal = false := by
    induction h with
    | betaImp | betaAnd1 | betaAnd2 | betaOr1 | betaOr2 | betaCnegCneg
    | betaCnegImp | betaCnegAnd1 | betaCnegAnd2 | betaCnegOr1 | betaCnegOr2 => simp
    | commOrE F _ _ _ | commCnegAndE _ F _ _ _ | commEM _ _ F _ _ | commGEM _ _ _ F _ _ =>
        simp [ElimFrame.isNormal_apply]
    | congAndE1 _ ih | congAndE2 _ ih | congOrI1 _ _ ih | congOrI2 _ _ ih
    | congCnegCnegI _ _ ih | congCnegCnegE _ _ ih | congCnegOrE1 _ _ ih | congCnegOrE2 _ _ ih
    | congImpEL _ _ ih | congImpER _ _ ih | congAndIL _ _ ih | congAndIR _ _ ih
    | congImpI _ _ _ ih | congCnegAndI1 _ _ _ ih | congCnegAndI2 _ _ _ ih
    | congCnegImpEL _ _ _ ih | congCnegImpER _ _ _ ih | congCnegOrIL _ _ _ ih
    | congCnegOrIR _ _ _ ih | congOrEMaj _ _ _ ih | congOrEL _ _ _ ih | congOrER _ _ _ ih
    | congCnegImpI _ _ _ _ ih | congCnegAndEMaj _ _ _ _ ih | congCnegAndEL _ _ _ _ ih
    | congCnegAndER _ _ _ _ ih | congEML _ _ _ _ ih | congEMR _ _ _ _ ih
    | congGEML _ _ _ _ _ ih | congGEMR _ _ _ _ _ ih => simp [ih]
  simpa [NDeriv.IsNormal] using hFalse

private lemma exists_reduces_apply_of_split {Γ : List (Formula α)} {χ δ : Formula α}
    (F : ElimFrame L Γ χ δ) (d : NDeriv L Γ χ) (h : d.isIntroOrElimSplit = true) :
    ∃ d', Reduces L (F.apply d) d' := by
  cases d with
  | impI _ _ d₁ => cases F with | impE e => exact ⟨_, Reduces.betaImp d₁ e⟩
  | andI d₁ d₂ =>
      cases F with
      | andE1 => exact ⟨_, Reduces.betaAnd1 d₁ d₂⟩
      | andE2 => exact ⟨_, Reduces.betaAnd2 d₁ d₂⟩
  | orI1 _ d₁ => cases F with | orE e₁ e₂ => exact ⟨_, Reduces.betaOr1 d₁ e₁ e₂⟩
  | orI2 _ d₁ => cases F with | orE e₁ e₂ => exact ⟨_, Reduces.betaOr2 d₁ e₁ e₂⟩
  | orE d₁ d₂ d₃ => exact ⟨_, Reduces.commOrE F d₁ d₂ d₃⟩
  | cnegCnegI hNeg d₁ =>
      cases F with | cnegCnegE hNeg' => exact ⟨_, Reduces.betaCnegCneg hNeg' hNeg d₁⟩
  | cnegImpI hNeg _ _ d₁ =>
      cases F with | cnegImpE hNeg' e => exact ⟨_, Reduces.betaCnegImp hNeg' hNeg d₁ e⟩
  | cnegAndI1 hNeg _ d₁ =>
      cases F with | cnegAndE hNeg' e₁ e₂ => exact ⟨_, Reduces.betaCnegAnd1 hNeg' hNeg d₁ e₁ e₂⟩
  | cnegAndI2 hNeg _ d₁ =>
      cases F with | cnegAndE hNeg' e₁ e₂ => exact ⟨_, Reduces.betaCnegAnd2 hNeg' hNeg d₁ e₁ e₂⟩
  | cnegAndE hNeg d₁ d₂ d₃ => exact ⟨_, Reduces.commCnegAndE hNeg F d₁ d₂ d₃⟩
  | cnegOrI hNeg d₁ d₂ =>
      cases F with
      | cnegOrE1 hNeg' => exact ⟨_, Reduces.betaCnegOr1 hNeg' hNeg d₁ d₂⟩
      | cnegOrE2 hNeg' => exact ⟨_, Reduces.betaCnegOr2 hNeg' hNeg d₁ d₂⟩
  | emRule hEM φ d₁ d₂ => exact ⟨_, Reduces.commEM hEM φ F d₁ d₂⟩
  | gemRule hGEM φ ψ d₁ d₂ => exact ⟨_, Reduces.commGEM hGEM φ ψ F d₁ d₂⟩
  | assume | bound | impE | andE1 | andE2 | cnegCnegE | cnegImpE | cnegOrE1 | cnegOrE2 =>
      simp at h

private lemma not_isNormal_exists_reduces {Γ : List (Formula α)} {φ : Formula α}
    (d : NDeriv L Γ φ) (h : ¬ d.IsNormal) : ∃ d', Reduces L d d' := by
  simp only [NDeriv.IsNormal, Bool.not_eq_true] at h
  induction d with
  | assume | bound => simp at h
  | impI φ ψ _ ih => exact let ⟨_, hd⟩ := ih h; ⟨_, Reduces.congImpI φ ψ hd⟩
  | orI1 ψ _ ih => exact let ⟨_, hd⟩ := ih h; ⟨_, Reduces.congOrI1 ψ hd⟩
  | orI2 φ _ ih => exact let ⟨_, hd⟩ := ih h; ⟨_, Reduces.congOrI2 φ hd⟩
  | cnegCnegI hN _ ih => exact let ⟨_, hd⟩ := ih h; ⟨_, Reduces.congCnegCnegI hN hd⟩
  | cnegImpI hN φ ψ _ ih => exact let ⟨_, hd⟩ := ih h; ⟨_, Reduces.congCnegImpI hN φ ψ hd⟩
  | cnegAndI1 hN ψ _ ih => exact let ⟨_, hd⟩ := ih h; ⟨_, Reduces.congCnegAndI1 hN ψ hd⟩
  | cnegAndI2 hN φ _ ih => exact let ⟨_, hd⟩ := ih h; ⟨_, Reduces.congCnegAndI2 hN φ hd⟩
  | andE1 d ih =>
      simp only [NDeriv.isNormal_andE1, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      exact h.elim (exists_reduces_apply_of_split .andE1 d)
        fun hn ↦ let ⟨_, hd⟩ := ih hn; ⟨_, Reduces.congAndE1 hd⟩
  | andE2 d ih =>
      simp only [NDeriv.isNormal_andE2, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      exact h.elim (exists_reduces_apply_of_split .andE2 d)
        fun hn ↦ let ⟨_, hd⟩ := ih hn; ⟨_, Reduces.congAndE2 hd⟩
  | cnegCnegE hN d ih =>
      simp only [NDeriv.isNormal_cnegCnegE, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      exact h.elim (exists_reduces_apply_of_split (.cnegCnegE hN) d)
        fun hn ↦ let ⟨_, hd⟩ := ih hn; ⟨_, Reduces.congCnegCnegE hN hd⟩
  | cnegOrE1 hN d ih =>
      simp only [NDeriv.isNormal_cnegOrE1, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      exact h.elim (exists_reduces_apply_of_split (.cnegOrE1 hN) d)
        fun hn ↦ let ⟨_, hd⟩ := ih hn; ⟨_, Reduces.congCnegOrE1 hN hd⟩
  | cnegOrE2 hN d ih =>
      simp only [NDeriv.isNormal_cnegOrE2, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      exact h.elim (exists_reduces_apply_of_split (.cnegOrE2 hN) d)
        fun hn ↦ let ⟨_, hd⟩ := ih hn; ⟨_, Reduces.congCnegOrE2 hN hd⟩
  | andI _ d₂ ih₁ ih₂ =>
      simp only [NDeriv.isNormal_andI, Bool.and_eq_false_iff] at h
      exact h.elim (fun h₁ ↦ let ⟨_, hd⟩ := ih₁ h₁; ⟨_, Reduces.congAndIL d₂ hd⟩)
        fun h₂ ↦ let ⟨_, hd⟩ := ih₂ h₂; ⟨_, Reduces.congAndIR _ hd⟩
  | cnegOrI hN _ d₂ ih₁ ih₂ =>
      simp only [NDeriv.isNormal_cnegOrI, Bool.and_eq_false_iff] at h
      exact h.elim (fun h₁ ↦ let ⟨_, hd⟩ := ih₁ h₁; ⟨_, Reduces.congCnegOrIL hN d₂ hd⟩)
        fun h₂ ↦ let ⟨_, hd⟩ := ih₂ h₂; ⟨_, Reduces.congCnegOrIR hN _ hd⟩
  | emRule hE φ _ d₂ ih₁ ih₂ =>
      simp only [NDeriv.isNormal_emRule, Bool.and_eq_false_iff] at h
      exact h.elim (fun h₁ ↦ let ⟨_, hd⟩ := ih₁ h₁; ⟨_, Reduces.congEML hE φ d₂ hd⟩)
        fun h₂ ↦ let ⟨_, hd⟩ := ih₂ h₂; ⟨_, Reduces.congEMR hE φ _ hd⟩
  | gemRule hG φ ψ _ d₂ ih₁ ih₂ =>
      simp only [NDeriv.isNormal_gemRule, Bool.and_eq_false_iff] at h
      exact h.elim (fun h₁ ↦ let ⟨_, hd⟩ := ih₁ h₁; ⟨_, Reduces.congGEML hG φ ψ d₂ hd⟩)
        fun h₂ ↦ let ⟨_, hd⟩ := ih₂ h₂; ⟨_, Reduces.congGEMR hG φ ψ _ hd⟩
  | impE d₁ d₂ ih₁ ih₂ =>
      simp only [NDeriv.isNormal_impE, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      rcases h with (hs | h₁) | h₂
      · exact exists_reduces_apply_of_split (.impE d₂) d₁ hs
      · exact let ⟨_, hd⟩ := ih₁ h₁; ⟨_, Reduces.congImpEL d₂ hd⟩
      · exact let ⟨_, hd⟩ := ih₂ h₂; ⟨_, Reduces.congImpER d₁ hd⟩
  | cnegImpE hN d₁ d₂ ih₁ ih₂ =>
      simp only [NDeriv.isNormal_cnegImpE, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      rcases h with (hs | h₁) | h₂
      · exact exists_reduces_apply_of_split (.cnegImpE hN d₂) d₁ hs
      · exact let ⟨_, hd⟩ := ih₁ h₁; ⟨_, Reduces.congCnegImpEL hN d₂ hd⟩
      · exact let ⟨_, hd⟩ := ih₂ h₂; ⟨_, Reduces.congCnegImpER hN d₁ hd⟩
  | orE d₁ d₂ d₃ ih₁ ih₂ ih₃ =>
      simp only [NDeriv.isNormal_orE, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      rcases h with ((hs | h₁) | h₂) | h₃
      · exact exists_reduces_apply_of_split (.orE d₂ d₃) d₁ hs
      · exact let ⟨_, hd⟩ := ih₁ h₁; ⟨_, Reduces.congOrEMaj d₂ d₃ hd⟩
      · exact let ⟨_, hd⟩ := ih₂ h₂; ⟨_, Reduces.congOrEL d₁ d₃ hd⟩
      · exact let ⟨_, hd⟩ := ih₃ h₃; ⟨_, Reduces.congOrER d₁ d₂ hd⟩
  | cnegAndE hN d₁ d₂ d₃ ih₁ ih₂ ih₃ =>
      simp only [NDeriv.isNormal_cnegAndE, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      rcases h with ((hs | h₁) | h₂) | h₃
      · exact exists_reduces_apply_of_split (.cnegAndE hN d₂ d₃) d₁ hs
      · exact let ⟨_, hd⟩ := ih₁ h₁; ⟨_, Reduces.congCnegAndEMaj hN d₂ d₃ hd⟩
      · exact let ⟨_, hd⟩ := ih₂ h₂; ⟨_, Reduces.congCnegAndEL hN d₁ d₃ hd⟩
      · exact let ⟨_, hd⟩ := ih₃ h₃; ⟨_, Reduces.congCnegAndER hN d₁ d₂ hd⟩

/-- A derivation admits a reduction step `d ≫ d'` if and only if it is not normal. -/
theorem exists_reduces_iff_not_isNormal {Γ : List (Formula α)} {φ : Formula α}
    (d : NDeriv L Γ φ) : (∃ d', Reduces L d d') ↔ ¬ d.IsNormal :=
  ⟨fun ⟨_, h⟩ ↦ h.not_isNormal, fun h ↦ not_isNormal_exists_reduces d h⟩

end ReductionProperties

end Papers.arxiv_2501_00498
