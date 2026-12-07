module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Borja Sierra Miranda,
   "Provability Models", arXiv:2510.06696, https://arxiv.org/abs/2510.06696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.PolymodalSyntax
public import Papers.arxiv_2510_06696.Defs

/-!
# Poly-Provability Models for the Polymodal Provability Logic GLP

Formalization of the poly-provability model semantics and soundness and strong completeness of
Japaridze's polymodal provability logic $\mathrm{GLP}$ from *Provability Models* by Mojtaba
Mojtahedi and Borja Sierra Miranda (`arXiv:2510.06696`):

- **Purely modal polymodal formulas and rules**: `IsPurelyModalPoly`, single-conclusion rules
  `polyMPRule`, `polyNecRule`, `polyLoebRule`, and theory closure predicates
  `PropTheory.HasPolyMP`, `PropTheory.HasPolyNec`, `PropTheory.HasPolyLoeb`, and
  `PropTheory.IsClassicPoly`.
- **Poly-provability pre-models, models, and $\mathrm{GLP}$-models**: `PolyProvabilityPreModel`,
  `Accessible0`, `Satisfies`, `SatisfiesPlus`, `Valid`, `IsPolyProvabilityModel`, `HasPolyNec`,
  `HasPolyLoeb`, `IsAscending`, `IsPiComplete`, `IsGLPModel`, `IsPolyLIsomorphic`, and
  `PolyLocalConsequence`.
- **Soundness of $\mathrm{GLP}$**: `glp_sound`, `glp_sound_valid`, and
  `glp_sound_polyLocalConsequence`.
- **Canonical poly-provability model and strong completeness of $\mathrm{GLP}$**:
  `GLPCanonicalWorld`, `canonicalGLPModel`, `canonicalGLPModelEmptyRules` (proved l-isomorphic),
  box characterization (`canonicalGLP_box_mem_of_forall`), truth lemma
  (`canonicalGLPModel_satisfies_iff`), `canonicalGLPModel_isGLPModel`,
  `exists_canonicalGLP_countermodel`, `glp_strong_completeness`, and
  `derivesGLP_iff_polyLocalConsequence`.
- **Concrete finite witness and non-vacuity**: `fin2GLPModel` on `Fin 2`, unprovability of
  `[0]⊥` and `¬[0]⊥` in $\mathrm{GLP}$, and `canonicalGLPModel_nonvacuity`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_06696

universe u

open ModalLogic ModalLogic.PolymodalFormula

/-! ### Purely modal polymodal formulas -/

section PurelyModalPoly

/-- A polymodal formula is purely modal if every propositional variable occurs in the scope of
some modality `[i]`. -/
@[expose] def IsPurelyModalPoly {I P : Type*} : PolymodalFormula I P → Prop
  | .var _ => False
  | .bot => True
  | .imp φ ψ => IsPurelyModalPoly φ ∧ IsPurelyModalPoly ψ
  | .box _ _ => True

variable {I P : Type*}

lemma isPurelyModalPoly_def (φ : PolymodalFormula I P) :
    IsPurelyModalPoly φ = PolymodalFormula.casesOn φ (fun _ ↦ False) True
      (fun ψ χ ↦ IsPurelyModalPoly ψ ∧ IsPurelyModalPoly χ) (fun _ _ ↦ True) := by
  cases φ <;> rfl
@[simp, grind =] lemma isPurelyModalPoly_var (p : P) :
    IsPurelyModalPoly (var p : PolymodalFormula I P) ↔ False := Iff.rfl
@[simp, grind =] lemma isPurelyModalPoly_bot :
    IsPurelyModalPoly (bot : PolymodalFormula I P) ↔ True := Iff.rfl
@[simp, grind =] lemma isPurelyModalPoly_imp (φ ψ : PolymodalFormula I P) :
    IsPurelyModalPoly (imp φ ψ) ↔ IsPurelyModalPoly φ ∧ IsPurelyModalPoly ψ := Iff.rfl
@[simp, grind =] lemma isPurelyModalPoly_box (i : I) (φ : PolymodalFormula I P) :
    IsPurelyModalPoly (box i φ) ↔ True := Iff.rfl
@[simp] lemma isPurelyModalPoly_neg (φ : PolymodalFormula I P) :
    IsPurelyModalPoly φ.neg ↔ IsPurelyModalPoly φ := by rw [neg_def]; simp
@[simp] lemma isPurelyModalPoly_top :
    IsPurelyModalPoly (top : PolymodalFormula I P) ↔ True := by rw [top_def]; simp
@[simp] lemma isPurelyModalPoly_or (φ ψ : PolymodalFormula I P) :
    IsPurelyModalPoly (φ.or ψ) ↔ IsPurelyModalPoly φ ∧ IsPurelyModalPoly ψ := by rw [or_def]; simp
@[simp] lemma isPurelyModalPoly_and (φ ψ : PolymodalFormula I P) :
    IsPurelyModalPoly (φ.and ψ) ↔ IsPurelyModalPoly φ ∧ IsPurelyModalPoly ψ := by
  rw [and_def]; simp
@[simp] lemma isPurelyModalPoly_iff (φ ψ : PolymodalFormula I P) :
    IsPurelyModalPoly (φ.iff ψ) ↔ IsPurelyModalPoly φ ∧ IsPurelyModalPoly ψ := by
  rw [ModalLogic.PolymodalFormula.iff_def]; simp [and_comm]
@[simp] lemma isPurelyModalPoly_diamond (i : I) (φ : PolymodalFormula I P) :
    IsPurelyModalPoly (diamond i φ) ↔ True := by rw [diamond_def]; simp
@[simp] lemma isPurelyModalPoly_boxdot (i : I) (φ : PolymodalFormula I P) :
    IsPurelyModalPoly (boxdot i φ) ↔ IsPurelyModalPoly φ := by rw [boxdot_def]; simp
@[simp] lemma isPurelyModalPoly_conjList (l : List (PolymodalFormula I P)) :
    IsPurelyModalPoly (conjList l) ↔ ∀ φ ∈ l, IsPurelyModalPoly φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
@[simp] lemma isPurelyModalPoly_disjList (l : List (PolymodalFormula I P)) :
    IsPurelyModalPoly (disjList l) ↔ ∀ φ ∈ l, IsPurelyModalPoly φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

end PurelyModalPoly

/-! ### Polymodal inference rules and logical closure properties -/

section PolymodalRules

variable {I P : Type*}

/-- A polymodal formula is never equal to an implication whose antecedent is itself. -/
theorem poly_ne_imp_left (φ ψ : PolymodalFormula I P) : φ ≠ φ.imp ψ := by
  induction φ generalizing ψ with
  | var _ | bot | box _ _ => simp
  | imp α β ih₁ _ =>
    intro h; injection h with h₁ _; exact ih₁ β h₁

/-- Single-conclusion modus ponens rule `{φ, φ → ψ} / ψ` on polymodal formulas. -/
@[expose] def polyMPRule (φ ψ : PolymodalFormula I P) : InferenceRule (PolymodalFormula I P) where
  premises := Finset.cons φ {φ.imp ψ} (by simp [poly_ne_imp_left])
  conclusion := ψ
lemma polyMPRule_def (φ ψ : PolymodalFormula I P) :
    polyMPRule φ ψ = ⟨Finset.cons φ {φ.imp ψ} (by simp [poly_ne_imp_left]), ψ⟩ := rfl
@[simp, grind =] lemma mem_polyMPRule_premises (φ ψ χ : PolymodalFormula I P) :
    χ ∈ (polyMPRule φ ψ).premises ↔ χ = φ ∨ χ = φ.imp ψ := by simp [polyMPRule]
@[simp, grind =] lemma polyMPRule_conclusion (φ ψ : PolymodalFormula I P) :
    (polyMPRule φ ψ).conclusion = ψ := rfl
lemma polyMPRule_premises_eq [DecidableEq I] [DecidableEq P] (φ ψ : PolymodalFormula I P) :
    (polyMPRule φ ψ).premises = {φ, φ.imp ψ} := by simp [polyMPRule]

/-- Single-conclusion `n`-necessitation rule `{φ} / [n]φ` on polymodal formulas. -/
@[expose]
def polyNecRule (n : I) (φ : PolymodalFormula I P) : InferenceRule (PolymodalFormula I P) where
  premises := {φ}
  conclusion := box n φ
lemma polyNecRule_def (n : I) (φ : PolymodalFormula I P) :
    polyNecRule n φ = ⟨{φ}, box n φ⟩ := rfl
@[simp, grind =] lemma polyNecRule_premises (n : I) (φ : PolymodalFormula I P) :
    (polyNecRule n φ).premises = {φ} := rfl
@[simp, grind =] lemma polyNecRule_conclusion (n : I) (φ : PolymodalFormula I P) :
    (polyNecRule n φ).conclusion = box n φ := rfl

/-- Single-conclusion `n`-Löb rule `{[n]φ → φ} / φ` on polymodal formulas. -/
@[expose]
def polyLoebRule (n : I) (φ : PolymodalFormula I P) : InferenceRule (PolymodalFormula I P) where
  premises := {(box n φ).imp φ}
  conclusion := φ
lemma polyLoebRule_def (n : I) (φ : PolymodalFormula I P) :
    polyLoebRule n φ = ⟨{(box n φ).imp φ}, φ⟩ := rfl
@[simp, grind =] lemma polyLoebRule_premises (n : I) (φ : PolymodalFormula I P) :
    (polyLoebRule n φ).premises = {(box n φ).imp φ} := rfl
@[simp, grind =] lemma polyLoebRule_conclusion (n : I) (φ : PolymodalFormula I P) :
    (polyLoebRule n φ).conclusion = φ := rfl

namespace PropTheory

/-- Closure of a polymodal propositional theory under modus ponens on theorems. -/
@[expose] def HasPolyMP (T : PropTheory (PolymodalFormula I P)) : Prop :=
  ∀ φ ψ, T.Proves (φ.imp ψ) → T.Proves φ → T.Proves ψ
lemma hasPolyMP_def (T : PropTheory (PolymodalFormula I P)) :
    T.HasPolyMP = ∀ φ ψ, T.Proves (φ.imp ψ) → T.Proves φ → T.Proves ψ := rfl
lemma hasPolyMP_iff {T : PropTheory (PolymodalFormula I P)} :
    T.HasPolyMP ↔ ∀ φ ψ, T.Proves (φ.imp ψ) → T.Proves φ → T.Proves ψ := Iff.rfl

theorem derives_polyMP_of_polyMPRule_mem {T : PropTheory (PolymodalFormula I P)}
    {Γ : Set (PolymodalFormula I P)} {φ ψ : PolymodalFormula I P}
    (hr : polyMPRule φ ψ ∈ T.rules)
    (himp : T.Derives Γ (φ.imp ψ)) (hφ : T.Derives Γ φ) : T.Derives Γ ψ := by
  refine Derives.rule hr fun χ hχ ↦ ?_
  simp only [mem_polyMPRule_premises] at hχ
  rcases hχ with rfl | rfl
  · exact hφ
  · exact himp

theorem hasPolyMP_of_polyMPRule_mem {T : PropTheory (PolymodalFormula I P)}
    (hr : ∀ φ ψ, polyMPRule φ ψ ∈ T.rules) : T.HasPolyMP :=
  fun φ ψ himp hφ ↦ derives_polyMP_of_polyMPRule_mem (hr φ ψ) himp hφ

theorem HasPolyMP.of_theoryEquiv {T₁ T₂ : PropTheory (PolymodalFormula I P)}
    (heq : T₁.TheoryEquiv T₂) (h : T₁.HasPolyMP) : T₂.HasPolyMP :=
  fun φ ψ himp hφ ↦ heq.1 ψ (h φ ψ (heq.2 _ himp) (heq.2 _ hφ))

/-- Closure of a polymodal propositional theory under `n`-necessitation on theorems. -/
@[expose] def HasPolyNec (T : PropTheory (PolymodalFormula I P)) (n : I) : Prop :=
  ∀ φ, T.Proves φ → T.Proves (box n φ)
lemma hasPolyNec_def (T : PropTheory (PolymodalFormula I P)) (n : I) :
    T.HasPolyNec n = ∀ φ, T.Proves φ → T.Proves (box n φ) := rfl
lemma hasPolyNec_iff {T : PropTheory (PolymodalFormula I P)} {n : I} :
    T.HasPolyNec n ↔ ∀ φ, T.Proves φ → T.Proves (box n φ) := Iff.rfl

theorem derives_polyNec_of_polyNecRule_mem {T : PropTheory (PolymodalFormula I P)}
    {Γ : Set (PolymodalFormula I P)} {n : I} {φ : PolymodalFormula I P}
    (hr : polyNecRule n φ ∈ T.rules) (hφ : T.Derives Γ φ) : T.Derives Γ (box n φ) := by
  refine Derives.rule hr fun χ hχ ↦ ?_
  simp only [polyNecRule_premises, Finset.mem_singleton] at hχ
  rwa [hχ]

theorem hasPolyNec_of_polyNecRule_mem {T : PropTheory (PolymodalFormula I P)} {n : I}
    (hr : ∀ φ, polyNecRule n φ ∈ T.rules) : T.HasPolyNec n :=
  fun φ hφ ↦ derives_polyNec_of_polyNecRule_mem (hr φ) hφ

theorem HasPolyNec.of_theoryEquiv {T₁ T₂ : PropTheory (PolymodalFormula I P)} {n : I}
    (heq : T₁.TheoryEquiv T₂) (h : T₁.HasPolyNec n) : T₂.HasPolyNec n :=
  fun φ hφ ↦ heq.1 (box n φ) (h φ (heq.2 φ hφ))

/-- Closure of a polymodal propositional theory under `n`-Löb's rule on theorems. -/
@[expose] def HasPolyLoeb (T : PropTheory (PolymodalFormula I P)) (n : I) : Prop :=
  ∀ φ, T.Proves ((box n φ).imp φ) → T.Proves φ
lemma hasPolyLoeb_def (T : PropTheory (PolymodalFormula I P)) (n : I) :
    T.HasPolyLoeb n = ∀ φ, T.Proves ((box n φ).imp φ) → T.Proves φ := rfl
lemma hasPolyLoeb_iff {T : PropTheory (PolymodalFormula I P)} {n : I} :
    T.HasPolyLoeb n ↔ ∀ φ, T.Proves ((box n φ).imp φ) → T.Proves φ := Iff.rfl

theorem derives_polyLoeb_of_polyLoebRule_mem {T : PropTheory (PolymodalFormula I P)}
    {Γ : Set (PolymodalFormula I P)} {n : I} {φ : PolymodalFormula I P}
    (hr : polyLoebRule n φ ∈ T.rules) (hφ : T.Derives Γ ((box n φ).imp φ)) : T.Derives Γ φ := by
  refine Derives.rule hr fun χ hχ ↦ ?_
  simp only [polyLoebRule_premises, Finset.mem_singleton] at hχ
  rwa [hχ]

theorem hasPolyLoeb_of_polyLoebRule_mem {T : PropTheory (PolymodalFormula I P)} {n : I}
    (hr : ∀ φ, polyLoebRule n φ ∈ T.rules) : T.HasPolyLoeb n :=
  fun φ hφ ↦ derives_polyLoeb_of_polyLoebRule_mem (hr φ) hφ

theorem HasPolyLoeb.of_theoryEquiv {T₁ T₂ : PropTheory (PolymodalFormula I P)} {n : I}
    (heq : T₁.TheoryEquiv T₂) (h : T₁.HasPolyLoeb n) : T₂.HasPolyLoeb n :=
  fun φ hφ ↦ heq.1 φ (h φ (heq.2 _ hφ))

/-- A polymodal propositional theory is classical if it is closed under modus ponens and proves
every classical propositional tautology. -/
@[expose] def IsClassicPoly (T : PropTheory (PolymodalFormula I P)) : Prop :=
  T.HasPolyMP ∧ ∀ φ, IsTautology φ → T.Proves φ
lemma isClassicPoly_def (T : PropTheory (PolymodalFormula I P)) :
    T.IsClassicPoly = (T.HasPolyMP ∧ ∀ φ, IsTautology φ → T.Proves φ) := rfl
lemma isClassicPoly_iff {T : PropTheory (PolymodalFormula I P)} :
    T.IsClassicPoly ↔ T.HasPolyMP ∧ ∀ φ, IsTautology φ → T.Proves φ := Iff.rfl

/-- A classical polymodal theory is closed under classical propositional derivability from its
theorems. -/
theorem IsClassicPoly.proves_of_derivesCL {T : PropTheory (PolymodalFormula I P)}
    (h : T.IsClassicPoly) {Γ : Set (PolymodalFormula I P)} {φ : PolymodalFormula I P}
    (hd : DerivesCL Γ φ) (hΓ : ∀ ψ ∈ Γ, T.Proves ψ) : T.Proves φ := by
  induction hd with
  | hyp hmem => exact hΓ _ hmem
  | axK ψ χ => exact h.2 _ (.axK ψ χ)
  | axS ψ χ θ => exact h.2 _ (.axS ψ χ θ)
  | axDNE ψ => exact h.2 _ (.axDNE ψ)
  | mp _ _ ih₁ ih₂ => exact h.1 _ _ ih₁ ih₂

theorem IsClassicPoly.of_theoryEquiv {T₁ T₂ : PropTheory (PolymodalFormula I P)}
    (heq : T₁.TheoryEquiv T₂) (h : T₁.IsClassicPoly) : T₂.IsClassicPoly :=
  ⟨h.1.of_theoryEquiv heq, fun φ ht ↦ heq.1 φ (h.2 φ ht)⟩

end PropTheory

end PolymodalRules

/-! ### Poly-provability pre-models, models, and GLP-models -/

section PolyProvabilityModels

/-- A poly-provability pre-model over world type `W` and propositional atoms `P`: a nonempty
`ℕ`-polymodal Kripke model equipped with a family of propositional theories indexed by worlds
and modality levels. -/
structure PolyProvabilityPreModel (W : Type*) (P : Type*) where
  /-- Nonemptiness of the set of worlds. -/
  nonempty : Nonempty W
  /-- Accessibility relation `⊑_n` for each modality level `n : ℕ` as ordered pairs. -/
  relSet : ℕ → Set (W × W)
  /-- Propositional theory assigned to each world and modality level. -/
  theory : W → ℕ → PropTheory (PolymodalFormula ℕ P)
  /-- Valuation of propositional variables. -/
  val : P → Set W

namespace PolyProvabilityPreModel

variable {W P : Type*}

/-- Accessibility relation `⊑_n` of a poly-provability pre-model `M`. -/
@[expose] def rel (M : PolyProvabilityPreModel W P) (n : ℕ) (w u : W) : Prop :=
  (w, u) ∈ M.relSet n

/-- A world `w` is `0`-accessible (`w ∈ W^{⊏₀}`) if it has an `M.rel 0`-predecessor. -/
@[expose] def Accessible0 (M : PolyProvabilityPreModel W P) (w : W) : Prop := ∃ u, M.rel 0 u w
lemma accessible0_def (M : PolyProvabilityPreModel W P) (w : W) :
    M.Accessible0 w = ∃ u, M.rel 0 u w := rfl
@[simp, grind =] lemma accessible0_iff {M : PolyProvabilityPreModel W P} {w : W} :
    M.Accessible0 w ↔ ∃ u, M.rel 0 u w := Iff.rfl

/-- Satisfaction `M, w ||⊨ φ` of a polymodal formula `φ` at world `w` in a poly-provability
pre-model `M`. -/
@[expose] def Satisfies (M : PolyProvabilityPreModel W P) : W → PolymodalFormula ℕ P → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .imp φ ψ => M.Satisfies w φ → M.Satisfies w ψ
  | w, .box n φ => ∀ u, M.rel n w u → (M.theory u n).Proves φ

lemma satisfies_def (M : PolyProvabilityPreModel W P) (w : W) (φ : PolymodalFormula ℕ P) :
    M.Satisfies w φ = PolymodalFormula.casesOn φ (fun p ↦ w ∈ M.val p) False
      (fun ψ χ ↦ M.Satisfies w ψ → M.Satisfies w χ)
      (fun n ψ ↦ ∀ u, M.rel n w u → (M.theory u n).Proves ψ) := by
  cases φ with
  | var p => exact Eq.refl (w ∈ M.val p)
  | bot => rfl
  | imp _ _ => rfl
  | box _ _ => rfl
@[simp, grind =] lemma satisfies_var (M : PolyProvabilityPreModel W P) (w : W) (p : P) :
    M.Satisfies w (var p) ↔ w ∈ M.val p := Iff.rfl
@[simp, grind =] lemma satisfies_bot (M : PolyProvabilityPreModel W P) (w : W) :
    M.Satisfies w bot ↔ False := Iff.rfl
@[simp, grind =] lemma satisfies_imp (M : PolyProvabilityPreModel W P) (w : W)
    (φ ψ : PolymodalFormula ℕ P) :
    M.Satisfies w (imp φ ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := Iff.rfl
@[simp, grind =] lemma satisfies_box (M : PolyProvabilityPreModel W P) (w : W)
    (n : ℕ) (φ : PolymodalFormula ℕ P) :
    M.Satisfies w (box n φ) ↔ ∀ u, M.rel n w u → (M.theory u n).Proves φ := Iff.rfl
@[simp, grind =] lemma satisfies_neg (M : PolyProvabilityPreModel W P) (w : W)
    (φ : PolymodalFormula ℕ P) : M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := by rw [neg_def]; simp
@[simp, grind =] lemma satisfies_top (M : PolyProvabilityPreModel W P) (w : W) :
    M.Satisfies w top ↔ True := by rw [top_def]; simp
@[simp, grind =] lemma satisfies_or (M : PolyProvabilityPreModel W P) (w : W)
    (φ ψ : PolymodalFormula ℕ P) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  rw [or_def]; simp [Classical.or_iff_not_imp_left]
@[simp, grind =] lemma satisfies_and (M : PolyProvabilityPreModel W P) (w : W)
    (φ ψ : PolymodalFormula ℕ P) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by rw [and_def]; simp
@[simp, grind =] lemma satisfies_iff_connective (M : PolyProvabilityPreModel W P) (w : W)
    (φ ψ : PolymodalFormula ℕ P) :
    M.Satisfies w (φ.iff ψ) ↔ (M.Satisfies w φ ↔ M.Satisfies w ψ) := by
  rw [ModalLogic.PolymodalFormula.iff_def]; simp [iff_iff_implies_and_implies]
@[simp, grind =] lemma satisfies_diamond (M : PolyProvabilityPreModel W P) (w : W)
    (n : ℕ) (φ : PolymodalFormula ℕ P) :
    M.Satisfies w (diamond n φ) ↔ ∃ u, M.rel n w u ∧ ¬ (M.theory u n).Proves φ.neg := by
  rw [diamond_def]; simp
@[simp, grind =] lemma satisfies_boxdot (M : PolyProvabilityPreModel W P) (w : W)
    (n : ℕ) (φ : PolymodalFormula ℕ P) :
    M.Satisfies w (boxdot n φ) ↔
      M.Satisfies w φ ∧ ∀ u, M.rel n w u → (M.theory u n).Proves φ := by rw [boxdot_def]; simp
@[simp, grind =] lemma satisfies_conjList (M : PolyProvabilityPreModel W P) (w : W)
    (l : List (PolymodalFormula ℕ P)) :
    M.Satisfies w (conjList l) ↔ ∀ φ ∈ l, M.Satisfies w φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
@[simp, grind =] lemma satisfies_disjList (M : PolyProvabilityPreModel W P) (w : W)
    (l : List (PolymodalFormula ℕ P)) :
    M.Satisfies w (disjList l) ↔ ∃ φ ∈ l, M.Satisfies w φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

/-- Classical propositional derivability is sound for satisfaction at every world of a
poly-provability pre-model. -/
theorem satisfies_of_derivesCL (M : PolyProvabilityPreModel W P) (w : W)
    {Γ : Set (PolymodalFormula ℕ P)} {φ : PolymodalFormula ℕ P}
    (hd : DerivesCL Γ φ) (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) : M.Satisfies w φ := by
  classical
  have heval : ∀ χ : PolymodalFormula ℕ P,
      χ.propEval (fun p ↦ decide (w ∈ M.val p))
        (fun n ψ ↦ decide (∀ u, M.rel n w u → (M.theory u n).Proves ψ)) = true ↔
        M.Satisfies w χ := by
    intro χ
    induction χ with
    | var _ | bot | box _ _ => simp
    | imp ψ θ ih₁ ih₂ => rw [propEval_imp_eq_true_iff, ih₁, ih₂, satisfies_imp]
  rw [← heval φ]
  exact hd.sound _ _ (fun ψ hψ ↦ (heval ψ).mpr (hΓ ψ hψ))

/-- Every classical propositional tautology holds at every world of every poly-provability
pre-model. -/
theorem satisfies_of_isTautology (M : PolyProvabilityPreModel W P) (w : W)
    {φ : PolymodalFormula ℕ P} (ht : IsTautology φ) : M.Satisfies w φ :=
  M.satisfies_of_derivesCL w ht (fun _ h ↦ False.elim h)

/-- Persistent satisfaction `M, w ||⊨⁺_n φ`: `φ` holds at every world `u` reachable from `w` in
zero or more `M.rel n`-steps. -/
@[expose] def SatisfiesPlus (M : PolyProvabilityPreModel W P) (n : ℕ) (w : W)
    (φ : PolymodalFormula ℕ P) : Prop :=
  ∀ u, Relation.ReflTransGen (M.rel n) w u → M.Satisfies u φ
lemma satisfiesPlus_def (M : PolyProvabilityPreModel W P) (n : ℕ) (w : W)
    (φ : PolymodalFormula ℕ P) :
    M.SatisfiesPlus n w φ =
      ∀ u, Relation.ReflTransGen (M.rel n) w u → M.Satisfies u φ := rfl
@[simp, grind =] lemma satisfiesPlus_iff {M : PolyProvabilityPreModel W P} {n : ℕ} {w : W}
    {φ : PolymodalFormula ℕ P} :
    M.SatisfiesPlus n w φ ↔
      ∀ u, Relation.ReflTransGen (M.rel n) w u → M.Satisfies u φ := Iff.rfl

theorem SatisfiesPlus.satisfies {M : PolyProvabilityPreModel W P} {n : ℕ} {w : W}
    {φ : PolymodalFormula ℕ P} (h : M.SatisfiesPlus n w φ) : M.Satisfies w φ :=
  h w Relation.ReflTransGen.refl
theorem SatisfiesPlus.step {M : PolyProvabilityPreModel W P} {n : ℕ} {w u : W}
    {φ : PolymodalFormula ℕ P} (h : M.SatisfiesPlus n w φ) (hwu : M.rel n w u) :
    M.Satisfies u φ :=
  h u (Relation.ReflTransGen.single hwu)

/-- Validity `M ||⊨ φ` of a polymodal formula `φ` across all worlds of `M`. -/
@[expose] def Valid (M : PolyProvabilityPreModel W P) (φ : PolymodalFormula ℕ P) : Prop :=
  ∀ w, M.Satisfies w φ
lemma valid_def (M : PolyProvabilityPreModel W P) (φ : PolymodalFormula ℕ P) :
    M.Valid φ = ∀ w, M.Satisfies w φ := rfl
@[simp, grind =] lemma valid_iff {M : PolyProvabilityPreModel W P} {φ : PolymodalFormula ℕ P} :
    M.Valid φ ↔ ∀ w, M.Satisfies w φ := Iff.rfl
theorem Valid.satisfiesPlus {M : PolyProvabilityPreModel W P} {φ : PolymodalFormula ℕ P}
    (hvalid : M.Valid φ) (n : ℕ) (w : W) : M.SatisfiesPlus n w φ := fun u _ ↦ hvalid u

/-- A poly-provability model is a poly-provability pre-model in which every `0`-accessible world
has classical theories at all modality levels and satisfies modal completeness at level `0`. -/
@[expose] def IsPolyProvabilityModel (M : PolyProvabilityPreModel W P) : Prop :=
  (∀ w, M.Accessible0 w → ∀ n, (M.theory w n).IsClassicPoly) ∧
    (∀ w φ, M.Accessible0 w → IsPurelyModalPoly φ → M.SatisfiesPlus 0 w φ →
      (M.theory w 0).Proves φ)
lemma isPolyProvabilityModel_def (M : PolyProvabilityPreModel W P) :
    M.IsPolyProvabilityModel =
      ((∀ w, M.Accessible0 w → ∀ n, (M.theory w n).IsClassicPoly) ∧
        (∀ w φ, M.Accessible0 w → IsPurelyModalPoly φ → M.SatisfiesPlus 0 w φ →
          (M.theory w 0).Proves φ)) := rfl
lemma isPolyProvabilityModel_iff {M : PolyProvabilityPreModel W P} :
    M.IsPolyProvabilityModel ↔
      (∀ w, M.Accessible0 w → ∀ n, (M.theory w n).IsClassicPoly) ∧
        (∀ w φ, M.Accessible0 w → IsPurelyModalPoly φ → M.SatisfiesPlus 0 w φ →
          (M.theory w 0).Proves φ) := Iff.rfl

/-- Poly-necessitation: at every `0`-accessible world `w` and modality level `n`, `M.theory w n`
is closed under `n`-necessitation. -/
@[expose] def HasPolyNec (M : PolyProvabilityPreModel W P) : Prop :=
  ∀ w, M.Accessible0 w → ∀ n, (M.theory w n).HasPolyNec n
lemma hasPolyNec_def (M : PolyProvabilityPreModel W P) :
    M.HasPolyNec = ∀ w, M.Accessible0 w → ∀ n, (M.theory w n).HasPolyNec n := rfl
lemma hasPolyNec_iff {M : PolyProvabilityPreModel W P} :
    M.HasPolyNec ↔ ∀ w, M.Accessible0 w → ∀ n, (M.theory w n).HasPolyNec n := Iff.rfl

/-- Poly-Löb's rule: at every `0`-accessible world `w` and modality level `n`, `M.theory w n` is
closed under `n`-Löb's rule. -/
@[expose] def HasPolyLoeb (M : PolyProvabilityPreModel W P) : Prop :=
  ∀ w, M.Accessible0 w → ∀ n, (M.theory w n).HasPolyLoeb n
lemma hasPolyLoeb_def (M : PolyProvabilityPreModel W P) :
    M.HasPolyLoeb = ∀ w, M.Accessible0 w → ∀ n, (M.theory w n).HasPolyLoeb n := rfl
lemma hasPolyLoeb_iff {M : PolyProvabilityPreModel W P} :
    M.HasPolyLoeb ↔ ∀ w, M.Accessible0 w → ∀ n, (M.theory w n).HasPolyLoeb n := Iff.rfl

/-- Ascending property: accessibility relations shrink with modality level
(`M.rel (n + 1) ⊆ M.rel n`) while world theories grow (`M.theory w n ⊆ M.theory w (n + 1)` at
every `0`-accessible world `w`). -/
@[expose] def IsAscending (M : PolyProvabilityPreModel W P) : Prop :=
  (∀ n w u, M.rel (n + 1) w u → M.rel n w u) ∧
    (∀ w, M.Accessible0 w → ∀ n, (M.theory w n).TheorySub (M.theory w (n + 1)))
lemma isAscending_def (M : PolyProvabilityPreModel W P) :
    M.IsAscending =
      ((∀ n w u, M.rel (n + 1) w u → M.rel n w u) ∧
        (∀ w, M.Accessible0 w → ∀ n, (M.theory w n).TheorySub (M.theory w (n + 1)))) := rfl
lemma isAscending_iff {M : PolyProvabilityPreModel W P} :
    M.IsAscending ↔
      (∀ n w u, M.rel (n + 1) w u → M.rel n w u) ∧
        (∀ w, M.Accessible0 w → ∀ n, (M.theory w n).TheorySub (M.theory w (n + 1))) := Iff.rfl

/-- In an ascending poly-provability pre-model, `M.rel n w u` implies `M.rel m w u` for `m ≤ n`.
-/
theorem IsAscending.rel_le {M : PolyProvabilityPreModel W P} (h : M.IsAscending)
    {m n : ℕ} (hle : m ≤ n) {w u : W} (hr : M.rel n w u) : M.rel m w u := by
  induction hle with
  | refl => exact hr
  | @step k _ ih => exact ih (h.1 k w u hr)

/-- In an ascending poly-provability pre-model, any `M.rel n`-accessible world is
`0`-accessible. -/
theorem IsAscending.accessible0_of_rel {M : PolyProvabilityPreModel W P} (h : M.IsAscending)
    {n : ℕ} {w u : W} (hr : M.rel n w u) : M.Accessible0 u :=
  ⟨w, h.rel_le (Nat.zero_le n) hr⟩

/-- In an ascending poly-provability pre-model, theories at a `0`-accessible world are monotone
in the modality index. -/
theorem IsAscending.theorySub_le {M : PolyProvabilityPreModel W P} (h : M.IsAscending)
    {w : W} (hw : M.Accessible0 w) {m n : ℕ} (hle : m ≤ n) :
    (M.theory w m).TheorySub (M.theory w n) := by
  induction hle with
  | refl => exact PropTheory.TheorySub.refl _
  | @step k _ ih => exact ih.trans (h.2 w hw k)

/-- `Π`-completeness: if `M.rel (n + 1) u w` and `M, u ||⊨ ¬[n]φ`, then
`M.theory w (n + 1) ⊢ ¬[n]φ`. -/
@[expose] def IsPiComplete (M : PolyProvabilityPreModel W P) : Prop :=
  ∀ n u w φ, M.rel (n + 1) u w → M.Satisfies u (box n φ).neg →
    (M.theory w (n + 1)).Proves (box n φ).neg
lemma isPiComplete_def (M : PolyProvabilityPreModel W P) :
    M.IsPiComplete =
      ∀ n u w φ, M.rel (n + 1) u w → M.Satisfies u (box n φ).neg →
        (M.theory w (n + 1)).Proves (box n φ).neg := rfl
lemma isPiComplete_iff {M : PolyProvabilityPreModel W P} :
    M.IsPiComplete ↔
      ∀ n u w φ, M.rel (n + 1) u w → M.Satisfies u (box n φ).neg →
        (M.theory w (n + 1)).Proves (box n φ).neg := Iff.rfl

/-- A poly-provability $\mathrm{GLP}$-model is a poly-provability model satisfying
poly-necessitation, poly-Löb's rule, the ascending property, and `Π`-completeness. -/
@[expose] def IsGLPModel (M : PolyProvabilityPreModel W P) : Prop :=
  M.IsPolyProvabilityModel ∧ M.HasPolyNec ∧ M.HasPolyLoeb ∧ M.IsAscending ∧ M.IsPiComplete
lemma isGLPModel_def (M : PolyProvabilityPreModel W P) :
    M.IsGLPModel =
      (M.IsPolyProvabilityModel ∧ M.HasPolyNec ∧ M.HasPolyLoeb ∧
        M.IsAscending ∧ M.IsPiComplete) := rfl
lemma isGLPModel_iff {M : PolyProvabilityPreModel W P} :
    M.IsGLPModel ↔
      M.IsPolyProvabilityModel ∧ M.HasPolyNec ∧ M.HasPolyLoeb ∧
        M.IsAscending ∧ M.IsPiComplete := Iff.rfl

/-- l-isomorphism of poly-provability pre-models: identical accessibility relations and valuation,
and pointwise theory equivalence at every world and modality level. -/
@[expose] def IsPolyLIsomorphic (M₁ M₂ : PolyProvabilityPreModel W P) : Prop :=
  M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧ ∀ w n, (M₁.theory w n).TheoryEquiv (M₂.theory w n)
lemma isPolyLIsomorphic_def (M₁ M₂ : PolyProvabilityPreModel W P) :
    M₁.IsPolyLIsomorphic M₂ =
      (M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧
        ∀ w n, (M₁.theory w n).TheoryEquiv (M₂.theory w n)) := rfl
lemma isPolyLIsomorphic_iff {M₁ M₂ : PolyProvabilityPreModel W P} :
    M₁.IsPolyLIsomorphic M₂ ↔
      M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧
        ∀ w n, (M₁.theory w n).TheoryEquiv (M₂.theory w n) := Iff.rfl

theorem IsPolyLIsomorphic.refl (M : PolyProvabilityPreModel W P) : M.IsPolyLIsomorphic M :=
  ⟨rfl, rfl, fun w n ↦ PropTheory.TheoryEquiv.refl (M.theory w n)⟩
theorem IsPolyLIsomorphic.symm {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) : M₂.IsPolyLIsomorphic M₁ :=
  ⟨h.1.symm, h.2.1.symm, fun w n ↦ (h.2.2 w n).symm⟩
theorem IsPolyLIsomorphic.trans {M₁ M₂ M₃ : PolyProvabilityPreModel W P}
    (h₁₂ : M₁.IsPolyLIsomorphic M₂) (h₂₃ : M₂.IsPolyLIsomorphic M₃) :
    M₁.IsPolyLIsomorphic M₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun w n ↦ (h₁₂.2.2 w n).trans (h₂₃.2.2 w n)⟩
theorem IsPolyLIsomorphic.accessible0_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) (w : W) : M₁.Accessible0 w ↔ M₂.Accessible0 w := by
  simp [Accessible0, h.1]

/-- l-isomorphic poly-provability pre-models satisfy the exact same formulas at every world. -/
theorem IsPolyLIsomorphic.satisfies_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) (w : W) (φ : PolymodalFormula ℕ P) :
    M₁.Satisfies w φ ↔ M₂.Satisfies w φ := by
  induction φ with
  | var _ => simp [h.2.1]
  | bot => simp
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box n ψ =>
    simp only [satisfies_box, h.1]
    exact ⟨fun hs u hu ↦ (h.2.2 u n).1 ψ (hs u hu), fun hs u hu ↦ (h.2.2 u n).2 ψ (hs u hu)⟩

theorem IsPolyLIsomorphic.satisfiesPlus_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) (n : ℕ) (w : W) (φ : PolymodalFormula ℕ P) :
    M₁.SatisfiesPlus n w φ ↔ M₂.SatisfiesPlus n w φ := by
  simp [SatisfiesPlus, h.1, h.satisfies_iff]
theorem IsPolyLIsomorphic.valid_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) (φ : PolymodalFormula ℕ P) : M₁.Valid φ ↔ M₂.Valid φ := by
  simp [Valid, h.satisfies_iff]

theorem IsPolyLIsomorphic.isPolyProvabilityModel_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) : M₁.IsPolyProvabilityModel ↔ M₂.IsPolyProvabilityModel :=
  ⟨fun ⟨hc, hm⟩ ↦
      ⟨fun w hw n ↦ (hc w ((h.accessible0_iff w).mpr hw) n).of_theoryEquiv (h.2.2 w n),
        fun w φ hw hφ hp ↦ (h.2.2 w 0).1 φ
          (hm w φ ((h.accessible0_iff w).mpr hw) hφ ((h.satisfiesPlus_iff 0 w φ).mpr hp))⟩,
    fun ⟨hc, hm⟩ ↦
      ⟨fun w hw n ↦ (hc w ((h.accessible0_iff w).mp hw) n).of_theoryEquiv (h.2.2 w n).symm,
        fun w φ hw hφ hp ↦ (h.2.2 w 0).2 φ
          (hm w φ ((h.accessible0_iff w).mp hw) hφ ((h.satisfiesPlus_iff 0 w φ).mp hp))⟩⟩

theorem IsPolyLIsomorphic.hasPolyNec_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) : M₁.HasPolyNec ↔ M₂.HasPolyNec :=
  ⟨fun hn w hw n ↦ (hn w ((h.accessible0_iff w).mpr hw) n).of_theoryEquiv (h.2.2 w n),
    fun hn w hw n ↦ (hn w ((h.accessible0_iff w).mp hw) n).of_theoryEquiv (h.2.2 w n).symm⟩

theorem IsPolyLIsomorphic.hasPolyLoeb_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) : M₁.HasPolyLoeb ↔ M₂.HasPolyLoeb :=
  ⟨fun hl w hw n ↦ (hl w ((h.accessible0_iff w).mpr hw) n).of_theoryEquiv (h.2.2 w n),
    fun hl w hw n ↦ (hl w ((h.accessible0_iff w).mp hw) n).of_theoryEquiv (h.2.2 w n).symm⟩

theorem IsPolyLIsomorphic.isAscending_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) : M₁.IsAscending ↔ M₂.IsAscending := by
  constructor
  · rintro ⟨hr, ht⟩
    refine ⟨by simpa [h.1] using hr, fun w hw n ↦ ?_⟩
    exact ((h.2.2 w n).2.trans (ht w ((h.accessible0_iff w).mpr hw) n)).trans (h.2.2 w (n + 1)).1
  · rintro ⟨hr, ht⟩
    refine ⟨by simpa [h.1] using hr, fun w hw n ↦ ?_⟩
    exact ((h.2.2 w n).1.trans (ht w ((h.accessible0_iff w).mp hw) n)).trans (h.2.2 w (n + 1)).2

theorem IsPolyLIsomorphic.isPiComplete_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) : M₁.IsPiComplete ↔ M₂.IsPiComplete := by
  constructor
  · intro hp n u w φ hrel hsat
    rw [← h.1] at hrel
    exact (h.2.2 w (n + 1)).1 _ (hp n u w φ hrel ((h.satisfies_iff u _).mpr hsat))
  · intro hp n u w φ hrel hsat
    rw [h.1] at hrel
    exact (h.2.2 w (n + 1)).2 _ (hp n u w φ hrel ((h.satisfies_iff u _).mp hsat))

theorem IsPolyLIsomorphic.isGLPModel_iff {M₁ M₂ : PolyProvabilityPreModel W P}
    (h : M₁.IsPolyLIsomorphic M₂) : M₁.IsGLPModel ↔ M₂.IsGLPModel := by
  simp only [PolyProvabilityPreModel.isGLPModel_iff, h.isPolyProvabilityModel_iff,
    h.hasPolyNec_iff, h.hasPolyLoeb_iff, h.isAscending_iff, h.isPiComplete_iff]

end PolyProvabilityPreModel

/-- Local semantic consequence `Γ ||⊨_𝔓 φ` with respect to a class `𝔓` of poly-provability
pre-models. -/
@[expose] def PolyLocalConsequence {W P : Type*} (𝔓 : Set (PolyProvabilityPreModel W P))
    (Γ : Set (PolymodalFormula ℕ P)) (φ : PolymodalFormula ℕ P) : Prop :=
  ∀ M ∈ 𝔓, ∀ w, (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ
lemma polyLocalConsequence_def {W P : Type*} (𝔓 : Set (PolyProvabilityPreModel W P))
    (Γ : Set (PolymodalFormula ℕ P)) (φ : PolymodalFormula ℕ P) :
    PolyLocalConsequence 𝔓 Γ φ =
      ∀ M ∈ 𝔓, ∀ w, (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ := rfl
lemma polyLocalConsequence_iff {W P : Type*} {𝔓 : Set (PolyProvabilityPreModel W P)}
    {Γ : Set (PolymodalFormula ℕ P)} {φ : PolymodalFormula ℕ P} :
    PolyLocalConsequence 𝔓 Γ φ ↔
      ∀ M ∈ 𝔓, ∀ w, (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ := Iff.rfl
theorem polyLocalConsequence_empty_iff {W P : Type*} (𝔓 : Set (PolyProvabilityPreModel W P))
    (φ : PolymodalFormula ℕ P) :
    PolyLocalConsequence 𝔓 ∅ φ ↔ ∀ M ∈ 𝔓, M.Valid φ := by
  simp [PolyLocalConsequence, PolyProvabilityPreModel.Valid]

end PolyProvabilityModels

/-! ### Soundness of GLP for poly-provability GLP-models -/

section GLPSoundness

variable {W P : Type*}

/-- Every base axiom of $\mathrm{GLP}$ is valid in every poly-provability $\mathrm{GLP}$-model. -/
theorem glpBaseAxiom_valid {M : PolyProvabilityPreModel W P} (hM : M.IsGLPModel)
    {φ : PolymodalFormula ℕ P} (hax : GLPBaseAxiom φ) : M.Valid φ := by
  rcases hM with ⟨⟨hCl, _⟩, hNec, hLoeb, hAsc, hPi⟩
  cases hax with
  | taut ht => exact fun w ↦ M.satisfies_of_isTautology w ht
  | axK n α β =>
    exact fun w himp hα u hwu ↦
      (hCl u (hAsc.accessible0_of_rel hwu) n).1 α β (himp u hwu) (hα u hwu)
  | ax4 n α => exact fun w hα u hwu ↦ hNec u (hAsc.accessible0_of_rel hwu) n α (hα u hwu)
  | axLoeb n α =>
    exact fun w hloeb u hwu ↦ hLoeb u (hAsc.accessible0_of_rel hwu) n α (hloeb u hwu)
  | axMono n α =>
    intro w hα u hwu
    have hwu' : M.rel n w u := hAsc.1 n w u hwu
    exact hAsc.2 u (hAsc.accessible0_of_rel hwu') n α (hα u hwu')
  | axNegIntro n α => exact fun w hneg u hwu ↦ hPi n w u α hwu hneg

/-- Every `[0]`-necessitated base axiom of $\mathrm{GLP}$ is valid in every poly-provability
$\mathrm{GLP}$-model. -/
theorem glpBaseAxiom_boxZero_valid {M : PolyProvabilityPreModel W P} (hM : M.IsGLPModel)
    {φ : PolymodalFormula ℕ P} (hax : GLPBaseAxiom φ) : M.Valid (box 0 φ) := by
  intro w u hwu
  have hacc : M.Accessible0 u := ⟨w, hwu⟩
  cases hax with
  | taut ht => exact (hM.1.1 u hacc 0).2 _ ht
  | axK n α β =>
    exact hM.1.2 u _ hacc (by simp) ((glpBaseAxiom_valid hM (.axK n α β)).satisfiesPlus 0 u)
  | ax4 n α =>
    exact hM.1.2 u _ hacc (by simp) ((glpBaseAxiom_valid hM (.ax4 n α)).satisfiesPlus 0 u)
  | axLoeb n α =>
    exact hM.1.2 u _ hacc (by simp) ((glpBaseAxiom_valid hM (.axLoeb n α)).satisfiesPlus 0 u)
  | axMono n α =>
    exact hM.1.2 u _ hacc (by simp) ((glpBaseAxiom_valid hM (.axMono n α)).satisfiesPlus 0 u)
  | axNegIntro n α =>
    exact hM.1.2 u _ hacc (by simp) ((glpBaseAxiom_valid hM (.axNegIntro n α)).satisfiesPlus 0 u)

/-- Soundness of $\mathrm{GLP}$ for poly-provability $\mathrm{GLP}$-models under local semantic
consequence. -/
theorem glp_sound {M : PolyProvabilityPreModel W P} (hM : M.IsGLPModel)
    {Γ : Set (PolymodalFormula ℕ P)} {φ : PolymodalFormula ℕ P}
    (hd : DerivesGLP Γ φ) {w : W} (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) :
    M.Satisfies w φ := by
  induction hd with
  | hyp h => exact hΓ _ h
  | base h => exact glpBaseAxiom_valid hM h w
  | boxZero h => exact glpBaseAxiom_boxZero_valid hM h w
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Validity soundness of $\mathrm{GLP}$: every theorem of $\mathrm{GLP}$ is valid in every
poly-provability $\mathrm{GLP}$-model. -/
theorem glp_sound_valid {M : PolyProvabilityPreModel W P} (hM : M.IsGLPModel)
    {φ : PolymodalFormula ℕ P} (hd : DerivesGLP ∅ φ) : M.Valid φ :=
  fun _ ↦ glp_sound hM hd (fun _ h ↦ False.elim h)

/-- Local semantic consequence form of soundness of $\mathrm{GLP}$ for the class of
poly-provability $\mathrm{GLP}$-models. -/
theorem glp_sound_polyLocalConsequence {Γ : Set (PolymodalFormula ℕ P)}
    {φ : PolymodalFormula ℕ P} (hd : DerivesGLP Γ φ) :
    PolyLocalConsequence {M : PolyProvabilityPreModel W P | M.IsGLPModel} Γ φ :=
  fun _ hM _ hΓ ↦ glp_sound hM hd hΓ

end GLPSoundness

/-! ### Canonical poly-provability model and strong completeness of GLP -/

section GLPCompleteness

/-- Rule set containing modus ponens, `n`-necessitation, and `n`-Löb's rule on polymodal
formulas. -/
@[expose] def polyGLPRules (P : Type*) (n : ℕ) : Set (InferenceRule (PolymodalFormula ℕ P)) :=
  {r | (∃ φ ψ, r = polyMPRule φ ψ) ∨ (∃ φ, r = polyNecRule n φ) ∨ (∃ φ, r = polyLoebRule n φ)}

/-- Canonical world for $\mathrm{GLP}$: a classically maximal consistent set containing all
theorems of $\mathrm{GLP}$. -/
@[expose] def GLPCanonicalWorld (P : Type u) : Type u :=
  {w : Set (PolymodalFormula ℕ P) //
    (∀ ψ, DerivesGLP ∅ ψ → ψ ∈ w) ∧ IsMaximalConsistentCL w}

/-- The type of canonical $\mathrm{GLP}$-worlds is nonempty. -/
theorem canonicalGLP_nonempty (P : Type u) : Nonempty (GLPCanonicalWorld P) := by
  rcases exists_glp_mcs (P := P) with ⟨w, hglp, hmcs⟩
  exact ⟨⟨w, hglp, hmcs⟩⟩

/-- Canonical poly-provability model for $\mathrm{GLP}$ whose world theories explicitly carry
modus ponens, `n`-necessitation, and `n`-Löb's rule. -/
@[expose] def canonicalGLPModel (P : Type u) : PolyProvabilityPreModel (GLPCanonicalWorld P) P where
  nonempty := canonicalGLP_nonempty P
  relSet n := {p | ∀ φ, box n φ ∈ p.1.1 → φ ∈ p.2.1}
  theory w n := { axioms := {φ | φ.and (box n φ) ∈ w.1}, rules := polyGLPRules P n }
  val p := {w | var p ∈ w.1}

/-- Empty-rule variant of the canonical poly-provability model for $\mathrm{GLP}$, whose theories
have axioms `{φ | φ ∧ [n]φ ∈ w}` and no inference rules. -/
@[expose] def canonicalGLPModelEmptyRules (P : Type u) :
    PolyProvabilityPreModel (GLPCanonicalWorld P) P where
  nonempty := canonicalGLP_nonempty P
  relSet n := {p | ∀ φ, box n φ ∈ p.1.1 → φ ∈ p.2.1}
  theory w n := { axioms := {φ | φ.and (box n φ) ∈ w.1}, rules := ∅ }
  val p := {w | var p ∈ w.1}

/-- At every canonical world `w` and modality level `n`, theoremhood in the canonical theory
coincides with membership of `φ ∧ [n]φ` in `w`. -/
theorem canonicalGLPModel_proves_iff {P : Type u} (w : GLPCanonicalWorld P) (n : ℕ)
    (φ : PolymodalFormula ℕ P) :
    ((canonicalGLPModel P).theory w n).Proves φ ↔ φ.and (box n φ) ∈ w.1 := by
  refine PropTheory.proves_iff_mem_axioms_of_closed ?_
  intro r hr hprem
  rcases hr with ⟨ψ, χ, rfl⟩ | ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
  · have hψ := (w.2.2.and_mem_iff ψ (box n ψ)).mp (hprem ψ (by simp))
    have himp := (w.2.2.and_mem_iff (ψ.imp χ) (box n (ψ.imp χ))).mp (hprem (ψ.imp χ) (by simp))
    have hχ := (w.2.2.imp_mem_iff ψ χ).mp himp.1 hψ.1
    have hk := w.2.1 _ (.base (.axK n ψ χ))
    have hboxχ := (w.2.2.imp_mem_iff _ _).mp ((w.2.2.imp_mem_iff _ _).mp hk himp.2) hψ.2
    exact (w.2.2.and_mem_iff χ (box n χ)).mpr ⟨hχ, hboxχ⟩
  · have hψ := (w.2.2.and_mem_iff ψ (box n ψ)).mp (hprem ψ (by simp))
    have hbox2 := (w.2.2.imp_mem_iff _ _).mp (w.2.1 _ (.base (.ax4 n ψ))) hψ.2
    exact (w.2.2.and_mem_iff (box n ψ) (box n (box n ψ))).mpr ⟨hψ.2, hbox2⟩
  · have hloeb := (w.2.2.and_mem_iff ((box n ψ).imp ψ) (box n ((box n ψ).imp ψ))).mp
      (hprem ((box n ψ).imp ψ) (by simp))
    have hboxψ := (w.2.2.imp_mem_iff _ _).mp (w.2.1 _ (.base (.axLoeb n ψ))) hloeb.2
    have hψ := (w.2.2.imp_mem_iff _ _).mp hloeb.1 hboxψ
    exact (w.2.2.and_mem_iff ψ (box n ψ)).mpr ⟨hψ, hboxψ⟩

/-- In the empty-rule canonical model, theoremhood at `(w, n)` coincides with membership of
`φ ∧ [n]φ` in `w`. -/
theorem canonicalGLPModelEmptyRules_proves_iff {P : Type u} (w : GLPCanonicalWorld P) (n : ℕ)
    (φ : PolymodalFormula ℕ P) :
    ((canonicalGLPModelEmptyRules P).theory w n).Proves φ ↔ φ.and (box n φ) ∈ w.1 :=
  PropTheory.proves_iff_of_rules_empty rfl

/-- The explicit-rule and empty-rule canonical $\mathrm{GLP}$-models are l-isomorphic. -/
theorem canonicalGLPModel_isPolyLIsomorphic_emptyRules (P : Type u) :
    (canonicalGLPModel P).IsPolyLIsomorphic (canonicalGLPModelEmptyRules P) := by
  refine ⟨rfl, rfl, fun w n ↦ ?_⟩
  rw [PropTheory.theoryEquiv_iff_proves_iff]
  intro φ
  rw [canonicalGLPModel_proves_iff, canonicalGLPModelEmptyRules_proves_iff]

private lemma conjList_mem_of_forall_mem {P : Type u} {w : Set (PolymodalFormula ℕ P)}
    (hw : IsMaximalConsistentCL w) (l : List (PolymodalFormula ℕ P))
    (hl : ∀ ψ ∈ l, ψ ∈ w) : conjList l ∈ w := by
  induction l with
  | nil => exact hw.top_mem
  | cons a l ih =>
    rw [conjList_cons, hw.and_mem_iff]
    exact ⟨hl a (by simp), ih fun ψ hψ ↦ hl ψ (by simp [hψ])⟩

/-- Canonical box lemma: if `φ ∈ u` for every `n`-successor `u` of `w`, then `[n]φ ∈ w`. -/
theorem canonicalGLP_box_mem_of_forall {P : Type u} (w : GLPCanonicalWorld P) (n : ℕ)
    (φ : PolymodalFormula ℕ P)
    (h : ∀ u : GLPCanonicalWorld P, (canonicalGLPModel P).rel n w u → φ ∈ u.1) :
    box n φ ∈ w.1 := by
  by_contra hnot
  let u₀ : Set (PolymodalFormula ℕ P) := {ψ | box n ψ ∈ w.1}
  have hnd : ¬ DerivesGLP u₀ φ := by
    intro hder
    rcases derivesGLP_iff_exists_conjList.mp hder with ⟨l, hl, hlimp⟩
    have hbox_imp : DerivesGLP ∅ ((conjList (l.map (box n))).imp (box n φ)) :=
      (DerivesGLP.conjList_box_imp_box_conjList n l).imp_trans (DerivesGLP.box_imp n hlimp)
    have hconj : conjList (l.map (box n)) ∈ w.1 :=
      conjList_mem_of_forall_mem w.2.2 (l.map (box n)) fun χ hχ ↦ by
        rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
        exact hl ψ hψ
    exact hnot ((w.2.2.imp_mem_iff _ _).mp (w.2.1 _ hbox_imp) hconj)
  have hcons : ¬ DerivesGLP (insert φ.neg u₀) .bot := fun hbot ↦
    hnd (.mp (.of_derivesCL (.axDNE φ)) hbot.deduction)
  rcases exists_glp_mcs_superset hcons with ⟨u_set, hsub, hglp, hmcs⟩
  let u : GLPCanonicalWorld P := ⟨u_set, hglp, hmcs⟩
  exact (u.2.2.neg_mem_iff φ).mp (hsub (Set.mem_insert _ _))
    (h u fun ψ hψ ↦ hsub (Set.mem_insert_of_mem _ hψ))

/-- Truth lemma for the canonical poly-provability model of $\mathrm{GLP}$:
`canonicalGLPModel P, w ||⊨ φ ↔ φ ∈ w`. -/
theorem canonicalGLPModel_satisfies_iff {P : Type u} (w : GLPCanonicalWorld P)
    (φ : PolymodalFormula ℕ P) :
    (canonicalGLPModel P).Satisfies w φ ↔ φ ∈ w.1 := by
  induction φ generalizing w with
  | var p => rfl
  | bot => simp [w.2.2.bot_not_mem]
  | imp α β ihα ihβ =>
    simp only [PolyProvabilityPreModel.satisfies_imp, ihα w, ihβ w, w.2.2.imp_mem_iff]
  | box n α =>
    simp only [PolyProvabilityPreModel.satisfies_box, canonicalGLPModel_proves_iff]
    constructor
    · intro h
      exact canonicalGLP_box_mem_of_forall w n α fun u hwu ↦
        ((u.2.2.and_mem_iff α (box n α)).mp (h u hwu)).1
    · intro hbox u hwu
      have hbox2 := (w.2.2.imp_mem_iff _ _).mp (w.2.1 _ (.base (.ax4 n α))) hbox
      exact (u.2.2.and_mem_iff α (box n α)).mpr ⟨hwu α hbox, hwu (box n α) hbox2⟩

/-- The canonical poly-provability model is a poly-provability model. -/
theorem canonicalGLPModel_isPolyProvabilityModel (P : Type u) :
    (canonicalGLPModel P).IsPolyProvabilityModel := by
  constructor
  · intro w _ n
    refine ⟨PropTheory.hasPolyMP_of_polyMPRule_mem (fun φ ψ ↦ Or.inl ⟨φ, ψ, rfl⟩), fun φ ht ↦ ?_⟩
    rw [canonicalGLPModel_proves_iff, w.2.2.and_mem_iff]
    have hglp : DerivesGLP ∅ φ := .base (.taut ht)
    exact ⟨w.2.1 φ hglp, w.2.1 (box n φ) (hglp.nec n)⟩
  · intro w φ _ _ hplus
    rw [canonicalGLPModel_proves_iff, w.2.2.and_mem_iff]
    refine ⟨(canonicalGLPModel_satisfies_iff w φ).mp hplus.satisfies, ?_⟩
    exact canonicalGLP_box_mem_of_forall w 0 φ fun u hwu ↦
      (canonicalGLPModel_satisfies_iff u φ).mp (hplus.step hwu)

/-- The canonical poly-provability model satisfies poly-necessitation. -/
theorem canonicalGLPModel_hasPolyNec (P : Type u) : (canonicalGLPModel P).HasPolyNec :=
  fun _ _ _ ↦ PropTheory.hasPolyNec_of_polyNecRule_mem (fun φ ↦ Or.inr (Or.inl ⟨φ, rfl⟩))

/-- The canonical poly-provability model satisfies poly-Löb's rule. -/
theorem canonicalGLPModel_hasPolyLoeb (P : Type u) : (canonicalGLPModel P).HasPolyLoeb :=
  fun _ _ _ ↦ PropTheory.hasPolyLoeb_of_polyLoebRule_mem (fun φ ↦ Or.inr (Or.inr ⟨φ, rfl⟩))

/-- The canonical poly-provability model is ascending. -/
theorem canonicalGLPModel_isAscending (P : Type u) : (canonicalGLPModel P).IsAscending := by
  constructor
  · intro n w u hwu φ hbox
    exact hwu φ ((w.2.2.imp_mem_iff _ _).mp (w.2.1 _ (.base (.axMono n φ))) hbox)
  · intro w _ n φ hproves
    rw [canonicalGLPModel_proves_iff, w.2.2.and_mem_iff] at hproves ⊢
    exact ⟨hproves.1, (w.2.2.imp_mem_iff _ _).mp (w.2.1 _ (.base (.axMono n φ))) hproves.2⟩

/-- The canonical poly-provability model is `Π`-complete. -/
theorem canonicalGLPModel_isPiComplete (P : Type u) : (canonicalGLPModel P).IsPiComplete := by
  intro n u w φ huw hsat
  have hneg : (box n φ).neg ∈ u.1 := (canonicalGLPModel_satisfies_iff u _).mp hsat
  have hbox := (u.2.2.imp_mem_iff _ _).mp (u.2.1 _ (.base (.axNegIntro n φ))) hneg
  have hbox2 := (u.2.2.imp_mem_iff _ _).mp (u.2.1 _ (.base (.ax4 (n + 1) (box n φ).neg))) hbox
  rw [canonicalGLPModel_proves_iff, w.2.2.and_mem_iff]
  exact ⟨huw _ hbox, huw _ hbox2⟩

/-- The canonical poly-provability model is a poly-provability $\mathrm{GLP}$-model. -/
theorem canonicalGLPModel_isGLPModel (P : Type u) : (canonicalGLPModel P).IsGLPModel :=
  ⟨canonicalGLPModel_isPolyProvabilityModel P, canonicalGLPModel_hasPolyNec P,
    canonicalGLPModel_hasPolyLoeb P, canonicalGLPModel_isAscending P,
    canonicalGLPModel_isPiComplete P⟩

/-- The empty-rule canonical model is also a poly-provability $\mathrm{GLP}$-model. -/
theorem canonicalGLPModelEmptyRules_isGLPModel (P : Type u) :
    (canonicalGLPModelEmptyRules P).IsGLPModel :=
  (canonicalGLPModel_isPolyLIsomorphic_emptyRules P).isGLPModel_iff.mp
    (canonicalGLPModel_isGLPModel P)

/-- Countermodel existence in the canonical poly-provability model: whenever
`¬ DerivesGLP Γ φ`, some canonical world satisfies all formulas in `Γ` and refutes `φ`. -/
theorem exists_canonicalGLP_countermodel {P : Type u} {Γ : Set (PolymodalFormula ℕ P)}
    {φ : PolymodalFormula ℕ P} (hnd : ¬ DerivesGLP Γ φ) :
    ∃ w : GLPCanonicalWorld P,
      (∀ ψ ∈ Γ, (canonicalGLPModel P).Satisfies w ψ) ∧
        ¬ (canonicalGLPModel P).Satisfies w φ := by
  have hcons : ¬ DerivesGLP (insert φ.neg Γ) .bot := fun hbot ↦
    hnd (.mp (.of_derivesCL (.axDNE φ)) hbot.deduction)
  rcases exists_glp_mcs_superset hcons with ⟨w_set, hsub, hglp, hmcs⟩
  refine ⟨⟨w_set, hglp, hmcs⟩, fun ψ hψ ↦ ?_, fun hsat ↦ ?_⟩
  · exact (canonicalGLPModel_satisfies_iff ⟨w_set, hglp, hmcs⟩ ψ).mpr
      (hsub (Set.mem_insert_of_mem _ hψ))
  · exact (hmcs.neg_mem_iff φ).mp (hsub (Set.mem_insert _ _))
      ((canonicalGLPModel_satisfies_iff ⟨w_set, hglp, hmcs⟩ φ).mp hsat)

/-- Strong completeness of $\mathrm{GLP}$ for poly-provability $\mathrm{GLP}$-models on the
canonical world type. -/
theorem glp_strong_completeness_canonical {P : Type u} {Γ : Set (PolymodalFormula ℕ P)}
    {φ : PolymodalFormula ℕ P}
    (hsem : PolyLocalConsequence
      {M : PolyProvabilityPreModel (GLPCanonicalWorld P) P | M.IsGLPModel} Γ φ) :
    DerivesGLP Γ φ := by
  by_contra hnd
  rcases exists_canonicalGLP_countermodel hnd with ⟨w, hΓ, hnot⟩
  exact hnot (hsem (canonicalGLPModel P) (canonicalGLPModel_isGLPModel P) w hΓ)

/-- Strong completeness of $\mathrm{GLP}$ for poly-provability $\mathrm{GLP}$-models across all
world types in the same universe as `P`. -/
theorem glp_strong_completeness {P : Type u} {Γ : Set (PolymodalFormula ℕ P)}
    {φ : PolymodalFormula ℕ P}
    (hsem : ∀ (W : Type u) (M : PolyProvabilityPreModel W P), M.IsGLPModel →
      ∀ w : W, (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ) :
    DerivesGLP Γ φ :=
  glp_strong_completeness_canonical (fun M hM w hΓ ↦ hsem (GLPCanonicalWorld P) M hM w hΓ)

/-- Weak completeness of $\mathrm{GLP}$ for poly-provability $\mathrm{GLP}$-models. -/
theorem glp_completeness {P : Type u} {φ : PolymodalFormula ℕ P}
    (hvalid : ∀ (W : Type u) (M : PolyProvabilityPreModel W P), M.IsGLPModel → M.Valid φ) :
    DerivesGLP ∅ φ :=
  glp_strong_completeness (fun W M hM w _ ↦ hvalid W M hM w)

/-- Soundness and strong completeness equivalence for $\mathrm{GLP}$ over poly-provability
$\mathrm{GLP}$-models. -/
theorem derivesGLP_iff_polyLocalConsequence {P : Type u} {Γ : Set (PolymodalFormula ℕ P)}
    {φ : PolymodalFormula ℕ P} :
    DerivesGLP Γ φ ↔
      ∀ (W : Type u),
        PolyLocalConsequence {M : PolyProvabilityPreModel W P | M.IsGLPModel} Γ φ :=
  ⟨fun hd _ ↦ glp_sound_polyLocalConsequence hd,
    fun hsem ↦ glp_strong_completeness_canonical (hsem (GLPCanonicalWorld P))⟩

end GLPCompleteness

/-! ### Concrete finite witness and non-vacuity -/

section NonVacuity

/-- Two-world poly-provability $\mathrm{GLP}$-model on `Fin 2` with a single level-`0` step
`0 ⊏₀ 1` and empty higher accessibility relations, separating `[0]⊥` from `⊤`. -/
@[expose] noncomputable def fin2GLPModel {P : Type*} (V : P → Set (Fin 2)) :
    PolyProvabilityPreModel (Fin 2) P where
  nonempty := ⟨0⟩
  relSet n := match n with
    | 0 => {p | p.1 = 0 ∧ p.2 = 1}
    | _ + 1 => ∅
  theory _ n := match n with
    | 0 =>
      { axioms := {φ |
          φ.propEval (fun p ↦ @decide (1 ∈ V p) (Classical.propDecidable _))
            (fun _ _ ↦ true) = true}
        rules := polyGLPRules P 0 }
    | k + 1 => { axioms := Set.univ, rules := polyGLPRules P (k + 1) }
  val := V

private theorem fin2GLPModel_proves_zero_iff {P : Type*} (V : P → Set (Fin 2))
    (w : Fin 2) (φ : PolymodalFormula ℕ P) :
    ((fin2GLPModel V).theory w 0).Proves φ ↔
      φ.propEval (fun p ↦ @decide (1 ∈ V p) (Classical.propDecidable _))
        (fun _ _ ↦ true) = true := by
  refine PropTheory.proves_iff_mem_axioms_of_closed ?_
  intro r hr hprem
  rcases hr with ⟨ψ, χ, rfl⟩ | ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
  · exact (propEval_imp_eq_true_iff _ _ ψ χ).mp (hprem (ψ.imp χ) (by simp)) (hprem ψ (by simp))
  · exact propEval_box _ _ 0 ψ
  · exact (propEval_imp_eq_true_iff _ _ (box 0 ψ) ψ).mp
      (hprem ((box 0 ψ).imp ψ) (by simp)) (propEval_box _ _ 0 ψ)

private theorem fin2GLPModel_satisfies_one_iff {P : Type*} (V : P → Set (Fin 2))
    (φ : PolymodalFormula ℕ P) :
    (fin2GLPModel V).Satisfies 1 φ ↔
      φ.propEval (fun p ↦ @decide (1 ∈ V p) (Classical.propDecidable _))
        (fun _ _ ↦ true) = true := by
  induction φ with
  | var p =>
    simp only [PolyProvabilityPreModel.satisfies_var, propEval_var]
    exact (@decide_eq_true_iff (1 ∈ V p) (Classical.propDecidable _)).symm
  | bot => simp
  | imp α β ihα ihβ =>
    rw [PolyProvabilityPreModel.satisfies_imp, propEval_imp_eq_true_iff, ihα, ihβ]
  | box n α =>
    simp only [PolyProvabilityPreModel.satisfies_box, propEval_box, iff_true]
    intro u hu
    cases n with
    | zero => exact absurd (show (1 : Fin 2) = 0 from hu.1) (by decide)
    | succ k => exact False.elim hu

/-- `fin2GLPModel V` is a poly-provability $\mathrm{GLP}$-model. -/
theorem fin2GLPModel_isGLPModel {P : Type*} (V : P → Set (Fin 2)) :
    (fin2GLPModel V).IsGLPModel := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨fun _ _ _ hu ↦ False.elim hu, ?_⟩,
    fun _ _ _ _ huw _ ↦ False.elim huw⟩
  · intro w _ n
    refine ⟨PropTheory.hasPolyMP_of_polyMPRule_mem (fun φ ψ ↦ by
      cases n <;> exact Or.inl ⟨φ, ψ, rfl⟩), fun φ ht ↦ ?_⟩
    cases n with
    | zero =>
      rw [fin2GLPModel_proves_zero_iff]
      exact isTautology_iff_forall_propEval.mp ht _ _
    | succ k => exact PropTheory.Proves.ax (Set.mem_univ φ)
  · intro w φ ⟨_, hw⟩ _ hplus
    rcases hw with ⟨_, rfl⟩
    rw [fin2GLPModel_proves_zero_iff]
    exact (fin2GLPModel_satisfies_one_iff V φ).mp hplus.satisfies
  · intro w _ n
    exact PropTheory.hasPolyNec_of_polyNecRule_mem fun φ ↦ by
      cases n <;> exact Or.inr (Or.inl ⟨φ, rfl⟩)
  · intro w _ n
    exact PropTheory.hasPolyLoeb_of_polyLoebRule_mem fun φ ↦ by
      cases n <;> exact Or.inr (Or.inr ⟨φ, rfl⟩)
  · exact fun _ _ _ φ _ ↦ PropTheory.Proves.ax (Set.mem_univ φ)

/-- $\mathrm{GLP}$ does not derive `[0]⊥`. -/
theorem not_derivesGLP_boxZero_bot (P : Type*) :
    ¬ DerivesGLP (∅ : Set (PolymodalFormula ℕ P)) (box 0 .bot) := by
  intro hd
  have hval := glp_sound_valid (fin2GLPModel_isGLPModel (fun _ : P ↦ (∅ : Set (Fin 2)))) hd 0
  have hbot : ((fin2GLPModel (fun _ : P ↦ (∅ : Set (Fin 2)))).theory 1 0).Proves .bot :=
    hval 1 ⟨rfl, rfl⟩
  rw [fin2GLPModel_proves_zero_iff] at hbot
  exact Bool.noConfusion hbot

/-- $\mathrm{GLP}$ does not derive `¬[0]⊥`. -/
theorem not_derivesGLP_neg_boxZero_bot (P : Type*) :
    ¬ DerivesGLP (∅ : Set (PolymodalFormula ℕ P)) (box 0 .bot).neg := by
  intro hd
  have hval := glp_sound_valid (fin2GLPModel_isGLPModel (fun _ : P ↦ (∅ : Set (Fin 2)))) hd 1
  rw [PolyProvabilityPreModel.satisfies_neg] at hval
  exact hval fun u hu ↦ absurd (show (1 : Fin 2) = 0 from hu.1) (by decide)

/-- Non-vacuity and nontriviality of the canonical poly-provability $\mathrm{GLP}$-model: it is a
poly-provability $\mathrm{GLP}$-model (l-isomorphic to its empty-rule version), refutes `⊥` at
every world, possesses a level-`0` transition `w₀ ⊏₀ u`, and separates `[0]⊥` from `⊤` as well
as distinct canonical worlds `w₀` and `w₁`. -/
theorem canonicalGLPModel_nonvacuity (P : Type u) :
    let M := canonicalGLPModel P
    M.IsGLPModel ∧
      M.IsPolyLIsomorphic (canonicalGLPModelEmptyRules P) ∧
      (∀ w : GLPCanonicalWorld P, ¬ M.Satisfies w .bot) ∧
      ∃ w₀ w₁ u : GLPCanonicalWorld P,
        M.rel 0 w₀ u ∧ M.Satisfies w₀ top ∧ ¬ M.Satisfies w₀ (box 0 .bot) ∧
          M.Satisfies w₁ (box 0 .bot) := by
  refine ⟨canonicalGLPModel_isGLPModel P, canonicalGLPModel_isPolyLIsomorphic_emptyRules P,
    fun _ h ↦ h, ?_⟩
  rcases exists_canonicalGLP_countermodel (not_derivesGLP_boxZero_bot P) with ⟨w₀, _, hw₀⟩
  rcases exists_canonicalGLP_countermodel (not_derivesGLP_neg_boxZero_bot P) with ⟨w₁, _, hw₁⟩
  have hstep : ∃ u : GLPCanonicalWorld P, (canonicalGLPModel P).rel 0 w₀ u := by
    by_contra hno
    push Not at hno
    exact hw₀ fun u hu ↦ False.elim (hno u hu)
  rcases hstep with ⟨u, hu⟩
  rw [PolyProvabilityPreModel.satisfies_neg, Classical.not_not] at hw₁
  exact ⟨w₀, w₁, u, hu, (PolyProvabilityPreModel.satisfies_top _ _).mpr trivial, hw₀, hw₁⟩

end NonVacuity

end Papers.arxiv_2510_06696
