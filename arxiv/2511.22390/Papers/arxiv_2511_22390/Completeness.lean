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

public import Papers.arxiv_2511_22390.ReductionRMLSML

/-!
# Syntactic Reduction and Completeness for OML and ROSML

This module completes the axiomatic completeness results from Section 4.3 of the paper:

- For **OML**, we prove agent unification inside $[\circ]$ via **OExch** and single-agent S5
  pull-out equivalences inside $[\circ]$ via **OT**, **O5**, **OMP**, and **ON**, then combine
  them with Boolean DNF and **OFull** to show that every $[\circ]\varphi$
  (for $\varphi \in \mathcal{L}^\Box$) reduces to a propositional formula
  (`exists_propFormula_originBox`), yielding completeness of **OML** (`prop:OMLComplete`).
- For **ROSML**, we combine **SQ4** with the single-step reductions of **RML** and **OML** to
  eliminate all refinement, simulation, and origin operators from any $\varphi \in \mathcal{L}$
  (`exists_basicModal_rosml`), yielding completeness of **ROSML** (`prop:ROSMLComplete`) and the
  inclusion `DerivesSML.toROSML`.

## Main declarations

- **Agent unification and origin-scope S5**: `Formula.unifyAgent`, `Formula.OnlyAgent`,
  `DerivesOML.origin_iff_unifyAgent`, `DerivesOML.origin_dia_and_dia_iff`,
  `DerivesOML.origin_dia_and_box_iff`.
- **OML reduction and completeness**: `exists_propFormula_originBox`,
  `exists_basicModal_originBox`, `exists_basicModal_of_isOmlFormula`, `DerivesOML.complete`,
  `derivesOML_iff_valid`.
- **ROSML reduction, completeness, and SML inclusion**: `exists_basicModal_smlDia_rosml`,
  `exists_basicModal_rosml`, `DerivesROSML.complete`, `derivesROSML_iff_valid`,
  `DerivesSML.toROSML`.

## Source correspondence

Anchored to `SimTARK.tex` (arXiv:2511.22390):

- Section 4.3 ("Completeness"): Proposition `prop:OMLComplete` (`DerivesOML.complete`,
  `derivesOML_iff_valid`) and Proposition `prop:ROSMLComplete` (`DerivesROSML.complete`,
  `derivesROSML_iff_valid`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22390

universe u

section Tautologies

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

private theorem taut_imp_trans (φ ψ χ : Formula P A) :
    ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp]
  cases φ.propEval v <;> cases ψ.propEval v <;> cases χ.propEval v <;> rfl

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

private theorem taut_and_deMorgan (φ ψ : Formula P A) :
    ((φ.and ψ).iff (φ.neg.or ψ.neg).neg).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_iff, Formula.propEval_and, Formula.propEval_neg, Formula.propEval_or]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_deMorgan_and (φ ψ : Formula P A) :
    ((φ.neg.or ψ.neg).neg.iff (φ.and ψ)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_iff, Formula.propEval_and, Formula.propEval_neg, Formula.propEval_or]
  cases φ.propEval v <;> cases ψ.propEval v <;> rfl

private theorem taut_iff_top_of_pos [Nonempty P] (φ : Formula P A) :
    (φ.imp (φ.iff Formula.top)).IsPropTautology := fun v ↦ by
  simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_top]
  cases φ.propEval v <;> rfl

end Tautologies

section OMLHelpers

variable {P A : Type u} [Nonempty P]

/-- Reflexivity of provable equivalence in **OML**. -/
theorem DerivesOML.iff_refl {φ : Formula P A} (hφ : φ.IsOmlFormula) : DerivesOML (φ.iff φ) :=
  .prop (by simp [hφ]) (taut_iff_refl φ)

/-- Symmetry of provable equivalence in **OML**. -/
theorem DerivesOML.iff_symm {φ ψ : Formula P A} (h : DerivesOML (φ.iff ψ)) :
    DerivesOML (ψ.iff φ) :=
  .mp (.prop (by have hf := h.isOmlFormula; simp_all) (taut_iff_symm φ ψ)) h

/-- Transitivity of provable equivalence in **OML**. -/
theorem DerivesOML.iff_trans {φ ψ χ : Formula P A} (h₁ : DerivesOML (φ.iff ψ))
    (h₂ : DerivesOML (ψ.iff χ)) : DerivesOML (φ.iff χ) :=
  .mp (.mp (.prop (by have hf₁ := h₁.isOmlFormula; have hf₂ := h₂.isOmlFormula; simp_all)
    (taut_iff_trans φ ψ χ)) h₁) h₂

/-- Forward implication from a provable equivalence in **OML**. -/
theorem DerivesOML.iff_mp {φ ψ : Formula P A} (h : DerivesOML (φ.iff ψ)) :
    DerivesOML (φ.imp ψ) :=
  .mp (.prop (by have hf := h.isOmlFormula; simp_all) (taut_iff_mp φ ψ)) h

/-- Backward implication from a provable equivalence in **OML**. -/
theorem DerivesOML.iff_mpr {φ ψ : Formula P A} (h : DerivesOML (φ.iff ψ)) :
    DerivesOML (ψ.imp φ) :=
  .mp (.prop (by have hf := h.isOmlFormula; simp_all) (taut_iff_mpr φ ψ)) h

/-- Negation congruence for provable equivalence in **OML**. -/
theorem DerivesOML.neg_iff {φ ψ : Formula P A} (h : DerivesOML (φ.iff ψ)) :
    DerivesOML (φ.neg.iff ψ.neg) :=
  .mp (.prop (by have hf := h.isOmlFormula; simp_all) (taut_neg_iff φ ψ)) h

/-- Conjunction congruence for provable equivalence in **OML**. -/
theorem DerivesOML.and_iff {a₁ a₂ b₁ b₂ : Formula P A} (h₁ : DerivesOML (a₁.iff a₂))
    (h₂ : DerivesOML (b₁.iff b₂)) : DerivesOML ((a₁.and b₁).iff (a₂.and b₂)) :=
  .mp (.mp (.prop (by have hf₁ := h₁.isOmlFormula; have hf₂ := h₂.isOmlFormula; simp_all)
    (taut_and_iff a₁ a₂ b₁ b₂)) h₁) h₂

/-- Disjunction congruence for provable equivalence in **OML**. -/
theorem DerivesOML.or_iff {a₁ a₂ b₁ b₂ : Formula P A} (h₁ : DerivesOML (a₁.iff a₂))
    (h₂ : DerivesOML (b₁.iff b₂)) : DerivesOML ((a₁.or b₁).iff (a₂.or b₂)) :=
  .mp (.mp (.prop (by have hf₁ := h₁.isOmlFormula; have hf₂ := h₂.isOmlFormula; simp_all)
    (taut_or_iff a₁ a₂ b₁ b₂)) h₁) h₂

/-- Epistemic box congruence for provable equivalence in **OML**. -/
theorem DerivesOML.box_iff (a : A) {φ ψ : Formula P A} (h : DerivesOML (φ.iff ψ)) :
    DerivesOML ((Formula.box a φ).iff (Formula.box a ψ)) := by
  have hf := h.isOmlFormula; simp only [Formula.isOmlFormula_iff] at hf
  exact .mp (.mp (.prop (by simp [hf.1, hf.2]) (taut_iff_intro _ _))
    (.mp (.k a hf.1 hf.2) (.nec a h.iff_mp))) (.mp (.k a hf.2 hf.1) (.nec a h.iff_mpr))

/-- Origin modality congruence for provable equivalence in **OML**. -/
theorem DerivesOML.originBox_iff {φ ψ : Formula P A} (h : DerivesOML (φ.iff ψ)) :
    DerivesOML (φ.originBox.iff ψ.originBox) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_originBox, Formula.substAtom_atom_self] using
    DerivesOML.re (p := p₀) (φ := (Formula.atom (A := A) p₀).originBox) (by simp) h

/-- Distributivity of $[\circ]$ over conjunction in **OML**. -/
theorem DerivesOML.originBox_and_iff {φ ψ : Formula P A} (hφ : φ.IsOmlFormula)
    (hψ : ψ.IsOmlFormula) :
    DerivesOML ((φ.and ψ).originBox.iff (φ.originBox.and ψ.originBox)) := by
  have h1 : DerivesOML ((φ.and ψ).originBox.iff (φ.neg.or ψ.neg).neg.originBox) :=
    DerivesOML.originBox_iff (.prop (by simp [hφ, hψ]) (taut_and_deMorgan φ ψ))
  have h2 : DerivesOML ((φ.neg.or ψ.neg).neg.originBox.iff (φ.neg.or ψ.neg).originBox.neg) :=
    .oDual (by simp [hφ, hψ])
  have h3 : DerivesOML ((φ.neg.or ψ.neg).originBox.neg.iff
      (φ.neg.originBox.or ψ.neg.originBox).neg) :=
    (DerivesOML.oDisj (by simp [hφ]) (by simp [hψ])).neg_iff
  have h4 : DerivesOML ((φ.neg.originBox.or ψ.neg.originBox).neg.iff
      (φ.originBox.neg.or ψ.originBox.neg).neg) :=
    ((DerivesOML.oDual hφ).or_iff (DerivesOML.oDual hψ)).neg_iff
  have h5 : DerivesOML ((φ.originBox.neg.or ψ.originBox.neg).neg.iff
      (φ.originBox.and ψ.originBox)) :=
    .prop (by simp [hφ, hψ]) (taut_deMorgan_and φ.originBox ψ.originBox)
  exact (((h1.iff_trans h2).iff_trans h3).iff_trans h4).iff_trans h5

/-- Distributivity of $[\circ]$ over implication in **OML**. -/
theorem DerivesOML.originBox_imp_iff {φ ψ : Formula P A} (hφ : φ.IsOmlFormula)
    (hψ : ψ.IsOmlFormula) :
    DerivesOML ((φ.imp ψ).originBox.iff (φ.originBox.imp ψ.originBox)) := by
  have h1 : DerivesOML ((φ.neg.or ψ).originBox.iff (φ.neg.originBox.or ψ.originBox)) :=
    .oDisj (by simp [hφ]) hψ
  exact h1.iff_trans ((DerivesOML.oDual hφ).or_iff (DerivesOML.iff_refl (by simp [hψ])))

/-- Distributivity of $[\circ]$ over biconditional in **OML**. -/
theorem DerivesOML.originBox_iff_iff {φ ψ : Formula P A} (hφ : φ.IsOmlFormula)
    (hψ : ψ.IsOmlFormula) :
    DerivesOML ((φ.iff ψ).originBox.iff (φ.originBox.iff ψ.originBox)) :=
  (DerivesOML.originBox_and_iff (by simp [hφ, hψ]) (by simp [hφ, hψ])).iff_trans
    ((DerivesOML.originBox_imp_iff hφ hψ).and_iff (DerivesOML.originBox_imp_iff hψ hφ))

/-- Extracting $[\circ]\varphi \leftrightarrow [\circ]\psi$ from $[\circ](\varphi \leftrightarrow
\psi)$ in **OML**. -/
theorem DerivesOML.originBox_iff_of_origin {φ ψ : Formula P A}
    (h : DerivesOML (φ.iff ψ).originBox) : DerivesOML (φ.originBox.iff ψ.originBox) := by
  have hf := h.isOmlFormula
  simp only [Formula.isOmlFormula_originBox, Formula.isOmlFormula_iff] at hf
  exact .mp (DerivesOML.originBox_iff_iff hf.1 hf.2).iff_mp h

/-- Distributivity of $[\circ]$ over `conjList` in **OML**. -/
theorem DerivesOML.originBox_conjList_iff {l : List (Formula P A)}
    (hl : ∀ φ ∈ l, φ.IsOmlFormula) :
    DerivesOML ((Formula.conjList l).originBox.iff
      (Formula.conjList (l.map Formula.originBox))) := by
  induction l with
  | nil => exact .o1 (by simp)
  | cons φ rest ih =>
    have hφ : φ.IsOmlFormula := hl φ List.mem_cons_self
    have hrest : ∀ ψ ∈ rest, ψ.IsOmlFormula := fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ)
    exact (DerivesOML.originBox_and_iff hφ
      ((Formula.isOmlFormula_conjList rest).mpr hrest)).iff_trans
      ((DerivesOML.iff_refl (by simp [hφ])).and_iff (ih hrest))

/-- Distributivity of $[\circ]$ over `disjList` in **OML**. -/
theorem DerivesOML.originBox_disjList_iff {l : List (Formula P A)}
    (hl : ∀ φ ∈ l, φ.IsOmlFormula) :
    DerivesOML ((Formula.disjList l).originBox.iff
      (Formula.disjList (l.map Formula.originBox))) := by
  induction l with
  | nil => exact .o1 (by simp)
  | cons φ rest ih =>
    have hφ : φ.IsOmlFormula := hl φ List.mem_cons_self
    have hrest : ∀ ψ ∈ rest, ψ.IsOmlFormula := fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ)
    exact (DerivesOML.oDisj hφ ((Formula.isOmlFormula_disjList rest).mpr hrest)).iff_trans
      ((DerivesOML.iff_refl (by simp [hφ])).or_iff (ih hrest))

private theorem origin_of_valid {φ : Formula P A} (hbm : φ.IsBasicModal) (hval : Valid φ) :
    DerivesOML φ.originBox :=
  (DerivesML.complete hbm hval).toOML.originNec

private theorem origin_imp_trans {φ ψ χ : Formula P A}
    (h₁ : DerivesOML (φ.imp ψ).originBox) (h₂ : DerivesOML (ψ.imp χ).originBox) :
    DerivesOML (φ.imp χ).originBox := by
  have hf₁ := h₁.isOmlFormula
  have hf₂ := h₂.isOmlFormula
  simp only [Formula.isOmlFormula_originBox, Formula.isOmlFormula_imp] at hf₁ hf₂
  exact .omp (.omp (DerivesOML.originNec
    (.prop (by simp [hf₁.1, hf₁.2, hf₂.2]) (taut_imp_trans φ ψ χ))) h₁) h₂

private theorem origin_iff_intro {φ ψ : Formula P A}
    (h₁ : DerivesOML (φ.imp ψ).originBox) (h₂ : DerivesOML (ψ.imp φ).originBox) :
    DerivesOML (φ.iff ψ).originBox := by
  have hf₁ := h₁.isOmlFormula
  simp only [Formula.isOmlFormula_originBox, Formula.isOmlFormula_imp] at hf₁
  exact .omp (.omp (DerivesOML.originNec
    (.prop (by simp [hf₁.1, hf₁.2]) (taut_iff_intro φ ψ))) h₁) h₂

private theorem origin_iff_mp {φ ψ : Formula P A} (h : DerivesOML (φ.iff ψ).originBox) :
    DerivesOML (φ.imp ψ).originBox := by
  have hf := h.isOmlFormula
  simp only [Formula.isOmlFormula_originBox, Formula.isOmlFormula_iff] at hf
  exact .omp (DerivesOML.originNec (.prop (by simp [hf.1, hf.2]) (taut_iff_mp φ ψ))) h

private theorem origin_iff_mpr {φ ψ : Formula P A} (h : DerivesOML (φ.iff ψ).originBox) :
    DerivesOML (ψ.imp φ).originBox := by
  have hf := h.isOmlFormula
  simp only [Formula.isOmlFormula_originBox, Formula.isOmlFormula_iff] at hf
  exact .omp (DerivesOML.originNec (.prop (by simp [hf.1, hf.2]) (taut_iff_mpr φ ψ))) h

private theorem origin_iff_trans {φ ψ χ : Formula P A}
    (h₁ : DerivesOML (φ.iff ψ).originBox) (h₂ : DerivesOML (ψ.iff χ).originBox) :
    DerivesOML (φ.iff χ).originBox := by
  have hf₁ := h₁.isOmlFormula
  have hf₂ := h₂.isOmlFormula
  simp only [Formula.isOmlFormula_originBox, Formula.isOmlFormula_iff] at hf₁ hf₂
  exact .omp (.omp (DerivesOML.originNec
    (.prop (by simp [hf₁.1, hf₁.2, hf₂.2]) (taut_iff_trans φ ψ χ))) h₁) h₂

private theorem origin_box_imp (a : A) {φ ψ : Formula P A}
    (h : DerivesOML (φ.imp ψ).originBox) :
    DerivesOML ((Formula.box a φ).imp (Formula.box a ψ)).originBox := by
  have hf := h.isOmlFormula
  simp only [Formula.isOmlFormula_originBox, Formula.isOmlFormula_imp] at hf
  exact .omp (DerivesOML.originNec (.k a hf.1 hf.2)) (.on a h)

private theorem origin_box_iff (a : A) {φ ψ : Formula P A}
    (h : DerivesOML (φ.iff ψ).originBox) :
    DerivesOML ((Formula.box a φ).iff (Formula.box a ψ)).originBox :=
  origin_iff_intro (origin_box_imp a (origin_iff_mp h)) (origin_box_imp a (origin_iff_mpr h))

end OMLHelpers

section AgentUnificationAndOriginS5

variable {P A : Type u}

namespace Formula

/-- Replaces every epistemic box modality $\Box_b$ in `φ` with the single agent modality
$\Box_{a_0}$. -/
@[expose] def unifyAgent (a₀ : A) : Formula P A → Formula P A
  | .atom p => .atom p
  | .neg φ => (φ.unifyAgent a₀).neg
  | .and φ ψ => (φ.unifyAgent a₀).and (ψ.unifyAgent a₀)
  | .box _ φ => .box a₀ (φ.unifyAgent a₀)
  | .rmlBox φ => (φ.unifyAgent a₀).rmlBox
  | .smlBox φ => (φ.unifyAgent a₀).smlBox
  | .originBox φ => (φ.unifyAgent a₀).originBox

theorem unifyAgent_def (a₀ : A) (φ : Formula P A) :
    φ.unifyAgent a₀ = match φ with
      | .atom p => .atom p
      | .neg ψ => (ψ.unifyAgent a₀).neg
      | .and ψ χ => (ψ.unifyAgent a₀).and (χ.unifyAgent a₀)
      | .box _ ψ => .box a₀ (ψ.unifyAgent a₀)
      | .rmlBox ψ => (ψ.unifyAgent a₀).rmlBox
      | .smlBox ψ => (ψ.unifyAgent a₀).smlBox
      | .originBox ψ => (ψ.unifyAgent a₀).originBox := by
  cases φ <;> rfl

@[simp, grind =]
theorem unifyAgent_atom (a₀ : A) (p : P) : (atom p).unifyAgent a₀ = atom p := rfl

@[simp, grind =]
theorem unifyAgent_neg (a₀ : A) (φ : Formula P A) :
    φ.neg.unifyAgent a₀ = (φ.unifyAgent a₀).neg := rfl

@[simp, grind =]
theorem unifyAgent_and (a₀ : A) (φ ψ : Formula P A) :
    (φ.and ψ).unifyAgent a₀ = (φ.unifyAgent a₀).and (ψ.unifyAgent a₀) := rfl

@[simp, grind =]
theorem unifyAgent_box (a₀ b : A) (φ : Formula P A) :
    (box b φ).unifyAgent a₀ = box a₀ (φ.unifyAgent a₀) := rfl

/-- Predicate asserting that every epistemic box modality occurring in `φ` uses agent `a₀`. -/
@[expose] def OnlyAgent (a₀ : A) : Formula P A → Prop
  | .atom _ => True
  | .neg φ => φ.OnlyAgent a₀
  | .and φ ψ => φ.OnlyAgent a₀ ∧ ψ.OnlyAgent a₀
  | .box b φ => b = a₀ ∧ φ.OnlyAgent a₀
  | .rmlBox φ => φ.OnlyAgent a₀
  | .smlBox φ => φ.OnlyAgent a₀
  | .originBox φ => φ.OnlyAgent a₀

theorem onlyAgent_def (a₀ : A) (φ : Formula P A) :
    φ.OnlyAgent a₀ = match φ with
      | .atom _ => True
      | .neg ψ => ψ.OnlyAgent a₀
      | .and ψ χ => ψ.OnlyAgent a₀ ∧ χ.OnlyAgent a₀
      | .box b ψ => b = a₀ ∧ ψ.OnlyAgent a₀
      | .rmlBox ψ => ψ.OnlyAgent a₀
      | .smlBox ψ => ψ.OnlyAgent a₀
      | .originBox ψ => ψ.OnlyAgent a₀ := by
  cases φ <;> rfl

@[simp]
theorem onlyAgent_atom (a₀ : A) (p : P) : (atom p : Formula P A).OnlyAgent a₀ := trivial

@[simp, grind =]
theorem onlyAgent_neg (a₀ : A) (φ : Formula P A) : φ.neg.OnlyAgent a₀ ↔ φ.OnlyAgent a₀ := Iff.rfl

@[simp, grind =]
theorem onlyAgent_and (a₀ : A) (φ ψ : Formula P A) :
    (φ.and ψ).OnlyAgent a₀ ↔ φ.OnlyAgent a₀ ∧ ψ.OnlyAgent a₀ := Iff.rfl

@[simp, grind =]
theorem onlyAgent_box (a₀ b : A) (φ : Formula P A) :
    (box b φ).OnlyAgent a₀ ↔ b = a₀ ∧ φ.OnlyAgent a₀ := Iff.rfl

@[simp, grind =]
theorem onlyAgent_dia (a₀ b : A) (φ : Formula P A) :
    (dia b φ).OnlyAgent a₀ ↔ b = a₀ ∧ φ.OnlyAgent a₀ := Iff.rfl

/-- Agent unification preserves the basic modal fragment $\mathcal{L}^\Box$. -/
theorem IsBasicModal.unifyAgent {φ : Formula P A} (a₀ : A) (hbm : φ.IsBasicModal) :
    (φ.unifyAgent a₀).IsBasicModal := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih hbm
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hbm.1, ih₂ hbm.2⟩
  | box _ _ ih => exact ih hbm
  | rmlBox _ _ => exact False.elim hbm
  | smlBox _ _ => exact False.elim hbm
  | originBox _ _ => exact False.elim hbm

/-- Agent unification preserves modal depth. -/
@[simp, grind =]
theorem modalDepth_unifyAgent (a₀ : A) (φ : Formula P A) :
    (φ.unifyAgent a₀).modalDepth = φ.modalDepth := by
  induction φ with
  | atom _ => rfl
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]
  | rmlBox _ ih => exact ih
  | smlBox _ ih => exact ih
  | originBox _ ih => exact ih

/-- Every formula unified to agent `a₀` satisfies `OnlyAgent a₀`. -/
theorem onlyAgent_unifyAgent (a₀ : A) (φ : Formula P A) : (φ.unifyAgent a₀).OnlyAgent a₀ := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | box _ _ ih => exact ⟨rfl, ih⟩
  | rmlBox _ ih => exact ih
  | smlBox _ ih => exact ih
  | originBox _ ih => exact ih

/-- Every top-level box subformula of an `OnlyAgent a₀` formula has agent `a₀` and body satisfying
`OnlyAgent a₀`. -/
theorem mem_topBoxes_onlyAgent {a₀ : A} {φ : Formula P A} (honly : φ.OnlyAgent a₀)
    {x : A × Formula P A} (hx : x ∈ φ.topBoxes) : x.1 = a₀ ∧ x.2.OnlyAgent a₀ := by
  induction φ with
  | atom _ => simp at hx
  | neg _ ih => exact ih honly hx
  | and _ _ ih₁ ih₂ =>
    simp only [topBoxes_and, List.mem_append] at hx
    rcases hx with h₁ | h₂
    · exact ih₁ honly.1 h₁
    · exact ih₂ honly.2 h₂
  | box b ψ _ =>
    simp only [topBoxes_box, List.mem_singleton] at hx
    subst hx
    exact honly
  | rmlBox _ _ => simp [topBoxes_def] at hx
  | smlBox _ _ => simp [topBoxes_def] at hx
  | originBox _ _ => simp [topBoxes_def] at hx

end Formula

/-- Inside $[\circ]$, every basic modal formula is provably equivalent in **OML** to its
single-agent unification `φ.unifyAgent a₀` via **OExch**, **ON**, and **K**. -/
theorem DerivesOML.origin_iff_unifyAgent [Nonempty P] (a₀ : A) {φ : Formula P A}
    (hbm : φ.IsBasicModal) : DerivesOML (φ.iff (φ.unifyAgent a₀)).originBox := by
  induction φ with
  | atom p => exact DerivesOML.originNec (DerivesOML.iff_refl trivial)
  | neg ψ ih =>
    have hψ := ih hbm
    have hf : ψ.IsOmlFormula := hbm.isOmlFormula
    have hfu : (ψ.unifyAgent a₀).IsOmlFormula := (hbm.unifyAgent a₀).isOmlFormula
    exact .omp (DerivesOML.originNec (.prop (by simp [hf, hfu]) (taut_neg_iff _ _))) hψ
  | and ψ χ ih₁ ih₂ =>
    have h₁ := ih₁ hbm.1
    have h₂ := ih₂ hbm.2
    have hψ : ψ.IsOmlFormula := hbm.1.isOmlFormula
    have hχ : χ.IsOmlFormula := hbm.2.isOmlFormula
    have hψu : (ψ.unifyAgent a₀).IsOmlFormula := (hbm.1.unifyAgent a₀).isOmlFormula
    have hχu : (χ.unifyAgent a₀).IsOmlFormula := (hbm.2.unifyAgent a₀).isOmlFormula
    exact .omp (.omp (DerivesOML.originNec
      (.prop (by simp [hψ, hχ, hψu, hχu]) (taut_and_iff _ _ _ _))) h₁) h₂
  | box b ψ ih =>
    have hbox := origin_box_iff b (ih hbm)
    have hfu : (ψ.unifyAgent a₀).IsOmlFormula := (hbm.unifyAgent a₀).isOmlFormula
    have hexch : DerivesOML ((Formula.box b (ψ.unifyAgent a₀)).iff
        (Formula.box a₀ (ψ.unifyAgent a₀))).originBox :=
      origin_iff_intro (.oExch b a₀ hfu) (.oExch a₀ b hfu)
    exact origin_iff_trans hbox hexch
  | rmlBox _ _ => exact False.elim hbm
  | smlBox _ _ => exact False.elim hbm
  | originBox _ _ => exact False.elim hbm

private theorem origin_imp_dia [Nonempty P] (a : A) {α : Formula P A} (hα : α.IsBasicModal) :
    DerivesOML (α.imp (Formula.dia a α)).originBox := by
  have hot : DerivesOML (((Formula.box a α.neg).imp α.neg).originBox) :=
    .ot a (by simp [hα.isOmlFormula])
  have hml : DerivesOML
      ((((Formula.box a α.neg).imp α.neg).imp (α.imp (Formula.dia a α)))).originBox :=
    origin_of_valid (by simp [hα]) fun M s ↦ by
      simp only [satisfies_imp, satisfies_box, satisfies_neg, satisfies_dia]
      intro h hsat
      by_contra hnot
      push Not at hnot
      exact h hnot hsat
  exact .omp hml hot

private theorem origin_dia_box_imp_box [Nonempty P] (a : A) {α : Formula P A}
    (hα : α.IsBasicModal) :
    DerivesOML ((Formula.dia a (Formula.box a α)).imp (Formula.box a α)).originBox := by
  have ho5 : DerivesOML
      (((Formula.dia a α.neg).imp (Formula.box a (Formula.dia a α.neg))).originBox) :=
    .o5 a (by simp [hα.isOmlFormula])
  have hml : DerivesOML ((((Formula.dia a α.neg).imp (Formula.box a (Formula.dia a α.neg))).imp
      ((Formula.dia a (Formula.box a α)).imp (Formula.box a α)))).originBox :=
    origin_of_valid (by simp [hα]) fun M s ↦ by
      simp only [satisfies_imp, satisfies_dia, satisfies_box, satisfies_neg]
      rintro h5 ⟨u, hsu, hbox⟩ t hst
      by_contra hnt
      obtain ⟨v, huv, hnv⟩ := h5 ⟨t, hst, hnt⟩ u hsu
      exact hnv (hbox v huv)
  exact .omp hml ho5

private theorem origin_box_imp_box_box [Nonempty P] (a : A) {α : Formula P A}
    (hα : α.IsBasicModal) :
    DerivesOML ((Formula.box a α).imp (Formula.box a (Formula.box a α))).originBox := by
  have h1 := origin_imp_dia a (α := Formula.box a α) hα
  have h2 : DerivesOML (((Formula.dia a (Formula.box a α)).imp
      (Formula.box a (Formula.dia a (Formula.box a α)))).originBox) :=
    .o5 a hα.isOmlFormula
  have h3 := origin_box_imp a (origin_dia_box_imp_box a hα)
  exact origin_imp_trans (origin_imp_trans h1 h2) h3

private theorem origin_dia_dia_imp_dia [Nonempty P] (a : A) {α : Formula P A}
    (hα : α.IsBasicModal) :
    DerivesOML ((Formula.dia a (Formula.dia a α)).imp (Formula.dia a α)).originBox := by
  have h4 := origin_box_imp_box_box a (α := α.neg) hα
  have hml : DerivesOML ((((Formula.box a α.neg).imp (Formula.box a (Formula.box a α.neg))).imp
      ((Formula.dia a (Formula.dia a α)).imp (Formula.dia a α)))).originBox :=
    origin_of_valid (by simp [hα]) fun M s ↦ by
      simp only [satisfies_imp, satisfies_box, satisfies_dia, satisfies_neg]
      rintro h ⟨t, hst, u, htu, hsat⟩
      by_contra hno
      push Not at hno
      exact h hno t hst u htu hsat
  exact .omp hml h4

/-- Single-agent S5 pull-out law for diamonds inside $[\circ]$ in **OML**:
$\vdash_{\mathbf{OML}} [\circ](\Diamond_a(\alpha \wedge \Diamond_a \beta) \leftrightarrow
(\Diamond_a \alpha \wedge \Diamond_a \beta))$. -/
theorem DerivesOML.origin_dia_and_dia_iff [Nonempty P] (a : A) {α β : Formula P A}
    (hα : α.IsBasicModal) (hβ : β.IsBasicModal) :
    DerivesOML ((Formula.dia a (α.and (Formula.dia a β))).iff
      ((Formula.dia a α).and (Formula.dia a β))).originBox := by
  have hmp : DerivesOML ((Formula.dia a (α.and (Formula.dia a β))).imp
      ((Formula.dia a α).and (Formula.dia a β))).originBox := by
    have hml : DerivesOML ((((Formula.dia a (Formula.dia a β)).imp (Formula.dia a β)).imp
        ((Formula.dia a (α.and (Formula.dia a β))).imp
          ((Formula.dia a α).and (Formula.dia a β))))).originBox :=
      origin_of_valid (by simp [hα, hβ]) fun M s ↦ by
        simp only [satisfies_imp, satisfies_dia, satisfies_and]
        rintro hdd ⟨t, hst, hsatα, hdiaβ⟩
        exact ⟨⟨t, hst, hsatα⟩, hdd ⟨t, hst, hdiaβ⟩⟩
    exact .omp hml (origin_dia_dia_imp_dia a hβ)
  have hmpr : DerivesOML ((((Formula.dia a α).and (Formula.dia a β)).imp
      (Formula.dia a (α.and (Formula.dia a β))))).originBox := by
    have hml : DerivesOML ((((Formula.dia a β).imp (Formula.box a (Formula.dia a β))).imp
        (((Formula.dia a α).and (Formula.dia a β)).imp
          (Formula.dia a (α.and (Formula.dia a β)))))).originBox :=
      origin_of_valid (by simp [hα, hβ]) fun M s ↦ by
        simp only [satisfies_imp, satisfies_dia, satisfies_box, satisfies_and]
        rintro h5 ⟨⟨t, hst, hsatα⟩, hdiaβ⟩
        exact ⟨t, hst, hsatα, h5 hdiaβ t hst⟩
    exact .omp hml (.o5 a hβ.isOmlFormula)
  exact origin_iff_intro hmp hmpr

/-- Single-agent S5 pull-out law for boxes inside $[\circ]$ in **OML**:
$\vdash_{\mathbf{OML}} [\circ](\Diamond_a(\alpha \wedge \Box_a \beta) \leftrightarrow
(\Diamond_a \alpha \wedge \Box_a \beta))$. -/
theorem DerivesOML.origin_dia_and_box_iff [Nonempty P] (a : A) {α β : Formula P A}
    (hα : α.IsBasicModal) (hβ : β.IsBasicModal) :
    DerivesOML ((Formula.dia a (α.and (Formula.box a β))).iff
      ((Formula.dia a α).and (Formula.box a β))).originBox := by
  have hmp : DerivesOML ((Formula.dia a (α.and (Formula.box a β))).imp
      ((Formula.dia a α).and (Formula.box a β))).originBox := by
    have hml : DerivesOML ((((Formula.dia a (Formula.box a β)).imp (Formula.box a β)).imp
        ((Formula.dia a (α.and (Formula.box a β))).imp
          ((Formula.dia a α).and (Formula.box a β))))).originBox :=
      origin_of_valid (by simp [hα, hβ]) fun M s ↦ by
        simp only [satisfies_imp, satisfies_dia, satisfies_and]
        rintro hdb ⟨t, hst, hsatα, hboxβ⟩
        exact ⟨⟨t, hst, hsatα⟩, hdb ⟨t, hst, hboxβ⟩⟩
    exact .omp hml (origin_dia_box_imp_box a hβ)
  have hmpr : DerivesOML ((((Formula.dia a α).and (Formula.box a β)).imp
      (Formula.dia a (α.and (Formula.box a β))))).originBox := by
    have hml : DerivesOML ((((Formula.box a β).imp (Formula.box a (Formula.box a β))).imp
        (((Formula.dia a α).and (Formula.box a β)).imp
          (Formula.dia a (α.and (Formula.box a β)))))).originBox :=
      origin_of_valid (by simp [hα, hβ]) fun M s ↦ by
        simp only [satisfies_imp, satisfies_dia, satisfies_box, satisfies_and]
        rintro h4 ⟨⟨t, hst, hsatα⟩, hboxβ⟩
        exact ⟨t, hst, hsatα, h4 hboxβ t hst⟩
    exact .omp hml (origin_box_imp_box_box a hβ)
  exact origin_iff_intro hmp hmpr

private theorem origin_dia_and_conjList_box_iff [Nonempty P] (a : A) {α : Formula P A}
    (hα : α.IsBasicModal) {l : List (Formula P A)} (hl : ∀ ψ ∈ l, ψ.IsBasicModal) :
    DerivesOML ((Formula.dia a (α.and (Formula.conjList (l.map (Formula.box a))))).iff
      ((Formula.dia a α).and (Formula.conjList (l.map (Formula.box a))))).originBox := by
  induction l with
  | nil =>
    exact origin_of_valid (by simp [hα]) fun M s ↦ by
      simp [satisfies_iff, satisfies_dia]
  | cons ψ rest ih =>
    have hψ : ψ.IsBasicModal := hl ψ List.mem_cons_self
    have hrest : ∀ ξ ∈ rest, ξ.IsBasicModal := fun ξ hξ ↦ hl ξ (List.mem_cons_of_mem ψ hξ)
    let C := Formula.conjList (rest.map (Formula.box a))
    have hCbm : C.IsBasicModal := by
      simp only [C, Formula.isBasicModal_conjList, List.mem_map]
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hrest ξ hξ
    have h1 : DerivesOML ((Formula.dia a (α.and ((Formula.box a ψ).and C))).iff
        (Formula.dia a ((α.and C).and (Formula.box a ψ)))).originBox :=
      origin_of_valid (by simp [hα, hψ, hCbm]) fun M s ↦ by
        simp only [satisfies_iff, satisfies_dia, satisfies_and]
        constructor
        · rintro ⟨t, hst, h1, h2, h3⟩; exact ⟨t, hst, ⟨h1, h3⟩, h2⟩
        · rintro ⟨t, hst, ⟨h1, h3⟩, h2⟩; exact ⟨t, hst, h1, h2, h3⟩
    have h2 := DerivesOML.origin_dia_and_box_iff a (α := α.and C) (β := ψ) ⟨hα, hCbm⟩ hψ
    have h3 : DerivesOML (((Formula.dia a (α.and C)).and (Formula.box a ψ)).iff
        (((Formula.dia a α).and C).and (Formula.box a ψ))).originBox :=
      .omp (.omp (DerivesOML.originNec
        (.prop (by simp [hα.isOmlFormula, hψ.isOmlFormula, hCbm.isOmlFormula])
          (taut_and_iff _ _ _ _))) (ih hrest))
        (DerivesOML.originNec (DerivesOML.iff_refl hψ.isOmlFormula))
    have h4 : DerivesOML ((((Formula.dia a α).and C).and (Formula.box a ψ)).iff
        ((Formula.dia a α).and ((Formula.box a ψ).and C))).originBox :=
      origin_of_valid (by simp [hα, hψ, hCbm]) fun M s ↦ by
        simp only [satisfies_iff, satisfies_and]
        tauto
    exact origin_iff_trans (origin_iff_trans (origin_iff_trans h1 h2) h3) h4

private theorem origin_dia_and_conjList_dia_iff [Nonempty P] (a : A) {α : Formula P A}
    (hα : α.IsBasicModal) {l : List (Formula P A)} (hl : ∀ ψ ∈ l, ψ.IsBasicModal) :
    DerivesOML ((Formula.dia a (α.and (Formula.conjList (l.map (Formula.dia a))))).iff
      ((Formula.dia a α).and (Formula.conjList (l.map (Formula.dia a))))).originBox := by
  induction l with
  | nil =>
    exact origin_of_valid (by simp [hα]) fun M s ↦ by
      simp [satisfies_iff, satisfies_dia]
  | cons ψ rest ih =>
    have hψ : ψ.IsBasicModal := hl ψ List.mem_cons_self
    have hrest : ∀ ξ ∈ rest, ξ.IsBasicModal := fun ξ hξ ↦ hl ξ (List.mem_cons_of_mem ψ hξ)
    let C := Formula.conjList (rest.map (Formula.dia a))
    have hCbm : C.IsBasicModal := by
      simp only [C, Formula.isBasicModal_conjList, List.mem_map]
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hrest ξ hξ
    have h1 : DerivesOML ((Formula.dia a (α.and ((Formula.dia a ψ).and C))).iff
        (Formula.dia a ((α.and C).and (Formula.dia a ψ)))).originBox :=
      origin_of_valid (by simp [hα, hψ, hCbm]) fun M s ↦ by
        simp only [satisfies_iff, satisfies_dia, satisfies_and]
        constructor
        · rintro ⟨t, hst, h1, h2, h3⟩; exact ⟨t, hst, ⟨h1, h3⟩, h2⟩
        · rintro ⟨t, hst, ⟨h1, h3⟩, h2⟩; exact ⟨t, hst, h1, h2, h3⟩
    have h2 := DerivesOML.origin_dia_and_dia_iff a (α := α.and C) (β := ψ) ⟨hα, hCbm⟩ hψ
    have h3 : DerivesOML (((Formula.dia a (α.and C)).and (Formula.dia a ψ)).iff
        (((Formula.dia a α).and C).and (Formula.dia a ψ))).originBox :=
      .omp (.omp (DerivesOML.originNec
        (.prop (by simp [hα.isOmlFormula, hψ.isOmlFormula, hCbm.isOmlFormula])
          (taut_and_iff _ _ _ _))) (ih hrest))
        (DerivesOML.originNec (DerivesOML.iff_refl hψ.isOmlFormula))
    have h4 : DerivesOML ((((Formula.dia a α).and C).and (Formula.dia a ψ)).iff
        ((Formula.dia a α).and ((Formula.dia a ψ).and C))).originBox :=
      origin_of_valid (by simp [hα, hψ, hCbm]) fun M s ↦ by
        simp only [satisfies_iff, satisfies_and]
        tauto
    exact origin_iff_trans (origin_iff_trans (origin_iff_trans h1 h2) h3) h4

end AgentUnificationAndOriginS5

section OMLReductionAndCompleteness

variable {P A : Type u} [Nonempty P]

private theorem exists_propFormula_originBox_onlyAgent (a₀ : A) :
    ∀ n : ℕ, ∀ φ : Formula P A, φ.IsBasicModal → φ.OnlyAgent a₀ → φ.modalDepth ≤ n →
      ∃ θ : Formula P A, θ.IsPropFormula ∧ DerivesOML (φ.originBox.iff θ)
  | 0, φ, hbm, _, hd => by
    have hprop := Formula.isPropFormula_of_isBasicModal_of_modalDepth_eq_zero hbm
      (Nat.eq_zero_of_le_zero hd)
    exact ⟨φ, hprop, .o1 hprop⟩
  | n + 1, φ, hbm, honly, hd => by
    have hdiaRed : ∀ ψ : Formula P A, ψ.IsBasicModal → ψ.OnlyAgent a₀ → ψ.modalDepth ≤ n →
        ∃ θ : Formula P A, θ.IsPropFormula ∧ DerivesOML ((Formula.dia a₀ ψ).originBox.iff θ) := by
      intro ψ hψbm hψonly hψd
      obtain ⟨clauses, hspec, hdnf⟩ := exists_dnf_basicModal hψbm
      let clauseForm := fun c :
          (List P × List P) × (List (A × Formula P A) × List (A × Formula P A)) ↦
        (Formula.atomClause c.1.1 c.1.2).and (Formula.boxClause c.2.1 c.2.2)
      have hclauseBm : ∀ c ∈ clauses, (clauseForm c).IsBasicModal := by
        intro c hc
        obtain ⟨_, hpb, hnb⟩ := hspec c hc
        simp only [clauseForm, Formula.isBasicModal_and, Formula.isBasicModal_atomClause, true_and,
          Formula.isBasicModal_boxClause]
        exact ⟨fun x hx ↦ (Formula.mem_topBoxes_spec hψbm (hpb x hx)).1,
          fun x hx ↦ (Formula.mem_topBoxes_spec hψbm (hnb x hx)).1⟩
      have hdiaDisj : DerivesML ((Formula.dia a₀ ψ).iff
          (Formula.disjList (clauses.map fun c ↦ Formula.dia a₀ (clauseForm c)))) := by
        have hdisjBm : (Formula.disjList (clauses.map fun c ↦
            Formula.dia a₀ (clauseForm c))).IsBasicModal := by
          simp only [Formula.isBasicModal_disjList, List.mem_map]
          rintro _ ⟨c, hc, rfl⟩
          exact hclauseBm c hc
        refine DerivesML.complete (by simp [hψbm, hdisjBm]) fun M s ↦ ?_
        rw [satisfies_iff, satisfies_dia, satisfies_disjList]
        constructor
        · rintro ⟨t, hst, htsat⟩
          have hdisj := ((satisfies_iff M t _ _).mp (hdnf.sound M t)).mp htsat
          obtain ⟨_, hmem, hcsat⟩ := (satisfies_disjList M t _).mp hdisj
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
          exact ⟨Formula.dia a₀ (clauseForm c), List.mem_map.mpr ⟨c, hc, rfl⟩,
            (satisfies_dia M s a₀ _).mpr ⟨t, hst, hcsat⟩⟩
        · rintro ⟨_, hmem, hdsat⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
          obtain ⟨t, hst, hcsat⟩ := (satisfies_dia M s a₀ _).mp hdsat
          have hdisj : Satisfies M t (Formula.disjList (clauses.map clauseForm)) :=
            (satisfies_disjList M t _).mpr ⟨clauseForm c, List.mem_map.mpr ⟨c, hc, rfl⟩, hcsat⟩
          exact ⟨t, hst, ((satisfies_iff M t _ _).mp (hdnf.sound M t)).mpr hdisj⟩
      have hstep1 : DerivesOML ((Formula.dia a₀ ψ).originBox.iff
          (Formula.disjList (clauses.map fun c ↦ (Formula.dia a₀ (clauseForm c)).originBox))) := by
        have h1 := DerivesOML.originBox_iff_of_origin hdiaDisj.toOML.originNec
        have h2 := DerivesOML.originBox_disjList_iff
          (l := clauses.map fun c ↦ Formula.dia a₀ (clauseForm c)) (by
            rintro _ hmem
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
            exact (hclauseBm c hc).isOmlFormula)
        rw [List.map_map] at h2
        exact h1.iff_trans h2
      have hclauseRed : ∀ c ∈ clauses, ∃ θ : Formula P A, θ.IsPropFormula ∧
          DerivesOML ((Formula.dia a₀ (clauseForm c)).originBox.iff θ) := by
        intro c hc
        obtain ⟨hdisj, hpb, hnb⟩ := hspec c hc
        let π : Formula P A := Formula.atomClause c.1.1 c.1.2
        let lb : List (Formula P A) := c.2.1.map Prod.snd
        let ld : List (Formula P A) := c.2.2.map fun x ↦ x.2.neg
        have hlbSpec : ∀ ξ ∈ lb, ξ.IsBasicModal ∧ ξ.OnlyAgent a₀ ∧ ξ.modalDepth + 1 ≤ n := by
          intro ξ hξ
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hξ
          obtain ⟨hxbm, hxd⟩ := Formula.mem_topBoxes_spec hψbm (hpb x hx)
          obtain ⟨_, hxonly⟩ := Formula.mem_topBoxes_onlyAgent hψonly (hpb x hx)
          exact ⟨hxbm, hxonly, le_trans hxd hψd⟩
        have hldSpec : ∀ ξ ∈ ld, ξ.IsBasicModal ∧ ξ.OnlyAgent a₀ ∧ ξ.modalDepth + 1 ≤ n := by
          intro ξ hξ
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hξ
          obtain ⟨hxbm, hxd⟩ := Formula.mem_topBoxes_spec hψbm (hnb x hx)
          obtain ⟨_, hxonly⟩ := Formula.mem_topBoxes_onlyAgent hψonly (hnb x hx)
          exact ⟨hxbm, hxonly, by simpa using le_trans hxd hψd⟩
        have hboxEq : Formula.boxClause c.2.1 c.2.2 =
            (Formula.conjList (lb.map (Formula.box a₀))).and
              (Formula.conjList (ld.map (Formula.dia a₀))) := by
          simp only [Formula.boxClause_def, lb, ld, List.map_map]
          congr 2
          · refine List.map_congr_left fun x hx ↦ ?_
            have ha := (Formula.mem_topBoxes_onlyAgent hψonly (hpb x hx)).1
            simp [ha]
          · refine List.map_congr_left fun x hx ↦ ?_
            have ha := (Formula.mem_topBoxes_onlyAgent hψonly (hnb x hx)).1
            simp [ha]
        let Cb := Formula.conjList (lb.map (Formula.box a₀))
        let Cd := Formula.conjList (ld.map (Formula.dia a₀))
        have hCbbm : Cb.IsBasicModal := by
          simp only [Cb, Formula.isBasicModal_conjList, List.mem_map]
          rintro _ ⟨ξ, hξ, rfl⟩
          exact (hlbSpec ξ hξ).1
        have hCdbm : Cd.IsBasicModal := by
          simp only [Cd, Formula.isBasicModal_conjList, List.mem_map]
          rintro _ ⟨ξ, hξ, rfl⟩
          exact (hldSpec ξ hξ).1
        have hπOml : π.IsOmlFormula := (Formula.isBasicModal_atomClause c.1.1 c.1.2).isOmlFormula
        have hpull : DerivesOML ((Formula.dia a₀ (π.and (Cb.and Cd))).iff
            ((Formula.dia a₀ π).and (Cb.and Cd))).originBox := by
          have ha : DerivesOML ((Formula.dia a₀ (π.and (Cb.and Cd))).iff
              (Formula.dia a₀ ((π.and Cb).and Cd))).originBox :=
            origin_of_valid (by simp [π, hCbbm, hCdbm]) fun M s ↦ by
              simp only [satisfies_iff, satisfies_dia, satisfies_and]
              constructor
              · rintro ⟨t, hst, h1, h2, h3⟩; exact ⟨t, hst, ⟨h1, h2⟩, h3⟩
              · rintro ⟨t, hst, ⟨h1, h2⟩, h3⟩; exact ⟨t, hst, h1, h2, h3⟩
          have hb := origin_dia_and_conjList_dia_iff a₀ (α := π.and Cb)
            ⟨Formula.isBasicModal_atomClause _ _, hCbbm⟩ (fun ξ hξ ↦ (hldSpec ξ hξ).1)
          have hc' := origin_dia_and_conjList_box_iff a₀ (α := π)
            (Formula.isBasicModal_atomClause _ _) (fun ξ hξ ↦ (hlbSpec ξ hξ).1)
          have hd' : DerivesOML (((Formula.dia a₀ (π.and Cb)).and Cd).iff
              (((Formula.dia a₀ π).and Cb).and Cd)).originBox :=
            .omp (.omp (DerivesOML.originNec
              (.prop (by simp [hπOml, hCbbm.isOmlFormula, hCdbm.isOmlFormula])
                (taut_and_iff _ _ _ _))) hc')
              (DerivesOML.originNec (DerivesOML.iff_refl hCdbm.isOmlFormula))
          have he : DerivesOML ((((Formula.dia a₀ π).and Cb).and Cd).iff
              ((Formula.dia a₀ π).and (Cb.and Cd))).originBox :=
            origin_of_valid (by simp [π, hCbbm, hCdbm]) fun M s ↦ by
              simp only [satisfies_iff, satisfies_and]
              tauto
          exact origin_iff_trans (origin_iff_trans (origin_iff_trans ha hb) hd') he
        have hpullOrig : DerivesOML ((Formula.dia a₀ (clauseForm c)).originBox.iff
            ((Formula.dia a₀ π).originBox.and (Cb.originBox.and Cd.originBox))) := by
          change DerivesOML ((Formula.dia a₀ (π.and (Formula.boxClause c.2.1 c.2.2))).originBox.iff
            _)
          rw [hboxEq]
          exact (DerivesOML.originBox_iff_of_origin hpull).iff_trans
            ((DerivesOML.originBox_and_iff (φ := Formula.dia a₀ π) (ψ := Cb.and Cd)
              (by simp [hπOml]) ⟨hCbbm.isOmlFormula, hCdbm.isOmlFormula⟩).iff_trans
              ((DerivesOML.iff_refl (by simp [hπOml])).and_iff
                (DerivesOML.originBox_and_iff hCbbm.isOmlFormula hCdbm.isOmlFormula)))
        have hfull : DerivesOML ((Formula.dia a₀ π).originBox.iff Formula.top) :=
          .mp (.prop (by simp [hπOml]) (taut_iff_top_of_pos _))
            (.oFull a₀ c.1.1 c.1.2 hdisj)
        have hCbRed : ∃ θb : Formula P A, θb.IsPropFormula ∧ DerivesOML (Cb.originBox.iff θb) := by
          have hdist : DerivesOML (Cb.originBox.iff
              (Formula.conjList (lb.map fun ξ ↦ (Formula.box a₀ ξ).originBox))) := by
            have h0 := DerivesOML.originBox_conjList_iff (l := lb.map (Formula.box a₀)) (by
              rintro _ hmem
              obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.mp hmem
              exact (hlbSpec ξ hξ).1.isOmlFormula)
            simpa [Cb, List.map_map, Function.comp_def] using h0
          obtain ⟨θb, hθbProp, hθbDer⟩ := exists_conjList_equiv (Q := Formula.IsPropFormula)
            (D := DerivesOML) (f := fun ξ ↦ (Formula.box a₀ ξ).originBox)
            (by simp) (DerivesOML.iff_refl (by simp)) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
            DerivesOML.and_iff lb fun ξ hξ ↦ by
              obtain ⟨hξbm, hξonly, hξd⟩ := hlbSpec ξ hξ
              exact exists_propFormula_originBox_onlyAgent a₀ n (Formula.box a₀ ξ)
                hξbm ⟨rfl, hξonly⟩ hξd
          exact ⟨θb, hθbProp, hdist.iff_trans hθbDer⟩
        have hCdRed : ∃ θd : Formula P A, θd.IsPropFormula ∧ DerivesOML (Cd.originBox.iff θd) := by
          have hdist : DerivesOML (Cd.originBox.iff
              (Formula.conjList (ld.map fun ξ ↦ (Formula.dia a₀ ξ).originBox))) := by
            have h0 := DerivesOML.originBox_conjList_iff (l := ld.map (Formula.dia a₀)) (by
              rintro _ hmem
              obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.mp hmem
              exact (hldSpec ξ hξ).1.isOmlFormula)
            simpa [Cd, List.map_map, Function.comp_def] using h0
          obtain ⟨θd, hθdProp, hθdDer⟩ := exists_conjList_equiv (Q := Formula.IsPropFormula)
            (D := DerivesOML) (f := fun ξ ↦ (Formula.dia a₀ ξ).originBox)
            (by simp) (DerivesOML.iff_refl (by simp)) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
            DerivesOML.and_iff ld fun ξ hξ ↦ by
              obtain ⟨hξbm, hξonly, hξd⟩ := hldSpec ξ hξ
              exact exists_propFormula_originBox_onlyAgent a₀ n (Formula.dia a₀ ξ)
                hξbm ⟨rfl, hξonly⟩ hξd
          exact ⟨θd, hθdProp, hdist.iff_trans hθdDer⟩
        obtain ⟨θb, hθbProp, hθbDer⟩ := hCbRed
        obtain ⟨θd, hθdProp, hθdDer⟩ := hCdRed
        exact ⟨Formula.top.and (θb.and θd), ⟨Formula.isPropFormula_top, hθbProp, hθdProp⟩,
          hpullOrig.iff_trans (hfull.and_iff (hθbDer.and_iff hθdDer))⟩
      obtain ⟨θ, hθProp, hθDer⟩ := exists_disjList_equiv (Q := Formula.IsPropFormula)
        (D := DerivesOML) (by simp) (DerivesOML.iff_refl (by simp)) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
        DerivesOML.or_iff clauses hclauseRed
      exact ⟨θ, hθProp, hstep1.iff_trans hθDer⟩
    -- Now reduce any `φ` of depth ≤ n + 1 by structural induction on `φ`
    induction φ with
    | atom p => exact ⟨.atom p, trivial, .o1 trivial⟩
    | neg ψ ih =>
      have hψbm : ψ.IsBasicModal := hbm
      obtain ⟨θ, hθProp, hθDer⟩ := ih hψbm honly hd
      exact ⟨θ.neg, hθProp, (DerivesOML.oDual hψbm.isOmlFormula).iff_trans hθDer.neg_iff⟩
    | and ψ χ ih₁ ih₂ =>
      simp only [Formula.modalDepth_and, Nat.max_le] at hd
      obtain ⟨θ₁, hθProp₁, hθDer₁⟩ := ih₁ hbm.1 honly.1 hd.1
      obtain ⟨θ₂, hθProp₂, hθDer₂⟩ := ih₂ hbm.2 honly.2 hd.2
      exact ⟨θ₁.and θ₂, ⟨hθProp₁, hθProp₂⟩,
        (DerivesOML.originBox_and_iff hbm.1.isOmlFormula hbm.2.isOmlFormula).iff_trans
          (hθDer₁.and_iff hθDer₂)⟩
    | box b ψ _ =>
      have hψbm : ψ.IsBasicModal := hbm
      obtain ⟨rfl, hψonly⟩ := honly
      have hψd : ψ.neg.modalDepth ≤ n := by
        simp only [Formula.modalDepth_neg]
        simp only [Formula.modalDepth_box] at hd
        omega
      obtain ⟨θ, hθProp, hθDer⟩ := hdiaRed ψ.neg hψbm hψonly hψd
      have hboxDia : DerivesOML ((Formula.box b ψ).iff (Formula.dia b ψ.neg).neg).originBox :=
        origin_of_valid (by simp [hψbm]) fun M s ↦ by
          simp only [satisfies_iff, satisfies_box, satisfies_neg, satisfies_dia]
          push Not
          rfl
      have hstep : DerivesOML ((Formula.box b ψ).originBox.iff
          (Formula.dia b ψ.neg).originBox.neg) :=
        (DerivesOML.originBox_iff_of_origin hboxDia).iff_trans
          (DerivesOML.oDual (by simp [hψbm.isOmlFormula]))
      exact ⟨θ.neg, hθProp, hstep.iff_trans hθDer.neg_iff⟩
    | rmlBox _ _ => exact False.elim hbm
    | smlBox _ _ => exact False.elim hbm
    | originBox _ _ => exact False.elim hbm

/-- Single-step syntactic reduction in **OML** to the propositional fragment: for every basic
modal formula $\varphi \in \mathcal{L}^\Box$, $[\circ]\varphi$ is provably equivalent in **OML**
to a propositional formula $\theta \in \mathcal{L}_0$. -/
theorem exists_propFormula_originBox {φ : Formula P A} (hbm : φ.IsBasicModal) :
    ∃ θ : Formula P A, θ.IsPropFormula ∧ DerivesOML (φ.originBox.iff θ) := by
  rcases isEmpty_or_nonempty A with hEmpty | hNonempty
  · have hprop : φ.IsPropFormula := by
      induction φ with
      | atom _ => trivial
      | neg _ ih => exact ih hbm
      | and _ _ ih₁ ih₂ => exact ⟨ih₁ hbm.1, ih₂ hbm.2⟩
      | box a _ _ => exact hEmpty.elim a
      | rmlBox _ _ => exact False.elim hbm
      | smlBox _ _ => exact False.elim hbm
      | originBox _ _ => exact False.elim hbm
    exact ⟨φ, hprop, .o1 hprop⟩
  · obtain ⟨a₀⟩ := hNonempty
    obtain ⟨θ, hθProp, hθDer⟩ := exists_propFormula_originBox_onlyAgent (P := P) a₀
      (φ.unifyAgent a₀).modalDepth (φ.unifyAgent a₀) (hbm.unifyAgent a₀)
      (Formula.onlyAgent_unifyAgent a₀ φ) le_rfl
    exact ⟨θ, hθProp,
      (DerivesOML.originBox_iff_of_origin (DerivesOML.origin_iff_unifyAgent a₀ hbm)).iff_trans
        hθDer⟩

/-- Single-step syntactic reduction in **OML** to $\mathcal{L}^\Box$: for every basic modal formula
$\varphi \in \mathcal{L}^\Box$, $[\circ]\varphi$ is provably equivalent in **OML** to a basic modal
formula. -/
theorem exists_basicModal_originBox {φ : Formula P A} (hbm : φ.IsBasicModal) :
    ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesOML (φ.originBox.iff θ) := by
  obtain ⟨θ, hprop, hder⟩ := exists_propFormula_originBox hbm
  exact ⟨θ, hprop.isBasicModal, hder⟩

/-- Full syntactic elimination for $\mathcal{L}^{\Box\circ}$: every origin modal logic formula is
provably equivalent in **OML** to a basic modal formula $\theta \in \mathcal{L}^\Box$. -/
theorem exists_basicModal_of_isOmlFormula {φ : Formula P A} (homl : φ.IsOmlFormula) :
    ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesOML (φ.iff θ) := by
  induction φ with
  | atom p => exact ⟨.atom p, trivial, DerivesOML.iff_refl trivial⟩
  | neg ψ ih =>
    obtain ⟨θ, hbm, hder⟩ := ih homl
    exact ⟨θ.neg, hbm, hder.neg_iff⟩
  | and ψ χ ih₁ ih₂ =>
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih₁ homl.1
    obtain ⟨θ₂, hbm₂, hder₂⟩ := ih₂ homl.2
    exact ⟨θ₁.and θ₂, ⟨hbm₁, hbm₂⟩, hder₁.and_iff hder₂⟩
  | box a ψ ih =>
    obtain ⟨θ, hbm, hder⟩ := ih homl
    exact ⟨.box a θ, hbm, DerivesOML.box_iff a hder⟩
  | rmlBox _ _ => exact False.elim homl
  | smlBox _ _ => exact False.elim homl
  | originBox ψ ih =>
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih homl
    obtain ⟨θ₂, hbm₂, hder₂⟩ := exists_basicModal_originBox hbm₁
    exact ⟨θ₂, hbm₂, hder₁.originBox_iff.iff_trans hder₂⟩

/-- Completeness of **OML** (`prop:OMLComplete`): every semantically valid formula in
$\mathcal{L}^{\Box\circ}$ is derivable in `DerivesOML`. -/
theorem DerivesOML.complete {φ : Formula P A} (homl : φ.IsOmlFormula) (hval : Valid φ) :
    DerivesOML φ := by
  obtain ⟨θ, hbm, hiff⟩ := exists_basicModal_of_isOmlFormula homl
  have hvalθ : Valid θ := fun M s ↦
    ((satisfies_iff M s φ θ).mp (hiff.sound M s)).mp (hval M s)
  exact .mp hiff.iff_mpr (DerivesML.complete hbm hvalθ).toOML

/-- Soundness and completeness characterization for **OML** on $\mathcal{L}^{\Box\circ}$:
$\vdash_{\mathbf{OML}} \varphi \iff \models \varphi$. -/
theorem derivesOML_iff_valid {φ : Formula P A} (homl : φ.IsOmlFormula) :
    DerivesOML φ ↔ Valid φ :=
  ⟨DerivesOML.sound, DerivesOML.complete homl⟩

end OMLReductionAndCompleteness

section ROSMLHelpersAndCompleteness

variable {P A : Type u} [Nonempty P] [Fintype A]

/-- Reflexivity of provable equivalence in **ROSML**. -/
theorem DerivesROSML.iff_refl (φ : Formula P A) : DerivesROSML (φ.iff φ) :=
  .prop (taut_iff_refl φ)

/-- Symmetry of provable equivalence in **ROSML**. -/
theorem DerivesROSML.iff_symm {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML (ψ.iff φ) :=
  .mp (.prop (taut_iff_symm φ ψ)) h

/-- Transitivity of provable equivalence in **ROSML**. -/
theorem DerivesROSML.iff_trans {φ ψ χ : Formula P A} (h₁ : DerivesROSML (φ.iff ψ))
    (h₂ : DerivesROSML (ψ.iff χ)) : DerivesROSML (φ.iff χ) :=
  .mp (.mp (.prop (taut_iff_trans φ ψ χ)) h₁) h₂

/-- Forward implication from a provable equivalence in **ROSML**. -/
theorem DerivesROSML.iff_mp {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML (φ.imp ψ) :=
  .mp (.prop (taut_iff_mp φ ψ)) h

/-- Backward implication from a provable equivalence in **ROSML**. -/
theorem DerivesROSML.iff_mpr {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML (ψ.imp φ) :=
  .mp (.prop (taut_iff_mpr φ ψ)) h

/-- Negation congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.neg_iff {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML (φ.neg.iff ψ.neg) :=
  .mp (.prop (taut_neg_iff φ ψ)) h

/-- Conjunction congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.and_iff {a₁ a₂ b₁ b₂ : Formula P A} (h₁ : DerivesROSML (a₁.iff a₂))
    (h₂ : DerivesROSML (b₁.iff b₂)) : DerivesROSML ((a₁.and b₁).iff (a₂.and b₂)) :=
  .mp (.mp (.prop (taut_and_iff a₁ a₂ b₁ b₂)) h₁) h₂

/-- Disjunction congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.or_iff {a₁ a₂ b₁ b₂ : Formula P A} (h₁ : DerivesROSML (a₁.iff a₂))
    (h₂ : DerivesROSML (b₁.iff b₂)) : DerivesROSML ((a₁.or b₁).iff (a₂.or b₂)) :=
  .mp (.mp (.prop (taut_or_iff a₁ a₂ b₁ b₂)) h₁) h₂

/-- Epistemic box congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.box_iff (a : A) {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML ((Formula.box a φ).iff (Formula.box a ψ)) :=
  .mp (.mp (.prop (taut_iff_intro _ _)) (.mp (.k a) (.nec a h.iff_mp)))
    (.mp (.k a) (.nec a h.iff_mpr))

/-- Epistemic diamond congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.dia_iff (a : A) {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML ((Formula.dia a φ).iff (Formula.dia a ψ)) :=
  (DerivesROSML.box_iff a h.neg_iff).neg_iff

/-- Refinement diamond congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.rmlDia_iff {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML (φ.rmlDia.iff ψ.rmlDia) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_rmlDia, Formula.substAtom_atom_self] using
    DerivesROSML.re (p := p₀) (Formula.atom p₀).rmlDia h

/-- Refinement box congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.rmlBox_iff {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML (φ.rmlBox.iff ψ.rmlBox) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_rmlBox, Formula.substAtom_atom_self] using
    DerivesROSML.re (p := p₀) (Formula.atom p₀).rmlBox h

/-- Simulation diamond congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.smlDia_iff {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML (φ.smlDia.iff ψ.smlDia) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_smlDia, Formula.substAtom_atom_self] using
    DerivesROSML.re (p := p₀) (Formula.atom p₀).smlDia h

/-- Simulation box congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.smlBox_iff {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML (φ.smlBox.iff ψ.smlBox) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_smlBox, Formula.substAtom_atom_self] using
    DerivesROSML.re (p := p₀) (Formula.atom p₀).smlBox h

/-- Origin modality congruence for provable equivalence in **ROSML**. -/
theorem DerivesROSML.originBox_iff {φ ψ : Formula P A} (h : DerivesROSML (φ.iff ψ)) :
    DerivesROSML (φ.originBox.iff ψ.originBox) := by
  let p₀ : P := Classical.arbitrary P
  simpa [Formula.substAtom_originBox, Formula.substAtom_atom_self] using
    DerivesROSML.re (p := p₀) (Formula.atom (A := A) p₀).originBox h

/-- Distributivity of $\langle\rightrightarrows\rangle$ over `disjList` in **ROSML**. -/
theorem DerivesROSML.smlDia_disjList_iff (l : List (Formula P A)) :
    DerivesROSML ((Formula.disjList l).smlDia.iff (Formula.disjList (l.map Formula.smlDia))) := by
  induction l with
  | nil => exact .sq1 (by simp)
  | cons φ rest ih =>
    exact DerivesROSML.sq2.iff_trans ((DerivesROSML.iff_refl _).or_iff ih)

private theorem exists_basicModal_smlDia_rosml_aux :
    ∀ n : ℕ, ∀ φ : Formula P A, φ.IsBasicModal → φ.modalDepth ≤ n →
      ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesROSML (φ.smlDia.iff θ)
  | 0, φ, hbm, hd => by
    have hprop := Formula.isPropFormula_of_isBasicModal_of_modalDepth_eq_zero hbm
      (Nat.eq_zero_of_le_zero hd)
    exact ⟨φ, hbm, .sq1 hprop⟩
  | n + 1, φ, hbm, hd => by
    obtain ⟨clauses, hspec, hml⟩ := exists_coverNormalForm_consistent hbm hd
    have hstep1 : DerivesROSML (φ.smlDia.iff
        (Formula.disjList (clauses.map fun c ↦
          (c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).smlDia))) := by
      have h1 := hml.toROSML.smlDia_iff
      have h2 := DerivesROSML.smlDia_disjList_iff (clauses.map fun c ↦
        c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a)))
      rw [List.map_map] at h2
      exact h1.iff_trans h2
    have hclauseRed : ∀ c ∈ clauses, ∃ θ : Formula P A, θ.IsBasicModal ∧
        DerivesROSML ((c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).smlDia.iff θ) := by
      intro c hc
      obtain ⟨hprop, hrest⟩ := hspec c hc
      have hsq3 : DerivesROSML ((c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a))).smlDia.iff
          (c.1.and (conjAgents fun a ↦ Formula.cover a (c.2 a)).smlDia)) :=
        .sq3 hprop
      have hsq4 := DerivesROSML.sq4 c.2
      have hagents : ∃ η : Formula P A, η.IsBasicModal ∧
          DerivesROSML ((conjAgents fun a ↦
            (Formula.box a (Formula.disjList ((c.2 a).map Formula.smlDia))).and
              (Formula.conjList
                ((c.2 a).map fun ψ ↦ Formula.dia a ψ.rmlDia)).originBox).iff η) := by
        rw [conjAgents_def]
        refine exists_conjList_equiv (Q := Formula.IsBasicModal) (D := DerivesROSML)
          (by simp) (DerivesROSML.iff_refl _) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
          DerivesROSML.and_iff Finset.univ.toList fun a _ ↦ ?_
        obtain ⟨δ, hδbm, hδder⟩ := exists_disjList_equiv (Q := Formula.IsBasicModal)
          (D := DerivesROSML) (by simp) (DerivesROSML.iff_refl _) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
          DerivesROSML.or_iff (c.2 a) fun ψ hψ ↦
            exists_basicModal_smlDia_rosml_aux n ψ (hrest a ψ hψ).1 (hrest a ψ hψ).2.1
        obtain ⟨χ, hχbm, hχder⟩ := exists_conjList_equiv (Q := Formula.IsBasicModal)
          (D := DerivesROSML) (f := fun ψ ↦ Formula.dia a ψ.rmlDia)
          (by simp) (DerivesROSML.iff_refl _) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
          DerivesROSML.and_iff (c.2 a) fun ψ hψ ↦ by
            obtain ⟨ηψ, hηψbm, hηψder⟩ := exists_basicModal_rmlDia (hrest a ψ hψ).1
            exact ⟨Formula.dia a ηψ, hηψbm, DerivesROSML.dia_iff a hηψder.toROSML⟩
        obtain ⟨ρ, hρbm, hρder⟩ := exists_basicModal_originBox hχbm
        exact ⟨(Formula.box a δ).and ρ, ⟨hδbm, hρbm⟩,
          (DerivesROSML.box_iff a hδder).and_iff (hχder.originBox_iff.iff_trans hρder.toROSML)⟩
      obtain ⟨η, hηbm, hηder⟩ := hagents
      exact ⟨c.1.and η, ⟨hprop.isBasicModal, hηbm⟩,
        hsq3.iff_trans ((DerivesROSML.iff_refl _).and_iff (hsq4.iff_trans hηder))⟩
    obtain ⟨θ, hθbm, hθder⟩ := exists_disjList_equiv (Q := Formula.IsBasicModal)
      (D := DerivesROSML) (by simp) (DerivesROSML.iff_refl _) (fun h₁ h₂ ↦ ⟨h₁, h₂⟩)
      DerivesROSML.or_iff clauses hclauseRed
    exact ⟨θ, hθbm, hstep1.iff_trans hθder⟩

/-- Single-step syntactic reduction of $\langle\rightrightarrows\rangle$ in **ROSML**: for every
basic modal formula $\varphi \in \mathcal{L}^\Box$, $\langle\rightrightarrows\rangle\varphi$ is
provably equivalent in **ROSML** to a basic modal formula. -/
theorem exists_basicModal_smlDia_rosml {φ : Formula P A} (hbm : φ.IsBasicModal) :
    ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesROSML (φ.smlDia.iff θ) :=
  exists_basicModal_smlDia_rosml_aux φ.modalDepth φ hbm le_rfl

/-- Full syntactic elimination for $\mathcal{L}$: every formula of the combined language is provably
equivalent in **ROSML** to a basic modal formula $\theta \in \mathcal{L}^\Box$. -/
theorem exists_basicModal_rosml (φ : Formula P A) :
    ∃ θ : Formula P A, θ.IsBasicModal ∧ DerivesROSML (φ.iff θ) := by
  induction φ with
  | atom p => exact ⟨.atom p, trivial, DerivesROSML.iff_refl _⟩
  | neg ψ ih =>
    obtain ⟨θ, hbm, hder⟩ := ih
    exact ⟨θ.neg, hbm, hder.neg_iff⟩
  | and ψ χ ih₁ ih₂ =>
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih₁
    obtain ⟨θ₂, hbm₂, hder₂⟩ := ih₂
    exact ⟨θ₁.and θ₂, ⟨hbm₁, hbm₂⟩, hder₁.and_iff hder₂⟩
  | box a ψ ih =>
    obtain ⟨θ, hbm, hder⟩ := ih
    exact ⟨.box a θ, hbm, DerivesROSML.box_iff a hder⟩
  | rmlBox ψ ih =>
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih
    obtain ⟨θ₂, hbm₂, hder₂⟩ := exists_basicModal_rmlDia (φ := θ₁.neg) hbm₁
    have hnn : DerivesROSML (ψ.rmlBox.iff ψ.neg.rmlDia.neg) :=
      ((DerivesROSML.prop (taut_iff_neg_neg ψ)).rmlBox_iff).iff_trans
        (.prop (taut_iff_neg_neg _))
    exact ⟨θ₂.neg, hbm₂,
      hnn.iff_trans ((hder₁.neg_iff.rmlDia_iff).iff_trans hder₂.toROSML).neg_iff⟩
  | smlBox ψ ih =>
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih
    obtain ⟨θ₂, hbm₂, hder₂⟩ := exists_basicModal_smlDia_rosml (φ := θ₁.neg) hbm₁
    have hnn : DerivesROSML (ψ.smlBox.iff ψ.neg.smlDia.neg) :=
      ((DerivesROSML.prop (taut_iff_neg_neg ψ)).smlBox_iff).iff_trans
        (.prop (taut_iff_neg_neg _))
    exact ⟨θ₂.neg, hbm₂,
      hnn.iff_trans ((hder₁.neg_iff.smlDia_iff).iff_trans hder₂).neg_iff⟩
  | originBox ψ ih =>
    obtain ⟨θ₁, hbm₁, hder₁⟩ := ih
    obtain ⟨θ₂, hbm₂, hder₂⟩ := exists_basicModal_originBox hbm₁
    exact ⟨θ₂, hbm₂, hder₁.originBox_iff.iff_trans hder₂.toROSML⟩

/-- Completeness of **ROSML** (`prop:ROSMLComplete`): every semantically valid formula in the full
language $\mathcal{L}$ is derivable in `DerivesROSML`. -/
theorem DerivesROSML.complete {φ : Formula P A} (hval : Valid φ) : DerivesROSML φ := by
  obtain ⟨θ, hbm, hiff⟩ := exists_basicModal_rosml φ
  have hvalθ : Valid θ := fun M s ↦
    ((satisfies_iff M s φ θ).mp (hiff.sound M s)).mp (hval M s)
  exact .mp hiff.iff_mpr (DerivesML.complete hbm hvalθ).toROSML

/-- Soundness and completeness characterization for **ROSML** on $\mathcal{L}$:
$\vdash_{\mathbf{ROSML}} \varphi \iff \models \varphi$. -/
theorem derivesROSML_iff_valid (φ : Formula P A) : DerivesROSML φ ↔ Valid φ :=
  ⟨DerivesROSML.sound, DerivesROSML.complete⟩

/-- Every theorem of **SML** is derivable in **ROSML**, completing the modular inclusion diagram
between the five proof systems. -/
theorem DerivesSML.toROSML {φ : Formula P A} (h : DerivesSML φ) : DerivesROSML φ :=
  DerivesROSML.complete h.sound

end ROSMLHelpersAndCompleteness

end Papers.arxiv_2511_22390
